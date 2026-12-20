"""Run SLH-DSA ACVP conformance or paired RustCrypto benchmarks."""
import argparse
from collections import Counter, defaultdict
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "Tests"))
import acvp

REV = "46c7b45b97e801b6089a822abd097c212c6ead84"
ARCHIVE_SHA = "1e2520e43e75789c87d8dd924442fb4e1c50b3d154a25ea32195a0a59bbe0a84"
SETS = [f"{suite}-{bits}{variant}" for suite in ("SHA2", "SHAKE")
        for bits in (128, 192, 256) for variant in ("s", "f")]
OPS = ("verify", "sign", "keygen")


def build():
    vendor = HERE / "vendor"
    vendor.mkdir(exist_ok=True)
    archive = vendor / "rustcrypto.tar.gz"
    if not archive.exists():
        url = f"https://codeload.github.com/RustCrypto/signatures/tar.gz/{REV}"
        subprocess.run(["curl", "-fsSL", "--retry", "3", url, "-o", archive], check=True)
    if sha256(archive.read_bytes()).hexdigest() != ARCHIVE_SHA:
        raise ValueError(f"RustCrypto checksum mismatch. Remove {archive} to retry.")
    source = vendor / "rustcrypto"
    source.mkdir(exist_ok=True)
    subprocess.run(["tar", "-xzf", archive, "--strip-components=1", "-C", source], check=True)
    env = os.environ.copy()
    env.setdefault("RUSTFLAGS", "-C target-cpu=native")
    env["CARGO_TARGET_DIR"] = str(HERE / "target")
    subprocess.run(["cargo", "build", "--release", "--locked"], cwd=HERE, env=env, check=True)
    return HERE / "target" / "release" / "slh-compare"


def fixtures(sets, check):
    counts = Counter()
    for mode in acvp.DIGESTS if check else ("keyGen", "sigGen"):
        for group in acvp.groups(mode):
            name = group["parameterSet"]
            if name.removeprefix("SLH-DSA-") not in sets:
                continue
            for t in group["tests"]:
                if mode == "keyGen":
                    interface = ""
                elif group["signatureInterface"] == "internal":
                    interface = "internal"
                else:
                    interface = t["hashAlg"]
                if not check and interface not in ("", "none"):
                    continue
                rnd = t["additionalRandomness"] if mode == "sigGen" and not group["deterministic"] else ""
                passed = t["testPassed"] if mode == "sigVer" else True
                counts[mode, name] += 1
                yield "\t".join((name, mode, str(t["tcId"]), interface, t.get("sk", ""), t["pk"],
                                 t.get("skSeed", ""), t.get("skPrf", ""), t.get("pkSeed", ""), rnd,
                                 t.get("context", ""), t.get("message", ""), t.get("signature", ""),
                                 str(passed).lower())) + "\n"
    expected = acvp.CASES_PER_SET if check else {"keyGen": 10, "sigGen": 14}
    if counts != {(m, "SLH-DSA-" + p): n for m, n in expected.items() for p in sets}:
        raise ValueError(f"Unexpected ACVP fixture counts {counts}")


def summarize(out, check_speed=False):
    samples = defaultdict(dict)
    with (out / "raw.csv").open() as f:
        for r in csv.DictReader(f):
            pairs = samples[r["set"].removeprefix("SLH-DSA-"), r["op"]]
            pair = pairs.setdefault(int(r["round"]), {})
            pair[r["method"]] = int(r["total_ns"]) / int(r["iterations"]) / 1000
    rows = ["| Parameter set | Operation | fast-slh µs | RustCrypto µs | Speedup | Faster pairs |",
            "| --- | --- | ---: | ---: | ---: | ---: |"]
    if not samples:
        raise ValueError("No timing samples")
    slower = []
    for (name, op), pairs in samples.items():
        fast = median(p["fast-slh"] for p in pairs.values())
        rc = median(p["rustcrypto"] for p in pairs.values())
        if fast > rc:
            slower.append(f"{name} {op}")
        wins = sum(p["fast-slh"] < p["rustcrypto"] for p in pairs.values())
        rows.append(f"| {name} | {op} | {fast:.2f} | {rc:.2f} | {rc / fast:.3f}× | {wins}/{len(pairs)} |")
    table = "\n".join(rows) + "\n"
    (out / "summary.md").write_text(table)
    print(table, end="")
    if check_speed and slower:
        raise SystemExit("RustCrypto had lower median latency for " + ", ".join(slower))


def metadata(binary, args):
    cpuinfo = Path("/proc/cpuinfo")
    model = next((line.split(":", 1)[1].strip() for line in cpuinfo.read_text().splitlines()
                  if line.startswith("model name")), None) if cpuinfo.exists() else None
    return dict(command=sys.argv, rustcrypto=REV, acvp=acvp.REVISION, cpu=model,
                affinity=args.cpu or "inherited", binary_sha256=sha256(binary.read_bytes()).hexdigest(),
                rustc=subprocess.check_output(["rustc", "-Vv"], text=True),
                rustflags=os.getenv("RUSTFLAGS", "-C target-cpu=native"),
                rayon_num_threads=os.getenv("RAYON_NUM_THREADS"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["acvp", "quick", "full", "summary"])
    parser.add_argument("--set", choices=SETS, action="append", help="limit to a set (repeatable)")
    parser.add_argument("--op", choices=OPS, action="append", help="limit to an operation (repeatable)")
    parser.add_argument("--rounds", type=int, help="override the number of paired rounds")
    parser.add_argument("--cpu", help="Linux taskset CPU list, e.g. 2 or 0-7")
    parser.add_argument("--check-speed", action="store_true",
                        help="fail when any measured median exceeds RustCrypto's")
    parser.add_argument("--out", type=Path, default=HERE / "results")
    parser.add_argument("--acvp-root", type=Path, help="existing worktree with .lake/acvp cache")
    args = parser.parse_args()
    if args.mode == "summary":
        return summarize(args.out, args.check_speed)
    if args.rounds is not None and args.rounds < 1:
        parser.error("rounds must be positive")
    if args.acvp_root:
        acvp.ROOT = args.acvp_root
    binary = build()
    command = (["taskset", "-c", args.cpu] if args.cpu else []) + [binary]
    check = args.mode == "acvp"
    records = list(fixtures(args.set or SETS, check))
    data = "".join(records).encode("ascii")
    if check:
        subprocess.run(command, input=data, check=True)
        print(f"Passed {len(records)} ACVP vectors")
        return
    counts = (3, 3, 3) if args.mode == "quick" else (21, 7, 7)
    command.extend(str(args.rounds or n) if op in (args.op or OPS) else "0"
                   for op, n in zip(OPS, counts))
    args.out.mkdir(parents=True, exist_ok=True)
    with (args.out / "raw.csv").open("w") as f:
        subprocess.run(command, input=data, stdout=f, check=True)
    (args.out / "environment.json").write_text(json.dumps(metadata(binary, args), indent=2) + "\n")
    summarize(args.out, args.check_speed)


if __name__ == "__main__":
    main()
