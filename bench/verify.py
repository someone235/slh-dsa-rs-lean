"""Measure SLH-DSA verification on NIST fixtures in three fresh processes."""
import argparse
import csv
import json
from collections import defaultdict
from pathlib import Path
from statistics import median
import subprocess
import run

METHODS = ("fast-slh", "rustcrypto-bytes", "rustcrypto-parsed")


def summarize(out, check_speed):
    samples = defaultdict(lambda: defaultdict(list))
    for i in range(1, 4):
        seen = set()
        with (out / f"run-{i}.csv").open() as src:
            for row in csv.DictReader(src):
                name = row["set"].removeprefix("SLH-DSA-")
                method = row["method"]
                key = name, method, int(row["round"])
                n, ns = int(row["iterations"]), int(row["total_ns"])
                if key in seen or n <= 0 or n % 14 or ns <= 0:
                    raise ValueError(f"Invalid verification timing in run {i}: {row}")
                seen.add(key)
                samples[name][method].append(ns / n / 1000)
        expected = {(name, method, r) for name in run.SETS for method in METHODS for r in range(24)}
        if seen != expected:
            raise ValueError(f"Unexpected verification samples in run {i}")
    lines = ["| Parameter set | fast-slh µs | RustCrypto bytes µs | RustCrypto parsed µs | vs bytes | vs parsed |",
             "| --- | ---: | ---: | ---: | ---: | ---: |"]
    slower = []
    for name in run.SETS:
        v = samples[name]
        a, b, c = (median(v[key]) for key in METHODS)
        lines.append(f"| {name} | {a:.2f} | {b:.2f} | {c:.2f} | {b/a:.3f}× | {c/a:.3f}× |")
        if a > b and check_speed in ("bytes", "both"):
            slower.append(f"{name} bytes")
        if a > c and check_speed in ("parsed", "both"):
            slower.append(f"{name} parsed")
    table = "\n".join(lines) + "\n"
    (out / "summary.md").write_text(table)
    print(table, end="")
    if slower:
        raise SystemExit("RustCrypto had lower median latency for " + ", ".join(slower))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpu", help="Linux CPU list for taskset")
    parser.add_argument("--acvp-root", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--summary", action="store_true", help="reuse recorded samples")
    parser.add_argument("--check-speed", choices=("bytes", "parsed", "both"),
                        help="fail if any fast-slh median exceeds the selected baseline")
    args = parser.parse_args()
    if args.summary:
        return summarize(args.out, args.check_speed)
    if args.acvp_root:
        run.acvp.ROOT = args.acvp_root
    binary = run.build().with_name("verify")
    data = []
    for line in run.fixtures(run.SETS, False):
        name, op, _, mode, _, pk, _, _, _, _, ctx, msg, sig, _ = line.split("\t")
        if op == "sigGen" and mode == "none":
            data.append("\t".join((name, pk, msg, ctx, sig)) + "\n")
    command = (["taskset", "-c", args.cpu] if args.cpu else []) + [binary]
    args.out.mkdir(exist_ok=True, parents=True)
    for i in range(1, 4):
        with (args.out / f"run-{i}.csv").open("w") as f:
            subprocess.run(command, input="".join(data).encode("ascii"), stdout=f, check=True)
    (args.out / "environment.json").write_text(json.dumps(run.metadata(binary, args), indent=2) + "\n")
    summarize(args.out, args.check_speed)


if __name__ == "__main__":
    main()
