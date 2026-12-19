"""Run the Lean spec against NIST's FIPS 205 ACVP sample vectors."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from urllib.request import urlopen


ROOT = Path(__file__).resolve().parents[1]
REVISION = "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
SOURCE = f"https://raw.githubusercontent.com/usnistgov/ACVP-Server/{REVISION}/gen-val/json-files"
DIGESTS = {
    "keyGen": "37e3005b8c9592ea602157e46eb7d9cd17d95455b9c5fc0c1a1a4726609c8592",
    "sigGen": "88ebee9d9aa95a38cd4ecf6c0bb63668782c3af9a931acbcd6364f86e6693347",
    "sigVer": "fc63f0985992bad1e68d24a74b3eec2b82199b4a94b06ba7195b61c44ec092d0",
}


def groups(mode):
    path = ROOT / ".lake" / "acvp" / REVISION / f"{mode}.json"
    if path.is_file():
        data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() == DIGESTS[mode]:
            return json.loads(data)["testGroups"]
    url = f"{SOURCE}/SLH-DSA-{mode}-FIPS205/internalProjection.json"
    print(f"Downloading {url}", flush=True)
    with urlopen(url, timeout=90) as response:
        data = response.read()
    if hashlib.sha256(data).hexdigest() != DIGESTS[mode]:
        raise ValueError(f"Unexpected checksum for {url}")
    path.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=path.parent) as staging:
        download = Path(staging) / path.name
        download.write_bytes(data)
        download.replace(path)
    return json.loads(data)["testGroups"]


def cases(mode, all_sets):
    for group in groups(mode):
        params = group["parameterSet"]
        if not all_sets and params != "SLH-DSA-SHAKE-128f":
            continue
        # FIPS 205 §10.2.2 gives four examples, two only for category 1.
        hashes = {"none", "SHA2-512", "SHAKE-256"}
        if params.endswith(("128f", "128s")):
            hashes.update({"SHA2-256", "SHAKE-128"})
        for test in group.pop("tests"):
            if test.get("hashAlg", "none") in hashes:
                yield json.dumps({"mode": mode, **group, **test})


def run_batch(records):
    binary = ROOT / ".lake" / "build" / "bin" / "acvp"
    result = subprocess.run([binary], input="\n".join(records) + "\n",
                            text=True, stdout=subprocess.PIPE)
    return result.returncode == 0 and result.stdout.strip() == str(len(records))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="test all 12 sets (default SHAKE-128f)")
    parser.add_argument("-j", "--jobs", type=int, default=min(os.cpu_count() or 1, 8),
                        help="number of parallel test processes (default %(default)s)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    subprocess.run(["lake", "build", "acvp"], cwd=ROOT, check=True)
    records = []
    for mode in DIGESTS:
        selected = list(cases(mode, args.all))
        if not selected:
            raise ValueError(f"No vectors selected for {mode}")
        print(f"{mode} — {len(selected)} vectors", flush=True)
        records.extend(selected)
    # Spread the slower signing groups across processes.
    jobs = min(args.jobs, len(records))
    batches = (records[i::jobs] for i in range(jobs))
    with ThreadPoolExecutor(jobs) as pool:
        if not all(pool.map(run_batch, batches)):
            raise SystemExit("ACVP failed")
    print(f"Passed {len(records)} ACVP vectors")


if __name__ == "__main__":
    main()
