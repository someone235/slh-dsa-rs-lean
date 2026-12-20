#!/usr/bin/env bash
# Build from source in an empty directory so stale .oleans cannot mask a change.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(dirname "$here")
cd "$root"
backend=${AENEAS_LEAN:-"$root/.lake/aeneas"}
if [[ ! -f "$backend/.lake/build/lib/lean/Aeneas.olean" ]]; then
    echo 'Run Proof/setup.sh first, or set AENEAS_LEAN to a built backend.' >&2
    exit 1
fi
deps=$(cd "$backend" && lake env printenv LEAN_PATH)
lake build SLH
build=$(mktemp -d "$root/.lake/build/fast-slh-XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build:$root/.lake/build/lib/lean:$deps"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
cd "$here"
for mod in Model Common Sizes Arithmetic Slices Public Address Compress Message Hash Streaming \
           Digest Digits Equality WotsDigits Wots ForsTree Fors Xmss Hypertree Verify Frame \
           SignCommon SignWrite WotsPrf BatchSign SignWots SignXmss Keygen SignHt SignFors SignCorrectness \
           GenAPI SignAPI Dispatch VerifyAPI Correctness Audit; do
    printf 'Checking %s.lean\n' "$mod"
    lean -DwarningAsError=true -o "$build/$mod.olean" "$mod.lean"
done
