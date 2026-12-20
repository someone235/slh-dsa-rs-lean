#!/usr/bin/env bash
# Optional one-time setup for the separate Lean verification build.
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
backend=${AENEAS_LEAN:-"$root/.lake/aeneas"}
rev=ab0f2177190919e93e9ad19ede397c239ab229eb
sha=3656f37f18dc070fe3bc5c763985bff7b8d5e8ae5d609a47c7909be001e60354

if [[ ! -e "$backend" ]]; then
    archive=$(mktemp)
    trap 'rm -f -- "$archive"' EXIT
    curl --fail --silent --show-error --location --retry 3 \
        "https://codeload.github.com/AeneasVerif/aeneas/tar.gz/$rev" --output "$archive"
    printf '%s  %s\n' "$sha" "$archive" | sha256sum --check -
    mkdir -p "$backend"
    tar -xzf "$archive" --strip-components=3 -C "$backend" "aeneas-$rev/backends/lean"
fi

cd "$backend"
# Fetch only the mathlib modules imported by the pinned backend.
mapfile -t modules < <(grep -hRE '^[[:space:]]*(public )?(meta )?import Mathlib[.]' \
    Aeneas AeneasMeta --include='*.lean' | grep -oE 'Mathlib\.[A-Za-z0-9_.]+' | sort -u)
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
lake exe cache get "${modules[@]}"
lake build Aeneas
