#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(dirname "$here")
cd "$root/rust"
test "$(aeneas -version)" = "aeneas nightly-2026.12.19-ab0f217"
test "$(charon version)" = "0.1.343 (bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9)"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
charon cargo --preset=aeneas --dest-file="$work/model.llbc" \
    '--start-from=crate::_::verify' '--start-from=crate::_::sign' '--start-from=crate::_::keygen' \
    --start-from=crate::frame::prehash --opaque=crate::frame::digest \
    --start-from=crate::slhdsa::verify_raw \
    --start-from=crate::slhdsa::keygen_internal_into \
    --start-from=crate::slhdsa::sign_into \
    --opaque=crate::backend --opaque=crate::parallel \
    --include=quantaegis_core::ct '--include=core::num::_::wrapping_neg' \
    --include=core::hint::black_box -- --locked --lib
cd "$work"
aeneas -backend lean -no-progress-bar -dest gen model.llbc
if [[ "${1:-}" == "--update" ]]; then
    cp gen/Model.lean "$here/Model.lean"
else
    cmp "$here/Model.lean" gen/Model.lean
    echo 'Extracted model matches byte for byte.'
fi
