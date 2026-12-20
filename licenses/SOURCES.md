# Source and licensing notes

The Rust modules marked “Adapted from QuantAegis” in [rust/src](../rust/src)
derive from the [QuantAegis 0.3.0](https://github.com/PyRin-c/quantaegis/tree/06e204d4ff49ea8d7eec2e3a39ea13abfd89a524)
implementation, copyright 2026 PyRin. Changes include selecting SHA2 or
SHAKE at compile time, splitting independent work across workers, and
calling a different tree generator and hash backend. The source archive
for quantaegis-slh-dsa 0.3.0 has SHA-256
`fd2ad15e94a0e05022c4d8df26c697c58a890fdeedfdf688620207326941af6f`.
[LICENSE](LICENSE) and [THIRD_PARTY_NOTICES.txt](THIRD_PARTY_NOTICES.txt)
are the original files from that revision.

The implementation uses the recursive signing code and refinement lemmas
developed in this project's quantaegis worktree. Both have been adapted
for the new Rust source. No files from another worktree are required.

[Model.lean](../Proof/Model.lean) is generated from fast-slh. Its translation
also includes equality functions from quantaegis-core 0.3.0 and functions
from the [Rust core library](https://github.com/rust-lang/rust/tree/739adecd444342128b4ef32cbbd8352856cb1651/library/core),
distributed here under Apache-2.0.

[Aeneas](https://github.com/AeneasVerif/aeneas/tree/ab0f2177190919e93e9ad19ede397c239ab229eb)
and [Charon](https://github.com/AeneasVerif/charon/tree/bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9)
use the same [Apache-2.0 license text](Aeneas-LICENSE.md).

The benchmark downloads the pinned RustCrypto source separately into
an ignored directory. Its [README](../bench/README.md) identifies the revision.
