# Checking fast-slh against SLH

The public theorems in [Correctness.lean](Correctness.lean) refer to
the Aeneas translation of the methods in [lib.rs](../rust/src/lib.rs).
They quantify over all six rows of `SLH.Params` and both constructors of
`SLH.Suite`. [Dispatch.lean](Dispatch.lean) checks the 12 Rust enum variants
and the constants actually supplied to the three monomorphized calls.

| Public method | Lean theorem in namespace Fast | Spec |
| --- | --- | --- |
| `Set::keygen` | `keygen` | `SLH.slhKeygenInternal` |
| `Set::sign` with `Internal` | `sign_internal` | `SLH.slhSignInternal` |
| `Set::sign` with `Pure` | `sign_pure` | `SLH.slhSign` |
| `Set::sign` with `Prehash` | `sign_prehash` | `SLH.hashSlhSign` |
| `Set::verify` with `Internal` | `verify_internal` | `SLH.slhVerifyInternal` |
| `Set::verify` with `Pure` | `verify_pure` | `SLH.slhVerify` |
| `Set::verify` with `Prehash` | `verify_prehash` | `SLH.hashSlhVerify` |

Under the contracts below, the extracted programs terminate normally on
arbitrary input slices. The results match the Lean spec byte for byte,
including `None` and `false` on rejected inputs. The signing results cover
omitted randomness and supplied randomness of any length. The external
modes check contexts, and [Frame.lean](Frame.lean) checks each prehash
identifier and the concatenation of the context, identifier and digest.
The caller supplies the randomness. Failure of an external generator
is outside the Rust interface.

## What the proof relies on

* [Hash.lean](Hash.lean), [Message.lean](Message.lean) and
  [Streaming.lean](Streaming.lean) give the byte-level contracts for
  [backend.rs](../rust/src/backend.rs). The optimized short-input and
  streaming implementations must compute the specified digests with the
  given public-seed padding and truncation. SHAKE256, SHA-256, SHA-512
  and HMAC are trusted. [Compress.lean](Compress.lean) proves the Rust
  conversion from the full address to the 22-byte SHA2 address.
  The Rust MGF1 construction, including both counters for SHA2-128f,
  is checked in [Message.lean](Message.lean). The backend's public-seed
  cache is covered by its digest contract and differential tests.
* The SHAKE batch contract in [Hash.lean](Hash.lean) acts on each index
  independently. A skipped slot retains its previous value. An active slot
  receives SHAKE256 of the public seed, full address and one or two input
  nodes, truncated to `n` bytes. This trusts the Keccak implementation and
  the packing and unpacking of SIMD lanes. The extracted Rust closures
  decide which slots to update and supply the actual addresses and inputs.
  Lean checks those choices, the number of steps and the order of results
  in [Wots.lean](Wots.lean), [Fors.lean](Fors.lean), [WotsPrf.lean](WotsPrf.lean),
  [BatchSign.lean](BatchSign.lean), [SignWots.lean](SignWots.lean) and
  [SignFors.lean](SignFors.lean). The Rust differential tests check every
  skip pattern across seven slots for each supported node size.
* For HashSLH-DSA the selected digest provider must implement the
  corresponding hash. The policy check `SLH.Prehash.meetsStrength` remains
  the caller's responsibility.
* [Parallel](Hash.lean) and [RunsTasks](Dispatch.lean) specify the
  [worker operations](../rust/src/parallel.rs). A submitted closure
  returns its result, a fork returns both results in order, and each
  array slot receives the result at its own index. These assumptions
  concern scheduling and collection. The worker-count query must return
  normally. Either Boolean answer selects a verified path for WOTS+
  reconstruction. The proof checks the closures
  themselves, including chain indices, authentication paths, tree
  recursion and the order of bytes passed to the streaming hash.
* Verification assumes Rust's `black_box` returns its input. Key generation
  and signing assume the external zeroization calls return normally. These
  assumptions say nothing about machine-code timing or destruction of
  secret data. In particular, the SHAKE batch operations do not explicitly
  erase temporary secret nodes.
* The source correspondence relies on Charon, Aeneas and the standard
  library models. Resource exhaustion, the compiler and machine code are
  outside the proof. The benchmarks and NIST tests exercise compiled code.

[Audit.lean](Audit.lean) rejects dependencies of the seven public results
on axioms other than the named external symbols and Lean's standard
`propext`, `Classical.choice` and `Quot.sound`. The external symbols have
no correctness axioms. Their contracts occur as theorem hypotheses.

## Reproduce

Use the repository's pinned Lean toolchain. Run these commands at the
worktree root. Setup builds the Aeneas Lean backend in `.lake/aeneas`.
An existing build at the same revision can be selected with `AENEAS_LEAN`.

```sh
./Proof/setup.sh
./Proof/check.sh
```

The checker builds the unchanged spec, then checks the translated model
and every proof in an empty build directory with warnings treated as errors.

For source correspondence, put the binaries from
[Aeneas nightly-2026.12.19-ab0f217](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.19-ab0f217)
on `PATH`. The extraction script checks both binary versions and uses the
locked Rust dependencies. The translation includes file positions, so run
it after formatting the Rust code.

```sh
rustup toolchain install nightly-2026-11-25 --profile minimal --component rustc-dev --component rust-src
./Proof/extract.sh
```

This compares the fresh translation byte for byte with [Model.lean](Model.lean).
When changing the Rust source, use `./Proof/extract.sh --update` to refresh
that file, then rerun the checker and [compiled tests](../bench/README.md).
