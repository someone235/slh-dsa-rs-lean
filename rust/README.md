# fast-slh

A Rust implementation of the [SLH spec](../SLH) for all 12 FIPS 205
parameter sets. The byte-slice methods on [Set](src/lib.rs) cover seeded
key generation, deterministic and hedged signing, and verification.

```rust
use fast_slh::{Mode, Set};

fn example(sk_seed: &[u8; 16], sk_prf: &[u8; 16], pk_seed: &[u8; 16]) {
    let set = Set::Shake128f;
    let (sk, pk) = set.keygen(sk_seed, sk_prf, pk_seed).unwrap();
    let mode = Mode::Pure(b"example");
    let sig = set.sign(&sk, mode, b"hello", None).unwrap();
    assert!(set.verify(&pk, mode, b"hello", &sig));
}
```

Pass independent fresh seeds to `keygen`. The caller owns the returned
secret-key bytes. The crate supplies no random generator. For hedged
signing supply a fresh `Some(&random_bytes)` in the last argument. A
failed draw must be handled by the caller before invoking the API.
`None` requests deterministic signing.

| Category | n in bytes | Secret key | Public key | s signature | f signature |
| --- | ---: | ---: | ---: | ---: | ---: |
| 128 | 16 | 64 | 32 | 7,856 | 17,088 |
| 192 | 24 | 96 | 48 | 16,224 | 35,664 |
| 256 | 32 | 128 | 64 | 29,792 | 49,856 |

The sizes apply to both suites. Each seed and each optional randomizer is
n bytes. Invalid lengths produce `None` for key generation and signing, or
`false` for verification.

* `Mode::Pure(ctx)` handles external message framing. Use `&[]` for an
  empty context.
* `Mode::Prehash(ctx, Prehash::Sha512)` hashes the supplied message and
  includes the algorithm identifier. All 12 prehashes in the spec are
  supported. Callers apply the [strength policy](../README.md#prehash-strength).
* `Mode::Internal` takes an already framed message. Use it when working
  directly with Algorithms 19 and 20.

The two external modes accept up to 255 bytes of context. The implementation
uses the standard library, heap-allocated result buffers and a reusable
Rayon pool. On first use it selects up to eight available workers.
Set `RAYON_NUM_THREADS=1` for sequential execution. If worker creation
fails, operations execute on the caller's thread. SHAKE verification uses
batched Keccak for the FORS paths. WOTS+ verification uses independent
worker tasks when the pool is available and batched Keccak on one thread.
The batched path skips completed or inactive chains, and the hash backend
selects its lane count at runtime.

Run the standalone tests from this directory with `cargo test --release --locked`.
[Proof scope and assumptions](../Proof/README.md), [NIST conformance and benchmarks](../bench/README.md)
and [source notices](../licenses/SOURCES.md) are available separately.
The proof establishes functional compatibility. This is a research implementation
with no claim of side-channel resistance or complete erasure of sensitive data.
Batched SHAKE signing and key generation leave some temporary secret values
without explicit zeroization.
