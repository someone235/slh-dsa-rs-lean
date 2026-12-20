# SLH-DSA in Lean 4

This library models the byte-level behavior of all 12 parameter sets in the
[August 2024 FIPS 205 standard](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf).
Run `lake build` with Elan to check the specification and proofs. The library
uses Lean's standard library. The pinned Lean version is in `lean-toolchain`.

## Rust implementation and proofs

[fast-slh](rust/README.md) implements the 12 SHA2 and SHAKE parameter
sets, including internal, pure and prehashed signing and verification.
The [seven public refinement theorems](Proof/Correctness.lean) relate
the Aeneas translation of the Rust methods to this Lean specification.
See [proof scope, assumptions and reproduction](Proof/README.md).

The [verification benchmarks](bench/README.md) compare single-call latency
with RustCrypto on one core and with eight workers. The Rust conformance run
uses the same 1,248 NIST samples as the spec.

```sh
cargo test --release --locked --manifest-path rust/Cargo.toml
./bench/run.sh acvp
RAYON_NUM_THREADS=1 python3 bench/verify.py --out bench/results/single
./Proof/setup.sh
./Proof/extract.sh
./Proof/check.sh
```

## Using the spec

```lean
import SLH
open SLH

def verify128f (shake256 : Xof) (msg sig ctx pk : ByteArray) : Bool :=
  slhVerify .p128f (.shake shake256) msg sig ctx pk

#check SLH.slhSignInternal_correct
#check SLH.signFramed_correct
```

[External.lean](SLH/External.lean) defines the application APIs from §10.
[Internal.lean](SLH/Internal.lean) defines the seeded APIs from §9, which take
the already formatted message for signing and verification. Keys and signatures
are serialized as in Figures 15–17. All lengths at the API are in bytes.

* `slhKeygen` takes three generator outcomes in SK.seed, SK.prf, PK.seed order.
  `none` represents a failed draw. A successful result is `some (sk, pk)`.
* `slhSign` and `hashSlhSign` take `.deterministic`, `.hedged addrnd`, or
  `.failure`. Failed draws and invalid lengths return `none`. The internal
  signer uses `none` for omitted optional randomness.
* `slhVerify` and `hashSlhVerify` return a Boolean. Both check the public key
  and signature lengths and enforce the 255-byte context limit.
* `hashSlhSign` and `hashSlhVerify` accept every combination of the 12
  [ACVP prehashes](https://pages.nist.gov/ACVP/draft-livelsberger-acvp-slh-dsa.html)
  and 12 SLH-DSA parameter sets. **Callers enforce the strength policy separately.**

### Prehash strength

To retain the parameter set's intended strength, check `ph.meetsStrength p`
before signing or accepting a prehashed signature. This Boolean checks the
named prehash against the 8n-bit collision and second-preimage strength
guidance in [FIPS 205 §10.2](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=48).
The old name `Prehash.supported` is a deprecated alias for this check.

| Prehash | Digest bytes | Parameter sets meeting the guidance |
| --- | ---: | --- |
| SHA-224, SHA-512/224, SHA3-224 | 28 | None |
| SHA-256, SHA-512/256, SHA3-256, SHAKE128 | 32 | 128s/f |
| SHA-384, SHA3-384 | 48 | 128s/f, 192s/f |
| SHA-512, SHA3-512, SHAKE256 | 64 | All |

The table applies to both SHA2 and SHAKE suites. SHA-512/224 and SHA-512/256
use their own standardized hash functions. Each prehash has a distinct
[NIST object identifier](https://csrc.nist.gov/projects/computer-security-objects-register/algorithm-registration)
in the signed message.

[Hash.lean](SLH/Hash.lean) takes SHAKE256 or the SHA-256/SHA-512 pair as
length-indexed functions. Prehash providers are supplied independently.
The spec defines address encoding, truncation, HMAC for the short SLH-DSA
key and MGF1. Agreement with FIPS 205 assumes the supplied primitives implement
their respective standards. Freshness and strength of random draws, sensitive
data destruction and side-channel behavior are implementation obligations.

## Proofs and correspondence

[Correctness.lean](SLH/Correctness.lean) proves that for generated keys, valid
randomness and a valid context, signing succeeds and produces a signature of
the specified length that verification accepts. This holds in pure mode and
for every prehash, including cases where `meetsStrength` is false.
Existing calls to `signFramed_correct` can drop the old `supported` proof argument.
`Prehash.meetsStrength_iff` proves that for these choices the policy agrees
with the 2n-byte digest threshold in §10.2, footnote 18. The proofs work
for arbitrary length-correct hash functions. They establish functional
consistency. Correspondence with the NIST text also relies on review and the
independent test vectors below.

| FIPS 205 | Lean definitions |
| --- | --- |
| §3.1, Algorithm 1 and Table 2 | [Parameters](SLH/Parameters.lean) precomputes len₂ = 3 and proves its capacity bounds |
| §4, Algorithms 2–4 | [Address](SLH/Address.lean) and [Bytes](SLH/Bytes.lean), with a [proof of bit extraction](SLH/ByteLemmas.lean) |
| Algorithms 5–8 | [WOTS+](SLH/WOTS.lean) |
| Algorithms 9–11 | [XMSS and authentication paths](SLH/XMSS.lean) |
| Algorithms 12–13 | [Hypertree](SLH/Hypertree.lean) |
| Algorithms 14–17 | [FORS](SLH/FORS.lean) |
| Algorithms 18–25 | [Internal](SLH/Internal.lean) and [external](SLH/External.lean) interfaces |
| §11.1–11.2 | [Hash function instantiations](SLH/Hash.lean) |

## Running NIST vectors

The test executable needs Python 3, a C compiler and OpenSSL development
headers and libcrypto. Only the test executable links the [OpenSSL bindings](Tests/hashes.c).

```sh
python3 Tests/acvp.py              # SHAKE-128f, 104 cases
python3 Tests/acvp.py --all        # All parameter sets, 1,248 cases
```

The [runner](Tests/acvp.py) checks SHA-256 digests and caches the pinned
[NIST ACVP samples](https://github.com/usnistgov/ACVP-Server/tree/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files)
under `.lake/acvp`. The full run covers all 120 key generation, 624 signing
and 504 verification cases, including 240 cases below the strength threshold.
It compares serialized keys and signatures byte for byte, verifies each
generated signature and checks both valid and invalid verification samples.
Use `-j 1` for a single worker.
