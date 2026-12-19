# SLH-DSA in Lean 4

This library models the byte-level behavior of all 12 parameter sets in the
[August 2024 FIPS 205 standard](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf).
Run `lake build` with Elan to check the specification and proofs. The library
uses Lean's standard library. The pinned Lean version is in `lean-toolchain`.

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
  `.failure`. Failed draws, invalid lengths and unsupported prehashes return
  `none`. The internal signer uses `none` for omitted optional randomness.
* `slhVerify` and `hashSlhVerify` return a Boolean. Both check the public key
  and signature lengths and enforce the 255-byte context limit.
* HashSLH-DSA supports the four prehashes named in Algorithms 23 and 25.
  Following §10.2.2, this profile accepts SHA-256 and SHAKE128 for category 1
  and accepts SHA-512 and SHAKE256 for all three categories.

[Hash.lean](SLH/Hash.lean) takes SHAKE256 or the SHA-256/SHA-512 pair as
length-indexed functions. Prehash providers are supplied independently.
The spec defines address encoding, truncation, HMAC for the short SLH-DSA
key and MGF1. Agreement with FIPS 205 assumes the supplied primitives implement
their respective standards. Freshness and strength of random draws, sensitive
data destruction and side-channel behavior are implementation obligations.

## Proofs and correspondence

[Correctness.lean](SLH/Correctness.lean) proves that for generated keys, valid
randomness, a supported mode and a valid context, signing succeeds and produces
a signature of the specified length that verification accepts. The proof works
for arbitrary length-correct hash functions. It establishes functional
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
python3 Tests/acvp.py              # SHAKE-128f, 78 cases
python3 Tests/acvp.py --all        # All parameter sets, 894 cases
```

The [runner](Tests/acvp.py) checks SHA-256 digests and caches the pinned
[NIST ACVP samples](https://github.com/usnistgov/ACVP-Server/tree/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files)
under `.lake/acvp`. The full run covers 120 key generation, 400 signing and
374 verification cases. It excludes 354 of 1,248 cases that use prehash
combinations outside this profile. It compares serialized keys and signatures
byte for byte, verifies each generated signature and checks both valid and
invalid verification samples. Use `-j 1` for a single worker.
