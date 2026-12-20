# Verification latency against RustCrypto

[fast-slh](../rust/README.md) and [RustCrypto slh-dsa 0.2.0](https://github.com/RustCrypto/signatures/tree/46c7b45b97e801b6089a822abd097c212c6ead84/slh-dsa)
run in the same Cargo release binary. The baseline is the RustCrypto
revision used for the earlier QuantAegis comparison. The driver pins the
source archive by SHA-256, disables RustCrypto's default features and uses
the checked-in Cargo lockfile.

| Target | fast-slh workers | Wins vs bytes | Speedup vs bytes | Wins vs parsed | Speedup vs parsed |
| --- | ---: | ---: | ---: | ---: | ---: |
| [native](report/verify-native-1/summary.md) | 1 | 12/12 | 1.001–1.440× | 11/12 | 0.980–1.473× |
| [native](report/verify-native-8/summary.md) | 8 | 12/12 | 1.150–2.171× | 12/12 | 1.078–1.864× |
| [x86-64](report/verify-x86-64-1/summary.md) | 1 | 12/12 | 1.015–1.432× | 12/12 | 1.009–1.423× |
| [x86-64](report/verify-x86-64-8/summary.md) | 8 | 12/12 | 1.247–1.977× | 12/12 | 1.161–1.906× |

On one core, fast-slh had a lower aggregate median on all 12 parameter
sets when both implementations took signature bytes. The closest result
was native SHA2-128s at 66.72 µs versus 66.81 µs. Treat that as a tie
in practice. The three fast-slh process medians were 65.38, 74.03 and
65.42 µs. With RustCrypto's signature already parsed, the native
SHA2-128s result favored RustCrypto at 65.36 µs.

The one-core path batches independent SHAKE inputs for Keccak. Aligning
the scratch buffer and keeping the permutation call separate reduced
run-to-run variation on this host. That effect depends on how the compiler
lays out the stack. Use the raw results to inspect variability across runs.

## What the numbers measure

These are warm, single-call wall-clock times on an Intel Core Ultra 9 275HX
running Linux x86-64. The single-core comparison pins the process to
logical CPU 2 and sets `RAYON_NUM_THREADS=1`. The eight-worker comparison
allows CPUs 0–7. RustCrypto runs one thread per call in both configurations.
fast-slh uses a persistent pool in the second comparison and parallelizes
work within one verification. These comparisons measure latency. They
do not measure aggregate throughput or CPU cost per call.

Both builds use Rust 1.95.0 with optimization level 3. The native build
uses `target-cpu=native` and the portable build uses `target-cpu=x86-64`.
Runtime CPU feature detection remains enabled. Both libraries can use
hardware-accelerated hash primitives.

* Each set uses all 14 valid external pure-mode signatures from the
  [pinned NIST ACVP sigGen fixtures](../Tests/acvp.py). Context and
  message bytes are supplied separately. All three methods must accept
  every input before timing and on every timed call.
* fast-slh takes serialized public keys and signatures. RustCrypto's
  public keys are parsed in advance. The bytes column includes
  `Signature::try_from` in every verification. The parsed column measures
  `try_verify_with_context` with prepared signature objects.
* Each configuration uses three fresh processes. Each process warms up
  and calibrates each method to a batch of at least 12 ms. Each batch
  cycles over all 14 fixtures an integral number of times. Order rotates
  across 24 timed batches per method and set.
* Each entry is the median of 72 batch means, in microseconds per
  verification. Speedup divides the RustCrypto median by the fast-slh
  median. Values above 1 favor fast-slh. Small differences can reverse
  across machines and runs. The raw files retain all of the timings.
* The measurement covers valid pure signatures. Rejection, prehash
  computation, key generation, signing and first-call initialization
  are outside the reported timings.

## Reproduce

Run these commands from this directory. The driver requires Rust, Python
3.9+, curl and tar. The optional `--cpu` argument uses Linux taskset.
Adjust CPU lists for your host.

```sh
for target in native x86-64; do
    export RUSTFLAGS="-C target-cpu=$target"
    RAYON_NUM_THREADS=1 python3 verify.py --cpu 2 --out results/verify-$target-1
    RAYON_NUM_THREADS=8 python3 verify.py --cpu 0-7 --out results/verify-$target-8
done
```

Each directory contains three CSVs with batch order, iteration counts
and elapsed nanoseconds, `environment.json` with build and run metadata
and `summary.md` with medians. To check the recorded results without
recompiling, use the following command. Use `--check-speed bytes` or
`--check-speed parsed` to check a single baseline. The check uses
unrounded medians and fails if any set exceeds the chosen baseline.

```sh
python3 verify.py --out report/verify-native-8 --summary --check-speed both
```

## Conformance

```sh
RAYON_NUM_THREADS=1 ./run.sh acvp --cpu 2
RAYON_NUM_THREADS=8 ./run.sh acvp --cpu 0-7
```

Each conformance run checks 1,248 cases. It compares 120 key pairs and
624 signatures byte for byte, verifies every generated signature and checks
the expected Boolean on 504 verification tests. The cases cover both suites,
internal and pure messages, all 12 prehashes, deterministic signing and
supplied randomness. Additional checks reject incorrect seed, key,
signature and randomness lengths and contexts above 255 bytes.

To reuse cached vectors, pass `--acvp-root <worktree>` pointing to the
checkout containing `.lake/acvp`. For offline builds, also place the pinned
RustCrypto tarball in `vendor/rustcrypto.tar.gz` and populate Cargo's cache.
The separate `./run.sh quick --op verify` mode is a shorter byte-input
smoke test. The report uses `verify.py` for both RustCrypto paths.
