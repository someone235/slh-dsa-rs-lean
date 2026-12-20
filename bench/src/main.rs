//! ACVP conformance checker and paired wall-clock measurements. See run.py.
use fast_slh::{Mode, Prehash, Set};
use slh_dsa as rc;
use std::collections::BTreeMap;
use std::hint::black_box;
use std::io::{self, BufRead};
use std::time::{Duration, Instant};

struct Case {
    operation: String,
    id: String,
    interface: String,
    sk: Vec<u8>,
    pk: Vec<u8>,
    sk_seed: Vec<u8>,
    sk_prf: Vec<u8>,
    pk_seed: Vec<u8>,
    randomness: Vec<u8>,
    ctx: Vec<u8>,
    msg: Vec<u8>,
    sig: Vec<u8>,
    valid: bool,
}

fn hex(s: &str) -> Vec<u8> {
    assert!(s.len().is_multiple_of(2));
    s.as_bytes()
        .chunks_exact(2)
        .map(|p| u8::from_str_radix(std::str::from_utf8(p).unwrap(), 16).unwrap())
        .collect()
}

fn inputs() -> BTreeMap<String, Vec<Case>> {
    let mut groups = BTreeMap::<String, Vec<Case>>::new();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split('\t');
        let name = fields.next().unwrap();
        let mut field = || fields.next().unwrap();
        let case = Case {
            operation: field().into(),
            id: field().into(),
            interface: field().into(),
            sk: hex(field()),
            pk: hex(field()),
            sk_seed: hex(field()),
            sk_prf: hex(field()),
            pk_seed: hex(field()),
            randomness: hex(field()),
            ctx: hex(field()),
            msg: hex(field()),
            sig: hex(field()),
            valid: field().parse().unwrap(),
        };
        assert_eq!(fields.next(), None);
        groups.entry(name.to_owned()).or_default().push(case);
    }
    assert!(!groups.is_empty());
    groups
}

impl Case {
    fn mode(&self) -> Mode<'_> {
        use Prehash::*;
        let digest = match self.interface.as_str() {
            "internal" => return Mode::Internal,
            "none" => return Mode::Pure(&self.ctx),
            "SHA2-224" => Sha224,
            "SHA2-256" => Sha256,
            "SHA2-384" => Sha384,
            "SHA2-512" => Sha512,
            "SHA2-512/224" => Sha512_224,
            "SHA2-512/256" => Sha512_256,
            "SHA3-224" => Sha3_224,
            "SHA3-256" => Sha3_256,
            "SHA3-384" => Sha3_384,
            "SHA3-512" => Sha3_512,
            "SHAKE-128" => Shake128,
            "SHAKE-256" => Shake256,
            other => panic!("unknown prehash {other}"),
        };
        Mode::Prehash(&self.ctx, digest)
    }

    fn check(&self, name: &str, set: Set) {
        let id = format!("{name} {} tcId {}", self.operation, self.id);
        if self.operation == "keyGen" {
            let (sk, pk) = set
                .keygen(&self.sk_seed, &self.sk_prf, &self.pk_seed)
                .unwrap_or_else(|| panic!("{id} failed"));
            assert!(sk == self.sk && pk == self.pk, "{id} wrong key pair");
            return;
        }
        if self.operation == "sigGen" {
            let rnd = (!self.randomness.is_empty()).then_some(&self.randomness[..]);
            let sig = set
                .sign(&self.sk, self.mode(), &self.msg, rnd)
                .unwrap_or_else(|| panic!("{id} signing failed"));
            assert!(sig == self.sig, "{id} wrong signature");
        } else {
            assert_eq!(self.operation, "sigVer");
        }
        let ok = set.verify(&self.pk, self.mode(), &self.msg, &self.sig);
        assert_eq!(ok, self.valid, "{id} verification mismatch");
    }
}

// Supplement the ACVP cases with malformed inputs at the byte-slice boundary.
fn check_lengths(set: Set, cases: &[Case]) {
    let key = cases.iter().find(|c| c.operation == "keyGen").unwrap();
    let short = &key.sk_seed[1..];
    assert!(set.keygen(short, &key.sk_prf, &key.pk_seed).is_none());
    assert!(set.keygen(&key.sk_seed, short, &key.pk_seed).is_none());
    assert!(set.keygen(&key.sk_seed, &key.sk_prf, short).is_none());
    let v = cases
        .iter()
        .find(|c| c.operation == "sigGen" && c.interface == "none")
        .unwrap();
    let mode = v.mode();
    assert!(set.sign(&v.sk[1..], mode, &v.msg, None).is_none());
    assert!(set.sign(&v.sk, mode, &v.msg, Some(short)).is_none());
    assert!(!set.verify(&v.pk[1..], mode, &v.msg, &v.sig));
    assert!(!set.verify(&v.pk, mode, &v.msg, &v.sig[1..]));
    let mut extra = v.sig.clone();
    extra.push(0);
    assert!(!set.verify(&v.pk, mode, &v.msg, &extra));
    for mode in [
        Mode::Pure(&[0; 256]),
        Mode::Prehash(&[0; 256], Prehash::Sha512),
    ] {
        assert!(set.sign(&v.sk, mode, &v.msg, None).is_none());
        assert!(!set.verify(&v.pk, mode, &v.msg, &v.sig));
    }
}

fn timed<T>(f: impl FnOnce() -> T) -> (Duration, T) {
    let start = Instant::now();
    let value = f();
    black_box(&value);
    (start.elapsed(), value)
}

/// Each method returns the elapsed time for one unit of work. A unit covers
/// all 14 messages for verify, and one fixture for sign or keygen.
fn paired(
    set: &str,
    op: &str,
    rounds: usize,
    unit: usize,
    fast: impl Fn(usize) -> Duration,
    reference: impl Fn(usize) -> Duration,
) {
    let methods: [(&str, &dyn Fn(usize) -> Duration); 2] =
        [("fast-slh", &fast), ("rustcrypto", &reference)];
    // Validate and warm up both methods, then use the same repetition count.
    let elapsed = fast(0).min(reference(0)).as_nanos().max(1);
    let repeats = 8_000_000_u128.div_ceil(elapsed).clamp(1, 512) as usize;
    for round in 0..rounds {
        for order in 0..2 {
            let (name, measure) = methods[(round + order) % 2];
            let duration: Duration = (0..repeats).map(|_| measure(round)).sum();
            let iterations = repeats * unit;
            println!(
                "{set},{op},{round},{order},{name},{iterations},{}",
                duration.as_nanos()
            );
        }
    }
}

fn bench<P: rc::ParameterSet>(name: &str, set: Set, cases: &[Case], args: &[String]) {
    let rounds = |i: usize| args[i].parse::<usize>().unwrap();
    let pure: Vec<_> = cases
        .iter()
        .filter(|c| c.operation == "sigGen" && c.interface == "none")
        .collect();
    if rounds(0) > 0 {
        assert_eq!(pure.len(), 14);
        let keys: Vec<_> = pure
            .iter()
            .map(|v| rc::VerifyingKey::<P>::try_from(v.pk.as_slice()).unwrap())
            .collect();
        paired(
            name,
            "verify",
            rounds(0),
            pure.len(),
            |_| {
                timed(|| {
                    for v in &pure {
                        assert!(black_box(set.verify(
                            black_box(&v.pk),
                            Mode::Pure(black_box(&v.ctx)),
                            black_box(&v.msg),
                            black_box(&v.sig)
                        )));
                    }
                })
                .0
            },
            |_| {
                timed(|| {
                    for (v, key) in pure.iter().zip(&keys) {
                        let sig =
                            rc::Signature::<P>::try_from(black_box(v.sig.as_slice())).unwrap();
                        assert!(black_box(
                            key.try_verify_with_context(
                                black_box(&v.msg),
                                black_box(&v.ctx),
                                black_box(&sig)
                            )
                            .is_ok()
                        ));
                    }
                })
                .0
            },
        );
    }
    if rounds(1) > 0 {
        let deterministic: Vec<_> = pure
            .into_iter()
            .filter(|c| c.randomness.is_empty())
            .collect();
        assert_eq!(deterministic.len(), 7);
        let keys: Vec<_> = deterministic
            .iter()
            .map(|v| rc::SigningKey::<P>::try_from(v.sk.as_slice()).unwrap())
            .collect();
        paired(
            name,
            "sign",
            rounds(1),
            1,
            |i| {
                let v = deterministic[i % deterministic.len()];
                let (d, sig) = timed(|| {
                    set.sign(
                        black_box(&v.sk),
                        Mode::Pure(black_box(&v.ctx)),
                        black_box(&v.msg),
                        None,
                    )
                    .unwrap()
                });
                assert!(sig == v.sig, "{name} fast-slh sign tcId {}", v.id);
                d
            },
            |i| {
                let j = i % deterministic.len();
                let v = deterministic[j];
                let (d, sig) = timed(|| {
                    keys[j]
                        .try_sign_with_context(black_box(&v.msg), black_box(&v.ctx), None)
                        .unwrap()
                        .to_bytes()
                });
                assert!(
                    sig.as_slice() == v.sig,
                    "{name} RustCrypto sign tcId {}",
                    v.id
                );
                d
            },
        );
    }
    if rounds(2) > 0 {
        let keys: Vec<_> = cases.iter().filter(|c| c.operation == "keyGen").collect();
        assert_eq!(keys.len(), 10);
        paired(
            name,
            "keygen",
            rounds(2),
            1,
            |i| {
                let v = keys[i % keys.len()];
                let (d, (sk, pk)) = timed(|| {
                    set.keygen(
                        black_box(&v.sk_seed),
                        black_box(&v.sk_prf),
                        black_box(&v.pk_seed),
                    )
                    .unwrap()
                });
                assert!(
                    sk == v.sk && pk == v.pk,
                    "{name} fast-slh keyGen tcId {}",
                    v.id
                );
                d
            },
            |i| {
                let v = keys[i % keys.len()];
                let (d, (sk, pk)) = timed(|| {
                    let key = rc::SigningKey::<P>::slh_keygen_internal(
                        black_box(&v.sk_seed),
                        black_box(&v.sk_prf),
                        black_box(&v.pk_seed),
                    );
                    (key.to_bytes(), key.as_ref().to_bytes())
                });
                assert!(
                    sk.as_slice() == v.sk && pk.as_slice() == v.pk,
                    "{name} RustCrypto keyGen tcId {}",
                    v.id
                );
                d
            },
        );
    }
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let groups = inputs();
    if !args.is_empty() {
        assert_eq!(args.len(), 3);
        println!("set,op,round,order,method,iterations,total_ns");
    }
    for (name, cases) in groups {
        macro_rules! select {
            ($($p:ident),*) => {
                match name.as_str() {
                    $(<rc::$p as rc::ParameterSet>::NAME => (Set::$p, bench::<rc::$p> as fn(&str, Set, &[Case], &[String])),)*
                    _ => panic!("unknown set {name}"),
                }
            };
        }
        let (set, measure) = select!(
            Sha2_128s, Sha2_128f, Sha2_192s, Sha2_192f, Sha2_256s, Sha2_256f, Shake128s, Shake128f,
            Shake192s, Shake192f, Shake256s, Shake256f
        );
        if args.is_empty() {
            check_lengths(set, &cases);
            for c in &cases {
                c.check(&name, set);
            }
            println!("{name} passed {} ACVP cases", cases.len());
        } else {
            eprintln!("Measuring {name}");
            measure(&name, set, &cases, &args);
        }
    }
}
