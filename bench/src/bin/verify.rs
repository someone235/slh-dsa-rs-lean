//! Repeat the verification-only workload with RustCrypto raw and parsed inputs.
use fast_slh::{Mode, Set};
use slh_dsa as rc;
use std::collections::BTreeMap;
use std::hint::black_box;
use std::io::{self, BufRead};
use std::time::{Duration, Instant};

struct Case {
    pk: Vec<u8>,
    msg: Vec<u8>,
    ctx: Vec<u8>,
    sig: Vec<u8>,
}

fn hex(s: &str) -> Vec<u8> {
    assert!(s.len().is_multiple_of(2));
    s.as_bytes()
        .chunks_exact(2)
        .map(|p| u8::from_str_radix(std::str::from_utf8(p).unwrap(), 16).unwrap())
        .collect()
}

fn batch(n: usize, verify: &dyn Fn(usize) -> bool) -> Duration {
    let start = Instant::now();
    for i in 0..n {
        assert!(black_box(verify(black_box(i))));
    }
    start.elapsed()
}

fn measure<P: rc::ParameterSet>(name: &str, set: Set, cases: &[Case], start: usize) {
    let count = cases.len();
    assert_eq!(count, 14);
    let keys: Vec<_> = cases
        .iter()
        .map(|v| rc::VerifyingKey::<P>::try_from(v.pk.as_slice()).unwrap())
        .collect();
    let sigs: Vec<_> = cases
        .iter()
        .map(|v| rc::Signature::<P>::try_from(v.sig.as_slice()).unwrap())
        .collect();
    let fast = |i: usize| {
        let v = &cases[i % count];
        set.verify(
            black_box(&v.pk),
            Mode::Pure(black_box(&v.ctx)),
            black_box(&v.msg),
            black_box(&v.sig),
        )
    };
    let parsed = |i: usize| {
        let j = i % count;
        let v = &cases[j];
        keys[j]
            .try_verify_with_context(black_box(&v.msg), black_box(&v.ctx), black_box(&sigs[j]))
            .is_ok()
    };
    let raw = |i: usize| {
        let j = i % count;
        let v = &cases[j];
        let sig = rc::Signature::<P>::try_from(black_box(v.sig.as_slice())).unwrap();
        keys[j]
            .try_verify_with_context(black_box(&v.msg), black_box(&v.ctx), black_box(&sig))
            .is_ok()
    };
    type Method<'a> = (&'static str, &'a dyn Fn(usize) -> bool);
    let methods: [Method<'_>; 3] = [
        ("fast-slh", &fast),
        ("rustcrypto-parsed", &parsed),
        ("rustcrypto-bytes", &raw),
    ];
    let mut iterations = [count; 3];
    for offset in 0..methods.len() {
        let i = (start + offset) % methods.len();
        let (_, verify) = methods[i];
        for j in 0..count {
            assert!(verify(j));
        }
        while batch(iterations[i], verify) < Duration::from_millis(12) {
            iterations[i] *= 2;
        }
    }
    for round in 0..24 {
        for order in 0..methods.len() {
            let offset = if round % 2 == 0 {
                order
            } else {
                methods.len() - order
            };
            let i = (start + round + offset) % methods.len();
            let (method, verify) = methods[i];
            let n = iterations[i];
            let ns = batch(n, verify).as_nanos();
            println!("{name},{method},{round},{order},{n},{ns}");
        }
    }
}

fn main() {
    let mut groups = BTreeMap::<String, Vec<Case>>::new();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let parts: Vec<_> = line.split('\t').collect();
        let [name, pk, msg, ctx, sig] = parts.as_slice() else {
            panic!("unexpected vector")
        };
        groups.entry((*name).into()).or_default().push(Case {
            pk: hex(pk),
            msg: hex(msg),
            ctx: hex(ctx),
            sig: hex(sig),
        });
    }
    assert_eq!(groups.len(), 12);
    let end = Instant::now() + Duration::from_millis(300);
    while Instant::now() < end {
        black_box(37usize.wrapping_mul(black_box(19)));
    }
    println!("set,method,round,order,iterations,total_ns");
    for (i, (name, cases)) in groups.into_iter().enumerate() {
        macro_rules! select {
            ($($p:ident),*) => {
                match name.as_str() {
                    $(<rc::$p as rc::ParameterSet>::NAME => measure::<rc::$p>(&name,Set::$p,&cases,i),)*
                    _ => panic!("unknown set {name}"),
                }
            };
        }
        select!(
            Sha2_128s, Sha2_128f, Sha2_192s, Sha2_192f, Sha2_256s, Sha2_256f, Shake128s, Shake128f,
            Shake192s, Shake192f, Shake256s, Shake256f
        );
    }
}
