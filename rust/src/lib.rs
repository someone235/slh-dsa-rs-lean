//! SLH-DSA with caller-supplied seeds and signing randomness.
//!
//! See the proof directory for the exact functional claims and assumptions.
#![forbid(unsafe_code)]
// Aeneas leaves Option::branch opaque. Keep rejection paths explicit.
#![allow(clippy::question_mark)]
mod address;
mod backend;
mod compress;
mod fors;
mod frame;
mod hash;
mod hypertree;
mod parallel;
mod params;
mod signing;
mod slhdsa;
mod wots;

pub use frame::{Mode, Prehash};
use params::MAX_CTX_LEN;

// The two hash suites share the six sets of dimensions in Table 2.
macro_rules! sets {
    ($($shake:ident, $sha2:ident, $p:ident);+ $(;)?) => {
        /// The twelve FIPS 205 parameter sets.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Set { $($shake, $sha2,)+ }

        macro_rules! dispatch {
            ($set:expr, $method:ident, $args:expr) => {
                match $set {
                    $(
                        Set::$shake => {
                            use params::$p::*;
                            $method::<false,N,H,D,HP,A,K,M,WOTS_LEN,PK_LEN,SK_LEN,SIG_LEN>($args)
                        }
                        Set::$sha2 => {
                            use params::$p::*;
                            $method::<true,N,H,D,HP,A,K,M,WOTS_LEN,PK_LEN,SK_LEN,SIG_LEN>($args)
                        }
                    )+
                }
            }
        }
    }
}
sets! {
    Shake128s, Sha2_128s, p128s;
    Shake128f, Sha2_128f, p128f;
    Shake192s, Sha2_192s, p192s;
    Shake192f, Sha2_192f, p192f;
    Shake256s, Sha2_256s, p256s;
    Shake256f, Sha2_256f, p256f;
}

impl Set {
    /// Algorithm 18. Supply three independent fresh n-byte draws in the
    /// specified order. Returns (secret key, public key) or None on a length error.
    pub fn keygen(
        self,
        sk_seed: &[u8],
        sk_prf: &[u8],
        pk_seed: &[u8],
    ) -> Option<(Vec<u8>, Vec<u8>)> {
        parallel::run(|| dispatch!(self, generate, (sk_seed, sk_prf, pk_seed)))
    }

    /// Sign deterministically (None) or with a fresh n-byte randomizer.
    /// Checks the secret key, context and randomizer lengths.
    pub fn sign(
        self,
        sk: &[u8],
        mode: Mode<'_>,
        msg: &[u8],
        randomness: Option<&[u8]>,
    ) -> Option<Vec<u8>> {
        let frame;
        let (ctx, m) = match mode {
            Mode::Internal => (None, msg),
            Mode::Pure(ctx) if ctx.len() <= MAX_CTX_LEN => (Some(ctx), msg),
            Mode::Pure(_) => return None,
            Mode::Prehash(ctx, ph) => {
                let Some(bytes) = frame::prehash(ctx, ph, msg) else {
                    return None;
                };
                frame = bytes;
                (None, std::ops::Deref::deref(&frame))
            }
        };
        parallel::run(|| dispatch!(self, sign, (sk, ctx, m, randomness)))
    }

    /// Verify a serialized public key and signature. Invalid lengths reject.
    pub fn verify(self, pk: &[u8], mode: Mode<'_>, msg: &[u8], sig: &[u8]) -> bool {
        let frame;
        let (ctx, m) = match mode {
            Mode::Internal => (None, msg),
            Mode::Pure(ctx) if ctx.len() <= MAX_CTX_LEN => (Some(ctx), msg),
            Mode::Pure(_) => return false,
            Mode::Prehash(ctx, ph) => {
                let Some(bytes) = frame::prehash(ctx, ph, msg) else {
                    return false;
                };
                frame = bytes;
                (None, std::ops::Deref::deref(&frame))
            }
        };
        parallel::run(|| dispatch!(self, verify, (pk, ctx, m, sig)))
    }
}

fn generate<
    const S: bool,
    const N: usize,
    const H: usize,
    const D: usize,
    const HP: usize,
    const A: usize,
    const K: usize,
    const M: usize,
    const L: usize,
    const PK: usize,
    const SK: usize,
    const SIG: usize,
>(
    (a, b, c): (&[u8], &[u8], &[u8]),
) -> Option<(Vec<u8>, Vec<u8>)> {
    let (Ok(a), Ok(b), Ok(c)) = (a.try_into(), b.try_into(), c.try_into()) else {
        return None;
    };
    let mut pk = vec![0; PK];
    let mut sk = vec![0; SK];
    let Ok(public) = std::ops::DerefMut::deref_mut(&mut pk).try_into() else {
        return None;
    };
    let Ok(secret) = std::ops::DerefMut::deref_mut(&mut sk).try_into() else {
        return None;
    };
    slhdsa::keygen_internal_into::<S, N, D, HP, L, PK, SK>(a, b, c, public, secret);
    Some((sk, pk))
}

// Omitted randomness selects deterministic signing. A malformed draw is an error.
fn randomizer<const N: usize>(rnd: Option<&[u8]>) -> Option<Option<&[u8; N]>> {
    match rnd {
        Some(r) => match r.try_into() {
            Ok(x) => Some(Some(x)),
            Err(_) => None,
        },
        None => Some(None),
    }
}

type SignArgs<'a> = (&'a [u8], Option<&'a [u8]>, &'a [u8], Option<&'a [u8]>);
fn sign<
    const S: bool,
    const N: usize,
    const H: usize,
    const D: usize,
    const HP: usize,
    const A: usize,
    const K: usize,
    const M: usize,
    const L: usize,
    const PK: usize,
    const SK: usize,
    const SIG: usize,
>(
    (sk, ctx, msg, rnd): SignArgs<'_>,
) -> Option<Vec<u8>> {
    let Ok(sk) = sk.try_into() else { return None };
    let Some(rnd) = randomizer::<N>(rnd) else {
        return None;
    };
    let mut sig = vec![0; SIG];
    let Ok(buf) = std::ops::DerefMut::deref_mut(&mut sig).try_into() else {
        return None;
    };
    slhdsa::sign_into::<S, N, H, D, HP, A, K, M, L, SK, SIG>(sk, ctx, msg, rnd, buf);
    Some(sig)
}

type VerifyArgs<'a> = (&'a [u8], Option<&'a [u8]>, &'a [u8], &'a [u8]);
fn verify<
    const S: bool,
    const N: usize,
    const H: usize,
    const D: usize,
    const HP: usize,
    const A: usize,
    const K: usize,
    const M: usize,
    const L: usize,
    const PK: usize,
    const SK: usize,
    const SIG: usize,
>(
    (pk, ctx, msg, sig): VerifyArgs<'_>,
) -> bool {
    let (Ok(pk), Ok(sig)) = (pk.try_into(), sig.try_into()) else {
        return false;
    };
    slhdsa::verify_raw::<S, N, H, D, HP, A, K, M, L, PK, SIG>(pk, ctx, msg, sig).is_ok()
}
