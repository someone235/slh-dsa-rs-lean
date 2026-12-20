//! Hash primitives behind the refinement contracts. The extracted caller supplies
//! full addresses (32 bytes) for SHAKE and compressed addresses (22) for SHA2.

use hmac::{EagerHash, Hmac, KeyInit, Mac};
use keccak::Keccak;
use sha2::block_api::{compress256, compress512};
use sha2::{Digest, Sha256, Sha512};
use shake::{ExtendableOutput, Shake256, XofReader};
use std::cell::Cell;
use std::thread::LocalKey;

const COMPRESSED: usize = 22;
const FULL: usize = 32;

// FIPS 180-4 §§5.3.3 and 5.3.5.
const IV256: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];
const IV512: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
];

// Every node under one public key starts with the same zero-padded public
// seed block. Cache just its compression, never any secret material. On a hit
// comparing just the seed length and bytes avoids padding a fresh key.
type Prefix<T> = Cell<Option<(usize, [u8; 32], T)>>;
thread_local! {
    static PREFIX256: Prefix<[u32; 8]> = const { Cell::new(None) };
    static PREFIX512: Prefix<[u64; 8]> = const { Cell::new(None) };
}

#[inline(always)]
fn prefix<T: Copy, const N: usize>(
    cache: &'static LocalKey<Prefix<T>>,
    seed: &[u8; N],
    compress: impl FnOnce() -> T,
) -> T {
    cache.with(|entry| {
        if let Some((size, prev, state)) = entry.get()
            && size == N
            && prev[..N] == *seed
        {
            return state;
        }
        let state = compress();
        let mut key = [0; 32];
        key[..N].copy_from_slice(seed);
        entry.set(Some((N, key, state)));
        state
    })
}

// F, PRF and category-1 H have at most 22 + 32 = 54 bytes left after
// the cached block, leaving room for 0x80 and the 8-byte length.
#[inline(always)]
fn short256<const N: usize, const Y: usize>(
    seed: &[u8; N],
    addr: &[u8],
    x: &[u8; N],
    y: &[u8; Y],
) -> [u8; N] {
    // Keep the infrequent public-seed compression out of the WOTS+ loop.
    #[cold]
    #[inline(never)]
    fn first<const N: usize>(seed: &[u8; N]) -> [u32; 8] {
        let mut block = [0; 64];
        block[..N].copy_from_slice(seed);
        let mut state = IV256;
        compress256(&mut state, &[block]);
        state
    }
    let mut block = [0; 64];
    let end = COMPRESSED + N + y.len();
    block[..COMPRESSED].copy_from_slice(addr);
    block[COMPRESSED..COMPRESSED + N].copy_from_slice(x);
    block[COMPRESSED + N..end].copy_from_slice(y);
    block[end] = 0x80;
    block[56..].copy_from_slice(&(8 * (64 + end as u64)).to_be_bytes());
    let mut state = prefix(&PREFIX256, seed, || first(seed));
    compress256(&mut state, &[block]);

    let mut out = [0; N];
    for (dst, word) in out.chunks_exact_mut(4).zip(state) {
        dst.copy_from_slice(&word.to_be_bytes());
    }
    out
}

// Category-3 and category-5 H use SHA-512. At most 86 bytes remain
// after the prefix, so the entire 128-bit length field fits.
#[inline(always)]
fn short512<const N: usize>(seed: &[u8; N], addr: &[u8], x: &[u8; N], y: &[u8; N]) -> [u8; N] {
    let mut state = prefix(&PREFIX512, seed, || {
        let mut block = [0; 128];
        block[..N].copy_from_slice(seed);
        let mut state = IV512;
        compress512(&mut state, &[block]);
        state
    });
    let mut block = [0; 128];
    let end = COMPRESSED + 2 * N;
    block[..COMPRESSED].copy_from_slice(addr);
    block[COMPRESSED..COMPRESSED + N].copy_from_slice(x);
    block[COMPRESSED + N..end].copy_from_slice(y);
    block[end] = 0x80;
    block[112..].copy_from_slice(&(8 * (128 + end as u128)).to_be_bytes());
    compress512(&mut state, &[block]);

    let mut out = [0; N];
    for (dst, word) in out.chunks_exact_mut(8).zip(state) {
        dst.copy_from_slice(&word.to_be_bytes());
    }
    out
}

// F, PRF and H use at most 128 input bytes and 32 output bytes.
// SHAKE256's rate is 136 bytes. All fields end on lane boundaries.
#[inline(always)]
fn shake_block<const N: usize, const Y: usize>(
    seed: &[u8; N],
    addr: &[u8],
    x: &[u8; N],
    y: &[u8; Y],
) -> [u64; 25] {
    let mut state = [0u64; 25];
    let mut pos = 0;
    for part in [seed.as_slice(), addr, x, y] {
        for &lane in part.as_chunks::<8>().0 {
            state[pos] = u64::from_le_bytes(lane);
            pos += 1;
        }
    }
    state[pos] = 0x1f;
    state[16] |= 1 << 63;
    state
}

#[inline(always)]
fn short_shake<const N: usize, const Y: usize>(
    seed: &[u8; N],
    addr: &[u8],
    x: &[u8; N],
    y: &[u8; Y],
) -> [u8; N] {
    let mut state = shake_block(seed, addr, x, y);
    Keccak::new().with_f1600(|permute| permute(&mut state));
    let mut out = [0; N];
    for (dst, word) in out.chunks_exact_mut(8).zip(state) {
        dst.copy_from_slice(&word.to_le_bytes());
    }
    out
}

#[inline(always)]
pub(crate) fn f<const N: usize>(seed: &[u8; N], addr: &[u8], x: &[u8; N]) -> [u8; N] {
    const { assert!(matches!(N, 16 | 24 | 32)) }
    match addr.len() {
        FULL => short_shake(seed, addr, x, &[]),
        COMPRESSED => short256(seed, addr, x, &[]),
        _ => unreachable!("invalid address size"),
    }
}

#[inline(always)]
pub(crate) fn h<const N: usize>(seed: &[u8; N], addr: &[u8], l: &[u8; N], r: &[u8; N]) -> [u8; N] {
    const { assert!(matches!(N, 16 | 24 | 32)) }
    match addr.len() {
        FULL => short_shake(seed, addr, l, r),
        COMPRESSED if N == 16 => short256(seed, addr, l, r),
        COMPRESSED => short512(seed, addr, l, r),
        _ => unreachable!("invalid address size"),
    }
}

fn truncate<const N: usize>(digest: &[u8]) -> [u8; N] {
    let mut out = [0; N];
    out.copy_from_slice(&digest[..N]);
    out
}

fn squeeze<const N: usize>(s: Shake256) -> [u8; N] {
    let mut out = [0; N];
    s.finalize_xof().read(&mut out);
    out
}

/// Streaming T_l hashes one node at a time after the public prefix.
pub(crate) struct Stream(Inner);

enum Inner {
    Empty,
    Xof(Shake256),
    Small(Sha256),
    Large(Sha512),
}

impl Stream {
    pub(crate) fn new() -> Self {
        Self(Inner::Empty)
    }

    pub(crate) fn init<const N: usize>(&mut self, seed: &[u8; N], addr: &[u8]) {
        self.0 = match addr.len() {
            FULL => {
                let mut s = Shake256::default();
                shake::Update::update(&mut s, seed);
                Inner::Xof(s)
            }
            COMPRESSED if N == 16 => {
                let mut block = [0; 64];
                block[..N].copy_from_slice(seed);
                Inner::Small(Sha256::new_with_prefix(block))
            }
            COMPRESSED => {
                let mut block = [0; 128];
                block[..N].copy_from_slice(seed);
                Inner::Large(Sha512::new_with_prefix(block))
            }
            _ => unreachable!("invalid address size"),
        };
        self.update(addr);
    }

    #[inline(always)]
    pub(crate) fn update(&mut self, node: &[u8]) {
        match &mut self.0 {
            Inner::Xof(s) => shake::Update::update(s, node),
            Inner::Small(s) => Digest::update(s, node),
            Inner::Large(s) => Digest::update(s, node),
            Inner::Empty => unreachable!("uninitialized stream"),
        }
    }

    #[inline(always)]
    pub(crate) fn finish<const N: usize>(&mut self) -> [u8; N] {
        match std::mem::replace(&mut self.0, Inner::Empty) {
            Inner::Xof(s) => squeeze(s),
            Inner::Small(s) => truncate(&s.finalize()),
            Inner::Large(s) => truncate(&s.finalize()),
            Inner::Empty => unreachable!("uninitialized stream"),
        }
    }
}

pub(crate) fn xof<const M: usize>(parts: &[&[u8]]) -> [u8; M] {
    let mut s = Shake256::default();
    for part in parts {
        shake::Update::update(&mut s, part);
    }
    squeeze(s)
}

pub(crate) fn mac<const N: usize>(key: &[u8; N], parts: &[&[u8]]) -> [u8; N] {
    fn run<D: EagerHash, const N: usize>(key: &[u8; N], parts: &[&[u8]]) -> [u8; N] {
        let mut h = Hmac::<D>::new_from_slice(key).expect("HMAC accepts keys of any length");
        for part in parts {
            h.update(part);
        }
        truncate(&h.finalize().into_bytes())
    }

    if N == 16 {
        run::<Sha256, N>(key, parts)
    } else {
        run::<Sha512, N>(key, parts)
    }
}

pub(crate) fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    let mut hash = Sha256::new();
    for part in parts {
        hash.update(part);
    }
    hash.finalize().into()
}

pub(crate) fn sha512(parts: &[&[u8]]) -> [u8; 64] {
    let mut hash = Sha512::new();
    for part in parts {
        hash.update(part);
    }
    hash.finalize().into()
}

/// Hash independent slots, packing only active requests into Keccak lanes.
/// The planner receives the slot index and its current value. An inactive
/// slot is left alone, and a partial last group discards unused lanes.
pub(crate) fn shake_for_each<const N: usize, const L: usize, const Y: usize>(
    seed: &[u8; N],
    nodes: &mut [[u8; N]; L],
    plan: impl Fn(usize, [u8; N]) -> Option<([u8; 32], [u8; N], [u8; Y])>,
) {
    const { assert!(matches!(N, 16 | 24 | 32) && (Y == 0 || Y == N)) }
    struct Many<'a, const N: usize, const L: usize, const Y: usize, F> {
        seed: &'a [u8; N],
        nodes: &'a mut [[u8; N]; L],
        plan: F,
    }
    impl<
        const N: usize,
        const L: usize,
        const Y: usize,
        F: Fn(usize, [u8; N]) -> Option<([u8; 32], [u8; N], [u8; Y])>,
    > keccak::BackendClosure for Many<'_, N, L, Y, F>
    {
        #[inline(always)]
        fn call_once<B: keccak::Backend>(self) {
            // A 32-byte boundary and a separate permutation call reduce
            // unaligned AVX2 spills on x86-64. The hash is independent of
            // stack layout and works with the scalar backend as well.
            #[repr(align(32))]
            struct Aligned<T>(T);
            let mut aligned = Aligned(keccak::ParState1600::<B>::default());
            let states = &mut aligned.0;
            #[inline(never)]
            fn permute<B: keccak::Backend>(
                s: &mut keccak::ParState1600<B>,
            ) -> &keccak::ParState1600<B> {
                B::get_par_f1600()(s);
                s
            }
            let mut indices = [0; 8];
            let width = states.len().min(indices.len());
            let mut next = 0;
            while next < L {
                let mut count = 0;
                while next < L && count < width {
                    let i = next;
                    next += 1;
                    if let Some((a, x, y)) = (self.plan)(i, self.nodes[i]) {
                        states[count] = shake_block(self.seed, &a, &x, &y);
                        indices[count] = i;
                        count += 1;
                    }
                }
                if count > 0 {
                    let states = permute::<B>(states);
                    for (state, &i) in states.iter().zip(&indices[..count]) {
                        for (dst, w) in self.nodes[i].as_chunks_mut::<8>().0.iter_mut().zip(state) {
                            *dst = w.to_le_bytes();
                        }
                    }
                }
            }
        }
    }
    Keccak::new().with_backend(Many::<N, L, Y, _> { seed, nodes, plan })
}

#[cfg(test)]
mod tests;
