//! Hash inputs for FIPS 205 §11. Only SHA2 uses compressed addresses.
use crate::{
    address::Adrs,
    backend::{self, Stream},
    compress::compress,
};

#[inline]
pub(crate) fn hash_f<const SHA2: bool, const N: usize>(
    seed: &[u8; N],
    a: &Adrs,
    m: &[u8; N],
) -> [u8; N] {
    if SHA2 {
        backend::f(seed, &compress(a.as_bytes()), m)
    } else {
        backend::f(seed, a.as_bytes(), m)
    }
}
#[inline]
pub(crate) fn prf<const SHA2: bool, const N: usize>(
    seed: &[u8; N],
    secret: &[u8; N],
    a: &Adrs,
) -> [u8; N] {
    hash_f::<SHA2, N>(seed, a, secret)
}
#[inline]
pub(crate) fn hash_h<const SHA2: bool, const N: usize>(
    seed: &[u8; N],
    a: &Adrs,
    l: &[u8; N],
    r: &[u8; N],
) -> [u8; N] {
    if SHA2 {
        backend::h(seed, &compress(a.as_bytes()), l, r)
    } else {
        backend::h(seed, a.as_bytes(), l, r)
    }
}
#[inline]
pub(crate) fn init_t_l<const SHA2: bool, const N: usize>(s: &mut Stream, seed: &[u8; N], a: &Adrs) {
    if SHA2 {
        s.init(seed, &compress(a.as_bytes()))
    } else {
        s.init(seed, a.as_bytes())
    }
}
#[inline]
pub(crate) fn finish_t_l<const N: usize>(s: &mut Stream) -> [u8; N] {
    s.finish()
}

pub(crate) fn prf_msg<const SHA2: bool, const N: usize>(
    key: &[u8; N],
    rnd: &[u8; N],
    ctx: Option<&[u8]>,
    m: &[u8],
) -> [u8; N] {
    if let Some(c) = ctx {
        let prefix = [0, c.len() as u8];
        if SHA2 {
            backend::mac(key, &[rnd, &prefix, c, m])
        } else {
            backend::xof(&[key, rnd, &prefix, c, m])
        }
    } else if SHA2 {
        backend::mac(key, &[rnd, m])
    } else {
        backend::xof(&[key, rnd, m])
    }
}

fn prefix<const M: usize>(mask: &[u8]) -> [u8; M] {
    let mut out = [0; M];
    out.copy_from_slice(&mask[..M]);
    out
}

fn join_blocks(first: &[u8; 32], second: &[u8; 32]) -> [u8; 64] {
    let mut mask = [0; 64];
    mask[..32].copy_from_slice(first);
    mask[32..].copy_from_slice(second);
    mask
}

/// FIPS 205 §11.2. MGF1 expands R || PK.seed || SHA-2(parts), with a
/// four-byte big-endian counter. Only SHA2-128f needs a second block.
pub(crate) fn sha_msg<const N: usize, const M: usize>(
    r: &[u8; N],
    seed: &[u8; N],
    parts: &[&[u8]],
) -> [u8; M] {
    if N == 16 {
        let digest = backend::sha256(parts);
        let first = backend::sha256(&[r, seed, &digest, &0u32.to_be_bytes()]);
        if M <= 32 {
            prefix(&first)
        } else {
            let second = backend::sha256(&[r, seed, &digest, &1u32.to_be_bytes()]);
            prefix(&join_blocks(&first, &second))
        }
    } else {
        let digest = backend::sha512(parts);
        let first = backend::sha512(&[r, seed, &digest, &0u32.to_be_bytes()]);
        prefix(&first)
    }
}

pub(crate) fn h_msg<const SHA2: bool, const N: usize, const M: usize>(
    r: &[u8; N],
    seed: &[u8; N],
    root: &[u8; N],
    ctx: Option<&[u8]>,
    m: &[u8],
) -> [u8; M] {
    if let Some(c) = ctx {
        let prefix = [0, c.len() as u8];
        if SHA2 {
            sha_msg(r, seed, &[r, seed, root, &prefix, c, m])
        } else {
            backend::xof(&[r, seed, root, &prefix, c, m])
        }
    } else if SHA2 {
        sha_msg(r, seed, &[r, seed, root, m])
    } else {
        backend::xof(&[r, seed, root, m])
    }
}
