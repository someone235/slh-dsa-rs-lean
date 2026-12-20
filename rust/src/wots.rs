// Adapted from QuantAegis 0.3.0, copyright 2026 PyRin. See ../../licenses.
//! FIPS 205 Section 4.4 (`base_2b`) & Section 5 (`WOTS+`, Algorithms 5–8).

use crate::backend::Stream;
use quantaegis_core::Zeroize;

use crate::address::{Adrs, WOTS_PK, WOTS_PRF};
use crate::hash::{finish_t_l, hash_f, init_t_l, prf};
use crate::params::{LEN2, W};

/// FIPS 205 Algorithm 4: `base_2b(X, b, out_len)` for `1 <= b <= 16`.
///
/// Extracts `out_len` big-endian `b`-bit integers from `x`.
pub(crate) fn base_2b(x: &[u8], b: usize, out: &mut [u32]) {
    let mut in_idx = 0usize;
    let mut bits = 0usize;
    let mut total = 0u32;
    let mask = (1u32 << b) - 1;
    for dst in out.iter_mut() {
        while bits < b {
            total = (total << 8) | u32::from(x[in_idx]);
            in_idx += 1;
            bits += 8;
        }
        bits -= b;
        *dst = (total >> bits) & mask;
    }
}

/// Computes all `WOTS_LEN = 2*N + 3` base-16 message + checksum digits for an `N`-byte message.
fn wots_message_digits<const N: usize, const WOTS_LEN: usize>(msg: &[u8; N]) -> [u32; WOTS_LEN] {
    let len1 = 2 * N;
    debug_assert_eq!(WOTS_LEN, len1 + LEN2);

    let mut digits = [0u32; WOTS_LEN];
    base_2b(msg, 4, &mut digits[..len1]);

    let mut csum = 0u32;
    for &d in &digits[..len1] {
        #[allow(clippy::cast_possible_truncation)]
        {
            csum += (W as u32 - 1) - d;
        }
    }
    // For lg_w = 4, len_2 = 3: shift left by (8 - ((3 * 4) % 8)) % 8 = 4 bits into 2 bytes.
    #[allow(clippy::cast_possible_truncation)]
    let csum_bytes = ((csum << 4) as u16).to_be_bytes();
    base_2b(&csum_bytes, 4, &mut digits[len1..]);
    digits
}

/// FIPS 205 Algorithm 5: `chain::<SHA2, _>(X, i, s, PK.seed, ADRS)`.
#[inline]
fn chain<const SHA2: bool, const N: usize>(
    x: &[u8; N],
    start: u32,
    steps: u32,
    pk_seed: &[u8; N],
    adrs: &mut Adrs,
) -> [u8; N] {
    let mut tmp = *x;
    for j in start..(start + steps) {
        adrs.set_hash_address(j);
        tmp = hash_f::<SHA2, _>(pk_seed, adrs, &tmp);
    }
    tmp
}

/// FIPS 205 Algorithm 6: `wots_pkGen(SK.seed, PK.seed, ADRS)`.
///
/// Expects `adrs` to already have `layer`, `tree`, `type = WOTS_HASH`, and `keypair` set.
pub(crate) fn wots_pk_gen<const SHA2: bool, const N: usize, const WOTS_LEN: usize>(
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    adrs: &Adrs,
) -> [u8; N] {
    let kp = adrs.get_key_pair_address();

    let mut sk_adrs = *adrs;
    sk_adrs.set_type_and_clear(WOTS_PRF);
    sk_adrs.set_key_pair_address(kp);

    let mut pk_adrs = *adrs;
    pk_adrs.set_type_and_clear(WOTS_PK);
    pk_adrs.set_key_pair_address(kp);

    if !SHA2 {
        return batch_pk::<N, WOTS_LEN>(sk_seed, pk_seed, adrs, &sk_adrs, &pk_adrs);
    }

    let mut hash_adrs = *adrs;
    let mut t_l = Stream::new();
    init_t_l::<SHA2, _>(&mut t_l, pk_seed, &pk_adrs);

    for i in 0..WOTS_LEN {
        #[allow(clippy::cast_possible_truncation)]
        let chain_idx = i as u32;
        sk_adrs.set_chain_address(chain_idx);
        let mut sk_i = prf::<SHA2, _>(pk_seed, sk_seed, &sk_adrs);
        hash_adrs.set_chain_address(chain_idx);
        #[allow(clippy::cast_possible_truncation)]
        let end_node = chain::<SHA2, _>(&sk_i, 0, (W - 1) as u32, pk_seed, &mut hash_adrs);
        sk_i.zeroize();
        t_l.update(&end_node);
    }

    finish_t_l(&mut t_l)
}

/// FIPS 205 Algorithm 7: `wots_sign::<SHA2, _>(M, SK.seed, PK.seed, ADRS)`.
///
/// Writes `WOTS_LEN * N` bytes into `sig_out`.
pub(crate) fn wots_sign<const SHA2: bool, const N: usize, const WOTS_LEN: usize>(
    msg: &[u8; N],
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    adrs: &Adrs,
    sig_out: &mut [u8],
) {
    debug_assert_eq!(sig_out.len(), WOTS_LEN * N);
    let digits = wots_message_digits::<N, WOTS_LEN>(msg);
    let kp = adrs.get_key_pair_address();

    let mut sk_adrs = *adrs;
    sk_adrs.set_type_and_clear(WOTS_PRF);
    sk_adrs.set_key_pair_address(kp);

    if !SHA2 {
        return batch_sign::<N, WOTS_LEN>(sk_seed, pk_seed, adrs, &sk_adrs, &digits, sig_out);
    }

    let mut hash_adrs = *adrs;
    for (i, &steps) in digits.iter().enumerate() {
        #[allow(clippy::cast_possible_truncation)]
        let chain_idx = i as u32;
        sk_adrs.set_chain_address(chain_idx);
        let mut sk_i = prf::<SHA2, _>(pk_seed, sk_seed, &sk_adrs);
        hash_adrs.set_chain_address(chain_idx);
        let sig_i = chain::<SHA2, _>(&sk_i, 0, steps, pk_seed, &mut hash_adrs);
        sk_i.zeroize();
        sig_out[i * N..(i + 1) * N].copy_from_slice(&sig_i);
    }
}

/// FIPS 205 Algorithm 8: `wots_pkFromSig(sig, M, PK.seed, ADRS)`.
pub(crate) fn wots_pk_from_sig<const SHA2: bool, const N: usize, const WOTS_LEN: usize>(
    sig: &[u8],
    msg: &[u8; N],
    pk_seed: &[u8; N],
    adrs: &Adrs,
) -> [u8; N] {
    debug_assert_eq!(sig.len(), WOTS_LEN * N);
    let digits = wots_message_digits::<N, WOTS_LEN>(msg);
    let kp = adrs.get_key_pair_address();

    let mut pk_adrs = *adrs;
    pk_adrs.set_type_and_clear(WOTS_PK);
    pk_adrs.set_key_pair_address(kp);

    let nodes = if !SHA2 && crate::parallel::sequential() {
        batch_verify::<N, WOTS_LEN>(sig, pk_seed, adrs, &digits)
    } else {
        crate::parallel::map::<N, WOTS_LEN, _>(|i| {
            let d = digits[i];
            let mut hash_adrs = *adrs;
            hash_adrs.set_chain_address(i as u32);
            let sig_i = signature_block::<N>(sig, i);
            chain::<SHA2, _>(&sig_i, d, 15 - d, pk_seed, &mut hash_adrs)
        })
    };
    let mut t_l = Stream::new();
    init_t_l::<SHA2, _>(&mut t_l, pk_seed, &pk_adrs);
    for node in &nodes {
        t_l.update(node);
    }
    finish_t_l(&mut t_l)
}

/// At step k, hash only those chains whose signature digit is at most k.
fn batch_verify<const N: usize, const L: usize>(
    sig: &[u8],
    seed: &[u8; N],
    adrs: &Adrs,
    digits: &[u32; L],
) -> [[u8; N]; L] {
    let mut nodes = crate::parallel::map::<N, L, _>(|i| signature_block::<N>(sig, i));
    for k in 0..15 {
        crate::backend::shake_for_each(seed, &mut nodes, |i, x| {
            if k < digits[i] {
                return None;
            }
            let mut a = *adrs;
            a.set_chain_address(i as u32);
            a.set_hash_address(k);
            Some((*a.as_bytes(), x, []))
        });
    }
    nodes
}

#[inline]
fn signature_block<const N: usize>(sig: &[u8], i: usize) -> [u8; N] {
    let mut s = [0u8; N];
    s.copy_from_slice(&sig[i * N..(i + 1) * N]);
    s
}

/// Derive one secret element per WOTS+ chain.
#[inline]
fn batch_prf<const N: usize, const L: usize>(
    secret: &[u8; N],
    seed: &[u8; N],
    sk_adrs: &Adrs,
) -> [[u8; N]; L] {
    let mut nodes = [[0u8; N]; L];
    crate::backend::shake_for_each(seed, &mut nodes, |i, _| {
        let mut a = *sk_adrs;
        a.set_chain_address(i as u32);
        Some((*a.as_bytes(), *secret, []))
    });
    nodes
}

/// Generate all secret elements then advance the chains in parallel.
fn batch_pk<const N: usize, const L: usize>(
    secret: &[u8; N],
    seed: &[u8; N],
    adrs: &Adrs,
    sk_adrs: &Adrs,
    pk_adrs: &Adrs,
) -> [u8; N] {
    let mut nodes = batch_prf::<N, L>(secret, seed, sk_adrs);
    for k in 0..15 {
        crate::backend::shake_for_each(seed, &mut nodes, |i, x| {
            let mut a = *adrs;
            a.set_chain_address(i as u32);
            a.set_hash_address(k);
            Some((*a.as_bytes(), x, []))
        });
    }
    let mut t_l = Stream::new();
    init_t_l::<false, _>(&mut t_l, seed, pk_adrs);
    for node in &nodes {
        t_l.update(node);
    }
    finish_t_l(&mut t_l)
}

/// Sign each digit by stopping its chain after exactly that many hashes.
fn batch_sign<const N: usize, const L: usize>(
    secret: &[u8; N],
    seed: &[u8; N],
    adrs: &Adrs,
    sk_adrs: &Adrs,
    digits: &[u32; L],
    dst: &mut [u8],
) {
    let mut nodes = batch_prf::<N, L>(secret, seed, sk_adrs);
    for k in 0..15 {
        crate::backend::shake_for_each(seed, &mut nodes, |i, x| {
            if k >= digits[i] {
                return None;
            }
            let mut a = *adrs;
            a.set_chain_address(i as u32);
            a.set_hash_address(k);
            Some((*a.as_bytes(), x, []))
        });
    }

    #[allow(clippy::needless_range_loop)]
    for i in 0..L {
        dst[i * N..(i + 1) * N].copy_from_slice(&nodes[i]);
    }
}
