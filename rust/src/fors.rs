// Adapted from QuantAegis 0.3.0, copyright 2026 PyRin. See ../../licenses.
//! FIPS 205 Section 8: FORS (Forest of Random Subsets, Algorithms 14–17).

use crate::backend::Stream;

use crate::address::{Adrs, FORS_PRF, FORS_ROOTS};
use crate::hash::{finish_t_l, hash_f, hash_h, init_t_l, prf};
use crate::wots::base_2b;

/// FIPS 205 Algorithm 14: `fors_skGen(SK.seed, PK.seed, ADRS, idx)`.
#[inline]
pub(crate) fn fors_sk_gen<const SHA2: bool, const N: usize>(
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    adrs: &Adrs,
    idx: u32,
) -> [u8; N] {
    let mut sk_adrs = *adrs;
    sk_adrs.set_type_and_clear(FORS_PRF);
    sk_adrs.set_key_pair_address(adrs.get_key_pair_address());
    sk_adrs.set_tree_index(idx);
    prf::<SHA2, _>(pk_seed, sk_seed, &sk_adrs)
}

/// FIPS 205 Algorithm 17: `fors_pkFromSig(SIG_FORS, md, PK.seed, ADRS)`.
pub(crate) fn fors_pk_from_sig<const SHA2: bool, const N: usize, const A: usize, const K: usize>(
    sig_fors: &[u8],
    md: &[u8],
    pk_seed: &[u8; N],
    adrs: &Adrs,
) -> [u8; N] {
    if !SHA2 {
        return batch_verify::<N, A, K>(sig_fors, md, pk_seed, adrs);
    }
    debug_assert_eq!(sig_fors.len(), K * (1 + A) * N);

    let mut indices = [0u32; K];
    base_2b(md, A, &mut indices);

    let mut pk_adrs = *adrs;
    pk_adrs.set_type_and_clear(FORS_ROOTS);
    pk_adrs.set_key_pair_address(adrs.get_key_pair_address());
    let mut pk_hasher = Stream::new();
    init_t_l::<SHA2, _>(&mut pk_hasher, pk_seed, &pk_adrs);

    let mut tree_adrs = *adrs;
    let tree_sig_stride = (1 + A) * N;

    for (tree_idx, &target_offset) in indices.iter().enumerate() {
        let tree_sig = &sig_fors[tree_idx * tree_sig_stride..(tree_idx + 1) * tree_sig_stride];
        #[allow(clippy::cast_possible_truncation)]
        let mut node_idx = ((tree_idx as u32) << A) + target_offset;

        let mut sk_val = [0u8; N];
        sk_val.copy_from_slice(&tree_sig[..N]);
        tree_adrs.set_tree_height(0);
        tree_adrs.set_tree_index(node_idx);
        let mut node = hash_f::<SHA2, _>(pk_seed, &tree_adrs, &sk_val);

        for j in 0..A {
            let auth_off = (1 + j) * N;
            let mut auth_node = [0u8; N];
            auth_node.copy_from_slice(&tree_sig[auth_off..auth_off + N]);

            let is_right = (node_idx & 1) != 0;
            node_idx >>= 1;
            #[allow(clippy::cast_possible_truncation)]
            tree_adrs.set_tree_height((j + 1) as u32);
            tree_adrs.set_tree_index(node_idx);
            node = if is_right {
                hash_h::<SHA2, _>(pk_seed, &tree_adrs, &auth_node, &node)
            } else {
                hash_h::<SHA2, _>(pk_seed, &tree_adrs, &node, &auth_node)
            };
        }

        pk_hasher.update(&node);
    }

    finish_t_l(&mut pk_hasher)
}

/// Advance all FORS paths at the same height using parallel Keccak lanes.
fn batch_verify<const N: usize, const A: usize, const K: usize>(
    sig_fors: &[u8],
    md: &[u8],
    pk_seed: &[u8; N],
    adrs: &Adrs,
) -> [u8; N] {
    debug_assert_eq!(sig_fors.len(), K * (1 + A) * N);
    let mut indices = [0u32; K];
    base_2b(md, A, &mut indices);
    let tree_sig_stride = (1 + A) * N;
    let mut nodes = [[0u8; N]; K];
    crate::backend::shake_for_each(pk_seed, &mut nodes, |i, _| {
        let tree_sig = &sig_fors[i * tree_sig_stride..(i + 1) * tree_sig_stride];
        let mut sk_val = [0u8; N];
        sk_val.copy_from_slice(&tree_sig[..N]);
        let mut a = *adrs;
        a.set_tree_height(0);
        a.set_tree_index(((i as u32) << A) + indices[i]);
        Some((*a.as_bytes(), sk_val, []))
    });
    for j in 0..A {
        crate::backend::shake_for_each(pk_seed, &mut nodes, |i, node| {
            let tree_sig = &sig_fors[i * tree_sig_stride..(i + 1) * tree_sig_stride];
            let auth_off = (1 + j) * N;
            let mut auth_node = [0u8; N];
            auth_node.copy_from_slice(&tree_sig[auth_off..auth_off + N]);
            let idx = (((i as u32) << A) + indices[i]) >> j;
            let mut a = *adrs;
            a.set_tree_height((j + 1) as u32);
            a.set_tree_index(idx >> 1);
            if (idx & 1) != 0 {
                Some((*a.as_bytes(), auth_node, node))
            } else {
                Some((*a.as_bytes(), node, auth_node))
            }
        });
    }
    let mut pk_adrs = *adrs;
    pk_adrs.set_type_and_clear(FORS_ROOTS);
    pk_adrs.set_key_pair_address(adrs.get_key_pair_address());
    let mut pk_hasher = Stream::new();
    init_t_l::<false, _>(&mut pk_hasher, pk_seed, &pk_adrs);
    for x in &nodes {
        pk_hasher.update(x);
    }
    finish_t_l(&mut pk_hasher)
}
