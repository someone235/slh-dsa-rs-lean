// Adapted from QuantAegis 0.3.0, copyright 2026 PyRin. See ../../licenses.
//! FIPS 205 Section 6 (XMSS, Algorithms 9–11) & Section 7 (Hypertree, Algorithms 12–13).

use crate::address::{Adrs, TREE, WOTS_HASH};
use crate::hash::hash_h;
use crate::signing::xmss_sign;
use crate::wots::wots_pk_from_sig;

/// FIPS 205 Algorithm 11: `xmss_pkFromSig(idx, SIG_XMSS, M, PK.seed, ADRS)`.
pub(crate) fn xmss_pk_from_sig<
    const SHA2: bool,
    const N: usize,
    const HP: usize,
    const WOTS_LEN: usize,
>(
    idx: u32,
    sig_xmss: &[u8],
    msg: &[u8; N],
    pk_seed: &[u8; N],
    base_adrs: &Adrs,
) -> [u8; N] {
    let wots_bytes = WOTS_LEN * N;
    debug_assert_eq!(sig_xmss.len(), (WOTS_LEN + HP) * N);

    let mut wots_adrs = *base_adrs;
    wots_adrs.set_type_and_clear(WOTS_HASH);
    wots_adrs.set_key_pair_address(idx);
    let mut node =
        wots_pk_from_sig::<SHA2, N, WOTS_LEN>(&sig_xmss[..wots_bytes], msg, pk_seed, &wots_adrs);

    let mut tree_adrs = *base_adrs;
    tree_adrs.set_type_and_clear(TREE);
    let mut node_idx = idx;

    for k in 0..HP {
        let auth_off = wots_bytes + k * N;
        let mut auth_node = [0u8; N];
        auth_node.copy_from_slice(&sig_xmss[auth_off..auth_off + N]);

        let is_right = (node_idx & 1) != 0;
        node_idx >>= 1;
        #[allow(clippy::cast_possible_truncation)]
        tree_adrs.set_tree_height((k + 1) as u32);
        tree_adrs.set_tree_index(node_idx);
        node = if is_right {
            hash_h::<SHA2, _>(pk_seed, &tree_adrs, &auth_node, &node)
        } else {
            hash_h::<SHA2, _>(pk_seed, &tree_adrs, &node, &auth_node)
        };
    }

    node
}

/// FIPS 205 Algorithm 12: `ht_sign::<SHA2, _>(M, SK.seed, PK.seed, idx_tree, idx_leaf)`.
///
/// Writes `D * (WOTS_LEN + HP) * N` bytes into `sig_ht_out`.
pub(crate) fn ht_sign<
    const SHA2: bool,
    const N: usize,
    const D: usize,
    const HP: usize,
    const WOTS_LEN: usize,
>(
    msg: &[u8; N],
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    mut idx_tree: u64,
    mut idx_leaf: u32,
    sig_ht_out: &mut [u8],
) {
    let layer_stride = (WOTS_LEN + HP) * N;
    debug_assert_eq!(sig_ht_out.len(), D * layer_stride);

    let leaf_mask = (1u64 << HP) - 1;
    let mut current_msg = *msg;

    for layer in 0..D {
        let mut adrs = Adrs::zero();
        #[allow(clippy::cast_possible_truncation)]
        adrs.set_layer_address(layer as u32);
        adrs.set_tree_address(idx_tree);

        let layer_sig = &mut sig_ht_out[layer * layer_stride..(layer + 1) * layer_stride];
        xmss_sign::<SHA2, N, HP, WOTS_LEN>(
            &current_msg,
            sk_seed,
            pk_seed,
            &adrs,
            idx_leaf,
            layer_sig,
        );
        if layer + 1 < D {
            current_msg = xmss_pk_from_sig::<SHA2, N, HP, WOTS_LEN>(
                idx_leaf,
                layer_sig,
                &current_msg,
                pk_seed,
                &adrs,
            );
        }

        #[allow(clippy::cast_possible_truncation)]
        {
            idx_leaf = (idx_tree & leaf_mask) as u32;
        }
        idx_tree >>= HP;
    }
}

/// FIPS 205 Algorithm 13: `ht_verify::<SHA2, _>(M, SIG_HT, PK.seed, idx_tree, idx_leaf)` -> computed root.
pub(crate) fn ht_verify<
    const SHA2: bool,
    const N: usize,
    const D: usize,
    const HP: usize,
    const WOTS_LEN: usize,
>(
    msg: &[u8; N],
    sig_ht: &[u8],
    pk_seed: &[u8; N],
    mut idx_tree: u64,
    mut idx_leaf: u32,
) -> [u8; N] {
    let layer_stride = (WOTS_LEN + HP) * N;
    debug_assert_eq!(sig_ht.len(), D * layer_stride);

    let leaf_mask = (1u64 << HP) - 1;
    let mut node = *msg;

    for layer in 0..D {
        let mut adrs = Adrs::zero();
        #[allow(clippy::cast_possible_truncation)]
        adrs.set_layer_address(layer as u32);
        adrs.set_tree_address(idx_tree);

        let layer_sig = &sig_ht[layer * layer_stride..(layer + 1) * layer_stride];
        node =
            xmss_pk_from_sig::<SHA2, N, HP, WOTS_LEN>(idx_leaf, layer_sig, &node, pk_seed, &adrs);

        #[allow(clippy::cast_possible_truncation)]
        {
            idx_leaf = (idx_tree & leaf_mask) as u32;
        }
        idx_tree >>= HP;
    }

    node
}
