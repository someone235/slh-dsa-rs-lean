//! Tree generation and signing for the parameter sets in FIPS 205.

use quantaegis_core::Zeroize;

use crate::address::{Adrs, TREE, WOTS_HASH};
use crate::fors::{fors_pk_from_sig, fors_sk_gen};
use crate::hash::{hash_f, hash_h};
use crate::wots::{base_2b, wots_pk_gen, wots_sign};

/// FIPS 205 Algorithm 9. Node indices are relative to this XMSS tree.
pub(crate) fn xmss_serial<const SHA2: bool, const N: usize, const WOTS_LEN: usize>(
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    base: &Adrs,
    index: u32,
    height: u32,
) -> [u8; N] {
    let mut adrs = *base;
    if height == 0 {
        adrs.set_type_and_clear(WOTS_HASH);
        adrs.set_key_pair_address(index);
        return wots_pk_gen::<SHA2, N, WOTS_LEN>(sk_seed, pk_seed, &adrs);
    }
    let left = xmss_serial::<SHA2, N, WOTS_LEN>(sk_seed, pk_seed, base, 2 * index, height - 1);
    let right = xmss_serial::<SHA2, N, WOTS_LEN>(sk_seed, pk_seed, base, 2 * index + 1, height - 1);
    adrs.set_type_and_clear(TREE);
    adrs.set_tree_height(height);
    adrs.set_tree_index(index);
    hash_h::<SHA2, _>(pk_seed, &adrs, &left, &right)
}

// Unroll three fork levels so no closure belongs to a recursive
// declaration group. Smaller subtrees run serially on their worker.
macro_rules! xmss_split {
    ($name:ident, $child:ident) => {
        pub(crate) fn $name<const SHA2: bool, const N: usize, const WOTS_LEN: usize>(
            sk_seed: &[u8; N],
            pk_seed: &[u8; N],
            base: &Adrs,
            index: u32,
            height: u32,
        ) -> [u8; N] {
            if height <= 0 {
                return xmss_serial::<SHA2, N, WOTS_LEN>(sk_seed, pk_seed, base, index, height);
            }
            let l = 2 * index;
            let r = l + 1;
            let h = height - 1;
            let (left, right) = crate::parallel::pair(
                || $child::<SHA2, N, WOTS_LEN>(sk_seed, pk_seed, base, l, h),
                || $child::<SHA2, N, WOTS_LEN>(sk_seed, pk_seed, base, r, h),
            );
            let mut adrs = *base;
            adrs.set_type_and_clear(TREE);
            adrs.set_tree_height(height);
            adrs.set_tree_index(index);
            hash_h::<SHA2, _>(pk_seed, &adrs, &left, &right)
        }
    };
}
xmss_split!(xmss_level1, xmss_serial);
xmss_split!(xmss_level2, xmss_level1);
xmss_split!(xmss_node, xmss_level2);

/// FIPS 205 Algorithm 10. Write the WOTS+ signature and its leaf-to-root path.
pub(crate) fn xmss_sign<
    const SHA2: bool,
    const N: usize,
    const HP: usize,
    const WOTS_LEN: usize,
>(
    msg: &[u8; N],
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    base: &Adrs,
    leaf: u32,
    sig: &mut [u8],
) {
    let wots_bytes = WOTS_LEN * N;
    let mut adrs = *base;
    adrs.set_type_and_clear(WOTS_HASH);
    adrs.set_key_pair_address(leaf);
    wots_sign::<SHA2, N, WOTS_LEN>(msg, sk_seed, pk_seed, &adrs, &mut sig[..wots_bytes]);
    let path = crate::parallel::map::<N, HP, _>(|height| {
        let sibling = (leaf >> height) ^ 1;
        xmss_node::<SHA2, N, WOTS_LEN>(sk_seed, pk_seed, base, sibling, height as u32)
    });
    #[allow(clippy::needless_range_loop)]
    for height in 0..HP {
        let start = wots_bytes + height * N;
        sig[start..start + N].copy_from_slice(&path[height]);
    }
}

/// FIPS 205 Algorithm 15. Indices at each height are global within the forest.
/// The caller supplies a `FORS_TREE` address with its key-pair field set.
fn fors_serial<const SHA2: bool, const N: usize>(
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    base: &Adrs,
    index: u32,
    height: u32,
) -> [u8; N] {
    let mut adrs = *base;
    adrs.set_tree_height(height);
    adrs.set_tree_index(index);
    if height == 0 {
        let mut secret = fors_sk_gen::<SHA2, _>(sk_seed, pk_seed, base, index);
        let leaf = hash_f::<SHA2, _>(pk_seed, &adrs, &secret);
        secret.zeroize();
        return leaf;
    }
    if !SHA2 && height == 2 {
        return fors_four(sk_seed, pk_seed, base, index);
    }
    let left = fors_serial::<SHA2, _>(sk_seed, pk_seed, base, 2 * index, height - 1);
    let right = fors_serial::<SHA2, _>(sk_seed, pk_seed, base, 2 * index + 1, height - 1);
    hash_h::<SHA2, _>(pk_seed, &adrs, &left, &right)
}

// Unroll three fork levels so no closure belongs to a recursive
// declaration group. Smaller subtrees run serially on their worker.
macro_rules! fors_split {
    ($name:ident, $child:ident) => {
        pub(crate) fn $name<const SHA2: bool, const N: usize>(
            sk_seed: &[u8; N],
            pk_seed: &[u8; N],
            base: &Adrs,
            index: u32,
            height: u32,
        ) -> [u8; N] {
            if height <= 5 {
                return fors_serial::<SHA2, N>(sk_seed, pk_seed, base, index, height);
            }
            let l = 2 * index;
            let r = l + 1;
            let h = height - 1;
            let (left, right) = crate::parallel::pair(
                || $child::<SHA2, N>(sk_seed, pk_seed, base, l, h),
                || $child::<SHA2, N>(sk_seed, pk_seed, base, r, h),
            );
            let mut adrs = *base;

            adrs.set_tree_height(height);
            adrs.set_tree_index(index);
            hash_h::<SHA2, _>(pk_seed, &adrs, &left, &right)
        }
    };
}
fors_split!(fors_level1, fors_serial);
fors_split!(fors_level2, fors_level1);
fors_split!(fors_node, fors_level2);

/// FIPS 205 Algorithms 16 and 17. Compute the public key from the output
/// signature using the same path as verification.
pub(crate) fn fors_sign_and_pk<const SHA2: bool, const N: usize, const A: usize, const K: usize>(
    md: &[u8],
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    base: &Adrs,
    sig: &mut [u8],
) -> [u8; N] {
    let mut indices = [0u32; K];
    base_2b(md, A, &mut indices);
    // Keep the tree number explicit in the signature offset and global leaf index.
    #[allow(clippy::needless_range_loop)]
    for tree in 0..K {
        // FIPS 205 bounds K by 35.
        #[allow(clippy::cast_possible_truncation)]
        let leaf = ((tree as u32) << A) + indices[tree];
        let start = tree * (A + 1) * N;
        let mut secret = fors_sk_gen::<SHA2, _>(sk_seed, pk_seed, base, leaf);
        sig[start..start + N].copy_from_slice(&secret);
        secret.zeroize();
        for height in 0..A {
            let sibling = (leaf >> height) ^ 1;
            let off = start + (height + 1) * N;
            // FIPS 205 bounds A by 14.
            #[allow(clippy::cast_possible_truncation)]
            let node = fors_node::<SHA2, _>(sk_seed, pk_seed, base, sibling, height as u32);
            sig[off..off + N].copy_from_slice(&node);
        }
    }
    fors_pk_from_sig::<SHA2, N, A, K>(sig, md, pk_seed, base)
}

/// SHAKE can generate the four leaves of a height-two subtree together.
fn fors_four<const N: usize>(secret: &[u8; N], seed: &[u8; N], base: &Adrs, i: u32) -> [u8; N] {
    let mut leaves = [[0u8; N]; 4];
    let mut sk = *base;
    sk.set_type_and_clear(crate::address::FORS_PRF);
    sk.set_key_pair_address(base.get_key_pair_address());
    crate::backend::shake_for_each(seed, &mut leaves, |j, _| {
        let mut a = sk;
        a.set_tree_index(4 * i + j as u32);
        Some((*a.as_bytes(), *secret, []))
    });
    crate::backend::shake_for_each(seed, &mut leaves, |j, node| {
        let mut a = *base;
        a.set_tree_height(0);
        a.set_tree_index(4 * i + j as u32);
        Some((*a.as_bytes(), node, []))
    });
    let mut a = *base;
    a.set_tree_height(1);
    a.set_tree_index(2 * i);
    let l = hash_h::<false, _>(seed, &a, &leaves[0], &leaves[1]);
    a.set_tree_height(1);
    a.set_tree_index(2 * i + 1);
    let r = hash_h::<false, _>(seed, &a, &leaves[2], &leaves[3]);
    a.set_tree_height(2);
    a.set_tree_index(i);
    hash_h::<false, _>(seed, &a, &l, &r)
}
