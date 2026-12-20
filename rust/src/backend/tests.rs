//! Compare the optimized backend with straightforward concatenation and the
//! public digest APIs, including cache changes and padding edge cases.

use super::*;
use crate::hash::sha_msg;

fn seq<const N: usize>(start: u8) -> [u8; N] {
    std::array::from_fn(|i| start.wrapping_add(i as u8))
}

fn sha(input: &[u8], small: bool) -> Vec<u8> {
    if small {
        Sha256::digest(input).to_vec()
    } else {
        Sha512::digest(input).to_vec()
    }
}

fn shake<const M: usize>(input: &[u8]) -> [u8; M] {
    let mut digest = Shake256::default();
    shake::Update::update(&mut digest, input);
    let mut out = [0; M];
    digest.finalize_xof().read(&mut out);
    out
}

fn nodes<const N: usize>(seed: &[u8; N]) {
    let l = seq::<N>(0xeb);
    let r = seq::<N>(0xba);
    let mut stream = Stream::new();
    for addr in [&seq::<32>(0x55)[..], &seq::<22>(0x99)[..]] {
        let hash = |data: &[u8], single: bool| -> [u8; N] {
            let mut input = seed.to_vec();
            if addr.len() == 32 {
                input.extend(addr);
                input.extend(data);
                return shake(&input);
            }
            let small = N == 16 || single;
            input.resize(if small { 64 } else { 128 }, 0);
            input.extend(addr);
            input.extend(data);
            sha(&input, small)[..N].try_into().unwrap()
        };
        assert_eq!(f(seed, addr, &l), hash(&l, true));
        assert_eq!(
            h(seed, addr, &l, &r),
            hash(&[&l[..], &r[..]].concat(), false)
        );
        let mut data = Vec::new();
        for count in [0, 2, 14, 17, 22, 33, 35, 51, 67] {
            stream.init(seed, addr);
            data.clear();
            for i in 0..count {
                let node = seq::<N>(i);
                stream.update(&node);
                data.extend(node);
            }
            assert_eq!(stream.finish::<N>(), hash(&data, false));
        }
    }
}

#[test]
fn short_hashes_and_streams() {
    for i in [0, 1, 255, 123] {
        for _ in 0..2 {
            nodes(&[i; 16]);
            nodes(&[i; 24]);
            nodes(&[i; 32]);
        }
        nodes(&seq::<32>(i));
        nodes(&seq::<16>(i));
        nodes(&seq::<24>(i));
    }
}

fn message<const N: usize, const M: usize>() {
    let key = seq::<N>(0x13);
    let r = seq::<N>(0xaf);
    let seed = seq::<N>(0xfe);
    let input = seq::<301>(0x3d);
    let small = N == 16;
    for len in [0, 1, 55, 56, 63, 64, 111, 112, 127, 128, 135, 136, 137, 300] {
        let parts: &[&[u8]] = &[&r, &seed, &[], &input[..len], &input[len..len + 1]];
        let msg = parts.concat();
        assert_eq!(xof::<M>(parts), shake::<M>(&msg));

        let mut padded = key.to_vec();
        padded.resize(if small { 64 } else { 128 }, 0);
        let pad = |b: u8| padded.iter().map(|x| x ^ b).collect::<Vec<_>>();
        let inner = sha(&[pad(0x36), msg.clone()].concat(), small);
        let expected = sha(&[pad(0x5c), inner].concat(), small);
        assert_eq!(mac(&key, parts), &expected[..N]);

        let digest = sha(&msg, small);
        let mut mgf = Vec::new();
        for counter in [0u8, 1] {
            let block = [&r[..], &seed[..], &digest[..], &[0, 0, 0, counter]].concat();
            mgf.extend(sha(&block, small));
        }
        assert_eq!(sha_msg::<N, M>(&r, &seed, parts), &mgf[..M]);
    }
}

#[test]
fn message_hashes() {
    message::<16, 30>();
    message::<16, 34>();
    message::<24, 39>();
    message::<24, 42>();
    message::<32, 47>();
    message::<32, 49>();
}

/// Exhaust every skip pattern in a group spanning two four-lane permutations.
/// Include partial groups, no work, and both one- and two-node digests.
fn compare_batch<const N: usize, const Y: usize>() {
    let seed = seq::<N>(0x7a);
    let initial: [[u8; N]; 7] = std::array::from_fn(|i| seq(i as u8));
    for mask in 0u8..128 {
        let mut nodes = initial;
        let active = |i| mask & (1u8 << i) != 0;
        let addr = |i| seq::<32>(0x95 + i as u8);
        let tail = |i| seq::<Y>(0x3b + i as u8);
        shake_for_each(&seed, &mut nodes, |i, x| {
            active(i).then(|| (addr(i), x, tail(i)))
        });
        for (i, &node) in nodes.iter().enumerate() {
            let expected = if active(i) {
                shake(&[&seed[..], &addr(i), &initial[i], &tail(i)].concat())
            } else {
                initial[i]
            };
            assert_eq!(node, expected, "mask {mask}, index {i}");
        }
    }
}

#[test]
fn batched_shake_matches_independent_digests() {
    compare_batch::<16, 0>();
    compare_batch::<16, 16>();
    compare_batch::<24, 0>();
    compare_batch::<24, 24>();
    compare_batch::<32, 0>();
    compare_batch::<32, 32>();
}
