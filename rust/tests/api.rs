//! Exercise the public API offline. The full NIST tests live in bench/.
use fast_slh::{Mode, Prehash, Set};

#[test]
fn pure_and_internal_agree_on_framing() {
    for set in [Set::Shake128f, Set::Sha2_128f] {
        let (sk, pk) = set.keygen(&[1; 16], &[2; 16], &[3; 16]).unwrap();
        let ctx = [0xa5; 255];
        let msg = b"example";
        let sig = set.sign(&sk, Mode::Pure(&ctx), msg, None).unwrap();
        let framed = [&[0, 255][..], &ctx[..], msg].concat();
        assert!(set.verify(&pk, Mode::Internal, &framed, &sig));
        assert!(set.verify(&pk, Mode::Pure(&ctx), msg, &sig));
        assert!(!set.verify(&pk, Mode::Pure(&ctx), b"other", &sig));
        assert!(!set.verify(&pk, Mode::Pure(&ctx), msg, &sig[1..]));
        assert!(set.sign(&sk, Mode::Pure(&[0; 256]), msg, None).is_none());
    }
}

#[test]
fn hedged_prehash_binds_context_and_hash_identifier() {
    let set = Set::Sha2_128f;
    let (sk, pk) = set.keygen(&[1; 16], &[2; 16], &[3; 16]).unwrap();
    let mode = Mode::Prehash(b"test", Prehash::Sha256);
    let msg = b"";
    let sig = set.sign(&sk, mode, msg, Some(&[4; 16])).unwrap();
    assert!(set.verify(&pk, mode, msg, &sig));
    assert!(!set.verify(&pk, Mode::Prehash(b"test", Prehash::Sha3_256), msg, &sig));
    assert!(!set.verify(&pk, Mode::Prehash(b"", Prehash::Sha256), msg, &sig));
    assert!(!set.verify(&pk, Mode::Pure(b"test"), msg, &sig));
    assert!(set.sign(&sk, mode, msg, Some(&[4; 15])).is_none());
}
