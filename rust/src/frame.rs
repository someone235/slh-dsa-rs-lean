//! FIPS 205 §10.2 prehash framing.

/// Signing or verification interface. External modes require a context
/// of at most 255 bytes. Use an empty slice for the default context.
#[derive(Clone, Copy, Debug)]
pub enum Mode<'a> {
    /// Algorithms 19 and 20. The caller supplies the already-framed message.
    Internal,
    /// Algorithms 22 and 24. The message is signed directly with this context.
    Pure(&'a [u8]),
    /// Algorithms 23 and 25. The message is hashed before signing or verifying.
    Prehash(&'a [u8], Prehash),
}

/// Prehash choices in the ACVP profile. As in the Lean spec, callers enforce
/// the §10.2 strength policy separately.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Prehash {
    Sha224,
    Sha256,
    Sha384,
    Sha512,
    Sha512_224,
    Sha512_256,
    Sha3_224,
    Sha3_256,
    Sha3_384,
    Sha3_512,
    Shake128,
    Shake256,
}

// The only opaque functions in this module are the primitive hash calls.
mod digest {
    use sha2::Digest;
    use shake::ExtendableOutput;

    macro_rules! fixed {
        ($name:ident, $hash:ty, $size:literal) => {
            pub(super) fn $name(msg: &[u8]) -> [u8; $size] {
                <$hash>::digest(msg).into()
            }
        };
    }
    fixed!(sha224, sha2::Sha224, 28);
    fixed!(sha256, sha2::Sha256, 32);
    fixed!(sha384, sha2::Sha384, 48);
    fixed!(sha512, sha2::Sha512, 64);
    fixed!(sha512_224, sha2::Sha512_224, 28);
    fixed!(sha512_256, sha2::Sha512_256, 32);
    fixed!(sha3_224, sha3::Sha3_224, 28);
    fixed!(sha3_256, sha3::Sha3_256, 32);
    fixed!(sha3_384, sha3::Sha3_384, 48);
    fixed!(sha3_512, sha3::Sha3_512, 64);

    pub(super) fn shake128(msg: &[u8]) -> [u8; 32] {
        let mut output = [0; 32];
        shake::Shake128::digest_xof(msg, &mut output);
        output
    }

    pub(super) fn shake256(msg: &[u8]) -> [u8; 64] {
        let mut output = [0; 64];
        shake::Shake256::digest_xof(msg, &mut output);
        output
    }
}

fn pack(ctx: &[u8], id: u8, hash: &[u8]) -> Vec<u8> {
    // DER-encoded 2.16.840.1.101.3.4.2.id, including the tag and length.
    let oid = [
        0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, id,
    ];
    let mut out = Vec::with_capacity(2 + 255 + 11 + 64);
    out.extend_from_slice(&[1, ctx.len() as u8]);
    out.extend_from_slice(ctx);
    out.extend_from_slice(&oid);
    out.extend_from_slice(hash);
    out
}

pub(crate) fn prehash(ctx: &[u8], ph: Prehash, msg: &[u8]) -> Option<Vec<u8>> {
    if ctx.len() > 255 {
        return None;
    }
    Some(match ph {
        Prehash::Sha224 => pack(ctx, 4, &digest::sha224(msg)),
        Prehash::Sha256 => pack(ctx, 1, &digest::sha256(msg)),
        Prehash::Sha384 => pack(ctx, 2, &digest::sha384(msg)),
        Prehash::Sha512 => pack(ctx, 3, &digest::sha512(msg)),
        Prehash::Sha512_224 => pack(ctx, 5, &digest::sha512_224(msg)),
        Prehash::Sha512_256 => pack(ctx, 6, &digest::sha512_256(msg)),
        Prehash::Sha3_224 => pack(ctx, 7, &digest::sha3_224(msg)),
        Prehash::Sha3_256 => pack(ctx, 8, &digest::sha3_256(msg)),
        Prehash::Sha3_384 => pack(ctx, 9, &digest::sha3_384(msg)),
        Prehash::Sha3_512 => pack(ctx, 10, &digest::sha3_512(msg)),
        Prehash::Shake128 => pack(ctx, 11, &digest::shake128(msg)),
        Prehash::Shake256 => pack(ctx, 12, &digest::shake256(msg)),
    })
}
