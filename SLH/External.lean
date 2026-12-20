import SLH.Internal

/-! FIPS 205 §10. Random generator outcomes are inputs to the pure functions.
An absent key-generation draw or failed hedged draw represents an RBG error. -/

namespace SLH

/-- Algorithm 21. The environment supplies three fresh, independent RBG draws. -/
def slhKeygen (p : Params) (s : Suite) (skSeed skPrf pkSeed : Option ByteArray) :
    Option (ByteArray × ByteArray) := do
  slhKeygenInternal p s (← skSeed) (← skPrf) (← pkSeed)

inductive Randomness where
  | deterministic
  | hedged (addrnd : ByteArray)
  | failure

/-- HashSLH-DSA prehashes from the ACVP profile for Algorithms 23 and 25.
SHA-512/224 and SHA-512/256 each require their own hash provider. -/
inductive Prehash where
  | sha224 (hash : Hash 28)
  | sha256 (hash : Hash 32)
  | sha384 (hash : Hash 48)
  | sha512 (hash : Hash 64)
  | sha512_224 (hash : Hash 28)
  | sha512_256 (hash : Hash 32)
  | sha3_224 (hash : Hash 28)
  | sha3_256 (hash : Hash 32)
  | sha3_384 (hash : Hash 48)
  | sha3_512 (hash : Hash 64)
  | shake128 (xof : Xof)
  | shake256 (xof : Xof)

/-- Classical strength in bits for the named primitives and output sizes
below, taking the lower of collision and second-preimage strength (§10.2). -/
def Prehash.strengthBits : Prehash → Nat
  | .sha224 _ | .sha512_224 _ | .sha3_224 _ => 112
  | .sha256 _ | .sha512_256 _ | .sha3_256 _ | .shake128 _ => 128
  | .sha384 _ | .sha3_384 _ => 192
  | .sha512 _ | .sha3_512 _ | .shake256 _ => 256

/-- Optional §10.2 policy. Signing and verification accept every prehash. -/
def Prehash.meetsStrength (p : Params) (ph : Prehash) : Bool :=
  decide (8 * p.n ≤ ph.strengthBits)

@[deprecated Prehash.meetsStrength (since := "2026-12-20")]
abbrev Prehash.supported := Prehash.meetsStrength

/-- DER tag, length and NIST hash algorithm OID 2.16.840.1.101.3.4.2.id. -/
private def hashOid (id : UInt8) : ByteArray :=
  ⟨#[0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, id]⟩

/-- DER-encoded OID including tag and length, followed by PH(M). -/
def Prehash.encode (msg : ByteArray) : Prehash → ByteArray
  | .sha224 hash => hashOid 4 ++ bytes (hash msg)
  | .sha256 hash => hashOid 1 ++ bytes (hash msg)
  | .sha384 hash => hashOid 2 ++ bytes (hash msg)
  | .sha512 hash => hashOid 3 ++ bytes (hash msg)
  | .sha512_224 hash => hashOid 5 ++ bytes (hash msg)
  | .sha512_256 hash => hashOid 6 ++ bytes (hash msg)
  | .sha3_224 hash => hashOid 7 ++ bytes (hash msg)
  | .sha3_256 hash => hashOid 8 ++ bytes (hash msg)
  | .sha3_384 hash => hashOid 9 ++ bytes (hash msg)
  | .sha3_512 hash => hashOid 10 ++ bytes (hash msg)
  | .shake128 xof => hashOid 11 ++ bytes (xof 32 msg)
  | .shake256 xof => hashOid 12 ++ bytes (xof 64 msg)

-- Preserve named calls to `frame (p := ...)` now that policy is separate.
set_option linter.unusedVariables false in
/-- Message M′ shared by both sides of each external interface.
The encoding is independent of the parameter set. -/
def frame (p : Params) (msg ctx : ByteArray) (ph : Option Prehash) : Option ByteArray :=
  if ctx.size > 255 then none
  else
    let context := toByte ctx.size 1 ++ ctx
    match ph with
    | none => some (toByte 0 1 ++ context ++ msg)
    | some h => some (toByte 1 1 ++ context ++ h.encode msg)

def signFramed (p : Params) (s : Suite) (msg ctx : ByteArray) (ph : Option Prehash)
    (sk : ByteArray) (rnd : Randomness) : Option ByteArray := do
  let addrnd ← match rnd with
    | .deterministic => some none
    | .hedged r => some (some r)
    | .failure => none
  slhSignInternal p s (← frame p msg ctx ph) sk addrnd

/-- Algorithm 22, pure SLH-DSA. -/
def slhSign (p : Params) (s : Suite) (msg ctx sk : ByteArray) (rnd : Randomness) :
    Option ByteArray :=
  signFramed p s msg ctx none sk rnd

/-- Algorithm 23, HashSLH-DSA. Check `ph.meetsStrength p` separately for §10.2. -/
def hashSlhSign (p : Params) (s : Suite) (msg ctx : ByteArray) (ph : Prehash)
    (sk : ByteArray) (rnd : Randomness) : Option ByteArray :=
  signFramed p s msg ctx (some ph) sk rnd

def verifyFramed (p : Params) (s : Suite) (msg sig ctx : ByteArray) (ph : Option Prehash)
    (pk : ByteArray) : Bool :=
  match frame p msg ctx ph with
  | none => false
  | some framed => slhVerifyInternal p s framed sig pk

/-- Algorithm 24, pure SLH-DSA. -/
def slhVerify (p : Params) (s : Suite) (msg sig ctx pk : ByteArray) : Bool :=
  verifyFramed p s msg sig ctx none pk

/-- Algorithm 25, HashSLH-DSA. Check `ph.meetsStrength p` separately for §10.2. -/
def hashSlhVerify (p : Params) (s : Suite) (msg sig ctx : ByteArray) (ph : Prehash)
    (pk : ByteArray) : Bool :=
  verifyFramed p s msg sig ctx (some ph) pk

end SLH
