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

/-- The four prehash functions explicitly listed in Algorithms 23 and 25. -/
inductive Prehash where
  | sha256 (hash : Hash 32)
  | sha512 (hash : Hash 64)
  | shake128 (xof : Xof)
  | shake256 (xof : Xof)

/-- Following the suitability guidance in §10.2.2, this profile accepts
the two 256-bit prehashes only for security category 1. -/
def Prehash.supported (p : Params) : Prehash → Bool
  | .sha256 _ | .shake128 _ => p.n == 16
  | .sha512 _ | .shake256 _ => true

/-- DER-encoded OID including tag and length, followed by PH(M). -/
def Prehash.encode (msg : ByteArray) : Prehash → ByteArray
  | .sha256 hash => toByte 0x0609608648016503040201 11 ++ bytes (hash msg)
  | .sha512 hash => toByte 0x0609608648016503040203 11 ++ bytes (hash msg)
  | .shake128 xof => toByte 0x060960864801650304020B 11 ++ bytes (xof 32 msg)
  | .shake256 xof => toByte 0x060960864801650304020C 11 ++ bytes (xof 64 msg)

/-- Message M′ shared by the two sides of each external interface. -/
def frame (p : Params) (msg ctx : ByteArray) (ph : Option Prehash) : Option ByteArray :=
  if ctx.size > 255 then none
  else
    let context := toByte ctx.size 1 ++ ctx
    match ph with
    | none => some (toByte 0 1 ++ context ++ msg)
    | some h =>
      if h.supported p then some (toByte 1 1 ++ context ++ h.encode msg)
      else none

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

/-- Algorithm 23, HashSLH-DSA. -/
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

/-- Algorithm 25, HashSLH-DSA. -/
def hashSlhVerify (p : Params) (s : Suite) (msg sig ctx : ByteArray) (ph : Prehash)
    (pk : ByteArray) : Bool :=
  verifyFramed p s msg sig ctx (some ph) pk

end SLH
