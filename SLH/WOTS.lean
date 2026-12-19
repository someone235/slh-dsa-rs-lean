import SLH.Hash

/-! FIPS 205 §5. WOTS+ chains use the key pair index within one XMSS tree. -/

namespace SLH
open Params

/-- Algorithm 5. In a WOTS+ chain, start + steps < w. -/
def chain (p : Params) (s : Suite) (x : ByteArray) (start steps : Nat)
    (pkSeed : ByteArray) (pos : TreeAddress) (keyPair chainIdx : Nat) : ByteArray :=
  match steps with
  | 0 => x
  | j + 1 =>
    let tmp := chain p s x start j pkSeed pos keyPair chainIdx
    s.f p pkSeed pos (.wotsHash keyPair chainIdx (start + j)) tmp

/-- Algorithm 6. Each secret value is generated at a fresh WOTS_PRF address. -/
def wotsPkGen (p : Params) (s : Suite) (skSeed pkSeed : ByteArray)
    (pos : TreeAddress) (keyPair : Nat) : ByteArray :=
  let tmp := concatBlocks p.len fun i =>
    let sk := s.prf p pkSeed skSeed pos (.wotsPrf keyPair i.val)
    chain p s sk 0 (w - 1) pkSeed pos keyPair i.val
  s.t p pkSeed pos (.wotsPk keyPair) tmp

/-- Algorithms 7 and 8, lines 1–7. Left-align the checksum in its final byte. -/
def wotsDigits (p : Params) (msg : ByteArray) : Vector (Fin w) p.len :=
  let digits := base2b msg lgW p.len1
  let checksum := digits.foldl (fun sum digit => sum + (w - 1 - digit.val)) 0
  let shift := (8 - (len2 * lgW) % 8) % 8
  let encoded := toByte (checksum <<< shift) ((len2 * lgW + 7) / 8)
  digits ++ base2b encoded lgW len2

/-- Algorithm 7. -/
def wotsSign (p : Params) (s : Suite) (msg skSeed pkSeed : ByteArray)
    (pos : TreeAddress) (keyPair : Nat) : ByteArray :=
  let digits := wotsDigits p msg
  concatBlocks p.len fun i =>
    let sk := s.prf p pkSeed skSeed pos (.wotsPrf keyPair i.val)
    chain p s sk 0 digits[i].val pkSeed pos keyPair i.val

/-- Algorithm 8. -/
def wotsPkFromSig (p : Params) (s : Suite) (sig msg pkSeed : ByteArray)
    (pos : TreeAddress) (keyPair : Nat) : ByteArray :=
  let digits := wotsDigits p msg
  let tmp := concatBlocks p.len fun i =>
    let digit := digits[i].val
    chain p s (blockAt sig p.n i.val) digit (w - 1 - digit) pkSeed pos keyPair i.val
  s.t p pkSeed pos (.wotsPk keyPair) tmp

end SLH
