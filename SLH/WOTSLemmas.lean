import SLH.WOTS

namespace SLH
open Params

variable (p : Params) (s : Suite)

@[simp] theorem size_chain (x : ByteArray) (start steps : Nat) (pkSeed : ByteArray)
    (pos : TreeAddress) (keyPair chainIdx : Nat) (hx : x.size = p.n) :
    (chain p s x start steps pkSeed pos keyPair chainIdx).size = p.n := by
  cases steps <;> simp [chain, hx]

/-- Resuming a chain at its next hash address yields the same endpoint. -/
theorem chain_append (x : ByteArray) (start a b : Nat) (pkSeed : ByteArray)
    (pos : TreeAddress) (keyPair chainIdx : Nat) :
    chain p s (chain p s x start a pkSeed pos keyPair chainIdx)
      (start + a) b pkSeed pos keyPair chainIdx =
      chain p s x start (a + b) pkSeed pos keyPair chainIdx := by
  induction b with
  | zero => simp [chain]
  | succ b ih => simp [chain, ih, Nat.add_assoc]

@[simp] theorem size_wotsSign (msg skSeed pkSeed : ByteArray) (pos : TreeAddress) (keyPair : Nat) :
    (wotsSign p s msg skSeed pkSeed pos keyPair).size = p.wotsBytes := by
  unfold wotsSign wotsBytes
  apply size_concatBlocks
  simp

/-- Algorithms 7 and 8 reconstruct the public key of Algorithm 6. -/
theorem wotsPkFromSig_wotsSign (msg skSeed pkSeed : ByteArray) (pos : TreeAddress) (keyPair : Nat) :
    wotsPkFromSig p s (wotsSign p s msg skSeed pkSeed pos keyPair) msg pkSeed pos keyPair =
      wotsPkGen p s skSeed pkSeed pos keyPair := by
  simp only [wotsPkFromSig, wotsSign, wotsPkGen]
  congr 2
  funext i
  rw [blockAt_concatBlocks _ (by simp)]
  let digit := (wotsDigits p msg)[i]
  let sk := s.prf p pkSeed skSeed pos (.wotsPrf keyPair i.val)
  simpa only [Nat.zero_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt digit.isLt)] using
    chain_append p s sk 0 digit.val (w - 1 - digit.val) pkSeed pos keyPair i.val

end SLH
