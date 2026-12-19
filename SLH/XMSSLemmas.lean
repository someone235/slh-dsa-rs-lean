import SLH.XMSS
import SLH.WOTSLemmas

namespace SLH

variable (p : Params) (s : Suite)

/-- For either XMSS or FORS, the sibling at each height suffices to reconstruct
the ancestor at the requested height. The index may span multiple trees. -/
theorem rootFromAuth_correct (pkSeed : ByteArray) (pos : TreeAddress)
    (address : Nat → Nat → Address) (node : Nat → Nat → ByteArray)
    (parent : ∀ i j, node i (j + 1) = s.h p pkSeed pos (address (j + 1) i)
      (node (2 * i) j) (node (2 * i + 1) j))
    (idx height : Nat) (auth : ByteArray)
    (path : ∀ j, j < height → blockAt auth p.n j = node ((idx >>> j) ^^^ 1) j) :
    rootFromAuth p s pkSeed pos address idx height (node idx 0) auth =
      node (idx >>> height) height := by
  induction height with
  | zero => simp [rootFromAuth]
  | succ j ih =>
    rw [rootFromAuth, ih (fun k hk => path k (by omega)), path j (by omega),
      Nat.shiftRight_succ, parent]
    generalize idx >>> j = i
    have siblingParent : (i ^^^ 1) / 2 = i / 2 := by simp [Nat.xor_div_two]
    have siblingParity : (i ^^^ 1) % 2 = 1 ↔ i % 2 = 0 := by simp
    split <;> congr 2 <;> omega

@[simp] theorem size_xmssNode (skSeed : ByteArray) (i z : Nat)
    (pkSeed : ByteArray) (pos : TreeAddress) :
    (xmssNode p s skSeed i z pkSeed pos).size = p.n := by
  cases z <;> simp [xmssNode, wotsPkGen]

@[simp] theorem size_xmssSign (msg skSeed : ByteArray) (idx : Nat) (pkSeed : ByteArray)
    (pos : TreeAddress) : (xmssSign p s msg skSeed idx pkSeed pos).size = p.xmssBytes := by
  unfold xmssSign
  rw [ByteArray.size_append, size_wotsSign, size_concatBlocks (width := p.n) _ (by simp)]
  exact (Nat.add_mul p.len p.h' p.n).symm

/-- Algorithm 11 applied to an Algorithm 10 signature recovers the root of Algorithm 9. -/
theorem xmssPkFromSig_xmssSign (msg skSeed : ByteArray) (idx : Nat)
    (pkSeed : ByteArray) (pos : TreeAddress) (hi : idx < 2 ^ p.h') :
    xmssPkFromSig p s idx (xmssSign p s msg skSeed idx pkSeed pos) msg pkSeed pos =
      xmssNode p s skSeed 0 p.h' pkSeed pos := by
  simp only [xmssPkFromSig, xmssSign]
  rw [ByteArray.extract_append_eq_left (by simp),
    ByteArray.extract_append_eq_right (by simp) (by
      rw [size_wotsSign, size_concatBlocks (width := p.n) _ (by simp)]
      exact Nat.add_mul p.len p.h' p.n), wotsPkFromSig_wotsSign]
  rw [← Nat.shiftRight_eq_zero idx _ hi]
  apply rootFromAuth_correct p s pkSeed pos .tree
    (fun i j => xmssNode p s skSeed i j pkSeed pos) (by intros; rw [xmssNode])
  intro j hj
  exact blockAt_concatBlocks _ (by simp) ⟨j, hj⟩

end SLH
