import SLH.Hypertree
import SLH.XMSSLemmas

namespace SLH
variable (p : Params) (s : Suite)

theorem size_htSignLayers (msg skSeed pkSeed : ByteArray) (pos : TreeAddress)
    (leaf above : Nat) :
    (htSignLayers p s msg skSeed pkSeed pos leaf above).size = (above + 1) * p.xmssBytes := by
  induction above generalizing msg pos leaf with
  | zero => simp [htSignLayers]
  | succ j ih =>
    rw [htSignLayers, ByteArray.size_append, size_xmssSign, ih,
      Nat.succ_mul (j + 1), Nat.add_comm]

@[simp] theorem size_htSign (msg skSeed pkSeed : ByteArray) (tree leaf : Nat) :
    (htSign p s msg skSeed pkSeed tree leaf).size = p.d * p.xmssBytes := by
  have hd : p.d - 1 + 1 = p.d := by cases p <;> decide
  rw [htSign, size_htSignLayers, hd]

/-- The tree index loses h′ bits per step. The final tree has index zero. -/
theorem htRoot_htSignLayers (msg skSeed pkSeed : ByteArray) (pos : TreeAddress)
    (leaf above : Nat) (ht : pos.tree < 2 ^ (above * p.h')) (hl : leaf < 2 ^ p.h') :
    htRoot p s msg (htSignLayers p s msg skSeed pkSeed pos leaf above) pkSeed pos leaf above =
      xmssNode p s skSeed 0 p.h' pkSeed ⟨pos.layer + above, 0⟩ := by
  induction above generalizing msg pos leaf with
  | zero =>
    simp only [Nat.zero_mul, Nat.pow_zero] at ht
    have last : pos = ⟨pos.layer, 0⟩ := by cases pos; simp_all
    rw [htRoot, htSignLayers, ← size_xmssSign p s msg skSeed leaf pkSeed pos,
      ByteArray.extract_zero_size, xmssPkFromSig_xmssSign _ _ _ _ _ _ _ hl]
    exact congrArg (xmssNode p s skSeed 0 p.h' pkSeed) last
  | succ j ih =>
    have next : pos.tree >>> p.h' < 2 ^ (j * p.h') := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      rwa [Nat.succ_mul, Nat.pow_add] at ht
    rw [htRoot, htSignLayers, ByteArray.extract_append_eq_left (by simp),
      ByteArray.extract_append_eq_right (by simp) ByteArray.size_append,
      ih _ _ _ next (Nat.mod_lt _ (Nat.two_pow_pos _))]
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem htVerify_htSign (msg skSeed pkSeed : ByteArray) (tree leaf : Nat)
    (ht : tree < 2 ^ (p.h - p.h')) (hl : leaf < 2 ^ p.h') :
    htVerify p s msg (htSign p s msg skSeed pkSeed tree leaf) pkSeed tree leaf
      (xmssNode p s skSeed 0 p.h' pkSeed ⟨p.d - 1, 0⟩) = true := by
  have height : p.h - p.h' = (p.d - 1) * p.h' := by cases p <;> decide
  rw [height] at ht
  rw [htVerify, htSign, htRoot_htSignLayers _ _ _ _ _ _ _ _ ht hl]
  simp

end SLH
