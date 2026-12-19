import SLH.Internal

namespace SLH

private theorem blockAt_head {a rest : ByteArray} {n : Nat} (ha : a.size = n) :
    blockAt (a ++ rest) n 0 = a := by
  rw [blockAt, Nat.zero_mul, Nat.one_mul]
  exact ByteArray.extract_append_eq_left ha.symm

private theorem blockAt_tail {a rest : ByteArray} {n : Nat} (ha : a.size = n) (i : Nat) :
    blockAt (a ++ rest) n (i + 1) = blockAt rest n i := by
  have shift (j : Nat) : (j + 1) * n = n + j * n := by rw [Nat.succ_mul, Nat.add_comm]
  rw [blockAt, shift i, shift (i + 1)]
  exact ByteArray.extract_append_size_add' ha.symm

/-- Figure 16. The public key encodes PK.seed followed by PK.root. -/
theorem blockAt_pk (n : Nat) (c d : ByteArray) (hc : c.size = n) (hd : d.size = n) :
    blockAt (c ++ d) n 0 = c ∧ blockAt (c ++ d) n 1 = d := by
  refine ⟨blockAt_head hc, ?_⟩
  rw [blockAt_tail hc 0, blockAt, Nat.zero_mul, Nat.one_mul, ← hd, ByteArray.extract_zero_size]

/-- Figure 15. The two private fields precede the complete public key. -/
theorem blockAt_sk (n : Nat) (a b c d : ByteArray)
    (ha : a.size = n) (hb : b.size = n) (hc : c.size = n) (hd : d.size = n) :
    blockAt (a ++ b ++ (c ++ d)) n 0 = a ∧ blockAt (a ++ b ++ (c ++ d)) n 1 = b ∧
    blockAt (a ++ b ++ (c ++ d)) n 2 = c ∧ blockAt (a ++ b ++ (c ++ d)) n 3 = d := by
  rw [ByteArray.append_assoc, blockAt_head ha, blockAt_tail ha 0, blockAt_head hb,
    blockAt_tail ha 1, blockAt_tail hb 0, blockAt_tail ha 2, blockAt_tail hb 1]
  exact ⟨rfl, rfl, blockAt_pk n c d hc hd⟩

@[simp] theorem size_topRoot (p : Params) (s : Suite) (skSeed pkSeed : ByteArray) :
    (topRoot p s skSeed pkSeed).size = p.n := by
  unfold topRoot
  cases p.h' <;> simp [xmssNode, wotsPkGen]

/-- Regenerating the root of any Algorithm 18 private key succeeds. -/
theorem checkPrivateKey_slhKeygenInternal (p : Params) (s : Suite)
    (skSeed skPrf pkSeed sk pk : ByteArray)
    (h : slhKeygenInternal p s skSeed skPrf pkSeed = some (sk, pk)) :
    checkPrivateKey p s sk = true := by
  simp [slhKeygenInternal] at h
  obtain ⟨⟨ha, hb, hc⟩, rfl, rfl⟩ := h
  obtain ⟨h₀, _, h₂, h₃⟩ := blockAt_sk p.n skSeed skPrf pkSeed _ ha hb hc
    (size_topRoot p s skSeed pkSeed)
  rw [checkPrivateKey, h₀, h₂, h₃]
  simp [ha, hb, hc]
  omega

end SLH
