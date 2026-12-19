import SLH.FORS
import SLH.XMSSLemmas

namespace SLH

variable (p : Params) (s : Suite)

@[simp] theorem size_forsNode (skSeed : ByteArray) (i z : Nat)
    (pkSeed : ByteArray) (pos : TreeAddress) (keyPair : Nat) :
    (forsNode p s skSeed i z pkSeed pos keyPair).size = p.n := by
  cases z <;> simp [forsNode]

private theorem size_forsPart (sk : ByteArray) (auth : Fin p.a → ByteArray)
    (hs : sk.size = p.n) (ha : ∀ i, (auth i).size = p.n) :
    (sk ++ concatBlocks p.a auth).size = (1 + p.a) * p.n := by
  rw [ByteArray.size_append, hs, size_concatBlocks auth ha, Nat.add_mul, Nat.one_mul]

@[simp] theorem size_forsSign (md skSeed pkSeed : ByteArray) (pos : TreeAddress) (keyPair : Nat) :
    (forsSign p s md skSeed pkSeed pos keyPair).size = p.forsBytes := by
  unfold forsSign Params.forsBytes
  rw [Nat.mul_assoc]
  apply size_concatBlocks
  intro i
  apply size_forsPart <;> simp [forsSkGen]

private theorem shift_index (i a idx j : Nat) (hj : j ≤ a) :
    (i * 2 ^ a + idx) >>> j = i * 2 ^ (a - j) + (idx >>> j) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ← Nat.pow_sub_mul_pow 2 hj,
    ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ j), Nat.mul_add_div (Nat.two_pow_pos _)]

/-- Below the root the tree offset is even, so toggling the low bit to get
the sibling commutes with converting a local index to its forest index. -/
private theorem sibling_index (i a idx j : Nat) (hj : j < a) :
    ((i * 2 ^ a + idx) >>> j) ^^^ 1 = i * 2 ^ (a - j) + ((idx >>> j) ^^^ 1) := by
  have toggle (x : Nat) : x ^^^ 1 = x + 1 - 2 * (x % 2) := by
    have : (x ^^^ 1) / 2 = x / 2 := by simp [Nat.xor_div_two]
    have : (x ^^^ 1) % 2 = 1 ↔ x % 2 = 0 := by simp
    omega
  rw [shift_index i a idx j (Nat.le_of_lt hj), toggle, toggle,
    show a - j = (a - j - 1) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_add_mod']
  generalize idx >>> j = x
  omega

/-- Algorithm 17 reconstructs the compressed roots of all k FORS trees. -/
theorem forsPkFromSig_forsSign (md skSeed pkSeed : ByteArray) (pos : TreeAddress) (keyPair : Nat) :
    forsPkFromSig p s (forsSign p s md skSeed pkSeed pos keyPair) md pkSeed pos keyPair =
      s.t p pkSeed pos (.forsRoots keyPair) (concatBlocks p.k fun i =>
        forsNode p s skSeed i.val p.a pkSeed pos keyPair) := by
  simp only [forsPkFromSig, forsSign]
  congr 2
  funext i
  rw [blockAt_concatBlocks _ (by intro k; apply size_forsPart <;> simp [forsSkGen]) i,
    ByteArray.extract_append_eq_left (by simp [forsSkGen]),
    ByteArray.extract_append_eq_right (by simp [forsSkGen]) ByteArray.size_append]
  let idx := (base2b md p.a p.k)[i]
  have hi : (i.val * 2 ^ p.a + idx.val) >>> p.a = i.val := by
    rw [shift_index _ _ _ _ (Nat.le_refl _), Nat.shiftRight_eq_zero _ _ idx.isLt]
    simp
  conv => rhs; rw [← hi]
  apply rootFromAuth_correct p s pkSeed pos (.forsTree keyPair)
    (fun k j => forsNode p s skSeed k j pkSeed pos keyPair) (by intros; rw [forsNode])
  intro j hj
  rw [sibling_index _ _ _ _ hj]
  exact blockAt_concatBlocks _ (by simp) ⟨j, hj⟩

end SLH
