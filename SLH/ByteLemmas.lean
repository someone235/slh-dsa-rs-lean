import SLH.Bytes

namespace SLH

theorem concatBlocks_succ {n : Nat} (block : Fin (n + 1) → ByteArray) :
    concatBlocks (n + 1) block =
      concatBlocks n (fun i => block i.castSucc) ++ block (Fin.last n) := by
  rw [concatBlocks, Array.ofFn_succ, Array.foldl_push]
  rfl

theorem size_concatBlocks {count width : Nat} (block : Fin count → ByteArray)
    (h : ∀ i, (block i).size = width) : (concatBlocks count block).size = count * width := by
  induction count with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [concatBlocks_succ, ByteArray.size_append, h, Nat.succ_mul]
    exact congrArg (· + width) (ih (fun i => block i.castSucc) (fun i => h i.castSucc))

/-- Reading an equal-width block reverses its serialization, including at width zero. -/
theorem blockAt_concatBlocks {count width : Nat} (block : Fin count → ByteArray)
    (h : ∀ i, (block i).size = width) (i : Fin count) :
    blockAt (concatBlocks count block) width i.val = block i := by
  induction count with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have len := size_concatBlocks (fun j : Fin n => block j.castSucc) (fun j => h j.castSucc)
    rw [concatBlocks_succ, blockAt]
    refine Fin.lastCases ?_ ?_ i
    · apply ByteArray.extract_append_eq_right
      · exact len.symm
      · rw [len, h, Fin.val_last, Nat.succ_mul]
    · intro j
      rw [Fin.val_castSucc, ByteArray.extract_append, len,
        Nat.sub_eq_zero_of_le (Nat.mul_le_mul_right width (Nat.le_of_lt j.isLt)),
        Nat.sub_eq_zero_of_le (Nat.mul_le_mul_right width j.isLt),
        ByteArray.extract_same, ByteArray.append_empty]
      exact ih _ (fun k => h k.castSucc) j

theorem toInt_lt (x : ByteArray) : toInt x < 2 ^ (8 * x.size) := by
  rw [Nat.pow_mul, toInt]
  refine Array.foldl_induction (init := 0) (fun n total => total < 256 ^ n) (by decide) ?_
  intro i total ih
  rw [Nat.pow_succ]
  have := x.data[i].toNat_lt
  omega

/-- Algorithm 4 recovers exactly the requested prefix of the big-endian input. -/
theorem foldl_base2b (x : ByteArray) (b count : Nat) (fits : b * count ≤ 8 * x.size) :
    (base2b x b count).foldl (fun total digit => 2 ^ b * total + digit.val) 0 =
      toInt x >>> (8 * x.size - b * count) := by
  unfold base2b
  induction count with
  | zero =>
    rw [Nat.mul_zero, Nat.sub_zero, Nat.shiftRight_eq_zero _ _ (toInt_lt x)]
    rfl
  | succ n ih =>
    have shift : 8 * x.size - b * n = (8 * x.size - b * (n + 1)) + b := by
      rw [Nat.mul_succ] at fits ⊢
      omega
    simp only [Vector.ofFn_succ, Vector.foldl_push, Fin.val_castSucc]
    rw [ih (by rw [Nat.mul_succ] at fits; omega), shift, Nat.shiftRight_add,
      Nat.shiftRight_eq_div_pow _ b, Nat.div_add_mod]

end SLH
