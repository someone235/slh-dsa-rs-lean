import Arithmetic
import Sizes

open Aeneas Aeneas.Std fast_slh

namespace Fast

private def inputBytes (xs : List U8) : ByteArray :=
  ⟨(xs.map (fun b => UInt8.ofBitVec b.bv)).toArray⟩

private theorem toInt_append_byte (xs : List U8) (b : U8) :
    SLH.toInt (inputBytes (xs ++ [b])) = 256 * SLH.toInt (inputBytes xs) + b.val := by
  simp [inputBytes, SLH.toInt]

private def pushByte (acc : U64) (b : U8) : U64 :=
  (⟨acc.bv <<< 8⟩ : U64) ||| UScalar.cast .U64 b

private theorem pushByte_val (acc : U64) (b : U8) (h : acc.val < 2 ^ 56) :
    (pushByte acc b).val = 256 * acc.val + b.val := by
  unfold pushByte
  rw [UScalar.val_or, U8.cast_U64_val_eq]
  change (acc.bv <<< 8).toNat ||| b.val = _
  rw [BitVec.toNat_shiftLeft]
  change (acc.val <<< 8) % 2 ^ 64 ||| b.val = _
  have fits : acc.val <<< 8 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  rw [Nat.mod_eq_of_lt fits, ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) (b := b.val) b.bv.isLt,
    Nat.shiftLeft_eq, Nat.mul_comm]

/-- The accumulator encodes the prefix already consumed. When another byte remains,
at most seven bytes have been consumed, so the left shift preserves every bit. -/
private theorem to_int_u64_loop_correct (s : Slice U8) (hs : s.length ≤ 8)
    (i : Nat) (acc : U64) (hacc : acc.val = SLH.toInt (inputBytes (s.val.take i))) :
    ∃ v : U64, slhdsa.to_int_u64_loop ⟨s, i⟩ acc = Result.ok v ∧
      v.val = SLH.toInt (sliceBytes s) := by
  simp only [Slice.length] at hs
  by_cases hi : i < s.val.length
  · have step_eq : slhdsa.to_int_u64_loop.body ⟨s, i⟩ acc =
        Result.ok (.cont (⟨s, i + 1⟩, pushByte acc s.val[i])) := by
      have sh : (acc <<< 8#i32) = Result.ok (⟨acc.bv <<< 8⟩ : U64) := by rfl
      simp only [sh, slhdsa.to_int_u64_loop.body, core.slice.iter.IteratorSliceIter.next,
        Slice.len_val, Slice.length, hi, ↓reduceDIte, bind_ok, lift]
      rfl
    have fits : acc.val < 2 ^ 56 := by
      rw [hacc]
      refine (SLH.toInt_lt _).trans_le (Nat.pow_le_pow_right (by decide) ?_)
      simp [inputBytes, ByteArray.size]
      omega
    have next : (pushByte acc s.val[i]).val = SLH.toInt (inputBytes (s.val.take (i + 1))) := by
      rw [List.take_succ_eq_append_getElem hi, toInt_append_byte, pushByte_val acc _ fits, hacc]
    obtain ⟨v, loop_eq, hv⟩ := to_int_u64_loop_correct s hs (i + 1) _ next
    refine ⟨v, ?_, hv⟩
    rw [slhdsa.to_int_u64_loop, loop]
    simp only [step_eq, bind_ok]
    exact loop_eq
  · have step_eq : slhdsa.to_int_u64_loop.body ⟨s, i⟩ acc = Result.ok (.done acc) := by
      simp only [slhdsa.to_int_u64_loop.body, core.slice.iter.IteratorSliceIter.next,
        Slice.len_val, Slice.length, hi, ↓reduceDIte, bind_ok, lift]
      rfl
    rw [List.take_of_length_le (Nat.le_of_not_gt hi)] at hacc
    refine ⟨acc, ?_, hacc⟩
    rw [slhdsa.to_int_u64_loop, loop]
    simp only [step_eq, bind_ok]
termination_by s.length - i
decreasing_by simp [Slice.length]; omega

/-- The extracted big-endian conversion implements FIPS 205 Algorithm 2 for up to eight bytes. -/
theorem to_int_u64_correct (s : Slice U8) (hs : s.length ≤ 8) :
    ∃ v : U64, slhdsa.to_int_u64 s = Result.ok v ∧ v.val = SLH.toInt (sliceBytes s) := by
  simp only [slhdsa.to_int_u64, bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact to_int_u64_loop_correct s hs 0 0#u64 (by rfl)

private theorem bytes_extract {n : Usize} (a : Aeneas.Std.Array U8 n) (s : Slice U8)
    (i j : Nat) (h : s.val = a.val.slice i j) :
    sliceBytes s = (arrayBytes a).extract i j := by
  apply ByteArray.ext
  apply _root_.Array.toList_inj.mp
  simp [sliceBytes, arrayBytes, h, List.slice, List.extract]

private theorem subarray {n : Usize} (a : Aeneas.Std.Array U8 n) (i j : Usize)
    (h₀ : i ≤ j) (h₁ : j ≤ n) :
    ∃ part : Slice U8, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice a) { start := i, «end» := j } = Result.ok part ∧
      sliceBytes part = (arrayBytes a).extract i.val j.val ∧ part.length = j.val - i.val := by
  rw [Slice.index_SliceIndexRangeUsizeSliceInst, core.slice.index.SliceIndexRangeUsizeSlice.index,
    ite_eq_left ⟨h₀, by simp [UScalar.le_equiv] at *; exact h₁⟩]
  refine ⟨_, rfl, bytes_extract _ _ _ _ (by simp), ?_⟩
  simp [List.slice]
  scalar_tac

private theorem md_prefix {n : Usize} (a : Aeneas.Std.Array U8 n) (i : Usize) (h : i.val ≤ n.val) :
    ∃ part : Slice U8, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice a) { «end» := i } = Result.ok part ∧
      sliceBytes part = (arrayBytes a).extract 0 i.val := by
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    ite_eq_left (by simpa using h)]
  exact ⟨_, rfl, bytes_extract _ _ _ _ (by simp)⟩

private theorem mask_correct (n : Usize) (h : n.val < 64) :
    ∃ (shifted mask : U64), (1#u64 <<< n) = Result.ok shifted ∧
      shifted - 1#u64 = Result.ok mask ∧ mask.val = 2 ^ n.val - 1 := by
  obtain ⟨x, ex, vx, _⟩ := spec_ok_exists (U64.ShiftLeft_spec 1#u64 n h)
  have val : x.val = 2 ^ n.val := by
    rw [vx, U64.size_eq, Nat.shiftLeft_eq]
    simp only [show (1#u64).val = 1 by rfl, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) h)
  have lo : (1#u64).val ≤ x.val := by rw [val]; exact Nat.two_pow_pos _
  obtain ⟨mask, em, vm, _⟩ := spec_ok_exists (U64.sub_spec lo)
  exact ⟨x, mask, ex, em, by rw [vm, val]; rfl⟩

/-- Both 256f sets use all 64 tree bits, so the implementation branches before shifting. -/
private theorem tree_mask_correct (n : Usize) (h : n.val ≤ 64) :
    ∃ mask : U64, (if n ≥ 64#usize then Result.ok core.num.U64.MAX
      else Aeneas.Std.bind (1#u64 <<< n) (fun x => x - 1#u64)) = Result.ok mask ∧
      mask.val = 2 ^ n.val - 1 := by
  by_cases full : n ≥ 64#usize
  · have eq : n.val = 64 := by scalar_tac
    exact ⟨_, ite_eq_left full, by rw [eq]; rfl⟩
  · obtain ⟨shifted, mask, ex, em, vm⟩ := mask_correct n (by scalar_tac)
    exact ⟨mask, by rw [ite_eq_right full, ex, bind_ok, em], vm⟩

private theorem tree_width (p : SLH.Params) :
    us p.h - us p.h' = Result.ok (us (p.h - p.h')) := by
  obtain ⟨x, step, val, _⟩ := spec_ok_exists (Usize.sub_spec
    (x := us p.h) (y := us p.h') (by simp; cases p <;> decide))
  rw [step]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [val, us_h, us_hp]
  cases p <;> rfl

/-- FIPS 205 Algorithms 19 and 20. The FORS digest is a byte prefix, while the
tree and leaf indices are the low bits of the remaining two big-endian fields. -/
theorem split_digest_correct (p : SLH.Params) (d : Aeneas.Std.Array U8 (us p.m)) :
    ∃ (md : Slice U8) (tree : U64) (leaf : U32),
      slhdsa.split_digest (us p.h) (us p.h') (us p.a) (us p.k) (Array.to_slice d) =
        Result.ok (md, tree, leaf) ∧
      sliceBytes md = (SLH.splitDigest p (arrayBytes d)).md ∧
      tree.val = (SLH.splitDigest p (arrayBytes d)).idxTree ∧
      leaf.val = (SLH.splitDigest p (arrayBytes d)).idxLeaf := by
  have digits : us p.k * us p.a = Result.ok (us (p.k * p.a)) :=
    mul_eq _ _ _ (by cases p <;> rfl)
  let mid := us (p.mdBytes + p.treeBytes)
  have treeEnd : us p.mdBytes + us p.treeBytes = Result.ok mid :=
    add_eq _ _ _ (by cases p <;> rfl)
  have leafEnd : mid + us p.leafBytes = Result.ok (us p.m) :=
    add_eq _ _ _ (by cases p <;> rfl)
  have mdLen : core.num.Usize.div_ceil (us (p.k * p.a)) 8#usize = Result.ok (us p.mdBytes) :=
    by cases p <;> rfl
  have treeLen : core.num.Usize.div_ceil (us (p.h - p.h')) 8#usize = Result.ok (us p.treeBytes) :=
    by cases p <;> rfl
  have leafLen : core.num.Usize.div_ceil (us p.h') 8#usize = Result.ok (us p.leafBytes) :=
    by cases p <;> rfl
  obtain ⟨md, mdStep, hmd⟩ := md_prefix d (us p.mdBytes) (by simp; cases p <;> decide)
  have le : mid ≤ us p.m := by cases p <;> decide
  obtain ⟨ts, treeStep, hts, tsLen⟩ := subarray d (us p.mdBytes) mid (by cases p <;> decide) le
  obtain ⟨ls, leafStep, hls, lsLen⟩ := subarray d mid (us p.m) le le_rfl
  obtain ⟨t, tStep, ht⟩ := to_int_u64_correct ts (by rw [tsLen]; cases p <;> decide)
  obtain ⟨l, lStep, hl⟩ := to_int_u64_correct ls (by rw [lsLen]; cases p <;> decide)
  obtain ⟨tm, treeMask, vtm⟩ := tree_mask_correct (us (p.h - p.h')) (by cases p <;> decide)
  obtain ⟨x, lm, leafShift, leafMask, vlm⟩ := mask_correct (us p.h') (by simp; cases p <;> decide)
  simp only [slhdsa.split_digest, digits, tree_width, treeEnd, leafEnd, mdLen, treeLen, leafLen,
    bind_ok, treeMask, leafShift, leafMask, mdStep, treeStep, leafStep, tStep, lStep, lift]
  rw [us_mdBytes] at hmd hts
  have hmid : mid.val = p.mdBytes + p.treeBytes := by cases p <;> rfl
  rw [hmid] at hts hls
  rw [us_m] at hls
  refine ⟨_, _, _, rfl, hmd, ?_, ?_⟩
  · have width : (us (p.h - p.h')).val = p.h - p.h' := by cases p <;> rfl
    rw [UScalar.val_and, ht, hts, vtm, width, Nat.and_two_pow_sub_one_eq_mod]
    rfl
  · rw [UScalar.cast_val_eq, UScalar.val_and, hl, hls, vlm, us_hp, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos p.h'))
      (Nat.pow_le_pow_right (by decide) (by cases p <;> decide : p.h' ≤ 32)))

end Fast
