import Digits
import Arithmetic
import Sizes

/-! Message and checksum digits for WOTS+ in all SLH-DSA parameter sets (FIPS 205 Algorithm 8). -/

open Aeneas Aeneas.Std fast_slh
namespace Fast

private theorem checksum_bytes (i : U32) :
    arrayBytes (core.num.U16.to_be_bytes (UScalar.cast .U16 i)) = SLH.toByte i.val 2 := by
  apply ByteArray.ext
  simp only [SLH.toByte, ByteArray.push, arrayBytes, core.num.U16.to_be_bytes, Array.from_val]
  rw [show U16.bv (UScalar.cast .U16 i) = i.bv.setWidth 16 from rfl]
  simp [BitVec.toBEBytes, BitVec.toLEBytes, ← UInt8.toNat_inj, BitVec.toNat_ushiftRight,
    BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  omega

private theorem checksum_loop (s : Slice U32) (valid : ∀ d ∈ s.val, d.val ≤ 15)
    (k : Nat) (csum : U32) (bound : csum.val + (s.length - k) * 15 ≤ 960) :
    ∃ t, wots.wots_message_digits_loop ⟨s,k⟩ csum = Result.ok t ∧
      t.val = (s.val.drop k).foldl (fun z d => z + (15 - d.val)) csum.val ∧ t.val ≤ 960 := by
  by_cases hk : k < s.length
  · have hd : s.val[k].val ≤ 15 := valid _ (List.getElem_mem _)
    obtain ⟨d, ed, vd, _⟩ := spec_ok_exists (U32.sub_spec (x:=15#u32) (y:=s[k]) hd)
    simp at vd
    obtain ⟨c, ec, vc⟩ := spec_ok_exists (U32.add_spec (x:=csum) (y:=d) (by scalar_tac))
    obtain ⟨t, eq, vt, ht⟩ := checksum_loop s valid (k+1) c (by omega)
    refine ⟨t, ?_, ?_, ht⟩
    · have w : UScalar.cast .U32 params.W - 1#u32 = Result.ok 15#u32 := by
        rw [show UScalar.cast .U32 params.W = 16#u32 by unfold params.W; scalar_tac]
        rfl'
      rw [wots.wots_message_digits_loop, loop.eq_def]
      conv =>
        lhs; arg 1
        simp [wots.wots_message_digits_loop.body, core.slice.iter.IteratorSliceIter.next, hk, lift, w]
      erw [ed, bind_ok, ec, bind_ok]
      rw [bind_ok]
      exact eq
    · rw [vt, List.drop_eq_getElem_cons (show k < s.val.length from hk), List.foldl_cons, vc, vd]
      rfl
  · refine ⟨csum, ?_, ?_, by omega⟩
    · rw [wots.wots_message_digits_loop, loop.eq_def]
      simp [wots.wots_message_digits_loop.body, core.slice.iter.IteratorSliceIter.next, hk]
    · rw [List.drop_eq_nil_of_le (show s.val.length ≤ k from Nat.le_of_not_lt hk)]
      rfl
termination_by s.length-k
decreasing_by omega

/-- The first mutable view writes the message digits and preserves the remaining cells. -/
private theorem first_part {n : Usize} (a : Aeneas.Std.Array U32 n) (i : Usize) (h : i.val ≤ n.val) :
    ∃ s back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U32)) a ⟨i⟩ = Result.ok (s,back) ∧
      s.length = i.val ∧ ∀ t : Slice U32, t.length = i.val →
        (back t).val = t.val ++ a.val.drop i.val := by
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, h,
    List.slice]
  intro t ht
  simp [List.setSlice!, ht, Nat.min_eq_left h, List.take_of_length_le ht.le]

private theorem read_first {n : Usize} (a : Aeneas.Std.Array U32 n) (i : Usize) (h : i.val ≤ n.val)
    (s : Slice U32) (same : a.val.take i.val = s.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U32)) a
      ⟨i⟩ = Result.ok s := by
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index, h,
    List.slice, same]

private theorem last_part {n : Usize} (a : Aeneas.Std.Array U32 n) (i : Usize) (h : i.val ≤ n.val) :
    ∃ s back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice U32)) a ⟨i⟩ = Result.ok (s,back) ∧
      s.length = n.val - i.val ∧ ∀ t : Slice U32, t.length = n.val - i.val →
        (back t).val = a.val.take i.val ++ t.val := by
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFromUsizeSlice, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, h,
    Slice.drop]
  intro t ht
  simp [List.setSlice!, ht, Nat.add_sub_of_le h, List.take_of_length_le ht.le]

private theorem checksum {n : Nat} (s : Slice U32) (digits : Vector (Fin 16) n) (hn : n ≤ 64)
    (eq : s.val.map UScalar.val = digits.toList.map Fin.val) :
    ∃ t i, wots.wots_message_digits_loop ⟨s,0⟩ 0#u32 = Result.ok t ∧
      t <<< 4#i32 = Result.ok i ∧
      i.val = (digits.foldl (fun z d => z + (15 - d.val)) 0) <<< 4 := by
  have len : s.length = n := by simpa using congrArg List.length eq
  have valid : ∀ d ∈ s.val, d.val ≤ 15 := by
    intro d hd
    have hm := List.mem_map_of_mem (f := UScalar.val) hd
    rw [eq] at hm
    obtain ⟨f, _, hf⟩ := List.mem_map.mp hm
    rw [← hf]
    exact Nat.le_of_lt_succ f.isLt
  obtain ⟨t, et, vt, bound⟩ := checksum_loop s valid 0 0#u32 (by simp [len]; omega)
  obtain ⟨i, ei, vi, _⟩ := spec_ok_exists (U32.ShiftLeft_IScalar_spec t 4#i32 (by decide) (by decide))
  refine ⟨t, i, et, ei, ?_⟩
  have tsum : t.val = digits.foldl (fun z d => z + (15 - d.val)) 0 := by
    have sums := congrArg (List.foldl (fun (z d : Nat) => z + (15-d)) 0) eq
    simp only [List.foldl_map, Vector.foldl_toList] at sums
    rw [vt, ← sums, List.drop_zero]
    rfl
  rw [← tsum, vi, U32.size_eq, Nat.mod_eq_of_lt]
  · rfl
  · simp [Nat.shiftLeft_eq]; omega

theorem wots_message_digits_correct (p : SLH.Params) (msg : Aeneas.Std.Array U8 (us p.n)) :
    ∃ result : Aeneas.Std.Array U32 (us p.len),
      wots.wots_message_digits (us p.len) msg = Result.ok result ∧
      result.val.map UScalar.val = (SLH.wotsDigits p (arrayBytes msg)).toList.map Fin.val := by
  have len1 : 2#usize * us p.n = Result.ok (us p.len1) :=
    mul_eq _ _ _ (by simp; cases p <;> decide)
  have len : us p.len1 + params.LEN2 = Result.ok (us p.len) :=
    add_eq _ _ _ (by unfold params.LEN2; simp; rfl)
  have le : (us p.len1).val ≤ (us p.len).val := by simp; cases p <;> decide
  have checkLen : p.len - p.len1 = 3 := by cases p <;> decide
  obtain ⟨s, back, first, ls, write_first⟩ :=
    first_part (Array.repeat (us p.len) 0#u32) (us p.len1) le
  obtain ⟨ds, eds, lds, vds⟩ := base2b_correct (Array.to_slice msg) 4#usize s (by scalar_tac)
    (by rw [ls]; simp; cases p <;> decide)
  rw [ls, us_len1, sliceBytes_to_slice] at vds
  rw [ls] at lds
  have same : (back ds).val.take (us p.len1).val = ds.val := by
    rw [write_first ds lds, ← show ds.val.length = (us p.len1).val from lds, List.take_left]
  have read := read_first (back ds) (us p.len1) le ds same
  simp at read
  obtain ⟨t, i, et, ei, vi⟩ := checksum ds (SLH.base2b (arrayBytes msg) 4 p.len1)
    (by cases p <;> decide) vds
  obtain ⟨s', back', last, ls', write_last⟩ := last_part (back ds) (us p.len1) le
  obtain ⟨cs, ecs, lcs, vcs⟩ := base2b_correct
    (Array.to_slice (core.num.U16.to_be_bytes (UScalar.cast .U16 i))) 4#usize s' (by scalar_tac)
    (by rw [ls']; simp [checkLen])
  rw [ls', us_len, us_len1, checkLen, sliceBytes_to_slice, checksum_bytes, vi] at vcs
  refine ⟨back' cs, ?_, ?_⟩
  · simp [wots.wots_message_digits, len1, len, lift, first, eds, read,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, et, ei, last, ecs]
  · rw [write_last cs (lcs.trans ls'), same, List.map_append, vds, vcs]
    erw [← List.map_append, ← Vector.toList_append]
    rfl'

end Fast
