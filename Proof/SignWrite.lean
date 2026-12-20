import SignCommon

open Aeneas Aeneas.Std fast_slh

namespace Fast

/-- A successful mutable range read yields a slice and a function that
writes an equal-length replacement into that range. -/
private theorem set_bytes (a : List U8) (b : Slice U8) (i : Nat)
    (h : i + b.length ≤ a.length) :
    (ByteArray.mk (((a.setSlice! i b.val).map (fun x => UInt8.ofBitVec x.bv)).toArray)) =
      let data := ByteArray.mk ((a.map (fun x => UInt8.ofBitVec x.bv)).toArray)
      data.extract 0 i ++ sliceBytes b ++ data.extract (i + b.length) data.size := by
  apply ByteArray.ext
  apply _root_.Array.toList_inj.mp
  have hb : b.val.length ≤ a.length - i := by change i + b.val.length ≤ _ at h; omega
  simp [List.setSlice!, min_eq_left hb, ByteArray.data_append, ByteArray.data_extract, sliceBytes,
    ByteArray.size, Slice.length, List.map_take, List.map_drop]

theorem slice_mut (s : Slice U8) (lo hi : Usize) (hl : lo.val ≤ hi.val) (hh : hi.val ≤ s.length) :
    ∃ part back,
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨lo, hi⟩ s = .ok (part, back) ∧
      part.length = hi.val - lo.val ∧
      ∀ (b : Slice U8), b.length = part.length →
        sliceBytes (back b) = (sliceBytes s).extract 0 lo.val ++ sliceBytes b ++
          (sliceBytes s).extract hi.val s.length := by
  obtain ⟨⟨part, back⟩, he, _, hp, hz⟩ := spec_ok_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨lo, hi⟩ s
      ((UScalar.le_equiv _ _).mpr hl) hh)
  dsimp only at hp hz
  refine ⟨part, back, he, hp, ?_⟩
  intro b hb
  rw [hz, sliceBytes, Slice.setSlice!_val, set_bytes _ _ _ (by simpa [Slice.length] using
    (show lo.val + b.length ≤ s.length by omega))]
  change _ ++ _ ++ (sliceBytes s).extract (lo.val + b.length) (sliceBytes s).size = _
  rw [show lo.val + b.length = hi.val by omega, sliceBytes_size]
  rfl

theorem array_mut {n : Usize} (a : Buffer n) (lo hi : Usize) (hl : lo.val ≤ hi.val)
    (hh : hi.val ≤ n.val) :
    ∃ part back,
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) a ⟨lo, hi⟩ = .ok (part, back) ∧
      part.length = hi.val - lo.val ∧
      ∀ (b : Slice U8), b.length = part.length →
        arrayBytes (back b) = (arrayBytes a).extract 0 lo.val ++ sliceBytes b ++
          (arrayBytes a).extract hi.val n.val := by
  obtain ⟨⟨part, back⟩, he, _, hp, hz⟩ := spec_ok_exists
    (Array.index_mut_SliceIndexRangeUsizeSlice.step a ⟨lo, hi⟩
      ((UScalar.le_equiv _ _).mpr hl) ((UScalar.le_equiv _ _).mpr hh))
  dsimp only at hp hz
  refine ⟨part, back, he, hp, ?_⟩
  intro b hb
  rw [arrayBytes, hz, set_bytes _ _ _ (by simpa using (show lo.val + b.length ≤ n.val by omega))]
  change _ ++ _ ++ (arrayBytes a).extract (lo.val + b.length) (arrayBytes a).size = _
  rw [show lo.val + b.length = hi.val by omega, arrayBytes_size]
  rfl

theorem array_mut_to {n : Usize} (a : Buffer n) (hi : Usize) (hh : hi.val ≤ n.val) :
    ∃ part back,
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a ⟨hi⟩ = .ok (part, back) ∧
      part.length = hi.val ∧
      ∀ (b : Slice U8), b.length = part.length →
        arrayBytes (back b) = sliceBytes b ++ (arrayBytes a).extract hi.val n.val := by
  obtain ⟨⟨part, back⟩, he, _, hp, hz⟩ := spec_ok_exists
    (Array.index_mut_SliceIndexRangeToUsizeSlice a ⟨hi⟩ ((UScalar.le_equiv _ _).mpr hh))
  dsimp only at hp hz
  refine ⟨part, back, he, hp, ?_⟩
  intro b hb
  rw [arrayBytes, hz, set_bytes _ _ _ (by simpa using (show 0 + b.length ≤ n.val by omega))]
  change (arrayBytes a).extract 0 0 ++ _ ++ (arrayBytes a).extract (0 + b.length)
    (arrayBytes a).size = _
  simp [hp, hb]

theorem array_mut_from {n : Usize} (a : Buffer n) (lo : Usize) (hh : lo.val ≤ n.val) :
    ∃ part back,
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) a ⟨lo⟩ = .ok (part, back) ∧
      part.length = n.val - lo.val ∧
      ∀ (b : Slice U8), b.length = part.length →
        arrayBytes (back b) = (arrayBytes a).extract 0 lo.val ++ sliceBytes b := by
  obtain ⟨⟨part, back⟩, he, _, hp, hz⟩ := spec_ok_exists
    (Array.index_mut_SliceIndexRangeFromUsizeSlice a ⟨lo⟩ ((UScalar.le_equiv _ _).mpr hh))
  dsimp only at hp hz
  refine ⟨part, back, he, hp, ?_⟩
  intro b hb
  rw [arrayBytes, hz, set_bytes _ _ _ (by simpa using (show lo.val + b.length ≤ n.val by omega))]
  change _ ++ _ ++ (arrayBytes a).extract (lo.val + b.length) (arrayBytes a).size = _
  rw [show lo.val + b.length = n.val by omega, arrayBytes_size, ByteArray.extract_same,
    ByteArray.append_empty]
  rfl

theorem copy_bytes (dst src : Slice U8) (h : dst.length = src.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = .ok src := by
  rw [core.slice.Slice.copy_from_slice, ite_eq_left (by scalar_tac)]

theorem prefix_after_write (pre b tail : ByteArray) :
    (pre ++ b ++ tail).extract 0 (pre.size + b.size) = pre ++ b :=
  ByteArray.extract_append_eq_left ByteArray.size_append.symm

theorem write_node {n : Usize} (dst : Slice U8) (lo hi : Usize) (src : Buffer n)
    (hwidth : hi.val = lo.val + n.val) (hbound : hi.val ≤ dst.length) :
    ∃ part back,
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨lo, hi⟩ dst = .ok (part, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 part src.to_slice = .ok src.to_slice ∧
      (back src.to_slice).length = dst.length ∧
      (sliceBytes (back src.to_slice)).extract 0 hi.val =
        (sliceBytes dst).extract 0 lo.val ++ arrayBytes src := by
  obtain ⟨part, back, he, hp, hb⟩ := slice_mut dst lo hi (by omega) hbound
  have hlen : src.to_slice.length = part.length := by rw [hp, hwidth]; simp
  have bv := hb src.to_slice hlen
  simp only [sliceBytes_to_slice] at bv
  refine ⟨part, back, he, copy_bytes _ _ hlen.symm, ?_, ?_⟩
  · have h := congrArg ByteArray.size bv
    simp only [ByteArray.size_append, ByteArray.size_extract, arrayBytes_size, sliceBytes_size,
      Nat.sub_zero] at h
    omega
  · rw [bv, ByteArray.extract_append_eq_left (by
      simp only [ByteArray.size_append, ByteArray.size_extract, arrayBytes_size, sliceBytes_size,
        Nat.sub_zero]
      omega)]

theorem slice_mut_to (s : Slice U8) (hi : Usize) (h : hi.val ≤ s.length) :
    ∃ part back, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut ⟨hi⟩ s = .ok (part, back) ∧
      part.length = hi.val ∧
      ∀ b : Slice U8, b.length = part.length →
        sliceBytes (back b) = sliceBytes b ++ (sliceBytes s).extract hi.val s.length := by
  obtain ⟨⟨part, back⟩, he, _, hp, hz⟩ := spec_ok_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨hi⟩ s h)
  dsimp only at hp hz
  refine ⟨part, back, he, hp, ?_⟩
  intro b hb
  rw [sliceBytes, hz, set_bytes _ _ _ (by change 0 + b.length ≤ s.length; omega)]
  change (sliceBytes s).extract 0 0 ++ _ ++ (sliceBytes s).extract (0 + b.length)
    (sliceBytes s).size = _
  simp [hp, hb]

end Fast
