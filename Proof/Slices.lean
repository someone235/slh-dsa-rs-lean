import Common

open Aeneas Aeneas.Std fast_slh

namespace Fast

/-- Reading the range [lo, hi) from a Rust slice has the same layout as ByteArray.extract. -/
theorem sliceBytes_range (s t : Slice U8) (lo hi : Nat)
    (h : t.val = s.val.slice lo hi) :
    sliceBytes t = (sliceBytes s).extract lo hi := by
  apply ByteArray.ext
  apply _root_.Array.toList_inj.mp
  simp [sliceBytes, h, List.slice, ByteArray.data_extract, List.map_take, List.map_drop]

theorem index_range (s : Slice U8) (lo hi : Usize) (h : lo ≤ hi) (hh : hi.val ≤ s.length) :
    ∃ t, core.slice.index.SliceIndexRangeUsizeSlice.index ⟨lo, hi⟩ s = Result.ok t ∧
      sliceBytes t = (sliceBytes s).extract lo.val hi.val := by
  rw [core.slice.index.SliceIndexRangeUsizeSlice.index, ite_eq_left ⟨h, hh⟩]
  exact ⟨_, rfl, sliceBytes_range s _ _ _ (by simp)⟩

theorem index_to (s : Slice U8) (hi : Usize) (hh : hi.val ≤ s.length) :
    ∃ t, core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨hi⟩ s = Result.ok t ∧
      sliceBytes t = (sliceBytes s).extract 0 hi.val := by
  rw [core.slice.index.SliceIndexRangeToUsizeSlice.index, ite_eq_left hh]
  exact ⟨_, rfl, sliceBytes_range s _ _ _ (by simp)⟩

theorem index_from (s : Slice U8) (lo : Usize) (h : lo.val ≤ s.length) :
    ∃ t, core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨lo⟩ s = Result.ok t ∧
      sliceBytes t = (sliceBytes s).extract lo.val s.length := by
  rw [core.slice.index.SliceIndexRangeFromUsizeSlice.index, ite_eq_left h]
  exact ⟨_, rfl, sliceBytes_range s _ _ _ (by simp [List.slice, Slice.length])⟩

theorem copy_into {n : Usize} (a : Aeneas.Std.Array U8 n) (s : Slice U8)
    (h : (sliceBytes s).size = n.val) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 a.to_slice s = Result.ok s ∧
    arrayBytes (a.from_slice s) = sliceBytes s := by
  rw [sliceBytes_size] at h
  constructor
  · rw [core.slice.Slice.copy_from_slice, ite_eq_left (by scalar_tac)]
  · simp only [arrayBytes, sliceBytes, Array.from_slice_val _ _ h]

end Fast
