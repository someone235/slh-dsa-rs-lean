import Common

/-! FIPS 205 Table 3. The SHA2 suites keep the least significant bytes
of the layer, tree and type, then the final three address words. -/

open Aeneas Aeneas.Std fast_slh

namespace Fast

private theorem index_ok (a : Aeneas.Std.Array U8 32#usize) (i : Usize) (hi : i.val < 32) :
    a.index_usize i = .ok (a.val[i.val]'(by rw [Array.property]; exact hi)) := by
  have h := Array.index_usize_spec a i (by simpa using hi)
  cases hidx : a.index_usize i <;> simp_all

private theorem encoded_byte (a : Aeneas.Std.Array U8 32#usize) (i : Nat) (hi : i < a.val.length) :
    UInt8.ofBitVec (a.val[i]'hi).bv = (arrayBytes a).data.toList[i]! := by
  simp only [arrayBytes, List.toList_toArray]
  rw [getElem!_pos _ i (by simpa using hi), List.getElem_map]

theorem compress_correct (a : Aeneas.Std.Array U8 32#usize) (pos : SLH.TreeAddress)
    (addr : SLH.Address) (ha : arrayBytes a = addr.encode pos) :
    ∃ b, compress.compress a = .ok b ∧ arrayBytes b = addr.compressed pos := by
  simp (disch := decide) only [compress.compress, index_ok, bind_ok]
  refine ⟨_, rfl, ?_⟩
  apply ByteArray.ext
  apply _root_.Array.toList_inj.mp
  rw [arrayBytes, List.toList_toArray, Array.make_val]
  simp only [List.map_cons, List.map_nil, encoded_byte, ha]
  simp only [SLH.Address.encode, SLH.Address.compressed, ByteArray.toList_data_append,
    SLH.toByte, ByteArray.data_push, _root_.Array.toList_push]
  simp

end Fast
