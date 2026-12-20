import Common

open Aeneas Aeneas.Std fast_slh fast_slh.quantaegis_core.ct

namespace Fast

private theorem accumulate_zero (x y acc : U8) :
    acc ||| (x ^^^ y) = 0#u8 ↔ acc = 0#u8 ∧ x = y := by
  simp only [U8.eq_equiv_bv_eq, UScalar.bv_or, UScalar.bv_xor]
  change (acc.bv ||| (x.bv ^^^ y.bv)) = 0#8 ↔ acc.bv = 0#8 ∧ x.bv = y.bv
  rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]

private theorem advance (a b : Slice U8) (i : Nat) (acc : U8)
    (ha : i < a.val.length) (hb : i < b.val.length) :
    ct_eq_slice_loop ⟨⟨a, i⟩, ⟨b, i⟩⟩ acc =
      ct_eq_slice_loop ⟨⟨a, i+1⟩, ⟨b, i+1⟩⟩ (acc ||| (a.val[i] ^^^ b.val[i])) := by
  rw [ct_eq_slice_loop, loop.eq_def, ct_eq_slice_loop]
  simp [ct_eq_slice_loop.body, core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.IteratorSliceIter.next, ha, hb, lift]
  rfl

/-- The final accumulator vanishes iff the incoming accumulator is zero and
the unvisited suffixes agree. The loop terminates even on unequal inputs. -/
private theorem loop_correct (a b : Slice U8) (len : a.val.length = b.val.length)
    (i : Nat) (acc : U8) :
    ∃ result, ct_eq_slice_loop ⟨⟨a, i⟩, ⟨b, i⟩⟩ acc = Result.ok result ∧
      (result = 0#u8 ↔ acc = 0#u8 ∧ a.val.drop i = b.val.drop i) := by
  by_cases ha : i < a.val.length
  · have hb : i < b.val.length := len ▸ ha
    rw [advance _ _ _ _ ha hb]
    obtain ⟨result, h, zero⟩ := loop_correct a b len (i + 1) (acc ||| (a.val[i] ^^^ b.val[i]))
    refine ⟨result, h, ?_⟩
    rw [zero, accumulate_zero, List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb,
      List.cons.injEq, and_assoc]
  · refine ⟨acc, ?_, ?_⟩
    · rw [ct_eq_slice_loop, loop.eq_def]
      simp [ct_eq_slice_loop.body, core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        core.slice.iter.IteratorSliceIter.next, ha]
    · simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt ha),
        List.drop_eq_nil_of_le (show b.val.length ≤ i by omega)]
termination_by a.val.length - i

/-- Negating Choice.from_u8_nonzero and converting to Bool tests for zero.
For a nonzero byte, the top bit is set in the byte or in its wrapping negation. -/
private theorem is_zero (black : ∀ x : U8, core.intrinsics.black_box x = Result.ok x) (acc : U8) :
    (do let v ← Choice.from_u8_nonzero acc
        let c ← Choice.Insts.CoreOpsBitNotChoice.not v
        Choice.into_bool c) = Result.ok (acc == 0#u8) := by
  have shr (x : U8) : (x >>> 7#i32 : Result U8) = .ok ⟨x.bv.ushiftRight 7⟩ := by rfl
  simp [Choice.from_u8_nonzero, Choice.Insts.CoreOpsBitNotChoice.not, Choice.into_bool,
    Choice.unwrap_u8, core.num.U8.wrapping_neg, lift, shr, core.hint.black_box, black]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq, U8.eq_equiv_bv_eq]
  change (1#8 ^^^ ((acc.bv ||| -acc.bv) >>> 7)) = 1#8 ↔ acc.bv = 0#8
  have cancel (v : BitVec 8) : 1#8 ^^^ v = 1#8 ↔ v = 0#8 := by
    simpa using (BitVec.xor_right_inj (x := v) (y := 0#8) 1#8)
  rw [cancel, BitVec.ushiftRight_or_distrib, BitVec.or_eq_zero_iff]
  simp only [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_neg]
  omega

/-- The extracted final comparison in verify_raw agrees with byte equality for
arrays of every length, assuming the Rust black_box intrinsic is an identity. -/
theorem ct_eq_slice_correct (black : ∀ x : U8, core.intrinsics.black_box x = Result.ok x)
    {n : Usize} (a b : Aeneas.Std.Array U8 n) :
    (do let c ← ct_eq_slice (Array.to_slice a) (Array.to_slice b)
        Choice.into_bool c) = Result.ok (arrayBytes a == arrayBytes b) := by
  obtain ⟨r, loop_eq, zero⟩ := loop_correct a.to_slice b.to_slice (by simp) 0 0#u8
  have len : a.to_slice.len = b.to_slice.len := by scalar_tac
  simp [ct_eq_slice, len, core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default, loop_eq]
  rw [is_zero black]
  congr 1
  apply Bool.eq_iff_iff.mpr
  have inj : Function.Injective (fun b : U8 => UInt8.ofBitVec b.bv) := by
    intro x y eq
    exact U8.bv_eq_imp_eq _ _ (congrArg UInt8.toBitVec eq)
  simpa [arrayBytes, ByteArray.ext_iff, (List.map_injective_iff.mpr inj).eq_iff] using zero

end Fast
