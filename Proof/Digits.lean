import Common

/-! The 32-bit bit buffer in the extracted implementation of FIPS 205 Algorithm 4. -/

open Aeneas Aeneas.Std fast_slh
namespace Fast

private theorem execute {α : Type} {val : Result α} {P : α → Prop} (h : WP.spec val P) :
    ∃ v, val = Result.ok v ∧ P v := by
  cases val using Result.cases <;> simp_all

private def value (xs : List U8) := xs.foldl (fun t y => 256*t+y.val) 0

private theorem toInt_eq (x : Slice U8) : SLH.toInt (sliceBytes x) = value x.val := by
  simp [SLH.toInt, sliceBytes, List.foldl_map, value]

private theorem value_step (xs : List U8) (i : Nat) (hi : i < xs.length) :
    value (xs.take (i+1)) = 256*value (xs.take i)+xs[i].val := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [value, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem value_take (xs : List U8) (i : Nat) :
    value (xs.take i) = value xs >>> (8*(xs.length-i)) := by
  by_cases h : i < xs.length
  · rw [show 8*(xs.length-i) = 8*(xs.length-(i+1))+8 by omega, Nat.shiftRight_add,
        ← value_take xs (i+1), value_step xs i h, Nat.shiftRight_eq_div_pow]
    change _ = (256 * value (xs.take i) + xs[i].val) / 256
    rw [Nat.mul_add_div (by decide : 256>0), Nat.div_eq_of_lt (show xs[i].val < 256 from xs[i].hBounds),
        Nat.add_zero]
  · simp [List.take_of_length_le (Nat.le_of_not_lt h), Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h)]
termination_by xs.length-i

private structure Buffer (x : Slice U8) (b : Usize) (k : Nat) (idx bits : Usize) (total : U32) : Prop where
  input : idx.val ≤ x.length
  used : b.val * k + bits.val = 8*idx.val
  content : total.val = value (x.val.take idx.val) % 2^32

private theorem from_val (x : U8) : (core.convert.num.FromU32U8.from x).val = x.val := by
  change (x.bv.setWidth 32).toNat = x.val
  rw [BitVec.toNat_setWidth, UScalar.bv_toNat, Nat.mod_eq_of_lt]
  have : x.val < 256 := x.hBounds
  omega

private theorem push (v : Nat) (byte : U8) :
    (((v%2^32) <<< 8) % (2^32) ||| (core.convert.num.FromU32U8.from byte).val) =
      (256*v + byte.val) % 2^32 := by
  have hl : byte.val < 2^8 := byte.hBounds
  rw [from_val, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_comm v _]
  change _ = (2^8*v + byte.val) % 2^32
  rw [Nat.two_pow_add_eq_or_of_lt hl v, Nat.or_mod_two_pow, Nat.mod_eq_of_lt (by omega : byte.val < 2^32)]

private theorem truncated (t n b : Nat) (h : n+b ≤ 32) :
    ((t % 2 ^ 32) >>> n) % 2 ^ b = (t >>> n) % 2 ^ b := by
  simp only [Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self]
  rw [← Nat.pow_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]

private theorem fill (x : Slice U8) (b : Usize) (k : Nat) (hb : b.val ≤ 25)
    (fits : b.val*(k+1) ≤ 8*x.length) (idx bits : Usize) (total : U32)
    (hinv : Buffer x b k idx bits total) (limit : bits.val ≤ b.val+7) :
    ∃ i t v, wots.base_2b_loop0_loop0 x b idx bits total = Result.ok (i,t,v) ∧
      Buffer x b k i t v ∧ b.val ≤ t.val ∧ t.val ≤ b.val +7 := by
  by_cases h : bits.val < b.val
  · have hi : idx.val < x.length := by have := hinv.used; rw [Nat.mul_succ] at fits; omega
    obtain ⟨i, ei, vi⟩ := execute (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
    obtain ⟨t, et, vt⟩ := execute (Usize.add_spec (x := bits) (y := 8#usize) (by scalar_tac))
    obtain ⟨byte, ex, rfl⟩ := execute (Slice.index_usize_spec x idx hi)
    obtain ⟨s, es, vs, _⟩ := execute (U32.ShiftLeft_IScalar_spec total 8#i32 (by decide) (by decide))
    simp at vi vt vs
    let newTotal := s ||| core.convert.num.FromU32U8.from x[idx.val]
    have next : Buffer x b k i t newTotal := by
      constructor
      · omega
      · have := hinv.used; omega
      · dsimp [newTotal]
        rw [UScalar.val_or, vs, U32.size_eq, vi, value_step x.val _ hi, hinv.content]
        exact push (value (x.val.take idx.val)) x[idx.val]
    have lim : t.val ≤ b.val +7 := by omega
    obtain ⟨i',t',v',eq,rest⟩ := fill x b k hb fits i t newTotal next lim
    refine ⟨i', t', v', ?_,rest⟩
    rw [wots.base_2b_loop0_loop0, loop.eq_def]
    conv =>
      lhs; arg 1
      simp [wots.base_2b_loop0_loop0.body, UScalar.lt_equiv, h, es, ex, ei, et, lift]
    rw [bind_ok]
    exact eq
  · refine ⟨idx,bits,total,?_,hinv,Nat.le_of_not_lt h,limit⟩
    rw [wots.base_2b_loop0_loop0, loop.eq_def]
    simp [wots.base_2b_loop0_loop0.body, UScalar.lt_equiv, h]
termination_by x.length - idx.val
decreasing_by scalar_tac

private def digit (x : Slice U8) (b k : Nat) : Nat :=
  (SLH.toInt (sliceBytes x) >>> (8*x.length - b*(k+1))) % 2^b

private theorem outer (x : Slice U8) (b : Usize) (out : Slice U32) (mask : U32)
    (hb : b.val ≤ 25) (fits : b.val * out.length ≤ 8 * x.length) (mask_val : mask.val = 2^b.val - 1)
    (k : Nat) (back : core.slice.iter.IterMut U32 → core.slice.iter.IterMut U32)
    (idx bits : Usize) (total : U32) (buf : Buffer x b k idx bits total) (small : bits.val ≤ 7) :
    ∃ r : core.slice.iter.IterMut U32,
       wots.base_2b_loop0 ⟨out,k⟩ back x b idx bits total mask = .ok (back r) ∧
       r.slice.length = out.length ∧
       ∀ j, k ≤ j → ∀ hj : j < r.slice.length, r.slice.val[j].val = digit x b.val j := by
  by_cases hk : k < out.length
  · obtain ⟨i,t,v,hfill,hinv,low,high⟩ :=
      fill x b k hb ((Nat.mul_le_mul_left b.val hk).trans fits) idx bits total buf (by omega)
    obtain ⟨rest, er, vr,_⟩ := execute (Usize.sub_spec (x:=t) (y:=b) low)
    have small' : rest.val ≤ 7 := by omega
    obtain ⟨shifted, es, vs,_⟩ := execute (U32.ShiftRight_spec v rest (by omega))
    let dst := shifted &&& mask
    have eqdst : dst.val = digit x b.val k := by
      have off : 8*(x.length - i.val) + rest.val = 8*x.length - b.val*(k+1) := by
        rw [Nat.mul_succ]; have := hinv.used; have := hinv.input; omega
      dsimp only [dst]
      rw [UScalar.val_and, mask_val, Nat.and_two_pow_sub_one_eq_mod, vs, hinv.content,
        truncated _ _ _ (by omega), value_take, ← Nat.shiftRight_add, digit, toInt_eq]
      rw [← off]
    have next : Buffer x b (k+1) i rest v := by
      refine ⟨hinv.input, ?_, hinv.content⟩
      rw [Nat.mul_succ]; have := hinv.used; omega
    let back' := fun im : core.slice.iter.IterMut U32 => back { im with slice := im.slice.setAtNat k dst }
    obtain ⟨r, eq, len, ih⟩ := outer x b out mask hb fits mask_val (k+1) back' i rest v next small'
    refine ⟨{r with slice := r.slice.setAtNat k dst}, ?_, (Slice.setAtNat_length ..).trans len, ?_⟩
    · rw [wots.base_2b_loop0,loop.eq_def]
      conv =>
        lhs; arg 1
        simp [wots.base_2b_loop0.body, core.slice.iter.IteratorIterMut.next, hk, hfill, er, es, lift]
      rw [bind_ok]
      exact eq
    · intro j hj hlen
      dsimp only at hlen ⊢
      rw [Slice.setAtNat_length] at hlen
      by_cases same : k=j
      · subst j; rw [Slice.getElem_Nat_setAtNat_eq _ _ _ hlen]; exact eqdst
      · rw [Slice.getElem_Nat_setAtNat_ne _ _ _ _ ⟨same,hlen⟩]; exact ih j (by omega) hlen
  · refine ⟨⟨out,k⟩,?_, rfl,by intro j kj hj; exact (hk (kj.trans_lt hj)).elim⟩
    rw [wots.base_2b_loop0,loop.eq_def]
    simp [wots.base_2b_loop0.body,core.slice.iter.IteratorIterMut.next,hk]
termination_by out.length-k
decreasing_by omega

/-- All FIPS 205 digit widths fit in the 32-bit bit buffer, including up to seven
    unused trailing bits from the final byte read for a digit. -/
theorem base2b_correct (x : Slice U8) (b : Usize) (out : Slice U32)
    (hb : b.val ≤ 25) (fits : b.val * out.length ≤ 8 * x.length) :
    ∃ result, wots.base_2b x b out = Result.ok result ∧
      result.length = out.length ∧
      result.val.map UScalar.val = (SLH.base2b (sliceBytes x) b.val out.length).toList.map Fin.val := by
  obtain ⟨i, ei, vi, _⟩ := execute (U32.ShiftLeft_spec 1#u32 b (by omega))
  have hi : i.val = 2 ^ b.val := by
    rw [vi, U32.size_eq, Nat.shiftLeft_eq]
    simp only [show (1#u32).val = 1 by rfl, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : b.val < 32))
  have lo : (1#u32).val ≤ i.val := by rw [hi]; exact Nat.two_pow_pos _
  obtain ⟨mask, em, vm, _⟩ := execute (U32.sub_spec lo)
  rw [hi] at vm
  have init : Buffer x b 0 0#usize 0#usize 0#u32 := by constructor <;> simp [value]
  obtain ⟨r, eq, len, all⟩ := outer x b out mask hb fits vm 0 (fun im => im) _ _ _ init (by decide)
  refine ⟨r.slice, ?_, len, ?_⟩
  · simp [wots.base_2b, ei, em, core.slice.Slice.iter_mut, eq]
  · apply List.ext_getElem (by simpa using len)
    intro j h₁ h₂
    rw [List.getElem_map,List.getElem_map,Vector.getElem_toList,all j (Nat.zero_le _) _]
    simp [digit, SLH.base2b]

end Fast
