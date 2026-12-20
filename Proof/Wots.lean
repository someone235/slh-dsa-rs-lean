import Streaming
import Arithmetic
import Slices
import Address
import Sizes
import WotsDigits

/-! WOTS+ verification for the twelve parameter sets, FIPS 205 Algorithms 5 and 8. -/

open Aeneas Aeneas.Std fast_slh

namespace Fast

private abbrev WotsNode (p : SLH.Params) := Aeneas.Std.Array U8 (us p.n)

theorem hash_address (a : address.Adrs) (pos : SLH.TreeAddress)
    (kp c h : Nat) (j : U32) (ha : arrayBytes a.bytes = (SLH.Address.wotsHash kp c h).encode pos) :
    ∃ b, a.set_hash_address j = .ok b ∧
      arrayBytes b.bytes = (SLH.Address.wotsHash kp c j.val).encode pos := by
  obtain ⟨b, hb, bv⟩ := set_hash_address_correct a j
  refine ⟨b, hb, ?_⟩
  simp only [bv, ha, SLH.Address.encode, SLH.Address.words]
  rw [ByteArray.extract_append_eq_left (by simp)]

theorem chain_address (a : address.Adrs) (pos : SLH.TreeAddress)
    (kp c h : Nat) (j : U32) (ha : arrayBytes a.bytes = (SLH.Address.wotsHash kp c h).encode pos) :
    ∃ b, a.set_chain_address j = .ok b ∧
      arrayBytes b.bytes = (SLH.Address.wotsHash kp j.val h).encode pos := by
  obtain ⟨b, hb, bv⟩ := set_chain_address_correct a j
  refine ⟨b, hb, ?_⟩
  simp only [bv, ha, SLH.Address.encode, SLH.Address.words]
  rw [ByteArray.extract_append_eq_right (i := 28) (by simp) (by simp), ByteArray.append_assoc
    (b := SLH.toByte c 4), ByteArray.extract_append_eq_left (by simp)]

/-- The accumulator is the chain after i steps. Only the last word of ADRS
can change, including when the chain is empty. -/
private theorem chain_loop_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (seed : WotsNode p) (pos : SLH.TreeAddress) (kp c : Nat) (input : ByteArray) (start steps : Nat)
    (r : core.ops.range.Range U32) (a : address.Adrs) (tmp : WotsNode p) (i h : Nat)
    (hi : i ≤ steps) (hr : r.start.val = start + i) (he : r.end.val = start + steps)
    (ha : arrayBytes a.bytes = (SLH.Address.wotsHash kp c h).encode pos)
    (ht : arrayBytes tmp = SLH.chain p suite input start i (arrayBytes seed) pos kp c) :
    ∃ out b, wots.chain_loop (sha2 suite) r seed a tmp = Result.ok (out, b) ∧
      arrayBytes out = SLH.chain p suite input start steps (arrayBytes seed) pos kp c ∧
      ∃ h', arrayBytes b.bytes = (SLH.Address.wotsHash kp c h').encode pos := by
  by_cases cond : i < steps
  · obtain ⟨⟨o, r'⟩, hn, ho, hr', he'⟩ := spec_ok_exists
      (core.iter.range.IteratorRange.next_U32_some_spec r (by omega))
    subst o
    obtain ⟨b, hb, bv⟩ := hash_address a pos kp c h r.start ha
    obtain ⟨v, hv, vv⟩ := hash_f_correct p (us_n p) suite hx seed tmp b pos _ bv
    rw [ht, hr] at vv
    have hnext : arrayBytes v =
        SLH.chain p suite input start (i+1) (arrayBytes seed) pos kp c := by
      rw [SLH.chain]
      exact vv
    obtain ⟨out, last, hloop, hout, hl⟩ := chain_loop_correct p suite hx seed pos kp c input
      start steps r' b v (i+1) r.start.val cond (by omega) (by rw [he', he]) bv hnext
    refine ⟨out, last, ?_, hout, hl⟩
    have hbody : wots.chain_loop.body (sha2 suite) seed r a tmp = .ok (.cont (r', b, v)) := by
      simp only [wots.chain_loop.body, hn, bind_ok, uncurry_apply_pair, hb, hv]
    rw [wots.chain_loop, loop]
    simp only [hbody, bind_ok]
    exact hloop
  · obtain ⟨⟨o, r'⟩, hn, ho, _⟩ := spec_ok_exists
      (core.iter.range.IteratorRange.next_U32_none_spec r (by omega))
    subst o
    refine ⟨tmp, a, ?_, by rw [← show i = steps by omega]; exact ht, h, ha⟩
    have hbody : wots.chain_loop.body (sha2 suite) seed r a tmp = .ok (.done (tmp, a)) := by
      rw [wots.chain_loop.body, hn, bind_ok]
      rfl
    rw [wots.chain_loop, loop]
    simp only [hbody, bind_ok]
termination_by steps - i

theorem chain_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (x seed : WotsNode p) (start steps : U32) (a : address.Adrs) (pos : SLH.TreeAddress)
    (kp c h : Nat) (hs : start.val + steps.val < 16)
    (ha : arrayBytes a.bytes = (SLH.Address.wotsHash kp c h).encode pos) :
    ∃ out b, wots.chain (sha2 suite) x start steps seed a = Result.ok (out, b) ∧
      arrayBytes out = SLH.chain p suite (arrayBytes x) start.val steps.val
        (arrayBytes seed) pos kp c ∧
      ∃ h', arrayBytes b.bytes = (SLH.Address.wotsHash kp c h').encode pos := by
  obtain ⟨stop, he, hv⟩ := spec_ok_exists (U32.add_spec (x := start) (y := steps) (by scalar_tac))
  rw [wots.chain, he, bind_ok]
  exact chain_loop_correct p suite hx seed pos kp c (arrayBytes x) start.val steps.val
    ⟨start, stop⟩ a x 0 h (by omega) rfl hv ha rfl

theorem wots_pk_address (a : address.Adrs) (pos : SLH.TreeAddress) (idx : U32)
    (ha : arrayBytes a.bytes = (SLH.Address.wotsHash idx.val 0 0).encode pos) :
    ∃ kp b c, a.get_key_pair_address = .ok kp ∧
      a.set_type_and_clear address.WOTS_PK = .ok b ∧ b.set_key_pair_address kp = .ok c ∧
      arrayBytes c.bytes = (SLH.Address.wotsPk idx.val).encode pos := by
  obtain ⟨kp, hk, kv⟩ := get_key_pair_address_correct a
  obtain ⟨b, hb, bv⟩ := set_type_and_clear_correct a address.WOTS_PK
  obtain ⟨c, hc, cv⟩ := set_key_pair_address_correct b kp
  refine ⟨kp, b, c, hk, hb, hc, ?_⟩
  rw [cv, bv, ByteArray.extract_append_eq_left (by simp)]
  have tail (u : ByteArray) (hu : u.size = 20) :
      (u ++ SLH.toByte 0 12).extract 24 32 = SLH.toByte 0 4 ++ SLH.toByte 0 4 := by
    calc
      _ = (SLH.toByte 0 12).extract 4 12 :=
          ByteArray.extract_append_size_add' (k := 20) (i := 4) (j := 12) hu.symm
      _ = _ := by rfl
  rw [tail _ (by simp), kv, ha]
  simp only [SLH.Address.encode, SLH.Address.words]
  have field (u v : ByteArray) (hu : u.size = 20) :
      (u ++ (SLH.toByte idx.val 4 ++ v)).extract 20 24 = SLH.toByte idx.val 4 := by
    calc
      _ = (SLH.toByte idx.val 4 ++ v).extract 0 4 :=
          ByteArray.extract_append_size_add' (k := 20) (i := 0) (j := 4) hu.symm
      _ = _ := ByteArray.extract_append_eq_left (by simp)
  rw [ByteArray.append_assoc (b := SLH.toByte 0 4) (c := SLH.toByte 0 4),
    ByteArray.append_assoc (b := SLH.toByte idx.val 4), field _ _ (by simp),
    ByteArray.append_assoc (b := SLH.toByte 0 4), ByteArray.extract_append_eq_left (by simp),
    address.WOTS_PK, ← ByteArray.append_assoc]
  rfl

abbrev WotsDigits (p : SLH.Params) := Vector (Fin SLH.Params.w) p.len

private abbrev Enumerated := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)

def digitIter (ds : Slice U32) (i : Usize) : Enumerated :=
  { iter := ⟨ds, i.val⟩, count := i }

theorem digit_next (ds : Slice U32) (i j : Usize)
    (hi : i.val < ds.val.length) (hj : (i + 1#usize : Result Usize) = .ok j)
    (hval : j.val = i.val + 1) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter U32) (digitIter ds i) =
      Result.ok (some (i, ds.val[i.val]), digitIter ds j) := by
  simp only [digitIter, core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next,
    Slice.len_val, Slice.length, hi, ↓reduceDIte, bind_ok, hj, hval]
  rfl

theorem digit_done (ds : Slice U32) (i : Usize) (hi : ¬ i.val < ds.val.length) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter U32) (digitIter ds i) =
      Result.ok (none, digitIter ds i) := by
  simp only [digitIter, core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next,
    Slice.len_val, Slice.length, hi, ↓reduceDIte, bind_ok]
  rfl

local instance : Inhabited (Fin SLH.Params.w) := ⟨⟨0, by decide⟩⟩

theorem digit_value (p : SLH.Params) (ds : Slice U32) (digits : WotsDigits p)
    (hd : ds.val.map UScalar.val = digits.toList.map Fin.val)
    (i : Nat) (hi : i < ds.val.length) (hi' : i < p.len) :
    ds.val[i].val = digits[i]!.val := by
  have h : (ds.val.map UScalar.val)[i]? = (digits.toList.map Fin.val)[i]? :=
    congrArg (fun xs => xs[i]?) hd
  simpa [List.getElem?_eq_getElem, hi, hi', getElem!_pos] using h

/-- At the beginning of round k, the chain for digit d has taken k - d
steps from the signature element. Subtraction saturates at zero. -/
private def atRound (p : SLH.Params) (suite : SLH.Suite) (sig : Slice U8) (seed : WotsNode p)
    (pos : SLH.TreeAddress) (kp : Nat) (digits : WotsDigits p) (k i : Nat) : ByteArray :=
  let d := digits[i]!.val
  SLH.chain p suite (SLH.blockAt (sliceBytes sig) p.n i)
    d (k - d) (arrayBytes seed) pos kp i

private def endpoint (p : SLH.Params) (suite : SLH.Suite) (sig : Slice U8) (seed : WotsNode p)
    (pos : SLH.TreeAddress) (kp : Nat) (digits : WotsDigits p) (i : Nat) : ByteArray :=
  atRound p suite sig seed pos kp digits 15 i

private theorem round_step (p : SLH.Params) (suite : SLH.Suite) (sig : Slice U8) (seed : WotsNode p)
    (pos : SLH.TreeAddress) (kp : Nat) (digits : WotsDigits p) (k i : Nat) :
    atRound p suite sig seed pos kp digits (k + 1) i =
      if k < digits[i]!.val then atRound p suite sig seed pos kp digits k i
      else suite.f p (arrayBytes seed) pos (.wotsHash kp i k)
        (atRound p suite sig seed pos kp digits k i) := by
  unfold atRound
  dsimp only
  split
  · rw [show k + 1 - digits[i]!.val = k - digits[i]!.val by omega]
  · rw [show k + 1 - digits[i]!.val = k - digits[i]!.val + 1 by omega, SLH.chain,
      Nat.add_sub_of_le (by omega : digits[i]!.val ≤ k)]

theorem get_digit (p : SLH.Params) (ds : Aeneas.Std.Array U32 (us p.len))
    (digits : WotsDigits p) (hd : ds.to_slice.val.map UScalar.val = digits.toList.map Fin.val)
    (i : Usize) (hi : i.val < (us p.len).val) :
    ∃ d, ds.index_usize i = .ok d ∧ d.val = digits[i.val]!.val := by
  obtain ⟨d, hget, bd⟩ := spec_ok_exists (Array.index_usize_spec ds i (by simpa using hi))
  rw [us_len] at hi
  have hin : i.val < ds.to_slice.val.length := by simpa
  refine ⟨d, hget, ?_⟩
  rw [show d = ds.to_slice.val[i.val] by
    rw [bd]; exact List.getElem_of_eq (Array.val_to_slice ds).symm _]
  exact digit_value p ds.to_slice digits hd _ hin hi

theorem chain_index (p : SLH.Params) (a : address.Adrs) (pos : SLH.TreeAddress)
    (kp : Nat) (ha : arrayBytes a.bytes = (SLH.Address.wotsHash kp 0 0).encode pos)
    (i : Usize) (hi : i.val < (us p.len).val) :
    ∃ b, a.set_chain_address (UScalar.cast .U32 i) = .ok b ∧
      arrayBytes b.bytes = (SLH.Address.wotsHash kp i.val 0).encode pos := by
  have lengthBound : p.len ≤ 67 := by cases p <;> decide
  rw [us_len] at hi
  obtain ⟨b, hb, bv⟩ := chain_address a pos kp 0 0 (UScalar.cast .U32 i) ha
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp; omega)] at bv
  exact ⟨b, hb, bv⟩

private theorem signature_block_correct (p : SLH.Params) (sig : Slice U8)
    (hs : (sliceBytes sig).size = p.wotsBytes) (i : Usize) (hi : i.val < (us p.len).val) :
    ∃ out, wots.signature_block (us p.n) sig i = .ok out ∧
      arrayBytes out = SLH.blockAt (sliceBytes sig) p.n i.val := by
  rw [us_len] at hi
  have lengthBound : p.len ≤ 67 := by cases p <;> decide
  obtain ⟨j, hj, hjv⟩ := spec_ok_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  change j.val = i.val + 1 at hjv
  have bound : p.wotsBytes ≤ Usize.max := by
    rw [← us_wotsBytes p]
    scalar_tac
  have below : i.val * p.n ≤ j.val * p.n := Nat.mul_le_mul_right _ (by omega)
  have above : j.val * p.n ≤ p.wotsBytes := Nat.mul_le_mul_right p.n (show j.val ≤ p.len by omega)
  obtain ⟨lo, hl, lv⟩ := spec_ok_exists (Usize.mul_spec (x := i) (y := us p.n)
    (by rw [us_n]; exact below.trans (above.trans bound)))
  obtain ⟨up, hu, uv⟩ := spec_ok_exists (Usize.mul_spec (x := j) (y := us p.n)
    (by rw [us_n]; exact above.trans bound))
  rw [us_n] at lv uv
  obtain ⟨s, hidx, sv⟩ := index_range sig lo up (by rw [UScalar.le_equiv, lv, uv]; exact below)
    (by rw [← sliceBytes_size, hs, uv]; exact above)
  have sz : (sliceBytes s).size = (us p.n).val := by
    rw [sv, ByteArray.size_extract, hs, us_n, uv, lv, Nat.min_eq_left above, hjv,
      Nat.succ_mul, Nat.add_sub_cancel_left]
  obtain ⟨hcopy, cv⟩ := copy_into (Array.repeat (us p.n) 0#u8) s sz
  rw [sv, lv, uv, hjv] at cv
  refine ⟨_, ?_, cv⟩
  simp only [wots.signature_block, Array.to_slice_mut, lift, bind_ok, uncurry_apply_pair,
    hl, hj, hu, Slice.index_SliceIndexRangeUsizeSliceInst, hidx, hcopy]

/-- Each task completes one signature element's chain independently. -/
private theorem endpoint_step (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (sig : Slice U8) (seed : WotsNode p) (pos : SLH.TreeAddress) (kp : Nat)
    (ds : Aeneas.Std.Array U32 (us p.len)) (digits : WotsDigits p)
    (hd : ds.to_slice.val.map UScalar.val = digits.toList.map Fin.val)
    (hs : (sliceBytes sig).size = p.wotsBytes)
    (a : address.Adrs) (ha : arrayBytes a.bytes = (SLH.Address.wotsHash kp 0 0).encode pos)
    (i : Usize) (hi : i.val < (us p.len).val) :
    ∃ out, (wots.wots_pk_from_sig.closure.Insts.CoreOpsFunctionFnTupleUsizeArrayU8N
        (sha2 suite) (us p.n) (us p.len)).call (ds, a, sig, seed) i = .ok out ∧
      arrayBytes out = endpoint p suite sig seed pos kp digits i.val := by
  obtain ⟨d, hget, hdv⟩ := get_digit p ds digits hd i hi
  obtain ⟨next, he, hv⟩ := chain_index p a pos kp ha i hi
  rw [us_len] at hi
  have hdlt : d.val < 16 := hdv.symm ▸ (digits[i.val]!).isLt
  obtain ⟨sig_i, hsig, cv⟩ := signature_block_correct p sig hs i (by simpa)
  obtain ⟨steps, hsub, hvsub, _⟩ := spec_ok_exists
    (U32.sub_spec (x := 15#u32) (y := d) (by scalar_tac))
  change steps.val = 15 - d.val at hvsub
  obtain ⟨out, b, hchain, outv, hb⟩ := chain_correct p suite hx
    sig_i seed d steps next pos kp i.val 0 (by omega) hv
  refine ⟨out, ?_, ?_⟩
  · simp only [wots.wots_pk_from_sig.closure.Insts.CoreOpsFunctionFnTupleUsizeArrayU8N.call,
      hget, bind_ok, uncurry_apply_pair, lift, he,
      hsig, hsub, hchain]
  · rw [outv, cv, hvsub, hdv]
    rfl

private abbrev Batch (p : SLH.Params) := Aeneas.Std.Array (WotsNode p) (us p.len)

private abbrev roundPlan (p : SLH.Params) :=
  wots.batch_verify.closure_1.Insts.CoreOpsFunctionFnPairUsizeArrayU8NOptionTupleArrayU832ArrayU8NArrayU80
    (us p.n) (us p.len)

/-- The closure skips chains that have not started. Otherwise the two low
address words are the chain number and the absolute round index. -/
private theorem batch_round (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (shake : sha2 suite = false) (sig : Slice U8) (seed : WotsNode p)
    (pos : SLH.TreeAddress) (kp : Nat) (ds : Aeneas.Std.Array U32 (us p.len))
    (digits : WotsDigits p) (hd : ds.to_slice.val.map UScalar.val = digits.toList.map Fin.val)
    (a : address.Adrs) (ha : arrayBytes a.bytes = (SLH.Address.wotsHash kp 0 0).encode pos)
    (k : U32) (nodes : Batch p)
    (prev : ∀ i (hi : i < nodes.val.length), arrayBytes nodes.val[i] =
      atRound p suite sig seed pos kp digits k.val i) :
    ∃ next, backend.shake_for_each (roundPlan p) seed nodes (k, ds, a) = .ok next ∧
      ∀ i (hi : i < next.val.length), arrayBytes next.val[i] =
        atRound p suite sig seed pos kp digits (k.val + 1) i := by
  apply hx.batch p shake (Or.inl rfl)
    (P := fun i bytes => bytes = atRound p suite sig seed pos kp digits (k.val + 1) i)
  intro i hi
  have bound : i.val < (us p.len).val := by simpa using hi
  obtain ⟨d, hget, hdv⟩ := get_digit p ds digits hd i bound
  have check : k < d ↔ k.val < digits[i.val]!.val := by rw [UScalar.lt_equiv, hdv]
  simp only [uncurry_apply_pair,
    wots.batch_verify.closure_1.Insts.CoreOpsFunctionFnPairUsizeArrayU8NOptionTupleArrayU832ArrayU8NArrayU80.call,
    hget, bind_ok, lift, check, round_step]
  by_cases skip : k.val < digits[i.val]!.val
  · exact ⟨none, by rw [ite_eq_left skip], by rw [ite_eq_left skip]; exact prev _ hi⟩
  · obtain ⟨b, hb, bv⟩ := chain_index p a pos kp ha i bound
    obtain ⟨c, hc, cv⟩ := hash_address b pos kp i.val 0 k bv
    refine ⟨some (c.bytes, nodes.val[i.val], Aeneas.Std.Array.empty U8), ?_, ?_⟩
    · simp only [ite_eq_right skip, hb, hc, bind_ok, address.Adrs.as_bytes]
    · rw [ite_eq_right skip, ← prev _ hi]
      cases suite with
      | sha2 => contradiction
      | shake xof =>
        simp only [batchDigest, nodeDigest, cv, SLH.Suite.f,
          show arrayBytes (Aeneas.Std.Array.empty U8) = ByteArray.empty by rfl,
          ByteArray.append_empty]

private theorem batch_loop_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (shake : sha2 suite = false) (sig : Slice U8) (seed : WotsNode p)
    (pos : SLH.TreeAddress) (kp : Nat) (ds : Aeneas.Std.Array U32 (us p.len))
    (digits : WotsDigits p) (hd : ds.to_slice.val.map UScalar.val = digits.toList.map Fin.val)
    (a : address.Adrs) (ha : arrayBytes a.bytes = (SLH.Address.wotsHash kp 0 0).encode pos)
    (r : core.ops.range.Range U32) (hr : r.start.val ≤ 15) (he : r.end.val = 15)
    (nodes : Batch p)
    (prev : ∀ i (hi : i < nodes.val.length), arrayBytes nodes.val[i] =
      atRound p suite sig seed pos kp digits r.start.val i) :
    ∃ out, wots.batch_verify_loop r seed a ds nodes = .ok out ∧
      ∀ i (hi : i < out.val.length), arrayBytes out.val[i] =
        endpoint p suite sig seed pos kp digits i := by
  by_cases cond : r.start.val < 15
  · obtain ⟨⟨o, r'⟩, hn, ho, hr', he'⟩ := spec_ok_exists
      (core.iter.range.IteratorRange.next_U32_some_spec r (by omega))
    subst o
    obtain ⟨next, hnext, bv⟩ := batch_round p suite hx shake sig seed pos kp ds digits hd a ha
      r.start nodes prev
    obtain ⟨out, hloop, hfinal⟩ := batch_loop_correct p suite hx shake sig seed pos kp ds digits hd
      a ha r' (by omega) (by rw [he', he]) next (by rw [hr']; exact bv)
    refine ⟨out, ?_, hfinal⟩
    have body : wots.batch_verify_loop.body seed a ds r nodes = .ok (.cont (r', next)) := by
      unfold roundPlan at hnext
      simp only [wots.batch_verify_loop.body, hn, bind_ok, uncurry_apply_pair, hnext]
    rw [wots.batch_verify_loop, loop]
    simp only [body, bind_ok]
    exact hloop
  · obtain ⟨⟨o, r'⟩, hn, ho, _⟩ := spec_ok_exists
      (core.iter.range.IteratorRange.next_U32_none_spec r (by omega))
    subst o
    rw [show r.start.val = 15 by omega] at prev
    refine ⟨nodes, ?_, prev⟩
    have body : wots.batch_verify_loop.body seed a ds r nodes = .ok (.done nodes) := by
      rw [wots.batch_verify_loop.body, hn, bind_ok]
      rfl
    rw [wots.batch_verify_loop, loop]
    simp only [body, bind_ok]
termination_by 15 - r.start.val
decreasing_by omega

/-- The batch path starts at the original signature elements and runs
exactly 15 rounds, yielding the same endpoints as the individual chains. -/
private theorem batch_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (shake : sha2 suite = false) (sig : Slice U8) (seed : WotsNode p)
    (pos : SLH.TreeAddress) (kp : Nat) (ds : Aeneas.Std.Array U32 (us p.len))
    (digits : WotsDigits p) (hd : ds.to_slice.val.map UScalar.val = digits.toList.map Fin.val)
    (hs : (sliceBytes sig).size = p.wotsBytes)
    (a : address.Adrs) (ha : arrayBytes a.bytes = (SLH.Address.wotsHash kp 0 0).encode pos) :
    ∃ out, wots.batch_verify sig seed a ds = .ok out ∧
      ∀ i (hi : i < out.val.length), arrayBytes out.val[i] =
        endpoint p suite sig seed pos kp digits i := by
  obtain ⟨nodes, hmap, hsigs⟩ := hx.tasks.map (us p.len)
    (wots.batch_verify.closure.Insts.CoreOpsFunctionFnTupleUsizeArrayU8N (us p.n) (us p.len)) sig
    (fun i y => arrayBytes y = SLH.blockAt (sliceBytes sig) p.n i)
    (signature_block_correct p sig hs)
  rw [wots.batch_verify, hmap, bind_ok]
  apply batch_loop_correct p suite hx shake sig seed pos kp ds digits hd a ha _ (by decide) rfl
  simpa only [atRound, show (0#u32).val = 0 by rfl, Nat.zero_sub, SLH.chain] using hsigs

private def endpoints (p : SLH.Params) (suite : SLH.Suite) (sig : Slice U8) (seed : WotsNode p)
    (pos : SLH.TreeAddress) (kp : Nat) (digits : WotsDigits p) (count : Nat) : ByteArray :=
  SLH.concatBlocks count fun i => endpoint p suite sig seed pos kp digits i.val

private theorem endpoints_succ (p : SLH.Params) (suite : SLH.Suite) (sig : Slice U8) (seed : WotsNode p)
    (pos : SLH.TreeAddress) (kp : Nat) (digits : WotsDigits p) (i : Nat) :
    endpoints p suite sig seed pos kp digits (i + 1) =
      endpoints p suite sig seed pos kp digits i ++ endpoint p suite sig seed pos kp digits i := by
  rw [endpoints, SLH.concatBlocks_succ]
  rfl

/-- Parallel scheduling cannot reorder the endpoints absorbed by T_l. -/
private theorem pk_loop_correct (p : SLH.Params) (suite : SLH.Suite) (st : Stream suite)
    (sig : Slice U8) (seed : WotsNode p) (pos : SLH.TreeAddress) (kp : Nat)
    (digits : WotsDigits p) (nodes : Slice (WotsNode p)) (hlen : nodes.val.length = p.len)
    (ok : ∀ i (hi : i < nodes.val.length), arrayBytes nodes.val[i] =
      endpoint p suite sig seed pos kp digits i)
    (i : Nat) (hi : i ≤ p.len) (state : backend.Stream) (pre : ByteArray → ByteArray)
    (ht : st.absorbed state pre (endpoints p suite sig seed pos kp digits i)) :
    ∃ last, wots.wots_pk_from_sig_loop ⟨nodes, i⟩ state = .ok last ∧
      st.absorbed last pre (endpoints p suite sig seed pos kp digits p.len) := by
  by_cases visit : i < nodes.val.length
  · obtain ⟨state', hu, ht'⟩ := st.push state _ nodes.val[i] ht
    rw [ok, ← endpoints_succ] at ht'
    obtain ⟨last, he, hv⟩ := pk_loop_correct p suite st sig seed pos kp digits nodes hlen ok
      (i+1) (by omega) state' pre ht'
    refine ⟨last, ?_, hv⟩
    have body : wots.wots_pk_from_sig_loop.body ⟨nodes, i⟩ state =
        .ok (.cont (⟨nodes, i+1⟩, state')) := by
      simp only [wots.wots_pk_from_sig_loop.body, core.slice.iter.IteratorSliceIter.next,
        Slice.len_val, Slice.length, visit, ↓reduceDIte, bind_ok, lift, Aeneas.Std.uncurry]
      change (do let s ← backend.Stream.update state nodes.val[i].to_slice; Result.ok (ControlFlow.cont ((⟨nodes, i+1⟩ : core.slice.iter.Iter (WotsNode p)),s))) = _
      rw [hu, bind_tc_ok]
    rw [wots.wots_pk_from_sig_loop, loop]
    simp only [body, bind_ok]
    exact he
  · refine ⟨state, ?_, by rwa [show i = p.len by omega] at ht⟩
    have body : wots.wots_pk_from_sig_loop.body ⟨nodes, i⟩ state = .ok (.done state) := by
      simp only [wots.wots_pk_from_sig_loop.body, core.slice.iter.IteratorSliceIter.next,
        Slice.len_val, Slice.length, visit, ↓reduceDIte, bind_ok, Aeneas.Std.uncurry]
    rw [wots.wots_pk_from_sig_loop, loop]
    simp only [body, bind_ok]
termination_by p.len - i
decreasing_by omega

private theorem endpoints_eq (p : SLH.Params) (suite : SLH.Suite) (sig : Slice U8) (msg seed : WotsNode p)
    (pos : SLH.TreeAddress) (kp : Nat) :
    SLH.wotsPkFromSig p suite (sliceBytes sig) (arrayBytes msg) (arrayBytes seed)
      pos kp =
      suite.t p (arrayBytes seed) pos (.wotsPk kp)
        (endpoints p suite sig seed pos kp (SLH.wotsDigits p (arrayBytes msg)) p.len) := by
  let v : WotsDigits p := SLH.wotsDigits p (arrayBytes msg)
  have eq : endpoints p suite sig seed pos kp v p.len =
      SLH.concatBlocks p.len (fun i =>
        SLH.chain p suite (SLH.blockAt (sliceBytes sig) p.n i.val) v[i].val
          (15 - v[i].val) (arrayBytes seed) pos kp i.val) := by
    unfold endpoints
    apply congrArg (SLH.concatBlocks p.len)
    funext i
    simp only [endpoint, atRound, getElem!_pos v i.val i.isLt]
    rfl
  rw [eq]
  rfl

/-- Reconstruct the WOTS+ public key from all signature elements. -/
theorem wots_pk_from_sig_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite) (st : Stream suite)
    (sig : Slice U8) (msg seed : Aeneas.Std.Array U8 (us p.n))
    (a : address.Adrs) (pos : SLH.TreeAddress) (idx : U32) (hs : (sliceBytes sig).size = p.wotsBytes)
    (ha : arrayBytes a.bytes = (SLH.Address.wotsHash idx.val 0 0).encode pos) :
    ∃ out, wots.wots_pk_from_sig (sha2 suite) (us p.len) sig msg seed a = Result.ok out ∧
      arrayBytes out = SLH.wotsPkFromSig p suite (sliceBytes sig) (arrayBytes msg)
        (arrayBytes seed) pos idx.val := by
  obtain ⟨ds, hd, hdv⟩ := wots_message_digits_correct p msg
  let digits : WotsDigits p := SLH.wotsDigits p (arrayBytes msg)
  have hdv' : ds.to_slice.val.map UScalar.val = digits.toList.map Fin.val := by
    simp only [Array.to_slice, Slice.from_val]
    exact hdv
  obtain ⟨kp, b, c, hk, hb, hc, cv⟩ := wots_pk_address a pos idx ha
  let scalar := parallel.map (us p.len)
    (wots.wots_pk_from_sig.closure.Insts.CoreOpsFunctionFnTupleUsizeArrayU8N
      (sha2 suite) (us p.n) (us p.len)) (ds, a, sig, seed)
  have scalar_correct : ∃ nodes, scalar = .ok nodes ∧ ∀ i (hi : i < nodes.val.length),
      arrayBytes nodes.val[i] = endpoint p suite sig seed pos idx.val digits i :=
    hx.tasks.map (us p.len) _ _ (fun i y => arrayBytes y = endpoint p suite sig seed pos idx.val digits i)
      (endpoint_step p suite hx sig seed pos idx.val ds digits hdv' hs a ha)
  have paths : ∃ nodes, (if sha2 suite then scalar else do
        let sequential ← parallel.sequential
        if sequential then wots.batch_verify sig seed a ds else scalar) = .ok nodes ∧
      ∀ i (hi : i < nodes.val.length),
        arrayBytes nodes.val[i] = endpoint p suite sig seed pos idx.val digits i := by
    cases hsha : sha2 suite
    · obtain ⟨seq, hseq⟩ := hx.tasks.sequential
      simp only [Bool.false_eq_true, ↓reduceIte, hseq, bind_ok]
      cases seq
      · exact scalar_correct
      · exact batch_correct p suite hx hsha sig seed pos idx.val ds digits hdv' hs a ha
    · exact scalar_correct
  obtain ⟨nodes, hmap, hnodes⟩ := paths
  unfold scalar at hmap
  obtain ⟨h, hnew⟩ := st.start
  obtain ⟨h₁, hinit, h₁v⟩ := st.init p h seed c pos _ cv
  obtain ⟨last, hloop, hlast⟩ := pk_loop_correct p suite st sig seed pos idx.val digits
    (Slice.from nodes.val (by scalar_tac)) (by simp) (by simpa only [Slice.from_val] using hnodes) 0 (Nat.zero_le _) h₁ (suite.t p (arrayBytes seed) pos (.wotsPk idx.val)) h₁v
  obtain ⟨out, _, hfinish, hv⟩ := st.finish p last _ hlast
  refine ⟨out, ?_, by rw [endpoints_eq]; exact hv⟩
  have hlen : sig.len = (us p.wotsBytes) := by
    rw [sliceBytes_size] at hs
    rw [UScalar.eq_equiv, Slice.len_val, hs, us_wotsBytes]
  have stride : (us p.len).val * (us p.n).val = (us p.wotsBytes).val := by
    rw [us_len, us_n, us_wotsBytes]
    rfl
  simp only [wots.wots_pk_from_sig, mul_eq _ _ _ stride,
    wrap_mul_eq _ _ _ stride, lift, bind_ok, hlen, massert,
    ↓reduceIte, hd, hk, hb, hc, hmap, hnew, hinit,
    SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, hloop,
    hfinish, uncurry_apply_pair]

end Fast
