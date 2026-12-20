import WotsPrf

/-! FIPS 205 Algorithm 7. Each batched SHAKE signing chain stops at
its own digit. Serialize the resulting nodes in chain-index order. -/

open Aeneas Aeneas.Std fast_slh

namespace Fast

local instance : Inhabited (Fin SLH.Params.w) := ⟨⟨0, by decide⟩⟩

/-- The prefix shared by the scalar and batched WOTS+ signing loops. -/
def sigPrefix (p : SLH.Params) (suite : SLH.Suite) (secret seed : Node p)
    (pos : SLH.TreeAddress) (kp : Nat) (digits : WotsDigits p) (count : Nat) : ByteArray :=
  SLH.concatBlocks count fun i => chainAt p suite secret seed pos kp i.val (digits[i.val]!).val

/-- Before round k, each chain has already had min(k, digit) applications of F. -/
private def signedAt (p : SLH.Params) (suite : SLH.Suite) (secret seed : Node p)
    (pos : SLH.TreeAddress) (kp : Nat) (digits : WotsDigits p) (k i : Nat) : ByteArray :=
  chainAt p suite secret seed pos kp i (min k digits[i]!.val)

private theorem sign_step (p : SLH.Params) (suite : SLH.Suite) (secret seed : Node p)
    (pos : SLH.TreeAddress) (kp : Nat) (digits : WotsDigits p) (k i : Nat) :
    signedAt p suite secret seed pos kp digits (k + 1) i =
      if digits[i]!.val ≤ k then signedAt p suite secret seed pos kp digits k i
      else suite.f p (arrayBytes seed) pos (.wotsHash kp i k)
        (signedAt p suite secret seed pos kp digits k i) := by
  unfold signedAt
  split
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    simp only [chainAt, SLH.chain, Nat.zero_add]

private abbrev signingPlan (p : SLH.Params) :=
  wots.batch_sign.closure.Insts.CoreOpsFunctionFnPairUsizeArrayU8NOptionTupleArrayU832ArrayU8NArrayU80
    (us p.n) (us p.len)

/-- The closure skips chains that have reached the signature digit. Otherwise the two low
address words are the chain number and the absolute round index. -/
private theorem signing_round (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (shake : sha2 suite = false) (secret seed : Node p)
    (pos : SLH.TreeAddress) (kp : Nat) (ds : Aeneas.Std.Array U32 (us p.len))
    (digits : WotsDigits p) (hd : ds.to_slice.val.map UScalar.val = digits.toList.map Fin.val)
    (a : address.Adrs) (ha : arrayBytes a.bytes = (SLH.Address.wotsHash kp 0 0).encode pos)
    (k : U32) (nodes : BatchNodes p)
    (prev : ∀ i (hi : i < nodes.val.length), arrayBytes nodes.val[i] =
      signedAt p suite secret seed pos kp digits k.val i) :
    ∃ next, backend.shake_for_each (signingPlan p) seed nodes (k, ds, a) = .ok next ∧
      ∀ i (hi : i < next.val.length), arrayBytes next.val[i] =
        signedAt p suite secret seed pos kp digits (k.val + 1) i := by
  apply hx.batch p shake (Or.inl rfl)
    (P := fun i bytes => bytes = signedAt p suite secret seed pos kp digits (k.val + 1) i)
  intro i hi
  have bound : i.val < (us p.len).val := by simpa using hi
  obtain ⟨d, hget, hdv⟩ := get_digit p ds digits hd i bound
  have check : k ≥ d ↔ digits[i.val]!.val ≤ k.val := by
    change d ≤ k ↔ _
    rw [UScalar.le_equiv, hdv]
  simp only [uncurry_apply_pair,
    wots.batch_sign.closure.Insts.CoreOpsFunctionFnPairUsizeArrayU8NOptionTupleArrayU832ArrayU8NArrayU80.call,
    hget, bind_ok, lift, check, sign_step]
  by_cases skip : digits[i.val]!.val ≤ k.val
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

private theorem signing_loop (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (shake : sha2 suite = false) (secret seed : Node p)
    (pos : SLH.TreeAddress) (kp : Nat) (ds : Aeneas.Std.Array U32 (us p.len))
    (digits : WotsDigits p) (hd : ds.to_slice.val.map UScalar.val = digits.toList.map Fin.val)
    (a : address.Adrs) (ha : arrayBytes a.bytes = (SLH.Address.wotsHash kp 0 0).encode pos)
    (r : core.ops.range.Range U32) (hr : r.start.val ≤ 15) (he : r.end.val = 15)
    (nodes : BatchNodes p)
    (prev : ∀ i (hi : i < nodes.val.length), arrayBytes nodes.val[i] =
      signedAt p suite secret seed pos kp digits r.start.val i) :
    ∃ out, wots.batch_sign_loop0 r seed a ds nodes = .ok out ∧
      ∀ i (hi : i < out.val.length), arrayBytes out.val[i] =
        signedAt p suite secret seed pos kp digits 15 i := by
  by_cases cond : r.start.val < 15
  · obtain ⟨⟨o, r'⟩, hn, ho, hr', he'⟩ := spec_ok_exists
      (core.iter.range.IteratorRange.next_U32_some_spec r (by omega))
    subst o
    obtain ⟨next, hnext, bv⟩ := signing_round p suite hx shake secret seed pos kp ds digits hd a ha
      r.start nodes prev
    obtain ⟨out, hloop, hfinal⟩ := signing_loop p suite hx shake secret seed pos kp ds digits hd
      a ha r' (by omega) (by rw [he', he]) next (by rw [hr']; exact bv)
    refine ⟨out, ?_, hfinal⟩
    have body : wots.batch_sign_loop0.body seed a ds r nodes = .ok (.cont (r', next)) := by
      unfold signingPlan at hnext
      simp only [wots.batch_sign_loop0.body, hn, bind_ok, uncurry_apply_pair, hnext]
    rw [wots.batch_sign_loop0, loop]
    simp only [body, bind_ok]
    exact hloop
  · obtain ⟨⟨o, r'⟩, hn, ho, _⟩ := spec_ok_exists
      (core.iter.range.IteratorRange.next_U32_none_spec r (by omega))
    subst o
    rw [show r.start.val = 15 by omega] at prev
    refine ⟨nodes, ?_, prev⟩
    have body : wots.batch_sign_loop0.body seed a ds r nodes = .ok (.done nodes) := by
      rw [wots.batch_sign_loop0.body, hn, bind_ok]
      rfl
    rw [wots.batch_sign_loop0, loop]
    simp only [body, bind_ok]
termination_by 15 - r.start.val
decreasing_by omega

/-- Copy one element per iteration, preserving the bytes already written. -/
private theorem batch_write (p : SLH.Params) (suite : SLH.Suite)
    (secret seed : Node p) (pos : SLH.TreeAddress) (kp : Nat) (digits : WotsDigits p)
    (nodes : BatchNodes p)
    (ok : ∀ j (hj : j < nodes.val.length), arrayBytes nodes.val[j] =
      signedAt p suite secret seed pos kp digits 15 j)
    (i : Usize) (hi : i.val ≤ p.len) (dst : Slice U8) (hlen : dst.length = p.wotsBytes)
    (pre : (sliceBytes dst).extract 0 (i.val * p.n) =
      sigPrefix p suite secret seed pos kp digits i.val) :
    ∃ out, wots.batch_sign_loop1 ⟨i, us p.len⟩ dst nodes = .ok out ∧
      out.length = p.wotsBytes ∧ sliceBytes out = sigPrefix p suite secret seed pos kp digits p.len := by
  by_cases cond : i.val < p.len
  · obtain ⟨j, hn, jv⟩ := next_step i (us p.len) (by simpa)
    obtain ⟨node, hnode, index⟩ := spec_ok_exists (Array.index_usize_spec nodes i (by simpa))
    have hd : digits[i.val]!.val ≤ 15 := Nat.le_of_lt_succ (digits[i.val]!).isLt
    have bytes : arrayBytes node = chainAt p suite secret seed pos kp i.val digits[i.val]!.val := by
      rw [index, ok, signedAt, Nat.min_eq_right hd]
    have add := add_eq i 1#usize j jv.symm
    have upper : j.val * p.n ≤ p.wotsBytes :=
      Nat.mul_le_mul_right p.n (show j.val ≤ p.len by omega)
    have bound : p.wotsBytes ≤ Usize.max := by rw [← us_wotsBytes p]; scalar_tac
    obtain ⟨lo, hlo, blo⟩ := spec_ok_exists (Usize.mul_spec (x := i) (y := us p.n) (by
      rw [us_n]
      exact (Nat.mul_le_mul_right _ (by omega : i.val ≤ j.val)).trans (upper.trans bound)))
    obtain ⟨up, hup, bup⟩ := spec_ok_exists (Usize.mul_spec (x := j) (y := us p.n) (by rw [us_n]; omega))
    rw [us_n] at blo bup
    have width : up.val = lo.val + (us p.n).val := by rw [bup, blo, jv, Nat.add_mul, Nat.one_mul, us_n]
    obtain ⟨part, back, hm, hw, hl, bp⟩ := write_node dst lo up node width (by omega)
    rw [blo, pre, bytes, bup] at bp
    have nextPre : (sliceBytes (back node.to_slice)).extract 0 (j.val * p.n) =
        sigPrefix p suite secret seed pos kp digits j.val := by
      rw [jv, sigPrefix, SLH.concatBlocks_succ]
      simpa only [jv, sigPrefix, Fin.val_castSucc, Fin.val_last] using bp
    obtain ⟨out, ho, hout, bv⟩ := batch_write p suite secret seed pos kp digits nodes ok
      j (by omega) (back node.to_slice) (hl.trans hlen) nextPre
    refine ⟨out, ?_, hout, bv⟩
    have body : wots.batch_sign_loop1.body nodes ⟨i, us p.len⟩ dst =
        .ok (.cont (⟨j, us p.len⟩, back node.to_slice)) := by
      simp only [wots.batch_sign_loop1.body, hn, bind_ok, Aeneas.Std.uncurry, lift, hnode, hlo,
        add, hup, Slice.index_mut_SliceIndexRangeUsizeSliceInst, hm, hw]
    rw [wots.batch_sign_loop1, loop]
    simp only [body, bind_ok]
    exact ho
  · have stop : i = us p.len := (UScalar.eq_equiv _ _).mpr (by rw [us_len]; omega)
    subst i
    refine ⟨dst, ?_, hlen, ?_⟩
    · rw [wots.batch_sign_loop1, loop]
      simp only [wots.batch_sign_loop1.body, next_done, bind_ok, Aeneas.Std.uncurry]
    · rw [us_len, show p.len * p.n = (sliceBytes dst).size by rw [sliceBytes_size, hlen]; rfl,
        ByteArray.extract_zero_size] at pre
      exact pre
termination_by p.len - i.val
decreasing_by omega

theorem batch_sign_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (shake : sha2 suite = false) (msg secret seed : Node p)
    (a sk : address.Adrs) (pos : SLH.TreeAddress) (idx : U32)
    (ha : arrayBytes a.bytes = (SLH.Address.wotsHash idx.val 0 0).encode pos)
    (hs : arrayBytes sk.bytes = (SLH.Address.wotsPrf idx.val 0).encode pos)
    (ds : Aeneas.Std.Array U32 (us p.len))
    (bd : ds.val.map UScalar.val = (SLH.wotsDigits p (arrayBytes msg)).toList.map Fin.val)
    (dst : Slice U8) (hlen : dst.length = p.wotsBytes) :
    ∃ out, wots.batch_sign secret seed a sk ds dst = .ok out ∧
      out.length = p.wotsBytes ∧
      sliceBytes out = SLH.wotsSign p suite (arrayBytes msg) (arrayBytes secret)
        (arrayBytes seed) pos idx.val := by
  let digits := SLH.wotsDigits p (arrayBytes msg)
  obtain ⟨nodes, hinit, binit⟩ := batch_prfs p suite hx shake secret seed pos idx.val sk hs
  obtain ⟨signed, hloop, bs⟩ := signing_loop p suite hx shake secret seed pos idx.val ds digits
    (by simpa [digits] using bd) a ha ⟨0#u32, 15#u32⟩ (by decide) rfl nodes
    (by simpa [signedAt] using binit)
  obtain ⟨out, ho, hl, bv⟩ := batch_write p suite secret seed pos idx.val digits signed bs
    0#usize (by exact Nat.zero_le _) dst hlen (by simp [sigPrefix, SLH.concatBlocks])
  refine ⟨out, ?_, hl, ?_⟩
  · rw [wots.batch_sign, hinit, bind_ok, hloop, bind_ok, ho]
  · rw [bv, sigPrefix, SLH.wotsSign]
    apply congrArg (SLH.concatBlocks p.len)
    funext i
    simp [chainAt, digits]

end Fast
