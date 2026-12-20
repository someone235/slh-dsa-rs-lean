import BatchSign

open Aeneas Aeneas.Std fast_slh

namespace Fast

/-- Both WOTS+ signing and public-key generation evaluate a PRF chain. -/
private theorem wots_chain_step (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (wipe : WipeReturns) (secret seed : Node p) (pos : SLH.TreeAddress) (kp c h sc : Nat)
    (sk a : address.Adrs) (j d : U32) (hd : d.val < 16)
    (hs : arrayBytes sk.bytes = (SLH.Address.wotsPrf kp sc).encode pos)
    (ha : arrayBytes a.bytes = (SLH.Address.wotsHash kp c h).encode pos) :
    ∃ sk' a' a'' x out erased,
      sk.set_chain_address j = .ok sk' ∧ hash.prf (sha2 suite) seed secret sk' = .ok x ∧
      a.set_chain_address j = .ok a' ∧ wots.chain (sha2 suite) x 0#u32 d seed a' = .ok (out, a'') ∧
      ArrayU8N.Insts.Quantaegis_coreZeroizeZeroize.zeroize x = .ok erased ∧
      arrayBytes sk'.bytes = (SLH.Address.wotsPrf kp j.val).encode pos ∧
      (∃ h', arrayBytes a''.bytes = (SLH.Address.wotsHash kp j.val h').encode pos) ∧
      arrayBytes out = chainAt p suite secret seed pos kp j.val d.val := by
  obtain ⟨sk', hsk, bs⟩ := prf_chain_address sk pos kp sc j hs
  obtain ⟨a', ha', ba⟩ := chain_address a pos kp c h j ha
  obtain ⟨x, hx', bx⟩ := prf_correct p suite hx seed secret sk' pos _ bs
  obtain ⟨out, a'', hc, bc, hfinal⟩ := chain_correct p suite hx x seed 0#u32 d a' pos kp j.val h
    (by simpa using hd) ba
  obtain ⟨erased, he⟩ := wipe x
  refine ⟨sk',a',a'',x,out,erased,hsk,hx',ha',hc,he,bs,hfinal,?_⟩
  simpa [chainAt, bx] using bc

private def endpoints (p : SLH.Params) (suite : SLH.Suite) (secret seed : Node p)
    (pos : SLH.TreeAddress) (kp count : Nat) : ByteArray :=
  SLH.concatBlocks count fun i => chainAt p suite secret seed pos kp i.val 15

private theorem endpoints_succ (p : SLH.Params) (suite : SLH.Suite) (secret seed : Node p)
    (pos : SLH.TreeAddress) (kp i : Nat) :
    endpoints p suite secret seed pos kp (i + 1) =
      endpoints p suite secret seed pos kp i ++ chainAt p suite secret seed pos kp i 15 := by
  rw [endpoints, SLH.concatBlocks_succ]
  rfl

private theorem pkgen_loop (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (st : Stream suite) (wipe : WipeReturns) (secret seed : Node p)
    (pos : SLH.TreeAddress) (kp : Nat) (pre : ByteArray → ByteArray) (i : Usize) (hi : i.val ≤ p.len)
    (sk a : address.Adrs) (sc c h : Nat)
    (hs : arrayBytes sk.bytes = (SLH.Address.wotsPrf kp sc).encode pos)
    (ha : arrayBytes a.bytes = (SLH.Address.wotsHash kp c h).encode pos)
    (state : backend.Stream) (hh : st.absorbed state pre (endpoints p suite secret seed pos kp i.val)) :
    ∃ final, wots.wots_pk_gen_loop (sha2 suite) ⟨i, us p.len⟩ secret seed sk a state = .ok final ∧
      st.absorbed final pre (endpoints p suite secret seed pos kp p.len) := by
  by_cases cond : i.val < p.len
  · obtain ⟨j, hn, hj⟩ := next_step i (us p.len) (by simpa)
    let ic := UScalar.cast .U32 i
    have cap : p.len ≤ 67 := by cases p <;> decide
    have hic : ic.val = i.val := cast32 i (by omega)
    obtain ⟨sk', a', a'', x, out, erased, hsk, hx', ha', hc, he, bs, ⟨h', bfinal⟩, bo⟩ :=
      wots_chain_step p suite hx wipe secret seed pos kp c h sc sk a ic 15#u32 (by decide) hs ha
    obtain ⟨state', hu, bu⟩ := st.push state _ out hh
    rw [bo, hic, show (15#u32).val = 15 by rfl, ← endpoints_succ] at bu
    obtain ⟨final, hf, bf⟩ := pkgen_loop p suite hx st wipe secret seed pos kp pre j (by omega)
      sk' a'' ic.val ic.val h' bs bfinal state' (by simpa only [hj] using bu)
    refine ⟨final, ?_, bf⟩
    have w : (params.W - 1#usize : Result Usize) = .ok 15#usize := by rw [params.W]; exact usize_sub_eq _ _ _ rfl (by decide)
    dsimp only [ic] at hsk ha'
    have stepBody : wots.wots_pk_gen_loop.body (sha2 suite) secret seed ⟨i, us p.len⟩ sk a state =
        .ok (.cont (⟨j, us p.len⟩, sk', a'', state')) := by
      simp only [wots.wots_pk_gen_loop.body, hn, bind_ok, Aeneas.Std.uncurry, lift, hsk, hx',
        ha', w, show UScalar.cast .U32 15#usize = 15#u32 by rw [UScalar.eq_equiv, UScalar.cast_val_eq]; rfl, hc, he, hu]
    rw [wots.wots_pk_gen_loop, loop]
    simp only [stepBody, bind_ok]
    exact hf
  · have e : i = us p.len := (UScalar.eq_equiv _ _).mpr (by rw [us_len]; omega)
    refine ⟨state, ?_, by rwa [e, us_len] at hh⟩
    subst i
    rw [wots.wots_pk_gen_loop, loop]
    simp only [wots.wots_pk_gen_loop.body, next_done, bind_ok, Aeneas.Std.uncurry]
termination_by p.len - i.val
decreasing_by omega

/-- Every batch advances each WOTS+ chain by exactly one step. -/
private theorem batch_pk_round (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (shake : sha2 suite = false) (secret seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (a : address.Adrs) (ha : arrayBytes a.bytes = (SLH.Address.wotsHash kp 0 0).encode pos)
    (k : U32) (nodes : BatchNodes p)
    (prev : ∀ i (hi : i < nodes.val.length), arrayBytes nodes.val[i] =
      chainAt p suite secret seed pos kp i k.val) :
    ∃ out, backend.shake_for_each
      (wots.batch_pk.closure.Insts.CoreOpsFunctionFnPairUsizeArrayU8NOptionTupleArrayU832ArrayU8NArrayU80
        (us p.n) (us p.len)) seed nodes (a, k) = .ok out ∧
      ∀ i (hi : i < out.val.length), arrayBytes out.val[i] =
        chainAt p suite secret seed pos kp i (k.val + 1) := by
  apply hx.batch p shake (Or.inl rfl)
    (P := fun i bytes => bytes = chainAt p suite secret seed pos kp i (k.val + 1))
  intro i hi
  obtain ⟨b, hb, bv⟩ := chain_index p a pos kp ha i (by simpa using hi)
  obtain ⟨c, hc, cv⟩ := hash_address b pos kp i.val 0 k bv
  refine ⟨some (c.bytes, nodes.val[i.val], Aeneas.Std.Array.empty U8), ?_, ?_⟩
  · simp only [
      wots.batch_pk.closure.Insts.CoreOpsFunctionFnPairUsizeArrayU8NOptionTupleArrayU832ArrayU8NArrayU80.call,
      uncurry_apply_pair, lift, bind_ok, hb, hc, address.Adrs.as_bytes]
  · cases suite with
    | sha2 => contradiction
    | shake xof =>
      simp only [batchDigest, nodeDigest, cv, prev, chainAt, SLH.chain, SLH.Suite.f, Nat.zero_add,
        show arrayBytes (Aeneas.Std.Array.empty U8) = ByteArray.empty by rfl,
        ByteArray.append_empty]

private theorem batch_pk_loop (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (shake : sha2 suite = false) (secret seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (a : address.Adrs) (ha : arrayBytes a.bytes = (SLH.Address.wotsHash kp 0 0).encode pos)
    (r : core.ops.range.Range U32) (hr : r.start.val ≤ 15) (he : r.end.val = 15)
    (nodes : BatchNodes p)
    (prev : ∀ i (hi : i < nodes.val.length), arrayBytes nodes.val[i] =
      chainAt p suite secret seed pos kp i r.start.val) :
    ∃ out, wots.batch_pk_loop0 r seed a nodes = .ok out ∧
      ∀ i (hi : i < out.val.length), arrayBytes out.val[i] =
        chainAt p suite secret seed pos kp i 15 := by
  by_cases cond : r.start.val < 15
  · obtain ⟨⟨o, r'⟩, hn, ho, hr', he'⟩ := spec_ok_exists
      (core.iter.range.IteratorRange.next_U32_some_spec r (by omega))
    subst o
    obtain ⟨next, hnext, bv⟩ := batch_pk_round p suite hx shake secret seed pos kp a ha
      r.start nodes prev
    obtain ⟨out, hloop, hfinal⟩ := batch_pk_loop p suite hx shake secret seed pos kp
      a ha r' (by omega) (by rw [he', he]) next (by rw [hr']; exact bv)
    refine ⟨out, ?_, hfinal⟩
    have body : wots.batch_pk_loop0.body seed a r nodes = .ok (.cont (r', next)) := by
      simp only [wots.batch_pk_loop0.body, hn, bind_ok, uncurry_apply_pair, hnext]
    rw [wots.batch_pk_loop0, loop]
    simp only [body, bind_ok]
    exact hloop
  · obtain ⟨⟨o, r'⟩, hn, ho, _⟩ := spec_ok_exists
      (core.iter.range.IteratorRange.next_U32_none_spec r (by omega))
    subst o
    refine ⟨nodes, ?_, by rwa [show r.start.val = 15 by omega] at prev⟩
    have body : wots.batch_pk_loop0.body seed a r nodes = .ok (.done nodes) := by
      rw [wots.batch_pk_loop0.body, hn, bind_ok]
      rfl
    rw [wots.batch_pk_loop0, loop]
    simp only [body, bind_ok]
termination_by 15 - r.start.val
decreasing_by omega

/-- Parallel scheduling cannot reorder the endpoints absorbed by T_l. -/
private theorem absorb_pk_loop (p : SLH.Params) (suite : SLH.Suite) (st : Stream suite)
    (secret seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (nodes : Slice (Node p)) (hlen : nodes.val.length = p.len)
    (ok : ∀ i (hi : i < nodes.val.length), arrayBytes nodes.val[i] =
      chainAt p suite secret seed pos kp i 15)
    (i : Nat) (hi : i ≤ p.len) (state : backend.Stream) (pre : ByteArray → ByteArray)
    (ht : st.absorbed state pre (endpoints p suite secret seed pos kp i)) :
    ∃ last, wots.batch_pk_loop1 ⟨nodes, i⟩ state = .ok last ∧
      st.absorbed last pre (endpoints p suite secret seed pos kp p.len) := by
  by_cases visit : i < nodes.val.length
  · obtain ⟨state', hu, ht'⟩ := st.push state _ nodes.val[i] ht
    rw [ok, ← endpoints_succ] at ht'
    obtain ⟨last, he, hv⟩ := absorb_pk_loop p suite st secret seed pos kp nodes hlen ok
      (i+1) (by omega) state' pre ht'
    refine ⟨last, ?_, hv⟩
    have body : wots.batch_pk_loop1.body ⟨nodes, i⟩ state =
        .ok (.cont (⟨nodes, i+1⟩, state')) := by
      simp only [wots.batch_pk_loop1.body, core.slice.iter.IteratorSliceIter.next,
        Slice.len_val, Slice.length, visit, ↓reduceDIte, bind_ok, lift, Aeneas.Std.uncurry]
      change (do
        let s ← backend.Stream.update state nodes.val[i].to_slice
        Result.ok (ControlFlow.cont ((⟨nodes, i+1⟩ : core.slice.iter.Iter (Node p)),s))) = _
      rw [hu, bind_tc_ok]
    rw [wots.batch_pk_loop1, loop]
    simp only [body, bind_ok]
    exact he
  · refine ⟨state, ?_, by rwa [show i = p.len by omega] at ht⟩
    have body : wots.batch_pk_loop1.body ⟨nodes, i⟩ state = .ok (.done state) := by
      simp only [wots.batch_pk_loop1.body, core.slice.iter.IteratorSliceIter.next,
        Slice.len_val, Slice.length, visit, ↓reduceDIte, bind_ok, Aeneas.Std.uncurry]
    rw [wots.batch_pk_loop1, loop]
    simp only [body, bind_ok]
termination_by p.len - i
decreasing_by omega

theorem wots_keygen_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (st : Stream suite) (wipe : WipeReturns) (secret seed : Node p)
    (a : address.Adrs) (pos : SLH.TreeAddress) (idx : U32)
    (ha : arrayBytes a.bytes = (SLH.Address.wotsHash idx.val 0 0).encode pos) :
    ∃ out, wots.wots_pk_gen (sha2 suite) (us p.len) secret seed a = .ok out ∧
      arrayBytes out = SLH.wotsPkGen p suite (arrayBytes secret) (arrayBytes seed) pos idx.val := by
  obtain ⟨kp, sk0, sk, hkp, hs0, hsk, bs⟩ := wots_prf_address a pos idx ha
  obtain ⟨kp', pk0, pk, hkp', hp0, hpk, bp⟩ := wots_pk_address a pos idx ha
  have e : kp' = kp := by simpa only [Result.ok.injEq] using (hkp'.symm.trans hkp)
  subst kp'
  obtain ⟨state, hnew⟩ := st.start
  obtain ⟨state', hi, input⟩ := st.init p state seed pk pos _ bp
  let pre := suite.t p (arrayBytes seed) pos (.wotsPk idx.val)
  have hh : st.absorbed state' pre (endpoints p suite secret seed pos idx.val 0) := by
    exact input
  by_cases sha : sha2 suite = true
  · obtain ⟨final, hf, bf⟩ := pkgen_loop p suite hx st wipe secret seed pos idx.val pre
      0#usize (by exact Nat.zero_le _) sk a 0 0 0 bs ha state' hh
    obtain ⟨out, _, ho, bo⟩ := st.finish p final _ bf
    refine ⟨out, ?_, ?_⟩
    · simp only [wots.wots_pk_gen, hkp, bind_ok, hs0, hsk, hp0, hpk, ite_eq_left sha, hnew, hi, hf, ho, Aeneas.Std.uncurry]
    · rw [bo]
      rfl
  · have shake : sha2 suite = false := Bool.eq_false_iff.mpr sha
    obtain ⟨starts, hprf, hv⟩ := batch_prfs p suite hx shake secret seed pos idx.val sk bs
    obtain ⟨nodes, hsteps, hnodes⟩ := batch_pk_loop p suite hx shake secret seed pos idx.val
      a ha ⟨0#u32, 15#u32⟩ (by decide) rfl starts hv
    obtain ⟨last, hloop, hlast⟩ := absorb_pk_loop p suite st secret seed pos idx.val
      (Slice.from nodes.val (by scalar_tac)) (by simp) (by simpa only [Slice.from_val] using hnodes)
      0 (Nat.zero_le _) state' pre hh
    obtain ⟨out, _, ho, bo⟩ := st.finish p last _ hlast
    refine ⟨out, ?_, by rw [bo]; rfl⟩
    rw [shake] at hi
    simp only [wots.wots_pk_gen, hkp, bind_ok, hs0, hsk, hp0, hpk, ite_eq_right sha,
      wots.batch_pk, hprf, hsteps, hnew, hi,
      SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, hloop, ho,
      uncurry_apply_pair]

local instance : Inhabited (Fin SLH.Params.w) := ⟨⟨0, by decide⟩⟩

private theorem wots_sign_loop_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (wipe : WipeReturns) (secret seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (ds : Slice U32) (digits : WotsDigits p) (hd : ds.val.map UScalar.val = digits.toList.map Fin.val)
    (i : Usize) (hi : i.val ≤ p.len) (dst : Slice U8) (hlen : dst.length = p.wotsBytes)
    (sk a : address.Adrs) (sc c h : Nat)
    (hs : arrayBytes sk.bytes = (SLH.Address.wotsPrf kp sc).encode pos)
    (ha : arrayBytes a.bytes = (SLH.Address.wotsHash kp c h).encode pos)
    (pre : (sliceBytes dst).extract 0 (i.val * p.n) = sigPrefix p suite secret seed pos kp digits i.val) :
    ∃ out, wots.wots_sign_loop (sha2 suite) (digitIter ds i) secret seed dst sk a = .ok out ∧
      out.length = p.wotsBytes ∧ sliceBytes out = sigPrefix p suite secret seed pos kp digits p.len := by
  have dslen : ds.val.length = p.len := by simpa using congrArg List.length hd
  by_cases cond : i.val < p.len
  · obtain ⟨j, hj, jv⟩ := spec_ok_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change j.val = i.val + 1 at jv
    have hi' : i.val < ds.val.length := by omega
    have nit := digit_next ds i j hi' hj jv
    let d := ds.val[i.val]
    have dv : d.val = (digits[i.val]!).val := digit_value p ds digits hd i.val hi' cond
    have digit : d.val < 16 := dv.symm ▸ (digits[i.val]!).isLt
    let ic := UScalar.cast .U32 i
    have cap : p.len ≤ 67 := by cases p <;> decide
    have hic : ic.val = i.val := cast32 i (by omega)
    obtain ⟨sk', a', a'', x, node, erased, hsk, hx', ha', hc, he, bs, ⟨h', bfinal⟩, bo⟩ :=
      wots_chain_step p suite hx wipe secret seed pos kp c h sc sk a ic d digit hs ha
    have u : j.val * p.n ≤ p.wotsBytes :=
      Nat.mul_le_mul_right p.n (show j.val ≤ p.len by omega)
    have bound : p.wotsBytes ≤ Usize.max := by rw [← us_wotsBytes p]; scalar_tac
    obtain ⟨lo, hlo, blo⟩ := spec_ok_exists (Usize.mul_spec (x := i) (y := us p.n) (by
      rw [us_n]; exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : i.val ≤ j.val)) (Nat.le_trans u bound)))
    obtain ⟨up, hup, bup⟩ := spec_ok_exists (Usize.mul_spec (x := j) (y := us p.n) (by rw [us_n]; omega))
    rw [us_n] at blo bup
    have width : up.val = lo.val + (us p.n).val := by rw [bup, blo, jv, Nat.add_mul, Nat.one_mul, us_n]
    obtain ⟨part, back, hm, hw, hl, bp⟩ := write_node dst lo up node width (by omega)
    rw [blo, pre, bo, hic, dv, bup] at bp
    have nextPre : (sliceBytes (back node.to_slice)).extract 0 (j.val * p.n) =
        sigPrefix p suite secret seed pos kp digits j.val := by
      rw [jv, sigPrefix, SLH.concatBlocks_succ]
      simpa only [jv, sigPrefix, Fin.val_castSucc, Fin.val_last] using bp
    obtain ⟨out, ho, hout, bv⟩ := wots_sign_loop_correct p suite hx wipe secret seed pos kp ds digits hd
      j (by omega) (back node.to_slice) (hl.trans hlen) sk' a'' ic.val ic.val h' bs bfinal nextPre
    refine ⟨out, ?_, hout, bv⟩
    dsimp only [ic, d] at hsk ha' hc
    have stepBody : wots.wots_sign_loop.body (sha2 suite) secret seed (digitIter ds i) dst sk a =
        .ok (.cont (digitIter ds j, back node.to_slice, sk', a'')) := by
      simp only [wots.wots_sign_loop.body, nit, bind_ok, Aeneas.Std.uncurry, lift, hsk, hx', ha',
        hc, he, hlo, hj, hup, Slice.index_mut_SliceIndexRangeUsizeSliceInst, hm, hw]
    rw [wots.wots_sign_loop, loop]
    simp only [stepBody, bind_ok]
    exact ho
  · have stop : i.val = p.len := by omega
    refine ⟨dst, ?_, hlen, ?_⟩
    · rw [wots.wots_sign_loop, loop]
      simp only [wots.wots_sign_loop.body, digit_done ds i (by omega), bind_ok, Aeneas.Std.uncurry]
    · rw [stop, show p.len * p.n = (sliceBytes dst).size by rw [sliceBytes_size, hlen]; rfl,
        ByteArray.extract_zero_size] at pre
      exact pre
termination_by p.len - i.val
decreasing_by omega

theorem wots_sign_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (wipe : WipeReturns) (msg secret seed : Node p) (a : address.Adrs) (pos : SLH.TreeAddress)
    (idx : U32) (ha : arrayBytes a.bytes = (SLH.Address.wotsHash idx.val 0 0).encode pos)
    (dst : Slice U8) (hlen : dst.length = p.wotsBytes) :
    ∃ out, wots.wots_sign (sha2 suite) (us p.len) msg secret seed a dst = .ok out ∧
      out.length = p.wotsBytes ∧
      sliceBytes out = SLH.wotsSign p suite (arrayBytes msg) (arrayBytes secret)
        (arrayBytes seed) pos idx.val := by
  obtain ⟨ds, hd, bd⟩ := wots_message_digits_correct p msg
  obtain ⟨kp, b, sk, hk, hb, hs, bs⟩ := wots_prf_address a pos idx ha
  let digits := SLH.wotsDigits p (arrayBytes msg)
  have lens : dst.len = us p.wotsBytes := by rw [UScalar.eq_equiv]; simpa using hlen
  have wl := mul_eq (us p.len) (us p.n) (us p.wotsBytes) (by rw [us_len, us_n, us_wotsBytes]; rfl)
  have ww := wrap_mul_eq (us p.len) (us p.n) (us p.wotsBytes) (by rw [us_len, us_n, us_wotsBytes]; rfl)
  simp only [wots.wots_sign, wl, ww, lens, lift, massert, ↓reduceIte, bind_ok, hd, hk, hb, hs]
  by_cases sha : sha2 suite = true
  · rw [ite_eq_left sha]
    obtain ⟨out, ho, hl, bv⟩ := wots_sign_loop_correct p suite hx wipe secret seed pos idx.val ds.to_slice
      digits (by simpa [digits] using bd) 0#usize (by exact Nat.zero_le _) dst hlen sk a 0 0 0 bs ha
      (by simp [sigPrefix, SLH.concatBlocks])
    refine ⟨out, ?_, hl, ?_⟩
    · simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
        core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
      exact ho
    · rw [bv, sigPrefix, SLH.wotsSign]
      apply congrArg (SLH.concatBlocks p.len)
      funext i
      simp [chainAt, digits]
  · rw [ite_eq_right sha]
    exact batch_sign_correct p suite hx (Bool.eq_false_iff.mpr sha) msg secret seed a sk pos idx
      ha bs ds bd dst hlen

end Fast
