import SignWots

/-! Refinement of Algorithms 9 and 10. Each fork of the XMSS tree computes
the same two children as the serial recursion. The independent sibling
subtrees in the authentication path may also be generated in parallel. -/

open Aeneas Aeneas.Std fast_slh

namespace Fast

private theorem bind_returns {α β : Type} {r : Result α} {k : α → Result β} {y : β}
    (h : Aeneas.Std.bind r k = .ok y) : ∃ x, r = .ok x ∧ k x = .ok y := by
  cases r <;> simp_all

private abbrev XmssInputs (n : Usize) :=
  Aeneas.Std.Array U8 n × Aeneas.Std.Array U8 n × address.Adrs × U32 × U32

private def Preserves {n : Usize} (serial split : U32 → U32 → Result (Aeneas.Std.Array U8 n)) :=
  ∀ i z out, serial i z = .ok out → split i z = .ok out

private theorem fork_correct {n : Usize} (tasks : Parallel) (s : Bool) (len : Usize)
    (sk pk : Aeneas.Std.Array U8 n) (base : address.Adrs)
    (f g : core.ops.function.FnOnce (XmssInputs n) Unit (Aeneas.Std.Array U8 n))
    (hf : Preserves (signing.xmss_serial s len sk pk base)
      (fun i z => f.call_once (sk, pk, base, i, z) ()))
    (hg : Preserves (signing.xmss_serial s len sk pk base)
      (fun i z => g.call_once (sk, pk, base, i, z) ())) :
    Preserves (signing.xmss_serial s len sk pk base) (fun i z => do
      if z ≤ 0#u32 then signing.xmss_serial s len sk pk base i z
      else
        let l ← 2#u32 * i
        let r ← l + 1#u32
        let h ← z - 1#u32
        let (left, right) ← parallel.pair f g (sk, pk, base, l, h) (sk, pk, base, r, h)
        let a ← base.set_type_and_clear address.TREE
        let b ← a.set_tree_height z
        let c ← b.set_tree_index i
        hash.hash_h s pk c left right) := by
  intro i z out serial
  dsimp only
  split
  · exact serial
  · next hz =>
    rw [signing.xmss_serial, ite_eq_right (show z ≠ 0#u32 by scalar_tac)] at serial
    obtain ⟨l, hl, rest⟩ := bind_returns serial
    obtain ⟨h, hh, rest⟩ := bind_returns rest
    obtain ⟨left, hleft, rest⟩ := bind_returns rest
    obtain ⟨r, hr, rest⟩ := bind_returns rest
    obtain ⟨right, hright, rest⟩ := bind_returns rest
    have hp := tasks.pair f g (sk, pk, base, l, h) (sk, pk, base, r, h) left right
      (hf l h left hleft) (hg r h right hright)
    simp only [hl, hr, hh, hp, bind_ok, uncurry_apply_pair]
    exact rest

private theorem xmss_parallel {n : Usize} (tasks : Parallel) (s : Bool) (len : Usize)
    (sk pk : Aeneas.Std.Array U8 n) (base : address.Adrs) :
    Preserves (signing.xmss_serial s len sk pk base) (signing.xmss_node s len sk pk base) := by
  have one : Preserves (signing.xmss_serial s len sk pk base)
      (signing.xmss_level1 s len sk pk base) :=
    fork_correct tasks s len sk pk base
      (signing.xmss_level1.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU8N s n len)
      (signing.xmss_level1.closure_1.Insts.CoreOpsFunctionFnOnceTupleArrayU8N s n len)
      (fun _ _ _ h => h) (fun _ _ _ h => h)
  have two : Preserves (signing.xmss_serial s len sk pk base)
      (signing.xmss_level2 s len sk pk base) :=
    fork_correct tasks s len sk pk base
      (signing.xmss_level2.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU8N s n len)
      (signing.xmss_level2.closure_1.Insts.CoreOpsFunctionFnOnceTupleArrayU8N s n len) one one
  exact fork_correct tasks s len sk pk base
    (signing.xmss_node.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU8N s n len)
    (signing.xmss_node.closure_1.Insts.CoreOpsFunctionFnOnceTupleArrayU8N s n len) two two


/-- All descendants of the input node must fit the 32-bit ADRS index. -/
private theorem xmss_serial_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (st : Stream suite) (wipe : WipeReturns) (secret seed : Node p)
    (a : address.Adrs) (pos : SLH.TreeAddress)
    (ha : (arrayBytes a.bytes).extract 0 16 = posBytes pos)
    (i z : U32) (bound : (i.val + 1) * 2 ^ z.val ≤ 2 ^ 32) :
    ∃ out, signing.xmss_serial (sha2 suite) (us p.len) secret seed a i z = .ok out ∧
      arrayBytes out = SLH.xmssNode p suite (arrayBytes secret) i.val z.val
        (arrayBytes seed) pos := by
  obtain ⟨b, c, t, hb, hc, bc, ht, bt⟩ := init_addresses a pos ha i
  by_cases hz : z = 0#u32
  · subst z
    obtain ⟨out, ho, bo⟩ := wots_keygen_correct p suite hx st wipe secret seed c pos i bc
    refine ⟨out, ?_, bo⟩
    rw [signing.xmss_serial, ite_eq_left rfl, hb, bind_ok, hc, bind_ok, ho]
  · have positive : 0 < z.val := by
      apply Nat.pos_of_ne_zero
      intro eq
      exact hz ((UScalar.eq_equiv _ _).mpr eq)
    obtain ⟨j, hj, bj⟩ := u32_sub_one z positive
    have sz : z.val = j.val + 1 := by omega
    have pow : 2 ^ z.val = 2 ^ j.val * 2 := by rw [sz, Nat.pow_succ]
    have has : (2 * i.val + 2) * 2 ^ j.val ≤ 2 ^ 32 := by
      rw [pow, Nat.mul_comm (2 ^ j.val) 2, ← Nat.mul_assoc,
        Nat.mul_comm (i.val + 1) 2, Nat.mul_add] at bound
      exact bound
    have m : 2 * i.val + 1 < 2 ^ 32 := by
      have hpos := Nat.two_pow_pos j.val
      have b := Nat.le_trans (Nat.le_mul_of_pos_right (2 * i.val + 2) hpos) has
      omega
    obtain ⟨l, hl, bl⟩ := spec_ok_exists (U32.mul_spec (x := 2#u32) (y := i) (by rw [U32.max_eq, show (2#u32).val = 2 by rfl]; omega))
    change l.val = 2 * i.val at bl
    obtain ⟨r, hr, br⟩ := spec_ok_exists (U32.add_spec (x := l) (y := 1#u32) (by rw [U32.max_eq, show (1#u32).val = 1 by rfl]; omega))
    change r.val = l.val + 1 at br
    have lb : (l.val + 1) * 2 ^ j.val ≤ 2 ^ 32 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) has
    have rb : (r.val + 1) * 2 ^ j.val ≤ 2 ^ 32 := by rw [br, bl]; exact has
    obtain ⟨left, hx', bx⟩ := xmss_serial_correct p suite hx st wipe secret seed a pos ha l j lb
    obtain ⟨right, hy', by'⟩ := xmss_serial_correct p suite hx st wipe secret seed a pos ha r j rb
    obtain ⟨a1, a2, ha1, ha2, ba2, _⟩ := tree_update t pos bt z i
    obtain ⟨out, ho, bo⟩ := hash_h_correct p (us_n p) suite hx seed left right a2 pos _ ba2
    refine ⟨out, ?_, ?_⟩
    · rw [signing.xmss_serial, ite_eq_right hz, hl, bind_ok, hj, bind_ok, hx', bind_ok, hr, bind_ok,
        hy', bind_ok, ht, bind_ok, ha1, bind_ok, ha2, bind_ok, ho]
    · rw [bo, bx, by', br, bl, sz, SLH.xmssNode.eq_2]
termination_by z.val
decreasing_by all_goals omega


/-- All descendants of the input node must fit the 32-bit ADRS index. -/
theorem xmss_node_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (st : Stream suite) (wipe : WipeReturns) (secret seed : Node p)
    (a : address.Adrs) (pos : SLH.TreeAddress)
    (ha : (arrayBytes a.bytes).extract 0 16 = posBytes pos)
    (i z : U32) (bound : (i.val + 1) * 2 ^ z.val ≤ 2 ^ 32) :
    ∃ out, signing.xmss_node (sha2 suite) (us p.len) secret seed a i z = .ok out ∧
      arrayBytes out = SLH.xmssNode p suite (arrayBytes secret) i.val z.val
        (arrayBytes seed) pos := by
  obtain ⟨out, ho, bo⟩ := xmss_serial_correct p suite hx st wipe secret seed a pos ha i z bound
  exact ⟨out, xmss_parallel hx.tasks (sha2 suite) (us p.len) secret seed a i z out ho, bo⟩

private def xmssPrefix (p : SLH.Params) (suite : SLH.Suite) (secret seed : Node p)
    (pos : SLH.TreeAddress) (leaf : U32) (wotsBytes : ByteArray) (count : Nat) : ByteArray :=
  wotsBytes ++ SLH.concatBlocks count (fun j =>
    SLH.xmssNode p suite (arrayBytes secret) ((leaf.val >>> j.val) ^^^ 1) j.val
      (arrayBytes seed) pos)

private def pathEntry (p : SLH.Params) (suite : SLH.Suite) (secret seed : Node p)
    (pos : SLH.TreeAddress) (leaf : U32) (j : Nat) (node : Node p) : Prop :=
  arrayBytes node =
    SLH.xmssNode p suite (arrayBytes secret) ((leaf.val >>> j) ^^^ 1) j (arrayBytes seed) pos

private theorem path_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (st : Stream suite) (wipe : WipeReturns) (secret seed : Node p)
    (pos : SLH.TreeAddress) (a : address.Adrs) (ha : (arrayBytes a.bytes).extract 0 16 = posBytes pos)
    (leaf : U32) (hLeaf : leaf.val < 2 ^ p.h') :
    ∃ path, parallel.map (us p.h')
      (signing.xmss_sign.closure.Insts.CoreOpsFunctionFnTupleUsizeArrayU8N
        (sha2 suite) (us p.n) (us p.h') (us p.len)) (leaf, secret, seed, a) = .ok path ∧
      ∀ j (hj : j < path.val.length), pathEntry p suite secret seed pos leaf j path.val[j] := by
  apply hx.tasks.map (P := pathEntry p suite secret seed pos leaf)
  intro i cond
  rw [us_hp] at cond
  have small : p.h' ≤ 9 := by cases p <;> decide
  obtain ⟨shift, hshift, bshift⟩ := shift_right32 leaf i (by omega)
  let sibling := shift ^^^ 1#u32
  let height := UScalar.cast .U32 i
  have index : sibling.val = (leaf.val >>> i.val) ^^^ 1 := by
    rw [show sibling = shift ^^^ 1#u32 by rfl, UScalar.val_xor, bshift]
    rfl
  have hheight : height.val = i.val := cast32 i (by omega)
  have powEq : 2 ^ p.h' = 2 ^ (p.h' - i.val) * 2 ^ i.val := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have idxBound : (sibling.val + 1) * 2 ^ height.val ≤ 2 ^ 32 := by
    have sBound : leaf.val >>> i.val < 2 ^ (p.h' - i.val) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← powEq]
      exact hLeaf
    have sib := Nat.xor_lt_two_pow sBound (show 1 < 2 ^ (p.h' - i.val) by
      obtain ⟨a, eq⟩ := Nat.exists_eq_succ_of_ne_zero (show p.h' - i.val ≠ 0 by omega)
      rw [eq, Nat.pow_succ]; have := Nat.two_pow_pos a; omega)
    rw [index, hheight]
    calc
      _ ≤ 2 ^ (p.h' - i.val) * 2 ^ i.val := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ p.h' := powEq.symm
      _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨node, ho, bo⟩ := xmss_node_correct p suite hx st wipe secret seed a pos ha sibling height idxBound
  refine ⟨node, ?_, ?_⟩
  · change (do
      let q ← leaf >>> i
      let sibling ← lift (q ^^^ 1#u32)
      let height ← lift (UScalar.cast .U32 i)
      signing.xmss_node (sha2 suite) (us p.len) secret seed a sibling height) = _
    simp only [hshift, bind_tc_ok, lift]
    exact ho
  · rw [index, hheight] at bo
    exact bo

private theorem xmss_sign_loop_correct (p : SLH.Params) (suite : SLH.Suite)
    (secret seed : Node p) (pos : SLH.TreeAddress) (leaf : U32)
    (path : Aeneas.Std.Array (Node p) (us p.h'))
    (entries : ∀ j (hj : j < path.val.length), pathEntry p suite secret seed pos leaf j path.val[j])
    (wotsBytes : ByteArray)
    (dst : Slice U8) (hlen : dst.length = p.xmssBytes)
    (i : Usize) (hi : i.val ≤ p.h')
    (pre : (sliceBytes dst).extract 0 (p.wotsBytes + i.val * p.n) =
      xmssPrefix p suite secret seed pos leaf wotsBytes i.val) :
    ∃ out, signing.xmss_sign_loop ⟨i, us p.h'⟩ dst (us p.wotsBytes) path = .ok out ∧
      out.length = p.xmssBytes ∧
      sliceBytes out = xmssPrefix p suite secret seed pos leaf wotsBytes p.h' := by
  have layout : p.xmssBytes = p.wotsBytes + p.h' * p.n := by
    simp [SLH.Params.xmssBytes, SLH.Params.wotsBytes, Nat.add_mul]
  by_cases cond : i.val < p.h'
  · obtain ⟨j, hn, hj⟩ := next_step i (us p.h') (by simpa)
    obtain ⟨node, ho, hn'⟩ := spec_ok_exists (Array.index_usize_spec path i (by simpa))
    have bo : pathEntry p suite secret seed pos leaf i.val node := by
      rw [hn']
      apply entries
    unfold pathEntry at bo
    have bound : p.wotsBytes + (i.val + 1) * p.n ≤ p.xmssBytes := by
      rw [layout]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    rw [Nat.add_mul, Nat.one_mul] at bound
    have limit : p.xmssBytes ≤ Usize.max := by rw [← us_xmssBytes p]; scalar_tac
    obtain ⟨off, hoff, boff⟩ := spec_ok_exists (Usize.mul_spec (x := i) (y := us p.n)
      (by rw [us_n]; omega))
    rw [us_n] at boff
    obtain ⟨lo, hlo, blo⟩ := spec_ok_exists (Usize.add_spec (x := us p.wotsBytes) (y := off)
      (by rw [us_wotsBytes]; omega))
    rw [us_wotsBytes] at blo
    obtain ⟨up, hup, bup⟩ := spec_ok_exists (Usize.add_spec (x := lo) (y := us p.n)
      (by rw [us_n]; omega))
    obtain ⟨part, back, hm, hw, hl, bv⟩ := write_node dst lo up node bup (by rw [bup, us_n]; omega)
    have nextPre : (sliceBytes (back node.to_slice)).extract 0 (p.wotsBytes + j.val * p.n) =
        xmssPrefix p suite secret seed pos leaf wotsBytes j.val := by
      rw [bup, blo, boff, pre, bo, us_n] at bv
      rw [hj, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, xmssPrefix, SLH.concatBlocks_succ, ← ByteArray.append_assoc]
      simpa only [xmssPrefix, Fin.val_castSucc, Fin.val_last] using bv
    obtain ⟨out, hfin, hlen', bfin⟩ := xmss_sign_loop_correct p suite secret seed pos
      leaf path entries wotsBytes (back node.to_slice) (hl.trans hlen) j (by omega) nextPre
    refine ⟨out, ?_, hlen', bfin⟩
    have stepBody : signing.xmss_sign_loop.body (us p.wotsBytes) path
        ⟨i, us p.h'⟩ dst = .ok (.cont (⟨j, us p.h'⟩, back node.to_slice)) := by
      simp only [signing.xmss_sign_loop.body, hn, Aeneas.Std.uncurry, bind_ok, lift, hoff,
        hlo, ho, hup, Slice.index_mut_SliceIndexRangeUsizeSliceInst, hm, hw]
    rw [signing.xmss_sign_loop, loop]
    simp only [stepBody, bind_ok]
    exact hfin
  · have e : i = us p.h' := (UScalar.eq_equiv _ _).mpr (by rw [us_hp]; omega)
    subst i
    refine ⟨dst, ?_, hlen, ?_⟩
    · rw [signing.xmss_sign_loop, loop]
      simp only [signing.xmss_sign_loop.body, next_done, bind_ok, Aeneas.Std.uncurry]
    · rw [us_hp, ← layout, ← hlen, ← sliceBytes_size, ByteArray.extract_zero_size] at pre
      exact pre
termination_by p.h' - i.val
decreasing_by omega

theorem xmss_sign_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (st : Stream suite) (wipe : WipeReturns) (msg secret seed : Node p)
    (pos : SLH.TreeAddress) (a : address.Adrs) (ha : (arrayBytes a.bytes).extract 0 16 = posBytes pos)
    (leaf : U32) (hLeaf : leaf.val < 2 ^ p.h') (dst : Slice U8) (hlen : dst.length = p.xmssBytes) :
    ∃ out, signing.xmss_sign (sha2 suite) (us p.h') (us p.len) msg secret seed a leaf dst = .ok out ∧
      out.length = p.xmssBytes ∧
      sliceBytes out = SLH.xmssSign p suite (arrayBytes msg) (arrayBytes secret)
        leaf.val (arrayBytes seed) pos := by
  obtain ⟨b, c, _, hb, hc, bc, _, _⟩ := init_addresses a pos ha leaf
  obtain ⟨part, back, hp, hpart, hback⟩ := slice_mut_to dst (us p.wotsBytes)
    (by rw [us_wotsBytes, hlen]; cases p <;> decide)
  obtain ⟨wotsSig, hw, hl, bw⟩ :=
    wots_sign_correct p suite hx wipe msg secret seed c pos leaf bc part (by simpa using hpart)
  have bh := hback wotsSig (by rw [hl, hpart, us_wotsBytes])
  have slen : (back wotsSig).length = p.xmssBytes := by
    have h := congrArg ByteArray.size bh
    simp only [ByteArray.size_append, ByteArray.size_extract, sliceBytes_size, hl, hlen, us_wotsBytes] at h
    have : p.wotsBytes ≤ p.xmssBytes := by cases p <;> decide
    omega
  have pre : (sliceBytes (back wotsSig)).extract 0 (p.wotsBytes + (0#usize).val * p.n) =
      xmssPrefix p suite secret seed pos leaf (sliceBytes wotsSig) (0#usize).val := by
    rw [bh, show (0#usize).val = 0 by rfl, Nat.zero_mul, Nat.add_zero,
      ByteArray.extract_append_eq_left (by simp [hl]), xmssPrefix]
    simp [SLH.concatBlocks]
  obtain ⟨path, ep, entries⟩ := path_correct p suite hx st wipe secret seed pos a ha leaf hLeaf
  obtain ⟨out, ho, hlen', bo⟩ := xmss_sign_loop_correct p suite secret seed pos
    leaf path entries (sliceBytes wotsSig) (back wotsSig) slen 0#usize (Nat.zero_le _) pre
  refine ⟨out, ?_, hlen', ?_⟩
  · simp only [signing.xmss_sign, mul_eq (us p.len) (us p.n) (us p.wotsBytes)
      (by rw [us_len, us_n, us_wotsBytes]; rfl), hb, hc, bind_ok, Aeneas.Std.uncurry,
      Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hp, hw, ep, ho]
  · rw [bo, xmssPrefix, bw]
    rfl


end Fast
