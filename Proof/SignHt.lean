import SignXmss

open Aeneas Aeneas.Std fast_slh

namespace Fast

private theorem ht_sign_loop_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (st : Stream suite) (wipe : WipeReturns) (secret seed : Node p)
    (above : Nat) (i : Usize) (hi : i.val + above + 1 = p.d)
    (tree : U64) (leaf : U32) (hleaf : leaf.val < 2 ^ p.h') (msg : Node p)
    (dst : Slice U8) (hlen : dst.length = htBytes p) :
    ∃ out, hypertree.ht_sign_loop (sha2 suite) (us p.d) (us p.h') (us p.len) ⟨i, us p.d⟩ secret seed
        tree leaf dst (us p.xmssBytes) (mask p) msg = .ok out ∧
      out.length = htBytes p ∧ sliceBytes out = (sliceBytes dst).extract 0 (i.val * p.xmssBytes) ++
        SLH.htSignLayers p suite (arrayBytes msg) (arrayBytes secret) (arrayBytes seed)
          ⟨i.val, tree.val⟩ leaf.val above := by
  obtain ⟨j, hn, hj⟩ := next_step i (us p.d) (by rw [us_d]; omega)
  obtain ⟨a, b, c, ha, hb, hc, bc⟩ := layer_address p i tree (by omega)
  have cap : htBytes p ≤ Usize.max := by rw [← us_htBytes p]; scalar_tac
  have bound : j.val * p.xmssBytes ≤ htBytes p :=
    Nat.mul_le_mul_right _ (show j.val ≤ p.d by omega)
  obtain ⟨lo, hlo, blo⟩ := spec_ok_exists (Usize.mul_spec (x := i) (y := us p.xmssBytes) (by
    rw [us_xmssBytes]; exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : i.val ≤ j.val)) (Nat.le_trans bound cap)))
  obtain ⟨up, hup, bup⟩ := spec_ok_exists (Usize.mul_spec (x := j) (y := us p.xmssBytes)
    (by rw [us_xmssBytes]; omega))
  rw [us_xmssBytes] at blo bup
  have width : up.val = lo.val + p.xmssBytes := by rw [bup, hj, Nat.add_mul, Nat.one_mul, blo]
  obtain ⟨part, back, hm, hp, bb⟩ := slice_mut dst lo up (by omega) (by omega)
  obtain ⟨sig, hs, slen, bs⟩ := xmss_sign_correct p suite hx st wipe msg secret seed _ c bc leaf hleaf part (by omega)
  have newBytes := bb sig (by omega)
  have newLen : (back sig).length = htBytes p := by
    have h := congrArg ByteArray.size newBytes
    simp only [ByteArray.size_append, ByteArray.size_extract, sliceBytes_size, hlen, slen] at h
    omega
  have prefixBytes : (sliceBytes (back sig)).extract 0 (j.val * p.xmssBytes) =
      (sliceBytes dst).extract 0 (i.val * p.xmssBytes) ++ sliceBytes sig := by
    rw [← bup, newBytes, ByteArray.extract_append_eq_left (by
      simp only [ByteArray.size_append, ByteArray.size_extract, sliceBytes_size, hlen, slen, Nat.sub_zero]
      omega), blo]
  obtain ⟨next, hnext, bnext⟩ := parent_tree p tree
  let body := hypertree.ht_sign_loop.body (sha2 suite) (us p.d) (us p.h') (us p.len) secret seed (us p.xmssBytes)
    (mask p) ⟨i, us p.d⟩ tree leaf dst msg
  have stepBody (m : Node p)
      (hm' : (if j < us p.d then hypertree.xmss_pk_from_sig (sha2 suite) (us p.h') (us p.len) leaf sig msg seed c
              else .ok msg) = .ok m) :
      body = .ok (.cont (⟨j, us p.d⟩, next, parentLeaf p tree, back sig, m)) := by
    dsimp only [body]
    simp only [hypertree.ht_sign_loop.body, hn, Aeneas.Std.uncurry, bind_ok, ha, lift, hb, hc, hlo,
      add_eq i 1#usize j hj.symm, hup, Slice.index_mut_SliceIndexRangeUsizeSliceInst, hm, hs, hm',
      parentLeaf, hnext]
  cases above with
  | zero =>
    have endIt : j = us p.d := (UScalar.eq_equiv _ _).mpr (by rw [us_d]; omega)
    subst j
    have done := stepBody msg (by simp)
    refine ⟨back sig, ?_, newLen, ?_⟩
    · rw [hypertree.ht_sign_loop, loop]
      dsimp only [body] at done
      simp only [done, bind_ok]
      rw [loop]
      simp only [hypertree.ht_sign_loop.body, next_done, Aeneas.Std.uncurry, bind_ok]
    · rw [us_d, show p.d * p.xmssBytes = (sliceBytes (back sig)).size by simp [htBytes, newLen],
        ByteArray.extract_zero_size, bs] at prefixBytes
      rw [prefixBytes, SLH.htSignLayers.eq_1]
  | succ above =>
    obtain ⟨root, hr, br⟩ := xmss_correct p suite hx (wots_pk_from_sig_correct p suite hx st)
      leaf sig msg seed c _ (by simpa using slen) bc
    have less : j < us p.d := (UScalar.lt_equiv _ _).mpr (by rw [us_d]; omega)
    have done := stepBody root (by rw [ite_eq_left less, hr])
    have hnew : (parentLeaf p tree).val < 2 ^ p.h' := by rw [parent_leaf]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    obtain ⟨out, ho, hlen', bo⟩ := ht_sign_loop_correct p suite hx st wipe secret seed above j (by omega)
      next (parentLeaf p tree) hnew root (back sig) newLen
    refine ⟨out, ?_, hlen', ?_⟩
    · rw [hypertree.ht_sign_loop, loop]
      dsimp only [body] at done
      simp only [done, bind_ok]
      exact ho
    · rw [bo, prefixBytes, bs, br, bs, bnext, hj, parent_leaf, SLH.htSignLayers.eq_2, ByteArray.append_assoc]
termination_by above

theorem ht_sign_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (st : Stream suite) (wipe : WipeReturns) (msg secret seed : Node p)
    (tree : U64) (leaf : U32) (hleaf : leaf.val < 2 ^ p.h')
    (dst : Slice U8) (hlen : dst.length = htBytes p) :
    ∃ out, hypertree.ht_sign (sha2 suite) (us p.d) (us p.h') (us p.len) msg secret seed tree leaf dst = .ok out ∧
      out.length = htBytes p ∧
      sliceBytes out = SLH.htSign p suite (arrayBytes msg) (arrayBytes secret) (arrayBytes seed)
        tree.val leaf.val := by
  have len : dst.len = us (htBytes p) := by rw [UScalar.eq_equiv]; simpa using hlen
  obtain ⟨out, ho, hl, bo⟩ := ht_sign_loop_correct p suite hx st wipe secret seed (p.d - 1)
    0#usize (by cases p <;> rfl) tree leaf hleaf msg dst hlen
  refine ⟨out, ?_, hl, ?_⟩
  · let power : U64 := ⟨BitVec.ofNat 64 (2 ^ p.h')⟩
    have sh : (1#u64 <<< us p.h' : Result U64) = .ok power := by cases p <;> rfl
    have sub : (power - 1#u64 : Result U64) = .ok (mask p) := by cases p <;> rfl
    simp only [hypertree.ht_sign, add_eq (us p.len) (us p.h') (us (p.len + p.h')) (by cases p <;> rfl),
      mul_eq (us (p.len + p.h')) (us p.n) (us p.xmssBytes) (by cases p <;> rfl),
      mul_eq (us p.d) (us p.xmssBytes) (us (htBytes p)) (by rw [us_d, us_xmssBytes, us_htBytes]; rfl),
      len, massert, ↓reduceIte, sh, sub, bind_ok, ho]
  · simpa [SLH.htSign, show (0#usize).val = 0 by rfl] using bo

end Fast
