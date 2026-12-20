import SignWrite

open Aeneas Aeneas.Std fast_slh

namespace Fast

private theorem fors_secret_address (pos : SLH.TreeAddress) (kp : Nat)
    (a : address.Adrs) (ha : Fors.Tree a pos kp) :
    ∃ b x c, a.set_type_and_clear address.FORS_PRF = .ok b ∧ a.get_key_pair_address = .ok x ∧
      b.set_key_pair_address x = .ok c ∧
      ∀ idx, ∃ d, c.set_tree_index idx = .ok d ∧
        arrayBytes d.bytes = (SLH.Address.forsPrf kp idx.val).encode pos := by
  obtain ⟨height, index, addr⟩ := ha
  obtain ⟨b, hb, bb⟩ := set_type_and_clear_correct a address.FORS_PRF
  obtain ⟨x, hx', bx⟩ := get_key_pair_address_correct a
  obtain ⟨c, hc, bc⟩ := set_key_pair_address_correct b x
  have key : SLH.toByte x.val 4 = SLH.toByte kp 4 := by
    rw [bx, addr]
    simp only [SLH.Address.encode, SLH.Address.words]
    have split (pre rest : ByteArray) (h : pre.size = 20) :
        (pre ++ SLH.toByte kp 4 ++ rest).extract 20 24 = SLH.toByte kp 4 := by
      rw [ByteArray.append_assoc, ByteArray.extract_append_size_add'
        (k := 20) (i := 0) (j := 4) h.symm, ByteArray.extract_append_eq_left (by simp)]
    rw [ByteArray.append_assoc (b := SLH.toByte height 4), split _ _ (by simp)]
  rw [bb, addr, extract_prefix, ByteArray.extract_append_eq_left (by simp)] at bc
  have zeroTail (pre : ByteArray) (h : pre.size = 20) :
      (pre ++ SLH.toByte 0 12).extract 24 32 = SLH.toByte 0 4 ++ SLH.toByte 0 4 :=
    ByteArray.extract_append_size_add' (k := 20) (i := 4) (j := 12) h.symm
  rw [zeroTail _ (by simp), key] at bc
  refine ⟨b, x, c, hb, hx', hc, ?_⟩
  intro idx
  obtain ⟨d, hd, bd⟩ := set_tree_index_correct c idx
  rw [bc] at bd
  rw [← ByteArray.append_assoc, ByteArray.extract_append_eq_left (by simp), address.FORS_PRF] at bd
  exact ⟨d, hd, bd⟩

private theorem fors_secret_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (secret seed : Node p) (pos : SLH.TreeAddress) (kp : Nat) (a : address.Adrs)
    (ha : Fors.Tree a pos kp) (idx : U32) :
    ∃ sk, fors.fors_sk_gen (sha2 suite) secret seed a idx = .ok sk ∧
      arrayBytes sk = SLH.forsSkGen p suite (arrayBytes secret) (arrayBytes seed) pos kp idx.val := by
  obtain ⟨b, x, c, hb, hx', hc, addr⟩ := fors_secret_address pos kp a ha
  obtain ⟨d, hd, bd⟩ := addr idx
  obtain ⟨sk, hsk, bsk⟩ := prf_correct p suite hx seed secret d pos (.forsPrf kp idx.val) bd
  exact ⟨sk, by simp only [fors.fors_sk_gen, hb, hx', hc, hd, bind_ok, hsk], bsk⟩

/-- Both children fit in the 32-bit tree index, and inherit the bound
on the rightmost leaf of the subtree. -/
private theorem child_indices (i z : U32) (positive : 0 < z.val)
    (bound : (i.val + 1) * 2 ^ z.val ≤ 2 ^ 32) :
    ∃ l r j : U32, 2#u32 * i = Result.ok l ∧ l + 1#u32 = Result.ok r ∧
      z - 1#u32 = Result.ok j ∧ l.val = 2 * i.val ∧ r.val = l.val + 1 ∧
      z.val = j.val + 1 ∧ (l.val + 1) * 2 ^ j.val ≤ 2 ^ 32 ∧
      (r.val + 1) * 2 ^ j.val ≤ 2 ^ 32 := by
  obtain ⟨j, hj, bj⟩ := u32_sub_one z positive
  have sz : z.val = j.val + 1 := by omega
  have pow : 2 ^ z.val = 2 ^ j.val * 2 := by rw [sz, Nat.pow_succ]
  have has : (2 * i.val + 2) * 2 ^ j.val ≤ 2 ^ 32 := by
    rw [pow, Nat.mul_comm (2 ^ j.val) 2, ← Nat.mul_assoc,
      Nat.mul_comm (i.val + 1) 2, Nat.mul_add] at bound
    exact bound
  have m : 2 * i.val + 1 < 2 ^ 32 := by
    have b := Nat.le_trans (Nat.le_mul_of_pos_right (2 * i.val + 2) (Nat.two_pow_pos j.val)) has
    omega
  obtain ⟨l, hl, bl⟩ := spec_ok_exists (U32.mul_spec (x := 2#u32) (y := i)
    (by rw [U32.max_eq, show (2#u32).val = 2 by rfl]; omega))
  change l.val = 2 * i.val at bl
  obtain ⟨r, hr, br⟩ := spec_ok_exists (U32.add_spec (x := l) (y := 1#u32)
    (by rw [U32.max_eq, show (1#u32).val = 1 by rfl]; omega))
  change r.val = l.val + 1 at br
  have lb : (l.val + 1) * 2 ^ j.val ≤ 2 ^ 32 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) has
  have rb : (r.val + 1) * 2 ^ j.val ≤ 2 ^ 32 := by rw [br, bl]; exact has
  exact ⟨l, r, j, hl, hr, hj, bl, br, sz, lb, rb⟩

/-- A height-two subtree covers four consecutive leaves. In particular both
the multiplication and the lane offset fit the Rust index type. -/
private theorem lane_index (i j : U32) (bound : (i.val + 1) * 4 ≤ 2 ^ 32) (hj : j.val < 4) :
    ∃ base idx, 4#u32 * i = Result.ok base ∧ base + j = Result.ok idx ∧
      idx.val = 4 * i.val + j.val := by
  obtain ⟨base, eb, hb⟩ := spec_ok_exists (U32.mul_spec (x := 4#u32) (y := i)
    (by rw [U32.max_eq, show (4#u32).val = 4 by rfl]; omega))
  change base.val = 4 * i.val at hb
  obtain ⟨idx, ei, hi⟩ := spec_ok_exists (U32.add_spec (x := base) (y := j)
    (by rw [U32.max_eq]; omega))
  exact ⟨base, idx, eb, ei, by rw [hi, hb]⟩

/-- The first batch derives the four secret values. The second hashes each
with its FORS_TREE address. The remaining three H calls use the tree order
of Algorithm 15. -/
private theorem fors_four_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (hs : sha2 suite = false) (secret seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (a : address.Adrs) (ha : Fors.Tree a pos kp) (i : U32) (bound : (i.val + 1) * 4 ≤ 2 ^ 32) :
    ∃ out, signing.fors_four secret seed a i = .ok out ∧
      arrayBytes out = SLH.forsNode p suite (arrayBytes secret) i.val 2 (arrayBytes seed) pos kp := by
  obtain ⟨b, x, c, hb, hx', hc, addr⟩ := fors_secret_address pos kp a ha
  have empty : arrayBytes (Aeneas.Std.Array.empty U8) = ByteArray.empty := rfl
  have lane (j : Usize) (hj : j.val < 4) :
      ∃ base idx, 4#u32 * i = Result.ok base ∧ base + UScalar.cast .U32 j = Result.ok idx ∧
        idx.val = 4 * i.val + j.val := by
    have hcast := cast32 j (by omega)
    simpa only [hcast] using lane_index i (UScalar.cast .U32 j) bound (by omega)
  obtain ⟨keys, ek, bk⟩ := hx.batch p hs (Or.inl rfl)
    (signing.fors_four.closure.Insts.CoreOpsFunctionFnPairUsizeArrayU8NOptionTupleArrayU832ArrayU8NArrayU80
      (us p.n)) seed (Array.repeat 4#usize (Array.repeat (us p.n) 0#u8)) (c, i, secret)
    (fun j v => v = SLH.forsSkGen p suite (arrayBytes secret) (arrayBytes seed) pos kp (4 * i.val + j))
    (by
      intro j hj
      obtain ⟨base, idx, eb, ei, hi⟩ := lane j (by simpa using hj)
      obtain ⟨d, ed, bd⟩ := addr idx
      refine ⟨some (d.bytes, secret, Aeneas.Std.Array.empty U8), ?_, ?_⟩
      · simp only [Aeneas.Std.uncurry,
          signing.fors_four.closure.Insts.CoreOpsFunctionFnPairUsizeArrayU8NOptionTupleArrayU832ArrayU8NArrayU80.call,
          eb, lift, bind_ok, ei, ed, address.Adrs.as_bytes]
      · simp only [batchDigest, bd, hi, empty, ByteArray.append_empty]
        cases suite with
        | shake => rfl
        | sha2 => contradiction)
  obtain ⟨leaves, el, bl⟩ := hx.batch p hs (Or.inl rfl)
    (signing.fors_four.closure_1.Insts.CoreOpsFunctionFnPairUsizeArrayU8NOptionTupleArrayU832ArrayU8NArrayU80
      (us p.n)) seed keys (a, i)
    (fun j v => v = SLH.forsNode p suite (arrayBytes secret) (4 * i.val + j) 0 (arrayBytes seed) pos kp)
    (by
      intro j hj
      obtain ⟨base, idx, eb, ei, hi⟩ := lane j (by simpa using hj)
      obtain ⟨d, e, ed, ee, be⟩ := Fors.setNode a pos kp ha 0#u32 idx
      refine ⟨some (e.bytes, keys.val[j.val], Aeneas.Std.Array.empty U8), ?_, ?_⟩
      · simp only [Aeneas.Std.uncurry,
          signing.fors_four.closure_1.Insts.CoreOpsFunctionFnPairUsizeArrayU8NOptionTupleArrayU832ArrayU8NArrayU80.call,
          ed, eb, lift, bind_ok, ei, ee, address.Adrs.as_bytes]
      · simp only [batchDigest, be, hi, bk, empty, ByteArray.append_empty]
        cases suite with
        | shake => rfl
        | sha2 => contradiction)
  have get (j : Usize) (hj : j.val < 4) :
      ∃ v, leaves.index_usize j = .ok v ∧ arrayBytes v =
        SLH.forsNode p suite (arrayBytes secret) (4 * i.val + j.val) 0 (arrayBytes seed) pos kp := by
    obtain ⟨v, ev, bv⟩ := spec_ok_exists (Array.index_usize_spec leaves j (by simpa using hj))
    exact ⟨v, ev, by rw [bv]; apply bl⟩
  obtain ⟨v₀, e₀, h₀⟩ := get 0#usize (by decide)
  obtain ⟨v₁, e₁, h₁⟩ := get 1#usize (by decide)
  obtain ⟨v₂, e₂, h₂⟩ := get 2#usize (by decide)
  obtain ⟨v₃, e₃, h₃⟩ := get 3#usize (by decide)
  obtain ⟨l, r, _, hl, hr, _, lv, rv, _⟩ := child_indices i 2#u32 (by decide) bound
  obtain ⟨a₁, a₂, he₁, he₂, be₂⟩ := Fors.setNode a pos kp ha 1#u32 l
  obtain ⟨left, ex, bx⟩ := hash_h_correct p (us_n p) suite hx seed v₀ v₁ a₂ pos _ be₂
  obtain ⟨a₃, a₄, he₃, he₄, be₄⟩ := Fors.setNode a₂ pos kp ⟨_, _, be₂⟩ 1#u32 r
  obtain ⟨right, ey, by'⟩ := hash_h_correct p (us_n p) suite hx seed v₂ v₃ a₄ pos _ be₄
  obtain ⟨a₅, a₆, he₅, he₆, be₆⟩ := Fors.setNode a₄ pos kp ⟨_, _, be₄⟩ 2#u32 i
  obtain ⟨out, eo, bo⟩ := hash_h_correct p (us_n p) suite hx seed left right a₆ pos _ be₆
  rw [hs] at ex ey eo
  refine ⟨out, ?_, ?_⟩
  · simp only [signing.fors_four, hb, hx', hc, ek, el, he₁, hl, he₂, e₀, e₁, ex, he₃, hr,
      he₄, e₂, e₃, ey, he₅, he₆, eo, bind_ok]
  · rw [bo, bx, by', h₀, h₁, h₂, h₃, rv, lv, show 4 * i.val = 2 * (2 * i.val) by omega]
    rfl

private theorem fors_serial_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite) (wipe : WipeReturns)
    (secret seed : Node p) (pos : SLH.TreeAddress) (kp : Nat) (a : address.Adrs)
    (ha : Fors.Tree a pos kp) (i z : U32) (bound : (i.val + 1) * 2 ^ z.val ≤ 2 ^ 32) :
    ∃ out, signing.fors_serial (sha2 suite) secret seed a i z = .ok out ∧
      arrayBytes out = SLH.forsNode p suite (arrayBytes secret) i.val z.val
        (arrayBytes seed) pos kp := by
  obtain ⟨b, c, hb, hc, bc⟩ := Fors.setNode a pos kp ha z i
  by_cases hz : z = 0#u32
  · subst z
    obtain ⟨sk, hsk, bsk⟩ := fors_secret_correct p suite hx secret seed pos kp a ha i
    obtain ⟨leaf, hleaf, bleaf⟩ := hash_f_correct p (us_n p) suite hx seed sk c pos _ bc
    obtain ⟨_, he⟩ := wipe sk
    refine ⟨leaf, ?_, ?_⟩
    · simp only [signing.fors_serial, hb, hc, bind_ok, ↓reduceIte, hsk, hleaf, he]
    · rw [bleaf, bsk]
      rfl
  · by_cases batch : sha2 suite = false ∧ z = 2#u32
    · obtain ⟨hs, rfl⟩ := batch
      obtain ⟨out, eo, bo⟩ := fors_four_correct p suite hx hs secret seed pos kp a ha i bound
      refine ⟨out, ?_, bo⟩
      rw [signing.fors_serial, hb, bind_ok, hc, bind_ok, ite_eq_right hz,
        ite_eq_right (by simp [hs]), ite_eq_left rfl, eo]
    have positive : 0 < z.val := by
      apply Nat.pos_of_ne_zero
      intro eq
      exact hz ((UScalar.eq_equiv _ _).mpr eq)
    obtain ⟨l, r, j, hl, hr, hj, bl, br, sz, lb, rb⟩ := child_indices i z positive bound
    obtain ⟨left, hx', bx⟩ := fors_serial_correct p suite hx wipe secret seed pos kp a ha l j lb
    obtain ⟨right, hy', by'⟩ := fors_serial_correct p suite hx wipe secret seed pos kp a ha r j rb
    obtain ⟨out, ho, bo⟩ := hash_h_correct p (us_n p) suite hx seed left right c pos _ bc
    refine ⟨out, ?_, ?_⟩
    · rw [signing.fors_serial, hb, bind_ok, hc, bind_ok, ite_eq_right hz]
      simp only [hl, hj, hx', hr, hy', ho, bind_ok]
      split
      · rfl
      · rename_i h
        rw [ite_eq_right (fun hz' => batch ⟨Bool.eq_false_iff.mpr h, hz'⟩)]
    · rw [bo, bx, by', br, bl, sz, SLH.forsNode.eq_2]
termination_by z.val
decreasing_by all_goals omega


private abbrev ForsFn (p : SLH.Params) :=
  Node p → Node p → address.Adrs → U32 → U32 → Result (Node p)

private def subtree {p : SLH.Params} (child : ForsFn p) :
    core.ops.function.FnOnce (Node p × Node p × address.Adrs × U32 × U32) Unit (Node p) where
  call_once c _ :=
    let (sk, pk, a, i, h) := c
    child sk pk a i h

/-- The common body of each macro-generated fork level. Its three uses below
are definitionally equal to the extracted functions, including both closures. -/
private noncomputable def fork {p : SLH.Params} (suite : SLH.Suite) (child : ForsFn p) : ForsFn p :=
  fun sk pk a i z => do
    if z ≤ 5#u32 then signing.fors_serial (sha2 suite) sk pk a i z
    else
      let l ← 2#u32 * i
      let r ← l + 1#u32
      let h ← z - 1#u32
      let (left, right) ← parallel.pair (subtree child) (subtree child)
        (sk, pk, a, l, h) (sk, pk, a, r, h)
      let b ← a.set_tree_height z
      let c ← b.set_tree_index i
      hash.hash_h (sha2 suite) pk c left right

private def CorrectSubtree (p : SLH.Params) (suite : SLH.Suite) (secret seed : Node p)
    (pos : SLH.TreeAddress) (kp : Nat) (a : address.Adrs) (f : ForsFn p) : Prop :=
  ∀ i z : U32, (i.val + 1) * 2 ^ z.val ≤ 2 ^ 32 →
    ∃ out, f secret seed a i z = .ok out ∧
      arrayBytes out = SLH.forsNode p suite (arrayBytes secret) i.val z.val
        (arrayBytes seed) pos kp

private theorem fork_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (wipe : WipeReturns) (secret seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (a : address.Adrs) (ha : Fors.Tree a pos kp) (child : ForsFn p)
    (hc : CorrectSubtree p suite secret seed pos kp a child) :
    CorrectSubtree p suite secret seed pos kp a (fork suite child) := by
  intro i z bound
  by_cases small : z ≤ 5#u32
  · simp only [fork, ite_eq_left small]
    exact fors_serial_correct p suite hx wipe secret seed pos kp a ha i z bound
  have positive : 0 < z.val := by
    rw [UScalar.le_equiv] at small
    omega
  obtain ⟨l, r, j, hl, hr, hj, bl, br, sz, lb, rb⟩ := child_indices i z positive bound
  obtain ⟨left, hx', bx⟩ := hc l j lb
  obtain ⟨right, hy', by'⟩ := hc r j rb
  have joined := hx.tasks.pair (subtree child) (subtree child)
    (secret, seed, a, l, j) (secret, seed, a, r, j) left right hx' hy'
  obtain ⟨b, c, hb, hi, bc⟩ := Fors.setNode a pos kp ha z i
  obtain ⟨out, ho, bo⟩ := hash_h_correct p (us_n p) suite hx seed left right c pos _ bc
  refine ⟨out, ?_, ?_⟩
  · simp only [fork, ite_eq_right small, hl, hr, hj, bind_ok, joined, Aeneas.Std.uncurry, hb, hi, ho]
  · rw [bo, bx, by', br, bl, sz, SLH.forsNode.eq_2]

theorem fors_node_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite) (wipe : WipeReturns)
    (secret seed : Node p) (pos : SLH.TreeAddress) (kp : Nat) (a : address.Adrs)
    (ha : Fors.Tree a pos kp) (i z : U32) (bound : (i.val + 1) * 2 ^ z.val ≤ 2 ^ 32) :
    ∃ out, signing.fors_node (sha2 suite) secret seed a i z = .ok out ∧
      arrayBytes out = SLH.forsNode p suite (arrayBytes secret) i.val z.val
        (arrayBytes seed) pos kp := by
  have step := fork_correct p suite hx wipe secret seed pos kp a ha
  have base := fors_serial_correct p suite hx wipe secret seed pos kp a ha
  have level1 := step (signing.fors_serial (sha2 suite)) base
  have level2 := step (signing.fors_level1 (sha2 suite)) level1
  exact step (signing.fors_level2 (sha2 suite)) level2 i z bound

private def forsAuth (p : SLH.Params) (suite : SLH.Suite) (secret seed : Node p) (pos : SLH.TreeAddress)
    (kp leaf count : Nat) : ByteArray :=
  SLH.concatBlocks count (fun h =>
    SLH.forsNode p suite (arrayBytes secret) ((leaf >>> h.val) ^^^ 1) h.val
      (arrayBytes seed) pos kp)

private theorem fors_sign_inner (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (wipe : WipeReturns) (secret seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (a : address.Adrs) (ha : Fors.Tree a pos kp) (leaf : U32)
    (start : Usize) (dst : Slice U8) (hlen : dst.length = p.forsBytes)
    (fit : start.val + Fors.width p ≤ p.forsBytes)
    (i : Usize) (hi : i.val ≤ p.a) (pre : ByteArray)
    (bp : (sliceBytes dst).extract 0 (start.val + (i.val + 1) * p.n) =
      pre ++ forsAuth p suite secret seed pos kp leaf.val i.val) :
    ∃ out, signing.fors_sign_and_pk_loop0_loop0 (sha2 suite) ⟨i, us p.a⟩ secret seed a dst leaf start = .ok out ∧
      out.length = p.forsBytes ∧
      (sliceBytes out).extract 0 (start.val + Fors.width p) =
        pre ++ forsAuth p suite secret seed pos kp leaf.val p.a := by
  by_cases cond : i.val < p.a
  · obtain ⟨j, hn, hj⟩ := next_step i (us p.a) (by simpa)
    have cap : p.a ≤ 14 := by cases p <;> decide
    obtain ⟨shifted, hshift, bshift⟩ := shift_right32 leaf i (by omega)
    let sibling := shifted ^^^ 1#u32
    let height := UScalar.cast .U32 i
    have index : sibling.val = (leaf.val >>> i.val) ^^^ 1 := by
      rw [show sibling = shifted ^^^ 1#u32 by rfl, UScalar.val_xor, bshift]
      rfl
    have hheight : height.val = i.val := cast32 i (by omega)
    have powEq : 2 ^ (32 : Nat) = 2 ^ (32 - i.val) * 2 ^ i.val := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have idxBound : (sibling.val + 1) * 2 ^ height.val ≤ 2 ^ 32 := by
      have sBound : leaf.val >>> i.val < 2 ^ (32 - i.val) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← powEq]
        exact leaf.hmax
      have sib := Nat.xor_lt_two_pow sBound (show 1 < 2 ^ (32 - i.val) by
        obtain ⟨b, eq⟩ := Nat.exists_eq_succ_of_ne_zero (show 32 - i.val ≠ 0 by omega)
        rw [eq, Nat.pow_succ]; have := Nat.two_pow_pos b; omega)
      rw [index, hheight, powEq]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨node, ho, bo⟩ := fors_node_correct p suite hx wipe secret seed pos kp a ha sibling height idxBound
    have lim : p.forsBytes ≤ Usize.max := by rw [← us_forsBytes p]; scalar_tac
    have bound : start.val + j.val * p.n + p.n ≤ p.forsBytes := by
      have h := Nat.mul_le_mul_right p.n (show j.val ≤ p.a by omega)
      rw [Fors.width_eq] at fit
      omega
    obtain ⟨off, hoff, boff⟩ := spec_ok_exists (Usize.mul_spec (x := j) (y := us p.n)
      (by rw [us_n]; omega))
    rw [us_n] at boff
    obtain ⟨lo, hlo, blo⟩ := spec_ok_exists (Usize.add_spec (x := start) (y := off) (by omega))
    obtain ⟨up, hup, bup⟩ := spec_ok_exists (Usize.add_spec (x := lo) (y := us p.n)
      (by rw [us_n]; omega))
    obtain ⟨part, back, hm, hw, hl, bw⟩ := write_node dst lo up node bup (by rw [bup, us_n]; omega)
    have hnew : (sliceBytes (back node.to_slice)).extract 0 (start.val + (j.val + 1) * p.n) =
        pre ++ forsAuth p suite secret seed pos kp leaf.val j.val := by
      rw [bup, blo, boff, hj, bp, bo, index, hheight, us_n] at bw
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, hj, forsAuth, SLH.concatBlocks_succ, ← ByteArray.append_assoc]
      simpa only [forsAuth, Fin.val_castSucc, Fin.val_last] using bw
    obtain ⟨out, hout, bl, bf⟩ := fors_sign_inner p suite hx wipe secret seed pos kp a ha leaf start
      (back node.to_slice) (hl.trans hlen) fit j (by omega) pre hnew
    refine ⟨out, ?_, bl, bf⟩
    dsimp only [sibling, height] at ho
    have body :
        signing.fors_sign_and_pk_loop0_loop0.body (sha2 suite) secret seed a leaf start ⟨i, us p.a⟩ dst =
          .ok (.cont (⟨j, us p.a⟩, back node.to_slice)) := by
      simp only [signing.fors_sign_and_pk_loop0_loop0.body, hn, bind_ok, Aeneas.Std.uncurry, hshift, lift,
        add_eq i 1#usize j hj.symm, hoff, hlo, ho, hup, Slice.index_mut_SliceIndexRangeUsizeSliceInst,
        hm, hw]
    rw [signing.fors_sign_and_pk_loop0_loop0, loop]
    simp only [body, bind_ok]
    exact hout
  · have e : i = us p.a := (UScalar.eq_equiv _ _).mpr (by rw [us_a]; omega)
    subst i
    refine ⟨dst, ?_, hlen, ?_⟩
    · rw [signing.fors_sign_and_pk_loop0_loop0, loop]
      simp only [signing.fors_sign_and_pk_loop0_loop0.body, next_done, bind_ok, Aeneas.Std.uncurry]
    · simpa only [us_a, Fors.width, Nat.add_comm 1] using bp
termination_by p.a - i.val
decreasing_by omega


private theorem sibling_index (i a idx j : Nat) (hj : j < a) :
    ((i * 2 ^ a + idx) >>> j) ^^^ 1 = i * 2 ^ (a - j) + ((idx >>> j) ^^^ 1) := by
  have shift : (i * 2 ^ a + idx) >>> j = i * 2 ^ (a - j) + idx >>> j := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ← Nat.pow_sub_mul_pow 2 (Nat.le_of_lt hj),
      ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ j), Nat.mul_add_div (Nat.two_pow_pos _)]
  have toggle (x : Nat) : x ^^^ 1 = x + 1 - 2 * (x % 2) := by
    have : (x ^^^ 1) / 2 = x / 2 := by simp [Nat.xor_div_two]
    have : (x ^^^ 1) % 2 = 1 ↔ x % 2 = 0 := by simp; omega
    omega
  rw [shift, toggle, toggle, show a - j = (a - j - 1) + 1 by omega, Nat.pow_succ,
    ← Nat.mul_assoc, Nat.mul_add_mod']
  generalize idx >>> j = x
  omega

private def forsParts (p : SLH.Params) (suite : SLH.Suite) (secret seed : Node p)
    (pos : SLH.TreeAddress) (kp : Nat) (md : ByteArray) (count : Nat) (hc : count ≤ p.k) : ByteArray :=
  SLH.concatBlocks count (fun j =>
    let idx := Fors.index p md ⟨j.val, Nat.lt_of_lt_of_le j.isLt hc⟩
    SLH.forsSkGen p suite (arrayBytes secret) (arrayBytes seed) pos kp idx ++
      forsAuth p suite secret seed pos kp idx p.a)

private theorem fors_sign_outer (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (wipe : WipeReturns) (secret seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (a : address.Adrs) (ha : Fors.Tree a pos kp) (md : ByteArray)
    (ds : Aeneas.Std.Array U32 (us p.k)) (hds : Fors.Indices p ds.to_slice md)
    (dst : Slice U8) (hlen : dst.length = p.forsBytes)
    (i : Usize) (hi : i.val ≤ p.k)
    (bp : (sliceBytes dst).extract 0 (i.val * Fors.width p) = forsParts p suite secret seed pos kp md i.val hi) :
    ∃ out, signing.fors_sign_and_pk_loop0 (sha2 suite) (us p.a) ⟨i, us p.k⟩ secret seed a dst ds = .ok out ∧
      out.length = p.forsBytes ∧
      sliceBytes out = forsParts p suite secret seed pos kp md p.k (Nat.le_refl _) := by
  have size : p.forsBytes = p.k * Fors.width p := by
    rw [SLH.Params.forsBytes, Fors.width, Nat.mul_assoc]
  by_cases cond : i.val < p.k
  · obtain ⟨j, hn, hj⟩ := next_step i (us p.k) (by simpa)
    have hdslen : ds.val.length = p.k := by simp
    have hindex : i.val < ds.to_slice.val.length := by simpa
    obtain ⟨base, leaf, hbase, hleaf, bleaf⟩ := Fors.globalIndex p ds.to_slice md hds i cond hindex
    have get := Array.index_usize_spec ds i (by simpa)
    obtain ⟨digit, hget, bd⟩ := spec_ok_exists get
    have eq : digit = ds.to_slice.val[i.val] := by
      rw [bd]
      exact List.getElem_of_eq (Array.val_to_slice ds).symm _
    rw [← eq] at hleaf
    let span := us (p.a + 1)
    have spanVal : span.val = p.a + 1 := by cases p <;> rfl
    have spanAdd : ((us p.a) + 1#usize : Result Usize) = .ok span :=
      add_eq _ _ _ (by rw [us_a, spanVal]; rfl)
    have fit : (i.val + 1) * Fors.width p ≤ p.forsBytes := by
      rw [size]
      exact Nat.mul_le_mul_right _ cond
    rw [Nat.add_mul, Nat.one_mul] at fit
    have limit : p.forsBytes ≤ Usize.max := by rw [← us_forsBytes p]; scalar_tac
    have bound : (i.val * (p.a + 1)) * p.n + Fors.width p ≤ p.forsBytes := by
      rw [Nat.mul_assoc, Nat.add_comm p.a 1]
      exact fit
    have npos : 0 < p.n := by cases p <;> decide
    obtain ⟨stride, hstride, bstride⟩ := spec_ok_exists (Usize.mul_spec (x := i) (y := span) (by
      rw [spanVal]
      have := Nat.le_mul_of_pos_right (i.val * (p.a + 1)) npos
      omega))
    rw [spanVal] at bstride
    obtain ⟨start, hstart, bstart⟩ := spec_ok_exists (Usize.mul_spec (x := stride) (y := us p.n)
      (by rw [us_n, bstride]; omega))
    have startVal : start.val = i.val * Fors.width p := by
      rw [bstart, bstride, us_n, Nat.mul_assoc, Nat.add_comm p.a 1, Fors.width]
    have widthBound : p.n ≤ Fors.width p := by rw [Fors.width_eq]; omega
    obtain ⟨up, hup, bup⟩ := spec_ok_exists (Usize.add_spec (x := start) (y := us p.n)
      (by rw [startVal, us_n]; omega))
    obtain ⟨sk, hsk, bsk⟩ := fors_secret_correct p suite hx secret seed pos kp a ha leaf
    obtain ⟨erased, he⟩ := wipe sk
    obtain ⟨part, back, hm, hw, hl, bw⟩ := write_node dst start up sk bup (by rw [bup, startVal, us_n]; omega)
    let pre := forsParts p suite secret seed pos kp md i.val hi ++ arrayBytes sk
    have preOk : (sliceBytes (back sk.to_slice)).extract 0 (start.val + ((0#usize).val + 1) * p.n) =
        pre ++ forsAuth p suite secret seed pos kp leaf.val (0#usize).val := by
      rw [startVal, bup, startVal, us_n, bp] at bw
      simpa [pre, forsAuth, SLH.concatBlocks, startVal] using bw
    obtain ⟨sig, hs, bsl, bs⟩ := fors_sign_inner p suite hx wipe secret seed pos kp a ha leaf start
      (back sk.to_slice) (hl.trans hlen) (by rw [startVal]; exact fit) 0#usize (Nat.zero_le _) pre preOk
    have nextPrefix : (sliceBytes sig).extract 0 ((i.val + 1) * Fors.width p) =
        forsParts p suite secret seed pos kp md (i.val + 1) cond := by
      dsimp only [pre] at bs
      rw [startVal, bsk, bleaf, ByteArray.append_assoc] at bs
      rw [Nat.add_mul, Nat.one_mul, forsParts, SLH.concatBlocks_succ]
      simpa only [forsParts, Fin.val_castSucc, Fin.val_last] using bs
    have hnew : (sliceBytes sig).extract 0 (j.val * Fors.width p) =
        forsParts p suite secret seed pos kp md j.val (by omega) := by
      simpa only [hj] using nextPrefix
    obtain ⟨out, ho, hl', bo⟩ := fors_sign_outer p suite hx wipe secret seed pos kp a ha md ds hds
      sig bsl j (by omega) hnew
    refine ⟨out, ?_, hl', bo⟩
    have body : signing.fors_sign_and_pk_loop0.body (sha2 suite) (us p.a) secret seed a ds ⟨i, us p.k⟩ dst =
        .ok (.cont (⟨j, us p.k⟩, sig)) := by
      simp only [signing.fors_sign_and_pk_loop0.body, hn, bind_ok, Aeneas.Std.uncurry, lift,
        hbase, hget, hleaf, spanAdd, hstride, hstart, hsk, hup, Slice.index_mut_SliceIndexRangeUsizeSliceInst,
        hm, hw, he, hs]
    rw [signing.fors_sign_and_pk_loop0, loop]
    simp only [body, bind_ok]
    exact ho
  · have e : i = us p.k := (UScalar.eq_equiv _ _).mpr (by rw [us_k]; omega)
    subst i
    refine ⟨dst, ?_, hlen, ?_⟩
    · rw [signing.fors_sign_and_pk_loop0, loop]
      simp only [signing.fors_sign_and_pk_loop0.body, next_done, bind_ok, Aeneas.Std.uncurry]
    · simp only [us_k] at bp
      rw [← size, ← hlen, ← sliceBytes_size, ByteArray.extract_zero_size] at bp
      exact bp
termination_by p.k - i.val
decreasing_by omega

theorem fors_sign_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (st : Stream suite) (wipe : WipeReturns) (md : Slice U8) (hmd : (sliceBytes md).size = p.mdBytes)
    (secret seed : Node p) (a : address.Adrs) (tree : U64) (kp : U32)
    (ha : arrayBytes a.bytes = (SLH.Address.forsTree kp.val 0 0).encode ⟨0, tree.val⟩)
    (dst : Slice U8) (hlen : dst.length = p.forsBytes) :
    ∃ pk sig, signing.fors_sign_and_pk (sha2 suite) (us p.a) (us p.k) md secret seed a dst = .ok (pk, sig) ∧
      sig.length = p.forsBytes ∧
      sliceBytes sig = SLH.forsSign p suite (sliceBytes md) (arrayBytes secret) (arrayBytes seed)
        ⟨0, tree.val⟩ kp.val ∧
      arrayBytes pk = SLH.forsPkFromSig p suite (sliceBytes sig) (sliceBytes md)
        (arrayBytes seed) ⟨0, tree.val⟩ kp.val := by
  obtain ⟨xs, hxs, hback, bxs⟩ := Fors.indices p md hmd
  let ds := (Array.repeat (us p.k) 0#u32).from_slice xs
  obtain ⟨sig, hsig, bl, bs⟩ := fors_sign_outer p suite hx wipe secret seed ⟨0, tree.val⟩ kp.val a ⟨0, 0, ha⟩
    (sliceBytes md) ds (by rwa [show ds.to_slice = xs from hback]) dst hlen 0#usize (by exact Nat.zero_le _)
    (by simp [forsParts, SLH.concatBlocks])
  obtain ⟨pk, hp, bp⟩ := fors_pk_from_sig_correct p suite hx st sig md seed a tree kp (by simpa using bl) hmd ha
  dsimp only [ds] at hsig
  refine ⟨pk, sig, ?_, bl, ?_, bp⟩
  · simp only [signing.fors_sign_and_pk, lift, bind_ok, Array.to_slice_mut, Aeneas.Std.uncurry,
      hxs, hsig, hp]
  · rw [bs, forsParts, SLH.forsSign]
    apply congrArg (SLH.concatBlocks p.k)
    funext i
    simp only [forsAuth, Fors.index]
    congr 1
    apply congrArg (SLH.concatBlocks p.a)
    funext j
    rw [sibling_index _ _ _ _ j.isLt]


end Fast
