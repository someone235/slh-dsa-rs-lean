import ForsTree
import Digits
import Streaming

open Aeneas Aeneas.Std fast_slh

namespace Fast
namespace Fors

/-- The index iterator reads the `k` digits of `a` bits in order. -/
def Indices (p : SLH.Params) (xs : Slice U32) (md : ByteArray) : Prop :=
  xs.val.length = p.k ∧
    xs.val.map UScalar.val = (SLH.base2b md p.a p.k).toList.map Fin.val

theorem indices (p : SLH.Params) (md : Slice U8) (hmd : (sliceBytes md).size = p.mdBytes) :
    ∃ xs, wots.base_2b md (us p.a) (Array.repeat (us p.k) 0#u32).to_slice = Result.ok xs ∧
      ((Array.repeat (us p.k) 0#u32).from_slice xs).to_slice = xs ∧
      Indices p xs (sliceBytes md) := by
  have len : (Array.repeat (us p.k) 0#u32).to_slice.length = p.k := by simp
  rw [sliceBytes_size] at hmd
  obtain ⟨xs, hx, hl, hd⟩ := base2b_correct md (us p.a) (Array.repeat (us p.k) 0#u32).to_slice
    (by rw [us_a]; cases p <;> decide) (by rw [len, hmd, us_a]; cases p <;> decide)
  rw [len, us_a] at hd
  rw [len] at hl
  refine ⟨xs, hx, ?_, hl, hd⟩
  apply Slice.ext
  have h : xs.val.length = (us p.k).val := hl.trans (us_k p).symm
  simp [Array.from_slice_val (Array.repeat (us p.k) 0#u32) xs h]

def index (p : SLH.Params) (md : ByteArray) (j : Fin p.k) : Nat :=
  j.val * 2 ^ p.a + (SLH.base2b md p.a p.k)[j].val

theorem globalIndex (p : SLH.Params) (xs : Slice U32) (md : ByteArray)
    (hx : Indices p xs md) (j : Usize) (hj : j.val < p.k) (h : j.val < xs.val.length) :
    ∃ base i, (UScalar.cast .U32 j <<< us p.a) = Result.ok base ∧
      (base + xs.val[j.val]) = Result.ok i ∧ i.val = index p md ⟨j.val, hj⟩ := by
  have digit : xs.val[j.val].val = (SLH.base2b md p.a p.k)[j.val].val := by
    have hd := List.getElem_of_eq hx.2 (i := j.val) (by simp [h])
    rw [List.getElem_map, List.getElem_map, Vector.getElem_toList] at hd
    exact hd
  have bound : xs.val[j.val].val < 2 ^ p.a := by rw [digit]; exact Fin.isLt _
  have fits : p.k * 2 ^ p.a ≤ 4294967296 := by cases p <;> decide
  have last : j.val * 2 ^ p.a + 2 ^ p.a ≤ 4294967296 := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ hj).trans fits
  obtain ⟨base, eb, vb, _⟩ := spec_ok_exists
    (U32.ShiftLeft_spec (UScalar.cast .U32 j) (us p.a) (by rw [us_a]; cases p <;> decide))
  have val : base.val = j.val * 2 ^ p.a := by
    have count : p.k ≤ 35 := by cases p <;> decide
    rw [vb, U32.size_eq, Nat.shiftLeft_eq, UScalar.cast_val_eq, us_a]
    change j.val % (2 ^ 32) * 2 ^ p.a % 4294967296 = _
    rw [Nat.mod_eq_of_lt (show j.val < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨i, ei, iv⟩ := spec_ok_exists
    (U32.add_spec (x := base) (y := xs.val[j.val]) (by rw [U32.max_eq]; omega))
  refine ⟨base, i, eb, ei, ?_⟩
  rw [iv, val, digit]
  rfl

/-- A partial authentication path shared by the two orders of evaluation. -/
def nodeAt (p : SLH.Params) (suite : SLH.Suite) (seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (sig md : ByteArray) (j : Fin p.k) (height : Nat) : ByteArray :=
  let part := SLH.blockAt sig (width p) j.val
  let idx := index p md j
  let leaf := suite.f p (arrayBytes seed) pos (.forsTree kp 0 idx)
    (part.extract 0 p.n)
  path p suite seed pos kp idx part leaf height

def root (p : SLH.Params) (suite : SLH.Suite) (seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (sig md : ByteArray) (j : Fin p.k) : ByteArray :=
  nodeAt p suite seed pos kp sig md j p.a

def roots (p : SLH.Params) (suite : SLH.Suite) (seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (sig md : ByteArray) (count : Nat) (h : count ≤ p.k) : ByteArray :=
  SLH.concatBlocks count fun j => root p suite seed pos kp sig md ⟨j.val, lt_of_lt_of_le j.isLt h⟩

private theorem append_root (p : SLH.Params) (suite : SLH.Suite) (seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (sig md : ByteArray) (j : Nat) (hj : j < p.k) :
    roots p suite seed pos kp sig md (j + 1) hj =
      roots p suite seed pos kp sig md j (Nat.le_of_lt hj) ++ root p suite seed pos kp sig md ⟨j, hj⟩ := by
  rw [roots, SLH.concatBlocks_succ]
  rfl

private theorem signatureBlock (p : SLH.Params) (sig : Slice U8)
    (hsig : (sliceBytes sig).size = p.forsBytes)
    (j k : Usize) (hj : j.val < p.k) (hk : k.val = j.val + 1) :
    ∃ lo hi part sk,
      (j * us (width p)) = Result.ok lo ∧ (k * us (width p)) = Result.ok hi ∧
      core.slice.index.SliceIndexRangeUsizeSlice.index ⟨lo, hi⟩ sig = Result.ok part ∧
      sliceBytes part = SLH.blockAt (sliceBytes sig) (width p) j.val ∧
      (sliceBytes part).size = width p ∧
      core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨us p.n⟩ part = Result.ok sk ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.repeat (us p.n) 0#u8).to_slice sk =
        Result.ok sk ∧
      arrayBytes ((Array.repeat (us p.n) 0#u8).from_slice sk) =
        (sliceBytes part).extract 0 p.n := by
  have maxLen : p.forsBytes ≤ Usize.max := by rw [← us_forsBytes]; scalar_tac
  have bound : k.val * width p ≤ p.forsBytes := by
    rw [hk, SLH.Params.forsBytes, Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hj
  have endOffset : k.val * width p = j.val * width p + width p := by rw [hk, Nat.succ_mul]
  obtain ⟨lo, elo, hlo⟩ := spec_ok_exists
    (Usize.mul_spec (x := j) (y := us (width p)) (by rw [us_width]; omega))
  obtain ⟨hi, ehi, hhi⟩ := spec_ok_exists
    (Usize.mul_spec (x := k) (y := us (width p)) (by rw [us_width]; omega))
  rw [us_width] at hlo hhi
  obtain ⟨part, ep, hp⟩ := index_range sig lo hi (by rw [UScalar.le_equiv]; omega)
    (by rw [← sliceBytes_size, hsig]; omega)
  have len : (sliceBytes part).size = width p := by rw [hp, ByteArray.size_extract, hsig]; omega
  obtain ⟨sk, es, hs⟩ := index_to part (us p.n) (by rw [← sliceBytes_size, len, width_eq, us_n]; omega)
  obtain ⟨ec, hc⟩ := copy_into (Array.repeat (us p.n) 0#u8) sk
    (by rw [hs, ByteArray.size_extract, len, width_eq, us_n]; omega)
  rw [us_n] at hs
  refine ⟨lo, hi, part, sk, elo, ehi, ep, ?_, len, es, ec, hc.trans hs⟩
  rw [hp, hlo, hhi, hk, SLH.blockAt]

private theorem addTree (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite) (st : Stream suite)
    (seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (sig : Slice U8) (hsig : (sliceBytes sig).size = p.forsBytes)
    (md : ByteArray) (xs : Slice U32) (hxs : Indices p xs md)
    (j : Usize) (hj : j.val < p.k) (h : backend.Stream) {pre : ByteArray → ByteArray} (input : ByteArray)
    (hh : st.absorbed h pre input) (a : address.Adrs) (ha : Tree a pos kp) :
    ∃ (k : Usize) (h' : backend.Stream) (b : address.Adrs),
      fors.fors_pk_from_sig_loop0.body (sha2 suite) (us p.a) sig seed (us (width p)) ⟨⟨xs, j.val⟩, j⟩ h a =
        Result.ok (.cont (⟨⟨xs, k.val⟩, k⟩, h', b)) ∧
      k.val = j.val + 1 ∧ Tree b pos kp ∧
      st.absorbed h' pre (input ++ root p suite seed pos kp (sliceBytes sig) md ⟨j.val, hj⟩) := by
  have count : p.k ≤ Usize.max := by rw [← us_k]; scalar_tac
  obtain ⟨k, ek, hk⟩ := spec_ok_exists (Usize.add_spec (x := j) (y := 1#usize) (by exact Nat.le_trans hj count))
  change k.val = j.val + 1 at hk
  have bound : j.val < xs.val.length := by rw [hxs.1]; exact hj
  have next : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter U32) ⟨⟨xs, j.val⟩, j⟩ =
      Result.ok (some (j, xs.val[j.val]), ⟨⟨xs, k.val⟩, k⟩) := by
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, Slice.len_val, Slice.length, bound, ↓reduceDIte,
      bind_ok, Aeneas.Std.uncurry, ek, hk]
    rfl
  obtain ⟨lo, hi, part, sk, elo, ehi, ep, hp, len, es, ec, hc⟩ := signatureBlock p sig hsig j k hj hk
  obtain ⟨base, idx, ebase, eidx, hidx⟩ := globalIndex p xs md hxs j hj bound
  obtain ⟨b₁, b₂, eb₁, eb₂, bb⟩ := setNode a pos kp ha 0#u32 idx
  obtain ⟨node, en, hn⟩ := hash_f_correct p (us_n p) suite hx seed
    ((Array.repeat (us p.n) 0#u8).from_slice sk) b₂ pos _ bb
  obtain ⟨b, out, eo, hb, ho⟩ := inner p suite hx seed pos kp idx.val part len (arrayBytes node)
    0#usize (Nat.zero_le _) b₂ ⟨_, _, bb⟩ idx (by rfl) node (by rfl)
  obtain ⟨h', eh, hh'⟩ := st.push h input out hh
  refine ⟨k, h', b, ?_, hk, hb, ?_⟩
  · simp only [fors.fors_pk_from_sig_loop0.body, next, Aeneas.Std.uncurry, bind_ok,
      elo, ek, ehi, Slice.index_SliceIndexRangeUsizeSliceInst, ep, lift, ebase, eidx,
      Array.to_slice_mut, Slice.index_SliceIndexRangeToUsizeSliceInst, es, ec, eb₁, eb₂,
      en, eo, eh]
  · rw [ho, hn, hc, hp, hidx] at hh'
    exact hh'

/-- Before iteration `j` the incremental hash state has absorbed the seed and
address followed by exactly the first `j` FORS roots, in order. -/
theorem outer (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite) (st : Stream suite)
    (seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (sig : Slice U8) (hsig : (sliceBytes sig).size = p.forsBytes)
    (md : ByteArray) (xs : Slice U32) (hxs : Indices p xs md)
    (j : Usize) (hj : j.val ≤ p.k) (h : backend.Stream) (pre : ByteArray → ByteArray)
    (hh : st.absorbed h pre (roots p suite seed pos kp (sliceBytes sig) md j.val hj))
    (a : address.Adrs) (ha : Tree a pos kp) :
    ∃ h', fors.fors_pk_from_sig_loop0 (sha2 suite) (us p.a) ⟨⟨xs, j.val⟩, j⟩ sig seed h a (us (width p)) =
        Result.ok h' ∧
      st.absorbed h' pre (roots p suite seed pos kp (sliceBytes sig) md p.k (Nat.le_refl _)) := by
  by_cases step : j.val < p.k
  · obtain ⟨k, h', b, es, hk, hb, hh'⟩ :=
      addTree p suite hx st seed pos kp sig hsig md xs hxs j step h _ hh a ha
    have hkBound : k.val ≤ p.k := by omega
    have acc : st.absorbed h' pre (roots p suite seed pos kp (sliceBytes sig) md k.val hkBound) := by
      simp only [hk, append_root p _ _ _ _ _ _ _ step]
      exact hh'
    obtain ⟨out, eo, ho⟩ := outer p suite hx st seed pos kp sig hsig md xs hxs k hkBound h' pre acc b hb
    refine ⟨out, ?_, ho⟩
    rw [fors.fors_pk_from_sig_loop0, loop]
    simp only [es, bind_ok]
    exact eo
  · have done : j.val = p.k := by omega
    have bound : ¬ j.val < xs.val.length := by rw [done, hxs.1]; omega
    refine ⟨h, ?_, ?_⟩
    · rw [fors.fors_pk_from_sig_loop0, loop]
      simp only [fors.fors_pk_from_sig_loop0.body, core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorSliceIter.next, Slice.len_val, Slice.length, bound, ↓reduceDIte,
        Aeneas.Std.uncurry, bind_ok]
    · simpa only [done] using hh
termination_by p.k - j.val
decreasing_by omega

namespace Batch

private abbrev Nodes (p : SLH.Params) := Aeneas.Std.Array (Node p) (us p.k)
private abbrev Digits (p : SLH.Params) := Aeneas.Std.Array U32 (us p.k)

private abbrev leavesFn (p : SLH.Params) :=
  fors.batch_verify.closure.Insts.CoreOpsFunctionFnPairUsizeArrayU8NOptionTupleArrayU832ArrayU8NArrayU80
    (us p.n) (us p.a) (us p.k)

private abbrev parentsFn (p : SLH.Params) :=
  fors.batch_verify.closure_1.Insts.CoreOpsFunctionFnPairUsizeArrayU8NOptionTupleArrayU832ArrayU8NArrayU8N
    (us p.n) (us p.a) (us p.k)

/-- At height `j`, lane `i` contains exactly the node obtained by consuming
the first `j` siblings of the authentication path for tree `i`. -/
private def atHeight (p : SLH.Params) (suite : SLH.Suite) (seed : Node p)
    (pos : SLH.TreeAddress) (kp : Nat) (sig md : ByteArray) (j i : Nat) (value : ByteArray) : Prop :=
  ∀ hi : i < p.k, value = nodeAt p suite seed pos kp sig md ⟨i, hi⟩ j

private theorem readIndex (p : SLH.Params) (xs : Digits p) (md : ByteArray)
    (hx : Indices p xs.to_slice md) (i : Usize) (hi : i.val < p.k) :
    ∃ base digit idx, (UScalar.cast .U32 i <<< us p.a) = Result.ok base ∧
      xs.index_usize i = .ok digit ∧ (base + digit) = Result.ok idx ∧
      idx.val = index p md ⟨i.val, hi⟩ := by
  obtain ⟨digit, ed, hd⟩ := spec_ok_exists (Array.index_usize_spec xs i (by simpa))
  obtain ⟨base, idx, eb, ei, hi'⟩ := globalIndex p xs.to_slice md hx i hi (by simpa)
  exact ⟨base, digit, idx, eb, ed, by rw [hd]; simpa using ei, hi'⟩

private theorem leaves (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (hs : sha2 suite = false) (seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (sig : Slice U8) (hsig : (sliceBytes sig).size = p.forsBytes)
    (md : ByteArray) (xs : Digits p) (hxs : Indices p xs.to_slice md)
    (a : address.Adrs) (ha : Tree a pos kp) (nodes : Nodes p) :
    ∃ out, backend.shake_for_each (leavesFn p) seed nodes (sig, us (width p), a, xs) = .ok out ∧
      ∀ i (hi : i < out.val.length),
        atHeight p suite seed pos kp (sliceBytes sig) md 0 i (arrayBytes out.val[i]) := by
  apply hx.batch p hs (Or.inl rfl)
  intro i hi
  have bound : i.val < p.k := by simpa using hi
  have count : p.k ≤ Usize.max := by rw [← us_k]; scalar_tac
  obtain ⟨k, ek, hk⟩ := spec_ok_exists (Usize.add_spec (x := i) (y := 1#usize)
    (Nat.le_trans bound count))
  obtain ⟨lo, hi', part, sk, elo, ehi, ep, hp, _, es, ec, hc⟩ :=
    signatureBlock p sig hsig i k bound hk
  obtain ⟨base, digit, idx, ebase, ed, eidx, hidx⟩ := readIndex p xs md hxs i bound
  obtain ⟨b, c, eb, ec', bc⟩ := setNode a pos kp ha 0#u32 idx
  refine ⟨some (c.bytes, (Array.repeat (us p.n) 0#u8).from_slice sk, Aeneas.Std.Array.empty U8), ?_, ?_⟩
  · simp only [
      fors.batch_verify.closure.Insts.CoreOpsFunctionFnPairUsizeArrayU8NOptionTupleArrayU832ArrayU8NArrayU80.call,
      elo, ek, ehi, bind_ok, lift, Aeneas.Std.uncurry, Slice.index_SliceIndexRangeUsizeSliceInst,
      ep, Array.to_slice_mut, Slice.index_SliceIndexRangeToUsizeSliceInst, es, ec, eb, ebase, ed,
      eidx, ec', address.Adrs.as_bytes]
  · intro _
    have empty : arrayBytes (Aeneas.Std.Array.empty U8) = ByteArray.empty := rfl
    simp only [batchDigest, bc, hc, hp, hidx, empty, ByteArray.append_empty]
    cases suite with
    | shake => rfl
    | sha2 => contradiction

private theorem parents (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (hs : sha2 suite = false) (seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (sig : Slice U8) (hsig : (sliceBytes sig).size = p.forsBytes)
    (md : ByteArray) (xs : Digits p) (hxs : Indices p xs.to_slice md)
    (a : address.Adrs) (ha : Tree a pos kp) (j k : Usize) (hj : j.val < p.a)
    (hk : k.val = j.val + 1) (nodes : Nodes p)
    (hn : ∀ i (hi : i < nodes.val.length),
      atHeight p suite seed pos kp (sliceBytes sig) md j.val i (arrayBytes nodes.val[i])) :
    ∃ out, backend.shake_for_each (parentsFn p) seed nodes (sig, us (width p), j, xs, a) = .ok out ∧
      ∀ i (hi : i < out.val.length),
        atHeight p suite seed pos kp (sliceBytes sig) md k.val i (arrayBytes out.val[i]) := by
  apply hx.batch p hs (Or.inr rfl)
  intro i hi
  have bound : i.val < p.k := by simpa using hi
  have count : p.k ≤ Usize.max := by rw [← us_k]; scalar_tac
  obtain ⟨next, en, hn'⟩ := spec_ok_exists (Usize.add_spec (x := i) (y := 1#usize)
    (Nat.le_trans bound count))
  obtain ⟨lo, hi', part, _, elo, ehi, ep, hp, len, _⟩ :=
    signatureBlock p sig hsig i next bound hn'
  have h₁ := add_eq 1#usize j k (by rw [hk, Nat.add_comm]; rfl)
  have h₂ := add_eq j 1#usize k hk.symm
  obtain ⟨off, stop, t, hoff, hstop, ht, hc, bc⟩ := sibling p part len j k hj hk
  obtain ⟨base, digit, idx, ebase, ed, eidx, hidx⟩ := readIndex p xs md hxs i bound
  obtain ⟨child, es, bs, _⟩ := spec_ok_exists (U32.ShiftRight_spec idx j
    (by have : p.a ≤ 14 := by cases p <;> decide
        omega))
  rw [hidx] at bs
  obtain ⟨parent, b, c, shift, eb, ec, addr, parity, _⟩ :=
    parentAddress p pos kp _ j k hj hk a ha child bs
  have node := hn i.val hi bound
  let auth := (Array.repeat (us p.n) 0#u8).from_slice t
  simp only [
    fors.batch_verify.closure_1.Insts.CoreOpsFunctionFnPairUsizeArrayU8NOptionTupleArrayU832ArrayU8NArrayU8N.call,
    elo, en, ehi, bind_ok, lift, Aeneas.Std.uncurry, Slice.index_SliceIndexRangeUsizeSliceInst,
    ep, h₁, hoff, Array.to_slice_mut, hstop, ht, hc, ebase, ed, eidx, es, h₂, eb, shift, ec,
    parity, address.Adrs.as_bytes]
  by_cases even : (index p md ⟨i.val, bound⟩ >>> j.val) % 2 = 0
  · refine ⟨some (c.bytes, nodes.val[i.val], auth), by rw [ite_eq_right (by simp [even])], ?_⟩
    intro _
    simp only [batchDigest, addr, node, show arrayBytes auth = _ from bc, hp, hk, nodeAt, path]
    rw [SLH.rootFromAuth.eq_2, ite_eq_left even]
    cases suite with
    | shake => rfl
    | sha2 => contradiction
  · refine ⟨some (c.bytes, auth, nodes.val[i.val]), by rw [ite_eq_left even], ?_⟩
    intro _
    simp only [batchDigest, addr, node, show arrayBytes auth = _ from bc, hp, hk, nodeAt, path]
    rw [SLH.rootFromAuth.eq_2, ite_eq_right even]
    cases suite with
    | shake => rfl
    | sha2 => contradiction

private theorem paths (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (hs : sha2 suite = false) (seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (sig : Slice U8) (hsig : (sliceBytes sig).size = p.forsBytes)
    (md : ByteArray) (xs : Digits p) (hxs : Indices p xs.to_slice md)
    (a : address.Adrs) (ha : Tree a pos kp) (j : Usize) (hj : j.val ≤ p.a) (nodes : Nodes p)
    (hn : ∀ i (hi : i < nodes.val.length),
      atHeight p suite seed pos kp (sliceBytes sig) md j.val i (arrayBytes nodes.val[i])) :
    ∃ out, fors.batch_verify_loop0 (us p.a) ⟨j, us p.a⟩ sig seed a xs (us (width p)) nodes = .ok out ∧
      ∀ i (hi : i < out.val.length),
        atHeight p suite seed pos kp (sliceBytes sig) md p.a i (arrayBytes out.val[i]) := by
  by_cases step : j.val < p.a
  · obtain ⟨⟨o, ⟨k, e⟩⟩, hnext, h⟩ := spec_ok_exists
      (core.iter.range.IteratorRange.next_Usize_some_spec ⟨j, us p.a⟩ (by simpa using step))
    simp only [WP.uncurry'_pair] at h
    obtain ⟨rfl, hk, rfl⟩ := h
    obtain ⟨next, en, hn'⟩ := parents p suite hx hs seed pos kp sig hsig md xs hxs a ha j k step hk nodes hn
    obtain ⟨out, eo, ho⟩ := paths p suite hx hs seed pos kp sig hsig md xs hxs a ha k (by omega) next hn'
    refine ⟨out, ?_, ho⟩
    rw [fors.batch_verify_loop0, loop]
    simp only [fors.batch_verify_loop0.body, hnext, bind_ok, Aeneas.Std.uncurry, en]
    exact eo
  · have done : j.val = p.a := by omega
    obtain ⟨⟨o, iter⟩, hnext, h⟩ := spec_ok_exists
      (core.iter.range.IteratorRange.next_Usize_none_spec ⟨j, us p.a⟩ (by simpa using done.ge))
    simp only [WP.uncurry'_pair] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [done] at hn
    refine ⟨nodes, ?_, hn⟩
    rw [fors.batch_verify_loop0, loop]
    simp only [fors.batch_verify_loop0.body, hnext, bind_ok, Aeneas.Std.uncurry]
termination_by p.a - j.val
decreasing_by omega

/-- After the batched traversal, the streaming hash still absorbs the roots in tree order. -/
private theorem absorb (p : SLH.Params) (suite : SLH.Suite) (st : Stream suite)
    (seed : Node p) (pos : SLH.TreeAddress) (kp : Nat) (sig md : ByteArray)
    (nodes : Slice (Node p)) (hlen : nodes.val.length = p.k)
    (hn : ∀ i (hi : i < nodes.val.length),
      atHeight p suite seed pos kp sig md p.a i (arrayBytes nodes.val[i]))
    (i : Nat) (hi : i ≤ p.k) (h : backend.Stream) (pre : ByteArray → ByteArray)
    (hh : st.absorbed h pre (roots p suite seed pos kp sig md i hi)) :
    ∃ out, fors.batch_verify_loop1 ⟨nodes, i⟩ h = .ok out ∧
      st.absorbed out pre (roots p suite seed pos kp sig md p.k (Nat.le_refl _)) := by
  by_cases step : i < nodes.val.length
  · have bound : i < p.k := by omega
    obtain ⟨next, en, hn'⟩ := st.push h _ nodes.val[i] hh
    have val : arrayBytes nodes.val[i] = root p suite seed pos kp sig md ⟨i, bound⟩ :=
      hn i step bound
    rw [val, ← append_root] at hn'
    obtain ⟨out, eo, ho⟩ := absorb p suite st seed pos kp sig md nodes hlen hn (i+1) bound next pre hn'
    refine ⟨out, ?_, ho⟩
    have body : fors.batch_verify_loop1.body ⟨nodes, i⟩ h = .ok (.cont (⟨nodes, i+1⟩, next)) := by
      simp only [fors.batch_verify_loop1.body, core.slice.iter.IteratorSliceIter.next,
        Slice.len_val, Slice.length, step, ↓reduceDIte, bind_ok, lift, Aeneas.Std.uncurry]
      change (do
        let next ← backend.Stream.update h nodes.val[i].to_slice
        Result.ok (ControlFlow.cont ((⟨nodes, i+1⟩ : core.slice.iter.Iter (Node p)), next))) = _
      rw [en, bind_tc_ok]
    rw [fors.batch_verify_loop1, loop]
    simp only [body, bind_ok]
    exact eo
  · refine ⟨h, ?_, by simpa only [show i = p.k by omega] using hh⟩
    rw [fors.batch_verify_loop1, loop]
    simp only [fors.batch_verify_loop1.body, core.slice.iter.IteratorSliceIter.next,
      Slice.len_val, Slice.length, step, ↓reduceDIte, bind_ok, Aeneas.Std.uncurry]
termination_by p.k - i
decreasing_by omega

end Batch

end Fors

/-- FIPS 205 Algorithm 17, including the scalar and batched
traversals and incremental Tₖ, for all twelve parameter sets. -/
theorem fors_pk_from_sig_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite) (st : Stream suite)
    (sig md : Slice U8) (seed : Aeneas.Std.Array U8 (us p.n))
    (adrs : address.Adrs) (tree : U64) (leaf : U32)
    (hsig : (sliceBytes sig).size = p.forsBytes) (hmd : (sliceBytes md).size = p.mdBytes)
    (hadrs : arrayBytes adrs.bytes = (SLH.Address.forsTree leaf.val 0 0).encode ⟨0, tree.val⟩) :
    ∃ out, fors.fors_pk_from_sig (sha2 suite) (us p.a) (us p.k) sig md seed adrs = Result.ok out ∧
      arrayBytes out = SLH.forsPkFromSig p suite (sliceBytes sig) (sliceBytes md)
        (arrayBytes seed) ⟨0, tree.val⟩ leaf.val := by
  let pos : SLH.TreeAddress := ⟨0, tree.val⟩
  have ha : Fors.Tree adrs pos leaf.val := ⟨0, 0, hadrs⟩
  have len : sig.len = us p.forsBytes := by
    rw [UScalar.eq_equiv, Slice.len_val, ← sliceBytes_size, hsig, us_forsBytes]
  obtain ⟨xs, ex, copied, hxs⟩ := Fors.indices p md hmd
  obtain ⟨b, x, c, eb, ex', ec, hc⟩ := Fors.setRoots adrs pos leaf.val ha
  obtain ⟨h, eh⟩ := st.start
  obtain ⟨h₁, eh₁, hh₁⟩ := st.init p h seed c pos _ hc
  let pre := suite.t p (arrayBytes seed) pos (.forsRoots leaf.val)
  have init : st.absorbed h₁ pre
      (Fors.roots p suite seed pos leaf.val (sliceBytes sig) (sliceBytes md) 0 (Nat.zero_le _)) :=
    hh₁
  let nodes := us (1 + p.a)
  let total := us (p.k * (1 + p.a))
  have hNodes : (1#usize).val + (us p.a).val = nodes.val := by cases p <;> rfl
  have hTotal : (us p.k).val * nodes.val = total.val := by cases p <;> rfl
  have hBytes : total.val * (us p.n).val = (us p.forsBytes).val := by cases p <;> rfl
  have hWidth : nodes.val * (us p.n).val = (us (Fors.width p)).val := by cases p <;> rfl
  simp only [fors.fors_pk_from_sig, fors.batch_verify, len,
    add_eq _ _ _ hNodes, mul_eq _ _ _ hTotal, mul_eq _ _ _ hBytes, mul_eq _ _ _ hWidth,
    wrap_add_eq _ _ _ hNodes, wrap_mul_eq _ _ _ hTotal, wrap_mul_eq _ _ _ hBytes,
    lift, bind_ok, Aeneas.Std.uncurry,
    massert, ↓reduceIte, Array.to_slice_mut, ex, eb, ex', ec, eh, eh₁, copied, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  split
  · obtain ⟨h₂, eh₂, hh₂⟩ := Fors.outer p suite hx st seed pos leaf.val sig hsig (sliceBytes md)
      xs hxs 0#usize (Nat.zero_le _) h₁ pre init adrs ha
    rw [show (0#usize).val = 0 by rfl] at eh₂
    obtain ⟨out, _, eout, hout⟩ := st.finish p h₂ _ hh₂
    exact ⟨out, by simp only [eh₂, bind_ok, eout, Aeneas.Std.uncurry], hout⟩
  · rename_i h
    have hs : sha2 suite = false := Bool.eq_false_iff.mpr h
    let digits := (Array.repeat (us p.k) 0#u32).from_slice xs
    have hd : Fors.Indices p digits.to_slice (sliceBytes md) := by rw [show digits.to_slice = xs from copied]; exact hxs
    obtain ⟨leaves, el, hl⟩ := Fors.Batch.leaves p suite hx hs seed pos leaf.val sig hsig (sliceBytes md)
      digits hd adrs ha (Array.repeat (us p.k) (Array.repeat (us p.n) 0#u8))
    obtain ⟨roots, er, hr⟩ := Fors.Batch.paths p suite hx hs seed pos leaf.val sig hsig (sliceBytes md)
      digits hd adrs ha 0#usize (Nat.zero_le _) leaves hl
    obtain ⟨h₂, eh₂, hh₂⟩ := Fors.Batch.absorb p suite st seed pos leaf.val (sliceBytes sig) (sliceBytes md)
      (Slice.from roots.val (by scalar_tac)) (by simp) (by simpa only [Slice.from_val] using hr)
      0 (Nat.zero_le _) h₁ pre init
    obtain ⟨out, _, eout, hout⟩ := st.finish p h₂ _ hh₂
    rw [hs] at eh₁
    refine ⟨out, ?_, hout⟩
    dsimp only [digits, Fors.Batch.leavesFn] at el er
    simp only [el, bind_ok, er, eh₁,
      SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, eh₂, eout,
      Aeneas.Std.uncurry]

end Fast
