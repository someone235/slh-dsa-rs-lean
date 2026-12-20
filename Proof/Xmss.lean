import Sizes
import Public
import Arithmetic
import Address
import Slices
import Hash

open Aeneas Aeneas.Std fast_slh
open fast_slh.hypertree

namespace Fast

abbrev Node (p : SLH.Params) := Buffer (us p.n)

variable (p : SLH.Params)

def WotsCorrect (suite : SLH.Suite) : Prop :=
  ∀ (sig : Slice U8) (msg seed : Node p) (a : address.Adrs) (pos : SLH.TreeAddress)
    (idx : U32), (sliceBytes sig).size = p.wotsBytes →
      arrayBytes a.bytes = (SLH.Address.wotsHash idx.val 0 0).encode pos →
      ∃ out, wots.wots_pk_from_sig (sha2 suite) (us p.len) sig msg seed a = Result.ok out ∧
        arrayBytes out = SLH.wotsPkFromSig p suite (sliceBytes sig)
          (arrayBytes msg) (arrayBytes seed) pos idx.val

theorem next_step (i n : Usize) (hi : i.val < n.val) :
    ∃ k : Usize, core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i, n⟩ =
      Result.ok (some i, ⟨k, n⟩) ∧ k.val = i.val + 1 := by
  obtain ⟨⟨opt, ⟨k, e⟩⟩, h, ho, hk, he⟩ :=
    spec_ok_exists (core.iter.range.IteratorRange.next_Usize_some_spec ⟨i,n⟩ hi)
  change e = n at he
  exact ⟨k, by simpa only [ho, he] using h, hk⟩

theorem next_done (n : Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨n, n⟩ =
      Result.ok (none, ⟨n, n⟩) := by
  obtain ⟨⟨opt, r⟩, h, ho, hr⟩ :=
    spec_ok_exists (core.iter.range.IteratorRange.next_Usize_none_spec ⟨n,n⟩ (le_refl _))
  exact ho ▸ hr ▸ h

def posBytes (pos : SLH.TreeAddress) : ByteArray :=
  SLH.toByte pos.layer 4 ++ SLH.toByte pos.tree 12

@[simp] theorem posBytes_size (pos : SLH.TreeAddress) : (posBytes pos).size = 16 := by
  simp [posBytes]

def treePrefix (pos : SLH.TreeAddress) :=
  posBytes pos ++ SLH.toByte 2 4 ++ SLH.toByte 0 4

@[simp] private theorem treePrefix_size (pos : SLH.TreeAddress) : (treePrefix pos).size = 24 := by
  simp [treePrefix]

theorem tree_update (a : address.Adrs) (pos : SLH.TreeAddress)
    (ha : (arrayBytes a.bytes).extract 0 24 = treePrefix pos) (height index : U32) :
    ∃ b c, a.set_tree_height height = .ok b ∧ b.set_tree_index index = .ok c ∧
      arrayBytes c.bytes = (SLH.Address.tree height.val index.val).encode pos ∧
      (arrayBytes c.bytes).extract 0 24 = treePrefix pos := by
  obtain ⟨b, hb, bb⟩ := set_tree_height_correct a height
  obtain ⟨c, hc, bc⟩ := set_tree_index_correct b index
  rw [bb, ha, ByteArray.extract_append_eq_left (by simp)] at bc
  refine ⟨b, c, hb, hc, bc, ?_⟩
  rw [bc, ByteArray.append_assoc, ByteArray.extract_append_eq_left (by simp)]

private theorem shift_bit (x : U32) :
    ∃ y : U32, (x >>> 1#i32 : Result U32) = .ok y ∧ y.val = x.val / 2 := by
  refine ⟨⟨x.bv.ushiftRight 1⟩, rfl, ?_⟩
  change (x.bv >>> 1).toNat = x.bv.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bit_zero (x : U32) : (x &&& 1#u32) = 0#u32 ↔ x.val % 2 = 0 := by
  rw [UScalar.eq_equiv, UScalar.val_and]
  exact (congrArg (· = 0) (Nat.and_two_pow_sub_one_eq_mod x.val 1)).to_iff

private theorem auth_slice (sig : Slice U8) (hs : (sliceBytes sig).size = p.xmssBytes)
    (j : Usize) (hj : j.val < p.h') :
    ∃ delta lo hi t,
      (j * (us p.n)) = Result.ok delta ∧ ((us p.wotsBytes) + delta) = Result.ok lo ∧
      (lo + (us p.n)) = Result.ok hi ∧
      core.slice.index.SliceIndexRangeUsizeSlice.index ⟨lo, hi⟩ sig = Result.ok t ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.repeat (us p.n) 0#u8).to_slice t =
        Result.ok t ∧
      arrayBytes ((Array.repeat (us p.n) 0#u8).from_slice t) =
        SLH.blockAt ((sliceBytes sig).extract p.wotsBytes p.xmssBytes) p.n j.val := by
  have lim : p.xmssBytes ≤ Usize.max := by
    rw [← us_xmssBytes p]
    scalar_tac
  have hbound : p.wotsBytes + (j.val + 1) * p.n ≤ p.xmssBytes := by
    unfold SLH.Params.wotsBytes SLH.Params.xmssBytes
    rw [Nat.add_mul p.len]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right p.n hj) _
  rw [Nat.add_mul, Nat.one_mul] at hbound
  obtain ⟨d, hd, bd⟩ := spec_ok_exists (Usize.mul_spec (x := j) (y := us p.n)
    (by rw [us_n]; omega))
  rw [us_n] at bd
  obtain ⟨lo, hlo, blo⟩ := spec_ok_exists (Usize.add_spec (x := us p.wotsBytes) (y := d)
    (by rw [us_wotsBytes]; omega))
  rw [us_wotsBytes] at blo
  obtain ⟨hi, hhi, bhi⟩ := spec_ok_exists (Usize.add_spec (x := lo) (y := us p.n)
    (by rw [us_n]; omega))
  rw [us_n] at bhi
  obtain ⟨t, ht, bt⟩ := index_range sig lo hi (by rw [UScalar.le_equiv]; omega)
    (by rw [← sliceBytes_size, hs]; omega)
  have hsize : (sliceBytes t).size = (us p.n).val := by
    rw [bt, ByteArray.size_extract, hs, us_n]; omega
  obtain ⟨hc, bc⟩ := copy_into (Array.repeat (us p.n) 0#u8) t hsize
  refine ⟨d, lo, hi, t, hd, hlo, hhi, ht, hc, ?_⟩
  rw [bc, bt, SLH.blockAt, ByteArray.extract_extract, Nat.add_mul, Nat.one_mul]
  exact congrArg₂ (sliceBytes sig).extract (by omega) (by omega)

private def path (suite : SLH.Suite) (seed : Node p) (pos : SLH.TreeAddress) (idx : Nat)
    (sig : Slice U8) (leaf : ByteArray) (j : Nat) :=
  SLH.rootFromAuth p suite (arrayBytes seed) pos .tree idx j leaf
    ((sliceBytes sig).extract p.wotsBytes p.xmssBytes)

private theorem auth_step (suite : SLH.Suite) (hx : Hashes suite) (seed : Node p)
    (pos : SLH.TreeAddress) (idx : Nat) (sig : Slice U8) (hs : (sliceBytes sig).size = p.xmssBytes)
    (leaf : ByteArray) (j : Usize) (hj : j.val < p.h') (a : address.Adrs)
    (ha : (arrayBytes a.bytes).extract 0 24 = treePrefix pos)
    (i : U32) (hi : i.val = idx >>> j.val) (node : Node p)
    (hn : arrayBytes node = path p suite seed pos idx sig leaf j.val) :
    ∃ (k : Usize) (b : address.Adrs) (parent : U32) (out : Node p),
      xmss_pk_from_sig_loop.body (sha2 suite) sig seed (us p.wotsBytes) ⟨j, (us p.h')⟩ node a i =
        Result.ok (.cont (⟨k, (us p.h')⟩, out, b, parent)) ∧
      k.val = j.val + 1 ∧ (arrayBytes b.bytes).extract 0 24 = treePrefix pos ∧
      parent.val = idx >>> k.val ∧ arrayBytes out = path p suite seed pos idx sig leaf k.val := by
  obtain ⟨k, hnext, hk⟩ := next_step j (us p.h') (by rwa [us_hp])
  obtain ⟨d, lo, high, t, hd, hlo, hhi, ht, hc, bc⟩ := auth_slice p sig hs j hj
  obtain ⟨parent, shift, bp⟩ := shift_bit i
  rw [hi] at bp
  have hk32 : (UScalar.cast .U32 k).val = j.val + 1 := by
    rw [UScalar.cast_val_eq, hk]
    have : p.h' ≤ 9 := by cases p <;> decide
    exact Nat.mod_eq_of_lt (show j.val + 1 < 2 ^ 32 by omega)
  obtain ⟨b₁, b, hb₁, hb, bb, pre⟩ := tree_update a pos ha (UScalar.cast .U32 k) parent
  have index : parent.val = idx >>> k.val := by rw [hk, Nat.shiftRight_succ]; exact bp
  let auth := (Array.repeat (us p.n) 0#u8).from_slice t
  refine ⟨k, b, parent, ?_⟩
  simp only [xmss_pk_from_sig_loop.body, hnext, Aeneas.Std.uncurry, bind_ok,
    hd, hlo, lift, Array.to_slice_mut, hhi, Slice.index_SliceIndexRangeUsizeSliceInst, ht,
    hc, shift, add_eq j 1#usize k hk.symm, hb₁, hb, bne_iff_ne, ne_eq, bit_zero, hi]
  by_cases even : (idx >>> j.val) % 2 = 0
  · obtain ⟨out, ho, bo⟩ := hash_h_correct p (us_n p) suite hx seed node auth b pos _ bb
    refine ⟨out, ?_, hk, pre, index, ?_⟩
    · rw [ite_eq_right (by simp [even]), ho, bind_ok]
    · rw [bo, hn, show arrayBytes auth = _ from bc, hk32, bp, hk]
      unfold path
      rw [SLH.rootFromAuth.eq_2, ite_eq_left even]
  · obtain ⟨out, ho, bo⟩ := hash_h_correct p (us_n p) suite hx seed auth node b pos _ bb
    refine ⟨out, ?_, hk, pre, index, ?_⟩
    · rw [ite_eq_left even, ho, bind_ok]
    · rw [bo, hn, show arrayBytes auth = _ from bc, hk32, bp, hk]
      unfold path
      rw [SLH.rootFromAuth.eq_2, ite_eq_right even]

/-- After j steps, the index is the original index shifted by j bits, and
the node is exactly the root computed from the first j siblings. -/
private theorem auth_loop (suite : SLH.Suite) (hx : Hashes suite) (seed : Node p)
    (pos : SLH.TreeAddress) (idx : Nat) (sig : Slice U8) (hs : (sliceBytes sig).size = p.xmssBytes)
    (leaf : ByteArray) (j : Usize) (hj : j.val ≤ p.h') (a : address.Adrs)
    (ha : (arrayBytes a.bytes).extract 0 24 = treePrefix pos)
    (i : U32) (hi : i.val = idx >>> j.val) (node : Node p)
    (hn : arrayBytes node = path p suite seed pos idx sig leaf j.val) :
    ∃ out, xmss_pk_from_sig_loop (sha2 suite) ⟨j, (us p.h')⟩ sig seed (us p.wotsBytes) node a i = Result.ok out ∧
      arrayBytes out = path p suite seed pos idx sig leaf p.h' := by
  by_cases step : j.val < p.h'
  · obtain ⟨k, b, parent, out, hadv, hk, hb, hp, ho⟩ :=
      auth_step p suite hx seed pos idx sig hs leaf j step a ha i hi node hn
    obtain ⟨root, hr, br⟩ :=
      auth_loop suite hx seed pos idx sig hs leaf k (by omega) b hb parent hp out ho
    refine ⟨root, ?_, br⟩
    rw [xmss_pk_from_sig_loop, loop]
    simp only [hadv, bind_ok]
    exact hr
  · have done : j = (us p.h') := by rw [UScalar.eq_equiv, us_hp]; omega
    subst j
    rw [us_hp] at hn
    refine ⟨node, ?_, hn⟩
    rw [xmss_pk_from_sig_loop, loop]
    simp only [xmss_pk_from_sig_loop.body, next_done, bind_ok, Aeneas.Std.uncurry]
termination_by p.h' - j.val
decreasing_by omega

theorem init_addresses (a : address.Adrs) (pos : SLH.TreeAddress)
    (ha : (arrayBytes a.bytes).extract 0 16 = posBytes pos) (idx : U32) :
    ∃ b c t, a.set_type_and_clear address.WOTS_HASH = .ok b ∧ b.set_key_pair_address idx = .ok c ∧
      arrayBytes c.bytes = (SLH.Address.wotsHash idx.val 0 0).encode pos ∧
      a.set_type_and_clear address.TREE = .ok t ∧
      (arrayBytes t.bytes).extract 0 24 = treePrefix pos := by
  obtain ⟨b, hb, bb⟩ := set_type_and_clear_correct a address.WOTS_HASH
  obtain ⟨c, hc, bc⟩ := set_key_pair_address_correct b idx
  obtain ⟨t, ht, bt⟩ := set_type_and_clear_correct a address.TREE
  refine ⟨b, c, t, hb, hc, ?_, ht, ?_⟩
  · have tail (front : ByteArray) (hp : front.size = 20) :
        (front ++ SLH.toByte 0 12).extract 24 32 = SLH.toByte 0 4 ++ SLH.toByte 0 4 := by
      exact ByteArray.extract_append_size_add' (k := 20) (i := 4) (j := 12) hp.symm
    rw [bc, bb, ha, ByteArray.extract_append_eq_left (by simp), tail _ (by simp),
      ← ByteArray.append_assoc, address.WOTS_HASH]
    rfl
  · rw [bt, ha, address.TREE, show SLH.toByte 0 12 = SLH.toByte 0 4 ++ SLH.toByte 0 8 by rfl,
      ← ByteArray.append_assoc, ByteArray.extract_append_eq_left (by simp)]
    rfl

theorem xmss_correct (suite : SLH.Suite) (hx : Hashes suite) (hw : WotsCorrect p suite)
    (idx : U32) (sig : Slice U8) (msg seed : Node p) (a : address.Adrs) (pos : SLH.TreeAddress)
    (hs : (sliceBytes sig).size = p.xmssBytes) (ha : (arrayBytes a.bytes).extract 0 16 = posBytes pos) :
    ∃ out, xmss_pk_from_sig (sha2 suite) (us p.h') (us p.len) idx sig msg seed a = Result.ok out ∧
      arrayBytes out = SLH.xmssPkFromSig p suite idx.val (sliceBytes sig)
        (arrayBytes msg) (arrayBytes seed) pos := by
  have hlen : sig.len = (us p.xmssBytes) := by rw [UScalar.eq_equiv]; simpa using hs
  obtain ⟨b, c, t, hb, hc, bc, ht, bt⟩ := init_addresses a pos ha idx
  obtain ⟨w, hw', bw⟩ := index_to sig (us p.wotsBytes) (by rw [← sliceBytes_size, hs, us_wotsBytes]; cases p <;> decide)
  obtain ⟨leaf, hl, bl⟩ := hw w msg seed c pos idx (by rw [bw, ByteArray.size_extract, hs, us_wotsBytes]; cases p <;> rfl) bc
  obtain ⟨out, ho, bo⟩ := auth_loop p suite hx seed pos idx.val sig hs (arrayBytes leaf)
    0#usize (by exact Nat.zero_le _) t bt idx (by simp) leaf rfl
  refine ⟨out, ?_, ?_⟩
  · simp only [xmss_pk_from_sig, lift, bind_ok, hlen, massert, ↓reduceIte,
      mul_eq (us p.len) (us p.n) (us p.wotsBytes) (by cases p <;> rfl),
      add_eq (us p.len) (us p.h') (us (p.len + p.h')) (by cases p <;> rfl),
      mul_eq (us (p.len + p.h')) (us p.n) (us p.xmssBytes) (by cases p <;> rfl),
      wrap_add_eq (us p.len) (us p.h') (us (p.len + p.h')) (by cases p <;> rfl),
      wrap_mul_eq (us (p.len + p.h')) (us p.n) (us p.xmssBytes) (by cases p <;> rfl), hb, hc, ht,
      Slice.index_SliceIndexRangeToUsizeSliceInst, hw', hl, ho]
  · rw [bo, bl, bw, us_wotsBytes]
    rfl

end Fast
