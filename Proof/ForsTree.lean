import Arithmetic
import Slices
import Hash
import Sizes
import Address

open Aeneas Aeneas.Std fast_slh

namespace Fast.Fors

abbrev Node (p : SLH.Params) := Aeneas.Std.Array U8 (us p.n)

/-- Each tree contributes one secret value followed by `a` authentication nodes. -/
def width (p : SLH.Params) := (1 + p.a) * p.n

@[simp] theorem us_width (p : SLH.Params) : (us (width p)).val = width p := by
  cases p <;> rfl

theorem width_eq (p : SLH.Params) : width p = p.a * p.n + p.n := by
  rw [width, Nat.add_comm, Nat.succ_mul]

/-- FORS_TREE, with only the two words overwritten at each step left unspecified. -/
def Tree (a : address.Adrs) (pos : SLH.TreeAddress) (kp : Nat) : Prop :=
  ∃ h i : Nat, arrayBytes a.bytes = (SLH.Address.forsTree kp h i).encode pos

theorem setNode (a : address.Adrs) (pos : SLH.TreeAddress) (kp : Nat) (ha : Tree a pos kp)
    (h i : U32) :
    ∃ b c, a.set_tree_height h = .ok b ∧ b.set_tree_index i = .ok c ∧
      arrayBytes c.bytes = (SLH.Address.forsTree kp h.val i.val).encode pos := by
  obtain ⟨height, index, old⟩ := ha
  obtain ⟨b, hb, bb⟩ := set_tree_height_correct a h
  obtain ⟨c, hc, bc⟩ := set_tree_index_correct b i
  refine ⟨b, c, hb, hc, ?_⟩
  rw [bc, bb, old]
  simp only [SLH.Address.encode, SLH.Address.words]
  rw [ByteArray.append_assoc (b := SLH.toByte height 4),
    ByteArray.extract_append_eq_left (i := 24) (by simp),
    ByteArray.extract_append_eq_left (by simp)]

theorem setRoots (a : address.Adrs) (pos : SLH.TreeAddress) (kp : Nat) (ha : Tree a pos kp) :
    ∃ b x c, a.set_type_and_clear address.FORS_ROOTS = .ok b ∧
      a.get_key_pair_address = .ok x ∧ b.set_key_pair_address x = .ok c ∧
      arrayBytes c.bytes = (SLH.Address.forsRoots kp).encode pos := by
  obtain ⟨height, index, old⟩ := ha
  obtain ⟨b, hb, bb⟩ := set_type_and_clear_correct a address.FORS_ROOTS
  obtain ⟨x, hx, bx⟩ := get_key_pair_address_correct a
  obtain ⟨c, hc, bc⟩ := set_key_pair_address_correct b x
  refine ⟨b, x, c, hb, hx, hc, ?_⟩
  let prefix16 := SLH.toByte pos.layer 4 ++ SLH.toByte pos.tree 12
  have hp : prefix16.size = 16 := by simp [prefix16]
  have addr : arrayBytes a.bytes =
      prefix16 ++ SLH.toByte 3 4 ++ (SLH.toByte kp 4 ++ (SLH.toByte height 4 ++ SLH.toByte index 4)) := by
    rw [old]
    simp only [SLH.Address.encode, SLH.Address.words, prefix16, ByteArray.append_assoc]
  rw [addr] at bx bb
  rw [ByteArray.append_assoc (a := prefix16), ByteArray.extract_append_eq_left hp.symm] at bb
  have e : SLH.toByte x.val 4 = SLH.toByte kp 4 := by
    rw [bx]
    calc
      _ = (SLH.toByte kp 4 ++ (SLH.toByte height 4 ++ SLH.toByte index 4)).extract 0 4 :=
          ByteArray.extract_append_size_add' (k := 20) (i := 0) (j := 4) (by simp [hp])
      _ = _ := ByteArray.extract_append_eq_left (by simp)
  have tail (front : ByteArray) (hf : front.size = 20) :
      (front ++ SLH.toByte 0 12).extract 24 32 = SLH.toByte 0 4 ++ SLH.toByte 0 4 := by
    calc
      _ = (SLH.toByte 0 12).extract 4 12 :=
          ByteArray.extract_append_size_add' (k := 20) (i := 4) (j := 12) hf.symm
      _ = _ := by rfl
  rw [bc, bb, e, ByteArray.extract_append_eq_left (by simp [hp]), tail _ (by simp [hp]),
    ← ByteArray.append_assoc, address.FORS_ROOTS]
  rfl

theorem sibling (p : SLH.Params) (part : Slice U8)
    (hlen : (sliceBytes part).size = width p)
    (j k : Usize) (hj : j.val < p.a) (hk : k.val = j.val + 1) :
    ∃ off stop t,
      (k * us p.n) = Result.ok off ∧ (off + us p.n) = Result.ok stop ∧
      core.slice.index.SliceIndexRangeUsizeSlice.index ⟨off, stop⟩ part = Result.ok t ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.repeat (us p.n) 0#u8).to_slice t =
        Result.ok t ∧
      arrayBytes ((Array.repeat (us p.n) 0#u8).from_slice t) =
        SLH.blockAt ((sliceBytes part).extract p.n (sliceBytes part).size) p.n j.val := by
  have maxWidth : width p ≤ Usize.max := by rw [← us_width]; scalar_tac
  have bound : k.val * p.n + p.n ≤ width p := by
    rw [width_eq, hk]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) _
  obtain ⟨off, hoff, boff⟩ := spec_ok_exists
    (Usize.mul_spec (x := k) (y := us p.n) (by rw [us_n]; omega))
  rw [us_n] at boff
  obtain ⟨stop, hstop, bstop⟩ := spec_ok_exists
    (Usize.add_spec (x := off) (y := us p.n) (by rw [us_n]; omega))
  rw [us_n] at bstop
  obtain ⟨t, ht, bt⟩ := index_range part off stop (by rw [UScalar.le_equiv]; omega)
    (by rw [← sliceBytes_size, hlen]; omega)
  have size : (sliceBytes t).size = (us p.n).val := by
    rw [bt, ByteArray.size_extract, hlen, us_n]
    omega
  obtain ⟨hc, bc⟩ := copy_into (Array.repeat (us p.n) 0#u8) t size
  refine ⟨off, stop, t, hoff, hstop, ht, hc, ?_⟩
  rw [bc, bt, SLH.blockAt, ByteArray.extract_extract, hlen, bstop, boff, hk]
  rw [hk] at bound
  rw [Nat.add_comm p.n ((j.val + 1) * p.n), Nat.min_eq_left bound, Nat.succ_mul]
  rw [Nat.add_comm (j.val * p.n)]

/-- The node obtained from the first `height` siblings in one FORS signature block. -/
def path (p : SLH.Params) (suite : SLH.Suite) (seed : Node p) (pos : SLH.TreeAddress) (kp idx : Nat)
    (part leaf : ByteArray) (height : Nat) : ByteArray :=
  SLH.rootFromAuth p suite (arrayBytes seed) pos (.forsTree kp)
    idx height leaf (part.extract p.n part.size)

/-- Both evaluation orders shift the same node index, write the parent
address, and test the low bit of the child index for sibling ordering. -/
theorem parentAddress (p : SLH.Params) (pos : SLH.TreeAddress) (kp idx : Nat)
    (j k : Usize) (hj : j.val < p.a) (hk : k.val = j.val + 1)
    (a : address.Adrs) (ha : Tree a pos kp) (i : U32) (hi : i.val = idx >>> j.val) :
    ∃ parent b₁ b, (i >>> 1#i32) = Result.ok parent ∧
      a.set_tree_height (UScalar.cast .U32 k) = .ok b₁ ∧ b₁.set_tree_index parent = .ok b ∧
      arrayBytes b.bytes = (SLH.Address.forsTree kp (j.val + 1) ((idx >>> j.val) / 2)).encode pos ∧
      (((i &&& 1#u32) != 0#u32) = true ↔ (idx >>> j.val) % 2 ≠ 0) ∧
      parent.val = idx >>> k.val := by
  obtain ⟨parent, shift, bp, _⟩ := spec_ok_exists
    (U32.ShiftRight_IScalar_spec i 1#i32 (by decide) (by decide))
  change parent.val = i.val >>> 1 at bp
  rw [hi, Nat.shiftRight_eq_div_pow (idx >>> j.val) 1] at bp
  have hk32 : (UScalar.cast .U32 k).val = j.val + 1 := by
    rw [UScalar.cast_val_eq, hk]
    have bound : p.a ≤ 14 := by cases p <;> decide
    exact Nat.mod_eq_of_lt (show j.val + 1 < 2 ^ 32 by omega)
  obtain ⟨b₁, b, hb₁, hb, bb⟩ := setNode a pos kp ha (UScalar.cast .U32 k) parent
  have parity : ((i &&& 1#u32) != 0#u32) = true ↔ (idx >>> j.val) % 2 ≠ 0 := by
    rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, UScalar.val_and, hi]
    change ¬((idx >>> j.val) &&& (2^1 - 1)) = 0 ↔ _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have index : parent.val = idx >>> k.val := by rw [hk, Nat.shiftRight_succ]; exact bp
  rw [hk32, bp] at bb
  exact ⟨parent, b₁, b, shift, hb₁, hb, bb, parity, index⟩

private theorem climb (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite) (seed : Node p)
    (pos : SLH.TreeAddress) (kp idx : Nat) (part : Slice U8) (hlen : (sliceBytes part).size = width p)
    (leaf : ByteArray) (j : Usize) (hj : j.val < p.a) (a : address.Adrs) (ha : Tree a pos kp)
    (i : U32) (hi : i.val = idx >>> j.val) (node : Node p)
    (hn : arrayBytes node = path p suite seed pos kp idx (sliceBytes part) leaf j.val) :
    ∃ (k : Usize) (b : address.Adrs) (parent : U32) (out : Node p),
      fors.fors_pk_from_sig_loop0_loop0.body (sha2 suite) seed part ⟨j, us p.a⟩ a i node =
        Result.ok (.cont (⟨k, us p.a⟩, b, parent, out)) ∧
      k.val = j.val + 1 ∧ Tree b pos kp ∧ parent.val = idx >>> k.val ∧
      arrayBytes out = path p suite seed pos kp idx (sliceBytes part) leaf k.val := by
  obtain ⟨⟨o, ⟨k, e⟩⟩, hnext, h⟩ := spec_ok_exists
    (core.iter.range.IteratorRange.next_Usize_some_spec ⟨j, us p.a⟩ (by simpa using hj))
  simp only [WP.uncurry'_pair] at h
  obtain ⟨rfl, hk, rfl⟩ := h
  have h₁ := add_eq 1#usize j k (by rw [hk, Nat.add_comm]; rfl)
  have h₂ := add_eq j 1#usize k hk.symm
  obtain ⟨off, stop, t, hoff, hstop, ht, hc, bc⟩ := sibling p part hlen j k hj hk
  obtain ⟨parent, b₁, b, shift, hb₁, hb, bb, parity, index⟩ :=
    parentAddress p pos kp idx j k hj hk a ha i hi
  let auth := (Array.repeat (us p.n) 0#u8).from_slice t
  refine ⟨k, b, parent, ?_⟩
  simp only [fors.fors_pk_from_sig_loop0_loop0.body, hnext, Aeneas.Std.uncurry, bind_ok,
    h₁, hoff, lift, Array.to_slice_mut,
    hstop, Slice.index_SliceIndexRangeUsizeSliceInst, ht, hc, shift, h₂, hb₁, hb, parity]
  by_cases even : (idx >>> j.val) % 2 = 0
  · obtain ⟨out, ho, bo⟩ := hash_h_correct p (us_n p) suite hx seed node auth b pos _ bb
    refine ⟨out, ?_, hk, ⟨_, _, bb⟩, index, ?_⟩
    · rw [ite_eq_right (by simp [even]), ho, bind_ok]
    · rw [bo, hn, show arrayBytes auth = _ from bc, hk]
      unfold path
      rw [SLH.rootFromAuth.eq_2, ite_eq_left even]
  · obtain ⟨out, ho, bo⟩ := hash_h_correct p (us_n p) suite hx seed auth node b pos _ bb
    refine ⟨out, ?_, hk, ⟨_, _, bb⟩, index, ?_⟩
    · rw [ite_eq_left even, ho, bind_ok]
    · rw [bo, hn, show arrayBytes auth = _ from bc, hk]
      unfold path
      rw [SLH.rootFromAuth.eq_2, ite_eq_right even]

/-- The inner loop consumes all `p.a` siblings. The global index at height `j`
is the original leaf index shifted right by `j`. -/
theorem inner (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite) (seed : Node p)
    (pos : SLH.TreeAddress) (kp idx : Nat) (part : Slice U8) (hlen : (sliceBytes part).size = width p)
    (leaf : ByteArray) (j : Usize) (hj : j.val ≤ p.a) (a : address.Adrs) (ha : Tree a pos kp)
    (i : U32) (hi : i.val = idx >>> j.val) (node : Node p)
    (hn : arrayBytes node = path p suite seed pos kp idx (sliceBytes part) leaf j.val) :
    ∃ b out, fors.fors_pk_from_sig_loop0_loop0 (sha2 suite) ⟨j, us p.a⟩ seed a part i node =
        Result.ok (b, out) ∧ Tree b pos kp ∧
      arrayBytes out = path p suite seed pos kp idx (sliceBytes part) leaf p.a := by
  by_cases step : j.val < p.a
  · obtain ⟨k, b, parent, out, hs, hk, hb, hp, ho⟩ :=
      climb p suite hx seed pos kp idx part hlen leaf j step a ha i hi node hn
    obtain ⟨c, root, hr, hc, br⟩ :=
      inner p suite hx seed pos kp idx part hlen leaf k (by omega) b hb parent hp out ho
    refine ⟨c, root, ?_, hc, br⟩
    rw [fors.fors_pk_from_sig_loop0_loop0, loop]
    simp only [hs, bind_ok]
    exact hr
  · have done : j.val = p.a := by omega
    obtain ⟨⟨o, iter⟩, hnext, h⟩ := spec_ok_exists
      (core.iter.range.IteratorRange.next_Usize_none_spec ⟨j, us p.a⟩ (by simpa using done.ge))
    simp only [WP.uncurry'_pair] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [done] at hn
    refine ⟨a, node, ?_, ha, hn⟩
    rw [fors.fors_pk_from_sig_loop0_loop0, loop]
    simp only [fors.fors_pk_from_sig_loop0_loop0.body, hnext, bind_ok, Aeneas.Std.uncurry]
termination_by p.a - j.val
decreasing_by omega

end Fast.Fors
