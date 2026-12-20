import Common

open Aeneas Aeneas.Std fast_slh

namespace Fast

private theorem result_ok {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ x, m = .ok x ∧ p x := by
  cases m <;> simp_all

private theorem be (n : Nat) (x : BitVec (8 * n)) :
    x.toBEBytes.map UInt8.ofBitVec = (SLH.toByte x.toNat n).data.toList := by
  induction n with
  | zero =>
    rw [BitVec.toBEBytes, BitVec.toLEBytes, ite_eq_right (by decide)]
    rfl
  | succ n ih =>
    have h : x.toNat / 2^8 < 2^(8*n) := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_add]
      exact x.isLt
    have hstep : x.toLEBytes = x.setWidth 8 ::
        ((x >>> 8).setWidth (8*n)).toLEBytes := by
      rw [BitVec.toLEBytes, ite_eq_left (by omega),
          show 8 * (n+1) - 8 = 8*n by omega]
    unfold BitVec.toBEBytes at *
    rw [hstep, List.reverse_cons, List.map_append, ih, BitVec.toNat_setWidth,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h,
        SLH.toByte, ByteArray.data_push, Array.toList_push]
    have last : UInt8.ofBitVec (x.setWidth 8) = UInt8.ofNat x.toNat := by
      rw [← UInt8.toNat_inj, UInt8.toNat_ofNat']
      change (x.setWidth 8).toNat = _
      rw [BitVec.toNat_setWidth]
    rw [List.map_cons, last]
    rfl

theorem be32 (x : U32) :
    arrayBytes (core.num.U32.to_be_bytes x) = SLH.toByte x.val 4 := by
  apply ByteArray.ext
  apply _root_.Array.toList_inj.mp
  rw [arrayBytes, List.toList_toArray, core.num.U32.to_be_bytes, Array.from_val, List.map_map]
  exact be 4 x.bv

theorem be64 (x : U64) :
    arrayBytes (core.num.U64.to_be_bytes x) = SLH.toByte x.val 8 := by
  apply ByteArray.ext
  apply _root_.Array.toList_inj.mp
  rw [arrayBytes, List.toList_toArray, core.num.U64.to_be_bytes, Array.from_val, List.map_map]
  exact be 8 x.bv

private theorem overwrite {a b : Aeneas.Std.Array U8 32#usize} {i : Nat} {s : Slice U8}
    (h : b.val = a.val.setSlice! i s.val) (v : ByteArray) (hs : sliceBytes s = v)
    (fit : v.size ≤ 32 - i) :
    arrayBytes b = (arrayBytes a).extract 0 i ++ v ++ (arrayBytes a).extract (i + v.size) 32 := by
  subst v
  apply ByteArray.ext
  apply _root_.Array.toList_inj.mp
  simp only [sliceBytes_size, Slice.length] at fit ⊢
  simp only [ByteArray.toList_data_append, ByteArray.data_extract, _root_.Array.toList_extract,
    List.extract_eq_take_drop, arrayBytes, sliceBytes, List.toList_toArray, h,
    List.setSlice!, Array.property, List.drop_zero]
  rw [show (32#usize).val = 32 by rfl, Nat.min_eq_left fit]
  simp

theorem set_layer_address_correct (a : address.Adrs) (x : U32) :
    ∃ a', a.set_layer_address x = .ok a' ∧
      arrayBytes a'.bytes = SLH.toByte x.val 4 ++
        (arrayBytes a.bytes).extract 4 32 := by
  apply result_ok
  simp only [address.Adrs.set_layer_address, lift, bind_ok]
  step*
  rw [overwrite (s_post2 s2) (SLH.toByte x.val 4) (by rw [s2_post, sliceBytes_to_slice, be32]) (by simp)]
  simp

theorem set_key_pair_address_correct (a : address.Adrs) (x : U32) :
    ∃ a', a.set_key_pair_address x = .ok a' ∧
      arrayBytes a'.bytes = (arrayBytes a.bytes).extract 0 20 ++ SLH.toByte x.val 4 ++
        (arrayBytes a.bytes).extract 24 32 := by
  apply result_ok
  simp only [address.Adrs.set_key_pair_address, lift, bind_ok]
  step*
  rw [overwrite (s_post2 s2) (SLH.toByte x.val 4) (by rw [s2_post, sliceBytes_to_slice, be32]) (by simp)]
  simp

theorem set_chain_address_correct (a : address.Adrs) (x : U32) :
    ∃ a', a.set_chain_address x = .ok a' ∧
      arrayBytes a'.bytes = (arrayBytes a.bytes).extract 0 24 ++ SLH.toByte x.val 4 ++
        (arrayBytes a.bytes).extract 28 32 := by
  apply result_ok
  simp only [address.Adrs.set_chain_address, lift, bind_ok]
  step*
  rw [overwrite (s_post2 s2) (SLH.toByte x.val 4) (by rw [s2_post, sliceBytes_to_slice, be32]) (by simp)]
  simp

theorem set_hash_address_correct (a : address.Adrs) (x : U32) :
    ∃ a', a.set_hash_address x = .ok a' ∧
      arrayBytes a'.bytes = (arrayBytes a.bytes).extract 0 28 ++ SLH.toByte x.val 4 := by
  apply result_ok
  simp only [address.Adrs.set_hash_address, lift, bind_ok]
  step*
  rw [overwrite (s_post2 s2) (SLH.toByte x.val 4) (by rw [s2_post, sliceBytes_to_slice, be32]) (by simp)]
  simp

theorem set_tree_height_correct (a : address.Adrs) (x : U32) :
    ∃ a', a.set_tree_height x = .ok a' ∧
      arrayBytes a'.bytes = (arrayBytes a.bytes).extract 0 24 ++ SLH.toByte x.val 4 ++
        (arrayBytes a.bytes).extract 28 32 :=
  set_chain_address_correct a x

theorem set_tree_index_correct (a : address.Adrs) (x : U32) :
    ∃ a', a.set_tree_index x = .ok a' ∧
      arrayBytes a'.bytes = (arrayBytes a.bytes).extract 0 28 ++ SLH.toByte x.val 4 :=
  set_hash_address_correct a x

private theorem toByte_split (x m n : Nat) :
    (SLH.toByte x (m+n)).data.toList =
    (SLH.toByte (x / 256^n) m).data.toList ++ (SLH.toByte x n).data.toList := by
  induction n generalizing x with
  | zero => simp [SLH.toByte]
  | succ n ih =>
    rw [Nat.add_succ, SLH.toByte, ByteArray.data_push, Array.toList_push, ih,
        Nat.div_div_eq_div_mul, Nat.pow_succ', SLH.toByte.eq_2 x n,
        ByteArray.data_push, Array.toList_push, List.append_assoc]

private theorem tree_bytes (x : U64) :
    SLH.toByte x.val 12 = SLH.toByte 0 4 ++ SLH.toByte x.val 8 := by
  apply ByteArray.ext
  apply _root_.Array.toList_inj.mp
  rw [show 12 = 4 + 8 from rfl, toByte_split x.val 4 8,
    Nat.div_eq_of_lt (show x.val < 256^8 from x.bv.isLt), ByteArray.toList_data_append]

theorem set_tree_address_correct (a : address.Adrs) (x : U64) :
    ∃ a', a.set_tree_address x = .ok a' ∧
      arrayBytes a'.bytes = (arrayBytes a.bytes).extract 0 4 ++ SLH.toByte x.val 12 ++
        (arrayBytes a.bytes).extract 16 32 := by
  apply result_ok
  simp only [address.Adrs.set_tree_address, lift, bind_ok]
  step*
  have hz : sliceBytes s1 = SLH.toByte 0 4 := by
    rw [sliceBytes, s1_post1, s_post1]
    rfl
  rw [overwrite (s2_post2 s4) (SLH.toByte x.val 8) (by rw [s4_post, sliceBytes_to_slice, be64]) (by simp),
    overwrite (s_post2 s1) _ hz (by simp), tree_bytes]
  simp only [SLH.size_toByte, Nat.reduceAdd]
  have sz : ((arrayBytes a.bytes).extract 0 4 ++ SLH.toByte 0 4).size = 8 := by simp
  rw [ByteArray.extract_append_eq_left sz.symm]
  have cut (u v : ByteArray) (hu : u.size = 8) :
      (u ++ v.extract 8 32).extract 16 32 = v.extract 16 32 := by
    calc
      _ = (v.extract 8 32).extract 8 24 :=
          ByteArray.extract_append_size_add' (k := 8) (i := 8) (j := 24) hu.symm
      _ = _ := by rw [ByteArray.extract_extract]; rfl
  rw [cut _ _ sz]
  simp only [ByteArray.append_assoc]

theorem set_type_and_clear_correct (a : address.Adrs) (x : U32) :
    ∃ a', a.set_type_and_clear x = .ok a' ∧
      arrayBytes a'.bytes = (arrayBytes a.bytes).extract 0 16 ++ SLH.toByte x.val 4 ++
        SLH.toByte 0 12 := by
  apply result_ok
  simp only [address.Adrs.set_type_and_clear, lift, bind_ok]
  step*
  have hz : sliceBytes s4 = SLH.toByte 0 12 := by
    rw [sliceBytes, s4_post1, s3_post1]
    rfl
  rw [overwrite (s3_post2 s4) _ hz (by simp),
    overwrite (s_post2 s2) (SLH.toByte x.val 4) (by rw [s2_post, sliceBytes_to_slice, be32]) (by simp)]
  rw [ByteArray.extract_append_eq_left (by simp)]
  simp

theorem zero_address_correct :
    ∃ a, address.Adrs.zero = .ok a ∧ arrayBytes a.bytes = SLH.toByte 0 32 := by
  refine ⟨_, rfl, ?_⟩
  simp only [arrayBytes, Array.repeat_val]
  rfl

/-- The four address operations immediately after split_digest in verify_raw. -/
def forsAddress (tree : U64) (leaf : U32) : Result address.Adrs := do
  let a ← address.Adrs.zero
  let a ← a.set_tree_address tree
  let a ← a.set_type_and_clear address.FORS_TREE
  a.set_key_pair_address leaf

theorem fors_address_correct (tree : U64) (leaf : U32) :
    ∃ a, forsAddress tree leaf = .ok a ∧
      arrayBytes a.bytes = (SLH.Address.forsTree leaf.val 0 0).encode ⟨0, tree.val⟩ := by
  obtain ⟨a, ha, ba⟩ := zero_address_correct
  obtain ⟨b, hb, bb⟩ := set_tree_address_correct a tree
  obtain ⟨c, hc, bc⟩ := set_type_and_clear_correct b address.FORS_TREE
  obtain ⟨d, hd, bd⟩ := set_key_pair_address_correct c leaf
  refine ⟨d, by simp only [forsAddress, ha, hb, hc, hd, bind_ok], ?_⟩
  rw [bd, bc, bb, ba, ByteArray.extract_append_eq_left (by simp),
    ByteArray.extract_append_eq_left (by simp)]
  have tail (front : ByteArray) (hp : front.size = 20) :
      (front ++ SLH.toByte 0 12).extract 24 32 = SLH.toByte 0 4 ++ SLH.toByte 0 4 := by
    calc
      _ = (SLH.toByte 0 12).extract 4 12 :=
          ByteArray.extract_append_size_add' (k := 20) (i := 4) (j := 12) hp.symm
      _ = _ := by rfl
  rw [tail _ (by simp), ← ByteArray.append_assoc, address.FORS_TREE]
  rfl

private theorem little_roundtrip (l : List Byte) {w : Nat} (h : 8 * l.length = w) :
    ((BitVec.fromLEBytes l).cast h).toLEBytes = l := by
  apply List.ext_getElem
  · rw [BitVec.toLEBytes_length]; omega
  intro i h1 h2
  apply (Byte.eq_iff _ _).mpr
  intro j hj
  rw [List.Inhabited_getElem_eq_getElem! _ _ h1,
      List.Inhabited_getElem_eq_getElem! _ _ h2, BitVec.toLEBytes_getElem!_testBit _ _ _ hj,
      BitVec.getElem!_cast, BitVec.fromLEBytes_getElem!, show (8 * i + j) / 8 = i by omega,
      show (8 * i + j) % 8 = j by omega]

private theorem be_roundtrip (v : Aeneas.Std.Array U8 4#usize) :
    core.num.U32.to_be_bytes (core.num.U32.from_be_bytes v) = v := by
  apply Aeneas.Std.Array.ext
  simp only [core.num.U32.to_be_bytes, core.num.U32.from_be_bytes, Array.from_val,
    BitVec.toBEBytes, BitVec.fromBEBytes, BitVec.cast_cast]
  erw [little_roundtrip ((v.val.map U8.bv).reverse) (w := 32) (by simp), List.reverse_reverse]
  simp [List.map_map, Function.comp_def]

theorem get_key_pair_address_correct (a : address.Adrs) :
    ∃ x, a.get_key_pair_address = .ok x ∧
      SLH.toByte x.val 4 = (arrayBytes a.bytes).extract 20 24 := by
  apply result_ok
  unfold address.Adrs.get_key_pair_address
  step*
  rw [← be32, be_roundtrip]
  apply ByteArray.ext
  apply _root_.Array.toList_inj.mp
  simp only [ByteArray.data_extract, _root_.Array.toList_extract, arrayBytes,
    List.toList_toArray, Array.make_val]
  apply List.ext_getElem
  · simp
  intro j hj hj'
  have h : j < 4 := by simpa using hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [i_post, i1_post, i2_post, i3_post]

end Fast
