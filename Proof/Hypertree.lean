import Xmss

open Aeneas Aeneas.Std fast_slh
open fast_slh.hypertree

namespace Fast

variable (p : SLH.Params)

def htBytes : Nat := p.d * p.xmssBytes

@[simp] theorem us_htBytes : (us (htBytes p)).val = htBytes p := by
  cases p <;> rfl

theorem layer_address (layer : Usize) (tree : U64) (hl : layer.val < p.d) :
    ∃ a b c, address.Adrs.zero = .ok a ∧
      a.set_layer_address (UScalar.cast .U32 layer) = .ok b ∧
      b.set_tree_address tree = .ok c ∧
      (arrayBytes c.bytes).extract 0 16 = posBytes ⟨layer.val, tree.val⟩ := by
  obtain ⟨a, ha, _⟩ := zero_address_correct
  obtain ⟨b, hb, bb⟩ := set_layer_address_correct a (UScalar.cast .U32 layer)
  obtain ⟨c, hc, bc⟩ := set_tree_address_correct b tree
  refine ⟨a, b, c, ha, hb, hc, ?_⟩
  have : p.d ≤ 22 := by cases p <;> decide
  rw [bc, ByteArray.extract_append_eq_left (by simp), bb,
    ByteArray.extract_append_eq_left (by simp), UScalar.cast_val_eq,
    show UScalarTy.U32.numBits = 32 by rfl, Nat.mod_eq_of_lt (show layer.val < 2 ^ 32 by omega)]
  rfl

theorem parent_tree (tree : U64) :
    ∃ next : U64, (tree >>> (us p.h') : Result U64) = .ok next ∧ next.val = tree.val >>> p.h' := by
  refine ⟨⟨tree.bv.ushiftRight p.h'⟩, ?_, BitVec.toNat_ushiftRight _ _⟩
  cases p <;> rfl

def mask : U64 := ⟨BitVec.ofNat 64 (2 ^ p.h' - 1)⟩

def parentLeaf (tree : U64) : U32 := UScalar.cast .U32 (tree &&& mask p)

theorem parent_leaf (tree : U64) : (parentLeaf p tree).val = tree.val % (2 ^ p.h') := by
  have hm : (mask p).val = 2 ^ p.h' - 1 := by cases p <;> rfl
  have hmax : 2 ^ p.h' < 2 ^ 32 := by cases p <;> decide
  rw [parentLeaf, UScalar.cast_val_eq, UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by positivity)) hmax)

private def remainingSig (sig : Slice U8) (layer : Usize) : ByteArray :=
  (sliceBytes sig).extract (layer.val * p.xmssBytes) (htBytes p)

private theorem layer_bounds (sig : Slice U8) (hs : (sliceBytes sig).size = htBytes p)
    (j k : Usize) (hj : j.val < p.d) (hk : k.val = j.val + 1) :
    ∃ lo hi s,
      (j * (us p.xmssBytes)) = Result.ok lo ∧ (k * (us p.xmssBytes)) = Result.ok hi ∧
      core.slice.index.SliceIndexRangeUsizeSlice.index ⟨lo, hi⟩ sig = Result.ok s ∧
      (sliceBytes s).size = p.xmssBytes ∧ sliceBytes s = (remainingSig p sig j).extract 0 p.xmssBytes ∧
      (remainingSig p sig j).extract p.xmssBytes (remainingSig p sig j).size = remainingSig p sig k := by
  have lim : htBytes p ≤ Usize.max := by rw [← us_htBytes p]; scalar_tac
  have bound : k.val * p.xmssBytes ≤ htBytes p :=
    Nat.mul_le_mul_right _ (show k.val ≤ p.d by omega)
  have advance : k.val * p.xmssBytes = j.val * p.xmssBytes + p.xmssBytes := by
    rw [hk, Nat.add_mul, Nat.one_mul]
  obtain ⟨lo, hlo, blo⟩ := spec_ok_exists (Usize.mul_spec (x := j) (y := us p.xmssBytes)
    (by rw [us_xmssBytes]; omega))
  obtain ⟨hi, hhi, bhi⟩ := spec_ok_exists (Usize.mul_spec (x := k) (y := us p.xmssBytes)
    (by rw [us_xmssBytes]; omega))
  rw [us_xmssBytes] at blo bhi
  obtain ⟨s, h, b⟩ := index_range sig lo hi (by rw [UScalar.le_equiv]; omega)
    (by rw [← sliceBytes_size, hs]; omega)
  refine ⟨lo, hi, s, hlo, hhi, h, ?_, ?_, ?_⟩
  · rw [b, ByteArray.size_extract, hs]
    omega
  · rw [b, remainingSig, ByteArray.extract_extract, Nat.add_zero, blo, bhi, ← advance,
      min_eq_left bound]
  · unfold remainingSig
    rw [ByteArray.extract_extract, ByteArray.size_extract, hs]
    exact congrArg₂ (sliceBytes sig).extract (by omega) (by omega)

/-- One Rust iteration consumes one XMSS signature. The next
tree is the quotient by 2^h', and the new leaf is the remainder. -/
private theorem layer_step (suite : SLH.Suite) (hx : Hashes suite) (hw : WotsCorrect p suite)
    (sig : Slice U8) (hs : (sliceBytes sig).size = htBytes p) (seed : Node p)
    (layer : Usize) (hl : layer.val < p.d) (tree : U64) (leaf : U32) (node : Node p) :
    ∃ (k : Usize) (t : U64) (out : Node p),
      ht_verify_loop.body (sha2 suite) (us p.h') (us p.len) sig seed (us p.xmssBytes) (mask p)
        ⟨layer, (us p.d)⟩ tree leaf node = Result.ok (.cont (⟨k, (us p.d)⟩, t, parentLeaf p tree, out)) ∧
      k.val = layer.val + 1 ∧ t.val = tree.val >>> p.h' ∧
      arrayBytes out = SLH.xmssPkFromSig p suite leaf.val
        ((remainingSig p sig layer).extract 0 p.xmssBytes) (arrayBytes node) (arrayBytes seed)
        ⟨layer.val, tree.val⟩ ∧
      (remainingSig p sig layer).extract p.xmssBytes (remainingSig p sig layer).size = remainingSig p sig k := by
  obtain ⟨k, hnext, hk⟩ := next_step layer (us p.d) (by rwa [us_d])
  obtain ⟨a, b, c, ha, hb, hc, bc⟩ := layer_address p layer tree hl
  obtain ⟨lo, hi, s, hlo, hhi, h, hlen, bs, tail⟩ := layer_bounds p sig hs layer k hl hk
  obtain ⟨out, ho, bo⟩ := xmss_correct p suite hx hw leaf s node seed c _ hlen bc
  obtain ⟨t, ht, bt⟩ := parent_tree p tree
  refine ⟨k, t, out, ?_, hk, bt, by rw [bo, bs], tail⟩
  simp only [ht_verify_loop.body, lift, hnext, Aeneas.Std.uncurry, bind_ok, ha, hb, hc, hlo,
    add_eq layer 1#usize k hk.symm, hhi, Slice.index_SliceIndexRangeUsizeSliceInst,
    h, ho, ht, parentLeaf]

private theorem layer_loop (suite : SLH.Suite) (hx : Hashes suite) (hw : WotsCorrect p suite)
    (sig : Slice U8) (hs : (sliceBytes sig).size = htBytes p) (seed : Node p)
    (above : Nat) (layer : Usize) (hl : layer.val + above + 1 = p.d)
    (tree : U64) (leaf : U32) (node : Node p) :
    ∃ out, ht_verify_loop (sha2 suite) (us p.h') (us p.len) ⟨layer, (us p.d)⟩ sig seed tree leaf (us p.xmssBytes)
        (mask p) node = Result.ok out ∧
      arrayBytes out = SLH.htRoot p suite (arrayBytes node)
        (remainingSig p sig layer) (arrayBytes seed) ⟨layer.val, tree.val⟩ leaf.val above := by
  induction above generalizing layer tree leaf node with
  | zero =>
    obtain ⟨k, t, out, h, hk, _, bo, _⟩ := layer_step p suite hx hw sig hs seed layer (by omega)
      tree leaf node
    have done : k = (us p.d) := by rw [UScalar.eq_equiv, us_d]; omega
    subst k
    refine ⟨out, ?_, by rw [SLH.htRoot.eq_1]; exact bo⟩
    rw [ht_verify_loop, loop]
    simp only [h, bind_ok]
    rw [loop]
    simp only [ht_verify_loop.body, next_done, bind_ok, Aeneas.Std.uncurry]
  | succ j ih =>
    obtain ⟨k, t, out, h, hk, bt, bo, tail⟩ := layer_step p suite hx hw sig hs seed layer (by omega)
      tree leaf node
    obtain ⟨root, hr, br⟩ := ih k (by omega) t (parentLeaf p tree) out
    refine ⟨root, ?_, ?_⟩
    · rw [ht_verify_loop, loop]
      simp only [h, bind_ok]
      exact hr
    · rw [br, parent_leaf, bo, hk, bt, ← tail, SLH.htRoot.eq_2]

theorem ht_correct (suite : SLH.Suite) (hx : Hashes suite) (hw : WotsCorrect p suite)
    (msg : Node p) (sig : Slice U8) (seed : Node p) (tree : U64) (leaf : U32)
    (hs : (sliceBytes sig).size = htBytes p) :
    ∃ out, ht_verify (sha2 suite) (us p.d) (us p.h') (us p.len) msg sig seed tree leaf = Result.ok out ∧
      arrayBytes out = SLH.htRoot p suite
        (arrayBytes msg) (sliceBytes sig) (arrayBytes seed) ⟨0, tree.val⟩ leaf.val (p.d - 1) := by
  have hlen : sig.len = us (htBytes p) := by rw [UScalar.eq_equiv]; simpa using hs
  obtain ⟨root, hr, br⟩ := layer_loop p suite hx hw sig hs seed (p.d - 1) 0#usize
    (by cases p <;> rfl) tree leaf msg
  refine ⟨root, ?_, ?_⟩
  · let power : U64 := ⟨BitVec.ofNat 64 (2 ^ p.h')⟩
    have sh : (1#u64 <<< us p.h' : Result U64) = .ok power := by cases p <;> rfl
    have sub : (power - 1#u64 : Result U64) = .ok (mask p) := by cases p <;> rfl
    simp only [ht_verify, add_eq (us p.len) (us p.h') (us (p.len + p.h')) (by cases p <;> rfl),
      mul_eq (us (p.len + p.h')) (us p.n) (us p.xmssBytes) (by cases p <;> rfl),
      mul_eq (us p.d) (us p.xmssBytes) (us (htBytes p)) (by rw [us_d, us_xmssBytes, us_htBytes]; rfl),
      hlen, massert, ↓reduceIte, sh, sub, bind_ok, hr]
  · have init : remainingSig p sig 0#usize = sliceBytes sig := by
      unfold remainingSig
      rw [show (0#usize).val = 0 by rfl, Nat.zero_mul, ← hs, ByteArray.extract_zero_size]
    rw [br, init]
    rfl

end Fast
