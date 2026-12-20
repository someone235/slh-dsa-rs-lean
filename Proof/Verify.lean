import Hypertree
import Streaming
import Digest
import Equality
import Wots
import Fors

open Aeneas Aeneas.Std fast_slh

namespace Fast

variable (p : SLH.Params)

abbrev PK := Buffer (us (2 * p.n))
abbrev Sig := Buffer (us p.sigBytes)

private theorem pk_size : (us (2 * p.n)).val = 2 * p.n := by cases p <;> rfl
private theorem ht_start : (us (p.n + p.forsBytes)).val = p.n + p.forsBytes := by cases p <;> rfl

private theorem compare_result (black : ∀ x : U8, core.intrinsics.black_box x = Result.ok x)
    (a b : Node p) :
    Agrees (do
      let c ← quantaegis_core.ct.ct_eq_slice a.to_slice b.to_slice
      let z ← quantaegis_core.ct.Choice.into_bool c
      if z then Result.ok (.Ok ()) else Result.ok (.Err .InvalidSignature))
      (arrayBytes a == arrayBytes b) := by
  rw [← Aeneas.Std.bind_assoc (quantaegis_core.ct.ct_eq_slice a.to_slice b.to_slice)
    quantaegis_core.ct.Choice.into_bool (fun z => if z then Result.ok (.Ok () : Reply) else
      Result.ok (.Err .InvalidSignature)), ct_eq_slice_correct black a b, bind_ok]
  cases (arrayBytes a == arrayBytes b) <;> exact ⟨_, rfl, rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem verify_raw_correct (suite : SLH.Suite) (hx : Hashes suite) (st : Stream suite)
    (black : ∀ x : U8, core.intrinsics.black_box x = Result.ok x)
    (pk : PK p) (ctx : Option (Slice U8)) (msg : Slice U8) (sig : Sig p) :
    Agrees (slhdsa.verify_raw (sha2 suite) (us p.n) (us p.h) (us p.d) (us p.h') (us p.a) (us p.k)
      (us p.m) (us p.len) pk ctx msg sig)
      (SLH.slhVerifyInternal p suite (rawMessage ctx msg) (arrayBytes sig) (arrayBytes pk)) := by
  have layout : p.n + p.forsBytes + htBytes p = p.sigBytes := p.sig_layout
  have offset := ht_start p
  have pkLen := pk_size p
  have plen : pk.to_slice.length = 2 * p.n := by simp [pkLen]
  have slen : sig.to_slice.length = p.sigBytes := by simp
  obtain ⟨seed, hseed, bseed⟩ := index_to pk.to_slice (us p.n) (by rw [plen, us_n]; omega)
  obtain ⟨root, hroot, broot⟩ := index_range pk.to_slice (us p.n) (us (2 * p.n))
    (by rw [UScalar.le_equiv, us_n, pkLen]; omega) (by rw [pkLen, plen])
  obtain ⟨r, hr, br⟩ := index_to sig.to_slice (us p.n) (by rw [slen, us_n]; omega)
  obtain ⟨fs, hfs, bfs⟩ := index_range sig.to_slice (us p.n) (us (p.n + p.forsBytes))
    (by rw [UScalar.le_equiv, us_n, offset]; omega) (by rw [slen, offset]; omega)
  obtain ⟨ht, hht, bht⟩ := index_from sig.to_slice (us (p.n + p.forsBytes))
    (by rw [slen, offset]; omega)
  simp only [sliceBytes_to_slice, us_n, pkLen, slen, offset] at bseed broot br bfs bht
  have hp : (arrayBytes pk).size = 2 * p.n := by rw [arrayBytes_size, pkLen]
  have hs : (arrayBytes sig).size = p.sigBytes := by rw [arrayBytes_size, us_sigBytes]
  let buf := Array.repeat (us p.n) 0#u8
  obtain ⟨cseed, vseed⟩ := copy_into buf seed (by rw [bseed, ByteArray.size_extract, hp, us_n]; omega)
  obtain ⟨croot, vroot⟩ := copy_into buf root (by rw [broot, ByteArray.size_extract, hp, us_n]; omega)
  obtain ⟨cr, vr⟩ := copy_into buf r (by rw [br, ByteArray.size_extract, hs, us_n]; omega)
  obtain ⟨digest, hdigest, bdigest⟩ := h_msg_raw_correct p suite hx.messages (buf.from_slice r)
    (buf.from_slice seed) (buf.from_slice root) ctx msg
  obtain ⟨md, tree, leaf, hsplit, bmd, btree, bleaf⟩ := split_digest_correct p digest
  obtain ⟨addr, haddr, baddr⟩ := fors_address_correct tree leaf
  have hmd : (sliceBytes md).size = p.mdBytes := by
    rw [bmd, SLH.splitDigest]
    simp only [ByteArray.size_extract, arrayBytes_size, us_m]
    cases p <;> rfl
  obtain ⟨fpk, hfors, bf⟩ := fors_pk_from_sig_correct p suite hx st fs md (buf.from_slice seed) addr tree leaf
    (by rw [bfs, ByteArray.size_extract, hs]; omega) hmd baddr
  obtain ⟨res, hres, bres⟩ := ht_correct p suite hx (wots_pk_from_sig_correct p suite hx st)
    fpk ht (buf.from_slice seed) tree leaf (by rw [bht, ByteArray.size_extract, hs]; omega)
  rw [SLH.slhVerifyInternal, ite_eq_left ⟨hs, hp⟩]
  have verdict := compare_result p black res (buf.from_slice root)
  rw [bres, bf, bht, bfs, bmd, btree, bleaf, bdigest, vr, vseed, vroot, br, bseed, broot] at verdict
  obtain ⟨a0, ha0, _⟩ := zero_address_correct
  obtain ⟨a1, ha1, _⟩ := set_tree_address_correct a0 tree
  obtain ⟨a2, ha2, _⟩ := set_type_and_clear_correct a1 address.FORS_TREE
  obtain ⟨a3, ha3, _⟩ := set_key_pair_address_correct a2 leaf
  simp only [forsAddress, ha0, ha1, ha2, ha3, bind_ok, Result.ok.injEq] at haddr
  subst a3
  dsimp only [buf] at cseed croot cr hdigest hfors hres
  simp only [slhdsa.verify_raw, lift, bind_ok, Array.to_slice_mut, Aeneas.Std.uncurry,
    mul_eq 2#usize (us p.n) (us (2 * p.n)) (by simp [pkLen]),
    wrap_mul_eq 2#usize (us p.n) (us (2 * p.n)) (by simp [pkLen]),
    massert, ↓reduceIte, add_eq 1#usize (us p.a) (us (1 + p.a)) (by cases p <;> rfl),
    mul_eq (us p.k) (us (1 + p.a)) (us (p.k * (1 + p.a))) (by cases p <;> rfl),
    mul_eq (us (p.k * (1 + p.a))) (us p.n) (us p.forsBytes) (by cases p <;> rfl),
    add_eq (us p.len) (us p.h') (us (p.len + p.h')) (by cases p <;> rfl),
    mul_eq (us p.d) (us (p.len + p.h')) (us (p.d * (p.len + p.h'))) (by cases p <;> rfl),
    mul_eq (us (p.d * (p.len + p.h'))) (us p.n) (us (htBytes p)) (by cases p <;> rfl),
    add_eq (us p.n) (us p.forsBytes) (us (p.n + p.forsBytes)) (by simp [offset]),
    add_eq (us (p.n + p.forsBytes)) (us (htBytes p)) (us p.sigBytes) (by simp [offset, layout]),
    Array.index_SliceIndexRangeToUsizeSlice, Array.index_SliceIndexRangeUsizeSlice,
    Array.index_SliceIndexRangeFromUsizeSlice, hseed, hroot, hr, hfs, hht,
    cseed, croot, cr, hdigest, hsplit, ha0, ha1, ha2, ha3, hfors, hres]
  simp only [SLH.blockAt, Nat.zero_mul, Nat.one_mul, Nat.zero_add]
  exact verdict

end Fast
