import Arithmetic

/-! Prehashed SLH-DSA. Verify the context check, the DER object identifiers,
the choice of hash, and construction of the complete framed message M′. -/

open Aeneas Aeneas.Std fast_slh

namespace Fast

private theorem extend (v : alloc.vec.Vec U8) (s : Slice U8)
    (fit : v.length + s.length ≤ 332) :
    ∃ w, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = .ok w ∧
      w.length = v.length + s.length ∧
      sliceBytes w.slice = sliceBytes v.slice ++ sliceBytes s := by
  have h : v.length + s.length ≤ Usize.max := fit.trans (by scalar_tac)
  obtain ⟨bytes, eb, hb, _⟩ := spec_ok_exists
    (List.clone_spec (clone := core.clone.CloneU8.clone) (l := s.val) (by intros; rfl))
  rw [alloc.vec.Vec.extend_from_slice, dite_eq_left h, eb, bind_tc_ok]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [hb]
  · apply ByteArray.ext
    apply _root_.Array.toList_inj.mp
    simp only [ByteArray.toList_data_append, sliceBytes, List.toList_toArray,
      alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val, List.map_append, hb]

private def oid (id : U8) : ByteArray :=
  ⟨#[6, 9, 96, 134, 72, 1, 101, 3, 4, 2, UInt8.ofBitVec id.bv]⟩

private theorem pack_correct (ctx : Slice U8) (id : U8) (digest : Slice U8)
    (hctx : ctx.length ≤ 255) (hd : digest.length ≤ 64) :
    ∃ w, frame.pack ctx id digest = .ok w ∧
      sliceBytes w.slice = SLH.toByte 1 1 ++ (SLH.toByte ctx.length 1 ++ sliceBytes ctx) ++
        (oid id ++ sliceBytes digest) := by
  let start := alloc.vec.Vec.with_capacity U8 332#usize
  let tag := Array.make 2#usize [1#u8, UScalar.cast .U8 ctx.len]
  let der := Array.make 11#usize
    [6#u8, 9#u8, 96#u8, 134#u8, 72#u8, 1#u8, 101#u8, 3#u8, 4#u8, 2#u8, id]
  have empty : start.length = 0 := rfl
  have short : tag.to_slice.length = 2 := by simp
  have long : der.to_slice.length = 11 := by simp
  obtain ⟨v1, e1, l1, b1⟩ := extend start tag.to_slice (by omega)
  obtain ⟨v2, e2, l2, b2⟩ := extend v1 ctx (by omega)
  obtain ⟨v3, e3, l3, b3⟩ := extend v2 der.to_slice (by omega)
  obtain ⟨v4, e4, _, b4⟩ := extend v3 digest (by omega)
  refine ⟨v4, ?_, ?_⟩
  · dsimp only [start, tag, der] at e1 e3
    simp only [frame.pack, add_eq 2#usize 255#usize 257#usize rfl,
      add_eq 257#usize 11#usize 268#usize rfl, add_eq 268#usize 64#usize 332#usize rfl,
      lift, bind_ok, e1, e2, e3, e4]
  · have hlen : UInt8.ofBitVec (UScalar.cast .U8 ctx.len).bv = UInt8.ofNat ctx.length := by
      apply UInt8.toNat_inj.mp
      change (UScalar.cast .U8 ctx.len).val = _
      rw [UScalar.cast_val_eq, UInt8.toNat_ofNat', Slice.len_val]
      rfl
    have ht : sliceBytes tag.to_slice = SLH.toByte 1 1 ++ SLH.toByte ctx.length 1 := by
      simp only [tag, sliceBytes_to_slice, arrayBytes, Array.make_val, List.map_cons, List.map_nil,
        hlen, SLH.toByte]
      rfl
    have ho : sliceBytes der.to_slice = oid id := by rfl
    rw [b4, b3, b2, b1, ht, ho, show sliceBytes start.slice = ByteArray.empty by rfl,
      ByteArray.empty_append]
    simp only [ByteArray.append_assoc]

private theorem packed_message (ctx digest : Slice U8) (id : U8)
    (hctx : ctx.length ≤ 255) (hd : digest.length ≤ 64) :
    ∃ v, (do
        let w ← frame.pack ctx id digest
        Result.ok (some w)) = Result.ok v ∧
      v.map (fun w => sliceBytes w.slice) = some
        (SLH.toByte 1 1 ++ (SLH.toByte ctx.length 1 ++ sliceBytes ctx) ++
          (oid id ++ sliceBytes digest)) := by
  obtain ⟨w, ew, bw⟩ := pack_correct ctx id digest hctx hd
  exact ⟨some w, by rw [ew, bind_ok], congrArg some bw⟩

/-- The Rust tag corresponding to each spec prehash. -/
def prehashChoice : SLH.Prehash → frame.Prehash
  | .sha224 _ => .Sha224
  | .sha256 _ => .Sha256
  | .sha384 _ => .Sha384
  | .sha512 _ => .Sha512
  | .sha512_224 _ => .Sha512_224
  | .sha512_256 _ => .Sha512_256
  | .sha3_224 _ => .Sha3_224
  | .sha3_256 _ => .Sha3_256
  | .sha3_384 _ => .Sha3_384
  | .sha3_512 _ => .Sha3_512
  | .shake128 _ => .Shake128
  | .shake256 _ => .Shake256

private def digestMatches {n : Usize}
    (implementation : Slice U8 → Result (Aeneas.Std.Array U8 n)) (h : SLH.Hash n.val) : Prop :=
  ∀ msg, ∃ out, implementation msg = .ok out ∧ arrayBytes out = SLH.bytes (h (sliceBytes msg))

/-- Only the selected primitive digest is assumed to return the specified bytes. -/
def PrehashPrimitive : SLH.Prehash → Prop
  | .sha224 h => digestMatches frame.digest.sha224 h
  | .sha256 h => digestMatches frame.digest.sha256 h
  | .sha384 h => digestMatches frame.digest.sha384 h
  | .sha512 h => digestMatches frame.digest.sha512 h
  | .sha512_224 h => digestMatches frame.digest.sha512_224 h
  | .sha512_256 h => digestMatches frame.digest.sha512_256 h
  | .sha3_224 h => digestMatches frame.digest.sha3_224 h
  | .sha3_256 h => digestMatches frame.digest.sha3_256 h
  | .sha3_384 h => digestMatches frame.digest.sha3_384 h
  | .sha3_512 h => digestMatches frame.digest.sha3_512 h
  | .shake128 h => digestMatches frame.digest.shake128 (h 32)
  | .shake256 h => digestMatches frame.digest.shake256 (h 64)

/-- Algorithms 23 and 25 agree with the spec's prehash framing on every
message and context, including rejection of oversized contexts. -/
theorem prehash_correct (p : SLH.Params) (ph : SLH.Prehash) (hp : PrehashPrimitive ph)
    (ctx msg : Slice U8) :
    ∃ v, frame.prehash ctx (prehashChoice ph) msg = .ok v ∧
      v.map (fun w => sliceBytes w.slice) =
        SLH.frame p (sliceBytes msg) (sliceBytes ctx) (some ph) := by
  have check : ctx.len > 255#usize ↔ ctx.length > 255 := by
    change 255#usize < ctx.len ↔ _
    rw [UScalar.lt_equiv, Slice.len_val]
    rfl
  simp only [frame.prehash, check, SLH.frame, sliceBytes_size]
  by_cases h : ctx.length > 255
  · rw [ite_eq_left h, ite_eq_left h]
    exact ⟨none, rfl, rfl⟩
  simp only [ite_eq_right h]
  cases ph <;> simp only [PrehashPrimitive, prehashChoice, SLH.Prehash.encode] at hp ⊢
  all_goals
    obtain ⟨digest, ed, bd⟩ := hp msg
    simp only [ed, bind_ok, lift]
    rw [← bd, ← sliceBytes_to_slice]
    apply packed_message
    · omega
    · simp

end Fast
