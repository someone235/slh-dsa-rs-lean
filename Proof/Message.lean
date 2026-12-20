import Sizes
import Slices
import Address

/-! FIPS 205 §11. Check the suite selection, optional pure prefix and chunk
order of the extracted PRF_msg and H_msg calls. The contracts describe only
the byte-oriented backend operations, independently of message framing. -/

open Aeneas Aeneas.Std fast_slh

namespace Fast

private abbrev MsgNode (p : SLH.Params) := Aeneas.Std.Array U8 (us p.n)

private def chunksBytes (chunks : Slice (Slice U8)) : ByteArray :=
  chunks.val.foldr (fun s rest => sliceBytes s ++ rest) .empty

/-- HMAC on a key shorter than one block. -/
private def macBytes {n : Nat} (h : SLH.Hash n) (block : Nat) (key input : ByteArray) :
    ByteArray :=
  let padded := key ++ ByteArray.mk (_root_.Array.replicate (block - key.size) 0)
  let pad (value : UInt8) := ByteArray.mk (padded.data.map (· ^^^ value))
  SLH.bytes (h (pad 0x5c ++ SLH.bytes (h (pad 0x36 ++ input))))

/-- MGF1 on the two supplied byte strings followed by the hash of all chunks. -/
private def maskBytes {n : Nat} (h : SLH.Hash n) (m : Nat) (r seed input : ByteArray) :
    ByteArray :=
  let mgfSeed := r ++ seed ++ SLH.bytes (h input)
  let mask := SLH.concatBlocks ((m + n - 1) / n) fun i =>
    SLH.bytes (h (mgfSeed ++ SLH.toByte i.val 4))
  mask.extract 0 m

private def DigestChunks {k : Nat} {n : Usize} (h : SLH.Hash k)
    (f : Slice (Slice U8) → Result (Aeneas.Std.Array U8 n)) : Prop :=
  ∀ parts, ∃ out, f parts = .ok out ∧ arrayBytes out = SLH.bytes (h (chunksBytes parts))

/-- Only the primitives actually used by the selected suite are assumed.
In the SHA2 case the HMAC and digest contracts use the same hash functions. -/
def MessageHashes : SLH.Suite → Prop
  | .shake h =>
    ∀ (m : Usize) (_ : m.val ≤ 64) (parts : Slice (Slice U8)), ∃ out,
      backend.xof m parts = .ok out ∧
      arrayBytes out = SLH.bytes (h m.val (chunksBytes parts))
  | .sha2 h256 h512 =>
    (∀ (p : SLH.Params) (key : MsgNode p) (parts : Slice (Slice U8)), ∃ out,
      backend.mac key parts = .ok out ∧ arrayBytes out =
        (if p.n = 16 then macBytes h256 64 (arrayBytes key) (chunksBytes parts)
         else macBytes h512 128 (arrayBytes key) (chunksBytes parts)).extract 0 p.n) ∧
    DigestChunks h256 backend.sha256 ∧ DigestChunks h512 backend.sha512

def rawMessage (ctx : Option (Slice U8)) (msg : Slice U8) : ByteArray :=
  match ctx with
  | none => sliceBytes msg
  | some c => SLH.toByte 0 1 ++ SLH.toByte (sliceBytes c).size 1 ++ sliceBytes c ++ sliceBytes msg

private theorem pure_prefix (ctx : Slice U8) :
    arrayBytes (Array.make 2#usize [0#u8, UScalar.cast .U8 ctx.len]) =
      SLH.toByte 0 1 ++ SLH.toByte (sliceBytes ctx).size 1 := by
  have hlen : UInt8.ofBitVec (UScalar.cast .U8 ctx.len).bv =
      UInt8.ofNat (sliceBytes ctx).size := by
    apply UInt8.toNat_inj.mp
    change (UScalar.cast .U8 ctx.len).val = _
    rw [UScalar.cast_val_eq, UInt8.toNat_ofNat', Slice.len_val, sliceBytes_size]
    rfl
  simp only [arrayBytes, Array.make_val, List.map_cons, List.map_nil, hlen, SLH.toByte]
  rfl

private theorem chunks_correct {n : Usize}
    {f : Slice (Slice U8) → Result (Aeneas.Std.Array U8 n)} {digest : Slice (Slice U8) → ByteArray}
    (hf : ∀ parts, ∃ out, f parts = .ok out ∧ arrayBytes out = digest parts)
    (parts : Slice (Slice U8)) (expected : ByteArray) (he : digest parts = expected) :
    ∃ out, f parts = .ok out ∧ arrayBytes out = expected := by
  rw [← he]
  exact hf parts

private theorem prefix_correct {n : Usize} (m : Usize) (mask : Aeneas.Std.Array U8 n)
    (fit : m.val ≤ n.val) :
    ∃ out, hash.prefix m mask.to_slice = .ok out ∧
      arrayBytes out = (arrayBytes mask).extract 0 m.val := by
  obtain ⟨part, hp, bp⟩ := index_to mask.to_slice m (by simpa using fit)
  rw [sliceBytes_to_slice] at bp
  obtain ⟨hc, bc⟩ := copy_into (Array.repeat m 0#u8) part
    (by rw [bp, ByteArray.size_extract, arrayBytes_size, Nat.min_eq_left fit, Nat.sub_zero])
  refine ⟨_, ?_, bc.trans bp⟩
  simp only [hash.prefix, Array.to_slice_mut, lift, bind_ok, uncurry_apply_pair,
    Slice.index_SliceIndexRangeToUsizeSliceInst, hp, hc]

private theorem join_correct (first second : Aeneas.Std.Array U8 32#usize) :
    ∃ mask, hash.join_blocks first second = .ok mask ∧
      arrayBytes mask = arrayBytes first ++ arrayBytes second := by
  suffices WP.spec (hash.join_blocks first second)
      (fun b => arrayBytes b = arrayBytes first ++ arrayBytes second) by
    cases h : hash.join_blocks first second <;> simp_all
  simp only [hash.join_blocks, lift, bind_ok]
  step*
  apply ByteArray.ext
  apply _root_.Array.toList_inj.mp
  simp [arrayBytes, s3_post2, s_post2, s2_post, s5_post,
    List.setSlice!, Array.to_slice]
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]

private theorem block_correct {k : Nat} {n w : Usize} (h : SLH.Hash k)
    {f : Slice (Slice U8) → Result (Aeneas.Std.Array U8 n)} (hf : DigestChunks h f)
    (r seed : Aeneas.Std.Array U8 w) (digest : Aeneas.Std.Array U8 n) (i : U32) :
    ∃ out, f (Array.make 4#usize [r.to_slice, seed.to_slice, digest.to_slice,
      (core.num.U32.to_be_bytes i).to_slice]).to_slice = .ok out ∧
      arrayBytes out = SLH.bytes (h (arrayBytes r ++ arrayBytes seed ++ arrayBytes digest ++
        SLH.toByte i.val 4)) := by
  apply chunks_correct hf
  simp [chunksBytes, be32, ByteArray.append_assoc]

private theorem mask_one {k : Nat} (h : SLH.Hash k) (m : Nat) (r seed input : ByteArray)
    (len : (m + k - 1) / k = 1) :
    maskBytes h m r seed input =
      (SLH.bytes (h (r ++ seed ++ SLH.bytes (h input) ++ SLH.toByte 0 4))).extract 0 m := by
  simp only [maskBytes]
  rw [len, SLH.concatBlocks_succ (n := 0)]
  simp [SLH.concatBlocks]

private theorem mask_two {k : Nat} (h : SLH.Hash k) (m : Nat) (r seed input : ByteArray)
    (len : (m + k - 1) / k = 2) :
    maskBytes h m r seed input =
      (SLH.bytes (h (r ++ seed ++ SLH.bytes (h input) ++ SLH.toByte 0 4)) ++
       SLH.bytes (h (r ++ seed ++ SLH.bytes (h input) ++ SLH.toByte 1 4))).extract 0 m := by
  simp only [maskBytes]
  rw [len, SLH.concatBlocks_succ (n := 1), SLH.concatBlocks_succ (n := 0)]
  simp [SLH.concatBlocks]

/-- SHA2-128f takes all 32 bytes of counter 0 and the first two bytes of
counter 1. Every other row takes a prefix of the first block. -/
private theorem sha_msg_correct (h256 : SLH.Hash 32) (h512 : SLH.Hash 64)
    (hf : DigestChunks h256 backend.sha256) (hg : DigestChunks h512 backend.sha512)
    (p : SLH.Params) (r seed : MsgNode p) (parts : Slice (Slice U8)) :
    ∃ out, hash.sha_msg (us p.m) r seed parts = .ok out ∧ arrayBytes out =
      (if p.n = 16 then maskBytes h256 p.m (arrayBytes r) (arrayBytes seed) (chunksBytes parts)
       else maskBytes h512 p.m (arrayBytes r) (arrayBytes seed) (chunksBytes parts)) := by
  have small : us p.n = 16#usize ↔ p.n = 16 := by rw [UScalar.eq_equiv, us_n]; rfl
  have short : us p.m ≤ 32#usize ↔ p.m ≤ 32 := by rw [UScalar.le_equiv, us_m]; rfl
  have fit : (us p.m).val ≤ (64#usize).val := by cases p <;> decide
  have pos : 0 < p.m := by cases p <;> decide
  simp only [hash.sha_msg, small, short, lift, bind_ok]
  by_cases hn : p.n = 16
  · obtain ⟨digest, ed, bd⟩ := hf parts
    obtain ⟨first, ef, bf⟩ := block_correct h256 hf r seed digest 0#u32
    rw [ite_eq_left hn, ite_eq_left hn, ed, bind_ok, ef, bind_ok]
    by_cases hm : p.m ≤ 32
    · obtain ⟨out, he, bv⟩ := prefix_correct (us p.m) first (by rw [us_m]; exact hm)
      refine ⟨out, by rw [ite_eq_left hm]; exact he, ?_⟩
      rw [mask_one _ _ _ _ _ (by omega), bv, bf, bd, us_m]
      rfl
    · obtain ⟨second, es, bs⟩ := block_correct h256 hf r seed digest 1#u32
      obtain ⟨mask, em, bm⟩ := join_correct first second
      obtain ⟨out, he, bv⟩ := prefix_correct (us p.m) mask fit
      refine ⟨out, ?_, ?_⟩
      · rw [ite_eq_right hm, es, bind_ok, em, bind_ok, he]
      · rw [us_m, show (64#usize).val = 64 by rfl] at fit
        rw [mask_two _ _ _ _ _ (by omega), bv, bm, bf, bs, bd, us_m]
        rfl
  · obtain ⟨digest, ed, bd⟩ := hg parts
    obtain ⟨first, ef, bf⟩ := block_correct h512 hg r seed digest 0#u32
    obtain ⟨out, he, bv⟩ := prefix_correct (us p.m) first fit
    refine ⟨out, ?_, ?_⟩
    · rw [ite_eq_right hn, ed, bind_ok, ef, bind_ok, he]
    · rw [us_m, show (64#usize).val = 64 by rfl] at fit
      rw [ite_eq_right hn, mask_one _ _ _ _ _ (by omega), bv, bf, bd, us_m]
      rfl

theorem prf_msg_correct (p : SLH.Params) (xof : SLH.Suite) (hx : MessageHashes xof)
    (prf rand : MsgNode p) (ctx : Option (Slice U8)) (msg : Slice U8) :
    ∃ out, hash.prf_msg (sha2 xof) prf rand ctx msg = .ok out ∧
      arrayBytes out = xof.prfMsg p (arrayBytes prf) (arrayBytes rand)
        (rawMessage ctx msg) := by
  cases xof with
  | shake h =>
    specialize hx (us p.n) (by cases p <;> decide)
    cases ctx <;> simp only [hash.prf_msg, sha2, Bool.false_eq_true, ↓reduceIte, lift, bind_ok,
      SLH.Suite.prfMsg]
    all_goals
      apply chunks_correct hx
      rw [us_n]
      simp [chunksBytes, rawMessage, pure_prefix, ByteArray.append_assoc]
  | sha2 h256 h512 =>
    have mac := hx.1 p prf
    cases ctx <;> simp only [hash.prf_msg, sha2, ↓reduceIte, lift, bind_ok, SLH.Suite.prfMsg]
    all_goals
      apply chunks_correct mac
      simp [chunksBytes, rawMessage, pure_prefix, ← ByteArray.append_assoc]
      rfl

theorem h_msg_raw_correct (p : SLH.Params) (xof : SLH.Suite) (hx : MessageHashes xof)
    (r seed root : MsgNode p) (ctx : Option (Slice U8)) (msg : Slice U8) :
    ∃ out, hash.h_msg (sha2 xof) (us p.m) r seed root ctx msg = .ok out ∧
      arrayBytes out = xof.hMsg p (arrayBytes r) (arrayBytes seed)
        (arrayBytes root) (rawMessage ctx msg) := by
  cases xof with
  | shake h =>
    specialize hx (us p.m) (by cases p <;> decide)
    cases ctx <;> simp only [hash.h_msg, sha2, Bool.false_eq_true, ↓reduceIte, lift, bind_ok,
      SLH.Suite.hMsg]
    all_goals
      apply chunks_correct hx
      rw [us_m]
      simp [chunksBytes, rawMessage, pure_prefix, ByteArray.append_assoc]
  | sha2 h256 h512 =>
    have mask := sha_msg_correct h256 h512 hx.2.1 hx.2.2 p r seed
    cases ctx <;> simp only [hash.h_msg, sha2, ↓reduceIte, lift, bind_ok, SLH.Suite.hMsg]
    all_goals
      apply chunks_correct mask
      simp [chunksBytes, rawMessage, pure_prefix, ← ByteArray.append_assoc]
      rfl

end Fast
