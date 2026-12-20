import Keygen
import SignHt
import SignFors
import Verify

open Aeneas Aeneas.Std fast_slh

namespace Fast

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
/-- Algorithm 19 on a framed message, or the signing core of Algorithm 22
with a pure context. An omitted optional draw selects deterministic signing. -/
theorem sign_into_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (st : Stream suite) (wipe : WipeReturns) (sk : SK p)
    (ctx : Option (Slice U8)) (msg : Slice U8) (rnd : Option (Node p)) (dst : Sig p) :
    ∃ out, slhdsa.sign_into (sha2 suite) (us p.h) (us p.d) (us p.h') (us p.a) (us p.k) (us p.m) (us p.len)
        sk ctx msg rnd dst = .ok out ∧
      SLH.slhSignInternal p suite (rawMessage ctx msg) (arrayBytes sk)
        (rnd.map arrayBytes) = some (arrayBytes out) := by
  let n2 := us (2 * p.n)
  let n3 := us (3 * p.n)
  let n4 := us (4 * p.n)
  have hn2 : n2.val = 2 * p.n := by cases p <;> rfl
  have hn3 : n3.val = 3 * p.n := by cases p <;> rfl
  have hn4 : n4.val = 4 * p.n := by cases p <;> rfl
  have slen : sk.to_slice.length = 4 * p.n := by simpa using hn4
  have skBytes : (arrayBytes sk).size = 4 * p.n := arrayBytes_size sk |>.trans hn4
  have layout : p.n + p.forsBytes + htBytes p = p.sigBytes := p.sig_layout
  let off := us (p.n + p.forsBytes)
  have hOff : off.val = p.n + p.forsBytes := by cases p <;> rfl
  have hnSig : (us p.sigBytes).val = p.sigBytes := us_sigBytes p
  obtain ⟨ss, hss, bss⟩ := index_to sk.to_slice (us p.n) (by rw [slen, us_n]; omega)
  obtain ⟨sp, hsp, bsp⟩ := index_range sk.to_slice (us p.n) n2
    (by rw [UScalar.le_equiv, us_n, hn2]; omega) (by rw [slen, hn2]; omega)
  obtain ⟨ps, hps, bps⟩ := index_range sk.to_slice n2 n3
    (by rw [UScalar.le_equiv, hn2, hn3]; omega) (by rw [slen, hn3]; omega)
  obtain ⟨pr, hpr, bpr⟩ := index_range sk.to_slice n3 n4
    (by rw [UScalar.le_equiv, hn3, hn4]; omega) (by rw [slen, hn4])
  simp only [sliceBytes_to_slice, us_n] at bss bsp
  simp only [hn2] at bsp
  simp only [sliceBytes_to_slice, hn2, hn3] at bps
  simp only [sliceBytes_to_slice, hn3, hn4] at bpr
  let buf := Array.repeat (us p.n) 0#u8
  obtain ⟨css, vss⟩ := copy_into buf ss (by rw [bss, ByteArray.size_extract, skBytes, us_n]; omega)
  obtain ⟨csp, vsp⟩ := copy_into buf sp (by rw [bsp, ByteArray.size_extract, skBytes, us_n]; omega)
  obtain ⟨cps, vps⟩ := copy_into buf ps (by rw [bps, ByteArray.size_extract, skBytes, us_n]; omega)
  obtain ⟨cpr, vpr⟩ := copy_into buf pr (by rw [bpr, ByteArray.size_extract, skBytes, us_n]; omega)
  let random := core.option.Option.unwrap_or rnd (buf.from_slice ps)
  obtain ⟨r, hr, br⟩ := prf_msg_correct p suite hx.messages (buf.from_slice sp) random ctx msg
  obtain ⟨rPart, putR, hmR, hlenR, hbR⟩ := array_mut_to dst (us p.n) (by rw [us_n, hnSig]; omega)
  have rLen : r.to_slice.length = rPart.length := by rw [hlenR]; simp
  have writeR := copy_bytes rPart r.to_slice rLen.symm
  let dstR := putR r.to_slice
  have bR : arrayBytes dstR = arrayBytes r ++ (arrayBytes dst).extract p.n p.sigBytes := by
    simpa [dstR] using hbR r.to_slice rLen
  obtain ⟨digest, hDigest, bDigest⟩ := h_msg_raw_correct p suite hx.messages r (buf.from_slice ps) (buf.from_slice pr) ctx msg
  obtain ⟨md, tree, leaf, hsplit, bmd, btree, bleaf⟩ := split_digest_correct p digest
  have boundLeaf : leaf.val < 2 ^ p.h' := by rw [bleaf]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hmd : (sliceBytes md).size = p.mdBytes := by
    rw [bmd, SLH.splitDigest]
    simp only [ByteArray.size_extract, arrayBytes_size, us_m]
    cases p <;> rfl
  obtain ⟨addr, haddr, ba⟩ := fors_address_correct tree leaf
  obtain ⟨a0, ha0, _⟩ := zero_address_correct
  obtain ⟨a1, ha1, _⟩ := set_tree_address_correct a0 tree
  obtain ⟨a2, ha2, _⟩ := set_type_and_clear_correct a1 address.FORS_TREE
  obtain ⟨a3, ha3, _⟩ := set_key_pair_address_correct a2 leaf
  simp only [forsAddress, ha0, ha1, ha2, ha3, bind_ok, Result.ok.injEq] at haddr
  subst a3
  obtain ⟨fs, putF, hmF, lenF, bF⟩ := array_mut dstR (us p.n) off (by rw [us_n, hOff]; omega)
    (by rw [hOff, hnSig]; omega)
  obtain ⟨pkFors, sigFors, hFors, hlF, bsF, bPkF⟩ := fors_sign_correct p suite hx st wipe md hmd
    (buf.from_slice ss) (buf.from_slice ps) addr tree leaf ba fs (by rw [lenF, hOff, us_n]; omega)
  let dstF := putF sigFors
  have bdstF : arrayBytes dstF =
      arrayBytes r ++ sliceBytes sigFors ++ (arrayBytes dstR).extract (p.n + p.forsBytes) p.sigBytes := by
    rw [bF sigFors (by rw [hlF, lenF, hOff, us_n]; omega), us_n, hOff, hnSig, bR,
      ByteArray.extract_append_eq_left (by simp)]
  obtain ⟨ht, putH, hmH, lenH, bH⟩ := array_mut_from dstF off (by rw [hOff, hnSig]; omega)
  obtain ⟨sigHt, hHt, hlH, bsH⟩ := ht_sign_correct p suite hx st wipe pkFors (buf.from_slice ss)
    (buf.from_slice ps) tree leaf boundLeaf ht (by rw [lenH, hOff, hnSig]; omega)
  obtain ⟨_, wipe1⟩ := wipe (buf.from_slice ss)
  obtain ⟨_, wipe2⟩ := wipe (buf.from_slice sp)
  refine ⟨putH sigHt, ?_, ?_⟩
  · dsimp only [buf, random, dstR, dstF] at css csp cps cpr hr hDigest hFors hHt wipe1 wipe2 hmF hmH
    simp only [slhdsa.sign_into, lift, bind_ok, Array.to_slice_mut, Aeneas.Std.uncurry,
      mul_eq 4#usize (us p.n) n4 (by simp [hn4]),
      wrap_mul_eq 4#usize (us p.n) n4 (by simp [hn4]),
      mul_eq 2#usize (us p.n) n2 (by simp [hn2]), mul_eq 3#usize (us p.n) n3 (by simp [hn3]),
      show us (4 * p.n) = n4 by rfl,
      massert, ↓reduceIte, add_eq 1#usize (us p.a) (us (1 + p.a)) (by cases p <;> rfl),
      mul_eq (us p.k) (us (1 + p.a)) (us (p.k * (1 + p.a))) (by cases p <;> rfl),
      mul_eq (us (p.k * (1 + p.a))) (us p.n) (us p.forsBytes) (by cases p <;> rfl),
      add_eq (us p.len) (us p.h') (us (p.len + p.h')) (by cases p <;> rfl),
      mul_eq (us p.d) (us (p.len + p.h')) (us (p.d * (p.len + p.h'))) (by cases p <;> rfl),
      mul_eq (us (p.d * (p.len + p.h'))) (us p.n) (us (htBytes p)) (by cases p <;> rfl),
      add_eq (us p.n) (us p.forsBytes) off (by simp [hOff]),
      add_eq off (us (htBytes p)) (us p.sigBytes) (by simp [hOff, layout]),
      Array.index_SliceIndexRangeToUsizeSlice, Array.index_SliceIndexRangeUsizeSlice,
      hss, hsp, hps, hpr, css, csp, cps, cpr, hr, hmR, writeR, hDigest, hsplit,
      ha0, ha1, ha2, ha3, hmF, hFors, hmH, hHt, wipe1, wipe2]
  · have fr := bH sigHt (by rw [lenH, hnSig, hOff, hlH]; omega)
    rw [hOff, bdstF, ByteArray.extract_append_eq_left (by simp [hlF]), bsH, bPkF, bsF,
      bmd, btree, bleaf, bDigest, br, vss, vsp, vps, vpr, bss, bsp, bps, bpr] at fr
    have optBytes : arrayBytes random = (rnd.map arrayBytes).getD (arrayBytes (buf.from_slice ps)) := by
      cases rnd <;> rfl
    rw [optBytes, vps, bps] at fr
    have sz : ((rnd.map arrayBytes).getD (SLH.blockAt (arrayBytes sk) p.n 2)).size = p.n := by
      cases rnd with
      | none =>
        simp only [Option.map_none, Option.getD_none, SLH.blockAt, ByteArray.size_extract, skBytes,
          Nat.reduceAdd]
        omega
      | some z => simp
    rw [SLH.slhSignInternal, ite_eq_left ⟨skBytes, sz⟩, fr]
    simp only [SLH.blockAt, Nat.zero_mul, Nat.one_mul, Nat.reduceAdd]

/-- Interpret the typed optional draw in the Lean signing API. -/
def signingRandomness {p : SLH.Params} (rnd : Option (Node p)) : SLH.Randomness :=
  match rnd with
  | none => .deterministic
  | some r => .hedged (arrayBytes r)

theorem sign_pure_core_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (st : Stream suite) (wipe : WipeReturns) (sk : SK p)
    (msg ctx : Slice U8) (rnd : Option (Node p)) (dst : Sig p) (hctx : ctx.length ≤ 255) :
    ∃ out, slhdsa.sign_into (sha2 suite) (us p.h) (us p.d) (us p.h') (us p.a) (us p.k) (us p.m) (us p.len)
        sk (some ctx) msg rnd dst = .ok out ∧
      SLH.slhSign p suite (sliceBytes msg) (sliceBytes ctx) (arrayBytes sk) (signingRandomness rnd)
        = some (arrayBytes out) := by
  obtain ⟨out, he, bytes⟩ := sign_into_correct p suite hx st wipe sk (some ctx) msg rnd dst
  refine ⟨out, he, ?_⟩
  have hf : SLH.frame p (sliceBytes msg) (sliceBytes ctx) none = some (rawMessage (some ctx) msg) := by
    simp [SLH.frame, rawMessage, Nat.not_lt.mpr hctx, ByteArray.append_assoc]
  cases rnd <;> simpa [SLH.slhSign, SLH.signFramed, signingRandomness, hf] using bytes


end Fast
