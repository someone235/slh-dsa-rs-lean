import Dispatch

open Aeneas Aeneas.Std fast_slh

namespace Fast

/-- A slice of the wrong size produces the same rejection as the spec.
For valid lengths we can pass the resulting arrays to the core theorem. -/
theorem verify_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (st : Stream suite) (black : ∀ x : U8, core.intrinsics.black_box x = .ok x)
    (pk : Slice U8) (ctx : Option (Slice U8)) (msg sig : Slice U8) :
    fast_slh.verify (sha2 suite) (us p.n) (us p.h) (us p.d) (us p.h') (us p.a) (us p.k)
      (us p.m) (us p.len) (us (2 * p.n)) (us (4 * p.n)) (us p.sigBytes) (pk, ctx, msg, sig) =
    .ok (SLH.slhVerifyInternal p suite (rawMessage ctx msg) (sliceBytes sig) (sliceBytes pk)) := by
  have plen : (us (2 * p.n)).val = 2 * p.n := by cases p <;> rfl
  by_cases hp : pk.len = us (2 * p.n)
  · let pub : PK p := .from pk.val (by scalar_tac)
    have ep : core.array.TryFromSharedArraySlice.try_from (us (2 * p.n)) pk = .ok (.Ok pub) := by
      rw [core.array.TryFromSharedArraySlice.try_from, dite_eq_left hp]
    by_cases hs : sig.len = us p.sigBytes
    · let signed : Sig p := .from sig.val (by scalar_tac)
      have es : core.array.TryFromSharedArraySlice.try_from (us p.sigBytes) sig = .ok (.Ok signed) := by
        rw [core.array.TryFromSharedArraySlice.try_from, dite_eq_left hs]
      obtain ⟨reply, he, hb⟩ := verify_raw_correct p suite hx st black pub ctx msg signed
      have pb : arrayBytes pub = sliceBytes pk := by
        simp [pub, arrayBytes, sliceBytes, Aeneas.Std.Array.from_val]
      have sb : arrayBytes signed = sliceBytes sig := by
        simp [signed, arrayBytes, sliceBytes, Aeneas.Std.Array.from_val]
      rw [pb, sb] at hb
      simp only [fast_slh.verify, Aeneas.Std.uncurry, ep, es, he, bind_ok, ← hb]
      cases reply <;> rfl
    · have bad : (sliceBytes sig).size ≠ p.sigBytes := by
        rwa [UScalar.eq_equiv, Slice.len_val, us_sigBytes, ← sliceBytes_size] at hs
      rw [SLH.slhVerifyInternal, ite_eq_right (fun h => bad h.1)]
      simp only [fast_slh.verify, Aeneas.Std.uncurry, dite_eq_left hp,
        core.array.TryFromSharedArraySlice.try_from, dite_eq_right hs, bind_ok]
  · have bad : (sliceBytes pk).size ≠ 2 * p.n := by
      rwa [UScalar.eq_equiv, Slice.len_val, plen, ← sliceBytes_size] at hp
    rw [SLH.slhVerifyInternal, ite_eq_right (fun h => bad h.2)]
    simp only [fast_slh.verify, Aeneas.Std.uncurry, core.array.TryFromSharedArraySlice.try_from,
      dite_eq_right hp, bind_ok]
    split <;> simp only [bind_ok]

end Fast
