import SignCorrectness
import GenAPI

/-! Refinement of signing on Rust byte slices. An omitted randomizer selects
deterministic mode. A malformed randomizer is rejected before signing. -/

open Aeneas Aeneas.Std fast_slh

namespace Fast

private theorem randomizer_correct (p : SLH.Params) (rnd : Option (Slice U8)) :
    ∃ parsed, randomizer (us p.n) rnd = .ok parsed ∧
      match parsed with
      | none => ∀ seed, ((rnd.map sliceBytes).getD seed).size ≠ p.n
      | some val => val.map arrayBytes = rnd.map sliceBytes := by
  cases rnd with
  | none => exact ⟨some none, rfl, rfl⟩
  | some r =>
    by_cases hr : r.len = us p.n
    · let val : Node p := .from r.val (by scalar_tac)
      refine ⟨some (some val), ?_, ?_⟩
      · simp only [randomizer, core.array.TryFromSharedArraySlice.try_from, dite_eq_left hr, bind_ok, val]
      · simp [val, arrayBytes, sliceBytes, Aeneas.Std.Array.from_val]
    · refine ⟨none, ?_, ?_⟩
      · simp only [randomizer, core.array.TryFromSharedArraySlice.try_from, dite_eq_right hr, bind_ok]
      · rw [UScalar.eq_equiv, Slice.len_val, us_n] at hr
        simpa using hr

/-- Algorithm 19 for the extracted Rust slice wrapper, including the length checks,
allocation and write-back into the returned vector. -/
theorem sign_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (st : Stream suite) (wipe : WipeReturns) (sk : Slice U8)
    (ctx : Option (Slice U8)) (msg : Slice U8) (rnd : Option (Slice U8)) :
    ∃ sig, fast_slh.sign (sha2 suite) (us p.n) (us p.h) (us p.d) (us p.h') (us p.a)
        (us p.k) (us p.m) (us p.len) (us (2 * p.n)) (us (4 * p.n)) (us p.sigBytes)
        (sk, ctx, msg, rnd) = .ok sig ∧
      sig.map (fun w => sliceBytes w.slice) =
        SLH.slhSignInternal p suite (rawMessage ctx msg) (sliceBytes sk) (rnd.map sliceBytes) := by
  by_cases hk : sk.len = us (4 * p.n)
  · let key : SK p := .from sk.val (by scalar_tac)
    have hkey : core.array.TryFromSharedArraySlice.try_from (us (4 * p.n)) sk = .ok (.Ok key) := by
      rw [core.array.TryFromSharedArraySlice.try_from, dite_eq_left hk]
    have bytes : arrayBytes key = sliceBytes sk := by
      simp [key, arrayBytes, sliceBytes, Aeneas.Std.Array.from_val]
    obtain ⟨parsed, hr, br⟩ := randomizer_correct p rnd
    cases parsed with
    | none =>
      refine ⟨none, by simp only [fast_slh.sign, Aeneas.Std.uncurry, hkey, bind_ok, hr], ?_⟩
      rw [SLH.slhSignInternal, ite_eq_right (fun h => br _ h.2)]
      rfl
    | some draw =>
      obtain ⟨v, buf, back, ev, eb, wb⟩ := output_buffer (us p.sigBytes)
      obtain ⟨out, hs, bs⟩ := sign_into_correct p suite hx st wipe key ctx msg draw buf
      refine ⟨some ⟨back (.Ok out)⟩, ?_, ?_⟩
      · simp only [fast_slh.sign, hkey, bind_ok, hr, ev, lift, alloc.vec.Vec.deref_mut,
          Aeneas.Std.uncurry, eb, hs]
      · change draw.map arrayBytes = rnd.map sliceBytes at br
        rw [bytes, br] at bs
        rw [bs, Option.map_some, wb]
  · refine ⟨none, ?_, ?_⟩
    · simp only [fast_slh.sign, Aeneas.Std.uncurry, core.array.TryFromSharedArraySlice.try_from, dite_eq_right hk, bind_ok]
    · have length : (sliceBytes sk).size ≠ 4 * p.n := by
        rw [UScalar.eq_equiv, Slice.len_val, show (us (4 * p.n)).val = 4 * p.n by cases p <;> rfl] at hk
        exact (sliceBytes_size sk).symm ▸ hk
      rw [SLH.slhSignInternal, ite_eq_right (fun h => length h.1)]
      rfl

end Fast
