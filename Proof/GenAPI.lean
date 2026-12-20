import SignCorrectness

/-! Refinement of the seeded Rust key generator on arbitrary byte slices.
The wrapper checks all three seed lengths before allocating the outputs. -/

open Aeneas Aeneas.Std fast_slh

namespace Fast

/-- A fresh Rust byte vector of length n is a valid mutable n-byte buffer.
Writing back the borrowed array returns precisely the resulting bytes. -/
theorem output_buffer (n : Usize) :
    ∃ v buf back, alloc.vec.from_elem_global core.clone.CloneU8 0#u8 n = .ok v ∧
      core.array.TryFromMutArraySlice.try_from n v.slice = .ok (.Ok buf, back) ∧
      ∀ w, sliceBytes (back (.Ok w)) = arrayBytes w := by
  obtain ⟨v, ev, _, hv⟩ := spec_ok_exists
    (alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 n rfl)
  have hs : v.slice.length = n.val := hv
  have h : v.slice.len = n := (UScalar.eq_equiv _ _).mpr (by rw [Slice.len_val, hs])
  refine ⟨v, ?_⟩
  rw [core.array.TryFromMutArraySlice.try_from, dite_eq_left h]
  refine ⟨_, _, ev, rfl, ?_⟩
  intro w
  simp only [show w.length = v.slice.length by rw [hs]; simp, ↓reduceIte]
  simp only [sliceBytes, Slice.from_val, arrayBytes]

/-- Algorithm 18, including rejection of any incorrectly sized seed. -/
theorem generate_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (st : Stream suite) (wipe : WipeReturns) (a b c : Slice U8) :
    ∃ keys, fast_slh.generate (sha2 suite) (us p.n) (us p.h) (us p.d) (us p.h')
        (us p.a) (us p.k) (us p.m) (us p.len) (us (2 * p.n)) (us (4 * p.n))
        (us p.sigBytes) (a, b, c) = .ok keys ∧
      keys.map (fun pair => (sliceBytes pair.1.slice, sliceBytes pair.2.slice)) =
        SLH.slhKeygenInternal p suite (sliceBytes a) (sliceBytes b) (sliceBytes c) := by
  by_cases good : a.len = us p.n ∧ b.len = us p.n ∧ c.len = us p.n
  · obtain ⟨ha, hb, hc⟩ := good
    let secret : Node p := .from a.val (by scalar_tac)
    let prf : Node p := .from b.val (by scalar_tac)
    let seed : Node p := .from c.val (by scalar_tac)
    obtain ⟨pv, pk, putP, allocP, intoP, writeP⟩ := output_buffer (us (2 * p.n))
    obtain ⟨sv, sk, putS, allocS, intoS, writeS⟩ := output_buffer (us (4 * p.n))
    obtain ⟨newPk, newSk, coreRun, bytes⟩ :=
      keygen_internal_correct p suite hx st wipe secret prf seed pk sk
    refine ⟨some (⟨putS (.Ok newSk)⟩, ⟨putP (.Ok newPk)⟩), ?_, ?_⟩
    · dsimp only [secret, prf, seed] at coreRun
      simp only [generate, Aeneas.Std.uncurry, core.array.TryFromSharedArraySlice.try_from,
        ha, hb, hc, ↓reduceDIte, bind_ok, lift, allocP, allocS, alloc.vec.Vec.deref_mut,
        intoP, intoS, coreRun]
    · simp only [Option.map_some, writeS, writeP]
      simpa only [secret, prf, seed, arrayBytes, sliceBytes, Array.from_val] using bytes.symm
  · refine ⟨none, ?_, ?_⟩
    · by_cases ha : a.len = us p.n <;> by_cases hb : b.len = us p.n <;>
        by_cases hc : c.len = us p.n <;>
        simp_all only [generate, Aeneas.Std.uncurry, core.array.TryFromSharedArraySlice.try_from,
          ↓reduceDIte, bind_ok, and_self, not_true_eq_false, false_and, and_false]
    · have h (x : Slice U8) : (sliceBytes x).size = p.n ↔ x.len = us p.n := by
        rw [sliceBytes_size, UScalar.eq_equiv, us_n, Slice.len_val]
      simp only [SLH.slhKeygenInternal, h, ite_eq_right good, Option.map_none]

end Fast
