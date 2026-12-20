import VerifyAPI
import SignAPI

/-! Byte-level refinement of the three public Rust methods, including all
twelve parameter sets, invalid lengths, context handling, and all prehashes.
The outer Aeneas result is always successful under the stated contracts. -/

open Aeneas Aeneas.Std fast_slh

namespace Fast

def Signed (result : Result (Option (alloc.vec.Vec U8))) (expected : Option ByteArray) : Prop :=
  ∃ sig, result = .ok sig ∧ sig.map (fun v => sliceBytes v.slice) = expected

def randomness : Option (Slice U8) → SLH.Randomness
  | none => .deterministic
  | some r => .hedged (sliceBytes r)

private theorem pure_frame (p : SLH.Params) (msg ctx : Slice U8) :
    SLH.frame p (sliceBytes msg) (sliceBytes ctx) none =
      if ctx.length ≤ 255 then some (rawMessage (some ctx) msg) else none := by
  by_cases h : ctx.length ≤ 255
  · simp [SLH.frame, rawMessage, h, Nat.not_lt.mpr h, ByteArray.append_assoc]
  · simp [SLH.frame, h, Nat.lt_of_not_ge h]

private theorem external_sign (p : SLH.Params) (s : SLH.Suite) (msg ctx sk : Slice U8)
    (ph : Option SLH.Prehash) (rnd : Option (Slice U8)) :
    SLH.signFramed p s (sliceBytes msg) (sliceBytes ctx) ph (sliceBytes sk) (randomness rnd) =
      (SLH.frame p (sliceBytes msg) (sliceBytes ctx) ph).bind
        (fun m => SLH.slhSignInternal p s m (sliceBytes sk) (rnd.map sliceBytes)) := by
  cases rnd <;> rfl

variable (p : SLH.Params) (s : SLH.Suite) (hx : Hashes s) (st : Stream s) (run : RunsTasks)
include hx st run

section Signing

variable (wipe : WipeReturns)
include wipe

theorem keygen (a b c : Slice U8) :
    ∃ keys, (parameterSet p s).keygen a b c = .ok keys ∧
      keys.map (fun pair => (sliceBytes pair.1.slice, sliceBytes pair.2.slice)) =
        SLH.slhKeygenInternal p s (sliceBytes a) (sliceBytes b) (sliceBytes c) := by
  rw [dispatch_keygen p s run]
  exact generate_correct p s hx st wipe a b c

theorem sign_internal (sk msg : Slice U8) (rnd : Option (Slice U8)) :
    Signed ((parameterSet p s).sign sk .Internal msg rnd)
      (SLH.slhSignInternal p s (sliceBytes msg) (sliceBytes sk) (rnd.map sliceBytes)) := by
  rw [fast_slh.Set.sign, dispatch_sign p s run]
  exact sign_correct p s hx st wipe sk none msg rnd

theorem sign_pure (sk ctx msg : Slice U8) (rnd : Option (Slice U8)) :
    Signed ((parameterSet p s).sign sk (.Pure ctx) msg rnd)
      (SLH.slhSign p s (sliceBytes msg) (sliceBytes ctx) (sliceBytes sk) (randomness rnd)) := by
  rw [fast_slh.Set.sign, SLH.slhSign, external_sign, pure_frame]
  simp only [valid_context]
  split
  · rw [dispatch_sign p s run]
    exact sign_correct p s hx st wipe sk (some ctx) msg rnd
  · exact ⟨none, rfl, rfl⟩

theorem sign_prehash (sk ctx msg : Slice U8) (ph : SLH.Prehash) (hp : PrehashPrimitive ph)
    (rnd : Option (Slice U8)) :
    Signed ((parameterSet p s).sign sk (.Prehash ctx (prehashChoice ph)) msg rnd)
      (SLH.hashSlhSign p s (sliceBytes msg) (sliceBytes ctx) ph (sliceBytes sk) (randomness rnd)) := by
  obtain ⟨v, he, hv⟩ := prehash_correct p ph hp ctx msg
  simp only [fast_slh.Set.sign, he, bind_ok, SLH.hashSlhSign, external_sign, ← hv]
  cases v with
  | none => exact ⟨none, rfl, rfl⟩
  | some bytes =>
    simp only [Option.map_some]
    rw [show bytes.deref = bytes.slice by apply Slice.ext; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]]
    rw [dispatch_sign p s run]
    exact sign_correct p s hx st wipe sk none bytes.slice rnd

end Signing

section Verification

variable (black : ∀ x : U8, core.intrinsics.black_box x = .ok x)
include black

theorem verify_internal (pk msg sig : Slice U8) :
    (parameterSet p s).verify pk .Internal msg sig =
      .ok (SLH.slhVerifyInternal p s (sliceBytes msg) (sliceBytes sig) (sliceBytes pk)) := by
  rw [fast_slh.Set.verify, dispatch_verify p s run]
  exact verify_correct p s hx st black pk none msg sig

theorem verify_pure (pk ctx msg sig : Slice U8) :
    (parameterSet p s).verify pk (.Pure ctx) msg sig =
      .ok (SLH.slhVerify p s (sliceBytes msg) (sliceBytes sig) (sliceBytes ctx) (sliceBytes pk)) := by
  rw [fast_slh.Set.verify, SLH.slhVerify, SLH.verifyFramed, pure_frame]
  simp only [valid_context]
  split
  · rw [dispatch_verify p s run]
    exact verify_correct p s hx st black pk (some ctx) msg sig
  · rfl

theorem verify_prehash (pk ctx msg sig : Slice U8) (ph : SLH.Prehash) (hp : PrehashPrimitive ph) :
    (parameterSet p s).verify pk (.Prehash ctx (prehashChoice ph)) msg sig =
      .ok (SLH.hashSlhVerify p s (sliceBytes msg) (sliceBytes sig) (sliceBytes ctx) ph (sliceBytes pk)) := by
  obtain ⟨v, he, hv⟩ := prehash_correct p ph hp ctx msg
  simp only [fast_slh.Set.verify, he, bind_ok, SLH.hashSlhVerify, SLH.verifyFramed, ← hv]
  cases v with
  | none => rfl
  | some bytes =>
    simp only [Option.map_some]
    rw [show bytes.deref = bytes.slice by apply Slice.ext; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]]
    rw [dispatch_verify p s run]
    exact verify_correct p s hx st black pk none bytes.slice sig

end Verification
end Fast
