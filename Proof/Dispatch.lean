import SignCorrectness
import Frame

/-! Correspondence of the public Rust parameter-set dispatch and the
two independent spec parameters. Each of the 36 cases below is checked
by reduction against constants in the Aeneas translation. -/

open Aeneas Aeneas.Std fast_slh

namespace Fast

def parameterSet (p : SLH.Params) (s : SLH.Suite) : fast_slh.Set :=
  match p with
  | .p128s => if sha2 s then .Sha2_128s else .Shake128s
  | .p128f => if sha2 s then .Sha2_128f else .Shake128f
  | .p192s => if sha2 s then .Sha2_192s else .Shake192s
  | .p192f => if sha2 s then .Sha2_192f else .Shake192f
  | .p256s => if sha2 s then .Sha2_256s else .Shake256s
  | .p256f => if sha2 s then .Sha2_256f else .Shake256f

/-- Installing a task on the worker pool runs it and returns its result. -/
def RunsTasks : Prop :=
  ∀ {A B : Type} (f : core.ops.function.FnOnce A Unit B) (x : A),
    parallel.run f x = f.call_once x ()

variable (p : SLH.Params) (s : SLH.Suite) (run : RunsTasks)
include run

theorem dispatch_keygen (a b c : Slice U8) :
    (parameterSet p s).keygen a b c =
    fast_slh.generate (sha2 s) (us p.n) (us p.h) (us p.d) (us p.h') (us p.a) (us p.k)
      (us p.m) (us p.len) (us (2 * p.n)) (us (4 * p.n)) (us p.sigBytes) (a, b, c) := by
  erw [fast_slh.Set.keygen, run]
  cases s <;> cases p <;> rfl

theorem dispatch_sign (sk : Slice U8) (ctx : Option (Slice U8)) (msg : Slice U8)
    (rnd : Option (Slice U8)) :
    parallel.run fast_slh.Set.sign.closure.Insts.CoreOpsFunctionFnOnceTupleOptionVecU8
      (parameterSet p s, sk, ctx, msg, rnd) =
    fast_slh.sign (sha2 s) (us p.n) (us p.h) (us p.d) (us p.h') (us p.a) (us p.k)
      (us p.m) (us p.len) (us (2 * p.n)) (us (4 * p.n)) (us p.sigBytes) (sk, ctx, msg, rnd) := by
  erw [run]
  cases s <;> cases p <;> rfl

theorem dispatch_verify (pk : Slice U8) (ctx : Option (Slice U8)) (msg sig : Slice U8) :
    parallel.run fast_slh.Set.verify.closure.Insts.CoreOpsFunctionFnOnceTupleBool
      (parameterSet p s, pk, ctx, msg, sig) =
    fast_slh.verify (sha2 s) (us p.n) (us p.h) (us p.d) (us p.h') (us p.a) (us p.k)
      (us p.m) (us p.len) (us (2 * p.n)) (us (4 * p.n)) (us p.sigBytes) (pk, ctx, msg, sig) := by
  erw [run]
  cases s <;> cases p <;> rfl

omit run in
theorem valid_context (ctx : Slice U8) : ctx.len ≤ params.MAX_CTX_LEN ↔ ctx.length ≤ 255 := by
  rw [params.MAX_CTX_LEN, UScalar.le_equiv, Slice.len_val]
  rfl

end Fast
