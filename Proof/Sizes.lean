import Common

open Aeneas Aeneas.Std

namespace Fast

/-- A Rust usize for Table 2 dimensions. The lemmas below show every
dimension used by the verifier fits the target architecture exactly. -/
def us (x : Nat) : Usize :=
  if h : x ≤ UScalar.cMax .Usize then Usize.ofNat x h else 0#usize

@[simp] theorem us_n (p : SLH.Params) : (us p.n).val = p.n := by
  cases p <;> rfl

@[simp] theorem us_len (p : SLH.Params) : (us p.len).val = p.len := by
  cases p <;> rfl

@[simp] theorem us_len1 (p : SLH.Params) : (us p.len1).val = p.len1 := by
  cases p <;> rfl

@[simp] theorem us_h (p : SLH.Params) : (us p.h).val = p.h := by
  cases p <;> rfl

@[simp] theorem us_hp (p : SLH.Params) : (us p.h').val = p.h' := by
  cases p <;> rfl

@[simp] theorem us_d (p : SLH.Params) : (us p.d).val = p.d := by
  cases p <;> rfl

@[simp] theorem us_k (p : SLH.Params) : (us p.k).val = p.k := by
  cases p <;> rfl

@[simp] theorem us_a (p : SLH.Params) : (us p.a).val = p.a := by
  cases p <;> rfl

@[simp] theorem us_mdBytes (p : SLH.Params) : (us p.mdBytes).val = p.mdBytes := by
  cases p <;> rfl

@[simp] theorem us_m (p : SLH.Params) : (us p.m).val = p.m := by
  cases p <;> rfl

@[simp] theorem us_treeBytes (p : SLH.Params) : (us p.treeBytes).val = p.treeBytes := by
  cases p <;> rfl

@[simp] theorem us_leafBytes (p : SLH.Params) : (us p.leafBytes).val = p.leafBytes := by
  cases p <;> rfl

@[simp] theorem us_wotsBytes (p : SLH.Params) : (us p.wotsBytes).val = p.wotsBytes := by
  cases p <;> rfl

@[simp] theorem us_xmssBytes (p : SLH.Params) : (us p.xmssBytes).val = p.xmssBytes := by
  cases p <;> rfl

@[simp] theorem us_forsBytes (p : SLH.Params) : (us p.forsBytes).val = p.forsBytes := by
  cases p <;> rfl

@[simp] theorem us_sigBytes (p : SLH.Params) : (us p.sigBytes).val = p.sigBytes := by
  cases p <;> rfl

end Fast
