import Common

open Aeneas Aeneas.Std fast_slh

namespace Fast

theorem spec_ok_exists {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ x, m = .ok x ∧ p x := by
  cases m <;> simp_all

theorem add_eq (a b c : Usize) (h : a.val + b.val = c.val) :
    (a + b : Result Usize) = .ok c := by
  obtain ⟨x,hx,hv⟩ := spec_ok_exists (Usize.add_spec (x := a) (y := b) (by scalar_tac))
  rw [hx, (UScalar.eq_equiv x c).mpr (hv.trans h)]

theorem mul_eq (a b c : Usize) (h : a.val * b.val = c.val) :
    (a * b : Result Usize) = .ok c := by
  obtain ⟨x,hx,hv⟩ := spec_ok_exists (Usize.mul_spec (x := a) (y := b) (by rw [h]; scalar_tac))
  rw [hx, (UScalar.eq_equiv x c).mpr (hv.trans h)]

theorem wrap_mul_eq (a b c : Usize) (h : a.val * b.val = c.val) :
    Usize.wrapping_mul a b = c := by
  rw [UScalar.eq_equiv, Usize.wrapping_mul_val_eq, h]
  exact Nat.mod_eq_of_lt c.hSize

theorem wrap_add_eq (a b c : Usize) (h : a.val + b.val = c.val) :
    Usize.wrapping_add a b = c := by
  rw [UScalar.eq_equiv, Usize.wrapping_add_val_eq, h]
  exact Nat.mod_eq_of_lt c.hSize

end Fast
