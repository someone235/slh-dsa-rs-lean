import Common

open Aeneas Aeneas.Std fast_slh

namespace Fast

abbrev Reply := core.result.Result Unit quantaegis_core.error.Error
abbrev Buffer (n : Usize) := Aeneas.Std.Array U8 n

def accepted : Reply → Bool
  | .Ok _ => true
  | .Err _ => false

/-- Success means returning the specified Boolean via Rust's Result type.
The outer result must terminate normally, including on rejection. -/
def Agrees (out : Result Reply) (b : Bool) : Prop :=
  ∃ r, out = .ok r ∧ accepted r = b

end Fast
