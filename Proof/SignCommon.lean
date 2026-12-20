import Hypertree
import Wots
import Fors
import Digest

open Aeneas Aeneas.Std fast_slh

namespace Fast

/-- The Rust zeroization call returns normally on a byte array. The code
discards the new contents, so their value is immaterial to the signature. -/
def WipeReturns : Prop :=
  ∀ {n : Usize} (a : Aeneas.Std.Array U8 n), ∃ b,
    ArrayU8N.Insts.Quantaegis_coreZeroizeZeroize.zeroize a = .ok b

theorem prf_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (seed secret : Node p) (a : address.Adrs) (pos : SLH.TreeAddress) (addr : SLH.Address)
    (ha : arrayBytes a.bytes = addr.encode pos) :
    ∃ out, hash.prf (sha2 suite) seed secret a = .ok out ∧
      arrayBytes out = suite.prf p (arrayBytes seed) (arrayBytes secret) pos addr := by
  simpa only [hash.prf, SLH.Suite.prf] using hash_f_correct p (us_n p) suite hx seed secret a pos addr ha

theorem extract_prefix (pos : SLH.TreeAddress) (addr : SLH.Address) :
    (addr.encode pos).extract 0 16 = posBytes pos := by
  cases addr <;> simp only [SLH.Address.encode, SLH.Address.words, posBytes, ByteArray.append_assoc] <;>
    rw [← ByteArray.append_assoc (a := SLH.toByte pos.layer 4),
      ByteArray.extract_append_eq_left (by simp)]

theorem cast32 (i : Usize) (h : i.val < 2^32) : (UScalar.cast .U32 i).val = i.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt h

theorem usize_sub_eq (a b c : Usize) (h : a.val - b.val = c.val) (hb : b.val ≤ a.val) :
    (a - b : Result Usize) = .ok c := by
  obtain ⟨x, hx, hv, _⟩ := spec_ok_exists (Usize.sub_spec (x := a) (y := b) hb)
  rw [hx, (UScalar.eq_equiv x c).mpr (hv.trans h)]

theorem u32_sub_one (a : U32) (h : 0 < a.val) :
    ∃ b : U32, (a - 1#u32 : Result U32) = .ok b ∧ b.val = a.val - 1 := by
  obtain ⟨b, hb, bv, _⟩ := spec_ok_exists (U32.sub_spec (x := a) (y := 1#u32) (by scalar_tac))
  exact ⟨b, hb, bv⟩

theorem shift_right32 (a : U32) (b : Usize) (h : b.val < 32) :
    ∃ c : U32, (a >>> b : Result U32) = .ok c ∧ c.val = a.val >>> b.val := by
  obtain ⟨c, hc, cv, _⟩ := spec_ok_exists (U32.ShiftRight_spec a b h)
  exact ⟨c, hc, cv⟩
end Fast
