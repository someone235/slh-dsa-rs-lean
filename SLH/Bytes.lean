import Std

/-! FIPS 205 §4.4. Use natural numbers so widths and shifts are mathematical. -/

namespace SLH

/-- Algorithm 2. The input byte string supplies its own length. -/
def toInt (x : ByteArray) : Nat :=
  x.data.foldl (fun total byte => 256 * total + byte.toNat) 0

/-- Algorithm 3. Append the least significant byte to the encoding of the quotient. -/
def toByte (x : Nat) : Nat → ByteArray
  | 0 => .empty
  | n + 1 => (toByte (x / 256) n).push (UInt8.ofNat x)

@[simp] theorem size_toByte (x n : Nat) : (toByte x n).size = n := by
  induction n generalizing x <;> simp [toByte, *]

theorem toInt_toByte (x n : Nat) : toInt (toByte x n) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => rw [Nat.pow_zero, Nat.mod_one]; rfl
  | succ n ih =>
    rw [toByte, toInt, ByteArray.data_push, Array.foldl_push]
    change 256 * toInt (toByte (x / 256) n) + (UInt8.ofNat x).toNat = _
    rw [ih, UInt8.toNat_ofNat', Nat.pow_succ 256 n, Nat.mul_comm (256 ^ n),
      Nat.mod_mul (a := 256) (b := 256 ^ n), Nat.add_comm]

/-- Algorithm 4 for b · count ≤ 8 · |x|. Each digit is the next b bits,
    most significant first. Unused low bits of the final byte are ignored. -/
def base2b (x : ByteArray) (b count : Nat) : Vector (Fin (2 ^ b)) count :=
  let total := toInt x
  Vector.ofFn fun i =>
    let shift := 8 * x.size - b * (i.val + 1)
    ⟨(total >>> shift) % (2 ^ b), Nat.mod_lt _ (Nat.two_pow_pos b)⟩

/-- The byte representation of a sequence of blocks in increasing index order. -/
def concatBlocks (count : Nat) (block : Fin count → ByteArray) : ByteArray :=
  (Array.ofFn block).foldl (· ++ ·) .empty

/-- Block i of a string of equal-sized blocks (§4.4). -/
def blockAt (x : ByteArray) (width i : Nat) : ByteArray :=
  x.extract (i * width) ((i + 1) * width)

end SLH
