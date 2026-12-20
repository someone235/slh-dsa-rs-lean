import Compress
import Sizes
import Message

/-! Contracts for the hash primitives and for independent parallel tasks.
The Rust code chooses the suite, constructs the full address, compresses
it where required, and supplies the nodes in order. -/

open Aeneas Aeneas.Std fast_slh

namespace Fast

def addressBytes (suite : SLH.Suite) (pos : SLH.TreeAddress) (addr : SLH.Address) :=
  if sha2 suite then addr.compressed pos else addr.encode pos

def nodeDigest (suite : SLH.Suite) (p : SLH.Params) (wide : Bool)
    (seed address input : ByteArray) : ByteArray :=
  match suite with
  | .shake h => SLH.bytes (h p.n (seed ++ address ++ input))
  | .sha2 h256 h512 =>
    let padded (n : Nat) := seed ++ ByteArray.mk (_root_.Array.replicate (n - p.n) 0) ++ address ++ input
    if wide && p.n != 16 then (SLH.bytes (h512 (padded 128))).extract 0 p.n
    else (SLH.bytes (h256 (padded 64))).extract 0 p.n

theorem wide_eq (suite : SLH.Suite) (p : SLH.Params) (seed : ByteArray)
    (pos : SLH.TreeAddress) (addr : SLH.Address) :
    nodeDigest suite p true seed (addressBytes suite pos addr) =
      suite.t p seed pos addr := by
  funext input
  cases suite with
  | shake => rfl
  | sha2 =>
    cases p <;> rfl

/-- Ordinary pointwise semantics of the two parallel library operations.
In particular, every supplied closure must itself be proved to return normally. -/
structure Parallel : Prop where
  sequential : ∃ b, parallel.sequential = .ok b
  pair : ∀ {A B : Type} {n : Usize}
    (f : core.ops.function.FnOnce A Unit (Aeneas.Std.Array U8 n))
    (g : core.ops.function.FnOnce B Unit (Aeneas.Std.Array U8 n)) (x : A) (y : B) a b,
    f.call_once x () = .ok a → g.call_once y () = .ok b →
    parallel.pair f g x y = .ok (a, b)
  map : ∀ {A : Type} {n : Usize} (len : Usize)
    (f : core.ops.function.Fn A Usize (Aeneas.Std.Array U8 n)) (x : A)
    (P : Nat → Aeneas.Std.Array U8 n → Prop),
    (∀ i : Usize, i.val < len.val → ∃ y, f.call x i = .ok y ∧ P i.val y) →
    ∃ ys, parallel.map len f x = .ok ys ∧ ∀ i (hi : i < ys.val.length), P i ys.val[i]

/-- Each scheduled SHAKE request hashes one or two nodes. A skipped
request preserves the previous value at that index. -/
def batchDigest (suite : SLH.Suite) (p : SLH.Params) {y : Usize}
    (seed node : Aeneas.Std.Array U8 (us p.n))
    (act : Option (Aeneas.Std.Array U8 32#usize × Aeneas.Std.Array U8 (us p.n) ×
      Aeneas.Std.Array U8 y)) : ByteArray :=
  match act with
  | none => arrayBytes node
  | some (a, x, z) =>
    nodeDigest suite p false (arrayBytes seed) (arrayBytes a) (arrayBytes x ++ arrayBytes z)

structure Hashes (suite : SLH.Suite) : Prop where
  messages : MessageHashes suite
  tasks : Parallel
  batch : ∀ (p : SLH.Params), sha2 suite = false →
    ∀ {A : Type} {l y : Usize}, y = 0#usize ∨ y = us p.n →
    ∀ (f : core.ops.function.Fn A (Usize × Aeneas.Std.Array U8 (us p.n))
      (Option (Aeneas.Std.Array U8 32#usize × Aeneas.Std.Array U8 (us p.n) × Aeneas.Std.Array U8 y)))
    (seed : Aeneas.Std.Array U8 (us p.n)) (nodes : Aeneas.Std.Array (Aeneas.Std.Array U8 (us p.n)) l)
    (x : A) (P : Nat → ByteArray → Prop),
    (∀ (i : Usize) (hi : i.val < nodes.val.length),
      ∃ act, f.call x (i, nodes.val[i.val]) = .ok act ∧
        P i.val (batchDigest suite p seed nodes.val[i.val] act)) →
    ∃ out, backend.shake_for_each f seed nodes x = .ok out ∧
      ∀ i (hi : i < out.val.length), P i (arrayBytes out.val[i])
  single : ∀ (p : SLH.Params) {n : Usize}, n.val = p.n →
    ∀ (seed x : Aeneas.Std.Array U8 n) (a : Slice U8),
    a.length = (if sha2 suite then 22 else 32) →
    ∃ d, backend.f seed a x = .ok d ∧
      arrayBytes d = nodeDigest suite p false (arrayBytes seed) (sliceBytes a) (arrayBytes x)
  double : ∀ (p : SLH.Params) {n : Usize}, n.val = p.n →
    ∀ (seed x y : Aeneas.Std.Array U8 n) (a : Slice U8),
    a.length = (if sha2 suite then 22 else 32) →
    ∃ d, backend.h seed a x y = .ok d ∧
      arrayBytes d = nodeDigest suite p true (arrayBytes seed) (sliceBytes a)
        (arrayBytes x ++ arrayBytes y)

theorem hash_f_correct (p : SLH.Params) {n : Usize} (hn : n.val = p.n)
    (suite : SLH.Suite) (hx : Hashes suite) (seed msg : Aeneas.Std.Array U8 n)
    (a : address.Adrs) (pos : SLH.TreeAddress) (addr : SLH.Address)
    (ha : arrayBytes a.bytes = addr.encode pos) :
    ∃ d, hash.hash_f (sha2 suite) seed a msg = .ok d ∧
      arrayBytes d = suite.f p (arrayBytes seed) pos addr (arrayBytes msg) := by
  obtain ⟨b, hb, bv⟩ := compress_correct a.bytes pos addr ha
  cases suite with
  | shake h =>
    obtain ⟨out, he, hv⟩ := hx.single p hn seed msg a.bytes.to_slice (by simp [sha2])
    rw [sliceBytes_to_slice, ha] at hv
    exact ⟨out, by simpa only [hash.hash_f, sha2, Bool.false_eq_true, ↓reduceIte,
      address.Adrs.as_bytes, lift, bind_ok] using he, hv⟩
  | sha2 h g =>
    obtain ⟨out, he, hv⟩ := hx.single p hn seed msg b.to_slice (by simp [sha2])
    rw [sliceBytes_to_slice, bv] at hv
    exact ⟨out, by simpa only [hash.hash_f, sha2, ↓reduceIte,
      address.Adrs.as_bytes, lift, bind_ok, hb] using he, hv⟩

theorem hash_h_correct (p : SLH.Params) {n : Usize} (hn : n.val = p.n)
    (suite : SLH.Suite) (hx : Hashes suite) (seed left right : Aeneas.Std.Array U8 n)
    (a : address.Adrs) (pos : SLH.TreeAddress) (addr : SLH.Address)
    (ha : arrayBytes a.bytes = addr.encode pos) :
    ∃ d, hash.hash_h (sha2 suite) seed a left right = .ok d ∧
      arrayBytes d = suite.h p (arrayBytes seed) pos addr (arrayBytes left) (arrayBytes right) := by
  rw [SLH.Suite.h, ← wide_eq]
  obtain ⟨b, hb, bv⟩ := compress_correct a.bytes pos addr ha
  cases suite with
  | shake h =>
    obtain ⟨out, he, hv⟩ := hx.double p hn seed left right a.bytes.to_slice (by simp [sha2])
    rw [sliceBytes_to_slice, ha] at hv
    exact ⟨out, by simpa only [hash.hash_h, sha2, Bool.false_eq_true, ↓reduceIte,
      address.Adrs.as_bytes, lift, bind_ok] using he, hv⟩
  | sha2 h g =>
    obtain ⟨out, he, hv⟩ := hx.double p hn seed left right b.to_slice (by simp [sha2])
    rw [sliceBytes_to_slice, bv] at hv
    exact ⟨out, by simpa only [hash.hash_h, sha2, ↓reduceIte,
      address.Adrs.as_bytes, lift, bind_ok, hb] using he, hv⟩

end Fast
