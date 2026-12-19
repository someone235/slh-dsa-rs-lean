import SLH.Address
import SLH.ByteLemmas
import SLH.Parameters

/-! FIPS 205 §§4.1 and 11. Hash implementations are explicit parameters.
All lengths, including XOF output lengths, are measured in bytes. -/

namespace SLH

abbrev Xof := (n : Nat) → ByteArray → Vector UInt8 n
abbrev Hash (n : Nat) := ByteArray → Vector UInt8 n

inductive Suite where
  | shake (shake256 : Xof)
  | sha2 (sha256 : Hash 32) (sha512 : Hash 64)

def bytes {n : Nat} (v : Vector UInt8 n) : ByteArray := ⟨v.toArray⟩

@[simp] theorem size_bytes {n : Nat} (v : Vector UInt8 n) : (bytes v).size = n :=
  v.size_toArray

namespace Suite

/-- RFC 8017 B.2.1, as used by H_msg. The counter is four bytes, big-endian. -/
private def mgf1 {n : Nat} (hash : Hash n) (seed : ByteArray) (m : Nat) : ByteArray :=
  let mask := concatBlocks ((m + n - 1) / n) fun i =>
    bytes (hash (seed ++ toByte i.val 4))
  mask.extract 0 m

/-- HMAC for SK.prf, which is always shorter than a SHA-2 input block. -/
private def hmac {n : Nat} (hash : Hash n) (blockSize : Nat) (key msg : ByteArray) :
    ByteArray :=
  let padded := key ++ ByteArray.mk (Array.replicate (blockSize - key.size) 0)
  let pad (value : UInt8) := ByteArray.mk (padded.data.map (· ^^^ value))
  bytes (hash (pad 0x5c ++ bytes (hash (pad 0x36 ++ msg))))

def hMsg (s : Suite) (p : Params) (r pkSeed pkRoot msg : ByteArray) : ByteArray :=
  let input := r ++ pkSeed ++ pkRoot ++ msg
  match s with
  | .shake shake256 => bytes (shake256 p.m input)
  | .sha2 sha256 sha512 =>
    if p.n = 16 then mgf1 sha256 (r ++ pkSeed ++ bytes (sha256 input)) p.m
    else mgf1 sha512 (r ++ pkSeed ++ bytes (sha512 input)) p.m

def prfMsg (s : Suite) (p : Params) (skPrf optRand msg : ByteArray) : ByteArray :=
  match s with
  | .shake shake256 => bytes (shake256 p.n (skPrf ++ optRand ++ msg))
  | .sha2 sha256 sha512 =>
    let mac := if p.n = 16 then hmac sha256 64 skPrf (optRand ++ msg)
               else hmac sha512 128 skPrf (optRand ++ msg)
    mac.extract 0 p.n

private def sha2Input (p : Params) (blockSize : Nat) (pkSeed : ByteArray)
    (pos : TreeAddress) (addr : Address) (msg : ByteArray) : ByteArray :=
  pkSeed ++ ByteArray.mk (Array.replicate (blockSize - p.n) 0) ++ addr.compressed pos ++ msg

/-- F uses SHA-256 for all SHA2 parameter sets, including categories 3 and 5. -/
def f (s : Suite) (p : Params) (pkSeed : ByteArray) (pos : TreeAddress)
    (addr : Address) (msg : ByteArray) : ByteArray :=
  match s with
  | .shake shake256 => bytes (shake256 p.n (pkSeed ++ addr.encode pos ++ msg))
  | .sha2 sha256 _ =>
    (bytes (sha256 (sha2Input p 64 pkSeed pos addr msg))).extract 0 p.n

/-- PRF has the same formula as F with SK.seed as input and a PRF address. -/
def prf (s : Suite) (p : Params) (pkSeed skSeed : ByteArray) (pos : TreeAddress)
    (addr : Address) : ByteArray :=
  s.f p pkSeed pos addr skSeed

/-- T_ℓ compresses the concatenation of ℓ nodes. -/
def t (s : Suite) (p : Params) (pkSeed : ByteArray) (pos : TreeAddress)
    (addr : Address) (msg : ByteArray) : ByteArray :=
  match s with
  | .shake shake256 => bytes (shake256 p.n (pkSeed ++ addr.encode pos ++ msg))
  | .sha2 sha256 sha512 =>
    if p.n = 16 then (bytes (sha256 (sha2Input p 64 pkSeed pos addr msg))).extract 0 p.n
    else (bytes (sha512 (sha2Input p 128 pkSeed pos addr msg))).extract 0 p.n

/-- H is T₂. -/
def h (s : Suite) (p : Params) (pkSeed : ByteArray) (pos : TreeAddress)
    (addr : Address) (left right : ByteArray) : ByteArray :=
  s.t p pkSeed pos addr (left ++ right)

private theorem size_mgf1 {n : Nat} (hash : Hash n) (seed : ByteArray) (m : Nat)
    (hn : 0 < n) : (mgf1 hash seed m).size = m := by
  unfold mgf1
  rw [ByteArray.size_extract, size_concatBlocks (width := n) _ (fun _ => size_bytes _)]
  have := Nat.div_add_mod' (m + n - 1) n
  have := Nat.mod_lt (m + n - 1) hn
  omega

private theorem node_bound (p : Params) : p.n ≤ 32 := by cases p <;> decide

variable (s : Suite) (p : Params)

@[simp] theorem size_hMsg (r pkSeed pkRoot msg : ByteArray) :
    (s.hMsg p r pkSeed pkRoot msg).size = p.m := by
  cases s with
  | shake => simp [hMsg]
  | sha2 => simp only [hMsg]; split <;> exact size_mgf1 _ _ _ (by decide)

@[simp] theorem size_prfMsg (skPrf optRand msg : ByteArray) :
    (s.prfMsg p skPrf optRand msg).size = p.n := by
  cases s with
  | shake => simp [prfMsg]
  | sha2 =>
    have := node_bound p
    simp only [prfMsg]
    split <;> simp [hmac] <;> omega

@[simp] theorem size_f (pkSeed : ByteArray) (pos : TreeAddress) (addr : Address) (msg : ByteArray) :
    (s.f p pkSeed pos addr msg).size = p.n := by
  cases s <;> simp [f, Nat.min_eq_left (node_bound p)]

@[simp] theorem size_prf (pkSeed skSeed : ByteArray) (pos : TreeAddress) (addr : Address) :
    (s.prf p pkSeed skSeed pos addr).size = p.n := by simp [prf]

@[simp] theorem size_t (pkSeed : ByteArray) (pos : TreeAddress) (addr : Address) (msg : ByteArray) :
    (s.t p pkSeed pos addr msg).size = p.n := by
  cases s with
  | shake => simp [t]
  | sha2 =>
    have := node_bound p
    simp only [t]
    split <;> simp <;> omega

@[simp] theorem size_h (pkSeed : ByteArray) (pos : TreeAddress) (addr : Address)
    (left right : ByteArray) : (s.h p pkSeed pos addr left right).size = p.n := by simp [h]

end Suite
end SLH
