import Std

/-! FIPS 205 §§3.1, 5 and 11. Each row of Table 2 is shared by two hash suites. -/

namespace SLH

inductive Params where
  | p128s | p128f | p192s | p192f | p256s | p256f
  deriving DecidableEq, Repr

namespace Params

structure Dimensions where
  n : Nat  -- bytes per node
  h : Nat  -- total hypertree height
  d : Nat  -- XMSS layers
  a : Nat  -- FORS tree height
  k : Nat  -- FORS tree count

def dimensions : Params → Dimensions
  | .p128s => ⟨16, 63,  7, 12, 14⟩
  | .p128f => ⟨16, 66, 22,  6, 33⟩
  | .p192s => ⟨24, 63,  7, 14, 17⟩
  | .p192f => ⟨24, 66, 22,  8, 33⟩
  | .p256s => ⟨32, 64,  8, 14, 22⟩
  | .p256f => ⟨32, 68, 17,  9, 35⟩

def n (p : Params) := p.dimensions.n
def h (p : Params) := p.dimensions.h
def d (p : Params) := p.dimensions.d
def a (p : Params) := p.dimensions.a
def k (p : Params) := p.dimensions.k
def h' (p : Params) := p.h / p.d

def lgW := 4
def w := 2 ^ lgW
def len1 (p : Params) := (8 * p.n + lgW - 1) / lgW

/-- Algorithm 1, specialized to Table 2. Section 3.1 recommends precomputing this. -/
def len2 := 3

theorem len2_capacity (p : Params) :
    w ^ (len2 - 1) ≤ p.len1 * (w - 1) ∧ p.len1 * (w - 1) < w ^ len2 := by
  cases p <;> decide

def len (p : Params) := p.len1 + len2
def mdBytes (p : Params) := (p.k * p.a + 7) / 8
def treeBytes (p : Params) := (p.h - p.h' + 7) / 8
def leafBytes (p : Params) := (p.h' + 7) / 8
def m (p : Params) := p.mdBytes + p.treeBytes + p.leafBytes

def wotsBytes (p : Params) := p.len * p.n
def xmssBytes (p : Params) := (p.len + p.h') * p.n
def forsBytes (p : Params) := p.k * (1 + p.a) * p.n
def sigBytes (p : Params) := (1 + p.k * (1 + p.a) + p.h + p.d * p.len) * p.n

theorem sig_layout (p : Params) :
    p.n + p.forsBytes + p.d * p.xmssBytes = p.sigBytes := by
  cases p <;> decide

end Params
end SLH
