import SLH.Bytes

/-! FIPS 205 §§4.2–4.3 and 11.2. Construct each address from its fields.
Changing constructors implements setTypeAndClear, so old fields cannot carry over. -/

namespace SLH

structure TreeAddress where
  layer : Nat
  tree : Nat

/-- The seven uses of the final four words of ADRS (Figures 3–9). -/
inductive Address where
  | wotsHash (keyPair chain hash : Nat)
  | wotsPk (keyPair : Nat)
  | tree (height index : Nat)
  | forsTree (keyPair height index : Nat)
  | forsRoots (keyPair : Nat)
  | wotsPrf (keyPair chain : Nat)
  | forsPrf (keyPair index : Nat)

namespace Address

def words : Address → Nat × Nat × Nat × Nat
  | .wotsHash keyPair chain hash => (0, keyPair, chain, hash)
  | .wotsPk keyPair              => (1, keyPair, 0, 0)
  | .tree height index           => (2, 0, height, index)
  | .forsTree keyPair height idx => (3, keyPair, height, idx)
  | .forsRoots keyPair           => (4, keyPair, 0, 0)
  | .wotsPrf keyPair chain       => (5, keyPair, chain, 0)
  | .forsPrf keyPair idx         => (6, keyPair, 0, idx)

def encode (addr : Address) (pos : TreeAddress) : ByteArray :=
  let (kind, x, y, z) := addr.words
  toByte pos.layer 4 ++ toByte pos.tree 12 ++ toByte kind 4 ++
    toByte x 4 ++ toByte y 4 ++ toByte z 4

/-- ADRSᶜ, Table 3. The layer, tree and type use 1, 8 and 1 bytes. -/
def compressed (addr : Address) (pos : TreeAddress) : ByteArray :=
  let (kind, x, y, z) := addr.words
  toByte pos.layer 1 ++ toByte pos.tree 8 ++ toByte kind 1 ++
    toByte x 4 ++ toByte y 4 ++ toByte z 4

@[simp] theorem size_encode (addr : Address) (pos : TreeAddress) :
    (addr.encode pos).size = 32 := by simp [encode]

@[simp] theorem size_compressed (addr : Address) (pos : TreeAddress) :
    (addr.compressed pos).size = 22 := by simp [compressed]

end Address
end SLH
