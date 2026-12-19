import SLH.XMSS

/-! FIPS 205 §8. Nodes at each height are numbered across the entire forest. -/

namespace SLH

/-- Algorithm 14. -/
def forsSkGen (p : Params) (s : Suite) (skSeed pkSeed : ByteArray)
    (pos : TreeAddress) (keyPair idx : Nat) : ByteArray :=
  s.prf p pkSeed skSeed pos (.forsPrf keyPair idx)

/-- Algorithm 15. Height zero denotes a hash of a secret value. -/
def forsNode (p : Params) (s : Suite) (skSeed : ByteArray) (i z : Nat)
    (pkSeed : ByteArray) (pos : TreeAddress) (keyPair : Nat) : ByteArray :=
  match z with
  | 0 =>
    let sk := forsSkGen p s skSeed pkSeed pos keyPair i
    s.f p pkSeed pos (.forsTree keyPair 0 i) sk
  | j + 1 =>
    let left := forsNode p s skSeed (2 * i) j pkSeed pos keyPair
    let right := forsNode p s skSeed (2 * i + 1) j pkSeed pos keyPair
    s.h p pkSeed pos (.forsTree keyPair (j + 1) i) left right

/-- Algorithm 16. Each signed secret is followed by its own authentication path. -/
def forsSign (p : Params) (s : Suite) (md skSeed pkSeed : ByteArray)
    (pos : TreeAddress) (keyPair : Nat) : ByteArray :=
  let indices := base2b md p.a p.k
  concatBlocks p.k fun i =>
    let idx := indices[i].val
    let sk := forsSkGen p s skSeed pkSeed pos keyPair (i.val * 2 ^ p.a + idx)
    let auth := concatBlocks p.a fun j =>
      let sibling := (idx >>> j.val) ^^^ 1
      let index := i.val * 2 ^ (p.a - j.val) + sibling
      forsNode p s skSeed index j.val pkSeed pos keyPair
    sk ++ auth

/-- Algorithm 17. -/
def forsPkFromSig (p : Params) (s : Suite) (sig md pkSeed : ByteArray)
    (pos : TreeAddress) (keyPair : Nat) : ByteArray :=
  let indices := base2b md p.a p.k
  let roots := concatBlocks p.k fun i =>
    let part := blockAt sig ((1 + p.a) * p.n) i.val
    let sk := part.extract 0 p.n
    let auth := part.extract p.n part.size
    let idx := i.val * 2 ^ p.a + indices[i].val
    let leaf := s.f p pkSeed pos (.forsTree keyPair 0 idx) sk
    rootFromAuth p s pkSeed pos (.forsTree keyPair) idx p.a leaf auth
  s.t p pkSeed pos (.forsRoots keyPair) roots

end SLH
