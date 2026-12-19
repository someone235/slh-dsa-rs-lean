import SLH.FORS
import SLH.Hypertree

/-! FIPS 205 §9. Keys and signatures use the byte layouts in Figures 15–17.
The byte API rejects inputs outside the lengths prescribed for each key and seed. -/

namespace SLH

def topRoot (p : Params) (s : Suite) (skSeed pkSeed : ByteArray) : ByteArray :=
  xmssNode p s skSeed 0 p.h' pkSeed ⟨p.d - 1, 0⟩

/-- Algorithm 18. The three seed arguments make key generation deterministic. -/
def slhKeygenInternal (p : Params) (s : Suite) (skSeed skPrf pkSeed : ByteArray) :
    Option (ByteArray × ByteArray) :=
  if skSeed.size = p.n ∧ skPrf.size = p.n ∧ pkSeed.size = p.n then
    let pk := pkSeed ++ topRoot p s skSeed pkSeed
    some (skSeed ++ skPrf ++ pk, pk)
  else none

/-- §3.1, assurance of private key possession by regeneration. -/
def checkPrivateKey (p : Params) (s : Suite) (sk : ByteArray) : Bool :=
  sk.size == 4 * p.n &&
    topRoot p s (blockAt sk p.n 0) (blockAt sk p.n 2) == blockAt sk p.n 3

structure DigestParts where
  md : ByteArray
  idxTree : Nat
  idxLeaf : Nat

/-- Algorithms 19 (lines 6–10) and 20 (lines 9–13). Each field starts on a
byte boundary. FORS takes the high k·a bits of md, the two indices use low bits. -/
def splitDigest (p : Params) (digest : ByteArray) : DigestParts :=
  let treeEnd := p.mdBytes + p.treeBytes
  let tree := digest.extract p.mdBytes treeEnd
  let leaf := digest.extract treeEnd p.m
  { md := digest.extract 0 p.mdBytes
    idxTree := toInt tree % 2 ^ (p.h - p.h')
    idxLeaf := toInt leaf % 2 ^ p.h' }

/-- Algorithm 19. The input is already framed for the external signing mode.
An omitted addrnd selects deterministic signing with PK.seed. -/
def slhSignInternal (p : Params) (s : Suite) (msg sk : ByteArray)
    (addrnd : Option ByteArray) : Option ByteArray :=
  let skSeed := blockAt sk p.n 0
  let skPrf := blockAt sk p.n 1
  let pkSeed := blockAt sk p.n 2
  let pkRoot := blockAt sk p.n 3
  let optRand := addrnd.getD pkSeed
  if sk.size = 4 * p.n ∧ optRand.size = p.n then
    let r := s.prfMsg p skPrf optRand msg
    let parts := splitDigest p (s.hMsg p r pkSeed pkRoot msg)
    let pos : TreeAddress := ⟨0, parts.idxTree⟩
    let sigFors := forsSign p s parts.md skSeed pkSeed pos parts.idxLeaf
    let pkFors := forsPkFromSig p s sigFors parts.md pkSeed pos parts.idxLeaf
    let sigHt := htSign p s pkFors skSeed pkSeed parts.idxTree parts.idxLeaf
    some (r ++ sigFors ++ sigHt)
  else none

/-- Algorithm 20, including the public key length check from §3.1. -/
def slhVerifyInternal (p : Params) (s : Suite) (msg sig pk : ByteArray) : Bool :=
  if sig.size = p.sigBytes ∧ pk.size = 2 * p.n then
    let pkSeed := blockAt pk p.n 0
    let pkRoot := blockAt pk p.n 1
    let r := sig.extract 0 p.n
    let sigFors := sig.extract p.n (p.n + p.forsBytes)
    let sigHt := sig.extract (p.n + p.forsBytes) p.sigBytes
    let parts := splitDigest p (s.hMsg p r pkSeed pkRoot msg)
    let pos : TreeAddress := ⟨0, parts.idxTree⟩
    let pkFors := forsPkFromSig p s sigFors parts.md pkSeed pos parts.idxLeaf
    htVerify p s pkFors sigHt pkSeed parts.idxTree parts.idxLeaf pkRoot
  else false

end SLH
