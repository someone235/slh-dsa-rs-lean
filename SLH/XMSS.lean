import SLH.WOTS

/-! FIPS 205 §6. All authentication paths are ordered from leaf to root. -/

namespace SLH

/-- Algorithm 9. Height zero denotes a WOTS+ public key. -/
def xmssNode (p : Params) (s : Suite) (skSeed : ByteArray) (i z : Nat)
    (pkSeed : ByteArray) (pos : TreeAddress) : ByteArray :=
  match z with
  | 0 => wotsPkGen p s skSeed pkSeed pos i
  | j + 1 =>
    let left := xmssNode p s skSeed (2 * i) j pkSeed pos
    let right := xmssNode p s skSeed (2 * i + 1) j pkSeed pos
    s.h p pkSeed pos (.tree (j + 1) i) left right

/-- Algorithm 10. -/
def xmssSign (p : Params) (s : Suite) (msg skSeed : ByteArray) (idx : Nat)
    (pkSeed : ByteArray) (pos : TreeAddress) : ByteArray :=
  let auth := concatBlocks p.h' fun j =>
    let sibling := (idx >>> j.val) ^^^ 1
    xmssNode p s skSeed sibling j.val pkSeed pos
  wotsSign p s msg skSeed pkSeed pos idx ++ auth

/-- Algorithm 11, lines 7–19, and Algorithm 17, lines 8–19.
The index is global within the forest for FORS. At each level its low bit
determines the order of the children, then division by two gives the parent. -/
def rootFromAuth (p : Params) (s : Suite) (pkSeed : ByteArray) (pos : TreeAddress)
    (address : Nat → Nat → Address) (idx height : Nat) (leaf auth : ByteArray) : ByteArray :=
  match height with
  | 0 => leaf
  | j + 1 =>
    let node := rootFromAuth p s pkSeed pos address idx j leaf auth
    let index := idx >>> j
    let sibling := blockAt auth p.n j
    let parent := address (j + 1) (index / 2)
    if index % 2 = 0 then s.h p pkSeed pos parent node sibling
    else s.h p pkSeed pos parent sibling node

/-- Algorithm 11. -/
def xmssPkFromSig (p : Params) (s : Suite) (idx : Nat) (sig msg pkSeed : ByteArray)
    (pos : TreeAddress) : ByteArray :=
  let wotsSig := sig.extract 0 p.wotsBytes
  let auth := sig.extract p.wotsBytes p.xmssBytes
  let leaf := wotsPkFromSig p s wotsSig msg pkSeed pos idx
  rootFromAuth p s pkSeed pos .tree idx p.h' leaf auth

end SLH
