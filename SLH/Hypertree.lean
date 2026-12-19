import SLH.XMSS

/-! FIPS 205 §7. The loops recurse on the number of layers above the current
XMSS tree. Its parent leaf is given by the low h′ bits of its tree address. -/

namespace SLH

def htSignLayers (p : Params) (s : Suite) (msg skSeed pkSeed : ByteArray)
    (pos : TreeAddress) (leaf above : Nat) : ByteArray :=
  let part := xmssSign p s msg skSeed leaf pkSeed pos
  match above with
  | 0 => part
  | j + 1 =>
    let root := xmssPkFromSig p s leaf part msg pkSeed pos
    let parent := ⟨pos.layer + 1, pos.tree >>> p.h'⟩
    let nextLeaf := pos.tree % (2 ^ p.h')
    part ++ htSignLayers p s root skSeed pkSeed parent nextLeaf j

/-- Algorithm 12. Each layer signs the root recovered from the preceding signature. -/
def htSign (p : Params) (s : Suite) (msg skSeed pkSeed : ByteArray)
    (idxTree idxLeaf : Nat) : ByteArray :=
  htSignLayers p s msg skSeed pkSeed ⟨0, idxTree⟩ idxLeaf (p.d - 1)

def htRoot (p : Params) (s : Suite) (msg sig pkSeed : ByteArray)
    (pos : TreeAddress) (leaf above : Nat) : ByteArray :=
  let part := sig.extract 0 p.xmssBytes
  let node := xmssPkFromSig p s leaf part msg pkSeed pos
  match above with
  | 0 => node
  | j + 1 =>
    let parent := ⟨pos.layer + 1, pos.tree >>> p.h'⟩
    let nextLeaf := pos.tree % (2 ^ p.h')
    htRoot p s node (sig.extract p.xmssBytes sig.size) pkSeed parent nextLeaf j

/-- Algorithm 13. Consume one fixed-width XMSS signature at each layer. -/
def htVerify (p : Params) (s : Suite) (msg sig pkSeed : ByteArray)
    (idxTree idxLeaf : Nat) (pkRoot : ByteArray) : Bool :=
  htRoot p s msg sig pkSeed ⟨0, idxTree⟩ idxLeaf (p.d - 1) == pkRoot

end SLH
