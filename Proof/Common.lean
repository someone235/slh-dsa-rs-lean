import Model
import SLH

open Aeneas Aeneas.Std fast_slh

namespace Fast

def sha2 : SLH.Suite → Bool
  | .shake _ => false
  | .sha2 .. => true

def sliceBytes (ctx : Slice U8) : ByteArray :=
  ⟨(ctx.val.map (fun b => UInt8.ofBitVec b.bv)).toArray⟩

def arrayBytes {n : Usize} (a : Aeneas.Std.Array U8 n) : ByteArray :=
  ⟨(a.val.map (fun b => UInt8.ofBitVec b.bv)).toArray⟩

@[simp] theorem sliceBytes_size (s : Slice U8) : (sliceBytes s).size = s.length := by
  simp [sliceBytes, ByteArray.size]

@[simp] theorem arrayBytes_size {n : Usize} (a : Aeneas.Std.Array U8 n) :
    (arrayBytes a).size = n.val := by
  simp [arrayBytes, ByteArray.size]

@[simp] theorem sliceBytes_to_slice {n : Usize} (a : Aeneas.Std.Array U8 n) :
    sliceBytes (Array.to_slice a) = arrayBytes a := by
  simp [sliceBytes, arrayBytes]

end Fast
