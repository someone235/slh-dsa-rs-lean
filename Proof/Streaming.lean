import Hash

open Aeneas Aeneas.Std fast_slh

namespace Fast

/-- A streaming state denotes a digest function with a fixed prefix and
the node bytes seen so far. Initialization and finalization agree with
the one-shot primitive for exactly the same seed and address bytes. -/
structure Stream (suite : SLH.Suite) where
  absorbed : backend.Stream → (ByteArray → ByteArray) → ByteArray → Prop
  start : ∃ h, backend.Stream.new = .ok h
  beginHash : ∀ (p : SLH.Params) h (seed : Aeneas.Std.Array U8 (us p.n)) (a : Slice U8),
    a.length = (if sha2 suite then 22 else 32) →
    ∃ h', backend.Stream.init h seed a = .ok h' ∧
      absorbed h' (nodeDigest suite p true (arrayBytes seed) (sliceBytes a)) .empty
  update : ∀ h pre input (s : Slice U8), absorbed h pre input →
    ∃ h', backend.Stream.update h s = .ok h' ∧ absorbed h' pre (input ++ sliceBytes s)
  finalize : ∀ (n : Usize) h pre input, absorbed h pre input → (pre input).size = n.val →
    ∃ out h', backend.Stream.finish n h = .ok (out, h') ∧ arrayBytes out = pre input

namespace Stream
variable {suite : SLH.Suite} (st : Stream suite)

theorem push (h : backend.Stream) {pre : ByteArray → ByteArray} (input : ByteArray)
    {n : Usize} (node : Aeneas.Std.Array U8 n) (hh : st.absorbed h pre input) :
    ∃ h', backend.Stream.update h node.to_slice = .ok h' ∧
      st.absorbed h' pre (input ++ arrayBytes node) := by
  simpa only [sliceBytes_to_slice] using st.update h pre input node.to_slice hh

theorem init (p : SLH.Params) (h : backend.Stream) (seed : Aeneas.Std.Array U8 (us p.n))
    (a : address.Adrs) (pos : SLH.TreeAddress) (addr : SLH.Address)
    (ha : arrayBytes a.bytes = addr.encode pos) :
    ∃ h', hash.init_t_l (sha2 suite) h seed a = .ok h' ∧
      st.absorbed h' (suite.t p (arrayBytes seed) pos addr) .empty := by
  rw [← wide_eq]
  obtain ⟨b, hb, bv⟩ := compress_correct a.bytes pos addr ha
  cases suite with
  | shake u =>
    obtain ⟨out, he, hv⟩ := st.beginHash p h seed a.bytes.to_slice (by simp [sha2])
    rw [sliceBytes_to_slice, ha] at hv
    exact ⟨out, by simpa only [hash.init_t_l, sha2, Bool.false_eq_true, ↓reduceIte,
      address.Adrs.as_bytes, lift, bind_ok] using he, hv⟩
  | sha2 u v =>
    obtain ⟨out, he, hv⟩ := st.beginHash p h seed b.to_slice (by simp [sha2])
    rw [sliceBytes_to_slice, bv] at hv
    exact ⟨out, by simpa only [hash.init_t_l, sha2, ↓reduceIte,
      address.Adrs.as_bytes, lift, bind_ok, hb] using he, hv⟩

theorem finish (p : SLH.Params) (h : backend.Stream)
    {seed : ByteArray} {pos : SLH.TreeAddress} {addr : SLH.Address} (input : ByteArray)
    (hh : st.absorbed h (suite.t p seed pos addr) input) :
    ∃ out h', hash.finish_t_l (us p.n) h = .ok (out, h') ∧
      arrayBytes out = suite.t p seed pos addr input :=
  st.finalize (us p.n) h _ input hh (by simp)

end Stream
end Fast
