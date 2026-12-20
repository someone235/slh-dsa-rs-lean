import SignWrite

open Aeneas Aeneas.Std fast_slh

namespace Fast

theorem wots_prf_address (a : address.Adrs) (pos : SLH.TreeAddress) (idx : U32)
    (ha : arrayBytes a.bytes = (SLH.Address.wotsHash idx.val 0 0).encode pos) :
    ∃ kp b c, a.get_key_pair_address = .ok kp ∧
      a.set_type_and_clear address.WOTS_PRF = .ok b ∧ b.set_key_pair_address kp = .ok c ∧
      arrayBytes c.bytes = (SLH.Address.wotsPrf idx.val 0).encode pos := by
  obtain ⟨kp, hk, kv⟩ := get_key_pair_address_correct a
  obtain ⟨b, hb, bv⟩ := set_type_and_clear_correct a address.WOTS_PRF
  obtain ⟨c, hc, cv⟩ := set_key_pair_address_correct b kp
  refine ⟨kp, b, c, hk, hb, hc, ?_⟩
  rw [cv, bv, ByteArray.extract_append_eq_left (by simp)]
  have tail (u : ByteArray) (hu : u.size = 20) :
      (u ++ SLH.toByte 0 12).extract 24 32 = SLH.toByte 0 4 ++ SLH.toByte 0 4 :=
    ByteArray.extract_append_size_add' (k := 20) (i := 4) (j := 12) hu.symm
  rw [tail _ (by simp), kv, ha]
  simp only [SLH.Address.encode, SLH.Address.words]
  have field (u v : ByteArray) (hu : u.size = 20) :
      (u ++ (SLH.toByte idx.val 4 ++ v)).extract 20 24 = SLH.toByte idx.val 4 := by
    calc
      _ = (SLH.toByte idx.val 4 ++ v).extract 0 4 :=
          ByteArray.extract_append_size_add' (k := 20) (i := 0) (j := 4) hu.symm
      _ = _ := ByteArray.extract_append_eq_left (by simp)
  rw [ByteArray.append_assoc (b := SLH.toByte 0 4) (c := SLH.toByte 0 4),
    ByteArray.append_assoc (b := SLH.toByte idx.val 4), field _ _ (by simp),
    ByteArray.append_assoc (b := SLH.toByte 0 4), ByteArray.extract_append_eq_left (by simp),
    address.WOTS_PRF, ← ByteArray.append_assoc]
  rfl

theorem prf_chain_address (a : address.Adrs) (pos : SLH.TreeAddress)
    (kp c : Nat) (j : U32) (ha : arrayBytes a.bytes = (SLH.Address.wotsPrf kp c).encode pos) :
    ∃ b, a.set_chain_address j = .ok b ∧
      arrayBytes b.bytes = (SLH.Address.wotsPrf kp j.val).encode pos := by
  obtain ⟨b, hb, bv⟩ := set_chain_address_correct a j
  refine ⟨b, hb, ?_⟩
  simp only [bv, ha, SLH.Address.encode, SLH.Address.words]
  rw [ByteArray.extract_append_eq_right (i := 28) (by simp) (by simp), ByteArray.append_assoc
    (b := SLH.toByte c 4), ByteArray.extract_append_eq_left (by simp)]

def chainAt (p : SLH.Params) (suite : SLH.Suite) (secret seed : Node p)
    (pos : SLH.TreeAddress) (kp index steps : Nat) : ByteArray :=
  let sk := suite.prf p (arrayBytes seed) (arrayBytes secret) pos (.wotsPrf kp index)
  SLH.chain p suite sk 0 steps (arrayBytes seed) pos kp index

abbrev BatchNodes (p : SLH.Params) := Aeneas.Std.Array (Node p) (us p.len)

/-- The first batch computes the PRF at the WOTS_PRF address of each chain. -/
theorem batch_prfs (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (shake : sha2 suite = false) (secret seed : Node p) (pos : SLH.TreeAddress) (kp : Nat)
    (sk : address.Adrs) (hs : arrayBytes sk.bytes = (SLH.Address.wotsPrf kp 0).encode pos) :
    ∃ out, wots.batch_prf (us p.len) secret seed sk = .ok out ∧
      ∀ i (hi : i < out.val.length), arrayBytes out.val[i] =
        chainAt p suite secret seed pos kp i 0 := by
  unfold wots.batch_prf
  apply hx.batch p shake (Or.inl rfl)
    (P := fun i bytes => bytes = chainAt p suite secret seed pos kp i 0)
  intro i hi
  have bound : i.val < p.len := by simpa using hi
  have cap : p.len ≤ 67 := by cases p <;> decide
  obtain ⟨b, hb, bv⟩ := prf_chain_address sk pos kp 0 (UScalar.cast .U32 i) hs
  rw [cast32 i (by omega)] at bv
  refine ⟨some (b.bytes, secret, Aeneas.Std.Array.empty U8), ?_, ?_⟩
  · simp only [
      wots.batch_prf.closure.Insts.CoreOpsFunctionFnPairUsizeArrayU8NOptionTupleArrayU832ArrayU8NArrayU80.call,
      uncurry_apply_pair, lift, bind_ok, hb, address.Adrs.as_bytes]
  · cases suite with
    | sha2 => contradiction
    | shake xof =>
      simp only [batchDigest, nodeDigest, bv, chainAt, SLH.chain, SLH.Suite.prf, SLH.Suite.f,
        show arrayBytes (Aeneas.Std.Array.empty U8) = ByteArray.empty by rfl,
        ByteArray.append_empty]

end Fast
