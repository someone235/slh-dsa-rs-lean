import SignXmss
import SignWrite
import Verify

open Aeneas Aeneas.Std fast_slh

namespace Fast

abbrev SK (p : SLH.Params) := Buffer (us (4 * p.n))

/-- Algorithm 18 for all twelve parameter sets, on fixed-size Rust arrays. -/
theorem keygen_internal_correct (p : SLH.Params) (suite : SLH.Suite) (hx : Hashes suite)
    (st : Stream suite) (wipe : WipeReturns) (secret prf seed : Node p)
    (pk : PK p) (sk : SK p) :
    ∃ newPk newSk,
      slhdsa.keygen_internal_into (sha2 suite) (us p.d) (us p.h') (us p.len) secret prf seed pk sk =
        .ok (newPk, newSk) ∧
      SLH.slhKeygenInternal p suite (arrayBytes secret) (arrayBytes prf) (arrayBytes seed) =
        some (arrayBytes newSk, arrayBytes newPk) := by
  let n2 := us (2 * p.n)
  let n3 := us (3 * p.n)
  let n4 := us (4 * p.n)
  have hn2 : n2.val = 2 * p.n := by cases p <;> rfl
  have hn3 : n3.val = 3 * p.n := by cases p <;> rfl
  have hn4 : n4.val = 4 * p.n := by cases p <;> rfl
  have hd : (us p.d - 1#usize : Result Usize) = .ok (us (p.d - 1)) :=
    usize_sub_eq _ _ _ (by cases p <;> rfl) (by cases p <;> decide)
  let layer := UScalar.cast .U32 (us (p.d - 1))
  let height := UScalar.cast .U32 (us p.h')
  have hlay : layer.val = p.d - 1 := by dsimp only [layer]; rw [UScalar.cast_val_eq]; cases p <;> rfl
  have hheight : height.val = p.h' := by dsimp only [height]; rw [UScalar.cast_val_eq, us_hp]; cases p <;> rfl
  obtain ⟨a, ha, az⟩ := zero_address_correct
  obtain ⟨b, hb, bb⟩ := set_layer_address_correct a layer
  have pos : (arrayBytes b.bytes).extract 0 16 = posBytes ⟨p.d - 1, 0⟩ := by
    rw [bb, hlay, az, ByteArray.extract_append]
    have tail : (SLH.toByte 0 32).extract 4 32 = SLH.toByte 0 12 ++ SLH.toByte 0 16 := by rfl
    rw [tail, show (SLH.toByte (p.d - 1) 4).size = 4 by simp, posBytes]
    have head : ∀ x, (SLH.toByte x 4).extract 0 16 = SLH.toByte x 4 := by
      intro x
      rw [← ByteArray.extract_zero_max_size (i := 16) (a := SLH.toByte x 4)]
      simp [ByteArray.extract_extract]
    rw [head]
    simp only [Nat.zero_sub, show 16 - 4 = 12 by decide]
    rw [ByteArray.extract_append_eq_left (by simp)]
  obtain ⟨root, hroot, broot⟩ := xmss_node_correct p suite hx st wipe secret seed b
    ⟨p.d - 1, 0⟩ pos 0#u32 height (by rw [hheight]; cases p <;> decide)
  rw [hheight] at broot
  change arrayBytes root = SLH.topRoot p suite (arrayBytes secret) (arrayBytes seed) at broot
  obtain ⟨part_p1, back_p1, mut_p1, len_p1, write_p1⟩ :=
    array_mut_to pk (us p.n)
      (by change (us p.n).val ≤ n2.val; rw [us_n p, hn2]; omega)
  have width_p1 : seed.to_slice.length = part_p1.length := by
    rw [len_p1, show seed.to_slice.length = p.n by simp, us_n p]
  have copy_p1 := copy_bytes part_p1 seed.to_slice width_p1.symm
  let p1 := back_p1 seed.to_slice
  have bytes_p1 := write_p1 seed.to_slice width_p1
  simp only [sliceBytes_to_slice, us_n] at bytes_p1
  obtain ⟨part_p2, back_p2, mut_p2, len_p2, write_p2⟩ :=
    array_mut p1 (us p.n) n2 (by rw [us_n, hn2]; omega)
      (Nat.le_refl _)
  have width_p2 : root.to_slice.length = part_p2.length := by
    rw [len_p2, show root.to_slice.length = p.n by simp, hn2, us_n p]
    omega
  have copy_p2 := copy_bytes part_p2 root.to_slice width_p2.symm
  let p2 := back_p2 root.to_slice
  have bytes_p2 := write_p2 root.to_slice width_p2
  simp only [sliceBytes_to_slice, hn2, us_n] at bytes_p2
  obtain ⟨part_s1, back_s1, mut_s1, len_s1, write_s1⟩ :=
    array_mut_to sk (us p.n)
      (by change (us p.n).val ≤ n4.val; rw [us_n p, hn4]; omega)
  have width_s1 : secret.to_slice.length = part_s1.length := by
    rw [len_s1, show secret.to_slice.length = p.n by simp, us_n p]
  have copy_s1 := copy_bytes part_s1 secret.to_slice width_s1.symm
  let s1 := back_s1 secret.to_slice
  have bytes_s1 := write_s1 secret.to_slice width_s1
  simp only [sliceBytes_to_slice, us_n] at bytes_s1
  obtain ⟨part_s2, back_s2, mut_s2, len_s2, write_s2⟩ :=
    array_mut s1 (us p.n) n2 (by rw [us_n, hn2]; omega)
      (by change n2.val ≤ n4.val; rw [hn2, hn4]; omega)
  have width_s2 : prf.to_slice.length = part_s2.length := by
    rw [len_s2, show prf.to_slice.length = p.n by simp, hn2, us_n p]
    omega
  have copy_s2 := copy_bytes part_s2 prf.to_slice width_s2.symm
  let s2 := back_s2 prf.to_slice
  have bytes_s2 := write_s2 prf.to_slice width_s2
  simp only [sliceBytes_to_slice, hn2, us_n] at bytes_s2
  obtain ⟨part_s3, back_s3, mut_s3, len_s3, write_s3⟩ :=
    array_mut s2 n2 n3 (by rw [hn2, hn3]; omega)
      (by change n3.val ≤ n4.val; rw [hn3, hn4]; omega)
  have width_s3 : seed.to_slice.length = part_s3.length := by
    rw [len_s3, show seed.to_slice.length = p.n by simp, hn3, hn2]
    omega
  have copy_s3 := copy_bytes part_s3 seed.to_slice width_s3.symm
  let s3 := back_s3 seed.to_slice
  have bytes_s3 := write_s3 seed.to_slice width_s3
  simp only [sliceBytes_to_slice, hn3, hn2] at bytes_s3
  obtain ⟨part_s4, back_s4, mut_s4, len_s4, write_s4⟩ :=
    array_mut s3 n3 n4 (by rw [hn3, hn4]; omega)
      (Nat.le_refl _)
  have width_s4 : root.to_slice.length = part_s4.length := by
    rw [len_s4, show root.to_slice.length = p.n by simp, hn4, hn3]
    omega
  have copy_s4 := copy_bytes part_s4 root.to_slice width_s4.symm
  let s4 := back_s4 root.to_slice
  have bytes_s4 := write_s4 root.to_slice width_s4
  simp only [sliceBytes_to_slice, hn4, hn3] at bytes_s4
  refine ⟨p2, s4, ?_, ?_⟩
  · dsimp only [layer, height] at hb hroot
    dsimp only [p1, s1, s2, s3] at mut_p2 mut_s2 mut_s3 mut_s4
    simp only [slhdsa.keygen_internal_into, lift, bind_ok, Aeneas.Std.uncurry, massert, ↓reduceIte, show us (2 * p.n) = n2 by rfl, show us (4 * p.n) = n4 by rfl,
      mul_eq 2#usize (us p.n) n2 (by simp [hn2]), wrap_mul_eq 2#usize (us p.n) n2 (by simp [hn2]),
      mul_eq 4#usize (us p.n) n4 (by simp [hn4]), wrap_mul_eq 4#usize (us p.n) n4 (by simp [hn4]),
      mul_eq 3#usize (us p.n) n3 (by simp [hn3]), ha, hd, hb, hroot, mut_p1, copy_p1,
      mut_p2, copy_p2, mut_s1, copy_s1, mut_s2, copy_s2, mut_s3, copy_s3, mut_s4, copy_s4]
    rfl
  · change arrayBytes p1 = _ at bytes_p1
    change arrayBytes p2 = _ at bytes_p2
    change arrayBytes s1 = _ at bytes_s1
    change arrayBytes s2 = _ at bytes_s2
    change arrayBytes s3 = _ at bytes_s3
    change arrayBytes s4 = _ at bytes_s4
    have pn : (us (2 * p.n)).val = 2 * p.n := hn2
    have sn : (us (4 * p.n)).val = 4 * p.n := hn4
    have pkBytes : arrayBytes p2 = arrayBytes seed ++ arrayBytes root := by
      rw [bytes_p2, pn, ByteArray.extract_same, ByteArray.append_empty, bytes_p1,
        ByteArray.extract_append_eq_left (by simp)]
    have skBytes : arrayBytes s4 = arrayBytes secret ++ arrayBytes prf ++ arrayBytes seed ++ arrayBytes root := by
      rw [bytes_s4, sn, ByteArray.extract_same, ByteArray.append_empty, bytes_s3,
        ByteArray.extract_append_eq_left (by
          simp only [ByteArray.size_append, ByteArray.size_extract, arrayBytes_size, us_n, sn]
          omega),
        bytes_s2, ByteArray.extract_append_eq_left (by
          simp only [ByteArray.size_append, ByteArray.size_extract, arrayBytes_size, us_n, sn]
          omega),
        bytes_s1, ByteArray.extract_append_eq_left (by simp)]
    rw [pkBytes, skBytes, broot]
    simp [SLH.slhKeygenInternal, ByteArray.append_assoc]

end Fast
