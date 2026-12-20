import SLH.External
import SLH.FORSLemmas
import SLH.HypertreeLemmas
import SLH.KeyLemmas

/-! Functional correctness at the byte API for every parameter set and hash provider. -/

namespace SLH
variable (p : Params) (s : Suite)

/-- Three successful n-byte draws produce the key pair in Figures 15 and 16. -/
theorem slhKeygen_success (skSeed skPrf pkSeed : ByteArray)
    (ha : skSeed.size = p.n) (hb : skPrf.size = p.n) (hc : pkSeed.size = p.n) :
    let pk := pkSeed ++ topRoot p s skSeed pkSeed
    slhKeygen p s (some skSeed) (some skPrf) (some pkSeed) = some (skSeed ++ skPrf ++ pk, pk) := by
  simp [slhKeygen, slhKeygenInternal, ha, hb, hc]

/-- Figure 17. Algorithm 20 parses the three fields emitted by Algorithm 19. -/
theorem signature_parts (r fors ht : ByteArray) (hr : r.size = p.n)
    (hf : fors.size = p.forsBytes) (hh : ht.size = p.d * p.xmssBytes) :
    let sig := r ++ fors ++ ht
    sig.size = p.sigBytes ∧ sig.extract 0 p.n = r ∧
    sig.extract p.n (p.n + p.forsBytes) = fors ∧
    sig.extract (p.n + p.forsBytes) p.sigBytes = ht := by
  have hrf : p.n + p.forsBytes = (r ++ fors).size := by simp [hr, hf]
  have hall : (r ++ fors).size + ht.size = p.sigBytes := by
    rw [← hrf, hh, p.sig_layout]
  refine ⟨ByteArray.size_append.trans hall, ?_, ?_, ByteArray.extract_append_eq_right hrf hall.symm⟩
  · rw [ByteArray.append_assoc, ByteArray.extract_append_eq_left hr.symm]
  · rw [hrf, ByteArray.extract_append_size_left,
      ByteArray.extract_append_eq_right hr.symm ByteArray.size_append]

theorem splitDigest_bounds (digest : ByteArray) :
    (splitDigest p digest).idxTree < 2 ^ (p.h - p.h') ∧
    (splitDigest p digest).idxLeaf < 2 ^ p.h' :=
  ⟨Nat.mod_lt _ (Nat.two_pow_pos _), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- For generated keys, deterministic signing and every valid hedged draw
produce a correctly sized signature accepted by internal verification. -/
theorem slhSignInternal_correct (skSeed skPrf pkSeed sk pk msg : ByteArray)
    (addrnd : Option ByteArray)
    (keys : slhKeygenInternal p s skSeed skPrf pkSeed = some (sk, pk))
    (draw : ∀ r, addrnd = some r → r.size = p.n) :
    ∃ sig, slhSignInternal p s msg sk addrnd = some sig ∧
      sig.size = p.sigBytes ∧ slhVerifyInternal p s msg sig pk = true := by
  simp [slhKeygenInternal] at keys
  obtain ⟨⟨ha, hb, hc⟩, rfl, rfl⟩ := keys
  have hd := size_topRoot p s skSeed pkSeed
  obtain ⟨h₀, h₁, h₂, h₃⟩ := blockAt_sk p.n skSeed skPrf pkSeed _ ha hb hc hd
  obtain ⟨hp₀, hp₁⟩ := blockAt_pk p.n pkSeed _ hc hd
  have rand : (addrnd.getD pkSeed).size = p.n := by
    cases addrnd with
    | none => exact hc
    | some r => exact draw r rfl
  simp only [slhSignInternal, h₀, h₁, h₂, h₃]
  rw [ite_eq_left ⟨by simp only [ByteArray.size_append, ha, hb, hc, hd]; omega, rand⟩]
  let r := s.prfMsg p skPrf (addrnd.getD pkSeed) msg
  let digest := s.hMsg p r pkSeed (topRoot p s skSeed pkSeed) msg
  let parts := splitDigest p digest
  let pos : TreeAddress := ⟨0, parts.idxTree⟩
  let fors := forsSign p s parts.md skSeed pkSeed pos parts.idxLeaf
  let pkFors := forsPkFromSig p s fors parts.md pkSeed pos parts.idxLeaf
  let ht := htSign p s pkFors skSeed pkSeed parts.idxTree parts.idxLeaf
  obtain ⟨len, parseR, parseFors, parseHt⟩ := signature_parts p r fors ht
    (by simp [r]) (by simp [fors]) (by simp [ht])
  refine ⟨r ++ fors ++ ht, rfl, len, ?_⟩
  have pkSize : (pkSeed ++ topRoot p s skSeed pkSeed).size = 2 * p.n := by
    rw [ByteArray.size_append, hc, hd, Nat.two_mul]
  rw [slhVerifyInternal, ite_eq_left ⟨len, pkSize⟩]
  simp only [hp₀, hp₁, parseR, parseFors, parseHt]
  obtain ⟨tree, leaf⟩ := splitDigest_bounds p digest
  exact htVerify_htSign p s pkFors skSeed pkSeed parts.idxTree parts.idxLeaf tree leaf

/-- The random input needed to complete external signing. -/
def Randomness.Valid (p : Params) : Randomness → Prop
  | .deterministic => True
  | .hedged r => r.size = p.n
  | .failure => False

/-- For these twelve choices, the §10.2 policy agrees with the digest length
threshold in footnote 18. The 11-byte DER identifier is excluded. -/
theorem Prehash.meetsStrength_iff (ph : Prehash) (msg : ByteArray) :
    ph.meetsStrength p = true ↔ 11 + 2 * p.n ≤ (ph.encode msg).size := by
  rw [Prehash.meetsStrength, decide_eq_true_eq]
  cases ph <;> simp only [Prehash.strengthBits, Prehash.encode, ByteArray.size_append,
    size_bytes] <;> cases p <;> decide

/-- Algorithms 21–25, for pure SLH-DSA and every HashSLH-DSA prehash.
Functional correctness is independent of the §10.2 strength policy. -/
theorem signFramed_correct (skSeed skPrf pkSeed : Option ByteArray)
    (sk pk msg ctx : ByteArray) (ph : Option Prehash) (rnd : Randomness)
    (keys : slhKeygen p s skSeed skPrf pkSeed = some (sk, pk))
    (context : ctx.size ≤ 255) (draw : rnd.Valid p) :
    ∃ sig, signFramed p s msg ctx ph sk rnd = some sig ∧
      sig.size = p.sigBytes ∧ verifyFramed p s msg sig ctx ph pk = true := by
  simp only [slhKeygen, bind, Option.bind_eq_some_iff] at keys
  obtain ⟨a, _, b, _, c, _, keys⟩ := keys
  have framed : ∃ m, frame p msg ctx ph = some m := by
    cases ph <;> simp [frame, Nat.not_lt.mpr context]
  obtain ⟨m, hm⟩ := framed
  cases rnd with
  | failure => exact False.elim draw
  | deterministic =>
    simpa only [signFramed, verifyFramed, hm, bind, Option.bind_some] using
      slhSignInternal_correct p s a b c sk pk m none keys (by simp)
  | hedged r =>
    have hr : ∀ x, some r = some x → x.size = p.n := by
      intro x eq
      cases eq
      exact draw
    simpa only [signFramed, verifyFramed, hm, bind, Option.bind_some] using
      slhSignInternal_correct p s a b c sk pk m (some r) keys hr

theorem reject_long_context (msg sig ctx sk pk : ByteArray) (ph : Option Prehash)
    (rnd : Randomness) (long : ctx.size > 255) :
    signFramed p s msg ctx ph sk rnd = none ∧ verifyFramed p s msg sig ctx ph pk = false := by
  cases rnd <;> simp [signFramed, verifyFramed, frame, long]

theorem reject_failed_draw (msg ctx sk : ByteArray) (ph : Option Prehash) :
    signFramed p s msg ctx ph sk .failure = none := by rfl

theorem reject_failed_keygen (a b c : Option ByteArray)
    (failed : a = none ∨ b = none ∨ c = none) : slhKeygen p s a b c = none := by
  rcases failed with rfl | rfl | rfl <;> simp [slhKeygen]

theorem reject_bad_signing_lengths (msg sk r : ByteArray)
    (bad : sk.size ≠ 4 * p.n ∨ r.size ≠ p.n) :
    slhSignInternal p s msg sk (some r) = none := by
  rcases bad with h | h <;> simp [slhSignInternal, h]

theorem reject_bad_lengths (msg sig pk : ByteArray)
    (bad : sig.size ≠ p.sigBytes ∨ pk.size ≠ 2 * p.n) :
    slhVerifyInternal p s msg sig pk = false := by
  rcases bad with h | h <;> simp [slhVerifyInternal, h]

end SLH
