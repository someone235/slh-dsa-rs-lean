import Correctness

/-! Fail if a public result depends on an unlisted axiom, including sorryAx.
The extracted external symbols are functions or types. Claims about their
behavior are explicit hypotheses of the theorems. -/

open Lean fast_slh

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound,
    ``backend.shake_for_each, ``parallel.sequential,
    ``backend.f, ``backend.h, ``backend.Stream, ``backend.Stream.new,
    ``backend.Stream.init, ``backend.Stream.update, ``backend.Stream.finish,
    ``backend.xof, ``backend.mac, ``backend.sha256, ``backend.sha512,
    ``frame.digest.sha224, ``frame.digest.sha256, ``frame.digest.sha384, ``frame.digest.sha512,
    ``frame.digest.sha512_224, ``frame.digest.sha512_256, ``frame.digest.sha3_224,
    ``frame.digest.sha3_256, ``frame.digest.sha3_384, ``frame.digest.sha3_512,
    ``frame.digest.shake128, ``frame.digest.shake256,
    ``parallel.run, ``parallel.map, ``parallel.pair, ``core.intrinsics.black_box,
    ``ArrayU8N.Insts.Quantaegis_coreZeroizeZeroize.zeroize]
  for decl in #[``Fast.keygen, ``Fast.sign_internal, ``Fast.sign_pure, ``Fast.sign_prehash,
                ``Fast.verify_internal, ``Fast.verify_pure, ``Fast.verify_prehash] do
    for ax in (← collectAxioms decl) do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
    logInfo m!"Checked {decl}"
