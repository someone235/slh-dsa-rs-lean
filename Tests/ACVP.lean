import Lean.Data.Json
import SLH
import Tests.Hashes

/-! One JSON record per ACVP test, including group metadata supplied by Tests/acvp.py. -/

open SLH
open Lean (Json)

private def hexField (test : Json) (key : String) : Except String ByteArray := do
  let hex ← test.getObjValAs? String key
  let parser : Std.Internal.Parsec.String.Parser ByteArray := do
    let mut result := ByteArray.emptyWithCapacity (hex.length / 2)
    for _ in [:hex.length / 2] do
      let high ← Json.Parser.hexChar
      let low ← Json.Parser.hexChar
      result := result.push (16 * high + low).toUInt8
    Std.Internal.Parsec.eof
    return result
  parser.run hex

private def parameterSet (name : String) : Except String (Params × Suite) := do
  let ["SLH", "DSA", hash, size] := name.splitOn "-" | throw s!"invalid parameter set {name}"
  let p : Params ← match size with
    | "128f" => pure .p128f
    | "128s" => pure .p128s
    | "192f" => pure .p192f
    | "192s" => pure .p192s
    | "256f" => pure .p256f
    | "256s" => pure .p256s
    | _ => throw s!"unknown parameters {size}"
  match hash with
  | "SHAKE" => return (p, .shake Tests.shake256)
  | "SHA2" => return (p, .sha2 Tests.sha256 Tests.sha512)
  | _ => throw s!"unknown hash suite {hash}"

private def prehash (test : Json) : Except String (Option Prehash) := do
  match ← test.getObjValAs? String "hashAlg" with
  | "none" => return none
  | "SHA2-224" => return some (.sha224 Tests.sha224)
  | "SHA2-256" => return some (.sha256 Tests.sha256)
  | "SHA2-384" => return some (.sha384 Tests.sha384)
  | "SHA2-512" => return some (.sha512 Tests.sha512)
  | "SHA2-512/224" => return some (.sha512_224 Tests.sha512_224)
  | "SHA2-512/256" => return some (.sha512_256 Tests.sha512_256)
  | "SHA3-224" => return some (.sha3_224 Tests.sha3_224)
  | "SHA3-256" => return some (.sha3_256 Tests.sha3_256)
  | "SHA3-384" => return some (.sha3_384 Tests.sha3_384)
  | "SHA3-512" => return some (.sha3_512 Tests.sha3_512)
  | "SHAKE-128" => return some (.shake128 Tests.shake128)
  | "SHAKE-256" => return some (.shake256 Tests.shake256)
  | name => throw s!"unsupported prehash {name}"

private def checkCase (test : Json) (params mode : String) : Except String Unit := do
  let (p, s) ← parameterSet params
  let pk ← hexField test "pk"
  if mode == "keyGen" then
    let keys := slhKeygenInternal p s (← hexField test "skSeed") (← hexField test "skPrf")
      (← hexField test "pkSeed")
    unless keys == some (← hexField test "sk", pk) do throw "key pair mismatch"
    return

  let msg ← hexField test "message"
  let sig ← hexField test "signature"
  let internal := (← test.getObjValAs? String "signatureInterface") == "internal"
  let ctx ← if internal then pure ByteArray.empty else hexField test "context"
  let ph ← prehash test
  if mode == "sigGen" then
    let sk ← hexField test "sk"
    let addrnd ← if ← test.getObjValAs? Bool "deterministic" then pure none
      else some <$> hexField test "additionalRandomness"
    let rnd := (addrnd.map Randomness.hedged).getD .deterministic
    let result := if internal then slhSignInternal p s msg sk addrnd
      else match ph with
        | none => slhSign p s msg ctx sk rnd
        | some h => hashSlhSign p s msg ctx h sk rnd
    unless result == some sig do throw "signature mismatch"

  -- Also verify the known-good sigGen signatures. Many prehash sigVer cases are negative.
  let expected ← if mode == "sigGen" then pure true else test.getObjValAs? Bool "testPassed"
  let valid := if internal then slhVerifyInternal p s msg sig pk
    else match ph with
      | none => slhVerify p s msg sig ctx pk
      | some h => hashSlhVerify p s msg sig ctx h pk
  unless valid == expected do throw s!"expected verification result {expected}"

def main : IO Unit := do
  let input ← IO.getStdin
  let mut count := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let test ← IO.ofExcept (Json.parse line)
    let params ← IO.ofExcept (test.getObjValAs? String "parameterSet")
    let mode ← IO.ofExcept (test.getObjValAs? String "mode")
    let id ← IO.ofExcept (test.getObjValAs? Nat "tcId")
    if let .error reason := checkCase test params mode then
      throw <| IO.userError s!"{params} {mode} tcId {id} — {reason}"
    count := count + 1
  if count == 0 then throw <| IO.userError "No vectors supplied. Run python3 Tests/acvp.py"
  IO.println count
