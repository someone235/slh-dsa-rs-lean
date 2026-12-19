/-! Trusted providers for the ACVP executable. All output lengths are in bytes. -/
namespace Tests

@[extern "slh_test_shake"]
private opaque shake (use256 : Bool) (n : @& Nat) (input : @& ByteArray) : ByteArray

@[extern "slh_test_sha2"]
private opaque sha2 (use512 : Bool) (input : @& ByteArray) : ByteArray

private def checked (n : Nat) (output : ByteArray) : Vector UInt8 n :=
  if h : output.data.size = n then ⟨output.data, h⟩
  else panic! "unexpected OpenSSL output length"

def shake128 (n : Nat) (input : ByteArray) : Vector UInt8 n :=
  checked n (shake false n input)

def shake256 (n : Nat) (input : ByteArray) : Vector UInt8 n :=
  checked n (shake true n input)

def sha256 (input : ByteArray) : Vector UInt8 32 :=
  checked 32 (sha2 false input)

def sha512 (input : ByteArray) : Vector UInt8 64 :=
  checked 64 (sha2 true input)

end Tests
