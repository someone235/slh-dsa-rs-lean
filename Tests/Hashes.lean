/-! Trusted providers for the ACVP executable. All output lengths are in bytes. -/
namespace Tests

@[extern "slh_test_shake"]
private opaque shake (use256 : Bool) (n : @& Nat) (input : @& ByteArray) : ByteArray

@[extern "slh_test_sha2"]
private opaque sha2 (use512 : Bool) (input : @& ByteArray) : ByteArray

@[extern "slh_test_digest"]
private opaque digest (name : @& String) (input : @& ByteArray) : ByteArray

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

-- These fixed-length hashes are used only for prehashing the message.
def sha224 (input : ByteArray) : Vector UInt8 28 :=
  checked 28 (digest "SHA224" input)

def sha384 (input : ByteArray) : Vector UInt8 48 :=
  checked 48 (digest "SHA384" input)

def sha512_224 (input : ByteArray) : Vector UInt8 28 :=
  checked 28 (digest "SHA512-224" input)

def sha512_256 (input : ByteArray) : Vector UInt8 32 :=
  checked 32 (digest "SHA512-256" input)

def sha3_224 (input : ByteArray) : Vector UInt8 28 :=
  checked 28 (digest "SHA3-224" input)

def sha3_256 (input : ByteArray) : Vector UInt8 32 :=
  checked 32 (digest "SHA3-256" input)

def sha3_384 (input : ByteArray) : Vector UInt8 48 :=
  checked 48 (digest "SHA3-384" input)

def sha3_512 (input : ByteArray) : Vector UInt8 64 :=
  checked 64 (digest "SHA3-512" input)

end Tests
