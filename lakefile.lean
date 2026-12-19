import Lake
open System Lake DSL

package «slh-dsa»

@[default_target]
lean_lib SLH

-- Only the vector runner needs the system C compiler and OpenSSL.
lean_lib Tests.Hashes

input_file hashes.c where
  path := "Tests" / "hashes.c"
  text := true

target hashes.o pkg : FilePath := do
  let includes := #["-I", (← getLeanIncludeDir).toString]
  buildO (pkg.buildDir / "Tests" / "hashes.o") (← hashes.c.fetch)
    includes #["-O2", "-fPIC"] "cc" getLeanTrace

lean_exe acvp where
  root := `Tests.ACVP
  moreLinkObjs := #[hashes.o]
  moreLinkArgs := #["-lcrypto"]
