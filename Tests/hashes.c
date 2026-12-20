// Test-only bindings. All Lean object arguments are borrowed.
#include <lean/lean.h>
#include <openssl/evp.h>
#include <openssl/sha.h>

lean_obj_res slh_test_shake(uint8_t use256, b_lean_obj_arg n, b_lean_obj_arg input) {
    if (!lean_is_scalar(n))
        lean_internal_panic("SHAKE output length too large");
    size_t len = lean_unbox(n);
    lean_object *output = lean_alloc_sarray(1, len, len);
    const EVP_MD *md = use256 ? EVP_shake256() : EVP_shake128();
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    int ok = ctx && EVP_DigestInit_ex(ctx, md, NULL) == 1
                 && EVP_DigestUpdate(ctx, lean_sarray_cptr(input), lean_sarray_size(input)) == 1
                 && EVP_DigestFinalXOF(ctx, lean_sarray_cptr(output), len) == 1;
    EVP_MD_CTX_free(ctx);
    if (!ok)
        lean_internal_panic("OpenSSL SHAKE failed");
    return output;
}

lean_obj_res slh_test_sha2(uint8_t use512, b_lean_obj_arg input) {
    size_t len = use512 ? SHA512_DIGEST_LENGTH : SHA256_DIGEST_LENGTH;
    lean_object *output = lean_alloc_sarray(1, len, len);
    const uint8_t *data = lean_sarray_cptr(input);
    size_t size = lean_sarray_size(input);
    uint8_t *dst = lean_sarray_cptr(output);
    if (!(use512 ? SHA512(data, size, dst) : SHA256(data, size, dst)))
        lean_internal_panic("OpenSSL SHA-2 failed");
    return output;
}

lean_obj_res slh_test_digest(b_lean_obj_arg name, b_lean_obj_arg input) {
    const EVP_MD *md = EVP_get_digestbyname(lean_string_cstr(name));
    if (!md || EVP_MD_size(md) <= 0)
        lean_internal_panic("OpenSSL prehash unavailable");
    size_t len = EVP_MD_size(md);
    lean_object *output = lean_alloc_sarray(1, len, len);
    unsigned int written;
    if (EVP_Digest(lean_sarray_cptr(input), lean_sarray_size(input),
                   lean_sarray_cptr(output), &written, md, NULL) != 1 || written != len)
        lean_internal_panic("OpenSSL prehash failed");
    return output;
}
