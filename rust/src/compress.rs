//! FIPS 205 Table 3. Keep the low bytes of the layer, tree and type
//! fields, followed by the last three words of the full address.

#[inline]
pub(crate) fn compress(input: &[u8; 32]) -> [u8; 22] {
    [
        input[3], input[8], input[9], input[10], input[11], input[12], input[13], input[14],
        input[15], input[19], input[20], input[21], input[22], input[23], input[24], input[25],
        input[26], input[27], input[28], input[29], input[30], input[31],
    ]
}
