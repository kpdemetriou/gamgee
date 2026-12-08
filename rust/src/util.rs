//! Byte/word conversion.

/// Loads the `8 * W` little-endian bytes of `bytes` starting at `at` into the `W` words of `words`.
pub fn load_le_at<const W: usize, const L: usize>(words: &mut [u64; W], bytes: &[u8; L], at: usize) {
    for i in 0..W {
        words[i] = 0;
    }
    for i in 0..8 * W {
        words[i / 8] |= (bytes[at + i] as u64) << (8 * (i % 8));
    }
}

/// Stores the little-endian encoding of the `W` words of `words` into the `8 * W` bytes of `bytes`
/// starting at `at`.
pub fn store_le_at<const W: usize, const L: usize>(bytes: &mut [u8; L], at: usize, words: &[u64; W]) {
    for i in 0..8 * W {
        bytes[at + i] = (words[i / 8] >> (8 * (i % 8))) as u8;
    }
}
