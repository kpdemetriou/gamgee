//! Arrays on the heap, for keys, ciphertexts and rows of secrets (hundreds of kilobytes to megabytes,
//! too large for the stack).

/// A heap array of `L` zero bytes, built without an `L`-byte value on the stack.
pub fn zeroed<const L: usize>() -> Box<[u8; L]> {
    filled::<u8, L>(0)
}

/// A heap array of `L` copies of `x`, built without the array on the stack.
pub fn filled<T: Clone, const L: usize>(x: T) -> Box<[T; L]> {
    match vec![x; L].into_boxed_slice().try_into() {
        Ok(b) => b,
        Err(_) => unreachable!(),
    }
}
