//! The named call sites of `core::hint::black_box` and of the wipes of secret buffers. Every
//! optimisation barrier on a secret mask and every wipe of a secret buffer in the crate goes through
//! one of these functions.
//!
//! A wipe is the `zeroize` crate's volatile fill of the buffer, which the compiler may not remove.

use zeroize::Zeroize;

/// Returns `x` unchanged, hidden from the optimiser so that it cannot reason about the value of a
/// mask and branch on it.
#[inline(always)]
pub fn barrier<T: Copy>(x: T) -> T {
    core::hint::black_box(x)
}

/// Overwrites a secret buffer with zeros in a way the compiler may not optimise out.
pub fn zeroize_u8<const L: usize>(buf: &mut [u8; L]) {
    buf.as_mut_slice().zeroize();
}

/// Overwrites a secret buffer with zeros in a way the compiler may not optimise out.
pub fn zeroize_u16<const L: usize>(buf: &mut [u16; L]) {
    buf.as_mut_slice().zeroize();
}

/// Overwrites a secret buffer with zeros in a way the compiler may not optimise out.
pub fn zeroize_u32<const L: usize>(buf: &mut [u32; L]) {
    buf.as_mut_slice().zeroize();
}

/// Overwrites a secret buffer with zeros in a way the compiler may not optimise out.
pub fn zeroize_u64<const L: usize>(buf: &mut [u64; L]) {
    buf.as_mut_slice().zeroize();
}

/// Overwrites a secret buffer with zeros in a way the compiler may not optimise out.
pub fn zeroize_i16<const L: usize>(buf: &mut [i16; L]) {
    buf.as_mut_slice().zeroize();
}

/// Overwrites secret rows with zeros in a way the compiler may not optimise out.
pub fn zeroize_rows_u32<const L: usize, const R: usize>(rows: &mut [[u32; L]; R]) {
    rows.as_flattened_mut().zeroize();
}

/// Overwrites secret rows with zeros in a way the compiler may not optimise out.
pub fn zeroize_rows_u64<const L: usize, const R: usize>(rows: &mut [[u64; L]; R]) {
    rows.as_flattened_mut().zeroize();
}
