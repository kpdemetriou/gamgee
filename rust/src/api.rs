//! What the public interface of every parameter set shares: the length error of `from_bytes` and the
//! constant-time byte comparison behind the equality of the typed values.

use core::fmt;

use crate::ct;

/// A byte string of the wrong length was given to a `from_bytes` constructor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LengthError {
    /// The length the type requires, in bytes.
    pub expected: usize,
    /// The length that was given, in bytes.
    pub actual: usize,
}

impl fmt::Display for LengthError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "expected {} bytes, got {}", self.expected, self.actual)
    }
}

impl core::error::Error for LengthError {}

/// Checks that `bytes` has `expected` bytes.
pub(crate) fn check_length(bytes: &[u8], expected: usize) -> Result<(), LengthError> {
    if bytes.len() == expected {
        Ok(())
    } else {
        Err(LengthError { expected, actual: bytes.len() })
    }
}

/// Equality of two byte strings of the same length, in time independent of their contents.
pub(crate) fn ct_eq<const L: usize>(a: &[u8; L], b: &[u8; L]) -> bool {
    let mut diff = 0u8;
    for i in 0..L {
        diff |= a[i] ^ b[i];
    }
    ct::barrier(diff) == 0
}
