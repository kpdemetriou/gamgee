//! The hash functions behind one boundary: SHAKE256 as an extendable-output function, SHA3-256 and
//! SHA3-512. Every function that hashes takes an implementation as a static type parameter
//! `H: Hasher`; the crate's implementation, on the RustCrypto `sha3` crate, is `keccak::Sha3`.
//! Inputs are lists of byte strings, hashed as their concatenation.

/// SHAKE256, SHA3-256 and SHA3-512.
pub trait Hasher {
    /// A SHAKE256 output stream.
    type Xof;
    /// The output stream of SHAKE256 on the concatenation of `input`, positioned at its first byte.
    fn shake256(input: &[&[u8]]) -> Self::Xof;
    /// Fills `out` with the next `out.len()` bytes of the stream.
    fn read(xof: &mut Self::Xof, out: &mut [u8]);
    /// SHA3-256 of the concatenation of `input`.
    fn sha3_256(input: &[&[u8]]) -> [u8; 32];
    /// SHA3-512 of the concatenation of `input`.
    fn sha3_512(input: &[&[u8]]) -> [u8; 64];
}
