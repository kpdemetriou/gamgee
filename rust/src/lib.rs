//! Gamgee: a code-based key encapsulation mechanism derived from HQC, with a random public matrix in
//! place of HQC's quasi-cyclic structure (the specification is `docs/spec.md`).
//!
//! Three parameter sets, one module each: [`gamgee128`], [`gamgee192`] and [`gamgee256`]. Each has
//! `keygen` and `encaps`, which draw their randomness from a caller-supplied cryptographic random
//! number generator (`rand_core::CryptoRng`), `decaps`, the types `EncapsulationKey`,
//! `DecapsulationKey`, `Ciphertext` and `SharedSecret`, and the byte lengths of keys, ciphertexts and
//! shared secrets. The cargo feature `hazmat` adds the deterministic `keygen_derand` and
//! `encaps_derand`, for tests, known-answer tests and proofs only.
//!
//! The code that touches secrets is constant time at the source level: no branch and no memory
//! address depends on secret data. Compiled code is not verified.
#![forbid(unsafe_code)]

mod api;
mod ct;
mod hash;
mod heap;
mod keccak;
#[cfg(test)]
mod rs_tables;
mod util;

pub mod gamgee128;
pub mod gamgee192;
pub mod gamgee256;

pub use api::LengthError;
