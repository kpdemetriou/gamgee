//! The implicit-rejection key K_bar = J(H(ek), sigma, ct), recomputed from its definition with the
//! `sha3` crate (spec sections 3 and 9):
//!
//! - sigma is bytes 32 .. 32 + k of SHAKE256(sk || k);
//! - H(ek) = SHA3-256(ek || 1);
//! - J = SHA3-256(H(ek) || sigma || ct || 3).

use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Digest;

pub fn rejection_key(ek: &[u8], sk: &[u8], ct: &[u8], k: usize) -> [u8; 32] {
    let mut xof = sha3::Shake256::default();
    Update::update(&mut xof, sk);
    Update::update(&mut xof, &[k as u8]);
    let mut stream = vec![0u8; 32 + k];
    xof.finalize_xof().read(&mut stream);
    let sigma = &stream[32..];

    let mut h = sha3::Sha3_256::new();
    Digest::update(&mut h, ek);
    Digest::update(&mut h, [1u8]);
    let h_ek = h.finalize();

    let mut j = sha3::Sha3_256::new();
    Digest::update(&mut j, h_ek);
    Digest::update(&mut j, sigma);
    Digest::update(&mut j, ct);
    Digest::update(&mut j, [3u8]);
    j.finalize().into()
}
