//! XOF and the domain-separated hash functions G, H, I, J
//! (as in HQC's reference implementation).

use super::params::{CIPHERTEXT_BYTES, G_OUTPUT_BYTES, K, PUBLIC_KEY_BYTES, SALT_BYTES, SEED_BYTES, SHARED_SECRET_BYTES};
use crate::ct;
use crate::hash::Hasher;

const G_DOMAIN: u8 = 0;
const H_DOMAIN: u8 = 1;
const I_DOMAIN: u8 = 2;
const J_DOMAIN: u8 = 3;
/// Domain byte of G's second SHA3-512 call, used when theta is longer than 32 bytes.
const G2_DOMAIN: u8 = 5;

/// SHAKE256 XOF seeded with `seed`, ready to read.
pub fn xof_init<H: Hasher>(seed: &[u8]) -> H::Xof {
    let input: [&[u8]; 1] = [seed];
    H::shake256(&input)
}

/// SHAKE256 XOF seeded with `seed || domain_separator`, ready to read.
pub fn xof_init_dom_sep<H: Hasher>(seed: &[u8], domain_separator: u8) -> H::Xof {
    let domain = [domain_separator];
    let input: [&[u8]; 2] = [seed, &domain];
    H::shake256(&input)
}

/// G = SHA3-512(H(ek) || m || salt || 0): yields K || theta. When theta is longer than 32 bytes, it
/// continues with the first THETA_BYTES - 32 bytes of SHA3-512(H(ek) || m || salt || 5).
pub fn hash_g<H: Hasher>(h_ek: &[u8; SEED_BYTES], m: &[u8; K], salt: &[u8; SALT_BYTES]) -> [u8; G_OUTPUT_BYTES] {
    let mut out = [0u8; G_OUTPUT_BYTES];
    let input: [&[u8]; 4] = [h_ek, m, salt, &[G_DOMAIN]];
    let mut first = H::sha3_512(&input);
    for i in 0..64 {
        out[i] = first[i];
    }
    ct::zeroize_u8(&mut first);
    if G_OUTPUT_BYTES > 64 {
        let input: [&[u8]; 4] = [h_ek, m, salt, &[G2_DOMAIN]];
        let mut second = H::sha3_512(&input);
        for i in 0..G_OUTPUT_BYTES - 64 {
            out[64 + i] = second[i];
        }
        ct::zeroize_u8(&mut second);
    }
    out
}

const _: () = assert!(G_OUTPUT_BYTES >= 64 && G_OUTPUT_BYTES <= 128 && SHARED_SECRET_BYTES == 32);

/// H = SHA3-256(ek || 1).
pub fn hash_h<H: Hasher>(ek: &[u8; PUBLIC_KEY_BYTES]) -> [u8; 32] {
    let input: [&[u8]; 2] = [ek, &[H_DOMAIN]];
    H::sha3_256(&input)
}

/// I = SHA3-512(seed || 2): yields seed_dk || seed_ek.
pub fn hash_i<H: Hasher>(seed: &[u8; SEED_BYTES]) -> [u8; 64] {
    let input: [&[u8]; 2] = [seed, &[I_DOMAIN]];
    H::sha3_512(&input)
}

/// J = SHA3-256(H(ek) || sigma || u || v || salt || 3). The ciphertext bytes are
/// exactly u || v || salt.
pub fn hash_j<H: Hasher>(h_ek: &[u8; SEED_BYTES], sigma: &[u8; K], c_kem: &[u8; CIPHERTEXT_BYTES]) -> [u8; 32] {
    let input: [&[u8]; 4] = [h_ek, sigma, c_kem, &[J_DOMAIN]];
    H::sha3_256(&input)
}
