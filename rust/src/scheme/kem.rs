//! HQC's salted Fujisaki-Okamoto transform with implicit rejection (spec section 9)
//! over Gamgee's PKE. Included by each parameter set next to its `params`. The three entry points are
//! deterministic: all randomness is an argument.

use super::gamgee::{pke_decrypt, pke_encrypt, pke_keygen};
use super::params::{
    CIPHERTEXT_BYTES, K, PUBLIC_KEY_BYTES, SALT_BYTES, SECRET_KEY_BYTES, SEED_BYTES, SHARED_SECRET_BYTES, THETA_BYTES,
};
use super::symmetric::{hash_g, hash_h, hash_j, xof_init_dom_sep};
use super::vector::compare;
use crate::hash::Hasher;
use crate::{ct, heap};

/// Offset of the salt in the ciphertext.
const SALT_AT: usize = CIPHERTEXT_BYTES - SALT_BYTES;

/// Derives a keypair from the 32-byte master seed `seed_kem`. The KEM seed
/// stream's domain byte is k. Returns (ek, dk) with dk = seed_kem.
pub fn keygen<H: Hasher>(seed_kem: &[u8; SEED_BYTES]) -> (Box<[u8; PUBLIC_KEY_BYTES]>, [u8; SECRET_KEY_BYTES]) {
    let mut seed_pke = [0u8; SEED_BYTES];
    let mut xof = xof_init_dom_sep::<H>(seed_kem, K as u8);
    H::read(&mut xof, &mut seed_pke);

    let mut ek = heap::zeroed::<PUBLIC_KEY_BYTES>();
    let mut dk_pke = pke_keygen::<H>(&seed_pke, &mut ek);
    ct::zeroize_u8(&mut seed_pke);
    ct::zeroize_u8(&mut dk_pke);
    (ek, *seed_kem)
}

/// Encapsulates under `ek` with caller-supplied `m` and `salt`. Returns
/// (K, ct) with ct = U || V || salt.
pub fn encaps_derand<H: Hasher>(
    ek: &[u8; PUBLIC_KEY_BYTES],
    m: &[u8; K],
    salt: &[u8; SALT_BYTES],
) -> ([u8; SHARED_SECRET_BYTES], Box<[u8; CIPHERTEXT_BYTES]>) {
    let h_ek = hash_h::<H>(ek);
    let mut k_theta = hash_g::<H>(&h_ek, m, salt);
    let mut theta = [0u8; THETA_BYTES];
    for i in 0..THETA_BYTES {
        theta[i] = k_theta[SHARED_SECRET_BYTES + i];
    }
    let mut c = heap::zeroed::<CIPHERTEXT_BYTES>();
    pke_encrypt::<H>(ek, m, &theta, &mut c);
    for i in 0..SALT_BYTES {
        c[SALT_AT + i] = salt[i];
    }

    let mut k = [0u8; SHARED_SECRET_BYTES];
    for i in 0..SHARED_SECRET_BYTES {
        k[i] = k_theta[i];
    }
    ct::zeroize_u8(&mut k_theta);
    ct::zeroize_u8(&mut theta);
    (k, c)
}

/// Decapsulates `c_kem` with `dk`; on an invalid ciphertext returns the implicit-rejection key
/// J(H(ek), sigma, c_kem), with sigma of k bytes. Constant time at the source level: both
/// keys are always computed and selected by a mask.
pub fn decaps<H: Hasher>(dk: &[u8; SECRET_KEY_BYTES], c_kem: &[u8; CIPHERTEXT_BYTES]) -> [u8; SHARED_SECRET_BYTES] {
    let mut seed_pke = [0u8; SEED_BYTES];
    let mut sigma = [0u8; K];
    let mut xof = xof_init_dom_sep::<H>(dk, K as u8);
    H::read(&mut xof, &mut seed_pke);
    H::read(&mut xof, &mut sigma);
    let mut ek_pke = heap::zeroed::<PUBLIC_KEY_BYTES>();
    let mut dk_pke = pke_keygen::<H>(&seed_pke, &mut ek_pke);

    let mut salt = [0u8; SALT_BYTES];
    for i in 0..SALT_BYTES {
        salt[i] = c_kem[SALT_AT + i];
    }

    let mut m_prime = pke_decrypt::<H>(&dk_pke, c_kem);

    let h_ek = hash_h::<H>(&ek_pke);
    let mut k_theta_prime = hash_g::<H>(&h_ek, &m_prime, &salt);
    let mut theta_prime = [0u8; THETA_BYTES];
    for i in 0..THETA_BYTES {
        theta_prime[i] = k_theta_prime[SHARED_SECRET_BYTES + i];
    }
    let mut c_prime = heap::zeroed::<CIPHERTEXT_BYTES>();
    pke_encrypt::<H>(&ek_pke, &m_prime, &theta_prime, &mut c_prime);
    for i in 0..SALT_BYTES {
        c_prime[SALT_AT + i] = salt[i];
    }

    let mut k_bar = hash_j::<H>(&h_ek, &sigma, c_kem);

    // mask is 0xFF when the re-encryption matches, 0x00 otherwise.
    let mask = ct::barrier(compare(c_kem, &c_prime).wrapping_sub(1));
    let mut k_prime = [0u8; SHARED_SECRET_BYTES];
    for i in 0..SHARED_SECRET_BYTES {
        k_prime[i] = (k_theta_prime[i] & mask) ^ (k_bar[i] & !mask);
    }

    ct::zeroize_u8(&mut seed_pke);
    ct::zeroize_u8(&mut dk_pke);
    ct::zeroize_u8(&mut sigma);
    ct::zeroize_u8(&mut m_prime);
    ct::zeroize_u8(&mut k_theta_prime);
    ct::zeroize_u8(&mut theta_prime);
    ct::zeroize_u8(&mut k_bar);
    ct::zeroize_u8(&mut *c_prime);
    k_prime
}

#[cfg(test)]
mod tests {
    use super::super::code;
    use super::super::params::{B, VEC_N1N2_BYTES, VEC_N1N2_WORDS, VEC_N_BYTES};
    use super::*;
    use crate::keccak::Sha3;

    /// A ciphertext whose V is shifted by encode(m) + encode(m2) decrypts to m2 (the same noise on
    /// another codeword), so the rejection comes from the changed message m' and its re-encryption,
    /// not from a comparison after decoding back to m. Decapsulation returns J(H(ek), sigma, c).
    #[test]
    fn changed_message_gives_the_rejection_key() {
        let seed = [0x5au8; SEED_BYTES];
        let (ek, dk) = keygen::<Sha3>(&seed);
        let m = [0x11u8; K];
        let salt = [0x22u8; SALT_BYTES];
        let (ss, c) = encaps_derand::<Sha3>(&ek, &m, &salt);

        let mut m2 = m;
        m2[0] ^= 0x01;
        m2[K - 1] ^= 0x80;
        let a = code::encode(&m);
        let b = code::encode(&m2);
        let mut d = [0u64; VEC_N1N2_WORDS];
        for w in 0..VEC_N1N2_WORDS {
            d[w] = a[w] ^ b[w];
        }
        let mut bad = c.clone();
        for i in 0..VEC_N1N2_BYTES {
            bad[B * VEC_N_BYTES + i] ^= (d[i / 8] >> (8 * (i % 8))) as u8;
        }

        let mut seed_pke = [0u8; SEED_BYTES];
        let mut sigma = [0u8; K];
        let mut xof = xof_init_dom_sep::<Sha3>(&dk, K as u8);
        Sha3::read(&mut xof, &mut seed_pke);
        Sha3::read(&mut xof, &mut sigma);
        let mut ek_pke = heap::zeroed::<PUBLIC_KEY_BYTES>();
        let dk_pke = pke_keygen::<Sha3>(&seed_pke, &mut ek_pke);
        assert_eq!(pke_decrypt::<Sha3>(&dk_pke, &c), m);
        assert_eq!(pke_decrypt::<Sha3>(&dk_pke, &bad), m2, "the shifted ciphertext decrypts to m2");

        let got = decaps::<Sha3>(&dk, &bad);
        assert_eq!(got, hash_j::<Sha3>(&hash_h::<Sha3>(&ek), &sigma, &bad));
        assert_ne!(got, ss);
        assert_eq!(decaps::<Sha3>(&dk, &c), ss);
    }
}
