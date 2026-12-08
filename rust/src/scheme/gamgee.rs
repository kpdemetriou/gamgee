//! Gamgee (spec sections 5 to 9): M from seeded independent rows, a rows of key secrets, b rows of
//! encryption randomness, no noise grid, and the block-column layout, evaluated by `dense`.
//! Included by each parameter set next to its `params`.
//!
//! Every function that hashes takes the hash functions as a type parameter `H: Hasher`; the public
//! interface (`api`) instantiates it with `keccak::Sha3`.

use super::code;
use super::dense::{ciphertext_rows, dense_rows, key_rows, masked_codeword, noisy_codeword};
use super::params::*;
use super::symmetric::{hash_i, xof_init, xof_init_dom_sep};
use super::util::{load_le_at, store_le_at};
use super::vector;
use crate::{ct, heap};
use crate::hash::Hasher;

/// Domain byte of the matrix rows (spec section 5).
pub const ROW_DOMAIN: u8 = 0x04;
/// Domain byte of the theta stream when theta has 32 bytes, the length of seed_dk.
pub const THETA_DOMAIN: u8 = 0x06;

// Rows and V fill whole words, so `load_le_at` and `store_le_at` move exactly their encoded bytes.
const _: () = assert!(VEC_N_BYTES == 8 * VEC_N_WORDS && VEC_N1N2_BYTES == 8 * VEC_N1N2_WORDS);

/// The bytes of row i of M: the first n/8 bytes of SHAKE256(seed_ek || LE32(i) || 0x04) (spec
/// section 5).
pub fn expand_row_bytes<H: Hasher>(seed_ek: &[u8; SEED_BYTES], i: usize, out: &mut [u8; VEC_N_BYTES]) {
    let mut index = (i as u32).to_le_bytes();
    let input: [&[u8]; 3] = [seed_ek, &index, &[ROW_DOMAIN]];
    let mut xof = H::shake256(&input);
    ct::zeroize_u8(&mut index);
    H::read(&mut xof, out);
}

/// Row i of M: the first n bits of SHAKE256(seed_ek || LE32(i) || 0x04) (spec section 5).
pub fn expand_row<H: Hasher>(seed_ek: &[u8; SEED_BYTES], i: usize, out: &mut VecN) {
    let mut bytes = [0u8; VEC_N_BYTES];
    expand_row_bytes::<H>(seed_ek, i, &mut bytes);
    load_le_at(out, &bytes, 0);
}

/// The block-column layout of spec section 6: position p = k*n2 + t goes to row t mod a and
/// column k*c + t div a.
pub fn cell(p: usize) -> (usize, usize) {
    let k = p / N2;
    let t = p % N2;
    (t % A, k * C + t / A)
}

/// Supports of the key secrets in stream order: y_0..y_{a-1}, then x_0..x_{a-1} (spec section 7). Each row
/// holds its OMEGA positions first, in the sampler's acceptance order.
pub struct KeySecrets {
    pub y: Box<[[u32; OMEGA_R]; A]>,
    pub x: Box<[[u32; OMEGA_R]; A]>,
}

/// Draws the key secrets from XOF(seed_dk). With `with_x = false` only Y is drawn and the rows of `x`
/// stay zero (decryption).
pub fn sample_key_secrets<H: Hasher>(seed_dk: &[u8; SEED_BYTES], with_x: bool) -> KeySecrets {
    let mut xof = xof_init::<H>(seed_dk);
    let mut y = heap::filled::<[u32; OMEGA_R], A>([0u32; OMEGA_R]);
    for i in 0..A {
        y[i] = vector::sample_support1::<H>(&mut xof, OMEGA);
    }
    let x_rows = if with_x { A } else { 0 };
    let mut x = heap::filled::<[u32; OMEGA_R], A>([0u32; OMEGA_R]);
    for i in 0..x_rows {
        x[i] = vector::sample_support1::<H>(&mut xof, OMEGA);
    }
    KeySecrets { y, x }
}

/// Supports of the encryption randomness in stream order: for j = 0..b-1, r2_j then r1_j. Returns
/// (r2, r1). The stream is ThetaXOF(theta) (spec section 3): SHAKE256(theta || 0x06) for a 32-byte
/// theta (`gamgee128`), SHAKE256(theta) for a 64-byte theta, whose length already sets it apart from
/// every other SHAKE256 input.
pub fn sample_encrypt_secrets<H: Hasher>(
    theta: &[u8; THETA_BYTES],
) -> (Box<[[u32; OMEGA_R]; B]>, Box<[[u32; OMEGA_R]; B]>) {
    let mut xof = if THETA_BYTES == SEED_BYTES {
        xof_init_dom_sep::<H>(theta, THETA_DOMAIN)
    } else {
        xof_init::<H>(theta)
    };
    let mut r2 = heap::filled::<[u32; OMEGA_R], B>([0u32; OMEGA_R]);
    let mut r1 = heap::filled::<[u32; OMEGA_R], B>([0u32; OMEGA_R]);
    for j in 0..B {
        r2[j] = vector::sample_support2::<H>(&mut xof, OMEGA_R);
        r1[j] = vector::sample_support2::<H>(&mut xof, OMEGA_R);
    }
    (r2, r1)
}

/// S_0..S_{a-1} parsed from ek.
pub fn key_rows_from_ek(ek: &[u8; PUBLIC_KEY_BYTES]) -> Box<[VecN; A]> {
    let mut s = heap::filled::<VecN, A>([0u64; VEC_N_WORDS]);
    for i in 0..A {
        load_le_at(&mut s[i], ek, SEED_BYTES + i * VEC_N_BYTES);
    }
    s
}

/// U_0..U_{b-1} and V parsed from the ciphertext (no padding bits exist, spec section 1); the salt
/// is not read.
pub fn parse_ciphertext(c: &[u8; CIPHERTEXT_BYTES]) -> (Box<[VecN; B]>, VecN1N2) {
    let mut u = heap::filled::<VecN, B>([0u64; VEC_N_WORDS]);
    for j in 0..B {
        load_le_at(&mut u[j], c, j * VEC_N_BYTES);
    }
    let mut v = [0u64; VEC_N1N2_WORDS];
    load_le_at(&mut v, c, B * VEC_N_BYTES);
    (u, v)
}

/// PKE.KeyGen (spec section 7): writes ek = seed_ek || S_0 || ... || S_{a-1} and returns
/// dk = seed_dk.
pub fn pke_keygen<H: Hasher>(seed_pke: &[u8; SEED_BYTES], ek: &mut [u8; PUBLIC_KEY_BYTES]) -> [u8; SEED_BYTES] {
    let mut keypair_seed = hash_i::<H>(seed_pke);
    let mut seed_dk = [0u8; SEED_BYTES];
    let mut seed_ek = [0u8; SEED_BYTES];
    for i in 0..SEED_BYTES {
        seed_dk[i] = keypair_seed[i];
        seed_ek[i] = keypair_seed[SEED_BYTES + i];
    }
    ct::zeroize_u8(&mut keypair_seed);

    let mut secrets = sample_key_secrets::<H>(&seed_dk, true);
    let mut x = dense_rows(&secrets.x, OMEGA);
    ct::zeroize_rows_u32(&mut *secrets.x);
    let s = key_rows::<H>(&seed_ek, &x, &secrets.y);
    ct::zeroize_rows_u32(&mut *secrets.y);
    ct::zeroize_rows_u64(&mut *x);

    for i in 0..SEED_BYTES {
        ek[i] = seed_ek[i];
    }
    for i in 0..A {
        store_le_at(ek, SEED_BYTES + i * VEC_N_BYTES, &s[i]);
    }
    seed_dk
}

/// The PKE.Encrypt values (spec section 7) before serialisation.
pub struct Encryption {
    pub u: Box<[VecN; B]>,
    pub v: VecN1N2,
}

/// PKE.Encrypt (spec section 7), unserialised.
pub fn pke_encrypt_rows<H: Hasher>(ek: &[u8; PUBLIC_KEY_BYTES], m: &[u8; K], theta: &[u8; THETA_BYTES]) -> Encryption {
    let mut seed_ek = [0u8; SEED_BYTES];
    for i in 0..SEED_BYTES {
        seed_ek[i] = ek[i];
    }
    let s = key_rows_from_ek(ek);
    let (mut r2_supports, mut r1_supports) = sample_encrypt_secrets::<H>(theta);
    let mut r2 = dense_rows(&r2_supports, OMEGA_R);
    let mut r1 = dense_rows(&r1_supports, OMEGA_R);
    ct::zeroize_rows_u32(&mut *r2_supports);
    ct::zeroize_rows_u32(&mut *r1_supports);
    let u = ciphertext_rows::<H>(&seed_ek, &r1, &r2);
    let mut cw = code::encode(m);
    let v = masked_codeword(&s, &r2, &cw);
    ct::zeroize_rows_u64(&mut *r2);
    ct::zeroize_rows_u64(&mut *r1);
    ct::zeroize_u64(&mut cw);
    Encryption { u, v }
}

/// PKE.Encrypt serialised as U_0 || ... || U_{b-1} || V into the first bytes of `c`; the salt bytes
/// at the end of `c` are not written.
pub fn pke_encrypt<H: Hasher>(
    ek: &[u8; PUBLIC_KEY_BYTES],
    m: &[u8; K],
    theta: &[u8; THETA_BYTES],
    c: &mut [u8; CIPHERTEXT_BYTES],
) {
    let mut e = pke_encrypt_rows::<H>(ek, m, theta);
    for j in 0..B {
        store_le_at(c, j * VEC_N_BYTES, &e.u[j]);
    }
    store_le_at(c, B * VEC_N_BYTES, &e.v);
    ct::zeroize_rows_u64(&mut *e.u);
    ct::zeroize_u64(&mut e.v);
}

/// The decoder input V + <y_row, U_col> of PKE.Decrypt (spec section 7), from the U and V of `c`.
pub fn pke_decrypt_noisy<H: Hasher>(dk: &[u8; SEED_BYTES], c: &[u8; CIPHERTEXT_BYTES]) -> VecN1N2 {
    let mut secrets = sample_key_secrets::<H>(dk, false);
    let mut y = dense_rows(&secrets.y, OMEGA);
    ct::zeroize_rows_u32(&mut *secrets.y);
    let (u, v) = parse_ciphertext(c);
    let noisy = noisy_codeword(&y, &u, &v);
    ct::zeroize_rows_u64(&mut *y);
    noisy
}

/// PKE.Decrypt (spec section 7), from the U and V of `c`.
pub fn pke_decrypt<H: Hasher>(dk: &[u8; SEED_BYTES], c: &[u8; CIPHERTEXT_BYTES]) -> [u8; K] {
    let mut noisy = pke_decrypt_noisy::<H>(dk, c);
    let m = code::decode(&noisy);
    ct::zeroize_u64(&mut noisy);
    m
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::Sha3;

    #[test]
    fn layout_covers_each_cell_at_most_once_and_blocks_own_their_columns() {
        let mut seen = std::collections::HashSet::new();
        for p in 0..N1N2 {
            let (i, j) = cell(p);
            assert!(i < A && j < B);
            assert_eq!(j / C, p / N2, "inner block k uses columns k*c .. k*c + c - 1");
            assert!(seen.insert((i, j)));
        }
        assert_eq!(seen.len(), N1N2);
    }

    #[test]
    fn rows_are_independent_of_each_other_and_the_seed() {
        let mut a = [0u64; VEC_N_WORDS];
        let mut b = [0u64; VEC_N_WORDS];
        expand_row::<Sha3>(&[1u8; 32], 0, &mut a);
        expand_row::<Sha3>(&[1u8; 32], 1, &mut b);
        assert_ne!(a, b);
        expand_row::<Sha3>(&[2u8; 32], 0, &mut b);
        assert_ne!(a, b);
    }
}
