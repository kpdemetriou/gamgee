//! The dense evaluation of the matrix-generic core (spec sections 13 and 15) at this set's sizes, with
//! Gamgee's matrix and layout and no noise grid. Included by each parameter set next to its `params`.
//!
//! ```text
//! S_i = X_i + Y_i M          U_j = R1_j + R2_j M^T
//! V[p] = cw[p] + <S_L(p).row, R2_L(p).col>
//! noisy[p] = V[p] + <Y_L(p).row, U_L(p).col>
//! ```
//!
//! S_i is X_i plus the XOR of the OMEGA rows of M at the support positions of Y_i, each row expanded
//! from the public seed and its index: the secret index is hashed as data, and the loop runs OMEGA
//! times for every i. U, V and the decoder input stream every row of M with the secret rows held as
//! dense bit vectors, and every inner product is AND plus parity. At the source level neither the
//! sequence of operations nor the memory addresses depend on secret supports.

use super::gamgee::{cell, expand_row, expand_row_bytes};
use super::params::{VecN, VecN1N2, A, B, N, N1N2, OMEGA, OMEGA_R, SEED_BYTES, VEC_N_BYTES, VEC_N_WORDS};
use super::util::load_le_at;
use super::vector::write_support_to_vector;
use crate::{ct, heap};
use crate::hash::Hasher;

/// Parity of the number of set bits of `x`, as 0 or 1.
#[inline]
fn parity(x: u64) -> u64 {
    let mut p = x;
    p ^= p >> 32;
    p ^= p >> 16;
    p ^= p >> 8;
    p ^= p >> 4;
    p ^= p >> 2;
    p ^= p >> 1;
    p & 1
}

/// <a, b> over GF(2): the parity of popcount(a AND b), in time independent of the values.
#[inline]
pub fn parity_and(a: &VecN, b: &VecN) -> u64 {
    let mut acc = 0u64;
    for w in 0..VEC_N_WORDS {
        acc ^= a[w] & b[w];
    }
    parity(acc)
}

/// o ^= v.
fn xor_into(o: &mut VecN, v: &VecN) {
    for w in 0..VEC_N_WORDS {
        o[w] ^= v[w];
    }
}

/// Dense forms of the rows whose supports are the first `weight` entries of each of `supports`,
/// constant time at the source level.
pub fn dense_rows<const R: usize>(supports: &[[u32; OMEGA_R]; R], weight: usize) -> Box<[VecN; R]> {
    let mut rows = heap::filled::<VecN, R>([0u64; VEC_N_WORDS]);
    for i in 0..R {
        rows[i] = write_support_to_vector(&supports[i], weight);
    }
    rows
}

/// S_i = X_i + Y_i M: `x_i` plus the XOR of the rows of M at the first OMEGA positions of `y_i`, in
/// support order. Each row is expanded from `seed_ek` and its index, with no table and no memory
/// address depending on the index; the loop runs OMEGA times. The buffers that held a selected row
/// are wiped.
pub fn key_row<H: Hasher>(seed_ek: &[u8; SEED_BYTES], x_i: &VecN, y_i: &[u32; OMEGA_R], out: &mut VecN) {
    let mut bytes = [0u8; VEC_N_BYTES];
    let mut row = [0u64; VEC_N_WORDS];
    for w in 0..VEC_N_WORDS {
        out[w] = x_i[w];
    }
    for t in 0..OMEGA {
        expand_row_bytes::<H>(seed_ek, y_i[t] as usize, &mut bytes);
        load_le_at(&mut row, &bytes, 0);
        xor_into(out, &row);
    }
    ct::zeroize_u8(&mut bytes);
    ct::zeroize_u64(&mut row);
}

/// S_i = X_i + Y_i M for i < a, from the dense X rows and the supports of the Y rows.
pub fn key_rows<H: Hasher>(seed_ek: &[u8; SEED_BYTES], x: &[VecN; A], y: &[[u32; OMEGA_R]; A]) -> Box<[VecN; A]> {
    let mut s = heap::filled::<VecN, A>([0u64; VEC_N_WORDS]);
    for i in 0..A {
        key_row::<H>(seed_ek, &x[i], &y[i], &mut s[i]);
    }
    s
}

/// U_j = R1_j + R2_j M^T for j < b: bit l of R2_j M^T is <R2_j, row l of M>.
pub fn ciphertext_rows<H: Hasher>(seed_ek: &[u8; SEED_BYTES], r1: &[VecN; B], r2: &[VecN; B]) -> Box<[VecN; B]> {
    let mut u = heap::filled::<VecN, B>([0u64; VEC_N_WORDS]);
    let mut row = [0u64; VEC_N_WORDS];
    for l in 0..N {
        expand_row::<H>(seed_ek, l, &mut row);
        for j in 0..B {
            u[j][l / 64] |= parity_and(&r2[j], &row) << (l % 64);
        }
    }
    for j in 0..B {
        xor_into(&mut u[j], &r1[j]);
    }
    u
}

/// V[p] = cw[p] + <S_row, R2_col> for p < n1 n2, (row, col) = `cell(p)`.
pub fn masked_codeword(s: &[VecN; A], r2: &[VecN; B], cw: &VecN1N2) -> VecN1N2 {
    let mut v = *cw;
    for p in 0..N1N2 {
        let (i, j) = cell(p);
        v[p / 64] ^= parity_and(&s[i], &r2[j]) << (p % 64);
    }
    v
}

/// noisy[p] = V[p] + <Y_row, U_col> for p < n1 n2, (row, col) = `cell(p)`.
pub fn noisy_codeword(y: &[VecN; A], u: &[VecN; B], v: &VecN1N2) -> VecN1N2 {
    let mut noisy = *v;
    for p in 0..N1N2 {
        let (i, j) = cell(p);
        noisy[p / 64] ^= parity_and(&y[i], &u[j]) << (p % 64);
    }
    noisy
}
