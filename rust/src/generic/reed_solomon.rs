//! Reed-Solomon code RS[N1, K] over GF(2^8), as in HQC's reference implementation.

use super::gf::{gf_inverse, gf_mul};
use super::params::{DELTA, G, GF_MUL_ORDER, K, N1, RS_POLY_COEFS};
use crate::ct;

const T: usize = DELTA;

const _: () = assert!(N1 - K == G - 1 && GF_MUL_ORDER == 255);

pub use super::params::{ALPHA_IJ_POW, EVAL_ALPHA_POW};

/// 0xFFFF if `x != 0`, else 0, for `x < 0x8000` (0 at x = 0x8000); every caller passes a byte.
#[inline(always)]
fn make_nonzero_mask(x: u16) -> u16 {
    let mask = 0u16.wrapping_sub((x ^ 0u16.wrapping_sub(x)) >> 15);
    ct::barrier(mask)
}

/// 1 if `x == 0`, else 0.
#[inline(always)]
fn is_zero(x: u8) -> u8 {
    let mut t = x as u16;
    t |= 0u16.wrapping_sub(t);
    t = ((t >> 8) ^ 1) & 1;
    ct::barrier(t) as u8
}

/// One shift of the systematic encoder's feedback register.
fn encode_shift(cdw_bytes: &mut [u8; N1], gate_value: u8, generator: &[u16; G]) {
    let mut k = N1 - K - 1;
    while k >= 1 {
        cdw_bytes[k] = cdw_bytes[k - 1] ^ gf_mul(gate_value as u16, generator[k]) as u8;
        k -= 1;
    }
}

/// `sigma[i] ^= d * x_sigma_rho[i]` for `i` in `1..=lim`.
fn sigma_update(sigma: &mut [u16; T + 1], x_sigma_rho: &[u16; T + 1], d: u16, lim: usize) {
    let mut i = 1usize;
    while i <= lim {
        sigma[i] ^= gf_mul(d, x_sigma_rho[i]);
        i += 1;
    }
}

/// Systematic encoding of a K-byte message (reference: `reed_solomon_encode`).
pub fn encode(msg: &[u8; K]) -> [u8; N1] {
    let mut rs_generator_polynomial = [0u16; G];
    for c in 0..G {
        rs_generator_polynomial[c] = RS_POLY_COEFS[c] as u16;
    }
    let mut cdw_bytes = [0u8; N1];

    for i in 0..K {
        let gate_value = msg[K - 1 - i] ^ cdw_bytes[N1 - K - 1];

        encode_shift(&mut cdw_bytes, gate_value, &rs_generator_polynomial);
        cdw_bytes[0] = gf_mul(gate_value as u16, rs_generator_polynomial[0]) as u8;
    }

    for i in 0..K {
        cdw_bytes[N1 - K + i] = msg[i];
    }
    cdw_bytes
}

/// Computes the 2T syndromes of the received codeword.
pub(crate) fn compute_syndromes(cdw: &[u8; N1]) -> [u16; 2 * T] {
    let mut syndromes = [0u16; 2 * T];
    for i in 0..2 * T {
        for j in 1..N1 {
            syndromes[i] ^= gf_mul(cdw[j] as u16, ALPHA_IJ_POW[i][j - 1] as u16);
        }
        syndromes[i] ^= cdw[0] as u16;
    }
    syndromes
}

/// Berlekamp-Massey with a fixed iteration count and no early exit, constant time at the source
/// level: returns the error-locator polynomial sigma (T+1 coefficients).
pub(crate) fn compute_error_locator_polynomial(syndrome: &[u16; 2 * T]) -> [u16; T + 1] {
    let mut sigma = [0u16; T + 1];
    let mut deg_sigma: u16 = 0;
    let mut x_sigma_rho = [0u16; T + 1];
    x_sigma_rho[1] = 1;
    let mut deg_sigma_rho: u16 = 0;
    let mut rho: u16 = 0xFFFF;
    let mut d_rho: u16 = 1;
    let mut d_mu: u16 = syndrome[0];

    sigma[0] = 1;
    for mu in 0..(2 * T) as u16 {
        let d_nonzero_mask = 0u16.wrapping_sub(0u16.wrapping_sub(d_mu) >> 15);

        let mut sigma_mu = sigma;
        let deg_sigma_mu = deg_sigma;

        let d_mu_over_d_rho = gf_mul(d_mu, gf_inverse(d_rho));
        // min(mu + 1, T)
        let lim = if (mu as usize) + 1 < T { mu as usize + 1 } else { T };
        sigma_update(&mut sigma, &x_sigma_rho, d_mu_over_d_rho, lim);

        let deg_x_sigma_rho = mu.wrapping_sub(rho).wrapping_add(deg_sigma_rho);

        let deg_would_grow_mask = 0u16.wrapping_sub(deg_sigma_mu.wrapping_sub(deg_x_sigma_rho) >> 15);

        let promote_mask = ct::barrier(d_nonzero_mask & deg_would_grow_mask);

        deg_sigma ^= promote_mask & (deg_x_sigma_rho ^ deg_sigma);

        let mut i = T;
        while i >= 1 {
            x_sigma_rho[i] = (promote_mask & sigma_mu[i - 1]) ^ (!promote_mask & x_sigma_rho[i - 1]);
            i -= 1;
        }
        ct::zeroize_u16(&mut sigma_mu);
        deg_sigma_rho ^= promote_mask & (deg_sigma_mu ^ deg_sigma_rho);
        rho ^= promote_mask & (mu ^ rho);
        d_rho ^= promote_mask & (d_mu ^ d_rho);

        if (mu as usize) + 1 < 2 * T {
            d_mu = syndrome[mu as usize + 1];
            let lim = if (mu as usize) + 1 < T { mu as usize + 1 } else { T };
            let mut i = 1usize;
            while i <= lim {
                d_mu ^= gf_mul(sigma[i], syndrome[mu as usize + 1 - i]);
                i += 1;
            }
        }
    }

    ct::zeroize_u16(&mut x_sigma_rho);
    sigma
}

/// Evaluates `poly[0] + sum_{j=1..T} poly[j] * beta_inv_pows[j-1]`.
fn evaluate_poly_at_powers(poly: &[u16; T + 1], beta_inv_pows: &[u8; T]) -> u16 {
    let mut out = poly[0];
    for j in 1..=T {
        let beta_j = beta_inv_pows[j - 1] as u16;
        out ^= gf_mul(poly[j], beta_j);
    }
    out
}

/// Chien search over the message positions: 1 where sigma has a root, else 0.
pub(crate) fn compute_error_positions(sigma: &[u16; T + 1]) -> [u8; K] {
    let mut error_positions = [0u8; K];
    for i in 0..K {
        let val = evaluate_poly_at_powers(sigma, &EVAL_ALPHA_POW[i]);
        error_positions[i] = is_zero((val & 0xFF) as u8);
    }
    error_positions
}

/// Inverts all K elements with one field inversion; zero inputs are treated as 1.
fn batch_inverse(a: &[u8; K]) -> [u8; K] {
    let mut inv = [0u8; K];
    let mut prefix = [0u8; K];
    let mut acc: u8 = 1;

    for i in 0..K {
        let a_is_zero = is_zero(a[i]);
        let safe_a = a[i] | a_is_zero;
        prefix[i] = acc;
        acc = gf_mul(acc as u16, safe_a as u16) as u8;
    }

    let inv_all = gf_inverse(acc as u16) as u8;
    let mut suffix: u8 = 1;
    let mut i = K;
    while i >= 1 {
        i -= 1;
        let a_is_zero = is_zero(a[i]);
        let safe_a = a[i] | a_is_zero;

        let prod_except_i = gf_mul(prefix[i] as u16, suffix as u16) as u8;
        inv[i] = gf_mul(prod_except_i as u16, inv_all as u16) as u8;
        suffix = gf_mul(suffix as u16, safe_a as u16) as u8;
    }
    ct::zeroize_u8(&mut prefix);
    inv
}

/// Computes the auxiliary polynomial Z(x) from the syndromes and sigma.
pub(crate) fn compute_z_polynomial(syndromes: &[u16; 2 * T], sigma: &[u16; T + 1]) -> [u16; T + 1] {
    let mut z = [0u16; T + 1];
    z[0] = 1;
    for i in 0..T {
        z[i + 1] = syndromes[i];
        for j in 0..i {
            let sj1 = sigma[j + 1];
            let sj2 = syndromes[i - 1 - j];
            z[i + 1] ^= gf_mul(sj1, sj2);
        }
        z[i + 1] ^= sigma[i + 1];
    }
    z
}

/// Computes the error values on the message positions and returns the corrected message.
pub(crate) fn correct_errors(
    cdw_bytes: &[u8; N1],
    syndromes: &[u16; 2 * T],
    sigma: &[u16; T + 1],
    error_positions: &[u8; K],
) -> [u8; K] {
    let mut message = [0u8; K];
    let mut z = compute_z_polynomial(syndromes, sigma);

    let mut sigma_odd = [0u16; T + 1];
    let mut i = 1;
    while i <= T {
        sigma_odd[i] = sigma[i];
        i += 2;
    }

    let mut numerator_array = [0u8; K];
    let mut denominator_array = [0u8; K];
    for i in 0..K {
        numerator_array[i] = evaluate_poly_at_powers(&z, &EVAL_ALPHA_POW[i]) as u8;
        denominator_array[i] = evaluate_poly_at_powers(&sigma_odd, &EVAL_ALPHA_POW[i]) as u8;
    }

    let mut inverse_denominator_array = batch_inverse(&denominator_array);

    for i in 0..K {
        let has_error = make_nonzero_mask(error_positions[i] as u16);
        let den_nonzero = make_nonzero_mask(denominator_array[i] as u16);
        let valid = has_error & den_nonzero;

        let mag = gf_mul(numerator_array[i] as u16, inverse_denominator_array[i] as u16) as u8;
        let corr = (valid as u8) & mag;
        message[i] = cdw_bytes[i + (N1 - K)] ^ corr;
    }

    ct::zeroize_u16(&mut z);
    ct::zeroize_u16(&mut sigma_odd);
    ct::zeroize_u8(&mut numerator_array);
    ct::zeroize_u8(&mut denominator_array);
    ct::zeroize_u8(&mut inverse_denominator_array);
    message
}

/// Decoding, constant time at the source level, correcting up to DELTA byte errors (reference: `reed_solomon_decode`).
pub fn decode(cdw: &[u8; N1]) -> [u8; K] {
    let mut syndromes = compute_syndromes(cdw);
    let mut sigma = compute_error_locator_polynomial(&syndromes);
    let mut error_positions = compute_error_positions(&sigma);
    let message = correct_errors(cdw, &syndromes, &sigma, &error_positions);

    ct::zeroize_u16(&mut syndromes);
    ct::zeroize_u16(&mut sigma);
    ct::zeroize_u8(&mut error_positions);
    message
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;

    /// The literal tables of `params` are the ones `rs_tables` generates from their definitions.
    #[test]
    fn tables_follow_the_definitions() {
        use crate::rs_tables;
        assert_eq!(super::super::params::GF_POLY, rs_tables::GF_POLY);
        assert_eq!(RS_POLY_COEFS, rs_tables::generator_poly::<G>());
        assert_eq!(ALPHA_IJ_POW, rs_tables::alpha_ij_pow::<{ N1 - 1 }, { 2 * T }>());
        assert_eq!(EVAL_ALPHA_POW, rs_tables::eval_alpha_pow::<T, K>(N1));
        for i in 0..2 * DELTA {
            for j in 1..N1 {
                assert_eq!(ALPHA_IJ_POW[i][j - 1], rs_tables::alpha_pow((i + 1) * j));
            }
        }
        for i in 0..K {
            let beta = rs_tables::alpha_pow(255 - (N1 - K + i));
            let mut p = 1u8;
            for j in 1..=DELTA {
                p = rs_tables::mul(p, beta);
                assert_eq!(EVAL_ALPHA_POW[i][j - 1], p);
            }
        }
    }

    /// Random messages, up to DELTA corrupted bytes at random positions: decoding recovers the message.
    #[test]
    fn roundtrip_with_byte_errors() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64 ^ N1 as u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for round in 0..2000 {
            let mut msg = [0u8; K];
            for x in msg.iter_mut() {
                *x = next() as u8;
            }
            let mut cw = encode(&msg);
            let errors = round % (DELTA + 1);
            let mut hit = [false; N1];
            let mut placed = 0;
            while placed < errors {
                let pos = (next() % N1 as u64) as usize;
                if hit[pos] {
                    continue;
                }
                hit[pos] = true;
                cw[pos] ^= (next() % 255 + 1) as u8;
                placed += 1;
            }
            assert_eq!(decode(&cw), msg, "round {round}, {errors} errors");
        }
    }

    /// More than DELTA corrupted bytes, and arbitrary byte strings: decoding returns without
    /// panicking (the test profile has overflow checks); the result is not specified.
    #[test]
    fn decode_beyond_the_radius_and_on_arbitrary_bytes() {
        let mut state = 0x6a09_e667_f3bc_c908u64 ^ N1 as u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let _ = decode(&[0u8; N1]);
        let _ = decode(&[0xffu8; N1]);
        for round in 0..3000 {
            let mut msg = [0u8; K];
            for x in msg.iter_mut() {
                *x = next() as u8;
            }
            let mut cw = encode(&msg);
            let errors = DELTA + 1 + round % (N1 - DELTA);
            let mut hit = [false; N1];
            let mut placed = 0;
            while placed < errors {
                let pos = (next() % N1 as u64) as usize;
                if hit[pos] {
                    continue;
                }
                hit[pos] = true;
                cw[pos] ^= (next() % 255 + 1) as u8;
                placed += 1;
            }
            let _ = decode(&cw);
            let mut any = [0u8; N1];
            for x in any.iter_mut() {
                *x = next() as u8;
            }
            let _ = decode(&any);
        }
    }
}
