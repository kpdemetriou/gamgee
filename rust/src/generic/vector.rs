//! Vector sampling and utilities, as in HQC's reference implementation.

use super::params::{
    VecN, N, N_MU, OMEGA, OMEGA_R, REJECTION_THRESHOLD, SAMPLE2_DRAW_BITS, VEC_N_WORDS,
};
use crate::ct;
use crate::hash::Hasher;

// The support arrays are sized OMEGA_R, so it must bound both weights (spec section 12).
const _: () = assert!(OMEGA <= OMEGA_R);

/// Bytes per random word of the encryption sampler: 4 (HQC), or 16, 28 or 36 (spec section 4).
const DRAW_BYTES: usize = SAMPLE2_DRAW_BITS / 8;
const _: () = assert!(
    SAMPLE2_DRAW_BITS == 32 || SAMPLE2_DRAW_BITS == 128 || SAMPLE2_DRAW_BITS == 224 || SAMPLE2_DRAW_BITS == 288
);
/// Whole 64-bit limbs of a word, and whether a 32-bit top limb follows (spec section 15).
const FULL_LIMBS: usize = DRAW_BYTES / 8;
const HALF_LIMB: bool = DRAW_BYTES % 8 == 4;

/// Equality, constant time at the source level: 1 if v1 == v2, else 0.
#[inline]
fn is_equal(v1: u32, v2: u32) -> u32 {
    1 ^ ((v1.wrapping_sub(v2) | v2.wrapping_sub(v1)) >> 31)
}

/// v1 < v2 for values below 2^31, constant time at the source level: 1 if v1 < v2, else 0.
#[inline]
fn is_less(v1: u32, v2: u32) -> u32 {
    v1.wrapping_sub(v2) >> 31
}

/// Barrett reduction modulo N using N_MU = floor(2^32 / N), constant time at the source level.
#[inline]
fn barrett_reduce(x: u32) -> u32 {
    let q = (x as u64 * N_MU) >> 32;
    let mut r = x.wrapping_sub((q as u32).wrapping_mul(N as u32));

    let reduce_flag = (r.wrapping_sub(N as u32) >> 31) ^ 1;
    let mask = 0u32.wrapping_sub(reduce_flag);
    r = r.wrapping_sub(mask & N as u32);
    r
}

/// Rejection-samples `weight` distinct indices in [0, N), reading 3 bytes of `xof` per draw
/// (reference: `vect_generate_random_support1`).
fn generate_random_support1<H: Hasher>(xof: &mut H::Xof, weight: usize) -> [u32; OMEGA_R] {
    let mut support = [0u32; OMEGA_R];
    let mut rand_bytes = [0u8; 3];

    let mut i = 0;
    while i < weight {
        H::read(xof, &mut rand_bytes);
        let mut candidate =
            rand_bytes[0] as u32 | ((rand_bytes[1] as u32) << 8) | ((rand_bytes[2] as u32) << 16);

        let mut accept = is_less(candidate, REJECTION_THRESHOLD);
        candidate = barrett_reduce(candidate);

        let mut found = 0;
        for k in 0..i {
            found |= is_equal(support[k], candidate);
        }
        accept &= found ^ 1;

        support[i] = candidate;
        i += accept as usize;
    }
    ct::zeroize_u8(&mut rand_bytes);
    support
}

/// floor(u * range / 2^d) for the little-endian d-bit word u in `b` (d = 8 * DRAW_BYTES, at least 64)
/// and range < 2^32: the top bits of the product, from a fixed number of 64 x 64 to 128-bit limb
/// products (2 at d = 128, 4 at d = 224, 5 at d = 288; spec section 15). With u = sum of u_t 2^(64t)
/// over the whole limbs and a 32-bit top limb u_top when d is 32 more than a multiple of 64, the carry
/// after limb t is floor((u_0 + ... + u_t 2^(64t)) * range / 2^(64(t+1))); each limb product is below
/// 2^96, so adding the carry cannot overflow. No branch or index depends on the data.
#[inline]
fn scale_wide(b: &[u8; DRAW_BYTES], range: u32) -> u64 {
    let r = range as u128;
    let mut carry: u128 = 0;
    let mut limb = [0u8; 8];
    for t in 0..FULL_LIMBS {
        for l in 0..8 {
            limb[l] = b[8 * t + l];
        }
        carry = (u64::from_le_bytes(limb) as u128 * r + carry) >> 64;
    }
    if HALF_LIMB {
        let mut top = [0u8; 4];
        for l in 0..4 {
            top[l] = b[8 * FULL_LIMBS + l];
        }
        carry = (u32::from_le_bytes(top) as u128 * r + carry) >> 32;
    }
    carry as u64
}

/// Builds the support from `DRAW_BYTES * weight` random bytes
/// (reference: `vect_generate_random_support2`, after `xof_get_bytes`). Step i scales word i to
/// [0, N - i): HQC's 32-bit multiply-shift when `SAMPLE2_DRAW_BITS` is 32, `scale_wide` otherwise.
fn support2_from_bytes(bytes: &[u8], weight: usize) -> [u32; OMEGA_R] {
    let mut support = [0u32; OMEGA_R];
    let mut word = [0u8; DRAW_BYTES];

    for i in 0..weight {
        for l in 0..DRAW_BYTES {
            word[l] = bytes[DRAW_BYTES * i + l];
        }
        let scaled = if SAMPLE2_DRAW_BITS == 32 {
            let buff = u32::from_le_bytes([word[0], word[1], word[2], word[3]]) as u64;
            (buff * (N - i) as u64) >> 32
        } else {
            scale_wide(&word, (N - i) as u32)
        };
        support[i] = (i as u64 + scaled) as u32;
    }
    ct::zeroize_u8(&mut word);

    let mut i = weight as i32 - 1;
    loop {
        let go = i > 0;
        i -= 1;
        if !go {
            break;
        }
        let iu = i as usize;
        let mut found = 0;
        for j in (iu + 1)..weight {
            found |= is_equal(support[j], support[iu]);
        }
        let mask = ct::barrier(0u32.wrapping_sub(found));
        support[iu] = (mask & iu as u32) ^ (!mask & support[iu]);
    }
    support
}

/// Sets the bits listed in the first `weight` entries of `support`, in time independent of the
/// support values (reference: `vect_write_support_to_vector`).
pub fn write_support_to_vector(support: &[u32; OMEGA_R], weight: usize) -> VecN {
    let mut v: VecN = [0; VEC_N_WORDS];
    let mut index_tab = [0u32; OMEGA_R];
    let mut bit_tab = [0u64; OMEGA_R];

    for i in 0..weight {
        index_tab[i] = support[i] >> 6;
        let pos = support[i] & 0x3f;
        bit_tab[i] = 1u64 << pos;
    }

    for i in 0..VEC_N_WORDS {
        let mut val = 0u64;
        for j in 0..weight {
            let tmp = (i as u32).wrapping_sub(index_tab[j]);
            let val1 = 1 ^ ((tmp | 0u32.wrapping_sub(tmp)) >> 31);
            let mask = ct::barrier(0u64.wrapping_sub(val1 as u64));
            val |= bit_tab[j] & mask;
        }
        v[i] |= val;
    }
    ct::zeroize_u32(&mut index_tab);
    ct::zeroize_u64(&mut bit_tab);
    v
}

/// The support behind `sample_fixed_weight1`, in acceptance order (first `weight` entries).
pub fn sample_support1<H: Hasher>(xof: &mut H::Xof, weight: usize) -> [u32; OMEGA_R] {
    generate_random_support1::<H>(xof, weight)
}

/// The support behind `sample_fixed_weight2` (first `weight` entries).
pub fn sample_support2<H: Hasher>(xof: &mut H::Xof, weight: usize) -> [u32; OMEGA_R] {
    let mut bytes = [0u8; DRAW_BYTES * OMEGA_R];
    H::read(xof, &mut bytes[..DRAW_BYTES * weight]);
    let support = support2_from_bytes(&bytes, weight);
    ct::zeroize_u8(&mut bytes);
    support
}

/// Comparison over the full length, constant time at the source level: returns 0 if the arrays are
/// equal, 1 otherwise (reference: `vect_compare`).
pub fn compare<const L: usize>(a: &[u8; L], b: &[u8; L]) -> u8 {
    let mut r: u16 = 0x0100;
    for i in 0..L {
        r |= (a[i] ^ b[i]) as u16;
    }
    (r.wrapping_sub(1) >> 8) as u8
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;

    /// Valid bits of the last word of a `VecN` (all of it when N is a multiple of 64).
    const VALID_LAST: u64 = if N % 64 == 0 { !0 } else { (1u64 << (N % 64)) - 1 };

    fn weight_of(v: &VecN) -> u32 {
        v.iter().map(|w| w.count_ones()).sum()
    }

    fn lcg_bytes(seed: u64, out: &mut [u8]) {
        let mut s = seed;
        for b in out.iter_mut() {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            *b = (s >> 33) as u8;
        }
    }

    #[test]
    fn compare_cases() {
        assert_eq!(compare(&[], &[]), 0);
        assert_eq!(compare(&[1, 2, 3], &[1, 2, 3]), 0);
        assert_eq!(compare(&[1, 2, 3], &[1, 2, 4]), 1);
        assert_eq!(compare(&[0x80, 0], &[0, 0]), 1);
        assert_eq!(compare(&[0; 4433], &[0; 4433]), 0);
    }

    #[test]
    fn barrett_matches_modulo() {
        for x in (0..(1u32 << 24)).step_by(997).chain([0, N as u32 - 1, N as u32, REJECTION_THRESHOLD - 1]) {
            assert_eq!(barrett_reduce(x), x % N as u32);
        }
    }

    #[test]
    fn support1_distinct_and_in_range() {
        use crate::keccak::Sha3;
        for seed in 0..5u8 {
            for weight in [0usize, 1, OMEGA, OMEGA_R] {
                let mut xof = Sha3::shake256(&[&[seed]]);
                let support = generate_random_support1::<Sha3>(&mut xof, weight);
                let v = write_support_to_vector(&support, weight);
                assert_eq!(weight_of(&v) as usize, weight);
                assert_eq!(v[VEC_N_WORDS - 1] & !VALID_LAST, 0);
                for (i, &s) in support[..weight].iter().enumerate() {
                    assert!((s as usize) < N);
                    assert!(!support[..i].contains(&s));
                }
            }
        }
    }

    /// floor(u * range / 2^d) by schoolbook arithmetic on bytes, as the reference for `scale_wide`.
    fn scale_reference(b: &[u8], range: u32) -> u64 {
        // product = u * range as little-endian bytes, then drop the low DRAW_BYTES bytes.
        let mut prod = std::vec![0u64; b.len() + 5];
        for (i, &x) in b.iter().enumerate() {
            prod[i] += x as u64 * range as u64;
        }
        for i in 0..prod.len() - 1 {
            let c = prod[i] >> 8;
            prod[i] &= 0xff;
            prod[i + 1] += c;
        }
        let mut out = 0u64;
        for (k, &x) in prod[b.len()..].iter().enumerate() {
            out |= x << (8 * k);
        }
        out
    }

    #[test]
    fn scale_wide_edges_and_reference() {
        if SAMPLE2_DRAW_BITS == 32 {
            return;
        }
        for range in [1u32, 2, 3, 1000, 17669, 24704, 49152, 82944, (1 << 24) - 1] {
            assert_eq!(scale_wide(&[0u8; DRAW_BYTES], range), 0);
            assert_eq!(scale_wide(&[0xffu8; DRAW_BYTES], range), range as u64 - 1);
            let mut half = [0u8; DRAW_BYTES];
            half[DRAW_BYTES - 1] = 0x80;
            assert_eq!(scale_wide(&half, range), (range / 2) as u64);
            // A carry out of every limb boundary.
            for t in 1..DRAW_BYTES / 4 {
                let mut w = [0u8; DRAW_BYTES];
                for x in w[..4 * t].iter_mut() {
                    *x = 0xff;
                }
                assert_eq!(scale_wide(&w, range), scale_reference(&w, range));
            }
            for seed in 0..200u64 {
                let mut w = [0u8; DRAW_BYTES];
                lcg_bytes(seed * 7919 + range as u64, &mut w);
                assert_eq!(scale_wide(&w, range), scale_reference(&w, range), "seed {seed} range {range}");
            }
        }
    }

    #[test]
    fn support2_exact_weight_in_range() {
        for seed in 0..20u64 {
            for weight in [0usize, 1, 2, OMEGA, OMEGA_R] {
                let mut bytes = [0u8; DRAW_BYTES * OMEGA_R];
                lcg_bytes(seed, &mut bytes);
                let support = support2_from_bytes(&bytes, weight);
                let v = write_support_to_vector(&support, weight);
                assert_eq!(weight_of(&v) as usize, weight);
                assert_eq!(v[VEC_N_WORDS - 1] & !VALID_LAST, 0);
                for &s in &support[..weight] {
                    assert!((s as usize) < N);
                }
            }
        }
        // All-zero bytes force collisions to be resolved: positions 0..weight each map to i.
        let support = support2_from_bytes(&[0u8; DRAW_BYTES * OMEGA_R], OMEGA_R);
        let v = write_support_to_vector(&support, OMEGA_R);
        assert_eq!(weight_of(&v) as usize, OMEGA_R);
        // All-ones bytes map every i to a position near N-1 and collide heavily.
        let support = support2_from_bytes(&[0xffu8; DRAW_BYTES * OMEGA_R], OMEGA_R);
        let v = write_support_to_vector(&support, OMEGA_R);
        assert_eq!(weight_of(&v) as usize, OMEGA_R);
    }
}
