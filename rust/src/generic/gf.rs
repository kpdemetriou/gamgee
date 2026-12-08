//! Arithmetic in GF(2^8), as in HQC's reference implementation.

use super::params::GF_POLY;
use crate::ct;

const GF_M: u32 = 8;
/// Feedback bit positions of `GF_POLY` (0x11B) other than the leading and constant terms.
const GF_REDUCTION_TAPS: [u8; 3] = [4, 3, 1];

const _: () = assert!(GF_POLY == 0x11B);

/// Reduces a polynomial of degree at most 14 modulo `GF_POLY`.
fn gf_reduce(mut x: u16) -> u16 {
    for _ in 0..2 {
        let mut m = (x >> GF_M) as u64;
        x &= (1 << GF_M) - 1;
        x ^= m as u16;

        let mut z1 = 0u8;
        let mut j = GF_REDUCTION_TAPS.len();
        while j >= 1 {
            let z2 = GF_REDUCTION_TAPS[j - 1];
            let dist = (z2 - z1) as u32;
            m <<= dist;
            x = ((x as u64) ^ m) as u16;
            z1 = z2;
            j -= 1;
        }
    }
    x
}

/// Carryless multiplication of two degree-7 polynomials over GF(2); returns `[low, high]` bytes.
fn gf_carryless_mul(a: u8, b: u8) -> [u8; 2] {
    let u1 = (b & 0x7f) as u16;
    let u2 = u1 << 1;
    let u3 = u2 ^ u1;
    let u = [0u16, u1, u2, u3];

    let mut g = 0u16;
    let tmp1 = (a & 3) as u32;
    for i in 0..4 {
        let tmp2 = tmp1.wrapping_sub(i as u32);
        let m = 1u32.wrapping_sub((tmp2 | 0u32.wrapping_sub(tmp2)) >> 31);
        g ^= u[i] & ct::barrier(0u32.wrapping_sub(m) as u16);
    }

    let mut l = g;
    let mut h = 0u16;

    let mut i = 2u32;
    while i < 8 {
        g = 0;
        let tmp3 = ((a as u32) >> i) & 3;
        for j in 0..4 {
            let tmp2 = tmp3.wrapping_sub(j as u32);
            let m = 1u32.wrapping_sub((tmp2 | 0u32.wrapping_sub(tmp2)) >> 31);
            g ^= u[j] & ct::barrier(0u32.wrapping_sub(m) as u16);
        }
        l ^= g << i;
        h ^= g >> (8 - i);
        i += 2;
    }

    let mask = 0u16.wrapping_sub(((b >> 7) & 1) as u16);
    l ^= ((a as u16) << 7) & mask;
    h ^= ((a as u16) >> 1) & mask;

    [l as u8, h as u8]
}

/// Multiplies two elements of GF(2^8) (only the low bytes of the arguments are used).
pub(crate) fn gf_mul(a: u16, b: u16) -> u16 {
    let c = gf_carryless_mul(a as u8, b as u8);
    gf_reduce((c[0] as u16) ^ ((c[1] as u16) << 8))
}

/// Squares an element of GF(2^8).
pub(crate) fn gf_square(a: u16) -> u16 {
    let mut b = a as u32;
    let mut s = b & 1;
    for i in 1..GF_M {
        b <<= 1;
        s ^= b & (1 << (2 * i));
    }
    gf_reduce(s as u16)
}

/// Inverse of an element of GF(2^8) via the addition chain 1 2 3 4 7 11 15 30 60 120 127 254.
pub(crate) fn gf_inverse(a: u16) -> u16 {
    let mut inv = gf_square(a); /* a^2 */
    let mut tmp1 = gf_mul(inv, a); /* a^3 */
    inv = gf_square(inv); /* a^4 */
    let tmp2 = gf_mul(inv, tmp1); /* a^7 */
    tmp1 = gf_mul(inv, tmp2); /* a^11 */
    inv = gf_mul(tmp1, inv); /* a^15 */
    inv = gf_square(inv); /* a^30 */
    inv = gf_square(inv); /* a^60 */
    inv = gf_square(inv); /* a^120 */
    inv = gf_mul(inv, tmp2); /* a^127 */
    gf_square(inv) /* a^254 */
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Simple bitwise multiply modulo 0x11B.
    fn ref_mul(a: u16, b: u16) -> u16 {
        let mut r = 0u16;
        let mut a = a;
        let mut b = b;
        while b != 0 {
            if b & 1 != 0 {
                r ^= a;
            }
            a <<= 1;
            if a & 0x100 != 0 {
                a ^= 0x11B;
            }
            b >>= 1;
        }
        r
    }

    #[test]
    fn mul_exhaustive() {
        for a in 0..256u16 {
            for b in 0..256u16 {
                assert_eq!(gf_mul(a, b), ref_mul(a, b), "a={a} b={b}");
            }
        }
    }

    #[test]
    fn square_exhaustive() {
        for a in 0..256u16 {
            assert_eq!(gf_square(a), ref_mul(a, a), "a={a}");
        }
    }

    #[test]
    fn inverse_exhaustive() {
        for a in 1..256u16 {
            assert_eq!(gf_mul(a, gf_inverse(a)), 1, "a={a}");
        }
        assert_eq!(gf_inverse(0), 0);
    }
}
