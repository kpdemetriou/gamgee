//! Reed-Solomon constants regenerated from their definitions, for any length n1.
//!
//! Arithmetic is in GF(2^8) with the field polynomial 0x11B and the primitive element
//! alpha = 0x03, as in HQC's Reed-Solomon code (`ALPHA_IJ_POW[0][j-1] = alpha^j` starts 3, 5, 15,
//! 17, ...). The definitions are the doc comments of the table functions below, and the generator
//! polynomial of the RS code with designed distance 2*delta + 1: g(x) = prod over i = 1..2*delta of
//! (x - alpha^i), coefficients from the constant term up (monic).

/// Field polynomial of GF(2^8).
pub const GF_POLY: u16 = 0x11B;
/// Primitive element of GF(2^8) used by the HQC Reed-Solomon code.
pub const ALPHA: u8 = 0x03;
/// Order of the multiplicative group.
const ORDER: usize = 255;

/// Plain shift-and-add multiplication modulo `GF_POLY` (table generation only; not constant time).
pub const fn mul(a: u8, b: u8) -> u8 {
    let mut r: u16 = 0;
    let mut a = a as u16;
    let mut b = b;
    while b != 0 {
        if b & 1 != 0 {
            r ^= a;
        }
        a <<= 1;
        if a & 0x100 != 0 {
            a ^= GF_POLY;
        }
        b >>= 1;
    }
    r as u8
}

/// `EXP[e] = alpha^e` for e in 0..255.
const EXP: [u8; ORDER] = {
    let mut t = [0u8; ORDER];
    let mut r = 1u8;
    let mut e = 0;
    while e < ORDER {
        t[e] = r;
        r = mul(r, ALPHA);
        e += 1;
    }
    t
};

/// alpha^e for any e >= 0.
pub const fn alpha_pow(e: usize) -> u8 {
    EXP[e % ORDER]
}

/// Generator polynomial with `G` coefficients (degree G - 1 = 2*delta): prod over i = 1..G-1 of
/// (x - alpha^i), constant term first.
pub const fn generator_poly<const G: usize>() -> [u8; G] {
    let mut p = [0u8; G];
    p[0] = 1;
    let mut i = 1;
    while i < G {
        let root = alpha_pow(i);
        // p <- p * (x + root); the current degree is i - 1.
        let mut k = i;
        while k > 0 {
            p[k] = p[k - 1] ^ mul(p[k], root);
            k -= 1;
        }
        p[0] = mul(p[0], root);
        i += 1;
    }
    p
}

/// `ALPHA_IJ_POW[i][j-1] = alpha^((i+1)*j)` for syndrome index i in 0..T2 and position j in 1..=NM1
/// (NM1 = n1 - 1, T2 = 2*delta).
pub const fn alpha_ij_pow<const NM1: usize, const T2: usize>() -> [[u8; NM1]; T2] {
    let mut t = [[0u8; NM1]; T2];
    let mut i = 0;
    while i < T2 {
        let mut j = 1;
        while j <= NM1 {
            t[i][j - 1] = alpha_pow((i + 1) * j);
            j += 1;
        }
        i += 1;
    }
    t
}

/// `EVAL_ALPHA_POW[i][j-1] = beta_i^j` with `beta_i = alpha^(-(n1-k+i))`, for message position i in
/// 0..K and j in 1..=T (T = delta).
pub const fn eval_alpha_pow<const T: usize, const K: usize>(n1: usize) -> [[u8; T]; K] {
    let mut t = [[0u8; T]; K];
    let mut i = 0;
    while i < K {
        // -(n1 - k + i) mod 255
        let neg = (ORDER - (n1 - K + i) % ORDER) % ORDER;
        let mut j = 1;
        while j <= T {
            t[i][j - 1] = alpha_pow(neg * j);
            j += 1;
        }
        i += 1;
    }
    t
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Evaluates a polynomial (constant term first) at x.
    fn eval(p: &[u8], x: u8) -> u8 {
        p.iter().rev().fold(0u8, |acc, &c| mul(acc, x) ^ c)
    }

    #[test]
    fn alpha_is_primitive() {
        let mut seen = [false; 256];
        for e in 0..255 {
            let v = alpha_pow(e);
            assert!(!seen[v as usize], "alpha has order {e}");
            seen[v as usize] = true;
        }
        assert_eq!(alpha_pow(255), 1);
    }

    #[test]
    fn generator_has_the_designed_roots() {
        fn check<const G: usize>() {
            let g = generator_poly::<G>();
            assert_eq!(g[G - 1], 1, "monic");
            for i in 1..G {
                assert_eq!(eval(&g, alpha_pow(i)), 0, "alpha^{i} is a root");
            }
            assert_ne!(eval(&g, alpha_pow(G)), 0);
            assert_ne!(eval(&g, alpha_pow(0)), 0);
        }
        check::<15>(); // n1 = 30
        check::<31>(); // n1 = 46
    }
}
