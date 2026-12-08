//! Concatenated code: Reed-Solomon outer code, duplicated Reed-Muller inner code
//! (as in HQC's reference implementation).

use super::params::{VecN1N2, K};
use super::{reed_muller, reed_solomon};
use crate::ct;

pub fn encode(m: &[u8; K]) -> VecN1N2 {
    let mut rs = reed_solomon::encode(m);
    let em = reed_muller::encode(&rs);
    ct::zeroize_u8(&mut rs);
    em
}

pub fn decode(em: &VecN1N2) -> [u8; K] {
    let mut rs = reed_muller::decode(em);
    let m = reed_solomon::decode(&rs);
    ct::zeroize_u8(&mut rs);
    m
}

#[cfg(test)]
mod tests {
    use super::super::params::VEC_N1N2_WORDS;
    use super::*;

    /// Decoding never panics (the test profile has overflow checks) on arbitrary words: random ones,
    /// all zeros, all ones, and codewords with every word of a growing prefix replaced.
    #[test]
    fn decode_accepts_arbitrary_input() {
        let mut state = 0x2545_f491_4f6c_dd1du64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let _ = decode(&[0u64; VEC_N1N2_WORDS]);
        let _ = decode(&[!0u64; VEC_N1N2_WORDS]);
        for _ in 0..300 {
            let mut em = [0u64; VEC_N1N2_WORDS];
            for w in em.iter_mut() {
                *w = next();
            }
            let _ = decode(&em);
        }
        let mut m = [0u8; K];
        for x in m.iter_mut() {
            *x = next() as u8;
        }
        let mut em = encode(&m);
        for w in 0..VEC_N1N2_WORDS {
            em[w] = next();
            let _ = decode(&em);
        }
    }
}
