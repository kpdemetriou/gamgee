//! Duplicated Reed-Muller code RM(1,7), each 128-bit codeword repeated N2 / 128 times
//! (as in HQC's reference implementation).
//!
//! The reference stores the codeword as an array of `rm_codeword_t` (four 32-bit words,
//! little-endian in memory). Here the same bytes live in `u64` words in explicit
//! little-endian order: 32-bit part `p` of codeword `c` is bits `32*((4c+p)%2)..` of word `(4c+p)/2`.

use super::params::{VecN1N2, N1, N2, VEC_N1N2_WORDS};
use crate::ct;

/// Number of repeated 128-bit codeword blocks.
const MULTIPLICITY: usize = N2.div_ceil(128);

type RmExpandedCdw = [i16; 128];

/// Broadcasts bit 0 of `x` to a 32-bit mask.
#[inline(always)]
fn bit0mask(x: u32) -> u32 {
    0u32.wrapping_sub(x & 1)
}

fn get_u32(cdw: &VecN1N2, idx: usize) -> u32 {
    (cdw[idx / 2] >> (32 * (idx % 2))) as u32
}

fn set_u32(cdw: &mut VecN1N2, idx: usize, v: u32) {
    let shift = 32 * (idx % 2);
    cdw[idx / 2] = (cdw[idx / 2] & !(0xFFFF_FFFFu64 << shift)) | ((v as u64) << shift);
}

/// Encodes a single byte into one RM(1,7) codeword (four 32-bit parts).
fn encode_byte(message: u32) -> [u32; 4] {
    let mut word = [0u32; 4];
    let mut first_word = bit0mask(message >> 7);

    first_word ^= bit0mask(message) & 0x5555_5555;
    first_word ^= bit0mask(message >> 1) & 0x3333_3333;
    first_word ^= bit0mask(message >> 2) & 0x0f0f_0f0f;
    first_word ^= bit0mask(message >> 3) & 0xff00_ff00;
    first_word ^= bit0mask(message >> 4) & 0xffff_0000;

    word[0] = first_word;

    first_word ^= bit0mask(message >> 5);
    word[1] = first_word;
    first_word ^= bit0mask(message >> 6);
    word[3] = first_word;
    first_word ^= bit0mask(message >> 5);
    word[2] = first_word;
    word
}

/// Hadamard transform of `src` into `dst` (both are used as scratch, as in the reference).
fn hadamard(src: &mut RmExpandedCdw, dst: &mut RmExpandedCdw) {
    // Seven butterfly passes alternating between the two buffers; the result ends in `dst`.
    butterfly(src, dst);
    butterfly(dst, src);
    butterfly(src, dst);
    butterfly(dst, src);
    butterfly(src, dst);
    butterfly(dst, src);
    butterfly(src, dst);
}

/// One butterfly pass of the Hadamard transform from `p1` into `p2`.
fn butterfly(p1: &RmExpandedCdw, p2: &mut RmExpandedCdw) {
    for i in 0..64 {
        p2[i] = p1[2 * i] + p1[2 * i + 1];
        p2[i + 64] = p1[2 * i] - p1[2 * i + 1];
    }
}

/// Sums the MULTIPLICITY copies of a codeword (`copies[c]` holds the four 32-bit parts of copy c)
/// into an expanded codeword.
fn expand_and_sum(dest: &mut RmExpandedCdw, copies: &[[u32; 4]; MULTIPLICITY]) {
    for part in 0..4 {
        for bit in 0..32 {
            dest[part * 32 + bit] = ((copies[0][part] >> (bit ^ 7)) & 1) as i16;
        }
    }
    for c in 1..MULTIPLICITY {
        for part in 0..4 {
            for bit in 0..32 {
                dest[part * 32 + bit] += ((copies[c][part] >> (bit ^ 7)) & 1) as i16;
            }
        }
    }
}

/// Finds the position of the largest absolute value and adds 128 if that peak is positive.
fn find_peaks(transform: &RmExpandedCdw) -> i32 {
    let mut peak_abs_value = 0i32;
    let mut peak_value = 0i32;
    let mut peak_pos = 0i32;
    for i in 0..128 {
        let t = transform[i] as i32;
        let pos_mask = -((t > 0) as i32);
        let absolute = (pos_mask & t) | (!pos_mask & 0i32.wrapping_sub(t));
        // all-ones when absolute > peak_abs_value
        let gt = (peak_abs_value.wrapping_sub(absolute)) >> 31;
        peak_value = (gt & t) | (!gt & peak_value);
        peak_pos = (gt & i as i32) | (!gt & peak_pos);
        peak_abs_value = (gt & absolute) | (!gt & peak_abs_value);
    }
    peak_pos | (128 * (peak_value > 0) as i32)
}

/// Encodes each of the N1 bytes into an N2-bit duplicated codeword (reference: `reed_muller_encode`).
pub fn encode(msg: &[u8; N1]) -> VecN1N2 {
    let mut cdw = [0u64; VEC_N1N2_WORDS];
    for i in 0..N1 {
        let word = encode_byte(msg[i] as u32);
        let pos = i * MULTIPLICITY;
        for copy in 0..MULTIPLICITY {
            for part in 0..4 {
                set_u32(&mut cdw, (pos + copy) * 4 + part, word[part]);
            }
        }
    }
    cdw
}

/// Decodes N1 duplicated codewords back to N1 bytes (reference: `reed_muller_decode`).
pub fn decode(cdw: &VecN1N2) -> [u8; N1] {
    let mut msg = [0u8; N1];
    let mut expanded = [0i16; 128];
    let mut transform = [0i16; 128];
    for i in 0..N1 {
        let mut copies = [[0u32; 4]; MULTIPLICITY];
        for copy in 0..MULTIPLICITY {
            for part in 0..4 {
                copies[copy][part] = get_u32(cdw, (i * MULTIPLICITY + copy) * 4 + part);
            }
        }
        expand_and_sum(&mut expanded, &copies);
        hadamard(&mut expanded, &mut transform);
        transform[0] -= 64 * MULTIPLICITY as i16;
        msg[i] = find_peaks(&transform) as u8;
        ct::zeroize_rows_u32(&mut copies);
    }
    ct::zeroize_i16(&mut expanded);
    ct::zeroize_i16(&mut transform);
    msg
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;

    struct Prng(u64);
    impl Prng {
        fn next(&mut self) -> u64 {
            // xorshift64*
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
        }
    }

    fn bytes_of(cdw: &VecN1N2) -> std::vec::Vec<u8> {
        cdw.iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    #[test]
    fn layout_is_c_byte_order() {
        // byte value 1: codeword 0x55555555 in part 0 with bit-7 mask clear
        let mut m = [0u8; N1];
        m[0] = 1;
        let b = bytes_of(&encode(&m));
        for copy in 0..MULTIPLICITY {
            assert_eq!(&b[16 * copy..16 * copy + 4], &[0x55, 0x55, 0x55, 0x55]);
        }
        assert_eq!(&b[16 * MULTIPLICITY..16 * MULTIPLICITY + 4], &[0, 0, 0, 0]);
    }

    #[test]
    fn roundtrip_all_values_all_positions() {
        for pos in 0..N1 {
            for v in 0..256usize {
                // position pattern: value v at `pos`, and a rotating pattern elsewhere
                let mut m = [0u8; N1];
                for (j, x) in m.iter_mut().enumerate() {
                    *x = ((v + 37 * j) & 0xff) as u8;
                }
                m[pos] = v as u8;
                assert_eq!(decode(&encode(&m)), m, "pos={pos} v={v}");
            }
        }
    }

    #[test]
    fn roundtrip_with_bit_flips() {
        let mut rng = Prng(0x1234_5678_9abc_def1);
        for _ in 0..200 {
            let mut m = [0u8; N1];
            for x in m.iter_mut() {
                *x = rng.next() as u8;
            }
            let mut c = encode(&m);
            // about 5% bit flips (well within the duplicated RM correction radius)
            for w in c.iter_mut() {
                for bit in 0..64 {
                    if rng.next() % 20 == 0 {
                        *w ^= 1u64 << bit;
                    }
                }
            }
            assert_eq!(decode(&c), m);
        }
    }
}
