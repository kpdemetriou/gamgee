//! `gamgee128` parameters (spec section 2).

/// Length of every secret, key, ciphertext and matrix row, in bits.
pub const N: usize = 24704;
/// Length of the Reed-Solomon code, in bytes (symbols).
pub const N1: usize = 30;
/// Length of the duplicated Reed-Muller code, in bits (mult = 2).
pub const N2: usize = 256;
/// Weight w of each x_i and y_i.
pub const OMEGA: usize = 66;
/// Weight wr of each r1_j and r2_j.
pub const OMEGA_R: usize = 66;
/// Grid rows (key rows) a.
pub const A: usize = 86;
/// Width in bits of each random word of the encryption sampler (`vector::sample_support2`):
/// 128 (spec section 4, SampleEncrypt128).
pub const SAMPLE2_DRAW_BITS: usize = 128;

/// Reed-Solomon dimension k: message length in bytes.
pub const K: usize = 16;
/// Salt length in bytes.
pub const SALT_BYTES: usize = 16;
/// Length of theta, the seed of the encryption randomness, in bytes.
pub const THETA_BYTES: usize = 32;

include!("../scheme/gamgee_params_derived.rs");

// The figures stated in spec section 2.
const _: () = assert!(C == 3 && B == 90 && N1N2 == 7680 && DELTA == 7);
const _: () = assert!(REJECTION_THRESHOLD == 16774016 && N_MU == 173857);
const _: () = assert!(PUBLIC_KEY_BYTES == 265_600 && CIPHERTEXT_BYTES == 278_896);
const _: () = assert!(B * VEC_N_BYTES == 277_920 && VEC_N1N2_BYTES == 960);

// Reed-Solomon tables, printed from their definitions by `rs_tables` (alpha = 0x03, field polynomial
// 0x11B); `reed_solomon::tests::tables_follow_the_definitions` recomputes and compares them.

/// Coefficients of the Reed-Solomon generator polynomial prod over i = 1..2*delta of (x - alpha^i),
/// constant term first.
pub const RS_POLY_COEFS: [u8; G] = [29, 228, 215, 62, 196, 54, 94, 54, 58, 99, 20, 218, 180, 27, 1];
/// `ALPHA_IJ_POW[i][j-1] = alpha^((i+1)*j)` for syndrome index `i` in 0..2*delta and position `j` in 1..N1.
#[rustfmt::skip]
pub const ALPHA_IJ_POW: [[u8; N1 - 1]; 2 * DELTA] = [
    [3, 5, 15, 17, 51, 85, 255, 26, 46, 114, 150, 161, 248, 19, 53, 95, 225, 56, 72, 216, 115, 149, 164, 247, 2, 6, 10, 30, 34],
    [5, 17, 85, 26, 114, 161, 19, 95, 56, 216, 149, 247, 6, 30, 102, 229, 92, 55, 235, 106, 217, 144, 230, 83, 4, 20, 68, 79, 104],
    [15, 85, 46, 161, 53, 56, 115, 247, 10, 102, 52, 55, 38, 217, 171, 83, 12, 68, 209, 211, 205, 103, 59, 98, 8, 120, 158, 107, 127],
    [17, 26, 161, 95, 216, 247, 30, 229, 55, 106, 144, 83, 20, 79, 211, 76, 224, 98, 24, 131, 107, 129, 73, 181, 16, 11, 187, 254, 135],
    [51, 114, 53, 216, 2, 102, 228, 106, 171, 4, 204, 211, 212, 77, 8, 131, 189, 179, 154, 16, 29, 97, 125, 47, 32, 58, 194, 250, 94],
    [85, 161, 56, 247, 102, 55, 217, 83, 68, 211, 103, 98, 120, 107, 179, 181, 80, 187, 43, 47, 96, 210, 50, 195, 64, 156, 213, 130, 137],
    [255, 19, 115, 30, 228, 217, 245, 79, 205, 77, 40, 107, 206, 87, 29, 254, 236, 96, 109, 250, 61, 44, 186, 130, 128, 101, 67, 165, 153],
    [26, 95, 247, 229, 106, 83, 79, 76, 98, 131, 129, 181, 11, 254, 47, 251, 93, 195, 91, 159, 130, 155, 234, 252, 27, 69, 168, 18, 143],
    [46, 56, 10, 55, 171, 68, 205, 98, 158, 179, 249, 187, 146, 96, 194, 195, 237, 213, 223, 232, 67, 7, 202, 168, 54, 133, 124, 199, 85],
    [114, 216, 102, 106, 4, 211, 77, 131, 179, 16, 97, 47, 58, 250, 64, 159, 188, 232, 197, 27, 74, 198, 141, 57, 108, 51, 53, 2, 228],
    [150, 149, 52, 144, 204, 103, 40, 129, 249, 97, 113, 210, 65, 44, 239, 155, 177, 7, 207, 198, 140, 221, 82, 46, 216, 170, 217, 60, 76],
    [161, 247, 55, 83, 211, 98, 107, 181, 187, 47, 210, 195, 156, 130, 232, 252, 176, 168, 41, 57, 199, 46, 115, 52, 171, 209, 59, 158, 219],
    [248, 6, 38, 20, 212, 120, 206, 11, 146, 58, 65, 156, 157, 101, 99, 69, 81, 133, 253, 51, 56, 170, 144, 209, 77, 208, 181, 214, 147],
    [19, 30, 217, 79, 77, 107, 87, 254, 96, 250, 44, 130, 101, 165, 74, 18, 13, 199, 150, 2, 38, 60, 169, 158, 154, 214, 174, 231, 192],
];
/// `EVAL_ALPHA_POW[i][j-1] = beta_i^j` with `beta_i = alpha^(-(N1-K+i))`, the evaluation point of
/// message position `i`.
#[rustfmt::skip]
pub const EVAL_ALPHA_POW: [[u8; DELTA]; K] = [
    [75, 238, 139, 9, 37, 223, 191],
    [57, 54, 74, 99, 232, 239, 64],
    [23, 14, 202, 84, 128, 117, 65],
    [13, 81, 176, 177, 188, 237, 93],
    [242, 66, 45, 175, 239, 61, 22],
    [167, 227, 7, 88, 159, 21, 147],
    [148, 145, 99, 128, 116, 194, 125],
    [133, 139, 252, 223, 64, 22, 187],
    [138, 222, 67, 126, 94, 174, 48],
    [143, 207, 111, 100, 250, 146, 118],
    [140, 202, 175, 117, 194, 163, 127],
    [141, 203, 232, 116, 58, 29, 131],
    [123, 153, 182, 192, 32, 249, 166],
    [41, 45, 137, 61, 47, 219, 103],
    [238, 9, 223, 65, 125, 127, 184],
    [90, 244, 130, 86, 97, 158, 20],
];
