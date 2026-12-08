// Derived Gamgee parameters (spec section 2), included by each Gamgee set's `params.rs` after its
// primary constants N, N1, N2, OMEGA, OMEGA_R, A, SAMPLE2_DRAW_BITS, K, SALT_BYTES and THETA_BYTES. Each set's
// `params.rs` also defines the Reed-Solomon tables RS_POLY_COEFS, ALPHA_IJ_POW and EVAL_ALPHA_POW.

/// Length of the concatenated code, in bits (P in the spec).
pub const N1N2: usize = N1 * N2;
/// Grid columns per inner block: the minimum that fits (spec section 2), c = ceil(n2 / a).
pub const C: usize = N2.div_ceil(A);
/// Grid columns, one ciphertext row each: b = n1 * c.
pub const B: usize = N1 * C;

/// Reed-Solomon error-correcting capacity (delta).
pub const DELTA: usize = (N1 - K) / 2;
/// Number of coefficients of the Reed-Solomon generator polynomial.
pub const G: usize = 2 * DELTA + 1;
/// Field polynomial of GF(2^8).
pub const GF_POLY: u16 = 0x11B;
/// Order of the multiplicative group of GF(2^8).
pub const GF_MUL_ORDER: usize = 255;

pub const SEED_BYTES: usize = 32;

/// Bytes needed to store N bits (one matrix row, key row or ciphertext row).
pub const VEC_N_BYTES: usize = N.div_ceil(8);
/// Bytes needed to store N1N2 bits.
pub const VEC_N1N2_BYTES: usize = N1N2.div_ceil(8);
/// 64-bit words needed to store N bits.
pub const VEC_N_WORDS: usize = N.div_ceil(64);
/// 64-bit words needed to store N1N2 bits.
pub const VEC_N1N2_WORDS: usize = N1N2.div_ceil(64);

/// Barrett multiplier mu = floor(2^32 / N).
pub const N_MU: u64 = (1u64 << 32) / N as u64;
/// Rejection threshold thr = floor(2^24 / N) * N.
pub const REJECTION_THRESHOLD: u32 = ((1u32 << 24) / N as u32) * N as u32;

/// seed_ek || S_0 || ... || S_{a-1}.
pub const PUBLIC_KEY_BYTES: usize = SEED_BYTES + A * VEC_N_BYTES;
pub const SECRET_KEY_BYTES: usize = SEED_BYTES;
/// U_0 || ... || U_{b-1} || V || salt.
pub const CIPHERTEXT_BYTES: usize = B * VEC_N_BYTES + VEC_N1N2_BYTES + SALT_BYTES;
pub const SHARED_SECRET_BYTES: usize = 32;
/// Output of G: the shared secret followed by theta (spec section 3).
pub const G_OUTPUT_BYTES: usize = SHARED_SECRET_BYTES + THETA_BYTES;

/// A vector of N bits in little-endian 64-bit words.
pub type VecN = [u64; VEC_N_WORDS];
/// A vector of N1N2 bits in little-endian 64-bit words.
pub type VecN1N2 = [u64; VEC_N1N2_WORDS];

// Constraints of spec section 2.
const _: () = assert!(N % 64 == 0 && N < (1 << 24));
const _: () = assert!(N2 % 128 == 0 && N1 <= 255 && N1 > K && (N1 - K) % 2 == 0);
const _: () = assert!(A * C >= N2 && N1N2 % 64 == 0);
const _: () = assert!(OMEGA <= OMEGA_R && OMEGA_R <= N);
const _: () = assert!(THETA_BYTES == 32 || THETA_BYTES == 64);
