# Gamgee in Rust

This is the Rust implementation of Gamgee, a code-based key encapsulation mechanism derived from HQC, with a random public matrix in place of HQC's quasi-cyclic structure. It implements the specification in `docs/spec.md` for the three parameter sets.

## Parameter sets

| Set | n | w = wr | mult (n2) | (n1, k) | a | c | b | Public key | Ciphertext |
|---|---|---|---|---|---|---|---|---|---|
| `gamgee128` | 24704 | 66 | 2 (256) | (30, 16) | 86 | 3 | 90 | 265,600 B | 278,896 B |
| `gamgee192` | 49152 | 98 | 3 (384) | (40, 24) | 128 | 3 | 120 | 786,464 B | 739,224 B |
| `gamgee256` | 82944 | 130 | 3 (384) | (56, 32) | 128 | 3 | 168 | 1,327,136 B | 1,744,544 B |

The decapsulation key is the 32-byte master seed and the shared secret has 32 bytes in every set.
Encapsulation draws a message m of k bytes and a salt of 16, 24 or 32 bytes, and derives theta (the
seed of the encryption randomness) of 32, 64 or 64 bytes.

## API

Each set is a module (`gamgee::gamgee128`, `gamgee::gamgee192`, `gamgee::gamgee256`) with the same interface. `keygen` and `encaps` draw their randomness from a generator passed by the caller. That generator must implement `rand_core::CryptoRng` (`rand_core` 0.10), for example the operating system's generator. The crate itself has no source of randomness.

Generate a keypair:

```rust
use gamgee::gamgee128::keygen;

let (ek, dk) = keygen(&mut rng); // EncapsulationKey, DecapsulationKey
```

Encapsulate to an encapsulation key:

```rust
use gamgee::gamgee128::encaps;

let (ss, ct) = encaps(&ek, &mut rng); // SharedSecret, Ciphertext
let to_send: &[u8] = ct.as_bytes();
```

Decapsulate:

```rust
use gamgee::gamgee128::{decaps, Ciphertext};

let ct = Ciphertext::from_bytes(received)?; // gamgee::LengthError unless CIPHERTEXT_BYTES long
let ss = decaps(&dk, &ct);                 // the implicit-rejection key if ct is invalid
```

Store and load keys:

```rust
use gamgee::gamgee128::{DecapsulationKey, EncapsulationKey};

let ek = EncapsulationKey::from_bytes(ek_bytes)?; // PUBLIC_KEY_BYTES
let dk = DecapsulationKey::from_bytes(dk_bytes)?; // SECRET_KEY_BYTES
let stored: &[u8; 32] = dk.as_bytes();
```

The four types `EncapsulationKey`, `DecapsulationKey`, `Ciphertext` and `SharedSecret` each have `as_bytes` and `from_bytes`. `from_bytes` checks the length, accepts every byte string of the right length and returns `gamgee::LengthError` otherwise. None of them is `Copy`. Equality takes time independent of the bytes. `DecapsulationKey` and `SharedSecret` keep their bytes on the heap so a move leaves no copy behind. They are wiped when dropped (`zeroize::ZeroizeOnDrop`), cannot be cloned and print no bytes through `Debug`. Each module also exports `PUBLIC_KEY_BYTES`, `SECRET_KEY_BYTES`, `CIPHERTEXT_BYTES` and `SHARED_SECRET_BYTES`, and `SEED_BYTES`, `MESSAGE_BYTES` and `SALT_BYTES` for the deterministic forms below.

### Deterministic forms (`hazmat`)

The cargo feature `hazmat` adds `keygen_derand(&seed)` and `encaps_derand(&ek, &m, &salt)`, which take
the master seed, the message and the salt from the caller. They are for tests, known-answer tests and
proofs only: anyone who can guess m computes the shared secret, a repeated (m, salt) repeats the
ciphertext and the secret, and a guessable seed gives a guessable decapsulation key.

```rust
use gamgee::gamgee128::{encaps_derand, keygen_derand};

let (ek, dk) = keygen_derand(&seed);           // seed: [u8; SEED_BYTES]
let (ss, ct) = encaps_derand(&ek, &m, &salt);  // m: [u8; MESSAGE_BYTES], salt: [u8; SALT_BYTES]
```

## Side channels

The code that handles secrets is written to be constant time at the source level: no branch or memory address depends on secret data. Each key row S_i is x_i plus the XOR of the rows of the public matrix at the support of y_i, each row expanded from the public seed with its index as hash input, a fixed number of times per key row. Encryption streams the public matrix row by row with the secret rows as dense bit vectors, and every inner product is AND plus parity. The encryption sampler uses a fixed number of limb products and a branch-free fix-up, Berlekamp-Massey runs a fixed number of iterations, and decapsulation compares the full ciphertext and selects the key by a mask. The masks pass through `core::hint::black_box`, and secret intermediates are wiped when they go out of use using the `zeroize` crate's volatile writes, which the compiler may not remove. Both are called only from the named functions of `src/ct.rs`. The hash functions run on the crate's own sponge over the Keccak-f[1600] permutation of the `keccak` crate, whose state and block buffer are wiped when each hash call or output stream ends. The compiled code is not verified.

Two known exceptions, both as in HQC:

- Key generation samples x and y by rejection (spec section 4). The number of rejected draws depends
  on the secret seed, but the key is regenerated from the same seed on every call, so its running time
  is one fixed value per key.
- Values returned by value inside the crate (secret supports, dense secret rows, decoder
  intermediates) and the temporaries of the permutation can leave copies on the stack that safe Rust
  cannot wipe. At the interface, secrets are moved to the heap and the stack copies are wiped.

## Layout

| Path | What it is |
|---|---|
| `src/gamgee128/`, `src/gamgee192/`, `src/gamgee256/` | one module per set: its `params.rs` (including its Reed-Solomon tables) and `#[path]` includes of the shared sources |
| `src/generic/` | code, field, Reed-Muller, Reed-Solomon, hash and sampler modules, compiled once per set against that set's constants |
| `src/scheme/api.rs`, `src/api.rs` | the public interface of each set (typed values, `keygen`, `encaps`, `decaps`, and the `hazmat` forms) and what the sets share (`LengthError`, constant-time equality) |
| `src/scheme/gamgee.rs` | Gamgee's matrix rows, layout, secret sampling and PKE |
| `src/scheme/dense.rs` | the evaluation of the core: key rows from the rows of M at the support of y, and dense ciphertext rows, masked codeword and decoder input |
| `src/scheme/kem.rs` | the Fujisaki-Okamoto transform, with deterministic `keygen`, `encaps_derand` and `decaps` |
| `src/scheme/gamgee_params_derived.rs` | derived constants (c, b, delta, sizes, rejection threshold, Barrett multiplier) |
| `src/hash.rs`, `src/keccak.rs` | the `Hasher` trait (SHAKE256, SHA3-256, SHA3-512) and its implementation, a sponge over the `keccak` crate's permutation |
| `src/ct.rs`, `src/heap.rs`, `src/util.rs` | the `black_box` and wipe call sites, heap arrays, byte helpers |
| `src/rs_tables.rs` | the Reed-Solomon tables generated from their definitions for any (n1, k), used by the tests that check the literal tables |
| `tests/` | integration tests; `tests/common/kat.rs` is the NIST CTR-DRBG and `.rsp` parser they share |

Each set module includes the shared sources with `#[path]`, so every module is compiled once per set,
with fixed-size arrays sized by that set's constants. Stable Rust cannot size arrays from a trait's
associated constants, which rules out a parameter trait.

The code is written so that Charon and Aeneas can translate it to Lean: index loops, no closures or
iterator adapters, byte copies as index loops, fixed-size arrays (on the heap when large), literal
tables, and every function that hashes generic over a `Hasher` type parameter, so that the hash
functions stay a single opaque boundary. The translation leaves three modules opaque: `keccak` (the
implementation of `Hasher`), `ct` (`black_box` and the wipes) and `heap` (heap allocation). The
interface modules (`api` and each set's `api`) are not translated: they call the deterministic
functions of `kem`, about which the proofs are stated.

## Tests

| File | What it checks |
|---|---|
| unit tests | GF(2^8) exhaustively, Reed-Muller and Reed-Solomon round trips, Reed-Solomon decoding past its radius and the whole decoder on arbitrary input, the samplers (including the wide limb product against a byte-level reference), Barrett reduction, the layout, the Reed-Solomon tables against their definitions, a ciphertext that decrypts to another message decapsulating to the implicit-rejection key, at each set; the sponge against SHA-3 and SHAKE256 known answers and against the `sha3` crate on every call shape of the crate and on lengths around the block boundaries |
| `tests/gamgee_api.rs` | the interface without `hazmat`: `keygen` and `encaps` with the known-answer generator as the random source reproduce the first known-answer entry; random, all-zero and all-0xFF ciphertexts, and a ciphertext under another key, decapsulate to the implicit-rejection key; length errors, equality and `Debug` |
| `tests/gamgee_kat.rs` (`hazmat`) | the digest files in `tests/data/` are reproduced: the first 10, 3 and 2 entries of `gamgee128`, `gamgee192` and `gamgee256`, all 100 of each with `GAMGEE_KAT_ALL=1` |
| `tests/gamgee_roundtrip.rs` (`hazmat`) | round trip, and six single-bit flips per ciphertext, each decapsulating to the implicit-rejection key recomputed from its definition |

## Known-answer files (`tests/data/`)

`<set>_kat_digest.rsp` has 100 counts. Each holds `seed`, `sk` and `ss` in full and the SHA3-256
digests `pk_sha3_256` and `ct_sha3_256`. Inputs per count follow HQC's KAT generator: a NIST AES-256
CTR-DRBG seeded with bytes 0 to 47 gives one 48-byte request seed per count, and a DRBG seeded with
that gives seed_kem (32 bytes), m (k bytes) and salt, in that order.

## Building

```sh
cargo test --release --features hazmat
```

The test profile keeps overflow checks. Without `hazmat`, the known-answer and round-trip files are skipped. The minimum Rust version is 1.85. Dependencies are `keccak` 0.1, `rand_core` 0.10 (no default features) and `zeroize` 1.9 (with `alloc`), and the tests also use `sha3` 0.10. `#![forbid(unsafe_code)]`. Single-threaded.

## Timing

The figures are ratios of median times from a release build on one core, over DRBG counts 0 onwards (10 runs for `gamgee128`, 5 for `gamgee192`, 3 for `gamgee256`), with key generation at `gamgee128` as 1, and are indicative only.

| | keygen | encaps | decaps |
|---|---|---|---|
| `gamgee128` | 1 | 6.3 | 7.4 |
| `gamgee192` | 4.4 | 29 | 33 |
| `gamgee256` | 9.7 | 97 | 110 |

Key generation expands only the rows of the public matrix that the secret supports select, while encryption expands every row.

The public matrix is regenerated from its seed whenever it is needed, so decapsulation, which repeats
key generation and encryption, costs about the sum of the other two.
