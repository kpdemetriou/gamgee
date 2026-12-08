//! The public interface of one parameter set: typed keys, ciphertext and shared secret, randomised
//! key generation and encapsulation, and decapsulation. Included by each parameter set next to its
//! `params`. It calls the deterministic functions of `kem` with the crate's `keccak::Sha3`.
//!
//! The decapsulation key and the shared secret live on the heap, so moving them moves a pointer and
//! leaves no copy of the bytes behind, and they are wiped when dropped. None of the four types is
//! `Copy`; equality, where it exists, takes time independent of the bytes; `Debug` prints no secret
//! bytes.

use core::fmt;

use rand_core::CryptoRng;
use zeroize::{Zeroize, ZeroizeOnDrop};

use super::kem;
use super::params::{
    CIPHERTEXT_BYTES, K, PUBLIC_KEY_BYTES, SALT_BYTES, SECRET_KEY_BYTES, SEED_BYTES, SHARED_SECRET_BYTES,
};
use crate::api::{check_length, ct_eq, LengthError};
use crate::heap;
use crate::keccak::Sha3;

/// The encapsulation (public) key, `PUBLIC_KEY_BYTES` bytes.
#[derive(Clone)]
pub struct EncapsulationKey(Box<[u8; PUBLIC_KEY_BYTES]>);

/// The decapsulation (secret) key, `SECRET_KEY_BYTES` bytes. Wiped when dropped.
pub struct DecapsulationKey(Box<[u8; SECRET_KEY_BYTES]>);

/// A ciphertext, `CIPHERTEXT_BYTES` bytes.
#[derive(Clone)]
pub struct Ciphertext(Box<[u8; CIPHERTEXT_BYTES]>);

/// A shared secret, `SHARED_SECRET_BYTES` bytes. Wiped when dropped.
pub struct SharedSecret(Box<[u8; SHARED_SECRET_BYTES]>);

/// A heap array holding a copy of `bytes`, which has exactly `L` bytes.
fn boxed_copy<const L: usize>(bytes: &[u8]) -> Result<Box<[u8; L]>, LengthError> {
    check_length(bytes, L)?;
    let mut b = heap::zeroed::<L>();
    b.copy_from_slice(bytes);
    Ok(b)
}

/// A heap copy of a secret held on the stack; the stack copy is wiped.
fn boxed_secret<const L: usize>(value: &mut [u8; L]) -> Box<[u8; L]> {
    let mut b = heap::zeroed::<L>();
    b.copy_from_slice(value);
    value.zeroize();
    b
}

macro_rules! byte_methods {
    ($t:ident, $len:ident) => {
        impl $t {
            #[doc = concat!("The encoding, `", stringify!($len), "` bytes.")]
            pub fn as_bytes(&self) -> &[u8; $len] {
                &self.0
            }

            #[doc = concat!(
                "Parses an encoding; fails unless `bytes` has exactly `",
                stringify!($len),
                "` bytes. Every byte string of that length is a valid value."
            )]
            pub fn from_bytes(bytes: &[u8]) -> Result<Self, LengthError> {
                Ok($t(boxed_copy::<$len>(bytes)?))
            }
        }

        impl PartialEq for $t {
            /// Equality in time independent of the bytes.
            fn eq(&self, other: &Self) -> bool {
                ct_eq(&self.0, &other.0)
            }
        }

        impl Eq for $t {}
    };
}

byte_methods!(EncapsulationKey, PUBLIC_KEY_BYTES);
byte_methods!(DecapsulationKey, SECRET_KEY_BYTES);
byte_methods!(Ciphertext, CIPHERTEXT_BYTES);
byte_methods!(SharedSecret, SHARED_SECRET_BYTES);

impl Drop for DecapsulationKey {
    fn drop(&mut self) {
        self.0.as_mut_slice().zeroize();
    }
}

impl ZeroizeOnDrop for DecapsulationKey {}

impl Drop for SharedSecret {
    fn drop(&mut self) {
        self.0.as_mut_slice().zeroize();
    }
}

impl ZeroizeOnDrop for SharedSecret {}

impl fmt::Debug for EncapsulationKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "EncapsulationKey({} bytes)", PUBLIC_KEY_BYTES)
    }
}

impl fmt::Debug for Ciphertext {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Ciphertext({} bytes)", CIPHERTEXT_BYTES)
    }
}

impl fmt::Debug for DecapsulationKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("DecapsulationKey(..)")
    }
}

impl fmt::Debug for SharedSecret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SharedSecret(..)")
    }
}

/// The keypair of the 32-byte master seed held in `dk`.
fn keygen_into(dk: DecapsulationKey) -> (EncapsulationKey, DecapsulationKey) {
    // kem::keygen returns the decapsulation key as a copy of the seed (dk = seed_kem); `dk` already
    // holds it, so the copy is wiped.
    let (ek, mut dk_copy) = kem::keygen::<Sha3>(&dk.0);
    dk_copy.zeroize();
    (EncapsulationKey(ek), dk)
}

/// Generates a keypair, drawing the 32-byte master seed from `rng`. Returns (encapsulation key,
/// decapsulation key).
pub fn keygen<R: CryptoRng + ?Sized>(rng: &mut R) -> (EncapsulationKey, DecapsulationKey) {
    let mut dk = DecapsulationKey(heap::zeroed::<SECRET_KEY_BYTES>());
    rng.fill_bytes(&mut dk.0[..]);
    keygen_into(dk)
}

/// Encapsulates under `ek`, drawing the message m and then the salt from `rng`. Returns (shared
/// secret, ciphertext).
pub fn encaps<R: CryptoRng + ?Sized>(ek: &EncapsulationKey, rng: &mut R) -> (SharedSecret, Ciphertext) {
    let mut m = [0u8; K];
    let mut salt = [0u8; SALT_BYTES];
    rng.fill_bytes(&mut m);
    rng.fill_bytes(&mut salt);
    let (mut k, c) = kem::encaps_derand::<Sha3>(&ek.0, &m, &salt);
    m.zeroize();
    (SharedSecret(boxed_secret(&mut k)), Ciphertext(c))
}

/// Decapsulates `ct` with `dk`. On an invalid ciphertext it returns the implicit-rejection key, so it
/// never fails. Constant time at the source level.
pub fn decaps(dk: &DecapsulationKey, ct: &Ciphertext) -> SharedSecret {
    SharedSecret(boxed_secret(&mut kem::decaps::<Sha3>(&dk.0, &ct.0)))
}

/// **Hazardous: for tests, known-answer tests and proofs only.** Derives the keypair of the 32-byte
/// master seed `seed`; the decapsulation key is the seed itself. A seed that is not uniformly random
/// and secret gives a guessable decapsulation key. Use [`keygen`].
#[cfg(feature = "hazmat")]
pub fn keygen_derand(seed: &[u8; SEED_BYTES]) -> (EncapsulationKey, DecapsulationKey) {
    let mut dk = DecapsulationKey(heap::zeroed::<SECRET_KEY_BYTES>());
    dk.0.copy_from_slice(seed);
    keygen_into(dk)
}

/// **Hazardous: for tests, known-answer tests and proofs only.** Encapsulates under `ek` with the
/// given message `m` and salt. Anyone who can guess `m` can compute the shared secret, and a repeated
/// (m, salt) repeats the ciphertext and the secret. Use [`encaps`].
#[cfg(feature = "hazmat")]
pub fn encaps_derand(ek: &EncapsulationKey, m: &[u8; K], salt: &[u8; SALT_BYTES]) -> (SharedSecret, Ciphertext) {
    let (mut k, c) = kem::encaps_derand::<Sha3>(&ek.0, m, salt);
    (SharedSecret(boxed_secret(&mut k)), Ciphertext(c))
}

const _: () = assert!(SECRET_KEY_BYTES == SEED_BYTES);
