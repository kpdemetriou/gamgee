//! Round trip and rejection through the public API. A ciphertext with one flipped bit must
//! decapsulate to the implicit-rejection key K_bar = J(H(ek), sigma, ct), recomputed here from its
//! definition with the `sha3` crate (spec sections 3 and 9):
//!
//! - sigma is bytes 32 .. 32 + k of SHAKE256(sk || k);
//! - H(ek) = SHA3-256(ek || 1);
//! - J = SHA3-256(H(ek) || sigma || ct || 3).
//!
//! Needs the `hazmat` feature (the deterministic forms, with inputs from the KAT generator).

#[path = "common/kat.rs"]
mod kat;
#[path = "common/rejection.rs"]
mod rejection;

use kat::{kem_inputs, request_seeds};
use rejection::rejection_key;

macro_rules! roundtrip {
    ($name:ident, $set:ident, $counts:expr, $v_bytes:expr) => {
        #[test]
        fn $name() {
            use gamgee::$set::{decaps, encaps_derand, keygen_derand, Ciphertext, CIPHERTEXT_BYTES, MESSAGE_BYTES, SALT_BYTES};
            // Byte offsets: U is followed by V ($v_bytes bytes), then the salt.
            let v_at = CIPHERTEXT_BYTES - SALT_BYTES - $v_bytes;
            let salt_at = CIPHERTEXT_BYTES - SALT_BYTES;

            for seed in request_seeds($counts) {
                let (seed_kem, m, salt) = kem_inputs::<MESSAGE_BYTES, SALT_BYTES>(&seed);
                let (ek, sk) = keygen_derand(&seed_kem);
                let (ss, ct) = encaps_derand(&ek, &m, &salt);
                assert_eq!(decaps(&sk, &ct), ss, "round trip");

                // Bit 0 of the first byte of U, of V and of the salt; the top bit of the last byte of
                // U, of V and of the salt.
                for (at, bit) in [
                    (0, 0x01u8),
                    (v_at, 0x01),
                    (salt_at, 0x01),
                    (v_at - 1, 0x80),
                    (salt_at - 1, 0x80),
                    (CIPHERTEXT_BYTES - 1, 0x80),
                ] {
                    let mut bad = ct.as_bytes().to_vec();
                    bad[at] ^= bit;
                    let bad = Ciphertext::from_bytes(&bad).unwrap();
                    let got = decaps(&sk, &bad);
                    assert_ne!(got, ss, "flip at byte {at} accepted");
                    let want = rejection_key(ek.as_bytes(), sk.as_bytes(), bad.as_bytes(), MESSAGE_BYTES);
                    assert_eq!(got.as_bytes(), &want, "flip at byte {at}: not the rejection key");
                }
            }
        }
    };
}

roundtrip!(gamgee128_roundtrip_and_rejection, gamgee128, 2, 960);
roundtrip!(gamgee192_roundtrip_and_rejection, gamgee192, 1, 1920);
roundtrip!(gamgee256_roundtrip_and_rejection, gamgee256, 1, 2688);
