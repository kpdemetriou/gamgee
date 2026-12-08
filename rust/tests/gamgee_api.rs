//! The public interface without the `hazmat` feature, at each set:
//!
//! - `keygen` and `encaps` with an RNG that is HQC's KAT generator (the NIST CTR-DRBG) reproduce the
//!   first entry of the known-answer file, so they draw seed_kem, then m, then the salt;
//! - decapsulation of a random, an all-zero and an all-0xFF ciphertext, and of a valid ciphertext
//!   under another decapsulation key, gives the implicit-rejection key recomputed from its
//!   definition;
//! - `from_bytes` rejects every wrong length and round-trips `as_bytes`; equality sees one changed
//!   byte; `Debug` prints no secret bytes.

#[path = "common/kat.rs"]
mod kat;
#[path = "common/rejection.rs"]
mod rejection;

use std::convert::Infallible;

use kat::{parse_rsp, request_seeds, sha3_256, Drbg};
use rejection::rejection_key;

/// The KAT generator's DRBG as a `rand_core` RNG (test use only).
struct DrbgRng(Drbg);

impl rand_core::TryRng for DrbgRng {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        let mut b = [0u8; 4];
        self.0.fill(&mut b);
        Ok(u32::from_le_bytes(b))
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        let mut b = [0u8; 8];
        self.0.fill(&mut b);
        Ok(u64::from_le_bytes(b))
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        self.0.fill(dst);
        Ok(())
    }
}

impl rand_core::TryCryptoRng for DrbgRng {}

/// Checks `from_bytes` at the wrong lengths, the round trip and equality; returns one value.
macro_rules! lengths {
    ($t:ident, $len:expr) => {{
        for bad in [0usize, $len - 1, $len + 1] {
            let err = $t::from_bytes(&vec![7u8; bad]).err().expect("wrong length accepted");
            assert_eq!(err, gamgee::LengthError { expected: $len, actual: bad });
        }
        let mut bytes: Vec<u8> = (0..$len).map(|i| (i * 31 + 5) as u8).collect();
        let a = $t::from_bytes(&bytes).unwrap();
        assert_eq!(&a.as_bytes()[..], &bytes[..]);
        assert!(a == $t::from_bytes(&bytes).unwrap());
        bytes[$len - 1] ^= 1;
        assert!(a != $t::from_bytes(&bytes).unwrap());
        bytes[$len - 1] ^= 1;
        bytes[0] ^= 0x80;
        assert!(a != $t::from_bytes(&bytes).unwrap());
        a
    }};
}

macro_rules! api_tests {
    ($kat:ident, $reject:ident, $bytes:ident, $set:ident) => {
        #[test]
        fn $kat() {
            use gamgee::$set::{decaps, encaps, keygen};
            let set = stringify!($set);
            let path = format!("{}/tests/data/{set}_kat_digest.rsp", env!("CARGO_MANIFEST_DIR"));
            let e = &parse_rsp(&std::fs::read_to_string(&path).unwrap())[0];
            let seed: [u8; 48] = e.bytes("seed").try_into().unwrap();
            let mut rng = DrbgRng(Drbg::new(&seed));
            let (ek, dk) = keygen(&mut rng);
            let (ss, ct) = encaps(&ek, &mut rng);
            assert_eq!(dk.as_bytes().to_vec(), e.bytes("sk"), "{set} sk");
            assert_eq!(sha3_256(ek.as_bytes()).to_vec(), e.bytes("pk_sha3_256"), "{set} pk");
            assert_eq!(sha3_256(ct.as_bytes()).to_vec(), e.bytes("ct_sha3_256"), "{set} ct");
            assert_eq!(ss.as_bytes().to_vec(), e.bytes("ss"), "{set} ss");
            assert_eq!(decaps(&dk, &ct), ss, "{set} decaps");
        }

        #[test]
        fn $reject() {
            use gamgee::$set::{decaps, encaps, keygen, Ciphertext, CIPHERTEXT_BYTES, MESSAGE_BYTES};
            let seeds = request_seeds(2);
            let mut rng = DrbgRng(Drbg::new(&seeds[0]));
            let (ek, dk) = keygen(&mut rng);
            let (ss, ct) = encaps(&ek, &mut rng);

            let mut random = vec![0u8; CIPHERTEXT_BYTES];
            rng.0.fill(&mut random);
            for (what, bytes) in
                [("random", random), ("all-zero", vec![0u8; CIPHERTEXT_BYTES]), ("all-0xFF", vec![0xffu8; CIPHERTEXT_BYTES])]
            {
                let bad = Ciphertext::from_bytes(&bytes).unwrap();
                let got = decaps(&dk, &bad);
                let want = rejection_key(ek.as_bytes(), dk.as_bytes(), &bytes, MESSAGE_BYTES);
                assert_eq!(got.as_bytes(), &want, "{what} ciphertext: not the rejection key");
                assert_ne!(got, ss, "{what} ciphertext gave the shared secret");
            }

            let mut other = DrbgRng(Drbg::new(&seeds[1]));
            let (ek2, dk2) = keygen(&mut other);
            let got = decaps(&dk2, &ct);
            let want = rejection_key(ek2.as_bytes(), dk2.as_bytes(), ct.as_bytes(), MESSAGE_BYTES);
            assert_eq!(got.as_bytes(), &want, "wrong decapsulation key: not the rejection key");
            assert_ne!(got, ss, "wrong decapsulation key gave the shared secret");
        }

        #[test]
        fn $bytes() {
            use gamgee::$set::{
                Ciphertext, DecapsulationKey, EncapsulationKey, SharedSecret, CIPHERTEXT_BYTES, PUBLIC_KEY_BYTES,
                SECRET_KEY_BYTES, SHARED_SECRET_BYTES,
            };
            let ek = lengths!(EncapsulationKey, PUBLIC_KEY_BYTES);
            let dk = lengths!(DecapsulationKey, SECRET_KEY_BYTES);
            let ct = lengths!(Ciphertext, CIPHERTEXT_BYTES);
            let ss = lengths!(SharedSecret, SHARED_SECRET_BYTES);
            assert_eq!(format!("{dk:?}"), "DecapsulationKey(..)");
            assert_eq!(format!("{ss:?}"), "SharedSecret(..)");
            assert_eq!(format!("{ek:?}"), format!("EncapsulationKey({PUBLIC_KEY_BYTES} bytes)"));
            assert_eq!(format!("{ct:?}"), format!("Ciphertext({CIPHERTEXT_BYTES} bytes)"));
        }
    };
}

api_tests!(gamgee128_randomised_matches_kat, gamgee128_rejection, gamgee128_bytes_and_equality, gamgee128);
api_tests!(gamgee192_randomised_matches_kat, gamgee192_rejection, gamgee192_bytes_and_equality, gamgee192);
api_tests!(gamgee256_randomised_matches_kat, gamgee256_rejection, gamgee256_bytes_and_equality, gamgee256);
