//! The known-answer files `tests/data/<set>_kat_digest.rsp` (spec section 14) are reproduced: for each
//! count, sk and ss in full and SHA3-256 digests of pk and ct. By default the first entries of each
//! file are checked (10 for gamgee128, 3 for gamgee192, 2 for gamgee256); `GAMGEE_KAT_ALL=1` checks
//! all 100. Needs the `hazmat` feature (the deterministic forms).

#[path = "common/kat.rs"]
mod kat;

use kat::{kem_inputs, parse_rsp, sha3_256, Entry};

fn read(name: &str) -> Vec<Entry> {
    let path = format!("{}/tests/data/{name}", env!("CARGO_MANIFEST_DIR"));
    parse_rsp(&std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}")))
}

macro_rules! kat_check {
    ($name:ident, $set:ident, $default_limit:expr) => {
        #[test]
        fn $name() {
            use gamgee::$set::{decaps, encaps_derand, keygen_derand, MESSAGE_BYTES, SALT_BYTES};
            let set = stringify!($set);
            let digest = read(&format!("{set}_kat_digest.rsp"));
            assert_eq!(digest.len(), 100);
            let limit = if std::env::var("GAMGEE_KAT_ALL").is_ok() { 100 } else { $default_limit };
            for e in digest.iter().take(limit) {
                let seed: [u8; 48] = e.bytes("seed").try_into().unwrap();
                let (seed_kem, m, salt) = kem_inputs::<MESSAGE_BYTES, SALT_BYTES>(&seed);
                let (pk, sk) = keygen_derand(&seed_kem);
                let (ss, ct) = encaps_derand(&pk, &m, &salt);
                assert_eq!(sk.as_bytes().to_vec(), e.bytes("sk"), "{set} sk, count {}", e.count);
                assert_eq!(sha3_256(pk.as_bytes()).to_vec(), e.bytes("pk_sha3_256"), "{set} pk, count {}", e.count);
                assert_eq!(sha3_256(ct.as_bytes()).to_vec(), e.bytes("ct_sha3_256"), "{set} ct, count {}", e.count);
                assert_eq!(ss.as_bytes().to_vec(), e.bytes("ss"), "{set} ss, count {}", e.count);
                assert_eq!(decaps(&sk, &ct), ss, "{set} decaps, count {}", e.count);
            }
        }
    };
}

kat_check!(gamgee128_known_answers, gamgee128, 10);
kat_check!(gamgee192_known_answers, gamgee192, 3);
kat_check!(gamgee256_known_answers, gamgee256, 2);
