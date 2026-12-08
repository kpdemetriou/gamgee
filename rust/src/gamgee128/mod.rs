//! Gamgee at the parameter set `gamgee128`.
#![allow(dead_code)]

mod params;

use crate::util;

#[path = "../generic/code.rs"]
mod code;
#[path = "../scheme/dense.rs"]
mod dense;
#[path = "../generic/gf.rs"]
mod gf;
#[path = "../scheme/kem.rs"]
mod kem;
#[path = "../generic/reed_muller.rs"]
mod reed_muller;
#[path = "../generic/reed_solomon.rs"]
mod reed_solomon;
#[path = "../generic/symmetric.rs"]
mod symmetric;
#[path = "../generic/vector.rs"]
mod vector;
#[path = "../scheme/gamgee.rs"]
mod gamgee;
#[path = "../scheme/api.rs"]
mod api;

pub use api::{decaps, encaps, keygen, Ciphertext, DecapsulationKey, EncapsulationKey, SharedSecret};
#[cfg(feature = "hazmat")]
pub use api::{encaps_derand, keygen_derand};
/// Length of the message m given to `encaps_derand`, in bytes.
pub use params::K as MESSAGE_BYTES;
pub use params::{CIPHERTEXT_BYTES, PUBLIC_KEY_BYTES, SALT_BYTES, SECRET_KEY_BYTES, SEED_BYTES, SHARED_SECRET_BYTES};
