//! Python bindings of the `gamgee` crate: the module `gamgee` with one submodule per parameter set
//! (`gamgee.gamgee128`, `gamgee.gamgee192`, `gamgee.gamgee256`), each with `keygen`, `encaps` and
//! `decaps` on `bytes` and the byte lengths the crate's module exports.
//!
//! Keys, ciphertexts and shared secrets cross the boundary as `bytes`. Inputs are parsed with the
//! crate's `from_bytes`, which copies them into the crate's own types; a wrong length raises
//! `ValueError`. The crate's types wipe their secret bytes when dropped; the `bytes` objects handed
//! back to Python are Python's and are not wiped. Randomness comes from the operating system's
//! generator, passed to the crate's `keygen` and `encaps` as their `rand_core` generator. The
//! computation runs with the interpreter released, so other Python threads run meanwhile.
//!
//! The cargo feature `hazmat` adds the crate's deterministic `keygen_derand` and `encaps_derand` to
//! each submodule, for the known-answer tests only.
#![forbid(unsafe_code)]

use getrandom::rand_core::UnwrapErr;
use getrandom::SysRng;
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use pyo3::types::PyBytes;

/// The `ValueError` for an input `name` of the wrong length.
fn length_error(name: &str, e: gamgee::LengthError) -> PyErr {
    PyValueError::new_err(format!("{name}: {e}"))
}

/// The operating system's generator as the `rand_core::CryptoRng` that `keygen` and `encaps` take.
/// A failure of the operating system's generator panics, which Python sees as `PanicException`.
fn os_rng() -> UnwrapErr<SysRng> {
    UnwrapErr(SysRng)
}

macro_rules! parameter_set {
    ($set:ident) => {
        mod $set {
            use super::*;
            use gamgee::$set as kem;

            /// Generates a keypair from the operating system's generator. Returns
            /// (public_key, secret_key).
            #[pyfunction]
            fn keygen(py: Python<'_>) -> (Bound<'_, PyBytes>, Bound<'_, PyBytes>) {
                let (ek, dk) = py.detach(|| kem::keygen(&mut os_rng()));
                (PyBytes::new(py, ek.as_bytes()), PyBytes::new(py, dk.as_bytes()))
            }

            /// Encapsulates to public_key, drawing the message and salt from the operating system's
            /// generator. Returns (shared_secret, ciphertext). Raises ValueError unless public_key
            /// has PUBLIC_KEY_BYTES bytes.
            #[pyfunction]
            fn encaps<'py>(
                py: Python<'py>,
                public_key: &[u8],
            ) -> PyResult<(Bound<'py, PyBytes>, Bound<'py, PyBytes>)> {
                let ek = kem::EncapsulationKey::from_bytes(public_key).map_err(|e| length_error("public_key", e))?;
                let (ss, ct) = py.detach(|| kem::encaps(&ek, &mut os_rng()));
                Ok((PyBytes::new(py, ss.as_bytes()), PyBytes::new(py, ct.as_bytes())))
            }

            /// Decapsulates ciphertext with secret_key. Returns the shared secret; an invalid
            /// ciphertext gives the implicit-rejection key, so no error is raised for it. Raises
            /// ValueError unless secret_key has SECRET_KEY_BYTES bytes and ciphertext has
            /// CIPHERTEXT_BYTES bytes.
            #[pyfunction]
            fn decaps<'py>(py: Python<'py>, secret_key: &[u8], ciphertext: &[u8]) -> PyResult<Bound<'py, PyBytes>> {
                let dk = kem::DecapsulationKey::from_bytes(secret_key).map_err(|e| length_error("secret_key", e))?;
                let ct = kem::Ciphertext::from_bytes(ciphertext).map_err(|e| length_error("ciphertext", e))?;
                let ss = py.detach(|| kem::decaps(&dk, &ct));
                Ok(PyBytes::new(py, ss.as_bytes()))
            }

            /// The input `bytes` as an array of exactly `L` bytes, or the `ValueError` naming it.
            #[cfg(feature = "hazmat")]
            fn array<'a, const L: usize>(name: &str, bytes: &'a [u8]) -> PyResult<&'a [u8; L]> {
                bytes
                    .try_into()
                    .map_err(|_| length_error(name, gamgee::LengthError { expected: L, actual: bytes.len() }))
            }

            /// Hazardous, for known-answer tests only: the keypair of the master seed `seed`
            /// (SEED_BYTES bytes). Returns (public_key, secret_key).
            #[cfg(feature = "hazmat")]
            #[pyfunction]
            fn keygen_derand<'py>(py: Python<'py>, seed: &[u8]) -> PyResult<(Bound<'py, PyBytes>, Bound<'py, PyBytes>)> {
                let seed = array::<{ kem::SEED_BYTES }>("seed", seed)?;
                let (ek, dk) = py.detach(|| kem::keygen_derand(seed));
                Ok((PyBytes::new(py, ek.as_bytes()), PyBytes::new(py, dk.as_bytes())))
            }

            /// Hazardous, for known-answer tests only: encapsulates to public_key with the message
            /// `m` (MESSAGE_BYTES bytes) and `salt` (SALT_BYTES bytes). Returns
            /// (shared_secret, ciphertext).
            #[cfg(feature = "hazmat")]
            #[pyfunction]
            fn encaps_derand<'py>(
                py: Python<'py>,
                public_key: &[u8],
                m: &[u8],
                salt: &[u8],
            ) -> PyResult<(Bound<'py, PyBytes>, Bound<'py, PyBytes>)> {
                let ek = kem::EncapsulationKey::from_bytes(public_key).map_err(|e| length_error("public_key", e))?;
                let m = array::<{ kem::MESSAGE_BYTES }>("m", m)?;
                let salt = array::<{ kem::SALT_BYTES }>("salt", salt)?;
                let (ss, ct) = py.detach(|| kem::encaps_derand(&ek, m, salt));
                Ok((PyBytes::new(py, ss.as_bytes()), PyBytes::new(py, ct.as_bytes())))
            }

            /// Adds the submodule to `parent` and registers it in `sys.modules`, so that
            /// `import gamgee.<set>` works.
            pub fn register(parent: &Bound<'_, PyModule>) -> PyResult<()> {
                let py = parent.py();
                let m = PyModule::new(py, stringify!($set))?;
                m.setattr("__doc__", concat!("Gamgee at the parameter set ", stringify!($set), "."))?;
                m.add_function(wrap_pyfunction!(keygen, &m)?)?;
                m.add_function(wrap_pyfunction!(encaps, &m)?)?;
                m.add_function(wrap_pyfunction!(decaps, &m)?)?;
                #[cfg(feature = "hazmat")]
                {
                    m.add_function(wrap_pyfunction!(keygen_derand, &m)?)?;
                    m.add_function(wrap_pyfunction!(encaps_derand, &m)?)?;
                }
                m.add("PUBLIC_KEY_BYTES", kem::PUBLIC_KEY_BYTES)?;
                m.add("SECRET_KEY_BYTES", kem::SECRET_KEY_BYTES)?;
                m.add("CIPHERTEXT_BYTES", kem::CIPHERTEXT_BYTES)?;
                m.add("SHARED_SECRET_BYTES", kem::SHARED_SECRET_BYTES)?;
                m.add("SEED_BYTES", kem::SEED_BYTES)?;
                m.add("MESSAGE_BYTES", kem::MESSAGE_BYTES)?;
                m.add("SALT_BYTES", kem::SALT_BYTES)?;
                parent.add_submodule(&m)?;
                py.import("sys")?
                    .getattr("modules")?
                    .set_item(concat!("gamgee.", stringify!($set)), &m)?;
                Ok(())
            }
        }
    };
}

parameter_set!(gamgee128);
parameter_set!(gamgee192);
parameter_set!(gamgee256);

/// Gamgee, a code-based key encapsulation mechanism derived from HQC: one
/// submodule per parameter set, gamgee128, gamgee192 and gamgee256.
#[pymodule(name = "gamgee")]
fn gamgee_python(m: &Bound<'_, PyModule>) -> PyResult<()> {
    gamgee128::register(m)?;
    gamgee192::register(m)?;
    gamgee256::register(m)?;
    Ok(())
}
