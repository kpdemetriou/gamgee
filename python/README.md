# Gamgee for Python

Python bindings for the Rust crate in `../rust`, built with PyO3 and maturin and packaged as `gamgee-kem`. The Python module `gamgee` provides key generation, encapsulation and decapsulation at the three parameter sets of Gamgee, a code-based key encapsulation mechanism derived from HQC.

These bindings are glue code and are not covered by the machine-checked proofs. The proofs apply to the Rust crate, which this package uses unchanged. The code in `src/lib.rs` that converts between Python `bytes` and the crate's types is outside the proofs.

## Installing

```sh
pip install gamgee-kem
```

The package requires Python 3.10 or later. If no prebuilt package is available for your platform, `pip` builds from source, which requires Rust 1.85 or later.

## Example

```python
from gamgee import gamgee128

public_key, secret_key = gamgee128.keygen()
shared_secret, ciphertext = gamgee128.encaps(public_key)
assert gamgee128.decaps(secret_key, ciphertext) == shared_secret
```

## API

Each parameter set is a submodule, `gamgee.gamgee128`, `gamgee.gamgee192` and `gamgee.gamgee256`, with the same functions. Every argument and result is `bytes`.

| Name | What it does |
|---|---|
| `keygen()` | returns `(public_key, secret_key)` |
| `encaps(public_key)` | returns `(shared_secret, ciphertext)` |
| `decaps(secret_key, ciphertext)` | returns the shared secret |
| `PUBLIC_KEY_BYTES`, `SECRET_KEY_BYTES`, `CIPHERTEXT_BYTES`, `SHARED_SECRET_BYTES` | lengths in bytes |
| `SEED_BYTES`, `MESSAGE_BYTES`, `SALT_BYTES` | lengths of the master seed, message and salt, in bytes |

An input of the wrong length raises `ValueError`. Every byte string of the right length is accepted. `decaps` never fails on a ciphertext of the right length: an invalid or modified ciphertext gives the implicit-rejection key, a value unrelated to the sender's shared secret.

`keygen` and `encaps` draw their randomness from the operating system's generator. The functions release the interpreter while they compute, so other Python threads keep running. With key generation at `gamgee128` as 1, encapsulation takes about 6.3 and decapsulation about 7.4, about as much as the other two together. At `gamgee192` and `gamgee256`, encapsulation and decapsulation take about 4.5 and 15 times as long as at `gamgee128`, and key generation about 4.4 and 9.7 times (see the timing table in `../rust/README.md`).

The secret key is the 32-byte master seed. The Rust crate wipes its own copies of the secret key and the shared secret, but the `bytes` objects returned to Python belong to the interpreter, which does not wipe them.

## Building from source

Requires Rust 1.85 or later and Python 3.10 or later. From this directory, either install the package:

```sh
pip install .
```

or build it into the active virtual environment for development:

```sh
pip install maturin==1.16.0
maturin develop --release
```

## Tests

The tests check the round trip, the length errors and implicit rejection at the three parameter sets, and agreement with the crate's known-answer files in `../rust/tests/data/`. The known-answer tests need the crate's deterministic entry points (`keygen_derand` and `encaps_derand`), which are exposed only by a test build with the cargo feature `hazmat`. Otherwise, those tests are skipped. Do not use a `hazmat` build for anything but tests.

```sh
pip install maturin==1.16.0 pytest==9.2.0
maturin develop --release --features hazmat
pytest tests
```

## Licence

MIT or Apache-2.0, at your option, the same as the Rust crate.
