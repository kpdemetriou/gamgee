"""Tests of the Python bindings at the three parameter sets: lengths, round trip, wrong-length inputs,
implicit rejection of a modified ciphertext, and agreement with the crate's known-answer files.

The known-answer tests need the extension built with the cargo feature `hazmat`
(`maturin develop --release --features hazmat`) and are skipped otherwise. By default they check
the first 10, 3 and 2 entries of gamgee128, gamgee192 and gamgee256, as the crate's own tests do;
`GAMGEE_KAT_ALL=1` checks all 100 of each."""

import hashlib
import os

import pytest

import gamgee.gamgee128
import gamgee.gamgee192
import gamgee.gamgee256

from kat import kem_inputs, read_rsp

SETS = [gamgee.gamgee128, gamgee.gamgee192, gamgee.gamgee256]
IDS = ["gamgee128", "gamgee192", "gamgee256"]

# Public key and ciphertext lengths of each set, as the crate's README states them.
LENGTHS = {
    "gamgee128": (265_600, 278_896),
    "gamgee192": (786_464, 739_224),
    "gamgee256": (1_327_136, 1_744_544),
}

KAT_DEFAULT_LIMIT = {"gamgee128": 10, "gamgee192": 3, "gamgee256": 2}


def set_name(kem):
    return kem.__name__.rsplit(".", 1)[-1]


def rejection_key(public_key, secret_key, ciphertext, message_bytes):
    """The implicit-rejection key J(H(ek), sigma, ct) from its definition (spec sections 3 and 9):
    sigma is bytes 32 to 32 + k of SHAKE256(sk || k), H(ek) = SHA3-256(ek || 1) and
    J = SHA3-256(H(ek) || sigma || ct || 3)."""
    sigma = hashlib.shake_256(secret_key + bytes([message_bytes])).digest(32 + message_bytes)[32:]
    h_ek = hashlib.sha3_256(public_key + b"\x01").digest()
    return hashlib.sha3_256(h_ek + sigma + ciphertext + b"\x03").digest()


@pytest.mark.parametrize("kem", SETS, ids=IDS)
def test_lengths(kem):
    pk_bytes, ct_bytes = LENGTHS[set_name(kem)]
    assert kem.PUBLIC_KEY_BYTES == pk_bytes
    assert kem.CIPHERTEXT_BYTES == ct_bytes
    assert kem.SECRET_KEY_BYTES == kem.SEED_BYTES == 32
    assert kem.SHARED_SECRET_BYTES == 32


@pytest.mark.parametrize("kem", SETS, ids=IDS)
def test_round_trip_and_implicit_rejection(kem):
    public_key, secret_key = kem.keygen()
    assert type(public_key) is bytes and len(public_key) == kem.PUBLIC_KEY_BYTES
    assert type(secret_key) is bytes and len(secret_key) == kem.SECRET_KEY_BYTES
    shared_secret, ciphertext = kem.encaps(public_key)
    assert type(shared_secret) is bytes and len(shared_secret) == kem.SHARED_SECRET_BYTES
    assert type(ciphertext) is bytes and len(ciphertext) == kem.CIPHERTEXT_BYTES
    assert kem.decaps(secret_key, ciphertext) == shared_secret

    modified = bytearray(ciphertext)
    modified[len(modified) // 2] ^= 0x01
    modified = bytes(modified)
    rejected = kem.decaps(secret_key, modified)
    assert len(rejected) == kem.SHARED_SECRET_BYTES
    assert rejected != shared_secret
    assert rejected == rejection_key(public_key, secret_key, modified, kem.MESSAGE_BYTES)


@pytest.mark.parametrize("kem", SETS, ids=IDS)
def test_wrong_lengths_raise(kem):
    def around(n):
        return [bytes(0), bytes(n - 1), bytes(n + 1)]

    for public_key in around(kem.PUBLIC_KEY_BYTES):
        with pytest.raises(ValueError, match="public_key"):
            kem.encaps(public_key)
    ciphertext = bytes(kem.CIPHERTEXT_BYTES)
    for secret_key in around(kem.SECRET_KEY_BYTES):
        with pytest.raises(ValueError, match="secret_key"):
            kem.decaps(secret_key, ciphertext)
    secret_key = bytes(kem.SECRET_KEY_BYTES)
    for ciphertext in around(kem.CIPHERTEXT_BYTES):
        with pytest.raises(ValueError, match="ciphertext"):
            kem.decaps(secret_key, ciphertext)


@pytest.mark.parametrize("kem", SETS, ids=IDS)
def test_known_answers(kem):
    if not hasattr(kem, "keygen_derand"):
        pytest.skip("needs the extension built with the cargo feature hazmat")
    name = set_name(kem)
    entries = read_rsp(name)
    assert len(entries) == 100
    limit = 100 if os.environ.get("GAMGEE_KAT_ALL") else KAT_DEFAULT_LIMIT[name]
    for e in entries[:limit]:
        seed_kem, m, salt = kem_inputs(e["seed"], kem.MESSAGE_BYTES, kem.SALT_BYTES)
        public_key, secret_key = kem.keygen_derand(seed_kem)
        shared_secret, ciphertext = kem.encaps_derand(public_key, m, salt)
        where = f"{name} count {e['count']}"
        assert secret_key == e["sk"], where
        assert hashlib.sha3_256(public_key).digest() == e["pk_sha3_256"], where
        assert hashlib.sha3_256(ciphertext).digest() == e["ct_sha3_256"], where
        assert shared_secret == e["ss"], where
        assert kem.decaps(secret_key, ciphertext) == shared_secret, where
