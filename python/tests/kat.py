"""Known-answer support for the tests (not constant time): the NIST AES-256 CTR-DRBG of HQC's KAT
generator, which gives the inputs of each count, and the parser of the crate's `.rsp` digest files.
A port of the crate's `rust/tests/common/kat.rs`."""

from pathlib import Path

DATA = Path(__file__).resolve().parents[2] / "rust" / "tests" / "data"


def _xtime(x):
    return ((x << 1) ^ (0x1B if x & 0x80 else 0)) & 0xFF


def _gmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a = _xtime(a)
        b >>= 1
    return r


def _rotl8(x, n):
    return ((x << n) | (x >> (8 - n))) & 0xFF


def _build_sbox():
    inv = [0] * 256
    for x in range(1, 256):
        for y in range(1, 256):
            if _gmul(x, y) == 1:
                inv[x] = y
                break
    return [i ^ _rotl8(i, 1) ^ _rotl8(i, 2) ^ _rotl8(i, 3) ^ _rotl8(i, 4) ^ 0x63 for i in inv]


SBOX = _build_sbox()


class Aes256:
    """AES-256, encryption only. The state is column-major: byte 4c + r is row r of column c."""

    def __init__(self, key):
        w = [list(key[4 * i : 4 * i + 4]) for i in range(8)]
        rcon = 1
        for i in range(8, 60):
            t = list(w[i - 1])
            if i % 8 == 0:
                t = [SBOX[t[1]] ^ rcon, SBOX[t[2]], SBOX[t[3]], SBOX[t[0]]]
                rcon = _xtime(rcon)
            elif i % 8 == 4:
                t = [SBOX[b] for b in t]
            w.append([w[i - 8][j] ^ t[j] for j in range(4)])
        self.round_keys = [sum(w[4 * r : 4 * r + 4], []) for r in range(15)]

    def encrypt_block(self, block):
        s = [b ^ k for b, k in zip(block, self.round_keys[0])]
        for r in range(1, 15):
            s = [SBOX[b] for b in s]
            s = [s[4 * ((c + row) % 4) + row] for c in range(4) for row in range(4)]
            if r != 14:
                m = []
                for c in range(4):
                    a = s[4 * c : 4 * c + 4]
                    for row in range(4):
                        b1 = a[(row + 1) % 4]
                        m.append(_xtime(a[row]) ^ _xtime(b1) ^ b1 ^ a[(row + 2) % 4] ^ a[(row + 3) % 4])
                s = m
            s = [b ^ k for b, k in zip(s, self.round_keys[r])]
        return bytes(s)


def _increment(v):
    return ((int.from_bytes(v, "big") + 1) % (1 << 128)).to_bytes(16, "big")


class Drbg:
    """The NIST AES-256 CTR-DRBG of the reference `rng.c`, seeded with 48 bytes of entropy."""

    def __init__(self, entropy):
        self.key = bytes(32)
        self.v = bytes(16)
        self._update(entropy)

    def _update(self, provided):
        aes = Aes256(self.key)
        temp = b""
        for _ in range(3):
            self.v = _increment(self.v)
            temp += aes.encrypt_block(self.v)
        if provided is not None:
            temp = bytes(a ^ b for a, b in zip(temp, provided))
        self.key, self.v = temp[:32], temp[32:]

    def fill(self, n):
        aes = Aes256(self.key)
        out = b""
        while len(out) < n:
            self.v = _increment(self.v)
            out += aes.encrypt_block(self.v)
        self._update(None)
        return out[:n]


def kem_inputs(seed, message_bytes, salt_bytes):
    """(seed_kem, m, salt) of one 48-byte request seed, drawn in that order."""
    drbg = Drbg(seed)
    return drbg.fill(32), drbg.fill(message_bytes), drbg.fill(salt_bytes)


def read_rsp(set_name):
    """The entries of `<set>_kat_digest.rsp`, each a dict of its fields with byte values and `count`."""
    entries = []
    for line in (DATA / f"{set_name}_kat_digest.rsp").read_text().splitlines():
        key, sep, value = line.partition(" = ")
        if not sep:
            continue
        if key == "count":
            entries.append({"count": int(value)})
        else:
            entries[-1][key] = bytes.fromhex(value)
    return entries
