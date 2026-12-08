//! Known-answer test support (test and tool use only, not constant time): the NIST AES-256 CTR-DRBG
//! of HQC's KAT generator (a port of the NIST reference `rng.c`), `.rsp` parsing and hex helpers.
#![allow(dead_code)]

// ---------------------------------------------------------------------------------------------
// AES-256, encrypt only, table based (test-only, not constant time).
// ---------------------------------------------------------------------------------------------

fn xtime(x: u8) -> u8 {
    (x << 1) ^ if x & 0x80 != 0 { 0x1b } else { 0 }
}

fn gmul(mut a: u8, mut b: u8) -> u8 {
    let mut r = 0;
    while b != 0 {
        if b & 1 != 0 {
            r ^= a;
        }
        a = xtime(a);
        b >>= 1;
    }
    r
}

/// The AES S-box: multiplicative inverse in GF(2^8) followed by the affine map.
fn build_sbox() -> [u8; 256] {
    let mut sbox = [0u8; 256];
    for x in 0..256usize {
        let mut inv = 0u8;
        if x != 0 {
            for y in 1..256usize {
                if gmul(x as u8, y as u8) == 1 {
                    inv = y as u8;
                    break;
                }
            }
        }
        sbox[x] = inv ^ inv.rotate_left(1) ^ inv.rotate_left(2) ^ inv.rotate_left(3) ^ inv.rotate_left(4) ^ 0x63;
    }
    sbox
}

pub struct Aes256 {
    sbox: [u8; 256],
    round_keys: [[u8; 16]; 15],
}

impl Aes256 {
    pub fn new(key: &[u8; 32]) -> Self {
        let sbox = build_sbox();
        // Key expansion into 60 four-byte words.
        let mut w = [[0u8; 4]; 60];
        for i in 0..8 {
            w[i].copy_from_slice(&key[4 * i..4 * i + 4]);
        }
        let mut rcon = 1u8;
        for i in 8..60 {
            let mut t = w[i - 1];
            if i % 8 == 0 {
                t = [sbox[t[1] as usize] ^ rcon, sbox[t[2] as usize], sbox[t[3] as usize], sbox[t[0] as usize]];
                rcon = xtime(rcon);
            } else if i % 8 == 4 {
                t = [sbox[t[0] as usize], sbox[t[1] as usize], sbox[t[2] as usize], sbox[t[3] as usize]];
            }
            for j in 0..4 {
                w[i][j] = w[i - 8][j] ^ t[j];
            }
        }
        let mut round_keys = [[0u8; 16]; 15];
        for r in 0..15 {
            for c in 0..4 {
                round_keys[r][4 * c..4 * c + 4].copy_from_slice(&w[4 * r + c]);
            }
        }
        Aes256 { sbox, round_keys }
    }

    pub fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut s = *block;
        add_round_key(&mut s, &self.round_keys[0]);
        for r in 1..15 {
            for b in s.iter_mut() {
                *b = self.sbox[*b as usize];
            }
            shift_rows(&mut s);
            if r != 14 {
                mix_columns(&mut s);
            }
            add_round_key(&mut s, &self.round_keys[r]);
        }
        s
    }
}

fn add_round_key(s: &mut [u8; 16], k: &[u8; 16]) {
    for i in 0..16 {
        s[i] ^= k[i];
    }
}

/// State is column-major: byte `4 * c + r` is row `r` of column `c`.
fn shift_rows(s: &mut [u8; 16]) {
    let t = *s;
    for c in 0..4 {
        for r in 0..4 {
            s[4 * c + r] = t[4 * ((c + r) % 4) + r];
        }
    }
}

fn mix_columns(s: &mut [u8; 16]) {
    for c in 0..4 {
        let a = [s[4 * c], s[4 * c + 1], s[4 * c + 2], s[4 * c + 3]];
        for r in 0..4 {
            s[4 * c + r] = xtime(a[r]) ^ (xtime(a[(r + 1) % 4]) ^ a[(r + 1) % 4]) ^ a[(r + 2) % 4] ^ a[(r + 3) % 4];
        }
    }
}

// ---------------------------------------------------------------------------------------------
// NIST AES-256 CTR-DRBG
// ---------------------------------------------------------------------------------------------

pub struct Drbg {
    key: [u8; 32],
    v: [u8; 16],
}

fn increment(v: &mut [u8; 16]) {
    for j in (0..16).rev() {
        if v[j] == 0xff {
            v[j] = 0;
        } else {
            v[j] += 1;
            break;
        }
    }
}

impl Drbg {
    pub fn new(entropy: &[u8; 48]) -> Self {
        let mut d = Drbg { key: [0; 32], v: [0; 16] };
        d.update(Some(entropy));
        d
    }

    fn update(&mut self, provided: Option<&[u8; 48]>) {
        let aes = Aes256::new(&self.key);
        let mut temp = [0u8; 48];
        for i in 0..3 {
            increment(&mut self.v);
            temp[16 * i..16 * i + 16].copy_from_slice(&aes.encrypt_block(&self.v));
        }
        if let Some(p) = provided {
            for i in 0..48 {
                temp[i] ^= p[i];
            }
        }
        self.key.copy_from_slice(&temp[..32]);
        self.v.copy_from_slice(&temp[32..]);
    }

    pub fn fill(&mut self, out: &mut [u8]) {
        let aes = Aes256::new(&self.key);
        for chunk in out.chunks_mut(16) {
            increment(&mut self.v);
            let block = aes.encrypt_block(&self.v);
            chunk.copy_from_slice(&block[..chunk.len()]);
        }
        self.update(None);
    }
}

// ---------------------------------------------------------------------------------------------
// Inputs per count, as HQC's KAT generator draws them
// ---------------------------------------------------------------------------------------------

/// The 48-byte request seeds of counts 0..count, from the master DRBG seeded with 0, 1, ..., 47.
pub fn request_seeds(count: usize) -> Vec<[u8; 48]> {
    let entropy: [u8; 48] = core::array::from_fn(|i| i as u8);
    let mut drbg = Drbg::new(&entropy);
    (0..count)
        .map(|_| {
            let mut seed = [0u8; 48];
            drbg.fill(&mut seed);
            seed
        })
        .collect()
}

/// (seed_kem, m, salt) for one request seed, drawn in that order; m has K bytes and salt S bytes
/// (spec section 14).
pub fn kem_inputs<const K: usize, const S: usize>(seed: &[u8; 48]) -> ([u8; 32], [u8; K], [u8; S]) {
    let mut drbg = Drbg::new(seed);
    let mut seed_kem = [0u8; 32];
    let mut m = [0u8; K];
    let mut salt = [0u8; S];
    drbg.fill(&mut seed_kem);
    drbg.fill(&mut m);
    drbg.fill(&mut salt);
    (seed_kem, m, salt)
}

// ---------------------------------------------------------------------------------------------
// Hex and .rsp files
// ---------------------------------------------------------------------------------------------

pub fn from_hex(s: &str) -> Vec<u8> {
    assert!(s.len() % 2 == 0);
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

pub fn hex_lower(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

pub fn hex_upper(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02X}")).collect()
}

/// One `.rsp` entry: its count and its `name = value` fields in file order.
pub struct Entry {
    pub count: usize,
    pub fields: Vec<(String, String)>,
}

impl Entry {
    /// The value of field `name`; panics if absent.
    pub fn get(&self, name: &str) -> &str {
        self.fields
            .iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| v.as_str())
            .unwrap_or_else(|| panic!("count {}: no field {name}", self.count))
    }
    pub fn bytes(&self, name: &str) -> Vec<u8> {
        from_hex(self.get(name))
    }
}

/// Parses `count = N` blocks of `name = value` lines; other lines are ignored.
pub fn parse_rsp(text: &str) -> Vec<Entry> {
    let mut entries = Vec::new();
    let mut cur: Option<Entry> = None;
    for line in text.lines() {
        let Some((k, v)) = line.split_once(" = ") else { continue };
        if k == "count" {
            entries.extend(cur.take());
            cur = Some(Entry { count: v.parse().unwrap(), fields: Vec::new() });
            continue;
        }
        cur.as_mut().expect("field before count").fields.push((k.to_string(), v.to_string()));
    }
    entries.extend(cur);
    entries
}

/// SHA3-256 of `data`.
pub fn sha3_256(data: &[u8]) -> [u8; 32] {
    use sha3::Digest;
    sha3::Sha3_256::digest(data).into()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn aes256_fips197_c3() {
        let key: [u8; 32] = core::array::from_fn(|i| i as u8);
        let pt: [u8; 16] = core::array::from_fn(|i| (i * 0x11) as u8);
        let want = from_hex("8ea2b7ca516745bfeafc49904b496089");
        assert_eq!(Aes256::new(&key).encrypt_block(&pt).to_vec(), want);
    }

    #[test]
    fn drbg_reproduces_request_seeds() {
        let entries = parse_rsp(include_str!("../data/gamgee128_kat_digest.rsp"));
        let seeds = request_seeds(3);
        for (e, s) in entries.iter().zip(seeds.iter()) {
            assert_eq!(s.to_vec(), e.bytes("seed"), "count {}", e.count);
        }
    }
}
