//! The crate's [`Hasher`]: SHAKE256, SHA3-256 and SHA3-512 (FIPS 202) as sponges over the
//! Keccak-f[1600] permutation of the RustCrypto `keccak` crate. This is the only module that uses
//! `keccak`.
//!
//! Each sponge keeps its own state and its own block buffer, and wipes both (with the `zeroize`
//! crate's volatile fill) when it is dropped: a SHA3 call drops its sponge before returning, a
//! SHAKE256 stream when the caller drops it. A SHAKE256 stream keeps its sponge on the heap, so moving
//! the stream moves a pointer and leaves no copy of the state behind. The buffer holds the input not
//! yet absorbed while absorbing, and the current output block while squeezing.

use zeroize::Zeroize;

use crate::hash::Hasher;

/// Rate of SHAKE256 and SHA3-256, in bytes (1600 - 2 * 256 bits).
const RATE_256: usize = 136;
/// Rate of SHA3-512, in bytes (1600 - 2 * 512 bits).
const RATE_512: usize = 72;
/// Domain bits of SHA3 (`01`) followed by the first padding bit, as one byte.
const SHA3_PAD: u8 = 0x06;
/// Domain bits of SHAKE (`1111`) followed by the first padding bit, as one byte.
const SHAKE_PAD: u8 = 0x1F;

/// A Keccak sponge of rate `RATE` bytes.
struct Sponge<const RATE: usize> {
    state: [u64; 25],
    buf: [u8; RATE],
    /// Absorbing: bytes of `buf` filled. Squeezing: bytes of `buf` already read.
    pos: usize,
}

impl<const RATE: usize> Sponge<RATE> {
    const LANES: usize = RATE / 8;

    fn new() -> Self {
        Sponge { state: [0; 25], buf: [0; RATE], pos: 0 }
    }

    /// XORs one block into the rate part of `state` and permutes.
    fn absorb_block(state: &mut [u64; 25], block: &[u8]) {
        for i in 0..Self::LANES {
            let mut lane = [0u8; 8];
            lane.copy_from_slice(&block[8 * i..8 * i + 8]);
            state[i] ^= u64::from_le_bytes(lane);
        }
        keccak::f1600(state);
    }

    fn absorb(&mut self, mut data: &[u8]) {
        if self.pos > 0 {
            let take = core::cmp::min(RATE - self.pos, data.len());
            self.buf[self.pos..self.pos + take].copy_from_slice(&data[..take]);
            self.pos += take;
            data = &data[take..];
            if self.pos < RATE {
                return;
            }
            Self::absorb_block(&mut self.state, &self.buf);
            self.pos = 0;
        }
        while data.len() >= RATE {
            Self::absorb_block(&mut self.state, &data[..RATE]);
            data = &data[RATE..];
        }
        self.buf[..data.len()].copy_from_slice(data);
        self.pos = data.len();
    }

    /// Writes the rate part of the state into `buf`, as the next output block.
    fn output_block(&mut self) {
        for i in 0..Self::LANES {
            self.buf[8 * i..8 * i + 8].copy_from_slice(&self.state[i].to_le_bytes());
        }
        self.pos = 0;
    }

    /// Pads with the domain byte `pad` (pad10*1), absorbs the last block and switches to squeezing.
    fn finish(&mut self, pad: u8) {
        for i in self.pos..RATE {
            self.buf[i] = 0;
        }
        self.buf[self.pos] ^= pad;
        self.buf[RATE - 1] ^= 0x80;
        Self::absorb_block(&mut self.state, &self.buf);
        self.output_block();
    }

    fn squeeze(&mut self, out: &mut [u8]) {
        let mut done = 0;
        while done < out.len() {
            if self.pos == RATE {
                keccak::f1600(&mut self.state);
                self.output_block();
            }
            let take = core::cmp::min(RATE - self.pos, out.len() - done);
            out[done..done + take].copy_from_slice(&self.buf[self.pos..self.pos + take]);
            self.pos += take;
            done += take;
        }
    }
}

impl<const RATE: usize> Drop for Sponge<RATE> {
    fn drop(&mut self) {
        self.state.as_mut_slice().zeroize();
        self.buf.as_mut_slice().zeroize();
        self.pos.zeroize();
    }
}

/// The fixed-length SHA3 output of rate `RATE` on the concatenation of `input`.
fn sha3_fixed<const RATE: usize, const OUT: usize>(input: &[&[u8]]) -> [u8; OUT] {
    let mut sponge = Sponge::<RATE>::new();
    for part in input {
        sponge.absorb(part);
    }
    sponge.finish(SHA3_PAD);
    let mut out = [0u8; OUT];
    sponge.squeeze(&mut out);
    out
}

/// SHAKE256, SHA3-256 and SHA3-512 on the Keccak-f[1600] permutation.
pub struct Sha3;

/// A SHAKE256 output stream of [`Sha3`]; its state and buffer are wiped when it is dropped.
pub struct Shake256Xof {
    sponge: Box<Sponge<RATE_256>>,
}

impl Hasher for Sha3 {
    type Xof = Shake256Xof;

    fn shake256(input: &[&[u8]]) -> Shake256Xof {
        let mut sponge = Box::new(Sponge::<RATE_256>::new());
        for part in input {
            sponge.absorb(part);
        }
        sponge.finish(SHAKE_PAD);
        Shake256Xof { sponge }
    }

    fn read(xof: &mut Shake256Xof, out: &mut [u8]) {
        xof.sponge.squeeze(out);
    }

    fn sha3_256(input: &[&[u8]]) -> [u8; 32] {
        sha3_fixed::<RATE_256, 32>(input)
    }

    fn sha3_512(input: &[&[u8]]) -> [u8; 64] {
        sha3_fixed::<RATE_512, 64>(input)
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    use sha3::Digest;
    use std::string::String;
    use std::vec::Vec;

    fn hex(b: &[u8]) -> String {
        let mut s = String::new();
        for x in b {
            s.push_str(&std::format!("{:02x}", x));
        }
        s
    }

    fn shake256(m: &[u8], n: usize) -> Vec<u8> {
        let mut xof = Sha3::shake256(&[m]);
        let mut out = std::vec![0u8; n];
        Sha3::read(&mut xof, &mut out);
        out
    }

    fn ref_shake256(m: &[u8], n: usize) -> Vec<u8> {
        let mut h = sha3::Shake256::default();
        Update::update(&mut h, m);
        let mut out = std::vec![0u8; n];
        h.finalize_xof().read(&mut out);
        out
    }

    fn ref_sha3_256(m: &[u8]) -> [u8; 32] {
        sha3::Sha3_256::digest(m).into()
    }

    fn ref_sha3_512(m: &[u8]) -> [u8; 64] {
        sha3::Sha3_512::digest(m).into()
    }

    fn message(len: usize) -> Vec<u8> {
        (0..len as u32).map(|i| (i.wrapping_mul(7).wrapping_add(3) ^ (i >> 8)) as u8).collect()
    }

    /// NIST example messages: empty, "abc", the 448-bit and 896-bit alphabet strings, and 200 bytes
    /// of 0xA3 (the 1600-bit message).
    #[test]
    fn sha3_256_kat() {
        assert_eq!(hex(&Sha3::sha3_256(&[b""])), "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a");
        assert_eq!(hex(&Sha3::sha3_256(&[b"abc"])), "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532");
        assert_eq!(
            hex(&Sha3::sha3_256(&[b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"])),
            "41c0dba2a9d6240849100376a8235e2c82e1b9998a999e21db32dd97496d3376"
        );
        assert_eq!(
            hex(&Sha3::sha3_256(&[&[0xa3u8; 200]])),
            "79f38adec5c20307a98ef76e8324afbfd46cfd81b22e3973c65fa1bd9de31787"
        );
    }

    #[test]
    fn sha3_512_kat() {
        assert_eq!(
            hex(&Sha3::sha3_512(&[b""])),
            "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6\
             15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26"
        );
        assert_eq!(
            hex(&Sha3::sha3_512(&[b"abc"])),
            "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e\
             10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0"
        );
        assert_eq!(
            hex(&Sha3::sha3_512(&[b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"])),
            "04a371e84ecfb5b8b77cb48610fca8182dd457ce6f326a0fd3d7ec2f1e91636d\
             ee691fbe0c985302ba1b0d8dc78c086346b533b49c030d99a27daf1139d6e75e"
        );
        assert_eq!(
            hex(&Sha3::sha3_512(&[&[0xa3u8; 200]])),
            "e76dfad22084a8b1467fcf2ffa58361bec7628edf5f3fdc0e4805dc48caeeca8\
             1b7c13c30adf52a3659584739a2df46be589c51ca1a4a8416df6545a1ce8ba00"
        );
    }

    #[test]
    fn shake256_kat() {
        assert_eq!(
            hex(&shake256(b"", 64)),
            "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f\
             d75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be"
        );
        assert_eq!(
            hex(&shake256(b"abc", 32)),
            "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739"
        );
        assert_eq!(
            hex(&shake256(&[0xa3u8; 200], 32)),
            "cd8a920ed141aa0407a22d59288652e9d9f1a7ee0c1e7c1ca699424da84a904d"
        );
    }

    /// Input lengths around the two rates (136 and 72 bytes) and over several blocks.
    const LENGTHS: [usize; 17] = [0, 1, 7, 8, 71, 72, 73, 135, 136, 137, 143, 144, 271, 272, 273, 1000, 4097];

    #[test]
    fn sha3_equals_the_sha3_crate_on_boundary_lengths() {
        for len in LENGTHS {
            let m = message(len);
            assert_eq!(Sha3::sha3_256(&[&m]), ref_sha3_256(&m), "sha3_256 len {len}");
            assert_eq!(Sha3::sha3_512(&[&m]), ref_sha3_512(&m), "sha3_512 len {len}");
        }
    }

    #[test]
    fn shake256_equals_the_sha3_crate_on_boundary_lengths() {
        // Output lengths: below a block, one block, one byte more, and many blocks.
        for len in LENGTHS {
            let m = message(len);
            for n in [0usize, 1, 32, 135, 136, 137, 272, 3088, 10240] {
                assert_eq!(shake256(&m, n), ref_shake256(&m, n), "shake256 len {len} out {n}");
            }
        }
    }

    /// The input split into parts at every position near a block boundary, as the callers pass it
    /// (for example seed || LE32(i) || domain byte), gives the one-part result.
    #[test]
    fn split_inputs_equal_one_part() {
        for len in [0usize, 1, 71, 72, 73, 135, 136, 137, 273, 600] {
            let m = message(len);
            let want_shake = ref_shake256(&m, 300);
            let want256 = ref_sha3_256(&m);
            let want512 = ref_sha3_512(&m);
            for split in [0usize, 1, 2, 70, 71, 72, 73, 134, 135, 136, 137, 138, 272, 400] {
                let s = split.min(len);
                let parts: [&[u8]; 2] = [&m[..s], &m[s..]];
                let mut xof = Sha3::shake256(&parts);
                let mut got = std::vec![0u8; 300];
                Sha3::read(&mut xof, &mut got);
                assert_eq!(got, want_shake, "shake256 len {len} split {s}");
                assert_eq!(Sha3::sha3_256(&parts), want256, "sha3_256 len {len} split {s}");
                assert_eq!(Sha3::sha3_512(&parts), want512, "sha3_512 len {len} split {s}");
            }
            // Many small parts, including empty ones.
            let mut parts: Vec<&[u8]> = Vec::new();
            let mut at = 0;
            let mut step = 0;
            while at < len {
                let n = (step % 5).min(len - at);
                parts.push(&m[at..at + n]);
                at += n;
                step += 1;
            }
            assert_eq!(Sha3::sha3_256(&parts), want256, "sha3_256 len {len} small parts");
            assert_eq!(Sha3::sha3_512(&parts), want512, "sha3_512 len {len} small parts");
        }
    }

    /// Repeated reads of every size, crossing block boundaries, give one stream.
    #[test]
    fn repeated_reads_equal_one_read() {
        let m = message(400);
        let want = ref_shake256(&m, 5000);
        for chunk in [1usize, 3, 8, 64, 135, 136, 137, 271, 1000] {
            let mut xof = Sha3::shake256(&[&m]);
            let mut got = std::vec![0u8; 5000];
            let mut at = 0;
            while at < got.len() {
                let n = chunk.min(got.len() - at);
                Sha3::read(&mut xof, &mut got[at..at + n]);
                at += n;
            }
            assert_eq!(got, want, "chunk {chunk}");
        }
        // Read sizes that change from call to call, with empty reads in between.
        let mut xof = Sha3::shake256(&[&m]);
        let mut got = std::vec![0u8; 5000];
        let mut at = 0;
        let mut k = 0;
        while at < got.len() {
            let n = [0usize, 135, 1, 136, 0, 137, 3, 272][k % 8].min(got.len() - at);
            Sha3::read(&mut xof, &mut got[at..at + n]);
            at += n;
            k += 1;
        }
        assert_eq!(got, want);
    }

    /// The call shapes of the crate, with their domain bytes appended by the caller: the seed streams
    /// (seed || domain), the matrix rows (seed || LE32(i) || 0x04, read whole) and the key-sampler
    /// draws (3 bytes at a time), H, I, G and J.
    #[test]
    fn crate_call_shapes_equal_the_sha3_crate() {
        let seed = message(32);
        for dom in [16u8, 24, 32] {
            let mut xof = Sha3::shake256(&[&seed, &[dom]]);
            let mut a = [0u8; 32];
            let mut b = [0u8; 32];
            Sha3::read(&mut xof, &mut a);
            Sha3::read(&mut xof, &mut b);
            let mut joined = seed.clone();
            joined.push(dom);
            let want = ref_shake256(&joined, 64);
            assert_eq!(&a[..], &want[..32]);
            assert_eq!(&b[..], &want[32..]);
        }
        for i in [0u32, 1, 24703, 81919] {
            for row_bytes in [3088usize, 6144, 10240] {
                let idx = i.to_le_bytes();
                let mut xof = Sha3::shake256(&[&seed, &idx, &[0x04]]);
                let mut got = std::vec![0u8; row_bytes];
                Sha3::read(&mut xof, &mut got);
                let mut joined = seed.clone();
                joined.extend_from_slice(&idx);
                joined.push(0x04);
                assert_eq!(got, ref_shake256(&joined, row_bytes), "row {i}");
            }
        }
        let mut xof = Sha3::shake256(&[&seed]);
        let mut got = Vec::new();
        for _ in 0..300 {
            let mut d = [0u8; 3];
            Sha3::read(&mut xof, &mut d);
            got.extend_from_slice(&d);
        }
        assert_eq!(got, ref_shake256(&seed, 900));

        let ek = message(265_600);
        let mut joined = ek.clone();
        joined.push(1);
        assert_eq!(Sha3::sha3_256(&[&ek, &[1]]), ref_sha3_256(&joined));
        let mut joined = seed.clone();
        joined.push(2);
        assert_eq!(Sha3::sha3_512(&[&seed, &[2]]), ref_sha3_512(&joined));
        let m = message(32);
        let salt = message(32);
        for dom in [0u8, 5] {
            let mut joined = seed.clone();
            joined.extend_from_slice(&m);
            joined.extend_from_slice(&salt);
            joined.push(dom);
            assert_eq!(Sha3::sha3_512(&[&seed, &m, &salt, &[dom]]), ref_sha3_512(&joined));
        }
        let c = message(278_896);
        let mut joined = seed.clone();
        joined.extend_from_slice(&m[..16]);
        joined.extend_from_slice(&c);
        joined.push(3);
        assert_eq!(Sha3::sha3_256(&[&seed, &m[..16], &c, &[3]]), ref_sha3_256(&joined));
    }
}
