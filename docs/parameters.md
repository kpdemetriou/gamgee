# Gamgee parameter sets

This page gives the three parameter sets, their sizes, their proved failure bounds and the estimated cost of the best known attacks. The byte-level definition is in [spec.md](spec.md). What is proved, and under which assumptions, is in [claims.md](claims.md).

Every figure has one of three labels:
- **Definition:** fixed by the set's definition.
- **Proved:** a Lean theorem, named in the table.
- **Estimate:** an attack-cost estimate from the named tool, with no proof behind it.

## Definitions

| | `gamgee128` | `gamgee192` | `gamgee256` |
|---|---|---|---|
| NIST category (target) | 1 | 3 | 5 |
| Code length n (bits of every key, ciphertext and matrix row) | 24,704 | 49,152 | 82,944 |
| Key weight w and encryption weight wr | 66 | 98 | 130 |
| Grid: key rows a, ciphertext rows b, columns per block c | 86, 90, 3 | 128, 120, 3 | 128, 168, 3 |
| Reed-Solomon code (n1, k) over GF(256), correctable symbols | (30, 16), 7 | (40, 24), 8 | (56, 32), 12 |
| Reed-Muller RM(1,7), repetitions | 2 | 3 | 3 |
| Message and salt (bytes) | 16, 16 | 24, 24 | 32, 32 |
| Encryption seed theta (bytes) | 32 | 64 | 64 |
| Sampler word width (bits) | 128 | 224 | 288 |
| Seeds and shared secret (bytes) | 32 | 32 | 32 |

## Sizes (bytes)

Public key = 32 + a n / 8. Ciphertext = b n / 8 + n1 128 mult / 8 + salt.

| | `gamgee128` | `gamgee192` | `gamgee256` |
|---|---|---|---|
| Public key | 265,600 | 786,464 | 1,327,136 |
| Ciphertext | 278,896 | 739,224 | 1,744,544 |
| Public key plus ciphertext | 544,496 | 1,525,688 | 3,071,680 |
| Secret key | 32 | 32 | 32 |
| Public matrix, expanded from a 32-byte seed and never sent | 76,285,952 | 301,989,888 | 859,963,392 |

## Failure rate (proved)

Upper bound on the probability that decapsulating an honest ciphertext gives the wrong key, for every public matrix and every message, including a message chosen after seeing the key. Probabilities are over the keys and the encryption randomness.

| | `gamgee128` | `gamgee192` | `gamgee256` |
|---|---|---|---|
| Target | 2^-128 | 2^-192 | 2^-256 |
| Proved bound | 2^-133.701 | 2^-206.736 | 2^-265.415 |
| Margin under the target (bits) | 5.70 | 14.74 | 9.41 |
| Lean theorem | `Gamgee.DFR.dfr_le`, `Gamgee.DFR.dfr_adaptive_le` | `Gamgee.DFR.dfr_le_192`, `Gamgee.DFR.dfr_adaptive_le_192` | `Gamgee.DFR.dfr_le_256`, `Gamgee.DFR.dfr_adaptive_le_256` |

The bound has the form C(n1, m) (N / 2^160)^m, where m = (n1 - k)/2 + 1 is the number of bad blocks needed for a failure and N comes from a numeric certificate that Lean's kernel checks in full. The figures are based on ideal sampling. The real samplers' distance from ideal is proved separately and carried by the security theorems:

| | `gamgee128` | `gamgee192` | `gamgee256` |
|---|---|---|---|
| Encryption sampler distance from ideal (proved) | at most 2^-98 | at most 2^-194 | at most 2^-257 |
| Key sampler running out of candidates (proved) | at most 2^-3471 | at most 2^-2296 | at most 2^-1000 |

## Attack estimates (classical, log2 of bit operations)

Estimated single-target costs of information-set decoding for the key instance and the ciphertext instance. The reference is NIST's cost of key search on AES at the same category.

| | `gamgee128` | `gamgee192` | `gamgee256` |
|---|---|---|---|
| NIST reference | 143 | 207 | 272 |
| Key instance, Stern | 153.7 | 218.38 | 282.99 |
| Ciphertext instance, Stern | 153.1 | 217.67 | 282.42 |

- Stern estimates are from CryptographicEstimators 2.1.1, except the `gamgee192` ciphertext estimate, which comes from an adjusted cost model with no estimator run.
- At `gamgee128`, we also ran the scripts of two recent, unrefereed preprints on sieving-based decoding (ePrint 2026/633 and ePrint 2026/1498) at our parameters. The lowest estimate, 2^145.6 for the ciphertext (2^146.2 for the key), comes from the sieving variant in ePrint 2026/633's accounting. In ePrint 2026/1498's accounting, sieving is worse than Stern, and its newer Stern variant gives 2^149.1 for the key (an upper bound). The authors disagree on the cost of a sieving step. The lowest estimate is about 2.6 bits above NIST's reference, before any allowance for attacking many ciphertexts at once, which neither script models without cyclic structure.

## Attack estimates (quantum)

- At `gamgee128`, in our own circuit model, quantum decoding is estimated to cost about 2^103.5 to 2^112.6 gates, and quantum search over the 128-bit message about 2^94 gates. No published model exists for these attacks. Against NIST's depth-limited definition of the 128-bit level, these estimates are 10.5 to 19.6 bits above the current reference.
- Estimated costs (log2 of quantum gates) of the cheapest known quantum decoding attack that needs no quantum memory, at a maximum circuit depth of 2^64. The reference is NIST's quantum cost of key search on AES in the same category: 2^157, 2^221 and 2^285 gates divided by the depth limit. The first count includes every gate, as NIST's AES figures do. The second counts one gate per Toffoli and is a lower bound in this model.

| | `gamgee128` | `gamgee192` | `gamgee256` |
|---|---|---|---|
| NIST reference | 93 | 157 | 221 |
| Key instance, every gate | 112.60 | 177.58 | 242.45 |
| Ciphertext instance, every gate | 111.97 | 176.87 | 241.86 |
| Key instance, lower bound | 104.17 | 169.13 | 233.97 |
| Ciphertext instance, lower bound | 103.54 | 168.42 | 233.40 |

- Generic quantum search over the message takes about 2^64, 2^96 and 2^128 queries for the three sets. The security proofs are meaningful up to about 2^60.4, 2^92.4 and 2^124.4 queries (see claims.md, section 6). These are reductions, whereas the decoding costs above are estimates.

## Timings

| | Key generation | Encapsulation | Decapsulation |
|---|---|---|---|
| `gamgee128` | 1 | 6.3 | 7.4 |
| `gamgee192` | 4.4 | 29 | 33 |
| `gamgee256` | 9.7 | 97 | 110 |

The figures are indicative ratios of median times over 10, 5 and 3 runs for the three sets, from a release build on one core, with key generation at `gamgee128` as 1. Key generation expands only the rows of the public matrix selected by the secret, while encapsulation expands every row. The public matrix is regenerated from its seed whenever needed, so decapsulation, which repeats key generation and encryption, takes about as long as the other two combined.
