# Gamgee

Gamgee is a code-based post-quantum key encapsulation mechanism (KEM) that is provably IND-CCA secure against classical and quantum attackers.[^cca] Its security reduces to syndrome decoding over unstructured linear codes,[^decoding] a problem that has [resisted every efficient attack since 1962](#why-decoding-is-hard). We provide proofs of its security, its failure rate and its implementation, machine-checked in about 100,000 lines of Lean. They include a proof that the Rust implementation computes the scheme byte for byte,[^rust] linking the security reduction to the implementation.[^chain]

Gamgee can be thought of as a generalisation of HQC, the code-based KEM selected by NIST for standardisation, with the quasi-cyclic structure removed. It keeps HQC's codes, hash functions and transform, and HQC is provably a special case of it.[^special] Like Classic McEliece, Gamgee avoids cyclic structure. Unlike Classic McEliece, it does not depend on a special family of codes being indistinguishable from random ones: its public matrix is uniformly random. An attacker therefore has no imposed algebraic structure in the public matrix to exploit. The quantum attack disclosed in November 2026 exploited algebraic structure in module lattices and did not improve attacks on unstructured lattices.[^cirg]

Several of the proofs apply beyond Gamgee. The largest is a machine-checked proof that the salted Fujisaki-Okamoto transform with implicit rejection is IND-CCA secure in the quantum random-oracle model, for any underlying encryption scheme.[^fo] HQC uses this transform, so the theorem applies to HQC and to any other KEM built the same way. The repository also contains reusable tools for quantum random-oracle proofs, a method for bounding decryption failure under dependent noise, verified Reed-Solomon and Reed-Muller decoders and classical and quantum search-to-decision reductions for decoding. They are listed with their theorems under [contributions beyond Gamgee](#contributions-beyond-gamgee).

To our knowledge, Gamgee is the first code-based KEM with a machine-checked IND-CCA proof in the quantum random-oracle model, the first with a machine-checked bound on its decryption-failure rate, and the first whose key generation, encapsulation and decapsulation are all proved against its specification.[^firsts]

| | `gamgee128` | `gamgee192` | `gamgee256` |
|---|---|---|---|
| NIST security category[^nist] | 1 | 3 | 5 |
| Best known classical attack, estimated[^classical] | 2^145.6 | 2^217.7 | 2^282.4 |
| NIST's classical reference for the category | 2^143 | 2^207 | 2^272 |
| Best known quantum attack, estimated[^quantum] | 2^112.0 | 2^176.9 | 2^241.9 |
| NIST's quantum reference for the category | 2^93 | 2^157 | 2^221 |
| Decryption failure, proved bound[^failure] | 2^-133.7 | 2^-206.7 | 2^-265.4 |
| Public key | 265,600 bytes | 786,464 bytes | 1,327,136 bytes |
| Ciphertext | 278,896 bytes | 739,224 bytes | 1,744,544 bytes |

## Installing

The Rust crate is `gamgee` on crates.io:

```sh
cargo add gamgee
```

The Python package is `gamgee-kem` on PyPI, and the module it installs is `gamgee`:

```sh
pip install gamgee-kem
```

The Python package requires Python 3.10 or later. Where no prebuilt package exists for a platform, `pip` builds from source, which requires Rust 1.85 or later.

## Using the Rust crate

Each parameter set is a module (`gamgee::gamgee128`, `gamgee::gamgee192` or `gamgee::gamgee256`) with the same interface. `keygen` and `encaps` take a random number generator that implements `rand_core::CryptoRng`, as the crate has no source of randomness of its own.

```rust
use gamgee::gamgee128::{decaps, encaps, keygen};

let (ek, dk) = keygen(&mut rng);      // encapsulation key, decapsulation key
let (ss, ct) = encaps(&ek, &mut rng); // shared secret, ciphertext
let ss2 = decaps(&dk, &ct);           // equal to ss
```

Keys, ciphertexts and shared secrets are distinct types, and the decapsulation key and the shared secret are wiped when dropped. Enable the `hazmat` feature for deterministic forms used in tests and known-answer files. The crate requires Rust 1.85 or later and contains no `unsafe` code.

## Using the Python package

Each parameter set is a submodule (`gamgee.gamgee128`, `gamgee.gamgee192` or `gamgee.gamgee256`) with the same functions. Every argument and result is `bytes`. `keygen` and `encaps` draw their randomness from the operating system's generator.

```python
from gamgee import gamgee128

public_key, secret_key = gamgee128.keygen()
shared_secret, ciphertext = gamgee128.encaps(public_key)
assert gamgee128.decaps(secret_key, ciphertext) == shared_secret
```

An input of the wrong length raises `ValueError`. `decaps` never fails on a ciphertext of the right length: on a modified ciphertext, `decaps` returns a key unrelated to the sender's shared secret.

```python
try:
    gamgee128.encaps(public_key[:-1])
except ValueError:
    pass

tampered = bytes([ciphertext[0] ^ 1]) + ciphertext[1:]
assert gamgee128.decaps(secret_key, tampered) != shared_secret
```

The package is built with PyO3 from the Rust crate. The bindings are not covered by the machine-checked proofs. The Rust crate wipes its own copies of the decapsulation key and the shared secret, but the `bytes` objects returned to Python are managed by the interpreter, which does not wipe them. See `python/README.md` for the full interface, instructions for building from source and the tests.

## Gamgee among post-quantum KEMs

| | Structured | Unstructured |
|---|---|---|
| **Lattices** | ML-KEM | FrodoKEM |
| **Codes** | HQC, BIKE, Classic McEliece[^mceliece] | **Gamgee** |

Structured schemes use algebraic structure to represent keys compactly. Cryptanalysts have repeatedly exploited that structure.[^structure] In 2010, an algebraic attack broke McEliece variants that used structured codes to reduce key sizes. In November 2026, the Cryptography Incident Review Group assessed a quantum quasi-polynomial-time algorithm for module-lattice problems. The group said the asymptotic improvement "comes from exploiting the kind of algebraic structure used in these standards". The same work found no improved attack on unstructured lattices, which the group called "meaningful evidence in support of the post-quantum security of mainstream unstructured-lattice systems".[^cirg]

The attack is far from practical, and it concerns lattices, not codes. It is an example of how attacks can improve when there is algebraic structure to exploit. FrodoKEM uses unstructured lattices, but code-based schemes have had no mainstream unstructured counterpart. Alekhnovich proposed encryption from random codes in 2003,[^alekhnovich] but there was no concrete instantiation, and sizes were estimated at several megabytes.[^estimate] Gamgee instantiates that approach.

## Why Gamgee

At Gamgee's smallest parameter set, the public key is 266 KB and the ciphertext is 279 KB, compared with a few kilobytes for HQC or ML-KEM. We designed Gamgee as one component of a composite key exchange for secrets that must remain protected if any single cryptographic assumption fails. We did not design it to replace HQC or ML-KEM in a TLS handshake.

A composite key exchange runs several KEMs side by side and derives the session key from all of their shared secrets, so security holds as long as one component remains secure.[^combiner] A composite is stronger when its components share few assumptions. ML-KEM, HQC and BIKE all get their small sizes from algebraic structure, so a combination of them still depends on algebraic structure. The group that reviewed the lattice results recommends "hybrids that combine schemes based on different mathematical foundations" and "additional public-key cryptosystems based on diverse designs, even at some cost in efficiency".[^cirg]

| Component | Hardness assumption | Algebraic structure |
|---|---|---|
| X448 | Elliptic-curve discrete logarithms | Not post-quantum |
| FrodoKEM | Learning with errors over plain lattices | None |
| Gamgee | Syndrome decoding of random linear codes | None |

An attacker must then solve three problems with no known relation between them. FrodoKEM is the unstructured lattice component. No unstructured code-based component was available, because HQC and BIKE are quasi-cyclic and Classic McEliece depends on Goppa codes being indistinguishable from random codes. Gamgee is designed to be that component.

At the lowest security level, the three components total about 564 KB per exchange, nearly all of it from Gamgee.

## Why decoding is hard

Given a syndrome for a random binary linear code, syndrome decoding seeks a low-weight error vector with that syndrome. The general problem is NP-hard,[^np] and the best known attacks at Gamgee's parameters still refine information-set decoding, which Prange published in 1962.

Over more than fifty years, refinements have reduced the constant in the exponent, but the cost remains exponential in the number of errors. For decoding at half the minimum distance, the cost is 2^(0.1207n) with Prange's algorithm and 2^(0.0966n) with the best classical refinement.[^isd] Known quantum algorithms give about a square-root speed-up, to 2^(0.0587n).[^quantum-isd]

## Gamgee and HQC

HQC uses multiplication by a quasi-cyclic matrix to keep its keys to a few kilobytes. Gamgee uses a uniformly random matrix expanded from a 32-byte seed and retains HQC's error-correcting codes, hash functions and transform.

- **HQC is a special case of Gamgee.** Substituting HQC's quasi-cyclic matrix for the random matrix in Gamgee's formulas yields HQC's keys and ciphertexts (`HQC.hqc_is_special_case`).[^special]
- **Public-key distinguishability.** In the plain cyclic setting, a parity test distinguishes the public key from random (`cyclic_parity_advantage`), and HQC restricts parity to exclude that test. For Gamgee, no test on a public-key row has any distinguishing advantage (`gamgee_test_no_advantage`).[^leak]

Attacks that exploit cyclic structure do not apply to Gamgee.[^hqc-relation]

## Contributions beyond Gamgee

| Result | Who can use it | Lean theorem |
|---|---|---|
| IND-CCA security of the salted Fujisaki-Okamoto transform with implicit rejection in the quantum random-oracle model, for any underlying encryption scheme, with linear dependence on the failure rate[^fo] | Any KEM using the transform, including HQC | `qIndCcaBound_polyBSim` |
| The same bound in terms of quantum query rounds, a stand-in for the circuit-depth limit NIST uses to define its categories | Security arguments under a depth limit | `QIndCcaBoundDepth` |
| Quantum proof tools for semi-classical one-way-to-hiding with classical oracles, parallel query rounds, simulation of a random function by random polynomials in runs with measurements and programming of a seed-expanded matrix[^toolkit] | Formal proofs in the quantum random-oracle model | `O2H.semiClassicalO2HPrefix`, `QROM.seqPresents`, `QROM.simPerfect_of_kWiseUniform`, `Fam.seededProgramming` |
| Failure bounds under dependent, fixed-weight noise, with every number checked by Lean's kernel | Failure analysis of other code-based schemes | `DFR.negAssoc`, `DFR.measureChange`, `DFR.conditionalTilt_of_layout` |
| Distance of the fixed-weight sampler from the ideal distribution for any word width | HQC and other schemes using this sampler | `Sampler.tv_le` |
| Correctness proofs for Reed-Solomon and Reed-Muller decoders | Verified software using these codes | `RSDecode.rsDecode_correct`, `ReedMuller.hadamardDecode_spec` |
| Classical and quantum reductions from decision to search for decoding unstructured codes[^s2d] | Other schemes based on decoding random codes | `Join.gamgee128_explicit_le_search`, `Quantum.gamgee128_qsearch` |
| Quantum Goldreich-Levin theorem with an explicit decoder using one copy of the attacker's quantum advice | Search-to-decision arguments against quantum attackers | `QuantumGL.quantumGLBound_explicit` |

[docs/claims.md](docs/claims.md) lists every claim with its theorem, its assumptions and the closest published work.

## What the proofs depend on

1. **Decoding hardness.** The only hardness assumption is that decoding random linear codes at these sizes is hard for classical and quantum computers. The costs of the best known attacks are estimates ([docs/parameters.md](docs/parameters.md)).
2. **The random-oracle model.** Two of the scheme's hash functions and the matrix expansion function are modelled as random functions that a quantum attacker can query in superposition.
3. **Pseudorandomness of the hash functions used to derive keys and randomness.** Each use contributes an explicit term to the bounds.
4. **Lean's kernel and its three standard axioms.** The axioms are `propext`, `Quot.sound` and `Classical.choice`.
5. **Arguments outside Lean.** The running time of each reduction, the applicability of the quantum circuit model to real quantum computers and the connection between the security theorem and the Rust correctness theorem are argued on paper.[^chain]

The proofs make no assumptions about cyclic, quasi-cyclic or algebraic structure or about the similarity of structured codes to random codes, and the failure analysis does not assume that the noise bits are independent.

## Scope of the proofs

| Covered | Not covered |
|---|---|
| IND-CCA security via a reduction to decoding, for one key pair and one challenge | Multi-user and multi-target security |
| Decryption-failure rate for every public matrix and every message | Concrete security level from the proofs, given the loose reductions[^loose] |
| Values computed by the Rust code for all three parameter sets | Timing. Constant-time behaviour is covered by tests only[^ct] |
| | Power, electromagnetic and fault attacks |
| | Compiled binary. The Rust compiler and the tools that translate Rust into Lean are trusted |
| | Hash module, which is tested against a reference library |
| | Dependencies and the supply chain |
| | Python bindings, which are glue code outside the proofs |
| | Whether the Lean statements match the claims on this page. See `Front.lean` and the specification files |

## What is in this repository

| Folder | Contents |
|---|---|
| `rust/` | The Rust crate `gamgee`, with all three parameter sets, known-answer tests and their digests |
| `lean/` | The Lean proofs, in two stages. Stage 1 (`GamgeeProof`): failure bounds, passive and chosen-ciphertext security (classical and quantum), the links to search decoding and the relation to HQC. Stage 2 (`GamgeeRustProof`): the Rust code translated into Lean, with proofs that key generation, encapsulation and decapsulation match the scheme of stage 1 byte for byte across all three parameter sets, and that their parts (field arithmetic, both codes and both samplers) compute the functions used in the security proof |
| `docs/` | The byte-level specification, the claims page and the parameter sheet |
| `python/` | Python bindings for the Rust crate, built with PyO3, with tests |
| `scripts/` | `reproduce.sh`, which runs the checks described under Checking it yourself |

`lean/` contains two Lean libraries, `GamgeeProof` for stage 1 and `GamgeeRustProof` for stage 2, and Lean checks all of their files in full. Each of the two folders, `lean/GamgeeProof/` and `lean/GamgeeRustProof/`, includes the following files:

- **The specification** (`SpecM.lean` and `Spec.lean`, two files because of Lean's module system). These files contain the definitions that the public theorems use, such as the scheme, the security games and the parameter sets, with their doc comments. In stage 2, they include the Lean translation of the Rust code.
- **The front ends** (`Front.lean`). Each public theorem is stated here in full, with a one-line proof from the proof files, including the theorems named in this README and on the claims page.
- **The proof files and the certificates.** `DenseM.lean`, `Dense.lean` and, in stage 1, `Close.lean` contain the proofs. In stage 1, `C001.lean` to `C108.lean` contain the numeric certificates of the failure bounds.

The readable parts are the specification, about 450 KB (7,700 lines) in stage 1 and 660 KB (15,300 lines) in stage 2, and the front ends, 79 KB (1,500 lines) and 20 KB (350 lines). Read the front ends first, then the definitions they use in the specification. The doc comments in the specification are explanations that Lean does not check, and some are informal proof sketches.

Lean checks that each statement in the front ends follows from the proof files. Each folder also includes `Claims.lean`, which repeats the same statements without proofs so Lean reads them from the specification alone. `lean/comparator-GamgeeProof.json` and `lean/comparator-GamgeeRustProof.json` configure the optional comparator check below. The two stages are built from `lean/lakefile.toml`, with stage 2 depending on stage 1, and `lean/lean-toolchain` pins Lean to `v4.37.0-rc1`.

The definitions in the specification build on three pinned public libraries, so checking every detail means following them into those libraries. `lean/lakefile.toml` and `lean/lake-manifest.json` pin Mathlib at tag `v4.37.0-rc1` and CSLib Frontier (`https://github.com/cslib-community/cslib-frontier`) at commit `47b55328bb591b440c5433f1925cc964d7e7bc9f`. The Aeneas Lean library, used in stage 2, is copied into `lean/vendor/aeneas/` with a small patch for this Lean version. Its `NOTICE` lists the upstream commit and every change.

## Checking it yourself

You need Rust 1.85 or later, elan (Lean's version manager), Python 3 (only for the Python bindings and what `scripts/reproduce.sh` runs, which uses the standard library), `git`, `curl` and network access for the crates, the pinned Lean libraries and Mathlib's prebuilt files. Allow about 11 GB of free disk space, plus 1.2 GB for the optional comparator. The Lean step takes most of the time, so the times below are given relative to the full Lean build of both stages. `rust/Cargo.lock` pins the crate's dependencies to the tested versions. When you run `lake build` yourself, Lake runs one job per core unless `LEAN_NUM_THREADS` is set, and each job needs memory, so set `LEAN_NUM_THREADS` to the number of jobs that fit in memory.

- Rust: run `cargo test --release --features hazmat` in `rust/`. This takes about a thirtieth as long as the Lean build, including compilation.
- Lean: in `lean/`, run `lake exe cache get` to download the pinned libraries and Mathlib's prebuilt files, then run `lake build GamgeeProof.Front` for stage 1 and `lake build GamgeeRustProof.Front` for stage 2. Each build checks the specification, the proof files and the front ends. In stage 1, most of the time is spent checking the certificates in parallel. `scripts/reproduce.sh lean` runs these commands, prints the axioms each public theorem depends on and checks that each lists only Lean's three standard axioms. With three jobs, you will need about 20 GB of peak memory while Lake checks the three largest certificate files at once, and the largest single Lean process uses 11 GB. You will also need about 10 GB of disk space, plus 0.5 GB for Mathlib downloads. If you have less memory, set `LEAN_NUM_THREADS=1` and expect the build to take about three times as long, estimated from the processor time of a three-job build.
- Comparator (optional): after the Lean step, run `scripts/reproduce.sh comparator` as the same non-root user. It builds `Claims.lean`, exports the theorems of `Front.lean` and the statements of `Claims.lean`, then runs Lean's `lake comparator` on each stage. The comparator checks that each theorem has the same statement as in `Claims.lean` and uses only the three standard axioms, and it runs Lean's kernel again on the exported terms. That second kernel run takes place in a bubblewrap sandbox, so you need bubblewrap (Linux only) and a non-root user. The build it reads from is not sandboxed (see below). Stage 2 takes about a tenth as long as the Lean build. In stage 1, Lean's kernel checks all 108 certificates again on one core, taking about two and a half times as long as the Lean build, and the comparator accepts every theorem, which makes the comparator the longest step.
- Everything at once: `scripts/reproduce.sh` runs every step except the comparator. Compared with the Lean build, the Rust tests take about a thirtieth as long, all 100 known-answer counts of each set about a quarter, and the whole run about 1.3 times as long.

**Reading a successful run.** When the Lean step passes, Lean's kernel has accepted every proof, so each statement in the front ends follows from the proof files and uses only the three standard axioms. Those statements use the definitions in the specification and the three libraries. The run does not show that those statements say what the claims page says they do: you judge that by reading the specification and the front ends. In `Front.lean`, Lean reads each statement with the proof files loaded, so a declaration in a proof file could in principle change how a statement is parsed or elaborated, for example by adding notation or an instance. The comparator step closes that gap by checking that each theorem proved in `Front.lean` has exactly the statement that Lean reads in `Claims.lean`, which imports only the specification, so no proof file can affect how Lean reads the statement. It also repeats the axiom check and runs Lean's kernel a second time on the exported terms, separately from the build. The exports come from your own `lean` build, which runs outside any sandbox, so the step assumes that the files being built did not tamper with that build. The proof files and certificates contain no command that defines or runs its own code during the build, such as `#eval`, `run_cmd`, `initialize`, `macro`, `elab` or `syntax`. You can confirm this with the `grep` command in `lean/README.md`. What lies outside Lean altogether is listed under Scope of the proofs.

## Credits

Gamgee builds directly on Alekhnovich's random-code encryption scheme and on HQC by the HQC team, reusing HQC's codes, hash functions and transform. The proofs use Lean and Mathlib, and the quantum and Fujisaki-Okamoto parts build on CSLib Frontier. We thank the Lean, Mathlib and CSLib Frontier communities.

## References

- M. Alekhnovich. More on average case vs approximation complexity. FOCS 2003.
- E. Berlekamp, R. McEliece, H. van Tilborg. On the inherent intractability of certain coding problems. IEEE Transactions on Information Theory, 1978.
- HQC specification, version 5.1, 9 November 2026.
- I. Damgård, S. Park. How practical is public-key encryption based on LPN and Ring-LPN? ePrint 2012/699.
- T. Debris-Alazard, P. Gaborit, R. Neveu, O. Ruatta. A Minrank-based encryption scheme à la Alekhnovich-Regev. arXiv 2510.07584, ePrint 2025/1879 (Eurocrypt 2026).
- D. Unruh. Post-quantum verification of Fujisaki-Okamoto. ASIACRYPT 2020, ePrint 2020/962.
- CatCrypt-core, ML-KEM proofs in Lean (quantum random oracle proof for ML-KEM-512, classical proofs for ML-KEM-512, 768 and 1024), 2026. github.com/spitters/CatCrypt-core.
- Almeida et al. Formally verifying Kyber, Episode V. CRYPTO 2024, ePrint 2024/843.
- Hofheinz, Hövelmanns, Kiltz. A modular analysis of the Fujisaki-Okamoto transformation. TCC 2017, ePrint 2017/604.
- Hövelmanns, Kiltz, Schäge, Unruh. Generic authenticated key exchange in the quantum random oracle model. PKC 2020, ePrint 2018/928.
- Hülsing, Rijneveld, Song. Mitigating multi-target attacks in hash-based signatures. PKC 2016, ePrint 2015/1256.
- Zhandry. Secure identity-based encryption in the quantum random oracle model. CRYPTO 2012, ePrint 2012/076.
- Ambainis, Hamburg, Unruh. Quantum security proofs using semi-classical oracles. CRYPTO 2019, ePrint 2018/904.
- Ho, Fournet, Protzenko, Naehrig et al. Scaling verification of cryptographic software with Aeneas, Rust, and Lean. Draft technical report, arXiv 2609.15648, 2026.
- CSLib Frontier, Lean library, 2026 (search-to-decision reduction for learning with errors with prime modulus; a classical one-step lemma for the salted Fujisaki-Okamoto transform; HQC's fixed-weight sampler; IND-CPA for HQC's ideal core). github.com/cslib-community/cslib-frontier.
- L. Glabush, K. Hövelmanns, D. Stebila. On the multi-target security of post-quantum key encapsulation mechanisms. IACR Communications in Cryptology, vol. 3 no. 1, 2026, ePrint 2025/343.
- N. Bindel, M. Hamburg, K. Hövelmanns, A. Hülsing, E. Persichetti. Tighter proofs of CCA security in the quantum random oracle model. TCC 2019, ePrint 2019/590.
- D. J. Bernstein. Understanding binary-Goppa decoding. IACR Communications in Cryptology, vol. 1, no. 1, 2024.
- M. Brain, C. Cid, R. Player, W. Robson. Verifying Classic McEliece: examining the role of formal methods in post-quantum cryptography standardisation. CBCrypto 2022, LNCS 13839, pp. 21-36, 2023.
- J. Liu, K.-L. Pan, X. Shi, M.-H. Tsai, B.-Y. Wang, B.-Y. Yang. Functional verification of additive FFT assembly implementations in code-based PQC. ePrint 2026/2307.
- K. Kreuzer, D. Unruh. The Oneway to Hiding Theorem. Archive of Formal Proofs, 2025.
- K. Heidler, D. Unruh. Formalizing the one-way to hiding theorem. CPP 2025.
- M. Adcock, R. Cleve. A quantum Goldreich-Levin theorem with cryptographic applications. STACS 2002.
- Hirotomo, Takita, Kakei, Kuzuno, Mohri, Shiraishi. Machine-checked verification of an IND-CPA proof for HQC.PKE in EasyCrypt. CANDAR 2026.
- M. Barbosa, M. Kannwischer, T. Lim, P. Schwabe, P.-Y. Strub. Formally verified correctness bounds for lattice-based cryptography. ePrint 2025/1562 (CCS 2025).
- Cryptography Incident Review Group. Initial assessment of Anthropic's findings on lattice cryptography. 30 November 2026. https://cirg.org/statements/1/
- E. Prange. The use of information sets in decoding cyclic codes. IRE Transactions on Information Theory, 1962.
- G. Kachigar, J.-P. Tillich. Quantum information set decoding algorithms. PQCrypto 2017, arXiv 1703.00263.
- D. J. Bernstein. Grover vs. McEliece. PQCrypto 2010.
- J.-C. Faugère, A. Otmani, L. Perret, J.-P. Tillich. Algebraic cryptanalysis of McEliece variants with compact keys. EUROCRYPT 2010.
- R. Cramer, L. Ducas, B. Wesolowski. Short Stickelberger class relations and application to Ideal-SVP. EUROCRYPT 2017, ePrint 2016/885.
- W. Castryck, T. Decru. An efficient key recovery attack on SIDH. EUROCRYPT 2023, ePrint 2022/975.
- D. Stehlé. ML-KEM's failure probability is tiny, provably. ePrint 2026/3104.

## Licence

Code and proofs: MIT or Apache-2.0, at your choice (`LICENSE-MIT`, `LICENSE-APACHE`). Documents in `docs/`: CC-BY-4.0 (`docs/LICENSE`).

## Status and citing

This is version 1.0.0 of Gamgee, released on 8 December 2026. Please cite it as:

> Phil Demetriou. Gamgee: a code-based key encapsulation mechanism with machine-checked proofs, version 1.0.0, 2026. https://github.com/kpdemetriou/gamgee

[^cca]: In the random-oracle model for classical attackers and the quantum random-oracle model for quantum ones. The theorems are `CCA.gamgee128_cca` and `QCCA.gamgee128_qcca`, with `Fam.gamgee192_qcca` and `Fam.gamgee256_qcca` and their classical counterparts for the other sets. They are reductions: an attacker with a given advantage yields a decoder with a related one.
[^decoding]: The main theorems assume the decision form of the problem. The step to search decoding is proved for classical attackers whose randomness is fair coins and for quantum attackers whose start state can be prepared again.
[^failure]: `DFR.dfr_le`, `DFR.dfr_le_192` and `DFR.dfr_le_256`. The bound holds for every public matrix and every message, including a message chosen after seeing the public key, and is for ideal sampling. The real samplers' distance from ideal is a separate proved term, at most 2^-98, 2^-194 and 2^-257, and is included in the security theorems.
[^rust]: `GamgeeRust.EndToEnd.keygen_thm`, `encaps_thm` and `decaps_thm`, for each set. The proofs assume that every hash call returns the true SHA-3 or SHAKE256 value and that key sampling finishes within its candidate budget, which fails with probability at most 2^-1000. They cover the values the code computes and do not cover its timing.
[^chain]: Two links are machine-checked: the security of the scheme as defined in Lean, and the equality between the Rust code's output and that scheme. Joining them into a statement about the security of the running code is argued on paper.
[^firsts]: By a literature check at the time of release. The closest earlier work for each claim is in section 8 of [docs/claims.md](docs/claims.md). Machine-checked proofs of all three kinds exist for lattice-based KEMs.
[^nist]: By estimates of the cost of the best known attacks, which are not theorems. See [docs/parameters.md](docs/parameters.md).
[^classical]: Bit operations, for one target, on the ciphertext instance, which is the cheaper of the two. At `gamgee192` and `gamgee256` this is the Stern estimate. At `gamgee128` it is the lowest of the Stern estimate (2^153.1) and two recent sieving-based preprints, which were evaluated only at that set. See [docs/parameters.md](docs/parameters.md).
[^quantum]: Quantum gates under NIST's circuit-depth limit of 2^64, for the cheapest known quantum decoding attack that needs no quantum memory, on the ciphertext instance, counting every gate as NIST's AES figures do. Counting one gate per Toffoli gives a lower bound of 2^103.5, 2^168.4 and 2^233.4. No published cost model exists for these attacks, and the figures come from our own circuit model. See [docs/parameters.md](docs/parameters.md).
[^mceliece]: Classic McEliece has no cyclic structure. Its structure is in the choice of code: binary Goppa codes, which must be indistinguishable from random codes.
[^structure]: Faugère, Otmani, Perret and Tillich (2010) on McEliece variants with compact keys. Cramer, Ducas and Wesolowski (2017) on short vectors in ideal lattices of cyclotomic fields, by a quantum algorithm. Castryck and Decru (2023) on SIDH, using the torsion-point images the protocol exchanges.
[^cirg]: Cryptography Incident Review Group, "Initial Assessment of Anthropic's Findings on Lattice Cryptography", 30 November 2026, https://cirg.org/statements/1/. The statement says the attack "falls far short of compromising the current NIST standards" and recommends continuing the transition to post-quantum cryptography.
[^alekhnovich]: M. Alekhnovich, "More on average case vs approximation complexity", FOCS 2003.
[^estimate]: Debris-Alazard, Gaborit, Neveu and Ruatta (2025): "No actual instantiation of Alekhnovich's scheme has been proposed in the literature. However, we estimate the sizes as several megabytes."
[^combiner]: This repository contains Gamgee alone. It does not include a combiner, and the proofs do not extend to a composite.
[^np]: Berlekamp, McEliece and van Tilborg (1978). NP-hardness concerns worst cases, whereas the hardness of random instances is an assumption.
[^isd]: Exponents for half-distance decoding, at the worst code rate, from Kachigar and Tillich (2017), Table 1: Prange 0.1207, Dumer 0.1164, May-Meurer-Thomae 0.1114, Becker-Joux-May-Meurer 0.1019, May-Ozerov 0.0966. At Gamgee's error weights, which are far below half the minimum distance, the exponent of the cost is proportional to the weight, which is much smaller than the code length.
[^quantum-isd]: Bernstein (2010) for the quantum form of Prange's algorithm, with exponent 0.0603, and Kachigar and Tillich (2017) for 0.0587.
[^special]: For HQC's key, ciphertext and decryption-input formulas, before the truncation HQC applies to the second part of its ciphertext.
[^leak]: The parity statement is a property of the ring that HQC works in and is not an attack on HQC.
[^hqc-relation]: This is not a proof that Gamgee is at least as hard to break as HQC. No reduction between the cyclic and the random decoding problems is known in either direction. `hqc_attacker_from_gamgee` shows that an attacker recovering Gamgee keys for every matrix would recover HQC keys.
[^fo]: `qIndCcaBound_polyBSim`. In the variant proved, one hash of the public-key hash, the message and the salt yields both the key and the encryption coins, and the rejection hash takes the public-key hash, a secret seed and the whole ciphertext, salt included. To our knowledge, this is the first machine-checked proof of a salted Fujisaki-Okamoto transform in the quantum random-oracle model, and the first machine-checked proof of a transform of this type in that model in which the failure rate enters linearly. In the other machine-checked proofs we know of, it appears under a square root. On paper, Glabush, Hövelmanns and Stebila (2026) analyse a salted transform with a linear term.
[^toolkit]: These extend existing formalisations: one-way-to-hiding in Isabelle (Kreuzer and Unruh) and in Lean (CatCrypt-core), and the query model of CSLib Frontier.
[^s2d]: Not a first: CSLib Frontier has a machine-checked search-to-decision reduction for learning with errors, which at modulus 2 covers learning parity with noise.
[^loose]: The quantum bound at `gamgee128` is informative up to about 2^60 hash queries, against the 2^64 at which generic quantum search succeeds for any scheme with a 128-bit message. Figures for all three sets are in [docs/claims.md](docs/claims.md).
[^ct]: By tracking secrets under Valgrind and by reading the compiled machine code, on the tested builds.
