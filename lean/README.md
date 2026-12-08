# lean/

This folder contains the machine-checked proofs for Gamgee, written in Lean 4 with Mathlib. They cover its three parameter sets, `gamgee128`, `gamgee192` and `gamgee256`. The scheme is defined byte by byte in [docs/spec.md](../docs/spec.md). See [docs/claims.md](../docs/claims.md) for every headline theorem with its assumptions.

The proofs come in two stages. Stage 1 (the library `GamgeeProof` in `GamgeeProof/`) contains the proofs about the scheme. Stage 2 (the library `GamgeeRustProof` in `GamgeeRustProof/`) contains the Lean translation of the Rust crate in `rust/` and the proofs that it computes the stage 1 scheme. Building the two libraries checks every public theorem, and each theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice` and `Quot.sound`), which all of Mathlib uses. The proofs use no `sorry`, added axioms or `native_decide`.

## What's in each folder

| File | What it contains | Who reads it |
|---|---|---|
| `SpecM.lean`, `Spec.lean` | The specification: the definitions the public theorems use, with their doc comments (including the Lean translation of the Rust code in stage 2). There are two files because module-system files and ordinary files cannot be mixed in one file | A person |
| `Front.lean` | Every public theorem, stated in full, each with a one-line proof from the proof files | A person |
| `DenseM.lean` and `Dense.lean` (both stages), `Close.lean` (stage 1) | The proofs | Lean |
| `C001.lean` to `C108.lean` (stage 1) | The numeric certificates of the failure bounds, which Lake checks in parallel | Lean |
| `Claims.lean` | The statements of `Front.lean`, with `sorry` in place of each proof, read from the specification alone: the challenge for the comparator check | Lean's comparator |

`comparator-GamgeeProof.json` and `comparator-GamgeeRustProof.json` configure Lean's `lake comparator` for each stage: the challenge (`Claims.lean`), the solution (`Front.lean`), the public theorems and the permitted axioms. `vendor/aeneas/` is a copy of the Aeneas Lean library used by stage 2. Its `NOTICE` lists the upstream commit and the changes made for this Lean version, recorded in `vendor/aeneas.patch`.

The definitions in the specification build on Mathlib, CSLib Frontier and the Aeneas library, so check those libraries at the pinned versions below to inspect everything in full.

## Which theorems to read first

To check that the theorems say what the release claims, read the statements in `Front.lean` and the definitions they use in `SpecM.lean` and `Spec.lean`; there is no need to read the proofs.

1. The failure bounds: `Gamgee.DFR.dfr_le`, `Gamgee.DFR.dfr_le_192` and `Gamgee.DFR.dfr_le_256`, and `Gamgee.DFR.dfr_adaptive_le` and its siblings when the message may depend on the key. Each bound uses a numeric certificate that Lean's kernel recomputes in full. `Gamgee.DFR.Asym.dfrFamily_le` proves that the failure rate decays exponentially along a parameter family.
2. Chosen-ciphertext security at `gamgee128`: `Gamgee.CCA.gamgee128_cca` (classical, in the random oracle model) and `Gamgee.QCCA.gamgee128_qcca` (quantum, in the quantum random oracle model). The theorems for the other two sets are `Gamgee.Fam.gamgee192_cca`, `Gamgee.Fam.gamgee256_cca`, `Gamgee.Fam.gamgee192_qcca` and `Gamgee.Fam.gamgee256_qcca`, and the forms with the real key derivation from the 32-byte seed end in `_realKeys`. They depend on a quantum theorem for the salted Fujisaki-Okamoto transform with implicit rejection, `qIndCcaBound_polyBSim`.
3. The reductions to plain search decoding of random codes: `Gamgee.Join.gamgee128_explicit_le_search` (classical), `Gamgee.Quantum.gamgee128_qsearch` and `Gamgee.QCCA.gamgee128_qcca_search` (quantum), and their versions for the other sets.
4. The relation to HQC: HQC is exactly a special case of Gamgee's formulas, before HQC truncates the second ciphertext part (`HQC.hqc_is_special_case`).
5. The Rust code (stage 2): `GamgeeRust.EndToEnd.keygen_thm`, `encaps_thm` and `decaps_thm`, and the same names under `GamgeeRust.EndToEnd.G192` and `GamgeeRust.EndToEnd.G256`, prove that the translated key generation, encapsulation and decapsulation output the exact bytes of the Lean scheme. Their parts are proved equal to the definitions used in the security proofs, such as `gamgee.gf_mul_field` for field arithmetic and `reed_solomon.decode_rsDecode` for the Reed-Solomon decoder, whose model is proved correct up to its radius (`Gamgee.RSDecode.rsDecode_correct`).

See [docs/claims.md](../docs/claims.md) for the full table, with the theorem for each claim and each set.

## What is not proved here

- The hardness of decoding random codes is an assumption, and the attack costs quoted for it are estimates ([docs/parameters.md](../docs/parameters.md)).
- The internals of the hash functions (SHAKE256, SHA3-256 and SHA3-512) are idealised or carried as named pseudorandomness terms.
- Bit packing and the serialisation of keys and ciphertexts, outside the end-to-end theorems of stage 2, are covered by the Rust tests and the known-answer files.
- That the compiled Rust binary behaves like its Lean translation, and the tools that make the translation, are trusted. Stage 2 was translated with Charon at commit `e24d723784bbaf54f33165d3b50ef1fe056de168`, using the Rust toolchain `nightly-2026-11-25`, and Aeneas at commit `7d2dc3990a5947c7769da8ef5e16c028fc49b592`.
- Argued on paper only: the running time of each reduction, that the quantum circuit model captures real quantum computers, and the step joining the security theorems to the theorems about the Rust code.

## Building

`lean-toolchain` pins the Lean version (`v4.37.0-rc1`). `lakefile.toml` and `lake-manifest.json` pin every dependency to an exact commit: Mathlib at tag `v4.37.0-rc1` and CSLib Frontier (`https://github.com/cslib-community/cslib-frontier`) at commit `47b55328bb591b440c5433f1925cc964d7e7bc9f`, with the Aeneas library from `vendor/aeneas/`.

You need `git`, `curl` and elan, Lean's version manager, which installs the pinned Lean version. Lake runs one job per core by default, so set `LEAN_NUM_THREADS` to the number of jobs that fit in memory (`scripts/reproduce.sh` uses three). With three parallel Lean jobs, you will need 9.7 GB of disk space in `lean/.lake` and 0.4 GB in `vendor/aeneas/.lake`, plus 0.5 GB for Mathlib's downloaded files. Memory use peaks at about 20 GB while Lake checks the three largest certificate files at the same time, and the largest single Lean process uses 11 GB.

```
cd lean/
lake exe cache get              # fetches the pinned dependencies and Mathlib's prebuilt files
lake build GamgeeProof.Front    # stage 1
lake build GamgeeRustProof.Front  # stage 2
```

Do not build Mathlib from source: run `lake exe cache get` to download its prebuilt files. Most of the build time is spent on the stage 1 certificate files, which Lake spreads across the available cores. Stage 1 takes about six sevenths of the build time, and stage 2 the rest. A successful build finishes with no errors, though it prints well over a thousand warnings, mostly deprecated library names and unused or unreachable tactics. Check the last lines for the result: `lake build` ends with `Build completed successfully`, and `scripts/reproduce.sh lean` ends its summary with `PASS  lean: Lean proofs built from scratch (stage 1, then stage 2), no sorry, 137 public theorems with only the three standard axioms`.

From the repository root, `scripts/reproduce.sh lean` runs the same commands, prints the axioms of every public theorem named in the two `comparator-*.json` files and checks that each uses only the three standard axioms. After that, run `scripts/reproduce.sh comparator` as the same non-root user. It builds `Claims.lean`, exports both modules from the build and runs Lean's `lake comparator` on both stages. The comparator checks that each theorem in `Front.lean` has the same statement as in `Claims.lean` (which imports only the specification) and uses only the permitted axioms. It runs Lean's kernel again on the exported terms in a bubblewrap sandbox, so you need bubblewrap and a non-root user. The build it reads from is not sandboxed, so you rely on the files being built not tampering with that build. The files of the two libraries contain no command that defines or runs its own code during the build. In this folder, the following command prints nothing:

```
grep -nwE '#eval|#exit|run_cmd|run_elab|run_meta|initialize|elab|elab_rules|macro|macro_rules|syntax|implemented_by|extern' GamgeeProof/*.lean GamgeeRustProof/*.lean
```

For stage 2, the comparator step takes about a tenth as long as the Lean build of both stages. For stage 1, Lean's kernel checks all 108 certificates again on one core, which takes about two and a half times as long as the Lean build, and the comparator accepts every theorem.
