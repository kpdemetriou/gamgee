import Aeneas
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import GamgeeRustProof.Dense
import GamgeeRustProof.SpecM
import GamgeeRustProof.Spec
set_option autoImplicit false
set_option maxRecDepth 1000000
section
open Aeneas Aeneas.Std Result
namespace gamgee
/-- **`gf_mul`, translated from the Rust source, is multiplication in `GaloisField 2 8`** (the
field `Concrete.GF256` names), under the byte-to-field map `GfField.byteToGF`, which is a
bijection from bytes and sends xor to addition. The result is again a byte. -/
theorem gf_mul_field (a b : U16) :
    gamgee128.gf.gf_mul a b ⦃ r => r.val < 256 ∧
      GfField.byteToGF r.val = GfField.byteToGF (a.val % 256) * GfField.byteToGF (b.val % 256) ⦄ := by with_reducible apply _root_.gamgee.G_ <;> assumption
end gamgee
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
namespace GfMirror
end GfMirror
namespace GfField
end GfField
namespace gamgee
/-- **`gf_square` is squaring in `GaloisField 2 8`**, and returns a byte. -/
theorem gf_square_field (a : U16) :
    gamgee128.gf.gf_square a ⦃ r => r.val < 256 ∧
      GfField.byteToGF r.val = GfField.byteToGF (a.val % 256) ^ 2 ⦄ := by with_reducible apply _root_.gamgee.Ha <;> assumption
/-- **`gf_inverse` is inversion in `GaloisField 2 8`** (with `0⁻¹ = 0`), and returns a byte. -/
theorem gf_inverse_field (a : U16) :
    gamgee128.gf.gf_inverse a ⦃ r => r.val < 256 ∧
      GfField.byteToGF r.val = (GfField.byteToGF (a.val % 256))⁻¹ ⦄ := by with_reducible apply _root_.gamgee.bLb <;> assumption
end gamgee
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
namespace gamgee
open Gamgee.ReedMuller GfField
end gamgee
namespace gamgee.gamgee128.reed_muller
open Gamgee.ReedMuller GfField
/-- **The translated `gamgee128` encoder writes `e (symbol)`** for the concrete inner code `e`:
block `b` of the output, read as a received word, is `rmEquiv 2 (byteToGF msg[b])`. -/
theorem encode_rmEquiv (msg : Array U8 30#usize) :
    encode msg ⦃ cdw => ∀ b < 30,
      yOf cdw b = (rmEquiv 2 (by norm_num) (byteToGF (msg.val[b]!).val) : Pos 7 2 → ZMod 2) ⦄ := by with_reducible apply _root_.gamgee.gamgee128.reed_muller.bGf <;> assumption
/-- **The translated `gamgee128` decoder returns `e⁻¹ (hadamardDecode y)`**: byte `b` of the output
is the symbol the Hadamard decoder's codeword stands for under the concrete inner code. -/
theorem decode_rmEquiv (cdw : Array U64 120#usize) :
    decode cdw ⦃ out => ∀ b < 30,
      byteToGF (out.val[b]!).val = (rmEquiv 2 (by norm_num)).symm (hadamardDecode (yOf cdw b)) ⦄ := by with_reducible apply _root_.gamgee.gamgee128.reed_muller.bF3 <;> assumption
end gamgee.gamgee128.reed_muller
namespace gamgee.gamgee192.reed_muller
open Gamgee.ReedMuller GfField
/-- **The translated `gamgee192` encoder writes `e (symbol)`** for the concrete inner code `e`:
block `b` of the output, read as a received word, is `rmEquiv 3 (byteToGF msg[b])`. -/
theorem encode_rmEquiv (msg : Array U8 40#usize) :
    encode msg ⦃ cdw => ∀ b < 40,
      yOf cdw b = (rmEquiv 3 (by norm_num) (byteToGF (msg.val[b]!).val) : Pos 7 3 → ZMod 2) ⦄ := by with_reducible apply _root_.gamgee.gamgee192.reed_muller.bH1 <;> assumption
/-- **The translated `gamgee192` decoder returns `e⁻¹ (hadamardDecode y)`**: byte `b` of the output
is the symbol the Hadamard decoder's codeword stands for under the concrete inner code. -/
theorem decode_rmEquiv (cdw : Array U64 240#usize) :
    decode cdw ⦃ out => ∀ b < 40,
      byteToGF (out.val[b]!).val = (rmEquiv 3 (by norm_num)).symm (hadamardDecode (yOf cdw b)) ⦄ := by with_reducible apply _root_.gamgee.gamgee192.reed_muller.bHO <;> assumption
end gamgee.gamgee192.reed_muller
namespace gamgee.gamgee256.reed_muller
open Gamgee.ReedMuller GfField
/-- **The translated `gamgee256` encoder writes `e (symbol)`** for the concrete inner code `e`:
block `b` of the output, read as a received word, is `rmEquiv 3 (byteToGF msg[b])`. -/
theorem encode_rmEquiv (msg : Array U8 56#usize) :
    encode msg ⦃ cdw => ∀ b < 56,
      yOf cdw b = (rmEquiv 3 (by norm_num) (byteToGF (msg.val[b]!).val) : Pos 7 3 → ZMod 2) ⦄ := by with_reducible apply _root_.gamgee.gamgee256.reed_muller.bJR <;> assumption
/-- **The translated `gamgee256` decoder returns `e⁻¹ (hadamardDecode y)`**: byte `b` of the output
is the symbol the Hadamard decoder's codeword stands for under the concrete inner code. -/
theorem decode_rmEquiv (cdw : Array U64 336#usize) :
    decode cdw ⦃ out => ∀ b < 56,
      byteToGF (out.val[b]!).val = (rmEquiv 3 (by norm_num)).symm (hadamardDecode (yOf cdw b)) ⦄ := by with_reducible apply _root_.gamgee.gamgee256.reed_muller.bJE <;> assumption
end gamgee.gamgee256.reed_muller
end
section
namespace GamgeeRust.Mirror
open Gamgee.Fam (KeyCand keySampL keySampYL leW)
open Gamgee.CPA (Params KeyRows Mat)
variable (H : Hasher)
/-- **Key generation is the specified chain**: `seed_ek = (hI (h1 seed_kem).1).2` and the key
rows are `keySampL` on `h3 (hI (h1 seed_kem).1).1`, with `(Y, X)` swapped into `(X, Y)`. -/
theorem keyGenSecrets_eq (P : Params) (k : Byte) (L : ℕ) (hw : 0 < P.w) (seedKem : Bytes 32) :
    keyGenSecrets H P k L seedKem =
      (keySampL P 3 L (h3 H L (hI H (h1 H k seedKem).1).1)).map
        fun yx => ((hI H (h1 H k seedKem).1).2, (yx.2, yx.1)) := by with_reducible apply _root_.GamgeeRust.Mirror.bNu <;> assumption
end GamgeeRust.Mirror
end
section
namespace GamgeeRust.EndToEnd.Budget
open GamgeeRust.EndToEnd
open Gamgee.Fam (keyChain keyFail prgAdv KeyMatOf KeyCands keySampL)
open Gamgee.CPA (Params pr)
open Gamgee.HQCRelation (unif)
end GamgeeRust.EndToEnd.Budget
namespace GamgeeRust.EndToEnd
open Gamgee.Fam (keyChain keyFail prgAdv KeyMatOf KeyCands keySampL)
open Gamgee.CPA (Params pr)
open Gamgee.HQCRelation (unif)
theorem budgetMissProb_thm : budgetMissProb_stmt := by with_reducible apply _root_.GamgeeRust.EndToEnd.bNq <;> assumption
end GamgeeRust.EndToEnd
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee128.vector
open GamgeeRust.Mirror (writeSupport bitsOfWords bitsOfWords_writeSupport)
/-- **The words returned hold `supVec`**: bit `j` is set exactly when `j` is among the first
`weight` support entries. -/
theorem write_support_supVec (s : Std.Array U32 66#usize) (w : Usize) (hw : w.val ≤ 66)
    (hs : ∀ l < w.val, (s.val[l]!).val < 24704) :
    write_support_to_vector s w ⦃ v =>
      bitsOfWords 24704 386 (fun i => (v.val[i.val]!).val) = Gamgee.Fam.supVec 24704 (supL s w.val) ⦄ := by with_reducible apply _root_.gamgee.gamgee128.vector.bHu <;> assumption
end gamgee.gamgee128.vector
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee128.vector
/-- **The translated Rust encryption sampler of `gamgee128` equals `SampleEncrypt128` of the
Lean development**: the support set formed by the first `weight` output entries is
`Gamgee.Sampler.sample 128` applied to the 128-bit little-endian words of the input. -/
theorem support2_from_bytes_eq_sample (bytes : Slice U8) (weight : Usize) (hw1 : 1 ≤ weight.val)
    (hw : weight.val ≤ 66) (hb : 16 * weight.val ≤ bytes.length) :
    support2_from_bytes bytes weight ⦃ y =>
      Gamgee.Sampler.toFin 24704 (img y 0 weight.val) =
        (Gamgee.Sampler.sample 128 (by omega) (words bytes weight.val)).val ⦄ := by with_reducible apply _root_.gamgee.gamgee128.vector.bHl <;> assumption
end gamgee.gamgee128.vector
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee128.vector
open GamgeeRust.Mirror (RowSt rowBody rowLoop)
/-- `sample_support1` is `generate_random_support1`. -/
theorem sample_support1_spec {H X : Type} (hh : hash.Hasher H X) (pos : X → Nat)
    (str : Nat → U8) (hread : StreamRead hh pos str) (xof : X) (w : Usize) (hw : w.val ≤ 66)
    (L : Nat) (stF : RowSt)
    (hrow : rowLoop 24704 16774016 w.val L (cand str (pos xof)) ⟨fun _ => 0, 0, 0⟩ = some stF) :
    sample_support1 hh xof w ⦃ r =>
      (∀ j < 66, (r.1.val[j]!).val = stF.sup j) ∧ pos r.2 = pos xof + 3 * stF.k ⦄ := by with_reducible apply _root_.gamgee.gamgee128.vector.bNT <;> assumption
end gamgee.gamgee128.vector
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace gamgee.gamgee128.reed_solomon
open GfField Gamgee.RSDecode gamgee.rs
/-- The word form: entry `i` of the translated `decode` is `rsDecode` with `α = 0x03`, `T = 7`,
`K = 16`, `n = 30` on the received word. -/
theorem decode_rsDecode (cdw : Std.Array U8 30#usize) :
    gamgee128.reed_solomon.decode cdw ⦃ m => ∀ i : Fin 16,
      byteToGF (m.val[i.val]!).val = rsDecode α 7 16 30 (fun j => byteToGF (cdw.val[j.val]!).val) i ⦄ := by with_reducible apply _root_.gamgee.gamgee128.reed_solomon.ao0 <;> assumption
/-- The translated `encode` is the systematic Reed-Solomon encoder `sysEnc` with `α = 0x03`,
`δ = 7`, `k = 16`, `n = 30`. -/
theorem encode_sysEnc (msg : Std.Array U8 16#usize) :
    gamgee128.reed_solomon.encode msg ⦃ c => ∀ j : Fin 30,
      byteToGF (c.val[j.val]!).val =
        Gamgee.ReedSolomon.sysEnc α 7 16 30 (fun i => byteToGF (msg.val[i.val]!).val) j ⦄ := by with_reducible apply _root_.gamgee.gamgee128.reed_solomon.ao1 <;> assumption
/-- **Round trip.** If `encode msg` returns the codeword `c` and `r` differs from `c` in at most
`7` bytes, the translated `decode` returns `msg`. -/
theorem decode_encode (msg : Std.Array U8 16#usize) (c r : Std.Array U8 30#usize)
    (hc : gamgee128.reed_solomon.encode msg = ok c)
    (hr : hammingDist (fun j : Fin 30 => c.val[j.val]!) (fun j : Fin 30 => r.val[j.val]!) ≤ 7) :
    gamgee128.reed_solomon.decode r ⦃ m => m = msg ⦄ := by with_reducible apply _root_.gamgee.gamgee128.reed_solomon.bNP <;> assumption
end gamgee.gamgee128.reed_solomon
end
section
namespace GamgeeRust.EndToEnd
/-- **Key generation, end to end** (`keygen_stmt`). -/
theorem keygen_thm : keygen_stmt := by with_reducible apply _root_.GamgeeRust.EndToEnd.bNt <;> assumption
/-- **Encapsulation, end to end** (`encaps_stmt`). -/
theorem encaps_thm : encaps_stmt := by with_reducible apply _root_.GamgeeRust.EndToEnd.bNs <;> assumption
/-- **Decapsulation, end to end** (`decaps_stmt`). -/
theorem decaps_thm : decaps_stmt := by with_reducible apply _root_.GamgeeRust.EndToEnd.bNr <;> assumption
end GamgeeRust.EndToEnd
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace gamgee.gamgee192.reed_solomon
open GfField Gamgee.RSDecode gamgee.rs
/-- The word form: entry `i` of the translated `decode` is `rsDecode` with `α = 0x03`, `T = 8`,
`K = 24`, `n = 40` on the received word. -/
theorem decode_rsDecode (cdw : Std.Array U8 40#usize) :
    gamgee192.reed_solomon.decode cdw ⦃ m => ∀ i : Fin 24,
      byteToGF (m.val[i.val]!).val = rsDecode α 8 24 40 (fun j => byteToGF (cdw.val[j.val]!).val) i ⦄ := by with_reducible apply _root_.gamgee.gamgee192.reed_solomon.api <;> assumption
/-- The translated `encode` is the systematic Reed-Solomon encoder `sysEnc` with `α = 0x03`,
`δ = 8`, `k = 24`, `n = 40`. -/
theorem encode_sysEnc (msg : Std.Array U8 24#usize) :
    gamgee192.reed_solomon.encode msg ⦃ c => ∀ j : Fin 40,
      byteToGF (c.val[j.val]!).val =
        Gamgee.ReedSolomon.sysEnc α 8 24 40 (fun i => byteToGF (msg.val[i.val]!).val) j ⦄ := by with_reducible apply _root_.gamgee.gamgee192.reed_solomon.apj <;> assumption
/-- **Round trip.** If `encode msg` returns the codeword `c` and `r` differs from `c` in at most
`8` bytes, the translated `decode` returns `msg`. -/
theorem decode_encode (msg : Std.Array U8 24#usize) (c r : Std.Array U8 40#usize)
    (hc : gamgee192.reed_solomon.encode msg = ok c)
    (hr : hammingDist (fun j : Fin 40 => c.val[j.val]!) (fun j : Fin 40 => r.val[j.val]!) ≤ 8) :
    gamgee192.reed_solomon.decode r ⦃ m => m = msg ⦄ := by with_reducible apply _root_.gamgee.gamgee192.reed_solomon.bN7 <;> assumption
end gamgee.gamgee192.reed_solomon
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee192.vector
open GamgeeRust.Mirror (writeSupport bitsOfWords bitsOfWords_writeSupport)
/-- **The words returned hold `supVec`**: bit `j` is set exactly when `j` is among the first
`weight` support entries. -/
theorem write_support_supVec (s : Std.Array U32 98#usize) (w : Usize) (hw : w.val ≤ 98)
    (hs : ∀ l < w.val, (s.val[l]!).val < 49152) :
    write_support_to_vector s w ⦃ v =>
      bitsOfWords 49152 768 (fun i => (v.val[i.val]!).val) = Gamgee.Fam.supVec 49152 (supL s w.val) ⦄ := by with_reducible apply _root_.gamgee.gamgee192.vector.bJk <;> assumption
end gamgee.gamgee192.vector
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee192.vector
/-- **The translated Rust encryption sampler of `gamgee192` equals `SampleEncrypt224` of the
Lean development**: the support set formed by the first `weight` output entries is
`Gamgee.Sampler.sample 224` applied to the 224-bit little-endian words of the input. -/
theorem support2_from_bytes_eq_sample (bytes : Slice U8) (weight : Usize) (hw1 : 1 ≤ weight.val)
    (hw : weight.val ≤ 98) (hb : 28 * weight.val ≤ bytes.length) :
    support2_from_bytes bytes weight ⦃ y =>
      Gamgee.Sampler.toFin 49152 (img y 0 weight.val) =
        (Gamgee.Sampler.sample 224 (by omega) (words bytes weight.val)).val ⦄ := by with_reducible apply _root_.gamgee.gamgee192.vector.bI9 <;> assumption
end gamgee.gamgee192.vector
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee192.vector
open GamgeeRust.Mirror (RowSt rowBody rowLoop)
/-- `sample_support1` is `generate_random_support1`. -/
theorem sample_support1_spec {H X : Type} (hh : hash.Hasher H X) (pos : X → Nat)
    (str : Nat → U8) (hread : StreamRead hh pos str) (xof : X) (w : Usize) (hw : w.val ≤ 98)
    (L : Nat) (stF : RowSt)
    (hrow : rowLoop 49152 16760832 w.val L (cand str (pos xof)) ⟨fun _ => 0, 0, 0⟩ = some stF) :
    sample_support1 hh xof w ⦃ r =>
      (∀ j < 98, (r.1.val[j]!).val = stF.sup j) ∧ pos r.2 = pos xof + 3 * stF.k ⦄ := by with_reducible apply _root_.gamgee.gamgee192.vector.bOa <;> assumption
end gamgee.gamgee192.vector
end
section
namespace GamgeeRust.EndToEnd.G192
/-- **Key generation, end to end** (`keygen_stmt`). -/
theorem keygen_thm : keygen_stmt := by with_reducible apply _root_.GamgeeRust.EndToEnd.G192.bNm <;> assumption
/-- **Encapsulation, end to end** (`encaps_stmt`). -/
theorem encaps_thm : encaps_stmt := by with_reducible apply _root_.GamgeeRust.EndToEnd.G192.bNl <;> assumption
/-- **Decapsulation, end to end** (`decaps_stmt`). -/
theorem decaps_thm : decaps_stmt := by with_reducible apply _root_.GamgeeRust.EndToEnd.G192.bNk <;> assumption
end GamgeeRust.EndToEnd.G192
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace gamgee.gamgee256.reed_solomon
open GfField Gamgee.RSDecode gamgee.rs
/-- The word form: entry `i` of the translated `decode` is `rsDecode` with `α = 0x03`, `T = 12`,
`K = 32`, `n = 56` on the received word. -/
theorem decode_rsDecode (cdw : Std.Array U8 56#usize) :
    gamgee256.reed_solomon.decode cdw ⦃ m => ∀ i : Fin 32,
      byteToGF (m.val[i.val]!).val = rsDecode α 12 32 56 (fun j => byteToGF (cdw.val[j.val]!).val) i ⦄ := by with_reducible apply _root_.gamgee.gamgee256.reed_solomon.apC <;> assumption
/-- The translated `encode` is the systematic Reed-Solomon encoder `sysEnc` with `α = 0x03`,
`δ = 12`, `k = 32`, `n = 56`. -/
theorem encode_sysEnc (msg : Std.Array U8 32#usize) :
    gamgee256.reed_solomon.encode msg ⦃ c => ∀ j : Fin 56,
      byteToGF (c.val[j.val]!).val =
        Gamgee.ReedSolomon.sysEnc α 12 32 56 (fun i => byteToGF (msg.val[i.val]!).val) j ⦄ := by with_reducible apply _root_.gamgee.gamgee256.reed_solomon.apD <;> assumption
/-- **Round trip.** If `encode msg` returns the codeword `c` and `r` differs from `c` in at most
`12` bytes, the translated `decode` returns `msg`. -/
theorem decode_encode (msg : Std.Array U8 32#usize) (c r : Std.Array U8 56#usize)
    (hc : gamgee256.reed_solomon.encode msg = ok c)
    (hr : hammingDist (fun j : Fin 56 => c.val[j.val]!) (fun j : Fin 56 => r.val[j.val]!) ≤ 12) :
    gamgee256.reed_solomon.decode r ⦃ m => m = msg ⦄ := by with_reducible apply _root_.gamgee.gamgee256.reed_solomon.bOp <;> assumption
end gamgee.gamgee256.reed_solomon
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee256.vector
open GamgeeRust.Mirror (writeSupport bitsOfWords bitsOfWords_writeSupport)
/-- **The words returned hold `supVec`**: bit `j` is set exactly when `j` is among the first
`weight` support entries. -/
theorem write_support_supVec (s : Std.Array U32 130#usize) (w : Usize) (hw : w.val ≤ 130)
    (hs : ∀ l < w.val, (s.val[l]!).val < 82944) :
    write_support_to_vector s w ⦃ v =>
      bitsOfWords 82944 1296 (fun i => (v.val[i.val]!).val) = Gamgee.Fam.supVec 82944 (supL s w.val) ⦄ := by with_reducible apply _root_.gamgee.gamgee256.vector.bLa <;> assumption
end gamgee.gamgee256.vector
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee256.vector
/-- **The translated Rust encryption sampler of `gamgee256` equals `SampleEncrypt288` of the
Lean development**: the support set formed by the first `weight` output entries is
`Gamgee.Sampler.sample 288` applied to the 288-bit little-endian words of the input. -/
theorem support2_from_bytes_eq_sample (bytes : Slice U8) (weight : Usize) (hw1 : 1 ≤ weight.val)
    (hw : weight.val ≤ 130) (hb : 36 * weight.val ≤ bytes.length) :
    support2_from_bytes bytes weight ⦃ y =>
      Gamgee.Sampler.toFin 82944 (img y 0 weight.val) =
        (Gamgee.Sampler.sample 288 (by omega) (words bytes weight.val)).val ⦄ := by with_reducible apply _root_.gamgee.gamgee256.vector.bKZ <;> assumption
end gamgee.gamgee256.vector
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee256.vector
open GamgeeRust.Mirror (RowSt rowBody rowLoop)
/-- `sample_support1` is `generate_random_support1`. -/
theorem sample_support1_spec {H X : Type} (hh : hash.Hasher H X) (pos : X → Nat)
    (str : Nat → U8) (hread : StreamRead hh pos str) (xof : X) (w : Usize) (hw : w.val ≤ 130)
    (L : Nat) (stF : RowSt)
    (hrow : rowLoop 82944 16754688 w.val L (cand str (pos xof)) ⟨fun _ => 0, 0, 0⟩ = some stF) :
    sample_support1 hh xof w ⦃ r =>
      (∀ j < 130, (r.1.val[j]!).val = stF.sup j) ∧ pos r.2 = pos xof + 3 * stF.k ⦄ := by with_reducible apply _root_.gamgee.gamgee256.vector.bOt <;> assumption
end gamgee.gamgee256.vector
end
section
namespace GamgeeRust.EndToEnd.G256
/-- **Key generation, end to end** (`keygen_stmt`). -/
theorem keygen_thm : keygen_stmt := by with_reducible apply _root_.GamgeeRust.EndToEnd.G256.bNp <;> assumption
/-- **Encapsulation, end to end** (`encaps_stmt`). -/
theorem encaps_thm : encaps_stmt := by with_reducible apply _root_.GamgeeRust.EndToEnd.G256.bNo <;> assumption
/-- **Decapsulation, end to end** (`decaps_stmt`). -/
theorem decaps_thm : decaps_stmt := by with_reducible apply _root_.GamgeeRust.EndToEnd.G256.bNn <;> assumption
end GamgeeRust.EndToEnd.G256
end
