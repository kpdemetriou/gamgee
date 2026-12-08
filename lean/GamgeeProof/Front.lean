import CslibFrontier.Computability.QueryComplexity.Quantum.MeasuredPrefix
import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQueryUpdate
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Salted.Correctness
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Control.Monad.StateT
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Quantum.HadamardTransform
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Languages.Probabilistic.RandomOracle.Represented
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import GamgeeProof.Close
import GamgeeProof.SpecM
import GamgeeProof.Spec
set_option autoImplicit false
set_option maxRecDepth 1000000
section
open Matrix
namespace Gamgee
variable {F : Type*} [CommRing F]
end Gamgee
namespace HQC
variable {F : Type*} [CommRing F] {n : ℕ} [NeZero n]
open Instance
/-- **HQC is the special case (spec section 13).** For every `n ≥ 1`, over any
commutative ring of characteristic 2 (HQC: bits), and for all `h, x, y, r1, r2, e` and every
codeword `cw` (padded to length `n`): on the instance `M = Rot(h)`, `X_t = X^-t x`,
`Y_t = X^-t y`, `R1_0 = sigma(r1)`, `R2_0 = sigma(r2)`, `E[t][0] = e[t]`, codeword bit `t` at
cell `(t, 0)`, the general scheme's values equal HQC's:
`S_0 = s`, `sigma(U_0) = u`, `V[t][0] = v_t` and the decryption input at `(t, 0)` is `(v - u*y)_t`,
where `s = x + h*y`, `u = r1 + h*r2`, `v = cw + s*r2 + e`. -/
theorem hqc_is_special_case [CharP F 2] (h x y r1 r2 e cw : ZMod n → F) :
    let s := s x y h
    let u := u r1 r2 h
    let v := v cw s r2 e
    Gamgee.S (M h) (X x) (Y y) 0 = s ∧
    sigma (Gamgee.U (M h) (R1 r1) (R2 r2) 0) = u ∧
    (∀ t, Gamgee.V (M h) (X x) (Y y) (R2 r2) (CW cw) (E e) t 0 = v t) ∧
    (∀ t, Gamgee.noisy (M h) (X x) (Y y) (R1 r1) (R2 r2) (CW cw) (E e) t 0 = (v - cmul u y) t) := by with_reducible apply _root_.HQC.bED <;> assumption
section Quotient
open Polynomial
end Quotient
end HQC
end
section
open Matrix
namespace Gamgee
namespace ReedMuller
open Decoding
variable {m mult : ℕ}
/-- **Inner decoder, Hadamard form.** The Hadamard decoder meets `InnerDecoderSpec`. -/
theorem hadamardDecode_spec : InnerDecoderSpec (code m mult) (hadamardDecode (m := m) (mult := mult)) := by with_reducible apply _root_.Gamgee.ReedMuller.bsz <;> assumption
end ReedMuller
end Gamgee
end
section
open Polynomial Finset Function
namespace Gamgee
namespace RSDecode
variable {F : Type*} [Field F] [DecidableEq F]
/-- **Correctness of the decoder model.** If the received word `r` differs from the systematic
encoding of `msg` in at most `T` symbols, the model returns `msg`. -/
theorem rsDecode_correct [CharP F 2] {α : F} (hα0 : α ≠ 0) {T K : ℕ}
    (hinj : ∀ i j : ℕ, i < 2 * T + K → j < 2 * T + K → α ^ i = α ^ j → i = j)
    (msg : Fin K → F) (r : Fin (2 * T + K) → F)
    (hr : hammingDist (ReedSolomon.sysEnc α T K (2 * T + K) msg) r ≤ T) :
    rsDecode α T K (2 * T + K) r = msg := by with_reducible apply _root_.Gamgee.RSDecode.Oq <;> assumption
end RSDecode
end Gamgee
end
section
open Matrix Finset
open scoped ENNReal
namespace Gamgee.HQCRelation
section Common
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end Common
section Embedding
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
variable {n : ℕ} [NeZero n]
/-- **HQC corollary.** Let `A` be any (possibly randomised) Gamgee key-recovery attacker
for `a = card ρ ≥ 1` rows, length `n ≥ 1` and weight `w`, and `i₀` any row. The HQC attacker
"given `(h, s)`, run `plant w i₀ A` on the matrix `circulant h` and the target row `s`" succeeds
against HQC's key problem (`hqcWin`) with probability at least the average over uniform `h` of
`A`'s success against Gamgee with the matrix `circulant h`. In particular, if `A` succeeds with
probability at least `ε` for every matrix, the HQC attacker succeeds with probability at least
`ε`. -/
theorem hqc_attacker_from_gamgee (w : ℕ) [Nonempty (WVec (ZMod n) w)] (i₀ : ρ)
    (A : Matrix (ZMod n) (ZMod n) (ZMod 2) → (ρ → ZMod n → ZMod 2) → PMF (ρ → Cand (ZMod n))) :
    (Fintype.card (ZMod n → ZMod 2) : ℝ≥0∞)⁻¹ * ∑ h : ZMod n → ZMod 2,
        keyWin w (HQC.circulant h) A ≤
      hqcWin w (fun h t => plant w i₀ A (HQC.circulant h) t) := by with_reducible apply _root_.Gamgee.HQCRelation.bM5 <;> assumption
end Embedding
section Cyclic
variable {n : ℕ} [NeZero n]
/-- **Parity breaks the plain cyclic problem.** For every `n ≥ 1` and every weight
`w ≤ n` (so that weight-`w` vectors exist), the parity test accepts a real HQC public key `(h, s)`
with probability exactly `1`, and a uniform `(h, s)` with probability exactly `1/2`. So its
distinguishing advantage against the plain decisional cyclic key problem is exactly `1/2`.

HQC's actual assumption (decisional quasi-cyclic syndrome decoding) is stated with a parity
restriction exactly to exclude this test, so this is not an attack on HQC as specified; it shows
only that the unrestricted cyclic problem is easy to distinguish. -/
theorem cyclic_parity_advantage (w : ℕ) (hw : w ≤ n) :
    cycReal (n := n) w (parityTest w) = 1 ∧ cycIdeal (n := n) (parityTest w) = 1 / 2 := by with_reducible apply _root_.Gamgee.HQCRelation.bM3 <;> assumption
end Cyclic
section Unstructured
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- **No advantage for tests on the row alone.** For every `1 ≤ w ≤ n` and every test
`T` (possibly randomised) that looks only at the public row `S`, not at the matrix `M`, `T`
accepts a real Gamgee row `S = x + y M` (uniform `M`, uniform weight-`w` secrets) and a uniform row
with exactly the same probability: advantage exactly `0`.

Scope: this covers only tests that ignore `M`, and one row at a time. A test that also looks at
`M` (or at several rows with their common `M`) is exactly what Gamgee's decoding assumption is
about; that is an assumption, not something proven here. `w ≥ 1` is needed so that `y ≠ 0`, and
`w ≤ n` so that weight-`w` secrets exist. -/
theorem gamgee_test_no_advantage (w : ℕ) (hw1 : 1 ≤ w) (hwn : w ≤ Fintype.card ι)
    (T : (ι → ZMod 2) → ℝ≥0∞) :
    gamReal w T = gamIdeal T := by with_reducible apply _root_.Gamgee.HQCRelation.bM4 <;> assumption
end Unstructured
end Gamgee.HQCRelation
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
section Fiber
variable {n w : ℕ}
end Fiber
variable (P : Params)
/-- **Measure change.** For every `0 < q < 1` and `m`:
`P(A_d) ≤ H_d P_Bern(A_d)`. -/
theorem measureChange {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) : MeasureChange P q m := by with_reducible apply _root_.Gamgee.DFR.M5 <;> assumption
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
variable {N : ℕ}
theorem negAssoc (N k : ℕ) : NegAssoc N k := by with_reducible apply _root_.Gamgee.DFR.bkX <;> assumption
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
namespace Tilt
section BitAverages
variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
end BitAverages
section Conditioning
variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
variable (owner : X → Option I)
variable (useBit : I → X → Prop) [∀ i, DecidablePred (useBit i)]
end Conditioning
section Incidence
variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
variable (U : I → X → Prop) [∀ i, DecidablePred (U i)]
end Incidence
section Blocks
end Blocks
section Physical
open ReedMuller
variable (P : Params) (d : Idx)
variable {m : ℕ} (S : Fin m → Blk P)
end Physical
open ReedMuller
end Tilt
/-- **Conditional tilt for any injective layout**: if distinct block positions sit at distinct
grid cells (key row, block column) and every support has an even, nonzero number of cells, the
conditional tilt bound holds at every Bernoulli rate `0 ≤ q ≤ 1/2` and every order `m`. -/
theorem conditionalTilt_of_layout (P : Params) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (m : ℕ)
    (hinj : Function.Injective fun t : ReedMuller.Pos 7 P.mult => (P.row t, P.col t))
    (hW : ∀ d : Idx, Even (Wd P d) ∧ 0 < Wd P d) : ConditionalTilt P q m := by with_reducible apply _root_.Gamgee.DFR.aeF <;> assumption
end Gamgee.DFR
end
section
namespace Gamgee.DFR
section General
variable (P : Params)
open Gamgee.ReedMuller
end General
/-- **The failure bound at `gamgee128`.** -/
theorem dfr_le
    (α : Concrete.GF256) (hα : orderOf α = 255)
    (e : Concrete.GF256 ≃ ReedMuller.code 7 gamgee128.mult)
    (M : Matrix (Fin gamgee128.n) (Fin gamgee128.n) (ZMod 2))
    (msg : Fin 16 → Concrete.GF256) :
    prob (FAIL α e M msg) ≤ (2 : ℝ) ^ (-(133701 : ℝ) / 1000) := by with_reducible apply _root_.Gamgee.DFR.bMs <;> assumption
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
/-- **The `BAD` bound at `gamgee128`**: the probability over uniform keys and encryption supports
that more than `delta = 7` of the 30 blocks are bad is at most `2^(-133.701)`. -/
theorem bad_le :
    prob (BAD (P := gamgee128) ((gamgee128.n1 - 16) / 2)) ≤ (2 : ℝ) ^ (-(133701 : ℝ) / 1000) := by with_reducible apply _root_.Gamgee.DFR.IA <;> assumption
section General
variable {P : Params}
end General
/-- **Message-adaptive failure bound at `gamgee128`**, both shapes.

(i) For every randomised chooser `ch` that sees the whole sample `ω` (keys and encryption
randomness) and returns a distribution over `(e, M, msg)`: the average over uniform `ω` of the
chooser's probability of a triple at which decryption fails is at most `2^(-133.701)`.

(ii) HHK: for `e` and `M` any functions of the keys, the average over uniform keys of the
maximum over messages of the probability over uniform encryption randomness that decryption
fails is at most `2^(-133.701)`. -/
theorem dfr_adaptive_le (α : Concrete.GF256) (hα : orderOf α = 255) :
    (∀ ch : Ω gamgee128 → PMF (Choice gamgee128),
      avg (fun ω => ((ch ω).toOuterMeasure {x | FAIL α x.1 x.2.1 x.2.2 ω}).toReal) ≤
        (2 : ℝ) ^ (-(133701 : ℝ) / 1000)) ∧
    (∀ (e : Key gamgee128 → Concrete.GF256 ≃ code 7 gamgee128.mult)
        (M : Key gamgee128 → Matrix (Fin gamgee128.n) (Fin gamgee128.n) (ZMod 2)),
      avg (fun K : Key gamgee128 => Finset.univ.sup' Finset.univ_nonempty
          fun msg : Fin 16 → Concrete.GF256 =>
            prob fun β : Fin gamgee128.n1 → Blk gamgee128 => FAIL α (e K) (M K) msg (K, β)) ≤
        (2 : ℝ) ^ (-(133701 : ℝ) / 1000)) := by with_reducible apply _root_.Gamgee.DFR.bMp <;> assumption
/-- Deterministic choice from the whole sample `ω`: for all functions `e`, `M`, `msg` of `ω`,
`prob (FAIL α (e ω) (M ω) (msg ω) ω) ≤ 2^(-133.701)`. -/
theorem dfr_adaptive_det_le (α : Concrete.GF256) (hα : orderOf α = 255)
    (e : Ω gamgee128 → Concrete.GF256 ≃ code 7 gamgee128.mult)
    (M : Ω gamgee128 → Matrix (Fin gamgee128.n) (Fin gamgee128.n) (ZMod 2))
    (msg : Ω gamgee128 → Fin 16 → Concrete.GF256) :
    prob (fun ω => FAIL α (e ω) (M ω) (msg ω) ω) ≤ (2 : ℝ) ^ (-(133701 : ℝ) / 1000) := by with_reducible apply _root_.Gamgee.DFR.bku <;> assumption
/-- Deterministic choice from the keys `(X, Y)` only. -/
theorem dfr_adaptive_key_le (α : Concrete.GF256) (hα : orderOf α = 255)
    (e : Key gamgee128 → Concrete.GF256 ≃ code 7 gamgee128.mult)
    (M : Key gamgee128 → Matrix (Fin gamgee128.n) (Fin gamgee128.n) (ZMod 2))
    (msg : Key gamgee128 → Fin 16 → Concrete.GF256) :
    prob (fun ω : Ω gamgee128 => FAIL α (e ω.1) (M ω.1) (msg ω.1) ω) ≤
      (2 : ℝ) ^ (-(133701 : ℝ) / 1000) := by with_reducible apply _root_.Gamgee.DFR.bMo <;> assumption
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.Sampler
open Gamgee.DFR (Supp prob)
/-- **Ideal draws give exactly uniform supports**: every weight-`w` support has exactly `w!`
preimages, and every event has its uniform probability. -/
theorem uniform_of_ideal (n w : ℕ) : UniformOfIdeal n w := by with_reducible apply _root_.Gamgee.Sampler.bNj <;> assumption
/-- **Distance from ideal**: for every event on `r` independent supports, the sampler's probability
and the uniform probability differ by at most `U^r - 1`. -/
theorem tv_le {n w : ℕ} (k : ℕ) (hw : w ≤ n) : TvLe n w k hw := by with_reducible apply _root_.Gamgee.Sampler.bNi <;> assumption
end Gamgee.Sampler
end
section
open Finset
namespace Gamgee.Sampler
/-- The factor for an event on 48 supports (`2 c m`, `c = 3`, `m = 8`), 128-bit words. -/
theorem gamgee128_factor48 : U 24704 66 128 ^ 48 ≤ 1 + 1 / 2 ^ 100 := by with_reducible apply _root_.Gamgee.Sampler.bNh <;> assumption
end Gamgee.Sampler
end
section
open Finset
namespace Gamgee.Sampler
open Gamgee.DFR (Supp prob avg avg_prod Key Ω BAD gamgee128 bad_le)
open Gamgee.HQCRelation (WVec unif)
open Gamgee.CPA (pr pr_bind_unif pr_pure randd Rand suppEquiv P128)
/-- **The encryption sampler's distance at gamgee128**: at `P128` (`b = 90`, so 180 supports) with
128-bit words, any test on the encryption randomness distinguishes the real sampler from the ideal
`randd` with advantage at most `2^-98`. -/
theorem P128_randW_tv (D : Rand P128 → Bool) :
    |pr ((unif ((Fin P128.b → Words 128 P128.wr) × (Fin P128.b → Words 128 P128.wr))).bind
        fun u => PMF.pure (D (randW P128 128 u))) - pr ((randd P128).bind fun r => PMF.pure (D r))| ≤
      1 / 2 ^ 98 := by with_reducible apply _root_.Gamgee.Sampler.bNg <;> assumption
end Gamgee.Sampler
end
section
open Gamgee.DFR (avg)
open Gamgee.CPA
open Gamgee.S2D (Dist DistC realPc idealPc realPCc idealPCc decWin decWinC lChoice lChoiceC p0)
namespace Gamgee.Join
section Params
variable {P : Params} {c : ℕ}
end Params
section Dom
open Gamgee.Sampler (Dominated)
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
end Dom
open Gamgee.Sampler (Words sampleW randW randW_dominated likelihood_le U_nonneg one_le_U)
section Programs
variable {P : Params} {Pos Msg σ : Type} {c1 c2 : ℕ} (C : Code Pos Msg P.a P.b)
  (A : CoinAdversary P Pos Msg σ c1 c2)
end Programs
section General
variable {P : Params} {Pos Msg : Type} (C : Code Pos Msg P.a P.b)
end General
set_option linter.constructorNameAsVariable false in
/-- **(c) at `gamgee128`, feasible form, one number of masks.** With `A`, `DKc`, `DCc` and
`e0 > 0`: if the random-choice key decoder with `l = lChoice 24704 e0`
succeeds with probability `βK < (1 - 2^-24704) e0 / 4 / 172` and the random-choice ciphertext
decoder with `l = lChoiceC 24704 e0` with probability `βC < e0 / 4 / 180`, then
`|Pr[CPA] - 1/2| < 176 (e0 + delta + 2^-95)`. -/
theorem gamgee128_explicit_le_search (α : Concrete.GF256)
    (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult) {σ : Type} {c1 c2 : ℕ}
    (A : CoinAdversary P128 Pos128 Msg128 σ c1 c2) {cK cC : ℕ}
    (eK : Coin cK ≃ CoinsK P128 128 c1 c2) (eC : Coin cC ≃ CoinsC P128 128 c1 c2)
    (e0 : ℝ) (he0 : 0 < e0) (βK βC : ℝ)
    (hmK : mixWinK P128.w (lChoice P128.n e0) P128.a (DKc (code128 α e) A 128 eK) ≤ βK)
    (hmC : mixWinC P128.wr (lChoiceC P128.n e0) P128.b (DCc (code128 α e) A 128 eC) ≤ βC)
    (hβK : βK < (1 - p0 P128.n) * e0 / 4 / (2 * P128.a)) (hβC : βC < e0 / 4 / (2 * P128.b)) :
    |pr (CPA (code128 α e) A.toAdv) - 1 / 2| <
      176 * (e0 + (p0 P128.n - p0 P128.n * p0 P128.n) + 1 / 2 ^ 95) := by with_reducible apply _root_.Gamgee.Join.bM6 <;> assumption
end Gamgee.Join
end
section
open Finset Matrix
namespace Gamgee.DFR.Asym
open Gamgee.Decoding Gamgee.ReedMuller Gamgee.DFR
variable (P : GParams)
/-- The family at `r = 2`: `u = 2`, inner RM(1, 8) doubled (512 bits), 171 key rows. -/
theorem famParams_two : (famParams 2).m = 8 ∧ (famParams 2).a = 171 ∧ (famParams 2).n1 = 60 ∧
    (famParams 2).k = 32 ∧ (famParams 2).w = 132 ∧ (famParams 2).n = 98816 := by with_reducible apply _root_.Gamgee.DFR.Asym.bMn <;> assumption
/-- The `r = 1` member is gamgee128, and its bad and failure events are the existing ones. -/
theorem famParams_one_agrees : famParams 1 = toG gamgee128 ∧
    (∀ delta (ω : Ω gamgee128), GBAD (toG gamgee128) delta ω ↔ BAD delta ω) ∧
    (∀ α (e : Concrete.GF256 ≃ code 7 gamgee128.mult) M msg (ω : Ω gamgee128),
      GFAIL (toG gamgee128) α e M msg ω ↔ FAIL α e M msg ω) := by with_reducible apply _root_.Gamgee.DFR.Asym.bMm <;> assumption
end Gamgee.DFR.Asym
end
section
namespace Gamgee.DFR.Asym
open Gamgee.DFR
/-- **The asymptotic failure bound** (parts (A), (B) and (C) of `FamilyTarget`), for every `r ≥ 2`. -/
theorem dfrFamily_le (r : ℕ) (hr : 2 ≤ r) : FamilyTarget r := by with_reducible apply _root_.Gamgee.DFR.Asym.abn <;> assumption
/-- `famBound r ≤ 2^(-w/33)` for every `r`, so the `2^(-w/33)` regime holds for all `r ≥ 2`. -/
theorem famBound_le_33 (r : ℕ) : famBound r ≤ (2 : ℝ) ^ (-((famParams r).w : ℝ) / 33) := by with_reducible apply _root_.Gamgee.DFR.Asym.atv <;> assumption
/-- Part (A) with the bound `2^(-w/33)`, for every `r ≥ 2`. -/
theorem dfrFamily_le_33 (r : ℕ) (hr : 2 ≤ r)
    (β : Fin (famParams r).n1 → Blk (famParams r).toSpace) :
    prob (fun K : Key (famParams r).toSpace =>
      GBAD (famParams r) (((famParams r).n1 - (famParams r).k) / 2) (K, β)) ≤
      (2 : ℝ) ^ (-((famParams r).w : ℝ) / 33) := by with_reducible apply _root_.Gamgee.DFR.Asym.bMk <;> assumption
/-- **Non-vacuity**: for every `r ≥ 1` there are a finite field of `2^(m+1)` elements, a generator
with distinct powers below `n1`, a symbol bijection onto the inner codewords and a key. -/
theorem dfrFamily_nonvacuous (r : ℕ) (hr : 1 ≤ r) :
    (∃ (S : Type) (_ : Field S) (_ : Fintype S) (_ : DecidableEq S) (α : S),
      Fintype.card S = 2 ^ ((famParams r).m + 1) ∧ α ≠ 0 ∧
      (∀ i j : ℕ, i < (famParams r).n1 → j < (famParams r).n1 → α ^ i = α ^ j → i = j) ∧
      Nonempty (S ≃ ReedMuller.code (famParams r).m 2)) ∧
    Nonempty (Key (famParams r).toSpace) ∧ Nonempty (Blk (famParams r).toSpace) := by with_reducible apply _root_.Gamgee.DFR.Asym.bMl <;> assumption
/-- **Parts (B) and (C) at an actual object**: the field of `2^(m+1)` elements, generator and symbol
bijection that Lean shows to exist satisfy both bounds for every `r ≥ 2`. -/
theorem dfrFamily_instance (r : ℕ) (hr : 2 ≤ r) :
    ∃ (S : Type) (_ : Field S) (_ : Fintype S) (_ : DecidableEq S) (α : S)
      (e : S ≃ ReedMuller.code (famParams r).m (famParams r).mult),
      Fintype.card S = 2 ^ ((famParams r).m + 1) ∧ α ≠ 0 ∧
      (∀ i j : ℕ, i < (famParams r).n1 → j < (famParams r).n1 → α ^ i = α ^ j → i = j) ∧
      (∀ (M : Key (famParams r).toSpace → Matrix (Fin (famParams r).n) (Fin (famParams r).n) (ZMod 2))
          (β : Fin (famParams r).n1 → Blk (famParams r).toSpace),
        prob (fun K : Key (famParams r).toSpace =>
          ∃ msg : Fin (famParams r).k → S, GFAIL (famParams r) α e (M K) msg (K, β)) ≤ famBound r) ∧
      (∀ M : Key (famParams r).toSpace → Matrix (Fin (famParams r).n) (Fin (famParams r).n) (ZMod 2),
        avg (fun K : Key (famParams r).toSpace => Finset.univ.sup' Finset.univ_nonempty
            fun msg : Fin (famParams r).k → S =>
              prob fun β : Fin (famParams r).n1 → Blk (famParams r).toSpace =>
                GFAIL (famParams r) α e (M K) msg (K, β)) ≤ famBound r) := by with_reducible apply _root_.Gamgee.DFR.Asym.bMj <;> assumption
end Gamgee.DFR.Asym
end
section
open Gamgee.CPA
open Gamgee.DFR (avg)
open Gamgee.HQCRelation (Secret IsSolution)
open Gamgee.S2D (Dist DistC Query QueryC CallIdx callInput callInputC Dec DecC decWin decWinC IsSolutionC
  lChoice lChoiceC p0 pubRow pubU pubG MatS Col)
open Gamgee.S2D.GL (ind)
open Gamgee.Sampler (Words randW)
namespace Gamgee.Quantum
section Tables
variable {X : Type} [Fintype X] [DecidableEq X]
end Tables
section Sampled
variable {P : Params} {Pos Msg : Type}
end Sampled
section ProductLaw
variable {X : Type} [Fintype X] [DecidableEq X]
end ProductLaw
section Coef
variable {X : Type} [Fintype X] [DecidableEq X]
end Coef
section Lazy
variable {X : Type} [Fintype X] [DecidableEq X]
end Lazy
section Sampled2
variable {P : Params} {Pos Msg : Type}
end Sampled2
section AssemblyGen
variable {P : Params} {Pos Msg : Type}
end AssemblyGen
set_option linter.constructorNameAsVariable false in
/-- **The quantum search link at `gamgee128`, direct form** (the statement `Gamgee128QSearch`):
stated on the runnable cached decoders. -/
theorem gamgee128_qsearch : Gamgee128QSearch := by with_reducible apply _root_.Gamgee.Quantum.bNa <;> assumption
end Gamgee.Quantum
end
section
open scoped ENNReal
namespace Gamgee.Fam
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM rejectionCost
  JointBounded RejectionBounded)
open Gamgee.CPA (KeyRows Rand Mat pr coin advK1 advC1 BKH BK BCH BC)
open Gamgee.FO (kgMS encPMS cpaMS cpaAdv SP DE)
open Gamgee.HQCRelation (unif)
open Gamgee.CCA (onFst onSnd)
/-- CSLib's uniform distribution, the one `ProbComp.eval_uniform` produces. -/
local notation "U" => Cslib.Probability.PMF.uniformOfFintype
namespace CcaProofs
end CcaProofs
namespace FamSpec
variable (F : FamSpec)
section Bridge
variable (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (xofBytes : F.Th → F.EncBytes)
variable {σ : Type} (B : TwoStage F.PK (MessagePair F.Msg) F.CT Bool σ)
end Bridge
end FamSpec
namespace CcaProofs
variable (F : FamSpec)
section RowCases
variable (qRow : ℕ) (T : Fin qRow → Mat F.P.n) (seedEk : F.Sd) (M : Mat F.P.n)
end RowCases
section Handlers
variable {σ : Type}
end Handlers
section Games
variable (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (xofBytes : F.Th → F.EncBytes)
  (hek : F.PKs → F.Sd)
end Games
end CcaProofs
namespace FamSpec
variable (F : FamSpec)
end FamSpec
/-- **IND-CCA security of every Gamgee family member at index `r`** (`r ≥ 2`, closed): the statement
`GamgeeFamCca r`, from six component propositions and the injectivity of the layout at
`famParams r`. -/
theorem gamgeeFam_cca (r : ℕ) : GamgeeFamCca r := by with_reducible apply _root_.Gamgee.Fam.agK <;> assumption
end Gamgee.Fam
end
section
namespace Gamgee.CCA
open Gamgee.Fam (spec128 spec128AdvEquiv spec128_seededIdealGuessGame spec128_Prog
  spec128_rowBounded spec128_jointBounded spec128_rejectionBounded)
/-- **IND-CCA security of the `gamgee128` KEM as specified**, in the classical random-oracle model,
single user and single challenge: see `Gamgee128Cca` for the bound and every modelling declaration. -/
theorem gamgee128_cca : Gamgee128Cca := by with_reducible apply _root_.Gamgee.CCA.asx <;> assumption
end Gamgee.CCA
end
section
public section
namespace Cslib.Quantum
open Finset OracleComp
open scoped BigOperators
namespace MeasuredPrefix
variable {ι D V W : Type} [Fintype ι] [Fintype V] [Fintype W]
variable [DecidableEq ι]
variable (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ : ValueState ι V W)
end MeasuredPrefix
namespace O2H
open MeasuredPrefix
end O2H
namespace MeasuredPrefix
variable {ι D V W : Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
variable (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ : ValueState ι V W)
variable (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
end MeasuredPrefix
namespace O2H
open MeasuredPrefix
variable {ι D V W : Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
end O2H
namespace MeasuredPrefix
variable {ι D V W : Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
variable (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ : ValueState ι V W)
end MeasuredPrefix
namespace O2H
open MeasuredPrefix
variable {ι D V W : Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
/-- **Semi-classical O2H for prefixes**, published constant (Ambainis, Hamburg and Unruh 2019
Theorem 1). -/
theorem semiClassicalO2HPrefix : SemiClassicalO2HPrefix ι D V W := by with_reducible apply _root_.Cslib.Quantum.O2H.bL1 <;> assumption
end O2H
namespace MeasuredPrefix
variable {ι D V W : Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
end MeasuredPrefix
namespace O2H
open MeasuredPrefix
end O2H
namespace O2H
open MeasuredPrefix
end O2H
namespace MeasuredPrefix
variable {ι D V W : Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
variable (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ : ValueState ι V W)
end MeasuredPrefix
namespace O2H
open MeasuredPrefix
variable {ι D V W : Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
/-- **Search in a semi-classical oracle, prefixes.** -/
theorem semiClassicalSearchPrefix : SemiClassicalSearchPrefix ι D V W := by with_reducible apply _root_.Cslib.Quantum.O2H.bL2 <;> assumption
end O2H
namespace O2H
open MeasuredPrefix
end O2H
end Cslib.Quantum
end
end
section
@[expose] public section
namespace Cslib.Quantum.QROM
open Finset Probability
open scoped BigOperators NNReal ENNReal
section Encoding
variable {X₁ X₂ Y₁ Y₂ : Type}
variable [Fintype X₁] [Fintype X₂] [DecidableEq X₁] [DecidableEq X₂] [Fintype Y₁] [Fintype Y₂]
  [Nonempty Y₁] [Nonempty Y₂]
end Encoding
section Step
variable {Y₁ Y₂ V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [AddCommGroup V₁] [AddCommGroup V₂]
end Step
section Attacker
variable (X₁ X₂ V W Q A : Type) [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W] [Fintype A]
  [DecidableEq A]
variable {X₁ X₂ V W Q A}
namespace QAttack
variable {D : Type}
end QAttack
namespace QAdversary
variable {Ch D : Type} (Adv : QAdversary X₁ X₂ V Q A Ch)
  (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
end QAdversary
end Attacker
end Cslib.Quantum.QROM
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM Finset
open scoped Cslib ENNReal NNReal BigOperators
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K : Type}
section Oracle
variable [AddCommGroup K] [AddCommGroup R]
end Oracle
namespace JointKEM
variable (S : JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
section Games
variable [AddCommGroup K] [AddCommGroup R]
variable [Fintype K] [Fintype R] [Fintype JointPrefix] [Fintype M] [Fintype Salt]
  [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [DecidableEq K]
  [DecidableEq CT] [DecidableEq (Ciphertext CT Salt)]
variable [DecidableEq RejectPrefix] [DecidableEq Sigma]
variable [DecidableEq JointPrefix]
variable [DecidableEq M]
end Games
end JointKEM
end Gamgee.SaltedFO
namespace Cslib.Crypto.Protocols.ExplicitCoinPKE
open Probability Finset
open scoped ENNReal BigOperators
variable {PK SK M R CT : Type}
end Cslib.Crypto.Protocols.ExplicitCoinPKE
namespace Gamgee.SaltedFO
open Cslib
open Probability Cslib.Quantum Cslib.Quantum.QROM
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K : Type}
end Gamgee.SaltedFO
namespace Cslib.Quantum.QROM
open Finset
end Cslib.Quantum.QROM
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM Finset
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K : Type}
namespace JointKEM
variable (S : JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
  [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
  [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
  [Fintype CT] [DecidableEq K] [DecidableEq CT]
  [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
  [DecidableEq JointPrefix] [DecidableEq M]
variable [DecidableEq Salt]
omit [DecidableEq Salt] in
/-- The safe part from its six hops (triangle inequality through `G0R`, `G1`, `G2 = G3 = G4`). -/
theorem hopsBound_of_hops [Nonempty M] (h0 : S.SeedRewrite) (h1 : S.SeedHop)
    (h2 : S.GoodCoinsIn) (h3 : S.GoodCoinsKeyed) (h4 : S.GoodCoinsDecaps)
    (h5 : S.GoodCoinsOut) : S.HopsBound := by with_reducible apply _root_.Gamgee.SaltedFO.JointKEM.bNe <;> assumption
end JointKEM
end Gamgee.SaltedFO
end
end
section
@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
namespace Cslib.Quantum.QROM
open Finset
section Folding
variable {X₁ X₂ V W Q A D : Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W] [Fintype A]
  [DecidableEq A]
end Folding
section HopDep
open Cslib.Quantum.O2H MeasuredPrefix
end HopDep
section QueryGadget
variable {X₁ X₂ V W : Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W]
variable [DecidableEq X₁] [DecidableEq X₂] [DecidableEq V]
end QueryGadget
section CompileQ
variable {X₁ X₂ V W Q A D : Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W] [Fintype A]
  [DecidableEq A] [DecidableEq X₁] [DecidableEq X₂] [DecidableEq V]
namespace QAttack
end QAttack
end CompileQ
end Cslib.Quantum.QROM
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM Finset
open scoped ENNReal NNReal
namespace HopCoins
end HopCoins
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K : Type}
namespace JointKEM
variable (S : JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
  [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
  [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
  [Fintype CT] [DecidableEq K] [DecidableEq CT]
  [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
  [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt] [DecidableEq R]
omit [DecidableEq R] in
/-- **The good-coin hop** (`G4 → G5`). -/
theorem goodCoinsOut [Nonempty M] : S.GoodCoinsOut := by with_reducible apply _root_.Gamgee.SaltedFO.JointKEM.bNd <;> assumption
omit [DecidableEq R] in
/-- **The good-coin hop** (`G1 → G2`). -/
theorem goodCoinsIn [Nonempty M] : S.GoodCoinsIn := by with_reducible apply _root_.Gamgee.SaltedFO.JointKEM.bNc <;> assumption
end JointKEM
end Gamgee.SaltedFO
open Cslib.Quantum.QROM Gamgee.SaltedFO
end
end
section
public section
namespace Cslib.Quantum.QROM
open Finset Zhandry
/-- **Zhandry, in `SimPerfect`'s form.** A `2q`-wise uniform simulation is perfect against every
prefix with at most `q` table reads. -/
theorem simPerfect_of_kWiseUniform {Seed ι D : Type} [Fintype Seed] [Fintype ι] [DecidableEq ι]
    [Fintype D] [DecidableEq D] [Nonempty D] (sim : OracleSim Seed ι D) (q : ℕ)
    (h : KWiseUniform sim.dist sim.eval (2 * q)) : SimPerfect sim q := by with_reducible apply _root_.Cslib.Quantum.QROM.arC <;> assumption
end Cslib.Quantum.QROM
end
end
section
@[expose] public section
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K : Type}
namespace JointKEM
variable (S : JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
  [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
  [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
  [Fintype CT] [DecidableEq K] [DecidableEq CT]
  [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
  [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt]
/-- **The QROM IND-CCA bound for `B` with polynomial simulations, no hop hypothesis.** The same
bound, with `B` simulating its four functions by random polynomials over the fields of the
`PolyTable`s `tc`, `th`, `tj`, `tg` (data, not assumptions: a finite field, an injective embedding
of the domain and a regular range map; they exist over Galois fields).

Assumptions, in plain words:
* the setting: keys `K` and coins `R` are additive groups; keys, coins, key prefixes, messages,
  salts, rejection prefixes, seeds and ciphertexts are finite types with decidable equality; there
  is at least one message;
* the attacker `A` makes at most `qG` quantum queries to `G`, `qJ` to `J` and `qD` decapsulation
  queries (`QueryBounded`);
* the key and coin samplers are exactly uniform, so `G` and `J` are uniformly random functions
  (`UniformSamplers`, the random-oracle model);
* every seed `σ` has probability at most `p`, every message at most `pM`;
* averaged over key pairs, the worst-case decryption failure probability is at most `δ`
  (`DeltaCorrect`);
* averaged over public keys, the worst-case probability that two messages under independent coins
  give the same ciphertext is at most `ε` (`CollisionBound`). -/
theorem qIndCcaBound_polyBSim [Nonempty M] (qG qJ qD : ℕ)
    (tc : PolyTable (JointInput JointPrefix M Salt) R) (th : PolyTable (Ciphertext CT Salt) K)
    (tj : PolyTable (RejectionInput RejectPrefix Sigma CT Salt) K)
    (tg : PolyTable (JointInput JointPrefix M Salt) (K × R))
    (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (hA : A.QueryBounded qG qJ qD)
    (hU : S.UniformSamplers) (p pM δ ε : ℝ)
    (hp : ∀ s, (ProbComp.eval S.sampleSigma s).toReal ≤ p)
    (hpM : ∀ m, (ProbComp.eval S.sampleMsg m).toReal ≤ pM)
    (hδ : S.toScheme.pke.DeltaCorrect δ) (hε : S.toScheme.pke.CollisionBound ε) :
    S.qIndCcaAdvantage A ≤ hopsBoundGDPB qG qJ qD p δ +
      challengeBound qG
        (S.toScheme.pke.qCpaAdvantage (S.qCpaReduction (polyBSim qG qJ qD tc th tj tg) A)) pM
        (Fintype.card M) ε := by with_reducible apply _root_.Gamgee.SaltedFO.JointKEM.OZ <;> assumption
end JointKEM
end Gamgee.SaltedFO
end
end
section
open Finset
open Gamgee.HQCRelation (WVec wt unif)
open Gamgee.CPA (Params KeyRows pr)
namespace Gamgee.Fam
section Run
variable (P : Params) (cb rows : ℕ)
end Run
section Exact
variable (P : Params) (cb rows : ℕ)
/-- **The key sampler is exact up to running out**: `KeySampExact` holds for every parameter set,
candidate width and budget. -/
theorem keySampExact (P : Params) (cb L : ℕ) : KeySampExact P cb L := by with_reducible apply _root_.Gamgee.Fam.boK <;> assumption
end Exact
end Gamgee.Fam
end
section
open Gamgee.HQCRelation (WVec wt unif)
open Gamgee.CPA (Params KeyRows pr)
open Gamgee.DFR (avg)
namespace Gamgee.Fam
section Chain
variable (P : Params) (cb L : ℕ) {Sd Salt : Type} [Fintype Sd] [Nonempty Sd] [Fintype Salt]
  [Nonempty Salt]
end Chain
section Bound
variable (P : Params) (cb L : ℕ) {Sd Salt : Type} [Fintype Sd] [Nonempty Sd] [Fintype Salt]
  [Nonempty Salt]
/-- **The key-expander term of the real chain** (with `keySampExact`). -/
theorem keyAdv_le (h1 : Sd → Sd × Salt) (hI : Sd → Sd × Sd) (h3 : Sd → KeyCands cb L)
    (D : KeyMatOf P Sd Salt → PMF Bool) :
    |pr ((unif Sd).bind fun s => D (realXofS P cb L h1 hI h3 s)) -
        pr ((unif (KeyMatOf P Sd Salt)).bind D)| ≤
      prgAdv h1 (keyD1 P cb L hI h3 D) + prgAdv hI (keyDI P cb L h3 D)
        + prgAdv h3 (keyD3 P cb L D) + keyFail P cb L := by with_reducible apply _root_.Gamgee.Fam.agN <;> assumption
end Bound
namespace FamSpec
variable (F : FamSpec) (cb L : ℕ)
end FamSpec
end Gamgee.Fam
namespace Gamgee.CCA
open Gamgee.Fam (KeyCands prgAdv keyD1 keyDI keyD3 keyFail)
open Gamgee.CPA (P128)
variable (cb L : ℕ)
end Gamgee.CCA
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller Asym
/-- **The `BAD` bound at `gamgee192`**: the probability over uniform keys and encryption supports
that more than `delta = 8` of the 40 blocks are bad is at most `2^(-206.736)`. -/
theorem bad_le_192 : prob (BAD (P := gamgee192) 8) ≤ (2 : ℝ) ^ (-(206736 : ℝ) / 1000) := by with_reducible apply _root_.Gamgee.DFR.bkg <;> assumption
/-- **Failure bound at `gamgee192`**: for every Reed-Solomon generator `α` of order 255, symbol
bijection `e`, public matrix `M` and message `msg`, the probability over uniform keys and
encryption supports that decryption fails is at most `2^(-206.736)`. -/
theorem dfr_le_192 (α : Concrete.GF256) (hα : orderOf α = 255)
    (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (M : Matrix (Fin 49152) (Fin 49152) (ZMod 2))
    (msg : Fin 24 → Concrete.GF256) :
    prob (Asym.GFAIL G192 α e M msg) ≤ (2 : ℝ) ^ (-(206736 : ℝ) / 1000) := by with_reducible apply _root_.Gamgee.DFR.bMt <;> assumption
/-- **Message-adaptive failure bound at `gamgee192`**, both shapes: (i) a randomised chooser that
sees the whole sample; (ii) HHK, the average over keys of the worst message, with `e` and `M`
any functions of the keys. -/
theorem dfr_adaptive_le_192 (α : Concrete.GF256) (hα : orderOf α = 255) :
    (∀ ch : Ω G192.toSpace → PMF (GChoice G192 Concrete.GF256),
      avg (fun ω => ((ch ω).toOuterMeasure {x | Asym.GFAIL G192 α x.1 x.2.1 x.2.2 ω}).toReal) ≤
        (2 : ℝ) ^ (-(206736 : ℝ) / 1000)) ∧
    (∀ (e : Key G192.toSpace → Concrete.GF256 ≃ ReedMuller.code 7 3)
        (M : Key G192.toSpace → Matrix (Fin 49152) (Fin 49152) (ZMod 2)),
      avg (fun K : Key G192.toSpace => Finset.univ.sup' Finset.univ_nonempty
          fun msg : Fin 24 → Concrete.GF256 =>
            prob fun β : Fin 40 → Blk G192.toSpace => Asym.GFAIL G192 α (e K) (M K) msg (K, β)) ≤
        (2 : ℝ) ^ (-(206736 : ℝ) / 1000)) := by with_reducible apply _root_.Gamgee.DFR.bMq <;> assumption
end Gamgee.DFR
end
section
open scoped ENNReal
namespace Gamgee.Fam.QProg
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Cslib.Quantum Cslib.Quantum.QROM
open Cslib.Quantum.QROM.HopSim (hybrid_four_slices sliceExact_of_isEmpty bind_apply_toReal
  pmf_bool_ext)
open Gamgee.QCCA (sum_split slice slice_add slice_smul blockDiag spread norm_spread)
open Gamgee.CPA (KeyRows Vec Mat)
open Finset
variable {FS : FamSpec} {CS : CoinSpec FS}
set_option linter.unusedSectionVars false
section Embed
variable {ιo Vo Wo ι V W : Type} [Fintype ιo] [Fintype Vo] [Fintype Wo] [Fintype ι] [Fintype V]
  [Fintype W] [DecidableEq ι] [DecidableEq V] [DecidableEq W]
  (e : ιo × Vo × Wo → ι × V × W) (pr : ι × V × W → ιo × Vo × Wo)
end Embed
section Slice
variable {X₁ X₂ V W ι : Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W] [Fintype ι]
  [DecidableEq X₁] [DecidableEq X₂] [DecidableEq V] [DecidableEq W] [DecidableEq ι]
variable (sel : X₁ ⊕ X₂ → Option ι) (idx : ι → X₁ ⊕ X₂)
end Slice
section SliceCompile
variable {X₁ X₂ V W Q A D E ι : Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W]
  [Fintype A] [DecidableEq A] [Fintype ι]
  [DecidableEq X₁] [DecidableEq X₂] [DecidableEq V] [DecidableEq W] [DecidableEq ι]
  (sel : X₁ ⊕ X₂ → Option ι) (idx : ι → X₁ ⊕ X₂) (hsel : ∀ i, sel (idx i) = some i)
  (hidx : ∀ x i, sel x = some i → idx i = x) (a0 : ι)
end SliceCompile
section RowCompile
variable {Vp Wp : Type} [Fintype Vp] [Fintype Wp] [DecidableEq Vp] [DecidableEq Wp]
  {W Ω : Type} [Fintype W] [Fintype Ω]
  (e : (FS.qJIn ⊕ FS.qRIn) × (FS.qVC CS.R) × ((FS.qRowReg × W) × Ω) → FS.qRowIn × Vp × Wp)
  (pr : FS.qRowIn × Vp × Wp → (FS.qJIn ⊕ FS.qRIn) × (FS.qVC CS.R) × ((FS.qRowReg × W) × Ω)) (hpe : ∀ x, pr (e x) = x)
  (rowGad : ∀ {B : Type} [Fintype B], MeasuredPrefix FS.qRowIn FS.qRowVal Vp Wp B → (B → Bool) →
    MeasuredPrefix FS.qRowIn FS.qRowVal Vp Wp B)
  (svc : Service FS.qJIn FS.qRIn (JointReply FS.Sd CS.R ⊕ FS.Sd) (Ciphertext FS.CT FS.Salt) (Option FS.Sd))
  (Tc : FS.qJIn ⊕ FS.qRIn → JointReply FS.Sd CS.R ⊕ FS.Sd)
variable {step' : FS.qRowVal → (EuclideanSpace ℂ Vp ≃ₗᵢ[ℂ] EuclideanSpace ℂ Vp)}
end RowCompile
section PrefixTools
variable {ι D V W : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
end PrefixTools
section SliceRealize
variable {X₁ X₂ V Q A D E ι Ch : Type} [Fintype X₁] [Fintype X₂] [Fintype V]
  [Fintype A] [DecidableEq A] [Fintype ι]
  [DecidableEq X₁] [DecidableEq X₂] [DecidableEq V] [DecidableEq ι]
  (sel : X₁ ⊕ X₂ → Option ι) (idx : ι → X₁ ⊕ X₂) (hsel : ∀ i, sel (idx i) = some i)
  (hidx : ∀ x i, sel x = some i → idx i = x) (a0 : ι) (conv : ι → E → D) (T₀ : X₁ ⊕ X₂ → D)
  (t : Tag) (hselt : ∀ q, tagOf q ≠ t → sel q = none) (htag : ∀ q, sel q = none → tagOf q ≠ t)
  (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (step' : E → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (hstep : ∀ i e, step (conv i e) = step' e)
end SliceRealize
section RowSliceK
variable {W : Type} [Fintype W] [DecidableEq W]
end RowSliceK
section KeyDist
variable (CS) (α : FS.S) (e : FS.S ≃ ReedMuller.code FS.G.m FS.G.mult)
  (hek : FS.PKs → FS.Sd) (A : (SQAdversaryC FS CS.R))
end KeyDist
section KeyDist2
variable (CS) (α : FS.S) (e : FS.S ≃ ReedMuller.code FS.G.m FS.G.mult)
  (hek : FS.PKs → FS.Sd) (A : (SQAdversaryC FS CS.R))
end KeyDist2
section Purify
variable {ι V W Ω : Type} [Fintype ι] [Fintype V] [Fintype W] [Fintype Ω]
end Purify
section RowSliceP
variable {W : Type} [Fintype W] [DecidableEq W]
end RowSliceP
section Prog
variable (CS) (α : FS.S) (e : FS.S ≃ ReedMuller.code FS.G.m FS.G.mult)
  (hek : FS.PKs → FS.Sd) (A : (SQAdversaryC FS CS.R))
end Prog
end Gamgee.Fam.QProg
namespace Gamgee.Fam
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Cslib.Quantum Cslib.Quantum.QROM
open Cslib.Quantum.QROM.HopSim (hybrid_four_slices sliceExact_of_isEmpty bind_apply_toReal
  pmf_bool_ext)
open Gamgee.QCCA (sum_split slice slice_add slice_smul blockDiag spread norm_spread)
open Gamgee.CPA (KeyRows Vec Mat)
open Finset
open Gamgee.Fam.QProg
/-- **RowXOF programming for every member** (`SeededProgramming`), at
the seed coins. -/
theorem seededProgramming : Gamgee.Fam.SeededProgramming := by with_reducible apply _root_.Gamgee.Fam.F3 <;> assumption
end Gamgee.Fam
end
section
namespace Gamgee.Fam
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Cslib.Quantum Cslib.Quantum.QROM
open Gamgee.CPA (pr)
open Gamgee.FO (SP)
open Gamgee.S2D (lChoice lChoiceC)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC)
open Gamgee.DFR.Asym (famParams famBound)
open Gamgee.Quantum (qMixKLazy qMixCLazy)
/-- **QROM IND-CCA security of every member of the Gamgee family at `famParams r`** (statement,
bound, assumptions and useful range: `GamgeeFamQCca`). -/
theorem gamgeeFam_qcca (r : ℕ) : GamgeeFamQCca r := by with_reducible apply _root_.Gamgee.Fam.agL <;> assumption
/-- **The quantum asymptotic statement, decision form** (`GamgeeFamQCcaAsymptotic`). -/
theorem gamgeeFam_qcca_asymptotic : GamgeeFamQCcaAsymptotic := by with_reducible apply _root_.Gamgee.Fam.bon <;> assumption
/-- **QROM IND-CCA, search form** (`GamgeeFamQCcaSearch r`, every `r`). -/
theorem gamgeeFam_qcca_search (r : ℕ) : GamgeeFamQCcaSearch r := by with_reducible apply _root_.Gamgee.Fam.bMY <;> assumption
/-- **gamgee128's QROM theorem from the family proofs.** -/
theorem gamgee128_qcca_of_family : Gamgee.QCCA.Gamgee128QCca := by with_reducible apply _root_.Gamgee.Fam.bob <;> assumption
/-- **gamgee128's classical IND-CCA theorem from the family proofs**. -/
theorem gamgee128_cca_of_family : Gamgee.CCA.Gamgee128Cca := by with_reducible apply _root_.Gamgee.Fam.bMy <;> assumption
/-- **The classical asymptotic statement, decision form** (`GamgeeFamCcaAsymptotic`). -/
theorem gamgeeFam_cca_asymptotic : GamgeeFamCcaAsymptotic := by with_reducible apply _root_.Gamgee.Fam.bMT <;> assumption
/-- **Classical IND-CCA, search form** (`GamgeeFamCcaSearch r`, every `r`). -/
theorem gamgeeFam_cca_search (r : ℕ) : GamgeeFamCcaSearch r := by with_reducible apply _root_.Gamgee.Fam.bMU <;> assumption
end Gamgee.Fam
end
section
namespace Gamgee.Fam
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Cslib.Quantum Cslib.Quantum.QROM
open Gamgee.CPA (pr advK1 advC1 BKH BK BCH BC)
open Gamgee.S2D (lChoice lChoiceC)
open Gamgee.DFR.Asym (famParams famBound)
open Gamgee.Quantum (qMixKLazy qMixCLazy)
/-- **The gamgee128 merged-hash bound is gamgee128's bound with every expander term `0`**
(at `aBad = aCpa = aColl = 0`). -/
theorem qccaBound_spec128_merged (qG qJ qD : ℕ) (epsK epsC : ℝ) :
    spec128.qccaBound qG qJ qD ((2 : ℝ) ^ (-(1337 : ℝ) / 10)) 0 (1 / 2 ^ 98) epsK epsC 0
      (1 / 2 ^ 10000) = Gamgee.QCCA.qccaBound qG qJ qD 0 0 epsK epsC 0 := by with_reducible apply _root_.Gamgee.Fam.bM2 <;> assumption
/-- **gamgee128 with a merged hash**, at `spec128.byteCoins`. -/
theorem gamgee128_qcca_merged : Gamgee128QCcaMerged := by with_reducible apply _root_.Gamgee.Fam.boa <;> assumption
end Gamgee.Fam
end
section
@[expose] public section
namespace Cslib.Quantum.QROM
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
section Histories
variable {α H A : Type} {k : ℕ}
end Histories
section Compilation
variable {k : ℕ} {X₁ X₂ V W Wb Q A D : Type} [Fintype X₁] [Fintype X₂] [Fintype V]
  [Fintype W] [Fintype Wb] [Fintype A] [DecidableEq A] [Inhabited A]
  [DecidableEq X₁] [DecidableEq X₂] [DecidableEq V]
local notation "PA" => QAttack (Fin k → X₁) (Fin k → X₂) (Fin k → V) W (Fin k → Q) (Fin k → A)
local notation "Park" => PIdx k X₁ X₂ × (Fin k → V) × W
local notation "PS" => ValueState (PIdx k X₁ X₂) (Fin k → V) W
variable (lay : Wb ≃ PIdx k X₁ X₂ × (Fin k → V) × W) (e : (X₁ ⊕ X₂) × V)
variable [AddCommGroup V] (enc : D → V) (T : X₁ ⊕ X₂ → D) (S : Finset (X₁ ⊕ X₂))
variable {H : Type} [Fintype H] (svc : Service X₁ X₂ D Q A)
local notation "BS" => ValueState (X₁ ⊕ X₂) V Wb
variable (svc' : Service (Fin k → X₁) (Fin k → X₂) (Fin k → D) (Fin k → Q) (Fin k → A))
  (hM : svc.Matches k svc') (x₁ : X₁) (x₂ : X₂) (v : V)
include hM
end Compilation
section Bridge
variable (X₁ X₂ V Q A : Type) [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype A]
  [DecidableEq A] [Inhabited A] [DecidableEq X₁] [DecidableEq X₂] [DecidableEq V]
/-- Sequential compilation preserves acceptance, find, and accept-without-find probabilities. -/
theorem seqPresents [AddCommGroup V] (D : Type) : SeqPresents X₁ X₂ V Q A D := by with_reducible apply _root_.Cslib.Quantum.QROM.bMc <;> assumption
end Bridge
open Finset
section Counts
variable {k : ℕ} {X₁ X₂ V Wb Q A : Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype Wb]
  [Fintype A] [DecidableEq A]
variable {W : Type} [Fintype W] [Inhabited A] [DecidableEq X₁] [DecidableEq X₂]
end Counts
section PowSet
variable {X₁ X₂ : Type} [Fintype X₁] [Fintype X₂] [DecidableEq X₁] [DecidableEq X₂]
end PowSet
section Services
variable {X₁ X₂ D Q A : Type}
namespace ServiceGJ
end ServiceGJ
end Services
section WidthOne
variable {X₁ X₂ V W Q A : Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W]
  [Fintype A] [DecidableEq A]
local notation "BaseIdx" => (X₁ ⊕ X₂) × V × W
local notation "OneIdx" => PIdx 1 X₁ X₂ × (Fin 1 → V) × W
local notation "BaseState" => ValueState (X₁ ⊕ X₂) V W
namespace QAttack
end QAttack
variable [DecidableEq X₁] [DecidableEq X₂] [AddCommGroup V] {D : Type}
  (enc : D → V) (T : X₁ ⊕ X₂ → D) (S : Finset (X₁ ⊕ X₂))
variable (svc : Service X₁ X₂ D Q A)
  (svc' : Service (Fin 1 → X₁) (Fin 1 → X₂) (Fin 1 → D) (Fin 1 → Q) (Fin 1 → A))
  (hM : svc.Matches 1 svc')
include hM
end WidthOne
end Cslib.Quantum.QROM
end
end
section
open scoped ENNReal
set_option synthInstance.maxSize 1024
namespace Gamgee.Fam
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Cslib.Quantum Cslib.Quantum.QROM
open Gamgee.CPA (pr advK1 advC1 BKH BK BCH BC)
open Gamgee.DFR.Asym (famParams famBound)
/-- **gamgee128, conservative model, depth form**. The scaling form
keeps the sequential rate and widens only the total-query range; it is empty at depth `2^40` for
`r ≤ 18`, and gamgee128 (`r = 1`) is outside it, so the figures here come from this per-member
theorem. -/
theorem gamgee128_qcca_depth : Gamgee128QCcaDepth := by with_reducible apply _root_.Gamgee.Fam.bn_ <;> assumption
/-- **gamgee128, merged-hash model, depth form**. The scaling form
keeps the sequential rate and widens only the total-query range; it is empty at depth `2^40` for
`r ≤ 18`, and gamgee128 (`r = 1`) is outside it, so the figures here come from this per-member
theorem. -/
theorem gamgee128_qcca_merged_depth : Gamgee128QCcaMergedDepth := by with_reducible apply _root_.Gamgee.Fam.bMB <;> assumption
end Gamgee.Fam
end
section
namespace Gamgee.QCCA
open Gamgee.Fam (spec128 SQAdversary.of128 SQAdversary.queryBounded_of128 spec128_qSeededIdealWin
  spec128_qProgRow spec128_qSeededGameWith spec128_romLaw spec128_simLaw spec128_encClose
  spec128_layoutInj)
/-- **QROM IND-CCA security of the specified Gamgee KEM at `gamgee128`** (statement, bound,
modelling and assumptions: `Gamgee128QCca`). -/
theorem gamgee128_qcca : Gamgee128QCca := by with_reducible apply _root_.Gamgee.QCCA.bqu <;> assumption
/-- **The passive-security term of `gamgee128_qcca` names an efficient distinguisher**: in every
one-shot context the shadow `qShadow W` has the Born-rule probabilities of one run of the quantum
attacker with weights `W`, so `DCpaOf α e (qShadow B)` is the distinguisher that runs `B` once on
the challenge built from its input bytes (`QShadowRun`). -/
theorem gamgee128_qcca_cpaTerm_realized : QShadowRun := by with_reducible apply _root_.Gamgee.QCCA.bM7 <;> assumption
end Gamgee.QCCA
end
section
namespace Gamgee.QCCA
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Cslib.Quantum Cslib.Quantum.QROM
open Gamgee.CCA
open Gamgee.CPA (P128 Pos128 Msg128 code128 KeyRows Rand Mat Vec pr advK1 advC1 BKH BK BCH BC)
open Gamgee.HQCRelation (unif)
open Gamgee.S2D (p0 lChoice lChoiceC)
open Gamgee.Quantum (qMixKLazy qMixCLazy qaccK qaccC qLoss128)
set_option linter.constructorNameAsVariable false in
/-- **`Gamgee128QCcaSearch`**: the assembly of the generic theorem with the five proven
instance theorems, with the adapter step taken through the cached quantum search link at `seedAvg B`
instead of the quantum IND-CPA theorem. See the caveat in `Gamgee128QCcaSearch`. -/
theorem gamgee128_qcca_search : Gamgee128QCcaSearch := by with_reducible apply _root_.Gamgee.QCCA.bM9 <;> assumption
end Gamgee.QCCA
end
section
namespace Gamgee.Fam
open Gamgee.CPA (Adversary advK1 advC1 BKH BK BCH BC CPA CPA_L CPA_R pr CorrAdv Corr
  gamgee_ind_cpa_single_eps gamgee_ind_cpa_lr_eps)
open Gamgee.DFR (G192)
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Gamgee.FO (SP)
open Gamgee.HQCRelation (unif)
/-- **gamgee192, classical IND-CCA**. -/
theorem gamgee192_cca : Gamgee192Cca := by with_reducible apply _root_.Gamgee.Fam.boc <;> assumption
/-- **gamgee192, QROM IND-CCA, seed model**. Docstring of
`Gamgee192QCca`: `qG` counts every SHA3-512 query on `G`-shaped inputs under either domain byte. -/
theorem gamgee192_qcca : Gamgee192QCca := by with_reducible apply _root_.Gamgee.Fam.bod <;> assumption
/-- **gamgee192, QROM IND-CCA, seed model, depth form**. `qG` and `dG`
count every SHA3-512 query, and its depth, under either domain byte. -/
theorem gamgee192_qcca_depth : Gamgee192QCcaDepth := by with_reducible apply _root_.Gamgee.Fam.boe <;> assumption
/-- **gamgee192, QROM IND-CCA, merged-hash model**. `qG` counts
every SHA3-512 query on `G`-shaped inputs under either domain byte. -/
theorem gamgee192_qcca_merged : Gamgee192QCcaMerged := by with_reducible apply _root_.Gamgee.Fam.bof <;> assumption
/-- **gamgee192, QROM IND-CCA, merged-hash model, depth form**. `qG` and `dG` count every SHA3-512
query, and its depth, under either domain byte. -/
theorem gamgee192_qcca_merged_depth : Gamgee192QCcaMergedDepth := by with_reducible apply _root_.Gamgee.Fam.bMG <;> assumption
section
attribute [local irreducible] Gamgee.S2D.p0
open Gamgee.CPA (AdvK1 AdvC1)
open Gamgee.S2D (p0 decWin decWinC lChoice lChoiceC)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC thrK thrC negK negC)
open Gamgee.Quantum (TwoStageWeights qCPAWin qMixKLazy qMixCLazy tLoss)
/-- **gamgee192, QROM IND-CCA chained to search decoding, seed model**.
`qG` and `dG` count every SHA3-512 query, and its depth, under either domain byte. -/
theorem gamgee192_qcca_search : Gamgee192QCcaSearch := by with_reducible apply _root_.Gamgee.Fam.bMJ <;> assumption
set_option linter.constructorNameAsVariable false in
/-- **gamgee192, IND-CPA from runnable classical search decoding.** Let `A` be a passive attacker
given as a coin program, with 224-bit sampler words in the decoders. If the random-choice key
decoder (masks `lChoice 49152 e0`) succeeds with probability `βK < (1 - 2^-49152) e0 / 4 / 256`
and the random-choice ciphertext decoder (masks `lChoiceC 49152 e0`) with probability
`βC < e0 / 4 / 240`, then `|Pr[CPA] - 1/2| < 248 (e0 + delta + 2^-191)`,
`delta = 2^-49152 - 2^-98304`. `2^-191` bounds the key-side and ciphertext-side sampler terms. -/
theorem gamgee192_explicit_le_search (α : Concrete.GF256)
    (e : Concrete.GF256 ≃ ReedMuller.code 7 3) {σ : Type} {c1 c2 : ℕ}
    (A : CoinAdversary spec192.P spec192.Pos spec192.Msg σ c1 c2) {cK cC : ℕ}
    (eK : Coin cK ≃ CoinsK spec192.P 224 c1 c2) (eC : Coin cC ≃ CoinsC spec192.P 224 c1 c2)
    (e0 : ℝ) (he0 : 0 < e0) (βK βC : ℝ)
    (hmK : mixWinK spec192.P.w (lChoice 49152 e0) 128 (DKc (spec192.code α e) A 224 eK) ≤ βK)
    (hmC : mixWinC spec192.P.wr (lChoiceC 49152 e0) 120 (DCc (spec192.code α e) A 224 eC) ≤ βC)
    (hβK : βK < (1 - p0 49152) * e0 / 4 / (2 * 128)) (hβC : βC < e0 / 4 / (2 * 120)) :
    |pr (CPA (spec192.code α e) A.toAdv) - 1 / 2| <
      248 * (e0 + (p0 49152 - p0 49152 * p0 49152) + 1 / 2 ^ 191) := by with_reducible apply _root_.Gamgee.Fam.bME <;> assumption
set_option linter.constructorNameAsVariable false in
/-- **gamgee192, quantum IND-CPA from cached search decoding** (attackers whose start state can be
prepared again). For a quantum passive attacker with Born weights `W` and 224-bit sampler words
in the decoders: if the cached key decoder (masks `lChoice 49152 e0`) succeeds with probability
`βK < (1 - 2^-49152) e0 / 4 * tLoss / 256` and the cached ciphertext decoder (masks
`lChoiceC 49152 e0`) with probability `βC < e0 / 4 * tLoss / 240`, then
`|Pr[win] - 1/2| < 248 (e0 + delta + 2^-49152 + 2^-191)`, `delta = 2^-49152 - 2^-98304`. -/
theorem gamgee192_qsearch_le (α : Concrete.GF256) (e : Concrete.GF256 ≃ ReedMuller.code 7 3)
    (W : TwoStageWeights spec192.P spec192.Pos spec192.Msg) (e0 βK βC : ℝ) (he0 : 0 < e0)
    (hmK : qMixKLazy spec192.P.w (lChoice 49152 e0) 128 (searchQaccK spec192 224 α e W) ≤ βK)
    (hmC : qMixCLazy spec192.P.wr (lChoiceC 49152 e0) 120 (searchQaccC spec192 224 α e W) ≤ βC)
    (hβK : βK < (1 - p0 49152) * e0 / 4 * tLoss 49152 (p0 49152) / (2 * 128))
    (hβC : βC < e0 / 4 * tLoss 49152 (p0 49152) / (2 * 120)) :
    |(qCPAWin W (spec192.code α e)).toReal - 1 / 2| <
      248 * (e0 + (p0 49152 - p0 49152 * p0 49152) + p0 49152 + 1 / 2 ^ 191) := by with_reducible apply _root_.Gamgee.Fam.bMK <;> assumption
end
end Gamgee.Fam
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller Asym
/-- **The `BAD` bound at `gamgee256`**: the probability over uniform keys and encryption supports
that more than `delta = 12` of the 56 blocks are bad is at most `2^(-265.415)`. -/
theorem bad_le_256 : prob (BAD (P := gamgee256) 12) ≤ (2 : ℝ) ^ (-(265415 : ℝ) / 1000) := by with_reducible apply _root_.Gamgee.DFR.bkh <;> assumption
/-- **Failure bound at `gamgee256`**: for every Reed-Solomon generator `α` of order 255, symbol
bijection `e`, public matrix `M` and message `msg`, the probability over uniform keys and
encryption supports that decryption fails is at most `2^(-265.415)`. -/
theorem dfr_le_256 (α : Concrete.GF256) (hα : orderOf α = 255)
    (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (M : Matrix (Fin 82944) (Fin 82944) (ZMod 2))
    (msg : Fin 32 → Concrete.GF256) :
    prob (Asym.GFAIL G256 α e M msg) ≤ (2 : ℝ) ^ (-(265415 : ℝ) / 1000) := by with_reducible apply _root_.Gamgee.DFR.bMu <;> assumption
/-- **Message-adaptive failure bound at `gamgee256`**, both shapes: (i) a randomised chooser that
sees the whole sample; (ii) HHK, the average over keys of the worst message, with `e` and `M`
any functions of the keys. -/
theorem dfr_adaptive_le_256 (α : Concrete.GF256) (hα : orderOf α = 255) :
    (∀ ch : Ω G256.toSpace → PMF (GChoice G256 Concrete.GF256),
      avg (fun ω => ((ch ω).toOuterMeasure {x | Asym.GFAIL G256 α x.1 x.2.1 x.2.2 ω}).toReal) ≤
        (2 : ℝ) ^ (-(265415 : ℝ) / 1000)) ∧
    (∀ (e : Key G256.toSpace → Concrete.GF256 ≃ ReedMuller.code 7 3)
        (M : Key G256.toSpace → Matrix (Fin 82944) (Fin 82944) (ZMod 2)),
      avg (fun K : Key G256.toSpace => Finset.univ.sup' Finset.univ_nonempty
          fun msg : Fin 32 → Concrete.GF256 =>
            prob fun β : Fin 56 → Blk G256.toSpace => Asym.GFAIL G256 α (e K) (M K) msg (K, β)) ≤
        (2 : ℝ) ^ (-(265415 : ℝ) / 1000)) := by with_reducible apply _root_.Gamgee.DFR.bMr <;> assumption
end Gamgee.DFR
end
section
set_option exponentiation.threshold 600
namespace Gamgee.Fam
open Gamgee.CPA (Adversary advK1 advC1 BKH BK BCH BC CPA CPA_L CPA_R pr CorrAdv Corr
  gamgee_ind_cpa_single_eps gamgee_ind_cpa_lr_eps)
open Gamgee.DFR (G256)
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Gamgee.FO (SP)
open Gamgee.HQCRelation (unif)
/-- **gamgee256, classical IND-CCA**. -/
theorem gamgee256_cca : Gamgee256Cca := by with_reducible apply _root_.Gamgee.Fam.bog <;> assumption
/-- **gamgee256, QROM IND-CCA, seed model**. Docstring of
`Gamgee256QCca`: `qG` counts every SHA3-512 query on `G`-shaped inputs under either domain byte. -/
theorem gamgee256_qcca : Gamgee256QCca := by with_reducible apply _root_.Gamgee.Fam.boh <;> assumption
/-- **gamgee256, QROM IND-CCA, seed model, depth form**. `qG` and `dG`
count every SHA3-512 query, and its depth, under either domain byte. -/
theorem gamgee256_qcca_depth : Gamgee256QCcaDepth := by with_reducible apply _root_.Gamgee.Fam.boi <;> assumption
/-- **gamgee256, QROM IND-CCA, merged-hash model**. `qG` counts
every SHA3-512 query on `G`-shaped inputs under either domain byte. -/
theorem gamgee256_qcca_merged : Gamgee256QCcaMerged := by with_reducible apply _root_.Gamgee.Fam.boj <;> assumption
/-- **gamgee256, QROM IND-CCA, merged-hash model, depth form**. `qG` and `dG` count every SHA3-512
query, and its depth, under either domain byte. -/
theorem gamgee256_qcca_merged_depth : Gamgee256QCcaMergedDepth := by with_reducible apply _root_.Gamgee.Fam.bMO <;> assumption
section
attribute [local irreducible] Gamgee.S2D.p0
open Gamgee.CPA (AdvK1 AdvC1)
open Gamgee.S2D (p0 decWin decWinC lChoice lChoiceC)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC thrK thrC negK negC)
open Gamgee.Quantum (TwoStageWeights qCPAWin qMixKLazy qMixCLazy tLoss)
/-- **gamgee256, QROM IND-CCA chained to search decoding, seed model**.
`qG` and `dG` count every SHA3-512 query, and its depth, under either domain byte. -/
theorem gamgee256_qcca_search : Gamgee256QCcaSearch := by with_reducible apply _root_.Gamgee.Fam.bMR <;> assumption
set_option linter.constructorNameAsVariable false in
/-- **gamgee256, IND-CPA from runnable classical search decoding.** Let `A` be a passive attacker
given as a coin program, with 288-bit sampler words in the decoders. If the random-choice key
decoder (masks `lChoice 82944 e0`) succeeds with probability `βK < (1 - 2^-82944) e0 / 4 / 256`
and the random-choice ciphertext decoder (masks `lChoiceC 82944 e0`) with probability
`βC < e0 / 4 / 336`, then `|Pr[CPA] - 1/2| < 296 (e0 + delta + 2^-254)`,
`delta = 2^-82944 - 2^-165888`. `2^-254` bounds the key-side and ciphertext-side sampler terms. -/
theorem gamgee256_explicit_le_search (α : Concrete.GF256)
    (e : Concrete.GF256 ≃ ReedMuller.code 7 3) {σ : Type} {c1 c2 : ℕ}
    (A : CoinAdversary spec256.P spec256.Pos spec256.Msg σ c1 c2) {cK cC : ℕ}
    (eK : Coin cK ≃ CoinsK spec256.P 288 c1 c2) (eC : Coin cC ≃ CoinsC spec256.P 288 c1 c2)
    (e0 : ℝ) (he0 : 0 < e0) (βK βC : ℝ)
    (hmK : mixWinK spec256.P.w (lChoice 82944 e0) 128 (DKc (spec256.code α e) A 288 eK) ≤ βK)
    (hmC : mixWinC spec256.P.wr (lChoiceC 82944 e0) 168 (DCc (spec256.code α e) A 288 eC) ≤ βC)
    (hβK : βK < (1 - p0 82944) * e0 / 4 / (2 * 128)) (hβC : βC < e0 / 4 / (2 * 168)) :
    |pr (CPA (spec256.code α e) A.toAdv) - 1 / 2| <
      296 * (e0 + (p0 82944 - p0 82944 * p0 82944) + 1 / 2 ^ 254) := by with_reducible apply _root_.Gamgee.Fam.bMM <;> assumption
set_option linter.constructorNameAsVariable false in
/-- **gamgee256, quantum IND-CPA from cached search decoding** (attackers whose start state can be
prepared again). For a quantum passive attacker with Born weights `W` and 288-bit sampler words
in the decoders: if the cached key decoder (masks `lChoice 82944 e0`) succeeds with probability
`βK < (1 - 2^-82944) e0 / 4 * tLoss / 256` and the cached ciphertext decoder (masks
`lChoiceC 82944 e0`) with probability `βC < e0 / 4 * tLoss / 336`, then
`|Pr[win] - 1/2| < 296 (e0 + delta + 2^-82944 + 2^-254)`, `delta = 2^-82944 - 2^-165888`. -/
theorem gamgee256_qsearch_le (α : Concrete.GF256) (e : Concrete.GF256 ≃ ReedMuller.code 7 3)
    (W : TwoStageWeights spec256.P spec256.Pos spec256.Msg) (e0 βK βC : ℝ) (he0 : 0 < e0)
    (hmK : qMixKLazy spec256.P.w (lChoice 82944 e0) 128 (searchQaccK spec256 288 α e W) ≤ βK)
    (hmC : qMixCLazy spec256.P.wr (lChoiceC 82944 e0) 168 (searchQaccC spec256 288 α e W) ≤ βC)
    (hβK : βK < (1 - p0 82944) * e0 / 4 * tLoss 82944 (p0 82944) / (2 * 128))
    (hβC : βC < e0 / 4 * tLoss 82944 (p0 82944) / (2 * 168)) :
    |(qCPAWin W (spec256.code α e)).toReal - 1 / 2| <
      296 * (e0 + (p0 82944 - p0 82944 * p0 82944) + p0 82944 + 1 / 2 ^ 254) := by with_reducible apply _root_.Gamgee.Fam.bMS <;> assumption
end
end Gamgee.Fam
end
section
open Gamgee.CPA (Params P128)
namespace Gamgee.Fam
/-- **The key sampler's budget at gamgee128**: with a budget of `2 a w + 1000 = 12352` uniform
3-byte (24-bit) candidates, the key sampler runs out before finishing the key rows with probability
at most `2^-3471`. -/
theorem keyFail_spec128 : keyFail spec128.P 3 (2 * 86 * 66 + 1000) ≤ 1 / 2 ^ 3471 := by with_reducible apply _root_.Gamgee.Fam.bMZ <;> assumption
/-- **The key sampler's budget at gamgee192**: with a budget of `2 a w + 1000 = 26088` uniform
3-byte (24-bit) candidates, the key sampler runs out before finishing the key rows with probability
at most `2^-2296`. -/
theorem keyFail_spec192 : keyFail spec192.P 3 (2 * 128 * 98 + 1000) ≤ 1 / 2 ^ 2296 := by with_reducible apply _root_.Gamgee.Fam.bM0 <;> assumption
/-- **The key sampler's budget at gamgee256**: with a budget of `2 a w + 1000 = 34280` uniform
3-byte (24-bit) candidates, the key sampler runs out before finishing the key rows with probability
at most `2^-1000`. -/
theorem keyFail_spec256 : keyFail spec256.P 3 (2 * 128 * 130 + 1000) ≤ 1 / 2 ^ 1000 := by with_reducible apply _root_.Gamgee.Fam.bM1 <;> assumption
end Gamgee.Fam
namespace Gamgee.CCA
open Gamgee.Fam (KeyCands prgAdv keyD1 keyDI keyD3 keyFail_P128)
end Gamgee.CCA
end
section
open scoped ENNReal
namespace Gamgee.Fam
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Cslib.Quantum Cslib.Quantum.QROM
open Gamgee.CPA (Params Rand Mat Vec pr advK1 advC1 BKH BK BCH BC)
open Gamgee.HQCRelation (unif)
open Gamgee.DFR (prob avg prob_eq_card)
open Gamgee.DFR.Asym (famParams famBound)
open Gamgee.S2D (p0 lChoice lChoiceC)
open Gamgee.Join (etaK etaC)
open Gamgee.Quantum (qMixKLazy qMixCLazy)
open Finset
/-- **For the real members**: at `specE r`, `r ≥ 1`, an injective expander has
`xofAdv(D_1) + xofAdv(D_2) ≤ 2^-(256 r) + 4 / 2^(95040 r²)` (point masses). Multiplied by
`|Msg| = 2^(128 r)`, the term in the two-test hypothesis is at most about `2^-(128 r)`, computed
rather than assumed. -/
theorem expInjective_collTests_specE (r : ℕ) (hr : 1 ≤ r) (S : Type) [Field S] [Fintype S]
    [DecidableEq S] [CharP S 2] (MsgSym : Type) [Fintype MsgSym] [DecidableEq MsgSym] (embed : MsgSym → S)
    (unembed : S → MsgSym) (hu : ∀ x, unembed (embed x) = x)
    (xofBytes : (specE r S MsgSym embed unembed hu).Th →
      (specE r S MsgSym embed unembed hu).EncBytes)
    (hX : (specE r S MsgSym embed unembed hu).ExpInjective xofBytes) :
    (specE r S MsgSym embed unembed hu).xofAdv xofBytes
        ((specE r S MsgSym embed unembed hu).qDColl1 xofBytes) +
      (specE r S MsgSym embed unembed hu).xofAdv xofBytes
        (specE r S MsgSym embed unembed hu).qDColl2 ≤
      1 / 2 ^ (256 * r) + 4 / 2 ^ (95040 * r ^ 2) := by with_reducible apply _root_.Gamgee.Fam.bMw <;> assumption
/-- **QROM IND-CCA security of every member at `famParams r` with the injectivity assumption**
(statement, bound and assumptions: `GamgeeFamQCcaInj`). -/
theorem gamgeeFam_qcca_inj (r : ℕ) : GamgeeFamQCcaInj r := by with_reducible apply _root_.Gamgee.Fam.bMW <;> assumption
/-- **gamgee128's QROM bound with the injectivity assumption**, at `spec128` with gamgee128's
constants. -/
theorem gamgee128_qcca_inj :
    QCcaInjAt spec128 (fun xb => spec128.xofAdv xb spec128.DBad + (2 : ℝ) ^ (-(1337 : ℝ) / 10))
      (1 / 2 ^ 98) := by with_reducible apply _root_.Gamgee.Fam.bMA <;> assumption
/-- **For the real members, almost every function is injective on encryption randomness**: all
but a fraction `2^(512 r) / 2^(10000 r²)` of the functions `Th → EncBytes` at `specE r`. -/
theorem expInjective_specE (r : ℕ) (hr : 1 ≤ r) (S : Type) [Field S] [Fintype S]
    [DecidableEq S] [CharP S 2] (MsgSym : Type) [Fintype MsgSym] [DecidableEq MsgSym] (embed : MsgSym → S)
    (unembed : S → MsgSym) (hu : ∀ x, unembed (embed x) = x) :
    prob (fun X : (specE r S MsgSym embed unembed hu).Th →
        (specE r S MsgSym embed unembed hu).EncBytes =>
        ¬ (specE r S MsgSym embed unembed hu).ExpInjective X) ≤
      2 ^ (512 * r) / 2 ^ (10000 * r ^ 2) := by with_reducible apply _root_.Gamgee.Fam.bMx <;> assumption
end Gamgee.Fam
end
section
open Gamgee.Fam (KeyCands)
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.constructorNameAsVariable false
namespace Gamgee.Fam
open scoped ENNReal
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM JointBounded
  RejectionBounded)
open Gamgee.CPA (KeyRows Rand Mat Vec pr advK1 advC1 BKH BK BCH BC)
open Gamgee.FO (SP DE)
open Gamgee.DFR.Asym (famParams famBound)
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Cslib.Quantum Cslib.Quantum.QROM
open Gamgee.HQCRelation (unif)
open Gamgee.DFR.Asym (famParams famBound famBound_nonneg)
open Gamgee.CPA (Params Rand Mat Vec pr advK1 advC1 BKH BK BCH BC)
open Gamgee.DFR (prob avg prob_eq_card)
open Gamgee.S2D (p0 lChoice lChoiceC)
open Gamgee.Join (etaK etaC)
open Gamgee.Quantum (qMixKLazy qMixCLazy)
open Finset
open Gamgee.CPA (pr advK1 advC1 BKH BK BCH BC)
open Gamgee.S2D (lChoice lChoiceC)
open Gamgee.Quantum (qMixKLazy qMixCLazy tLoss)
open Filter Topology
open Gamgee.DFR.Asym (famParams famParamsAt famBound famBound_nonneg)
open Gamgee.CPA (Params pr advK1 advC1 BKH BK BCH BC)
open Gamgee.FO (SP)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC etaK etaC)
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM)
open Gamgee.CPA (BK BC BKH BCH advK1 advC1 K1_real K1_ideal C1_real C1_ideal)
open Gamgee.CPA (pr)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC)
open Gamgee.CPA (Adversary advK1 advC1 BKH BK BCH BC CPA CPA_L CPA_R pr CorrAdv Corr
  gamgee_ind_cpa_single_eps gamgee_ind_cpa_lr_eps)
open Gamgee.DFR (G192)
open Gamgee.CPA (AdvK1 AdvC1)
open Gamgee.S2D (p0 decWin decWinC lChoice lChoiceC)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC thrK thrC negK negC)
open Gamgee.Quantum (TwoStageWeights qCPAWin qMixKLazy qMixCLazy tLoss)
open Gamgee.DFR (G256)
/-- `Gamgee192CcaReal` from the closed `gamgee192_cca`. -/
theorem gamgee192_cca_realKeys : Gamgee192CcaReal := by with_reducible apply _root_.Gamgee.Fam.bMD <;> assumption
/-- `Gamgee256CcaReal` from the closed `gamgee256_cca`. -/
theorem gamgee256_cca_realKeys : Gamgee256CcaReal := by with_reducible apply _root_.Gamgee.Fam.bML <;> assumption
/-- `GamgeeFamQCcaReal` from the closed `gamgeeFam_qcca`. -/
theorem gamgeeFam_qcca_realKeys (r : ℕ) : GamgeeFamQCcaReal r := by with_reducible apply _root_.Gamgee.Fam.bMX <;> assumption
/-- `GamgeeFamQCcaAsymptoticReal` from the closed `gamgeeFam_qcca_asymptotic`. -/
theorem gamgeeFam_qcca_asymptotic_realKeys : GamgeeFamQCcaAsymptoticReal := by with_reducible apply _root_.Gamgee.Fam.bMV <;> assumption
/-- `Gamgee128QCcaMergedReal` from the closed `gamgee128_qcca_merged`. -/
theorem gamgee128_qcca_merged_realKeys : Gamgee128QCcaMergedReal := by with_reducible apply _root_.Gamgee.Fam.bMC <;> assumption
/-- `Gamgee128QCcaDepthReal` from the closed `gamgee128_qcca_depth`. -/
theorem gamgee128_qcca_depth_realKeys : Gamgee128QCcaDepthReal := by with_reducible apply _root_.Gamgee.Fam.bMz <;> assumption
/-- `Gamgee192QCcaReal` from the closed `gamgee192_qcca`. -/
theorem gamgee192_qcca_realKeys : Gamgee192QCcaReal := by with_reducible apply _root_.Gamgee.Fam.bMI <;> assumption
/-- `Gamgee192QCcaDepthReal` from the closed `gamgee192_qcca_depth`. -/
theorem gamgee192_qcca_depth_realKeys : Gamgee192QCcaDepthReal := by with_reducible apply _root_.Gamgee.Fam.bMF <;> assumption
/-- `Gamgee192QCcaMergedReal` from the closed `gamgee192_qcca_merged`. -/
theorem gamgee192_qcca_merged_realKeys : Gamgee192QCcaMergedReal := by with_reducible apply _root_.Gamgee.Fam.bMH <;> assumption
/-- `Gamgee256QCcaReal` from the closed `gamgee256_qcca`. -/
theorem gamgee256_qcca_realKeys : Gamgee256QCcaReal := by with_reducible apply _root_.Gamgee.Fam.bMQ <;> assumption
/-- `Gamgee256QCcaDepthReal` from the closed `gamgee256_qcca_depth`. -/
theorem gamgee256_qcca_depth_realKeys : Gamgee256QCcaDepthReal := by with_reducible apply _root_.Gamgee.Fam.bMN <;> assumption
/-- `Gamgee256QCcaMergedReal` from the closed `gamgee256_qcca_merged`. -/
theorem gamgee256_qcca_merged_realKeys : Gamgee256QCcaMergedReal := by with_reducible apply _root_.Gamgee.Fam.bMP <;> assumption
end Gamgee.Fam
namespace Gamgee.CCA
open scoped ENNReal
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM JointBounded
  RejectionBounded)
open Gamgee.CPA (P128 Pos128 Msg128 code128 KeyRows Rand Mat Vec pr advK1 advC1 BKH BK BCH BC)
open Gamgee.FO (SP DE)
/-- `Gamgee128CcaReal` from the closed `gamgee128_cca`. -/
theorem gamgee128_cca_realKeys : Gamgee128CcaReal := by with_reducible apply _root_.Gamgee.CCA.bMi <;> assumption
end Gamgee.CCA
namespace Gamgee.QCCA
open scoped ENNReal
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Cslib.Quantum Cslib.Quantum.QROM
open Gamgee.CCA
open Gamgee.CPA (P128 Pos128 Msg128 code128 KeyRows Rand Mat Vec pr advK1 advC1 BKH BK BCH BC)
open Gamgee.FO (SP)
open Gamgee.HQCRelation (unif)
open Gamgee.S2D (p0 lChoice lChoiceC)
open Gamgee.Quantum (qMixKLazy qMixCLazy qaccK qaccC qLoss128)
/-- `Gamgee128QCcaReal` from the closed `gamgee128_qcca`. -/
theorem gamgee128_qcca_realKeys : Gamgee128QCcaReal := by with_reducible apply _root_.Gamgee.QCCA.bM8 <;> assumption
end Gamgee.QCCA
end
section
attribute [-instance] _root_.instCommCStarAlgebraComplex
public section
namespace Cslib.Quantum.QuantumGL
open Finset BitString
variable {K W : Type} [Fintype K] [DecidableEq K] [Fintype W]
/-- The quantum Goldreich-Levin bound with its prediction bias and prediction probability written
out, for use without unfolding the definitions. -/
theorem quantumGLBound_explicit
    (U : (K → Bool) → EuclideanSpace ℂ (Bool × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × W))
    (α : EuclideanSpace ℂ (Bool × W)) (hα : ‖α‖ = 1) (s : K → Bool) :
    4 * ((∑ r : K → Bool, ∑ w : W, ‖(U r α).ofLp (s ⬝ᵥ r, w)‖ ^ 2) / 2 ^ Fintype.card K -
        1 / 2) ^ 2 ≤ measureProb (glRun U α) (univ.filter fun p => p.1 = s) := by with_reducible apply _root_.Cslib.Quantum.QuantumGL.aaM <;> assumption
end Cslib.Quantum.QuantumGL
end
end
section
attribute [-instance] _root_.Gamgee.QCCA.instFintypeRowVal
open scoped ENNReal
open Finset Matrix
open Cslib.Quantum (measureProb measureProb_mono measureProb_nonneg)
open Cslib.Quantum.QuantumGL (glRun)
open Gamgee.DFR (avg avg_prod avg_equiv avg_const avg_sub avg_mono avg_finset_sum avg_nonneg
  avg_const_mul)
open Gamgee.HQCRelation (WVec Secret Cand IsSolution unif unif_apply)
open Gamgee.S2D (pubRow pubU pubG bitK tM ts tMC tS tG perpU p0 IsSolutionC MatS Col)
open Gamgee.CPA
open Gamgee.Sampler (Words randW)
namespace Gamgee.Quantum
namespace CircuitAttacker
variable {P : Params} {Pos Msg V : Type} [Fintype Msg] [Fintype V]
variable (A : CircuitAttacker P Pos Msg V)
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
end CircuitAttacker
namespace CircuitAttacker
variable {P : Params} {Pos Msg V : Type} [Fintype Msg] [Fintype V]
variable (A : CircuitAttacker P Pos Msg V)
end CircuitAttacker
set_option linter.constructorNameAsVariable false in
/-- **Quantum search for `gamgee128` from a quantum IND-CPA circuit attacker with quantum advice
(quantum Goldreich-Levin, Adcock and Cleve).** The theorem is about **circuit attackers with
advice** (`CircuitAttacker`: any workspace `V`, any unit advice state, any unitary per stage).
Their advantage is read in the terms of the classical chain
(`circuitCPAWin = qCPAWin A.weights`); the converse, that every `TwoStageWeights` attacker comes
from a circuit, is not claimed. For every such `A` and every `adv ≤ |Pr[A wins] - 1/2|` with
`2^-95 + 2^-n ≤ adv / 176` (`n = 24704`):

`(86/176) · succK + (90/176) · succC ≥ (1 - 2^-n)² (adv/176 - 2^-95 - 2^-n)²`,

where `succK` is the success of the key-side decoder (uniform index `i < 86`, one uniform (K1)
instance `(M, x + y M)`, output a valid `(x', y')`) and `succC` that of the ciphertext-side
decoder (uniform index `j < 90`, one uniform (C1) instance, output a valid `(r1', r2')`). So
`max(succK, succC)` is at least the same bound.

**The decoders are buildable from a finite gate set.** Each decoder runs the attacker's circuit
once and its inverse once, on one copy of the advice. Its coin register holds only uniform bit
strings, prepared exactly by a Hadamard gate on every
qubit; the fixed-weight key rows and encryption rows are computed from 128-bit words by
`SampleEncrypt_128` (`keyCoins`, `encCoins`) as classical controls. The `2^-95` term is the
price of that sampler: its statistical distance over the 176
hybrid steps.

**Cost.** One decoder run costs about `2 T`, where `T` is the cost of one run of the hybrid
predictor: the attacker's circuit **plus** the hybrid's own work (up to 86 syndromes `x + y M`,
the 90 columns of the encryption and the `tM` transform, each a dense `n × n` binary product,
about `2^37` gates per run, done reversibly; the sampler's 352 weight-66 vectors from 128-bit
words add far less, about `2^30` gates by an estimate that is not verified), so
`T ≥ 2^37` even for a trivial attacker. The time/success ratio is about
`2 T / ((1 - 2^-n)² (adv/176)²) ≈ T · 2^15.9 / adv²`.

**Where the statement is concretely meaningful (N1).** Against the best known quantum attacks on
`gamgee128` (`2^87` to `2^104` gates, no depth limit), the bound is concretely meaningful from an
advantage of about `2^-17` (against `2^87`) to `2^-26` (against `2^104`) for attacks of that
size, with `T = 2^37`. It says nothing concrete about an attacker with advantage `2^-60`. The
square comes from Goldreich-Levin and the factor `176²` from the hybrid; neither can be removed in
this proof. Depth limits are not modelled. -/
theorem gamgee128_qgl {V : Type} [Fintype V] (α : Concrete.GF256)
    (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult)
    (A : CircuitAttacker P128 Pos128 Msg128 V) (adv : ℝ)
    (hadv : adv ≤ |(A.circuitCPAWin (code128 α e)).toReal - 1 / 2|)
    (hpos : 1 / 2 ^ 95 + p0 P128.n ≤ adv / 176) :
    (1 - p0 P128.n) ^ 2 * (adv / 176 - 1 / 2 ^ 95 - p0 P128.n) ^ 2 ≤
      86 / 176 * A.succK (CircuitAttacker.keyCoins P128 128) (code128 α e) +
        90 / 176 * A.succC (CircuitAttacker.encCoins P128 128) (code128 α e) := by with_reducible apply _root_.Gamgee.Quantum.bM_ <;> assumption
end Gamgee.Quantum
end
