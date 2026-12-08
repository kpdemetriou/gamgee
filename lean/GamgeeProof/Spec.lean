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
import GamgeeProof.SpecM
section
open Matrix
namespace Gamgee
variable {F : Type*} [CommRing F] {ι ρ γ : Type*} [Fintype ι]
/-- Public key rows (spec sections 7 and 13): `S_i = X_i + Y_i M`, for each key row `i`.
`X i` and `Y i` are the secret rows `x_i`, `y_i`; `M` is the public matrix. -/
def S (M : Matrix ι ι F) (X Y : ρ → ι → F) : ρ → ι → F :=
  fun i => X i + Y i ᵥ* M
/-- First ciphertext part (spec sections 7 and 13): `U_j = R1_j + R2_j M^T`, for each ciphertext
row (grid column) `j`. `R1 j`, `R2 j` are the encryption rows `r1_j`, `r2_j`. -/
def U (M : Matrix ι ι F) (R1 R2 : γ → ι → F) : γ → ι → F :=
  fun j => R1 j + R2 j ᵥ* Mᵀ
/-- Second ciphertext part at grid cell `(i, j)` (spec section 13):
`V = cw + ⟨S_i, R2_j⟩ + E_ij`, where `cw i j` is the codeword bit placed at that cell and
`E i j` the optional extra noise (zero in Gamgee itself, `e` in the HQC instance). -/
def V (M : Matrix ι ι F) (X Y : ρ → ι → F) (R2 : γ → ι → F) (cw E : ρ → γ → F) :
    ρ → γ → F :=
  fun i j => cw i j + S M X Y i ⬝ᵥ R2 j + E i j
/-- Decryption input at grid cell `(i, j)` (spec sections 7 and 13): `noisy = V + ⟨Y_i, U_j⟩`,
the value handed to the decoder. -/
def noisy (M : Matrix ι ι F) (X Y : ρ → ι → F) (R1 R2 : γ → ι → F) (cw E : ρ → γ → F) :
    ρ → γ → F :=
  fun i j => V M X Y R2 cw E i j + Y i ⬝ᵥ U M R1 R2 j
end Gamgee
end
section
open Matrix
namespace Gamgee
namespace Decoding
variable {P : Type*} [Fintype P]
/-- The noise `e` on one block is strictly closer, in Hamming distance, to `0` than to every
nonzero codeword of `C`. -/
def innerGood (C : Set (P → ZMod 2)) (e : P → ZMod 2) : Prop :=
  ∀ c' ∈ C, c' ≠ 0 → hammingDist e 0 < hammingDist e c'
/-- The noise `e` on one block is "bad": some nonzero codeword `c'` is at least as close to `e` as
`0` is (`dist(e, c') ≤ dist(e, 0)`). This is the negation of `innerGood`. Ties count as bad. It
mentions only the noise and the code, never the message. -/
def innerBad (C : Set (P → ZMod 2)) (e : P → ZMod 2) : Prop :=
  ∃ c' ∈ C, c' ≠ 0 ∧ hammingDist e c' ≤ hammingDist e 0
/-- Hypothesis on the inner decoder: whenever a codeword `c` is received with noise `e` that is
strictly closer to `0` than to every nonzero codeword, the decoder returns `c`.
Every maximum-likelihood (nearest-codeword) decoder satisfies this, whatever its tie rule.
HQC's Hadamard decoder for the duplicated
Reed-Muller code is such a decoder (`Gamgee.ReedMuller.hadamardDecode_spec`). -/
def InnerDecoderSpec (C : Set (P → ZMod 2)) (dec : (P → ZMod 2) → C) : Prop :=
  ∀ c ∈ C, ∀ e, innerGood C e → (dec (c + e) : P → ZMod 2) = c
variable {Msg : Type*} {n1 : ℕ}
/-- Full decoding of a received word `y` (one vector per block): inner-decode each block, then
outer-decode. -/
def decode {C : Set (P → ZMod 2)} (dec : (P → ZMod 2) → C) (outerDec : (Fin n1 → C) → Msg)
    (y : Fin n1 → P → ZMod 2) : Msg :=
  outerDec fun k => dec (y k)
open Classical in
/-- The blocks whose noise is `innerBad`. Depends on the noise and the code only. -/
noncomputable def badBlocks (C : Set (P → ZMod 2)) (N : Fin n1 → P → ZMod 2) : Finset (Fin n1) :=
  Finset.univ.filter fun k => innerBad C (N k)
end Decoding
variable {F : Type*} [CommRing F] {ι ρ γ Pos : Type*} [Fintype ι]
/-- The decoder input at codeword position `p` (spec section 7, `PKE.Decrypt`, with `E = 0`):
`V[p] + ⟨Y_row(p), U_col(p)⟩`, where `V[p] = cw[p] + ⟨S_row(p), R2_col(p)⟩` and the layout
`L p = (row(p), col(p))` is an arbitrary function from positions to grid cells. -/
def decInputAt (M : Matrix ι ι F) (X Y : ρ → ι → F) (R1 R2 : γ → ι → F) (L : Pos → ρ × γ)
    (cw : Pos → F) : Pos → F :=
  fun p => cw p + S M X Y (L p).1 ⬝ᵥ R2 (L p).2 + Y (L p).1 ⬝ᵥ U M R1 R2 (L p).2
end Gamgee
end
section
open Matrix
namespace HQC
variable {F : Type*} [CommRing F] {n : ℕ} [NeZero n]
/-- Product in `F[X]/(X^n - 1)` on coefficient vectors (cyclic convolution):
`(f * g)_t = ∑_k f_k g_(t-k)`, indices mod `n`. -/
def cmul (f g : ZMod n → F) : ZMod n → F :=
  fun t => ∑ k, f k * g (t - k)
/-- Rotation by `t` (spec section 13: `X^t`), i.e. multiplication by `X^t` in the ring:
`(X^t f)_l = f_(l - t)`. -/
def rot (t : ZMod n) (f : ZMod n → F) : ZMod n → F :=
  fun l => f (l - t)
/-- Index reversal (spec section 13): `sigma(v)_k = v_(-k mod n)`. -/
def sigma (f : ZMod n → F) : ZMod n → F :=
  fun k => f (-k)
/-- The circulant matrix of `h` (spec section 13): `M[k][l] = h[(l - k) mod n]`, so row `k` is
`X^k h`. -/
def circulant (h : ZMod n → F) : Matrix (ZMod n) (ZMod n) F :=
  Matrix.of fun k l => h (l - k)
/-- HQC public key `s = x + h*y` (HQC key generation). -/
def s (x y h : ZMod n → F) : ZMod n → F := x + cmul h y
/-- HQC first ciphertext part `u = r1 + h*r2` (HQC encryption). -/
def u (r1 r2 h : ZMod n → F) : ZMod n → F := r1 + cmul h r2
/-- HQC second ciphertext part `v = encode(m) + s*r2 + e`, before truncation (HQC encryption).
`cw` is the codeword `encode(m)` padded with zeros to length `n`. -/
def v (cw s r2 e : ZMod n → F) : ZMod n → F := cw + cmul s r2 + e
namespace Instance
/-- `M = Rot(h)`, the circulant matrix of `h`. -/
def M (h : ZMod n → F) : Matrix (ZMod n) (ZMod n) F := circulant h
/-- Key rows `X_t = X^-t x` (rotation of `x` by `-t`), so `X_t[k] = x[(k + t) mod n]`. -/
def X (x : ZMod n → F) : ZMod n → ZMod n → F := fun t => rot (-t) x
/-- Key rows `Y_t = X^-t y`. -/
def Y (y : ZMod n → F) : ZMod n → ZMod n → F := fun t => rot (-t) y
/-- The single ciphertext row `R1_0 = sigma(r1)`. -/
def R1 (r1 : ZMod n → F) : Fin 1 → ZMod n → F := fun _ => sigma r1
/-- The single ciphertext row `R2_0 = sigma(r2)`. -/
def R2 (r2 : ZMod n → F) : Fin 1 → ZMod n → F := fun _ => sigma r2
/-- Noise grid `E[t][0] = e[t]`. -/
def E (e : ZMod n → F) : ZMod n → Fin 1 → F := fun t _ => e t
/-- Layout `L(p) = (p, 0)`: codeword bit `t` sits at cell `(t, 0)`. -/
def CW (cw : ZMod n → F) : ZMod n → Fin 1 → F := fun t _ => cw t
end Instance
end HQC
end
section
open Matrix
namespace Gamgee
namespace ReedMuller
open Decoding
variable {m mult : ℕ}
/-- Positions of a duplicated RM(1, m) word: copy `r` and point `x ∈ F_2^m`. -/
abbrev Pos (m mult : ℕ) := Fin mult × (Fin m → ZMod 2)
/-- The codeword with linear part `u` and constant `b`: `(r, x) ↦ ⟨u, x⟩ + b`. -/
def word (u : Fin m → ZMod 2) (b : ZMod 2) : Pos m mult → ZMod 2 :=
  fun p => u ⬝ᵥ p.2 + b
/-- The duplicated RM(1, m) code: all `word u b`. -/
def code (m mult : ℕ) : Set (Pos m mult → ZMod 2) :=
  Set.range fun ub : (Fin m → ZMod 2) × ZMod 2 => word ub.1 ub.2
theorem word_mem (u : Fin m → ZMod 2) (b : ZMod 2) : (word u b : Pos m mult → ZMod 2) ∈ code m mult :=
  ⟨(u, b), rfl⟩
/-- For `mult ≥ 1` distinct `(u, b)` give distinct codewords (so the code has `2^(m+1)` words). -/
theorem word_injective (hmult : 0 < mult) :
    Function.Injective fun ub : (Fin m → ZMod 2) × ZMod 2 => (word ub.1 ub.2 : Pos m mult → ZMod 2) := by
  classical
  rintro ⟨u, b⟩ ⟨u', b'⟩ h
  have h0 := congrFun h (⟨0, hmult⟩, 0)
  simp only [word, dotProduct_zero, zero_add] at h0
  subst h0
  refine Prod.ext ?_ rfl
  funext i
  have hi := congrFun h (⟨0, hmult⟩, Pi.single i 1)
  simpa [word, dotProduct_single] using hi
/-- A bit as a sign: `0 ↦ +1`, `1 ↦ -1`. -/
def sgn (a : ZMod 2) : ℤ := if a = 0 then 1 else -1
/-- The received word with its `mult` copies summed as `±1` values, at point `x`. -/
def summed (y : Pos m mult → ZMod 2) (x : Fin m → ZMod 2) : ℤ :=
  ∑ r : Fin mult, sgn (y (r, x))
/-- The Hadamard (Walsh) transform of the summed word, by its defining sum:
`T(u) = Σ_x summed(x) (-1)^⟨u, x⟩`. -/
def transform (y : Pos m mult → ZMod 2) (u : Fin m → ZMod 2) : ℤ :=
  ∑ x, summed y x * sgn (u ⬝ᵥ x)
/-- The sign rule: constant `1` exactly when the coefficient is negative. -/
def signBit (t : ℤ) : ZMod 2 := if t < 0 then 1 else 0
/-- The index of `u` in the Rust loop over transform coefficients: `u` read as a binary number,
coordinate `i` being bit `i`. -/
def index (u : Fin m → ZMod 2) : ℕ := ∑ i, (u i).val * 2 ^ (i : ℕ)
/-- The coefficients of largest absolute value. -/
def peaks (y : Pos m mult → ZMod 2) : Finset (Fin m → ZMod 2) :=
  Finset.univ.filter fun u => ∀ v, |transform y v| ≤ |transform y u|
theorem peaks_nonempty (y : Pos m mult → ZMod 2) : (peaks y).Nonempty := by
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m → ZMod 2))
    (fun u => |transform y u|) Finset.univ_nonempty
  exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun v => hu v (Finset.mem_univ _)⟩⟩
theorem exists_first_peak (y : Pos m mult → ZMod 2) :
    ∃ u ∈ peaks y, ∀ u' ∈ peaks y, index u ≤ index u' :=
  Finset.exists_min_image _ _ (peaks_nonempty y)
/-- The peak the Rust loop keeps: a coefficient of largest absolute value, the one of lowest
index among those (the loop replaces its peak only on a strictly larger absolute value). -/
noncomputable def firstPeak (y : Pos m mult → ZMod 2) : Fin m → ZMod 2 :=
  Classical.choose (exists_first_peak y)
/-- **The Hadamard decoder**: linear part the first peak `u`, constant `1` exactly when the
coefficient at `u` is negative. -/
noncomputable def hadamardDecode (y : Pos m mult → ZMod 2) : code m mult :=
  ⟨word (firstPeak y) (signBit (transform y (firstPeak y))), word_mem _ _⟩
end ReedMuller
end Gamgee
end
section
open Polynomial
namespace Gamgee
namespace ReedSolomon
variable {F : Type*} [Field F]
/-- The polynomial of a word: `Σ_i c_i X^i`. -/
noncomputable def toPoly {n : ℕ} (c : Fin n → F) : F[X] :=
  ∑ i : Fin n, C (c i) * X ^ (i : ℕ)
/-- The generator polynomial `g(X) = Π_{j=1}^{2 delta} (X - α^j)`. -/
noncomputable def gen (α : F) (δ : ℕ) : F[X] :=
  ∏ j ∈ Finset.range (2 * δ), (X - C (α ^ (j + 1)))
section Decoder
variable [DecidableEq F] {Msg : Type*} [Fintype Msg] [Nonempty Msg] {n : ℕ}
end Decoder
/-- `m(X) X^(2 delta)` for a message `m` of `k` symbols. -/
noncomputable def shifted (δ k : ℕ) (msg : Fin k → F) : F[X] :=
  toPoly msg * X ^ (2 * δ)
/-- The systematic codeword polynomial: `m(X) X^(2 delta) - (m(X) X^(2 delta) mod g)`. -/
noncomputable def sysPoly (α : F) (δ k : ℕ) (msg : Fin k → F) : F[X] :=
  shifted δ k msg - shifted δ k msg %ₘ gen α δ
/-- The systematic encoder (as in `reed_solomon.rs`): symbol `i` of the codeword is coefficient
`i` of `sysPoly`; the message sits in positions `2 delta .. 2 delta + k - 1`. -/
noncomputable def sysEnc (α : F) (δ k n : ℕ) (msg : Fin k → F) : Fin n → F :=
  fun i => (sysPoly α δ k msg).coeff i
end ReedSolomon
end Gamgee
end
section
namespace Gamgee
namespace RSDecode
/-- `loopUp lo m f s`: apply `f lo`, then `f (lo + 1)`, ..., then `f (lo + m - 1)` to `s`. -/
def loopUp {σ : Type*} (lo : ℕ) : ℕ → (ℕ → σ → σ) → σ → σ
  | 0, _, s => s
  | m + 1, f, s => loopUp (lo + 1) m f (f lo s)
/-- `loopDown hi m f s`: apply `f hi`, then `f (hi - 1)`, ..., then `f (hi - m + 1)` to `s`. -/
def loopDown {σ : Type*} (hi : ℕ) : ℕ → (ℕ → σ → σ) → σ → σ
  | 0, _, s => s
  | m + 1, f, s => loopDown (hi - 1) m f (f hi s)
section Lemmas
variable {σ : Type*}
end Lemmas
section Arrays
open Function
variable {α : Type*}
end Arrays
end RSDecode
end Gamgee
end
section
namespace Gamgee
namespace RSDecode
open Function
variable {F : Type*} [Field F] [DecidableEq F]
/-- `ALPHA_IJ_POW[i][t] = α^((i+1)(t+1))`. -/
def alphaIJPow (α : F) (i t : ℕ) : F := α ^ ((i + 1) * (t + 1))
/-- `EVAL_ALPHA_POW[i][t] = β_i^(t+1)`, where `β_i = (α^(n1 - K + i))⁻¹` is the point at which the
error locator is evaluated for message position `i`. -/
def evalAlphaPow (α : F) (n1 K i t : ℕ) : F := ((α ^ (n1 - K + i))⁻¹) ^ (t + 1)
/-- `compute_syndromes`: for `i` in `0..2T`, `S_i = Σ_{j=1}^{n1-1} cdw_j α^((i+1) j) + cdw_0`. -/
def syndromes (α : F) (T K : ℕ) (cdw : ℕ → F) : ℕ → F :=
  loopUp 0 (2 * T) (fun i S =>
    let S := loopUp 1 (2 * T + K - 1)
      (fun j S => update S i (S i + cdw j * alphaIJPow α i (j - 1))) S
    update S i (S i + cdw 0)) (fun _ => 0)
/-- The state of the Berlekamp-Massey loop of `compute_error_locator_polynomial`: `sigma`,
`deg_sigma`, `x_sigma_rho`, `deg_sigma_rho`, `rho` (the Rust's `u16` value `0xFFFF` is `-1`),
`d_rho`, `d_mu`. -/
structure BMState (F : Type*) where
  sigma : ℕ → F
  degSigma : ℕ
  xSigmaRho : ℕ → F
  degSigmaRho : ℕ
  rho : ℤ
  dRho : F
  dMu : F
/-- The state before the loop: `sigma = 1`, `x_sigma_rho = x`, `rho = -1`, `d_rho = 1`,
`d_mu = S_0`. -/
def bmInit (syn : ℕ → F) : BMState F where
  sigma := update (fun _ => 0) 0 1
  degSigma := 0
  xSigmaRho := update (fun _ => 0) 1 1
  degSigmaRho := 0
  rho := -1
  dRho := 1
  dMu := syn 0
/-- `sigma_update`: `sigma[i] ^= d * x_sigma_rho[i]` for `i` in `1..=lim`. -/
def sigmaUpdate (sigma xSigmaRho : ℕ → F) (d : F) (lim : ℕ) : ℕ → F :=
  loopUp 1 lim (fun i s => update s i (s i + d * xSigmaRho i)) sigma
/-- The loop limit `lim = min(mu + 1, T)`. -/
def bmLim (T mu : ℕ) : ℕ := if mu + 1 < T then mu + 1 else T
/-- One iteration `mu` of the Berlekamp-Massey loop. -/
def bmStep (T : ℕ) (syn : ℕ → F) (mu : ℕ) (st : BMState F) : BMState F :=
  let sigmaMu := st.sigma
  let degSigmaMu := st.degSigma
  let dMuOverDRho := st.dMu * st.dRho⁻¹
  let sigma := sigmaUpdate st.sigma st.xSigmaRho dMuOverDRho (bmLim T mu)
  let degXSigmaRho : ℤ := (mu : ℤ) - st.rho + st.degSigmaRho
  let promote : Bool := decide (st.dMu ≠ 0 ∧ (degSigmaMu : ℤ) < degXSigmaRho)
  let degSigma := if promote then degXSigmaRho.toNat else degSigmaMu
  let xSigmaRho := loopDown T T
    (fun i x => update x i (if promote then sigmaMu (i - 1) else x (i - 1))) st.xSigmaRho
  let degSigmaRho := if promote then degSigmaMu else st.degSigmaRho
  let rho : ℤ := if promote then (mu : ℤ) else st.rho
  let dRho := if promote then st.dMu else st.dRho
  let dMu := if mu + 1 < 2 * T then
      loopUp 1 (bmLim T mu) (fun i d => d + sigma i * syn (mu + 1 - i)) (syn (mu + 1))
    else st.dMu
  { sigma := sigma, degSigma := degSigma, xSigmaRho := xSigmaRho, degSigmaRho := degSigmaRho,
    rho := rho, dRho := dRho, dMu := dMu }
/-- The state after the `2T` iterations. -/
def bmRun (T : ℕ) (syn : ℕ → F) : BMState F :=
  loopUp 0 (2 * T) (bmStep T syn) (bmInit syn)
/-- `compute_error_locator_polynomial`: the `T + 1` coefficients of `sigma`. -/
def errorLocator (T : ℕ) (syn : ℕ → F) : ℕ → F :=
  (bmRun T syn).sigma
/-- `evaluate_poly_at_powers`: `poly_0 + Σ_{j=1}^{T} poly_j pows_(j-1)`. -/
def evalPolyAtPowers (T : ℕ) (poly pows : ℕ → F) : F :=
  loopUp 1 T (fun j out => out + poly j * pows (j - 1)) (poly 0)
/-- `compute_error_positions`: flag `i` (for `i` in `0..K`) is set when `σ(β_i) = 0`. -/
def errorPositions (α : F) (T K : ℕ) (sigma : ℕ → F) : ℕ → Bool :=
  loopUp 0 K (fun i e =>
    update e i (decide (evalPolyAtPowers T sigma (evalAlphaPow α (2 * T + K) K i) = 0)))
    (fun _ => false)
/-- `batch_inverse`: inverts the `K` entries with one field inversion, a zero entry treated as
`1`. The first loop stores the prefix products, the countdown loop the inverses. -/
def batchInverse (K : ℕ) (a : ℕ → F) : ℕ → F :=
  let safe : ℕ → F := fun i => if a i = 0 then 1 else a i
  let pre : (ℕ → F) × F :=
    loopUp 0 K (fun i st => (update st.1 i st.2, st.2 * safe i)) ((fun _ => 0), 1)
  let invAll := pre.2⁻¹
  let post : (ℕ → F) × F :=
    loopDown (K - 1) K (fun i st => (update st.1 i (pre.1 i * st.2 * invAll), st.2 * safe i))
      ((fun _ => 0), 1)
  post.1
/-- `compute_z_polynomial`: `z_0 = 1` and, for `i` in `0..T`,
`z_(i+1) = S_i + Σ_{j=0}^{i-1} σ_(j+1) S_(i-1-j) + σ_(i+1)`. -/
def zPoly (T : ℕ) (syn sigma : ℕ → F) : ℕ → F :=
  loopUp 0 T (fun i z =>
    let z := update z (i + 1) (syn i)
    let z := loopUp 0 i (fun j z => update z (i + 1) (z (i + 1) + sigma (j + 1) * syn (i - 1 - j))) z
    update z (i + 1) (z (i + 1) + sigma (i + 1))) (update (fun _ => 0) 0 1)
/-- The odd part of `σ`: `sigma_odd[i] = sigma[i]` for odd `i ≤ T` (the Rust loop
`i = 1, 3, 5, ...` while `i ≤ T`, here counted by `c` with `i = 2c + 1`). -/
def sigmaOdd (T : ℕ) (sigma : ℕ → F) : ℕ → F :=
  loopUp 0 ((T + 1) / 2) (fun c so => update so (2 * c + 1) (sigma (2 * c + 1))) (fun _ => 0)
/-- The numerator `z(β_i)` and denominator `σ_odd(β_i)` arrays of `correct_errors`. -/
def numDen (α : F) (T K : ℕ) (z so : ℕ → F) : (ℕ → F) × (ℕ → F) :=
  loopUp 0 K (fun i st =>
    (update st.1 i (evalPolyAtPowers T z (evalAlphaPow α (2 * T + K) K i)),
     update st.2 i (evalPolyAtPowers T so (evalAlphaPow α (2 * T + K) K i))))
    ((fun _ => 0), (fun _ => 0))
/-- `correct_errors`: message symbol `i` is `cdw_(2T + i)`, plus `z(β_i) / σ_odd(β_i)` when position
`i` is flagged and the denominator is nonzero. -/
def correctErrors (α : F) (T K : ℕ) (cdw syn sigma : ℕ → F) (pos : ℕ → Bool) : ℕ → F :=
  let z := zPoly T syn sigma
  let so := sigmaOdd T sigma
  let nd := numDen α T K z so
  let inv := batchInverse K nd.2
  loopUp 0 K (fun i msg =>
    update msg i (cdw (i + 2 * T) +
      (if pos i = true ∧ nd.2 i ≠ 0 then nd.1 i * inv i else 0))) (fun _ => 0)
/-- `decode`: syndromes, Berlekamp-Massey, root search, error values. -/
def decode (α : F) (T K : ℕ) (cdw : ℕ → F) : ℕ → F :=
  let syn := syndromes α T K cdw
  let sigma := errorLocator T syn
  let pos := errorPositions α T K sigma
  correctErrors α T K cdw syn sigma pos
/-- A word of length `n` as an array. -/
def ofWord {n : ℕ} (r : Fin n → F) : ℕ → F :=
  fun j => if h : j < n then r ⟨j, h⟩ else 0
/-- The decoder on words: a received word of `n` symbols to `K` message symbols. The Rust has
`n = 2T + K` (`N1 - K == G - 1`); the function is defined for every `n`. -/
def rsDecode (α : F) (T K n : ℕ) (r : Fin n → F) : Fin K → F :=
  fun i => decode α T K (ofWord r) i
end RSDecode
end Gamgee
end
section
open Matrix
namespace Gamgee
namespace Concrete
open Gamgee.Decoding Gamgee.ReedMuller Gamgee.ReedSolomon
section General
variable {P : Type*} [Fintype P] {S : Type*} [Field S] [Fintype S] [DecidableEq S]
/-- The concatenated encoder: systematic Reed-Solomon, then each symbol to its inner codeword. -/
noncomputable def concatEnc {C : Set (P → ZMod 2)} (e : S ≃ C) (α : S) (δ k n : ℕ) :
    (Fin k → S) → Fin n → C :=
  fun msg i => e (sysEnc α δ k n msg i)
/-- The outer decoder: each inner decoder output back to its symbol, then the model of
`reed_solomon.rs` `decode` (`RSDecode.rsDecode`, with `delta` the correction capacity). -/
def concatOuterDec {C : Set (P → ZMod 2)} (e : S ≃ C) (α : S) (δ k n : ℕ) :
    (Fin n → C) → Fin k → S :=
  fun w => RSDecode.rsDecode α δ k n fun i => e.symm (w i)
variable {m mult : ℕ}
end General
/-- GF(2^8), as Mathlib's `GaloisField 2 8` (unique up to isomorphism). -/
abbrev GF256 := GaloisField 2 8
noncomputable instance : Fintype GF256 := Fintype.ofFinite _
noncomputable instance : DecidableEq GF256 := Classical.decEq _
end Concrete
end Gamgee
end
section
open Matrix Finset
open scoped ENNReal
namespace Gamgee.HQCRelation
section Common
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Hamming weight: the number of nonzero coordinates of `v`. -/
def wt (v : ι → ZMod 2) : ℕ := (univ.filter fun k => v k ≠ 0).card
/-- Vectors of weight exactly `w`. -/
abbrev WVec (ι : Type*) [Fintype ι] [DecidableEq ι] (w : ℕ) := {v : ι → ZMod 2 // wt v = w}
/-- A secret key row `(x, y)`, both of weight `w`. -/
abbrev Secret (ι : Type*) [Fintype ι] [DecidableEq ι] (w : ℕ) := WVec ι w × WVec ι w
/-- An attacker's candidate for one key row: any pair of vectors. -/
abbrev Cand (ι : Type*) := (ι → ZMod 2) × (ι → ZMod 2)
/-- The sum of all bits of `v` (its parity). -/
def bitSum (v : ι → ZMod 2) : ZMod 2 := ∑ k, v k
/-- `c = (x', y')` is a valid solution for the public row `t` under `M`: both parts have weight `w`
and `x' + y' M = t`. It need not be the secret that produced `t`. -/
def IsSolution (w : ℕ) (M : Matrix ι ι (ZMod 2)) (t : ι → ZMod 2) (c : Cand ι) : Prop :=
  wt c.1 = w ∧ wt c.2 = w ∧ c.1 + c.2 ᵥ* M = t
theorem wt_indicator (s : Finset ι) :
    wt (fun k => if k ∈ s then (1 : ZMod 2) else 0) = s.card := by
  unfold wt
  congr 1
  ext k
  by_cases hk : k ∈ s <;> simp [hk]
/-- Weight-`w` vectors exist when `w ≤ n`. -/
theorem wvec_nonempty {w : ℕ} (hw : w ≤ Fintype.card ι) : Nonempty (WVec ι w) := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (univ : Finset ι)) (n := w)
    (by simpa using hw)
  exact ⟨⟨_, (wt_indicator s).trans hs⟩⟩
/-- The uniform average of a constant is that constant (over a nonempty finite set). -/
theorem avg_const {T : Type*} [Fintype T] [Nonempty T] (c : ℝ≥0∞) :
    (Fintype.card T : ℝ≥0∞)⁻¹ * ∑ _t : T, c = c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]
/-- The uniform distribution on a nonempty finite type, as a `PMF`: every element has probability
`1 / card T`. -/
noncomputable def unif (T : Type*) [Fintype T] [Nonempty T] : PMF T :=
  PMF.ofFintype (fun _ => (Fintype.card T : ℝ≥0∞)⁻¹) (by
    rw [← avg_const (T := T) 1, Finset.mul_sum, mul_one])
end Common
section Embedding
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
/-- Gamgee's public key for secrets `sec i = (x_i, y_i)`: rows `S_i = x_i + y_i M`, as `Gamgee.S`. -/
def pk (M : Matrix ι ι (ZMod 2)) {w : ℕ} (sec : ρ → Secret ι w) : ρ → ι → ZMod 2 :=
  Gamgee.S M (fun i => (sec i).1.1) (fun i => (sec i).2.1)
/-- Success probability of a Gamgee key-recovery attacker `A` for the matrix `M`. The key rows
`(x_i, y_i)`, `i : ρ` (so `a = card ρ`), are independent and uniform among weight-`w` pairs. `A`
sees `M` and all rows `S_i` and returns a distribution over candidates (so it may be randomised).
It wins if, for every row `i`, its candidate is a valid solution for `S_i` (`IsSolution`). -/
noncomputable def keyWin (w : ℕ) (M : Matrix ι ι (ZMod 2))
    (A : Matrix ι ι (ZMod 2) → (ρ → ι → ZMod 2) → PMF (ρ → Cand ι)) : ℝ≥0∞ :=
  (Fintype.card (ρ → Secret ι w) : ℝ≥0∞)⁻¹ * ∑ sec : ρ → Secret ι w,
    (A M (pk M sec)).toOuterMeasure {c | ∀ i, IsSolution w M (pk M sec i) (c i)}
/-- The public key with the target row `t` planted at row `i₀` and honest rows from `rest`
elsewhere. -/
def plantedPk (M : Matrix ι ι (ZMod 2)) {w : ℕ} (i₀ : ρ) (t : ι → ZMod 2)
    (rest : {i // i ≠ i₀} → Secret ι w) : ρ → ι → ZMod 2 :=
  fun i => if h : i = i₀ then t else (rest ⟨i, h⟩).1.1 + (rest ⟨i, h⟩).2.1 ᵥ* M
/-- The single-row attacker built from `A`: given `M` and the target row `t`, sample the other
rows honestly (uniform weight-`w` pairs), put `t` at row `i₀`, run `A`, return its row `i₀`. -/
noncomputable def plant (w : ℕ) [Nonempty (WVec ι w)] (i₀ : ρ)
    (A : Matrix ι ι (ZMod 2) → (ρ → ι → ZMod 2) → PMF (ρ → Cand ι)) :
    Matrix ι ι (ZMod 2) → (ι → ZMod 2) → PMF (Cand ι) :=
  fun M t => (unif ({i // i ≠ i₀} → Secret ι w)).bind fun rest =>
    (A M (plantedPk M i₀ t rest)).map fun c => c i₀
variable {n : ℕ} [NeZero n]
/-- Success probability of an HQC key-recovery attacker `C`: `h` uniform on all bit vectors of
length `n`, `(x, y)` a uniform pair of weight-`w` vectors, public key `s = x + h*y` (`HQC.s`).
`C` sees `(h, s)`; it wins with any valid solution: `(x', y')` both of weight `w` with
`x' + h*y' = s`. This is HQC's key problem at dimension `n` and weight `w`. It is not a statement
about HQC-1's exact sizes (HQC-1 takes `n` prime with `X^n - 1` of a special form, and its own
weights), nor about attacks on ciphertexts. -/
noncomputable def hqcWin (w : ℕ)
    (C : (ZMod n → ZMod 2) → (ZMod n → ZMod 2) → PMF (Cand (ZMod n))) : ℝ≥0∞ :=
  (Fintype.card (ZMod n → ZMod 2) : ℝ≥0∞)⁻¹ * ∑ h : ZMod n → ZMod 2,
    (Fintype.card (Secret (ZMod n) w) : ℝ≥0∞)⁻¹ * ∑ z : Secret (ZMod n) w,
      (C h (HQC.s z.1.1 z.2.1 h)).toOuterMeasure
        {c | wt c.1 = w ∧ wt c.2 = w ∧ HQC.s c.1 c.2 h = HQC.s z.1.1 z.2.1 h}
end Embedding
section Cyclic
variable {n : ℕ} [NeZero n]
/-- Acceptance probability of a test `T` on real cyclic keys: `h` uniform, `(x, y)` a uniform pair
of weight-`w` vectors, input `(h, s = x + h*y)`. `T h s ∈ [0, 1]` is the probability that the test
accepts, so randomised tests are included. -/
noncomputable def cycReal (w : ℕ) (T : (ZMod n → ZMod 2) → (ZMod n → ZMod 2) → ℝ≥0∞) : ℝ≥0∞ :=
  (Fintype.card (ZMod n → ZMod 2) : ℝ≥0∞)⁻¹ * ∑ h : ZMod n → ZMod 2,
    (Fintype.card (Secret (ZMod n) w) : ℝ≥0∞)⁻¹ * ∑ z : Secret (ZMod n) w,
      T h (HQC.s z.1.1 z.2.1 h)
/-- Acceptance probability of `T` on uniform input: `h` and `s` independent and uniform. -/
noncomputable def cycIdeal (T : (ZMod n → ZMod 2) → (ZMod n → ZMod 2) → ℝ≥0∞) : ℝ≥0∞ :=
  (Fintype.card (ZMod n → ZMod 2) : ℝ≥0∞)⁻¹ * ∑ h : ZMod n → ZMod 2,
    (Fintype.card (ZMod n → ZMod 2) : ℝ≥0∞)⁻¹ * ∑ s : ZMod n → ZMod 2, T h s
/-- The parity test for weight `w`: accept `(h, s)` when `sum(s) = w * (1 + sum h)` mod 2. For even
`w` this is "the bits of `s` sum to 0", which does not look at `h`. -/
def parityTest (w : ℕ) (h s : ZMod n → ZMod 2) : ℝ≥0∞ :=
  if bitSum s = (w : ZMod 2) * (1 + bitSum h) then 1 else 0
end Cyclic
section Unstructured
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Acceptance probability of a test `T` that looks only at one public row, on a real Gamgee row:
`M` uniform, `(x, y)` a uniform pair of weight-`w` vectors, input `S = x + y M`. `T S ∈ [0, 1]` is
the probability of accepting (randomised tests included). -/
noncomputable def gamReal (w : ℕ) (T : (ι → ZMod 2) → ℝ≥0∞) : ℝ≥0∞ :=
  (Fintype.card (Matrix ι ι (ZMod 2)) : ℝ≥0∞)⁻¹ * ∑ M : Matrix ι ι (ZMod 2),
    (Fintype.card (Secret ι w) : ℝ≥0∞)⁻¹ * ∑ z : Secret ι w, T (z.1.1 + z.2.1 ᵥ* M)
/-- Acceptance probability of `T` on the ideal input: `M` and `S` independent and uniform; `T`
sees only `S`. -/
noncomputable def gamIdeal (T : (ι → ZMod 2) → ℝ≥0∞) : ℝ≥0∞ :=
  (Fintype.card (Matrix ι ι (ZMod 2)) : ℝ≥0∞)⁻¹ * ∑ _M : Matrix ι ι (ZMod 2),
    (Fintype.card (ι → ZMod 2) : ℝ≥0∞)⁻¹ * ∑ t : ι → ZMod 2, T t
end Unstructured
end Gamgee.HQCRelation
end
section
open Finset Matrix
namespace Gamgee.DFR
open Gamgee.Decoding Gamgee.ReedMuller
/-- The uniform average of a real function on a finite type. -/
noncomputable def avg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α
open Classical in
/-- The uniform probability of an event on a finite type. -/
noncomputable def prob {α : Type*} [Fintype α] (E : α → Prop) : ℝ :=
  avg fun x => if E x then 1 else 0
/-- Parameters of the failure-rate model. The inner code is duplicated RM(1, 7); `row` and `col`
are the layout of one block (the same in every block): bit `t` of a block sits at key row `row t`
and at column `col t` among the block's `c` columns. -/
structure Params where
  n : ℕ
  w : ℕ
  wr : ℕ
  a : ℕ
  c : ℕ
  mult : ℕ
  n1 : ℕ
  row : Pos 7 mult → Fin a
  col : Pos 7 mult → Fin c
/-- Supports of size `w` in `Fin n`. -/
abbrev Supp (n w : ℕ) := {s : Finset (Fin n) // s.card = w}
variable (P : Params)
/-- One key row `(x_i, y_i)`. -/
abbrev KRow := Supp P.n P.w × Supp P.n P.w
/-- The key: `a` rows. -/
abbrev Key := Fin P.a → KRow P
/-- A key row as raw sets (also the sample space of the Bernoulli comparison model). -/
abbrev RawRow := Finset (Fin P.n) × Finset (Fin P.n)
/-- One encryption column `(r2_j, r1_j)`. -/
abbrev Col := Supp P.n P.wr × Supp P.n P.wr
/-- The `c` columns of one block. -/
abbrev Blk := Fin P.c → Col P
/-- The sample space: key and the encryption columns of all `n1` blocks. -/
abbrev Ω := Key P × (Fin P.n1 → Blk P)
variable {P}
/-- The raw sets of a key. -/
def Key.raw (K : Key P) : Fin P.a → RawRow P := fun i => ((K i).1.1, (K i).2.1)
/-- The noise bit of a key row `(x, y)` and a column `(r2, r1)`:
`|x ∩ r2| + |y ∩ r1| mod 2`. -/
def cell (z : RawRow P) (s : Col P) : ZMod 2 :=
  (((z.1 ∩ s.1.1).card + (z.2 ∩ s.2.1).card : ℕ) : ZMod 2)
/-- The noise of one block, for any (raw) key. -/
def noise (K : Fin P.a → RawRow P) (β : Blk P) : Pos 7 P.mult → ZMod 2 :=
  fun t => cell (K (P.row t)) (β (P.col t))
/-- The event `B` of `Gamgee.Decoding`: more than `delta` bad blocks. -/
def BAD (delta : ℕ) (ω : Ω P) : Prop :=
  delta < (badBlocks (code 7 P.mult) fun k => noise ω.1.raw (ω.2 k)).card
/-- The indicator vector of a set, over bits. -/
def ind {n : ℕ} (s : Finset (Fin n)) : Fin n → ZMod 2 := fun x => if x ∈ s then 1 else 0
/-- The layout as a map from (block, bit) to grid cells `(row, (block, column))`. -/
def layout (P : Params) : Fin P.n1 × Pos 7 P.mult → Fin P.a × (Fin P.n1 × Fin P.c) :=
  fun q => (P.row q.2, (q.1, P.col q.2))
/-- The key and encryption rows of `ω` as bit vectors, in the form the scheme's definitions
take. -/
def Xv (ω : Ω P) : Fin P.a → Fin P.n → ZMod 2 := fun i => ind (ω.1 i).1.1
def Yv (ω : Ω P) : Fin P.a → Fin P.n → ZMod 2 := fun i => ind (ω.1 i).2.1
def R1v (ω : Ω P) : Fin P.n1 × Fin P.c → Fin P.n → ZMod 2 := fun j => ind (ω.2 j.1 j.2).2.1
def R2v (ω : Ω P) : Fin P.n1 × Fin P.c → Fin P.n → ZMod 2 := fun j => ind (ω.2 j.1 j.2).1.1
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
variable (P : Params)
/-- The 254 nonconstant codewords `x ↦ ⟨u, x⟩ + b` (`u ≠ 0`) of RM(1, 7). -/
abbrev Idx := {ub : (Fin 7 → ZMod 2) × ZMod 2 // ub.1 ≠ 0}
/-- The support of codeword `d` in a duplicated block. -/
def supp (d : Idx) : Finset (Pos 7 P.mult) :=
  univ.filter fun t => word (mult := P.mult) d.1.1 d.1.2 t = 1
/-- Block `β` reaches the majority on support `d`: at least half of its cells carry noise 1
(ties included). -/
def reach (d : Idx) (K : Fin P.a → RawRow P) (β : Blk P) : Prop :=
  (supp P d).card ≤ 2 * ((supp P d).filter fun t => noise K β t = 1).card
/-- The event `A`: `m` independent blocks with one uniform key all reach the majority
on the same support `d`. Its probability is `E_K q_d(K)^m`. -/
noncomputable def Ajoint (m : ℕ) (d : Idx) : ℝ :=
  prob fun ω : Key P × (Fin m → Blk P) => ∀ k, reach P d ω.1.raw (ω.2 k)
/-- Mass of a set `s ⊆ Fin n` under independent Bernoulli(`q`) coordinates. -/
noncomputable def bw (q : ℝ) (s : Finset (Fin P.n)) : ℝ := q ^ s.card * (1 - q) ^ (P.n - s.card)
/-- Mass of a raw key under independent Bernoulli(`q`) key bits (both halves of every row). -/
noncomputable def wB (q : ℝ) (K : Fin P.a → RawRow P) : ℝ := ∏ i, bw P q (K i).1 * bw P q (K i).2
open Classical in
/-- `P(A | S)` with Bernoulli(`q`) key bits, for fixed encryption columns `S` of `m` blocks. -/
noncomputable def condB (q : ℝ) {m : ℕ} (d : Idx) (S : Fin m → Blk P) : ℝ :=
  ∑ K : Fin P.a → RawRow P, wB P q K * if ∀ k, reach P d K (S k) then 1 else 0
/-- `P(A)` with Bernoulli(`q`) key bits and uniform encryption supports. -/
noncomputable def AjointB (q : ℝ) (m : ℕ) (d : Idx) : ℝ :=
  avg fun S : Fin m → Blk P => condB P q d S
/-- The set of block columns in which key row `i` has a cell of `supp d` (its type `tau`). -/
def rowMask (d : Idx) (i : Fin P.a) : Finset (Fin P.c) :=
  ((supp P d).filter fun t => P.row t = i).image P.col
/-- `sig[tau]`: the number of key rows of type `tau`. -/
def sig (d : Idx) (τ : Finset (Fin P.c)) : ℕ := (univ.filter fun i => rowMask P d i = τ).card
/-- The active columns of a block: those holding a cell of `supp d`. -/
def active (d : Idx) : Finset (Fin P.c) := (supp P d).image P.col
/-- The likelihood ratio of an assignment with `h` ones on `u` fixed coordinates: uniform
weight-`w` subset of `Fin n` against independent Bernoulli(`q`) coordinates. -/
noncomputable def Hratio (n w u : ℕ) (q : ℝ) (h : ℕ) : ℝ :=
  ((n - u).choose (w - h) / n.choose w : ℝ) / (q ^ h * (1 - q) ^ (u - h))
/-- `H(n, w, u, q)`: the maximum of `Hratio` over feasible `h`. -/
noncomputable def H (n w u : ℕ) (q : ℝ) : ℝ :=
  ((range (u + 1)).filter fun h => h ≤ w ∧ w - h ≤ n - u).fold max 0 (Hratio n w u q)
/-- `H_d = Π_tau H(n, w, min(n, wr m |tau|), q)^(2 sig[tau])`. -/
noncomputable def Hd (d : Idx) (q : ℝ) (m : ℕ) : ℝ :=
  ∏ τ : Finset (Fin P.c), H P.n P.w (min P.n (P.wr * m * τ.card)) q ^ (2 * sig P d τ)
/-- The `2n` physical positions: coordinate and half (`0`: the `x`/`r2` half, `1`: `y`/`r1`). -/
abbrev PosX := Fin P.n × Fin 2
variable {P}
/-- The support of a column in one half. -/
def halfSet (s : Col P) (h : Fin 2) : Finset (Fin P.n) := if h = 0 then s.1.1 else s.2.1
variable (P)
/-- `c(x)`: for each active column `j`, the number of the `m` blocks whose column `j` contains
position `x` (zero for inactive columns). -/
def cnt (d : Idx) {m : ℕ} (S : Fin m → Blk P) (x : PosX P) : Fin P.c → ℕ := fun j =>
  if j ∈ active P d then (univ.filter fun k => x.1 ∈ halfSet (S k j) x.2).card else 0
variable {P}
/-- `d(x) = Σ_j c_j`. -/
def deg (c : Fin P.c → ℕ) : ℕ := ∑ j, c j
/-- `h_tau = Σ_{j ∈ tau} c_j`. -/
def hit (τ : Finset (Fin P.c)) (c : Fin P.c → ℕ) : ℕ := ∑ j ∈ τ, c j
variable (P)
/-- The lost positions of column `(k, j)`: members of its support (either half) of degree
at least 2. -/
def lost (d : Idx) {m : ℕ} (S : Fin m → Blk P) (k : Fin m) (j : Fin P.c) : ℕ :=
  (univ.filter fun x : PosX P => x.1 ∈ halfSet (S k j) x.2 ∧ 2 ≤ deg (cnt P d S x)).card
/-- `T_max`: the largest lost count over active columns. -/
def Tmax (d : Idx) {m : ℕ} (S : Fin m → Blk P) : ℕ :=
  univ.sup fun kj : Fin m × Fin P.c => if kj.2 ∈ active P d then lost P d S kj.1 kj.2 else 0
/-- `p_l = (1 - (1-2q)^(2wr - l))/2`. -/
noncomputable def pl (q : ℝ) (wr l : ℕ) : ℝ := (1 - (1 - 2 * q) ^ (2 * wr - l)) / 2
/-- `b(p) = 1 + (t-1) p`. -/
noncomputable def bt (t p : ℝ) : ℝ := 1 + (t - 1) * p
/-- Tilted variance `V(p) = t p (1-p) / b(p)^2`. -/
noncomputable def Vt (t p : ℝ) : ℝ := t * p * (1 - p) / bt t p ^ 2
/-- The lattice bound `M(v) = Σ_i C(W/2, 2i) C(2i, i) v^(2i) (1-2v)^(W/2-2i)`: the probability that a walk of `W/2` steps taking `±1` with
probability `v` each, and `0` otherwise, ends at 0. -/
noncomputable def Mpk (W : ℕ) (v : ℝ) : ℝ :=
  ∑ i ∈ range (W / 4 + 1),
    ((W / 2).choose (2 * i) * (2 * i).choose i : ℝ) * v ^ (2 * i) * (1 - 2 * v) ^ (W / 2 - 2 * i)
noncomputable def v0 (q : ℝ) (wr : ℕ) (t : ℝ) (T : ℕ) : ℝ :=
  min (Vt t (pl q wr T)) (Vt t (pl q wr 0))
noncomputable def v1 (q : ℝ) (wr : ℕ) (t : ℝ) (T : ℕ) : ℝ :=
  min (Vt t (1 - pl q wr T)) (Vt t (1 - pl q wr 0))
/-- `E = max(1, (M(v1)/M(v0))^(1/W))`. -/
noncomputable def Ech (W : ℕ) (q : ℝ) (wr : ℕ) (t : ℝ) (T : ℕ) : ℝ :=
  max 1 ((Mpk W (v1 q wr t T) / Mpk W (v0 q wr t T)) ^ ((1 : ℝ) / W))
/-- `R = E b(1-p_T)/b(p_T)`. -/
noncomputable def Rch (W : ℕ) (q : ℝ) (wr : ℕ) (t : ℝ) (T : ℕ) : ℝ :=
  Ech W q wr t T * bt t (1 - pl q wr T) / bt t (pl q wr T)
/-- `L = b(p_1)/b(p_0)`. -/
noncomputable def Lch (q : ℝ) (wr : ℕ) (t : ℝ) : ℝ := bt t (pl q wr 1) / bt t (pl q wr 0)
/-- `B = b(p_0)^W t^(-W/2) min(1, M(v0) t/(t-1))`. -/
noncomputable def base (W : ℕ) (q : ℝ) (wr : ℕ) (t : ℝ) (T : ℕ) : ℝ :=
  bt t (pl q wr 0) ^ W / t ^ (W / 2) * min 1 (Mpk W (v0 q wr t T) * t / (t - 1))
/-- `W = |supp d|`. -/
def Wd (d : Idx) : ℕ := (supp P d).card
/-- `f(c) = Π_{tau, h_tau ≥ 2} [L^h_tau (1 - q + q R^h_tau)]^sig[tau]`. -/
noncomputable def fpos (d : Idx) (q : ℝ) (t : ℝ) (T : ℕ) (c : Fin P.c → ℕ) : ℝ :=
  ∏ τ : Finset (Fin P.c),
    if 2 ≤ hit τ c then
      (Lch q P.wr t ^ hit τ c * (1 - q + q * Rch (Wd P d) q P.wr t T ^ hit τ c)) ^ sig P d τ
    else 1
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
variable (P : Params)
/-- The measure change on the key side, with the likelihood constant `H_d`. -/
def MeasureChange (q : ℝ) (m : ℕ) : Prop :=
  ∀ d : Idx, Ajoint P m d ≤ Hd P d q m * AjointB P q m d
/-- The bound conditional on the encryption supports, for every tilt `t > 1`. -/
def ConditionalTilt (q : ℝ) (m : ℕ) : Prop :=
  ∀ (d : Idx) (T : ℕ) (t : ℝ), 1 < t → ∀ S : Fin m → Blk P, Tmax P d S ≤ T →
    condB P q d S ≤ base (Wd P d) q P.wr t T ^ m * ∏ x : PosX P, fpos P d q t T (cnt P d S x)
/-- Negative association, product form (used for 9): for a uniform `k`-subset `X` of `Fin N`,
a partition of `Fin N` into blocks `blk : Fin N → ι` and nonnegative functions `φ_b`, each
increasing in the restriction of `X` to block `b`,
`E Π_b φ_b(X ∩ block b) ≤ Π_b E φ_b(X ∩ block b)`. -/
def NegAssoc (N k : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (blk : Fin N → ι) (φ : ι → Finset (Fin N) → ℝ),
    (∀ b s, 0 ≤ φ b s) → (∀ b s s', s ⊆ s' → φ b s ≤ φ b s') →
    avg (fun X : Supp N k => ∏ b, φ b (X.1.filter fun x => blk x = b)) ≤
      ∏ b, avg (fun X : Supp N k => φ b (X.1.filter fun x => blk x = b))
section Avg
variable {α : Type*} [Fintype α]
end Avg
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
theorem index_lt (x : Fin 7 → ZMod 2) : index x < 128 := by
  unfold index
  calc ∑ i, (x i).val * 2 ^ (i : ℕ) ≤ ∑ i : Fin 7, 1 * 2 ^ (i : ℕ) :=
        Finset.sum_le_sum fun i _ =>
          Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (ZMod.val_lt (x i)))
    _ < 128 := by simp [Fin.sum_univ_succ]
/-- The bit index `t` of a block position: `128 r + Σ_i x_i 2^i`. -/
def bitIdx (t : Pos 7 2) : ℕ := t.1.val * 128 + index t.2
theorem bitIdx_lt (t : Pos 7 2) : bitIdx t < 256 := by
  have := index_lt t.2
  have := t.1.isLt
  unfold bitIdx; omega
/-- The parameter set `gamgee128` with `n1 = 30`. -/
def gamgee128 : Params where
  n := 24704
  w := 66
  wr := 66
  a := 86
  c := 3
  mult := 2
  n1 := 30
  row := fun t => ⟨bitIdx t % 86, Nat.mod_lt _ (by norm_num)⟩
  col := fun t => ⟨bitIdx t / 86, by have := bitIdx_lt t; omega⟩
end Gamgee.DFR
end
section
open scoped ENNReal
namespace Gamgee.CPA
open Gamgee.DFR (avg)
open Gamgee.HQCRelation (unif)
/-- `Pr[G.main() : res]`: the probability that the game returns `true`. -/
noncomputable def pr (g : PMF Bool) : ℝ := (g true).toReal
/-- `{0,1}`: the uniform bit. -/
noncomputable def coin : PMF Bool := unif Bool
end Gamgee.CPA
end
section
open Matrix
open Gamgee.HQCRelation (WVec wt unif wvec_nonempty)
namespace Gamgee.CPA
/-- Rows of length `n` over bits. -/
abbrev Vec (n : ℕ) := Fin n → ZMod 2
/-- `n x n` bit matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)
/-- Parameters (spec section 2): vector length `n`, key-row weight `w`, encryption-row weight
`wr`, `a` key rows (grid rows), `b` encryption rows (grid columns). The two inequalities are
hypotheses carried by the parameter set. -/
structure Params where
  n : ℕ
  w : ℕ
  wr : ℕ
  a : ℕ
  b : ℕ
  hw : w ≤ n
  hwr : wr ≤ n
instance instNonemptyW (P : Params) : Nonempty (WVec (Fin P.n) P.w) :=
  wvec_nonempty (by simpa using P.hw)
instance instNonemptyWr (P : Params) : Nonempty (WVec (Fin P.n) P.wr) :=
  wvec_nonempty (by simpa using P.hwr)
/-- The error-correcting code and the codeword layout. -/
structure Code (Pos Msg : Type) (a b : ℕ) where
  encode : Msg → Pos → ZMod 2
  decode : (Pos → ZMod 2) → Msg
  layout : Pos → Fin a × Fin b
/-- The rows of a matrix whose rows are fixed-weight vectors, as plain rows. -/
def rowsV {k n w : ℕ} (X : Fin k → WVec (Fin n) w) : Fin k → Vec n := fun i => (X i).1
section Scheme
variable (P : Params) (Pos Msg : Type)
/-- Public key `(M, S)`. -/
abbrev PK := Mat P.n × (Fin P.a → Vec P.n)
/-- Secret key `Y`. -/
abbrev SK := Fin P.a → Vec P.n
/-- Ciphertext `(U, V)`: `b` rows and the transmitted bits, one per codeword position. -/
abbrev CT := (Fin P.b → Vec P.n) × (Pos → ZMod 2)
/-- Encryption randomness `(R1, R2)`. -/
abbrev Rand := (Fin P.b → WVec (Fin P.n) P.wr) × (Fin P.b → WVec (Fin P.n) P.wr)
/-- Key rows `X` or `Y`: `a` rows of weight `w` (the support of `dK`). -/
abbrev KeyRows := Fin P.a → WVec (Fin P.n) P.w
/-- Encryption rows `R1` or `R2`: `b` rows of weight `wr` (the support of `dR`). -/
abbrev EncRows := Fin P.b → WVec (Fin P.n) P.wr
variable {P Pos Msg}
/-- The `a x b` grid of masks: cell `(i, j)` is `<S_i, R2_j>`. -/
def mask {a b n : ℕ} (S : Fin a → Vec n) (R2 : Fin b → Vec n) : Fin a → Fin b → ZMod 2 :=
  fun i j => S i ⬝ᵥ R2 j
/-- The transmitted bits `V[p] = cw[p] + G[row p, col p]`. -/
def wire (C : Code Pos Msg P.a P.b) (G : Fin P.a → Fin P.b → ZMod 2) (m : Msg) : Pos → ZMod 2 :=
  fun p => C.encode m p + G (C.layout p).1 (C.layout p).2
/-- The key pair built from `M`, `X`, `Y`: public key `(M, X + Y M)`, secret key `Y`. -/
def kgOut (M : Mat P.n) (X Y : KeyRows P) : PK P × SK P :=
  ((M, Gamgee.S M (rowsV X) (rowsV Y)), rowsV Y)
variable (P) in
/-- Key generation: `M` uniform, then `X`, then `Y` with independent weight-`w` rows. -/
noncomputable def kg : PMF (PK P × SK P) :=
  (unif (Mat P.n)).bind fun M => (unif (KeyRows P)).bind fun X =>
    (unif (KeyRows P)).bind fun Y => PMF.pure (kgOut M X Y)
variable (P) in
/-- The encryption randomness: `R1` and `R2` drawn independently from `dR`. -/
noncomputable def randd : PMF (Rand P) :=
  (unif (EncRows P)).bind fun R1 => (unif (EncRows P)).bind fun R2 => PMF.pure (R1, R2)
/-- Encryption with randomness `r`: `U = R1 + R2 M^T`, `V[p] = cw[p] + <S_row p, R2_col p>`. -/
def enc (C : Code Pos Msg P.a P.b) (r : Rand P) (pk : PK P) (m : Msg) : CT P Pos :=
  (Gamgee.U pk.1 (rowsV r.1) (rowsV r.2), wire C (mask pk.2 (rowsV r.2)) m)
/-- The decoder input `V[p] + <Y_row p, U_col p>`. -/
def noisy (C : Code Pos Msg P.a P.b) (sk : SK P) (c : CT P Pos) : Pos → ZMod 2 :=
  fun p => c.2 p + sk (C.layout p).1 ⬝ᵥ c.1 (C.layout p).2
/-- Decryption: never reports failure, returns `Some (decode (noisy sk c))`. -/
def dec (C : Code Pos Msg P.a P.b) (sk : SK P) (c : CT P Pos) : Option Msg :=
  some (C.decode (noisy C sk c))
/-- Probabilistic encryption: `r <$ randd; return enc r pk m`. -/
noncomputable def encP (C : Code Pos Msg P.a P.b) (pk : PK P) (m : Msg) : PMF (CT P Pos) :=
  (randd P).bind fun r => PMF.pure (enc C r pk m)
end Scheme
section CPA
variable {P : Params} {Pos Msg : Type}
variable (P Pos Msg) in
/-- An IND-CPA attacker with explicit state of type `σ`: `choose` sees the
public key and returns two messages and a state; `guess` sees the state and the challenge. -/
structure Adversary (σ : Type) where
  choose : PK P → PMF (Msg × Msg × σ)
  guess : σ → CT P Pos → PMF Bool
/-- The IND-CPA game: `(pk, sk) <@ kg; (m0, m1) <@ A.choose(pk); b <$ {0,1};
c <@ enc(pk, b ? m1 : m0); b' <@ A.guess(c); return b' = b`.
-/
noncomputable def CPA (C : Code Pos Msg P.a P.b) {σ : Type} (A : Adversary P Pos Msg σ) : PMF Bool :=
  (kg P).bind fun ks => (A.choose ks.1).bind fun t => coin.bind fun bit =>
    (encP C ks.1 (if bit then t.2.1 else t.1)).bind fun c =>
      (A.guess t.2.2 c).bind fun b' => PMF.pure (decide (b' = bit))
end CPA
section Decision
variable (P : Params) {Pos Msg : Type}
/-- A distinguisher for (K): sees `M` and the `a` rows of `S`. -/
abbrev AdvK := Mat P.n → (Fin P.a → Vec P.n) → PMF Bool
/-- A distinguisher for (C): sees `M`, `S`, the `b` rows of `U` and the
`a x b` grid `G`. -/
abbrev AdvC := Mat P.n → (Fin P.a → Vec P.n) → (Fin P.b → Vec P.n) → (Fin P.a → Fin P.b → ZMod 2) →
  PMF Bool
variable {P}
/-- The (K) distinguisher built from `A`: plays the IND-CPA game for `A` with the public key it is
given. -/
noncomputable def BK (C : Code Pos Msg P.a P.b) {σ : Type} (A : Adversary P Pos Msg σ) : AdvK P :=
  fun M S => (A.choose (M, S)).bind fun t => coin.bind fun bit =>
    (randd P).bind fun r =>
      (A.guess t.2.2 (enc C r (M, S) (if bit then t.2.1 else t.1))).bind fun b' =>
        PMF.pure (decide (b' = bit))
/-- The (C) distinguisher built from `A`: uses the given `U` as the first ciphertext part and
masks the codeword with the given grid `G` at the transmitted cells. -/
noncomputable def BC (C : Code Pos Msg P.a P.b) {σ : Type} (A : Adversary P Pos Msg σ) : AdvC P :=
  fun M S U G => (A.choose (M, S)).bind fun t => coin.bind fun bit =>
    (A.guess t.2.2 (U, wire C G (if bit then t.2.1 else t.1))).bind fun b' =>
      PMF.pure (decide (b' = bit))
end Decision
section Single
variable (P : Params)
/-- A (K1) distinguisher: sees `M` and one row `s`. -/
abbrev AdvK1 := Mat P.n → Vec P.n → PMF Bool
/-- A (C1) distinguisher: sees `M`, `S`, one row `u` and one column `g` of
`a` mask bits. -/
abbrev AdvC1 := Mat P.n → (Fin P.a → Vec P.n) → Vec P.n → (Fin P.a → ZMod 2) → PMF Bool
/-- Game (K1), real: `M <$ dM; x <$ dw; y <$ dw; D.guess(M, x + y M)`. -/
noncomputable def K1_real (D : AdvK1 P) : PMF Bool :=
  (unif (Mat P.n)).bind fun M => (unif (WVec (Fin P.n) P.w)).bind fun x =>
    (unif (WVec (Fin P.n) P.w)).bind fun y => D M (x.1 + y.1 ᵥ* M)
/-- Game (K1), ideal: `M <$ dM; s <$ uniform row; D.guess(M, s)`. -/
noncomputable def K1_ideal (D : AdvK1 P) : PMF Bool :=
  (unif (Mat P.n)).bind fun M => (unif (Vec P.n)).bind fun s => D M s
/-- Game (C1), real: `M <$ dM; S <$ dS; r1 <$ dwr; r2 <$ dwr;
D.guess(M, S, r1 + r2 M^T, S r2^T)`. -/
noncomputable def C1_real (D : AdvC1 P) : PMF Bool :=
  (unif (Mat P.n)).bind fun M => (unif (Fin P.a → Vec P.n)).bind fun S =>
    (unif (WVec (Fin P.n) P.wr)).bind fun r1 => (unif (WVec (Fin P.n) P.wr)).bind fun r2 =>
      D M S (r1.1 + r2.1 ᵥ* Mᵀ) (fun i => S i ⬝ᵥ r2.1)
/-- Game (C1), ideal: `M <$ dM; S <$ dS; u <$ uniform row; g <$ uniform a x 1;
D.guess(M, S, u, g)`. -/
noncomputable def C1_ideal (D : AdvC1 P) : PMF Bool :=
  (unif (Mat P.n)).bind fun M => (unif (Fin P.a → Vec P.n)).bind fun S =>
    (unif (Vec P.n)).bind fun u => (unif (Fin P.a → ZMod 2)).bind fun g => D M S u g
/-- `Adv_K1(D) = |Pr[K1_real(D)] - Pr[K1_ideal(D)]|`. -/
noncomputable def advK1 (D : AdvK1 P) : ℝ := |pr (K1_real P D) - pr (K1_ideal P D)|
/-- `Adv_C1(D) = |Pr[C1_real(D)] - Pr[C1_ideal(D)]|`. -/
noncomputable def advC1 (D : AdvC1 P) : ℝ := |pr (C1_real P D) - pr (C1_ideal P D)|
variable {P}
/-- The (K1) distinguisher built from `D` at index `i`: puts its single challenge `s` in row `i`,
draws the rows before `i` uniform and the rows after `i` real, and runs `D`. -/
noncomputable def BKH (D : AdvK P) (i : ℕ) : AdvK1 P :=
  fun M s => (unif (Fin P.a → Vec P.n)).bind fun u => (unif (KeyRows P)).bind fun X =>
    (unif (KeyRows P)).bind fun Y =>
      D M (fun j => if j.val < i then u j else if j.val = i then s
        else Gamgee.S M (rowsV X) (rowsV Y) j)
/-- The (C1) distinguisher built from `D` at index `i`: puts its challenge `(u, g)` as row `i` of
`U` and column `i` of `G`, the vectors before `i` uniform, after `i` real. -/
noncomputable def BCH (D : AdvC P) (i : ℕ) : AdvC1 P :=
  fun M S u g => (unif (Fin P.b → Vec P.n)).bind fun UU =>
    (unif (Fin P.b → Fin P.a → ZMod 2)).bind fun GG =>
      (unif (EncRows P)).bind fun R1 => (unif (EncRows P)).bind fun R2 =>
        D M S (fun j => if j.val < i then UU j else if j.val = i then u
            else Gamgee.U M (rowsV R1) (rowsV R2) j)
          (fun i' j => if j.val < i then GG j i' else if j.val = i then g i'
            else mask S (rowsV R2) i' j)
end Single
section DSD
variable {P : Params}
end DSD
end Gamgee.CPA
end
section
open Gamgee.HQCRelation (WVec)
namespace Gamgee.CPA
/-- The parameter set `gamgee128`. -/
def P128 : Params where
  n := 24704
  w := 66
  wr := 66
  a := 86
  b := 90
  hw := by norm_num
  hwr := by norm_num
/-- Codeword positions: (block, bit of the block). -/
abbrev Pos128 := Fin DFR.gamgee128.n1 × ReedMuller.Pos 7 DFR.gamgee128.mult
/-- Messages: 16 symbols of GF(2^8) (128 bits). -/
abbrev Msg128 := Fin 16 → Concrete.GF256
/-- The layout of `gamgee128`. -/
def layout128 (q : Pos128) : Fin P128.a × Fin P128.b :=
  (DFR.gamgee128.row q.2, finProdFinEquiv (q.1, DFR.gamgee128.col q.2))
/-- The concatenated code of `gamgee128` with Reed-Solomon generator `α` and symbol bijection `e`,
as used by
`Gamgee.DFR.FAIL`. -/
noncomputable def code128 (α : Concrete.GF256) (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult) :
    Code Pos128 Msg128 P128.a P128.b where
  encode m q :=
    (Concrete.concatEnc e α ((DFR.gamgee128.n1 - 16) / 2) 16 DFR.gamgee128.n1 m q.1 :
      ReedMuller.Pos 7 DFR.gamgee128.mult → ZMod 2) q.2
  decode y :=
    Decoding.decode ReedMuller.hadamardDecode
      (Concrete.concatOuterDec e α ((DFR.gamgee128.n1 - 16) / 2) 16 DFR.gamgee128.n1)
      (fun k t => y (k, t))
  layout := layout128
end Gamgee.CPA
end
section
open Finset Matrix
namespace Gamgee.DFR
open Gamgee.Decoding Gamgee.ReedMuller
variable {P : Params}
open Gamgee.Concrete in
/-- **The failure event** of Gamgee with the HQC concatenated code (systematic Reed-Solomon over
GF(2^8) of dimension 16, `delta = (n1 - 16)/2`, symbols to inner codewords by `e`, Hadamard inner
decoder, the Reed-Solomon decoder model `RSDecode.rsDecode` as outer decoder) with generator `α` (the theorems ask
`orderOf α = 255`), public matrix `M`, message `msg`, no extra noise `E`:
the decryption of the encryption of `msg` does not return `msg`. -/
def FAIL (α : GF256) (e : GF256 ≃ code 7 P.mult) (M : Matrix (Fin P.n) (Fin P.n) (ZMod 2))
    (msg : Fin 16 → GF256) (ω : Ω P) : Prop :=
  decode hadamardDecode (concatOuterDec e α ((P.n1 - 16) / 2) 16 P.n1)
      (fun b t => decInputAt M (Xv ω) (Yv ω) (R1v ω) (R2v ω) (layout P)
        (fun q => (concatEnc e α ((P.n1 - 16) / 2) 16 P.n1 msg q.1 : Pos 7 P.mult → ZMod 2) q.2)
        (b, t)) ≠ msg
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
section General
variable {P : Params}
/-- What a chooser picks: a symbol bijection, a public matrix and a message. -/
abbrev Choice (P : Params) :=
  (Concrete.GF256 ≃ code 7 P.mult) × Matrix (Fin P.n) (Fin P.n) (ZMod 2) × (Fin 16 → Concrete.GF256)
end General
end Gamgee.DFR
end
section
open Finset
open Gamgee.HQCRelation (WVec wt wt_indicator unif)
open Gamgee.DFR (avg prob FAIL BAD)
namespace Gamgee.CPA
/-- A weight-`w` vector is the indicator of its support. -/
def suppEquiv (n w : ℕ) : WVec (Fin n) w ≃ DFR.Supp n w where
  toFun v := ⟨univ.filter fun k => v.1 k ≠ 0, v.2⟩
  invFun s := ⟨DFR.ind s.1, (wt_indicator s.1).trans s.2⟩
  left_inv v := by
    apply Subtype.ext
    funext k
    simp only [DFR.ind, mem_filter, mem_univ, true_and]
    generalize v.1 k = x
    revert x; decide
  right_inv s := by
    apply Subtype.ext
    ext k
    simp only [DFR.ind, mem_filter, mem_univ, true_and]
    by_cases hk : k ∈ s.1 <;> simp [hk]
/-- The scheme's randomness (key rows and encryption rows) and the DFR sample space. -/
abbrev Sample128 := (KeyRows P128 × KeyRows P128) × (EncRows P128 × EncRows P128)
/-- Block and column of encryption row `j`: `j = 3 k + c`. -/
abbrev blkCol : Fin DFR.gamgee128.n1 × Fin DFR.gamgee128.c ≃ Fin P128.b :=
  finProdFinEquiv (m := DFR.gamgee128.n1) (n := DFR.gamgee128.c)
/-- From the scheme's `(X, Y, R1, R2)` to the DFR model's `ω`. -/
def toΩ : Sample128 ≃ DFR.Ω DFR.gamgee128 where
  toFun t :=
    (fun i => (suppEquiv P128.n P128.w (t.1.1 i), suppEquiv P128.n P128.w (t.1.2 i)),
     fun k c => (suppEquiv P128.n P128.wr (t.2.2 (blkCol (k, c))),
                 suppEquiv P128.n P128.wr (t.2.1 (blkCol (k, c)))))
  invFun ω :=
    ((fun i => (suppEquiv P128.n P128.w).symm (ω.1 i).1,
      fun i => (suppEquiv P128.n P128.w).symm (ω.1 i).2),
     (fun j => (suppEquiv P128.n P128.wr).symm (ω.2 (blkCol.symm j).1 (blkCol.symm j).2).2,
      fun j => (suppEquiv P128.n P128.wr).symm (ω.2 (blkCol.symm j).1 (blkCol.symm j).2).1))
  left_inv t := by
    simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv ω := by
    simp only [Equiv.symm_apply_apply]
    refine Prod.ext (funext fun i => Prod.ext ?_ ?_) (funext fun k => funext fun c => Prod.ext ?_ ?_)
    · exact (suppEquiv P128.n P128.w).apply_symm_apply (ω.1 i).1
    · exact (suppEquiv P128.n P128.w).apply_symm_apply (ω.1 i).2
    · exact (suppEquiv P128.n P128.wr).apply_symm_apply (ω.2 k c).1
    · exact (suppEquiv P128.n P128.wr).apply_symm_apply (ω.2 k c).2
end Gamgee.CPA
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
/-- The bit index `t` of a block position with three copies: `128 r + Σ_i x_i 2^i`. -/
def bitIdx3 (t : Pos 7 3) : ℕ := t.1.val * 128 + index t.2
theorem bitIdx3_lt (t : Pos 7 3) : bitIdx3 t < 384 := by
  have := index_lt t.2
  have := t.1.isLt
  unfold bitIdx3; omega
/-- The key row of a block position: `t mod 128`. -/
def row3 (t : Pos 7 3) : Fin 128 := ⟨bitIdx3 t % 128, Nat.mod_lt _ (by norm_num)⟩
/-- The block column of a block position: `t div 128`. -/
def col3 (t : Pos 7 3) : Fin 3 := ⟨bitIdx3 t / 128, by have := bitIdx3_lt t; omega⟩
end Gamgee.DFR
end
section
open scoped ENNReal
namespace Gamgee.FO
open Gamgee.CPA
open Gamgee.HQCRelation (unif)
/-- `k`-bit words. -/
abbrev Word (k : ℕ) := Fin k → Bool
section PKE
variable (P : Params) (Sd : Type)
/-- Public key of the published-matrix PKE: `(seed_ek, M, S)`. -/
abbrev PKms := Sd × Mat P.n × (Fin P.a → Vec P.n)
variable {P Sd}
/-- Key pair from the drawn values: `((seed_ek, (X, Y)), M) ↦ ((seed_ek, M, X + Y M), Y)`. -/
def kgsMS (t : (Sd × (KeyRows P × KeyRows P)) × Mat P.n) : PKms P Sd × SK P :=
  ((t.1.1, t.2, Gamgee.S t.2 (rowsV t.1.2.1) (rowsV t.1.2.2)), rowsV t.1.2.2)
variable (P Sd) [Fintype Sd] [Nonempty Sd]
/-- Key generation of the published-matrix PKE: `seed_ek`, `X`, `Y`, `M` independent uniform,
then `kgsMS`.
-/
noncomputable def kgMS : PMF (PKms P Sd × SK P) :=
  (unif Sd).bind fun sd => (unif (KeyRows P)).bind fun X => (unif (KeyRows P)).bind fun Y =>
    (unif (Mat P.n)).bind fun M => PMF.pure (kgsMS ((sd, (X, Y)), M))
variable {P Sd} {Pos Msg Θ : Type} [Fintype Θ] [Nonempty Θ]
/-- Encryption with a given seed `th`: the CPA encryption of `m` under `(M, S)` with randomness
`prg th`.
-/
def encMS (C : Code Pos Msg P.a P.b) (prg : Θ → Rand P) (th : Θ) (pk : PKms P Sd) (m : Msg) :
    CT P Pos :=
  enc C (prg th) (pk.2.1, pk.2.2) m
end PKE
section Games
variable {P : Params} {Pos Msg Sd Θ : Type} [Fintype Sd] [Nonempty Sd] [Fintype Θ] [Nonempty Θ]
variable (P Pos Msg Sd) in
/-- An IND-CPA attacker on the published-matrix PKE, with explicit state `σ`:
`choose` sees `(seed_ek, M, S)`, `guess` the state and the challenge. A `PMF` always has mass one,
so such an attacker always finishes. -/
structure CpaAttacker (σ : Type) where
  choose : PKms P Sd → PMF (Msg × Msg × σ)
  guess : σ → CT P Pos → PMF Bool
end Games
section PRG
variable {P : Params} {Pos Msg Sd Θ : Type} [Fintype Sd] [Nonempty Sd] [Fintype Θ] [Nonempty Θ]
variable (P) in
/-- A distinguisher for the encryption PRG. -/
abbrev PrgDist := Rand P → PMF Bool
variable (Sd) in
/-- The PRG distinguisher `DE(B)`: runs the IND-CPA game of the published-matrix PKE with the
given encryption randomness `r`. -/
noncomputable def DE (C : Code Pos Msg P.a P.b) {σ : Type} (B : CpaAttacker P Pos Msg Sd σ) :
    PrgDist P :=
  fun r => (kgMS P Sd).bind fun ks => (B.choose ks.1).bind fun t => coin.bind fun bit =>
    (B.guess t.2.2 (enc C r (ks.1.2.1, ks.1.2.2) (if bit then t.2.1 else t.1))).bind fun b' =>
      PMF.pure (decide (b' = bit))
/-- The key-padding attacker `SP(B)`: an IND-CPA attacker on the CPA scheme (public key `(M, S)`)
that draws `seed_ek` itself and runs `B` on `(seed_ek, M, S)`. -/
noncomputable def SP {σ : Type} (B : CpaAttacker P Pos Msg Sd σ) : Adversary P Pos Msg σ where
  choose pk := (unif Sd).bind fun sd => B.choose (sd, pk.1, pk.2)
  guess := B.guess
end PRG
end Gamgee.FO
end
section
open Finset
set_option linter.unusedSectionVars false
namespace Gamgee.S2D.GL
/-- Real indicator of a proposition. -/
noncomputable def ind (p : Prop) [Decidable p] : ℝ := if p then 1 else 0
/-- Strict majority of `ZMod 2` votes over the finite index set `s`: `1` iff more than half of
the votes are `1`. -/
def majority {κ : Type*} (s : Finset κ) (v : κ → ZMod 2) : ZMod 2 :=
  if s.card < 2 * (s.filter fun J => v J = 1).card then 1 else 0
/-- The nonempty subsets of the `l` masks. -/
def nonemptySubsets (l : ℕ) : Finset (Finset (Fin l)) := Finset.univ.erase ∅
variable {Q : Type*} [AddCommGroup Q]
variable {I : Type*}
/-- The vote for coordinate `i` from subset `J` under the guess `g`. -/
def vote {l : ℕ} (P : Q → ZMod 2) (probe : I → Q) (s : Fin l → Q) (g : Fin l → ZMod 2)
    (i : I) (J : Finset (Fin l)) : ZMod 2 :=
  P (probe i + ∑ j ∈ J, s j) + ∑ j ∈ J, g j
/-- The candidate for the guess `g`: coordinatewise strict majority of the votes. -/
def candidate {l : ℕ} (P : Q → ZMod 2) (probe : I → Q) (s : Fin l → Q)
    (g : Fin l → ZMod 2) : I → ZMod 2 :=
  fun i => majority (nonemptySubsets l) (vote P probe s g i)
section Fibres
variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [DecidableEq H]
end Fibres
section Moments
variable [Fintype Q] [DecidableEq Q]
end Moments
section Decoding
variable [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
end Decoding
section Vec
variable {n : ℕ}
end Vec
end Gamgee.S2D.GL
end
section
open Matrix Finset
open Gamgee.HQCRelation (wt WVec Secret)
open Gamgee.S2D.GL (ind)
set_option linter.unusedSectionVars false
namespace Gamgee.S2D
/-- Rows of length `n` over bits. -/
abbrev Vec (n : ℕ) := Fin n → ZMod 2
/-- `n x n` bit matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)
variable {n : ℕ}
/-- The public row of the secret `z = (x, y)` under `M`: `x + y M` (as `Gamgee.S`). -/
def pubRow {w : ℕ} (z : Secret (Fin n) w) (M : Mat n) : Vec n := z.1.1 + z.2.1 ᵥ* M
/-- The rank-one-shifted matrix `M + (σᵀ + M ρᵀ) u` (row form of `K (R + u σ)` with `R = Mᵀ`,
`K = I + u ρ`). -/
def tM (ρ σ u : Vec n) (M : Mat n) : Mat n := M + vecMulVec (σ + M *ᵥ ρ) u
/-- The transformed syndrome `s + (s ⬝ ρ) u` (row form of `K s`). -/
def ts (ρ u s : Vec n) : Vec n := s + (s ⬝ᵥ ρ) • u
/-- The support of `ρ`, as a finset. -/
def supp (ρ : Vec n) : Finset (Fin n) := univ.filter fun j => ρ j ≠ 0
/-- From a uniform coin `t` to a row orthogonal to `ρ`: if `ρ ≠ 0`, let `j` be the first index
with `ρ j = 1` and put `u = t + (t ⬝ ρ) e_j`; if `ρ = 0`, `u = t`. -/
def perpU (ρ t : Vec n) : Vec n :=
  if h : (supp ρ).Nonempty then t + (t ⬝ᵥ ρ) • Pi.single ((supp ρ).min' h) 1 else t
/-- The predictor's answer: `0` when `D` says "real" on the transformed
instance, `1` otherwise. -/
def predBit (D : Mat n → Vec n → Bool) (M : Mat n) (S ρ σ t : Vec n) : ZMod 2 :=
  if D (tM ρ σ (perpU ρ t) M) (ts ρ (perpU ρ t) S) then 0 else 1
/-- `2^-n`, the probability of one given row. -/
noncomputable def p0 (n : ℕ) : ℝ := 1 / 2 ^ n
section Game
variable {w : ℕ} (D : Mat n → Vec n → Bool)
end Game
end Gamgee.S2D
end
section
open Matrix Finset
open Gamgee.HQCRelation (wt WVec Secret Cand IsSolution)
open Gamgee.S2D.GL (ind)
set_option linter.unusedSectionVars false
namespace Gamgee.S2D
instance instDecidableIsSolution {n : ℕ} (w : ℕ) (M : Mat n) (t : Vec n) (x : Cand (Fin n)) :
    Decidable (IsSolution w M t x) := by
  unfold IsSolution; infer_instance
/-- The distinguisher's coins: `c` bits. -/
abbrev Coin (c : ℕ) := Fin c → ZMod 2
/-- A distinguisher with `c` coin bits. -/
abbrev Dist (n c : ℕ) := Coin c → Mat n → Vec n → Bool
/-- A query to the predictor: `(ρ, σ, t, ω)` = mask on `x`, mask on `y`, predictor coin,
distinguisher coins. -/
abbrev Query (n c : ℕ) := Vec n × Vec n × Vec n × Coin c
variable {n c : ℕ}
/-- The predictor on an extended query. -/
def predQ (D : Dist n c) (M : Mat n) (S : Vec n) (q : Query n c) : ZMod 2 :=
  predBit (D q.2.2.2) M S q.1 q.2.1 q.2.2.1
/-- The probes: unit vectors in the `ρ` block (bits of `x`) and in the `σ` block (bits of `y`). -/
def probeK : Fin n ⊕ Fin n → Query n c
  | Sum.inl i => (Pi.single i 1, 0, 0, 0)
  | Sum.inr i => (0, Pi.single i 1, 0, 0)
/-- Read a candidate pair `(x', y')` off a function on `Fin n ⊕ Fin n`. -/
def toCand (f : Fin n ⊕ Fin n → ZMod 2) : Cand (Fin n) :=
  (fun i => f (Sum.inl i), fun i => f (Sum.inr i))
/-- Filtering step: output a candidate that is a valid solution, if there is one. -/
noncomputable def pickSolution {l : ℕ} (w : ℕ) (M : Mat n) (S : Vec n)
    (cand : (Fin l → ZMod 2) → Cand (Fin n)) : Cand (Fin n) := by
  classical
  exact if h : ∃ g, IsSolution w M S (cand g) then cand h.choose else (0, 0)
/-- **The decoder.** Masks `s`; Goldreich-Levin candidates for the predictor `predQ D M S` at the
probes `probeK`; output a valid solution among them. -/
noncomputable def Dec (D : Dist n c) (w l : ℕ) (M : Mat n) (S : Vec n)
    (s : Fin l → Query n c) : Cand (Fin n) :=
  pickSolution w M S fun g => toCand (GL.candidate (predQ D M S) probeK s g)
/-- Success probability of the decoder: `M` uniform, `(x, y)` uniform weight-`w` pair, masks
uniform; it wins when its output is a valid solution for `S = x + y M`. -/
noncomputable def decWin (w : ℕ) (D : Dist n c) (l : ℕ) : ℝ :=
  (∑ M : Mat n, ∑ z : Secret (Fin n) w, ∑ s : Fin l → Query n c,
      ind (IsSolution w M (pubRow z M) (Dec D w l M (pubRow z M) s))) /
    (Fintype.card (Mat n) * Fintype.card (Secret (Fin n) w) *
      Fintype.card (Fin l → Query n c))
/-- The index set of the decoder's calls: a coordinate of `(x, y)` and a nonempty subset of the
masks. -/
abbrev CallIdx (n l : ℕ) := (Fin n ⊕ Fin n) × {J : Finset (Fin l) // J ∈ GL.nonemptySubsets l}
/-- The input handed to `D` for call `k = (i, J)`: the coins, matrix and row of the transformed
instance for the query `probeK i + ∑_{j ∈ J} s j`. It does not depend on `D`. -/
def callInput {l : ℕ} (M : Mat n) (S : Vec n) (s : Fin l → Query n c) (k : CallIdx n l) :
    Coin c × Mat n × Vec n :=
  let q : Query n c := probeK k.1 + ∑ j ∈ k.2.1, s j
  (q.2.2.2, tM q.1 q.2.1 (perpU q.1 q.2.2.1) M, ts q.1 (perpU q.1 q.2.2.1) S)
/-- The number of masks for advantage `eps`: the least `l` with
`2^l ≥ ⌈16 n / ((1 - 2^-n)² eps²)⌉ + 1`. -/
noncomputable def lChoice (n : ℕ) (eps : ℝ) : ℕ :=
  Nat.clog 2 (⌈16 * n / ((1 - p0 n) ^ 2 * eps ^ 2)⌉₊ + 1)
end Gamgee.S2D
end
section
open Matrix Finset
open Gamgee.HQCRelation (wt WVec Secret)
open Gamgee.S2D.GL (ind)
set_option linter.unusedSectionVars false
namespace Gamgee.S2D
/-- The `a x n` matrix `S` of the mask rows. -/
abbrev MatS (n a : ℕ) := Matrix (Fin a) (Fin n) (ZMod 2)
/-- Columns of `a` bits. -/
abbrev Col (a : ℕ) := Fin a → ZMod 2
variable {n a : ℕ}
/-- `U = r1 + r2 Mᵀ` for the secret `z = (r1, r2)`. -/
def pubU {w : ℕ} (z : Secret (Fin n) w) (M : Mat n) : Vec n := z.1.1 + z.2.1 ᵥ* Mᵀ
/-- `G = S r2ᵀ`: the `a` mask bits `S_i ⬝ r2`. -/
def pubG {w : ℕ} (z : Secret (Fin n) w) (S : MatS n a) : Col a := S *ᵥ z.2.1
/-- The transformed matrix `(tM ρ σ u Mᵀ)ᵀ`. -/
def tMC (ρ σ u : Vec n) (M : Mat n) : Mat n := (tM ρ σ u Mᵀ)ᵀ
/-- The transformed rows `S + u2 (σ + ρ M)`. -/
def tS (ρ σ : Vec n) (u2 : Col a) (M : Mat n) (S : MatS n a) : MatS n a :=
  S + vecMulVec u2 (σ + ρ ᵥ* M)
/-- The transformed column `G + u2 (U ⬝ ρ)`. -/
def tG (ρ : Vec n) (u2 : Col a) (U : Vec n) (G : Col a) : Col a := G + (U ⬝ᵥ ρ) • u2
/-- The predictor's answer. -/
def predC (D : Mat n → MatS n a → Vec n → Col a → Bool) (M : Mat n) (S : MatS n a) (U : Vec n)
    (G : Col a) (ρ σ t : Vec n) (u2 : Col a) : ZMod 2 :=
  if D (tMC ρ σ (perpU ρ t) M) (tS ρ σ u2 M S) (ts ρ (perpU ρ t) U) (tG ρ u2 U G) then 0 else 1
section Game
variable {w : ℕ} (D : Mat n → MatS n a → Vec n → Col a → Bool)
end Game
end Gamgee.S2D
end
section
open Matrix Finset
open Gamgee.HQCRelation (wt WVec Secret Cand)
open Gamgee.S2D.GL (ind)
set_option linter.unusedSectionVars false
namespace Gamgee.S2D
/-- A (C1) distinguisher with `c` coin bits: sees `(M, S, U, G)`, outputs `true` for "real". -/
abbrev DistC (n a c : ℕ) := Coin c → Mat n → MatS n a → Vec n → Col a → Bool
/-- A query: `(ρ, σ, t, u2, ω)` = masks, the two predictor coins, the distinguisher's coins. -/
abbrev QueryC (n a c : ℕ) := Vec n × Vec n × Vec n × Col a × Coin c
variable {n a c : ℕ}
/-- A valid solution of the (C1) search problem for `(M, S, U, G)`. -/
def IsSolutionC (w : ℕ) (M : Mat n) (S : MatS n a) (U : Vec n) (G : Col a)
    (x : Cand (Fin n)) : Prop :=
  wt x.1 = w ∧ wt x.2 = w ∧ x.1 + x.2 ᵥ* Mᵀ = U ∧ S *ᵥ x.2 = G
instance instDecidableIsSolutionC (w : ℕ) (M : Mat n) (S : MatS n a) (U : Vec n) (G : Col a)
    (x : Cand (Fin n)) : Decidable (IsSolutionC w M S U G x) := by
  unfold IsSolutionC; infer_instance
/-- The predictor on an extended query. -/
def predQC (D : DistC n a c) (M : Mat n) (S : MatS n a) (U : Vec n) (G : Col a)
    (q : QueryC n a c) : ZMod 2 :=
  predC (D q.2.2.2.2) M S U G q.1 q.2.1 q.2.2.1 q.2.2.2.1
/-- Probes: unit vectors in the `ρ` block (bits of `r1`) and the `σ` block (bits of `r2`). -/
def probeC : Fin n ⊕ Fin n → QueryC n a c
  | Sum.inl i => (Pi.single i 1, 0, 0, 0, 0)
  | Sum.inr i => (0, Pi.single i 1, 0, 0, 0)
/-- Filtering step: output a candidate that is a valid solution, if there is one. -/
noncomputable def pickSolutionC {l : ℕ} (w : ℕ) (M : Mat n) (S : MatS n a) (U : Vec n)
    (G : Col a) (cand : (Fin l → ZMod 2) → Cand (Fin n)) : Cand (Fin n) := by
  classical
  exact if h : ∃ g, IsSolutionC w M S U G (cand g) then cand h.choose else (0, 0)
/-- **The (C1) decoder.** -/
noncomputable def DecC (D : DistC n a c) (w l : ℕ) (M : Mat n) (S : MatS n a) (U : Vec n)
    (G : Col a) (s : Fin l → QueryC n a c) : Cand (Fin n) :=
  pickSolutionC w M S U G fun g => toCand (GL.candidate (predQC D M S U G) probeC s g)
/-- Success probability of the (C1) decoder: `M`, `S`, `(r1, r2)` and the masks uniform. -/
noncomputable def decWinC (w : ℕ) (D : DistC n a c) (l : ℕ) : ℝ :=
  (∑ M : Mat n, ∑ S : MatS n a, ∑ z : Secret (Fin n) w, ∑ s : Fin l → QueryC n a c,
      ind (IsSolutionC w M S (pubU z M) (pubG z S) (DecC D w l M S (pubU z M) (pubG z S) s))) /
    (Fintype.card (Mat n) * Fintype.card (MatS n a) * Fintype.card (Secret (Fin n) w) *
      Fintype.card (Fin l → QueryC n a c))
/-- The input handed to `D` for call `k = (i, J)`. It does not depend on `D`. -/
def callInputC {l : ℕ} (M : Mat n) (S : MatS n a) (U : Vec n) (G : Col a)
    (s : Fin l → QueryC n a c) (k : CallIdx n l) :
    Coin c × Mat n × MatS n a × Vec n × Col a :=
  let q : QueryC n a c := probeC k.1 + ∑ j ∈ k.2.1, s j
  (q.2.2.2.2, tMC q.1 q.2.1 (perpU q.1 q.2.2.1) M, tS q.1 q.2.1 q.2.2.2.1 M S,
    ts q.1 (perpU q.1 q.2.2.1) U, tG q.1 q.2.2.2.1 U G)
/-- The number of masks for the (C1) decoder, from `e = eps - delta`: the least `l` with
`2^l ≥ ⌈16 n / e²⌉ + 1`. -/
noncomputable def lChoiceC (n : ℕ) (e : ℝ) : ℕ := Nat.clog 2 (⌈16 * n / e ^ 2⌉₊ + 1)
end Gamgee.S2D
end
section
open Gamgee.DFR (avg)
open Gamgee.HQCRelation (unif)
open Gamgee.CPA (pr)
namespace Gamgee.Join
/-- The `c` coin bits (`Gamgee.S2D.Coin`). -/
abbrev Coin (c : ℕ) := Gamgee.S2D.Coin c
end Gamgee.Join
end
section
open Finset
namespace Gamgee.Sampler
/-- One fix-up step at position `b`: the raw draw `x` is kept unless it is already in the
corrected suffix `T`, in which case position `b` itself is added. -/
def step (b x : ℕ) (T : Finset ℕ) : Finset ℕ := if x ∈ T then insert b T else insert x T
/-- The corrected support of the raw draws `s 0, ..., s (r - 1)` at positions
`b, ..., b + r - 1`. -/
def fix (b : ℕ) : (r : ℕ) → (Fin r → ℕ) → Finset ℕ
  | 0, _ => ∅
  | r + 1, s => step b (s 0) (fix (b + 1) r (Fin.tail s))
theorem fix_succ (b r : ℕ) (s : Fin (r + 1) → ℕ) :
    fix b (r + 1) s = step b (s 0) (fix (b + 1) r (Fin.tail s)) := rfl
/-- Every corrected value is at least the first position, when every raw value is at least its
own position. -/
theorem fix_ge : ∀ (r b : ℕ) (s : Fin r → ℕ), (∀ j : Fin r, b + j ≤ s j) →
    ∀ t ∈ fix b r s, b ≤ t
  | 0, _, _, _, t, ht => by simp [fix] at ht
  | r + 1, b, s, hs, t, ht => by
      rw [fix_succ] at ht
      have ih := fix_ge r (b + 1) (Fin.tail s) (fun j => by
        have := hs j.succ; simp only [Fin.val_succ] at this; simp only [Fin.tail]; omega)
      have h0 := hs 0
      simp only [Fin.val_zero, add_zero] at h0
      unfold step at ht
      split_ifs at ht <;> simp only [mem_insert] at ht <;> rcases ht with rfl | ht
      · exact le_rfl
      · exact (Nat.le_succ b).trans (ih t ht)
      · exact h0
      · exact (Nat.le_succ b).trans (ih t ht)
/-- Every corrected value is below `n` when every raw value is. -/
theorem fix_lt (n : ℕ) : ∀ (r b : ℕ) (s : Fin r → ℕ), (∀ j : Fin r, b + j ≤ s j) →
    (∀ j, s j < n) → ∀ t ∈ fix b r s, t < n
  | 0, _, _, _, _, t, ht => by simp [fix] at ht
  | r + 1, b, s, hs, hn, t, ht => by
      rw [fix_succ] at ht
      have ih := fix_lt n r (b + 1) (Fin.tail s)
        (fun j => by have := hs j.succ; simp only [Fin.val_succ] at this; simp only [Fin.tail]; omega)
        (fun j => hn j.succ)
      have h0 := hs 0
      have h1 := hn 0
      simp only [Fin.val_zero, add_zero] at h0
      unfold step at ht
      split_ifs at ht <;> simp only [mem_insert] at ht <;> rcases ht with rfl | ht
      · omega
      · exact ih t ht
      · exact h1
      · exact ih t ht
/-- The fix-up always outputs exactly `r` distinct values. -/
theorem fix_card : ∀ (r b : ℕ) (s : Fin r → ℕ), (∀ j : Fin r, b + j ≤ s j) →
    (fix b r s).card = r
  | 0, _, _, _ => rfl
  | r + 1, b, s, hs => by
      rw [fix_succ]
      have hge := fix_ge r (b + 1) (Fin.tail s) (fun j => by
        have := hs j.succ; simp only [Fin.val_succ] at this; simp only [Fin.tail]; omega)
      have ih := fix_card r (b + 1) (Fin.tail s) (fun j => by
        have := hs j.succ; simp only [Fin.val_succ] at this; simp only [Fin.tail]; omega)
      have hb : b ∉ fix (b + 1) r (Fin.tail s) := fun h => by have := hge b h; omega
      unfold step
      split_ifs with hx
      · rw [card_insert_of_notMem hb, ih]
      · rw [card_insert_of_notMem hx, ih]
end Gamgee.Sampler
end
section
open Finset
namespace Gamgee.Sampler
open Gamgee.DFR (Supp prob)
/-- The raw draw at position `j` from the `k`-bit word `u`: `j + ((u * (n - j)) >> k)`. -/
def draw (n k j u : ℕ) : ℕ := j + u * (n - j) / 2 ^ k
theorem draw_lt {n k j u : ℕ} (hj : j < n) (hu : u < 2 ^ k) : draw n k j u < n := by
  unfold draw
  have : u * (n - j) / 2 ^ k < n - j :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).2 (by
      rw [mul_comm (n - j)]; exact Nat.mul_lt_mul_of_pos_right hu (by omega))
  omega
/-- The subset of `Fin n` with the same elements as a set of naturals. -/
def toFin (n : ℕ) (S : Finset ℕ) : Finset (Fin n) := univ.filter fun i => (i : ℕ) ∈ S
theorem toFin_map {n : ℕ} {S : Finset ℕ} (h : ∀ t ∈ S, t < n) :
    (toFin n S).map Fin.valEmbedding = S := by
  ext x
  simp only [toFin, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hx; exact ⟨⟨x, h x hx⟩, hx, rfl⟩
theorem toFin_card {n : ℕ} {S : Finset ℕ} (h : ∀ t ∈ S, t < n) : (toFin n S).card = S.card := by
  rw [← card_map Fin.valEmbedding, toFin_map h]
/-- The raw draws of the word vector `u`. -/
def rawW (n k : ℕ) {w : ℕ} (u : Fin w → Fin (2 ^ k)) : Fin w → ℕ := fun j => draw n k j (u j)
theorem rawW_lt {n k w : ℕ} (hw : w ≤ n) (u : Fin w → Fin (2 ^ k)) (j : Fin w) :
    rawW n k u j < n := draw_lt (by omega) (u j).2
/-- **`SampleEncrypt_k`**: the support sampled from `w` words of `k` bits. -/
def sample {n w : ℕ} (k : ℕ) (hw : w ≤ n) (u : Fin w → Fin (2 ^ k)) : Supp n w :=
  ⟨toFin n (fix 0 w (rawW n k u)), by
    rw [toFin_card (fix_lt n w 0 _ (fun j => by simp [rawW, draw]) (rawW_lt hw u))]
    exact fix_card w 0 _ (fun j => by simp [rawW, draw])⟩
/-- The raw draws of ideal range draws `d j ∈ [0, n - j)`: `j + d j`. -/
def rawI {n w : ℕ} (d : (j : Fin w) → Fin (n - j)) : Fin w → ℕ := fun j => j + d j
theorem rawI_lt {n w : ℕ} (d : (j : Fin w) → Fin (n - j)) (j : Fin w) : rawI d j < n := by
  have := (d j).2; simp only [rawI]; omega
/-- The sampler's fix-up fed ideal range draws. -/
def idealSample {n w : ℕ} (d : (j : Fin w) → Fin (n - j)) : Supp n w :=
  ⟨toFin n (fix 0 w (rawI d)), by
    rw [toFin_card (fix_lt n w 0 _ (fun j => by simp [rawI]) (rawI_lt d))]
    exact fix_card w 0 _ (fun j => by simp [rawI])⟩
/-- `r` independent supports from `r` independent word vectors. -/
def samples {n w : ℕ} (k : ℕ) (hw : w ≤ n) {r : ℕ} (u : Fin r → Fin w → Fin (2 ^ k)) :
    Fin r → Supp n w := fun i => sample k hw (u i)
/-- `ceil(2^k / (n - j))`, the most words a value of the draw at position `j` can come from. -/
def cmax (n k j : ℕ) : ℕ := (2 ^ k + (n - j) - 1) / (n - j)
/-- **The bias constant** `U = ∏ over j < w of (n - j) * ceil(2^k / (n - j)) / 2^k`. -/
noncomputable def U (n w k : ℕ) : ℝ := ∏ j : Fin w, ((n - j : ℕ) : ℝ) * (cmax n k j : ℝ) / 2 ^ k
/-- **Uniform on ideal draws.** Every weight-`w` support is the output for exactly `w!` ideal
draw sequences, so every event has the same probability under `idealSample` as under a uniform
support. -/
def UniformOfIdeal (n w : ℕ) : Prop :=
  (∀ A : Supp n w,
      (univ.filter fun d : ((j : Fin w) → Fin (n - j)) => idealSample d = A).card = w.factorial) ∧
    ∀ E : Supp n w → Prop, prob (fun d : ((j : Fin w) → Fin (n - j)) => E (idealSample d)) = prob E
/-- **Distinguishing bound for `r` independent supports.** For every event `E` (equivalently,
every test into `Bool`), the sampler's and the uniform probability differ by at most `U^r - 1`.
This is a bound on the total variation distance (the largest such difference over all events). -/
def TvLe (n w k : ℕ) (hw : w ≤ n) : Prop :=
  ∀ (r : ℕ) (E : (Fin r → Supp n w) → Prop),
    |prob (fun u : Fin r → Fin w → Fin (2 ^ k) => E (samples k hw u)) - prob E| ≤ U n w k ^ r - 1
end Gamgee.Sampler
end
section
open Finset
namespace Gamgee.Sampler
open Gamgee.DFR (Supp prob)
instance words_nonempty (k w : ℕ) : Nonempty (Fin w → Fin (2 ^ k)) :=
  ⟨fun _ => ⟨0, Nat.two_pow_pos k⟩⟩
end Gamgee.Sampler
end
section
open Finset
namespace Gamgee.Sampler
open Gamgee.DFR (Supp prob avg Key Ω BAD gamgee128)
open Gamgee.HQCRelation (WVec unif)
open Gamgee.CPA (pr randd Rand suppEquiv P128)
/-- One word vector (the input of one support). -/
abbrev Words (k w : ℕ) := Fin w → Fin (2 ^ k)
/-- `SampleEncrypt_k` as a weight-`wr` vector (`WVec`, the games' type). -/
def sampleW {n w : ℕ} (k : ℕ) (hw : w ≤ n) (u : Words k w) : WVec (Fin n) w :=
  (suppEquiv n w).symm (sample k hw u)
/-- The scheme's encryption randomness drawn by `SampleEncrypt_k` from `2 b` word vectors. -/
def randW (P : CPA.Params) (k : ℕ) :
    (Fin P.b → Words k P.wr) × (Fin P.b → Words k P.wr) → Rand P :=
  Prod.map (fun u j => sampleW k P.hwr (u j)) (fun u j => sampleW k P.hwr (u j))
end Gamgee.Sampler
end
section
open Gamgee.DFR (avg)
open Gamgee.CPA
open Gamgee.S2D (Dist DistC decWin decWinC lChoice lChoiceC p0)
namespace Gamgee.Join
/-- The key-side coin program with its output bit negated. -/
def flipK {n c : ℕ} (Dc : Dist n c) : Dist n c := fun ω M s => !Dc ω M s
/-- The ciphertext-side coin program with its output bit negated. -/
def flipC {n a c : ℕ} (Dc : DistC n a c) : DistC n a c := fun ω M S u g => !Dc ω M S u g
section Params
variable {P : Params} {c : ℕ}
end Params
/-- Success probability of the randomized key-side decoder that picks an index `i < k` and a sign
uniformly, then runs `Dec` on `DK i` (sign `+`) or `flipK (DK i)` (sign `-`) with `l` masks. -/
noncomputable def mixWinK {n c : ℕ} (w l k : ℕ) (DK : ℕ → Dist n c) : ℝ :=
  (∑ i ∈ Finset.range k, (decWin w (DK i) l + decWin w (flipK (DK i)) l)) / (2 * k)
/-- Success probability of the randomized ciphertext-side decoder: index `j < k` and sign uniform,
then `DecC` on `DC j` or `flipC (DC j)` with `l` masks. -/
noncomputable def mixWinC {n a c : ℕ} (w l k : ℕ) (DC : ℕ → DistC n a c) : ℝ :=
  (∑ j ∈ Finset.range k, (decWinC w (DC j) l + decWinC w (flipC (DC j)) l)) / (2 * k)
section Dom
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
end Dom
open Gamgee.Sampler (Words sampleW randW)
/-- The key rows `X`, `Y` (`a` weight-`w` rows each) drawn by `SampleEncrypt_k` from `2 a` word
vectors. -/
def keyW (P : Params) (k : ℕ) :
    (Fin P.a → Words k P.w) × (Fin P.a → Words k P.w) → KeyRows P × KeyRows P :=
  Prod.map (fun u j => sampleW k P.hw (u j)) (fun u j => sampleW k P.hw (u j))
/-- **A passive attacker given as a coin program**: `choose` reads `c1` fair coin bits and the
public key; `guess` reads `c2` fresh coin bits, the state and the challenge. Both are
deterministic functions (the attacker's code). -/
structure CoinAdversary (P : Params) (Pos Msg σ : Type) (c1 c2 : ℕ) where
  choose : Coin c1 → PK P → Msg × Msg × σ
  guess : Coin c2 → σ → CT P Pos → Bool
/-- The `PMF` IND-CPA attacker that runs the coin program on uniform coins. -/
noncomputable def CoinAdversary.toAdv {P : Params} {Pos Msg σ : Type} {c1 c2 : ℕ}
    (A : CoinAdversary P Pos Msg σ c1 c2) : Adversary P Pos Msg σ where
  choose pk := (Gamgee.HQCRelation.unif (Coin c1)).map fun ω => A.choose ω pk
  guess st ct := (Gamgee.HQCRelation.unif (Coin c2)).map fun ω => A.guess ω st ct
/-- The coin space of the key-side hybrid program: `u` (the `a` uniform rows), the word vectors
of `X` and `Y`, `A`'s coins for `choose`, the challenge bit, the word vectors of `(R1, R2)`,
`A`'s coins for `guess`. All uniform bits. -/
abbrev CoinsK (P : Params) (k c1 c2 : ℕ) :=
  (Fin P.a → Gamgee.CPA.Vec P.n) × ((Fin P.a → Words k P.w) × (Fin P.a → Words k P.w)) ×
    Coin c1 × Bool × ((Fin P.b → Words k P.wr) × (Fin P.b → Words k P.wr)) × Coin c2
/-- The coin space of the ciphertext-side hybrid program: `UU`, `GG` (uniform rows and columns),
the word vectors of `(R1, R2)`, `A`'s coins for `choose`, the challenge bit, `A`'s coins for
`guess`. -/
abbrev CoinsC (P : Params) (k c1 c2 : ℕ) :=
  (Fin P.b → Gamgee.CPA.Vec P.n) × (Fin P.b → Fin P.a → ZMod 2) ×
    ((Fin P.b → Words k P.wr) × (Fin P.b → Words k P.wr)) × Coin c1 × Bool × Coin c2
section Programs
variable {P : Params} {Pos Msg σ : Type} {c1 c2 : ℕ} (C : Code Pos Msg P.a P.b)
  (A : CoinAdversary P Pos Msg σ c1 c2)
/-- One run of `BKH (BK A) i` on `(M, s)` with all its draws given: the rows `u`, the key rows
`X`, `Y`, `A`'s coins, the challenge bit, the encryption randomness `R`. -/
def bodyK (i : ℕ) (M : Gamgee.CPA.Mat P.n) (s : Gamgee.CPA.Vec P.n)
    (u : Fin P.a → Gamgee.CPA.Vec P.n) (X Y : KeyRows P) (w1 : Coin c1) (bit : Bool) (R : Rand P)
    (w2 : Coin c2) : Bool :=
  let S : Fin P.a → Gamgee.CPA.Vec P.n := fun j => if j.val < i then u j else if j.val = i then s
    else Gamgee.S M (rowsV X) (rowsV Y) j
  let t := A.choose w1 (M, S)
  decide (A.guess w2 t.2.2 (enc C R (M, S) (if bit then t.2.1 else t.1)) = bit)
/-- One run of `BCH (BC A) j` on `(M, S, u, g)` with all its draws given. -/
def bodyC (j : ℕ) (M : Gamgee.CPA.Mat P.n) (S : Fin P.a → Gamgee.CPA.Vec P.n)
    (u : Gamgee.CPA.Vec P.n) (g : Fin P.a → ZMod 2) (UU : Fin P.b → Gamgee.CPA.Vec P.n)
    (GG : Fin P.b → Fin P.a → ZMod 2) (R : Rand P) (w1 : Coin c1) (bit : Bool) (w2 : Coin c2) :
    Bool :=
  let U' : Fin P.b → Gamgee.CPA.Vec P.n := fun j' => if j'.val < j then UU j'
    else if j'.val = j then u else Gamgee.U M (rowsV R.1) (rowsV R.2) j'
  let G' : Fin P.a → Fin P.b → ZMod 2 := fun i' j' => if j'.val < j then GG j' i'
    else if j'.val = j then g i' else mask S (rowsV R.2) i' j'
  let t := A.choose w1 (M, S)
  decide (A.guess w2 t.2.2 (U', wire C G' (if bit then t.2.1 else t.1)) = bit)
/-- **The key-side hybrid distinguisher as a coin program**: `BKH (BK A) i` with `A`'s coin
program, the key rows and the encryption randomness drawn by `SampleEncrypt_k` (`keyW`,
`randW`) from word vectors, every draw read from the coins `o`. -/
def progK (k i : ℕ) (o : CoinsK P k c1 c2) (M : Gamgee.CPA.Mat P.n) (s : Gamgee.CPA.Vec P.n) :
    Bool :=
  bodyK C A i M s o.1 (keyW P k o.2.1).1 (keyW P k o.2.1).2 o.2.2.1 o.2.2.2.1
    (randW P k o.2.2.2.2.1) o.2.2.2.2.2
/-- **The ciphertext-side hybrid distinguisher as a coin program**: `BCH (BC A) j` with `A`'s
coin program and `(R1, R2)` drawn by `SampleEncrypt_k` (`randW`). -/
def progC (k j : ℕ) (o : CoinsC P k c1 c2) (M : Gamgee.CPA.Mat P.n)
    (S : Fin P.a → Gamgee.CPA.Vec P.n) (u : Gamgee.CPA.Vec P.n) (g : Fin P.a → ZMod 2) : Bool :=
  bodyC C A j M S u g o.1 o.2.1 (randW P k o.2.2.1) o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2
/-- The key-side coin program read through a bijection `e` from `cK` fair coin bits (any
bijection: an implementation reads consecutive bit fields). -/
def DKc (k : ℕ) {cK : ℕ} (e : Coin cK ≃ CoinsK P k c1 c2) : ℕ → Dist P.n cK :=
  fun i ω M s => progK C A k i (e ω) M s
/-- The ciphertext-side coin program read through a bijection `e`. -/
def DCc (k : ℕ) {cC : ℕ} (e : Coin cC ≃ CoinsC P k c1 c2) : ℕ → DistC P.n P.a cC :=
  fun j ω M S u g => progC C A k j (e ω) M S u g
end Programs
section General
variable {P : Params} {Pos Msg : Type} (C : Code Pos Msg P.a P.b)
end General
end Gamgee.Join
end
section
open scoped ENNReal
namespace Gamgee.CCA
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM rejectionCost
 )
open Gamgee.CPA (P128 Pos128 Msg128 code128 KeyRows Rand Mat Vec rowsV pr)
open Gamgee.FO (Word PKms kgsMS encMS)
open Gamgee.HQCRelation (unif)
/-- 32-byte strings: `seed_kem`, `seed_ek`, `theta`, session keys, `h_ek`. -/
abbrev Sd := Word 256
/-- 16-byte strings: salts and the rejection seed `sigma`. -/
abbrev Salt := Word 128
/-- Messages: 16 bytes, as 16 symbols of GF(2^8). -/
abbrev Msg := Msg128
/-- PKE ciphertexts `(U, V)` of `gamgee128` (`b = 90` rows of `n` bits, `P = 7680` bits). -/
abbrev CT := Gamgee.CPA.CT P128 Pos128
/-- The specified KEM public key `ek = (seed_ek, S)`. -/
abbrev PKs := Sd × (Fin P128.a → Vec P128.n)
/-- The published-matrix public key `(seed_ek, M, S)`. -/
abbrev PK := PKms P128 Sd
/-- The PKE secret key `Y` (as plain rows). -/
abbrev SK := Gamgee.CPA.SK P128
/-- Key material `((seed_ek, (X, Y)), sigma)`. -/
abbrev KeyMat := (Sd × (KeyRows P128 × KeyRows P128)) × Salt
/-- The state of the seeded game: CSLib's salted caches (`G`, `J`, `LD`) and the lazy RowXOF
table. -/
abbrev SState := CacheState Sd Msg Salt Sd Salt CT Sd Sd × List (Sd × Mat P128.n)
noncomputable instance instDecEqCT : DecidableEq CT := Classical.decEq _
noncomputable instance instDecEqCiphertext : DecidableEq (Ciphertext CT Salt) := Classical.decEq _
noncomputable instance instDecEqJointInput : DecidableEq (JointInput Sd Msg Salt) :=
  Classical.decEq _
noncomputable instance instDecEqRejectionInput : DecidableEq (RejectionInput Sd Salt CT Salt) :=
  Classical.decEq _
/-- Number of XOF bytes one encryption reads: `2 b wr 16 = 2 * 90 * 66 * 16 = 190080`. -/
abbrev encByteCount : ℕ := 190080
/-- The bytes of the theta stream `SHAKE256(theta || 0x06)` read by one encryption. -/
abbrev EncBytes := Fin encByteCount → Fin 256
/-- One support's input: `wr` words of 128 bits. -/
abbrev Words128 := Gamgee.Sampler.Words 128 P128.wr
/-- All word inputs of one encryption: first the `b` word vectors of `R1`, then those of `R2`. -/
abbrev EncWords := (Fin P128.b → Words128) × (Fin P128.b → Words128)
/-- `LE128` of 16 bytes (spec section 1): byte `l` has weight `256^l`. -/
def le128 (f : Fin 16 → Fin 256) : Fin (2 ^ 128) :=
  ⟨Nat.ofDigits 256 (List.ofFn fun l => (f l : ℕ)), by
    have h := Nat.ofDigits_lt_base_pow_length (b := 256) (l := List.ofFn fun l => (f l : ℕ))
      (by norm_num) (by
        intro x hx
        rw [List.mem_ofFn] at hx
        obtain ⟨l, rfl⟩ := hx
        exact (f l).2)
    rw [List.length_ofFn] at h
    have h2 : (256 : ℕ) ^ 16 = 2 ^ 128 := by norm_num
    omega⟩
/-- Byte position of byte `l` of word `i` of the support drawn in step `s` of column `j`: the spec
draws `r2_j` (`s = 0`) and then `r1_j` (`s = 1`) for `j = 0, 1, ...` from one stream (section 7),
each support reading `16 wr` consecutive bytes (section 4). -/
def byteIdx (s : Fin 2) (j : Fin P128.b) (i : Fin P128.wr) (l : Fin 16) : Fin encByteCount :=
  ⟨((2 * j.val + s.val) * P128.wr + i.val) * 16 + l.val, by
    have hj : j.val < 90 := j.2
    have hi : i.val < 66 := i.2
    have hs := s.2
    have hl := l.2
    show ((2 * j.val + s.val) * 66 + i.val) * 16 + l.val < 190080
    omega⟩
/-- The spec's parsing of the encryption stream into 128-bit words: `R1` words from the second
support of each column, `R2` words from the first. -/
def parseWords (bytes : EncBytes) : EncWords :=
  (fun j i => le128 fun l => bytes (byteIdx 1 j i l),
   fun j i => le128 fun l => bytes (byteIdx 0 j i l))
/-- **`SampleEncrypt128` on one encryption's bytes**: the encryption randomness `(R1, R2)`. -/
def sampleEncrypt (bytes : EncBytes) : Rand P128 :=
  Gamgee.Sampler.randW P128 128 (parseWords bytes)
/-- The encryption randomness of `theta`: `sampleEncrypt (xofBytes theta)` (spec section 7).
The composite is never called a PRG: its distance from ideal randomness splits
into `xofAdv` (the hash expander) and the sampler term `2^-98`. -/
def prgEnc (xofBytes : Sd → EncBytes) (θ : Sd) : Rand P128 := sampleEncrypt (xofBytes θ)
/-- **The hash-expander advantage** of a distinguisher `D` on the encryption bytes:
`|Pr[D(xofBytes θ)] - Pr[D(uniform bytes)]|` for uniform `θ`. An honest PRG term for SHAKE256
as used by encryption; the sampler is outside it. -/
noncomputable def xofAdv (xofBytes : Sd → EncBytes) (D : EncBytes → PMF Bool) : ℝ :=
  |pr ((unif Sd).bind fun θ => D (xofBytes θ)) - pr ((unif EncBytes).bind D)|
/-- **The key-expander advantage** of a distinguisher `D` on key material:
`|Pr[D(xofS dk)] - Pr[D(uniform key material)]|` for uniform `dk`. Uniform key material is uniform
`seed_ek`, `X`, `Y` (independent uniform weight-`w` rows) and `sigma`. At the specified chain
`realXofS` this term is at most three PRG terms and the key sampler's failure chance; the sampler is
exact up to running out of candidates (`Fam.keySampExact`). -/
noncomputable def prgKAdv (xofS : Sd → KeyMat) (D : KeyMat → PMF Bool) : ℝ :=
  |pr ((unif Sd).bind fun dk => D (xofS dk)) - pr ((unif KeyMat).bind D)|
section Scheme
variable (α : Concrete.GF256) (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult)
  (xofBytes : Sd → EncBytes) (hek : PKs → Sd)
/-- **The theta-PKE**: Gamgee's published-matrix PKE with explicit coins `theta`, as CSLib data.
Key generation draws `seed_ek`, `X`, `Y`, `M` uniform (`Gamgee.FO.kgMS`); encryption is
`Gamgee.FO.encMS` with randomness `prgEnc xofBytes theta`; decryption is `Gamgee.CPA.dec`. -/
noncomputable def gamgeePKE : ExplicitCoinPKE PK SK Msg Sd CT where
  keyGen := do
    let sd ← ProbComp.uniform Sd
    let X ← ProbComp.uniform (KeyRows P128)
    let Y ← ProbComp.uniform (KeyRows P128)
    let M ← ProbComp.uniform (Mat P128.n)
    return kgsMS ((sd, (X, Y)), M)
  sampleCoins := ProbComp.uniform Sd
  encDet pk m θ := encMS (code128 α e) (prgEnc xofBytes) θ pk m
  dec sk c := Gamgee.CPA.dec (code128 α e) sk c
/-- **The salted joint-hash KEM** (spec section 9): `G` returns `K || theta` (32 + 32 bytes), the
message and salt are 16 bytes, `sigma` is 16 bytes, both hash prefixes are `H(ek)` computed from
`(seed_ek, S)`. `rejectionSecret` is read by no game. -/
noncomputable def gamgeeKEM : JointKEM PK SK Msg Sd CT Sd Salt Sd Salt Sd where
  toScheme :=
    { pke := gamgeePKE α e xofBytes
      sampleKey := ProbComp.uniform Sd
      jointPrefix := fun pk => hek (pk.1, pk.2.2)
      rejectionPrefix := fun pk => hek (pk.1, pk.2.2)
      rejectionSecret := fun _ => default }
  sampleMsg := ProbComp.uniform Msg
  sampleSalt := ProbComp.uniform Salt
  sampleSigma := ProbComp.uniform Salt
end Scheme
/-- The salted queries `G`, `J`, decapsulation. -/
abbrev SQuery := Query Sd Msg Salt Sd Salt CT
/-- Their answers. -/
abbrev SResponse : SQuery → Type :=
  Response (JointPrefix := Sd) (M := Msg) (Salt := Salt) (RejectPrefix := Sd) (Sigma := Salt)
    (CT := CT) Sd Sd
/-- RowXOF answers: a seed is answered by the whole matrix. -/
abbrev RowResponse : Sd → Type := fun _ => Mat P128.n
/-- The attacker's interface: CSLib's salted queries plus RowXOF queries. -/
abbrev SeededSpec := OracleSpec.sum SResponse RowResponse
/-- **A seeded IND-CCA attacker**: private coins drawn first, then a terminating oracle program
that sees the specified public key `(seed_ek, S)`, the challenge ciphertext and the challenge key,
and may query `G`, `J`, decapsulation and RowXOF. -/
structure SeededAdversary where
  /-- Type of the private random tape. -/
  Coins : Type
  /-- Distribution of the tape. -/
  coins : ProbComp Coins
  /-- The program for a fixed tape and challenge. -/
  run : Coins → KEM.Challenge PKs (Ciphertext CT Salt) Sd → OracleComp SeededSpec Bool
/-- Cost of a seeded query: one per `G` query, nothing else. -/
def seededJointCost : SQuery ⊕ Sd → ℕ
  | .inl q => Query.jointCost q
  | .inr _ => 0
/-- Cost of a seeded query: one per `J` query, nothing else. -/
def seededRejectionCost : SQuery ⊕ Sd → ℕ
  | .inl q => rejectionCost q
  | .inr _ => 0
/-- At most `qRO` queries to `G` on every challenge and every path (decapsulation queries
unbounded; RowXOF queries are bounded separately by `RowBoundedS`). -/
def JointBoundedS (P : KEM.Challenge PKs (Ciphertext CT Salt) Sd → OracleComp SeededSpec Bool)
    (qRO : ℕ) : Prop :=
  ∀ ch, OracleComp.IsCostBounded seededJointCost (P ch) qRO
/-- At most `qJ` queries to `J` on every challenge and every path. -/
def RejectionBoundedS (P : KEM.Challenge PKs (Ciphertext CT Salt) Sd → OracleComp SeededSpec Bool)
    (qJ : ℕ) : Prop :=
  ∀ ch, OracleComp.IsCostBounded seededRejectionCost (P ch) qJ
/-- Cost of a seeded query: one per RowXOF query, nothing else. -/
def seededRowCost : SQuery ⊕ Sd → ℕ
  | .inl _ => 0
  | .inr _ => 1
/-- At most `qRow` RowXOF queries on every challenge and every path (repeated seeds count each
time). -/
def RowBoundedS (P : KEM.Challenge PKs (Ciphertext CT Salt) Sd → OracleComp SeededSpec Bool)
    (qRow : ℕ) : Prop :=
  ∀ ch, OracleComp.IsCostBounded seededRowCost (P ch) qRow
/-- Lazy RowXOF: a seed asked before gets its matrix back; a new seed gets a uniform matrix. -/
noncomputable def lazyRow (s : Sd) : StateT (List (Sd × Mat P128.n)) PMF (Mat P128.n) :=
  fun T =>
    match T.lookup s with
    | some M => PMF.pure (M, T)
    | none => (unif (Mat P128.n)).map fun M => (M, (s, M) :: T)
/-- Run a computation on the first component of a pair state. -/
noncomputable def onFst {σ τ α : Type} (m : StateT σ PMF α) : StateT (σ × τ) PMF α :=
  fun st => (m st.1).map fun p => (p.1, (p.2, st.2))
/-- Run a computation on the second component of a pair state. -/
noncomputable def onSnd {σ τ α : Type} (m : StateT τ PMF α) : StateT (σ × τ) PMF α :=
  fun st => (m st.2).map fun p => (p.1, (st.1, p.2))
section Game
variable (α : Concrete.GF256) (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult)
  (xofBytes : Sd → EncBytes) (hek : PKs → Sd)
/-- **The oracles of the real game**: lazy `G`, lazy `J`, decapsulation with implicit rejection
(re-encryption check, fallback `J(H(ek), sigma, c)`, challenge refused): the generic layer's
`romHandler` at the published-matrix key `pk = (seed_ek, M, S)`, `sk = Y`; and lazy RowXOF. -/
noncomputable def seededHandler (pk : PK) (sk : SK) (σ : Salt) (cStar : Ciphertext CT Salt) :
    (q : SQuery ⊕ Sd) → StateT SState PMF (SeededSpec q) :=
  OracleComp.sumHandler (fun q => onFst ((gamgeeKEM α e xofBytes hek).romHandler pk sk σ cStar q))
    (fun s => onSnd (lazyRow s))
/-- **One run of the real IND-CCA game** with key material `x = ((seed_ek, (X, Y)), sigma)`,
attacker tape `ω` and challenge bit `b` (`false`: real key):
key generation asks RowXOF at `seed_ek` (empty table) for `M` and publishes `(seed_ek, S)` with
`S = X + Y M`; encapsulation draws `m*`, `salt*`, asks `G(H(ek), m*, salt*) = (K, theta)` (empty
table), encrypts with randomness `sampleEncrypt (xofBytes theta)`; the attacker gets
`((seed_ek, S), (c*, salt*), K or a uniform key)` and the oracles `seededHandler` from the state
left by those two queries. Decapsulation recomputes nothing from `seed_kem`: it uses the key pair
and `sigma` derived from `x`, and `M` from the RowXOF table, which is what the spec's `Decaps`
recomputes (spec section 9). -/
noncomputable def seededRun (A : SeededAdversary) (ω : A.Coins) (x : KeyMat) (b : Bool) :
    PMF Bool :=
  let S := gamgeeKEM α e xofBytes hek
  (lazyRow x.1.1 []).bind fun zM =>
    let keys := kgsMS ((x.1.1, x.1.2), zM.1)
    (ProbComp.eval S.sampleMsg).bind fun mStar =>
    (ProbComp.eval S.sampleSalt).bind fun saltStar =>
    ((S.lazyJoint (S.toScheme.jointInput keys.1 mStar saltStar)).run {}).bind fun z =>
    (ProbComp.eval S.toScheme.sampleKey).bind fun kRand =>
      let cStar : Ciphertext CT Salt :=
        ⟨S.toScheme.pke.encDet keys.1 mStar z.1.coins, saltStar⟩
      ((OracleComp.interpret (seededHandler α e xofBytes hek keys.1 keys.2 x.2 cStar)
        (A.run ω ⟨(keys.1.1, keys.1.2.2), cStar, if b then kRand else z.1.key⟩)).run
          (z.2, zM.2)).map Prod.fst
/-- **The hidden-bit game with given key material**: uniform bit `b`, the attacker's tape, one
run; wins when the guess equals `b`.
-/
noncomputable def seededGameWith (A : SeededAdversary) (x : KeyMat) : PMF Bool :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b =>
    ((ProbComp.eval A.coins).bind fun ω => seededRun α e xofBytes hek A ω x b).map (· == b)
/-- **The real IND-CCA game of the specified KEM**: uniform `seed_kem`, key material
`xofS seed_kem`.
-/
noncomputable def seededGuessGame (xofS : Sd → KeyMat) (A : SeededAdversary) : PMF Bool :=
  (unif Sd).bind fun dk => seededGameWith α e xofBytes hek A (xofS dk)
end Game
/-- **`Prog`'s RowXOF answer** for tape `T` of `qRow` matrices, challenge seed `seedEk` and
published matrix `M`, at seed `s` with state `L`. The state lists the pairs (seed, matrix) answered
from the tape, newest first; its length is the query counter, the number of tape entries used.
* `s = seedEk`: answer `M`, state unchanged.
* `s` already in `L`: answer its matrix again, state unchanged.
* otherwise: answer the next tape entry `T i`, with `i` the length of `L`, and add `(s, T i)` to
  `L`. When all `qRow` entries are used, the answer is the zero matrix instead. An attacker with at
  most `qRow` RowXOF queries (`RowBoundedS`) never reaches that case, since each query adds at
  most one pair. -/
def progRow (qRow : ℕ) (T : Fin qRow → Mat P128.n) (seedEk : Sd) (M : Mat P128.n) (s : Sd)
    (L : List (Sd × Mat P128.n)) : Mat P128.n × List (Sd × Mat P128.n) :=
  if s = seedEk then (M, L)
  else
    match L.lookup s with
    | some N => (N, L)
    | none =>
      let N := if h : L.length < qRow then T ⟨L.length, h⟩ else 0
      (N, (s, N) :: L)
/-- **The RowXOF-programming reduction `Prog(A)`**, with a finite tape: an attacker on the
published-matrix KEM. Its tape is `A`'s tape and `qRow` uniform matrices; it hands `A` the key
`(seed_ek, S)`, passes `G`, `J` and decapsulation queries through, and answers RowXOF with
`progRow`: the public matrix `M` at `seed_ek`, at every other seed the tape entry given by the
query counter, repeated seeds consistently.
-/
noncomputable def Prog (qRow : ℕ) (A : SeededAdversary) :
    RandomizedAdversary PK Sd Msg Salt Sd Salt CT Sd Sd where
  Coins := A.Coins × (Fin qRow → Mat P128.n)
  coins := do
    let ω ← A.coins
    let T ← ProbComp.uniform (Fin qRow → Mat P128.n)
    return (ω, T)
  run ωT ch :=
    (OracleComp.interpret
      (OracleComp.sumHandler (m := StateT (List (Sd × Mat P128.n)) (OracleComp SResponse))
        (fun q => StateT.lift (OracleComp.query q))
        (fun s => modifyGet (progRow qRow ωT.2 ch.pk.1 ch.pk.2.1 s)))
      (A.run ωT.1 ⟨(ch.pk.1, ch.pk.2.2), ch.ct, ch.key⟩)).run' []
/-- A CSLib two-stage IND-CPA attacker as a `Gamgee.FO` IND-CPA attacker (same stages, `ProbComp`
evaluated to `PMF`). -/
noncomputable def toCpaAttacker {σ : Type} (B : TwoStage PK (MessagePair Msg) CT Bool σ) :
    Gamgee.FO.CpaAttacker P128 Pos128 Msg Sd σ where
  choose pk := (ProbComp.eval (B.choose pk)).map fun p => (p.1.msg₀, p.1.msg₁, p.2)
  guess s c := ProbComp.eval (B.guess s c)
section Reductions
variable (α : Concrete.GF256) (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult)
  (xofBytes : Sd → EncBytes) (hek : PKs → Sd)
/-- **The IND-CPA attacker of the final theorem**: the generic layer's `owCpaReduction` run on
`Prog qRow A`, as a `Gamgee.FO` attacker. -/
noncomputable def cpaB (qRow : ℕ) (A : SeededAdversary) :
    Gamgee.FO.CpaAttacker P128 Pos128 Msg Sd (PK × Msg) :=
  toCpaAttacker ((gamgeeKEM α e xofBytes hek).owCpaReduction (Prog qRow A))
/-- **The hash-expander distinguisher of the IND-CPA side**, for any IND-CPA attacker `B`:
parse and sample the bytes, then run the IND-CPA game of `B` with that randomness
(`Gamgee.FO.DE`). -/
noncomputable def DCpaOf {σ : Type} (B : Gamgee.FO.CpaAttacker P128 Pos128 Msg Sd σ) :
    EncBytes → PMF Bool :=
  fun bytes => Gamgee.FO.DE Sd (code128 α e) B (sampleEncrypt bytes)
/-- The IND-CPA-side distinguisher of the final theorem: `DCpaOf (cpaB qRow A)`. -/
noncomputable def DCpa (qRow : ℕ) (A : SeededAdversary) : EncBytes → PMF Bool :=
  DCpaOf α e (cpaB α e xofBytes hek qRow A)
end Reductions
open Classical in
/-- **The hash-expander distinguisher of the correctness side**: draw `X`, `Y` uniform, sample
the encryption randomness from the bytes, output whether the noise has more than `delta = 7` bad
blocks (`Gamgee.DFR.BAD`, through `Gamgee.CPA.toΩ`). It depends on nothing else: not on the
code, the matrix or the message. -/
noncomputable def DBad : EncBytes → PMF Bool :=
  fun bytes => (unif (KeyRows P128)).bind fun X => (unif (KeyRows P128)).bind fun Y =>
    PMF.pure (decide (DFR.BAD (P := DFR.gamgee128) ((DFR.gamgee128.n1 - 16) / 2)
      (Gamgee.CPA.toΩ ((X, Y), sampleEncrypt bytes))))
end Gamgee.CCA
end
section
open scoped ENNReal
namespace Gamgee.CCA
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM
 )
open Gamgee.CPA (P128 Pos128 Msg128 code128 KeyRows Rand Mat Vec pr advK1 advC1 BKH BK BCH BC)
open Gamgee.FO (SP DE)
/-- **IND-CCA security of the specified Gamgee KEM at `gamgee128`, concrete bound.**

For every Reed-Solomon generator `α` of order 255, symbol bijection `e`, key expander `xofS`,
public-key hash `hek`, encryption-byte expander `xofBytes`, and every seeded attacker `A` with at
most `qRO` queries to `G`, `qJ` queries to `J` and `qRow` RowXOF queries for every tape, challenge
and path (decapsulation queries unbounded), if each of the 86 single-row and 90 single-column
steps of the explicit IND-CPA attacker `cpaB qRow A` has advantage at most `epsK`, respectively
`epsC`, then

```
|Pr[A wins the real IND-CCA game] - 1/2|
  ≤ prgKAdv xofS (seededGameWith A)                    key expander
  + 2 (xofAdv xofBytes (DCpa qRow A) + 2^-98)          encryption bytes: hash expander + sampler
  + 2 (86 epsK + 90 epsC)                              passive security (decision decoding)
  + qJ / 2^128                                         guessing sigma (J a random oracle)
  + qRO / 2^128                                        guessing the message
  + qRO (xofAdv xofBytes DBad + 2^-133.7)              decryption failure (HHK delta)
```

**Terms.**
* `prgKAdv xofS (seededGameWith A)`: distance between the real game and the game with uniform key
  material, both played by `A`.
* `xofAdv xofBytes D`: distance between `D` on `xofBytes θ` (uniform `θ`) and `D` on uniform
  bytes; `DCpa qRow A` runs the IND-CPA game of `cpaB qRow A` with the sampled randomness, `DBad`
  tests the failure event `BAD` on uniform keys. Both are explicit distinguishers.
* `2^-98`: the 128-bit sampler's distance from uniform supports over one encryption's 180
  supports.
* `epsK`, `epsC`: advantages of the explicit single-row (K1) and single-column (C1) decision
  distinguishers built from `cpaB qRow A`. Another theorem turns these distinguishers into runnable
  search decoders when the IND-CPA attacker is a coin program (`CoinAdversary`), at a loss of
  `2^-95` and with the decoder's success divided by 4 · 172 (key side) or 4 · 180 (ciphertext side);
  that `cpaB qRow A` is such a program is not proven in Lean. The theorems that apply to every
  attacker name decoders that use exact acceptance probabilities and cannot be run.
* `2^-133.7`: the failure model's `BAD` under the real sampler.

**Modelling.** Single user, single challenge: one key pair and one
challenge encapsulation; multi-target security, the purpose of the salt, is not covered.
Classical random-oracle model only: the attacker queries `G`, `J` and RowXOF classically; there is
no quantum random-oracle (QROM) statement.
1. `G` and `J` are independent random oracles the attacker can query, as in CSLib's salted
   Fujisaki-Okamoto module (`Cslib.Crypto.Protocols.FujisakiOkamoto.Salted`). Here `J` is a random
   oracle and costs `qJ / 2^128`.
2. SHA3-512 is both `G` (domain byte `0x00`, random oracle) and `I` inside `xofS` (byte `0x02`,
   covered by the key-expander term); domain separation is assumed to make `G`, `H`, `I`, `J`,
   RowXOF and the XOF uses independent.
3. RowXOF is a random oracle answering a whole matrix per seed; the spec's XOF
   is per row (`RowXOF(seed_ek, i)`); a per-row attacker is a special case.
4. `H(ek)` is a fixed function (`hek`), not a random oracle.
5. The free functions stand for: `xofS` the spec's `KeyGen` chain (section 9, section 7, section 4:
   `SampleKeygen` is exact up to running out of candidates, `Fam.keySampExact`, so the key side's
   sampler term is its failure chance `Fam.keyFail`, charged in the key-expander term); `hek` = `H`
   (section 3); `xofBytes` = the first 190,080 bytes of the theta stream `SHAKE256(θ || 0x06)`
   (section 3, ThetaXOF; section 7). `sampleEncrypt` is not free: it is `SampleEncrypt128`
   (section 4) in the spec's draw order (section 7), with `LE128` words.
6. Message 16 bytes (`Msg`, `2^128` values), salt and `sigma` 16 bytes, keys, `θ`, `seed_kem`,
   `seed_ek`, `h_ek` 32 bytes.
7. The Reed-Solomon generator is any `α` of order 255; that the spec's `0x03` has order 255 in
   HQC's field is not checked in Lean.
8. The sampler is modelled on 128-bit words built from bytes by `LE128` (spec section 1), and the
   sampler's failure and bias bounds are stated on words.
9. Running time: every reduction is an explicit construction with a finite, explicit tape:
   `Prog qRow A` carries `A`'s tape and `qRow` matrices, and `cpaB qRow A`, `DCpa qRow A`, the
   86 + 90 decision distinguishers, `DBad` and `seededGameWith A` are built from it or from `A`
   directly. Lean proves no running-time bound for any of them.
-/
def Gamgee128Cca : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult) (xofS : Sd → KeyMat)
      (hek : PKs → Sd) (xofBytes : Sd → EncBytes) (A : SeededAdversary) (qRO qJ qRow : ℕ),
      (∀ ω, JointBoundedS (A.run ω) qRO) → (∀ ω, RejectionBoundedS (A.run ω) qJ) →
      (∀ ω, RowBoundedS (A.run ω) qRow) →
      ∀ (epsK epsC : ℝ),
        (∀ i < 86, advK1 P128 (BKH (BK (code128 α e) (SP (cpaB α e xofBytes hek qRow A))) i) ≤
          epsK) →
        (∀ j < 90, advC1 P128 (BCH (BC (code128 α e) (SP (cpaB α e xofBytes hek qRow A))) j) ≤
          epsC) →
          |pr (seededGuessGame α e xofBytes hek xofS A) - 1 / 2| ≤
            prgKAdv xofS (seededGameWith α e xofBytes hek A)
            + 2 * (xofAdv xofBytes (DCpa α e xofBytes hek qRow A) + 1 / 2 ^ 98)
            + 2 * (86 * epsK + 90 * epsC)
            + qJ / 2 ^ 128 + qRO / 2 ^ 128
            + qRO * (xofAdv xofBytes DBad + (2 : ℝ) ^ (-(1337 : ℝ) / 10))
end Gamgee.CCA
end
section
open Finset Matrix
namespace Gamgee.DFR.Asym
open Gamgee.Decoding Gamgee.ReedMuller Gamgee.DFR
/-- General parameters: as `Params`, with the inner code RM(1, `m`) (`mult` copies) and the
message length `k` as fields. -/
structure GParams where
  n : ℕ
  w : ℕ
  wr : ℕ
  a : ℕ
  c : ℕ
  m : ℕ
  mult : ℕ
  n1 : ℕ
  k : ℕ
  row : Pos m mult → Fin a
  col : Pos m mult → Fin c
/-- The sample-space part of `GParams` as a `Params`. `Ω`, `cell`, `Key.raw`, `Xv`, `Yv`, `R1v`,
`R2v` use only `n, w, wr, a, c, n1`; the layout fields are filled with the empty
layout (`mult = 0`) and are never used through this map. -/
def GParams.toSpace (P : GParams) : Params where
  n := P.n
  w := P.w
  wr := P.wr
  a := P.a
  c := P.c
  mult := 0
  n1 := P.n1
  row := fun t => t.1.elim0
  col := fun t => t.1.elim0
/-- A `Params` (inner code RM(1, 7), 16 message symbols) as a `GParams`. -/
def toG (P : Params) : GParams where
  n := P.n
  w := P.w
  wr := P.wr
  a := P.a
  c := P.c
  m := 7
  mult := P.mult
  n1 := P.n1
  k := 16
  row := P.row
  col := P.col
variable (P : GParams)
/-- The noise of one block for a general inner code: bit `t` is the cell of key row `row t` and
block column `col t`. -/
def gnoise (K : Fin P.a → RawRow P.toSpace) (β : Blk P.toSpace) : Pos P.m P.mult → ZMod 2 :=
  fun t => cell (K (P.row t)) (β (P.col t))
/-- More than `delta` blocks are bad (some nonzero inner codeword at least as close to the block
noise as `0`; ties count as bad). Depends on the noise only. -/
def GBAD (delta : ℕ) (ω : Ω P.toSpace) : Prop :=
  delta < (badBlocks (code P.m P.mult) fun k : Fin P.n1 => gnoise P ω.1.raw (ω.2 k)).card
/-- The layout as a map from (block, bit) to grid cells `(row, (block, column))`. -/
def glayout : Fin P.n1 × Pos P.m P.mult → Fin P.a × (Fin P.n1 × Fin P.c) :=
  fun q => (P.row q.2, (q.1, P.col q.2))
/-- **The failure event** for general parameters: systematic Reed-Solomon over the finite field
`S` with generator `α`, length `n1`, dimension `k`, `delta = (n1 - k)/2`, symbols to inner
codewords by `e`, Hadamard inner decoder, the Reed-Solomon decoder model as outer decoder, public
matrix `M`,
message `msg`, no extra noise: decryption of the encryption of `msg` does not return `msg`. -/
def GFAIL {S : Type*} [Field S] [Fintype S] [DecidableEq S] (α : S) (e : S ≃ code P.m P.mult)
    (M : Matrix (Fin P.n) (Fin P.n) (ZMod 2)) (msg : Fin P.k → S) (ω : Ω P.toSpace) : Prop :=
  decode hadamardDecode (Concrete.concatOuterDec e α ((P.n1 - P.k) / 2) P.k P.n1)
      (fun b t => decInputAt M (Xv ω) (Yv ω) (R1v ω) (R2v ω) (glayout P)
        (fun q => (Concrete.concatEnc e α ((P.n1 - P.k) / 2) P.k P.n1 msg q.1 :
          Pos P.m P.mult → ZMod 2) q.2) (b, t)) ≠ msg
/-- What a chooser picks: a symbol bijection, a public matrix and a message. -/
abbrev GChoice (P : GParams) (S : Type*) [Field S] [Fintype S] [DecidableEq S] :=
  (S ≃ code P.m P.mult) × Matrix (Fin P.n) (Fin P.n) (ZMod 2) × (Fin P.k → S)
theorem gindex_lt : ∀ {m : ℕ} (x : Fin m → ZMod 2), index x < 2 ^ m
  | 0, x => by simp [index]
  | m + 1, x => by
    have ih := gindex_lt (fun i : Fin m => x i.castSucc)
    have hv : (x (Fin.last m)).val ≤ 1 := Nat.le_of_lt_succ (ZMod.val_lt _)
    unfold index at ih ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last] at ih ⊢
    rw [pow_succ]
    nlinarith [Nat.zero_le (2 ^ m)]
/-- The bit index of a block position: `2^m copy + Σ_i x_i 2^i` (for `m = 7` this is `bitIdx`). -/
def gbitIdx {m : ℕ} (t : Pos m 2) : ℕ := t.1.val * 2 ^ m + index t.2
theorem gbitIdx_lt {m : ℕ} (t : Pos m 2) : gbitIdx t < 2 ^ (m + 1) := by
  have h1 := gindex_lt t.2
  have h2 := t.1.isLt
  unfold gbitIdx
  rw [pow_succ]
  nlinarith
/-- The family member with index `r` and `j = ⌈log₂ r⌉` (so `u = 2^j`, `m = 7 + j`). -/
def famParamsAt (r j : ℕ) : GParams where
  n := 24704 * r ^ 2
  w := 66 * r
  wr := 66 * r
  a := (2 ^ (7 + j + 1) + 2) / 3
  c := 3
  m := 7 + j
  mult := 2
  n1 := 30 * r
  k := 16 * r
  row := fun t => ⟨gbitIdx t % ((2 ^ (7 + j + 1) + 2) / 3),
    Nat.mod_lt _ (by have := Nat.one_le_two_pow (n := 7 + j + 1); omega)⟩
  col := fun t => ⟨gbitIdx t / ((2 ^ (7 + j + 1) + 2) / 3), by
    have h := gbitIdx_lt t
    have := Nat.one_le_two_pow (n := 7 + j + 1)
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    omega⟩
/-- **The family**: index `r`, `u = 2^⌈log₂ r⌉`. -/
def famParams (r : ℕ) : GParams := famParamsAt r (Nat.clog 2 r)
end Gamgee.DFR.Asym
end
section
namespace Gamgee.Fam
open Gamgee.CPA (Params Code Rand KeyRows EncRows suppEquiv)
open Gamgee.DFR.Asym (GParams)
/-- **One member of the Gamgee family as data.** Every constant that the gamgee128 instance layer
hard-codes is a field. -/
structure FamSpec where
  /-- The failure-model parameters: `n, w, wr, a, c, m, mult, n1, k` and the block layout. -/
  G : GParams
  hw : G.w ≤ G.n
  hwr : G.wr ≤ G.n
  /-- The symbol field of the outer Reed-Solomon code. -/
  S : Type
  [instField : Field S]
  [instFintype : Fintype S]
  [instDecEq : DecidableEq S]
  /-- The outer decoder (the model of `reed_solomon.rs`) is correct over characteristic 2. -/
  [instCharTwo : CharP S 2]
  /-- The message symbols, carried inside the code's symbols by `embed` (gamgee128: `S`). -/
  MsgSym : Type
  [instMsgFintype : Fintype MsgSym]
  [instMsgDecEq : DecidableEq MsgSym]
  embed : MsgSym → S
  unembed : S → MsgSym
  unembed_embed : ∀ x, unembed (embed x) = x
  /-- Bit length of `seed_kem`, `seed_ek`, session keys and `h_ek` (gamgee128: 256). -/
  sdBits : ℕ
  /-- Bit length of the encryption seed `theta` (gamgee128: 256). -/
  thetaBits : ℕ
  /-- Bit length of salts and of `sigma` (gamgee128: 128). -/
  saltBits : ℕ
  /-- Bytes of the theta stream (spec section 3, ThetaXOF) read by one encryption (gamgee128:
  190,080). -/
  encBytes : ℕ
  /-- **The encryption sampler**: one encryption's bytes to its randomness `(R1, R2)`
  (gamgee128: `CCA.sampleEncrypt`, i.e. SampleEncrypt128 on `LE128` words). -/
  sampEnc : (Fin encBytes → Fin 256) → Rand ⟨G.n, G.w, G.wr, G.a, G.n1 * G.c, hw, hwr⟩
attribute [instance] FamSpec.instField FamSpec.instFintype FamSpec.instDecEq FamSpec.instCharTwo
  FamSpec.instMsgFintype FamSpec.instMsgDecEq
theorem nonempty_keyRows (P : Params) : Nonempty (KeyRows P) :=
  ⟨fun _ => Classical.choice (Gamgee.CPA.instNonemptyW P)⟩
namespace FamSpec
variable (F : FamSpec)
/-- The chosen-plaintext parameters: `b = n1 c` encryption rows (grid columns). -/
abbrev P : Params := ⟨F.G.n, F.G.w, F.G.wr, F.G.a, F.G.n1 * F.G.c, F.hw, F.hwr⟩
instance instNonemptyKeyRows : Nonempty (KeyRows F.P) := nonempty_keyRows F.P
/-- Codeword positions: (block, bit of the block). -/
abbrev Pos := Fin F.G.n1 × ReedMuller.Pos F.G.m F.G.mult
instance instMsgNonempty : Nonempty F.MsgSym := ⟨F.unembed 0⟩
/-- Messages: `k` message symbols. -/
abbrev Msg := Fin F.G.k → F.MsgSym
/-- Encryption row `j = c k + col` is column `col` of block `k`. -/
abbrev blkCol : Fin F.G.n1 × Fin F.G.c ≃ Fin F.P.b :=
  finProdFinEquiv (m := F.G.n1) (n := F.G.c)
/-- The layout: bit `t` of block `k` sits at key row `row t` and encryption row
`c k + col t`. -/
def layout (q : F.Pos) : Fin F.P.a × Fin F.P.b :=
  (F.G.row q.2, F.blkCol (q.1, F.G.col q.2))
/-- **The concatenated code** with Reed-Solomon generator `α` and symbol bijection `e`:
systematic Reed-Solomon `[n1, k]` with `delta = (n1 - k)/2`, inner RM(1, m) with `mult` copies,
Hadamard inner decoder, the Reed-Solomon decoder model as outer decoder; the message enters as `embed ∘ msg` and
the decoded symbols leave through `unembed`. -/
noncomputable def code (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) :
    Code F.Pos F.Msg F.P.a F.P.b where
  encode m q :=
    (Concrete.concatEnc e α ((F.G.n1 - F.G.k) / 2) F.G.k F.G.n1 (fun i => F.embed (m i)) q.1 :
      ReedMuller.Pos F.G.m F.G.mult → ZMod 2) q.2
  decode y i :=
    F.unembed (Decoding.decode ReedMuller.hadamardDecode
      (Concrete.concatOuterDec e α ((F.G.n1 - F.G.k) / 2) F.G.k F.G.n1)
      (fun k t => y (k, t)) i)
  layout := F.layout
/-- The scheme's randomness: key rows and encryption rows. -/
abbrev Sample := (KeyRows F.P × KeyRows F.P) × (EncRows F.P × EncRows F.P)
/-- From the scheme's `(X, Y, R1, R2)` to the failure model's sample (as `CPA.toΩ`): weight-`w`
vectors as supports, encryption row `c k + col` as column `col` of block `k`, in the model's order
`(r2, r1)`. -/
def toΩ : F.Sample ≃ DFR.Ω F.G.toSpace where
  toFun t :=
    (fun i => (suppEquiv F.P.n F.P.w (t.1.1 i), suppEquiv F.P.n F.P.w (t.1.2 i)),
     fun k c => (suppEquiv F.P.n F.P.wr (t.2.2 (F.blkCol (k, c))),
                 suppEquiv F.P.n F.P.wr (t.2.1 (F.blkCol (k, c)))))
  invFun ω :=
    ((fun i => (suppEquiv F.P.n F.P.w).symm (ω.1 i).1,
      fun i => (suppEquiv F.P.n F.P.w).symm (ω.1 i).2),
     (fun j => (suppEquiv F.P.n F.P.wr).symm
        (ω.2 (F.blkCol.symm j).1 (F.blkCol.symm j).2).2,
      fun j => (suppEquiv F.P.n F.P.wr).symm
        (ω.2 (F.blkCol.symm j).1 (F.blkCol.symm j).2).1))
  left_inv t := by
    simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv ω := by
    simp only [Equiv.symm_apply_apply]
    refine Prod.ext (funext fun i => Prod.ext ?_ ?_)
      (funext fun k => funext fun c => Prod.ext ?_ ?_)
    · exact (suppEquiv F.P.n F.P.w).apply_symm_apply (ω.1 i).1
    · exact (suppEquiv F.P.n F.P.w).apply_symm_apply (ω.1 i).2
    · exact (suppEquiv F.P.n F.P.wr).apply_symm_apply (ω.2 k c).1
    · exact (suppEquiv F.P.n F.P.wr).apply_symm_apply (ω.2 k c).2
end FamSpec
end Gamgee.Fam
end
section
open scoped ENNReal
namespace Gamgee.Fam
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM)
open Gamgee.CPA (KeyRows Rand Mat Vec randd pr)
open Gamgee.FO (Word PKms kgsMS encMS)
open Gamgee.HQCRelation (unif)
namespace FamSpec
variable (F : FamSpec)
/-- `sdBits`-bit strings: `seed_kem`, `seed_ek`, session keys, `h_ek`. -/
abbrev Sd := Word F.sdBits
/-- `thetaBits`-bit strings: the encryption seed `theta`. -/
abbrev Th := Word F.thetaBits
/-- `saltBits`-bit strings: salts and the rejection seed `sigma`. -/
abbrev Salt := Word F.saltBits
/-- The bytes of the theta stream `ThetaXOF(theta)` (spec section 3) read by one encryption. -/
abbrev EncBytes := Fin F.encBytes → Fin 256
/-- PKE ciphertexts `(U, V)`. -/
abbrev CT := Gamgee.CPA.CT F.P F.Pos
/-- The specified KEM public key `ek = (seed_ek, S)`. -/
abbrev PKs := F.Sd × (Fin F.P.a → Vec F.P.n)
/-- The published-matrix public key `(seed_ek, M, S)`. -/
abbrev PK := PKms F.P F.Sd
/-- The PKE secret key `Y` (as plain rows). -/
abbrev SK := Gamgee.CPA.SK F.P
/-- Key material `((seed_ek, (X, Y)), sigma)`. -/
abbrev KeyMat := (F.Sd × (KeyRows F.P × KeyRows F.P)) × F.Salt
noncomputable instance instDecEqCT : DecidableEq F.CT := Classical.decEq _
noncomputable instance instDecEqCiphertext : DecidableEq (Ciphertext F.CT F.Salt) :=
  Classical.decEq _
noncomputable instance instDecEqJointInput : DecidableEq (JointInput F.Sd F.Msg F.Salt) :=
  Classical.decEq _
/-- The encryption randomness of `theta`: the encryption sampler on `xofBytes theta`. -/
def prgEnc (xofBytes : F.Th → F.EncBytes) (θ : F.Th) : Rand F.P := F.sampEnc (xofBytes θ)
/-- **The theta-PKE of a member** (as `CCA.gamgeePKE`). -/
noncomputable def pke (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult)
    (xofBytes : F.Th → F.EncBytes) : ExplicitCoinPKE F.PK F.SK F.Msg F.Th F.CT where
  keyGen := do
    let sd ← ProbComp.uniform F.Sd
    let X ← ProbComp.uniform (KeyRows F.P)
    let Y ← ProbComp.uniform (KeyRows F.P)
    let M ← ProbComp.uniform (Mat F.P.n)
    return kgsMS ((sd, (X, Y)), M)
  sampleCoins := ProbComp.uniform F.Th
  encDet pk m θ := encMS (F.code α e) (F.prgEnc xofBytes) θ pk m
  dec sk c := Gamgee.CPA.dec (F.code α e) sk c
/-- **The salted joint-hash KEM of a member** (as `CCA.gamgeeKEM`). -/
noncomputable def kem (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult)
    (xofBytes : F.Th → F.EncBytes) (hek : F.PKs → F.Sd) :
    JointKEM F.PK F.SK F.Msg F.Th F.CT F.Sd F.Salt F.Sd F.Salt F.Sd where
  toScheme :=
    { pke := F.pke α e xofBytes
      sampleKey := ProbComp.uniform F.Sd
      jointPrefix := fun pk => hek (pk.1, pk.2.2)
      rejectionPrefix := fun pk => hek (pk.1, pk.2.2)
      rejectionSecret := fun _ => default }
  sampleMsg := ProbComp.uniform F.Msg
  sampleSalt := ProbComp.uniform F.Salt
  sampleSigma := ProbComp.uniform F.Salt
/-- **The encryption sampler is `ε`-close to ideal randomness**: for every test `D`, uniform bytes
through `sampEnc` and `randd` differ by at most `ε`. Used by the chosen-plaintext side of the
CCA/QCCA layers (gamgee128: `ε = 2^-98`). -/
def EncClose (ε : ℝ) : Prop :=
  ∀ D : Rand F.P → Bool,
    |pr ((unif F.EncBytes).bind fun b => PMF.pure (D (F.sampEnc b))) -
      pr ((randd F.P).bind fun r => PMF.pure (D r))| ≤ ε
end FamSpec
end Gamgee.Fam
end
section
open scoped ENNReal
namespace Gamgee.Fam
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM)
open Gamgee.CPA (KeyRows Rand Mat Vec randd pr)
open Gamgee.FO (Word PKms kgsMS encMS)
open Gamgee.HQCRelation (unif)
/-- **The randomness model of one encryption**: a uniform `R`, read as encryption bytes by
`toBytes`. -/
structure CoinSpec (F : FamSpec) where
  /-- The type of one encryption's coins. -/
  R : Type
  [instFintype : Fintype R]
  [instDecEq : DecidableEq R]
  [instNonempty : Nonempty R]
  [instAddCommGroup : AddCommGroup R]
  /-- The encryption bytes of a coin. -/
  toBytes : R → F.EncBytes
attribute [instance] CoinSpec.instFintype CoinSpec.instDecEq CoinSpec.instNonempty
  CoinSpec.instAddCommGroup
namespace FamSpec
variable (F : FamSpec)
/-- **The specified scheme's model**: the seed `theta` read by the expander `xofBytes`. -/
abbrev seedCoins (xofBytes : F.Th → F.EncBytes) : CoinSpec F := ⟨F.Th, xofBytes⟩
/-- **The merged-hash model**: uniform encryption bytes read by the identity. -/
abbrev byteCoins : CoinSpec F := ⟨F.EncBytes, id⟩
/-- **The theta-PKE of a member with coins from `C`** (`F.pke` with `uniform F.Th` replaced by
`uniform C.R` and `prgEnc xofBytes` by `sampEnc ∘ C.toBytes`). -/
noncomputable def pkeC (C : CoinSpec F) (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) :
    ExplicitCoinPKE F.PK F.SK F.Msg C.R F.CT where
  keyGen := do
    let sd ← ProbComp.uniform F.Sd
    let X ← ProbComp.uniform (KeyRows F.P)
    let Y ← ProbComp.uniform (KeyRows F.P)
    let M ← ProbComp.uniform (Mat F.P.n)
    return kgsMS ((sd, (X, Y)), M)
  sampleCoins := ProbComp.uniform C.R
  encDet pk m r := encMS (F.code α e) (fun r => F.sampEnc (C.toBytes r)) r pk m
  dec sk c := Gamgee.CPA.dec (F.code α e) sk c
/-- **The salted joint-hash KEM of a member with coins from `C`** (`F.kem` with `F.pkeC C`). -/
noncomputable def kemC (C : CoinSpec F) (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult)
    (hek : F.PKs → F.Sd) :
    JointKEM F.PK F.SK F.Msg C.R F.CT F.Sd F.Salt F.Sd F.Salt F.Sd where
  toScheme :=
    { pke := F.pkeC C α e
      sampleKey := ProbComp.uniform F.Sd
      jointPrefix := fun pk => hek (pk.1, pk.2.2)
      rejectionPrefix := fun pk => hek (pk.1, pk.2.2)
      rejectionSecret := fun _ => default }
  sampleMsg := ProbComp.uniform F.Msg
  sampleSalt := ProbComp.uniform F.Salt
  sampleSigma := ProbComp.uniform F.Salt
end FamSpec
namespace CoinSpec
variable {F : FamSpec}
/-- **The coin advantage** of a test `D` on encryption bytes: `toBytes` of uniform coins against
uniform bytes. -/
noncomputable def adv (C : CoinSpec F) (D : F.EncBytes → PMF Bool) : ℝ :=
  |pr ((unif C.R).bind fun r => D (C.toBytes r)) - pr ((unif F.EncBytes).bind D)|
end CoinSpec
end Gamgee.Fam
end
section
open Finset Matrix
namespace Gamgee.DFR.Asym
open Gamgee.Decoding Gamgee.ReedMuller Gamgee.DFR
variable (P : GParams)
/-- The family's bound: `2^(-w/11)` for `r ≥ 8`, `2^(-w/33)` otherwise (used for `r ≥ 2`). -/
noncomputable def famBound (r : ℕ) : ℝ :=
  if 8 ≤ r then (2 : ℝ) ^ (-((famParams r).w : ℝ) / 11) else (2 : ℝ) ^ (-((famParams r).w : ℝ) / 33)
/-- **The target** at index `r`: (A) for every fixed array of
encryption supports, `Pr_K[GBAD] ≤ famBound r`; (B) `Pr_K[some message fails] ≤ famBound r`;
(C) the HHK quantity in the ideal model (exact uniform sampling, mathematical decryption; not
`DeltaCorrect` of a scheme object), `E_K[max_msg Pr_β[msg fails]] ≤ famBound r`. All for every
finite field `S` of characteristic 2, every generator `α` with `α ≠ 0` and `α^i` distinct for
`i < n1`, and every symbol
bijection `e` and public matrix `M` chosen as functions of the key. -/
def FamilyTarget (r : ℕ) : Prop :=
  ∀ (S : Type) [Field S] [Fintype S] [DecidableEq S] [CharP S 2] (α : S), α ≠ 0 →
    (∀ i j : ℕ, i < (famParams r).n1 → j < (famParams r).n1 → α ^ i = α ^ j → i = j) →
    (∀ β : Fin (famParams r).n1 → Blk (famParams r).toSpace,
      prob (fun K : Key (famParams r).toSpace =>
        GBAD (famParams r) (((famParams r).n1 - (famParams r).k) / 2) (K, β)) ≤ famBound r) ∧
    (∀ (e : Key (famParams r).toSpace → S ≃ code (famParams r).m (famParams r).mult)
        (M : Key (famParams r).toSpace → Matrix (Fin (famParams r).n) (Fin (famParams r).n) (ZMod 2))
        (β : Fin (famParams r).n1 → Blk (famParams r).toSpace),
      prob (fun K : Key (famParams r).toSpace =>
        ∃ msg : Fin (famParams r).k → S, GFAIL (famParams r) α (e K) (M K) msg (K, β)) ≤
        famBound r) ∧
    (∀ (e : Key (famParams r).toSpace → S ≃ code (famParams r).m (famParams r).mult)
        (M : Key (famParams r).toSpace → Matrix (Fin (famParams r).n) (Fin (famParams r).n) (ZMod 2)),
      avg (fun K : Key (famParams r).toSpace => Finset.univ.sup' Finset.univ_nonempty
          fun msg : Fin (famParams r).k → S =>
            prob fun β : Fin (famParams r).n1 → Blk (famParams r).toSpace =>
              GFAIL (famParams r) α (e K) (M K) msg (K, β)) ≤ famBound r)
end Gamgee.DFR.Asym
end
section
open Finset
namespace Gamgee.DFR.Asym
open Gamgee.ReedMuller Gamgee.DFR
theorem famParams_w_le (r : ℕ) : (famParams r).w ≤ (famParams r).n := by
  show 66 * r ≤ 24704 * r ^ 2
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h; simp
  · nlinarith
end Gamgee.DFR.Asym
end
section
namespace Gamgee.Fam
open Gamgee.CPA (Params Rand pr randd)
open Gamgee.DFR.Asym (GParams)
open Gamgee.HQCRelation (unif)
open Gamgee.Sampler (Words randW)
/-- Little-endian value of `L` bytes: byte `l` has weight `256^l`. -/
def leW (L : ℕ) (f : Fin L → Fin 256) : Fin (2 ^ (8 * L)) :=
  ⟨Nat.ofDigits 256 (List.ofFn fun l => (f l : ℕ)), by
    have h := Nat.ofDigits_lt_base_pow_length (b := 256) (l := List.ofFn fun l => (f l : ℕ))
      (by norm_num) (by
        intro x hx
        rw [List.mem_ofFn] at hx
        obtain ⟨l, rfl⟩ := hx
        exact (f l).2)
    rw [List.length_ofFn] at h
    have h2 : (256 : ℕ) ^ L = 2 ^ (8 * L) := by rw [pow_mul]; norm_num
    omega⟩
/-- One encryption's bytes at word length `L`. -/
abbrev BytesW (P : Params) (L : ℕ) := Fin (2 * P.b * P.wr * L) → Fin 256
/-- One encryption's word inputs: the `b` word vectors of `R1`, then those of `R2`. -/
abbrev WordsW (P : Params) (L : ℕ) :=
  (Fin P.b → Words (8 * L) P.wr) × (Fin P.b → Words (8 * L) P.wr)
/-- Byte position of byte `l` of word `i` of the support drawn in step `s` of column `j`. -/
def byteIdxW (P : Params) (L : ℕ) (s : Fin 2) (j : Fin P.b) (i : Fin P.wr) (l : Fin L) :
    Fin (2 * P.b * P.wr * L) :=
  ⟨((2 * j.val + s.val) * P.wr + i.val) * L + l.val, by
    have hj := j.2
    have hi := i.2
    have hs := s.2
    have hl := l.2
    have h1 : 2 * j.val + s.val < 2 * P.b := by omega
    have h2 : (2 * j.val + s.val) * P.wr + i.val < 2 * P.b * P.wr := by
      have : (2 * j.val + s.val + 1) * P.wr ≤ 2 * P.b * P.wr := Nat.mul_le_mul_right _ h1
      nlinarith
    have : ((2 * j.val + s.val) * P.wr + i.val + 1) * L ≤ 2 * P.b * P.wr * L :=
      Nat.mul_le_mul_right _ h2
    nlinarith⟩
/-- The parser: bytes to word vectors, `R1` words from the second support of each column, `R2`
words from the first. -/
def parseW (P : Params) (L : ℕ) (bytes : BytesW P L) : WordsW P L :=
  (fun j i => leW L fun l => bytes (byteIdxW P L 1 j i l),
   fun j i => leW L fun l => bytes (byteIdxW P L 0 j i l))
/-- **SampleEncrypt_d on one encryption's bytes** (`d = 8 L`). -/
def sampleEncW (P : Params) (L : ℕ) (bytes : BytesW P L) : Rand P :=
  randW P (8 * L) (parseW P L bytes)
/-- **The member with the real sampler at word length `L` bytes.** -/
def mkSpec (G : GParams) (hw : G.w ≤ G.n) (hwr : G.wr ≤ G.n) (S : Type) [Field S] [Fintype S]
    [DecidableEq S] [CharP S 2] (MsgSym : Type) [Fintype MsgSym] [DecidableEq MsgSym] (embed : MsgSym → S)
    (unembed : S → MsgSym) (h : ∀ x, unembed (embed x) = x) (sdBits thetaBits saltBits L : ℕ) :
    FamSpec where
  G := G
  hw := hw
  hwr := hwr
  S := S
  MsgSym := MsgSym
  embed := embed
  unembed := unembed
  unembed_embed := h
  sdBits := sdBits
  thetaBits := thetaBits
  saltBits := saltBits
  encBytes := 2 * (G.n1 * G.c) * G.wr * L
  sampEnc := sampleEncW ⟨G.n, G.w, G.wr, G.a, G.n1 * G.c, hw, hwr⟩ L
end Gamgee.Fam
end
section
namespace Gamgee.Fam
open Gamgee.CPA (Params)
open Gamgee.DFR.Asym (GParams famParams famParams_w_le)
/-- The word width in bits, `d(r) = 64 (r + 1)` (`8 (r + 1)` bytes per word). -/
def famWidth (r : ℕ) : ℕ := 8 * (8 * (r + 1))
end Gamgee.Fam
end
section
namespace Gamgee.Fam
open Gamgee.CPA (P128 Pos128 Msg128 layout128 code128 KeyRows)
open Gamgee.DFR (gamgee128)
open Gamgee.DFR.Asym (GParams toG famParams famParams_w_le
  famBound)
/-- **The gamgee128 member.** -/
noncomputable def spec128 : FamSpec :=
  mkSpec (toG gamgee128) P128.hw P128.hwr Concrete.GF256 Concrete.GF256 id id (fun _ => rfl)
    256 256 128 16
/-- **The family members** at `famParams r`. -/
noncomputable def specE (r : ℕ) (S : Type) [Field S] [Fintype S] [DecidableEq S] [CharP S 2]
    (MsgSym : Type) [Fintype MsgSym] [DecidableEq MsgSym] (embed : MsgSym → S)
    (unembed : S → MsgSym) (h : ∀ x, unembed (embed x) = x) : FamSpec :=
  mkSpec (famParams r) (famParams_w_le r) (famParams_w_le r) S MsgSym embed unembed h
    (256 * r) (256 * r) (128 * r) (8 * (r + 1))
end Gamgee.Fam
end
section
open scoped ENNReal
namespace Gamgee.Fam
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM rejectionCost
 )
open Gamgee.CPA (KeyRows Rand Mat Vec pr)
open Gamgee.FO (Word PKms kgsMS encMS)
open Gamgee.HQCRelation (unif)
open Gamgee.CCA (onFst onSnd)
namespace FamSpec
variable (F : FamSpec)
/-- Decidable equality of the rejection inputs is classical. -/
noncomputable instance gameDecEqRejectionInput :
    DecidableEq (RejectionInput F.Sd F.Salt F.CT F.Salt) :=
  Classical.decEq _
/-- **The hash-expander advantage** of a distinguisher `D` on one encryption's bytes:
`|Pr[D(xofBytes θ)] - Pr[D(uniform bytes)]|` for uniform `θ` (as `CCA.xofAdv`). -/
noncomputable def xofAdv (xofBytes : F.Th → F.EncBytes) (D : F.EncBytes → PMF Bool) : ℝ :=
  |pr ((unif F.Th).bind fun θ => D (xofBytes θ)) - pr ((unif F.EncBytes).bind D)|
/-- **The key-expander advantage** of a distinguisher `D` on key material:
`|Pr[D(xofS dk)] - Pr[D(uniform key material)]|` for uniform `dk` (as `CCA.prgKAdv`). At the
specified chain `realXofS` it is at most three PRG terms and the key sampler's failure chance;
the sampler is exact up to running out of candidates (`keySampExact`). -/
noncomputable def prgKAdv (xofS : F.Sd → F.KeyMat) (D : F.KeyMat → PMF Bool) : ℝ :=
  |pr ((unif F.Sd).bind fun dk => D (xofS dk)) - pr ((unif F.KeyMat).bind D)|
/-- The salted queries `G`, `J`, decapsulation. -/
abbrev gameSQuery := Query F.Sd F.Msg F.Salt F.Sd F.Salt F.CT
/-- Their answers. -/
abbrev gameSResponse : F.gameSQuery → Type :=
  Response (JointPrefix := F.Sd) (M := F.Msg) (Salt := F.Salt) (RejectPrefix := F.Sd)
    (Sigma := F.Salt) (CT := F.CT) F.Sd F.Th
/-- RowXOF answers: a seed is answered by the whole matrix. -/
abbrev gameRowResponse : F.Sd → Type := fun _ => Mat F.P.n
/-- The attacker's interface: CSLib's salted queries plus RowXOF queries. -/
abbrev gameSeededSpec := OracleSpec.sum F.gameSResponse F.gameRowResponse
/-- The challenge the attacker sees: public key `(seed_ek, S)`, ciphertext, key. -/
abbrev gameChallenge := KEM.Challenge F.PKs (Ciphertext F.CT F.Salt) F.Sd
/-- **A seeded IND-CCA attacker** of the member `F` (as `CCA.SeededAdversary`): private coins
drawn first, then a terminating oracle program that sees the specified public key
`(seed_ek, S)`, the challenge ciphertext and the challenge key, and may query `G`, `J`,
decapsulation and RowXOF. -/
structure SeededAdversary where
  /-- Type of the private random tape. -/
  Coins : Type
  /-- Distribution of the tape. -/
  coins : ProbComp Coins
  /-- The program for a fixed tape and challenge. -/
  run : Coins → F.gameChallenge → OracleComp F.gameSeededSpec Bool
/-- Cost of a seeded query: one per `G` query, nothing else. -/
def gameJointCost : F.gameSQuery ⊕ F.Sd → ℕ
  | .inl q => Query.jointCost q
  | .inr _ => 0
/-- Cost of a seeded query: one per `J` query, nothing else. -/
def gameRejectionCost : F.gameSQuery ⊕ F.Sd → ℕ
  | .inl q => rejectionCost q
  | .inr _ => 0
/-- Cost of a seeded query: one per RowXOF query, nothing else. -/
def gameRowCost : F.gameSQuery ⊕ F.Sd → ℕ
  | .inl _ => 0
  | .inr _ => 1
/-- At most `qRO` queries to `G` on every challenge and every path. -/
def gameJointBounded (P : F.gameChallenge → OracleComp F.gameSeededSpec Bool) (qRO : ℕ) : Prop :=
  ∀ ch, OracleComp.IsCostBounded F.gameJointCost (P ch) qRO
/-- At most `qJ` queries to `J` on every challenge and every path. -/
def gameRejectionBounded (P : F.gameChallenge → OracleComp F.gameSeededSpec Bool) (qJ : ℕ) :
    Prop :=
  ∀ ch, OracleComp.IsCostBounded F.gameRejectionCost (P ch) qJ
/-- At most `qRow` RowXOF queries on every challenge and every path. -/
def gameRowBounded (P : F.gameChallenge → OracleComp F.gameSeededSpec Bool) (qRow : ℕ) : Prop :=
  ∀ ch, OracleComp.IsCostBounded F.gameRowCost (P ch) qRow
/-- The state of the seeded game: CSLib's salted caches and the lazy RowXOF table. -/
abbrev gameSState :=
  CacheState F.Sd F.Msg F.Salt F.Sd F.Salt F.CT F.Sd F.Th × List (F.Sd × Mat F.P.n)
/-- Lazy RowXOF: a seed asked before gets its matrix back; a new seed gets a uniform matrix. -/
noncomputable def gameLazyRow (s : F.Sd) :
    StateT (List (F.Sd × Mat F.P.n)) PMF (Mat F.P.n) :=
  fun T =>
    match T.lookup s with
    | some M => PMF.pure (M, T)
    | none => (unif (Mat F.P.n)).map fun M => (M, (s, M) :: T)
section Game
variable (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (xofBytes : F.Th → F.EncBytes)
  (hek : F.PKs → F.Sd)
/-- **The oracles of the real game** (as `CCA.seededHandler`): lazy `G`, lazy `J`, decapsulation
with implicit rejection (the generic layer's `romHandler` at `pk = (seed_ek, M, S)`, `sk = Y`),
and lazy RowXOF. -/
noncomputable def gameSeededHandler (pk : F.PK) (sk : F.SK) (σ : F.Salt)
    (cStar : Ciphertext F.CT F.Salt) :
    (q : F.gameSQuery ⊕ F.Sd) → StateT F.gameSState PMF (F.gameSeededSpec q) :=
  OracleComp.sumHandler (fun q => onFst ((F.kem α e xofBytes hek).romHandler pk sk σ cStar q))
    (fun s => onSnd (F.gameLazyRow s))
/-- **One run of the real IND-CCA game** of the member (as `CCA.seededRun`), with key material
`x = ((seed_ek, (X, Y)), sigma)`, attacker tape `ω` and challenge bit `b` (`false`: real key):
RowXOF at `seed_ek` gives `M`, the public key is `(seed_ek, S)` with `S = X + Y M`;
encapsulation draws `m*`, `salt*`, asks `G(H(ek), m*, salt*) = (K, theta)` and encrypts with
randomness `sampEnc (xofBytes theta)`; the attacker gets `((seed_ek, S), (c*, salt*), K or a
uniform key)` and the oracles from the state left by those two queries. -/
noncomputable def seededRun (A : F.SeededAdversary) (ω : A.Coins) (x : F.KeyMat) (b : Bool) :
    PMF Bool :=
  let S := F.kem α e xofBytes hek
  (F.gameLazyRow x.1.1 []).bind fun zM =>
    let keys := kgsMS ((x.1.1, x.1.2), zM.1)
    (ProbComp.eval S.sampleMsg).bind fun mStar =>
    (ProbComp.eval S.sampleSalt).bind fun saltStar =>
    ((S.lazyJoint (S.toScheme.jointInput keys.1 mStar saltStar)).run {}).bind fun z =>
    (ProbComp.eval S.toScheme.sampleKey).bind fun kRand =>
      let cStar : Ciphertext F.CT F.Salt :=
        ⟨S.toScheme.pke.encDet keys.1 mStar z.1.coins, saltStar⟩
      ((OracleComp.interpret (F.gameSeededHandler α e xofBytes hek keys.1 keys.2 x.2 cStar)
        (A.run ω ⟨(keys.1.1, keys.1.2.2), cStar, if b then kRand else z.1.key⟩)).run
          (z.2, zM.2)).map Prod.fst
/-- **The hidden-bit game with given key material** (as `CCA.seededGameWith`): uniform bit `b`,
the attacker's tape, one run; wins when the guess equals `b`. -/
noncomputable def gameSeededGameWith (A : F.SeededAdversary) (x : F.KeyMat) : PMF Bool :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b =>
    ((ProbComp.eval A.coins).bind fun ω => F.seededRun α e xofBytes hek A ω x b).map (· == b)
/-- **The real IND-CCA game of the member** (as `CCA.seededGuessGame`): uniform `seed_kem`, key
material `xofS seed_kem`. -/
noncomputable def seededGuessGame (xofS : F.Sd → F.KeyMat) (A : F.SeededAdversary) : PMF Bool :=
  (unif F.Sd).bind fun dk => F.gameSeededGameWith α e xofBytes hek A (xofS dk)
end Game
/-- **RowXOF answer of `Prog`** (as `CCA.progRow`) for tape `T` of `qRow` matrices, challenge
seed `seedEk` and published matrix `M`, at seed `s` with state `L` (the pairs answered from the
tape, newest first): `M` at `seedEk`; a repeated seed gets its matrix again; a new seed gets the
next tape entry (the zero matrix once all `qRow` entries are used, which an attacker with at most
`qRow` RowXOF queries never reaches). -/
def gameProgRow (qRow : ℕ) (T : Fin qRow → Mat F.P.n) (seedEk : F.Sd) (M : Mat F.P.n) (s : F.Sd)
    (L : List (F.Sd × Mat F.P.n)) : Mat F.P.n × List (F.Sd × Mat F.P.n) :=
  if s = seedEk then (M, L)
  else
    match L.lookup s with
    | some N => (N, L)
    | none =>
      let N := if h : L.length < qRow then T ⟨L.length, h⟩ else 0
      (N, (s, N) :: L)
/-- **The programming attacker** for the member (as `CCA.Prog`): an attacker on the published-matrix
KEM. Its tape is `A`'s tape and `qRow` uniform matrices; it hands `A` the key `(seed_ek, S)`,
passes `G`, `J` and decapsulation queries through, and answers RowXOF with `gameProgRow`. -/
noncomputable def Prog (qRow : ℕ) (A : F.SeededAdversary) :
    RandomizedAdversary F.PK F.Sd F.Msg F.Salt F.Sd F.Salt F.CT F.Sd F.Th where
  Coins := A.Coins × (Fin qRow → Mat F.P.n)
  coins := do
    let ω ← A.coins
    let T ← ProbComp.uniform (Fin qRow → Mat F.P.n)
    return (ω, T)
  run ωT ch :=
    (OracleComp.interpret
      (OracleComp.sumHandler (m := StateT (List (F.Sd × Mat F.P.n)) (OracleComp F.gameSResponse))
        (fun q => StateT.lift (OracleComp.query q))
        (fun s => modifyGet (F.gameProgRow qRow ωT.2 ch.pk.1 ch.pk.2.1 s)))
      (A.run ωT.1 ⟨(ch.pk.1, ch.pk.2.2), ch.ct, ch.key⟩)).run' []
/-- A CSLib two-stage IND-CPA attacker as a `Gamgee.FO` IND-CPA attacker (as
`CCA.toCpaAttacker`). -/
noncomputable def gameToCpaAttacker {σ : Type}
    (B : TwoStage F.PK (MessagePair F.Msg) F.CT Bool σ) :
    Gamgee.FO.CpaAttacker F.P F.Pos F.Msg F.Sd σ where
  choose pk := (ProbComp.eval (B.choose pk)).map fun p => (p.1.msg₀, p.1.msg₁, p.2)
  guess s c := ProbComp.eval (B.guess s c)
section Reductions
variable (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (xofBytes : F.Th → F.EncBytes)
  (hek : F.PKs → F.Sd)
/-- **The IND-CPA attacker of the final theorem** (as `CCA.cpaB`): the generic layer's
`owCpaReduction` run on `F.Prog qRow A`, as a `Gamgee.FO` attacker. A fixed construction from `A`
and the public data. -/
noncomputable def cpaB (qRow : ℕ) (A : F.SeededAdversary) :
    Gamgee.FO.CpaAttacker F.P F.Pos F.Msg F.Sd (F.PK × F.Msg) :=
  F.gameToCpaAttacker ((F.kem α e xofBytes hek).owCpaReduction (F.Prog qRow A))
/-- **The hash-expander distinguisher of the IND-CPA side** for any IND-CPA attacker `B` (as
`CCA.DCpaOf`): sample the encryption randomness from the bytes, then run the IND-CPA game of `B`
with it. -/
noncomputable def gameDCpaOf {σ : Type} (B : Gamgee.FO.CpaAttacker F.P F.Pos F.Msg F.Sd σ) :
    F.EncBytes → PMF Bool :=
  fun bytes => Gamgee.FO.DE F.Sd (F.code α e) B (F.sampEnc bytes)
/-- The IND-CPA-side distinguisher of the final theorem: `gameDCpaOf (cpaB qRow A)` (as
`CCA.DCpa`). -/
noncomputable def DCpa (qRow : ℕ) (A : F.SeededAdversary) : F.EncBytes → PMF Bool :=
  F.gameDCpaOf α e (F.cpaB α e xofBytes hek qRow A)
end Reductions
open Classical in
/-- **The hash-expander distinguisher of the correctness side** (as `CCA.DBad`): draw `X`, `Y`
uniform, sample the encryption randomness from the bytes, output whether the noise has more than
`delta = (n1 - k)/2` bad blocks (`Asym.GBAD` through `F.toΩ`). It depends on nothing else. The
family's failure bound does not need it (the family's correctness property holds for every fixed
encryption array). It enters only the gamgee128 failure term `xofAdv xofBytes DBad + 2^-133.7`. -/
noncomputable def DBad : F.EncBytes → PMF Bool :=
  fun bytes => (unif (KeyRows F.P)).bind fun X => (unif (KeyRows F.P)).bind fun Y =>
    PMF.pure (decide (DFR.Asym.GBAD F.G ((F.G.n1 - F.G.k) / 2)
      (F.toΩ ((X, Y), F.sampEnc bytes))))
end FamSpec
section Agree
variable (α : Concrete.GF256) (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult)
  (xofBytes : CCA.Sd → CCA.EncBytes) (hek : CCA.PKs → CCA.Sd)
end Agree
end Gamgee.Fam
end
section
open scoped ENNReal
namespace Gamgee.Fam
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM
 )
open Gamgee.CPA (KeyRows Rand Mat Vec pr advK1 advC1 BKH BK BCH BC)
open Gamgee.FO (SP DE)
open Gamgee.DFR.Asym (famParams famBound)
namespace FamSpec
variable (F : FamSpec)
end FamSpec
/-- **The bound at one member with the family's failure term**: the member's IND-CCA bound with the
sampler bound `εE` and `δ = famBound r` substituted, for every Reed-Solomon generator `α ≠ 0` whose
powers below `n1` are distinct. -/
def CcaMemberBound (F : FamSpec) (r : ℕ) (εE : ℝ) : Prop :=
  ∀ (α : F.S), α ≠ 0 → (∀ i j : ℕ, i < F.G.n1 → j < F.G.n1 → α ^ i = α ^ j → i = j) →
    ∀ (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (xofS : F.Sd → F.KeyMat)
      (hek : F.PKs → F.Sd) (xofBytes : F.Th → F.EncBytes)
      (A : F.SeededAdversary) (qRO qJ qRow : ℕ),
      (∀ ω, F.gameJointBounded (A.run ω) qRO) → (∀ ω, F.gameRejectionBounded (A.run ω) qJ) →
      (∀ ω, F.gameRowBounded (A.run ω) qRow) →
      ∀ (epsK epsC : ℝ),
        (∀ i < F.P.a,
          advK1 F.P (BKH (BK (F.code α e) (SP (F.cpaB α e xofBytes hek qRow A))) i) ≤ epsK) →
        (∀ j < F.P.b,
          advC1 F.P (BCH (BC (F.code α e) (SP (F.cpaB α e xofBytes hek qRow A))) j) ≤ epsC) →
          |pr (F.seededGuessGame α e xofBytes hek xofS A) - 1 / 2| ≤
            F.prgKAdv xofS (F.gameSeededGameWith α e xofBytes hek A)
            + 2 * (F.xofAdv xofBytes (F.DCpa α e xofBytes hek qRow A) + εE)
            + 2 * (F.P.a * epsK + F.P.b * epsC)
            + qJ / 2 ^ F.saltBits + qRO / Fintype.card F.Msg
            + qRO * famBound r
/-- **IND-CCA security of every Gamgee family member at index `r`** (`r ≥ 2`), concrete bound:
for every member `F` with failure-model parameters `F.G = famParams r` (any symbol field, any
message symbols, any seed and salt lengths, any encryption sampler) and every bound `εE` that its
encryption sampler meets (`F.EncClose εE`), `CcaMemberBound F r εE` holds:

```
|Pr[A wins] - 1/2| ≤ prgKAdv + 2 (xofAdv (DCpa qRow A) + εE)
                   + 2 (a epsK + b epsC) + qJ / 2^saltBits + qRO / |Msg| + qRO famBound r
```

with `a = ⌈2^(m+1)/3⌉` key rows and `b = 90 r` ciphertext columns (`famParams r`),
`famBound r = 2^-6r` for `r ≥ 8` and `2^-2r` for `2 ≤ r < 8`. For the standard members `specE r`,
`εE = 2^-(60 r + 38)` and `saltBits = 128 r`.

**Useful range:** informative from `r = 8` for fewer than about `2^(6r - 1)` queries to `G`
(`qRO famBound r < 1/2`). The family members at `r = 2` to `7` are
covered with the weaker failure term. The decision-decoding terms `epsK`, `epsC` are about the
explicit decision distinguishers built from `cpaB qRow A`, not about all efficient decoders. -/
def GamgeeFamCca (r : ℕ) : Prop :=
  2 ≤ r → ∀ F : FamSpec, F.G = famParams r → ∀ εE : ℝ, F.EncClose εE → CcaMemberBound F r εE
end Gamgee.Fam
end
section
open scoped ENNReal
namespace Gamgee.Quantum
open Gamgee.CPA
/-- The bit that is `true` with probability `p ≤ 1`. -/
noncomputable def bern (p : ℝ≥0∞) (h : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => cond b p (1 - p)) (by
    rw [Fintype.sum_bool]; exact add_tsub_cancel_of_le h)
section TwoStage
variable {P : Params} {Pos Msg : Type} [Fintype Msg]
variable (P Pos Msg) in
/-- **Born-rule weights of a two-stage attacker.** `w pk mm c b` is the probability that stage 1,
on public key `pk`, outputs the message pair `mm` and stage 2, then run on ciphertext `c`,
outputs `b`. Quantum mechanics gives `w pk mm c b = tr(E_c^b ρ̃_{pk,mm})`, which satisfies:

* `noSignal`: the stage-1 marginal `w pk mm c true + w pk mm c false` does not depend on `c`;
* `total`: the stage-1 marginals sum to one. -/
structure TwoStageWeights where
  /-- `w pk mm c b`: joint probability of stage-1 output `mm` and stage-2 output `b` on `c`. -/
  w : PK P → Msg × Msg → CT P Pos → Bool → ℝ≥0∞
  /-- Stage 1 ends before the ciphertext is chosen. -/
  noSignal : ∀ pk mm c c', w pk mm c true + w pk mm c false = w pk mm c' true + w pk mm c' false
  /-- The stage-1 outcomes have total probability one. -/
  total : ∀ pk c, ∑ mm, (w pk mm c true + w pk mm c false) = 1
variable (W : TwoStageWeights P Pos Msg)
/-- A reference ciphertext (any one: by `noSignal` the marginal does not depend on it). -/
def c₀ : CT P Pos := (0, 0)
/-- `Pr[stage 1 outputs mm]`. -/
noncomputable def marg (pk : PK P) (mm : Msg × Msg) : ℝ≥0∞ :=
  W.w pk mm c₀ true + W.w pk mm c₀ false
theorem marg_eq (pk : PK P) (mm : Msg × Msg) (c : CT P Pos) :
    marg W pk mm = W.w pk mm c true + W.w pk mm c false :=
  W.noSignal pk mm c₀ c
theorem sum_marg (pk : PK P) : ∑ mm, marg W pk mm = 1 := W.total pk c₀
/-- Stage 1's output distribution. -/
noncomputable def first (pk : PK P) : PMF (Msg × Msg) :=
  PMF.ofFintype (marg W pk) (sum_marg W pk)
/-- `Pr[stage 2 outputs true on c | stage 1 output mm]` (zero if `mm` has probability zero). -/
noncomputable def acc (pk : PK P) (mm : Msg × Msg) (c : CT P Pos) : ℝ≥0∞ :=
  W.w pk mm c true / marg W pk mm
theorem acc_le_one (pk : PK P) (mm : Msg × Msg) (c : CT P Pos) : acc W pk mm c ≤ 1 := by
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul, marg_eq W pk mm c]
  exact le_self_add
variable (P Pos) in
/-- The state of the classical shadow: an acceptance function on ciphertexts. -/
def Shadow : Type := {f : CT P Pos → ℝ≥0∞ // ∀ c, f c ≤ 1}
/-- **The classical shadow of a two-stage attacker.** Stage 1 draws `mm` with the attacker's
stage-1 distribution and keeps the function `c ↦ Pr[stage 2 outputs true on c | mm]`; stage 2
outputs a bit with that probability. -/
noncomputable def shadow : Adversary P Pos Msg (Shadow P Pos) where
  choose pk := (first W pk).bind fun mm => PMF.pure (mm.1, mm.2, ⟨acc W pk mm, acc_le_one W pk mm⟩)
  guess f c := bern (f.1 c) (f.2 c)
/-- The IND-CPA challenger after stage 1: a fair bit and an encryption of the chosen message. -/
noncomputable def chalCPA (C : Code Pos Msg P.a P.b) (pk : PK P) (mm : Msg × Msg) :
    PMF (Bool × CT P Pos) :=
  coin.bind fun bit => (encP C pk (if bit then mm.2 else mm.1)).bind fun c => PMF.pure (bit, c)
/-- **Born-rule win probability of a quantum IND-CPA attacker** with weights `W`:
`E_keys ∑_mm ∑_(bit, c) Pr[challenger draws (bit, c)] · w pk mm c bit`. -/
noncomputable def qCPAWin (C : Code Pos Msg P.a P.b) : ℝ≥0∞ :=
  ∑' ks : PK P × SK P, kg P ks *
    ∑ mm : Msg × Msg, ∑' x : Bool × CT P Pos, chalCPA C ks.1 mm x * W.w ks.1 mm x.2 x.1
end TwoStage
end Gamgee.Quantum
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
/-- The deterministic (`0` coins) key-side distinguisher that answers from the table `T`. -/
def tableK {n : ℕ} (T : Gamgee.S2D.Mat n × Gamgee.S2D.Vec n → Bool) : Dist n 0 :=
  fun _ M s => T (M, s)
/-- The deterministic ciphertext-side distinguisher that answers from the table `T`. -/
def tableC {n a : ℕ} (T : Gamgee.S2D.Mat n × MatS n a × Gamgee.S2D.Vec n × Col a → Bool) :
    DistC n a 0 :=
  fun _ M S u g => T (M, S, u, g)
/-- The distinct inputs on which the key-side decoder calls its distinguisher. -/
def callSetK {n l : ℕ} (M : Gamgee.S2D.Mat n) (S : Gamgee.S2D.Vec n) (s : Fin l → Query n 0) :
    Finset (Gamgee.S2D.Mat n × Gamgee.S2D.Vec n) :=
  Finset.univ.image fun k : CallIdx n l => ((callInput M S s k).2.1, (callInput M S s k).2.2)
/-- The distinct inputs on which the ciphertext-side decoder calls its distinguisher. -/
def callSetC {n a l : ℕ} (M : Gamgee.S2D.Mat n) (S : MatS n a) (U : Gamgee.S2D.Vec n)
    (G : Col a) (s : Fin l → QueryC n a 0) :
    Finset (Gamgee.S2D.Mat n × MatS n a × Gamgee.S2D.Vec n × Col a) :=
  Finset.univ.image fun k : CallIdx n l =>
    ((callInputC M S U G s k).2.1, (callInputC M S U G s k).2.2.1,
      (callInputC M S U G s k).2.2.2.1, (callInputC M S U G s k).2.2.2.2)
/-- **The cached decoder on one instance and one choice of masks** (key side): one fresh run of
the quantum distinguisher per distinct call input, answer `b x` with probability
`acc x` / `1 - acc x`; the probability that `Dec` then outputs a valid solution. -/
noncomputable def lazyWinK (w l : ℕ) {n : ℕ} (acc : Gamgee.S2D.Mat n × Gamgee.S2D.Vec n → ℝ)
    (M : Gamgee.S2D.Mat n) (S : Gamgee.S2D.Vec n) (s : Fin l → Query n 0) : ℝ :=
  ∑ b : (callSetK M S s) → Bool, (∏ x, if b x then acc x.1 else 1 - acc x.1) *
    ind (IsSolution w M S
      (Dec (tableK fun y => if h : y ∈ callSetK M S s then b ⟨y, h⟩ else false) w l M S s))
open scoped Classical in
/-- **The cached decoder on one instance and one choice of masks** (ciphertext side). -/
noncomputable def lazyWinC (w l : ℕ) {n a : ℕ}
    (acc : Gamgee.S2D.Mat n × MatS n a × Gamgee.S2D.Vec n × Col a → ℝ) (M : Gamgee.S2D.Mat n)
    (S : MatS n a) (U : Gamgee.S2D.Vec n) (G : Col a) (s : Fin l → QueryC n a 0) : ℝ :=
  ∑ b : (callSetC M S U G s) → Bool, (∏ x, if b x then acc x.1 else 1 - acc x.1) *
    ind (IsSolutionC w M S U G
      (DecC (tableC fun y => if h : y ∈ callSetC M S U G s then b ⟨y, h⟩ else false) w l M S U G
        s))
/-- Success probability of the cached key-side decoder: `M` uniform, `(x, y)` uniform weight `w`,
masks uniform, answers from fresh runs. -/
noncomputable def qDecWinLazy (w : ℕ) {n : ℕ} (acc : Gamgee.S2D.Mat n × Gamgee.S2D.Vec n → ℝ)
    (l : ℕ) : ℝ :=
  avg fun M : Gamgee.S2D.Mat n => avg fun z : Secret (Fin n) w =>
    avg fun s : Fin l → Query n 0 => lazyWinK w l acc M (pubRow z M) s
/-- Success probability of the cached ciphertext-side decoder. -/
noncomputable def qDecWinLazyC (w : ℕ) {n a : ℕ}
    (acc : Gamgee.S2D.Mat n × MatS n a × Gamgee.S2D.Vec n × Col a → ℝ) (l : ℕ) : ℝ :=
  avg fun M : Gamgee.S2D.Mat n => avg fun S : MatS n a => avg fun z : Secret (Fin n) w =>
    avg fun s : Fin l → QueryC n a 0 => lazyWinC w l acc M S (pubU z M) (pubG z S) s
/-- **The random-choice cached key-side decoder**: index `i < k` and sign uniform, then the cached
decoder (`qDecWinLazy`) on `accs i` or on the flipped distinguisher `1 - accs i`. This is the
runnable object: it stores only the answers it receives. -/
noncomputable def qMixKLazy (w l k : ℕ) {n : ℕ}
    (accs : ℕ → Gamgee.S2D.Mat n × Gamgee.S2D.Vec n → ℝ) : ℝ :=
  (∑ i ∈ Finset.range k,
    (qDecWinLazy w (accs i) l + qDecWinLazy w (fun x => 1 - accs i x) l)) / (2 * k)
/-- **The random-choice cached ciphertext-side decoder** (`qDecWinLazyC`). -/
noncomputable def qMixCLazy (w l k : ℕ) {n a : ℕ}
    (accs : ℕ → Gamgee.S2D.Mat n × MatS n a × Gamgee.S2D.Vec n × Col a → ℝ) : ℝ :=
  (∑ j ∈ Finset.range k,
    (qDecWinLazyC w (accs j) l + qDecWinLazyC w (fun x => 1 - accs j x) l)) / (2 * k)
/-- The loss factor of the table average at slack `t`: `1 - 1 / (2^(n²) t²)` (Chebyshev). -/
noncomputable def tLoss (n : ℕ) (t : ℝ) : ℝ := 1 - 1 / (2 ^ (n * n) * t ^ 2)
section Sampled
variable {P : Params} {Pos Msg : Type}
/-- `BK` with the encryption randomness drawn by `SampleEncrypt_k` from `k`-bit words. -/
noncomputable def BKs (C : Code Pos Msg P.a P.b) {σ : Type} (A : Adversary P Pos Msg σ)
    (k : ℕ) : AdvK P :=
  fun M S => (A.choose (M, S)).bind fun t => coin.bind fun bit =>
    (Gamgee.HQCRelation.unif ((Fin P.b → Words k P.wr) × (Fin P.b → Words k P.wr))).bind
      fun u => (A.guess t.2.2 (enc C (randW P k u) (M, S) (if bit then t.2.1 else t.1))).bind
        fun b' => PMF.pure (decide (b' = bit))
/-- `BKH` with the key rows `X`, `Y` drawn by `SampleEncrypt_k` (`Gamgee.Join.keyW`). -/
noncomputable def BKHs (D : AdvK P) (k i : ℕ) : AdvK1 P :=
  fun M s => (Gamgee.HQCRelation.unif (Fin P.a → Vec P.n)).bind fun u =>
    (Gamgee.HQCRelation.unif ((Fin P.a → Words k P.w) × (Fin P.a → Words k P.w))).bind fun wv =>
      D M (fun j => if j.val < i then u j else if j.val = i then s
        else Gamgee.S M (rowsV (Gamgee.Join.keyW P k wv).1) (rowsV (Gamgee.Join.keyW P k wv).2) j)
/-- `BCH` with `(R1, R2)` drawn by `SampleEncrypt_k`. -/
noncomputable def BCHs (D : AdvC P) (k i : ℕ) : AdvC1 P :=
  fun M S u g => (Gamgee.HQCRelation.unif (Fin P.b → Vec P.n)).bind fun UU =>
    (Gamgee.HQCRelation.unif (Fin P.b → Fin P.a → ZMod 2)).bind fun GG =>
      (Gamgee.HQCRelation.unif ((Fin P.b → Words k P.wr) × (Fin P.b → Words k P.wr))).bind
        fun wv =>
          D M S (fun j => if j.val < i then UU j else if j.val = i then u
              else Gamgee.U M (rowsV (randW P k wv).1) (rowsV (randW P k wv).2) j)
            (fun i' j => if j.val < i then GG j i' else if j.val = i then g i'
              else mask S (rowsV (randW P k wv).2) i' j)
end Sampled
/-- Acceptance function of the `i`-th key-side quantum hybrid distinguisher of the quantum attacker
with weights `W`: the shadow's sampled hybrid (the Born-rule acceptance of the
quantum algorithm that draws the classical values and runs the attacker once). -/
noncomputable def qaccK (α : Concrete.GF256)
    (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult)
    (W : TwoStageWeights P128 Pos128 Msg128) (i : ℕ) :
    Gamgee.S2D.Mat P128.n × Gamgee.S2D.Vec P128.n → ℝ :=
  fun x => pr (BKHs (BKs (code128 α e) (shadow W) 128) 128 i x.1 x.2)
/-- Acceptance function of the `j`-th ciphertext-side quantum hybrid distinguisher. -/
noncomputable def qaccC (α : Concrete.GF256)
    (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult)
    (W : TwoStageWeights P128 Pos128 Msg128) (j : ℕ) :
    Gamgee.S2D.Mat P128.n × MatS P128.n P128.a × Gamgee.S2D.Vec P128.n × Col P128.a → ℝ :=
  fun x => pr (BCHs (BC (code128 α e) (shadow W)) 128 j x.1 (fun i => x.2.1 i) x.2.2.1 x.2.2.2)
/-- The loss factor at `gamgee128` with slack `t = 2^-n`. -/
noncomputable def qLoss128 : ℝ := tLoss P128.n (p0 P128.n)
set_option linter.constructorNameAsVariable false in
/-- **Target (`gamgee128`, direct form).** For every quantum passive attacker with Born-rule
weights `W` (no quantum advice), every `adv ≤ |Pr[win] - 1/2|` and `e0 > 0` with
`e0 + delta + 2^-24704 + 2^-95 ≤ adv / 176`: the random-choice cached key decoder (uniform
`i < 86` and sign, `l = lChoice 24704 e0`) recovers a key-row solution with probability at least
`(1 - 2^-24704) e0 / 4 · qLoss128 / 172`, or the random-choice cached ciphertext decoder
(`j < 90`, `l = lChoiceC 24704 e0`) recovers `(r1, r2)` with probability at least
`e0 / 4 · qLoss128 / 180`. (`2^-24704` is the Chebyshev slack `t`, `2^-95` the sampler.)

The decoders are the cached ones (`qMixKLazy`, `qMixCLazy`, through `lazyWinK`, `lazyWinC`): the
distinguisher is given as a description from which fresh runs are made, one fresh run from its
initial state per distinct call input, about `2n · 2^l` runs. For an attacker with quantum advice
this needs that many copies of the advice; the decoding-hardness reading of this statement covers
uniform attackers and attackers with classical advice only. -/
def Gamgee128QSearch : Prop :=
  ∀ (α : Concrete.GF256) (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult)
    (W : TwoStageWeights P128 Pos128 Msg128) (adv e0 : ℝ),
    adv ≤ |(qCPAWin W (code128 α e)).toReal - 1 / 2| → 0 < e0 →
    e0 + (p0 P128.n - p0 P128.n * p0 P128.n) + p0 P128.n + 1 / 2 ^ 95 ≤ adv / 176 →
    (1 - p0 P128.n) * e0 / 4 * qLoss128 / (2 * P128.a) ≤
        qMixKLazy P128.w (lChoice P128.n e0) P128.a (qaccK α e W) ∨
      e0 / 4 * qLoss128 / (2 * P128.b) ≤
        qMixCLazy P128.wr (lChoiceC P128.n e0) P128.b (qaccC α e W)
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
end Gamgee.Quantum
end
section
namespace Gamgee.Fam
open Gamgee.CPA (Params Code Adversary CPA pr)
open Gamgee.S2D (p0 lChoice lChoiceC)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC)
open Gamgee.Quantum (TwoStageWeights shadow qCPAWin qMixKLazy qMixCLazy BKHs BKs BCHs tLoss)
open Gamgee.DFR.Asym (famParams)
section
attribute [local irreducible] Gamgee.S2D.p0
end
/-- Acceptance function of the `i`-th key-side quantum hybrid distinguisher (as `Quantum.qaccK`). -/
noncomputable def searchQaccK (F : FamSpec) (k : ℕ) (α : F.S)
    (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (W : TwoStageWeights F.P F.Pos F.Msg) (i : ℕ) :
    Gamgee.S2D.Mat F.P.n × Gamgee.S2D.Vec F.P.n → ℝ :=
  fun x => pr (BKHs (BKs (F.code α e) (shadow W) k) k i x.1 x.2)
/-- Acceptance function of the `j`-th ciphertext-side quantum hybrid distinguisher. -/
noncomputable def searchQaccC (F : FamSpec) (k : ℕ) (α : F.S)
    (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (W : TwoStageWeights F.P F.Pos F.Msg) (j : ℕ) :
    Gamgee.S2D.Mat F.P.n × Gamgee.S2D.MatS F.P.n F.P.a × Gamgee.S2D.Vec F.P.n ×
      Gamgee.S2D.Col F.P.a → ℝ :=
  fun x => pr (BCHs (Gamgee.CPA.BC (F.code α e) (shadow W)) k j x.1 (fun i => x.2.1 i) x.2.2.1
    x.2.2.2)
section
attribute [local irreducible] Gamgee.S2D.p0
end
/-- A seeded attacker's private tape is `cA` fair coin bits, renamed by `eTape`. -/
def searchFairTape (F : FamSpec) (A : F.SeededAdversary) {cA : ℕ} (eTape : A.Coins ≃ Coin cA) :
    Prop :=
  Cslib.ProbComp.eval A.coins = (Gamgee.HQCRelation.unif (Coin cA)).map eTape.symm
/-- Cost of a seeded query: one per decapsulation request, nothing else (the counterpart of
`FamSpec.gameJointCost` for decapsulation). -/
def searchDecapsCost (F : FamSpec) : F.gameSQuery ⊕ F.Sd → ℕ
  | .inl q => Cslib.Crypto.Protocols.FujisakiOkamoto.Salted.Query.decapsCost q
  | .inr _ => 0
/-- At most `qD` decapsulation requests on every challenge and every path. -/
def searchDecapsBounded (F : FamSpec)
    (P : F.gameChallenge → Cslib.OracleComp F.gameSeededSpec Bool) (qD : ℕ) : Prop :=
  ∀ ch, Cslib.OracleComp.IsCostBounded (searchDecapsCost F) (P ch) qD
/-- Fair bits read for one call `n` of the uniform interface (a uniform draw from `Fin (n + 1)`):
`log₂ (n + 1)`, which is exact when `n + 1` is a power of two. -/
def searchBits (n : ℕ) : ℕ := Nat.log 2 (n + 1)
/-- **The tape reader**: answer one uniform call `n` from a bit tape by reading the next
`searchBits n` bits as a binary number (least significant bit first; the answer `0` if the number
is out of range, which never happens when `n + 1` is a power of two), and drop the bits read. -/
def searchReadBits (n : ℕ) : StateM (ℕ → ZMod 2) (Fin (n + 1)) := fun s =>
  let v : Fin (2 ^ searchBits n) :=
    finFunctionFinEquiv (fun j : Fin (searchBits n) => (s j : Fin 2))
  (if h : (v : ℕ) < n + 1 then ⟨v, h⟩ else 0, fun i => s (i + searchBits n))
/-- Run a probabilistic program on a bit tape: every uniform call is answered by
`searchReadBits`. -/
def searchCoinRun {α : Type} (p : Cslib.ProbComp α) (s : ℕ → ZMod 2) : α :=
  Id.run ((Cslib.OracleComp.interpret searchReadBits p).run' s)
/-- The tape made of the `c` coins `ω` followed by the tape `t`. -/
def searchTape {c : ℕ} (ω : Coin c) (t : ℕ → ZMod 2) : ℕ → ZMod 2 :=
  fun i => if h : i < c then ω ⟨i, h⟩ else t (i - c)
/-- Coins of the first stage: `seed_ek` and two messages of `t` bits per symbol. -/
def searchC1 (F : FamSpec) (t : ℕ) : ℕ := F.sdBits + 2 * (t * F.G.k)
/-- Coins of the second stage after `A`'s tape: salt, `qRow` matrices of `Prog`, the independent
key, and the keyless simulator's draws (coin seed and key per `G` query, key per `J` query, key
per decapsulation request). -/
def searchC2 (F : FamSpec) (qRO qJ qD qRow : ℕ) : ℕ :=
  F.saltBits + qRow * (F.P.n * F.P.n) + F.sdBits +
    ((F.sdBits + F.thetaBits) * qRO + F.sdBits * qJ + F.sdBits * qD)
section CpaBProg
variable (F : FamSpec) (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult)
  (xofBytes : F.Th → F.EncBytes) (hek : F.PKs → F.Sd)
/-- The first stage of `SP (cpaB qRow A)` as one program over the uniform interface: draw
`seed_ek`, then run the reduction's first stage (two uniform messages). -/
noncomputable def searchCpaBChoose (qRow : ℕ) (A : F.SeededAdversary) (pk : Gamgee.CPA.PK F.P) :
    Cslib.ProbComp (F.Msg × F.Msg × (F.PK × F.Msg)) := do
  let sd ← Cslib.ProbComp.uniform F.Sd
  let r ← ((F.kem α e xofBytes hek).owCpaReduction (F.Prog qRow A)).choose (sd, pk.1, pk.2)
  return (r.1.msg₀, r.1.msg₁, r.2)
/-- The second stage of the reduction for a fixed tape `a` of `A`: draw the salt, `Prog`'s
`qRow` matrices and the independent key, run `A` on `a` against the keyless simulator, output
whether `G` was asked at the challenge message. -/
noncomputable def searchCpaBGuess (qRow : ℕ) (A : F.SeededAdversary) (a : A.Coins)
    (st : F.PK × F.Msg) (ct : F.CT) : Cslib.ProbComp Bool := do
  let salt ← (F.kem α e xofBytes hek).sampleSalt
  let T ← Cslib.ProbComp.uniform (Fin qRow → Gamgee.CPA.Mat F.P.n)
  let k ← (F.kem α e xofBytes hek).toScheme.sampleKey
  let c : Cslib.Crypto.Protocols.FujisakiOkamoto.Salted.Ciphertext F.CT F.Salt := ⟨ct, salt⟩
  let z ← (Cslib.OracleComp.interpret ((F.kem α e xofBytes hek).simHandlerComp st.1 c)
    ((F.Prog qRow A).run (a, T) ⟨st.1, c, k⟩)).run {}
  return (z.2.jointCache.lookup
    ((F.kem α e xofBytes hek).toScheme.jointInput st.1 st.2 salt)).isSome
/-- **The coin program of the family IND-CPA reduction.** First stage: `searchCpaBChoose` on the
`searchC1 F t` coins. Second stage: the first `cA` coins are `A`'s tape (through `eTape`), the
remaining `searchC2` coins feed `searchCpaBGuess`. -/
noncomputable def searchCpaBProg (t qRow : ℕ) (A : F.SeededAdversary) {cA : ℕ}
    (eTape : A.Coins ≃ Coin cA) (qRO qJ qD : ℕ) :
    CoinAdversary F.P F.Pos F.Msg (F.PK × F.Msg) (searchC1 F t)
      (cA + searchC2 F qRO qJ qD qRow) where
  choose ω pk := searchCoinRun (searchCpaBChoose F α e xofBytes hek qRow A pk) (searchTape ω 0)
  guess ω st ct :=
    searchCoinRun
      (searchCpaBGuess F α e xofBytes hek qRow A
        (eTape.symm fun j => searchTape ω 0 j) st ct)
      (fun i => searchTape ω 0 (i + cA))
end CpaBProg
end Gamgee.Fam
end
section
open scoped ENNReal
namespace Gamgee.QCCA
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Cslib.Quantum Cslib.Quantum.QROM
open Gamgee.CCA
open Gamgee.CPA (P128 Pos128 Msg128 code128 KeyRows Rand Mat Vec pr advK1 advC1 BKH BK BCH BC)
open Gamgee.FO (SP)
open Gamgee.HQCRelation (unif)
/-- `G`'s inputs `(h_ek, m, salt)`. -/
abbrev JIn := JointInput Sd Msg Salt
/-- `J`'s inputs `(h_ek, sigma, ct)`. -/
abbrev RIn := RejectionInput Sd Salt CT Salt
/-- The response register of `G` and `J`: `((K, theta), K)`, as `QAdv` (`K = R = Sd`). -/
abbrev QV := (Sd × Sd) × Sd
/-- RowXOF inputs: a seed and a row index. -/
abbrev RowIn := Sd × Fin P128.n
/-- RowXOF outputs: one row of `n` bits. -/
abbrev RowVal := Vec P128.n
/-- A RowXOF table. -/
abbrev RowTable := RowIn → RowVal
/-- The RowXOF query register: input and response. -/
abbrev RowReg := RowIn × RowVal
/-- The challenge of the specified KEM: `((seed_ek, S), (c*, salt*), K*)`. -/
abbrev SChal := KEM.Challenge PKs (Ciphertext CT Salt) Sd
/-- The challenge of the published-matrix KEM `gamgeeKEM`: `((seed_ek, M, S), (c*, salt*), K*)`. -/
abbrev GChal := KEM.Challenge PK (Ciphertext CT Salt) Sd
/-- The four tables of the generic game (`G`'s coins and keys, `LD`, `J`). -/
abbrev Tables :=
  (i : TableIdx Sd Msg Salt Sd Salt CT) → TableSpec Sd Msg Salt Sd Salt CT Sd Sd i
noncomputable instance : Fintype RowIn := inferInstance
noncomputable instance : Fintype RowVal := inferInstance
noncomputable instance : Fintype RowReg := inferInstance
noncomputable instance : Fintype QV := inferInstance
noncomputable instance instFintypeTableIdx : Fintype (TableIdx Sd Msg Salt Sd Salt CT) :=
  @instFintypeSum _ _ (@instFintypeSum _ _ (@instFintypeSum _ _ inferInstance inferInstance)
    inferInstance) inferInstance
section Registers
variable {ι V W Ω : Type} [Fintype ι] [Fintype V] [Fintype W] [Fintype Ω]
/-- Sum over `ι × V × (W × Ω)` as a sum over `Ω` of sums over `ι × V × W`. -/
theorem sum_split (f : ι × V × (W × Ω) → ℝ) :
    ∑ p, f p = ∑ ω : Ω, ∑ q : ι × V × W, f (q.1, q.2.1, (q.2.2, ω)) := by
  let e : ι × V × (W × Ω) ≃ Ω × (ι × V × W) :=
    { toFun := fun p => (p.2.2.2, (p.1, p.2.1, p.2.2.1))
      invFun := fun q => (q.2.1, q.2.2.1, (q.2.2.2, q.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type' (fun (ω : Ω) (q : ι × V × W) => f (q.1, q.2.1, (q.2.2, ω)))]
  exact Fintype.sum_equiv e _ _ fun _ => rfl
/-- The slice of a state at a fixed value `ω` of the last register. -/
noncomputable def slice (ω : Ω) (ψ : ValueState ι V (W × Ω)) : ValueState ι V W :=
  WithLp.toLp 2 fun q => ψ.ofLp (q.1, q.2.1, (q.2.2, ω))
omit [Fintype ι] [Fintype V] [Fintype W] [Fintype Ω] in
theorem slice_add (ω : Ω) (x y : ValueState ι V (W × Ω)) :
    slice ω (x + y) = slice ω x + slice ω y := by
  ext q; simp [slice]
omit [Fintype ι] [Fintype V] [Fintype W] [Fintype Ω] in
theorem slice_smul (ω : Ω) (c : ℂ) (x : ValueState ι V (W × Ω)) :
    slice ω (c • x) = c • slice ω x := by
  ext q; simp [slice]
/-- **Block-diagonal isometry**: on the slice where the last register holds `ω`, apply `U ω`.
With `U` constant this is `U ⊗ id`; with `U ω` depending on `ω` it is an `ω`-controlled gate. -/
noncomputable def blockDiag (U : Ω → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) :
    ValueState ι V (W × Ω) →ₗᵢ[ℂ] ValueState ι V (W × Ω) where
  toFun ψ := WithLp.toLp 2 fun p => (U p.2.2.2 (slice p.2.2.2 ψ)).ofLp (p.1, p.2.1, p.2.2.1)
  map_add' x y := by
    ext p
    simp only [slice_add, map_add, PiLp.add_apply]
  map_smul' c x := by
    ext p
    simp only [slice_smul, map_smul, PiLp.smul_apply, RingHom.id_apply]
  norm_map' ψ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_split, sum_split]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have h := congrArg (· ^ 2) ((U ω).norm_map (slice ω ψ))
    simp only [EuclideanSpace.norm_sq_eq] at h
    simpa [slice] using h
/-- The permutation of basis states made by a RowXOF query with table `F`. -/
def rowPerm (F : RowTable) : ι × V × (RowReg × W) ≃ ι × V × (RowReg × W) where
  toFun p := (p.1, p.2.1, ((p.2.2.1.1, p.2.2.1.2 + F p.2.2.1.1), p.2.2.2))
  invFun p := (p.1, p.2.1, ((p.2.2.1.1, p.2.2.1.2 - F p.2.2.1.1), p.2.2.2))
  left_inv p := by simp
  right_inv p := by simp
/-- **The RowXOF oracle** with table `F` on its register `RowReg` (in front of the workspace):
`|s, i, y⟩ ↦ |s, i, y + F(s, i)⟩`. -/
noncomputable def rowOracle (F : RowTable) :
    ValueState ι V (RowReg × W) →ₗᵢ[ℂ] ValueState ι V (RowReg × W) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (rowPerm F)).toLinearIsometry
/-- **Spread a state over a last register in the superposition `∑_ω √μ(ω) |ω⟩`.** Every gate of
the lifted program acts block-diagonally in `ω`, so this register is a purified random choice of
`ω` with law `μ`. -/
noncomputable def spread (μ : PMF Ω) (ψ : ValueState ι V W) : ValueState ι V (W × Ω) :=
  WithLp.toLp 2 fun p => ψ.ofLp (p.1, p.2.1, p.2.2.1) * (Real.sqrt (μ p.2.2.2).toReal : ℂ)
theorem norm_spread (μ : PMF Ω) (ψ : ValueState ι V W) : ‖spread μ ψ‖ = ‖ψ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, sum_split, EuclideanSpace.norm_sq_eq]
  have hμ : ∑ ω, (μ ω).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun ω _ => PMF.apply_ne_top μ ω),
      ← tsum_fintype (L := SummationFilter.unconditional Ω) (fun ω => μ ω), μ.tsum_coe,
      ENNReal.toReal_one]
  have hterm : ∀ ω (q : ι × V × W),
      ‖(spread μ ψ).ofLp (q.1, q.2.1, (q.2.2, ω))‖ ^ 2 = (μ ω).toReal * ‖ψ.ofLp q‖ ^ 2 := by
    intro ω q
    simp only [spread, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt ENNReal.toReal_nonneg]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, hμ, one_mul]
end Registers
/-- **A quantum attack on the specified KEM**: the nodes of `QAttack` (local gates, coherent `G`
or `J` queries after the tag measurement, measurements, classical decapsulation requests) plus
`row` nodes, a coherent RowXOF query on the register `RowReg` on the histories where `enabled`
holds. The workspace is `RowReg × W`. -/
inductive SAttack (W : Type) [Fintype W] : (B : Type) → [Fintype B] → Type 1
  /-- Nothing has happened yet. -/
  | start : SAttack W Unit
  /-- A table-independent isometry selected by the history. -/
  | gate {B} [instB : Fintype B] (prior : SAttack W B)
      (g : B → ValueState (JIn ⊕ RIn) QV (RowReg × W) →ₗᵢ[ℂ]
        ValueState (JIn ⊕ RIn) QV (RowReg × W)) : SAttack W B
  /-- A coherent query to `G` or `J` (as `QAttack.query`). -/
  | query {B} [instB : Fintype B] (prior : SAttack W B) (t : Tag) (enabled : B → Bool)
      (g : B → ValueState (JIn ⊕ RIn) QV (RowReg × W) →ₗᵢ[ℂ]
        ValueState (JIn ⊕ RIn) QV (RowReg × W)) : SAttack W (B × Tag)
  /-- Measure a classical label. -/
  | measure {B M} [instB : Fintype B] [instM : Fintype M] [decM : DecidableEq M]
      (prior : SAttack W B) (read : B → (JIn ⊕ RIn) × QV × (RowReg × W) → M) : SAttack W (B × M)
  /-- A classical decapsulation request. -/
  | classical {B} [instB : Fintype B] (prior : SAttack W B) (ask : B → Ciphertext CT Salt) :
      SAttack W (B × Option Sd)
  /-- A coherent RowXOF query on the histories where `enabled` holds. -/
  | row {B} [instB : Fintype B] (prior : SAttack W B) (enabled : B → Bool) : SAttack W B
namespace SAttack
variable {W : Type} [Fintype W]
/-- Number of nodes of kind `k` (`G` queries, `J` queries, decapsulation requests), counted as in
`QAttack.count`. -/
def count (k : Kind) : {B : Type} → [Fintype B] → SAttack W B → ℕ
  | _, _, .start => 0
  | _, _, .gate (instB := _) p _ => p.count k
  | _, _, .query (instB := _) p t _ _ => p.count k + if t.kind = k then 1 else 0
  | _, _, .measure (instB := _) (instM := _) (decM := _) p _ => p.count k
  | _, _, .classical (instB := _) p _ => p.count k + if k = .d then 1 else 0
  | _, _, .row (instB := _) p _ => p.count k
/-- Number of RowXOF query nodes. -/
def rowCount : {B : Type} → [Fintype B] → SAttack W B → ℕ
  | _, _, .start => 0
  | _, _, .gate (instB := _) p _ => p.rowCount
  | _, _, .query (instB := _) p _ _ _ => p.rowCount
  | _, _, .measure (instB := _) (instM := _) (decM := _) p _ => p.rowCount
  | _, _, .classical (instB := _) p _ => p.rowCount
  | _, _, .row (instB := _) p _ => p.rowCount + 1
/-- **Lift to a generic attack** with one more workspace register `Ω`: every gate acts as
`g ⊗ id`, and a RowXOF node becomes the `ω`-controlled local gate `rowOracle (U ω)`. With
`Ω = Unit` and `U` the game's RowXOF table this is the game's run for a fixed table; with `Ω` a
simulation seed and `U ω` the simulated RowXOF it is the reduction `progRow`. -/
noncomputable def lift (Ω : Type) [Fintype Ω] (U : Ω → RowTable) :
    {B : Type} → [Fintype B] → SAttack W B →
      QAttack JIn RIn QV ((RowReg × W) × Ω) (Ciphertext CT Salt) (Option Sd) B
  | _, _, .start => .start
  | _, _, .gate (instB := _) p g => .gate (p.lift Ω U) fun b => blockDiag fun _ => g b
  | _, _, .query (instB := _) p t en g => .query (p.lift Ω U) t en fun b => blockDiag fun _ => g b
  | _, _, .measure (instB := _) (instM := _) (decM := _) p read =>
      .measure (p.lift Ω U) fun b q => read b (q.1, q.2.1, q.2.2.1)
  | _, _, .classical (instB := _) p ask => .classical (p.lift Ω U) ask
  | _, _, .row (instB := _) p en =>
      .gate (p.lift Ω U) fun b =>
        if en b then blockDiag fun ω => rowOracle (U ω) else LinearIsometry.id
end SAttack
/-- **A quantum IND-CCA attacker on the specified KEM** (the quantum `SeededAdversary`): private
workspace `W` behind the RowXOF register, histories `Lab`, a unit starting state, a program and
the output bit for each challenge `((seed_ek, S), (c*, salt*), K*)`. No classical coins: any
randomness is prepared and measured quantumly. -/
structure SQAdversary where
  /-- Private workspace. -/
  W : Type
  [fintypeW : Fintype W]
  /-- Outward classical histories. -/
  Lab : Type
  [fintypeLab : Fintype Lab]
  /-- Starting state. -/
  init : SChal → ValueState (JIn ⊕ RIn) QV (RowReg × W)
  /-- Starting states are unit vectors. -/
  norm_init : ∀ ch, ‖init ch‖ = 1
  /-- The program. -/
  prog : SChal → SAttack W Lab
  /-- The output bit. -/
  guess : SChal → Lab → (JIn ⊕ RIn) × QV × (RowReg × W) → Bool
attribute [instance] SQAdversary.fintypeW SQAdversary.fintypeLab
namespace SQAdversary
/-- At most `qG` `G` queries, `qJ` `J` queries, `qD` decapsulation requests and `qRow` RowXOF
queries on every challenge (nodes counted even where skipped). -/
def QueryBounded (A : SQAdversary) (qG qJ qD qRow : ℕ) : Prop :=
  ∀ ch, (A.prog ch).count .g ≤ qG ∧ (A.prog ch).count .j ≤ qJ ∧ (A.prog ch).count .d ≤ qD ∧
    (A.prog ch).rowCount ≤ qRow
/-- **The generic attacker obtained by lifting**: input `ch`, translated to the specified
challenge by `chOf`; workspace `(RowReg × W) × Ω`, the last register started in
`∑_ω √μ(ω) |ω⟩`; RowXOF answered by the controlled gate with table `U ch ω`. -/
noncomputable def toQAdv {Ch Ω : Type} [Fintype Ω] (A : SQAdversary) (μ : PMF Ω)
    (chOf : Ch → SChal) (U : Ch → Ω → RowTable) :
    QAdversary JIn RIn QV (Ciphertext CT Salt) (Option Sd) Ch where
  W := (RowReg × A.W) × Ω
  Lab := A.Lab
  init ch := spread μ (A.init (chOf ch))
  norm_init ch := by rw [norm_spread]; exact A.norm_init _
  prog ch := (A.prog (chOf ch)).lift Ω (U ch)
  guess ch l q := A.guess (chOf ch) l (q.1, q.2.1, q.2.2.1)
/-- `A` playing with the fixed RowXOF table `F` (its run in the game, for that table). -/
noncomputable def withRow (A : SQAdversary) (F : RowTable) :
    QAdversary JIn RIn QV (Ciphertext CT Salt) (Option Sd) SChal :=
  A.toQAdv (PMF.pure ()) id fun _ _ => F
end SQAdversary
section Game
variable (α : Concrete.GF256) (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult)
  (xofBytes : Sd → EncBytes) (hek : PKs → Sd)
/-- **The random oracles of the QROM game**: the four independent uniform tables of the generic
game (`G`'s coins and keys, `LD`, unused here, and `J`) and an independent uniform RowXOF table. -/
noncomputable def romLaw : PMF (Tables × RowTable) :=
  (Probability.PMF.pi (gamgeeKEM α e xofBytes hek).tableDist).bind fun t =>
    (unif RowTable).map fun F => (t, F)
/-- **Simulated oracles**: `G` from a simulation `sG` of `(key, coins)`, `J` from `sJ`, RowXOF
from `sR` (`LD` is zero: the real game never reads it). -/
noncomputable def simLaw {SG SJ SR : Type} (sG : OracleSim SG JIn (Sd × Sd))
    (sJ : OracleSim SJ RIn Sd) (sR : OracleSim SR RowIn RowVal) : PMF (Tables × RowTable) :=
  sG.dist.bind fun a => sJ.dist.bind fun c => sR.dist.map fun d =>
    (mkTable (fun x => (sG.eval a x).2) (fun x => (sG.eval a x).1) (fun _ => 0) (sJ.eval c),
      sR.eval d)
/-- **One run of the quantum IND-CCA game of the specified KEM** with key material
`x = ((seed_ek, (X, Y)), sigma)`, oracles drawn from `τ` and challenge bit `b` (`false`: real
key). Key generation reads `M = RowXOF(seed_ek, *)` (all `n` rows) and publishes `(seed_ek, S)`;
encapsulation draws `m*`, `salt*`, reads `G(H(ek), m*, salt*) = (K, theta)` and encrypts with
`sampleEncrypt (xofBytes theta)`; the attacker gets `((seed_ek, S), (c*, salt*), K or a uniform
key)`, quantum access to `G`, `J` and RowXOF, and classical decapsulation (`qService`: re-encryption
check, implicit rejection `J(H(ek), sigma, c)`, `c*` refused). The output is its bit with its
Born-rule probability. The quantum counterpart of `seededRun`. -/
noncomputable def qSeededRun (τ : PMF (Tables × RowTable)) (A : SQAdversary) (x : KeyMat)
    (b : Bool) : PMF Bool :=
  τ.bind fun tF =>
    let S := gamgeeKEM α e xofBytes hek
    let keys := Gamgee.FO.kgsMS (P := P128)
      ((x.1.1, x.1.2), Matrix.of fun i j => tF.2 (x.1.1, i) j)
    (ProbComp.eval S.sampleMsg).bind fun mStar =>
    (ProbComp.eval S.sampleSalt).bind fun saltStar =>
    (ProbComp.eval S.toScheme.sampleKey).bind fun kRand =>
      let r := gOf tF.1 (S.toScheme.jointInput keys.1 mStar saltStar)
      let cStar : Ciphertext CT Salt := ⟨S.toScheme.pke.encDet keys.1 mStar r.coins, saltStar⟩
      (A.withRow tF.2).output foStep (S.qService keys.1 keys.2 x.2 cStar)
        (combine (gOf tF.1) (jOf tF.1))
        ⟨(keys.1.1, keys.1.2.2), cStar, if b then kRand else r.key⟩
/-- **The hidden-bit game with given key material** (the quantum `seededGameWith`): uniform bit,
one run, win when the guess equals the bit. With `τ = simLaw ...` this is the key-expander
distinguisher `D_key(A)`. -/
noncomputable def qSeededGameWith (τ : PMF (Tables × RowTable)) (A : SQAdversary) (x : KeyMat) :
    PMF Bool :=
  (Probability.PMF.uniformOfFintype Bool).bind fun b =>
    (qSeededRun α e xofBytes hek τ A x b).map (· == b)
/-- **Winning probability in the real QROM IND-CCA game of the specified KEM**: uniform
`seed_kem`, key material `xofS seed_kem`, uniform random oracles. -/
noncomputable def qSeededWin (xofS : Sd → KeyMat) (A : SQAdversary) : ℝ :=
  pr ((unif Sd).bind fun dk => qSeededGameWith α e xofBytes hek (romLaw α e xofBytes hek) A
    (xofS dk))
end Game
/-- RowXOF overwritten on the slice at `seed_ek` by the published matrix `M`. -/
def overwrite (F'' : RowTable) (seedEk : Sd) (M : Mat P128.n) : RowTable :=
  fun p => if p.1 = seedEk then M p.2 else F'' p
/-- **The RowXOF-programming reduction** (the quantum `Prog`): an attacker on the published-matrix KEM
`gamgeeKEM`. On `((seed_ek, M, S), c*, K*)` it runs `A` on `((seed_ek, S), c*, K*)` and answers
RowXOF with `overwrite (sR.eval ω) seed_ek M`, where `ω` is the simulation seed, held in a register
prepared in `∑_ω √(sR.dist ω) |ω⟩` (a purified random choice). Feasible: with `sR` a polynomial of
degree `< 4 qRow` (`polySim` over a `PolyTable RowIn RowVal`), each answer is a comparison with the
public `seed_ek` and a polynomial evaluation; no table is stored. It keeps `A`'s `G`, `J` and
decapsulation counts. -/
noncomputable def progRow {SR : Type} [Fintype SR] (sR : OracleSim SR RowIn RowVal)
    (A : SQAdversary) : QAdv PK Sd Msg Salt Sd Salt CT Sd Sd :=
  A.toQAdv sR.dist (fun ch : GChal => ⟨(ch.pk.1, ch.pk.2.2), ch.ct, ch.key⟩)
    fun ch ω => overwrite (sR.eval ω) ch.pk.1 ch.pk.2.1
open Classical in
/-- **First collision test** (`D_1`): draw a uniform seed `θ'`, accept when the
bytes give the encryption randomness of `θ'`. Fixed and efficient: one SHAKE call and two sampler
runs; no attacker in it. -/
noncomputable def DColl1 (xofBytes : Sd → EncBytes) : EncBytes → PMF Bool :=
  fun β => (unif Sd).map fun θ' => decide (sampleEncrypt β = sampleEncrypt (xofBytes θ'))
open Classical in
/-- **Second collision test** (`D_2`): draw uniform bytes, accept when both give the same
encryption randomness. -/
noncomputable def DColl2 : EncBytes → PMF Bool :=
  fun β => (unif EncBytes).map fun β' => decide (sampleEncrypt β = sampleEncrypt β')
section Shadow
variable (W : ExplicitCoinPKE.QCpaWeights PK Msg CT)
/-- A reference ciphertext. -/
def c₀ : CT := (0, 0)
/-- `Pr[stage 1 outputs mm]`. -/
noncomputable def marg (pk : PK) (mm : Msg × Msg) : ℝ≥0∞ := W.w pk mm c₀ true + W.w pk mm c₀ false
theorem marg_eq (pk : PK) (mm : Msg × Msg) (c : CT) :
    marg W pk mm = W.w pk mm c true + W.w pk mm c false :=
  W.noSignal pk mm c₀ c
/-- Stage 1's output distribution. -/
noncomputable def first (pk : PK) : PMF (Msg × Msg) := PMF.ofFintype (marg W pk) (W.total pk c₀)
/-- `Pr[stage 2 outputs true on c | stage 1 output mm]`. -/
noncomputable def acc (pk : PK) (mm : Msg × Msg) (c : CT) : ℝ≥0∞ := W.w pk mm c true / marg W pk mm
theorem acc_le_one (pk : PK) (mm : Msg × Msg) (c : CT) : acc W pk mm c ≤ 1 := by
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul, marg_eq W pk mm c]
  exact le_self_add
/-- The state of the shadow: an acceptance function on ciphertexts. -/
def ShadowSt : Type := {f : CT → ℝ≥0∞ // ∀ c, f c ≤ 1}
/-- **The classical shadow of a quantum IND-CPA attacker on the theta-PKE** (as
`Gamgee.Quantum.shadow`, on the published-matrix key `(seed_ek, M, S)`): stage 1 draws `mm` with
the attacker's stage-1 law and keeps `c ↦ Pr[stage 2 accepts c | mm]`; stage 2 outputs that bit.
Its runs in one-shot contexts (`DE`, `SP`, `BK`, `BC`) have the Born-rule probabilities of the
quantum attacker, so `DCpaOf α e (qShadow W)` is the quantum
distinguisher that runs the attacker once on the challenge built from its input bytes. -/
noncomputable def qShadow : Gamgee.FO.CpaAttacker P128 Pos128 Msg Sd ShadowSt where
  choose pk := (first W pk).bind fun mm => PMF.pure (mm.1, mm.2, ⟨acc W pk mm, acc_le_one W pk mm⟩)
  guess f c := Gamgee.Quantum.bern (f.1 c) (f.2 c)
/-- **The weights averaged over the public seed**: the Born-rule weights of the same quantum
attacker in the seed-free IND-CPA game (`Gamgee.Quantum.TwoStageWeights`), where
the seed `seed_ek`, which encryption ignores, is drawn uniformly by the attacker itself (the
quantum counterpart of `Gamgee.FO.SP`). -/
noncomputable def seedAvg : Gamgee.Quantum.TwoStageWeights P128 Pos128 Msg where
  w pk mm c b := ∑ sd : Sd, (Fintype.card Sd : ℝ≥0∞)⁻¹ * W.w (sd, pk.1, pk.2) mm c b
  noSignal pk mm c c' := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun sd _ => ?_
    rw [← mul_add, ← mul_add, W.noSignal (sd, pk.1, pk.2) mm c c']
  total pk c := by
    have h : ∀ mm : Msg × Msg,
        (∑ sd : Sd, (Fintype.card Sd : ℝ≥0∞)⁻¹ * W.w (sd, pk.1, pk.2) mm c true) +
          ∑ sd : Sd, (Fintype.card Sd : ℝ≥0∞)⁻¹ * W.w (sd, pk.1, pk.2) mm c false =
        ∑ sd : Sd, (Fintype.card Sd : ℝ≥0∞)⁻¹ *
          (W.w (sd, pk.1, pk.2) mm c true + W.w (sd, pk.1, pk.2) mm c false) := fun mm => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun sd _ => (mul_add _ _ _).symm
    calc _ = ∑ mm : Msg × Msg, ∑ sd : Sd, (Fintype.card Sd : ℝ≥0∞)⁻¹ *
          (W.w (sd, pk.1, pk.2) mm c true + W.w (sd, pk.1, pk.2) mm c false) :=
          Finset.sum_congr rfl fun mm _ => h mm
      _ = ∑ sd : Sd, (Fintype.card Sd : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun sd _ => ?_
          rw [← Finset.mul_sum, W.total, mul_one]
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _)
end Shadow
/-- **(Q5a) The shadow of `qShadow` is one run of the quantum attacker** (on the seeded key
`(seed_ek, M, S)`): in every one-shot context (run
stage 1 on `pk`; from the messages `mm` draw `x ← mid mm`; show stage 2 the ciphertext `ct x`;
post-process its bit `b` by `post mm x b`), `qShadow W` gives each outcome `y` the Born-rule
probability `∑_mm ∑_x Pr[mid mm = x] ∑_b w pk mm (ct x) b · Pr[post mm x b = y]`. So
`DCpaOf α e (qShadow B)` accepts with the Born probabilities of one run of `B` on the challenge
built from its input bytes: the distinguisher in the CPA term is efficient. -/
def QShadowRun : Prop :=
  ∀ (W : ExplicitCoinPKE.QCpaWeights PK Msg CT) {X Y : Type} (pk : PK) (mid : Msg × Msg → PMF X)
    (ct : X → CT) (post : Msg × Msg → X → Bool → PMF Y) (y : Y),
    ((qShadow W).choose pk).bind (fun t => (mid (t.1, t.2.1)).bind fun x =>
        ((qShadow W).guess t.2.2 (ct x)).bind fun b => post (t.1, t.2.1) x b) y =
      ∑ mm, ∑' x, mid mm x * ∑ b : Bool, W.w pk mm (ct x) b * post mm x b y
/-- **The bound of `gamgee128_qcca`** (after the key-expander term), with `aBad = xofAdv(DBad)`,
`aCpa = xofAdv(DCpa(B))`, `aColl = xofAdv(D_1) + xofAdv(D_2)`:

```
  2 qJ / 2^64                                                  guessing sigma (O2H)
+ (8 (qG + qD + 1)² + 8 (qG + 1)²) (aBad + 2^-133.7)            decryption failure
+ 2 √((qG + 1) (2 (aCpa + 2^-98 + 86 epsK + 90 epsC)            challenge step: IND-CPA of B,
               + 4 qG / 2^128                                   guessing the message,
               + 2^128 (aColl + 2^-10000 + 2^-24704)))          ciphertext collisions
``` -/
noncomputable def qccaBound (qG qJ qD : ℕ) (aBad aCpa epsK epsC aColl : ℝ) : ℝ :=
  2 * qJ / 2 ^ 64
  + (8 * (qG + qD + 1) ^ 2 + 8 * (qG + 1) ^ 2) * (aBad + (2 : ℝ) ^ (-(1337 : ℝ) / 10))
  + 2 * Real.sqrt ((qG + 1) * (2 * (aCpa + 1 / 2 ^ 98 + (86 * epsK + 90 * epsC))
      + 4 * qG / 2 ^ 128 + 2 ^ 128 * (aColl + 1 / 2 ^ 10000 + 1 / 2 ^ 24704)))
/-- **QROM IND-CCA security of the specified Gamgee KEM at `gamgee128`, concrete bound.**

For every Reed-Solomon generator `α` of order 255, symbol bijection `e`, key expander `xofS`,
public-key hash `hek`, encryption-byte expander `xofBytes`, every quantum attacker `A` with at most
`qG` quantum `G` queries, `qJ` quantum `J` queries, `qD` classical decapsulation requests and
`qRow` quantum RowXOF queries, and every choice of polynomial-simulation data (`PolyTable`:
`tc` for `G'_θ`, `th` for `H̃`, `tj` for `J`, `tg` for `G`, `tRow` for RowXOF), let
`B := qCpaReduction (polyBSim qG qJ qD tc th tj tg) (progRow (polySim tRow (4 qRow)) A)`, the
explicit IND-CPA attacker of the proof. If each of the 86 single-row and 90 single-column steps,
run on `B` (with a uniform `seed_ek`: `seedAvg B`), has advantage at most
`epsK`, resp. `epsC`, then

```
|Pr[A wins] - 1/2| ≤ prgKAdv xofS (D_key(A))                      key expander
  + 2 qJ / 2^64                                                   guessing sigma
  + (8 (qG + qD + 1)² + 8 (qG + 1)²) (xofAdv(DBad) + 2^-133.7)     decryption failure
  + 2 √((qG + 1) (2 (xofAdv(DCpa(B)) + 2^-98 + 86 epsK + 90 epsC)  passive security
                 + 4 qG / 2^128                                   guessing the message
                 + 2^128 (xofAdv(D_1) + xofAdv(D_2)               ciphertext collisions
                          + 2^-10000 + 2^-24704)))
```

with `D_key(A) = qSeededGameWith (simLaw (polySim tg (2 (qG + 2 qD + 1)))
(polySim tj (2 (qJ + 2 qD))) (polySim tRow (2 (qRow + n)))) A`, the game with polynomial oracles
on given key material, and `DCpa(B) = DCpaOf α e (qShadow B)`, which accepts with the Born
probabilities of one run of `B` (`QShadowRun`).

**Assumptions a reader must accept** (each a term above): the key expander is pseudorandom against
the efficient quantum distinguisher `D_key(A)`; the three fixed hash-expander tests `DBad`, `D_1`,
`D_2` have small advantage (`D_1`, `D_2` need about `2^-200` for the bound to be useful, since
they are multiplied by `|M| = 2^128`); `xofAdv(DCpa(B))`, `epsK`, `epsC` are small for `B`
(decision decoding). `B` runs in polynomial time on paper only: each of its `qG + qD` evaluations of
the `H̃` simulation is a polynomial of degree below `2 (qG + qD)` over a field of at least about
`2^21` bits per element (its domain contains the ciphertext), so about `(qG + qD)^2 · 2^30` bit
operations or more. The failure line is linear in the failure rate: each good-coin hop is
Zhandry's polynomial method with the endpoint Markov inequality.

**Where it ends.** The theorem ends in decision decoding by distinguishers built from one run of
`B`: `DCpa(B)` and the 176 single-row and single-column steps behind `epsK`, `epsC`. The chain to
search decoding is a separate corollary (`gamgee128_qcca_search`).

**Range of the concrete statement.** With every attacker advantage `0`, `xofAdv(D_1) =
xofAdv(D_2) = 2^-200` and `qJ = qG`, the cap is set by message guessing inside the square root of
the challenge step: `2 √((qG + 1) · 4 qG / 2^128)` is about `qG / 2^62`, from the square root in the
one-way-to-hiding step with 128-bit messages. Next comes the `σ` term `2 qJ / 2^64 = qJ / 2^63`,
then the failure line (about `16 qG² · 2^-133.7 = qG² / 2^129.7` when `qD` is small next to
`qG`). The whole bound is about `0.015` at `2^55` hash queries, reaches `1/2` (the trivial value of
an advantage) at about `2^60.4`, and exceeds `1` at about `2^61.4`. A smaller failure rate `δ` does not move this cap; only longer messages or a tighter
one-way-to-hiding step would. At low query counts the collision line dominates, and its size rests
on the heuristic `2^-200` for `xofAdv(D_1)`, `xofAdv(D_2)`. Remark (not a theorem): generic quantum
search for a 128-bit message takes about `2^64` evaluations, so this is the expected ceiling for a
KEM with 128-bit messages and not slack peculiar to this proof.

**Asymptotic reading** (paper only: `gamgee128` is one parameter set, so nothing asymptotic about
IND-CCA is stated in Lean). For a parameter family and polynomial-time attackers with polynomially
many queries, every reduction above runs in polynomial time when the simulation fields are chosen of
polynomial size, and the bound is negligible when: (1) the key expander is a quantum-secure PRG; (2)
`xofAdv(DBad)` and `xofAdv(DCpa(B))` are negligible, and `|M| · (xofAdv(D_1) + xofAdv(D_2))` is
negligible, which is stronger than negligible `xofAdv(D_i)`; (3) decision decoding is hard for `B`'s
176 decoders; (4) the decryption-failure rate `δ` of the family is negligible (for `gamgee128` it is
the certificate `2^-133.7`; for the family `famParams r` the failure bound is proven in Lean,
`Gamgee.DFR.Asym.dfrFamily_le`, with ideal sampling; a family
scheme object and its `DeltaCorrect` bridge are not formalised); and the sampler terms (`2^-98`,
`P_uu`) have family versions that are negligible, with `|σ|` and `|m|` growing faster than `log λ`.
The square root halves the security bits of the challenge term. -/
def Gamgee128QCca : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult) (xofS : Sd → KeyMat)
      (hek : PKs → Sd) (xofBytes : Sd → EncBytes) (A : SQAdversary) (qG qJ qD qRow : ℕ),
      A.QueryBounded qG qJ qD qRow →
      ∀ (tc : PolyTable JIn Sd) (th : PolyTable (Ciphertext CT Salt) Sd) (tj : PolyTable RIn Sd)
        (tg : PolyTable JIn (Sd × Sd)) (tRow : PolyTable RowIn RowVal) (epsK epsC : ℝ),
        let B := (gamgeeKEM α e xofBytes hek).qCpaReduction (polyBSim qG qJ qD tc th tj tg)
          (progRow (polySim tRow.F (2 * (2 * qRow)) tRow.emb tRow.r) A)
        (∀ i < 86, advK1 P128 (BKH (BK (code128 α e) (Gamgee.Quantum.shadow (seedAvg B))) i) ≤
          epsK) →
        (∀ j < 90, advC1 P128 (BCH (BC (code128 α e) (Gamgee.Quantum.shadow (seedAvg B))) j) ≤
          epsC) →
          |qSeededWin α e xofBytes hek xofS A - 1 / 2| ≤
            prgKAdv xofS (qSeededGameWith α e xofBytes hek
              (simLaw (polySim tg.F (2 * (qG + 2 * qD + 1)) tg.emb tg.r)
                (polySim tj.F (2 * (qJ + 2 * qD)) tj.emb tj.r)
                (polySim tRow.F (2 * (qRow + P128.n)) tRow.emb tRow.r)) A) +
            qccaBound qG qJ qD (xofAdv xofBytes DBad) (xofAdv xofBytes (DCpaOf α e (qShadow B)))
              epsK epsC (xofAdv xofBytes (DColl1 xofBytes) + xofAdv xofBytes DColl2)
end Gamgee.QCCA
end
section
open scoped ENNReal
namespace Gamgee.Fam
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Cslib.Quantum Cslib.Quantum.QROM
open Gamgee.CPA (KeyRows Rand Mat Vec pr)
open Gamgee.HQCRelation (unif)
namespace FamSpec
variable (F : FamSpec)
/-- `G`'s inputs `(h_ek, m, salt)`. -/
abbrev qJIn := JointInput F.Sd F.Msg F.Salt
/-- `J`'s inputs `(h_ek, sigma, ct)`. -/
abbrev qRIn := RejectionInput F.Sd F.Salt F.CT F.Salt
/-- The response register of `G` and `J` with encryption coins in `R`: `((K, r), K)`. -/
abbrev qVC (R : Type) := (F.Sd × R) × F.Sd
/-- RowXOF inputs: a seed and a row index. -/
abbrev qRowIn := F.Sd × Fin F.P.n
/-- RowXOF outputs: one row of `n` bits. -/
abbrev qRowVal := Vec F.P.n
/-- A RowXOF table. -/
abbrev qRowTable := F.qRowIn → F.qRowVal
/-- The RowXOF query register: input and response. -/
abbrev qRowReg := F.qRowIn × F.qRowVal
/-- The challenge of the specified KEM: `((seed_ek, S), (c*, salt*), K*)`. -/
abbrev qSChal := KEM.Challenge F.PKs (Ciphertext F.CT F.Salt) F.Sd
/-- The challenge of the published-matrix KEM: `((seed_ek, M, S), (c*, salt*), K*)`. -/
abbrev qGChal := KEM.Challenge F.PK (Ciphertext F.CT F.Salt) F.Sd
/-- The four tables of the generic game with encryption coins in `R` (`G`'s coins and keys,
`LD`, `J`). -/
abbrev qTablesC (R : Type) :=
  (i : TableIdx F.Sd F.Msg F.Salt F.Sd F.Salt F.CT) →
    TableSpec F.Sd F.Msg F.Salt F.Sd F.Salt F.CT F.Sd R i
/-- The four tables of the generic game (`G`'s coins and keys, `LD`, `J`). -/
abbrev qTables := F.qTablesC F.Th
noncomputable instance instFintypeQRowIn : Fintype F.qRowIn := inferInstance
noncomputable instance instFintypeQRowVal : Fintype F.qRowVal := inferInstance
noncomputable instance instFintypeQRowReg : Fintype F.qRowReg := inferInstance
noncomputable instance instFintypeQVC (R : Type) [Fintype R] : Fintype (F.qVC R) := inferInstance
noncomputable instance instFintypeQTableIdx :
    Fintype (TableIdx F.Sd F.Msg F.Salt F.Sd F.Salt F.CT) :=
  @instFintypeSum _ _ (@instFintypeSum _ _ (@instFintypeSum _ _ inferInstance inferInstance)
    inferInstance) inferInstance
/-- The permutation of basis states made by a RowXOF query with table `T`. -/
def qRowPerm {ι V W : Type} (T : F.qRowTable) :
    ι × V × (F.qRowReg × W) ≃ ι × V × (F.qRowReg × W) where
  toFun p := (p.1, p.2.1, ((p.2.2.1.1, p.2.2.1.2 + T p.2.2.1.1), p.2.2.2))
  invFun p := (p.1, p.2.1, ((p.2.2.1.1, p.2.2.1.2 - T p.2.2.1.1), p.2.2.2))
  left_inv p := by simp
  right_inv p := by simp
/-- **The RowXOF oracle** with table `T`: `|s, i, y⟩ ↦ |s, i, y + T(s, i)⟩`. -/
noncomputable def qRowOracle {ι V W : Type} [Fintype ι] [Fintype V] [Fintype W]
    (T : F.qRowTable) :
    ValueState ι V (F.qRowReg × W) →ₗᵢ[ℂ] ValueState ι V (F.qRowReg × W) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (F.qRowPerm T)).toLinearIsometry
end FamSpec
/-- **A quantum attack on the specified KEM of a member, with encryption coins in `R`** (as
`Gamgee.QCCA.SAttack`): the nodes of `QAttack` plus `row` nodes, a coherent RowXOF query on the
register `qRowReg` on the histories where `enabled` holds. The workspace is `qRowReg × W`. -/
inductive SAttackC (F : FamSpec) (R : Type) [Fintype R] (W : Type) [Fintype W] :
    (B : Type) → [Fintype B] → Type 1
  /-- Nothing has happened yet. -/
  | start : SAttackC F R W Unit
  /-- A table-independent isometry selected by the history. -/
  | gate {B} [instB : Fintype B] (prior : SAttackC F R W B)
      (g : B → ValueState (F.qJIn ⊕ F.qRIn) (F.qVC R) (F.qRowReg × W) →ₗᵢ[ℂ]
        ValueState (F.qJIn ⊕ F.qRIn) (F.qVC R) (F.qRowReg × W)) : SAttackC F R W B
  /-- A coherent query to `G` or `J`. -/
  | query {B} [instB : Fintype B] (prior : SAttackC F R W B) (t : Tag) (enabled : B → Bool)
      (g : B → ValueState (F.qJIn ⊕ F.qRIn) (F.qVC R) (F.qRowReg × W) →ₗᵢ[ℂ]
        ValueState (F.qJIn ⊕ F.qRIn) (F.qVC R) (F.qRowReg × W)) : SAttackC F R W (B × Tag)
  /-- Measure a classical label. -/
  | measure {B M} [instB : Fintype B] [instM : Fintype M] [decM : DecidableEq M]
      (prior : SAttackC F R W B)
      (read : B → (F.qJIn ⊕ F.qRIn) × F.qVC R × (F.qRowReg × W) → M) :
      SAttackC F R W (B × M)
  /-- A classical decapsulation request. -/
  | classical {B} [instB : Fintype B] (prior : SAttackC F R W B)
      (ask : B → Ciphertext F.CT F.Salt) : SAttackC F R W (B × Option F.Sd)
  /-- A coherent RowXOF query on the histories where `enabled` holds. -/
  | row {B} [instB : Fintype B] (prior : SAttackC F R W B) (enabled : B → Bool) :
      SAttackC F R W B
namespace SAttackC
variable {F : FamSpec} {R : Type} [Fintype R] {W : Type} [Fintype W]
/-- Number of nodes of kind `k` (`G` queries, `J` queries, decapsulation requests). -/
def count (k : Kind) : {B : Type} → [Fintype B] → SAttackC F R W B → ℕ
  | _, _, .start => 0
  | _, _, .gate (instB := _) p _ => p.count k
  | _, _, .query (instB := _) p t _ _ => p.count k + if t.kind = k then 1 else 0
  | _, _, .measure (instB := _) (instM := _) (decM := _) p _ => p.count k
  | _, _, .classical (instB := _) p _ => p.count k + if k = .d then 1 else 0
  | _, _, .row (instB := _) p _ => p.count k
/-- Number of RowXOF query nodes. -/
def rowCount : {B : Type} → [Fintype B] → SAttackC F R W B → ℕ
  | _, _, .start => 0
  | _, _, .gate (instB := _) p _ => p.rowCount
  | _, _, .query (instB := _) p _ _ _ => p.rowCount
  | _, _, .measure (instB := _) (instM := _) (decM := _) p _ => p.rowCount
  | _, _, .classical (instB := _) p _ => p.rowCount
  | _, _, .row (instB := _) p _ => p.rowCount + 1
/-- **Lift to a generic attack** with one more workspace register `Ω` (as
`Gamgee.QCCA.SAttack.lift`): every gate acts as `g ⊗ id`, a RowXOF node becomes the
`ω`-controlled local gate `qRowOracle (U ω)`. -/
noncomputable def lift (Ω : Type) [Fintype Ω] (U : Ω → F.qRowTable) :
    {B : Type} → [Fintype B] → SAttackC F R W B →
      QAttack F.qJIn F.qRIn (F.qVC R) ((F.qRowReg × W) × Ω) (Ciphertext F.CT F.Salt)
        (Option F.Sd) B
  | _, _, .start => .start
  | _, _, .gate (instB := _) p g => .gate (p.lift Ω U) fun b => Gamgee.QCCA.blockDiag fun _ => g b
  | _, _, .query (instB := _) p t en g =>
      .query (p.lift Ω U) t en fun b => Gamgee.QCCA.blockDiag fun _ => g b
  | _, _, .measure (instB := _) (instM := _) (decM := _) p read =>
      .measure (p.lift Ω U) fun b q => read b (q.1, q.2.1, q.2.2.1)
  | _, _, .classical (instB := _) p ask => .classical (p.lift Ω U) ask
  | _, _, .row (instB := _) p en =>
      .gate (p.lift Ω U) fun b =>
        if en b then Gamgee.QCCA.blockDiag fun ω => F.qRowOracle (U ω) else LinearIsometry.id
end SAttackC
/-- **A quantum IND-CCA attacker on the specified KEM of a member, with encryption coins in `R`**
(as `Gamgee.QCCA.SQAdversary`): private workspace `W` behind the RowXOF register, histories
`Lab`, a unit starting state, a program and the output bit for each challenge. No classical coins:
any randomness is prepared and measured quantumly, so the start state is the attacker's own. -/
structure SQAdversaryC (F : FamSpec) (R : Type) [Fintype R] where
  /-- Private workspace. -/
  W : Type
  [fintypeW : Fintype W]
  /-- Outward classical histories. -/
  Lab : Type
  [fintypeLab : Fintype Lab]
  /-- Starting state. -/
  init : F.qSChal → ValueState (F.qJIn ⊕ F.qRIn) (F.qVC R) (F.qRowReg × W)
  /-- Starting states are unit vectors. -/
  norm_init : ∀ ch, ‖init ch‖ = 1
  /-- The program. -/
  prog : F.qSChal → SAttackC F R W Lab
  /-- The output bit. -/
  guess : F.qSChal → Lab → (F.qJIn ⊕ F.qRIn) × F.qVC R × (F.qRowReg × W) → Bool
attribute [instance] SQAdversaryC.fintypeW SQAdversaryC.fintypeLab
/-- **A quantum IND-CCA attacker on the specified KEM of a member** (as
`Gamgee.QCCA.SQAdversary`): `SQAdversaryC` with the seed coins `theta : Th`. -/
abbrev SQAdversary (F : FamSpec) := SQAdversaryC F F.Th
namespace SQAdversaryC
variable {F : FamSpec} {R : Type} [Fintype R]
/-- At most `qG` `G` queries, `qJ` `J` queries, `qD` decapsulation requests and `qRow` RowXOF
queries on every challenge. -/
def QueryBounded (A : SQAdversaryC F R) (qG qJ qD qRow : ℕ) : Prop :=
  ∀ ch, (A.prog ch).count .g ≤ qG ∧ (A.prog ch).count .j ≤ qJ ∧ (A.prog ch).count .d ≤ qD ∧
    (A.prog ch).rowCount ≤ qRow
/-- **The generic attacker obtained by lifting** (as `Gamgee.QCCA.SQAdversary.toQAdv`). -/
noncomputable def toQAdv {Ch Ω : Type} [Fintype Ω] (A : SQAdversaryC F R) (μ : PMF Ω)
    (chOf : Ch → F.qSChal) (U : Ch → Ω → F.qRowTable) :
    QAdversary F.qJIn F.qRIn (F.qVC R) (Ciphertext F.CT F.Salt) (Option F.Sd) Ch where
  W := (F.qRowReg × A.W) × Ω
  Lab := A.Lab
  init ch := Gamgee.QCCA.spread μ (A.init (chOf ch))
  norm_init ch := by rw [Gamgee.QCCA.norm_spread]; exact A.norm_init _
  prog ch := (A.prog (chOf ch)).lift Ω (U ch)
  guess ch l q := A.guess (chOf ch) l (q.1, q.2.1, q.2.2.1)
/-- `A` playing with the fixed RowXOF table `T`. -/
noncomputable def withRow (A : SQAdversaryC F R) (T : F.qRowTable) :
    QAdversary F.qJIn F.qRIn (F.qVC R) (Ciphertext F.CT F.Salt) (Option F.Sd) F.qSChal :=
  A.toQAdv (PMF.pure ()) id fun _ _ => T
end SQAdversaryC
section GameC
variable (F : FamSpec) (C : CoinSpec F) (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult)
  (hek : F.PKs → F.Sd)
/-- **The random oracles of the QROM game, coins from `C`**: the four uniform tables of the
generic game (`G`'s coins uniform on `C.R`) and an independent uniform RowXOF table. -/
noncomputable def romLawC : PMF (F.qTablesC C.R × F.qRowTable) :=
  (Probability.PMF.pi (F.kemC C α e hek).tableDist).bind fun t =>
    (unif F.qRowTable).map fun T => (t, T)
/-- **Simulated oracles, coins in `C.R`**. -/
noncomputable def simLawC {SG SJ SR : Type} (sG : OracleSim SG F.qJIn (F.Sd × C.R))
    (sJ : OracleSim SJ F.qRIn F.Sd) (sR : OracleSim SR F.qRowIn F.qRowVal) :
    PMF (F.qTablesC C.R × F.qRowTable) :=
  sG.dist.bind fun a => sJ.dist.bind fun c => sR.dist.map fun d =>
    (mkTable (fun x => (sG.eval a x).2) (fun x => (sG.eval a x).1) (fun _ => 0) (sJ.eval c),
      sR.eval d)
/-- **One run of the quantum IND-CCA game of a member with coins from `C`, for a given attacker per
RowXOF table**: the seeded quantum run with `F.kemC C` in place of `F.kem`. -/
noncomputable def qSeededRunWithC (τ : PMF (F.qTablesC C.R × F.qRowTable))
    (Aq : F.qRowTable →
      QAdversary F.qJIn F.qRIn (F.qVC C.R) (Ciphertext F.CT F.Salt) (Option F.Sd) F.qSChal)
    (x : F.KeyMat) (b : Bool) : PMF Bool :=
  τ.bind fun tF =>
    let S := F.kemC C α e hek
    let keys := Gamgee.FO.kgsMS (P := F.P)
      ((x.1.1, x.1.2), Matrix.of fun i j => tF.2 (x.1.1, i) j)
    (ProbComp.eval S.sampleMsg).bind fun mStar =>
    (ProbComp.eval S.sampleSalt).bind fun saltStar =>
    (ProbComp.eval S.toScheme.sampleKey).bind fun kRand =>
      let r := gOf tF.1 (S.toScheme.jointInput keys.1 mStar saltStar)
      let cStar : Ciphertext F.CT F.Salt := ⟨S.toScheme.pke.encDet keys.1 mStar r.coins, saltStar⟩
      (Aq tF.2).output foStep (S.qService keys.1 keys.2 x.2 cStar)
        (combine (gOf tF.1) (jOf tF.1))
        ⟨(keys.1.1, keys.1.2.2), cStar, if b then kRand else r.key⟩
/-- **One run of the quantum IND-CCA game of a member with coins from `C`**. -/
noncomputable def qSeededRunC (τ : PMF (F.qTablesC C.R × F.qRowTable)) (A : SQAdversaryC F C.R)
    (x : F.KeyMat) (b : Bool) : PMF Bool :=
  qSeededRunWithC F C α e hek τ A.withRow x b
/-- **The hidden-bit game with given key material, coins from `C`**. -/
noncomputable def qSeededGameWithC (τ : PMF (F.qTablesC C.R × F.qRowTable))
    (A : SQAdversaryC F C.R) (x : F.KeyMat) : PMF Bool :=
  (Probability.PMF.uniformOfFintype Bool).bind fun b =>
    (qSeededRunC F C α e hek τ A x b).map (· == b)
/-- **Winning probability in the real QROM IND-CCA game of a member with coins from `C`**:
uniform `seed_kem`, key material `xofS seed_kem`, uniform random oracles. -/
noncomputable def qSeededWinC (xofS : F.Sd → F.KeyMat) (A : SQAdversaryC F C.R) : ℝ :=
  pr ((unif F.Sd).bind fun dk => qSeededGameWithC F C α e hek (romLawC F C α e hek) A (xofS dk))
/-- The same with uniform key material. -/
noncomputable def qSeededIdealWinC (A : SQAdversaryC F C.R) : ℝ :=
  pr ((unif F.KeyMat).bind (qSeededGameWithC F C α e hek (romLawC F C α e hek) A))
end GameC
section Game
variable (F : FamSpec) (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult)
  (xofBytes : F.Th → F.EncBytes) (hek : F.PKs → F.Sd)
/-- **Simulated oracles** (as `Gamgee.QCCA.simLaw`; it does not depend on the expander, so it
keeps its own body, equal to `simLawC` at any seed coins). -/
noncomputable def simLaw {SG SJ SR : Type} (sG : OracleSim SG F.qJIn (F.Sd × F.Th))
    (sJ : OracleSim SJ F.qRIn F.Sd) (sR : OracleSim SR F.qRowIn F.qRowVal) :
    PMF (F.qTables × F.qRowTable) :=
  sG.dist.bind fun a => sJ.dist.bind fun c => sR.dist.map fun d =>
    (mkTable (fun x => (sG.eval a x).2) (fun x => (sG.eval a x).1) (fun _ => 0) (sJ.eval c),
      sR.eval d)
/-- **The hidden-bit game with given key material** (as `Gamgee.QCCA.qSeededGameWith`);
`qSeededGameWithC` at the seed coins. -/
noncomputable def qSeededGameWith (τ : PMF (F.qTables × F.qRowTable)) (A : SQAdversary F)
    (x : F.KeyMat) : PMF Bool :=
  qSeededGameWithC F (F.seedCoins xofBytes) α e hek τ A x
/-- **Winning probability in the real QROM IND-CCA game of the specified KEM of a member**:
uniform `seed_kem`, key material `xofS seed_kem`, uniform random oracles; `qSeededWinC` at the
seed coins. -/
noncomputable def qSeededWin (xofS : F.Sd → F.KeyMat) (A : SQAdversary F) : ℝ :=
  qSeededWinC F (F.seedCoins xofBytes) α e hek xofS A
/-- The same with uniform key material; `qSeededIdealWinC` at the seed coins. -/
noncomputable def qSeededIdealWin (A : SQAdversary F) : ℝ :=
  qSeededIdealWinC F (F.seedCoins xofBytes) α e hek A
end Game
section GameBridge
variable (F : FamSpec) (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult)
  (xofBytes : F.Th → F.EncBytes) (hek : F.PKs → F.Sd)
end GameBridge
/-- RowXOF overwritten on the slice at `seed_ek` by the published matrix `M`. -/
def qOverwrite (F : FamSpec) (T : F.qRowTable) (seedEk : F.Sd) (M : Mat F.P.n) : F.qRowTable :=
  fun p => if p.1 = seedEk then M p.2 else T p
/-- **The RowXOF-programming reduction with encryption coins in `R`**: `progRow` for an attacker of
`SQAdversaryC F R`. -/
noncomputable def progRowC (F : FamSpec) {R : Type} [Fintype R] {SR : Type} [Fintype SR]
    (sR : OracleSim SR F.qRowIn F.qRowVal) (A : SQAdversaryC F R) :
    QAdv F.PK F.Sd F.Msg F.Salt F.Sd F.Salt F.CT F.Sd R :=
  A.toQAdv sR.dist (fun ch : F.qGChal => ⟨(ch.pk.1, ch.pk.2.2), ch.ct, ch.key⟩)
    fun ch ω => qOverwrite F (sR.eval ω) ch.pk.1 ch.pk.2.1
/-- **The RowXOF-programming reduction** (as `Gamgee.QCCA.progRow`): on `((seed_ek, M, S), c*, K*)` it
runs `A` on `((seed_ek, S), c*, K*)` and answers RowXOF with `qOverwrite (sR.eval ω) seed_ek M`,
the simulation seed `ω` held in a register prepared in `∑_ω √(sR.dist ω) |ω⟩`. Feasible with `sR`
a polynomial of degree `< 4 qRow` over a field of polynomial size. -/
noncomputable def progRow (F : FamSpec) {SR : Type} [Fintype SR]
    (sR : OracleSim SR F.qRowIn F.qRowVal) (A : SQAdversary F) :
    QAdv F.PK F.Sd F.Msg F.Salt F.Sd F.Salt F.CT F.Sd F.Th :=
  progRowC F sR A
namespace FamSpec
variable (F : FamSpec)
open Classical in
/-- **First collision test, coins from `C`**: draw uniform coins `r'`, accept when the bytes give
the encryption randomness of `r'`. -/
noncomputable def qDColl1C (C : CoinSpec F) : F.EncBytes → PMF Bool :=
  fun β => (unif C.R).map fun r' => decide (F.sampEnc β = F.sampEnc (C.toBytes r'))
/-- **First collision test** (as `Gamgee.QCCA.DColl1`): draw a uniform seed `θ'`, accept when the
bytes give the encryption randomness of `θ'`. Fixed: one expander call and two sampler runs.
`qDColl1C` at the seed coins. -/
noncomputable def qDColl1 (xofBytes : F.Th → F.EncBytes) : F.EncBytes → PMF Bool :=
  F.qDColl1C (F.seedCoins xofBytes)
open Classical in
/-- **Second collision test** (as `Gamgee.QCCA.DColl2`): draw uniform bytes, accept when both give
the same encryption randomness. -/
noncomputable def qDColl2 : F.EncBytes → PMF Bool :=
  fun β => (unif F.EncBytes).map fun β' => decide (F.sampEnc β = F.sampEnc β')
/-- `P_uu` (as for gamgee128): two independent runs of the member's sampler on uniform
bytes give the same randomness. -/
noncomputable def qCollUU : ℝ := pr ((unif F.EncBytes).bind F.qDColl2)
section Shadow
variable (W : ExplicitCoinPKE.QCpaWeights F.PK F.Msg F.CT)
/-- A reference ciphertext. -/
def qC₀ : F.CT := (0, 0)
/-- `Pr[stage 1 outputs mm]`. -/
noncomputable def qMarg (pk : F.PK) (mm : F.Msg × F.Msg) : ℝ≥0∞ :=
  W.w pk mm F.qC₀ true + W.w pk mm F.qC₀ false
theorem qMarg_eq (pk : F.PK) (mm : F.Msg × F.Msg) (c : F.CT) :
    F.qMarg W pk mm = W.w pk mm c true + W.w pk mm c false :=
  W.noSignal pk mm F.qC₀ c
/-- Stage 1's output distribution. -/
noncomputable def qFirst (pk : F.PK) : PMF (F.Msg × F.Msg) :=
  PMF.ofFintype (F.qMarg W pk) (W.total pk F.qC₀)
/-- `Pr[stage 2 outputs true on c | stage 1 output mm]`. -/
noncomputable def qAcc (pk : F.PK) (mm : F.Msg × F.Msg) (c : F.CT) : ℝ≥0∞ :=
  W.w pk mm c true / F.qMarg W pk mm
theorem qAcc_le_one (pk : F.PK) (mm : F.Msg × F.Msg) (c : F.CT) : F.qAcc W pk mm c ≤ 1 := by
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul, F.qMarg_eq W pk mm c]
  exact le_self_add
/-- The state of the shadow: an acceptance function on ciphertexts. -/
def qShadowSt : Type := {f : F.CT → ℝ≥0∞ // ∀ c, f c ≤ 1}
/-- **The classical shadow of a quantum IND-CPA attacker on the theta-PKE** (as
`Gamgee.QCCA.qShadow`): stage 1 draws `mm` with the attacker's stage-1 law and keeps
`c ↦ Pr[stage 2 accepts c | mm]`; stage 2 outputs that bit. -/
noncomputable def qShadow : Gamgee.FO.CpaAttacker F.P F.Pos F.Msg F.Sd F.qShadowSt where
  choose pk := (F.qFirst W pk).bind fun mm =>
    PMF.pure (mm.1, mm.2, ⟨F.qAcc W pk mm, F.qAcc_le_one W pk mm⟩)
  guess f c := Gamgee.Quantum.bern (f.1 c) (f.2 c)
/-- **The weights averaged over the public seed** (as `Gamgee.QCCA.seedAvg`). -/
noncomputable def qSeedAvg : Gamgee.Quantum.TwoStageWeights F.P F.Pos F.Msg where
  w pk mm c b := ∑ sd : F.Sd, (Fintype.card F.Sd : ℝ≥0∞)⁻¹ * W.w (sd, pk.1, pk.2) mm c b
  noSignal pk mm c c' := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun sd _ => ?_
    rw [← mul_add, ← mul_add, W.noSignal (sd, pk.1, pk.2) mm c c']
  total pk c := by
    have h : ∀ mm : F.Msg × F.Msg,
        (∑ sd : F.Sd, (Fintype.card F.Sd : ℝ≥0∞)⁻¹ * W.w (sd, pk.1, pk.2) mm c true) +
          ∑ sd : F.Sd, (Fintype.card F.Sd : ℝ≥0∞)⁻¹ * W.w (sd, pk.1, pk.2) mm c false =
        ∑ sd : F.Sd, (Fintype.card F.Sd : ℝ≥0∞)⁻¹ *
          (W.w (sd, pk.1, pk.2) mm c true + W.w (sd, pk.1, pk.2) mm c false) := fun mm => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun sd _ => (mul_add _ _ _).symm
    calc _ = ∑ mm : F.Msg × F.Msg, ∑ sd : F.Sd, (Fintype.card F.Sd : ℝ≥0∞)⁻¹ *
          (W.w (sd, pk.1, pk.2) mm c true + W.w (sd, pk.1, pk.2) mm c false) :=
          Finset.sum_congr rfl fun mm _ => h mm
      _ = ∑ sd : F.Sd, (Fintype.card F.Sd : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun sd _ => ?_
          rw [← Finset.mul_sum, W.total, mul_one]
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _)
end Shadow
/-- **The bound of the family QCCA theorem** (after the key-expander term), the family form of
`Gamgee.QCCA.qccaBound`, with `δ` the failure rate, `aCpa = xofAdv(DCpa(B))`, `ε` the encryption
sampler's distance (`EncClose ε`), `aColl = xofAdv(D_1) + xofAdv(D_2)` and `cUU` a bound on
`P_uu`:

```
  2 qJ √(1 / |Salt|)                                            guessing sigma (O2H)
+ (8 (qG + qD + 1)² + 8 (qG + 1)²) δ                            decryption failure
+ 2 √((qG + 1) (2 (aCpa + ε + a epsK + b epsC)                  challenge step: IND-CPA of B,
               + 4 qG / |Msg|                                   guessing the message,
               + |Msg| (aColl + cUU + 2^-n)))                   ciphertext collisions
```

`|Salt| = 2^saltBits` is the number of values of the secret rejection seed `sigma`, which has the
salt's length (the first line is not about the public salt); `|Msg|` the number of KEM messages, `a` key rows, `b = n1 c` encryption
rows, `n` the row length. The collision line is multiplied by `|Msg|`, so its hypothesis is on
`|Msg| · xofAdv(D_i)`. -/
noncomputable def qccaBound (qG qJ qD : ℕ) (δ aCpa ε epsK epsC aColl cUU : ℝ) : ℝ :=
  2 * qJ * Real.sqrt (1 / 2 ^ F.saltBits)
  + (8 * (qG + qD + 1) ^ 2 + 8 * (qG + 1) ^ 2) * δ
  + 2 * Real.sqrt ((qG + 1) * (2 * (aCpa + ε + (F.P.a * epsK + F.P.b * epsC))
      + 4 * qG / (Fintype.card F.Msg : ℝ)
      + (Fintype.card F.Msg : ℝ) * (aColl + cUU + 1 / 2 ^ F.P.n)))
end FamSpec
section Agreement
open Gamgee.CPA (P128)
variable (α : Concrete.GF256) (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult)
  (xofBytes : CCA.Sd → CCA.EncBytes) (hek : CCA.PKs → CCA.Sd)
end Agreement
end Gamgee.Fam
end
section
open scoped ENNReal
namespace Gamgee.Fam
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Cslib.Quantum Cslib.Quantum.QROM
open Gamgee.CPA (KeyRows Rand Mat Vec pr advK1 advC1 BKH BK BCH BC)
open Gamgee.HQCRelation (unif)
open Gamgee.DFR.Asym (famParams famBound)
/-- **RowXOF programming** (as for gamgee128, for every member): with uniform key
material and uniform oracles, the specified KEM's QROM game played by `A` has the winning
probability of the published-matrix KEM's QROM IND-CCA game played by `progRow F sR A`, for every
RowXOF simulation `sR` perfect against `2 qRow` reads. It holds for every member, and the gamgee128
programming statement is its instance at `spec128`. -/
def SeededProgramming : Prop :=
  ∀ (F : FamSpec) (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult)
    (xofBytes : F.Th → F.EncBytes) (hek : F.PKs → F.Sd) (A : SQAdversary F) (qG qJ qD qRow : ℕ),
    A.QueryBounded qG qJ qD qRow →
    ∀ {SR : Type} [Fintype SR] (sR : OracleSim SR F.qRowIn F.qRowVal), SimPerfect sR (2 * qRow) →
      qSeededIdealWin F α e xofBytes hek A = (F.kem α e xofBytes hek).qIndCcaWin (progRow F sR A)
/-- **The QROM IND-CCA bound for one member and one choice of `α`, `e` and hashes** (the body of
`Gamgee128QCca`, for every member), with the failure rate `δ`, the encryption sampler's distance
`ε` and the collision bound `cUU` as parameters. For every quantum attacker `A` with at most `qG`
`G` queries, `qJ` `J` queries, `qD` decapsulation requests and `qRow` RowXOF queries, and every
choice of polynomial-simulation data, let `B` be the explicit IND-CPA attacker of the proof (the
generic `qCpaReduction` with the polynomial simulations, run on `progRow`); if each of the `a`
single-row and `b` single-column steps on `B` has advantage at most `epsK`, resp. `epsC`, then
`|Pr[A wins] - 1/2|` is at most the key-expander term plus `F.qccaBound` (see there for its five
lines). -/
def QCcaBoundAt (F : FamSpec) (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult)
    (xofS : F.Sd → F.KeyMat) (hek : F.PKs → F.Sd) (xofBytes : F.Th → F.EncBytes)
    (δ ε cUU : ℝ) : Prop :=
  ∀ (A : SQAdversary F) (qG qJ qD qRow : ℕ), A.QueryBounded qG qJ qD qRow →
    ∀ (tc : PolyTable F.qJIn F.Th) (th : PolyTable (Ciphertext F.CT F.Salt) F.Sd)
      (tj : PolyTable F.qRIn F.Sd) (tg : PolyTable F.qJIn (F.Sd × F.Th))
      (tRow : PolyTable F.qRowIn F.qRowVal) (epsK epsC : ℝ),
      let B := (F.kem α e xofBytes hek).qCpaReduction (polyBSim qG qJ qD tc th tj tg)
        (progRow F (polySim tRow.F (2 * (2 * qRow)) tRow.emb tRow.r) A)
      (∀ i < F.P.a, advK1 F.P (BKH (BK (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) i) ≤
        epsK) →
      (∀ j < F.P.b, advC1 F.P (BCH (BC (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) j) ≤
        epsC) →
        |qSeededWin F α e xofBytes hek xofS A - 1 / 2| ≤
          F.prgKAdv xofS (qSeededGameWith F α e xofBytes hek
            (simLaw F (polySim tg.F (2 * (qG + 2 * qD + 1)) tg.emb tg.r)
              (polySim tj.F (2 * (qJ + 2 * qD)) tj.emb tj.r)
              (polySim tRow.F (2 * (qRow + F.P.n)) tRow.emb tRow.r)) A) +
          F.qccaBound qG qJ qD δ (F.xofAdv xofBytes (F.gameDCpaOf α e (F.qShadow B))) ε epsK epsC
            (F.xofAdv xofBytes (F.qDColl1 xofBytes) + F.xofAdv xofBytes F.qDColl2) cUU
/-- **The QROM IND-CCA bound for one member, coins from `C`** (as `QCcaBoundAt`, with `F.kemC C`,
`progRowC`, the generic game and the coin advantages `C.adv`). -/
def QCcaBoundAtC (F : FamSpec) (C : CoinSpec F) (α : F.S)
    (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (xofS : F.Sd → F.KeyMat) (hek : F.PKs → F.Sd)
    (δ ε cUU : ℝ) : Prop :=
  ∀ (A : SQAdversaryC F C.R) (qG qJ qD qRow : ℕ), A.QueryBounded qG qJ qD qRow →
    ∀ (tc : PolyTable F.qJIn C.R) (th : PolyTable (Ciphertext F.CT F.Salt) F.Sd)
      (tj : PolyTable F.qRIn F.Sd) (tg : PolyTable F.qJIn (F.Sd × C.R))
      (tRow : PolyTable F.qRowIn F.qRowVal) (epsK epsC : ℝ),
      let B := (F.kemC C α e hek).qCpaReduction (polyBSim qG qJ qD tc th tj tg)
        (progRowC F (polySim tRow.F (2 * (2 * qRow)) tRow.emb tRow.r) A)
      (∀ i < F.P.a, advK1 F.P (BKH (BK (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) i) ≤
        epsK) →
      (∀ j < F.P.b, advC1 F.P (BCH (BC (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) j) ≤
        epsC) →
        |qSeededWinC F C α e hek xofS A - 1 / 2| ≤
          F.prgKAdv xofS (qSeededGameWithC F C α e hek
            (simLawC F C (polySim tg.F (2 * (qG + 2 * qD + 1)) tg.emb tg.r)
              (polySim tj.F (2 * (qJ + 2 * qD)) tj.emb tj.r)
              (polySim tRow.F (2 * (qRow + F.P.n)) tRow.emb tRow.r)) A) +
          F.qccaBound qG qJ qD δ (C.adv (F.gameDCpaOf α e (F.qShadow B))) ε epsK epsC
            (C.adv (F.qDColl1C C) + C.adv F.qDColl2) cUU
/-- **QROM IND-CCA security of every member of the Gamgee family at `famParams r`.**

For every member `F` whose failure-model parameters are `famParams r` (any symbol field, message
symbols, seed and salt lengths and encryption sampler), every bound `ε` on its sampler's distance
from ideal (`EncClose ε`) and `cUU` on its sampler collisions (`P_uu`), every Reed-Solomon
generator `α` that is nonzero with distinct powers below `n1`, every symbol bijection `e` and
every key expander, public-key hash and encryption-byte expander, `QCcaBoundAt` holds with the
failure rate `δ = famBound r` (`Gamgee.DFR.Asym.famBound`, machine-checked for every `r ≥ 2`,
ideal sampling, no expander term). Written out, for every quantum attacker `A` and simulation
data, with `B` the explicit IND-CPA attacker:

```
|Pr[A wins] - 1/2| ≤ prgKAdv xofS (D_key(A))                             key expander
  + 2 qJ √(1 / |Salt|)                                                   guessing sigma
  + (8 (qG + qD + 1)² + 8 (qG + 1)²) famBound r                          decryption failure
  + 2 √((qG + 1) (2 (xofAdv(DCpa(B)) + ε + a epsK + b epsC)              passive security
                 + 4 qG / |Msg|                                          guessing the message
                 + |Msg| (xofAdv(D_1) + xofAdv(D_2) + cUU + 2^-n)))      ciphertext collisions
```

**Assumptions a reader must accept**, as for gamgee128: the key expander is pseudorandom against
the efficient `D_key(A)`; the fixed expander tests `D_1`, `D_2` have small advantage **times
`|Msg|`** (the collision line sits under the embedded message: for the byte members, `|Msg| =
2^(128 r)`, so the hypothesis is `2^(128 r) · xofAdv(D_i)` small, plausible against an expander
with `256 r`-bit seeds); `xofAdv(DCpa(B))`, `epsK`, `epsC` are small for `B` (decision decoding).

**Where it ends.** In decision decoding by distinguishers built from one run of `B`. The chain to
search decoding is separate; its quantum key-coin step uses the reduction's own bit-string
coins of width `d(r)`, not an exact key sampler.

**Feasibility.** Every reduction is a fixed construction from `A` and public data; every random
function a reduction needs is a polynomial of degree below `2 q` over a field of polynomial size
(as many bits per element as the oracle's input or output).

**Useful range.** The binding term is the failure line, a constant of the failure proof, not the
length rules: `famBound r` is `2^-2r` for `r < 8` and `2^-6r` from `r = 8`, so with `qD` small
next to `q` the failure line is about `16 q² · 2^-2r` (useless in practice for `r = 2` to `7`)
and, from `r = 8`, about `16 q² · 2^-6r`, below `1/2` for fewer than about `2^(3 r - 2.5)`
queries. The message-guessing cap of
gamgee128 disappears: with `16 r`-byte messages it is about `q · 2^(2 - 64 r)`, and the
`σ` term `q · 2^(1 - 64 r)` with `128 r`-bit salts. A usable concrete bound at a particular size
would need a failure certificate for that size, as gamgee128 has. -/
def GamgeeFamQCca (r : ℕ) : Prop :=
  2 ≤ r → ∀ F : FamSpec, F.G = famParams r → ∀ ε cUU : ℝ, F.EncClose ε → F.qCollUU ≤ cUU →
    ∀ α : F.S, α ≠ 0 → (∀ i j : ℕ, i < F.G.n1 → j < F.G.n1 → α ^ i = α ^ j → i = j) →
    ∀ (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (xofS : F.Sd → F.KeyMat) (hek : F.PKs → F.Sd)
      (xofBytes : F.Th → F.EncBytes),
      QCcaBoundAt F α e xofS hek xofBytes (famBound r) ε cUU
end Gamgee.Fam
end
section
namespace Gamgee.Fam
open Filter Topology
open Gamgee.DFR.Asym (famParams famParamsAt famBound)
/-- **The rate function** `2^(-m w)` at family index `r`, `w = 66 r` (`= (famParams r).w`). -/
noncomputable def asymRate (m : ℝ) (r : ℕ) : ℝ := (2 : ℝ) ^ (-(m * (66 * (r : ℝ))))
/-- **`ExpSmall c C f`**: `f r ≤ C 2^(-c w)` (`w = 66 r`) for every family index `r ≥ 8`. -/
def ExpSmall (c C : ℝ) (f : ℕ → ℝ) : Prop := ∀ r, 8 ≤ r → f r ≤ C * asymRate c r
section Statements
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Cslib.Quantum Cslib.Quantum.QROM
open Gamgee.CPA (Params pr advK1 advC1 BKH BK BCH BC)
open Gamgee.FO (SP)
open Gamgee.S2D (p0 lChoice lChoiceC)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC)
open Gamgee.Quantum (qMixKLazy qMixCLazy)
/-- **Classical asymptotic statement, decision form** (follows from `GamgeeFamCca r` for `r ≥ 8`).
Take one member `F r` of `famParams r` per index `r` (sampler within `2^-(60 r + 38)` of ideal, `256 r`-bit seeds,
`128 r`-bit salts, byte message symbols), one generator, hash functions and seeded attacker `A r`
per index, with at most `q r` `G` and `J` queries. **Assumed**, at one rate `c` and one constant `C`
for all `r ≥ 8`: the per-step decision advantages `epsK r`, `epsC r` of the `a + b` distinguishers
built from `cpaB qRow A` (decoders built from the attacker), the key-expander term and the
hash-expander term are `ExpSmall c C`. **Concluded**: for every `r ≥ 8`,
`|Pr[A r wins] - 1/2| ≤ (q r + 1) (1204 r + 8) (C + 1) 2^(-min(c, 1/11) w)`, `w = 66 r`. The
polynomial factors are explicit: `q + 1` from the queries, `1204 r + 8 ≥ 2 (a + b) + 8` from the
hybrid steps (`a ≤ 512 r`, `b = 90 r`), `C + 1` from the constants. Meaningful for `c > 0` and
polynomially many queries. At best (`c ≥ 1/11`, rate `2^(-6 r)`) the right-hand side is below `1/2`
exactly when `q r + 1 < 2^(6 r - 1) / ((1204 r + 8) (C + 1))`; with `C = 0` that is about `2^33.8`
queries at `r = 8`, `2^57.2` at `r = 12`, `2^80.8` at `r = 16` and `2^175.8` at `r = 32`. The range
of about `2^(6 r - 1)` queries belongs to the per-member bound `GamgeeFamCca r`, whose terms are
kept separate. -/
def GamgeeFamCcaAsymptotic : Prop :=
  ∀ (F : ℕ → FamSpec), (∀ r, 8 ≤ r → (F r).G = famParams r) →
    (∀ r, 8 ≤ r → (F r).EncClose (1 / 2 ^ (60 * r + 38))) →
    (∀ r, 8 ≤ r → (F r).sdBits = 256 * r) →
    (∀ r, 8 ≤ r → (F r).thetaBits = 256 * r) →
    (∀ r, 8 ≤ r → (F r).saltBits = 128 * r) → (∀ r, 8 ≤ r → Fintype.card (F r).MsgSym = 256) →
    ∀ (α : ∀ r, (F r).S), (∀ r, 8 ≤ r → α r ≠ 0) →
    (∀ r, 8 ≤ r → ∀ i j, i < (F r).G.n1 → j < (F r).G.n1 → α r ^ i = α r ^ j → i = j) →
    ∀ (e : ∀ r, (F r).S ≃ ReedMuller.code (F r).G.m (F r).G.mult)
      (xofS : ∀ r, (F r).Sd → (F r).KeyMat) (hek : ∀ r, (F r).PKs → (F r).Sd)
      (xofBytes : ∀ r, (F r).Th → (F r).EncBytes) (A : ∀ r, (F r).SeededAdversary)
      (q qRO qJ qRow : ℕ → ℕ), (∀ r, qRO r ≤ q r) → (∀ r, qJ r ≤ q r) →
      (∀ r ω, (F r).gameJointBounded ((A r).run ω) (qRO r)) →
      (∀ r ω, (F r).gameRejectionBounded ((A r).run ω) (qJ r)) →
      (∀ r ω, (F r).gameRowBounded ((A r).run ω) (qRow r)) →
      ∀ (c C : ℝ), 0 ≤ C → ∀ (epsK epsC : ℕ → ℝ),
        (∀ r, ∀ i < (F r).P.a, advK1 (F r).P (BKH (BK ((F r).code (α r) (e r))
          (SP ((F r).cpaB (α r) (e r) (xofBytes r) (hek r) (qRow r) (A r)))) i) ≤ epsK r) →
        (∀ r, ∀ j < (F r).P.b, advC1 (F r).P (BCH (BC ((F r).code (α r) (e r))
          (SP ((F r).cpaB (α r) (e r) (xofBytes r) (hek r) (qRow r) (A r)))) j) ≤ epsC r) →
        ExpSmall c C epsK → ExpSmall c C epsC →
        ExpSmall c C (fun r => (F r).prgKAdv (xofS r)
          ((F r).gameSeededGameWith (α r) (e r) (xofBytes r) (hek r) (A r))) →
        ExpSmall c C (fun r => (F r).xofAdv (xofBytes r)
          ((F r).DCpa (α r) (e r) (xofBytes r) (hek r) (qRow r) (A r))) →
        ∀ r, 8 ≤ r →
          |pr ((F r).seededGuessGame (α r) (e r) (xofBytes r) (hek r) (xofS r) (A r)) - 1 / 2| ≤
            (q r + 1) * (1204 * r + 8) * (C + 1) * asymRate (min c (1 / 11)) r
/-- The mask parameter of the classical search form: `e0 = 16 (a + b) (C + 1) 2^(-c w)`. -/
noncomputable def asymE0 (P : Params) (C c : ℝ) (r : ℕ) : ℝ :=
  16 * ((P.a : ℝ) + P.b) * (C + 1) * asymRate c r
/-- **Quantum asymptotic statement, decision form** (follows from `GamgeeFamQCca r` for `r ≥ 8`).
One member `F r` of `famParams r` per index (sampler within `2^-(60 r + 38)` of ideal, `P_uu ≤ 2^-(10000 r²)`, `256 r`-bit
seeds, `128 r`-bit salts, byte message symbols), one quantum attacker `A r` per index with at most
`q r` `G`, `J` queries and decapsulation requests, and any simulation data. **Assumed**, at one rate
`c ≥ 0` and constant `C`: the per-step decision advantages on the explicit IND-CPA attacker `B r`,
the key-expander term, the hash-expander term of `DCpa(B r)` and **`2^(128 r)` times** the collision
tests `xofAdv(D_1) + xofAdv(D_2)` are `ExpSmall c C`. **Concluded**: for every `r ≥ 8`,
`|Pr[A r wins] - 1/2| ≤ (q r + 1) (2408 r + 29) (C + 1) 2^(-min(c, 1/11) w / 2)`. Meaningful for
`c > 0` and polynomially many queries. At best (`c ≥ 1/11`, rate `2^(-3 r)`) the right-hand side is
below `1/2` exactly when `q r + 1 < 2^(3 r - 1) / ((2408 r + 29) (C + 1))`; with `C = 0` that is
about `434` queries at `r = 8`, `2^20.2` at `r = 12`, `2^31.8` at `r = 16` and `2^78.8` at `r = 32`.
The range of about `2^(3 r - 2.5)` queries belongs to the per-member bound `GamgeeFamQCca r`, whose
terms are kept separate. Covers attackers with quantum advice (decision form). -/
def GamgeeFamQCcaAsymptotic : Prop :=
  ∀ (F : ℕ → FamSpec), (∀ r, 8 ≤ r → (F r).G = famParams r) →
    (∀ r, 8 ≤ r → (F r).EncClose (1 / 2 ^ (60 * r + 38))) →
    (∀ r, 8 ≤ r → (F r).qCollUU ≤ 1 / 2 ^ (10000 * r ^ 2)) →
    (∀ r, 8 ≤ r → (F r).sdBits = 256 * r) →
    (∀ r, 8 ≤ r → (F r).thetaBits = 256 * r) →
    (∀ r, 8 ≤ r → (F r).saltBits = 128 * r) → (∀ r, 8 ≤ r → Fintype.card (F r).MsgSym = 256) →
    ∀ (α : ∀ r, (F r).S), (∀ r, 8 ≤ r → α r ≠ 0) →
    (∀ r, 8 ≤ r → ∀ i j, i < (F r).G.n1 → j < (F r).G.n1 → α r ^ i = α r ^ j → i = j) →
    ∀ (e : ∀ r, (F r).S ≃ ReedMuller.code (F r).G.m (F r).G.mult)
      (xofS : ∀ r, (F r).Sd → (F r).KeyMat) (hek : ∀ r, (F r).PKs → (F r).Sd)
      (xofBytes : ∀ r, (F r).Th → (F r).EncBytes) (A : ∀ r, SQAdversary (F r))
      (q qG qJ qD qRow : ℕ → ℕ), (∀ r, qG r ≤ q r) → (∀ r, qJ r ≤ q r) → (∀ r, qD r ≤ q r) →
      (∀ r, (A r).QueryBounded (qG r) (qJ r) (qD r) (qRow r)) →
      ∀ (tc : ∀ r, PolyTable (F r).qJIn (F r).Th)
        (th : ∀ r, PolyTable (Ciphertext (F r).CT (F r).Salt) (F r).Sd)
        (tj : ∀ r, PolyTable (F r).qRIn (F r).Sd)
        (tg : ∀ r, PolyTable (F r).qJIn ((F r).Sd × (F r).Th))
        (tRow : ∀ r, PolyTable (F r).qRowIn (F r).qRowVal),
      let B := fun r => ((F r).kem (α r) (e r) (xofBytes r) (hek r)).qCpaReduction
        (polyBSim (qG r) (qJ r) (qD r) (tc r) (th r) (tj r) (tg r))
        (progRow (F r) (polySim (tRow r).F (2 * (2 * qRow r)) (tRow r).emb (tRow r).r) (A r))
      ∀ (c C : ℝ), 0 ≤ c → 0 ≤ C → ∀ (epsK epsC : ℕ → ℝ),
        (∀ r, ∀ i < (F r).P.a, advK1 (F r).P (BKH (BK ((F r).code (α r) (e r))
          (Gamgee.Quantum.shadow ((F r).qSeedAvg (B r)))) i) ≤ epsK r) →
        (∀ r, ∀ j < (F r).P.b, advC1 (F r).P (BCH (BC ((F r).code (α r) (e r))
          (Gamgee.Quantum.shadow ((F r).qSeedAvg (B r)))) j) ≤ epsC r) →
        ExpSmall c C epsK → ExpSmall c C epsC →
        ExpSmall c C (fun r => (F r).prgKAdv (xofS r) (qSeededGameWith (F r) (α r) (e r)
          (xofBytes r) (hek r)
          (simLaw (F r) (polySim (tg r).F (2 * (qG r + 2 * qD r + 1)) (tg r).emb (tg r).r)
            (polySim (tj r).F (2 * (qJ r + 2 * qD r)) (tj r).emb (tj r).r)
            (polySim (tRow r).F (2 * (qRow r + (F r).P.n)) (tRow r).emb (tRow r).r)) (A r))) →
        ExpSmall c C (fun r => (F r).xofAdv (xofBytes r)
          ((F r).gameDCpaOf (α r) (e r) ((F r).qShadow (B r)))) →
        ExpSmall c C (fun r => 2 ^ (128 * r) * ((F r).xofAdv (xofBytes r)
          ((F r).qDColl1 (xofBytes r)) + (F r).xofAdv (xofBytes r) (F r).qDColl2)) →
        ∀ r, 8 ≤ r →
          |qSeededWin (F r) (α r) (e r) (xofBytes r) (hek r) (xofS r) (A r) - 1 / 2| ≤
            (q r + 1) * (2408 * r + 29) * (C + 1) * asymRate (min c (1 / 11) / 2) r
/-- The mask parameter of the quantum search form: `e0 = 32 (a + b) (C + 1) 2^(-c w)`. -/
noncomputable def asymQE0 (P : Params) (C c : ℝ) (r : ℕ) : ℝ :=
  32 * ((P.a : ℝ) + P.b) * (C + 1) * asymRate c r
section NullAttacker
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM)
open Gamgee.CPA (BK BC BKH BCH advK1 advC1 K1_real K1_ideal C1_real C1_ideal)
end NullAttacker
end Statements
end Gamgee.Fam
end
section
open Finset
open Gamgee.HQCRelation (WVec wt unif)
open Gamgee.CPA (Params KeyRows pr)
namespace Gamgee.Fam
/-- Key-sampler candidates: `cb`-byte little-endian words (spec: `cb = 3`). -/
abbrev KeyCand (cb : ℕ) := Fin (2 ^ (8 * cb))
/-- The rejection threshold `thr = ⌊2^(8 cb) / n⌋ n` (spec section 2). -/
def keyThr (n cb : ℕ) : ℕ := 2 ^ (8 * cb) / n * n
/-- The sampler's state: the finished rows and the current row, each a list of positions in
acceptance order. -/
abbrev KeySt := List (List ℕ) × List ℕ
/-- **One candidate**, for a run of `rows` rows. While fewer than `rows` rows are finished, `c`
is accepted when `c < thr` and `c mod n` is not in the current row; the row is finished when it
reaches `w` positions. Otherwise the state is unchanged. -/
def keyStep (P : Params) (cb rows : ℕ) (st : KeySt) (c : KeyCand cb) : KeySt :=
  if st.1.length < rows ∧ (c : ℕ) < keyThr P.n cb ∧ (c : ℕ) % P.n ∉ st.2 then
    if st.2.length + 1 = P.w then (st.1 ++ [st.2 ++ [(c : ℕ) % P.n]], [])
    else (st.1, st.2 ++ [(c : ℕ) % P.n])
  else st
/-- The sampler's state after a list of candidates, from no rows. -/
def keyRun (P : Params) (cb rows : ℕ) (cs : List (KeyCand cb)) : KeySt :=
  cs.foldl (keyStep P cb rows) ([], [])
/-- A list of positions as a bit vector of length `n` (`write_support_to_vector`). -/
def supVec (n : ℕ) (l : List ℕ) : Fin n → ZMod 2 := fun j => if (j : ℕ) ∈ l then 1 else 0
/-- The key rows from a final state: `some (Y, X)` when `2a` rows are finished (row `i` of `Y`
is finished row `i`, row `i` of `X` is finished row `a + i`), `none` otherwise. -/
def keyOut (P : Params) (st : KeySt) : Option (KeyRows P × KeyRows P) :=
  if h : st.1.length = 2 * P.a ∧ ∀ (i : ℕ) (hi : i < st.1.length), wt (supVec P.n st.1[i]) = P.w
  then
    some (fun i => ⟨supVec P.n (st.1[(i : ℕ)]'(by omega)), h.2 _ (by omega)⟩,
      fun i => ⟨supVec P.n (st.1[P.a + (i : ℕ)]'(by omega)), h.2 _ (by omega)⟩)
  else none
/-- **The key sampler on a budget of `L` candidates**: `some (Y, X)`, or `none` when the
candidates run out. -/
def keySampL (P : Params) (cb L : ℕ) (s : Fin L → KeyCand cb) : Option (KeyRows P × KeyRows P) :=
  keyOut P (keyRun P cb (2 * P.a) (List.ofFn s))
/-- **The chance that the budget runs out** on uniform candidates. -/
noncomputable def keyFail (P : Params) (cb L : ℕ) : ℝ :=
  pr ((unif (Fin L → KeyCand cb)).bind fun s => PMF.pure (keySampL P cb L s).isNone)
/-- **Exactness of the key sampler**: on uniform candidates, every pair of key-row matrices
`(Y, X)` comes out with probability `(1 - keyFail) / |KeyRows|^2`. -/
def KeySampExact (P : Params) (cb L : ℕ) : Prop :=
  ∀ k : KeyRows P × KeyRows P,
    pr ((unif (Fin L → KeyCand cb)).bind fun s => PMF.pure (decide (keySampL P cb L s = some k))) =
      (1 - keyFail P cb L) / (Fintype.card (KeyRows P) : ℝ) ^ 2
section Run
variable (P : Params) (cb rows : ℕ)
end Run
section Exact
variable (P : Params) (cb rows : ℕ)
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
/-- Key material `((seed_ek, (X, Y)), sigma)` over seed type `Sd` and salt type `Salt`. -/
abbrev KeyMatOf (P : Params) (Sd Salt : Type) := (Sd × (KeyRows P × KeyRows P)) × Salt
/-- The `L` candidates read by the key sampler. -/
abbrev KeyCands (cb L : ℕ) := Fin L → KeyCand cb
/-- The fixed key rows used when the budget runs out. -/
noncomputable def keyFallback : KeyRows P := Classical.choice (Fam.nonempty_keyRows P)
/-- `(X, Y)` from the sampler's output `(Y, X)`, the fallback rows on `none`. -/
noncomputable def keyRowsOf : Option (KeyRows P × KeyRows P) → KeyRows P × KeyRows P
  | some k => (k.2, k.1)
  | none => (keyFallback P, keyFallback P)
/-- **The specified chain** from the three hash functions: `seed_kem` to
`(seed_ek, sigma, candidates)` with `(seed_pke, sigma) = h1 seed_kem`,
`(seed_dk, seed_ek) = hI seed_pke` and candidates `h3 seed_dk`. -/
def keyChain (h1 : Sd → Sd × Salt) (hI : Sd → Sd × Sd) (h3 : Sd → KeyCands cb L) (s : Sd) :
    Sd × Salt × KeyCands cb L :=
  ((hI (h1 s).1).2, (h1 s).2, h3 (hI (h1 s).1).1)
/-- Key material from the chain's output: the key sampler on the candidates. -/
noncomputable def keyOfChain (z : Sd × Salt × KeyCands cb L) : KeyMatOf P Sd Salt :=
  ((z.1, keyRowsOf P (keySampL P cb L z.2.2)), z.2.1)
/-- **Real key generation**: `seed_kem` to key material through the specified chain. -/
noncomputable def realXofS (h1 : Sd → Sd × Salt) (hI : Sd → Sd × Sd) (h3 : Sd → KeyCands cb L) :
    Sd → KeyMatOf P Sd Salt :=
  fun s => keyOfChain P cb L (keyChain cb L h1 hI h3 s)
/-- **PRG advantage** of a test `D` against a function `g` of a uniform secret seed:
`|Pr[D(g(uniform seed))] - Pr[D(uniform output)]|`. -/
noncomputable def prgAdv {T : Type} [Fintype T] [Nonempty T] (g : Sd → T) (D : T → PMF Bool) : ℝ :=
  |pr ((unif Sd).bind fun s => D (g s)) - pr ((unif T).bind D)|
/-- The test against `h1`: finish the chain with `hI`, `h3` and the key sampler, then run `D`. -/
noncomputable def keyD1 (hI : Sd → Sd × Sd) (h3 : Sd → KeyCands cb L)
    (D : KeyMatOf P Sd Salt → PMF Bool) : Sd × Salt → PMF Bool :=
  fun p => D (keyOfChain P cb L ((hI p.1).2, p.2, h3 (hI p.1).1))
/-- The test against `hI`: a uniform `sigma`, then `h3` and the key sampler, then `D`. -/
noncomputable def keyDI (h3 : Sd → KeyCands cb L) (D : KeyMatOf P Sd Salt → PMF Bool) :
    Sd × Sd → PMF Bool :=
  fun q => (unif Salt).bind fun σ => D (keyOfChain P cb L (q.2, σ, h3 q.1))
/-- The test against `h3`: uniform `seed_ek` and `sigma`, the key sampler on the candidates,
then `D`. -/
noncomputable def keyD3 (D : KeyMatOf P Sd Salt → PMF Bool) : KeyCands cb L → PMF Bool :=
  fun c => (unif Sd).bind fun ek => (unif Salt).bind fun σ => D (keyOfChain P cb L (ek, σ, c))
end Chain
section Bound
variable (P : Params) (cb L : ℕ) {Sd Salt : Type} [Fintype Sd] [Nonempty Sd] [Fintype Salt]
  [Nonempty Salt]
end Bound
namespace FamSpec
variable (F : FamSpec) (cb L : ℕ)
/-- Real key generation of a member: `realXofS` at the member's parameters and types. -/
noncomputable def realXofS (h1 : F.Sd → F.Sd × F.Salt) (hI : F.Sd → F.Sd × F.Sd)
    (h3 : F.Sd → KeyCands cb L) : F.Sd → F.KeyMat :=
  Fam.realXofS F.P cb L h1 hI h3
/-- The three PRG terms and the failure term that replace `prgKAdv` for a member. -/
noncomputable def realKeyTerm (h1 : F.Sd → F.Sd × F.Salt) (hI : F.Sd → F.Sd × F.Sd)
    (h3 : F.Sd → KeyCands cb L) (D : F.KeyMat → PMF Bool) : ℝ :=
  prgAdv h1 (keyD1 F.P cb L hI h3 D) + prgAdv hI (keyDI F.P cb L h3 D)
    + prgAdv h3 (keyD3 F.P cb L D) + keyFail F.P cb L
end FamSpec
end Gamgee.Fam
namespace Gamgee.CCA
open Gamgee.Fam (KeyCands prgAdv keyD1 keyDI keyD3 keyFail)
open Gamgee.CPA (P128)
variable (cb L : ℕ)
/-- Real key generation of `gamgee128`. -/
noncomputable def realXofS (h1 : Sd → Sd × Salt) (hI : Sd → Sd × Sd) (h3 : Sd → KeyCands cb L) :
    Sd → KeyMat :=
  Fam.realXofS P128 cb L h1 hI h3
/-- The three PRG terms and the failure term that replace `prgKAdv` for `gamgee128`. -/
noncomputable def realKeyTerm (h1 : Sd → Sd × Salt) (hI : Sd → Sd × Sd) (h3 : Sd → KeyCands cb L)
    (D : KeyMat → PMF Bool) : ℝ :=
  prgAdv h1 (keyD1 P128 cb L hI h3 D) + prgAdv hI (keyDI P128 cb L h3 D)
    + prgAdv h3 (keyD3 P128 cb L D) + keyFail P128 cb L
end Gamgee.CCA
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
/-- The parameter set `gamgee192`. -/
def gamgee192 : Params where
  n := 49152
  w := 98
  wr := 98
  a := 128
  c := 3
  mult := 3
  n1 := 40
  row := row3
  col := col3
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller Asym
/-- The parameters of `gamgee192` with the 24-symbol message. -/
def G192 : Asym.GParams := { Asym.toG gamgee192 with k := 24 }
end Gamgee.DFR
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
/-- **Classical IND-CCA, search form, every member at `famParams r`, `r ≥ 8`.** For a member with
a sampler within `2^-(60 r + 38)` of ideal, `256 r`-bit seeds, `128 r`-bit salts and byte message symbols (with polynomial
seed and salt lengths the program's coin count is polynomial), and an attacker `A` whose tape is
`cA` fair coins (`eTape`) and whose queries are bounded (`qRO`, `qJ` at most `q`; `qD`
decapsulations; `qRow` RowXOF queries): the decoders are built from the named coin program
`searchCpaBProg F α e xofBytes hek 8 qRow A eTape qRO qJ qD`, which realises the passive attacker
`SP (cpaB qRow A)` with `searchC1 F 8` and `cA + searchC2 F qRO qJ qD qRow` coins. For every choice
of decoder coins, if the key and ciphertext decoders built from that program, the key-expander term
and the hash-expander term are at most `C 2^(-c w)`, then
`|Pr[A wins] - 1/2| ≤ (q + 1) (1204 r + 8) (9632 r + 3) (C + 1) 2^(-min(c, 1/11) w)` (the factor
`9632 r + 3` is the search-to-decision loss).

**Useful range.** At best (`c ≥ 1/11`) the bound is below `1/2` exactly when
`q + 1 < 2^(6 r - 1) / ((1204 r + 8) (9632 r + 3) (C + 1))`; at `C = 0` that is about `2^17.5`
queries at `r = 8`, `2^40.4` at `r = 12`, `2^63.5` at `r = 16` and `2^157.5` at `r = 32`. For the
concrete range of about `2^(6 r - 1)` queries, use the decision form at one member,
`gamgeeFam_cca r`. -/
def GamgeeFamCcaSearch (r : ℕ) : Prop :=
  8 ≤ r → ∀ F : FamSpec, F.G = famParams r → F.EncClose (1 / 2 ^ (60 * r + 38)) →
    F.sdBits = 256 * r → F.thetaBits = 256 * r → F.saltBits = 128 * r → Fintype.card F.MsgSym = 256 →
    ∀ α : F.S, α ≠ 0 → (∀ i j : ℕ, i < F.G.n1 → j < F.G.n1 → α ^ i = α ^ j → i = j) →
    ∀ (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (xofS : F.Sd → F.KeyMat) (hek : F.PKs → F.Sd)
      (xofBytes : F.Th → F.EncBytes) (A : F.SeededAdversary) (q qRO qJ qRow : ℕ),
      qRO ≤ q → qJ ≤ q →
      (∀ ω, F.gameJointBounded (A.run ω) qRO) → (∀ ω, F.gameRejectionBounded (A.run ω) qJ) →
      (∀ ω, F.gameRowBounded (A.run ω) qRow) →
      ∀ c C : ℝ, 0 ≤ C → ∀ qD : ℕ, (∀ ω, searchDecapsBounded F (A.run ω) qD) →
      ∀ {cA : ℕ} (eTape : A.Coins ≃ Coin cA), searchFairTape F A eTape →
      ∀ {cK cC : ℕ}
        (eK : Coin cK ≃ CoinsK F.P (famWidth r) (searchC1 F 8) (cA + searchC2 F qRO qJ qD qRow))
        (eC : Coin cC ≃ CoinsC F.P (famWidth r) (searchC1 F 8) (cA + searchC2 F qRO qJ qD qRow))
        (βK βC : ℝ),
        mixWinK F.P.w (lChoice F.P.n (asymE0 F.P C c r)) F.P.a
          (DKc (F.code α e) (searchCpaBProg F α e xofBytes hek 8 qRow A eTape qRO qJ qD)
            (famWidth r) eK) ≤ βK →
        mixWinC F.P.wr (lChoiceC F.P.n (asymE0 F.P C c r)) F.P.b
          (DCc (F.code α e) (searchCpaBProg F α e xofBytes hek 8 qRow A eTape qRO qJ qD)
            (famWidth r) eC) ≤ βC →
        βK ≤ C * asymRate c r → βC ≤ C * asymRate c r →
        F.prgKAdv xofS (F.gameSeededGameWith α e xofBytes hek A) ≤ C * asymRate c r →
        F.xofAdv xofBytes (F.DCpa α e xofBytes hek qRow A) ≤ C * asymRate c r →
        |pr (F.seededGuessGame α e xofBytes hek xofS A) - 1 / 2| ≤
          (q + 1) * (1204 * r + 8) * (9632 * r + 3) * (C + 1) * asymRate (min c (1 / 11)) r
/-- **QROM IND-CCA, search form, every member at `famParams r`, `r ≥ 8`** (cached decoders;
attackers whose start state can be prepared again, as `Gamgee128QCcaSearch`). For a member with
a sampler within `2^-(60 r + 38)` of ideal, `P_uu ≤ 2^-(10000 r²)`, `256 r`-bit seeds, `128 r`-bit salts and byte
message symbols, every quantum attacker `A` within its query bounds and every choice of simulation tables: if the cached
key and ciphertext decoders built from the explicit IND-CPA attacker `B` (`searchQaccK`,
`searchQaccC` at `famWidth r`-bit words, masks `lChoice n e0`, `lChoiceC n e0`, `e0 = asymQE0`),
the key-expander term, the hash-expander term of `DCpa(B)` and `2^(128 r)` times the collision
tests are at most `C 2^(-c w)`, then
`|Pr[A wins] - 1/2| ≤ (q + 1) (2408 r + 29) (19264 r + 4) (C + 1) 2^(-min(c, 1/11) w / 2)`.

**Useful range.** The search loss `19264 r + 4` makes this bound informative only from about
`r = 12`: at `C = 0` and `c ≥ 1/11` it is above `1/2` for `r = 8` to `11` even with no queries,
and below `1/2` for about 4 queries at `r = 12`, `2^13.5` at `r = 16` and `2^59.5` at `r = 32`.
For the concrete range of about `2^(3 r - 2.5)` queries, use the decision form at one member,
`gamgeeFam_qcca r`.

**What the decoder hypothesis covers.** The hypothesis bounds a mixture defined from `A`'s
acceptance probabilities; it describes a runnable decoder only when `A`'s start state can be
prepared again; nothing formal restricts `A`. -/
def GamgeeFamQCcaSearch (r : ℕ) : Prop :=
  8 ≤ r → ∀ F : FamSpec, F.G = famParams r → F.EncClose (1 / 2 ^ (60 * r + 38)) →
    F.qCollUU ≤ 1 / 2 ^ (10000 * r ^ 2) → F.sdBits = 256 * r → F.thetaBits = 256 * r → F.saltBits = 128 * r →
    Fintype.card F.MsgSym = 256 →
    ∀ α : F.S, α ≠ 0 → (∀ i j : ℕ, i < F.G.n1 → j < F.G.n1 → α ^ i = α ^ j → i = j) →
    ∀ (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (xofS : F.Sd → F.KeyMat) (hek : F.PKs → F.Sd)
      (xofBytes : F.Th → F.EncBytes) (A : SQAdversary F) (q qG qJ qD qRow : ℕ),
      qG ≤ q → qJ ≤ q → qD ≤ q → A.QueryBounded qG qJ qD qRow →
      ∀ (tc : PolyTable F.qJIn F.Th) (th : PolyTable (Ciphertext F.CT F.Salt) F.Sd)
        (tj : PolyTable F.qRIn F.Sd) (tg : PolyTable F.qJIn (F.Sd × F.Th))
        (tRow : PolyTable F.qRowIn F.qRowVal) (c C : ℝ), 0 ≤ c → 0 ≤ C → ∀ βK βC : ℝ,
      let B := (F.kem α e xofBytes hek).qCpaReduction (polyBSim qG qJ qD tc th tj tg)
        (progRow F (polySim tRow.F (2 * (2 * qRow)) tRow.emb tRow.r) A)
      qMixKLazy F.P.w (lChoice F.P.n (asymQE0 F.P C c r)) F.P.a
        (searchQaccK F (famWidth r) α e (F.qSeedAvg B)) ≤ βK →
      qMixCLazy F.P.wr (lChoiceC F.P.n (asymQE0 F.P C c r)) F.P.b
        (searchQaccC F (famWidth r) α e (F.qSeedAvg B)) ≤ βC →
      βK ≤ C * asymRate c r → βC ≤ C * asymRate c r →
      F.prgKAdv xofS (qSeededGameWith F α e xofBytes hek
        (simLaw F (polySim tg.F (2 * (qG + 2 * qD + 1)) tg.emb tg.r)
          (polySim tj.F (2 * (qJ + 2 * qD)) tj.emb tj.r)
          (polySim tRow.F (2 * (qRow + F.P.n)) tRow.emb tRow.r)) A) ≤ C * asymRate c r →
      F.xofAdv xofBytes (F.gameDCpaOf α e (F.qShadow B)) ≤ C * asymRate c r →
      2 ^ (128 * r) * (F.xofAdv xofBytes (F.qDColl1 xofBytes) + F.xofAdv xofBytes F.qDColl2) ≤
        C * asymRate c r →
      |qSeededWin F α e xofBytes hek xofS A - 1 / 2| ≤
        (q + 1) * (2408 * r + 29) * (19264 * r + 4) * (C + 1) * asymRate (min c (1 / 11) / 2) r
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
/-- **The QROM IND-CCA bound for one member with a merged hash** (`QCcaBoundAtC` at
`F.byteCoins`, with the coin advantages written as `0`). For every quantum attacker `A` with at
most `qG` `G'` queries, `qJ` `J` queries, `qD` decapsulation requests and `qRow` RowXOF queries,
and every choice of polynomial-simulation data, let `B` be the explicit IND-CPA attacker of the
proof (the generic `qCpaReduction` with the polynomial simulations, run on `progRowC`); if each of
the `a` single-row and `b` single-column steps on `B` has advantage at most `epsK`, resp. `epsC`,
then

```
|Pr[A wins] - 1/2| ≤ prgKAdv xofS (D_key(A))                             key expander
  + 2 qJ √(1 / |Salt|)                                                   guessing sigma
  + (8 (qG + qD + 1)² + 8 (qG + 1)²) δ                                    decryption failure
  + 2 √((qG + 1) (2 (ε + a epsK + b epsC)                                passive security
                 + 4 qG / |Msg|                                          guessing the message
                 + |Msg| (cUU + 2^-n)))                                  ciphertext collisions
```

(`F.qccaBound qG qJ qD δ 0 ε epsK epsC 0 cUU`).

**Feasibility.** The two coin-dependent simulation tables are polynomials of degree below `2 q`
over `GF(2^m)`, `m` the larger of the output bit length and `⌈log₂ |input|⌉`:

* the coin table `tc` outputs encryption bytes: `8 encBytes` bits;
* `G'`'s table `tg` outputs `(K, encryption bytes)`: `sdBits + 8 encBytes` bits.

For the real members `specE r`, `encBytes = 2 b wr 8 (r + 1) = 95040 r² (r + 1)`, so the coin table
has `760320 r² (r + 1)` bits per element and `G'`'s table `256 r + 760320 r² (r + 1)` (at `r = 1`:
`1520640` and `1520896`), polynomial in `r`. The other three tables are those of the seed model. -/
def QCcaMergedAt (F : FamSpec) (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult)
    (xofS : F.Sd → F.KeyMat) (hek : F.PKs → F.Sd) (δ ε cUU : ℝ) : Prop :=
  ∀ (A : SQAdversaryC F F.EncBytes) (qG qJ qD qRow : ℕ), A.QueryBounded qG qJ qD qRow →
    ∀ (tc : PolyTable F.qJIn F.EncBytes) (th : PolyTable (Ciphertext F.CT F.Salt) F.Sd)
      (tj : PolyTable F.qRIn F.Sd) (tg : PolyTable F.qJIn (F.Sd × F.EncBytes))
      (tRow : PolyTable F.qRowIn F.qRowVal) (epsK epsC : ℝ),
      let B := (F.kemC F.byteCoins α e hek).qCpaReduction (polyBSim qG qJ qD tc th tj tg)
        (progRowC F (polySim tRow.F (2 * (2 * qRow)) tRow.emb tRow.r) A)
      (∀ i < F.P.a, advK1 F.P (BKH (BK (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) i) ≤
        epsK) →
      (∀ j < F.P.b, advC1 F.P (BCH (BC (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) j) ≤
        epsC) →
        |qSeededWinC F F.byteCoins α e hek xofS A - 1 / 2| ≤
          F.prgKAdv xofS (qSeededGameWithC F F.byteCoins α e hek
            (simLawC F F.byteCoins (polySim tg.F (2 * (qG + 2 * qD + 1)) tg.emb tg.r)
              (polySim tj.F (2 * (qJ + 2 * qD)) tj.emb tj.r)
              (polySim tRow.F (2 * (qRow + F.P.n)) tRow.emb tRow.r)) A) +
          F.qccaBound qG qJ qD δ 0 ε epsK epsC 0 cUU
/-- **QROM IND-CCA security of gamgee128 with a merged hash**: for every generator `α` of order
`255`, symbol bijection `e`, key expander and public-key hash, `QCcaMergedAt` at `spec128` with the
failure certificate `δ = 2^-133.7`, the sampler distance `ε = 2^-98` and `cUU = 2^-10000`. By
`qccaBound_spec128_merged` the bound is gamgee128's own
`Gamgee.QCCA.qccaBound qG qJ qD 0 0 epsK epsC 0`: the bound of `Gamgee128QCca` with every expander
term `0`.

**Stated on the family's objects.** The game, the attacker type and the KEM here are the family's
at `spec128` (`qSeededWinC`, `SQAdversaryC`, `spec128.kemC spec128.byteCoins`): gamgee128 has no
independently defined merged game. This differs from `gamgee128_qcca`, whose statement uses
gamgee128's own definitions.

**Positioning.** This model has no encryption seed: the theorem holds for every seed length,
including lengths at which the real scheme falls to a `2^thetaBits` seed search (try all seeds, match
`U`; the mask then gives `m`). It gives weaker assurance than the conservative theorems to a reader
who distrusts idealisation, since its link to real Gamgee rests on treating `G` followed by the
expander as one random oracle, which presumes a seed long enough (`256` bits for gamgee128). It
gives stronger assurance to a reader who trusts the random-oracle view but distrusts the expander
assumptions.

**Range.** As for `Gamgee128QCca`, the cap is set by message guessing inside the square root of
the challenge step (`2 √((qG + 1) · 4 qG / 2^128)`, about `qG / 2^62`), then the `σ` term
`qJ / 2^63`, then the failure line (about `qG² / 2^129.7` when `qD` is small next to `qG`): with
every attacker advantage `0` and `qJ = qG` the bound reaches `1/2` at about `2^60.4` hash
queries. The collision line is
`2^128 (2^-10000 + 2^-24704)`, negligible: no expander heuristic sets it. -/
def Gamgee128QCcaMerged : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult)
      (xofS : spec128.Sd → spec128.KeyMat) (hek : spec128.PKs → spec128.Sd),
      QCcaMergedAt spec128 α e xofS hek ((2 : ℝ) ^ (-(1337 : ℝ) / 10)) (1 / 2 ^ 98)
        (1 / 2 ^ 10000)
end Gamgee.Fam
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
/-- **A round-based attack on a member's KEM, coins in `R`, width `k`**: the nodes of `SAttackC`
with the `G`/`J` query register widened to `k` slots (index `PIdx k F.qJIn F.qRIn`, response
register `Fin k → F.qVC R`): `layer t` is `k` parallel coherent queries to `t`, `classical` sends
`k` decapsulation requests at once and receives `k` replies; `row` is one coherent RowXOF query
on the register `qRowReg`, as in `SAttackC`. The workspace is `qRowReg × W`. -/
inductive PSAttackC (F : FamSpec) (R : Type) [Fintype R] (k : ℕ) (W : Type) [Fintype W] :
    (B : Type) → [Fintype B] → Type 1
  /-- Nothing has happened yet. -/
  | start : PSAttackC F R k W Unit
  /-- A table-independent isometry selected by the history. -/
  | gate {B} [instB : Fintype B] (prior : PSAttackC F R k W B)
      (g : B → ValueState (PIdx k F.qJIn F.qRIn) (Fin k → F.qVC R) (F.qRowReg × W) →ₗᵢ[ℂ]
        ValueState (PIdx k F.qJIn F.qRIn) (Fin k → F.qVC R) (F.qRowReg × W)) :
      PSAttackC F R k W B
  /-- A layer of `k` coherent queries to `G` or `J`. -/
  | layer {B} [instB : Fintype B] (prior : PSAttackC F R k W B) (t : Tag) (enabled : B → Bool)
      (g : B → ValueState (PIdx k F.qJIn F.qRIn) (Fin k → F.qVC R) (F.qRowReg × W) →ₗᵢ[ℂ]
        ValueState (PIdx k F.qJIn F.qRIn) (Fin k → F.qVC R) (F.qRowReg × W)) :
      PSAttackC F R k W (B × Tag)
  /-- Measure a classical label. -/
  | measure {B M} [instB : Fintype B] [instM : Fintype M] [decM : DecidableEq M]
      (prior : PSAttackC F R k W B)
      (read : B → PIdx k F.qJIn F.qRIn × (Fin k → F.qVC R) × (F.qRowReg × W) → M) :
      PSAttackC F R k W (B × M)
  /-- A round of `k` decapsulation requests. -/
  | classical {B} [instB : Fintype B] (prior : PSAttackC F R k W B)
      (ask : B → Fin k → Ciphertext F.CT F.Salt) : PSAttackC F R k W (B × (Fin k → Option F.Sd))
  /-- A coherent RowXOF query on the histories where `enabled` holds. -/
  | row {B} [instB : Fintype B] (prior : PSAttackC F R k W B) (enabled : B → Bool) :
      PSAttackC F R k W B
namespace PSAttackC
variable {F : FamSpec} {R : Type} [Fintype R] {k : ℕ} {W : Type} [Fintype W]
/-- Number of nodes of kind `κ`: `G` layers, `J` layers, rounds of decapsulation requests. -/
def count (κ : Kind) : {B : Type} → [Fintype B] → PSAttackC F R k W B → ℕ
  | _, _, .start => 0
  | _, _, .gate (instB := _) p _ => p.count κ
  | _, _, .layer (instB := _) p t _ _ => p.count κ + if t.kind = κ then 1 else 0
  | _, _, .measure (instB := _) (instM := _) (decM := _) p _ => p.count κ
  | _, _, .classical (instB := _) p _ => p.count κ + if κ = .d then 1 else 0
  | _, _, .row (instB := _) p _ => p.count κ
/-- **Lift to a generic round-based program** with one more workspace register `Ω` (as
`SAttackC.lift`): every gate acts as `g ⊗ id`, a RowXOF node becomes the `ω`-controlled local gate
`qRowOracle (U ω)`. -/
noncomputable def lift (Ω : Type) [Fintype Ω] (U : Ω → F.qRowTable) :
    {B : Type} → [Fintype B] → PSAttackC F R k W B →
      QAttack (Fin k → F.qJIn) (Fin k → F.qRIn) (Fin k → F.qVC R) ((F.qRowReg × W) × Ω)
        (Fin k → Ciphertext F.CT F.Salt) (Fin k → Option F.Sd) B
  | _, _, .start => .start
  | _, _, .gate (instB := _) p g => .gate (p.lift Ω U) fun b => Gamgee.QCCA.blockDiag fun _ => g b
  | _, _, .layer (instB := _) p t en g =>
      .query (p.lift Ω U) t en fun b => Gamgee.QCCA.blockDiag fun _ => g b
  | _, _, .measure (instB := _) (instM := _) (decM := _) p read =>
      .measure (p.lift Ω U) fun b q => read b (q.1, q.2.1, q.2.2.1)
  | _, _, .classical (instB := _) p ask => .classical (p.lift Ω U) ask
  | _, _, .row (instB := _) p en =>
      .gate (p.lift Ω U) fun b =>
        if en b then Gamgee.QCCA.blockDiag fun ω => F.qRowOracle (U ω) else LinearIsometry.id
end PSAttackC
/-- **One run of a round-based attacker on a member's KEM** (one challenge): workspace `W` behind
the RowXOF register, histories `Lab`, a unit start state, a program and the output bit. -/
structure PSRun (F : FamSpec) (R : Type) [Fintype R] (k : ℕ) where
  /-- Private workspace. -/
  W : Type
  [fintypeW : Fintype W]
  /-- Outward classical histories. -/
  Lab : Type
  [fintypeLab : Fintype Lab]
  /-- Start state. -/
  init : ValueState (PIdx k F.qJIn F.qRIn) (Fin k → F.qVC R) (F.qRowReg × W)
  /-- The start state is a unit vector. -/
  norm_init : ‖init‖ = 1
  /-- The program. -/
  prog : PSAttackC F R k W Lab
  /-- The output bit. -/
  guess : Lab → PIdx k F.qJIn F.qRIn × (Fin k → F.qVC R) × (F.qRowReg × W) → Bool
attribute [instance] PSRun.fintypeW PSRun.fintypeLab
namespace PSRun
variable {F : FamSpec} {R : Type} [Fintype R] {k : ℕ}
/-- At most `dG` layers of `G` queries, `dJ` layers of `J` queries and `dD` rounds of
decapsulation requests. -/
def QueryBounded (P : PSRun F R k) (dG dJ dD : ℕ) : Prop :=
  P.prog.count .g ≤ dG ∧ P.prog.count .j ≤ dJ ∧ P.prog.count .d ≤ dD
/-- **The generic round-based run obtained by lifting** (as `SQAdversaryC.toQAdv`): the RowXOF
table `U ω` with `ω ~ μ` in an extra register. -/
noncomputable def toRun {Ω : Type} [Fintype Ω] (P : PSRun F R k) (μ : PMF Ω)
    (U : Ω → F.qRowTable) :
    ParRun k F.qJIn F.qRIn (F.qVC R) (Ciphertext F.CT F.Salt) (Option F.Sd) where
  W := (F.qRowReg × P.W) × Ω
  Lab := P.Lab
  init := Gamgee.QCCA.spread μ P.init
  norm_init := by rw [Gamgee.QCCA.norm_spread]; exact P.norm_init
  prog := P.prog.lift Ω U
  guess l q := P.guess l (q.1, q.2.1, q.2.2.1)
end PSRun
/-- **`P` presents `A` on a member's KEM**: for every RowXOF law `μ`, challenge map `chOf` and
RowXOF tables `U`, the generic attacker `A.toQAdv μ chOf U` (the form in which `progRowC` hands
`A` to the generic game) is presented (`Presents`, translation step `foEnc`) by the lifted runs
`(P (chOf ch)).toRun μ (U ch)`. -/
def FamPresents {F : FamSpec} {R : Type} [Fintype R] [AddCommGroup R] [DecidableEq R] {k : ℕ}
    (A : SQAdversaryC F R) (P : F.qSChal → PSRun F R k) : Prop :=
  ∀ (Ch Ω : Type) [Fintype Ω] (μ : PMF Ω) (chOf : Ch → F.qSChal) (U : Ch → Ω → F.qRowTable),
    Presents k foEnc (A.toQAdv μ chOf U) fun ch => (P (chOf ch)).toRun μ (U ch)
section Seq
variable {F : FamSpec} {R : Type} [Fintype R] [AddCommGroup R] [DecidableEq R] {k : ℕ}
  {W : Type} [Fintype W]
namespace SAttackC
end SAttackC
namespace PSAttackC
end PSAttackC
end Seq
namespace FamSpec
variable (F : FamSpec)
/-- **The bound of the family QCCA theorem for attackers presented in rounds of width `k`**, with
at most `dG` layers of `G` queries, `dJ` layers of `J` queries and `dD` rounds of decapsulation
requests (the other parameters as in `qccaBound`):

```
  2 dJ √(k / |Salt|)                                              guessing sigma (O2H, depth)
+ (4 (dG + dD + 1) + 4 (dG + 1)) √(k δ)                           decryption failure (depth)
+ 2 √((dG + 1) (2 (aCpa + ε + a epsK + b epsC)                    challenge step, prefactor depth
               + 4 (k dG) / |Msg|                                 guessing the message (total)
               + |Msg| (aColl + cUU + 2^-n)))                     ciphertext collisions
```

This is the generic `hopsBound dG dJ dD (k p) (k δ) + challengeBound dG cpa (k pM) |Msg| ε` with
`p = 1/|Salt|` and `pM = 1/|Msg|`, and at `k = 1` it is the square-root bound. The
decryption-failure line uses the depth-counted lemmas of Ambainis, Hamburg and Unruh (2019). -/
noncomputable def qccaBoundDepth (k dG dJ dD : ℕ) (δ aCpa ε epsK epsC aColl cUU : ℝ) : ℝ :=
  2 * dJ * Real.sqrt (k * (1 / 2 ^ F.saltBits))
  + (4 * (dG + dD + 1) + 4 * (dG + 1)) * Real.sqrt (k * δ)
  + 2 * Real.sqrt ((dG + 1) * (2 * (aCpa + ε + (F.P.a * epsK + F.P.b * epsC))
      + 4 * (k * dG) / (Fintype.card F.Msg : ℝ)
      + (Fintype.card F.Msg : ℝ) * (aColl + cUU + 1 / 2 ^ F.P.n)))
end FamSpec
/-- **The QROM IND-CCA bound for one member and one coin model `C`, depth form** (as
`QCcaBoundAtC`): for an attacker `A` with a presentation `P` in rounds of width `k` and depth
`(dG, dJ, dD)` (`FamPresents`), `A` making at most `k dG`, `k dJ`, `k dD` single queries and
requests and `qRow` RowXOF queries, `B`'s simulations (`polyBSim`) and the simulated game's tables
at those total counts, and the coin advantages of `B` bounded as in `QCcaBoundAtC`, the advantage
of `A` is at most the expander term plus `qccaBoundDepth k dG dJ dD`. -/
def QCcaDepthBoundAtC (F : FamSpec) (C : CoinSpec F) (α : F.S)
    (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (xofS : F.Sd → F.KeyMat) (hek : F.PKs → F.Sd)
    (δ ε cUU : ℝ) : Prop :=
  ∀ (A : SQAdversaryC F C.R) (k dG dJ dD qRow : ℕ) (P : F.qSChal → PSRun F C.R k),
    0 < k → FamPresents A P → (∀ ch, (P ch).QueryBounded dG dJ dD) →
    A.QueryBounded (k * dG) (k * dJ) (k * dD) qRow →
    ∀ (tc : PolyTable F.qJIn C.R) (th : PolyTable (Ciphertext F.CT F.Salt) F.Sd)
      (tj : PolyTable F.qRIn F.Sd) (tg : PolyTable F.qJIn (F.Sd × C.R))
      (tRow : PolyTable F.qRowIn F.qRowVal) (epsK epsC : ℝ),
      let B := (F.kemC C α e hek).qCpaReduction
        (polyBSim (k * dG) (k * dJ) (k * dD) tc th tj tg)
        (progRowC F (polySim tRow.F (2 * (2 * qRow)) tRow.emb tRow.r) A)
      (∀ i < F.P.a, advK1 F.P (BKH (BK (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) i) ≤
        epsK) →
      (∀ j < F.P.b, advC1 F.P (BCH (BC (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) j) ≤
        epsC) →
        |qSeededWinC F C α e hek xofS A - 1 / 2| ≤
          F.prgKAdv xofS (qSeededGameWithC F C α e hek
            (simLawC F C (polySim tg.F (2 * (k * dG + 2 * (k * dD) + 1)) tg.emb tg.r)
              (polySim tj.F (2 * (k * dJ + 2 * (k * dD))) tj.emb tj.r)
              (polySim tRow.F (2 * (qRow + F.P.n)) tRow.emb tRow.r)) A) +
          F.qccaBoundDepth k dG dJ dD δ (C.adv (F.gameDCpaOf α e (F.qShadow B))) ε epsK epsC
            (C.adv (F.qDColl1C C) + C.adv F.qDColl2) cUU
/-- **gamgee128, conservative model, depth form**: for every generator `α` of order `255`,
symbol bijection `e`, key expander, public-key hash and encryption-byte expander `xofBytes`,
`QCcaDepthBoundAtC` at `spec128` with the seed coins `spec128.seedCoins xofBytes`, the failure
rate `δ = xofAdv(DBad) + 2^-133.7`, `ε = 2^-98` and `cUU = 2^-10000`.

**Figures** (log2 of the bound, every attacker advantage `0`, `qJ = qG = q`, `dJ = dG = dD = d`,
`k = q/d` decapsulation requests per round):

| Case | sigma | failure | message | total |
|---|---|---|---|---|
| `k = 1`, `q = 2^64`, `qD = 2^64` | 1.0 | 0.7 | 2.0 | 2.9 |
| `k = 1`, `q = 2^80`, `qD = 2^64` | 17.0 | 16.2 | 18.0 | 18.8 |
| `d = 2^40`, `q = 2^64` (`k = 2^24`) | -11.0 | -11.3 | -10.0 | -9.1 |
| `d = 2^40`, `q = 2^64`, one decap. round (`≤ 2^24` requests) | -11.0 | -11.8 | -10.0 | -9.2 |
| `d = 2^40`, `q = 2^80` (`k = 2^40`) | -3.0 | -3.3 | -2.0 | -1.1 |
| `d = 2^64`, `q = 2^64` (`k = 1`) | 1.0 | 0.7 | 2.0 | 2.9 |
| `d = 2^64`, `q = 2^80` (`k = 2^16`) | 9.0 | 8.7 | 10.0 | 10.9 |
| check: `k = 1`, `d = q = 2^40` | -23.0 | -23.3 | -22.0 | -21.1 (the square-root bound) |

At MAXDEPTH `2^40` the bound is meaningful up to about `2^80` total queries. The CPA leg stays
below `2^-10` at `d = 2^40` when `aCpa + ε + 86 epsK + 90 epsC ≤ 2^-63` (against `2^-87` at
`q = 2^64` without depth). -/
def Gamgee128QCcaDepth : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult)
      (xofS : spec128.Sd → spec128.KeyMat) (hek : spec128.PKs → spec128.Sd)
      (xofBytes : spec128.Sd → spec128.EncBytes),
      QCcaDepthBoundAtC spec128 (spec128.seedCoins xofBytes) α e xofS hek
        ((spec128.seedCoins xofBytes).adv spec128.DBad + (2 : ℝ) ^ (-(1337 : ℝ) / 10))
        (1 / 2 ^ 98) (1 / 2 ^ 10000)
/-- **gamgee128, merged-hash model, depth form**: for every generator `α` of order `255`, symbol
bijection `e`, key expander and public-key hash, `QCcaDepthBoundAtC` at `spec128` with the byte
coins `spec128.byteCoins`, `δ = 2^-133.7`, `ε = 2^-98` and `cUU = 2^-10000` (the constants of
`Gamgee128QCcaMerged`). The three coin advantages in the bound are `0` at the byte coins.
Figures and caveats as for
`Gamgee128QCcaDepth`; the positioning of
the merged model is that of `Gamgee128QCcaMerged`. -/
def Gamgee128QCcaMergedDepth : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult)
      (xofS : spec128.Sd → spec128.KeyMat) (hek : spec128.PKs → spec128.Sd),
      QCcaDepthBoundAtC spec128 spec128.byteCoins α e xofS hek ((2 : ℝ) ^ (-(1337 : ℝ) / 10))
        (1 / 2 ^ 98) (1 / 2 ^ 10000)
end Gamgee.Fam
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
/-- **QROM IND-CCA security of the specified Gamgee KEM at `gamgee128`, chained to search
decoding.** As `Gamgee128QCca` (same quantifiers, same attacker `A`, same explicit IND-CPA
attacker `B`, same bound), except that the decision hypotheses `epsK`, `epsC` are replaced by the
hypotheses of the cached quantum search link at the
seed-averaged weights `seedAvg B`: for some `e0 > 0`, the quantum lazy (cached) key-row decoder
`qMixKLazy` and column decoder `qMixCLazy` built from `B` succeed with probability at most `βK`,
`βC`, below the thresholds `(1 - p0 n) e0 / 4 · qLoss128 / (2 a)` and `e0 / 4 · qLoss128 / (2 b)`.
The bound is `qccaBound` with `epsK = epsC = S`, `S = e0 + (p0 n - p0 n²) + p0 n + 2^-95`: its
passive-security term `86 epsK + 90 epsC` becomes `176 S`.

**Caveat.** The cached decoders make about `2 n 2^l` fresh runs of `B`, so of `A`: this chained
statement covers attackers whose start state can be prepared again (uniform attackers, or
attackers with classical advice). `Gamgee128QCca` itself has no such limit. The advice-tolerant
search link `Gamgee.Quantum.gamgee128_qgl` is not chained: it needs `B` realised as a
`CircuitAttacker`, which is not formalised. -/
def Gamgee128QCcaSearch : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult) (xofS : Sd → KeyMat)
      (hek : PKs → Sd) (xofBytes : Sd → EncBytes) (A : SQAdversary) (qG qJ qD qRow : ℕ),
      A.QueryBounded qG qJ qD qRow →
      ∀ (tc : PolyTable JIn Sd) (th : PolyTable (Ciphertext CT Salt) Sd) (tj : PolyTable RIn Sd)
        (tg : PolyTable JIn (Sd × Sd)) (tRow : PolyTable RowIn RowVal) (e0 βK βC : ℝ),
        let B := (gamgeeKEM α e xofBytes hek).qCpaReduction (polyBSim qG qJ qD tc th tj tg)
          (progRow (polySim tRow.F (2 * (2 * qRow)) tRow.emb tRow.r) A)
        0 < e0 →
        qMixKLazy P128.w (lChoice P128.n e0) P128.a (qaccK α e (seedAvg B)) ≤ βK →
        qMixCLazy P128.wr (lChoiceC P128.n e0) P128.b (qaccC α e (seedAvg B)) ≤ βC →
        βK < (1 - p0 P128.n) * e0 / 4 * qLoss128 / (2 * P128.a) →
        βC < e0 / 4 * qLoss128 / (2 * P128.b) →
          |qSeededWin α e xofBytes hek xofS A - 1 / 2| ≤
            prgKAdv xofS (qSeededGameWith α e xofBytes hek
              (simLaw (polySim tg.F (2 * (qG + 2 * qD + 1)) tg.emb tg.r)
                (polySim tj.F (2 * (qJ + 2 * qD)) tj.emb tj.r)
                (polySim tRow.F (2 * (qRow + P128.n)) tRow.emb tRow.r)) A) +
            qccaBound qG qJ qD (xofAdv xofBytes DBad) (xofAdv xofBytes (DCpaOf α e (qShadow B)))
              (e0 + (p0 P128.n - p0 P128.n * p0 P128.n) + p0 P128.n + 1 / 2 ^ 95)
              (e0 + (p0 P128.n - p0 P128.n * p0 P128.n) + p0 P128.n + 1 / 2 ^ 95)
              (xofAdv xofBytes (DColl1 xofBytes) + xofAdv xofBytes DColl2)
end Gamgee.QCCA
end
section
namespace Gamgee.Fam
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Cslib.Quantum Cslib.Quantum.QROM
open Gamgee.CPA (pr advK1 advC1 BKH BK BCH BC)
open Gamgee.S2D (p0 lChoice lChoiceC)
open Gamgee.Quantum (qMixKLazy qMixCLazy tLoss)
/-- **QROM IND-CCA security of one member with coins from `C`, chained to search decoding.** As
`QCcaBoundAtC` (same quantifiers, same attacker `A`, same explicit IND-CPA attacker `B`), except
that the decision hypotheses `epsK`, `epsC` are replaced by the hypotheses of the cached quantum
search link at the seed-averaged weights `F.qSeedAvg B` and `k`-bit sampler words: for some
`e0 > 0`, the quantum lazy (cached) key-row decoder `qMixKLazy` and column decoder `qMixCLazy`
built from `B` (`searchQaccK`, `searchQaccC`, masks `lChoice n e0`, `lChoiceC n e0`) succeed with
probability at most `βK`, `βC`, below the thresholds `(1 - p0 n) e0 / 4 * tLoss / (2 a)` and
`e0 / 4 * tLoss / (2 b)` (`tLoss = tLoss n (p0 n)`). The bound is `F.qccaBound` with
`epsK = epsC = S`, `S = e0 + (p0 n - p0 n * p0 n) + p0 n + η`: its passive-security term
`a epsK + b epsC` becomes `(a + b) S`.

**Hash queries.** `qG` bounds the attacker's queries to `G`, and the depth forms count its depth.
At a member whose `G` output is produced by two SHA3-512 calls (gamgee192 and gamgee256: the
second call, under domain byte `0x05`, extends theta), `qG` counts every SHA3-512 query on
`G`-shaped inputs under either domain byte (`0x00` or `0x05`); the two calls form one random oracle
with a 96-byte output by input separation.

**Caveat.** The cached decoders make about `2 n 2^l` fresh runs of `B`, so of `A`: this chained
statement covers attackers whose start state can be prepared again (uniform attackers, or
attackers with classical advice). `QCcaBoundAtC` itself has no such limit. -/
def QCcaSearchBoundAtC (F : FamSpec) (C : CoinSpec F) (α : F.S)
    (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (xofS : F.Sd → F.KeyMat) (hek : F.PKs → F.Sd)
    (δ ε cUU : ℝ) (k : ℕ) (η : ℝ) : Prop :=
  ∀ (A : SQAdversaryC F C.R) (qG qJ qD qRow : ℕ), A.QueryBounded qG qJ qD qRow →
    ∀ (tc : PolyTable F.qJIn C.R) (th : PolyTable (Ciphertext F.CT F.Salt) F.Sd)
      (tj : PolyTable F.qRIn F.Sd) (tg : PolyTable F.qJIn (F.Sd × C.R))
      (tRow : PolyTable F.qRowIn F.qRowVal) (e0 βK βC : ℝ),
      let B := (F.kemC C α e hek).qCpaReduction (polyBSim qG qJ qD tc th tj tg)
        (progRowC F (polySim tRow.F (2 * (2 * qRow)) tRow.emb tRow.r) A)
      let S := e0 + (p0 F.P.n - p0 F.P.n * p0 F.P.n) + p0 F.P.n + η
      0 < e0 →
      qMixKLazy F.P.w (lChoice F.P.n e0) F.P.a (searchQaccK F k α e (F.qSeedAvg B)) ≤ βK →
      qMixCLazy F.P.wr (lChoiceC F.P.n e0) F.P.b (searchQaccC F k α e (F.qSeedAvg B)) ≤ βC →
      βK < (1 - p0 F.P.n) * e0 / 4 * tLoss F.P.n (p0 F.P.n) / (2 * F.P.a) →
      βC < e0 / 4 * tLoss F.P.n (p0 F.P.n) / (2 * F.P.b) →
        |qSeededWinC F C α e hek xofS A - 1 / 2| ≤
          F.prgKAdv xofS (qSeededGameWithC F C α e hek
            (simLawC F C (polySim tg.F (2 * (qG + 2 * qD + 1)) tg.emb tg.r)
              (polySim tj.F (2 * (qJ + 2 * qD)) tj.emb tj.r)
              (polySim tRow.F (2 * (qRow + F.P.n)) tRow.emb tRow.r)) A) +
          F.qccaBound qG qJ qD δ (C.adv (F.gameDCpaOf α e (F.qShadow B))) ε S S
            (C.adv (F.qDColl1C C) + C.adv F.qDColl2) cUU
section
attribute [local irreducible] Gamgee.S2D.p0
end
end Gamgee.Fam
end
section
namespace Gamgee.Fam
open Gamgee.CPA (Adversary advK1 advC1 BKH BK BCH BC CPA pr
 )
open Gamgee.DFR (G192)
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Gamgee.FO (SP)
open Gamgee.HQCRelation (unif)
/-- **The gamgee192 member.** -/
noncomputable def spec192 : FamSpec :=
  mkSpec G192 (by decide) (by decide) Concrete.GF256 Concrete.GF256 id id (fun _ => rfl) 256 512 192 28
/-- **gamgee192, classical IND-CCA.** For every Reed-Solomon generator `α` of order 255, symbol
bijection `e`, key expander `xofS`, public-key hash `hek`, encryption-seed expander `xofBytes` and
attacker `A` making at most `qRO` queries to `G`, `qJ` to `J` and `qRow` to RowXOF: if each of the
128 single-row and 120 single-column decision steps of the CPA reduction has advantage at most
`epsK` and `epsC`, the guessing advantage is at most the key-expander term, twice the expander
term on the CPA distinguisher plus the sampler distance `2^-194`, twice the CPA sum, `qJ / 2^192`
for the salt, `qRO / 2^192` for message guessing, and `qRO` times the failure rate
`xofAdv(DBad) + 2^(-206.735)`. Modelling as in `CCA.Gamgee128Cca`, with 24-byte messages, 24-byte
salts and `sigma`, 32-byte keys, seeds and `h_ek`, and the 64-byte `theta`. -/
def Gamgee192Cca : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (xofS : spec192.Sd → spec192.KeyMat)
      (hek : spec192.PKs → spec192.Sd) (xofBytes : spec192.Th → spec192.EncBytes)
      (A : spec192.SeededAdversary) (qRO qJ qRow : ℕ),
      (∀ ω, spec192.gameJointBounded (A.run ω) qRO) →
      (∀ ω, spec192.gameRejectionBounded (A.run ω) qJ) →
      (∀ ω, spec192.gameRowBounded (A.run ω) qRow) →
      ∀ (epsK epsC : ℝ),
        (∀ i < 128, advK1 spec192.P
          (BKH (BK (spec192.code α e) (SP (spec192.cpaB α e xofBytes hek qRow A))) i) ≤ epsK) →
        (∀ j < 120, advC1 spec192.P
          (BCH (BC (spec192.code α e) (SP (spec192.cpaB α e xofBytes hek qRow A))) j) ≤ epsC) →
          |pr (spec192.seededGuessGame α e xofBytes hek xofS A) - 1 / 2| ≤
            spec192.prgKAdv xofS (spec192.gameSeededGameWith α e xofBytes hek A)
            + 2 * (spec192.xofAdv xofBytes (spec192.DCpa α e xofBytes hek qRow A) + 1 / 2 ^ 194)
            + 2 * (128 * epsK + 120 * epsC)
            + qJ / 2 ^ 192 + qRO / 2 ^ 192
            + qRO * (spec192.xofAdv xofBytes spec192.DBad + (2 : ℝ) ^ (-(206735 : ℝ) / 1000))
/-- **gamgee192, QROM IND-CCA, seed model.** For every generator `α` of order 255, symbol
bijection `e`, key expander, public-key hash and encryption-seed expander `xofBytes`:
`QCcaBoundAtC` at `spec192` with the seed coins (`theta` of 512 bits), failure rate
`xofAdv(DBad) + 2^(-206.735)`, sampler distance `2^-194` and `cUU = 2^-10000`. `qG` counts every
SHA3-512 query on `G`-shaped inputs under either domain byte (`0x00` or `0x05`); the two calls
form one random oracle with a 96-byte output by input separation. -/
def Gamgee192QCca : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (xofS : spec192.Sd → spec192.KeyMat)
      (hek : spec192.PKs → spec192.Sd) (xofBytes : spec192.Th → spec192.EncBytes),
      QCcaBoundAtC spec192 (spec192.seedCoins xofBytes) α e xofS hek
        ((spec192.seedCoins xofBytes).adv spec192.DBad + (2 : ℝ) ^ (-(206735 : ℝ) / 1000))
        (1 / 2 ^ 194) (1 / 2 ^ 10000)
/-- **gamgee192, QROM IND-CCA, seed model, depth form**: `QCcaDepthBoundAtC` with the constants
of `Gamgee192QCca`. `qG` and the depth `dG` count every SHA3-512 query, and its depth, on
`G`-shaped inputs under either domain byte (`0x00` or `0x05`); the two calls form one random
oracle with a 96-byte output by input separation. -/
def Gamgee192QCcaDepth : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (xofS : spec192.Sd → spec192.KeyMat)
      (hek : spec192.PKs → spec192.Sd) (xofBytes : spec192.Th → spec192.EncBytes),
      QCcaDepthBoundAtC spec192 (spec192.seedCoins xofBytes) α e xofS hek
        ((spec192.seedCoins xofBytes).adv spec192.DBad + (2 : ℝ) ^ (-(206735 : ℝ) / 1000))
        (1 / 2 ^ 194) (1 / 2 ^ 10000)
/-- **gamgee192, QROM IND-CCA, merged-hash model**: `QCcaMergedAt` at `spec192` with failure rate
`2^(-206.735)`, sampler distance `2^-194` and `cUU = 2^-10000`. `qG` counts every SHA3-512 query on
`G`-shaped inputs under either domain byte (`0x00` or `0x05`); the calls form one random oracle by
input separation, which in this model returns `K` together with the encryption bytes `EncBytes` -/
def Gamgee192QCcaMerged : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (xofS : spec192.Sd → spec192.KeyMat)
      (hek : spec192.PKs → spec192.Sd),
      QCcaMergedAt spec192 α e xofS hek ((2 : ℝ) ^ (-(206735 : ℝ) / 1000))
        (1 / 2 ^ 194) (1 / 2 ^ 10000)
/-- **gamgee192, QROM IND-CCA, merged-hash model, depth form**: `QCcaDepthBoundAtC` at the byte
coins with the constants of `Gamgee192QCcaMerged`. `qG` and the depth `dG` count every SHA3-512
query, and its depth, on `G`-shaped inputs under either domain byte (`0x00` or `0x05`); the calls
form one random oracle by input separation, which in this model returns `K` together with the
encryption bytes `EncBytes`. -/
def Gamgee192QCcaMergedDepth : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (xofS : spec192.Sd → spec192.KeyMat)
      (hek : spec192.PKs → spec192.Sd),
      QCcaDepthBoundAtC spec192 spec192.byteCoins α e xofS hek
        ((2 : ℝ) ^ (-(206735 : ℝ) / 1000)) (1 / 2 ^ 194) (1 / 2 ^ 10000)
section
attribute [local irreducible] Gamgee.S2D.p0
open Gamgee.CPA (AdvK1 AdvC1)
open Gamgee.S2D (p0 decWin decWinC lChoice lChoiceC)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC)
open Gamgee.Quantum (TwoStageWeights qCPAWin qMixKLazy qMixCLazy tLoss)
/-- **gamgee192, QROM IND-CCA chained to search decoding, seed model.** `QCcaSearchBoundAtC` at
`spec192` with the seed coins, the constants of `Gamgee192QCca`, 224-bit sampler words in the
search decoders and slack `2^-192`. `qG` and `dG` count every SHA3-512 query, and its depth, on
`G`-shaped inputs under either domain byte (`0x00` or `0x05`); the two calls form one random
oracle with a 96-byte output by input separation. The cached decoders re-run the
attacker, so this covers attackers whose start state can be prepared again (uniform attackers, or
attackers with classical advice). -/
def Gamgee192QCcaSearch : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (xofS : spec192.Sd → spec192.KeyMat)
      (hek : spec192.PKs → spec192.Sd) (xofBytes : spec192.Th → spec192.EncBytes),
      QCcaSearchBoundAtC spec192 (spec192.seedCoins xofBytes) α e xofS hek
        ((spec192.seedCoins xofBytes).adv spec192.DBad + (2 : ℝ) ^ (-(206735 : ℝ) / 1000))
        (1 / 2 ^ 194) (1 / 2 ^ 10000) 224 (1 / 2 ^ 192)
end
end Gamgee.Fam
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
/-- The parameter set `gamgee256`. -/
def gamgee256 : Params where
  n := 82944
  w := 130
  wr := 130
  a := 128
  c := 3
  mult := 3
  n1 := 56
  row := row3
  col := col3
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller Asym
/-- The parameters of `gamgee256` with the 32-symbol message. -/
def G256 : Asym.GParams := { Asym.toG gamgee256 with k := 32 }
end Gamgee.DFR
end
section
set_option exponentiation.threshold 600
namespace Gamgee.Fam
open Gamgee.CPA (Adversary advK1 advC1 BKH BK BCH BC CPA pr
 )
open Gamgee.DFR (G256)
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Gamgee.FO (SP)
open Gamgee.HQCRelation (unif)
/-- **The gamgee256 member.** -/
noncomputable def spec256 : FamSpec :=
  mkSpec G256 (by decide) (by decide) Concrete.GF256 Concrete.GF256 id id (fun _ => rfl) 256 512 256 36
/-- **gamgee256, classical IND-CCA.** For every Reed-Solomon generator `α` of order 255, symbol
bijection `e`, key expander `xofS`, public-key hash `hek`, encryption-seed expander `xofBytes` and
attacker `A` making at most `qRO` queries to `G`, `qJ` to `J` and `qRow` to RowXOF: if each of the
128 single-row and 168 single-column decision steps of the CPA reduction has advantage at most
`epsK` and `epsC`, the guessing advantage is at most the key-expander term, twice the expander
term on the CPA distinguisher plus the sampler distance `2^-257`, twice the CPA sum, `qJ / 2^256`
for the salt, `qRO / 2^256` for message guessing, and `qRO` times the failure rate
`xofAdv(DBad) + 2^(-265.414)`. Modelling as in `CCA.Gamgee128Cca`, with 32-byte messages, 32-byte
salts and `sigma`, 32-byte keys, seeds and `h_ek`, and the 64-byte `theta`. -/
def Gamgee256Cca : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (xofS : spec256.Sd → spec256.KeyMat)
      (hek : spec256.PKs → spec256.Sd) (xofBytes : spec256.Th → spec256.EncBytes)
      (A : spec256.SeededAdversary) (qRO qJ qRow : ℕ),
      (∀ ω, spec256.gameJointBounded (A.run ω) qRO) →
      (∀ ω, spec256.gameRejectionBounded (A.run ω) qJ) →
      (∀ ω, spec256.gameRowBounded (A.run ω) qRow) →
      ∀ (epsK epsC : ℝ),
        (∀ i < 128, advK1 spec256.P
          (BKH (BK (spec256.code α e) (SP (spec256.cpaB α e xofBytes hek qRow A))) i) ≤ epsK) →
        (∀ j < 168, advC1 spec256.P
          (BCH (BC (spec256.code α e) (SP (spec256.cpaB α e xofBytes hek qRow A))) j) ≤ epsC) →
          |pr (spec256.seededGuessGame α e xofBytes hek xofS A) - 1 / 2| ≤
            spec256.prgKAdv xofS (spec256.gameSeededGameWith α e xofBytes hek A)
            + 2 * (spec256.xofAdv xofBytes (spec256.DCpa α e xofBytes hek qRow A) + 1 / 2 ^ 257)
            + 2 * (128 * epsK + 168 * epsC)
            + qJ / 2 ^ 256 + qRO / 2 ^ 256
            + qRO * (spec256.xofAdv xofBytes spec256.DBad + (2 : ℝ) ^ (-(265414 : ℝ) / 1000))
/-- **gamgee256, QROM IND-CCA, seed model.** For every generator `α` of order 255, symbol
bijection `e`, key expander, public-key hash and encryption-seed expander `xofBytes`:
`QCcaBoundAtC` at `spec256` with the seed coins (`theta` of 512 bits), failure rate
`xofAdv(DBad) + 2^(-265.414)`, sampler distance `2^-257` and `cUU = 2^-10000`. `qG` counts every
SHA3-512 query on `G`-shaped inputs under either domain byte (`0x00` or `0x05`); the two calls
form one random oracle with a 96-byte output by input separation. -/
def Gamgee256QCca : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (xofS : spec256.Sd → spec256.KeyMat)
      (hek : spec256.PKs → spec256.Sd) (xofBytes : spec256.Th → spec256.EncBytes),
      QCcaBoundAtC spec256 (spec256.seedCoins xofBytes) α e xofS hek
        ((spec256.seedCoins xofBytes).adv spec256.DBad + (2 : ℝ) ^ (-(265414 : ℝ) / 1000))
        (1 / 2 ^ 257) (1 / 2 ^ 10000)
/-- **gamgee256, QROM IND-CCA, seed model, depth form**: `QCcaDepthBoundAtC` with the constants
of `Gamgee256QCca`. `qG` and the depth `dG` count every SHA3-512 query, and its depth, on
`G`-shaped inputs under either domain byte (`0x00` or `0x05`); the two calls form one random
oracle with a 96-byte output by input separation. -/
def Gamgee256QCcaDepth : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (xofS : spec256.Sd → spec256.KeyMat)
      (hek : spec256.PKs → spec256.Sd) (xofBytes : spec256.Th → spec256.EncBytes),
      QCcaDepthBoundAtC spec256 (spec256.seedCoins xofBytes) α e xofS hek
        ((spec256.seedCoins xofBytes).adv spec256.DBad + (2 : ℝ) ^ (-(265414 : ℝ) / 1000))
        (1 / 2 ^ 257) (1 / 2 ^ 10000)
/-- **gamgee256, QROM IND-CCA, merged-hash model**: `QCcaMergedAt` at `spec256` with failure rate
`2^(-265.414)`, sampler distance `2^-257` and `cUU = 2^-10000`. `qG` counts every SHA3-512 query on
`G`-shaped inputs under either domain byte (`0x00` or `0x05`); the calls form one random oracle by
input separation, which in this model returns `K` together with the encryption bytes `EncBytes` -/
def Gamgee256QCcaMerged : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (xofS : spec256.Sd → spec256.KeyMat)
      (hek : spec256.PKs → spec256.Sd),
      QCcaMergedAt spec256 α e xofS hek ((2 : ℝ) ^ (-(265414 : ℝ) / 1000))
        (1 / 2 ^ 257) (1 / 2 ^ 10000)
/-- **gamgee256, QROM IND-CCA, merged-hash model, depth form**: `QCcaDepthBoundAtC` at the byte
coins with the constants of `Gamgee256QCcaMerged`. `qG` and the depth `dG` count every SHA3-512
query, and its depth, on `G`-shaped inputs under either domain byte (`0x00` or `0x05`); the calls
form one random oracle by input separation, which in this model returns `K` together with the
encryption bytes `EncBytes`. -/
def Gamgee256QCcaMergedDepth : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (xofS : spec256.Sd → spec256.KeyMat)
      (hek : spec256.PKs → spec256.Sd),
      QCcaDepthBoundAtC spec256 spec256.byteCoins α e xofS hek
        ((2 : ℝ) ^ (-(265414 : ℝ) / 1000)) (1 / 2 ^ 257) (1 / 2 ^ 10000)
section
attribute [local irreducible] Gamgee.S2D.p0
open Gamgee.CPA (AdvK1 AdvC1)
open Gamgee.S2D (p0 decWin decWinC lChoice lChoiceC)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC)
open Gamgee.Quantum (TwoStageWeights qCPAWin qMixKLazy qMixCLazy tLoss)
/-- **gamgee256, QROM IND-CCA chained to search decoding, seed model.** `QCcaSearchBoundAtC` at
`spec256` with the seed coins, the constants of `Gamgee256QCca`, 288-bit sampler words in the
search decoders and slack `2^-255`. `qG` and `dG` count every SHA3-512 query, and its depth, on
`G`-shaped inputs under either domain byte (`0x00` or `0x05`); the two calls form one random
oracle with a 96-byte output by input separation. The cached decoders re-run the
attacker, so this covers attackers whose start state can be prepared again (uniform attackers, or
attackers with classical advice). -/
def Gamgee256QCcaSearch : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (xofS : spec256.Sd → spec256.KeyMat)
      (hek : spec256.PKs → spec256.Sd) (xofBytes : spec256.Th → spec256.EncBytes),
      QCcaSearchBoundAtC spec256 (spec256.seedCoins xofBytes) α e xofS hek
        ((spec256.seedCoins xofBytes).adv spec256.DBad + (2 : ℝ) ^ (-(265414 : ℝ) / 1000))
        (1 / 2 ^ 257) (1 / 2 ^ 10000) 288 (1 / 2 ^ 255)
end
end Gamgee.Fam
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
open Gamgee.DFR (prob avg)
open Gamgee.DFR.Asym (famParams famBound)
open Gamgee.S2D (p0 lChoice lChoiceC)
open Gamgee.Quantum (qMixKLazy qMixCLazy)
open Finset
/-- **The expander is injective on encryption randomness**: different seeds give different
encryption randomness `(R1, R2)`. A yes/no property of one fixed function `xofBytes` (through
the member's sampler). This is exactly what the collision argument needs: randomness that differs
anywhere already costs at most `2^-n` over the key matrix. -/
def FamSpec.ExpInjective (F : FamSpec) (xofBytes : F.Th → F.EncBytes) : Prop :=
  ∀ θ θ' : F.Th, F.prgEnc xofBytes θ = F.prgEnc xofBytes θ' → θ = θ'
/-- **The QROM IND-CCA bound for one member with the injectivity assumption**: `QCcaBoundAt` with
its collision line `|Msg| (xofAdv(D_1) + xofAdv(D_2) + cUU + 2^-n)` replaced by
`|Msg| (0 + 1/2^thetaBits + 2^-n)` (`FamSpec.qccaBound` with `aColl = 0`, `cUU = 1/2^thetaBits`). The
other lines, the explicit IND-CPA attacker `B` and its per-step hypotheses are unchanged. -/
def QCcaInjBoundAt (F : FamSpec) (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult)
    (xofS : F.Sd → F.KeyMat) (hek : F.PKs → F.Sd) (xofBytes : F.Th → F.EncBytes)
    (δ ε : ℝ) : Prop :=
  ∀ (A : SQAdversary F) (qG qJ qD qRow : ℕ), A.QueryBounded qG qJ qD qRow →
    ∀ (tc : PolyTable F.qJIn F.Th) (th : PolyTable (Ciphertext F.CT F.Salt) F.Sd)
      (tj : PolyTable F.qRIn F.Sd) (tg : PolyTable F.qJIn (F.Sd × F.Th))
      (tRow : PolyTable F.qRowIn F.qRowVal) (epsK epsC : ℝ),
      let B := (F.kem α e xofBytes hek).qCpaReduction (polyBSim qG qJ qD tc th tj tg)
        (progRow F (polySim tRow.F (2 * (2 * qRow)) tRow.emb tRow.r) A)
      (∀ i < F.P.a, advK1 F.P (BKH (BK (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) i) ≤
        epsK) →
      (∀ j < F.P.b, advC1 F.P (BCH (BC (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) j) ≤
        epsC) →
        |qSeededWin F α e xofBytes hek xofS A - 1 / 2| ≤
          F.prgKAdv xofS (qSeededGameWith F α e xofBytes hek
            (simLaw F (polySim tg.F (2 * (qG + 2 * qD + 1)) tg.emb tg.r)
              (polySim tj.F (2 * (qJ + 2 * qD)) tj.emb tj.r)
              (polySim tRow.F (2 * (qRow + F.P.n)) tRow.emb tRow.r)) A) +
          F.qccaBound qG qJ qD δ (F.xofAdv xofBytes (F.gameDCpaOf α e (F.qShadow B))) ε epsK epsC
            0 (1 / 2 ^ F.thetaBits)
/-- **The QROM IND-CCA statement for one member with the injectivity assumption**: for every `α`,
`e` and hashes at which the theta-PKE is `δ`-correct **and the encryption-byte expander is
injective on encryption randomness**, the bound `QCcaInjBoundAt` holds. -/
def QCcaInjAt (F : FamSpec) (δ : (F.Th → F.EncBytes) → ℝ) (ε : ℝ) : Prop :=
  ∀ (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (xofS : F.Sd → F.KeyMat)
    (hek : F.PKs → F.Sd) (xofBytes : F.Th → F.EncBytes),
    (F.pke α e xofBytes).DeltaCorrect (δ xofBytes) → F.ExpInjective xofBytes →
      QCcaInjBoundAt F α e xofS hek xofBytes (δ xofBytes) ε
/-- **QROM IND-CCA security of every member at `famParams r` with the injectivity assumption.**
As `GamgeeFamQCca r`, with the hypothesis on the sampler collisions (`cUU`) dropped and the
expander assumed injective on encryption randomness (`F.ExpInjective xofBytes`). Written out:

```
|Pr[A wins] - 1/2| ≤ prgKAdv xofS (D_key(A))                             key expander
  + 2 qJ √(1 / |Salt|)                                                   guessing sigma
  + (8 (qG + qD + 1)² + 8 (qG + 1)²) famBound r                          decryption failure
  + 2 √((qG + 1) (2 (xofAdv(DCpa(B)) + ε + a epsK + b epsC)              passive security
                 + 4 qG / |Msg|                                          guessing the message
                 + |Msg| (1/2^thetaBits + 2^-n)))                           ciphertext collisions
```

**Assumptions a reader must accept**: the key expander is pseudorandom against the efficient
`D_key(A)`; the encryption-byte expander is injective on encryption randomness (a property of the
one fixed function, not provable for a concrete hash). This is a yes/no sufficient condition for the
two-test hypothesis of `GamgeeFamQCca r`, not a weaker assumption, with the collision line computed
(about `2^-(128 r)`) rather than assumed. Almost every function satisfies this condition at the real
members, as proved in Lean (`expInjective_specE`). `xofAdv(DCpa(B))`, `epsK`, `epsC` are small for
`B`. Useful range as `GamgeeFamQCca r`. -/
def GamgeeFamQCcaInj (r : ℕ) : Prop :=
  2 ≤ r → ∀ F : FamSpec, F.G = famParams r → ∀ ε : ℝ, F.EncClose ε →
    ∀ α : F.S, α ≠ 0 → (∀ i j : ℕ, i < F.G.n1 → j < F.G.n1 → α ^ i = α ^ j → i = j) →
    ∀ (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (xofS : F.Sd → F.KeyMat) (hek : F.PKs → F.Sd)
      (xofBytes : F.Th → F.EncBytes), F.ExpInjective xofBytes →
      QCcaInjBoundAt F α e xofS hek xofBytes (famBound r) ε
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
open Gamgee.SaltedFO (JointKEM
 )
open Gamgee.CPA (KeyRows Rand Mat Vec pr advK1 advC1 BKH BK BCH BC)
open Gamgee.FO (SP DE)
open Gamgee.DFR.Asym (famParams famBound)
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Cslib.Quantum Cslib.Quantum.QROM
open Gamgee.HQCRelation (unif)
open Gamgee.DFR.Asym (famParams famBound)
open Gamgee.CPA (Params Rand Mat Vec pr advK1 advC1 BKH BK BCH BC)
open Gamgee.DFR (prob avg)
open Gamgee.S2D (p0 lChoice lChoiceC)
open Gamgee.Quantum (qMixKLazy qMixCLazy)
open Finset
open Gamgee.CPA (pr advK1 advC1 BKH BK BCH BC)
open Gamgee.S2D (lChoice lChoiceC)
open Gamgee.Quantum (qMixKLazy qMixCLazy tLoss)
open Filter Topology
open Gamgee.DFR.Asym (famParams famParamsAt famBound)
open Gamgee.CPA (Params pr advK1 advC1 BKH BK BCH BC)
open Gamgee.FO (SP)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC)
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM)
open Gamgee.CPA (BK BC BKH BCH advK1 advC1 K1_real K1_ideal C1_real C1_ideal)
open Gamgee.CPA (pr)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC)
open Gamgee.CPA (Adversary advK1 advC1 BKH BK BCH BC CPA pr
 )
open Gamgee.DFR (G192)
open Gamgee.CPA (AdvK1 AdvC1)
open Gamgee.S2D (p0 decWin decWinC lChoice lChoiceC)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC)
open Gamgee.Quantum (TwoStageWeights qCPAWin qMixKLazy qMixCLazy tLoss)
open Gamgee.DFR (G256)
/-- `QCcaBoundAt` with the real key chain: `xofS` is `realXofS cb L h1 hI h3` and `prgKAdv xofS` is
`realKeyTerm cb L h1 hI h3`. -/
def QCcaBoundAtReal (F : FamSpec) (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult)
    (cb L : ℕ) (h1 : F.Sd → F.Sd × F.Salt) (hI : F.Sd → F.Sd × F.Sd)
      (h3 : F.Sd → KeyCands cb L) (hek : F.PKs → F.Sd) (xofBytes : F.Th → F.EncBytes)
    (δ ε cUU : ℝ) : Prop :=
  ∀ (A : SQAdversary F) (qG qJ qD qRow : ℕ), A.QueryBounded qG qJ qD qRow →
    ∀ (tc : PolyTable F.qJIn F.Th) (th : PolyTable (Ciphertext F.CT F.Salt) F.Sd)
      (tj : PolyTable F.qRIn F.Sd) (tg : PolyTable F.qJIn (F.Sd × F.Th))
      (tRow : PolyTable F.qRowIn F.qRowVal) (epsK epsC : ℝ),
      let B := (F.kem α e xofBytes hek).qCpaReduction (polyBSim qG qJ qD tc th tj tg)
        (progRow F (polySim tRow.F (2 * (2 * qRow)) tRow.emb tRow.r) A)
      (∀ i < F.P.a, advK1 F.P (BKH (BK (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) i) ≤
        epsK) →
      (∀ j < F.P.b, advC1 F.P (BCH (BC (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) j) ≤
        epsC) →
        |qSeededWin F α e xofBytes hek (F.realXofS cb L h1 hI h3) A - 1 / 2| ≤
          F.realKeyTerm cb L h1 hI h3 (qSeededGameWith F α e xofBytes hek
            (simLaw F (polySim tg.F (2 * (qG + 2 * qD + 1)) tg.emb tg.r)
              (polySim tj.F (2 * (qJ + 2 * qD)) tj.emb tj.r)
              (polySim tRow.F (2 * (qRow + F.P.n)) tRow.emb tRow.r)) A) +
          F.qccaBound qG qJ qD δ (F.xofAdv xofBytes (F.gameDCpaOf α e (F.qShadow B))) ε epsK epsC
            (F.xofAdv xofBytes (F.qDColl1 xofBytes) + F.xofAdv xofBytes F.qDColl2) cUU
/-- `QCcaBoundAtC` with the real key chain: `xofS` is `realXofS cb L h1 hI h3` and `prgKAdv xofS` is
`realKeyTerm cb L h1 hI h3`. -/
def QCcaBoundAtCReal (F : FamSpec) (C : CoinSpec F) (α : F.S)
    (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (cb L : ℕ) (h1 : F.Sd → F.Sd × F.Salt) (hI : F.Sd → F.Sd × F.Sd)
      (h3 : F.Sd → KeyCands cb L) (hek : F.PKs → F.Sd)
    (δ ε cUU : ℝ) : Prop :=
  ∀ (A : SQAdversaryC F C.R) (qG qJ qD qRow : ℕ), A.QueryBounded qG qJ qD qRow →
    ∀ (tc : PolyTable F.qJIn C.R) (th : PolyTable (Ciphertext F.CT F.Salt) F.Sd)
      (tj : PolyTable F.qRIn F.Sd) (tg : PolyTable F.qJIn (F.Sd × C.R))
      (tRow : PolyTable F.qRowIn F.qRowVal) (epsK epsC : ℝ),
      let B := (F.kemC C α e hek).qCpaReduction (polyBSim qG qJ qD tc th tj tg)
        (progRowC F (polySim tRow.F (2 * (2 * qRow)) tRow.emb tRow.r) A)
      (∀ i < F.P.a, advK1 F.P (BKH (BK (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) i) ≤
        epsK) →
      (∀ j < F.P.b, advC1 F.P (BCH (BC (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) j) ≤
        epsC) →
        |qSeededWinC F C α e hek (F.realXofS cb L h1 hI h3) A - 1 / 2| ≤
          F.realKeyTerm cb L h1 hI h3 (qSeededGameWithC F C α e hek
            (simLawC F C (polySim tg.F (2 * (qG + 2 * qD + 1)) tg.emb tg.r)
              (polySim tj.F (2 * (qJ + 2 * qD)) tj.emb tj.r)
              (polySim tRow.F (2 * (qRow + F.P.n)) tRow.emb tRow.r)) A) +
          F.qccaBound qG qJ qD δ (C.adv (F.gameDCpaOf α e (F.qShadow B))) ε epsK epsC
            (C.adv (F.qDColl1C C) + C.adv F.qDColl2) cUU
/-- `QCcaMergedAt` with the real key chain: `xofS` is `realXofS cb L h1 hI h3` and `prgKAdv xofS` is
`realKeyTerm cb L h1 hI h3`. -/
def QCcaMergedAtReal (F : FamSpec) (α : F.S) (e : F.S ≃ ReedMuller.code F.G.m F.G.mult)
    (cb L : ℕ) (h1 : F.Sd → F.Sd × F.Salt) (hI : F.Sd → F.Sd × F.Sd)
      (h3 : F.Sd → KeyCands cb L) (hek : F.PKs → F.Sd) (δ ε cUU : ℝ) : Prop :=
  ∀ (A : SQAdversaryC F F.EncBytes) (qG qJ qD qRow : ℕ), A.QueryBounded qG qJ qD qRow →
    ∀ (tc : PolyTable F.qJIn F.EncBytes) (th : PolyTable (Ciphertext F.CT F.Salt) F.Sd)
      (tj : PolyTable F.qRIn F.Sd) (tg : PolyTable F.qJIn (F.Sd × F.EncBytes))
      (tRow : PolyTable F.qRowIn F.qRowVal) (epsK epsC : ℝ),
      let B := (F.kemC F.byteCoins α e hek).qCpaReduction (polyBSim qG qJ qD tc th tj tg)
        (progRowC F (polySim tRow.F (2 * (2 * qRow)) tRow.emb tRow.r) A)
      (∀ i < F.P.a, advK1 F.P (BKH (BK (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) i) ≤
        epsK) →
      (∀ j < F.P.b, advC1 F.P (BCH (BC (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) j) ≤
        epsC) →
        |qSeededWinC F F.byteCoins α e hek (F.realXofS cb L h1 hI h3) A - 1 / 2| ≤
          F.realKeyTerm cb L h1 hI h3 (qSeededGameWithC F F.byteCoins α e hek
            (simLawC F F.byteCoins (polySim tg.F (2 * (qG + 2 * qD + 1)) tg.emb tg.r)
              (polySim tj.F (2 * (qJ + 2 * qD)) tj.emb tj.r)
              (polySim tRow.F (2 * (qRow + F.P.n)) tRow.emb tRow.r)) A) +
          F.qccaBound qG qJ qD δ 0 ε epsK epsC 0 cUU
/-- `QCcaDepthBoundAtC` with the real key chain: `xofS` is `realXofS cb L h1 hI h3` and `prgKAdv xofS` is
`realKeyTerm cb L h1 hI h3`. -/
def QCcaDepthBoundAtCReal (F : FamSpec) (C : CoinSpec F) (α : F.S)
    (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (cb L : ℕ) (h1 : F.Sd → F.Sd × F.Salt) (hI : F.Sd → F.Sd × F.Sd)
      (h3 : F.Sd → KeyCands cb L) (hek : F.PKs → F.Sd)
    (δ ε cUU : ℝ) : Prop :=
  ∀ (A : SQAdversaryC F C.R) (k dG dJ dD qRow : ℕ) (P : F.qSChal → PSRun F C.R k),
    0 < k → FamPresents A P → (∀ ch, (P ch).QueryBounded dG dJ dD) →
    A.QueryBounded (k * dG) (k * dJ) (k * dD) qRow →
    ∀ (tc : PolyTable F.qJIn C.R) (th : PolyTable (Ciphertext F.CT F.Salt) F.Sd)
      (tj : PolyTable F.qRIn F.Sd) (tg : PolyTable F.qJIn (F.Sd × C.R))
      (tRow : PolyTable F.qRowIn F.qRowVal) (epsK epsC : ℝ),
      let B := (F.kemC C α e hek).qCpaReduction
        (polyBSim (k * dG) (k * dJ) (k * dD) tc th tj tg)
        (progRowC F (polySim tRow.F (2 * (2 * qRow)) tRow.emb tRow.r) A)
      (∀ i < F.P.a, advK1 F.P (BKH (BK (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) i) ≤
        epsK) →
      (∀ j < F.P.b, advC1 F.P (BCH (BC (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) j) ≤
        epsC) →
        |qSeededWinC F C α e hek (F.realXofS cb L h1 hI h3) A - 1 / 2| ≤
          F.realKeyTerm cb L h1 hI h3 (qSeededGameWithC F C α e hek
            (simLawC F C (polySim tg.F (2 * (k * dG + 2 * (k * dD) + 1)) tg.emb tg.r)
              (polySim tj.F (2 * (k * dJ + 2 * (k * dD))) tj.emb tj.r)
              (polySim tRow.F (2 * (qRow + F.P.n)) tRow.emb tRow.r)) A) +
          F.qccaBoundDepth k dG dJ dD δ (C.adv (F.gameDCpaOf α e (F.qShadow B))) ε epsK epsC
            (C.adv (F.qDColl1C C) + C.adv F.qDColl2) cUU
/-- **`Gamgee192Cca` with the real key chain**: the same statement with `xofS` the specified chain
`realXofS cb L h1 hI h3` and the key-expander term replaced by `realKeyTerm cb L h1 hI h3`. -/
def Gamgee192CcaReal : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (cb L : ℕ) (h1 : spec192.Sd → spec192.Sd × spec192.Salt) (hI : spec192.Sd → spec192.Sd × spec192.Sd)
      (h3 : spec192.Sd → KeyCands cb L)
      (hek : spec192.PKs → spec192.Sd) (xofBytes : spec192.Th → spec192.EncBytes)
      (A : spec192.SeededAdversary) (qRO qJ qRow : ℕ),
      (∀ ω, spec192.gameJointBounded (A.run ω) qRO) →
      (∀ ω, spec192.gameRejectionBounded (A.run ω) qJ) →
      (∀ ω, spec192.gameRowBounded (A.run ω) qRow) →
      ∀ (epsK epsC : ℝ),
        (∀ i < 128, advK1 spec192.P
          (BKH (BK (spec192.code α e) (SP (spec192.cpaB α e xofBytes hek qRow A))) i) ≤ epsK) →
        (∀ j < 120, advC1 spec192.P
          (BCH (BC (spec192.code α e) (SP (spec192.cpaB α e xofBytes hek qRow A))) j) ≤ epsC) →
          |pr (spec192.seededGuessGame α e xofBytes hek (spec192.realXofS cb L h1 hI h3) A) - 1 / 2| ≤
            spec192.realKeyTerm cb L h1 hI h3 (spec192.gameSeededGameWith α e xofBytes hek A)
            + 2 * (spec192.xofAdv xofBytes (spec192.DCpa α e xofBytes hek qRow A) + 1 / 2 ^ 194)
            + 2 * (128 * epsK + 120 * epsC)
            + qJ / 2 ^ 192 + qRO / 2 ^ 192
            + qRO * (spec192.xofAdv xofBytes spec192.DBad + (2 : ℝ) ^ (-(206735 : ℝ) / 1000))
/-- **`Gamgee256Cca` with the real key chain**: the same statement with `xofS` the specified chain
`realXofS cb L h1 hI h3` and the key-expander term replaced by `realKeyTerm cb L h1 hI h3`. -/
def Gamgee256CcaReal : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (cb L : ℕ) (h1 : spec256.Sd → spec256.Sd × spec256.Salt) (hI : spec256.Sd → spec256.Sd × spec256.Sd)
      (h3 : spec256.Sd → KeyCands cb L)
      (hek : spec256.PKs → spec256.Sd) (xofBytes : spec256.Th → spec256.EncBytes)
      (A : spec256.SeededAdversary) (qRO qJ qRow : ℕ),
      (∀ ω, spec256.gameJointBounded (A.run ω) qRO) →
      (∀ ω, spec256.gameRejectionBounded (A.run ω) qJ) →
      (∀ ω, spec256.gameRowBounded (A.run ω) qRow) →
      ∀ (epsK epsC : ℝ),
        (∀ i < 128, advK1 spec256.P
          (BKH (BK (spec256.code α e) (SP (spec256.cpaB α e xofBytes hek qRow A))) i) ≤ epsK) →
        (∀ j < 168, advC1 spec256.P
          (BCH (BC (spec256.code α e) (SP (spec256.cpaB α e xofBytes hek qRow A))) j) ≤ epsC) →
          |pr (spec256.seededGuessGame α e xofBytes hek (spec256.realXofS cb L h1 hI h3) A) - 1 / 2| ≤
            spec256.realKeyTerm cb L h1 hI h3 (spec256.gameSeededGameWith α e xofBytes hek A)
            + 2 * (spec256.xofAdv xofBytes (spec256.DCpa α e xofBytes hek qRow A) + 1 / 2 ^ 257)
            + 2 * (128 * epsK + 168 * epsC)
            + qJ / 2 ^ 256 + qRO / 2 ^ 256
            + qRO * (spec256.xofAdv xofBytes spec256.DBad + (2 : ℝ) ^ (-(265414 : ℝ) / 1000))
/-- **`GamgeeFamQCca` with the real key chain**: the same statement with `xofS` the specified chain
`realXofS cb L h1 hI h3` and the key-expander term replaced by `realKeyTerm cb L h1 hI h3`. -/
def GamgeeFamQCcaReal (r : ℕ) : Prop :=
  2 ≤ r → ∀ F : FamSpec, F.G = famParams r → ∀ ε cUU : ℝ, F.EncClose ε → F.qCollUU ≤ cUU →
    ∀ α : F.S, α ≠ 0 → (∀ i j : ℕ, i < F.G.n1 → j < F.G.n1 → α ^ i = α ^ j → i = j) →
    ∀ (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (cb L : ℕ) (h1 : F.Sd → F.Sd × F.Salt) (hI : F.Sd → F.Sd × F.Sd)
      (h3 : F.Sd → KeyCands cb L) (hek : F.PKs → F.Sd)
      (xofBytes : F.Th → F.EncBytes),
      QCcaBoundAtReal F α e cb L h1 hI h3 hek xofBytes (famBound r) ε cUU
/-- **`GamgeeFamQCcaAsymptotic` with the real key chain**: the same statement with `xofS` the specified chain
`realXofS cb L h1 hI h3` and the key-expander term replaced by `realKeyTerm cb L h1 hI h3`. -/
def GamgeeFamQCcaAsymptoticReal : Prop :=
  ∀ (F : ℕ → FamSpec), (∀ r, 8 ≤ r → (F r).G = famParams r) →
    (∀ r, 8 ≤ r → (F r).EncClose (1 / 2 ^ (60 * r + 38))) →
    (∀ r, 8 ≤ r → (F r).qCollUU ≤ 1 / 2 ^ (10000 * r ^ 2)) →
    (∀ r, 8 ≤ r → (F r).sdBits = 256 * r) →
    (∀ r, 8 ≤ r → (F r).thetaBits = 256 * r) →
    (∀ r, 8 ≤ r → (F r).saltBits = 128 * r) → (∀ r, 8 ≤ r → Fintype.card (F r).MsgSym = 256) →
    ∀ (α : ∀ r, (F r).S), (∀ r, 8 ≤ r → α r ≠ 0) →
    (∀ r, 8 ≤ r → ∀ i j, i < (F r).G.n1 → j < (F r).G.n1 → α r ^ i = α r ^ j → i = j) →
    ∀ (e : ∀ r, (F r).S ≃ ReedMuller.code (F r).G.m (F r).G.mult)
      (cb L : ℕ → ℕ) (h1 : ∀ r, (F r).Sd → (F r).Sd × (F r).Salt)
      (hI : ∀ r, (F r).Sd → (F r).Sd × (F r).Sd) (h3 : ∀ r, (F r).Sd → KeyCands (cb r) (L r)) (hek : ∀ r, (F r).PKs → (F r).Sd)
      (xofBytes : ∀ r, (F r).Th → (F r).EncBytes) (A : ∀ r, SQAdversary (F r))
      (q qG qJ qD qRow : ℕ → ℕ), (∀ r, qG r ≤ q r) → (∀ r, qJ r ≤ q r) → (∀ r, qD r ≤ q r) →
      (∀ r, (A r).QueryBounded (qG r) (qJ r) (qD r) (qRow r)) →
      ∀ (tc : ∀ r, PolyTable (F r).qJIn (F r).Th)
        (th : ∀ r, PolyTable (Ciphertext (F r).CT (F r).Salt) (F r).Sd)
        (tj : ∀ r, PolyTable (F r).qRIn (F r).Sd)
        (tg : ∀ r, PolyTable (F r).qJIn ((F r).Sd × (F r).Th))
        (tRow : ∀ r, PolyTable (F r).qRowIn (F r).qRowVal),
      let B := fun r => ((F r).kem (α r) (e r) (xofBytes r) (hek r)).qCpaReduction
        (polyBSim (qG r) (qJ r) (qD r) (tc r) (th r) (tj r) (tg r))
        (progRow (F r) (polySim (tRow r).F (2 * (2 * qRow r)) (tRow r).emb (tRow r).r) (A r))
      ∀ (c C : ℝ), 0 ≤ c → 0 ≤ C → ∀ (epsK epsC : ℕ → ℝ),
        (∀ r, ∀ i < (F r).P.a, advK1 (F r).P (BKH (BK ((F r).code (α r) (e r))
          (Gamgee.Quantum.shadow ((F r).qSeedAvg (B r)))) i) ≤ epsK r) →
        (∀ r, ∀ j < (F r).P.b, advC1 (F r).P (BCH (BC ((F r).code (α r) (e r))
          (Gamgee.Quantum.shadow ((F r).qSeedAvg (B r)))) j) ≤ epsC r) →
        ExpSmall c C epsK → ExpSmall c C epsC →
        ExpSmall c C (fun r => (F r).realKeyTerm (cb r) (L r) (h1 r) (hI r) (h3 r) (qSeededGameWith (F r) (α r) (e r)
          (xofBytes r) (hek r)
          (simLaw (F r) (polySim (tg r).F (2 * (qG r + 2 * qD r + 1)) (tg r).emb (tg r).r)
            (polySim (tj r).F (2 * (qJ r + 2 * qD r)) (tj r).emb (tj r).r)
            (polySim (tRow r).F (2 * (qRow r + (F r).P.n)) (tRow r).emb (tRow r).r)) (A r))) →
        ExpSmall c C (fun r => (F r).xofAdv (xofBytes r)
          ((F r).gameDCpaOf (α r) (e r) ((F r).qShadow (B r)))) →
        ExpSmall c C (fun r => 2 ^ (128 * r) * ((F r).xofAdv (xofBytes r)
          ((F r).qDColl1 (xofBytes r)) + (F r).xofAdv (xofBytes r) (F r).qDColl2)) →
        ∀ r, 8 ≤ r →
          |qSeededWin (F r) (α r) (e r) (xofBytes r) (hek r) ((F r).realXofS (cb r) (L r) (h1 r) (hI r) (h3 r)) (A r) - 1 / 2| ≤
            (q r + 1) * (2408 * r + 29) * (C + 1) * asymRate (min c (1 / 11) / 2) r
/-- **`Gamgee128QCcaMerged` with the real key chain**: the same statement with `xofS` the specified chain
`realXofS cb L h1 hI h3` and the key-expander term replaced by `realKeyTerm cb L h1 hI h3`. -/
def Gamgee128QCcaMergedReal : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult)
      (cb L : ℕ) (h1 : spec128.Sd → spec128.Sd × spec128.Salt) (hI : spec128.Sd → spec128.Sd × spec128.Sd)
      (h3 : spec128.Sd → KeyCands cb L) (hek : spec128.PKs → spec128.Sd),
      QCcaMergedAtReal spec128 α e cb L h1 hI h3 hek ((2 : ℝ) ^ (-(1337 : ℝ) / 10)) (1 / 2 ^ 98)
        (1 / 2 ^ 10000)
/-- **`Gamgee128QCcaDepth` with the real key chain**: the same statement with `xofS` the specified chain
`realXofS cb L h1 hI h3` and the key-expander term replaced by `realKeyTerm cb L h1 hI h3`. -/
def Gamgee128QCcaDepthReal : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult)
      (cb L : ℕ) (h1 : spec128.Sd → spec128.Sd × spec128.Salt) (hI : spec128.Sd → spec128.Sd × spec128.Sd)
      (h3 : spec128.Sd → KeyCands cb L) (hek : spec128.PKs → spec128.Sd)
      (xofBytes : spec128.Sd → spec128.EncBytes),
      QCcaDepthBoundAtCReal spec128 (spec128.seedCoins xofBytes) α e cb L h1 hI h3 hek
        ((spec128.seedCoins xofBytes).adv spec128.DBad + (2 : ℝ) ^ (-(1337 : ℝ) / 10))
        (1 / 2 ^ 98) (1 / 2 ^ 10000)
/-- **`Gamgee192QCca` with the real key chain**: the same statement with `xofS` the specified chain
`realXofS cb L h1 hI h3` and the key-expander term replaced by `realKeyTerm cb L h1 hI h3`. -/
def Gamgee192QCcaReal : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (cb L : ℕ) (h1 : spec192.Sd → spec192.Sd × spec192.Salt) (hI : spec192.Sd → spec192.Sd × spec192.Sd)
      (h3 : spec192.Sd → KeyCands cb L)
      (hek : spec192.PKs → spec192.Sd) (xofBytes : spec192.Th → spec192.EncBytes),
      QCcaBoundAtCReal spec192 (spec192.seedCoins xofBytes) α e cb L h1 hI h3 hek
        ((spec192.seedCoins xofBytes).adv spec192.DBad + (2 : ℝ) ^ (-(206735 : ℝ) / 1000))
        (1 / 2 ^ 194) (1 / 2 ^ 10000)
/-- **`Gamgee192QCcaDepth` with the real key chain**: the same statement with `xofS` the specified chain
`realXofS cb L h1 hI h3` and the key-expander term replaced by `realKeyTerm cb L h1 hI h3`. -/
def Gamgee192QCcaDepthReal : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (cb L : ℕ) (h1 : spec192.Sd → spec192.Sd × spec192.Salt) (hI : spec192.Sd → spec192.Sd × spec192.Sd)
      (h3 : spec192.Sd → KeyCands cb L)
      (hek : spec192.PKs → spec192.Sd) (xofBytes : spec192.Th → spec192.EncBytes),
      QCcaDepthBoundAtCReal spec192 (spec192.seedCoins xofBytes) α e cb L h1 hI h3 hek
        ((spec192.seedCoins xofBytes).adv spec192.DBad + (2 : ℝ) ^ (-(206735 : ℝ) / 1000))
        (1 / 2 ^ 194) (1 / 2 ^ 10000)
/-- **`Gamgee192QCcaMerged` with the real key chain**: the same statement with `xofS` the specified chain
`realXofS cb L h1 hI h3` and the key-expander term replaced by `realKeyTerm cb L h1 hI h3`. -/
def Gamgee192QCcaMergedReal : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (cb L : ℕ) (h1 : spec192.Sd → spec192.Sd × spec192.Salt) (hI : spec192.Sd → spec192.Sd × spec192.Sd)
      (h3 : spec192.Sd → KeyCands cb L)
      (hek : spec192.PKs → spec192.Sd),
      QCcaMergedAtReal spec192 α e cb L h1 hI h3 hek ((2 : ℝ) ^ (-(206735 : ℝ) / 1000))
        (1 / 2 ^ 194) (1 / 2 ^ 10000)
/-- **`Gamgee256QCca` with the real key chain**: the same statement with `xofS` the specified chain
`realXofS cb L h1 hI h3` and the key-expander term replaced by `realKeyTerm cb L h1 hI h3`. -/
def Gamgee256QCcaReal : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (cb L : ℕ) (h1 : spec256.Sd → spec256.Sd × spec256.Salt) (hI : spec256.Sd → spec256.Sd × spec256.Sd)
      (h3 : spec256.Sd → KeyCands cb L)
      (hek : spec256.PKs → spec256.Sd) (xofBytes : spec256.Th → spec256.EncBytes),
      QCcaBoundAtCReal spec256 (spec256.seedCoins xofBytes) α e cb L h1 hI h3 hek
        ((spec256.seedCoins xofBytes).adv spec256.DBad + (2 : ℝ) ^ (-(265414 : ℝ) / 1000))
        (1 / 2 ^ 257) (1 / 2 ^ 10000)
/-- **`Gamgee256QCcaDepth` with the real key chain**: the same statement with `xofS` the specified chain
`realXofS cb L h1 hI h3` and the key-expander term replaced by `realKeyTerm cb L h1 hI h3`. -/
def Gamgee256QCcaDepthReal : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (cb L : ℕ) (h1 : spec256.Sd → spec256.Sd × spec256.Salt) (hI : spec256.Sd → spec256.Sd × spec256.Sd)
      (h3 : spec256.Sd → KeyCands cb L)
      (hek : spec256.PKs → spec256.Sd) (xofBytes : spec256.Th → spec256.EncBytes),
      QCcaDepthBoundAtCReal spec256 (spec256.seedCoins xofBytes) α e cb L h1 hI h3 hek
        ((spec256.seedCoins xofBytes).adv spec256.DBad + (2 : ℝ) ^ (-(265414 : ℝ) / 1000))
        (1 / 2 ^ 257) (1 / 2 ^ 10000)
/-- **`Gamgee256QCcaMerged` with the real key chain**: the same statement with `xofS` the specified chain
`realXofS cb L h1 hI h3` and the key-expander term replaced by `realKeyTerm cb L h1 hI h3`. -/
def Gamgee256QCcaMergedReal : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (cb L : ℕ) (h1 : spec256.Sd → spec256.Sd × spec256.Salt) (hI : spec256.Sd → spec256.Sd × spec256.Sd)
      (h3 : spec256.Sd → KeyCands cb L)
      (hek : spec256.PKs → spec256.Sd),
      QCcaMergedAtReal spec256 α e cb L h1 hI h3 hek ((2 : ℝ) ^ (-(265414 : ℝ) / 1000))
        (1 / 2 ^ 257) (1 / 2 ^ 10000)
end Gamgee.Fam
namespace Gamgee.CCA
open scoped ENNReal
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM
 )
open Gamgee.CPA (P128 Pos128 Msg128 code128 KeyRows Rand Mat Vec pr advK1 advC1 BKH BK BCH BC)
open Gamgee.FO (SP DE)
/-- **`Gamgee128Cca` with the real key chain**: the same statement with `xofS` the specified chain
`realXofS cb L h1 hI h3` and the key-expander term replaced by `realKeyTerm cb L h1 hI h3`. -/
def Gamgee128CcaReal : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult) (cb L : ℕ) (h1 : Sd → Sd × Salt) (hI : Sd → Sd × Sd)
      (h3 : Sd → KeyCands cb L)
      (hek : PKs → Sd) (xofBytes : Sd → EncBytes) (A : SeededAdversary) (qRO qJ qRow : ℕ),
      (∀ ω, JointBoundedS (A.run ω) qRO) → (∀ ω, RejectionBoundedS (A.run ω) qJ) →
      (∀ ω, RowBoundedS (A.run ω) qRow) →
      ∀ (epsK epsC : ℝ),
        (∀ i < 86, advK1 P128 (BKH (BK (code128 α e) (SP (cpaB α e xofBytes hek qRow A))) i) ≤
          epsK) →
        (∀ j < 90, advC1 P128 (BCH (BC (code128 α e) (SP (cpaB α e xofBytes hek qRow A))) j) ≤
          epsC) →
          |pr (seededGuessGame α e xofBytes hek (Gamgee.CCA.realXofS cb L h1 hI h3) A) - 1 / 2| ≤
            Gamgee.CCA.realKeyTerm cb L h1 hI h3 (seededGameWith α e xofBytes hek A)
            + 2 * (xofAdv xofBytes (DCpa α e xofBytes hek qRow A) + 1 / 2 ^ 98)
            + 2 * (86 * epsK + 90 * epsC)
            + qJ / 2 ^ 128 + qRO / 2 ^ 128
            + qRO * (xofAdv xofBytes DBad + (2 : ℝ) ^ (-(1337 : ℝ) / 10))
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
/-- **`Gamgee128QCca` with the real key chain**: the same statement with `xofS` the specified chain
`realXofS cb L h1 hI h3` and the key-expander term replaced by `realKeyTerm cb L h1 hI h3`. -/
def Gamgee128QCcaReal : Prop :=
  ∀ (α : Concrete.GF256), orderOf α = 255 →
    ∀ (e : Concrete.GF256 ≃ ReedMuller.code 7 DFR.gamgee128.mult) (cb L : ℕ) (h1 : Sd → Sd × Salt) (hI : Sd → Sd × Sd)
      (h3 : Sd → KeyCands cb L)
      (hek : PKs → Sd) (xofBytes : Sd → EncBytes) (A : SQAdversary) (qG qJ qD qRow : ℕ),
      A.QueryBounded qG qJ qD qRow →
      ∀ (tc : PolyTable JIn Sd) (th : PolyTable (Ciphertext CT Salt) Sd) (tj : PolyTable RIn Sd)
        (tg : PolyTable JIn (Sd × Sd)) (tRow : PolyTable RowIn RowVal) (epsK epsC : ℝ),
        let B := (gamgeeKEM α e xofBytes hek).qCpaReduction (polyBSim qG qJ qD tc th tj tg)
          (progRow (polySim tRow.F (2 * (2 * qRow)) tRow.emb tRow.r) A)
        (∀ i < 86, advK1 P128 (BKH (BK (code128 α e) (Gamgee.Quantum.shadow (seedAvg B))) i) ≤
          epsK) →
        (∀ j < 90, advC1 P128 (BCH (BC (code128 α e) (Gamgee.Quantum.shadow (seedAvg B))) j) ≤
          epsC) →
          |qSeededWin α e xofBytes hek (Gamgee.CCA.realXofS cb L h1 hI h3) A - 1 / 2| ≤
            Gamgee.CCA.realKeyTerm cb L h1 hI h3 (qSeededGameWith α e xofBytes hek
              (simLaw (polySim tg.F (2 * (qG + 2 * qD + 1)) tg.emb tg.r)
                (polySim tj.F (2 * (qJ + 2 * qD)) tj.emb tj.r)
                (polySim tRow.F (2 * (qRow + P128.n)) tRow.emb tRow.r)) A) +
            qccaBound qG qJ qD (xofAdv xofBytes DBad) (xofAdv xofBytes (DCpaOf α e (qShadow B)))
              epsK epsC (xofAdv xofBytes (DColl1 xofBytes) + xofAdv xofBytes DColl2)
end Gamgee.QCCA
end
section
open scoped ENNReal
open Finset
open Cslib.Quantum (measureProb)
open Cslib.Quantum.QuantumGL (glRun)
open Gamgee.DFR (avg)
namespace Gamgee.Quantum
open Gamgee.CPA
section Blocks
variable {I Y : Type} [Fintype I] [Fintype Y]
/-- The block of a state on `I × Y` at the control value `i`. -/
noncomputable def blk (φ : EuclideanSpace ℂ (I × Y)) (i : I) : EuclideanSpace ℂ Y :=
  WithLp.toLp 2 fun y => φ.ofLp (i, y)
theorem norm_sq_eq_sum_blk (φ : EuclideanSpace ℂ (I × Y)) :
    ‖φ‖ ^ 2 = ∑ i, ‖blk φ i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl
/-- A family of unitaries applied controlled by the classical register `I`. -/
noncomputable def ctrlMap (G : I → EuclideanSpace ℂ Y ≃ₗᵢ[ℂ] EuclideanSpace ℂ Y)
    (φ : EuclideanSpace ℂ (I × Y)) : EuclideanSpace ℂ (I × Y) :=
  WithLp.toLp 2 fun p => (G p.1 (blk φ p.1)).ofLp p.2
omit [Fintype I] in
theorem blk_ctrlMap (G : I → EuclideanSpace ℂ Y ≃ₗᵢ[ℂ] EuclideanSpace ℂ Y)
    (φ : EuclideanSpace ℂ (I × Y)) (i : I) : blk (ctrlMap G φ) i = G i (blk φ i) := by
  ext; rfl
omit [Fintype I] [Fintype Y] in
theorem blk_add (φ ψ : EuclideanSpace ℂ (I × Y)) (i : I) : blk (φ + ψ) i = blk φ i + blk ψ i := by
  ext; rfl
omit [Fintype I] [Fintype Y] in
theorem blk_smul (c : ℂ) (φ : EuclideanSpace ℂ (I × Y)) (i : I) : blk (c • φ) i = c • blk φ i := by
  ext; rfl
/-- The controlled unitary `|i⟩ ⊗ ψ ↦ |i⟩ ⊗ G i ψ`. -/
noncomputable def ctrlEquiv (G : I → EuclideanSpace ℂ Y ≃ₗᵢ[ℂ] EuclideanSpace ℂ Y) :
    EuclideanSpace ℂ (I × Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (I × Y) where
  toFun := ctrlMap G
  invFun := ctrlMap fun i => (G i).symm
  map_add' φ ψ := by
    ext p
    change (G p.1 (blk (φ + ψ) p.1)).ofLp p.2 =
      (G p.1 (blk φ p.1)).ofLp p.2 + (G p.1 (blk ψ p.1)).ofLp p.2
    rw [blk_add, map_add]
    rfl
  map_smul' c φ := by
    ext p
    change (G p.1 (blk (c • φ) p.1)).ofLp p.2 = c * (G p.1 (blk φ p.1)).ofLp p.2
    rw [blk_smul, map_smul]
    rfl
  left_inv φ := by
    ext p
    change ((G p.1).symm (blk (ctrlMap G φ) p.1)).ofLp p.2 = φ.ofLp p
    rw [blk_ctrlMap, LinearIsometryEquiv.symm_apply_apply]
    rfl
  right_inv φ := by
    ext p
    change (G p.1 (blk (ctrlMap (fun i => (G i).symm) φ) p.1)).ofLp p.2 = φ.ofLp p
    rw [blk_ctrlMap, LinearIsometryEquiv.apply_symm_apply]
    rfl
  norm_map' φ := by
    change ‖ctrlMap G φ‖ = ‖φ‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_sum_blk, norm_sq_eq_sum_blk]
    exact sum_congr rfl fun i _ => by rw [blk_ctrlMap, LinearIsometryEquiv.norm_map]
end Blocks
/-- Re-indexing the basis of a register by a bijection. -/
noncomputable def reidx {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι' :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
/-- The attacker's registers: message pair, output qubit, workspace. -/
abbrev AReg (Msg V : Type) := (Msg × Msg) × (Bool × V)
variable (P : Params) (Pos Msg V : Type) [Fintype Msg] [Fintype V] in
/-- **A two-stage quantum IND-CPA attacker as a circuit**, with quantum advice. `advice` is the
start state of all registers; `stage1 pk` is applied, then the message register is measured;
`stage2 c mm` acts on the output qubit and the workspace, then the output qubit is measured. -/
structure CircuitAttacker where
  /-- The start state (quantum advice). -/
  advice : EuclideanSpace ℂ (AReg Msg V)
  /-- The start state is a unit vector. -/
  norm_advice : ‖advice‖ = 1
  /-- Stage 1, chosen by the public key. -/
  stage1 : PK P → EuclideanSpace ℂ (AReg Msg V) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (AReg Msg V)
  /-- Stage 2, chosen by the ciphertext and the measured messages. -/
  stage2 : CT P Pos → Msg × Msg → EuclideanSpace ℂ (Bool × V) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × V)
namespace CircuitAttacker
variable {P : Params} {Pos Msg V : Type} [Fintype Msg] [Fintype V]
variable (A : CircuitAttacker P Pos Msg V)
/-- The challenger's draws after the key: the hidden bit and the encryption coins. -/
noncomputable def chalDraw (P : Params) : PMF (Bool × Rand P) :=
  coin.bind fun bit => (randd P).bind fun r => PMF.pure (bit, r)
/-- The circuit of the IND-CPA game for a fixed public key, hidden bit and encryption coins:
stage 1, then the message register controls the challenger's encryption of the chosen message and
stage 2 (deferred measurement of the messages). -/
noncomputable def gameState (C : Code Pos Msg P.a P.b) (pk : PK P) (bit : Bool) (r : Rand P) :
    EuclideanSpace ℂ (AReg Msg V) :=
  ctrlEquiv (fun mm => A.stage2 (enc C r pk (if bit then mm.2 else mm.1)) mm) (A.stage1 pk A.advice)
/-- **The circuit's IND-CPA win probability**: keys, hidden bit and encryption coins drawn
classically; the circuit `gameState` is run and its output qubit measured; the attacker wins if
it equals the hidden bit. -/
noncomputable def circuitCPAWin (C : Code Pos Msg P.a P.b) : ℝ≥0∞ :=
  ∑' ks : PK P × SK P, kg P ks * ∑' x : Bool × Rand P, chalDraw P x *
    ENNReal.ofReal (measureProb (A.gameState C ks.1 x.1 x.2) (univ.filter fun p => p.2.1 = x.1))
end CircuitAttacker
namespace CircuitAttacker
variable {P : Params} {Pos Msg V : Type} [Fintype Msg] [Fintype V]
variable (A : CircuitAttacker P Pos Msg V)
/-- Flipping the output qubit by `c`. -/
def flipOut (c : Bool) : AReg Msg V ≃ AReg Msg V where
  toFun p := (p.1, (xor c p.2.1, p.2.2))
  invFun p := (p.1, (xor c p.2.1, p.2.2))
  left_inv p := by simp
  right_inv p := by simp
/-- **One run of the attacker** on classical data: stage 1 on `pk`, stage 2 controlled by the
message register on the ciphertext `ct mm`, then the output qubit flipped by `fl`. -/
noncomputable def runOp (pk : PK P) (ct : Msg × Msg → CT P Pos) (fl : Bool) :
    EuclideanSpace ℂ (AReg Msg V) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (AReg Msg V) :=
  (A.stage1 pk).trans ((ctrlEquiv fun mm => A.stage2 (ct mm) mm).trans (reidx (flipOut fl)))
/-- The predictor's workspace: coins, message pair, attacker workspace. -/
abbrev PW (Ω Msg V : Type) := Ω × ((Msg × Msg) × V)
/-- The predictor's register layout (output qubit first, as `glRun` expects). -/
def lay (Ω : Type) : Bool × PW Ω Msg V ≃ Ω × AReg Msg V where
  toFun x := (x.2.1, (x.2.2.1, (x.1, x.2.2.2)))
  invFun y := (y.2.2.1, (y.1, (y.2.1, y.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl
variable {Ω Q : Type} [Fintype Ω]
/-- **The coin-controlled predictor** for query `r`: the attacker's run `runOp` controlled by the
coin register, with public key `pkF r ω`, ciphertexts `ctF r ω` and output flip `flF r ω`
computed classically from the coins `ω` (and the query). -/
noncomputable def predU (pkF : Q → Ω → PK P) (ctF : Q → Ω → Msg × Msg → CT P Pos)
    (flF : Q → Ω → Bool) (r : Q) :
    EuclideanSpace ℂ (Bool × PW Ω Msg V) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × PW Ω Msg V) :=
  (reidx (lay Ω)).trans
    ((ctrlEquiv fun ω => A.runOp (pkF r ω) (ctF r ω) (flF r ω)).trans (reidx (lay Ω)).symm)
variable (Ω) in
/-- The predictor's start state: the uniform superposition of coins, tensored with the advice. -/
noncomputable def coinStart (α : EuclideanSpace ℂ (AReg Msg V)) :
    EuclideanSpace ℂ (Bool × PW Ω Msg V) :=
  (reidx (lay Ω)).symm
    (WithLp.toLp 2 fun p : Ω × AReg Msg V => (((Real.sqrt (Fintype.card Ω))⁻¹ : ℝ) : ℂ) * α.ofLp p.2)
end CircuitAttacker
end Gamgee.Quantum
end
section
open Finset Matrix
open Gamgee.DFR (avg)
open Gamgee.HQCRelation (WVec Secret Cand)
open Gamgee.S2D (Mat Vec MatS Col pubRow pubU pubG tM ts tMC tS tG perpU predBit predC
  p0)
open Gamgee.S2D.GL (ind)
namespace Gamgee.Quantum
/-- A bit as an element of `ZMod 2`. -/
def bz (b : Bool) : ZMod 2 := if b then 1 else 0
/-- An element of `ZMod 2` as a bit. -/
def zb (a : ZMod 2) : Bool := decide (a = 1)
theorem bz_zb (a : ZMod 2) : bz (zb a) = a := by revert a; decide
theorem zb_bz (b : Bool) : zb (bz b) = b := by cases b <;> decide
variable {n : ℕ}
/-- Queries of the Goldreich-Levin step, `2n` bits, as pairs of rows `(ρ, σ)`. -/
def qEquiv : (Fin n ⊕ Fin n → Bool) ≃ Vec n × Vec n where
  toFun r := (fun i => bz (r (Sum.inl i)), fun i => bz (r (Sum.inr i)))
  invFun q := Sum.elim (fun i => zb (q.1 i)) (fun i => zb (q.2 i))
  left_inv r := by funext k; cases k <;> simp [zb_bz]
  right_inv q := by ext i <;> simp [bz_zb]
/-- The decoder's candidate pair read off a measured bit string. -/
def candOf (s : Fin n ⊕ Fin n → Bool) : Cand (Fin n) := qEquiv s
section Tables
variable {X : Type} [Fintype X] [DecidableEq X]
end Tables
section Key
variable {w : ℕ}
end Key
section Cipher
variable {a w : ℕ}
end Cipher
end Gamgee.Quantum
end
section
open scoped ENNReal
open Finset Matrix
open Cslib.Quantum (measureProb measureProb_mono measureProb_nonneg)
open Cslib.Quantum.QuantumGL (glRun)
open Gamgee.DFR (avg
 )
open Gamgee.HQCRelation (WVec Secret Cand IsSolution unif)
open Gamgee.S2D (pubRow pubU pubG tM ts tMC tS tG perpU p0 IsSolutionC MatS Col)
open Gamgee.CPA
open Gamgee.Sampler (Words randW)
namespace Gamgee.Quantum
namespace CircuitAttacker
variable {P : Params} {Pos Msg V : Type} [Fintype Msg] [Fintype V]
variable (A : CircuitAttacker P Pos Msg V)
/-- The coins of the hybrid distinguisher `BKH (BK ..)` at index `i`: the uniform rows `u`, the
key rows `X`, `Y`, the hidden bit and the encryption rows `R1`, `R2`. -/
abbrev CoinsK (P : Params) :=
  (Fin P.a → Vec P.n) × (KeyRows P × (KeyRows P × (Bool × (EncRows P × EncRows P))))
/-- The rows of the public key in hybrid `i` with the challenge row `s` at position `i`. -/
def rowsK (i : ℕ) (M : Mat P.n) (s : Vec P.n) (ω : CoinsK P) : Fin P.a → Vec P.n :=
  fun j => if j.val < i then ω.1 j else if j.val = i then s
    else Gamgee.S M (rowsV ω.2.1) (rowsV ω.2.2.1) j
/-- The hybrid's public key. -/
def pkK (i : ℕ) (M : Mat P.n) (s : Vec P.n) (ω : CoinsK P) : PK P := (M, rowsK i M s ω)
variable (P) in
/-- The hybrid's hidden bit (the predictor flips its output by it). -/
def flK (ω : CoinsK P) : Bool := ω.2.2.2.1
/-- The hybrid's challenge ciphertext for the measured messages `mm`. -/
def ctK (C : Code Pos Msg P.a P.b) (i : ℕ) (M : Mat P.n) (s : Vec P.n) (ω : CoinsK P)
    (mm : Msg × Msg) : CT P Pos :=
  enc C (ω.2.2.2.2.1, ω.2.2.2.2.2) (pkK i M s ω) (if flK P ω then mm.2 else mm.1)
/-- The key-side word coins: the `a` uniform rows `u`, the word vectors of the key rows `X`, `Y`,
the hidden bit, and the word vectors of `(R1, R2)`. -/
abbrev CoinsKW (P : Params) (k : ℕ) :=
  (Fin P.a → Vec P.n) × (((Fin P.a → Words k P.w) × (Fin P.a → Words k P.w)) ×
    (Bool × ((Fin P.b → Words k P.wr) × (Fin P.b → Words k P.wr))))
/-- The key-side coin map: `SampleEncrypt_k` on the word vectors (`keyW`, `randW`). -/
def keyCoins (P : Params) (k : ℕ) (o : CoinsKW P k) : CoinsK P :=
  (o.1, ((Gamgee.Join.keyW P k o.2.1).1, ((Gamgee.Join.keyW P k o.2.1).2,
    (o.2.2.1, ((randW P k o.2.2.2).1, (randW P k o.2.2.2).2)))))
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
/-- The predictor's coins: the S2D predictor coin `t` and the coins `ω : Ω`. -/
abbrev OmK (P : Params) (Ω : Type) := Vec P.n × Ω
/-- The predictor's public key for query `r` on the instance `(M, S)`: the S2D transform
`(tM, ts)` of the instance, placed in row `i` of the hybrid whose coins are `κ ω`. -/
def pkFK (κ : Ω → CoinsK P) (i : ℕ) (M : Mat P.n) (S : Vec P.n) (r : Fin P.n ⊕ Fin P.n → Bool)
    (ω : OmK P Ω) : PK P :=
  pkK i (tM (qEquiv r).1 (qEquiv r).2 (perpU (qEquiv r).1 ω.1) M)
    (ts (qEquiv r).1 (perpU (qEquiv r).1 ω.1) S) (κ ω.2)
/-- The predictor's challenge ciphertexts. -/
def ctFK (κ : Ω → CoinsK P) (C : Code Pos Msg P.a P.b) (i : ℕ) (M : Mat P.n) (S : Vec P.n)
    (r : Fin P.n ⊕ Fin P.n → Bool) (ω : OmK P Ω) : Msg × Msg → CT P Pos :=
  ctK C i (tM (qEquiv r).1 (qEquiv r).2 (perpU (qEquiv r).1 ω.1) M)
    (ts (qEquiv r).1 (perpU (qEquiv r).1 ω.1) S) (κ ω.2)
/-- The predictor's output flip. -/
def flFK (κ : Ω → CoinsK P) (_r : Fin P.n ⊕ Fin P.n → Bool) (ω : OmK P Ω) : Bool := flK P (κ ω.2)
/-- **The key-side quantum decoder** for hybrid index `i` on the (K1) instance `(M, S)`: the
state of the quantum Goldreich-Levin algorithm before the query register is measured. One run
of the attacker's circuit, one run of its inverse, one copy of the advice; the coin register
starts uniform over `OmK P Ω`. -/
noncomputable def decK (κ : Ω → CoinsK P) (C : Code Pos Msg P.a P.b) (i : ℕ) (M : Mat P.n)
    (S : Vec P.n) :=
  glRun (A.predU (pkFK κ i M S) (ctFK κ C i M S) (flFK κ)) (coinStart (OmK P Ω) A.advice)
open Classical in
/-- **Success of the key-side decoder at index `i`**: on a uniform (K1) instance `(M, x + y M)`,
the measured candidate is a valid solution (weights `w` and `x' + y' M = x + y M`). -/
noncomputable def succKi (κ : Ω → CoinsK P) (C : Code Pos Msg P.a P.b) (i : ℕ) : ℝ :=
  avg fun M : Mat P.n => avg fun z : Secret (Fin P.n) P.w =>
    measureProb (A.decK κ C i M (pubRow z M))
      (univ.filter fun p => IsSolution P.w M (pubRow z M) (candOf p.1))
/-- **Success of the key-side decoder** with a uniform index `i < a`. -/
noncomputable def succK (κ : Ω → CoinsK P) (C : Code Pos Msg P.a P.b) : ℝ :=
  avg fun i : Fin P.a => A.succKi κ C i
/-- The coins of the hybrid distinguisher `BCH (BC ..)` at index `j`: uniform rows `UU`, uniform
mask columns `GG`, the encryption rows `R1`, `R2` and the hidden bit. -/
abbrev CoinsC (P : Params) :=
  (Fin P.b → Vec P.n) × ((Fin P.b → Fin P.a → ZMod 2) × (EncRows P × (EncRows P × Bool)))
/-- The `U` rows of hybrid `j` with the challenge row `u` at position `j`. -/
def colsU (j : ℕ) (M : Mat P.n) (u : Vec P.n) (ω : CoinsC P) : Fin P.b → Vec P.n :=
  fun k => if k.val < j then ω.1 k else if k.val = j then u
    else Gamgee.U M (rowsV ω.2.2.1) (rowsV ω.2.2.2.1) k
/-- The mask grid of hybrid `j` with the challenge column `g` at position `j`. -/
def gridG (j : ℕ) (S : Fin P.a → Vec P.n) (g : Fin P.a → ZMod 2) (ω : CoinsC P) :
    Fin P.a → Fin P.b → ZMod 2 :=
  fun i' k => if k.val < j then ω.2.1 k i' else if k.val = j then g i'
    else mask S (rowsV ω.2.2.2.1) i' k
variable (P) in
/-- The hybrid's hidden bit. -/
def flC (ω : CoinsC P) : Bool := ω.2.2.2.2
/-- The hybrid's challenge ciphertext for the measured messages `mm`. -/
def ctC (C : Code Pos Msg P.a P.b) (j : ℕ) (M : Mat P.n) (S : Fin P.a → Vec P.n) (u : Vec P.n)
    (g : Fin P.a → ZMod 2) (ω : CoinsC P) (mm : Msg × Msg) : CT P Pos :=
  (colsU j M u ω, wire C (gridG j S g ω) (if flC P ω then mm.2 else mm.1))
/-- The ciphertext-side word coins: `UU`, `GG`, the word vectors of `(R1, R2)` and the hidden
bit. -/
abbrev CoinsCW (P : Params) (k : ℕ) :=
  (Fin P.b → Vec P.n) × ((Fin P.b → Fin P.a → ZMod 2) ×
    (((Fin P.b → Words k P.wr) × (Fin P.b → Words k P.wr)) × Bool))
/-- The ciphertext-side coin map: `SampleEncrypt_k` on the word vectors (`randW`). -/
def encCoins (P : Params) (k : ℕ) (o : CoinsCW P k) : CoinsC P :=
  (o.1, (o.2.1, ((randW P k o.2.2.1).1, ((randW P k o.2.2.1).2, o.2.2.2))))
/-- The ciphertext-side predictor's coins: `t`, `u2` and the coins `ω : Ω`. -/
abbrev OmC (P : Params) (Ω : Type) := Vec P.n × (Col P.a × Ω)
/-- The predictor's public key `(tMC, tS)` for query `r` on the instance `(M, S, U, G)`. -/
def pkFC (M : Mat P.n) (S : MatS P.n P.a) (r : Fin P.n ⊕ Fin P.n → Bool) (ω : OmC P Ω) : PK P :=
  (tMC (qEquiv r).1 (qEquiv r).2 (perpU (qEquiv r).1 ω.1) M,
    tS (qEquiv r).1 (qEquiv r).2 ω.2.1 M S)
/-- The predictor's challenge ciphertexts: `(ts, tG)` of the instance placed at index `j`. -/
def ctFC (κ : Ω → CoinsC P) (C : Code Pos Msg P.a P.b) (j : ℕ) (M : Mat P.n) (S : MatS P.n P.a)
    (U : Vec P.n) (G : Col P.a) (r : Fin P.n ⊕ Fin P.n → Bool) (ω : OmC P Ω) :
    Msg × Msg → CT P Pos :=
  ctC C j (tMC (qEquiv r).1 (qEquiv r).2 (perpU (qEquiv r).1 ω.1) M)
    (tS (qEquiv r).1 (qEquiv r).2 ω.2.1 M S) (ts (qEquiv r).1 (perpU (qEquiv r).1 ω.1) U)
    (tG (qEquiv r).1 ω.2.1 U G) (κ ω.2.2)
/-- The predictor's output flip. -/
def flFC (κ : Ω → CoinsC P) (_r : Fin P.n ⊕ Fin P.n → Bool) (ω : OmC P Ω) : Bool :=
  flC P (κ ω.2.2)
/-- **The ciphertext-side quantum decoder** for hybrid index `j` on the (C1) instance
`(M, S, U, G)`. -/
noncomputable def decC (κ : Ω → CoinsC P) (C : Code Pos Msg P.a P.b) (j : ℕ) (M : Mat P.n)
    (S : MatS P.n P.a) (U : Vec P.n) (G : Col P.a) :=
  glRun (A.predU (pkFC (Ω := Ω) M S) (ctFC κ C j M S U G) (flFC κ))
    (coinStart (OmC P Ω) A.advice)
open Classical in
/-- **Success of the ciphertext-side decoder at index `j`**: on a uniform (C1) instance, the
measured candidate `(r1', r2')` is a valid solution (weights `wr`, `r1' + r2' Mᵀ = U`,
`S r2'ᵀ = G`). -/
noncomputable def succCj (κ : Ω → CoinsC P) (C : Code Pos Msg P.a P.b) (j : ℕ) : ℝ :=
  avg fun M : Mat P.n => avg fun S : MatS P.n P.a => avg fun z : Secret (Fin P.n) P.wr =>
    measureProb (A.decC κ C j M S (pubU z M) (pubG z S))
      (univ.filter fun p => IsSolutionC P.wr M S (pubU z M) (pubG z S) (candOf p.1))
/-- **Success of the ciphertext-side decoder** with a uniform index `j < b`. -/
noncomputable def succC (κ : Ω → CoinsC P) (C : Code Pos Msg P.a P.b) : ℝ :=
  avg fun j : Fin P.b => A.succCj κ C j
end CircuitAttacker
namespace CircuitAttacker
variable {P : Params} {Pos Msg V : Type} [Fintype Msg] [Fintype V]
variable (A : CircuitAttacker P Pos Msg V)
end CircuitAttacker
end Gamgee.Quantum
end
