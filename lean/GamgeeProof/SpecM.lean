module
public import CslibFrontier.Computability.QueryComplexity.Quantum.MeasuredPrefix
import all CslibFrontier.Computability.QueryComplexity.Quantum.MeasuredPrefix
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQueryUpdate
public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Game.HiddenBit
public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Salted.Correctness
import all CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Salted.Correctness
public import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
public import CslibFrontier.Foundations.Control.Monad.StateT
public import CslibFrontier.Foundations.Data.List.Lookup
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Represented
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
public import CslibFrontier.Probability.PMF.Bind
public import CslibFrontier.Probability.PMF.Support
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.Product.Split
public import CslibFrontier.Tactic.GameHop
public import CslibFrontier.Tactic.SuppCases
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Lagrange
section
@[expose] public section
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability
open scoped ENNReal NNReal
/-- Salted joint-hash KEM data: CSLib's `Salted.Scheme` (explicit-coin PKE, key sampler, the two
public prefixes) plus the message, salt and rejection-seed samplers. The rejection seed is sampled
independently of the PKE key, as after a PRG hop on the key-derivation XOF.
`toScheme.rejectionSecret` is not read by any game here (nor by
CSLib's salted handlers, which start after the seed-guessing hop). -/
structure JointKEM (PK SK M R CT JointPrefix Salt RejectPrefix Sigma K : Type) where
  /-- CSLib's salted-FO data. -/
  toScheme : Scheme PK SK M R CT JointPrefix Salt RejectPrefix Sigma K
  /-- Encapsulated message sampler (uniform in HQC). -/
  sampleMsg : ProbComp M
  /-- Salt sampler (uniform in HQC). -/
  sampleSalt : ProbComp Salt
  /-- Implicit-rejection seed sampler (uniform in HQC after the PRG hop). -/
  sampleSigma : ProbComp Sigma
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K : Type}
/-- Cost counting adversary queries to the rejection oracle `J`. -/
@[simp] def rejectionCost : Query JointPrefix M Salt RejectPrefix Sigma CT → ℕ
  | .joint _ => 0
  | .rejection _ => 1
  | .decaps _ => 0
namespace JointKEM
variable (S : JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
/-- Implicit-rejection decapsulation with fixed `G`, `J` and rejection seed `σ`. -/
def decaps [DecidableEq CT] (G : JointInput JointPrefix M Salt → JointReply K R)
    (J : RejectionInput RejectPrefix Sigma CT Salt → K) (pk : PK) (sk : SK) (σ : Sigma)
    (c : Ciphertext CT Salt) : K :=
  match S.toScheme.pke.dec sk c.pke with
  | none => J ⟨S.toScheme.rejectionPrefix pk, σ, c⟩
  | some m' =>
    let reply := G (S.toScheme.jointInput pk m' c.salt)
    if S.toScheme.pke.encDet pk m' reply.coins = c.pke then reply.key
    else J ⟨S.toScheme.rejectionPrefix pk, σ, c⟩
/-- The plain lazy joint random oracle `G`: a new input gets fresh coins and a fresh key. -/
noncomputable def lazyJoint [DecidableEq (JointInput JointPrefix M Salt)]
    (input : JointInput JointPrefix M Salt) :
    StateT (CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) PMF (JointReply K R) :=
  fun st =>
    match st.jointCache.lookup input with
    | some reply => PMF.pure (reply, st)
    | none =>
      (ProbComp.eval S.toScheme.pke.sampleCoins).bind fun coins =>
        (ProbComp.eval S.toScheme.sampleKey).map fun key =>
          (⟨key, coins⟩, { st with jointCache := (input, ⟨key, coins⟩) :: st.jointCache })
/-- Decapsulation against the lazy `G`, with the fallback key supplied by `fallback`. -/
noncomputable def decapsWith [DecidableEq (JointInput JointPrefix M Salt)] [DecidableEq CT]
    (pk : PK) (sk : SK)
    (fallback : Ciphertext CT Salt →
      StateT (CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) PMF K)
    (c : Ciphertext CT Salt) :
    StateT (CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) PMF (Option K) :=
  match S.toScheme.pke.dec sk c.pke with
  | none => some <$> fallback c
  | some m' => do
    let reply ← S.lazyJoint (S.toScheme.jointInput pk m' c.salt)
    if S.toScheme.pke.encDet pk m' reply.coins = c.pke then return some reply.key
    else some <$> fallback c
/-- `G0` handler: lazy `G`, lazy `J` shared by the adversary and by decapsulation, which falls back
to `J(rejectionPrefix pk, σ, c)`. Decapsulation of the challenge is refused. -/
noncomputable def romHandler [DecidableEq (JointInput JointPrefix M Salt)]
    [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
    [DecidableEq CT] (pk : PK) (sk : SK) (σ : Sigma) (challenge : Ciphertext CT Salt) :
    (q : Query JointPrefix M Salt RejectPrefix Sigma CT) →
      StateT (CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) PMF (Response K R q) :=
  Query.dispatch S.lazyJoint S.toScheme.rejection
    (S.decapsWith pk sk fun c => S.toScheme.rejection ⟨S.toScheme.rejectionPrefix pk, σ, c⟩)
    challenge
end JointKEM
end Gamgee.SaltedFO
end
end
section
public section
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability
open scoped Cslib ENNReal NNReal
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K : Type}
/-- The four independent tables both games are read through: joint coins and joint keys indexed
by joint input, `LD` keys indexed by ciphertext, `J` keys indexed by rejection input. -/
abbrev TableSpec (JointPrefix M Salt RejectPrefix Sigma CT K R : Type) :=
  (((fun _ : JointInput JointPrefix M Salt => R) ⊕ₒ
      (fun _ : JointInput JointPrefix M Salt => K)) ⊕ₒ
    (fun _ : Ciphertext CT Salt => K)) ⊕ₒ
  (fun _ : RejectionInput RejectPrefix Sigma CT Salt => K)
/-- Index type of `TableSpec`. -/
abbrev TableIdx (JointPrefix M Salt RejectPrefix Sigma CT : Type) :=
  ((JointInput JointPrefix M Salt ⊕ JointInput JointPrefix M Salt) ⊕ Ciphertext CT Salt) ⊕
    RejectionInput RejectPrefix Sigma CT Salt
namespace JointKEM
variable (S : JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
/-- Sampling law of the four tables. -/
noncomputable abbrev tableDist :
    (q : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
      PMF (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R q) :=
  OracleComp.sumHandler
    (OracleComp.sumHandler
      (OracleComp.sumHandler (fun _ => ProbComp.eval S.toScheme.pke.sampleCoins)
        (fun _ => ProbComp.eval S.toScheme.sampleKey))
      (fun _ => ProbComp.eval S.toScheme.sampleKey))
    (fun _ => ProbComp.eval S.toScheme.sampleKey)
/-- Assemble a table from its four parts. -/
def mkTable (C : JointInput JointPrefix M Salt → R) (KJ : JointInput JointPrefix M Salt → K)
    (LD : Ciphertext CT Salt → K) (J : RejectionInput RejectPrefix Sigma CT Salt → K) :
    (q : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
      TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R q
  | .inl (.inl (.inl x)) => C x
  | .inl (.inl (.inr x)) => KJ x
  | .inl (.inr c) => LD c
  | .inr j => J j
section readIndex
variable [DecidableEq CT] (pk : PK) (sk : SK) (C : JointInput JointPrefix M Salt → R)
end readIndex
section Pointwise
variable [DecidableEq (Ciphertext CT Salt)] [DecidableEq CT] (pk : PK) (sk : SK)
  (C : JointInput JointPrefix M Salt → R)
  (f : JointInput JointPrefix M Salt ⊕ Ciphertext CT Salt → K)
  (J : RejectionInput RejectPrefix Sigma CT Salt → K)
end Pointwise
end JointKEM
end Gamgee.SaltedFO
end
end
section
@[expose] public section
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability
open scoped ENNReal NNReal
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K : Type}
namespace JointKEM
variable (S : JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
variable [DecidableEq (JointInput JointPrefix M Salt)]
  [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
/-- `ProbComp` transcription of CSLib's keyless joint oracle `Scheme.simJoint` (CSLib's private
`cacheJoint` with the validity test `fun _ _ => True`): a cached input returns its reply; a fresh
target-prefix input draws coins and takes its key from `LD` at its ciphertext (sampling and
recording a fresh `LD` entry if absent); a fresh off-target input draws coins and an independent
key. -/
noncomputable def simJointComp (pk : PK) (input : JointInput JointPrefix M Salt) :
    StateT (CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) ProbComp (JointReply K R) :=
  fun st =>
    match st.jointCache.lookup input with
    | some reply => pure (reply, st)
    | none => do
      let coins ← S.toScheme.pke.sampleCoins
      if input = S.toScheme.jointInput pk input.message input.salt then
        let ciphertext : Ciphertext CT Salt :=
          ⟨S.toScheme.pke.encDet pk input.message coins, input.salt⟩
        match st.decapsCache.lookup ciphertext with
        | some key =>
          pure (⟨key, coins⟩, { st with jointCache := (input, ⟨key, coins⟩) :: st.jointCache })
        | none => do
          let key ← S.toScheme.sampleKey
          pure (⟨key, coins⟩, { st with
            jointCache := (input, ⟨key, coins⟩) :: st.jointCache
            decapsCache := (ciphertext, key) :: st.decapsCache })
      else do
        let key ← S.toScheme.sampleKey
        pure (⟨key, coins⟩, { st with jointCache := (input, ⟨key, coins⟩) :: st.jointCache })
/-- `ProbComp` transcription of CSLib's lazy rejection oracle `Scheme.rejection`. -/
noncomputable def rejectionComp (input : RejectionInput RejectPrefix Sigma CT Salt) :
    StateT (CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) ProbComp K :=
  fun st =>
    match st.rejectionCache.lookup input with
    | some key => pure (key, st)
    | none => do
      let key ← S.toScheme.sampleKey
      pure (key, { st with rejectionCache := (input, key) :: st.rejectionCache })
/-- `ProbComp` transcription of CSLib's ciphertext-indexed table `Scheme.decapsKey` (`LD`). -/
noncomputable def decapsKeyComp (ciphertext : Ciphertext CT Salt) :
    StateT (CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) ProbComp K :=
  fun st =>
    match st.decapsCache.lookup ciphertext with
    | some key => pure (key, st)
    | none => do
      let key ← S.toScheme.sampleKey
      pure (key, { st with decapsCache := (ciphertext, key) :: st.decapsCache })
/-- `ProbComp` transcription of CSLib's keyless simulator `Scheme.simHandler`: `simJointComp`,
`rejectionComp`, and decapsulation answered from `LD` (no decryption, no `G` query), with
decapsulation of the challenge refused. It takes no secret key. -/
noncomputable def simHandlerComp (pk : PK) (challenge : Ciphertext CT Salt) :
    (q : Query JointPrefix M Salt RejectPrefix Sigma CT) →
      StateT (CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) ProbComp
        (Response K R q) :=
  Query.dispatch (S.simJointComp pk) S.rejectionComp (fun c => some <$> S.decapsKeyComp c)
    challenge
/-- **The IND-CPA reduction of the salted proof** (salted analogue of CSLib's `romCpaReduction`).
The first stage receives `pk`, draws the challenge messages
`m₀, m₁ ← sampleMsg` itself and keeps `(pk, m₁)`. The second stage receives the PKE challenge
ciphertext `c`, draws a salt, the adversary's coins `ω` and an independent key `k`, runs
`A.run ω` on `⟨pk, (c, salt), k⟩` against the keyless simulator from empty caches, and outputs
whether the joint oracle was asked at `(jointPrefix pk, m₁, salt)`. With challenge bit `true` the
reduction's experiment is the one-wayness experiment averaged over `ω`; with bit
`false`, `m₁` is independent of the run. -/
noncomputable def owCpaReduction
    (A : RandomizedAdversary PK JointPrefix M Salt RejectPrefix Sigma CT K R) :
    TwoStage PK (MessagePair M) CT Bool (PK × M) where
  choose pk := do
    let m₀ ← S.sampleMsg
    let m₁ ← S.sampleMsg
    return (⟨m₀, m₁⟩, (pk, m₁))
  guess := fun (pk, m₁) cPke => do
    let salt ← S.sampleSalt
    let ω ← A.coins
    let k ← S.toScheme.sampleKey
    let c : Ciphertext CT Salt := ⟨cPke, salt⟩
    let z ← (OracleComp.interpret (S.simHandlerComp pk c) (A.run ω ⟨pk, c, k⟩)).run {}
    return (z.2.jointCache.lookup (S.toScheme.jointInput pk m₁ salt)).isSome
variable [DecidableEq CT]
end JointKEM
end Gamgee.SaltedFO
end
end
section
public section
namespace Cslib.Quantum.O2H
open Finset
open scoped BigOperators
variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
/-- Projection onto query indices outside `S`. -/
noncomputable abbrev projNotS (S : Finset ι) : ValueState ι V W →ₗ[ℂ] ValueState ι V W :=
  projOutcomes (fun x : ι × V × W => ¬ x.1 ∈ S)
variable (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) (ψ : ValueState ι V W)
end Cslib.Quantum.O2H
end
end
section
public section
namespace Cslib.Quantum
open Finset OracleComp
open scoped BigOperators
namespace MeasuredPrefix
variable {ι D V W : Type} [Fintype ι] [Fintype V] [Fintype W]
/-- Number of coherent-query nodes of a prefix. -/
@[expose] def queryCount {B} [Fintype B] : MeasuredPrefix ι D V W B → ℕ
  | .start => 0
  | .localGate (history := _) p _ => p.queryCount
  | .coherent (history := _) p _ _ => p.queryCount + 1
  | .measure (history := _) (labels := _) (eqLabel := _) p _ => p.queryCount
  | .service (history := _) (labels := _) (eqLabel := _) p _ _ _ => p.queryCount
variable [DecidableEq ι]
/-- Outcomes `(b, x)` with the coherent query enabled on history `b` and query register in
`S`. -/
@[expose] def findSet {B} [Fintype B] (enabled : B → Bool) (S : Finset ι) :
    Finset (B × (ι × V × W)) :=
  univ.filter fun x => enabled x.1 = true ∧ x.2.1 ∈ S
variable (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ : ValueState ι V W)
/-- Sum over the coherent-query nodes of the probability that the run with `H`, stopped just
before that node and measured, has the query enabled and its query register in `S`. -/
@[expose] noncomputable def findSum (H : ι → D) (S : Finset ι) {B} [Fintype B] :
    MeasuredPrefix ι D V W B → ℝ
  | .start => 0
  | .localGate (history := _) p _ => p.findSum H S
  | .coherent (history := _) p enabled _ =>
    p.findSum H S + measureProb (p.outcomeIsometry step H ψ) (findSet enabled S)
  | .measure (history := _) (labels := _) (eqLabel := _) p _ => p.findSum H S
  | .service (history := _) (labels := _) (eqLabel := _) p _ _ _ => p.findSum H S
/-- `P_find`: pick `i` uniformly in `{1, ..., T}`, run with `H` up to just before the `i`-th
coherent query, measure its query register and test membership in `S`. Indices beyond
`queryCount p` never find. Zero when `T = 0`. -/
@[expose] noncomputable def findProb {B} [Fintype B] (p : MeasuredPrefix ι D V W B) (H : ι → D)
    (S : Finset ι) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * p.findSum step ψ H S
/-- Probability that the final classical history and quantum register lie in `accept`. -/
@[expose] noncomputable def acceptProb {B} [Fintype B] (p : MeasuredPrefix ι D V W B)
    (H : ι → D) (accept : Finset (B × (ι × V × W))) : ℝ :=
  measureProb (p.outcomeIsometry step H ψ) accept
/-- The no-find branch of the run against the semi-classical oracle for `S` (Ambainis, Hamburg and
Unruh 2019): before each enabled coherent query the branch keeps only query indices outside `S`.
Measurements and services act as in `state`, on the table `H`. Unnormalised;
`Σ_b ‖statePunct b‖² = Pr[¬Find]`. -/
@[expose] noncomputable def statePunct (H : ι → D) (S : Finset ι) {B} [Fintype B] :
    MeasuredPrefix ι D V W B → B → ValueState ι V W
  | .start, _ => ψ
  | .localGate (history := _) p g, b => g b (p.statePunct H S b)
  | .coherent (history := _) p enabled gate, b =>
    gate b (if enabled b then valueOracle step H (O2H.projNotS S (p.statePunct H S b))
      else p.statePunct H S b)
  | .measure (history := _) (labels := _) (eqLabel := _) p read, (b, m) =>
    projOutcomes (fun x => read b x = m) (p.statePunct H S b)
  | .service (history := _) (labels := _) (eqLabel := _) p run _ _, (b, r) =>
    if evalPure H (run b) = r then p.statePunct H S b else 0
/-- The no-find branches collected into one outcome vector. -/
@[expose] noncomputable def punctVec {B} [Fintype B] (p : MeasuredPrefix ι D V W B) (H : ι → D)
    (S : Finset ι) : EuclideanSpace ℂ (B × (ι × V × W)) :=
  WithLp.toLp 2 fun x => (p.statePunct step ψ H S x.1).ofLp x.2
/-- `P_find` of the semi-classical oracle: probability that some enabled coherent query is found
in `S`. -/
@[expose] noncomputable def findProbSC {B} [Fintype B] (p : MeasuredPrefix ι D V W B)
    (H : ι → D) (S : Finset ι) : ℝ :=
  1 - ∑ b, ‖p.statePunct step ψ H S b‖ ^ 2
/-- `P_right = Pr[accept ∧ ¬Find]`. -/
@[expose] noncomputable def rightProbSC {B} [Fintype B] (p : MeasuredPrefix ι D V W B)
    (H : ι → D) (S : Finset ι) (accept : Finset (B × (ι × V × W))) : ℝ :=
  measureProb (p.punctVec step ψ H S) accept
end MeasuredPrefix
namespace O2H
open MeasuredPrefix
/-- **Semi-classical one-way to hiding for prefixes** (Ambainis, Hamburg and Unruh 2019 Theorem 1,
published constant `T + 1`), one table. -/
@[expose] def SemiClassicalO2HPrefix (ι D V W : Type) [Fintype ι] [Fintype V] [Fintype W]
    [DecidableEq ι] : Prop :=
  ∀ (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ : ValueState ι V W),
    ‖ψ‖ = 1 → ∀ {B : Type} [Fintype B] (p : MeasuredPrefix ι D V W B) (H : ι → D)
    (S : Finset ι) (T : ℕ), p.queryCount ≤ T → ∀ (accept : Finset (B × (ι × V × W))),
      |p.acceptProb step ψ H accept - p.rightProbSC step ψ H S accept| ≤
          2 * Real.sqrt ((T + 1) * p.findProbSC step ψ H S) ∧
        |Real.sqrt (p.acceptProb step ψ H accept) - Real.sqrt (p.rightProbSC step ψ H S accept)| ≤
          Real.sqrt ((T + 1) * p.findProbSC step ψ H S)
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
end O2H
namespace MeasuredPrefix
variable {ι D V W : Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
end MeasuredPrefix
namespace O2H
open MeasuredPrefix
end O2H
namespace O2H
open MeasuredPrefix
/-- **Search in a semi-classical oracle, prefixes** (Ambainis, Hamburg and Unruh 2019 Theorem 2 with
`d = T`). -/
@[expose] def SemiClassicalSearchPrefix (ι D V W : Type) [Fintype ι] [Fintype V] [Fintype W]
    [DecidableEq ι] : Prop :=
  ∀ (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ : ValueState ι V W),
    ‖ψ‖ = 1 → ∀ {B : Type} [Fintype B] (p : MeasuredPrefix ι D V W B) (H : ι → D)
    (S : Finset ι) (T : ℕ), p.queryCount ≤ T →
      p.findProbSC step ψ H S ≤ 4 * T * p.findProb step ψ H S T
end O2H
namespace MeasuredPrefix
variable {ι D V W : Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
variable (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ : ValueState ι V W)
end MeasuredPrefix
namespace O2H
open MeasuredPrefix
variable {ι D V W : Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
end O2H
namespace O2H
open MeasuredPrefix
end O2H
end Cslib.Quantum
end
end
section
@[expose] public section
namespace Cslib.Quantum
open Finset
open scoped BigOperators
namespace MeasuredPrefix
variable {ι D V W : Type} [Fintype ι] [Fintype V] [Fintype W]
/-- Number of table reads of a prefix: one per coherent-query node (even where disabled) plus the
query budget `K` of each service node. -/
def readCount {B} [Fintype B] : MeasuredPrefix ι D V W B → ℕ
  | .start => 0
  | .localGate (history := _) p _ => p.readCount
  | .coherent (history := _) p _ _ => p.readCount + 1
  | .measure (history := _) (labels := _) (eqLabel := _) p _ => p.readCount
  | .service (history := _) (labels := _) (eqLabel := _) p _ K _ => p.readCount + K
end MeasuredPrefix
namespace QROM
/-- A simulated random oracle: a seed distribution and the table each seed stands for. -/
structure OracleSim (Seed ι D : Type) where
  /-- The seed distribution. -/
  dist : PMF Seed
  /-- The table a seed stands for. -/
  eval : Seed → ι → D
variable {Seed ι D : Type}
/-- **Perfect simulation against `q` table reads.** For every measured prefix with at most `q`
table reads (`readCount`), every unit starting state and every accepting set, the acceptance
probability averaged over `sim`'s seed equals the acceptance probability averaged uniformly over
all tables `ι → D`. -/
def SimPerfect [Fintype Seed] [Fintype ι] [DecidableEq ι] [Fintype D]
    (sim : OracleSim Seed ι D) (q : ℕ) : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W]
    (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ : ValueState ι V W),
    ‖ψ‖ = 1 → ∀ {B : Type} [Fintype B] (p : MeasuredPrefix ι D V W B), p.readCount ≤ q →
    ∀ accept : Finset (B × (ι × V × W)),
      ∑ s, (sim.dist s).toReal * p.acceptProb step ψ (sim.eval s) accept =
        ∑ H : ι → D, (Fintype.card (ι → D) : ℝ)⁻¹ * p.acceptProb step ψ H accept
end QROM
end Cslib.Quantum
end
end
section
@[expose] public section
namespace Cslib.Quantum.QROM
open Finset Probability
open scoped BigOperators NNReal ENNReal
/-- A query budget survives mapping the result. -/
theorem isQueryBounded_map {ι : Type} {spec : ι → Type} {α β : Type} (f : α → β)
    {x : OracleComp spec α} {n : ℕ} (h : x.IsQueryBounded n) : (f <$> x).IsQueryBounded n := by
  have h2 := h.bind (next := fun a => (pure (f a) : OracleComp spec β)) (m := 0)
    fun a => .pure (f a) 0
  rw [← bind_pure_comp]
  simpa [Function.comp_def] using h2
/-- Which of the two oracles an index of the combined table addresses. -/
inductive Tag
  /-- The joint key-and-coins oracle `G`. -/
  | g
  /-- The rejection oracle `J`. -/
  | j
  deriving DecidableEq, Fintype
/-- What a single call costs: a `G` query, a `J` query or a decapsulation query. -/
inductive Kind
  /-- A coherent query to `G`. -/
  | g
  /-- A coherent query to `J`. -/
  | j
  /-- A classical decapsulation query. -/
  | d
  deriving DecidableEq
/-- The cost kind of a coherent query to the oracle `t`. -/
def Tag.kind : Tag → Kind
  | .g => .g
  | .j => .j
section Encoding
variable {X₁ X₂ Y₁ Y₂ : Type}
/-- The oracle addressed by an index of the combined domain. -/
def tagOf : X₁ ⊕ X₂ → Tag
  | .inl _ => .g
  | .inr _ => .j
/-- The combined table of `G` and `J`: `G` on the left indices, `J` on the right ones. -/
def combine (G : X₁ → Y₁) (J : X₂ → Y₂) : X₁ ⊕ X₂ → Y₁ ⊕ Y₂ :=
  Sum.elim (fun x => .inl (G x)) (fun x => .inr (J x))
variable [Fintype X₁] [Fintype X₂] [DecidableEq X₁] [DecidableEq X₂] [Fintype Y₁] [Fintype Y₂]
  [Nonempty Y₁] [Nonempty Y₂]
end Encoding
section Step
variable {Y₁ Y₂ V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [AddCommGroup V₁] [AddCommGroup V₂]
/-- **The combined XOR oracle step** on the response register `V₁ × V₂`: a `G` value `y` adds
`enc₁ y` to the first component, a `J` value adds `enc₂ y` to the second. With `V₁`, `V₂` bit
strings and `+` the XOR, this is the standard oracle `|x, y⟩ ↦ |x, y ⊕ H(x)⟩` of each. -/
noncomputable def combinedStep (enc₁ : Y₁ → V₁) (enc₂ : Y₂ → V₂) :
    Y₁ ⊕ Y₂ → (EuclideanSpace ℂ (V₁ × V₂) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (V₁ × V₂))
  | .inl y => addStep (enc₁ y, 0)
  | .inr y => addStep (0, enc₂ y)
end Step
section Attacker
variable (X₁ X₂ V W Q A : Type) [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W] [Fintype A]
  [DecidableEq A]
/-- **The attacker's program** over the combined domain `X₁ ⊕ X₂`, response register `V`,
workspace `W`, classical requests `Q` with replies `A`. The index `B` is the type of outward
classical histories (measurement outcomes and replies).

* `gate`: a table-independent isometry chosen by the history;
* `query t`: a coherent query to the oracle `t` (`G` or `J`), fixed when the program is written.
  The game first measures which oracle the query register addresses (a `Tag`, recorded in the
  history); the combined oracle is applied on the branches where that tag is `t` and `enabled`
  holds, and skipped elsewhere; then an isometry;
* `measure`: measure a classical label of the computational basis, keep the projected state;
* `classical`: send the classical request `ask b` (a decapsulation query, in the FO games) to the
  game and record its reply.

`G` and `J` are reached only through coherent queries: a classical query is the special case of a
coherent query on a basis state. -/
inductive QAttack : (B : Type) → [Fintype B] → Type 1
  /-- Nothing has happened yet. -/
  | start : QAttack Unit
  /-- A table-independent isometry selected by the history. -/
  | gate {B} [instB : Fintype B] (prior : QAttack B)
      (g : B → ValueState (X₁ ⊕ X₂) V W →ₗᵢ[ℂ] ValueState (X₁ ⊕ X₂) V W) : QAttack B
  /-- Measure the oracle tag of the query register, make one coherent query to the oracle `t` on
  the branches with that tag where `enabled` holds, then apply an isometry. -/
  | query {B} [instB : Fintype B] (prior : QAttack B) (t : Tag) (enabled : B → Bool)
      (g : B → ValueState (X₁ ⊕ X₂) V W →ₗᵢ[ℂ] ValueState (X₁ ⊕ X₂) V W) : QAttack (B × Tag)
  /-- Measure a classical label. -/
  | measure {B M} [instB : Fintype B] [instM : Fintype M] [decM : DecidableEq M] (prior : QAttack B)
      (read : B → (X₁ ⊕ X₂) × V × W → M) : QAttack (B × M)
  /-- A classical request to the game's service. -/
  | classical {B} [instB : Fintype B] (prior : QAttack B) (ask : B → Q) : QAttack (B × A)
variable {X₁ X₂ V W Q A}
/-- **A classical service of the game** (decapsulation, in the FO games): for each request, a
program on the combined table making at most two table reads. Its table reads are exactly the
`OracleComp.query` points of `run`, so a service that computes its reply from explicit data (a
secret key, a table drawn by the game) makes no table read at all. -/
structure Service (X₁ X₂ D Q A : Type) where
  /-- The program answering a request; it may read the same table as the coherent oracle. -/
  run : Q → OracleComp (fun _ : X₁ ⊕ X₂ => D) A
  /-- At most two table reads per request. -/
  budget : ∀ q, (run q).IsQueryBounded 2
namespace QAttack
variable {D : Type}
/-- **Compilation into CSLib's measured prefix.** A coherent query is a tag measurement followed
by a conditional coherent call; a classical request is a service node running the game's program. -/
def toPrefix (svc : Service X₁ X₂ D Q A) :
    {B : Type} → [Fintype B] → QAttack X₁ X₂ V W Q A B → MeasuredPrefix (X₁ ⊕ X₂) D V W B
  | _, _, .start => .start
  | _, _, .gate (instB := _) p g => .localGate (p.toPrefix svc) g
  | _, _, .query (instB := _) p t enabled g =>
      .coherent (.measure (p.toPrefix svc) fun _ x => tagOf x.1)
        (fun bt => enabled bt.1 && decide (bt.2 = t)) (fun bt => g bt.1)
  | _, _, .measure (instB := _) (instM := _) (decM := _) p read => .measure (p.toPrefix svc) read
  | _, _, .classical (instB := _) p ask =>
      .service (p.toPrefix svc) (fun b => svc.run (ask b)) 2 (fun b => svc.budget (ask b))
/-- **Query count** of kind `k`: the number of coherent-query nodes to that oracle (`G` or `J`),
or of classical requests (`d`). A node counts
even on histories where it is skipped, so the count bounds every history's number of calls. -/
def count (k : Kind) : {B : Type} → [Fintype B] → QAttack X₁ X₂ V W Q A B → ℕ
  | _, _, .start => 0
  | _, _, .gate (instB := _) p _ => p.count k
  | _, _, .query (instB := _) p t _ _ => p.count k + if t.kind = k then 1 else 0
  | _, _, .measure (instB := _) (instM := _) (decM := _) p _ => p.count k
  | _, _, .classical (instB := _) p _ => p.count k + if k = .d then 1 else 0
end QAttack
/-- **A quantum attacker** with classical input `Ch`: workspace `W`, history type `Lab`, a unit
starting state for each input (no further quantum advice), a program for each input, and the
final computational-basis measurement of the output bit. -/
structure QAdversary (X₁ X₂ V Q A Ch : Type) [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype A]
    [DecidableEq A] where
  /-- Private workspace register. -/
  W : Type
  [fintypeW : Fintype W]
  /-- Outward classical histories. -/
  Lab : Type
  [fintypeLab : Fintype Lab]
  /-- Starting state on classical input `ch`. -/
  init : Ch → ValueState (X₁ ⊕ X₂) V W
  /-- Starting states are unit vectors. -/
  norm_init : ∀ ch, ‖init ch‖ = 1
  /-- The program on classical input `ch`. -/
  prog : Ch → QAttack X₁ X₂ V W Q A Lab
  /-- The output bit, read from the history and the final basis outcome. -/
  guess : Ch → Lab → (X₁ ⊕ X₂) × V × W → Bool
attribute [instance] QAdversary.fintypeW QAdversary.fintypeLab
/-- The bit that is `true` with probability `min 1 (max 0 x)` (used with `x ∈ [0, 1]`). -/
noncomputable def bitOf (x : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b => cond b (ENNReal.ofReal (min 1 x)) (1 - ENNReal.ofReal (min 1 x))) (by
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
    exact add_tsub_cancel_of_le (ENNReal.ofReal_le_one.mpr (min_le_left _ _)))
namespace QAdversary
variable {Ch D : Type} (Adv : QAdversary X₁ X₂ V Q A Ch)
  (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
/-- **Born-rule probability that the attacker outputs `true`** on input `ch`, against table `T`
and service `svc`: the squared norm of the outcome vector on the histories and final basis states
where `guess` is `true`. -/
noncomputable def acceptProb (svc : Service X₁ X₂ D Q A) (T : X₁ ⊕ X₂ → D) (ch : Ch) : ℝ :=
  measureProb (MeasuredPrefix.outcomeIsometry step ((Adv.prog ch).toPrefix svc) T (Adv.init ch))
    (univ.filter fun lx => Adv.guess ch lx.1 lx.2)
/-- The attacker's output bit as a distribution: `true` with probability `acceptProb`. -/
noncomputable def output (svc : Service X₁ X₂ D Q A) (T : X₁ ⊕ X₂ → D) (ch : Ch) : PMF Bool :=
  bitOf (Adv.acceptProb step svc T ch)
/-- **Query bounds**: on every input, at most `qG` coherent-query nodes to `G`, `qJ` to `J` and
`qD` classical (decapsulation) requests. -/
def QueryBounded (qG qJ qD : ℕ) : Prop :=
  ∀ ch, (Adv.prog ch).count .g ≤ qG ∧ (Adv.prog ch).count .j ≤ qJ ∧ (Adv.prog ch).count .d ≤ qD
end QAdversary
end Attacker
end Cslib.Quantum.QROM
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM Finset
open scoped Cslib ENNReal NNReal BigOperators
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K : Type}
/-- **The quantum IND-CCA attacker of the salted FO KEM**: combined domain (joint inputs, then
rejection inputs), response register `(K × R) × K`, classical requests decapsulation queries
(a ciphertext, answered by a key or `none`), classical input the KEM challenge `⟨pk, c*, K*⟩`. -/
abbrev QAdv (PK JointPrefix M Salt RejectPrefix Sigma CT K R : Type) [Fintype JointPrefix]
    [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [Fintype K]
    [Fintype R] [DecidableEq K] :=
  QAdversary (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
    ((K × R) × K) (Ciphertext CT Salt) (Option K) (KEM.Challenge PK (Ciphertext CT Salt) K)
section Oracle
variable [AddCommGroup K] [AddCommGroup R]
/-- The oracle step of the FO game: `G`'s reply `(key, coins)` is XORed into the first register,
`J`'s key into the second. -/
noncomputable def foStep [Fintype K] [Fintype R] :
    JointReply K R ⊕ K → (EuclideanSpace ℂ ((K × R) × K) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((K × R) × K)) :=
  combinedStep (fun r : JointReply K R => (r.key, r.coins)) id
/-- The oracle spec of the combined table. -/
abbrev QSpec (JointPrefix M Salt RejectPrefix Sigma CT K R : Type) :=
  fun _ : JointInput JointPrefix M Salt ⊕ RejectionInput RejectPrefix Sigma CT Salt =>
    JointReply K R ⊕ K
/-- Read `G` at `x` from the combined table (a mistyped entry, which never occurs in the games,
reads as zero). -/
def readG (x : JointInput JointPrefix M Salt) :
    OracleComp (QSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (JointReply K R) :=
  (fun d => Sum.elim id (fun _ => ⟨0, 0⟩) d) <$>
    OracleComp.query (spec := QSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (.inl x)
/-- Read `J` at `j` from the combined table. -/
def readJ (j : RejectionInput RejectPrefix Sigma CT Salt) :
    OracleComp (QSpec JointPrefix M Salt RejectPrefix Sigma CT K R) K :=
  (fun d => Sum.elim (fun _ => 0) id d) <$>
    OracleComp.query (spec := QSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (.inr j)
theorem readG_bounded (x : JointInput JointPrefix M Salt) :
    (readG (RejectPrefix := RejectPrefix) (Sigma := Sigma) (CT := CT) (K := K) (R := R)
      x).IsQueryBounded 1 :=
  .liftBind _ _ 0 fun _ => .pure _ _
omit [AddCommGroup R] in
theorem readJ_bounded (j : RejectionInput RejectPrefix Sigma CT Salt) :
    (readJ (JointPrefix := JointPrefix) (M := M) (K := K) (R := R) j).IsQueryBounded 1 :=
  .liftBind _ _ 0 fun _ => .pure _ _
end Oracle
/-- **A decapsulation service** from a decapsulation program `dec` (at most two table reads per
ciphertext), refusing the challenge `c*` (the refusal of `Query.dispatch`). -/
def decapsService [DecidableEq (Ciphertext CT Salt)]
    (dec : Ciphertext CT Salt → OracleComp (QSpec JointPrefix M Salt RejectPrefix Sigma CT K R)
      (Option K))
    (hdec : ∀ c, (dec c).IsQueryBounded 2) (cStar : Ciphertext CT Salt) :
    Service (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
      (JointReply K R ⊕ K) (Ciphertext CT Salt) (Option K) where
  run c := if c = cStar then pure none else dec c
  budget c := by
    by_cases h : c = cStar
    · simp only [h, ↓reduceIte]; exact .pure _ _
    · simp only [h, ↓reduceIte]; exact hdec c
namespace JointKEM
variable (S : JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
section Games
variable [AddCommGroup K] [AddCommGroup R]
/-- **Decapsulation with an explicit rejection program** `rej`: decrypt, read `G` at
`(jointPrefix pk, m', salt)`, re-encrypt, and on rejection answer `rej c`. The table reads are
the `G` read and whatever `rej` reads. -/
def qDecapsWith [DecidableEq CT] (pk : PK) (sk : SK)
    (rej : Ciphertext CT Salt → OracleComp (QSpec JointPrefix M Salt RejectPrefix Sigma CT K R) K)
    (c : Ciphertext CT Salt) :
    OracleComp (QSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (Option K) :=
  match S.toScheme.pke.dec sk c.pke with
  | none => some <$> rej c
  | some m' => readG (S.toScheme.jointInput pk m' c.salt) >>= fun reply =>
      if S.toScheme.pke.encDet pk m' reply.coins = c.pke then pure (some reply.key)
      else some <$> rej c
theorem qDecapsWith_bounded [DecidableEq CT] (pk : PK) (sk : SK)
    (rej : Ciphertext CT Salt → OracleComp (QSpec JointPrefix M Salt RejectPrefix Sigma CT K R) K)
    (hrej : ∀ c, (rej c).IsQueryBounded 1) (c : Ciphertext CT Salt) :
    (S.qDecapsWith pk sk rej c).IsQueryBounded 2 := by
  unfold qDecapsWith
  split
  · exact isQueryBounded_map _ ((hrej c).mono (by omega))
  · refine (readG_bounded _).bind (m := 1) fun reply => ?_
    split
    · exact .pure _ _
    · exact isQueryBounded_map _ (hrej c)
/-- **`G0`'s decapsulation** (the classical `decaps`, reading `G` and `J` from
the attacker's table): rejection reads `J(rejectionPrefix pk, σ, c)`. -/
def qDecaps [DecidableEq CT] (pk : PK) (sk : SK) (σ : Sigma) (c : Ciphertext CT Salt) :
    OracleComp (QSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (Option K) :=
  S.qDecapsWith pk sk (fun c => readJ ⟨S.toScheme.rejectionPrefix pk, σ, c⟩) c
/-- **`G0`'s service**: decapsulation on the combined table, refusing the challenge. -/
def qService [DecidableEq CT] [DecidableEq (Ciphertext CT Salt)] (pk : PK) (sk : SK)
    (σ : Sigma) (cStar : Ciphertext CT Salt) :
    Service (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
      (JointReply K R ⊕ K) (Ciphertext CT Salt) (Option K) :=
  decapsService (S.qDecaps pk sk σ)
    (S.qDecapsWith_bounded pk sk _ fun _ => readJ_bounded _) cStar
/-- `G` from the four classical tables: key from the joint-key table, coins from the coin table. -/
def gOf (t : (i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
    TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i)
    (x : JointInput JointPrefix M Salt) : JointReply K R :=
  ⟨t (.inl (.inl (.inr x))), t (.inl (.inl (.inl x)))⟩
/-- `J` from the four classical tables. -/
def jOf (t : (i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
    TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i)
    (j : RejectionInput RejectPrefix Sigma CT Salt) : K :=
  t (.inr j)
/-- The ciphertext-indexed table `LD` (`H_q`; also the independent rejection table
`R`) from the four classical tables. -/
def ldOfTable (t : (i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
    TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i)
    (c : Ciphertext CT Salt) : K :=
  t (.inl (.inr c))
/-- **`G1`'s service**: decapsulation reads `G`, and on rejection answers
`R(c) := LD(c)` from the game's own table, without reading `J`. -/
def qG1Service [DecidableEq CT] [DecidableEq (Ciphertext CT Salt)] (pk : PK) (sk : SK)
    (t : (i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
      TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i)
    (cStar : Ciphertext CT Salt) :
    Service (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
      (JointReply K R ⊕ K) (Ciphertext CT Salt) (Option K) :=
  decapsService (S.qDecapsWith pk sk fun c => pure (ldOfTable t c))
    (S.qDecapsWith_bounded pk sk _ fun _ => .pure _ _) cStar
/-- **`G5`'s service**: decapsulation answers `LD(c)` for every `c ≠ c*` (no decryption, no secret
key, no table read), refused on `c*`. -/
def g5Service [DecidableEq (Ciphertext CT Salt)]
    (t : (i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
      TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i) (cStar : Ciphertext CT Salt) :
    Service (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
      (JointReply K R ⊕ K) (Ciphertext CT Salt) (Option K) :=
  decapsService (fun c => pure (some (ldOfTable t c))) (fun _ => .pure _ _) cStar
variable [Fintype K] [Fintype R] [Fintype JointPrefix] [Fintype M] [Fintype Salt]
  [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [DecidableEq K]
  [DecidableEq CT] [DecidableEq (Ciphertext CT Salt)]
/-- **The common shape of the games.** Keys, seed, challenge message and salt, the random key and
the tables are drawn as in the classical eager form; the attacker's `G`
is `gF pk t`, its `J` is `jF pk σ t`, and decapsulation is the service `svcF keys σ t c*`. The
challenge is computed by the game from `gF` before the run (it is part of the attacker's input,
not a service). The output is the attacker's bit, with its Born-rule probability (challenge bit
`b`: `false` real key, `true` independent key `kRand ← sampleKey`). -/
noncomputable def qGameOf
    (gF : PK → ((i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
      TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i) →
      JointInput JointPrefix M Salt → JointReply K R)
    (jF : PK → Sigma → ((i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
      TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i) →
      RejectionInput RejectPrefix Sigma CT Salt → K)
    (svcF : PK × SK → Sigma → ((i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
      TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i) → Ciphertext CT Salt →
      Service (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
        (JointReply K R ⊕ K) (Ciphertext CT Salt) (Option K))
    (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (b : Bool) : PMF Bool :=
  (ProbComp.eval S.toScheme.pke.keyGen).bind fun keys =>
  (ProbComp.eval S.sampleSigma).bind fun σ =>
  (ProbComp.eval S.sampleMsg).bind fun mStar =>
  (ProbComp.eval S.sampleSalt).bind fun saltStar =>
  (ProbComp.eval S.toScheme.sampleKey).bind fun kRand =>
  (PMF.pi S.tableDist).bind fun t =>
    let r := gF keys.1 t (S.toScheme.jointInput keys.1 mStar saltStar)
    let cStar : Ciphertext CT Salt := ⟨S.toScheme.pke.encDet keys.1 mStar r.coins, saltStar⟩
    A.output foStep (svcF keys σ t cStar) (combine (gF keys.1 t) (jF keys.1 σ t))
      ⟨keys.1, cStar, if b then kRand else r.key⟩
/-- Winning probability of a hidden-bit game: uniform bit `b`, play `game b`, win when the
attacker's bit equals `b`. -/
noncomputable def guessWin (game : Bool → PMF Bool) : ℝ :=
  (((_root_.Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b => (game b).map (· == b)) true).toReal
/-- **`G0`: the QROM IND-CCA game** with challenge bit `b`: the attacker runs on the combined
table of `G` and `J` with coherent access, and decapsulation is the classical service `qService`,
reading `G` and `J` from the same table. -/
noncomputable def qIndCcaGame (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R)
    (b : Bool) : PMF Bool :=
  S.qGameOf (fun _ t => gOf t) (fun _ _ t => jOf t)
    (fun keys σ _ cStar => S.qService keys.1 keys.2 σ cStar) A b
/-- The hidden-bit QROM IND-CCA game: uniform bit `b`, play `qIndCcaGame A b`, win when the
attacker's bit equals `b` (the shape of the classical guessing game). -/
noncomputable def qIndCcaGuessGame (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) :
    PMF Bool :=
  (_root_.Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b => (S.qIndCcaGame A b).map (· == b)
/-- **Winning probability** of the QROM IND-CCA game: over keys, seed, challenge, tables, the
hidden bit and the attacker's measurement outcomes. -/
noncomputable def qIndCcaWin (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) : ℝ :=
  (S.qIndCcaGuessGame A true).toReal
/-- **QROM IND-CCA advantage** `|Pr[b' = b] - 1/2|` (hidden-bit form, as `Gamgee128Cca`). -/
noncomputable def qIndCcaAdvantage (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) :
    ℝ :=
  |S.qIndCcaWin A - 1 / 2|
variable [DecidableEq RejectPrefix] [DecidableEq Sigma]
/-- `J''`: the attacker's `J` overwritten on the secret-seed slice
`{(rejectionPrefix pk, σ)} × ciphertexts` by `R := LD`. -/
def jSeedOf (pk : PK) (σ : Sigma)
    (t : (i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
      TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i)
    (j : RejectionInput RejectPrefix Sigma CT Salt) : K :=
  if j.keyPrefix = S.toScheme.rejectionPrefix pk ∧ j.secret = σ then ldOfTable t j.ciphertext
  else jOf t j
/-- **`G0` with `R` in the input** (the run `Â^{J''}`): the attacker's `J` is
`J''` (`jSeedOf`), and decapsulation is `G1`'s service, which answers rejections from `R := LD`
and never reads `J`. It has the law of `G0` because `(J'', R)` has the law of `(J, J(h, σ, *))`
(a bijection of tables). It differs from `G1` only in the
attacker's `J` table, and only on the secret-seed slice: the set of the seed hop's
one-way-to-hiding step. -/
noncomputable def qG0RGame (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R)
    (b : Bool) : PMF Bool :=
  S.qGameOf (fun _ t => gOf t) S.jSeedOf (fun keys _ t cStar => S.qG1Service keys.1 keys.2 t cStar)
    A b
/-- **`G1`**: as `G0`, but decapsulation answers rejections with `R(c) := LD(c)`,
an independent table, instead of `J(h, σ, c)`. The seed `σ` is unused. -/
noncomputable def qG1Game (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R)
    (b : Bool) : PMF Bool :=
  S.qGameOf (fun _ t => gOf t) (fun _ _ t => jOf t)
    (fun keys _ t cStar => S.qG1Service keys.1 keys.2 t cStar) A b
variable [DecidableEq JointPrefix]
/-- `G5`'s joint oracle (after the good-coin switch back): coins from the coin
table; on the target prefix the key is `LD(Enc(pk, m; coins), salt)`, elsewhere the joint-key
table. -/
def g5Of (pk : PK) (t : (i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
    TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i)
    (x : JointInput JointPrefix M Salt) : JointReply K R :=
  if x.keyPrefix = S.toScheme.jointPrefix pk then
    ⟨ldOfTable t ⟨S.toScheme.pke.encDet pk x.message (gOf t x).coins, x.salt⟩, (gOf t x).coins⟩
  else gOf t x
/-- **`G5`**, the game in which the challenge step starts: `G` is `g5Of`, decapsulation is
`g5Service` (no table read), and the real challenge key is `LD(c*)`. No secret key is used. -/
noncomputable def qG5Game (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (b : Bool) :
    PMF Bool :=
  S.qGameOf S.g5Of (fun _ _ t => jOf t) (fun _ _ t cStar => g5Service t cStar) A b
/-- Winning probability of the hidden-bit `G5`. -/
noncomputable def qG5Win (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) : ℝ :=
  guessWin (S.qG5Game A)
variable [DecidableEq M]
/-- The coins on which `m` decrypts correctly under `(pk, sk)`: `R ∖ R_bad(m)` -/
def goodCoins (pk : PK) (sk : SK) (m : M) : Finset R :=
  univ.filter fun θ => S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk m θ) = some m
/-- Uniform good coins for `m` (`θ_x` of `G2`). If no coin is good, `δ(pk, sk) = 1` and the
paper excludes the key; the game then falls back to the coin sampler. -/
noncomputable def goodCoinDist (pk : PK) (sk : SK) (m : M) : PMF R :=
  if h : (S.goodCoins pk sk m).Nonempty then
    PMF.map Subtype.val (@_root_.Cslib.Probability.PMF.uniformOfFintype {θ // θ ∈ S.goodCoins pk sk m} _ h.to_subtype)
  else ProbComp.eval S.toScheme.pke.sampleCoins
/-- The good-coin table: for every joint input `x = (prefix, m, s)`, independent good coins for
`m`. -/
noncomputable def goodTable (pk : PK) (sk : SK) : PMF (JointInput JointPrefix M Salt → R) :=
  PMF.pi fun x : JointInput JointPrefix M Salt => S.goodCoinDist pk sk x.message
/-- Every message has a good coin under `(pk, sk)`. On key pairs where this fails, `G2` to `G4`
behave as `G1` (`qGameGoodAt`): there `δ(pk, sk) = 1`, so the good-coin bounds hold trivially on
those keys, and `G2 = G3 = G4` holds there by definition. -/
def AllGood (pk : PK) (sk : SK) : Prop :=
  ∀ m, (S.goodCoins pk sk m).Nonempty
instance (pk : PK) (sk : SK) : Decidable (S.AllGood pk sk) := by
  unfold AllGood; infer_instance
/-- **`G2` to `G4` for one key pair**: draws the challenge message and salt, the random key, the
four tables and the good-coin table `θg ← goodTable pk sk`. If every message has a good coin
(`AllGood`), the attacker's `G` is `gF pk θg t` and decapsulation `svcF keys t c*`; otherwise the
game is `G1`'s on that key pair (`G` from the tables, decapsulation `qG1Service`). `J` is the
table's `J`. -/
noncomputable def qGameGoodAt (keys : PK × SK)
    (gF : PK → (JointInput JointPrefix M Salt → R) →
      ((i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
        TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i) →
      JointInput JointPrefix M Salt → JointReply K R)
    (svcF : PK × SK → ((i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
      TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i) → Ciphertext CT Salt →
      Service (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
        (JointReply K R ⊕ K) (Ciphertext CT Salt) (Option K))
    (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (b : Bool) : PMF Bool :=
  (ProbComp.eval S.sampleMsg).bind fun mStar =>
  (ProbComp.eval S.sampleSalt).bind fun saltStar =>
  (ProbComp.eval S.toScheme.sampleKey).bind fun kRand =>
  (PMF.pi S.tableDist).bind fun t =>
  (S.goodTable keys.1 keys.2).bind fun θg =>
    let g : JointInput JointPrefix M Salt → JointReply K R :=
      if S.AllGood keys.1 keys.2 then gF keys.1 θg t else gOf t
    let r := g (S.toScheme.jointInput keys.1 mStar saltStar)
    let cStar : Ciphertext CT Salt := ⟨S.toScheme.pke.encDet keys.1 mStar r.coins, saltStar⟩
    let svc := if S.AllGood keys.1 keys.2 then svcF keys t cStar
      else S.qG1Service keys.1 keys.2 t cStar
    A.output foStep svc (combine g (jOf t)) ⟨keys.1, cStar, if b then kRand else r.key⟩
/-- **The shape of `G2` to `G4`**: keys from key generation, then `qGameGoodAt` (as `qGameOf`
with the seed dropped, unused from `G1` on, and one more draw, the good-coin table). -/
noncomputable def qGameGood
    (gF : PK → (JointInput JointPrefix M Salt → R) →
      ((i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
        TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i) →
      JointInput JointPrefix M Salt → JointReply K R)
    (svcF : PK × SK → ((i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
      TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i) → Ciphertext CT Salt →
      Service (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
        (JointReply K R ⊕ K) (Ciphertext CT Salt) (Option K))
    (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (b : Bool) : PMF Bool :=
  (ProbComp.eval S.toScheme.pke.keyGen).bind fun keys => S.qGameGoodAt keys gF svcF A b
/-- `G2`'s joint oracle: on the target prefix, the joint-key table's key and good coins. -/
def g2Of (pk : PK) (θg : JointInput JointPrefix M Salt → R)
    (t : (i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
      TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i)
    (x : JointInput JointPrefix M Salt) : JointReply K R :=
  if x.keyPrefix = S.toScheme.jointPrefix pk then ⟨(gOf t x).key, θg x⟩ else gOf t x
/-- `G3`'s (and `G4`'s) joint oracle: on the target prefix, good coins and the key
`H_q(Enc(pk, m; θ_x), s)`, with `H_q := LD`. -/
def g3Of (pk : PK) (θg : JointInput JointPrefix M Salt → R)
    (t : (i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
      TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i)
    (x : JointInput JointPrefix M Salt) : JointReply K R :=
  if x.keyPrefix = S.toScheme.jointPrefix pk then
    ⟨ldOfTable t ⟨S.toScheme.pke.encDet pk x.message (θg x), x.salt⟩, θg x⟩
  else gOf t x
/-- **`G2`**: `G` has good coins on the target prefix (the challenge too);
decapsulation as in `G1` (decrypt, read `G`, re-encrypt; rejection answered by `R := LD`). -/
noncomputable def qG2Game (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (b : Bool) :
    PMF Bool :=
  S.qGameGood S.g2Of (fun keys t cStar => S.qG1Service keys.1 keys.2 t cStar) A b
/-- **`G3`**: as `G2` with the key of `G` on the target prefix equal to `H_q(c(x), s)`;
decapsulation as in `G1` (its rejection table `R` is `LD = H_q`). -/
noncomputable def qG3Game (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (b : Bool) :
    PMF Bool :=
  S.qGameGood S.g3Of (fun keys t cStar => S.qG1Service keys.1 keys.2 t cStar) A b
/-- **`G4`**: as `G3` with decapsulation `H_q(c)` for every `c ≠ c*` (`g5Service`: no decryption,
no table read). The secret key is used only to draw good coins. -/
noncomputable def qG4Game (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (b : Bool) :
    PMF Bool :=
  S.qGameGood S.g3Of (fun _ t cStar => g5Service t cStar) A b
end Games
end JointKEM
end Gamgee.SaltedFO
namespace Cslib.Crypto.Protocols.ExplicitCoinPKE
open Probability Finset
open scoped ENNReal BigOperators
variable {PK SK M R CT : Type}
/-- **Born-rule weights of a quantum two-stage IND-CPA attacker** without oracles (the fields of
`Gamgee.Quantum.TwoStageWeights`, generic in the PKE): `w pk mm c b` is the probability that stage
1 on `pk` outputs the message pair `mm` and stage 2, then run on `c`, outputs `b`. Stage 1 ends
before `c` exists (`noSignal`), and its outcomes have total probability one (`total`). -/
structure QCpaWeights (PK M CT : Type) [Fintype M] where
  /-- Joint probability of stage-1 output `mm` and stage-2 output `b` on `c`. -/
  w : PK → M × M → CT → Bool → ℝ≥0∞
  /-- Stage 1 ends before the ciphertext is chosen. -/
  noSignal : ∀ pk mm c c', w pk mm c true + w pk mm c false = w pk mm c' true + w pk mm c' false
  /-- The stage-1 outcomes have total probability one. -/
  total : ∀ pk c, ∑ mm, (w pk mm c true + w pk mm c false) = 1
/-- The IND-CPA challenger after stage 1: a fair bit and an encryption of the chosen message with
fresh coins. -/
noncomputable def qCpaChal (P : ExplicitCoinPKE PK SK M R CT) (pk : PK) (mm : M × M) :
    PMF (Bool × CT) :=
  (_root_.Cslib.Probability.PMF.uniformOfFintype Bool).bind fun bit =>
    (ProbComp.eval (P.encrypt pk (if bit then mm.2 else mm.1))).map fun c => (bit, c)
/-- **Born-rule winning probability** of a quantum IND-CPA attacker with weights `W`:
`E_keys ∑_mm ∑_(bit, c) Pr[challenger draws (bit, c)] w pk mm c bit` (the shape of
`Gamgee.Quantum.qCPAWin`). -/
noncomputable def qCpaWin [Fintype M] (P : ExplicitCoinPKE PK SK M R CT) (W : QCpaWeights PK M CT) :
    ℝ≥0∞ :=
  ∑' keys : PK × SK, ProbComp.eval P.keyGen keys *
    ∑ mm : M × M, ∑' x : Bool × CT, P.qCpaChal keys.1 mm x * W.w keys.1 mm x.2 x.1
/-- Quantum IND-CPA advantage, hidden-bit form `|Pr[win] - 1/2|`. -/
noncomputable def qCpaAdvantage [Fintype M] (P : ExplicitCoinPKE PK SK M R CT)
    (W : QCpaWeights PK M CT) : ℝ :=
  |(P.qCpaWin W).toReal - 1 / 2|
/-- Probability, over two independent coin draws, that `m` and `m'` encrypt to the same
ciphertext under `pk` (`m = m'` allowed). -/
noncomputable def pairCollProb [DecidableEq CT] (P : ExplicitCoinPKE PK SK M R CT) (pk : PK)
    (m m' : M) : ℝ :=
  (((ProbComp.eval P.sampleCoins).bind fun θ => (ProbComp.eval P.sampleCoins).map fun θ' =>
    decide (P.encDet pk m θ = P.encDet pk m' θ')) true).toReal
/-- Worst pair of messages for a fixed public key. -/
noncomputable def keyCollProb [DecidableEq CT] [Fintype M] [Nonempty M]
    (P : ExplicitCoinPKE PK SK M R CT) (pk : PK) : ℝ :=
  univ.sup' univ_nonempty fun mm : M × M => P.pairCollProb pk mm.1 mm.2
/-- **Ciphertext collision hypothesis** (`ε_coll`):
`E_{(pk, sk)}[max_{m, m'} Pr_{θ, θ'}[Enc(pk, m; θ) = Enc(pk, m'; θ')]] ≤ ε`, in the form of
`DeltaCorrect`. -/
def CollisionBound [DecidableEq CT] [Fintype M] [Nonempty M] (P : ExplicitCoinPKE PK SK M R CT)
    (ε : ℝ) : Prop :=
  (P.keyGen.expect fun (pk, _) => ENNReal.ofReal (P.keyCollProb pk)).toReal ≤ ε
end Cslib.Crypto.Protocols.ExplicitCoinPKE
namespace Gamgee.SaltedFO
open Cslib
open Probability Cslib.Quantum Cslib.Quantum.QROM
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K : Type}
/-- **`T2`, the linear failure term of the target**:
`8 (qG + qD + 1)² δ + 8 (qG + 1)² δ`. Each good-coin hop is `8 (T + 1)² δ` with `T` the number
of coherent `G` nodes of its prefix (`qG + qD`, resp. `qG`): Zhandry's polynomial method on the
two `G` tables and the endpoint Markov inequality, per key pair with
`λ = δ(pk, sk)`, plus `δ(pk, sk)` for the challenge input, then the plain average over keys. -/
noncomputable def failTerm (qG qD : ℕ) (δ : ℝ) : ℝ :=
  8 * (qG + qD + 1) ^ 2 * δ + 8 * (qG + 1) ^ 2 * δ
/-- **`T2'`, the square-root failure term** (the failure term of
the depth form, following Ambainis, Hamburg and Unruh): `4 (qG + qD + 1) √δ + 4 (qG + 1) √δ`. Each
good-coin hop is `4 T √δ` from the proven semi-classical one-way-to-hiding bound (`4 T √q`) applied
directly to the two `G` tables, with `T` the number of coherent `G` nodes (`qG + qD + 1`: the
attacker's, one per decapsulation query, one for the challenge; resp. `qG + 1`) and `q = δ(pk, sk)`
per key, then `E √δ(pk, sk) ≤ √δ`. -/
noncomputable def failTermFallback (qG qD : ℕ) (δ : ℝ) : ℝ :=
  4 * (qG + qD + 1) * Real.sqrt δ + 4 * (qG + 1) * Real.sqrt δ
/-- **`T1`**, the secret-seed term: `2 qJ √p`, with `p` the
seed sampler's largest point probability (`1/|Σ|` when uniform). From the proven one-way-to-hiding
bound (`2 T √(E P_find)`, original form) with `T = qJ` and `E P_find ≤ p`. -/
noncomputable def seedTerm (qJ : ℕ) (p : ℝ) : ℝ :=
  2 * qJ * Real.sqrt p
/-- `T1 + T2'`: the square-root bound of the safe part `G0` to `G5` (depth form). -/
noncomputable def hopsBound (qG qJ qD : ℕ) (p δ : ℝ) : ℝ :=
  seedTerm qJ p + failTermFallback qG qD δ
/-- `T1 + T2`: the bound of the safe part `G0` to `G5` in the target. -/
noncomputable def hopsBoundGDPB (qG qJ qD : ℕ) (p δ : ℝ) : ℝ :=
  seedTerm qJ p + failTerm qG qD δ
/-- `T3`: `2 √((qG + 1)(2 ε_CPA + 4 qG pM + |M| ε_coll))`, with `pM` the
message sampler's largest point probability (`1/|M|` when uniform). -/
noncomputable def challengeBound (qG : ℕ) (cpa pM cardM ε : ℝ) : ℝ :=
  2 * Real.sqrt ((qG + 1) * (2 * cpa + 4 * qG * pM + cardM * ε))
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
/-- **The four simulations of `B`**, one per simulated function, each with its own seed and read
budget: `coin` stands for `G'_θ` (target joint inputs to coins), `key` for `H̃`
(ciphertexts to keys), `rej` for `J`, `off` for `G` off the target prefix. -/
structure BSim (SC SH SJ SG JointPrefix M Salt RejectPrefix Sigma CT K R : Type) where
  /-- Simulation of `G'_θ`. -/
  coin : OracleSim SC (JointInput JointPrefix M Salt) R
  /-- Simulation of `H̃`. -/
  key : OracleSim SH (Ciphertext CT Salt) K
  /-- Simulation of `J`. -/
  rej : OracleSim SJ (RejectionInput RejectPrefix Sigma CT Salt) K
  /-- Simulation of `G` off the target prefix. -/
  off : OracleSim SG (JointInput JointPrefix M Salt) (K × R)
variable [DecidableEq Salt]
/-- **Read budgets of `B`'s four simulations** for an attacker with `qG`, `qJ`, `qD` queries,
in `SimPerfect`'s unit (`readCount`: one per coherent read, one per classical read): `G'_θ` is
read four times per `G` query (compute and uncompute in the simulated oracle and in the `S_B`
test), `H̃` once per `G` query and once per decapsulation query, `J` once per `J` query, `G` off
the prefix once per `G` query. A `2 q`-wise uniform simulation is perfect for `q` reads,
giving `k = 8 qG`, `2 (qG + qD)`, `2 qJ`,
`2 qG`. -/
def BSim.Perfect {SC SH SJ SG : Type} [Fintype SC] [Fintype SH] [Fintype SJ] [Fintype SG]
    (sims : BSim SC SH SJ SG JointPrefix M Salt RejectPrefix Sigma CT K R) (qG qJ qD : ℕ) :
    Prop :=
  SimPerfect sims.coin (4 * qG) ∧ SimPerfect sims.key (qG + qD) ∧ SimPerfect sims.rej qJ ∧
    SimPerfect sims.off qG
/-- `B`'s answer to the attacker's `G`: on the target prefix
`x = (m, s) ↦ (H̃(Enc(pk, m; G'_θ(x)), s), G'_θ(x))`, elsewhere the simulated `G`. -/
def bG (pk : PK) (θ : JointInput JointPrefix M Salt → R) (h : Ciphertext CT Salt → K)
    (g : JointInput JointPrefix M Salt → K × R) (x : JointInput JointPrefix M Salt) :
    JointReply K R :=
  if x.keyPrefix = S.toScheme.jointPrefix pk then
    ⟨h ⟨S.toScheme.pke.encDet pk x.message (θ x), x.salt⟩, θ x⟩
  else ⟨(g x).1, (g x).2⟩
/-- `B`'s decapsulation: `H̃(c)` for `c ≠ c*`, computed from `B`'s own data (no table read). -/
def bService (h : Ciphertext CT Salt → K) (cStar : Ciphertext CT Salt) :
    Service (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
      (JointReply K R ⊕ K) (Ciphertext CT Salt) (Option K) :=
  decapsService (fun c => pure (some (h c))) (fun _ => .pure _ _) cStar
/-- `S_B`: the target-prefix joint inputs `(m, s*)` with `m = m₀` or
`Enc(pk, m; G'_θ(m, s*)) = c`. -/
def bSet (pk : PK) (m₀ : M) (c : CT) (sStar : Salt) (θ : JointInput JointPrefix M Salt → R) :
    Finset (JointInput JointPrefix M Salt ⊕ RejectionInput RejectPrefix Sigma CT Salt) :=
  univ.filter fun i => Sum.elim (fun x : JointInput JointPrefix M Salt =>
    decide (x.keyPrefix = S.toScheme.jointPrefix pk ∧ x.salt = sStar ∧
      (x.message = m₀ ∨ S.toScheme.pke.encDet pk x.message (θ x) = c)))
    (fun _ => false) i = true
/-- **The semi-classical find probability of `B`'s run** on the challenge ciphertext `c`, salt
`s*`, key `K*`, simulated functions `θ` (`G'_θ`), `h` (`H̃`), `j` (`J`), `g` (`G` off the prefix)
and test set `Sset`: the attacker runs on `(pk, (c, s*), K*)` with `G` answered by `bG`, `J` by
`j`, decapsulation by `bService`, and every coherent query is first tested for `Sset`
(`findProbSC`: one minus the total squared norm of the branches on which no test
fired). -/
noncomputable def bFind (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk : PK)
    (c : CT) (sStar : Salt) (kStar : K) (θ : JointInput JointPrefix M Salt → R)
    (h : Ciphertext CT Salt → K) (j : RejectionInput RejectPrefix Sigma CT Salt → K)
    (g : JointInput JointPrefix M Salt → K × R)
    (Sset : Finset (JointInput JointPrefix M Salt ⊕ RejectionInput RejectPrefix Sigma CT Salt)) :
    ℝ :=
  let ch : KEM.Challenge PK (Ciphertext CT Salt) K := ⟨pk, ⟨c, sStar⟩, kStar⟩
  ((A.prog ch).toPrefix (bService h ⟨c, sStar⟩)).findProbSC foStep (A.init ch)
    (combine (S.bG pk θ h g) j) Sset
/-- `B`'s four simulated functions drawn from `sims`, then `f` of them. -/
noncomputable def bDraw {SC SH SJ SG α : Type}
    (sims : BSim SC SH SJ SG JointPrefix M Salt RejectPrefix Sigma CT K R)
    (f : (JointInput JointPrefix M Salt → R) → (Ciphertext CT Salt → K) →
      (RejectionInput RejectPrefix Sigma CT Salt → K) → (JointInput JointPrefix M Salt → K × R) →
      PMF α) : PMF α :=
  sims.coin.dist.bind fun sc => sims.key.dist.bind fun sh => sims.rej.dist.bind fun sj =>
    sims.off.dist.bind fun sg =>
      f (sims.coin.eval sc) (sims.key.eval sh) (sims.rej.eval sj) (sims.off.eval sg)
/-- **`B`'s second stage** on public key `pk`, its first message `m₀` and challenge ciphertext `c`:
draw `s*`, `K*` and the four simulated functions, run the attacker as in `bFind` with the test set
`S_B`, and output `true` (`β' = 1`) when no test fired, `false` otherwise. -/
noncomputable def bOut {SC SH SJ SG : Type}
    (sims : BSim SC SH SJ SG JointPrefix M Salt RejectPrefix Sigma CT K R)
    (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk : PK) (m₀ : M) (c : CT) :
    PMF Bool :=
  (ProbComp.eval S.sampleSalt).bind fun sStar =>
  (ProbComp.eval S.toScheme.sampleKey).bind fun kStar =>
  bDraw sims fun θ h j g =>
    bitOf (1 - S.bFind A pk c sStar kStar θ h j g (S.bSet pk m₀ c sStar θ))
/-- `B`'s first stage: two independent messages from the message sampler. -/
noncomputable def bMsgs : PMF (M × M) :=
  (ProbComp.eval S.sampleMsg).bind fun m₀ => (ProbComp.eval S.sampleMsg).map fun m₁ => (m₀, m₁)
theorem pmf_bool_sum (p : PMF Bool) : p true + p false = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at h
  exact h
/-- **The IND-CPA reduction `B`**, a fixed construction
from the attacker `A` and the four oracle simulations `sims`, with its Born-rule weights. `B` makes
no oracle query and calls no service that reads a table: it samples its simulated functions from
`sims`, answers `A`'s `G`, `J` and decapsulation queries from them, tests every `G` query
semi-classically for `S_B` and outputs `0` if a test fired. Its weights are the Born probabilities
of that run (`bOut`). With uniform simulations the functions are uniform tables (exponentially
large). With `2 q`-wise uniform simulations (Zhandry 2012) `B` is efficient and has the same
weights. -/
noncomputable def qCpaReduction {SC SH SJ SG : Type}
    (sims : BSim SC SH SJ SG JointPrefix M Salt RejectPrefix Sigma CT K R)
    (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) :
    ExplicitCoinPKE.QCpaWeights PK M CT where
  w pk mm c b := S.bMsgs mm * S.bOut sims A pk mm.1 c b
  noSignal pk mm c c' := by
    rw [← mul_add, ← mul_add, pmf_bool_sum, pmf_bool_sum]
  total pk c := by
    simp_rw [← mul_add, pmf_bool_sum, mul_one]
    have h := (S.bMsgs).tsum_coe
    rw [tsum_fintype] at h
    exact h
/-- The QROM: the key and coin samplers are uniform, so `G` and `J` (and `LD`) are uniformly
random functions. -/
def UniformSamplers : Prop :=
  ProbComp.eval S.toScheme.sampleKey = _root_.Cslib.Probability.PMF.uniformOfFintype K ∧
    ProbComp.eval S.toScheme.pke.sampleCoins = _root_.Cslib.Probability.PMF.uniformOfFintype R
/-- **Seed hop, rewrite** (perfect): `G0` has the law of `G0` with `R` in the input
(`qG0RGame`), because `(J'', R)` has the law of `(J, J(h, σ, *))`. Classical probability on the
four tables (`tableDist`); no quantum lemma. -/
def SeedRewrite : Prop :=
  S.UniformSamplers →
    ∀ A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R,
      S.qIndCcaWin A = guessWin (S.qG0RGame A)
/-- **Seed hop, one-way to hiding**:
`|Pr_{G0R} - Pr_{G1}| ≤ 2 qJ √p`. Lemma: the one-way-to-hiding bound with `H` the `G1` table (`J`),
`H'` the `G0R` table (`J''`), `S` the secret-seed slice, the prefix in which only the `J` queries
stay coherent (`G` folded into the gates, so `queryCount = qJ`), then the conditional find bound
(the `G1` run does not depend
on `σ`, and `Pr[x ∈ S] ≤ p`). Service hypothesis: `qG1Service` reads only `G` entries, so the
services agree. -/
def SeedHop : Prop :=
  ∀ (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (qG qJ qD : ℕ),
    A.QueryBounded qG qJ qD → S.UniformSamplers →
    ∀ p : ℝ, (∀ s, (ProbComp.eval S.sampleSigma s).toReal ≤ p) →
      |guessWin (S.qG0RGame A) - guessWin (S.qG1Game A)| ≤ seedTerm qJ p
/-- **Good-coin hop in** (using only the lemmas of
Ambainis, Hamburg and Unruh): `|Pr_{G1} - Pr_{G2}| ≤ 4 (qG + qD + 1) √δ`. Lemma: the semi-classical
one-way-to-hiding bound per key pair (keys with `¬ AllGood` have `G2 = G1` by definition), applied
directly to the two `G` tables:
* outer draw `ω₁`: everything except `F`, including the good-coin table `θg` and an independent
  table of uniform bad coins; inner draw `ω₂`: `F(x) ~ Bernoulli(δ(pk, sk, m))` independently;
* `H`: `G2`'s table (good coins), a function of `ω₁`; `G`: `G1`'s table with coins
  `F(x) ? bad(x) : θg(x)`, exactly uniform under `UniformSamplers`; `S = {x on the target
  prefix : F(x) = 1}`, outside which the tables agree; `q = δ(pk, sk)`;
* `T = qG + qD + 1`: the attacker's `G` nodes (`J` folded into the gates), one coherent `G`
  query (then a measurement) per decapsulation request in place of the service's `G` read, so
  that the remaining service reads no `G` entry, and one basis query at `x*`
  followed by a measurement at the start for the challenge (the prefix may depend on `ω₁` only);
* then average over keys with `E √δ(pk, sk) ≤ √δ`. -/
def GoodCoinsIn [Nonempty M] : Prop :=
  ∀ (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (qG qJ qD : ℕ),
    A.QueryBounded qG qJ qD → S.UniformSamplers →
    ∀ δ : ℝ, S.toScheme.pke.DeltaCorrect δ →
      |guessWin (S.qG1Game A) - guessWin (S.qG2Game A)| ≤ 4 * (qG + qD + 1) * Real.sqrt δ
/-- **`G2 = G3`** (perfect): with good coins, `x ↦ (Enc(pk, m; θ_x), s)`
is injective onto the valid ciphertexts, so the keys `H_q(c(x), s)` and the rejection values are
values of `LD` at distinct points. Classical, conditioned on keys and coin tables; no quantum
lemma. -/
def GoodCoinsKeyed : Prop :=
  S.UniformSamplers →
    ∀ A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R,
      guessWin (S.qG2Game A) = guessWin (S.qG3Game A)
/-- **`G3 = G4`** (perfect): with good coins, `G3`'s decapsulation equals
`H_q(c)` on every `c ≠ c*`, valid or not; the two services return the same reply on every
request and every table, so the runs coincide. No quantum lemma. -/
def GoodCoinsDecaps : Prop :=
  ∀ A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R,
    guessWin (S.qG3Game A) = guessWin (S.qG4Game A)
/-- **Good-coin hop out** (using only the lemmas of
Ambainis, Hamburg and Unruh): `|Pr_{G4} - Pr_{G5}| ≤ 4 (qG + 1) √δ`. As `GoodCoinsIn`, with
`T = qG + 1` (decapsulation no longer reads `G`), `H` = `G4`'s table, `G` = `G5`'s table; on keys
with `¬ AllGood`, `δ(pk, sk) = 1` and the per-key bound `4 (qG + 1)` exceeds any difference. Service
hypothesis: `g5Service` reads no table entry. -/
def GoodCoinsOut [Nonempty M] : Prop :=
  ∀ (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (qG qJ qD : ℕ),
    A.QueryBounded qG qJ qD → S.UniformSamplers →
    ∀ δ : ℝ, S.toScheme.pke.DeltaCorrect δ →
      |guessWin (S.qG4Game A) - S.qG5Win A| ≤ 4 * (qG + 1) * Real.sqrt δ
/-- **The safe part (`G0` to `G5`), square-root form**, using
only the constants from the lemmas of Ambainis, Hamburg and Unruh:
`|Pr_G0[win] - Pr_G5[win]| ≤ 2 qJ √p + 4 (qG + qD + 1) √δ + 4 (qG + 1) √δ`. Follows from the six hop
`Prop`s (`hopsBound_of_hops`). -/
def HopsBound [Nonempty M] : Prop :=
  ∀ (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (qG qJ qD : ℕ),
    A.QueryBounded qG qJ qD → S.UniformSamplers →
    ∀ (p δ : ℝ), (∀ s, (ProbComp.eval S.sampleSigma s).toReal ≤ p) →
      S.toScheme.pke.DeltaCorrect δ →
      |S.qIndCcaWin A - S.qG5Win A| ≤ hopsBound qG qJ qD p δ
end JointKEM
end Gamgee.SaltedFO
end
end
section
public section
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
namespace Cslib.Quantum
open Finset
namespace MeasuredPrefix
variable {ι D V W : Type} [Fintype ι] [Fintype V] [Fintype W]
end MeasuredPrefix
namespace Zhandry
section Definitions
variable {ι α Ω : Type} [Fintype ι] [Fintype α] [Fintype Ω] [DecidableEq α]
/-- Probability over the seed that the table `eval ω` agrees with `g` on the set `S`. -/
@[expose] def agreeProb (law : PMF Ω) (eval : Ω → ι → α) (S : Finset ι) (g : ι → α) : ℝ :=
  ∑ ω, (law ω).toReal * (if ∀ i ∈ S, eval ω i = g i then (1 : ℝ) else 0)
/-- **k-wise uniform family.** For every set `S` of at most `k` points and every target table
`g`, the probability over the seed that the table `eval ω` agrees with `g` on `S` is
`|α|^{-|S|}`: the marginal on every set of at most `k` distinct points is uniform. -/
@[expose] def KWiseUniform (law : PMF Ω) (eval : Ω → ι → α) (k : ℕ) : Prop :=
  ∀ S : Finset ι, S.card ≤ k → ∀ g : ι → α,
    agreeProb law eval S g = ((Fintype.card α : ℝ)⁻¹) ^ S.card
end Definitions
/-- The polynomial family: a seed is a coefficient vector `c : Fin k → F`, and the table at a
point `i` is the polynomial `Σ_{j < k} c_j X^j` evaluated at `emb i`. -/
@[expose] def polyEval {ι F : Type} [Field F] (k : ℕ) (emb : ι ↪ F) (c : Fin k → F) (i : ι) : F :=
  ∑ j : Fin k, c j * emb i ^ (j : ℕ)
section LowDegree
variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
variable [Nonempty α]
end LowDegree
section Averages
variable {ι α Ω : Type} [Fintype ι] [Fintype α] [Fintype Ω] [DecidableEq ι] [DecidableEq α]
variable [Nonempty α]
end Averages
section Amplitudes
variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
variable [Nonempty α]
end Amplitudes
section Prefix
variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] [Nonempty α]
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
end Prefix
section Instances
end Instances
end Zhandry
end Cslib.Quantum
end
end
section
public section
namespace Cslib.Quantum.QROM
open Finset Zhandry
/-- Zhandry's simulation (Theorem 6.1): a uniformly random polynomial of degree `< k` over the
finite field `F`, evaluated at the embedded point `emb i` and read through `r : F → D`. -/
noncomputable def polySim (F : Type) [Field F] [Fintype F] {ι D : Type} (k : ℕ) (emb : ι ↪ F)
    (r : F → D) : OracleSim (Fin k → F) ι D where
  dist := Probability.PMF.uniformOfFintype (Fin k → F)
  eval c i := r (polyEval k emb c i)
end Cslib.Quantum.QROM
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
@[expose] public section
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM Finset
/-- **Regular range map**: every value of `D` has the same number of preimages, `|F| / |D|`.
Stated with `Nat.card`, so it needs no decidability instance. -/
def IsRegularMap {F D : Type} (r : F → D) : Prop :=
  ∀ d, Nat.card {b // r b = d} * Nat.card D = Nat.card F
/-- **The data of one polynomially simulated table** `ι → D`: a finite field `F`, an injective
embedding of the index type into `F` and a regular range map `F → D`. -/
structure PolyTable (ι D : Type) where
  /-- The field the polynomial lives over. -/
  F : Type
  /-- `F` is a field. -/
  [instField : Field F]
  /-- `F` is finite. -/
  [instFintype : Fintype F]
  /-- The index type, embedded injectively (so `|ι| ≤ |F|`). -/
  emb : ι ↪ F
  /-- The range map. -/
  r : F → D
  /-- The range map is regular (so `|D|` divides `|F|`). -/
  regular : IsRegularMap r
attribute [instance] PolyTable.instField PolyTable.instFintype
namespace JointKEM
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K : Type}
/-- **`B` with polynomial simulations**: `G'_θ`, `H̃`, `J` and the off-prefix `G` are uniformly
random polynomials of degree below `8 qG`, `2 (qG + qD)`, `2 qJ` and `2 qG` over the fields of
`tc`, `th`, `tj`, `tg`, read through their embeddings and range maps. -/
noncomputable def polyBSim (qG qJ qD : ℕ) (tc : PolyTable (JointInput JointPrefix M Salt) R)
    (th : PolyTable (Ciphertext CT Salt) K)
    (tj : PolyTable (RejectionInput RejectPrefix Sigma CT Salt) K)
    (tg : PolyTable (JointInput JointPrefix M Salt) (K × R)) :
    BSim (Fin (8 * qG) → tc.F) (Fin (2 * (qG + qD)) → th.F) (Fin (2 * qJ) → tj.F)
      (Fin (2 * qG) → tg.F) JointPrefix M Salt RejectPrefix Sigma CT K R where
  coin := polySim tc.F (8 * qG) tc.emb tc.r
  key := polySim th.F (2 * (qG + qD)) th.emb th.r
  rej := polySim tj.F (2 * qJ) tj.emb tj.r
  off := polySim tg.F (2 * qG) tg.emb tg.r
variable [Fintype K] [Fintype R] [Fintype JointPrefix] [Fintype M] [Fintype Salt]
  [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [DecidableEq K] [DecidableEq CT]
  [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
  [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt]
variable (S : JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K) [AddCommGroup K]
  [AddCommGroup R]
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
section Powered
variable {X₁ X₂ D : Type}
/-- The index type of a layer of `k` queries: `k` inputs of `G`, or `k` inputs of `J`. -/
abbrev PIdx (k : ℕ) (X₁ X₂ : Type) := (Fin k → X₁) ⊕ (Fin k → X₂)
/-- Coordinate `i` of a vector index, as a base index. -/
def coordOf {k : ℕ} : PIdx k X₁ X₂ → Fin k → X₁ ⊕ X₂
  | .inl xs, i => .inl (xs i)
  | .inr ys, i => .inr (ys i)
/-- **The powered table**: the base table applied coordinate by coordinate. -/
def powTable (k : ℕ) (T : X₁ ⊕ X₂ → D) : PIdx k X₁ X₂ → Fin k → D :=
  fun z i => T (coordOf z i)
/-- **The powered set**: vector indices with some coordinate in `S`. -/
def powSet [Fintype X₁] [Fintype X₂] [DecidableEq X₁] [DecidableEq X₂] (k : ℕ)
    (S : Finset (X₁ ⊕ X₂)) : Finset (PIdx k X₁ X₂) :=
  univ.filter fun z => ∃ i, coordOf z i ∈ S
/-- Which oracle a vector index addresses. -/
def sideOf {k : ℕ} : PIdx k X₁ X₂ → Tag
  | .inl _ => .g
  | .inr _ => .j
end Powered
section Steps
variable {D V : Type} [Fintype V] [AddCommGroup V]
/-- **The base translation step** `|v⟩ ↦ |v + enc d⟩`. The FO games' `foStep` is of this form. -/
noncomputable def transStep (enc : D → V) (d : D) :
    EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V :=
  addStep (enc d)
/-- **The layer step**: coordinate `i` of the response register is translated by `enc (ds i)`.
A translation of the basis, so no tensor product of general unitaries is needed. -/
noncomputable def parStep (k : ℕ) (enc : D → V) (ds : Fin k → D) :
    EuclideanSpace ℂ (Fin k → V) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k → V) :=
  addStep fun i => enc (ds i)
end Steps
section Services
variable {X₁ X₂ D Q A : Type}
namespace ServiceGJ
end ServiceGJ
/-- **A vector service matches a base service**: on every base table and every round of
requests, the vector service run on the powered table gives, coordinate by coordinate, the base
service's replies. -/
def Service.Matches (k : ℕ) (svc : Service X₁ X₂ D Q A)
    (svc' : Service (Fin k → X₁) (Fin k → X₂) (Fin k → D) (Fin k → Q) (Fin k → A)) : Prop :=
  ∀ (T : X₁ ⊕ X₂ → D) (qs : Fin k → Q),
    OracleComp.evalPure (powTable k T) (svc'.run qs) =
      fun i => OracleComp.evalPure T (svc.run (qs i))
end Services
section Runs
variable (k : ℕ) (X₁ X₂ V Q A : Type) [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype A]
  [DecidableEq A]
/-- **One run of a round-based attacker** (no classical input): workspace `W`, histories `Lab`,
a unit start state, a program at the product types (each `G` or `J` node is a layer of `k`
queries, each classical node a round of `k` requests), and the output bit. -/
structure ParRun where
  /-- Private workspace. -/
  W : Type
  [fintypeW : Fintype W]
  /-- Outward classical histories. -/
  Lab : Type
  [fintypeLab : Fintype Lab]
  /-- Start state. -/
  init : ValueState (PIdx k X₁ X₂) (Fin k → V) W
  /-- The start state is a unit vector. -/
  norm_init : ‖init‖ = 1
  /-- The program, in layers and rounds. -/
  prog : QAttack (Fin k → X₁) (Fin k → X₂) (Fin k → V) W (Fin k → Q) (Fin k → A) Lab
  /-- The output bit. -/
  guess : Lab → PIdx k X₁ X₂ × (Fin k → V) × W → Bool
attribute [instance] ParRun.fintypeW ParRun.fintypeLab
/-- **A round-based attacker with classical input `Ch`**: as `QAdversary` at the product types,
except that the program does not depend on the input (the input reaches the program only
through the start state, which may encode it in the workspace for later measurement). This keeps
one history type for `seq`. -/
structure ParQAdv (Ch : Type) where
  /-- Private workspace. -/
  W : Type
  [fintypeW : Fintype W]
  /-- Outward classical histories. -/
  Lab : Type
  [fintypeLab : Fintype Lab]
  /-- Start state on input `ch`. -/
  init : Ch → ValueState (PIdx k X₁ X₂) (Fin k → V) W
  /-- Start states are unit vectors. -/
  norm_init : ∀ ch, ‖init ch‖ = 1
  /-- The program, in layers and rounds. -/
  prog : QAttack (Fin k → X₁) (Fin k → X₂) (Fin k → V) W (Fin k → Q) (Fin k → A) Lab
  /-- The output bit on input `ch`. -/
  guess : Ch → Lab → PIdx k X₁ X₂ × (Fin k → V) × W → Bool
attribute [instance] ParQAdv.fintypeW ParQAdv.fintypeLab
variable {k X₁ X₂ V Q A}
namespace ParRun
/-- The run as an attacker at the product types with no classical input. -/
def toQAdv (P : ParRun k X₁ X₂ V Q A) :
    QAdversary (Fin k → X₁) (Fin k → X₂) (Fin k → V) (Fin k → Q) (Fin k → A) Unit where
  W := P.W
  Lab := P.Lab
  init _ := P.init
  norm_init _ := P.norm_init
  prog _ := P.prog
  guess _ := P.guess
variable {D : Type} (P : ParRun k X₁ X₂ V Q A)
  (step : (Fin k → D) → (EuclideanSpace ℂ (Fin k → V) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k → V)))
  (svc : Service (Fin k → X₁) (Fin k → X₂) (Fin k → D) (Fin k → Q) (Fin k → A))
/-- Born-rule probability that the run outputs `true`, against the table `T` of the product
index. -/
noncomputable def acceptProb (T : PIdx k X₁ X₂ → Fin k → D) : ℝ :=
  P.toQAdv.acceptProb step svc T ()
variable [DecidableEq X₁] [DecidableEq X₂]
/-- `P_find` of the semi-classical oracle for the set `S` of vector indices. -/
noncomputable def findProb (T : PIdx k X₁ X₂ → Fin k → D) (S : Finset (PIdx k X₁ X₂)) : ℝ :=
  (P.prog.toPrefix svc).findProbSC step P.init T S
/-- `P_right = Pr[accept ∧ ¬Find]` for the set `S` of vector indices. -/
noncomputable def rightProb (T : PIdx k X₁ X₂ → Fin k → D) (S : Finset (PIdx k X₁ X₂)) : ℝ :=
  (P.prog.toPrefix svc).rightProbSC step P.init T S (univ.filter fun lx => P.guess lx.1 lx.2)
omit [DecidableEq X₁] [DecidableEq X₂] in
/-- **Depth bounds**: at most `dG` layers of `G` queries, `dJ` layers of `J` queries and `dD`
rounds of decapsulation requests. -/
def QueryBounded (dG dJ dD : ℕ) : Prop :=
  P.prog.count .g ≤ dG ∧ P.prog.count .j ≤ dJ ∧ P.prog.count .d ≤ dD
end ParRun
/-- The run of a round-based attacker on input `ch`. -/
def ParQAdv.toRun {Ch : Type} (P : ParQAdv k X₁ X₂ V Q A Ch) (ch : Ch) : ParRun k X₁ X₂ V Q A where
  W := P.W
  Lab := P.Lab
  init := P.init ch
  norm_init := P.norm_init ch
  prog := P.prog
  guess := P.guess ch
namespace QAdversary
variable {Ch D : Type} [DecidableEq X₁] [DecidableEq X₂] (Adv : QAdversary X₁ X₂ V Q A Ch)
  (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (svc : Service X₁ X₂ D Q A)
/-- `P_find` of the attacker's run on input `ch`, table `T`, set `S`. -/
noncomputable def findProb (T : X₁ ⊕ X₂ → D) (S : Finset (X₁ ⊕ X₂)) (ch : Ch) : ℝ :=
  ((Adv.prog ch).toPrefix svc).findProbSC step (Adv.init ch) T S
/-- `P_right = Pr[accept ∧ ¬Find]` of the attacker's run on input `ch`, table `T`, set `S`. -/
noncomputable def rightProb (T : X₁ ⊕ X₂ → D) (S : Finset (X₁ ⊕ X₂)) (ch : Ch) : ℝ :=
  ((Adv.prog ch).toPrefix svc).rightProbSC step (Adv.init ch) T S
    (univ.filter fun lx => Adv.guess ch lx.1 lx.2)
end QAdversary
/-- **`P` presents `A`** (translation step `enc`): for every base service and every vector service
matching it, every table `T` and input `ch`, the attacker `A` on `T` and the run `P ch` on
`powTable k T` have the same acceptance probability, and for every set `S`, the same find
probability and the same accept-without-find probability, `A` with `S` and `P ch` with `powSet k S`.
The depth theorem is stated for every `A` with a presentation whose runs have depth `(dG, dJ, dD)`.
Sequential attackers have such a presentation, and every attacker has one with `k = 1`. The runs may
depend on `ch`. -/
def Presents [AddCommGroup V] [DecidableEq X₁] [DecidableEq X₂] {Ch D : Type} (k : ℕ)
    (enc : D → V) (Adv : QAdversary X₁ X₂ V Q A Ch) (P : Ch → ParRun k X₁ X₂ V Q A) : Prop :=
  ∀ (svc : Service X₁ X₂ D Q A)
    (svc' : Service (Fin k → X₁) (Fin k → X₂) (Fin k → D) (Fin k → Q) (Fin k → A)),
    svc.Matches k svc' → ∀ (T : X₁ ⊕ X₂ → D) (ch : Ch),
      Adv.acceptProb (transStep enc) svc T ch =
          (P ch).acceptProb (parStep k enc) svc' (powTable k T) ∧
      ∀ S : Finset (X₁ ⊕ X₂),
        Adv.findProb (transStep enc) svc T S ch =
            (P ch).findProb (parStep k enc) svc' (powTable k T) (powSet k S) ∧
        Adv.rightProb (transStep enc) svc T S ch =
            (P ch).rightProb (parStep k enc) svc' (powTable k T) (powSet k S)
end Runs
section Gates
/-- Reindexing the basis along a bijection. -/
noncomputable def reindex {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
/-- The gate of a permutation of the basis. -/
noncomputable def permG {α : Type} [Fintype α] (π : Equiv.Perm α) :
    EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  (reindex π).toLinearIsometry
/-- A gate on `β` read on `α` through a bijection. -/
noncomputable def conjG {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (g : EuclideanSpace ℂ β →ₗᵢ[ℂ] EuclideanSpace ℂ β) :
    EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  (reindex e).symm.toLinearIsometry.comp (g.comp (reindex e).toLinearIsometry)
variable {E P : Type} [Fintype E] [Fintype P]
/-- The slice of a product-register state at one value of the first register. -/
def sliceAt (e : E) (ψ : EuclideanSpace ℂ (E × P)) : EuclideanSpace ℂ P :=
  WithLp.toLp 2 fun p => ψ.ofLp (e, p)
theorem norm_sq_eq_sum_sliceAt (ψ : EuclideanSpace ℂ (E × P)) :
    ‖ψ‖ ^ 2 = ∑ e, ‖sliceAt e ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl
/-- **A gate acting on every slice** of a product register (`id ⊗ g`). -/
noncomputable def liftSlice (g : EuclideanSpace ℂ P →ₗᵢ[ℂ] EuclideanSpace ℂ P) :
    EuclideanSpace ℂ (E × P) →ₗᵢ[ℂ] EuclideanSpace ℂ (E × P) where
  toFun ψ := WithLp.toLp 2 fun x => (g (sliceAt x.1 ψ)).ofLp x.2
  map_add' ψ φ := by
    have h : ∀ e, sliceAt e (ψ + φ) = sliceAt e ψ + sliceAt e φ := fun _ => rfl
    ext x
    simp [h, map_add]
  map_smul' z ψ := by
    have h : ∀ e, sliceAt e (z • ψ) = z • sliceAt e ψ := fun _ => rfl
    ext x
    simp [h, map_smul]
  norm_map' ψ := by
    change ‖(WithLp.toLp 2 fun x => (g (sliceAt x.1 ψ)).ofLp x.2 : EuclideanSpace ℂ (E × P))‖ =
      ‖ψ‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_sum_sliceAt, norm_sq_eq_sum_sliceAt]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h : sliceAt e (WithLp.toLp 2 fun x => (g (sliceAt x.1 ψ)).ofLp x.2 :
        EuclideanSpace ℂ (E × P)) = g (sliceAt e ψ) := rfl
    rw [h, LinearIsometry.norm_map]
/-- **A state placed at one basis value `e0` of an extra register** (`|e0⟩ ⊗ ψ`). -/
noncomputable def embSlice [DecidableEq E] (e0 : E) :
    EuclideanSpace ℂ P →ₗᵢ[ℂ] EuclideanSpace ℂ (E × P) where
  toFun ψ := WithLp.toLp 2 fun x => if x.1 = e0 then ψ.ofLp x.2 else 0
  map_add' ψ φ := by
    ext x
    by_cases h : x.1 = e0 <;> simp [h]
  map_smul' z ψ := by
    ext x
    by_cases h : x.1 = e0 <;> simp [h]
  norm_map' ψ := by
    change ‖(WithLp.toLp 2 fun x => if x.1 = e0 then ψ.ofLp x.2 else 0 :
      EuclideanSpace ℂ (E × P))‖ = ‖ψ‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_sum_sliceAt, Fintype.sum_eq_single e0]
    · have h : sliceAt e0 (WithLp.toLp 2 fun x => if x.1 = e0 then ψ.ofLp x.2 else 0 :
          EuclideanSpace ℂ (E × P)) = ψ := by
        ext p
        simp [sliceAt]
      rw [h]
    · intro e he
      have h : sliceAt e (WithLp.toLp 2 fun x => if x.1 = e0 then ψ.ofLp x.2 else 0 :
          EuclideanSpace ℂ (E × P)) = 0 := by
        ext p
        simp [sliceAt, he]
      rw [h, norm_zero]
      norm_num
end Gates
section SeqGates
variable {k : ℕ} {X₁ X₂ V Wb Wp : Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype Wb]
  [Fintype Wp] [DecidableEq X₁] [DecidableEq X₂]
/-- The sequential register `(x, v, wb)` read as the live register `(x, v)` and the parked
parallel state `lay wb = (z, vs, w)`. -/
def seqEquiv (lay : Wb ≃ PIdx k X₁ X₂ × (Fin k → V) × Wp) :
    (X₁ ⊕ X₂) × V × Wb ≃ ((X₁ ⊕ X₂) × V) × (PIdx k X₁ X₂ × (Fin k → V) × Wp) :=
  (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) lay)
/-- **A parallel gate on the parked state**, the live register untouched. -/
noncomputable def liftP (lay : Wb ≃ PIdx k X₁ X₂ × (Fin k → V) × Wp)
    (g : ValueState (PIdx k X₁ X₂) (Fin k → V) Wp →ₗᵢ[ℂ]
      ValueState (PIdx k X₁ X₂) (Fin k → V) Wp) :
    ValueState (X₁ ⊕ X₂) V Wb →ₗᵢ[ℂ] ValueState (X₁ ⊕ X₂) V Wb :=
  conjG (seqEquiv lay) (liftSlice g)
/-- **The parallel start state parked**, the live register at the basis value `e0`. -/
noncomputable def embP [DecidableEq V] (lay : Wb ≃ PIdx k X₁ X₂ × (Fin k → V) × Wp)
    (e0 : (X₁ ⊕ X₂) × V) :
    ValueState (PIdx k X₁ X₂) (Fin k → V) Wp →ₗᵢ[ℂ] ValueState (X₁ ⊕ X₂) V Wb :=
  (reindex (seqEquiv lay)).symm.toLinearIsometry.comp (embSlice e0)
/-- The swap of the live register `(x, v)` with coordinate `i` of the parked register, when both
address the same oracle; the identity otherwise. -/
def swapCoreFun (i : Fin k) :
    (X₁ ⊕ X₂) × V × (PIdx k X₁ X₂ × (Fin k → V) × Wp) →
      (X₁ ⊕ X₂) × V × (PIdx k X₁ X₂ × (Fin k → V) × Wp)
  | (.inl a, v, (.inl xs, vs, w)) =>
      (.inl (xs i), vs i, (.inl (Function.update xs i a), Function.update vs i v, w))
  | (.inr a, v, (.inr ys, vs, w)) =>
      (.inr (ys i), vs i, (.inr (Function.update ys i a), Function.update vs i v, w))
  | (.inl a, v, (.inr ys, vs, w)) => (.inl a, v, (.inr ys, vs, w))
  | (.inr a, v, (.inl xs, vs, w)) => (.inr a, v, (.inl xs, vs, w))
theorem swapCoreFun_involutive (i : Fin k) :
    Function.Involutive (swapCoreFun (X₁ := X₁) (X₂ := X₂) (V := V) (Wp := Wp) i) := by
  rintro ⟨a | a, v, xs | ys, vs, w⟩ <;> simp [swapCoreFun]
/-- **The swap gate for coordinate `i`.** -/
noncomputable def swapG (lay : Wb ≃ PIdx k X₁ X₂ × (Fin k → V) × Wp) (i : Fin k) :
    ValueState (X₁ ⊕ X₂) V Wb →ₗᵢ[ℂ] ValueState (X₁ ⊕ X₂) V Wb :=
  conjG ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr lay))
    (permG (Function.Involutive.toPerm _ (swapCoreFun_involutive i)))
/-- **The flip gate before and after a `J` layer**: the live index moves between the base points
`x₁₀ : X₁` and `x₂₀ : X₂`, so that the swaps of a `J` layer meet a `J` index. The identity for a
`G` layer. -/
noncomputable def flipG (x₁₀ : X₁) (x₂₀ : X₂) (t : Tag) :
    ValueState (X₁ ⊕ X₂) V Wb →ₗᵢ[ℂ] ValueState (X₁ ⊕ X₂) V Wb :=
  match t with
  | .g => LinearIsometry.id
  | .j => permG ((Equiv.swap (Sum.inl x₁₀) (Sum.inr x₂₀)).prodCongr (Equiv.refl _))
end SeqGates
section Iter
variable {α : Type}
/-- Histories after a chain of sub-queries: one tag per sub-query. -/
def TagIter (H : Type) : List α → Type
  | [] => H
  | _ :: l => TagIter H l × Tag
set_option warn.classDefReducibility false in
/-- `TagIter` is finite. -/
@[instance] def tagIterFintype (H : Type) [Fintype H] : (l : List α) → Fintype (TagIter H l)
  | [] => inferInstanceAs (Fintype H)
  | _ :: l => @instFintypeProd _ _ (tagIterFintype H l) _
/-- The history before the chain. -/
def TagIter.base {H : Type} : (l : List α) → TagIter H l → H
  | [], h => h
  | _ :: l, h => TagIter.base l h.1
/-- Histories after a chain of single requests: one reply per request. -/
def RepIter (H A : Type) : List α → Type
  | [] => H
  | _ :: l => RepIter H A l × A
set_option warn.classDefReducibility false in
/-- `RepIter` is finite. -/
@[instance] def repIterFintype (H A : Type) [Fintype H] [Fintype A] :
    (l : List α) → Fintype (RepIter H A l)
  | [] => inferInstanceAs (Fintype H)
  | _ :: l => @instFintypeProd _ _ (repIterFintype H A l) _
/-- The history before the chain. -/
def RepIter.base {H A : Type} : (l : List α) → RepIter H A l → H
  | [], h => h
  | _ :: l, h => RepIter.base l h.1
/-- The replies of a chain of requests indexed by `Fin k`, as one vector (`default` at an index
not in the chain; `seq` uses the chain `List.finRange k`, which has every index). -/
def RepIter.collect {k : ℕ} {H A : Type} [Inhabited A] :
    (l : List (Fin k)) → RepIter H A l → Fin k → A
  | [], _ => fun _ => default
  | i :: l, h => Function.update (RepIter.collect l h.1) i h.2
end Iter
section Seq
variable {k : ℕ} {X₁ X₂ V W Wb Q A : Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W]
  [Fintype Wb] [Fintype A] [DecidableEq A] [Inhabited A] [DecidableEq X₁] [DecidableEq X₂]
namespace QAttack
/-- `k` single queries to `t`, each between swap gates: sub-query `i` is the gate `sw i`, then a
query to `t` enabled where `en` holds on the history before the chain, then `sw i` again. -/
def queryChain {H : Type} [Fintype H] (t : Tag) (en : H → Bool)
    (sw : Fin k → ValueState (X₁ ⊕ X₂) V Wb →ₗᵢ[ℂ] ValueState (X₁ ⊕ X₂) V Wb) :
    QAttack X₁ X₂ V Wb Q A H → (l : List (Fin k)) → QAttack X₁ X₂ V Wb Q A (TagIter H l)
  | p, [] => p
  | p, i :: l =>
      .query (.gate (queryChain t en sw p l) fun _ => sw i) t (fun h => en (TagIter.base l h))
        fun _ => sw i
/-- `k` single requests: request `i` asks `ask h i`, `h` the history before the chain. -/
def classicalChain {H : Type} [Fintype H] (ask : H → Fin k → Q) :
    QAttack X₁ X₂ V Wb Q A H → (l : List (Fin k)) → QAttack X₁ X₂ V Wb Q A (RepIter H A l)
  | p, [] => p
  | p, i :: l => .classical (classicalChain ask p l) fun h => ask (RepIter.base l h) i
/-- **History type of the sequential compilation**: a layer adds the measured side and one tag
per sub-query; a round adds one reply per request. -/
def histSeq : {B : Type} → [Fintype B] →
    QAttack (Fin k → X₁) (Fin k → X₂) (Fin k → V) W (Fin k → Q) (Fin k → A) B → Type
  | _, _, .start => Unit
  | _, _, .gate (instB := _) p _ => p.histSeq
  | _, _, .query (instB := _) p _ _ _ => TagIter (p.histSeq × Tag) (List.finRange k)
  | _, _, .measure (M := M) (instB := _) (instM := _) (decM := _) p _ => p.histSeq × M
  | _, _, .classical (instB := _) p _ => RepIter p.histSeq A (List.finRange k)
set_option warn.classDefReducibility false in
/-- The history type of the sequential compilation is finite. -/
@[instance] def histSeqFintype : {B : Type} → [Fintype B] →
    (a : QAttack (Fin k → X₁) (Fin k → X₂) (Fin k → V) W (Fin k → Q) (Fin k → A) B) →
      Fintype a.histSeq
  | _, _, .start => inferInstanceAs (Fintype Unit)
  | _, _, .gate (instB := _) p _ => p.histSeqFintype
  | _, _, .query (instB := _) p _ _ _ =>
      @tagIterFintype _ _ (@instFintypeProd _ _ p.histSeqFintype _) _
  | _, _, .measure (instB := _) (instM := instM) (decM := _) p _ =>
      @instFintypeProd _ _ p.histSeqFintype instM
  | _, _, .classical (instB := _) p _ =>
      @repIterFintype _ _ _ p.histSeqFintype _ _
/-- **The parallel history of a sequential history**: the side measured before a layer is the
layer's tag; the replies of a round are collected into one vector. -/
def projSeq : {B : Type} → [Fintype B] →
    (a : QAttack (Fin k → X₁) (Fin k → X₂) (Fin k → V) W (Fin k → Q) (Fin k → A) B) →
      a.histSeq → B
  | _, _, .start, _ => ()
  | _, _, .gate (instB := _) p _, h => p.projSeq h
  | _, _, .query (instB := _) p _ _ _, h =>
      (p.projSeq (TagIter.base (List.finRange k) h).1, (TagIter.base (List.finRange k) h).2)
  | _, _, .measure (instB := _) (instM := _) (decM := _) p _, h => (p.projSeq h.1, h.2)
  | _, _, .classical (instB := _) p _, h =>
      (p.projSeq (RepIter.base (List.finRange k) h), RepIter.collect (List.finRange k) h)
/-- **The sequential compilation** of a round-based program, with the parked parallel state read
through `lay` and the base points `x₁₀`, `x₂₀` of the flip gate:

* a gate acts on the parked state (`liftP`);
* a layer `query t en g`: flip (for a `J` layer), measure the side of the parked index, then for
  each coordinate `i` the swap `swapG i`, a single query to `t` enabled where `en` holds and the
  side is `t`, and `swapG i` again; then flip back and `g` on the parked state;
* a measurement reads the parked state;
* a round `classical ask`: `k` single requests, one `ask b i` per coordinate `i`.

The live register returns to its start value after every layer, so the run is the parallel run
on the parked register (`SeqPresents`). -/
noncomputable def seq (lay : Wb ≃ PIdx k X₁ X₂ × (Fin k → V) × W) (x₁₀ : X₁) (x₂₀ : X₂) :
    {B : Type} → [Fintype B] →
    (a : QAttack (Fin k → X₁) (Fin k → X₂) (Fin k → V) W (Fin k → Q) (Fin k → A) B) →
      QAttack X₁ X₂ V Wb Q A a.histSeq
  | _, _, .start => .start
  | _, _, .gate (instB := _) p g =>
      .gate (p.seq lay x₁₀ x₂₀) fun h => liftP lay (g (p.projSeq h))
  | _, _, .query (instB := _) p t en g =>
      .gate
        (queryChain t (fun h => en (p.projSeq h.1) && decide (h.2 = t)) (fun i => swapG lay i)
          (.measure (.gate (p.seq lay x₁₀ x₂₀) fun _ => flipG x₁₀ x₂₀ t)
            fun _ x => sideOf (lay x.2.2).1)
          (List.finRange k))
        fun h => (liftP lay (g (p.projSeq (TagIter.base (List.finRange k) h).1))).comp
          (flipG x₁₀ x₂₀ t)
  | _, _, .measure (instB := _) (instM := _) (decM := _) p read =>
      .measure (p.seq lay x₁₀ x₂₀) fun h x => read (p.projSeq h) (lay x.2.2)
  | _, _, .classical (instB := _) p ask =>
      classicalChain (fun h => ask (p.projSeq h)) (p.seq lay x₁₀ x₂₀) (List.finRange k)
end QAttack
/-- **Workspace of the sequential attacker**: the `k` parked indices and response registers of
the parallel query register, and the parallel attacker's workspace. -/
abbrev SeqWS (k : ℕ) (X₁ X₂ V W : Type) := (PIdx k X₁ X₂ × (Fin k → V)) × W
/-- The layout of `SeqWS`. -/
def seqLay : SeqWS k X₁ X₂ V W ≃ PIdx k X₁ X₂ × (Fin k → V) × W :=
  Equiv.prodAssoc _ _ _
/-- **The sequential form of a round-based attacker**: the same start state parked, with the live
register at `(inl x₁₀, v₀)`; the program `seq`; the output bit read from the projected history and
the parked state. -/
noncomputable def ParQAdv.seq [DecidableEq V] {Ch : Type} (P : ParQAdv k X₁ X₂ V Q A Ch)
    (x₁₀ : X₁) (x₂₀ : X₂) (v₀ : V) : QAdversary X₁ X₂ V Q A Ch where
  W := SeqWS k X₁ X₂ V P.W
  Lab := P.prog.histSeq
  init ch := embP seqLay (Sum.inl x₁₀, v₀) (P.init ch)
  norm_init ch := by rw [LinearIsometry.norm_map]; exact P.norm_init ch
  prog _ := P.prog.seq seqLay x₁₀ x₂₀
  guess ch h x := P.guess ch (P.prog.projSeq h) (seqLay x.2.2)
end Seq
section Bridge
variable (X₁ X₂ V Q A : Type) [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype A] [DecidableEq A]
  [Inhabited A] [DecidableEq X₁] [DecidableEq X₂] [DecidableEq V]
/-- **The sequential form presents the round-based attacker**: for every translation step, the
sequential attacker `P.seq` on a base table behaves as `P` on the powered table, acceptance,
find (with `powSet`) and accept-without-find included (`Presents`). -/
def SeqPresents [AddCommGroup V] (D : Type) : Prop :=
  ∀ (k : ℕ) (enc : D → V) (Ch : Type) (P : ParQAdv k X₁ X₂ V Q A Ch) (x₁₀ : X₁) (x₂₀ : X₂)
    (v₀ : V), Presents k enc (P.seq x₁₀ x₂₀ v₀) P.toRun
end Bridge
end Cslib.Quantum.QROM
end
end
section
@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K : Type}
/-- **The FO games' value encoding**: a `G` value adds `(key, coins)` to the first component of
the response register, a `J` value adds itself to the second. -/
def foEnc [Zero K] [Zero R] : JointReply K R ⊕ K → (K × R) × K
  | .inl r => ((r.key, r.coins), 0)
  | .inr y => (0, y)
/-- **A round-based run at the FO games' types**: layers of `k` coherent `G` or `J` queries and
rounds of `k` decapsulation requests. -/
abbrev QPar (k : ℕ) (JointPrefix M Salt RejectPrefix Sigma CT K R : Type) [Fintype JointPrefix]
    [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [Fintype K]
    [Fintype R] [DecidableEq K] :=
  ParRun k (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
    ((K × R) × K) (Ciphertext CT Salt) (Option K)
namespace JointKEM
variable (S : JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
  [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
  [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
  [Fintype CT] [DecidableEq K] [DecidableEq CT]
  [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
  [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt]
/-- **Target, depth form.** For an attacker `A` presented in rounds of width `k` (`Presents`, runs
of at most `dG`, `dJ`, `dD` layers and rounds) and making at most `k dG`, `k dJ`, `k dD` single
queries and requests, and simulations of `B = qCpaReduction sims A` perfect against `k dG`, `k dJ`,
`k dD` reads:
`Adv^CCA(A) ≤ hopsBound dG dJ dD (k p) (k δ) + challengeBound dG Adv^CPA(B) (k pM) |M| ε`. The
secret-seed, failure and challenge-prefactor terms count layers; the per-point probabilities `p`,
`δ`, `pM` are multiplied by `k`, so the message term is `4 (k dG) pM`, the total `G` count; the
simulation degrees keep the total counts. At `k = 1` it is the sequential bound. Stated for `0 < k`
(the good-coin hops need it). -/
def QIndCcaBoundDepth [Nonempty M] {SC SH SJ SG : Type} [Fintype SC] [Fintype SH] [Fintype SJ]
    [Fintype SG] (sims : BSim SC SH SJ SG JointPrefix M Salt RejectPrefix Sigma CT K R) : Prop :=
  ∀ (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (k dG dJ dD : ℕ)
    (P : KEM.Challenge PK (Ciphertext CT Salt) K →
      QPar k JointPrefix M Salt RejectPrefix Sigma CT K R),
    0 < k → Presents k foEnc A P → (∀ ch, (P ch).QueryBounded dG dJ dD) →
    A.QueryBounded (k * dG) (k * dJ) (k * dD) → S.UniformSamplers →
    sims.Perfect (k * dG) (k * dJ) (k * dD) →
    ∀ (p pM δ ε : ℝ), (∀ s, (ProbComp.eval S.sampleSigma s).toReal ≤ p) →
      (∀ m, (ProbComp.eval S.sampleMsg m).toReal ≤ pM) →
      S.toScheme.pke.DeltaCorrect δ → S.toScheme.pke.CollisionBound ε →
      S.qIndCcaAdvantage A ≤ hopsBound dG dJ dD (k * p) (k * δ) +
        challengeBound dG (S.toScheme.pke.qCpaAdvantage (S.qCpaReduction sims A)) (k * pM)
          (Fintype.card M) ε
end JointKEM
end Gamgee.SaltedFO
end
end
section
public section
namespace Cslib.Quantum.QuantumGL
open Finset BitString
variable {K W : Type} [Fintype K] [DecidableEq K] [Fintype W]
/-- The register layout: query `r`, output qubit, workspace. -/
abbrev Reg (K W : Type) := (K → Bool) × (Bool × W)
/-- The start state `|0⟩_r ⊗ α`. -/
noncomputable def startState (α : EuclideanSpace ℂ (Bool × W)) : EuclideanSpace ℂ (Reg K W) :=
  WithLp.toLp 2 fun p => if p.1 = 0 then α.ofLp p.2 else 0
/-- A family of maps on the output qubit and workspace, applied controlled by the classical query
register: `|r⟩ ⊗ φ ↦ |r⟩ ⊗ U r φ`. -/
noncomputable def ctrlApply
    (U : (K → Bool) → EuclideanSpace ℂ (Bool × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × W))
    (φ : EuclideanSpace ℂ (Reg K W)) : EuclideanSpace ℂ (Reg K W) :=
  WithLp.toLp 2 fun p => (U p.1 (WithLp.toLp 2 fun x => φ.ofLp (p.1, x))).ofLp p.2
/-- The phase flip on the output qubit: `|r, b, w⟩ ↦ (-1)^b |r, b, w⟩`. -/
noncomputable def phaseOut (φ : EuclideanSpace ℂ (Reg K W)) : EuclideanSpace ℂ (Reg K W) :=
  WithLp.toLp 2 fun p => ((signVal p.2.1 : ℝ) : ℂ) * φ.ofLp p
/-- The Hadamard transform on the query register. -/
noncomputable def hadamardR : EuclideanSpace ℂ (Reg K W) →ₗᵢ[ℂ] EuclideanSpace ℂ (Reg K W) :=
  hadamardTransform (Equiv.refl _)
/-- **The quantum Goldreich-Levin algorithm** (Adcock and Cleve): the state before the final
measurement of the query register. -/
noncomputable def glRun
    (U : (K → Bool) → EuclideanSpace ℂ (Bool × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × W))
    (α : EuclideanSpace ℂ (Bool × W)) : EuclideanSpace ℂ (Reg K W) :=
  hadamardR (ctrlApply (fun r => (U r).symm)
    (phaseOut (ctrlApply U (hadamardR (startState (K := K) α)))))
end Cslib.Quantum.QuantumGL
end
end
