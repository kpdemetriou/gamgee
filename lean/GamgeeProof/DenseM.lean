module
public import CslibFrontier.Computability.QueryComplexity.Quantum.DeutschJozsa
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
public import CslibFrontier.Languages.Probabilistic.Norm
public import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Represented
public import CslibFrontier.Languages.Probabilistic.Simulation
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
public import CslibFrontier.Probability.PMF.Bind
public import CslibFrontier.Probability.PMF.Support
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.PMF.Union
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.Product.Split
public import CslibFrontier.Tactic.ENNRealToReal
public import CslibFrontier.Tactic.GameHop
public import CslibFrontier.Tactic.PMFSwap
public import CslibFrontier.Tactic.SuppCases
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Polynomial
public import GamgeeProof.SpecM
import all GamgeeProof.SpecM
section
@[expose] public section
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability
open scoped ENNReal NNReal
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
abbrev dW (PK M R CT JointPrefix Salt RejectPrefix Sigma K:Type):Type:=
 KEM.Challenge PK (Ciphertext CT Salt) K→
  OracleComp (Response (JointPrefix:=JointPrefix) (M:=M) (Salt:=Salt)
   (RejectPrefix:=RejectPrefix) (Sigma:=Sigma) (CT:=CT) K R) Bool
def JointBounded (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (ab:ℕ):
 Prop:=
 ∀aa,OracleComp.IsCostBounded Query.jointCost (A aa) ab
def RejectionBounded (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (ab:ℕ):
 Prop:=
 ∀aa,OracleComp.IsCostBounded rejectionCost (A aa) ab
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
noncomputable def OJ [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq CT] (pk:PK) (sk:SK) (aa:Ciphertext CT Salt):
 (q:Query JointPrefix M Salt RejectPrefix Sigma CT)→
  StateT (CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) PMF (Response K R q):=
 Query.dispatch S.lazyJoint S.toScheme.rejection (S.decapsWith pk sk S.toScheme.decapsKey)
  aa
noncomputable def fp [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 (pk:PK) (sk:SK) (aa:Ciphertext CT Salt):
 (q:Query JointPrefix M Salt RejectPrefix Sigma CT)→
  StateT (CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) PMF (Response K R q):=
 Query.dispatch (S.toScheme.realJoint pk sk) S.toScheme.rejection S.toScheme.simDecaps aa
noncomputable def AP
 (ah:PK→SK→JointInput JointPrefix M Salt→
  StateT (CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) PMF (JointReply K R))
 (handler:PK→SK→Sigma→Ciphertext CT Salt→
  (q:Query JointPrefix M Salt RejectPrefix Sigma CT)→
   StateT (CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) PMF (Response K R q))
 (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (b:Bool):PMF Bool:=
 (ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
 (ProbComp.eval S.sampleSigma).bind fun σ=>
 (ProbComp.eval S.sampleMsg).bind fun af=>
 (ProbComp.eval S.sampleSalt).bind fun ag=>
 ((ah aa.1 aa.2 (S.toScheme.jointInput aa.1 af ag)).run {}).bind fun z=>
 (ProbComp.eval S.toScheme.sampleKey).bind fun ai=>
  let ab:Ciphertext CT Salt:=
   ⟨S.toScheme.pke.encDet aa.1 af z.1.coins,ag⟩
  ((OracleComp.interpret (handler aa.1 aa.2 σ ab)
   (A ⟨aa.1,ab,if b then ai else z.1.key⟩)).run z.2).map Prod.fst
noncomputable def gX [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq CT] (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (b:Bool):
 PMF Bool:=
 S.AP (fun _ _=>S.lazyJoint) (fun pk sk σ c=>S.romHandler pk sk σ c) A b
noncomputable def OR [DecidableEq (JointInput JointPrefix M Salt)]
    [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
    [DecidableEq CT] (A : RandomizedAdversary PK JointPrefix M Salt RejectPrefix Sigma CT K R) :
    ℝ≥0 :=
  Game.advantage ((ProbComp.eval A.coins).bind fun ω => S.gX (A.run ω) false)
    ((ProbComp.eval A.coins).bind fun ω => S.gX (A.run ω) true)
noncomputable def OI [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq CT] (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (b:Bool):
 PMF Bool:=
 S.AP (fun _ _=>S.lazyJoint) (fun pk sk _ c=>S.OJ pk sk c) A b
noncomputable def zJ [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (b:Bool):PMF Bool:=
 S.AP (fun pk sk=>S.toScheme.realJoint pk sk)
  (fun pk sk _ c=>S.fp pk sk c) A b
noncomputable def vF [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K):PMF Bool:=
 (ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
 (ProbComp.eval S.sampleMsg).bind fun m=>
 (ProbComp.eval S.sampleSalt).bind fun ab=>
 (ProbComp.eval S.toScheme.pke.sampleCoins).bind fun r=>
 (ProbComp.eval S.toScheme.sampleKey).bind fun k=>
  let c:Ciphertext CT Salt:=⟨S.toScheme.pke.encDet aa.1 m r,ab⟩
  ((OracleComp.interpret (S.toScheme.simHandler aa.1 c) (A ⟨aa.1,c,k⟩)).run {}).map
   fun z=>(z.2.jointCache.lookup (S.toScheme.jointInput aa.1 m ab)).isSome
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
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
variable [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq CT]
def OA [Finite JointPrefix] [Fintype M] [Finite Salt] [Finite RejectPrefix]
 [Finite Sigma] [Finite CT] [Finite K] [Finite R]:Prop:=
 ∀(p:ℝ),(∀s,(ProbComp.eval S.sampleSigma s).toReal≤p)→
 ∀(A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (aa:ℕ),
  RejectionBounded A aa→ ∀b:Bool,
   (Game.advantage (S.gX A b) (S.OI A b):ℝ)≤aa*p
def btz [Finite JointPrefix] [Fintype M] [Finite Salt] [Finite RejectPrefix]
 [Finite Sigma] [Finite CT] [Finite K] [Finite R]:Prop:=
 ∀(A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (b:Bool),
  S.OI A b=S.zJ A b
end JointKEM
end Gamgee.SaltedFO
end
end
section
@[expose] public section
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability
open scoped ENNReal NNReal
section
variable {ι σ τ α:Type} {spec:ι→Type}
theorem bv8
    {first : (q : ι) → StateT σ PMF (spec q)} {second : (q : ι) → StateT τ PMF (spec q)}
    {bad : σ → Prop} (f : σ → τ) (ai : Function.Injective f)
    (ag : ∀ q s, bad s → ∀ x ∈ (first q s).support, bad x.2)
    (hstep : ∀ q s, ¬bad s → ∀ a aa, ¬bad aa → first q s (a, aa) ≤ second q (f s) (a, f aa))
    (af : OracleComp spec α) (s : σ) (a : α) (aa : σ) (ak : ¬bad aa) :
    (OracleComp.interpret first af).run s (a, aa) ≤
      (OracleComp.interpret second af).run (f s) (a, f aa) := by
  induction af using OracleComp.induction generalizing s with
  | pure b =>
    simp only [OracleComp.run_interpret_pure, Probability.PMF.monad_pure_eq_pure, PMF.pure_apply]
    by_cases h : (a, aa) = (b, s)
    · rw [if_pos h, if_pos (by rw [Prod.mk.injEq] at h ⊢; exact ⟨h.1, by rw [h.2]⟩)]
    · rw [if_neg h]
      exact zero_le
  | query_bind q cont al =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
      OracleComp.run_interpret_query, Probability.PMF.monad_bind_eq_bind, PMF.bind_apply]
    calc ∑' y, first q s y * (OracleComp.interpret first (cont y.1)).run y.2 (a, aa)
        ≤ ∑' y : spec q × σ, second q (f s) (y.1, f y.2) *
            (OracleComp.interpret second (cont y.1)).run (f y.2) (a, f aa) := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          by_cases ab : bad y.2
          · rw [(PMF.apply_eq_zero_iff _ (a, aa)).mpr fun aj =>
              ak (OracleComp.bad_of_mem_support_run ag (cont y.1) ab (a, aa) aj),
              mul_zero]
            exact zero_le
          · by_cases ah : bad s
            · rw [(PMF.apply_eq_zero_iff _ y).mpr (ab ∘ ag q s ah y), zero_mul]
              exact zero_le
            · exact mul_le_mul' (hstep q s ah y.1 y.2 ab) (al y.1 y.2)
      _ ≤ ∑' z : spec q × τ, second q (f s) z *
            (OracleComp.interpret second (cont z.1)).run z.2 (a, f aa) :=
          tsum_comp_le_tsum_of_injective (f := fun y : spec q × σ => (y.1, f y.2))
            (fun y an h => by
              simp only [Prod.mk.injEq] at h
              exact Prod.ext h.1 (ai h.2))
            (fun z => second q (f s) z *
              (OracleComp.interpret second (cont z.1)).run z.2 (a, f aa))
theorem bvX
    {first : (q : ι) → StateT σ PMF (spec q)} {second : (q : ι) → StateT τ PMF (spec q)}
    {bad : σ → Prop} (f : σ → τ) (ah : Function.Injective f)
    (ai : ∀ q s, bad s → ∀ x ∈ (first q s).support, bad x.2)
    (hstep : ∀ q s, ¬bad s → ∀ a ag, ¬bad ag → first q s (a, ag) ≤ second q (f s) (a, f ag))
    (aa : OracleComp spec α) (s : σ) :
    CloseTo (((OracleComp.interpret first aa).run s).map Prod.fst)
      (((OracleComp.interpret second aa).run (f s)).map Prod.fst)
      (((OracleComp.interpret first aa).run s).toOuterMeasure {x | bad x.2}) := by
  classical
  intro E
  set μ := (OracleComp.interpret first aa).run s
  set ν := (OracleComp.interpret second aa).run (f s)
  have aj : ∀ x : α × σ, ¬bad x.2 → μ x ≤ ν (x.1, f x.2) := fun x ab =>
    bv8 f ah ai hstep aa s x.1 x.2 ab
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
    PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  calc ∑' x, (Prod.fst ⁻¹' E).indicator (⇑μ) x
      ≤ ∑' x : α × σ, ((Prod.fst ⁻¹' E).indicator (⇑ν) (x.1, f x.2) +
          {x : α × σ | bad x.2}.indicator (⇑μ) x) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases ab : bad x.2
        · rw [Set.indicator_of_mem (show x ∈ {x : α × σ | bad x.2} from ab)]
          exact (Set.indicator_le_self _ _ x).trans le_add_self
        · rw [Set.indicator_of_notMem (show x ∉ {x : α × σ | bad x.2} from ab), add_zero]
          by_cases af : x.1 ∈ E
          · rw [Set.indicator_of_mem (show x ∈ Prod.fst ⁻¹' E from af),
              Set.indicator_of_mem (show (x.1, f x.2) ∈ Prod.fst ⁻¹' E from af)]
            exact aj x ab
          · rw [Set.indicator_of_notMem (show x ∉ Prod.fst ⁻¹' E from af)]
            exact zero_le
    _ = ∑' x : α × σ, (Prod.fst ⁻¹' E).indicator (⇑ν) (x.1, f x.2) +
          ∑' x, {x : α × σ | bad x.2}.indicator (⇑μ) x := ENNReal.tsum_add
    _ ≤ ∑' y, (Prod.fst ⁻¹' E).indicator (⇑ν) y +
          ∑' x, {x : α × σ | bad x.2}.indicator (⇑μ) x := by
        gcongr
        exact tsum_comp_le_tsum_of_injective (f := fun x : α × σ => (x.1, f x.2))
          (fun y ak h => by
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.1 (ah h.2)) _
end
section
theorem bv3 {α β:Type} (μ:PMF α) (g:α→β) (y:α):
 μ y≤(μ.map g) (g y):=by
 classical
 rw [PMF.map_apply]
 calc μ y=(if g y=g y then μ y else 0):=(if_pos rfl).symm
  _≤_:=ENNReal.le_tsum (f:=fun a=>if g y=g a then μ a else 0) y
theorem WY {α:Type} (μ:PMF α) (g:α→Bool):
 (μ.map g) true=μ.toOuterMeasure {x|g x=true}:=by
 rw [←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
 rfl
theorem Ef {α β:Type} (μ:PMF α) {g h:α→PMF β} {e:α→PMF Bool}
 (H: ∀x,CloseTo (g x) (h x) (e x true)):
 CloseTo (μ.bind g) (μ.bind h) ((μ.bind e) true):=by
 rw [PMF.bind_apply]
 exact CloseTo.bind_right_tsum μ fun x _=>H x
theorem akG {α : Type} (μ : PMF α) {f g : α → PMF Bool}
    (c : α → ℝ≥0∞) (H : ∀ x, f x true ≤ g x true + c x) :
    (μ.bind f) true ≤ (μ.bind g) true + ∑' x, μ x * c x := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← mul_add]
  gcongr
  exact H x
theorem O8 {α : Type} (μ : PMF α) {f g : α → PMF Bool}
    (c : ℝ≥0∞) (H : ∀ x, f x true ≤ g x true + c) :
    (μ.bind f) true ≤ (μ.bind g) true + c := by
  refine (akG μ (fun _ => c) H).trans_eq ?_
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem akH {K α:Type} (μ:PMF K) (F:K→PMF α) (b:Bool):
 (μ.bind fun k=>μ.bind fun aa=>F (if b then aa else k))=μ.bind F:=by
 cases b
 ·simp only [Bool.false_eq_true,↓reduceIte,PMF.bind_const]
 ·simp only [↓reduceIte,PMF.bind_const]
end
section
theorem bv2 {α β:Type} [DecidableEq α] {l:List (α×β)} {c:α}
 (h: ∀e∈l,e.1≠c):l.lookup c=none:=by
 induction l with
 |nil=>rfl
 |cons e l ag=>
  obtain ⟨k,v⟩:=e
  have af:c≠k:=fun aa=>h _ List.mem_cons_self aa.symm
  rw [List.lookup_cons_eq_ite,if_neg af]
  exact ag fun e ab=>h e (List.mem_cons_of_mem _ ab)
theorem WX {α β:Type} [DecidableEq α] (l aa:List (α×β)) {c:α}
 (h: ∀e∈aa,e.1≠c):(l++aa).lookup c=l.lookup c:=by
 rw [List.lookup_append,bv2 h,Option.or_none]
theorem bv1 {α β:Type} [DecidableEq α] {l:List (α×β)} {c:α}
 (e:α×β) (h:(l.lookup c).isSome):((e::l).lookup c).isSome:=by
 obtain ⟨k,v⟩:=e
 rw [List.lookup_cons_eq_ite]
 split_ifs<;>simp_all
end
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
def gB (aa:JointInput JointPrefix M Salt) (af:JointReply K R)
 (ab:List (Ciphertext CT Salt×K))
 (s:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R):
 CacheState JointPrefix M Salt RejectPrefix Sigma CT K R:=
 ⟨s.jointCache++[(aa,af)],s.rejectionCache,s.decapsCache++ab⟩
theorem bv7 (aa:JointInput JointPrefix M Salt) (ai:JointReply K R)
 (ah:List (Ciphertext CT Salt×K)):
 Function.Injective
  (gB (RejectPrefix:=RejectPrefix) (Sigma:=Sigma) aa ai ah):=by
 rintro ⟨al,ao,aj⟩ ⟨an,aq,ak⟩ h
 simp only [gB,CacheState.mk.injEq] at h
 obtain ⟨af,ag,ab⟩:=h
 rw [List.append_cancel_right af,ag,List.append_cancel_right ab]
def AM [DecidableEq (JointInput JointPrefix M Salt)] (aa:JointInput JointPrefix M Salt)
 (s:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R):Prop:=
 (s.jointCache.lookup aa).isSome=true
def WV (S:Scheme PK SK M R CT JointPrefix Salt RejectPrefix Sigma K) (pk:PK)
 (sk:SK) (af:JointInput JointPrefix M Salt) (aa:Ciphertext CT Salt)
 (ag:List (Ciphertext CT Salt×K)):Prop:=
 ∀e∈ag,e.1=aa∧ ∀(m:M) (ab:R),
  S.pke.dec sk (S.pke.encDet pk m ab)=some m→
  S.pke.encDet pk m ab=aa.pke→S.jointInput pk m aa.salt=af
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
section
variable [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
theorem WO (c:Ciphertext CT Salt)
 {st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 {z:Option K×CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 (ab:z∈(S.toScheme.simDecaps c st).support):z.2.jointCache=st.jointCache:=by
 supp_cases ab [Scheme.simDecaps,StateT.map_apply] with ⟨x,aa,rfl⟩
 exact S.toScheme.decapsKey_jointCache_eq c aa
private theorem aoW (pk:PK) (af:M→R→Prop)
 [∀m r,Decidable (af m r)] (ag:Ciphertext CT Salt)
 (q:Query JointPrefix M Salt RejectPrefix Sigma CT)
 {st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 {z:Response K R q×CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 (aa:z∈(Query.dispatch (S.toScheme.cacheJoint pk af) S.toScheme.rejection
  S.toScheme.simDecaps ag q st).support):
 z.2.jointCache=st.jointCache∨
  ∃e,z.2.jointCache=e::st.jointCache:=by
 rcases q with ab|ab|c
 ·rcases S.toScheme.cacheJoint_jointCache_eq_or_cons pk af ab aa with h|h
  ·exact Or.inl h
  ·exact Or.inr ⟨_,h⟩
 ·exact Or.inl (S.toScheme.rejection_jointCache_eq ab aa)
 ·supp_cases aa [Query.dispatch,Scheme.stateT_ite_apply,StateT.pure_apply] with
  ⟨-,rfl⟩|⟨-,aa⟩
  ·exact Or.inl rfl
  ·exact Or.inl (S.WO c aa)
theorem ajJ (pk:PK) (sk:SK)
 (aa:Ciphertext CT Salt) (q:Query JointPrefix M Salt RejectPrefix Sigma CT)
 {st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 {z:Response K R q×CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 (ab:z∈(S.fp pk sk aa q st).support):
 z.2.jointCache=st.jointCache∨ ∃e,z.2.jointCache=e::st.jointCache:=by
 classical
 exact S.aoW pk _ aa q ab
theorem bul (pk:PK) (sk:SK)
 (ab c:Ciphertext CT Salt)
 {st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 {z:Option K×CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 (aa:z∈(S.fp pk sk ab (.decaps c) st).support):
 z.2.jointCache=st.jointCache:=by
 supp_cases aa [fp,Query.dispatch,Scheme.stateT_ite_apply,StateT.pure_apply] with
  ⟨-,rfl⟩|⟨-,aa⟩
 ·rfl
 ·exact S.WO c aa
theorem aky (pk:PK)
 (aa:Ciphertext CT Salt) (q:Query JointPrefix M Salt RejectPrefix Sigma CT)
 {st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 {z:Response K R q×CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 (ab:z∈(S.toScheme.simHandler pk aa q st).support):
 z.2.jointCache=st.jointCache∨ ∃e,z.2.jointCache=e::st.jointCache:=
 S.aoW pk _ aa q ab
theorem akA {β:Type} {l aa:List β}
 (h:aa=l∨ ∃e,aa=e::l): ∀x∈l,x∈aa:=by
 rcases h with h|⟨e,h⟩<;>intro x ab<;>simp [h,ab]
end
section
variable [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
theorem bum (pk : PK) (sk : SK) (challenge : Ciphertext CT Salt)
    (cp : JointInput JointPrefix M Salt) (reply : JointReply K R)
    (ld : List (Ciphertext CT Salt × K)) (hld : WV S.toScheme pk sk cp challenge ld)
    (q : Query JointPrefix M Salt RejectPrefix Sigma CT) (hq : q ≠ .joint cp)
    (s : CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) :
    S.fp pk sk challenge q (gB cp reply ld s) =
      (S.fp pk sk challenge q s).map (Prod.map id (gB cp reply ld)) := by
  classical
  rcases q with x | input | c
  · have hx : x ≠ cp := fun h => hq (h ▸ rfl)
    have hjl : (s.jointCache ++ [(cp, reply)]).lookup x = s.jointCache.lookup x :=
      WX _ _ (by simpa using fun h => hx h.symm)
    simp only [fp, Query.dispatch, Scheme.realJoint, Scheme.cacheJoint, gB,
      hjl]
    cases hl : s.jointCache.lookup x with
    | some r => simp [PMF.pure_map, gB]
    | none =>
      simp only [PMF.map_bind]
      refine congrArg _ (funext fun coins => ?_)
      split_ifs with ht hv
      · have hdl : (s.decapsCache ++ ld).lookup
            ⟨S.toScheme.pke.encDet pk x.message coins, x.salt⟩ =
            s.decapsCache.lookup ⟨S.toScheme.pke.encDet pk x.message coins, x.salt⟩ := by
          refine WX _ _ fun e he hce => hx ?_
          obtain ⟨he1, hcp⟩ := hld e he
          rw [he1] at hce
          have hsalt : x.salt = challenge.salt := by rw [hce]
          have hpke : S.toScheme.pke.encDet pk x.message coins = challenge.pke := by rw [hce]
          rw [ht, ← hcp x.message coins hv hpke, hsalt]
        rw [hdl]
        cases s.decapsCache.lookup ⟨S.toScheme.pke.encDet pk x.message coins, x.salt⟩ <;>
          simp [PMF.pure_map, PMF.map_comp, Function.comp_def, gB]
      · simp [PMF.map_comp, Function.comp_def, gB]
      · simp [PMF.map_comp, Function.comp_def, gB]
  · simp only [fp, Query.dispatch, Scheme.rejection, gB]
    cases s.rejectionCache.lookup input <;>
      simp [PMF.pure_map, PMF.map_comp, Function.comp_def, gB]
  · by_cases hc : c = challenge
    · simp [fp, Query.dispatch, hc, StateT.pure_apply, PMF.pure_map, gB]
    · have hdl : (s.decapsCache ++ ld).lookup c = s.decapsCache.lookup c :=
        WX _ _ fun e he hce => hc (hce ▸ (hld e he).1)
      simp only [fp, Query.dispatch, hc, ↓reduceIte, Scheme.simDecaps,
        Scheme.decapsKey, StateT.map_apply, gB, hdl]
      cases s.decapsCache.lookup c <;>
        simp [PMF.pure_map, PMF.map_comp, Function.comp_def, gB]
theorem buo (pk:PK) (sk:SK) (ag:Ciphertext CT Salt)
 (aa:JointInput JointPrefix M Salt) (ah:JointReply K R)
 (ab:List (Ciphertext CT Salt×K)) (aj:WV S.toScheme pk sk aa ag ab)
 (q:Query JointPrefix M Salt RejectPrefix Sigma CT)
 (s:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) (ai: ¬AM aa s)
 (a:Response K R q) (af:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R)
 (an: ¬AM aa af):
 S.fp pk sk ag q s (a,af)≤
  S.fp pk sk ag q (gB aa ah ab s)
   (a,gB aa ah ab af):=by
 classical
 by_cases hq:q= .joint aa
 ·subst hq
  have al:s.jointCache.lookup aa=none:=by
   unfold AM at ai
   exact Option.not_isSome_iff_eq_none.mp ai
  rw [(PMF.apply_eq_zero_iff _ _).mpr fun ak=>an ?_]
  ·exact zero_le
  have h:=S.toScheme.cacheJoint_jointCache_of_none pk _ aa al
   (z:=(a,af)) (by simpa only [fp,Query.dispatch,Scheme.realJoint] using ak)
  unfold AM
  rw [h,List.lookup_cons_eq_ite,if_pos rfl]
  rfl
 ·rw [S.bum pk sk ag aa ah ab aj q hq s]
  exact bv3 _ (Prod.map id (gB aa ah ab)) (a,af)
theorem buk (pk:PK) (sk:SK) (aa:Ciphertext CT Salt)
 (ab:JointInput JointPrefix M Salt) (q:Query JointPrefix M Salt RejectPrefix Sigma CT)
 (s:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) (af:AM ab s)
 (x:Response K R q×CacheState JointPrefix M Salt RejectPrefix Sigma CT K R)
 (ag:x∈(S.fp pk sk aa q s).support):AM ab x.2:=by
 rcases S.ajJ pk sk aa q ag with h|⟨e,h⟩
 ·simpa [AM,h] using af
 ·simp only [AM,h]
  exact bv1 e af
end
section
variable [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
open Classical in
noncomputable def Ea (pk:PK) (sk:SK) (m:M) (aa:Salt) (r:R) (k:K):
 List (Ciphertext CT Salt×K):=
 if S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk m r)=some m then
  [(⟨S.toScheme.pke.encDet pk m r,aa⟩,k)]
 else []
theorem bvc (pk:PK) (sk:SK) (m:M) (salt:Salt) (r:R) (k:K):
 WV S.toScheme pk sk (S.toScheme.jointInput pk m salt)
  ⟨S.toScheme.pke.encDet pk m r,salt⟩ (S.Ea pk sk m salt r k):=by
 intro e he
 unfold Ea at he
 split_ifs at he with hv
 ·rw [List.mem_singleton] at he
  subst he
  refine ⟨rfl,fun m' coins hdec henc=>?_⟩
  rw [henc,hv] at hdec
  cases hdec
  rfl
 ·simp at he
theorem bvD (pk:PK) (sk:SK) (m:M) (aa:Salt):
 (S.toScheme.realJoint pk sk (S.toScheme.jointInput pk m aa)).run
  ({}:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R)=
  (ProbComp.eval S.toScheme.pke.sampleCoins).bind fun r=>
   (ProbComp.eval S.toScheme.sampleKey).map fun k=>
    (⟨k,r⟩,gB (S.toScheme.jointInput pk m aa) ⟨k,r⟩
     (S.Ea pk sk m aa r k) {}):=by
 classical
 simp only [Scheme.realJoint,Scheme.cacheJoint,StateT.run,List.lookup_nil]
 refine congrArg _ (funext fun r=>?_)
 simp only [Scheme.jointInput,↓reduceIte]
 by_cases ab:S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk m r)=some m
 ·simp [ab,Ea,gB,Scheme.jointInput]
 ·simp [ab,Ea,gB,Scheme.jointInput]
noncomputable def OL (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K)
 (pk:PK) (sk:SK) (m:M) (aa:Salt) (r:R) (k:K) (κ:K):PMF Bool:=
 ((OracleComp.interpret (S.fp pk sk ⟨S.toScheme.pke.encDet pk m r,aa⟩)
  (A ⟨pk,⟨S.toScheme.pke.encDet pk m r,aa⟩,κ⟩)).run
  (gB (S.toScheme.jointInput pk m aa) ⟨k,r⟩ (S.Ea pk sk m aa r k) {})).map
   Prod.fst
theorem buh (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (b:Bool):
 S.zJ A b=
  (ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
  (ProbComp.eval S.sampleSigma).bind fun _=>
  (ProbComp.eval S.sampleMsg).bind fun m=>
  (ProbComp.eval S.sampleSalt).bind fun af=>
  (ProbComp.eval S.toScheme.pke.sampleCoins).bind fun r=>
  (ProbComp.eval S.toScheme.sampleKey).bind fun k=>
  (ProbComp.eval S.toScheme.sampleKey).bind fun ab=>
   S.OL A aa.1 aa.2 m af r k (if b then ab else k):=by
 simp only [zJ,AP,bvD,PMF.bind_bind,PMF.bind_map,
  Function.comp_def,OL]
noncomputable def ajT (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K)
 (pk:PK) (sk:SK) (m:M) (aa:Salt) (r:R) (κ:K):
 PMF (Bool×CacheState JointPrefix M Salt RejectPrefix Sigma CT K R):=
 (OracleComp.interpret (S.fp pk sk ⟨S.toScheme.pke.encDet pk m r,aa⟩)
  (A ⟨pk,⟨S.toScheme.pke.encDet pk m r,aa⟩,κ⟩)).run {}
noncomputable def bvk (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K)
 (pk:PK) (m:M) (aa:Salt) (r:R) (κ:K):
 PMF (Bool×CacheState JointPrefix M Salt RejectPrefix Sigma CT K R):=
 (OracleComp.interpret (S.toScheme.simHandler pk ⟨S.toScheme.pke.encDet pk m r,aa⟩)
  (A ⟨pk,⟨S.toScheme.pke.encDet pk m r,aa⟩,κ⟩)).run {}
def ajX (pk:PK) (m:M) (aa:Salt)
 (z:Bool×CacheState JointPrefix M Salt RejectPrefix Sigma CT K R):Bool:=
 (z.2.jointCache.lookup (S.toScheme.jointInput pk m aa)).isSome
noncomputable def OO (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K)
 (pk:PK) (sk:SK) (m:M) (aa:Salt) (r:R) (κ:K):PMF Bool:=
 (S.ajT A pk sk m aa r κ).map Prod.fst
noncomputable def D5 (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K)
 (pk:PK) (sk:SK) (m:M) (aa:Salt) (r:R) (κ:K):PMF Bool:=
 (S.ajT A pk sk m aa r κ).map (S.ajX pk m aa)
noncomputable def WE (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K)
 (pk:PK) (m:M) (aa:Salt) (r:R) (κ:K):PMF Bool:=
 (S.bvk A pk m aa r κ).map (S.ajX pk m aa)
noncomputable def buW (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K):
 PMF Bool:=
 (ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
 (ProbComp.eval S.sampleSigma).bind fun _=>
 (ProbComp.eval S.sampleMsg).bind fun m=>
 (ProbComp.eval S.sampleSalt).bind fun ab=>
 (ProbComp.eval S.toScheme.pke.sampleCoins).bind fun r=>
 (ProbComp.eval S.toScheme.sampleKey).bind (S.OO A aa.1 aa.2 m ab r)
noncomputable def Wt (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K):
 PMF Bool:=
 (ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
 (ProbComp.eval S.sampleSigma).bind fun _=>
 (ProbComp.eval S.sampleMsg).bind fun m=>
 (ProbComp.eval S.sampleSalt).bind fun ab=>
 (ProbComp.eval S.toScheme.pke.sampleCoins).bind fun r=>
 (ProbComp.eval S.toScheme.sampleKey).bind (S.D5 A aa.1 aa.2 m ab r)
theorem bvj (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K):
 S.vF A=
  (ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
  (ProbComp.eval S.sampleMsg).bind fun m=>
  (ProbComp.eval S.sampleSalt).bind fun ab=>
  (ProbComp.eval S.toScheme.pke.sampleCoins).bind fun r=>
  (ProbComp.eval S.toScheme.sampleKey).bind (S.WE A aa.1 m ab r):=rfl
end
section
variable [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
theorem bt7 (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K)
 (pk:PK) (sk:SK) (m:M) (aa:Salt) (r:R) (k κ:K):
 CloseTo (S.OL A pk sk m aa r k κ) (S.OO A pk sk m aa r κ)
  (S.D5 A pk sk m aa r κ true):=by
 have h:=bvX
  (first:=S.fp pk sk ⟨S.toScheme.pke.encDet pk m r,aa⟩)
  (second:=S.fp pk sk ⟨S.toScheme.pke.encDet pk m r,aa⟩)
  (bad:=AM (RejectPrefix:=RejectPrefix) (Sigma:=Sigma) (CT:=CT) (K:=K) (R:=R)
   (S.toScheme.jointInput pk m aa))
  (gB (S.toScheme.jointInput pk m aa) ⟨k,r⟩ (S.Ea pk sk m aa r k))
  (bv7 _ _ _)
  (S.buk pk sk _ _)
  (S.buo pk sk _ _ _ _ (S.bvc pk sk m aa r k))
  (A ⟨pk,⟨S.toScheme.pke.encDet pk m r,aa⟩,κ⟩) {}
 rw [D5,WY]
 exact h.symm
theorem bt8 (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K)
 (pk:PK) (sk:SK) (m:M) (aa:Salt) (r:R) (b:Bool):
 CloseTo
  ((ProbComp.eval S.toScheme.sampleKey).bind fun k=>
   (ProbComp.eval S.toScheme.sampleKey).bind fun ab=>
    S.OL A pk sk m aa r k (if b then ab else k))
  ((ProbComp.eval S.toScheme.sampleKey).bind (S.OO A pk sk m aa r))
  (((ProbComp.eval S.toScheme.sampleKey).bind (S.D5 A pk sk m aa r)) true):=by
 rw [←akH _ (S.OO A pk sk m aa r) b,
  ←akH _ (S.D5 A pk sk m aa r) b]
 exact Ef _ fun k=>Ef _ fun ab=>
  S.bt7 A pk sk m aa r k _
theorem ajG (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K)
 (b:Bool):CloseTo (S.zJ A b) (S.buW A) (S.Wt A true):=by
 rw [buh]
 exact Ef _ fun aa=>Ef _ fun _=>
  Ef _ fun m=>Ef _ fun ab=>
  Ef _ fun r=>S.bt8 A aa.1 aa.2 m ab r b
end
section
variable [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
theorem buZ (pk:PK) (sk:SK)
 (aa:Ciphertext CT Salt):
 OracleComp.IdenticalUntilBad (S.fp pk sk aa)
  (S.toScheme.simHandler pk aa) (fun st=> ¬S.toScheme.GoodCache pk sk st) where
 agree q st _ a aj ai:=by
  rcases q with ah|ah|c
  ·exact S.toScheme.realJoint_apply_eq_simJoint pk sk ah st (a,aj) (of_not_not ai)
  ·rfl
  ·rfl
 absorb_first q st ab y ag af:=
  ab (af.of_subset (akA
   (S.ajJ pk sk aa q ag)))
 absorb_second q st ab y ag af:=
  ab (af.of_subset (akA
   (S.aky pk aa q ag)))
theorem buj [Fintype M] [Nonempty M] (pk : PK) (sk : SK)
    (ah : Ciphertext CT Salt) (q : Query JointPrefix M Salt RejectPrefix Sigma CT)
    (st : CacheState JointPrefix M Salt RejectPrefix Sigma CT K R)
    (ai : ¬¬S.toScheme.GoodCache pk sk st) :
    (S.fp pk sk ah q st).toOuterMeasure
        {x | ¬S.toScheme.GoodCache pk sk x.2} ≤
      (Query.jointCost q : ℝ≥0∞) * ENNReal.ofReal (S.toScheme.pke.keyPairMaxFailProb pk sk) := by
  have ab := of_not_not ai
  rcases q with ag | ag | c
  · simpa only [fp, Query.dispatch, Query.jointCost, Nat.cast_one, one_mul] using
      S.toScheme.realJoint_bad_le pk sk ag ab
  · rw [Scheme.toOuterMeasure_notGood_eq_zero ab fun z af e aa => by
      rwa [S.toScheme.rejection_jointCache_eq ag af] at aa]
    exact zero_le
  · rw [Scheme.toOuterMeasure_notGood_eq_zero ab fun z af e aa => by
      rwa [S.bul pk sk ah c af] at aa]
    exact zero_le
theorem btR [Fintype M] [Nonempty M]
    (A : dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (af : ℕ)
    (ag : JointBounded A af) (pk : PK) (sk : SK) (m : M) (ab : Salt) (r : R) (κ : K) :
    S.D5 A pk sk m ab r κ true ≤ S.WE A pk m ab r κ true +
      (af : ℝ≥0∞) * ENNReal.ofReal (S.toScheme.pke.keyPairMaxFailProb pk sk) := by
  set aa : Ciphertext CT Salt := ⟨S.toScheme.pke.encDet pk m r, ab⟩
  have ai := (S.buZ pk sk aa).closeTo_run
    (A ⟨pk, aa, κ⟩) {}
  have ah := OracleComp.toOuterMeasure_bad_le_const
    (handler := S.fp pk sk aa)
    (bad := fun st => ¬S.toScheme.GoodCache pk sk st) Query.jointCost
    (ENNReal.ofReal (S.toScheme.pke.keyPairMaxFailProb pk sk))
    (fun q st aj => S.buj pk sk aa q st aj) (ag ⟨pk, aa, κ⟩)
    (not_not.mpr (Scheme.GoodCache.empty S.toScheme pk sk))
  rw [D5, WE, WY, WY]
  exact (ai _).trans (add_le_add le_rfl ah)
end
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
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
variable [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
theorem btQ [Fintype M] [Nonempty M]
    (A : dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (ab : ℕ)
    (af : JointBounded A ab) :
    S.Wt A true ≤ S.vF A true + (ab : ℝ≥0∞) *
      S.toScheme.pke.keyGen.expect
        (fun aa => ENNReal.ofReal (S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2)) := by
  rw [bvj]
  unfold Wt
  simp only [PMF.bind_const]
  refine (akG _ (fun aa : PK × SK => (ab : ℝ≥0∞) *
      ENNReal.ofReal (S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2)) fun aa =>
    O8 _ _ fun m =>
      O8 _ _ fun ag =>
      O8 _ _ fun r =>
      O8 _ _ fun κ =>
        S.btR A ab af aa.1 aa.2 m ag r κ).trans_eq ?_
  rw [ProbComp.expect, ← ENNReal.tsum_mul_left]
  congr 1
  exact tsum_congr fun aa => by ring
theorem bt5 [Fintype M] [Nonempty M]
    (A : dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (aa : ℕ)
    (ak : JointBounded A aa) (δ : ℝ) (av : S.toScheme.pke.DeltaCorrect δ) :
    (Game.advantage (S.zJ A false) (S.zJ A true) : ℝ) ≤
      2 * (S.vF A true).toReal + 2 * (aa : ℝ) * δ := by
  set E : ℝ≥0∞ := S.toScheme.pke.keyGen.expect
    (fun ah => ENNReal.ofReal (S.toScheme.pke.keyPairMaxFailProb ah.1 ah.2)) with an
  have al : E.toReal ≤ δ := by
    have ao : E = S.toScheme.pke.keyGen.expect
        (fun (pk, sk) => ENNReal.ofReal (S.toScheme.pke.keyPairMaxFailProb pk sk)) := by
      rw [an]
    rw [ao]
    exact av
  have ab : E ≠ ⊤ := S.toScheme.pke.keyGen_expect_maxFailProb_ne_top
  have af : S.vF A true ≠ ⊤ := PMF.apply_ne_top _ _
  have ar := (S.ajG A false).trans
    (S.ajG A true).symm
  have aq := Game.closeTo_iff_coe_advantage_le.mp ar
  have ag := S.btQ A aa ak
  have ai : (Game.advantage (S.zJ A false) (S.zJ A true) : ℝ≥0∞) ≤
      2 * (S.vF A true + (aa : ℝ≥0∞) * E) :=
    aq.trans (by rw [two_mul]; exact add_le_add ag ag)
  have au : 2 * (S.vF A true + (aa : ℝ≥0∞) * E) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.add_ne_top.mpr ⟨af, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ab⟩)
  have aj := ENNReal.toReal_mono au ai
  rw [ENNReal.coe_toReal, ENNReal.toReal_mul, ENNReal.toReal_add af
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ab), ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at aj
  have hq : (0 : ℝ) ≤ aa := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left al hq]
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
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
abbrev ako (x:JointInput JointPrefix M Salt):
 OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) R:=
 OracleComp.query (spec:=TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R)
  (.inl (.inl (.inl x)))
abbrev WJ (x:JointInput JointPrefix M Salt):
 OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) K:=
 OracleComp.query (spec:=TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R)
  (.inl (.inl (.inr x)))
abbrev Gq (c:Ciphertext CT Salt):
 OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) K:=
 OracleComp.query (spec:=TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R)
  (.inl (.inr c))
abbrev qJ (j:RejectionInput RejectPrefix Sigma CT Salt):
 OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) K:=
 OracleComp.query (spec:=TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (.inr j)
def vH (x:JointInput JointPrefix M Salt):
 OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (JointReply K R):=do
 let aa←ako x
 let ab←WJ x
 return ⟨ab,aa⟩
def Cs [DecidableEq CT] (pk:PK) (sk:SK) (c:Ciphertext CT Salt):
 OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (Option K):=
 match S.toScheme.pke.dec sk c.pke with
 |none=>some<$>Gq c
 |some aa=>do
  let ab←(vH (S.toScheme.jointInput pk aa c.salt):
   OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (JointReply K R))
  if S.toScheme.pke.encDet pk aa ab.coins=c.pke then return some ab.key
  else some<$>Gq c
def vG [DecidableEq CT] [DecidableEq (Ciphertext CT Salt)] (pk:PK) (sk:SK)
 (aa:Ciphertext CT Salt) (q:Query JointPrefix M Salt RejectPrefix Sigma CT):
 OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (Response K R q):=
 Query.dispatch vH qJ
  (S.Cs pk sk) aa q
open Classical in
noncomputable def Ct (pk:PK) (sk:SK) (x:JointInput JointPrefix M Salt):
 OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (JointReply K R):=do
 let aa←ako x
 let ab←if x=S.toScheme.jointInput pk x.message x.salt then
  if S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk x.message aa)=some x.message then
   Gq ⟨S.toScheme.pke.encDet pk x.message aa,x.salt⟩
  else WJ x
  else WJ x
 return ⟨ab,aa⟩
noncomputable def AT [DecidableEq (Ciphertext CT Salt)] (pk:PK) (sk:SK)
 (aa:Ciphertext CT Salt) (q:Query JointPrefix M Salt RejectPrefix Sigma CT):
 OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (Response K R q):=
 Query.dispatch (S.Ct pk sk) qJ (fun c=>some<$>Gq c) aa q
def el [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 (ab:List (JointInput JointPrefix M Salt×JointReply K R)→
  JointInput JointPrefix M Salt→Option K)
 (st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R):
 RandomOracle.Cache (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R):=
 RandomOracle.Cache.sum
  (RandomOracle.Cache.sum
   (RandomOracle.Cache.sum
    (RandomOracle.ofList (st.jointCache.map fun aa=>(aa.1,aa.2.coins)))
    (ab st.jointCache))
   (RandomOracle.ofList st.decapsCache))
  (RandomOracle.ofList st.rejectionCache)
def fa [DecidableEq (JointInput JointPrefix M Salt)]
 (l:List (JointInput JointPrefix M Salt×JointReply K R))
 (x:JointInput JointPrefix M Salt):Option K:=
 (l.lookup x).map JointReply.key
open Classical in
noncomputable def iG [DecidableEq (JointInput JointPrefix M Salt)] (pk:PK) (sk:SK)
 (l:List (JointInput JointPrefix M Salt×JointReply K R))
 (x:JointInput JointPrefix M Salt):Option K:=
 (l.lookup x).bind fun aa=>
  if x=S.toScheme.jointInput pk x.message x.salt then
   if S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk x.message aa.coins)=
    some x.message then none
   else some aa.key
  else some aa.key
theorem O5 [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 (aa:List (JointInput JointPrefix M Salt×JointReply K R)→
  JointInput JointPrefix M Salt→Option K)
 (j:RejectionInput RejectPrefix Sigma CT Salt)
 (st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R):
 (S.toScheme.rejection j st).map (fun z=>(z.1,el aa z.2))=
  (OracleComp.interpret (RandomOracle.answer S.tableDist) (qJ j)).run (el aa st):=by
 simp only [el,OracleComp.run_interpret_query]
 rw [RandomOracle.answer_sum_inr,←RandomOracle.memoize_map_ofList,PMF.map_comp]
 cases ab:st.rejectionCache.lookup j<;>
  simp only [Scheme.rejection,memoize,ab,PMF.map,pmf_norm]
theorem buq [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 (aa:List (JointInput JointPrefix M Salt×JointReply K R)→
  JointInput JointPrefix M Salt→Option K)
 (c:Ciphertext CT Salt)
 (st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R):
 (S.toScheme.decapsKey c st).map (fun z=>(z.1,el aa z.2))=
  (OracleComp.interpret (RandomOracle.answer S.tableDist) (Gq c)).run (el aa st):=by
 simp only [el,OracleComp.run_interpret_query]
 rw [RandomOracle.answer_sum_inl,RandomOracle.answer_sum_inr,PMF.map_comp,
  ←RandomOracle.memoize_map_ofList,PMF.map_comp]
 cases ab:st.decapsCache.lookup c<;>
  simp only [Scheme.decapsKey,memoize,ab,PMF.map,pmf_norm]
theorem WQ [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 (aa:List (JointInput JointPrefix M Salt×JointReply K R)→
  JointInput JointPrefix M Salt→Option K)
 (c:Ciphertext CT Salt)
 (st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R):
 ((some<$>S.toScheme.decapsKey c) st).map (fun z=>(z.1,el aa z.2))=
  (OracleComp.interpret (RandomOracle.answer S.tableDist) (some<$>Gq c)).run
   (el aa st):=by
 simpa only [StateT.map_apply,PMF.monad_map_eq_map,OracleComp.run_interpret_map,
  OracleComp.run_interpret_query,PMF.map_comp,Function.comp_def,Prod.map_apply,id_eq] using
  congrArg (PMF.map (Prod.map some id)) (S.buq aa c st)
theorem bvb [DecidableEq (JointInput JointPrefix M Salt)]
 (l:List (JointInput JointPrefix M Salt×JointReply K R))
 (x:JointInput JointPrefix M Salt) (r:JointReply K R):
 fa ((x,r)::l)=Function.update (fa l) x (some r.key):=by
 funext y
 by_cases h:y=x
 ·subst h;simp [fa]
 ·simp only [fa,Function.update_of_ne h,List.lookup_cons,beq_eq_false_iff_ne.mpr h]
theorem Go [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 (x:JointInput JointPrefix M Salt)
 (st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R):
 (S.lazyJoint x st).map (fun z=>(z.1,el fa z.2))=
  (OracleComp.interpret (RandomOracle.answer S.tableDist)
   (vH x:OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R)
    (JointReply K R))).run (el fa st):=by
 simp only [lazyJoint,el,vH,OracleComp.run_interpret_bind,
  OracleComp.run_interpret_query,OracleComp.run_interpret_pure]
 cases aa:st.jointCache.lookup x with
 |some af=>
  simp only [RandomOracle.answer,RandomOracle.Cache.sum_inl,RandomOracle.Cache.sum_inr,
   RandomOracle.ofList,List.lookup_map_snd,fa,aa,Option.map_some,pmf_norm]
 |none=>
  simp only [RandomOracle.answer,RandomOracle.Cache.sum_inl,
   RandomOracle.ofList,List.lookup_map_snd,aa,Option.map_none,pmf_norm]
  peel_binds coins
  rw [Function.update_of_ne (by simp)]
  simp only [RandomOracle.Cache.sum_inl,RandomOracle.Cache.sum_inr,fa,aa,
   Option.map_none,pmf_norm]
  change PMF.map _ (ProbComp.eval S.toScheme.sampleKey)=
   (ProbComp.eval S.toScheme.sampleKey).bind _
  rw [PMF.map]
  congr 1
  funext ab
  simp only [Function.comp_apply,List.map_cons,RandomOracle.ofList_cons,bvb]
  rw [RandomOracle.Cache.update_sum_inl,RandomOracle.Cache.update_sum_inl,
   RandomOracle.Cache.update_sum_inl,RandomOracle.Cache.update_sum_inl,
   RandomOracle.Cache.update_sum_inl,RandomOracle.Cache.update_sum_inr]
theorem but [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq CT] (pk:PK) (sk:SK) (c:Ciphertext CT Salt)
 (st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R):
 (S.decapsWith pk sk S.toScheme.decapsKey c st).map (fun z=>(z.1,el fa z.2))=
  (OracleComp.interpret (RandomOracle.answer S.tableDist) (S.Cs pk sk c)).run
   (el fa st):=by
 cases aa:S.toScheme.pke.dec sk c.pke with
 |none=>simpa only [decapsWith,Cs,aa] using S.WQ fa c st
 |some m=>
  simp only [decapsWith,Cs,aa,StateT.bind_apply,PMF.monad_bind_eq_bind,
   PMF.map_bind,OracleComp.run_interpret_bind,←S.Go,PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun z _=>?_
  split<;>rename_i ab
  ·simp only [ab,↓reduceIte,interp_norm,pmf_norm]
   exact PMF.pure_map (fun y=>(y.1,el fa y.2)) (some z.1.key,z.2)
  ·simpa only [ab,↓reduceIte,Function.comp_def] using S.WQ fa c z.2
theorem buF [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq CT] (pk:PK) (sk:SK) (aa:Ciphertext CT Salt)
 (q:Query JointPrefix M Salt RejectPrefix Sigma CT)
 (st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R):
 (S.OJ pk sk aa q st).map (fun z=>(z.1,el fa z.2))=
  (OracleComp.interpret (RandomOracle.answer S.tableDist) (S.vG pk sk aa q)).run
   (el fa st):=by
 rcases q with ab|ab|af
 ·exact S.Go ab st
 ·exact S.O5 fa ab st
 ·by_cases ag:af=aa
  ·simp [OJ,vG,Query.dispatch,ag,StateT.run_pure,StateT.pure_apply,
   PMF.monad_pure_eq_pure]
  ·simpa only [OJ,vG,Query.dispatch,ag,↓reduceIte] using
   S.but pk sk af st
def gU [DecidableEq (Ciphertext CT Salt)] (pk:PK) (sk:SK)
 (st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R):Prop:=
 ∀x aa,(x,aa)∈st.jointCache→
  x=S.toScheme.jointInput pk x.message x.salt→
  S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk x.message aa.coins)=some x.message→
  st.decapsCache.lookup ⟨S.toScheme.pke.encDet pk x.message aa.coins,x.salt⟩=
   some aa.key
theorem aj7 [DecidableEq (JointInput JointPrefix M Salt)] (pk:PK) (sk:SK)
 (l:List (JointInput JointPrefix M Salt×JointReply K R))
 (x:JointInput JointPrefix M Salt) (r:JointReply K R) (aa:l.lookup x=none)
 (ht:x=S.toScheme.jointInput pk x.message x.salt)
 (ab:S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk x.message r.coins)=some x.message):
 S.iG pk sk ((x,r)::l)=S.iG pk sk l:=by
 funext y
 by_cases h:y=x
 ·subst h
  simp only [iG,List.lookup_cons,beq_self_eq_true,Option.bind_some,aa,Option.bind_none]
  rw [ite_eq_left ht,ite_eq_left ab]
 ·simp only [iG,List.lookup_cons,beq_eq_false_iff_ne.mpr h]
theorem aj6 [DecidableEq (JointInput JointPrefix M Salt)] (pk:PK) (sk:SK)
 (l:List (JointInput JointPrefix M Salt×JointReply K R))
 (x:JointInput JointPrefix M Salt) (r:JointReply K R)
 (ab: ¬(x=S.toScheme.jointInput pk x.message x.salt∧
  S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk x.message r.coins)=some x.message)):
 S.iG pk sk ((x,r)::l)=Function.update (S.iG pk sk l) x (some r.key):=by
 funext y
 by_cases h:y=x
 ·subst h
  by_cases ht:y=S.toScheme.jointInput pk y.message y.salt
  ·have af:=fun aa=>ab ⟨ht,aa⟩
   simp only [iG,List.lookup_cons,beq_self_eq_true,Option.bind_some,
    Function.update_self]
   rw [ite_eq_left ht,ite_eq_right af]
  ·simp only [iG,List.lookup_cons,beq_self_eq_true,Option.bind_some,
   Function.update_self]
   rw [ite_eq_right ht]
 ·simp only [iG,Function.update_of_ne h,List.lookup_cons,beq_eq_false_iff_ne.mpr h]
theorem akr [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 (pk:PK) (sk:SK) (x:JointInput JointPrefix M Salt)
 (st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R)
 (hlinked:S.gU pk sk st):
 (S.toScheme.realJoint pk sk x st).map (fun z=>(z.1,el (S.iG pk sk) z.2))=
  (OracleComp.interpret (RandomOracle.answer S.tableDist) (S.Ct pk sk x)).run
   (el (S.iG pk sk) st):=by
 classical
 simp only [Scheme.realJoint,Scheme.cacheJoint,el,Ct,
  OracleComp.run_interpret_bind,OracleComp.run_interpret_query]
 cases hlookup:st.jointCache.lookup x with
 |some reply=>
  have hmem:(x,reply)∈st.jointCache:=by
   obtain ⟨_,_,htable,-⟩:=List.lookup_eq_some_iff.mp hlookup
   simp [htable]
  simp only [RandomOracle.answer,RandomOracle.Cache.sum_inl,
   RandomOracle.ofList,List.lookup_map_snd,hlookup,Option.map_some,pmf_norm]
  by_cases ht:x=S.toScheme.jointInput pk x.message x.salt
  ·by_cases hv:S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk x.message reply.coins)=
   some x.message
   ·rw [ite_eq_left ht,ite_eq_left hv]
    simp only [OracleComp.run_interpret_bind,OracleComp.run_interpret_query,
     OracleComp.run_interpret_pure,RandomOracle.answer,RandomOracle.Cache.sum_inl,
     RandomOracle.Cache.sum_inr,RandomOracle.ofList,hlinked x reply hmem ht hv,pmf_norm]
   ·rw [ite_eq_left ht,ite_eq_right hv]
    simp only [OracleComp.run_interpret_bind,OracleComp.run_interpret_query,
     OracleComp.run_interpret_pure,RandomOracle.answer,RandomOracle.Cache.sum_inl,
     RandomOracle.Cache.sum_inr,iG,hlookup,Option.bind_some,ite_eq_left ht,
     ite_eq_right hv,
     pmf_norm]
  ·rw [ite_eq_right ht]
   simp only [OracleComp.run_interpret_bind,OracleComp.run_interpret_query,
    OracleComp.run_interpret_pure,RandomOracle.answer,RandomOracle.Cache.sum_inl,
    RandomOracle.Cache.sum_inr,iG,hlookup,Option.bind_some,ite_eq_right ht,pmf_norm]
 |none=>
  have hcoins:RandomOracle.ofList
   (st.jointCache.map fun e=>(e.1,e.2.coins)) x=none:=by
   simp only [RandomOracle.ofList,List.lookup_map_snd,hlookup,Option.map_none]
  simp only [RandomOracle.answer,RandomOracle.Cache.sum_inl,hcoins,pmf_norm]
  peel_binds coins
  rw [RandomOracle.Cache.update_sum_inl,RandomOracle.Cache.update_sum_inl,
   RandomOracle.Cache.update_sum_inl]
  have hkey:S.iG pk sk st.jointCache x=none:=by simp [iG,hlookup]
  by_cases ht:x=S.toScheme.jointInput pk x.message x.salt
  ·by_cases hv:S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk x.message coins)=
   some x.message
   ·simp only [ite_eq_left ht,ite_eq_left hv]
    cases hld:st.decapsCache.lookup ⟨S.toScheme.pke.encDet pk x.message coins,x.salt⟩ with
    |some key=>
     simp only [OracleComp.run_interpret_bind,OracleComp.run_interpret_query,
      OracleComp.run_interpret_pure,RandomOracle.answer,RandomOracle.Cache.sum_inl,
      RandomOracle.Cache.sum_inr,RandomOracle.ofList,hld,pmf_norm]
     simp only [List.map_cons,RandomOracle.ofList_cons,
      S.aj7 pk sk _ x ⟨key,coins⟩ hlookup ht hv]
    |none=>
     have hld':RandomOracle.ofList st.decapsCache
      ⟨S.toScheme.pke.encDet pk x.message coins,x.salt⟩=none:=hld
     simp only [OracleComp.run_interpret_bind,OracleComp.run_interpret_query,
      OracleComp.run_interpret_pure,RandomOracle.answer,RandomOracle.Cache.sum_inl,
      RandomOracle.Cache.sum_inr,hld',pmf_norm,PMF.map_comp]
     change PMF.map _ (ProbComp.eval S.toScheme.sampleKey)=
      (ProbComp.eval S.toScheme.sampleKey).bind _
     rw [PMF.map]
     congr 1
     funext key
     simp only [Function.comp_apply,List.map_cons,RandomOracle.ofList_cons,
      S.aj7 pk sk _ x ⟨key,coins⟩ hlookup ht hv]
     rw [RandomOracle.Cache.update_sum_inl,RandomOracle.Cache.update_sum_inr]
   ·have hnv: ¬(x=S.toScheme.jointInput pk x.message x.salt∧
    S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk x.message coins)=some x.message):=
    fun h=>hv h.2
    simp only [ite_eq_left ht,ite_eq_right hv]
    simp only [OracleComp.run_interpret_bind,OracleComp.run_interpret_query,
     OracleComp.run_interpret_pure,RandomOracle.answer,RandomOracle.Cache.sum_inl,
     RandomOracle.Cache.sum_inr,hkey,pmf_norm,PMF.map_comp]
    change PMF.map _ (ProbComp.eval S.toScheme.sampleKey)=
     (ProbComp.eval S.toScheme.sampleKey).bind _
    rw [PMF.map]
    congr 1
    funext key
    simp only [Function.comp_apply,List.map_cons,RandomOracle.ofList_cons,
     S.aj6 pk sk _ x ⟨key,coins⟩ hnv]
    rw [RandomOracle.Cache.update_sum_inl,RandomOracle.Cache.update_sum_inl,
     RandomOracle.Cache.update_sum_inr]
  ·have hnv: ¬(x=S.toScheme.jointInput pk x.message x.salt∧
   S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk x.message coins)=some x.message):=
   fun h=>ht h.1
   simp only [ite_eq_right ht]
   simp only [OracleComp.run_interpret_bind,OracleComp.run_interpret_query,
    OracleComp.run_interpret_pure,RandomOracle.answer,RandomOracle.Cache.sum_inl,
    RandomOracle.Cache.sum_inr,hkey,pmf_norm,PMF.map_comp]
   change PMF.map _ (ProbComp.eval S.toScheme.sampleKey)=
    (ProbComp.eval S.toScheme.sampleKey).bind _
   rw [PMF.map]
   congr 1
   funext key
   simp only [Function.comp_apply,List.map_cons,RandomOracle.ofList_cons,
    S.aj6 pk sk _ x ⟨key,coins⟩ hnv]
   rw [RandomOracle.Cache.update_sum_inl,RandomOracle.Cache.update_sum_inl,
    RandomOracle.Cache.update_sum_inr]
theorem ajF
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix]
 [Fintype Sigma] [Fintype CT] [Finite K] [Finite R]
 [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 (ah:PK→SK→JointInput JointPrefix M Salt→
  StateT (CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) PMF (JointReply K R))
 (handler:PK→SK→Sigma→Ciphertext CT Salt→
  (q:Query JointPrefix M Salt RejectPrefix Sigma CT)→
   StateT (CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) PMF (Response K R q))
 (aa:PK→SK→CacheState JointPrefix M Salt RejectPrefix Sigma CT K R→
  RandomOracle.Cache (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R))
 (af:PK→SK→CacheState JointPrefix M Salt RejectPrefix Sigma CT K R→Prop)
 (ai:PK→SK→JointInput JointPrefix M Salt→
  OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (JointReply K R))
 (ag:PK→SK→Ciphertext CT Salt→(q:Query JointPrefix M Salt RejectPrefix Sigma CT)→
  OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (Response K R q))
 (ao: ∀pk sk,aa pk sk {}=fun _=>none)
 (al: ∀pk sk x,(ah pk sk x {}).map (fun z=>(z.1,aa pk sk z.2))=
  (OracleComp.interpret (RandomOracle.answer S.tableDist) (ai pk sk x)).run
   (aa pk sk {}))
 (an: ∀pk sk x z,z∈(ah pk sk x {}).support→af pk sk z.2)
 (aq: ∀pk sk σ c q st,af pk sk st→
  ∀a ak,(a,ak)∈(handler pk sk σ c q st).support→af pk sk ak)
 (hstep: ∀pk sk σ c q st,af pk sk st→
  (handler pk sk σ c q st).map (fun z=>(z.1,aa pk sk z.2))=
   (OracleComp.interpret (RandomOracle.answer S.tableDist) (ag pk sk c q)).run
    (aa pk sk st))
 (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (b:Bool):
 S.AP ah handler A b=
  (ProbComp.eval S.toScheme.pke.keyGen).bind fun keys=>
  (ProbComp.eval S.sampleSigma).bind fun _=>
  (ProbComp.eval S.sampleMsg).bind fun mStar=>
  (ProbComp.eval S.sampleSalt).bind fun saltStar=>
  (ProbComp.eval S.toScheme.sampleKey).bind fun kRand=>
  (PMF.pi S.tableDist).bind fun t=>
   OracleComp.interpret (fun q=>PMF.pure (t q))
    (do
     let r←ai keys.1 keys.2 (S.toScheme.jointInput keys.1 mStar saltStar)
     let ab:Ciphertext CT Salt:=
      ⟨S.toScheme.pke.encDet keys.1 mStar r.coins,saltStar⟩
     OracleComp.interpret (ag keys.1 keys.2 ab)
      (A ⟨keys.1,ab,if b then kRand else r.key⟩)):=by
 unfold AP
 peel_binds keys σ mStar saltStar
 rw [PMF.bind_comm]
 peel_binds kRand
 have aj:=RandomOracle.interpret_eq_lazy S.tableDist
  (do
   let r←ai keys.1 keys.2 (S.toScheme.jointInput keys.1 mStar saltStar)
   let ab:Ciphertext CT Salt:=
    ⟨S.toScheme.pke.encDet keys.1 mStar r.coins,saltStar⟩
   OracleComp.interpret (ag keys.1 keys.2 ab)
    (A ⟨keys.1,ab,if b then kRand else r.key⟩))
 simp only [PMF.monad_bind_eq_bind] at aj
 rw [aj,←ao keys.1 keys.2,OracleComp.run_interpret_bind,
  PMF.monad_bind_eq_bind,←al,PMF.bind_map,PMF.map_bind]
 refine PMF.bind_congr_on_support _ _ _ fun z au=>?_
 simp only [Function.comp_apply,OracleComp.interpret_interpret]
 have h:=OracleComp.run_interpret_map_state_of_invariant (handler keys.1 keys.2 σ _)
  (fun q=>OracleComp.interpret (RandomOracle.answer S.tableDist)
   (ag keys.1 keys.2 ⟨S.toScheme.pke.encDet keys.1 mStar z.1.coins,saltStar⟩ q))
  (aa keys.1 keys.2) (af keys.1 keys.2) (aq keys.1 keys.2 σ _)
  (fun q st ar=>hstep keys.1 keys.2 σ _ q st ar)
  (A ⟨keys.1,⟨S.toScheme.pke.encDet keys.1 mStar z.1.coins,saltStar⟩,
   if b then kRand else z.1.key⟩) z.2 (an _ _ _ z au)
 rw [←h,PMF.map_comp]
 rfl
theorem aj_ {α β:Type} [DecidableEq α]
 {l:List (α×β)} {k aa:α} {v af:β}
 (h:l.lookup k=some v) (ab:l.lookup aa=none):
 ((aa,af)::l).lookup k=some v:=by
 rw [List.lookup_cons_eq_ite,ite_eq_right (by rintro rfl;cases h.symm.trans ab)]
 exact h
theorem gU.ajr [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (Ciphertext CT Salt)] {pk:PK} {sk:SK} {x:JointInput JointPrefix M Salt}
 {st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 (ai:S.gU pk sk st)
 {z:JointReply K R×CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 (ak:z∈(S.toScheme.realJoint pk sk x st).support):S.gU pk sk z.2:=by
 classical
 rcases z with ⟨av,au⟩
 cases an:st.jointCache.lookup x with
 |some _=>supp_cases ak [Scheme.realJoint,Scheme.cacheJoint,an];exact ai
 |none=>
  supp_cases ak [Scheme.realJoint,Scheme.cacheJoint,an] with
   ⟨c,-,⟨ht,⟨ar,ak⟩|⟨aq,k,-,rfl,rfl⟩⟩|⟨ao,k,-,rfl,rfl⟩⟩
  ·cases al:st.decapsCache.lookup ⟨S.toScheme.pke.encDet pk x.message c,x.salt⟩<;>
   supp_cases ak [al]<;>intro af ah aj aa ab<;>
   rcases List.mem_cons.mp aj with ⟨rfl,rfl⟩|ag
   ·simp
   ·exact aj_ (ai af ah ag aa ab) al
   ·exact al
   ·exact ai af ah ag aa ab
  ·intro af ah aj aa ab
   rcases List.mem_cons.mp aj with ⟨rfl,rfl⟩|ag
   ·exact (aq ab).elim
   ·exact ai af ah ag aa ab
  ·intro af ah aj aa ab
   rcases List.mem_cons.mp aj with ⟨rfl,rfl⟩|ag
   ·exact (ao aa).elim
   ·exact ai af ah ag aa ab
theorem gU.btB [DecidableEq (Ciphertext CT Salt)] {pk:PK} {sk:SK}
 {c:Ciphertext CT Salt} {st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 (aa:S.gU pk sk st)
 {z:K×CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 (ag:z∈(S.toScheme.decapsKey c st).support):S.gU pk sk z.2:=by
 cases h:st.decapsCache.lookup c<;>supp_cases ag [Scheme.decapsKey,h]
 ·exact fun x ah ab ht af=>aj_ (aa x ah ab ht af) h
 ·exact aa
theorem gU.btC [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)]
 [DecidableEq (Ciphertext CT Salt)] {pk:PK} {sk:SK}
 {j:RejectionInput RejectPrefix Sigma CT Salt}
 {st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 (aa:S.gU pk sk st)
 {z:K×CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 (ab:z∈(S.toScheme.rejection j st).support):S.gU pk sk z.2:=by
 cases h:st.rejectionCache.lookup j<;>supp_cases ab [Scheme.rejection,h]<;>exact aa
theorem gU.btA [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 {pk:PK} {sk:SK} {af:Ciphertext CT Salt}
 {st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 (ab:S.gU pk sk st) (q:Query JointPrefix M Salt RejectPrefix Sigma CT)
 {z:Response K R q×CacheState JointPrefix M Salt RejectPrefix Sigma CT K R}
 (aa:z∈(S.fp pk sk af q st).support):S.gU pk sk z.2:=by
 rcases q with ah|ah|ai
 ·exact gU.ajr S ab aa
 ·exact gU.btC S ab aa
 ·supp_cases aa [fp,Query.dispatch,Scheme.stateT_ite_apply,StateT.pure_apply]
  with ⟨-,rfl⟩|⟨-,aa⟩
  ·exact ab
  ·supp_cases aa [Scheme.simDecaps,StateT.map_apply] with ⟨x,ag,rfl⟩
   exact gU.btB S ab ag
theorem bun [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 (pk:PK) (sk:SK) (aa:Ciphertext CT Salt)
 (q:Query JointPrefix M Salt RejectPrefix Sigma CT)
 (st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R)
 (ah:S.gU pk sk st):
 (S.fp pk sk aa q st).map (fun z=>(z.1,el (S.iG pk sk) z.2))=
  (OracleComp.interpret (RandomOracle.answer S.tableDist) (S.AT pk sk aa q)).run
   (el (S.iG pk sk) st):=by
 rcases q with ab|ab|af
 ·exact S.akr pk sk ab st ah
 ·exact S.O5 _ ab st
 ·by_cases ag:af=aa
  ·simp [fp,AT,Query.dispatch,ag,StateT.run_pure,StateT.pure_apply,
   PMF.monad_pure_eq_pure]
  ·simpa only [fp,AT,Query.dispatch,ag,↓reduceIte,Scheme.simDecaps] using
   S.WQ _ af st
theorem WM [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 (aa:List (JointInput JointPrefix M Salt×JointReply K R)→
  JointInput JointPrefix M Salt→Option K) (ab:aa []=fun _=>none):
 el aa ({}:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R)=
  fun _=>none:=by
 funext q
 rcases q with ((x|x)|c)|j
 ·rfl
 ·exact congrFun ab x
 ·rfl
 ·rfl
theorem ajN [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix]
 [Fintype Sigma] [Fintype CT] [Finite K] [Finite R]
 [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq CT] (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (b:Bool):
 S.OI A b=
  (ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
  (ProbComp.eval S.sampleSigma).bind fun _=>
  (ProbComp.eval S.sampleMsg).bind fun af=>
  (ProbComp.eval S.sampleSalt).bind fun ag=>
  (ProbComp.eval S.toScheme.sampleKey).bind fun ah=>
  (PMF.pi S.tableDist).bind fun t=>
   OracleComp.interpret (fun q=>PMF.pure (t q))
    (do
     let r←(vH (S.toScheme.jointInput aa.1 af ag):
      OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R)
       (JointReply K R))
     let ab:Ciphertext CT Salt:=
      ⟨S.toScheme.pke.encDet aa.1 af r.coins,ag⟩
     OracleComp.interpret (S.vG aa.1 aa.2 ab)
      (A ⟨aa.1,ab,if b then ah else r.key⟩)):=
 S.ajF _ _ (fun _ _=>el fa) (fun _ _ _=>True)
  (fun _ _ x=>vH x) (fun pk sk c q=>S.vG pk sk c q)
  (fun _ _=>WM fa rfl) (fun _ _ x=>S.Go x {})
  (fun _ _ _ _ _=>trivial) (fun _ _ _ _ _ _ _ _ _ _=>trivial)
  (fun pk sk _ c q st _=>S.buF pk sk c q st) A b
theorem bui [Fintype JointPrefix] [Fintype M] [Fintype Salt]
 [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [Finite K] [Finite R]
 [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (b:Bool):
 S.zJ A b=
  (ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
  (ProbComp.eval S.sampleSigma).bind fun _=>
  (ProbComp.eval S.sampleMsg).bind fun ah=>
  (ProbComp.eval S.sampleSalt).bind fun ai=>
  (ProbComp.eval S.toScheme.sampleKey).bind fun ao=>
  (PMF.pi S.tableDist).bind fun t=>
   OracleComp.interpret (fun q=>PMF.pure (t q))
    (do
     let r←S.Ct aa.1 aa.2 (S.toScheme.jointInput aa.1 ah ai)
     let af:Ciphertext CT Salt:=
      ⟨S.toScheme.pke.encDet aa.1 ah r.coins,ai⟩
     OracleComp.interpret (S.AT aa.1 aa.2 af)
      (A ⟨aa.1,af,if b then ao else r.key⟩)):=by
 have aj: ∀pk sk,S.iG pk sk ([]:List (JointInput JointPrefix M Salt×JointReply K R))=
  fun _=>none:=fun _ _=>rfl
 have ag: ∀pk sk,
  S.gU pk sk ({}:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R):=by
  intro pk sk x aq al;simp at al
 exact S.ajF _ _ (fun pk sk=>el (S.iG pk sk))
  (fun pk sk st=>S.gU pk sk st)
  (fun pk sk x=>S.Ct pk sk x) (fun pk sk c q=>S.AT pk sk c q)
  (fun pk sk=>WM _ (aj pk sk))
  (fun pk sk x=>S.akr pk sk x {} (ag pk sk))
  (fun pk sk _ z an=>gU.ajr S (ag pk sk) an)
  (fun _ _ _ _ q _ ab _ _ ak=>gU.btA S ab q ak)
  (fun pk sk _ c q st ab=>S.bun pk sk c q st ab) A b
open Classical in
noncomputable def readIndex [DecidableEq CT] (pk:PK) (sk:SK)
 (C:JointInput JointPrefix M Salt→R):
 JointInput JointPrefix M Salt⊕Ciphertext CT Salt→
  JointInput JointPrefix M Salt⊕Ciphertext CT Salt
 | .inl x=>
  if x=S.toScheme.jointInput pk x.message x.salt∧
   S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk x.message (C x))=some x.message then
   .inr ⟨S.toScheme.pke.encDet pk x.message (C x),x.salt⟩
  else .inl x
 | .inr c=>
  match S.toScheme.pke.dec sk c.pke with
  |some m=>
   if S.toScheme.pke.encDet pk m (C (S.toScheme.jointInput pk m c.salt))=c.pke then
    .inl (S.toScheme.jointInput pk m c.salt)
   else .inr c
  |none=> .inr c
section
variable [DecidableEq CT] (pk:PK) (sk:SK) (C:JointInput JointPrefix M Salt→R)
theorem WK (x:JointInput JointPrefix M Salt)
 (h:x=S.toScheme.jointInput pk x.message x.salt∧
  S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk x.message (C x))=some x.message):
 S.readIndex pk sk C (.inl x)= .inr ⟨S.toScheme.pke.encDet pk x.message (C x),x.salt⟩:=by
 simp only [readIndex];rw [ite_eq_left h]
theorem JG (x:JointInput JointPrefix M Salt)
 (h: ¬(x=S.toScheme.jointInput pk x.message x.salt∧
  S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk x.message (C x))=some x.message)):
 S.readIndex pk sk C (.inl x)= .inl x:=by
 simp only [readIndex];rw [ite_eq_right h]
theorem O1 (c:Ciphertext CT Salt) (m:M)
 (aa:S.toScheme.pke.dec sk c.pke=some m)
 (ab:S.toScheme.pke.encDet pk m (C (S.toScheme.jointInput pk m c.salt))=c.pke):
 S.readIndex pk sk C (.inr c)= .inl (S.toScheme.jointInput pk m c.salt):=by
 simp only [readIndex,aa,ab,↓reduceIte]
theorem O3 (c:Ciphertext CT Salt)
 (aa:S.toScheme.pke.dec sk c.pke=none):
 S.readIndex pk sk C (.inr c)= .inr c:=by
 simp only [readIndex,aa]
theorem O2 (c:Ciphertext CT Salt) (m:M)
 (aa:S.toScheme.pke.dec sk c.pke=some m)
 (ab:S.toScheme.pke.encDet pk m (C (S.toScheme.jointInput pk m c.salt))≠c.pke):
 S.readIndex pk sk C (.inr c)= .inr c:=by
 simp only [readIndex,aa,ab,↓reduceIte]
theorem bvC (i:JointInput JointPrefix M Salt⊕Ciphertext CT Salt):
 S.readIndex pk sk C (S.readIndex pk sk C i)=i:=by
 rcases i with x|c
 ·by_cases h:x=S.toScheme.jointInput pk x.message x.salt∧
  S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk x.message (C x))=some x.message
  ·rw [S.WK pk sk C x h]
   have af:S.toScheme.jointInput pk x.message x.salt=x:=h.1.symm
   rw [S.O1 pk sk C _ x.message h.2 (by simp only [af]),af]
  ·rw [S.JG pk sk C x h,S.JG pk sk C x h]
 ·cases ab:S.toScheme.pke.dec sk c.pke with
  |none=>rw [S.O3 pk sk C c ab,S.O3 pk sk C c ab]
  |some m=>
   by_cases aa:S.toScheme.pke.encDet pk m (C (S.toScheme.jointInput pk m c.salt))=c.pke
   ·rw [S.O1 pk sk C c m ab aa,
    S.WK pk sk C _ ⟨rfl,by
     simp only [Scheme.jointInput] at aa⊢;rw [aa,ab]⟩]
    simp only [Scheme.jointInput] at aa⊢
    rw [aa]
   ·rw [S.O2 pk sk C c m ab aa,S.O2 pk sk C c m ab aa]
theorem akq:Function.Injective (S.readIndex pk sk C):=
 Function.LeftInverse.injective (S.bvC pk sk C)
end
section
variable [DecidableEq (Ciphertext CT Salt)] [DecidableEq CT] (pk:PK) (sk:SK)
 (C:JointInput JointPrefix M Salt→R)
 (f:JointInput JointPrefix M Salt⊕Ciphertext CT Salt→K)
 (J:RejectionInput RejectPrefix Sigma CT Salt→K)
abbrev WR:(q:TableIdx JointPrefix M Salt RejectPrefix Sigma CT)→
 TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R q:=
 mkTable C (fun x=>f (.inl x)) (fun c=>f (.inr c)) J
noncomputable abbrev WT:(q:TableIdx JointPrefix M Salt RejectPrefix Sigma CT)→
 TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R q:=
 mkTable C (fun x=>f (S.readIndex pk sk C (.inl x))) (fun c=>f (S.readIndex pk sk C (.inr c)))
  J
omit [DecidableEq (Ciphertext CT Salt)] [DecidableEq CT] in
theorem WD (x:JointInput JointPrefix M Salt):
 OracleComp.interpret (fun q=>PMF.pure (WR C f J q))
  (vH x:OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R)
   (JointReply K R))=
  PMF.pure ⟨f (.inl x),C x⟩:=by
 simp only [vH,OracleComp.interpret_bind,OracleComp.interpret_query,
  OracleComp.interpret_pure,PMF.monad_bind_eq_bind,PMF.monad_pure_eq_pure,PMF.pure_bind,
  mkTable]
omit [DecidableEq (Ciphertext CT Salt)] in
theorem ajZ (x:JointInput JointPrefix M Salt):
 OracleComp.interpret (fun q=>PMF.pure (S.WT pk sk C f J q)) (S.Ct pk sk x)=
  PMF.pure ⟨f (.inl x),C x⟩:=by
 classical
 simp only [Ct,OracleComp.interpret_bind,OracleComp.interpret_query,
  PMF.monad_bind_eq_bind,PMF.pure_bind,
  mkTable]
 by_cases ht:x=S.toScheme.jointInput pk x.message x.salt
 ·by_cases aa:S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk x.message (C x))=
  some x.message
  ·rw [ite_eq_left ht,ite_eq_left aa]
   simp only [OracleComp.interpret_bind,OracleComp.interpret_query,OracleComp.interpret_pure,
    PMF.monad_bind_eq_bind,PMF.monad_pure_eq_pure,PMF.pure_bind,mkTable]
   have ab:S.toScheme.jointInput pk x.message x.salt=x:=ht.symm
   rw [S.O1 pk sk C _ x.message aa (by simp only [ab]),ab]
  ·rw [ite_eq_left ht,ite_eq_right aa]
   simp only [OracleComp.interpret_bind,OracleComp.interpret_query,OracleComp.interpret_pure,
    PMF.monad_bind_eq_bind,PMF.monad_pure_eq_pure,PMF.pure_bind,mkTable]
   rw [S.JG pk sk C x (fun h=>aa h.2)]
 ·rw [ite_eq_right ht]
  simp only [OracleComp.interpret_bind,OracleComp.interpret_query,OracleComp.interpret_pure,
   PMF.monad_bind_eq_bind,PMF.monad_pure_eq_pure,PMF.pure_bind,mkTable]
  rw [S.JG pk sk C x (fun h=>ht h.1)]
theorem bu7 (af:Ciphertext CT Salt)
 (q:Query JointPrefix M Salt RejectPrefix Sigma CT):
 OracleComp.interpret (fun q=>PMF.pure (WR C f J q)) (S.vG pk sk af q)=
  OracleComp.interpret (fun q=>PMF.pure (S.WT pk sk C f J q))
   (S.AT pk sk af q):=by
 rcases q with x|j|c
 ·exact (WD C f J x).trans (S.ajZ pk sk C f J x).symm
 ·rfl
 ·by_cases ag:c=af
  ·simp [vG,AT,Query.dispatch,ag]
  ·simp only [vG,AT,Query.dispatch,ag,↓reduceIte]
   cases aa:S.toScheme.pke.dec sk c.pke with
   |none=>
    simp only [Cs,aa,OracleComp.interpret_map,OracleComp.interpret_query,mkTable,
     S.O3 pk sk C c aa]
   |some m=>
    simp only [Cs,aa,OracleComp.interpret_bind,WD,
     PMF.monad_bind_eq_bind,PMF.pure_bind,OracleComp.interpret_map,
     OracleComp.interpret_query,mkTable]
    by_cases ab:S.toScheme.pke.encDet pk m (C (S.toScheme.jointInput pk m c.salt))=c.pke
    ·rw [ite_eq_left ab,S.O1 pk sk C c m aa ab]
     simp only [OracleComp.interpret_pure,PMF.monad_pure_eq_pure,PMF.monad_map_eq_map,
      PMF.pure_map]
    ·rw [ite_eq_right ab,S.O2 pk sk C c m aa ab]
     simp only [OracleComp.interpret_map,OracleComp.interpret_query,mkTable]
end
theorem zN [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix]
 [Fintype Sigma] [Fintype CT] [Finite K] [Finite R] {β:Type}
 (F:((q:TableIdx JointPrefix M Salt RejectPrefix Sigma CT)→
  TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R q)→PMF β):
 (PMF.pi S.tableDist).bind F=
  (PMF.pi fun _:JointInput JointPrefix M Salt=>
   ProbComp.eval S.toScheme.pke.sampleCoins).bind fun C=>
  (PMF.pi fun _:JointInput JointPrefix M Salt=>ProbComp.eval S.toScheme.sampleKey).bind
   fun ab=>
  (PMF.pi fun _:Ciphertext CT Salt=>ProbComp.eval S.toScheme.sampleKey).bind fun aa=>
  (PMF.pi fun _:RejectionInput RejectPrefix Sigma CT Salt=>
   ProbComp.eval S.toScheme.sampleKey).bind fun J=>
   F (mkTable C ab aa J):=by
 have af:F=fun t=>F (mkTable (fun x=>t (.inl (.inl (.inl x))))
  (fun x=>t (.inl (.inl (.inr x)))) (fun c=>t (.inl (.inr c))) (fun j=>t (.inr j))):=
  funext fun t=>congrArg F (funext fun q=>by rcases q with ((x|x)|c)|j<;>rfl)
 rw [af]
 refine (PMF.bind_pi_sum S.tableDist (fun a J=>F (mkTable (fun x=>a (.inl (.inl x)))
  (fun x=>a (.inl (.inr x))) (fun c=>a (.inr c)) J))).trans ?_
 refine (PMF.bind_pi_sum (fun i=>S.tableDist (.inl i)) (fun a aa=>
  (PMF.pi fun j=>S.tableDist (.inr j)).bind fun J=>
   F (mkTable (fun x=>a (.inl x)) (fun x=>a (.inr x)) aa J))).trans ?_
 exact PMF.bind_pi_sum (fun i=>S.tableDist (.inl (.inl i))) (fun C ab=>
  (PMF.pi fun c=>S.tableDist (.inl (.inr c))).bind fun aa=>
   (PMF.pi fun j=>S.tableDist (.inr j)).bind fun J=>F (mkTable C ab aa J))
theorem buu [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix]
 [Fintype Sigma] [Fintype CT] [Finite K] [Finite R]
 [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq CT] (pk:PK) (sk:SK) (ab:JointInput JointPrefix M Salt)
 (aa:R→Ciphertext CT Salt)
 (B:JointReply K R→OracleComp (Response (JointPrefix:=JointPrefix) (M:=M)
  (Salt:=Salt) (RejectPrefix:=RejectPrefix) (Sigma:=Sigma) (CT:=CT) K R) Bool):
 ((PMF.pi S.tableDist).bind fun t=>
  OracleComp.interpret (fun q=>PMF.pure (t q))
   (do
    let r←(vH ab:
     OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R)
      (JointReply K R))
    OracleComp.interpret (S.vG pk sk (aa r.coins)) (B r)))=
  (PMF.pi S.tableDist).bind fun t=>
   OracleComp.interpret (fun q=>PMF.pure (t q))
    (do
     let r←S.Ct pk sk ab
     OracleComp.interpret (S.AT pk sk (aa r.coins)) (B r)):=by
 rw [S.zN,S.zN]
 congr 1
 funext C
 have af: ∀(G:(JointInput JointPrefix M Salt→K)→(Ciphertext CT Salt→K)→PMF Bool),
  ((PMF.pi fun _:JointInput JointPrefix M Salt=>ProbComp.eval S.toScheme.sampleKey).bind
   fun ag=>(PMF.pi fun _:Ciphertext CT Salt=>
    ProbComp.eval S.toScheme.sampleKey).bind fun ah=>G ag ah)=
  (PMF.pi fun _:JointInput JointPrefix M Salt⊕Ciphertext CT Salt=>
   ProbComp.eval S.toScheme.sampleKey).bind fun f=>
    G (fun x=>f (.inl x)) (fun c=>f (.inr c)):=
  fun G=>(PMF.bind_pi_sum (fun _=>ProbComp.eval S.toScheme.sampleKey) G).symm
 rw [af,af]
 have ai:(PMF.pi fun _:JointInput JointPrefix M Salt⊕Ciphertext CT Salt=>
  ProbComp.eval S.toScheme.sampleKey).map (fun a k=>a (S.readIndex pk sk C k))=
  PMF.pi fun _:JointInput JointPrefix M Salt⊕Ciphertext CT Salt=>
   ProbComp.eval S.toScheme.sampleKey:=
  PMF.pi_map_comp_injective _ (S.akq pk sk C)
 conv_rhs=>rw [←ai,PMF.bind_map]
 congr 1
 funext f
 congr 1
 funext J
 change OracleComp.interpret (fun q=>PMF.pure (WR C f J q)) _=
  OracleComp.interpret (fun q=>PMF.pure (S.WT pk sk C f J q)) _
 rw [OracleComp.interpret_bind,OracleComp.interpret_bind,WD,
  S.ajZ]
 simp only [PMF.monad_bind_eq_bind,PMF.pure_bind,OracleComp.interpret_interpret]
 congr 1
 funext q
 exact S.bu7 pk sk C f J _ q
theorem ajK [Finite JointPrefix] [Fintype M] [Finite Salt] [Finite RejectPrefix]
 [Finite Sigma] [Finite CT] [Finite K] [Finite R]
 [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq CT]:S.btz:=by
 intro A b
 let _:Fintype JointPrefix:=Fintype.ofFinite JointPrefix
 let _:Fintype Salt:=Fintype.ofFinite Salt
 let _:Fintype RejectPrefix:=Fintype.ofFinite RejectPrefix
 let _:Fintype Sigma:=Fintype.ofFinite Sigma
 let _:Fintype CT:=Fintype.ofFinite CT
 rw [S.ajN,S.bui]
 peel_binds keys σ mStar saltStar kRand
 exact S.buu keys.1 keys.2 _ (fun r=>⟨S.toScheme.pke.encDet keys.1 mStar r,saltStar⟩)
  (fun r=>A ⟨keys.1,⟨S.toScheme.pke.encDet keys.1 mStar r.coins,saltStar⟩,
   if b then kRand else r.key⟩)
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
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
variable [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
def Oz [DecidableEq CT]:Prop:=
 ∀(A:RandomizedAdversary PK JointPrefix M Salt RejectPrefix Sigma CT K R) (e:ℝ),0≤e→
  (∀ω,(Game.advantage (S.gX (A.run ω) false) (S.gX (A.run ω) true):
   ℝ)≤e+2*(S.vF (A.run ω) true).toReal)→
   (S.OR A:ℝ)≤
    e+2*(((ProbComp.eval A.coins).bind fun ω=>S.vF (A.run ω)) true).toReal
def OD [Fintype M]:Prop:=
 ∀(aa:ℝ),(∀m,(ProbComp.eval S.sampleMsg m).toReal≤aa)→
 ∀(A:RandomizedAdversary PK JointPrefix M Salt RejectPrefix Sigma CT K R) (ab:ℕ),
  (∀ω,JointBounded (A.run ω) ab)→
   (((ProbComp.eval A.coins).bind fun ω=>S.vF (A.run ω)) true).toReal≤
    (S.toScheme.pke.cpaAdvantage (S.owCpaReduction A):ℝ)+ab*aa
variable [DecidableEq CT]
theorem ake {α:Type} (c:ProbComp α) {p:ℝ}
 (aa: ∀a,(ProbComp.eval c a).toReal≤p):0≤p:=by
 obtain ⟨a,-⟩:=(ProbComp.eval c).support_nonempty
 exact le_trans ENNReal.toReal_nonneg (aa a)
omit [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq CT] in
theorem bvf [Fintype M] [Nonempty M] {δ:ℝ}
 (aa:S.toScheme.pke.DeltaCorrect δ):0≤δ:=
 le_trans ENNReal.toReal_nonneg aa
theorem bu2 [Finite JointPrefix] [Fintype M] [Nonempty M] [Finite Salt]
 [Finite RejectPrefix] [Finite Sigma] [Finite CT] [Finite K] [Finite R]
 (aj:S.OA) (ao:S.Oz) (aq:S.OD)
 (A:RandomizedAdversary PK JointPrefix M Salt RejectPrefix Sigma CT K R) {aa ab:ℕ}
 (al: ∀ω,JointBounded (A.run ω) aa) (ak: ∀ω,RejectionBounded (A.run ω) ab)
 {p ag δ:ℝ} (af: ∀s,(ProbComp.eval S.sampleSigma s).toReal≤p)
 (au: ∀m,(ProbComp.eval S.sampleMsg m).toReal≤ag)
 (an:S.toScheme.pke.DeltaCorrect δ):
 (S.OR A:ℝ)≤
  2*(S.toScheme.pke.cpaAdvantage (S.owCpaReduction A):ℝ)+2*ab*p+2*aa*ag+
   2*aa*δ:=by
 have ax:=ake S.sampleSigma af
 have ay:=S.bvf an
 have ar: ∀ω,(Game.advantage (S.gX (A.run ω) false)
  (S.gX (A.run ω) true):ℝ)≤
   (2*(ab*p)+2*(aa:ℝ)*δ)+2*(S.vF (A.run ω) true).toReal:=
  fun ω=>by
   have ah:=aj p af (A.run ω) ab (ak ω) false
   have ai:=aj p af (A.run ω) ab (ak ω) true
   rw [S.ajK (A.run ω) false] at ah
   rw [S.ajK (A.run ω) true] at ai
   have:=Game.advantage_four_le (S.gX (A.run ω)) (S.zJ (A.run ω)) ah
    (S.bt5 (A.run ω) aa (al ω) δ an) ai
   linarith
 have av:=ao A _ (by positivity) ar
 have aw:=aq ag au A aa al
 linarith
noncomputable def Co
 (A:RandomizedAdversary PK JointPrefix M Salt RejectPrefix Sigma CT K R):PMF Bool:=
 (_root_.Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b=>
  ((ProbComp.eval A.coins).bind fun ω=>S.gX (A.run ω) b).map (· ==b)
theorem bu1
 (A:RandomizedAdversary PK JointPrefix M Salt RejectPrefix Sigma CT K R):
 S.OR A=2*Game.guessingAdvantage (S.Co A):=
 Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq fun b=>
  (ProbComp.eval A.coins).bind fun ω=>S.gX (A.run ω) b
theorem bu3 [Finite JointPrefix] [Fintype M] [Nonempty M] [Finite Salt]
    [Finite RejectPrefix] [Finite Sigma] [Finite CT] [Finite K] [Finite R]
    (ah : S.OA) (ag : S.Oz) (aj : S.OD)
    (A : RandomizedAdversary PK JointPrefix M Salt RejectPrefix Sigma CT K R) {aa af : ℕ}
    (ak : ∀ ω, JointBounded (A.run ω) aa) (ai : ∀ ω, RejectionBounded (A.run ω) af)
    {p ab δ : ℝ} (al : ∀ s, (ProbComp.eval S.sampleSigma s).toReal ≤ p)
    (an : ∀ m, (ProbComp.eval S.sampleMsg m).toReal ≤ ab)
    (aq : S.toScheme.pke.DeltaCorrect δ) :
    |((S.Co A) true).toReal - 1 / 2| ≤
      (S.toScheme.pke.cpaAdvantage (S.owCpaReduction A) : ℝ) + af * p + aa * ab + aa * δ := by
  have h := S.bu2 ah ag aj A ak ai al an aq
  rw [S.bu1, NNReal.coe_mul, NNReal.coe_ofNat,
    Game.coe_guessingAdvantage] at h
  have ao : ((Game.succProbability (S.Co A) : ℝ≥0) : ℝ) =
      ((S.Co A) true).toReal := Game.coe_succProbability _
  rw [ao] at h
  linarith
theorem bu4 [Finite JointPrefix] [Fintype M] [Nonempty M] [Finite Salt]
 [Finite RejectPrefix] [Fintype Sigma] [Nonempty Sigma] [Finite CT] [Finite K] [Finite R]
 (ag:S.OA) (af:S.Oz) (ai:S.OD)
 (aq:ProbComp.eval S.sampleSigma=_root_.Cslib.Probability.PMF.uniformOfFintype Sigma)
 (ak:ProbComp.eval S.sampleMsg=_root_.Cslib.Probability.PMF.uniformOfFintype M)
 (A:RandomizedAdversary PK JointPrefix M Salt RejectPrefix Sigma CT K R) {aa ab:ℕ}
 (aj: ∀ω,JointBounded (A.run ω) aa) (ah: ∀ω,RejectionBounded (A.run ω) ab)
 {δ:ℝ} (ao:S.toScheme.pke.DeltaCorrect δ):
 |((S.Co A) true).toReal-1/2| ≤
  (S.toScheme.pke.cpaAdvantage (S.owCpaReduction A):ℝ)+
   ab/Fintype.card Sigma+aa/Fintype.card M+aa*δ:=by
 have al: ∀s,(ProbComp.eval S.sampleSigma s).toReal≤1/Fintype.card Sigma:=fun s=>by
  simp [aq,_root_.Cslib.Probability.PMF.uniformOfFintype_apply]
 have an: ∀m,(ProbComp.eval S.sampleMsg m).toReal≤1/Fintype.card M:=fun m=>by
  simp [ak,_root_.Cslib.Probability.PMF.uniformOfFintype_apply]
 have h:=S.bu3 ag af ai A aj ah al an ao
 simpa only [mul_one_div] using h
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
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
variable [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
theorem bua [DecidableEq CT] : S.Oz := by
  intro A e ag h
  set aa : A.Coins → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal e + 2 * S.vF (A.run ω) true with ab
  have af : CloseTo ((ProbComp.eval A.coins).bind fun ω => S.gX (A.run ω) false)
      ((ProbComp.eval A.coins).bind fun ω => S.gX (A.run ω) true)
      (∑' ω, ProbComp.eval A.coins ω * aa ω) := by
    refine CloseTo.bind_right_tsum _ fun ω _ => Game.closeTo_iff_coe_advantage_le.mpr ?_
    calc (Game.advantage (S.gX (A.run ω) false)
          (S.gX (A.run ω) true) : ℝ≥0∞)
        = ENNReal.ofReal (Game.advantage (S.gX (A.run ω) false)
            (S.gX (A.run ω) true) : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (e + 2 * (S.vF (A.run ω) true).toReal) :=
          ENNReal.ofReal_le_ofReal (h ω)
      _ = aa ω := by
        rw [ab, ENNReal.ofReal_add ag (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ENNReal.ofReal_ofNat]
  have ah : ∑' ω, ProbComp.eval A.coins ω * aa ω =
      ENNReal.ofReal e +
        2 * ((ProbComp.eval A.coins).bind fun ω => S.vF (A.run ω)) true := by
    simp only [ab, mul_add, mul_left_comm _ (2 : ℝ≥0∞), tsum_add,
      ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, PMF.tsum_coe, one_mul, PMF.bind_apply]
  unfold OR
  ennreal_to_real using ah ▸ Game.closeTo_iff_coe_advantage_le.mp af
end JointKEM
end Gamgee.SaltedFO
end
end
section
@[expose] public section
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability
open scoped Cslib ENNReal NNReal
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
theorem akK {ι σ α:Type} {spec:ι→Type}
 (h:(q:ι)→PMF (spec q)) (af:ι→σ→σ) (aa:OracleComp spec α) (st:σ):
 ((OracleComp.interpret (m:=StateT σ PMF) (fun q st=>(h q).map (·,af q st))
  aa).run st).map Prod.fst=OracleComp.interpret h aa:=by
 rw [←OracleComp.runWith_eq_run_interpret,←OracleComp.evalWith_eq_interpret]
 induction aa using OracleComp.induction generalizing st with
 |pure a=>simp
 |query_bind q cont ab=>
  rw [OracleComp.runWith_freeMBind,OracleComp.runWith_query]
  simp only [OracleComp.evalWith_freeMBind,OracleComp.evalWith_query,PMF.map_bind,
   PMF.bind_map,Function.comp_def]
  exact congrArg _ (funext fun a=>ab a _)
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
def Gp [DecidableEq CT] (pk:PK) (sk:SK) (σ:Sigma) (c:Ciphertext CT Salt):
 OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (Option K):=
 match S.toScheme.pke.dec sk c.pke with
 |none=>some<$>qJ ⟨S.toScheme.rejectionPrefix pk,σ,c⟩
 |some aa=>do
  let ab←(vH (S.toScheme.jointInput pk aa c.salt):
   OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (JointReply K R))
  if S.toScheme.pke.encDet pk aa ab.coins=c.pke then return some ab.key
  else some<$>qJ ⟨S.toScheme.rejectionPrefix pk,σ,c⟩
def yH [DecidableEq CT] [DecidableEq (Ciphertext CT Salt)] (pk:PK) (sk:SK) (σ:Sigma)
 (aa:Ciphertext CT Salt) (q:Query JointPrefix M Salt RejectPrefix Sigma CT):
 OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (Response K R q):=
 Query.dispatch vH qJ (S.Gp pk sk σ) aa q
theorem akz [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 (aa:List (JointInput JointPrefix M Salt×JointReply K R)→
  JointInput JointPrefix M Salt→Option K)
 (j:RejectionInput RejectPrefix Sigma CT Salt)
 (st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R):
 ((some<$>S.toScheme.rejection j) st).map (fun z=>(z.1,el aa z.2))=
  (OracleComp.interpret (RandomOracle.answer S.tableDist) (some<$>qJ j)).run
   (el aa st):=by
 simpa only [StateT.map_apply,PMF.monad_map_eq_map,OracleComp.run_interpret_map,
  OracleComp.run_interpret_query,PMF.map_comp,Function.comp_def,Prod.map_apply,id_eq] using
  congrArg (PMF.map (Prod.map some id)) (S.O5 aa j st)
theorem bus [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq CT] (pk:PK) (sk:SK) (σ:Sigma) (c:Ciphertext CT Salt)
 (st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R):
 (S.decapsWith pk sk (fun c=>S.toScheme.rejection ⟨S.toScheme.rejectionPrefix pk,σ,c⟩) c
  st).map (fun z=>(z.1,el fa z.2))=
  (OracleComp.interpret (RandomOracle.answer S.tableDist) (S.Gp pk sk σ c)).run
   (el fa st):=by
 cases aa:S.toScheme.pke.dec sk c.pke with
 |none=>simpa only [decapsWith,Gp,aa] using S.akz fa _ st
 |some m=>
  simp only [decapsWith,Gp,aa,StateT.bind_apply,PMF.monad_bind_eq_bind,
   PMF.map_bind,OracleComp.run_interpret_bind,←S.Go,PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun z _=>?_
  split<;>rename_i ab
  ·simp only [ab,↓reduceIte,interp_norm,pmf_norm]
   exact PMF.pure_map (fun y=>(y.1,el fa y.2)) (some z.1.key,z.2)
  ·simpa only [ab,↓reduceIte,Function.comp_def] using S.akz fa _ z.2
theorem bvH [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq CT] (pk:PK) (sk:SK) (σ:Sigma) (aa:Ciphertext CT Salt)
 (q:Query JointPrefix M Salt RejectPrefix Sigma CT)
 (st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R):
 (S.romHandler pk sk σ aa q st).map (fun z=>(z.1,el fa z.2))=
  (OracleComp.interpret (RandomOracle.answer S.tableDist) (S.yH pk sk σ aa q)).run
   (el fa st):=by
 rcases q with ab|ab|af
 ·exact S.Go ab st
 ·exact S.O5 fa ab st
 ·by_cases ag:af=aa
  ·simp [romHandler,yH,Query.dispatch,ag,StateT.run_pure,StateT.pure_apply,
   PMF.monad_pure_eq_pure]
  ·simpa only [romHandler,yH,Query.dispatch,ag,↓reduceIte] using
   S.bus pk sk σ af st
theorem bt0
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix]
 [Fintype Sigma] [Fintype CT] [Finite K] [Finite R]
 [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 (ah:PK→SK→JointInput JointPrefix M Salt→
  StateT (CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) PMF (JointReply K R))
 (handler:PK→SK→Sigma→Ciphertext CT Salt→
  (q:Query JointPrefix M Salt RejectPrefix Sigma CT)→
   StateT (CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) PMF (Response K R q))
 (aa:PK→SK→CacheState JointPrefix M Salt RejectPrefix Sigma CT K R→
  RandomOracle.Cache (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R))
 (af:PK→SK→CacheState JointPrefix M Salt RejectPrefix Sigma CT K R→Prop)
 (ai:PK→SK→JointInput JointPrefix M Salt→
  OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (JointReply K R))
 (ag:PK→SK→Sigma→Ciphertext CT Salt→
  (q:Query JointPrefix M Salt RejectPrefix Sigma CT)→
  OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R) (Response K R q))
 (ao: ∀pk sk,aa pk sk {}=fun _=>none)
 (al: ∀pk sk x,(ah pk sk x {}).map (fun z=>(z.1,aa pk sk z.2))=
  (OracleComp.interpret (RandomOracle.answer S.tableDist) (ai pk sk x)).run
   (aa pk sk {}))
 (an: ∀pk sk x z,z∈(ah pk sk x {}).support→af pk sk z.2)
 (aq: ∀pk sk σ c q st,af pk sk st→
  ∀a ak,(a,ak)∈(handler pk sk σ c q st).support→af pk sk ak)
 (hstep: ∀pk sk σ c q st,af pk sk st→
  (handler pk sk σ c q st).map (fun z=>(z.1,aa pk sk z.2))=
   (OracleComp.interpret (RandomOracle.answer S.tableDist) (ag pk sk σ c q)).run
    (aa pk sk st))
 (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (b:Bool):
 S.AP ah handler A b=
  (ProbComp.eval S.toScheme.pke.keyGen).bind fun keys=>
  (ProbComp.eval S.sampleSigma).bind fun σ=>
  (ProbComp.eval S.sampleMsg).bind fun mStar=>
  (ProbComp.eval S.sampleSalt).bind fun saltStar=>
  (ProbComp.eval S.toScheme.sampleKey).bind fun kRand=>
  (PMF.pi S.tableDist).bind fun t=>
   OracleComp.interpret (fun q=>PMF.pure (t q))
    (do
     let r←ai keys.1 keys.2 (S.toScheme.jointInput keys.1 mStar saltStar)
     let ab:Ciphertext CT Salt:=
      ⟨S.toScheme.pke.encDet keys.1 mStar r.coins,saltStar⟩
     OracleComp.interpret (ag keys.1 keys.2 σ ab)
      (A ⟨keys.1,ab,if b then kRand else r.key⟩)):=by
 unfold AP
 peel_binds keys σ mStar saltStar
 rw [PMF.bind_comm]
 peel_binds kRand
 have aj:=RandomOracle.interpret_eq_lazy S.tableDist
  (do
   let r←ai keys.1 keys.2 (S.toScheme.jointInput keys.1 mStar saltStar)
   let ab:Ciphertext CT Salt:=
    ⟨S.toScheme.pke.encDet keys.1 mStar r.coins,saltStar⟩
   OracleComp.interpret (ag keys.1 keys.2 σ ab)
    (A ⟨keys.1,ab,if b then kRand else r.key⟩))
 simp only [PMF.monad_bind_eq_bind] at aj
 rw [aj,←ao keys.1 keys.2,OracleComp.run_interpret_bind,
  PMF.monad_bind_eq_bind,←al,PMF.bind_map,PMF.map_bind]
 refine PMF.bind_congr_on_support _ _ _ fun z au=>?_
 simp only [Function.comp_apply,OracleComp.interpret_interpret]
 have h:=OracleComp.run_interpret_map_state_of_invariant (handler keys.1 keys.2 σ _)
  (fun q=>OracleComp.interpret (RandomOracle.answer S.tableDist)
   (ag keys.1 keys.2 σ ⟨S.toScheme.pke.encDet keys.1 mStar z.1.coins,saltStar⟩ q))
  (aa keys.1 keys.2) (af keys.1 keys.2) (aq keys.1 keys.2 σ _)
  (fun q st ar=>hstep keys.1 keys.2 σ _ q st ar)
  (A ⟨keys.1,⟨S.toScheme.pke.encDet keys.1 mStar z.1.coins,saltStar⟩,
   if b then kRand else z.1.key⟩) z.2 (an _ _ _ z au)
 rw [←h,PMF.map_comp]
 rfl
theorem bvI [Fintype JointPrefix] [Fintype M] [Fintype Salt]
 [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [Finite K] [Finite R]
 [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq CT] (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (b:Bool):
 S.gX A b=
  (ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
  (ProbComp.eval S.sampleSigma).bind fun σ=>
  (ProbComp.eval S.sampleMsg).bind fun af=>
  (ProbComp.eval S.sampleSalt).bind fun ag=>
  (ProbComp.eval S.toScheme.sampleKey).bind fun ah=>
  (PMF.pi S.tableDist).bind fun t=>
   OracleComp.interpret (fun q=>PMF.pure (t q))
    (do
     let r←(vH (S.toScheme.jointInput aa.1 af ag):
      OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R)
       (JointReply K R))
     let ab:Ciphertext CT Salt:=
      ⟨S.toScheme.pke.encDet aa.1 af r.coins,ag⟩
     OracleComp.interpret (S.yH aa.1 aa.2 σ ab)
      (A ⟨aa.1,ab,if b then ah else r.key⟩)):=
 S.bt0 _ _ (fun _ _=>el fa) (fun _ _ _=>True)
  (fun _ _ x=>vH x) (fun pk sk σ c q=>S.yH pk sk σ c q)
  (fun _ _=>WM fa rfl) (fun _ _ x=>S.Go x {})
  (fun _ _ _ _ _=>trivial) (fun _ _ _ _ _ _ _ _ _ _=>trivial)
  (fun pk sk σ c q st _=>S.bvH pk sk σ c q st) A b
open Classical in
noncomputable def rowSwap (rp:RejectPrefix) (σ:Sigma):
 Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt→
  Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt
 | .inl c=> .inr ⟨rp,σ,c⟩
 | .inr j=>if j.keyPrefix=rp∧j.secret=σ then .inl j.ciphertext else .inr j
section
variable (rp:RejectPrefix) (σ:Sigma)
theorem aku (c:Ciphertext CT Salt):
 rowSwap rp σ (.inl c:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt)=
  .inr ⟨rp,σ,c⟩:=rfl
theorem O7 (c:Ciphertext CT Salt):
 rowSwap rp σ (.inr ⟨rp,σ,c⟩:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt)
  = .inl c:=by
 simp [rowSwap]
theorem bvK (j:RejectionInput RejectPrefix Sigma CT Salt) (h:j.secret≠σ):
 rowSwap rp σ (.inr j:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt)=
  .inr j:=by
 simp only [rowSwap];rw [ite_eq_right fun aa=>h aa.2]
theorem bvL (i : Ciphertext CT Salt ⊕ RejectionInput RejectPrefix Sigma CT Salt) :
    rowSwap rp σ (rowSwap rp σ i) = i := by
  rcases i with c | ⟨aa, ab, c⟩
  · rw [aku, O7]
  · by_cases h : aa = rp ∧ ab = σ
    · obtain ⟨rfl, rfl⟩ := h
      rw [O7, aku]
    · have e : rowSwap rp σ
          (.inr ⟨aa, ab, c⟩ : Ciphertext CT Salt ⊕ RejectionInput RejectPrefix Sigma CT Salt) =
          .inr ⟨aa, ab, c⟩ := by
        simp only [rowSwap]; rw [ite_eq_right h]
      rw [e, e]
theorem akt:
 Function.Injective (rowSwap rp σ:
  Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt→_):=
 Function.LeftInverse.injective (bvL rp σ)
end
theorem OT (C:JointInput JointPrefix M Salt→R)
 (aa:JointInput JointPrefix M Salt→K) (ab:Ciphertext CT Salt→K)
 (J:RejectionInput RejectPrefix Sigma CT Salt→K) (x:JointInput JointPrefix M Salt):
 OracleComp.interpret (fun q=>PMF.pure (mkTable C aa ab J q))
  (vH x:OracleComp (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R)
   (JointReply K R))=
  PMF.pure ⟨aa x,C x⟩:=by
 simp only [vH,OracleComp.interpret_bind,OracleComp.interpret_query,
  OracleComp.interpret_pure,PMF.monad_bind_eq_bind,PMF.monad_pure_eq_pure,PMF.pure_bind,
  mkTable]
noncomputable abbrev akC (rp:RejectPrefix) (σ:Sigma) (C:JointInput JointPrefix M Salt→R)
 (aa:JointInput JointPrefix M Salt→K)
 (f:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt→K):
 (q:TableIdx JointPrefix M Salt RejectPrefix Sigma CT)→
  TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R q:=
 mkTable C aa (fun c=>f (rowSwap rp σ (.inl c))) (fun j=>f (rowSwap rp σ (.inr j)))
abbrev akF (C:JointInput JointPrefix M Salt→R) (aa:JointInput JointPrefix M Salt→K)
 (f:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt→K):
 (q:TableIdx JointPrefix M Salt RejectPrefix Sigma CT)→
  TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R q:=
 mkTable C aa (fun c=>f (.inl c)) (fun j=>f (.inr j))
theorem bu6 [DecidableEq (Ciphertext CT Salt)] [DecidableEq CT]
 (pk:PK) (sk:SK) (σ:Sigma) (C:JointInput JointPrefix M Salt→R)
 (ab:JointInput JointPrefix M Salt→K)
 (f:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt→K)
 (aa:Ciphertext CT Salt) (q:Query JointPrefix M Salt RejectPrefix Sigma CT)
 (hq: ∀j,q= .rejection j→j.secret≠σ):
 OracleComp.interpret (fun i=>PMF.pure (akC (S.toScheme.rejectionPrefix pk) σ C ab f i))
  (S.yH pk sk σ aa q)=
  OracleComp.interpret (fun i=>PMF.pure (akF C ab f i)) (S.vG pk sk aa q):=by
 rcases q with x|j|c
 ·simp only [yH,vG,Query.dispatch,OT]
 ·simp only [yH,vG,Query.dispatch,OracleComp.interpret_query,mkTable,
  bvK _ σ j (hq j rfl)]
 ·by_cases af:c=aa
  ·simp [yH,vG,Query.dispatch,af]
  ·simp only [yH,vG,Query.dispatch,af,↓reduceIte]
   cases ag:S.toScheme.pke.dec sk c.pke with
   |none=>
    simp only [Gp,Cs,ag,OracleComp.interpret_map,
     OracleComp.interpret_query,mkTable,O7]
   |some m=>
    simp only [Gp,Cs,ag,OracleComp.interpret_bind,
     OT,PMF.monad_bind_eq_bind,PMF.pure_bind]
    split_ifs
    ·rfl
    ·simp only [OracleComp.interpret_map,OracleComp.interpret_query,mkTable,O7]
def yG:Query JointPrefix M Salt RejectPrefix Sigma CT→List Sigma→List Sigma
 | .joint _,l=>l
 | .rejection j,l=>j.secret::l
 | .decaps _,l=>l
theorem akc {s:Sigma} {l:List Sigma} (q:Query JointPrefix M Salt RejectPrefix Sigma CT)
 (h:s∈l):s∈yG q l:=by
 cases q<;>simp [yG,h]
theorem bvd (q:Query JointPrefix M Salt RejectPrefix Sigma CT) (l:List Sigma):
 (yG q l).length≤l.length+rejectionCost q:=by
 cases q<;>simp [yG]
theorem bu0
 (ag ah:(q:Query JointPrefix M Salt RejectPrefix Sigma CT)→PMF (Response K R q))
 (σ:Sigma) (ak: ∀q,(∀j,q= .rejection j→j.secret≠σ)→ag q=ah q):
 OracleComp.IdenticalUntilBad
  (fun q st=>(ag q).map (·,yG q st))
  (fun q st=>(ah q).map (·,yG q st))
  (fun st=>σ∈st) where
 agree q st _ a ao an:=by
  by_cases ai: ∃j,q= .rejection j∧j.secret=σ
  ·obtain ⟨j,rfl,aa⟩:=ai
   have aj (μ:PMF K):(μ.map
    (·,yG (.rejection j:Query JointPrefix M Salt RejectPrefix Sigma CT) st)) (a,ao)=
     0:=
    (PMF.apply_eq_zero_iff _ _).mpr fun al=>
     an (by
      have e:=Cslib.Probability.PMF.snd_eq_of_mem_support_map_pair al
      simp only at e
      subst e
      simp [yG,aa])
   exact (aj _).trans (aj _).symm
  ·rw [ak q fun j hq aa=>ai ⟨j,hq,aa⟩]
 absorb_first q st ab x af:=by
  rw [Cslib.Probability.PMF.snd_eq_of_mem_support_map_pair af];exact akc q ab
 absorb_second q st ab x af:=by
  rw [Cslib.Probability.PMF.snd_eq_of_mem_support_map_pair af];exact akc q ab
open Classical in
theorem bt9
 (af aa:(q:Query JointPrefix M Salt RejectPrefix Sigma CT)→PMF (Response K R q))
 (σ:Sigma) (ah: ∀q,(∀j,q= .rejection j→j.secret≠σ)→af q=aa q)
 (ab:OracleComp (Response (JointPrefix:=JointPrefix) (M:=M) (Salt:=Salt)
  (RejectPrefix:=RejectPrefix) (Sigma:=Sigma) (CT:=CT) K R) Bool):
 CloseTo (OracleComp.interpret af ab) (OracleComp.interpret aa ab)
  ((((OracleComp.interpret (m:=StateT (List Sigma) PMF)
   (fun q st=>(aa q).map (·,yG q st)) ab).run []).map
    fun x=>decide (σ∈x.2)) true):=by
 have h:=bu0 af aa σ ah
 have ag:=(h.closeTo_run ab []).map Prod.fst
 rw [akK,akK,h.bad_eq] at ag
 refine ag.mono (le_of_eq ?_)
 rw [←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
 exact congrArg _ (Set.ext fun _=>by simp)
end JointKEM
end Gamgee.SaltedFO
end
end
section
@[expose] public section
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability
open scoped Cslib ENNReal NNReal
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
section
variable [DecidableEq (Ciphertext CT Salt)] [DecidableEq CT]
abbrev OG (pk:PK) (m:M) (aa:Salt) (C:JointInput JointPrefix M Salt→R):
 Ciphertext CT Salt:=
 ⟨S.toScheme.pke.encDet pk m (C (S.toScheme.jointInput pk m aa)),aa⟩
abbrev chOf (b:Bool) (pk:PK) (m:M) (aa:Salt) (af:K)
 (C:JointInput JointPrefix M Salt→R) (ab:JointInput JointPrefix M Salt→K):
 KEM.Challenge PK (Ciphertext CT Salt) K:=
 ⟨pk,S.OG pk m aa C,if b then af else ab (S.toScheme.jointInput pk m aa)⟩
noncomputable abbrev buX (pk:PK) (sk:SK) (σ:Sigma) (ab:Ciphertext CT Salt)
 (C:JointInput JointPrefix M Salt→R) (aa:JointInput JointPrefix M Salt→K)
 (f:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt→K)
 (q:Query JointPrefix M Salt RejectPrefix Sigma CT):PMF (Response K R q):=
 OracleComp.interpret (fun i=>PMF.pure (akC (S.toScheme.rejectionPrefix pk) σ C aa f i))
  (S.yH pk sk σ ab q)
noncomputable abbrev ajU (pk:PK) (sk:SK) (ab:Ciphertext CT Salt)
 (C:JointInput JointPrefix M Salt→R) (aa:JointInput JointPrefix M Salt→K)
 (f:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt→K)
 (q:Query JointPrefix M Salt RejectPrefix Sigma CT):PMF (Response K R q):=
 OracleComp.interpret (fun i=>PMF.pure (akF C aa f i)) (S.vG pk sk ab q)
noncomputable def akv (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (b:Bool)
 (aa:PK×SK) (σ:Sigma) (m:M) (af:Salt) (ag:K)
 (C:JointInput JointPrefix M Salt→R) (ab:JointInput JointPrefix M Salt→K)
 (f:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt→K):PMF Bool:=
 OracleComp.interpret (S.buX aa.1 aa.2 σ (S.OG aa.1 m af C) C ab f)
  (A (S.chOf b aa.1 m af ag C ab))
noncomputable def akw (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (b:Bool)
 (aa:PK×SK) (_σ:Sigma) (m:M) (af:Salt) (ag:K)
 (C:JointInput JointPrefix M Salt→R) (ab:JointInput JointPrefix M Salt→K)
 (f:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt→K):PMF Bool:=
 OracleComp.interpret (S.ajU aa.1 aa.2 (S.OG aa.1 m af C) C ab f)
  (A (S.chOf b aa.1 m af ag C ab))
noncomputable def bve (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K)
 (b:Bool) (aa:PK×SK) (m:M) (af:Salt) (ag:K)
 (C:JointInput JointPrefix M Salt→R) (ab:JointInput JointPrefix M Salt→K)
 (f:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt→K):
 PMF (Bool×List Sigma):=
 (OracleComp.interpret (m:=StateT (List Sigma) PMF)
  (fun q st=>(S.ajU aa.1 aa.2 (S.OG aa.1 m af C) C ab f q).map
   (·,yG q st))
  (A (S.chOf b aa.1 m af ag C ab))).run []
open Classical in
noncomputable def WN (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (b:Bool)
 (af:PK×SK) (σ:Sigma) (m:M) (ag:Salt) (ab:K)
 (C:JointInput JointPrefix M Salt→R) (aa:JointInput JointPrefix M Salt→K)
 (f:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt→K):PMF Bool:=
 (S.bve A b af m ag ab C aa f).map fun x=>decide (σ∈x.2)
theorem bt_ (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K)
 (b:Bool) (aa:PK×SK) (σ:Sigma) (m:M) (ag:Salt) (af:K)
 (C:JointInput JointPrefix M Salt→R) (ab:JointInput JointPrefix M Salt→K)
 (f:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt→K):
 CloseTo (S.akv A b aa σ m ag af C ab f) (S.akw A b aa σ m ag af C ab f)
  (S.WN A b aa σ m ag af C ab f true):=
 bt9 _ _ σ
  (fun q hq=>S.bu6 aa.1 aa.2 σ C ab f _ q hq) _
end
noncomputable def AQ [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix]
 [Fintype Sigma] [Fintype CT] [Finite K] [Finite R]
 (F:PK×SK→Sigma→M→Salt→K→(JointInput JointPrefix M Salt→R)→
  (JointInput JointPrefix M Salt→K)→
  (Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt→K)→PMF Bool):
 PMF Bool:=
 (ProbComp.eval S.toScheme.pke.keyGen).bind fun af=>
 (ProbComp.eval S.sampleSigma).bind fun σ=>
 (ProbComp.eval S.sampleMsg).bind fun m=>
 (ProbComp.eval S.sampleSalt).bind fun ag=>
 (ProbComp.eval S.toScheme.sampleKey).bind fun ab=>
 (PMF.pi fun _:JointInput JointPrefix M Salt=>
  ProbComp.eval S.toScheme.pke.sampleCoins).bind fun C=>
 (PMF.pi fun _:JointInput JointPrefix M Salt=>ProbComp.eval S.toScheme.sampleKey).bind
  fun aa=>
 (PMF.pi fun _:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt=>
  ProbComp.eval S.toScheme.sampleKey).bind fun f=>
  F af σ m ag ab C aa f
theorem bt6 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix]
 [Fintype Sigma] [Fintype CT] [Finite K] [Finite R]
 (ah ai aj:PK×SK→Sigma→M→Salt→K→(JointInput JointPrefix M Salt→R)→
  (JointInput JointPrefix M Salt→K)→
  (Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt→K)→PMF Bool)
 (h: ∀af σ m ag ab C aa f,
  CloseTo (ah af σ m ag ab C aa f) (ai af σ m ag ab C aa f)
   (aj af σ m ag ab C aa f true)):
 CloseTo (S.AQ ah) (S.AQ ai) (S.AQ aj true):=by
 simp only [AQ]
 iterate 8
  rw [PMF.bind_apply]
  refine CloseTo.bind_right_tsum _ fun _ _=>?_
 exact h _ _ _ _ _ _ _ _
theorem buC [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix]
    [Fintype Sigma] [Fintype CT] [Finite K] [Finite R]
    [DecidableEq (Ciphertext CT Salt)] [DecidableEq CT]
    (A : dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) {aa : ℕ}
    (ab : RejectionBounded A aa) {p : ℝ≥0∞} (ah : ∀ s, ProbComp.eval S.sampleSigma s ≤ p)
    (b : Bool) : S.AQ (S.WN A b) true ≤ aa * p := by
  refine Probability.PMF.bind_apply_le_on_support _ fun _ _ => ?_
  iterate 6
    rw [PMF.bind_comm (ProbComp.eval S.sampleSigma)]
    refine Probability.PMF.bind_apply_le_on_support _ fun _ _ => ?_
  dsimp only [WN, PMF.map]
  rw [PMF.bind_comm (ProbComp.eval S.sampleSigma)]
  refine Probability.PMF.bind_apply_le_on_support _ fun x ai => ?_
  have al : x.2.length ≤ aa := by
    simpa using (ab _).measure_le _ List.length
      (fun q st an ak ag => by
        rw [show ak = yG q st from Cslib.Probability.PMF.snd_eq_of_mem_support_map_pair ag]
        exact bvd q st)
      ai
  have aj : ∀ s, ((ProbComp.eval S.sampleSigma).map id) s ≤ p := fun s => by
    rw [PMF.map_id]; exact ah s
  classical
  change ((ProbComp.eval S.sampleSigma).map fun s => decide (s ∈ x.2)) true ≤ _
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  calc (ProbComp.eval S.sampleSigma).toOuterMeasure ((fun s => decide (s ∈ x.2)) ⁻¹' {true})
      ≤ (ProbComp.eval S.sampleSigma).toOuterMeasure
          {a | ∃ e ∈ x.2.map (·, ()), e.1 = id a} :=
        (ProbComp.eval S.sampleSigma).toOuterMeasure.mono fun a af => by simpa using af
    _ ≤ (x.2.map (·, ())).length * p := RandomOracle.toOuterMeasure_exists_mem_fst_eq_le aj _
    _ ≤ aa * p := by
        rw [List.length_map]
        gcongr
theorem buE [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix]
 [Fintype Sigma] [Fintype CT] [Finite K] [Finite R]
 [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq CT] (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (b:Bool):
 S.OI A b=S.AQ (S.akw A b):=by
 rw [S.ajN]
 simp only [AQ]
 peel_binds keys σ m salt kRand
 rw [S.zN]
 peel_binds C KJ
 rw [←PMF.bind_pi_sum (fun _=>ProbComp.eval S.toScheme.sampleKey)]
 peel_binds f
 rw [OracleComp.interpret_bind,OT]
 simp only [PMF.monad_bind_eq_bind,PMF.pure_bind,OracleComp.interpret_interpret]
 rfl
theorem bvJ [Fintype JointPrefix] [Fintype M] [Fintype Salt]
 [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [Finite K] [Finite R]
 [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq CT] (A:dW PK M R CT JointPrefix Salt RejectPrefix Sigma K) (b:Bool):
 S.gX A b=S.AQ (S.akv A b):=by
 rw [S.bvI]
 simp only [AQ]
 peel_binds keys σ m salt kRand
 rw [S.zN]
 peel_binds C KJ
 rw [←PMF.bind_pi_sum (fun _=>ProbComp.eval S.toScheme.sampleKey)]
 have hpi:(PMF.pi fun _:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt=>
  ProbComp.eval S.toScheme.sampleKey).map
   (fun a k=>a (rowSwap (S.toScheme.rejectionPrefix keys.1) σ k))=
  PMF.pi fun _:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt=>
   ProbComp.eval S.toScheme.sampleKey:=
  PMF.pi_map_comp_injective _ (akt _ σ)
 conv_lhs=>rw [←hpi,PMF.bind_map]
 peel_binds f
 simp only [Function.comp_apply]
 rw [OracleComp.interpret_bind,OT]
 simp only [PMF.monad_bind_eq_bind,PMF.pure_bind,OracleComp.interpret_interpret]
 rfl
theorem buD [Finite JointPrefix] [Fintype M] [Finite Salt] [Finite RejectPrefix]
    [Finite Sigma] [Finite CT] [Finite K] [Finite R]
    [DecidableEq (JointInput JointPrefix M Salt)]
    [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
    [DecidableEq CT] : S.OA := by
  intro p aa A af ag b
  let _ : Fintype JointPrefix := Fintype.ofFinite JointPrefix
  let _ : Fintype Salt := Fintype.ofFinite Salt
  let _ : Fintype RejectPrefix := Fintype.ofFinite RejectPrefix
  let _ : Fintype Sigma := Fintype.ofFinite Sigma
  let _ : Fintype CT := Fintype.ofFinite CT
  have ab : 0 ≤ p := by
    obtain ⟨s, -⟩ := (ProbComp.eval S.sampleSigma).support_nonempty
    exact ENNReal.toReal_nonneg.trans (aa s)
  have aj : ∀ s, ProbComp.eval S.sampleSigma s ≤ ENNReal.ofReal p := fun s =>
    (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) ab).mpr (aa s)
  rw [S.bvJ, S.buE]
  have ah := Game.closeTo_iff_coe_advantage_le.mp <|
    (S.bt6 _ _ _ (S.bt_ A b)).mono (S.buC A ag aj b)
  have ai : (af : ℝ≥0∞) * ENNReal.ofReal p ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top af) ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono ai ah
  rwa [ENNReal.coe_toReal, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal ab] at h
end JointKEM
end Gamgee.SaltedFO
end
end
section
@[expose] public section
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability
open scoped ENNReal NNReal
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
theorem bvS {σ α β:Type} (f:α→β) (g:StateT σ PMF α) (st:σ):
 (f<$>g) st=(g st).map (fun p=>(f p.1,p.2)):=by
 change (g st).bind (fun p=>PMF.pure (f p.1,p.2))=_
 rfl
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
variable [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq CT]
omit [DecidableEq CT] in
theorem buB (pk : PK) (aa : Ciphertext CT Salt)
    (q : Query JointPrefix M Salt RejectPrefix Sigma CT)
    (st : CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) :
    ProbComp.eval (S.simHandlerComp pk aa q st) =
      S.toScheme.simHandler pk aa q st := by
  cases q with
  | joint x =>
    simp only [simHandlerComp, Scheme.simHandler, Query.dispatch, simJointComp, Scheme.simJoint,
      Scheme.cacheJoint]
    cases h : st.jointCache.lookup x with
    | some r => simp
    | none =>
      simp only [ProbComp.eval_bind]
      refine congrArg _ (funext fun ab => ?_)
      split_ifs with hx
      · cases af : st.decapsCache.lookup
          (⟨S.toScheme.pke.encDet pk x.message ab, x.salt⟩ : Ciphertext CT Salt) <;>
          simp [PMF.map, Function.comp_def]
      · simp [PMF.map, Function.comp_def]
  | rejection i =>
    simp only [simHandlerComp, Scheme.simHandler, Query.dispatch, rejectionComp,
      Scheme.rejection]
    cases h : st.rejectionCache.lookup i <;>
      simp [PMF.map, Function.comp_def]
  | decaps c =>
    simp only [simHandlerComp, Scheme.simHandler, Query.dispatch, Scheme.simDecaps]
    split_ifs with hc
    · rfl
    · change ProbComp.eval ((some <$> S.decapsKeyComp c).run st) = _
      rw [StateT.run_map, ProbComp.eval_map, bvS]
      simp only [decapsKeyComp, Scheme.decapsKey, StateT.run]
      cases h : st.decapsCache.lookup c <;>
        simp [PMF.map, Function.comp_def]
end JointKEM
end Gamgee.SaltedFO
end
end
section
@[expose] public section
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability
open scoped ENNReal NNReal
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
variable [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
theorem ajM (pk:PK) (c:Ciphertext CT Salt):
 (fun q st=>ProbComp.eval (S.simHandlerComp pk c q st))=S.toScheme.simHandler pk c:=
 funext fun q=>funext fun st=>S.buB pk c q st
theorem buA
 (A:RandomizedAdversary PK JointPrefix M Salt RejectPrefix Sigma CT K R):
 ProbComp.eval
  (S.toScheme.pke.toPKE.cpaExperiment (fun _ _ _=>true) (S.owCpaReduction A) true)=
  (ProbComp.eval A.coins).bind fun ω=>S.vF (A.run ω):=by
 simp only [PKE.cpaExperiment,eval_lrExperiment,owCpaReduction,ExplicitCoinPKE.toPKE,
  ExplicitCoinPKE.encrypt,vF,MessagePair.select_true,↓reduceIte,PMF.bind_const,
  OracleComp.map_run_interpret ProbComp.isMonadHom_eval,ajM,pmf_norm]
 simp only [PMF.map,Function.comp_def]
 pmf_swap
theorem bvQ (pk : PK) (c : Ciphertext CT Salt)
    (q : Query JointPrefix M Salt RejectPrefix Sigma CT)
    (st : CacheState JointPrefix M Salt RejectPrefix Sigma CT K R) (ai : Response K R q)
    (ab : CacheState JointPrefix M Salt RejectPrefix Sigma CT K R)
    (h : (ai, ab) ∈ (S.toScheme.simHandler pk c q st).support) :
    ab.jointCache.length ≤ st.jointCache.length + Query.jointCost q := by
  rcases q with ag | ag | ah
  · rcases S.aky pk c _ h with af | ⟨e, af⟩
    · have aa : ab.jointCache = st.jointCache := af
      simp [aa]
    · have aa : ab.jointCache = e :: st.jointCache := af
      simp [aa]
  · have aa : ab.jointCache = st.jointCache := S.toScheme.rejection_jointCache_eq ag h
    simp [aa]
  · supp_cases h [Scheme.simHandler, Query.dispatch, Scheme.stateT_ite_apply, StateT.pure_apply]
      with ⟨-, ⟨-, rfl⟩⟩ | ⟨-, h⟩
    · simp
    · have aa : ab.jointCache = st.jointCache := S.WO ah h
      simp [aa]
omit [DecidableEq (JointInput JointPrefix M Salt)]
  [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)] in
theorem btS {α β γ:Type} [Fintype α] [DecidableEq β] (f:α→β)
    (ab:Function.Injective f) (l:List (β×γ)):
    (Finset.univ.filter fun a=>(l.lookup (f a)).isSome=true).card≤l.length:=by
  classical
  calc (Finset.univ.filter fun a=>(l.lookup (f a)).isSome=true).card
      ≤(l.map Prod.fst).toFinset.card:=by
        refine Finset.card_le_card_of_injOn f (fun a aa=>?_) (fun a _ b _ h=>ab h)
        simp only [Finset.coe_filter,Finset.mem_univ,true_and,Set.mem_ofPred_eq,
          Option.isSome_iff_exists] at aa
        obtain ⟨v,ag⟩:=aa
        obtain ⟨ah,ai,af,-⟩:=List.lookup_eq_some_iff.mp ag
        simp [af]
    _≤(l.map Prod.fst).length:=List.toFinset_card_le _
    _=l.length:=List.length_map _
noncomputable def Cp
 (A:RandomizedAdversary PK JointPrefix M Salt RejectPrefix Sigma CT K R):
 PMF (PK×Salt×(Bool×CacheState JointPrefix M Salt RejectPrefix Sigma CT K R)):=
 (ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
 (ProbComp.eval S.sampleMsg).bind fun af=>
 (ProbComp.eval S.toScheme.pke.sampleCoins).bind fun r=>
 (ProbComp.eval S.sampleSalt).bind fun ab=>
 (ProbComp.eval A.coins).bind fun ω=>
 (ProbComp.eval S.toScheme.sampleKey).bind fun k=>
  ((OracleComp.interpret
   (S.toScheme.simHandler aa.1 ⟨S.toScheme.pke.encDet aa.1 af r,ab⟩)
   (A.run ω ⟨aa.1,⟨S.toScheme.pke.encDet aa.1 af r,ab⟩,k⟩)).run {}).map
   fun z=>(aa.1,ab,z)
theorem buz
 (A:RandomizedAdversary PK JointPrefix M Salt RejectPrefix Sigma CT K R):
 ProbComp.eval
  (S.toScheme.pke.toPKE.cpaExperiment (fun _ _ _=>true) (S.owCpaReduction A) false)=
  (ProbComp.eval S.sampleMsg).bind fun aa=>(S.Cp A).map fun x=>
   (x.2.2.2.jointCache.lookup (S.toScheme.jointInput x.1 aa x.2.1)).isSome:=by
 simp only [PKE.cpaExperiment,eval_lrExperiment,owCpaReduction,ExplicitCoinPKE.toPKE,
  ExplicitCoinPKE.encrypt,Cp,MessagePair.select_false,↓reduceIte,
  OracleComp.map_run_interpret ProbComp.isMonadHom_eval,ajM,pmf_norm]
 simp only [PMF.map,Function.comp_def,pmf_norm]
 pmf_swap
theorem bvT [Fintype M] {aa:ℝ}
 (ah: ∀m,(ProbComp.eval S.sampleMsg m).toReal≤aa)
 (A:RandomizedAdversary PK JointPrefix M Salt RejectPrefix Sigma CT K R) {af:ℕ}
 (hq: ∀ω,JointBounded (A.run ω) af):
 (ProbComp.eval (S.toScheme.pke.toPKE.cpaExperiment (fun _ _ _=>true)
  (S.owCpaReduction A) false) true).toReal≤af*aa:=by
 have al:0≤aa:=ake S.sampleMsg ah
 have aj (x) (an:x∈(S.Cp A).support):
  (Finset.univ.filter fun m=>
   (x.2.2.2.jointCache.lookup (S.toScheme.jointInput x.1 m x.2.1)).isSome=true).card≤
   af:=by
  supp_cases an [Cp] with ⟨ab,-,ai,-,r,-,ag,-,ω,-,k,-,⟨ar,aq⟩,ao,rfl⟩
  have ak:=((hq ω) ⟨ab.1,⟨S.toScheme.pke.encDet ab.1 ai r,ag⟩,k⟩).measure_le
   (S.toScheme.simHandler ab.1 ⟨S.toScheme.pke.encDet ab.1 ai r,ag⟩)
   (fun st:CacheState JointPrefix M Salt RejectPrefix Sigma CT K R=>st.jointCache.length)
   (S.bvQ ab.1 _) ao
  refine (btS (fun m=>S.toScheme.jointInput ab.1 m ag)
   (fun a b h=>by simpa [Scheme.jointInput] using congrArg JointInput.message h)
   aq.jointCache).trans ?_
  simpa using ak
 rw [S.buz,PMF.bind_apply,tsum_fintype,
  ENNReal.toReal_sum fun m _=>ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
 simp only [ENNReal.toReal_mul]
 calc∑m:M,(ProbComp.eval S.sampleMsg m).toReal*(((S.Cp A).map fun x=>
  (x.2.2.2.jointCache.lookup (S.toScheme.jointInput x.1 m x.2.1)).isSome) true).toReal
  ≤ ∑m:M,aa*(((S.Cp A).map fun x=>
   (x.2.2.2.jointCache.lookup (S.toScheme.jointInput x.1 m x.2.1)).isSome) true).toReal:=
   Finset.sum_le_sum fun m _=>mul_le_mul_of_nonneg_right (ah m) ENNReal.toReal_nonneg
  _=aa* ∑m:M,(((S.Cp A).map fun x=>
   (x.2.2.2.jointCache.lookup (S.toScheme.jointInput x.1 m x.2.1)).isSome) true).toReal:=
   (Finset.mul_sum _ _ _).symm
  _≤aa*af:=mul_le_mul_of_nonneg_left
   (Cslib.Probability.PMF.sum_toReal_indicator_le (S.Cp A)
    (fun x m=>(x.2.2.2.jointCache.lookup (S.toScheme.jointInput x.1 m x.2.1)).isSome)
    af aj) al
  _=af*aa:=mul_comm _ _
theorem bvi [Fintype M] [DecidableEq CT]:S.OD:=by
 intro ag ab A ah hq
 have aa:=congrArg (fun p:PMF Bool=>(p true).toReal)
  (S.buA A)
 rw [←aa,ExplicitCoinPKE.cpaAdvantage,Experiment.coe_advantage]
 have af:=S.bvT ab A hq
 linarith [neg_abs_le (Pr[S.toScheme.pke.toPKE.cpaExperiment (fun _ _ _=>true)
  (S.owCpaReduction A) false]-
  Pr[S.toScheme.pke.toPKE.cpaExperiment (fun _ _ _=>true) (S.owCpaReduction A) true]),
  show Pr[S.toScheme.pke.toPKE.cpaExperiment (fun _ _ _=>true) (S.owCpaReduction A) false]=
   (ProbComp.eval (S.toScheme.pke.toPKE.cpaExperiment (fun _ _ _=>true)
    (S.owCpaReduction A) false) true).toReal from rfl,
  show Pr[S.toScheme.pke.toPKE.cpaExperiment (fun _ _ _=>true) (S.owCpaReduction A) true]=
   (ProbComp.eval (S.toScheme.pke.toPKE.cpaExperiment (fun _ _ _=>true)
    (S.owCpaReduction A) true) true).toReal from rfl]
end JointKEM
end Gamgee.SaltedFO
end
end
section
@[expose] public section
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability
open scoped ENNReal NNReal
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
variable [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)] [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq CT]
theorem bu5 [Finite JointPrefix] [Fintype M] [Nonempty M] [Finite Salt]
 [Finite RejectPrefix] [Fintype Sigma] [Nonempty Sigma] [Finite CT] [Finite K] [Finite R]
 (aj:ProbComp.eval S.sampleSigma=_root_.Cslib.Probability.PMF.uniformOfFintype Sigma)
 (ah:ProbComp.eval S.sampleMsg=_root_.Cslib.Probability.PMF.uniformOfFintype M)
 (A:RandomizedAdversary PK JointPrefix M Salt RejectPrefix Sigma CT K R) {aa ab:ℕ}
 (ag: ∀ω,JointBounded (A.run ω) aa) (af: ∀ω,RejectionBounded (A.run ω) ab)
 {δ:ℝ} (ai:S.toScheme.pke.DeltaCorrect δ):
 |((S.Co A) true).toReal-1/2| ≤
  (S.toScheme.pke.cpaAdvantage (S.owCpaReduction A):ℝ)+
   ab/Fintype.card Sigma+aa/Fintype.card M+aa*δ:=
 S.bu4 S.buD S.bua S.bvi aj ah A ag af ai
end JointKEM
end Gamgee.SaltedFO
end
end
section
public section
namespace Cslib.Quantum.O2H
open Finset
open scoped BigOperators
section
variable {ι V W α:Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
@[expose] def Bk (S:Finset ι):Finset (ι×V×W):=
 univ.filter fun x=>x.1∈S
variable (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (U:ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ψ:ValueState ι V W) (H:ι→α)
@[expose] noncomputable def aqw (S:Finset ι) (t:ℕ):ℝ:=
 measureProb (runValue step U ψ H t) (Bk S)
@[expose] noncomputable def Hk (S:Finset ι) (T:ℕ):ℝ:=
 (T:ℝ)⁻¹ * ∑t∈range T,aqw step U ψ H S t
@[expose] noncomputable def gq (T:ℕ) (aa:Finset (ι×V×W)):ℝ:=
 measureProb (runValue step U ψ H T) aa
end
@[expose] def bLG (ι V W α:Type*) [Fintype ι] [Fintype V] [Fintype W]
 [DecidableEq ι]:Prop:=
 ∀(step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (U:ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ψ:ValueState ι V W),‖ψ‖ =1→
  ∀(H ab:ι→α) (S:Finset ι),(∀x,x∉S→ab x=H x)→
  ∀(T:ℕ) (aa:Finset (ι×V×W)),
   |gq step U ψ H T aa-gq step U ψ ab T aa| ≤
    2*T*Real.sqrt (Hk step U ψ H S T)∧
    |Real.sqrt (gq step U ψ H T aa)-
     Real.sqrt (gq step U ψ ab T aa)| ≤
     2*T*Real.sqrt (Hk step U ψ H S T)
@[expose] def bLK (ι V W α:Type*) [Fintype ι] [Fintype V] [Fintype W]
 [DecidableEq ι]:Prop:=
 ∀(step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (U:ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ψ:ValueState ι V W),‖ψ‖ =1→
  ∀(H aa:ι→α) (S:Finset ι),(∀x,x∉S→aa x=H x)→
  ∀(T:ℕ) (ab:Finset (ι×V×W)),
   |gq step U ψ H T ab-gq step U ψ aa T ab| ≤
    2*T*Real.sqrt (Hk step U ψ aa S T)
@[expose] def bLH (ι V W α Ω:Type*) [Fintype ι] [Fintype V] [Fintype W]
 [DecidableEq ι] [Fintype Ω]:Prop:=
 ∀(μ:PMF Ω) (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (U:Ω→ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ψ:Ω→ValueState ι V W),
  (∀ω,‖ψ ω‖ =1)→
  ∀(H aa:Ω→ι→α) (S:Ω→Finset ι),(∀ω x,x∉S ω→aa ω x=H ω x)→
  ∀(T:ℕ) (ab:Ω→Finset (ι×V×W)),
   |(∑ω,(μ ω).toReal*gq step (U ω) (ψ ω) (H ω) T (ab ω))-
    ∑ω,(μ ω).toReal*gq step (U ω) (ψ ω) (aa ω) T (ab ω)| ≤
    2*T*Real.sqrt (∑ω,(μ ω).toReal*Hk step (U ω) (ψ ω) (H ω) (S ω) T)
end Cslib.Quantum.O2H
end
end
section
public section
namespace Cslib.Quantum.O2H
open Finset
open scoped BigOperators
variable {ι V W α:Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
noncomputable abbrev eo (S:Finset ι):ValueState ι V W→ₗ[ℂ] ValueState ι V W:=
 projOutcomes (fun x:ι×V×W=>x.1∈S)
theorem aqv (S:Finset ι):(Bk S:Finset (ι×V×W))=S×ˢuniv:=by
 ext x;simp [Bk]
theorem KC (S:Finset ι) (φ:ValueState ι V W):
 ‖eo S φ‖ ^2=measureProb φ (Bk S):=
 norm_projOutcomes_sq _ φ
theorem Z5 (S:Finset ι) (φ:ValueState ι V W):
 measureProb φ (Bk S)= ∑i∈S,‖querySlice i φ‖ ^2:=by
 rw [aqv,measureProb,sum_product]
 refine sum_congr rfl fun i _=>?_
 rw [EuclideanSpace.norm_sq_eq]
 rfl
theorem aqn
 (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (H:ι→α) (S:Finset ι)
 (φ:ValueState ι V W):
 measureProb (valueOracle step H φ) (Bk S)=measureProb φ (Bk S):=by
 simp only [Z5,norm_querySlice_valueOracle]
theorem Z7
 (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (H:ι→α) (S:Finset ι)
 (φ:ValueState ι V W): ‖eo S (valueOracle step H φ)‖ = ‖eo S φ‖ :=
 (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1<|by
  rw [KC,KC,aqn]
theorem aqp
 (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (H aa:ι→α) (S:Finset ι)
 (af: ∀x,x∉S→aa x=H x) (φ:ValueState ι V W):
 ‖valueOracle step aa φ-valueOracle step H φ‖ ≤2* ‖eo S φ‖ :=by
 set u:=valueOracle step aa φ
 set w:=valueOracle step H φ
 have ag:u-w=eo S (u-w):=by
  ext ⟨i,v,z⟩
  by_cases ab:i∈S
  ·simp [ab]
  ·simp [ab,u,w,af i ab]
 calc
  ‖u-w‖ = ‖eo S u-eo S w‖ :=by rw [ag,map_sub]
  _≤ ‖eo S u‖ + ‖eo S w‖ :=norm_sub_le _ _
  _=2* ‖eo S φ‖ :=by
   rw [Z7,Z7,two_mul]
variable (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (U:ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ψ:ValueState ι V W)
theorem aqo {κ:Type*} [Fintype κ] (p:κ→Prop) [DecidablePred p]
 (φ:EuclideanSpace ℂ κ): ‖projOutcomes p φ‖ ≤ ‖φ‖ :=by
 refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
 rw [norm_projOutcomes_sq,←measureProb_univ]
 exact measureProb_le_measureProb_univ _ _
theorem KB {κ:Type*} [Fintype κ] (φ χ:EuclideanSpace ℂ κ)
 (A:Finset κ):
 |Real.sqrt (measureProb φ A)-Real.sqrt (measureProb χ A)| ≤ ‖φ-χ‖ :=by
 classical
 have aa:Real.sqrt (measureProb φ A)= ‖projOutcomes (· ∈A) φ‖ :=by
  rw [←norm_projOutcomes_sq_mem,Real.sqrt_sq (norm_nonneg _)]
 have ab:Real.sqrt (measureProb χ A)= ‖projOutcomes (· ∈A) χ‖ :=by
  rw [←norm_projOutcomes_sq_mem,Real.sqrt_sq (norm_nonneg _)]
 rw [aa,ab]
 calc
  _≤ ‖projOutcomes (· ∈A) φ-projOutcomes (· ∈A) χ‖ :=abs_norm_sub_norm_le _ _
  _= ‖projOutcomes (· ∈A) (φ-χ)‖ :=by rw [map_sub]
  _≤ ‖φ-χ‖ :=aqo _ _
end Cslib.Quantum.O2H
end
end
section
public section
namespace Cslib.Quantum.O2H
open Finset
open scoped BigOperators
variable {ι V W α:Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
variable (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (U:ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ψ:ValueState ι V W)
@[expose] noncomputable def Q2 (H : ι → α) (S : Finset ι) : ℕ → ValueState ι V W
 | 0 => U 0 ψ
 | t + 1 => U (t + 1) (valueOracle step H (projNotS S (Q2 H S t)))
@[expose] noncomputable def Bj (H:ι→α) (S:Finset ι) (T:ℕ):ℝ:=
 1- ‖Q2 step U ψ H S T‖ ^2
@[expose] noncomputable def Z9 (H:ι→α) (S:Finset ι) (T:ℕ)
 (aa:Finset (ι×V×W)):ℝ:=
 measureProb (Q2 step U ψ H S T) aa
omit step U ψ in
@[expose] def bLO (ι V W α:Type*) [Fintype ι] [Fintype V] [Fintype W]
 [DecidableEq ι]:Prop:=
 ∀(step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (U:ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ψ:ValueState ι V W),‖ψ‖ =1→
  ∀(H:ι→α) (S:Finset ι) (T:ℕ) (aa:Finset (ι×V×W)),
   |gq step U ψ H T aa-Z9 step U ψ H S T aa| ≤
    2*Real.sqrt ((T+1)*Bj step U ψ H S T)∧
    |Real.sqrt (gq step U ψ H T aa)-
     Real.sqrt (Z9 step U ψ H S T aa)| ≤
     Real.sqrt ((T+1)*Bj step U ψ H S T)
theorem aqA (H G : ι → α) (S : Finset ι)
    (ag : ∀ x, x ∉ S → G x = H x) (φ : ValueState ι V W) :
    valueOracle step G (projNotS S φ) = valueOracle step H (projNotS S φ) := by
  ext ⟨i, v, z⟩
  by_cases aa : i ∈ S
  · have af : (WithLp.toLp 2 fun ab => (projNotS S φ).ofLp (i, ab, z) :
        EuclideanSpace ℂ V) = 0 := by
      ext ab; simp [aa]
    simp only [valueOracle_apply, af, map_zero]
  · simp [ag i aa]
theorem Q1 (S:Finset ι) (φ:ValueState ι V W):
 ‖eo S φ‖ ^2+ ‖projNotS S φ‖ ^2= ‖φ‖ ^2:=by
 rw [norm_projOutcomes_sq,norm_projOutcomes_sq,←measureProb_univ,measureProb,measureProb,
  measureProb,sum_filter_add_sum_filter_not]
theorem aqm {κ : Type*} [Fintype κ] {φ χ : EuclideanSpace ℂ κ}
 (ai : ‖φ‖ ≤ 1) (aj : ‖χ‖ ≤ 1) (A : Finset κ) :
 |measureProb φ A - measureProb χ A| ≤ 2 * ‖φ - χ‖ := by
 set a := Real.sqrt (measureProb φ A)
 set b := Real.sqrt (measureProb χ A)
 have aa : a ^ 2 = measureProb φ A := Real.sq_sqrt (measureProb_nonneg _ _)
 have ab : b ^ 2 = measureProb χ A := Real.sq_sqrt (measureProb_nonneg _ _)
 have af : a ≤ 1 := by
  refine Real.sqrt_le_one.mpr ?_
  calc measureProb φ A ≤ measureProb φ univ := measureProb_le_measureProb_univ _ _
   _ = ‖φ‖ ^ 2 := measureProb_univ _
   _ ≤ 1 := by nlinarith [norm_nonneg φ]
 have ah : b ≤ 1 := by
  refine Real.sqrt_le_one.mpr ?_
  calc measureProb χ A ≤ measureProb χ univ := measureProb_le_measureProb_univ _ _
   _ = ‖χ‖ ^ 2 := measureProb_univ _
   _ ≤ 1 := by nlinarith [norm_nonneg χ]
 have ag := KB φ χ A
 rw [← aa, ← ab, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _)
  (Real.sqrt_nonneg _))]
 have : a + b ≤ 2 := by linarith
 calc (a + b) * |a - b| ≤ 2 * |a - b| :=
  mul_le_mul_of_nonneg_right this (abs_nonneg _)
  _ ≤ 2 * ‖φ - χ‖ := by linarith
omit step U ψ in
@[expose] def bLS (ι V W α:Type*) [Fintype ι] [Fintype V] [Fintype W]
 [DecidableEq ι]:Prop:=
 ∀(step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (U:ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ψ:ValueState ι V W),‖ψ‖ =1→
  ∀(H G:ι→α) (S:Finset ι),(∀x,x∉S→G x=H x)→
  ∀(T:ℕ) (aa:Finset (ι×V×W)),
   |gq step U ψ H T aa-gq step U ψ G T aa| ≤
    2*Real.sqrt ((T+1)*Bj step U ψ H S T)∧
    |Real.sqrt (gq step U ψ H T aa)-
     Real.sqrt (gq step U ψ G T aa)| ≤
     2*Real.sqrt ((T+1)*Bj step U ψ H S T)
omit step U ψ in
@[expose] def bLP (ι V W α Ω:Type*) [Fintype ι] [Fintype V] [Fintype W]
 [DecidableEq ι] [Fintype Ω]:Prop:=
 ∀(μ:PMF Ω) (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (U:Ω→ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ψ:Ω→ValueState ι V W),
  (∀ω,‖ψ ω‖ =1)→
  ∀(H G:Ω→ι→α) (S:Ω→Finset ι),(∀ω x,x∉S ω→G ω x=H ω x)→
  ∀(T:ℕ) (aa:Ω→Finset (ι×V×W)),
   |(∑ω,(μ ω).toReal*gq step (U ω) (ψ ω) (H ω) T (aa ω))-
    ∑ω,(μ ω).toReal*gq step (U ω) (ψ ω) (G ω) T (aa ω)| ≤
    2*Real.sqrt ((T+1)* ∑ω,(μ ω).toReal*Bj step (U ω) (ψ ω) (H ω) (S ω) T)
omit [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι] in
theorem CQ {Ω:Type*} [Fintype Ω] (μ:PMF Ω) (a b F:Ω→ℝ) {c:ℝ}
 (af:0≤c) (ab: ∀ω,0≤F ω) (h: ∀ω,|a ω-b ω| ≤c*Real.sqrt (F ω)):
 |(∑ω,(μ ω).toReal*a ω)- ∑ω,(μ ω).toReal*b ω| ≤
  c*Real.sqrt (∑ω,(μ ω).toReal*F ω):=by
 set w:=fun ω=>(μ ω).toReal
 have aa: ∀ω,0≤w ω:=fun ω=>ENNReal.toReal_nonneg
 have ah: ∑ω,w ω=1:=Probability.PMF.sum_toReal μ
 have ag: ∑ω,w ω*Real.sqrt (F ω)≤Real.sqrt (∑ω,w ω*F ω):=by
  have h:=Real.sum_sqrt_mul_sqrt_le univ aa (fun ω=>mul_nonneg (aa ω) (ab ω))
  rw [ah,Real.sqrt_one,one_mul] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun ω _=>?_
  rw [Real.sqrt_mul (aa ω),←mul_assoc,Real.mul_self_sqrt (aa ω)]
 rw [←sum_sub_distrib]
 calc
  _≤ ∑ω,|w ω*a ω-w ω*b ω| :=abs_sum_le_sum_abs _ _
  _≤ ∑ω,w ω*(c*Real.sqrt (F ω)):=by
   refine sum_le_sum fun ω _=>?_
   rw [←mul_sub,abs_mul,abs_of_nonneg (aa ω)]
   exact mul_le_mul_of_nonneg_left (h ω) (aa ω)
  _=c* ∑ω,w ω*Real.sqrt (F ω):=by
   rw [mul_sum];exact sum_congr rfl fun ω _=>by ring
  _≤_:=mul_le_mul_of_nonneg_left ag af
end Cslib.Quantum.O2H
end
end
section
public section
namespace Cslib.Quantum.O2H
open Finset
open scoped BigOperators
variable {ι V W α:Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
@[expose] def bLT (ι V W α:Type*) [Fintype ι] [Fintype V] [Fintype W]
 [DecidableEq ι]:Prop:=
 ∀(step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (U:ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ψ:ValueState ι V W),‖ψ‖ =1→
  ∀(H:ι→α) (S:Finset ι) (T:ℕ),
   Bj step U ψ H S T≤4*T*Hk step U ψ H S T
@[expose] def bLV (ι V W α Ω:Type*) [Fintype ι] [Fintype V]
 [Fintype W] [DecidableEq ι] [Fintype Ω]:Prop:=
 ∀(μ:PMF Ω) (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (U:ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ψ:ValueState ι V W),‖ψ‖ =1→
  ∀(H:ι→α) (S:Ω→Finset ι) (p:ℝ),
   (∀x,∑ω,(μ ω).toReal*(if x∈S ω then 1 else 0)≤p)→
  ∀T:ℕ,∑ω,(μ ω).toReal*Bj step U ψ H (S ω) T≤4*T*p
omit [Fintype ι] [Fintype V] [Fintype W] in
theorem aqt (S:Finset ι) (a b:ValueState ι V W):
 eo S (a-projNotS S b)=eo S a:=by
 ext ⟨i,v,z⟩
 by_cases aa:i∈S<;>simp [aa]
omit [Fintype ι] [Fintype V] [Fintype W] in
theorem aqs (S:Finset ι) (a b:ValueState ι V W):
 projNotS S (a-projNotS S b)=projNotS S (a-b):=by
 ext ⟨i,v,z⟩
 by_cases aa:i∈S<;>simp [aa]
theorem aqr (S:Finset ι) (a b:ValueState ι V W):
 2* ‖a-projNotS S b‖ ^2+ ‖eo S b‖ ^2≤2* ‖a-b‖ ^2+4* ‖eo S a‖ ^2:=by
 have aa:=Q1 S (a-projNotS S b)
 have ab:=Q1 S (a-b)
 rw [aqt,aqs] at aa
 have af: ‖eo S b‖ ≤ ‖eo S a‖ + ‖eo S (a-b)‖ :=by
  have:eo S b=eo S a-eo S (a-b):=by rw [map_sub];abel
  rw [this];exact norm_sub_le _ _
 nlinarith [norm_nonneg (eo S b),norm_nonneg (eo S a),norm_nonneg (eo S (a-b)),
  sq_nonneg (‖eo S a‖ - ‖eo S (a-b)‖)]
variable (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (U:ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ψ:ValueState ι V W)
end Cslib.Quantum.O2H
end
end
section
public section
namespace Cslib.Quantum
open Finset OracleComp
open scoped BigOperators
namespace MeasuredPrefix
variable {ι D V W:Type} [Fintype ι] [Fintype V] [Fintype W]
variable [DecidableEq ι]
variable (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ:ValueState ι V W)
omit [DecidableEq ι] in
omit step ψ in
@[expose] def ServicesAgree (H aa:ι→D) {B} [Fintype B]:MeasuredPrefix ι D V W B→Prop
 | .start=>True
 | .localGate (history:=_) p _=>p.ServicesAgree H aa
 | .coherent (history:=_) p _ _=>p.ServicesAgree H aa
 | .measure (history:=_) (labels:=_) (eqLabel:=_) p _=>p.ServicesAgree H aa
 | .service (history:=_) (labels:=_) (eqLabel:=_) p ab _ _=>
  p.ServicesAgree H aa∧ ∀b,evalPure aa (ab b)=evalPure H (ab b)
omit step ψ in
@[expose] def ServicesAvoid (H:ι→D) (S:Finset ι) {B} [Fintype B]:
 MeasuredPrefix ι D V W B→Prop
 | .start=>True
 | .localGate (history:=_) p _=>p.ServicesAvoid H S
 | .coherent (history:=_) p _ _=>p.ServicesAvoid H S
 | .measure (history:=_) (labels:=_) (eqLabel:=_) p _=>p.ServicesAvoid H S
 | .service (history:=_) (labels:=_) (eqLabel:=_) p aa _ _=>
  p.ServicesAvoid H S∧ ∀b,∀i∈queriesWith H (aa b),i∉S
@[expose] noncomputable def serviceFindCost (H:ι→D) (S:Finset ι) {B} [Fintype B]:
 MeasuredPrefix ι D V W B→ℝ
 | .start=>0
 | .localGate (history:=_) p _=>p.serviceFindCost H S
 | .coherent (history:=_) p _ _=>p.serviceFindCost H S
 | .measure (history:=_) (labels:=_) (eqLabel:=_) p _=>p.serviceFindCost H S
 | .service (history:=_) (labels:=_) (eqLabel:=_) p aa _ _=>
  p.serviceFindCost H S+Real.sqrt (2* ∑b,
   if∃i∈queriesWith H (aa b),i∈S then‖p.state step ψ H b‖ ^2 else 0)
end MeasuredPrefix
namespace O2H
open MeasuredPrefix
@[expose] def aqg (ι D V W:Type) [Fintype ι] [Fintype V] [Fintype W]
 [DecidableEq ι]:Prop:=
 ∀(step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ:ValueState ι V W),
  ‖ψ‖ =1→ ∀{B:Type} [Fintype B] (p:MeasuredPrefix ι D V W B) (H aa:ι→D)
  (S:Finset ι),(∀x,x∉S→aa x=H x)→p.ServicesAgree H aa→
  ∀(T:ℕ),p.queryCount≤T→ ∀(ab:Finset (B×(ι×V×W))),
   |p.acceptProb step ψ H ab-p.acceptProb step ψ aa ab| ≤
    2*T*Real.sqrt (p.findProb step ψ H S T)∧
    |Real.sqrt (p.acceptProb step ψ H ab)-Real.sqrt (p.acceptProb step ψ aa ab)| ≤
     2*T*Real.sqrt (p.findProb step ψ H S T)
@[expose] def bLJ (ι D V W:Type) [Fintype ι] [Fintype V] [Fintype W]
 [DecidableEq ι]:Prop:=
 ∀(step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ:ValueState ι V W),
  ‖ψ‖ =1→ ∀{B:Type} [Fintype B] (p:MeasuredPrefix ι D V W B) (H aa:ι→D)
  (S:Finset ι),(∀x,x∉S→aa x=H x)→p.ServicesAgree H aa→
  ∀(T:ℕ),p.queryCount≤T→ ∀(ab:Finset (B×(ι×V×W))),
   |p.acceptProb step ψ H ab-p.acceptProb step ψ aa ab| ≤
    2*T*Real.sqrt (p.findProb step ψ aa S T)
@[expose] def bLI (ι D V W:Type) [Fintype ι] [Fintype V] [Fintype W]
 [DecidableEq ι]:Prop:=
 ∀(step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ:ValueState ι V W),
  ‖ψ‖ =1→ ∀{B:Type} [Fintype B] (p:MeasuredPrefix ι D V W B) (H ab:ι→D)
  (S:Finset ι),(∀x,x∉S→ab x=H x)→
  ∀(T:ℕ),p.queryCount≤T→ ∀(aa:Finset (B×(ι×V×W))),
   |p.acceptProb step ψ H aa-p.acceptProb step ψ ab aa| ≤
    2*T*Real.sqrt (p.findProb step ψ H S T)+p.serviceFindCost step ψ H S∧
    |Real.sqrt (p.acceptProb step ψ H aa)-Real.sqrt (p.acceptProb step ψ ab aa)| ≤
     2*T*Real.sqrt (p.findProb step ψ H S T)+p.serviceFindCost step ψ H S
@[expose] def aqh (ι D V W Ω:Type) [Fintype ι] [Fintype V]
 [Fintype W] [DecidableEq ι] [Fintype Ω]:Prop:=
 ∀(μ:PMF Ω) (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (ψ:Ω→ValueState ι V W),(∀ω,‖ψ ω‖ =1)→
  ∀{B:Type} [Fintype B] (p:Ω→MeasuredPrefix ι D V W B) (H aa:Ω→ι→D)
  (S:Ω→Finset ι),(∀ω x,x∉S ω→aa ω x=H ω x)→
  (∀ω,(p ω).ServicesAgree (H ω) (aa ω))→
  ∀(T:ℕ),(∀ω,(p ω).queryCount≤T)→ ∀(ab:Ω→Finset (B×(ι×V×W))),
   |(∑ω,(μ ω).toReal*(p ω).acceptProb step (ψ ω) (H ω) (ab ω))-
    ∑ω,(μ ω).toReal*(p ω).acceptProb step (ψ ω) (aa ω) (ab ω)| ≤
    2*T*Real.sqrt (∑ω,(μ ω).toReal*(p ω).findProb step (ψ ω) (H ω) (S ω) T)
@[expose] def bLR (ι D V W:Type) [Fintype ι] [Fintype V]
 [Fintype W] [DecidableEq ι]:Prop:=
 ∀(step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ:ValueState ι V W),
  ‖ψ‖ =1→ ∀{B:Type} [Fintype B] (p:MeasuredPrefix ι D V W B) (H G:ι→D)
  (S:Finset ι),(∀x,x∉S→G x=H x)→p.ServicesAgree H G→
  ∀(T:ℕ),p.queryCount≤T→ ∀(aa:Finset (B×(ι×V×W))),
   |p.acceptProb step ψ H aa-p.acceptProb step ψ G aa| ≤
    2*Real.sqrt ((T+1)*p.findProbSC step ψ H S)∧
    |Real.sqrt (p.acceptProb step ψ H aa)-Real.sqrt (p.acceptProb step ψ G aa)| ≤
     2*Real.sqrt ((T+1)*p.findProbSC step ψ H S)
@[expose] def bLQ (ι D V W Ω:Type) [Fintype ι] [Fintype V]
 [Fintype W] [DecidableEq ι] [Fintype Ω]:Prop:=
 ∀(μ:PMF Ω) (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (ψ:Ω→ValueState ι V W),(∀ω,‖ψ ω‖ =1)→
  ∀{B:Type} [Fintype B] (p:Ω→MeasuredPrefix ι D V W B) (H G:Ω→ι→D)
  (S:Ω→Finset ι),(∀ω x,x∉S ω→G ω x=H ω x)→
  (∀ω,(p ω).ServicesAgree (H ω) (G ω))→
  ∀(T:ℕ),(∀ω,(p ω).queryCount≤T)→ ∀(aa:Ω→Finset (B×(ι×V×W))),
   |(∑ω,(μ ω).toReal*(p ω).acceptProb step (ψ ω) (H ω) (aa ω))-
    ∑ω,(μ ω).toReal*(p ω).acceptProb step (ψ ω) (G ω) (aa ω)| ≤
    2*Real.sqrt ((T+1)* ∑ω,(μ ω).toReal*(p ω).findProbSC step (ψ ω) (H ω) (S ω))
end O2H
namespace MeasuredPrefix
variable {ι D V W:Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
variable (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ:ValueState ι V W)
omit [DecidableEq ι] in
@[expose] noncomputable def ap9 (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) :
 ℕ → MeasuredPrefix ι D V W Unit
 | 0 => .localGate .start fun _ => U 0
 | t + 1 => .coherent (ap9 U t) (fun _ => true) fun _ => U (t + 1)
variable (U:ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W)
@[expose] def bLF (aa:Finset (ι×V×W)):Finset (Unit×(ι×V×W)):=
 univ×ˢaa
theorem aqb (H : ι → D) {B} [Fintype B] (p : MeasuredPrefix ι D V W B) (b : B) :
 p.statePunct step ψ H ∅ b = p.state step ψ H b := by
 induction p with
 | start => rfl
 | localGate p g aa => simp [statePunct, state, aa]
 | coherent p af ag aa =>
  have h : ∀ φ : ValueState ι V W, O2H.projNotS (∅ : Finset ι) φ = φ := fun φ => by
   ext x; simp
  simp [statePunct, state, aa, h]
 | measure p ah aa => obtain ⟨b, m⟩ := b; simp [statePunct, state, aa]
 | service p ai K ab aa => obtain ⟨b, r⟩ := b; simp [statePunct, state, aa]
end MeasuredPrefix
namespace O2H
open MeasuredPrefix
variable {ι D V W:Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
end O2H
namespace MeasuredPrefix
variable {ι D V W:Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
variable (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ:ValueState ι V W)
omit [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι] in
theorem QZ {J E:Type} [Fintype J] [NormedAddCommGroup E] (u w:J→E)
 {d e:ℝ} (ag:0≤d) (ah:0≤e) (ai: ∑j,‖u j‖ ^2≤d^2)
 (ak: ∑j,‖w j‖ ^2≤e^2): ∑j,‖u j+w j‖ ^2≤(d+e)^2:=by
 let aa (x:J→E):PiLp 2 (fun _:J=>E):=WithLp.toLp 2 x
 have ab (x:J→E): ‖aa x‖ ^2= ∑j,‖x j‖ ^2:=by
  simp [aa,PiLp.norm_sq_eq_of_L2]
 have af:aa (u+w)=aa u+aa w:=rfl
 have aj:=(sq_le_sq₀ (norm_nonneg _) ag).mp ((ab u).trans_le ai)
 have al:=(sq_le_sq₀ (norm_nonneg _) ah).mp ((ab w).trans_le ak)
 have h:=pow_le_pow_left₀ (norm_nonneg _)
  ((norm_add_le (aa u) (aa w)).trans (add_le_add aj al)) 2
 rw [←af,ab] at h
 simpa using h
omit [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι] in
theorem ZX {a F m : ℝ} {n : ℕ} (ak : 0 ≤ a) (aj : 0 ≤ F) (af : 0 ≤ m)
    (h : a ^ 2 ≤ n * F) : (a + Real.sqrt m) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * (F + m) := by
  set s := Real.sqrt m
  have al : 0 ≤ s := Real.sqrt_nonneg m
  have an : s ^ 2 = m := Real.sq_sqrt af
  push_cast
  rcases Nat.eq_zero_or_pos n with aa | ah
  · subst aa
    have : a = 0 := by
      have : a ^ 2 ≤ 0 := by simpa using h
      nlinarith
    subst this
    nlinarith
  · have ag : (0 : ℝ) < n := by exact_mod_cast ah
    have ab : (n : ℝ) * (2 * a * s) ≤ n * (F + n * s ^ 2) := by
      nlinarith [sq_nonneg (a - n * s)]
    have ai : 2 * a * s ≤ F + n * s ^ 2 := le_of_mul_le_mul_left ab ag
    nlinarith
omit [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι] in
theorem aqa (T:ℕ) {F:ℝ}:
 Real.sqrt (T*F)=T*Real.sqrt ((T:ℝ)⁻¹ *F):=by
 rcases Nat.eq_zero_or_pos T with ab|af
 ·simp [ab]
 ·have aa:(0:ℝ)<T:=by exact_mod_cast af
  rw [←Real.sqrt_sq aa.le,←Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq aa.le]
  congr 1
  field_simp
omit [DecidableEq ι] in
theorem g8 {B} [Fintype B] (p:MeasuredPrefix ι D V W B) (H:ι→D):
 p.outcomeIsometry step H ψ=WithLp.toLp 2 fun x=>(p.state step ψ H x.1).ofLp x.2:=by
 ext x;rfl
omit [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι] in
theorem ap5 {B κ:Type} [Fintype B] [Fintype κ] (φ:B→EuclideanSpace ℂ κ):
 ‖(WithLp.toLp 2 fun x:B×κ=>(φ x.1).ofLp x.2:EuclideanSpace ℂ (B×κ))‖ ^2=
  ∑b,‖φ b‖ ^2:=by
 simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
omit [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι] in
theorem Z0 {B κ:Type} [Fintype B] [Fintype κ]
 (φ χ:B→EuclideanSpace ℂ κ):
 ‖(WithLp.toLp 2 fun x:B×κ=>(φ x.1).ofLp x.2:EuclideanSpace ℂ (B×κ))-
  WithLp.toLp 2 fun x:B×κ=>(χ x.1).ofLp x.2‖ ^2= ∑b,‖φ b-χ b‖ ^2:=by
 simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,PiLp.sub_apply]
omit [DecidableEq ι] in
theorem ap7 {B} [Fintype B] (p:MeasuredPrefix ι D V W B)
 (H aa:ι→D):
 ‖p.outcomeIsometry step aa ψ-p.outcomeIsometry step H ψ‖ ^2=
  ∑b,‖p.state step ψ aa b-p.state step ψ H b‖ ^2:=by
 rw [g8,g8,Z0]
theorem EL {B} [Fintype B] (φ:B→ValueState ι V W) (aa:B→Bool)
 (S:Finset ι):
 measureProb (WithLp.toLp 2 fun x:B×(ι×V×W)=>(φ x.1).ofLp x.2:
  EuclideanSpace ℂ (B×(ι×V×W))) (findSet aa S)=
  ∑b,if aa b then‖O2H.eo S (φ b)‖ ^2 else 0:=by
 rw [measureProb,findSet,sum_filter,Fintype.sum_prod_type]
 refine sum_congr rfl fun b _=>?_
 cases h:aa b
 ·simp [h]
 ·rw [O2H.KC,measureProb,O2H.Bk,sum_filter]
  simp [h]
noncomputable def findAmp (H:ι→D) (S:Finset ι) {B} [Fintype B]:
 MeasuredPrefix ι D V W B→ℝ
 | .start=>0
 | .localGate (history:=_) p _=>p.findAmp H S
 | .coherent (history:=_) p aa _=>
  p.findAmp H S+Real.sqrt (measureProb (p.outcomeIsometry step H ψ) (findSet aa S))
 | .measure (history:=_) (labels:=_) (eqLabel:=_) p _=>p.findAmp H S
 | .service (history:=_) (labels:=_) (eqLabel:=_) p _ _ _=>p.findAmp H S
omit [DecidableEq ι] in
noncomputable def serviceGap (H aa:ι→D) {B} [Fintype B]:MeasuredPrefix ι D V W B→ℝ
 | .start=>0
 | .localGate (history:=_) p _=>p.serviceGap H aa
 | .coherent (history:=_) p _ _=>p.serviceGap H aa
 | .measure (history:=_) (labels:=_) (eqLabel:=_) p _=>p.serviceGap H aa
 | .service (history:=_) (labels:=_) (eqLabel:=_) p ab _ _=>
  p.serviceGap H aa+Real.sqrt (2* ∑b,
   if evalPure aa (ab b)=evalPure H (ab b) then 0 else‖p.state step ψ H b‖ ^2)
theorem QW (H:ι→D) (S:Finset ι) {B} [Fintype B]
 (p:MeasuredPrefix ι D V W B):0≤p.findSum step ψ H S:=by
 induction p with
 |start=>exact le_rfl
 |localGate p g aa=>exact aa
 |coherent p af ag aa=>exact add_nonneg aa (measureProb_nonneg _ _)
 |measure p ah aa=>exact aa
 |service p ai K ab aa=>exact aa
theorem Kz (H:ι→D) (S:Finset ι) {B} [Fintype B]
 (p:MeasuredPrefix ι D V W B):0≤p.findAmp step ψ H S:=by
 induction p<;>simp only [findAmp]<;>positivity
omit [DecidableEq ι] in
theorem QY (H aa:ι→D) {B} [Fintype B] (p:MeasuredPrefix ι D V W B):
 0≤p.serviceGap step ψ H aa:=by
 induction p<;>simp only [serviceGap]<;>positivity
theorem ap3 (H:ι→D) (S:Finset ι) {B} [Fintype B]
 (p:MeasuredPrefix ι D V W B) (T:ℕ):0≤p.findProb step ψ H S T:=
 mul_nonneg (by positivity) (QW step ψ H S p)
theorem ap1 (H:ι→D) (S:Finset ι) {B} [Fintype B]
 (p:MeasuredPrefix ι D V W B):
 p.findAmp step ψ H S^2≤p.queryCount*p.findSum step ψ H S:=by
 induction p with
 |start=>simp [findAmp,findSum]
 |localGate p g aa=>exact aa
 |coherent p af ag aa=>
  exact ZX (Kz step ψ H S p) (QW step ψ H S p)
   (measureProb_nonneg _ _) aa
 |measure p ah aa=>exact aa
 |service p ai K ab aa=>exact aa
theorem aqf (H:ι→D) (S:Finset ι) {B} [Fintype B]
 (p:MeasuredPrefix ι D V W B) (T:ℕ) (af:p.queryCount≤T):
 2*p.findAmp step ψ H S≤2*T*Real.sqrt (p.findProb step ψ H S T):=by
 have ab:=QW step ψ H S p
 have aa:p.findAmp step ψ H S≤Real.sqrt (T*p.findSum step ψ H S):=by
  refine Real.le_sqrt_of_sq_le ((ap1 step ψ H S p).trans ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast af) ab
 rw [aqa] at aa
 rw [findProb,mul_assoc]
 linarith
omit [DecidableEq ι] in
theorem ap_ (H ab:ι→D) {B} [Fintype B] (p:MeasuredPrefix ι D V W B)
 (h:p.ServicesAgree H ab):p.serviceGap step ψ H ab=0:=by
 induction p with
 |start=>rfl
 |localGate p g aa=>exact aa h
 |coherent p ag ah aa=>exact aa h
 |measure p ai aa=>exact aa h
 |service p aj K af aa=>simp [serviceGap,aa h.1,h.2]
omit [DecidableEq ι] in
theorem KA (H ab:ι→D) (S:Finset ι)
 (af: ∀x,x∉S→ab x=H x) {B} [Fintype B] (p:MeasuredPrefix ι D V W B)
 (h:p.ServicesAvoid H S):p.ServicesAgree H ab:=by
 induction p with
 |start=>trivial
 |localGate p g aa=>exact aa h
 |coherent p ai aj aa=>exact aa h
 |measure p ak aa=>exact aa h
 |service p ag K ah aa=>
  exact ⟨aa h.1,fun b=>(interpret_id_congr H ab (ag b) fun q hq=>af q (h.2 b q hq)).1⟩
theorem aqd (H aa:ι→D) (S:Finset ι) (av: ∀x,x∉S→aa x=H x)
 {B} [Fintype B] (p:MeasuredPrefix ι D V W B):
 ∑b,‖p.state step ψ aa b-p.state step ψ H b‖ ^2≤
  (2*p.findAmp step ψ H S+p.serviceGap step ψ H aa)^2:=by
 induction p with
 |start=>simp [state,findAmp,serviceGap]
 |localGate p g ah=>
  simpa only [state,findAmp,serviceGap,←map_sub,LinearIsometry.norm_map] using ah
 | @coherent B _ p ag aj ah=>
  have ao:0≤2*p.findAmp step ψ H S+p.serviceGap step ψ H aa:=by
   have:=Kz step ψ H S p;have:=QY step ψ H aa p;positivity
  set ai:=p.state step ψ aa
  set x:=p.state step ψ H
  set m:=measureProb (p.outcomeIsometry step H ψ) (findSet ag S)
  let u:B→ValueState ι V W:=fun b=>
   aj b (if ag b then valueOracle step aa (ai b) else ai b)-
    aj b (if ag b then valueOracle step aa (x b) else x b)
  let w:B→ValueState ι V W:=fun b=>
   aj b (if ag b then valueOracle step aa (x b) else x b)-
    aj b (if ag b then valueOracle step H (x b) else x b)
  have aq: ∑b,‖u b‖ ^2≤(2*p.findAmp step ψ H S+p.serviceGap step ψ H aa)^2:=by
   refine le_of_eq_of_le (sum_congr rfl fun b _=>?_) ah
   cases al:ag b<;>
    simp [u,al,←map_sub]
  have ar: ∑b,‖w b‖ ^2≤(2*Real.sqrt m)^2:=by
   rw [mul_pow,Real.sq_sqrt (measureProb_nonneg _ _),g8,
    EL,mul_sum]
   refine sum_le_sum fun b _=>?_
   cases al:ag b
   ·simp [w,al]
   ·simp only [w,al,↓reduceIte,←map_sub,LinearIsometry.norm_map]
    have h:=O2H.aqp step H aa S av (x b)
    nlinarith [norm_nonneg (valueOracle step aa (x b)-valueOracle step H (x b))]
  have an:=QZ u w ao (by positivity) aq ar
  simp only [state,findAmp,serviceGap]
  refine le_trans (le_of_eq (sum_congr rfl fun b _=>?_)) (an.trans (le_of_eq (by ring)))
  simp only [u,w,sub_add_sub_cancel,x,ai]
 | @measure B M _ _ _ p aA ah=>
  simpa only [state,findAmp,serviceGap,Fintype.sum_prod_type,←map_sub,
   sum_sq_norm_projOutcomes_fibers] using ah
 | @service B R _ _ _ p af K ay ah=>
  have ao:0≤2*p.findAmp step ψ H S+p.serviceGap step ψ H aa:=by
   have:=Kz step ψ H S p;have:=QY step ψ H aa p;positivity
  set ai:=p.state step ψ aa
  set x:=p.state step ψ H
  let u:B×R→ValueState ι V W:=fun ab=>
   if evalPure aa (af ab.1)=ab.2 then ai ab.1-x ab.1 else 0
  let w:B×R→ValueState ι V W:=fun ab=>
   (if evalPure aa (af ab.1)=ab.2 then x ab.1 else 0)-
    (if evalPure H (af ab.1)=ab.2 then x ab.1 else 0)
  have aq: ∑ab,‖u ab‖ ^2≤(2*p.findAmp step ψ H S+p.serviceGap step ψ H aa)^2:=by
   refine le_of_eq_of_le ?_ ah
   rw [Fintype.sum_prod_type]
   refine sum_congr rfl fun b _=>?_
   rw [Fintype.sum_eq_single (evalPure aa (af b)) fun r ax=>by simp [u,Ne.symm ax]]
   simp [u]
  have ar: ∑ab,‖w ab‖ ^2≤(Real.sqrt (2* ∑b,
   if evalPure aa (af b)=evalPure H (af b) then 0 else‖x b‖ ^2))^2:=by
   rw [Real.sq_sqrt (by positivity),Fintype.sum_prod_type,mul_sum]
   refine le_of_eq (sum_congr rfl fun b _=>?_)
   by_cases ak:evalPure aa (af b)=evalPure H (af b)
   ·simp [w,ak]
   ·rw [Fintype.sum_eq_add _ _ ak fun r ⟨au,aw⟩=>by simp [w,Ne.symm au,Ne.symm aw]]
    simp [w,ak,Ne.symm ak]
    ring
  have an:=QZ u w ao (Real.sqrt_nonneg _) aq ar
  rw [Fintype.sum_prod_type] at an
  rw [Fintype.sum_prod_type]
  simp only [state,findAmp,serviceGap]
  refine le_trans (le_of_eq (sum_congr rfl fun b _=>sum_congr rfl fun r _=>?_))
   (an.trans (le_of_eq (by ring)))
  simp only [u,w,x,ai]
  congr 2
  split_ifs<;>abel
theorem ap6 (H aa:ι→D) (S:Finset ι)
 (ab: ∀x,x∉S→aa x=H x) {B} [Fintype B] (p:MeasuredPrefix ι D V W B):
 ‖p.outcomeIsometry step aa ψ-p.outcomeIsometry step H ψ‖ ≤
  2*p.findAmp step ψ H S+p.serviceGap step ψ H aa:=by
 have af:0≤2*p.findAmp step ψ H S+p.serviceGap step ψ H aa:=by
  have:=Kz step ψ H S p;have:=QY step ψ H aa p;positivity
 refine (sq_le_sq₀ (norm_nonneg _) af).mp ?_
 rw [ap7]
 exact aqd step ψ H aa S ab p
omit [DecidableEq ι] in
theorem Hj (aa: ‖ψ‖ =1) {B} [Fintype B] (p:MeasuredPrefix ι D V W B)
 (H:ι→D): ‖p.outcomeIsometry step H ψ‖ =1:=
 ((p.outcomeIsometry step H).norm_map ψ).trans aa
noncomputable def findSumSC (H:ι→D) (S:Finset ι) {B} [Fintype B]:
 MeasuredPrefix ι D V W B→ℝ
 | .start=>0
 | .localGate (history:=_) p _=>p.findSumSC H S
 | .coherent (history:=_) p aa _=>
  p.findSumSC H S+measureProb (p.punctVec step ψ H S) (findSet aa S)
 | .measure (history:=_) (labels:=_) (eqLabel:=_) p _=>p.findSumSC H S
 | .service (history:=_) (labels:=_) (eqLabel:=_) p _ _ _=>p.findSumSC H S
noncomputable def findAmpSC (H:ι→D) (S:Finset ι) {B} [Fintype B]:
 MeasuredPrefix ι D V W B→ℝ
 | .start=>0
 | .localGate (history:=_) p _=>p.findAmpSC H S
 | .coherent (history:=_) p aa _=>
  p.findAmpSC H S+Real.sqrt (measureProb (p.punctVec step ψ H S) (findSet aa S))
 | .measure (history:=_) (labels:=_) (eqLabel:=_) p _=>p.findAmpSC H S
 | .service (history:=_) (labels:=_) (eqLabel:=_) p _ _ _=>p.findAmpSC H S
theorem y0 (H:ι→D) (S:Finset ι) {B} [Fintype B]
 (p:MeasuredPrefix ι D V W B):0≤p.findSumSC step ψ H S:=by
 induction p with
 |start=>exact le_rfl
 |localGate p g aa=>exact aa
 |coherent p af ag aa=>exact add_nonneg aa (measureProb_nonneg _ _)
 |measure p ah aa=>exact aa
 |service p ai K ab aa=>exact aa
theorem ZY (H:ι→D) (S:Finset ι) {B} [Fintype B]
 (p:MeasuredPrefix ι D V W B):0≤p.findAmpSC step ψ H S:=by
 induction p<;>simp only [findAmpSC]<;>positivity
theorem ap0 (H:ι→D) (S:Finset ι) {B} [Fintype B]
 (p:MeasuredPrefix ι D V W B):
 p.findAmpSC step ψ H S^2≤p.queryCount*p.findSumSC step ψ H S:=by
 induction p with
 |start=>simp [findAmpSC,findSumSC]
 |localGate p g aa=>exact aa
 |coherent p af ag aa=>
  exact ZX (ZY step ψ H S p) (y0 step ψ H S p)
   (measureProb_nonneg _ _) aa
 |measure p ah aa=>exact aa
 |service p ai K ab aa=>exact aa
theorem y2 {B} [Fintype B] (p:MeasuredPrefix ι D V W B) (H:ι→D) (S:Finset ι):
 p.punctVec step ψ H S=WithLp.toLp 2 fun x=>(p.statePunct step ψ H S x.1).ofLp x.2:=by
 ext x;rfl
theorem Z4 (H:ι→D) (S:Finset ι) {B} [Fintype B]
 (p:MeasuredPrefix ι D V W B):
 ∑b,‖p.statePunct step ψ H S b‖ ^2= ‖ψ‖ ^2-p.findSumSC step ψ H S:=by
 induction p with
 |start=>simp [statePunct,findSumSC]
 |localGate p g aa=>simpa only [statePunct,findSumSC,LinearIsometry.norm_map] using aa
 | @coherent B _ p ab ai aa=>
  simp only [statePunct,findSumSC]
  rw [y2,EL,←sub_sub,←aa,←sum_sub_distrib]
  refine sum_congr rfl fun b _=>?_
  cases aj:ab b
  ·simp
  ·simp only [↓reduceIte,LinearIsometry.norm_map,LinearIsometryEquiv.norm_map]
   linarith [O2H.Q1 S (p.statePunct step ψ H S b)]
 | @measure B M _ _ _ p ak aa=>
  simpa only [statePunct,findSumSC,Fintype.sum_prod_type,
   sum_sq_norm_projOutcomes_fibers] using aa
 | @service B R _ _ _ p ag K ah aa=>
  rw [Fintype.sum_prod_type]
  simp only [statePunct,findSumSC]
  rw [←aa]
  refine sum_congr rfl fun b _=>?_
  rw [Fintype.sum_eq_single (evalPure H (ag b)) fun r af=>by simp [Ne.symm af]]
  simp
theorem yZ (aa: ‖ψ‖ =1) (H:ι→D) (S:Finset ι) {B} [Fintype B]
 (p:MeasuredPrefix ι D V W B):p.findProbSC step ψ H S=p.findSumSC step ψ H S:=by
 rw [findProbSC,Z4,aa]
 ring
theorem ap8 (aa: ‖ψ‖ =1) (H:ι→D) (S:Finset ι) {B} [Fintype B]
 (p:MeasuredPrefix ι D V W B): ‖p.punctVec step ψ H S‖ ≤1:=by
 have h: ‖p.punctVec step ψ H S‖ ^2≤1:=by
  rw [y2,ap5,Z4,aa]
  linarith [y0 step ψ H S p]
 nlinarith [norm_nonneg (p.punctVec step ψ H S)]
theorem aqe (H:ι→D) (S:Finset ι) {B} [Fintype B]
 (p:MeasuredPrefix ι D V W B):
 ∑b,‖p.state step ψ H b-p.statePunct step ψ H S b‖ ^2≤p.findAmpSC step ψ H S^2:=by
 induction p with
 |start=>simp [state,statePunct,findAmpSC]
 |localGate p g ab=>
  simpa only [state,statePunct,findAmpSC,←map_sub,LinearIsometry.norm_map] using ab
 | @coherent B _ p aa af ab=>
  set x:=p.state step ψ H
  set y:=p.statePunct step ψ H S
  set m:=measureProb (p.punctVec step ψ H S) (findSet aa S)
  let u:B→ValueState ι V W:=fun b=>
   af b (if aa b then valueOracle step H (x b) else x b)-
    af b (if aa b then valueOracle step H (y b) else y b)
  let w:B→ValueState ι V W:=fun b=>
   af b (if aa b then valueOracle step H (y b) else y b)-
    af b (if aa b then valueOracle step H (O2H.projNotS S (y b)) else y b)
  have ai: ∑b,‖u b‖ ^2≤p.findAmpSC step ψ H S^2:=by
   refine le_of_eq_of_le (sum_congr rfl fun b _=>?_) ab
   cases ag:aa b<;>
    simp [u,ag,←map_sub]
  have aj: ∑b,‖w b‖ ^2≤(Real.sqrt m)^2:=by
   rw [Real.sq_sqrt (measureProb_nonneg _ _),y2,EL]
   refine le_of_eq (sum_congr rfl fun b _=>?_)
   cases ag:aa b
   ·simp [w,ag]
   ·simp only [w,ag,↓reduceIte,←map_sub,LinearIsometry.norm_map,
    LinearIsometryEquiv.norm_map]
    have h:y b-O2H.projNotS S (y b)=O2H.eo S (y b):=by
     rw [sub_eq_iff_eq_add]
     exact (projOutcomes_add_projOutcomes_not (fun x:ι×V×W=>x.1∈S) (y b)).symm
    rw [h]
  have ak:=QZ u w (ZY step ψ H S p) (Real.sqrt_nonneg _) ai aj
  simp only [state,statePunct,findAmpSC]
  refine le_trans (le_of_eq (sum_congr rfl fun b _=>?_)) ak
  simp only [u,w,sub_add_sub_cancel,x,y]
 | @measure B M _ _ _ p ao ab=>
  simpa only [state,statePunct,findAmpSC,Fintype.sum_prod_type,←map_sub,
   sum_sq_norm_projOutcomes_fibers] using ab
 | @service B R _ _ _ p al K an ab=>
  rw [Fintype.sum_prod_type]
  simp only [state,statePunct,findAmpSC]
  refine le_of_eq_of_le (sum_congr rfl fun b _=>?_) ab
  rw [Fintype.sum_eq_single (evalPure H (al b)) fun r ah=>by simp [Ne.symm ah]]
  simp
theorem QX (ab: ‖ψ‖ =1) (H:ι→D) (S:Finset ι) {B} [Fintype B]
 (p:MeasuredPrefix ι D V W B) (T:ℕ) (aa:p.queryCount≤T):
 ‖p.outcomeIsometry step H ψ-p.punctVec step ψ H S‖ ≤
  Real.sqrt (T*p.findProbSC step ψ H S):=by
 refine Real.le_sqrt_of_sq_le ?_
 rw [g8,y2,Z0,yZ step ψ ab]
 refine (aqe step ψ H S p).trans
  ((ap0 step ψ H S p).trans ?_)
 exact mul_le_mul_of_nonneg_right (by exact_mod_cast aa) (y0 step ψ H S p)
theorem Z2 (H G:ι→D) (S:Finset ι) (ab: ∀x,x∉S→G x=H x)
 {B} [Fintype B] (p:MeasuredPrefix ι D V W B) (h:p.ServicesAgree H G) (b:B):
 p.statePunct step ψ G S b=p.statePunct step ψ H S b:=by
 induction p with
 |start=>rfl
 |localGate p g aa=>simp only [statePunct,aa h]
 |coherent p ag ah aa=>
  simp only [statePunct,aa h,O2H.aqA step H G S ab]
 |measure p ai aa=>obtain ⟨b,m⟩:=b;simp only [statePunct,aa h]
 |service p aj K af aa=>
  obtain ⟨b,r⟩:=b;simp only [statePunct,aa h.1,h.2 b]
end MeasuredPrefix
namespace O2H
open MeasuredPrefix
variable {ι D V W:Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
theorem aqq:aqg ι D V W:=by
 intro step ψ ag B _ p H aa S ai aj T ah ab
 have af: ‖p.outcomeIsometry step H ψ-p.outcomeIsometry step aa ψ‖ ≤
  2*T*Real.sqrt (p.findProb step ψ H S T):=by
  rw [norm_sub_rev]
  have h:=ap6 step ψ H aa S ai p
  rw [ap_ step ψ H aa p aj,add_zero] at h
  exact h.trans (aqf step ψ H S p T ah)
 exact ⟨(abs_measureProb_sub_le_norm_sub (Hj step ψ ag p H)
  (Hj step ψ ag p aa) ab).trans af,
  (KB _ _ ab).trans af⟩
theorem Z8 (Ω:Type) [Fintype Ω]:
 aqh ι D V W Ω:=by
 intro μ step ψ ai B _ p H aa S ag ah T af ab
 exact CQ μ _ _ _ (by positivity)
  (fun ω=>MeasuredPrefix.ap3 step (ψ ω) (H ω) (S ω) (p ω) T)
  (fun ω=>(aqq step (ψ ω) (ai ω) (p ω) (H ω) (aa ω) (S ω) (ag ω)
   (ah ω) T (af ω) (ab ω)).1)
theorem aqy {step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)}
 {ψ:ValueState ι V W} (ab: ‖ψ‖ =1) {B:Type} [Fintype B] (p:MeasuredPrefix ι D V W B)
 (H:ι→D) (S:Finset ι) (T:ℕ) (af:p.queryCount≤T)
 (aa:Finset (B×(ι×V×W))):
 |p.acceptProb step ψ H aa-p.rightProbSC step ψ H S aa| ≤
  2*Real.sqrt (T*p.findProbSC step ψ H S)∧
  |Real.sqrt (p.acceptProb step ψ H aa)-Real.sqrt (p.rightProbSC step ψ H S aa)| ≤
   Real.sqrt (T*p.findProbSC step ψ H S):=by
 have ag:=QX step ψ ab H S p T af
 refine ⟨?_,(KB _ _ aa).trans ag⟩
 refine (aqm (Hj step ψ ab p H).le
  (ap8 step ψ ab H S p) aa).trans ?_
 linarith
theorem bL1:SemiClassicalO2HPrefix ι D V W:=by
 intro step ψ aa B _ p H S T ah ab
 have aj:0≤p.findProbSC step ψ H S:=by
  rw [yZ step ψ aa];exact y0 step ψ H S p
 have ai:Real.sqrt (T*p.findProbSC step ψ H S)≤
  Real.sqrt ((T+1)*p.findProbSC step ψ H S):=Real.sqrt_le_sqrt (by nlinarith)
 obtain ⟨af,ag⟩:=aqy aa p H S T ah ab
 exact ⟨af.trans (by linarith),ag.trans ai⟩
theorem Z6 {step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)}
 {ψ:ValueState ι V W} (ag: ‖ψ‖ =1) {B:Type} [Fintype B] (p:MeasuredPrefix ι D V W B)
 (H G:ι→D) (S:Finset ι) (ab: ∀x,x∉S→G x=H x) (af:p.ServicesAgree H G)
 (T:ℕ) (aa:p.queryCount≤T):
 ‖p.outcomeIsometry step H ψ-p.outcomeIsometry step G ψ‖ ≤
  2*Real.sqrt (T*p.findProbSC step ψ H S):=by
 have ai:p.punctVec step ψ G S=p.punctVec step ψ H S:=by
  rw [y2,y2]
  simp only [Z2 step ψ H G S ab p af]
 have ah:p.findProbSC step ψ G S=p.findProbSC step ψ H S:=by
  simp only [MeasuredPrefix.findProbSC,Z2 step ψ H G S ab p af]
 have aj:=QX step ψ ag H S p T aa
 have hG:=QX step ψ ag G S p T aa
 rw [ai,ah] at hG
 calc
  _= ‖(p.outcomeIsometry step H ψ-p.punctVec step ψ H S)-
   (p.outcomeIsometry step G ψ-p.punctVec step ψ H S)‖ :=by congr 1;abel
  _≤_:=norm_sub_le _ _
  _≤_:=by linarith
end O2H
namespace MeasuredPrefix
variable {ι D V W:Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
end MeasuredPrefix
namespace O2H
open MeasuredPrefix
@[expose] noncomputable def bLW:MeasuredPrefix Bool Bool Bool Unit ((Unit×Bool)×Bool):=
 .coherent
  (.measure
   (.service .start (fun _=>OracleComp.query (spec:=fun _:Bool=>Bool) false) 1
    fun _=>OracleComp.IsCostBounded.query false)
   fun _ x=>x.2.1)
  (fun _=>true) fun _=>LinearIsometry.id
@[expose] noncomputable def bLY:ValueState Bool Bool Unit:=
 WithLp.toLp 2 fun x=>if x.2.1 then (if x.1 then (5/13:ℂ) else 12/13) else 0
end O2H
namespace O2H
open MeasuredPrefix
@[expose] def aql (ι D V W Ω:Type) [Fintype ι] [Fintype V]
 [Fintype W] [DecidableEq ι] [Fintype Ω]:Prop:=
 ∀(μ:PMF Ω) (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (ψ:ValueState ι V W),‖ψ‖ =1→ ∀{B:Type} [Fintype B] (p:MeasuredPrefix ι D V W B)
  (H:ι→D) (S:Ω→Finset ι) (q:ℝ),
   (∀x,∑ω,(μ ω).toReal*(if x∈S ω then 1 else 0)≤q)→
  ∀T:ℕ,p.queryCount≤T→ ∑ω,(μ ω).toReal*p.findProbSC step ψ H (S ω)≤4*T*q
@[expose] def aqk (ι D V W Ω₁ Ω₂:Type) [Fintype ι]
 [Fintype V] [Fintype W] [DecidableEq ι] [Fintype Ω₁] [Fintype Ω₂]:Prop:=
 ∀(ν:PMF Ω₁) (μ:Ω₁→PMF Ω₂) (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (ψ:Ω₁→ValueState ι V W),(∀aa,‖ψ aa‖ =1)→
  ∀{B:Type} [Fintype B] (p:Ω₁→MeasuredPrefix ι D V W B) (H:Ω₁→ι→D)
  (S:Ω₁→Ω₂→Finset ι) (q:ℝ),
   (∀aa x,∑ab,(μ aa ab).toReal*(if x∈S aa ab then 1 else 0)≤q)→
  ∀T:ℕ,(∀aa,(p aa).queryCount≤T)→
   ∑aa,(ν aa).toReal* ∑ab,(μ aa ab).toReal*
    (p aa).findProbSC step (ψ aa) (H aa) (S aa ab)≤4*T*q
@[expose] def aqi (ι D V W Ω₁ Ω₂:Type) [Fintype ι]
 [Fintype V] [Fintype W] [DecidableEq ι] [Fintype Ω₁] [Fintype Ω₂]:Prop:=
 ∀(ν:PMF Ω₁) (μ:Ω₁→PMF Ω₂) (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (ψ:Ω₁→ValueState ι V W),(∀aa,‖ψ aa‖ =1)→
  ∀{B:Type} [Fintype B] (p:Ω₁→MeasuredPrefix ι D V W B) (H:Ω₁→ι→D)
  (G:Ω₁→Ω₂→ι→D) (S:Ω₁→Ω₂→Finset ι) (q:ℝ),
   (∀aa ab x,x∉S aa ab→G aa ab x=H aa x)→
   (∀aa ab,(p aa).ServicesAgree (H aa) (G aa ab))→
   (∀aa x,∑ab,(μ aa ab).toReal*(if x∈S aa ab then 1 else 0)≤q)→
  ∀T:ℕ,(∀aa,(p aa).queryCount≤T)→
  ∀af:Ω₁→Ω₂→Finset (B×(ι×V×W)),
   |(∑aa,(ν aa).toReal* ∑ab,(μ aa ab).toReal*
    (p aa).acceptProb step (ψ aa) (H aa) (af aa ab))-
    ∑aa,(ν aa).toReal* ∑ab,(μ aa ab).toReal*
     (p aa).acceptProb step (ψ aa) (G aa ab) (af aa ab)| ≤
    4*T*Real.sqrt q
end O2H
namespace MeasuredPrefix
variable {ι D V W:Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
variable (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ:ValueState ι V W)
theorem Z1 (H:ι→D) (S:Finset ι) {B} [Fintype B]
 (p:MeasuredPrefix ι D V W B):
 2* ∑b,‖p.state step ψ H b-p.statePunct step ψ H S b‖ ^2+p.findSumSC step ψ H S≤
  4*p.findSum step ψ H S:=by
 induction p with
 |start=>simp [state,statePunct,findSumSC,findSum]
 |localGate p g aa=>
  simpa only [state,statePunct,findSumSC,findSum,←map_sub,LinearIsometry.norm_map]
   using aa
 | @coherent B _ p ab ag aa=>
  set x:=p.state step ψ H
  set y:=p.statePunct step ψ H S
  simp only [state,statePunct,findSumSC,findSum]
  rw [y2,g8,EL,EL]
  have hstep: ∀b,2* ‖ag b (if ab b then valueOracle step H (x b) else x b)-
   ag b (if ab b then valueOracle step H (O2H.projNotS S (y b)) else y b)‖ ^2+
   (if ab b then‖O2H.eo S (y b)‖ ^2 else 0)≤
   2* ‖x b-y b‖ ^2+4*(if ab b then‖O2H.eo S (x b)‖ ^2 else 0):=by
   intro b
   cases ak:ab b
   ·simp [←map_sub]
   ·simp only [↓reduceIte,←map_sub,LinearIsometry.norm_map,LinearIsometryEquiv.norm_map]
    exact O2H.aqr S (x b) (y b)
  have ai:=sum_le_sum fun b (_:b∈univ)=>hstep b
  simp only [sum_add_distrib,←mul_sum] at ai
  linarith
 | @measure B M _ _ _ p al aa=>
  simpa only [state,statePunct,findSumSC,findSum,Fintype.sum_prod_type,←map_sub,
   sum_sq_norm_projOutcomes_fibers] using aa
 | @service B R _ _ _ p af K aj aa=>
  rw [Fintype.sum_prod_type]
  simp only [state,statePunct,findSumSC,findSum]
  have h: ∀b,∑r,‖(if evalPure H (af b)=r then p.state step ψ H b else 0)-
   (if evalPure H (af b)=r then p.statePunct step ψ H S b else 0)‖ ^2=
   ‖p.state step ψ H b-p.statePunct step ψ H S b‖ ^2:=by
   intro b
   rw [Fintype.sum_eq_single (evalPure H (af b)) fun r ah=>by simp [Ne.symm ah]]
   simp
  simp only [h]
  exact aa
theorem ap4 (H:ι→D) (S:Finset ι) {B} [Fintype B]
 (p:MeasuredPrefix ι D V W B) (h:p.queryCount=0):p.findSum step ψ H S=0:=by
 induction p with
 |start=>rfl
 |localGate p g aa=>exact aa h
 |coherent p af ag aa=>simp [queryCount] at h
 |measure p ah aa=>exact aa h
 |service p ai K ab aa=>exact aa h
theorem ap2 (ai: ‖ψ‖ =1) (H:ι→D) (S:Finset ι) {B}
 [Fintype B] (p:MeasuredPrefix ι D V W B) (T:ℕ) (ab:p.queryCount≤T):
 p.findProbSC step ψ H S≤4*T*p.findProb step ψ H S T:=by
 have h:=Z1 step ψ H S p
 have ak:0≤ ∑b,‖p.state step ψ H b-p.statePunct step ψ H S b‖ ^2:=by positivity
 rw [yZ step ψ ai]
 rcases Nat.eq_zero_or_pos T with aa|ag
 ·subst aa
  have aj:=ap4 step ψ H S p (Nat.le_zero.mp ab)
  rw [findProb]
  simp only [Nat.cast_zero,mul_zero,zero_mul]
  linarith
 ·have af:(0:ℝ)<T:=by exact_mod_cast ag
  have ah:(T:ℝ)*p.findProb step ψ H S T=p.findSum step ψ H S:=by
   rw [findProb,←mul_assoc,mul_inv_cancel₀ af.ne',one_mul]
  rw [mul_assoc,ah]
  linarith
theorem aqc {Ω:Type} [Fintype Ω] (μ:PMF Ω) {B} [Fintype B]
 (φ:B→ValueState ι V W) (ag: ∑b,‖φ b‖ ^2=1) (aa:B→Bool)
 (S:Ω→Finset ι) (q:ℝ) (hq: ∀x,∑ω,(μ ω).toReal*(if x∈S ω then 1 else 0)≤q):
 ∑ω,(μ ω).toReal*measureProb (WithLp.toLp 2 fun x:B×(ι×V×W)=>(φ x.1).ofLp x.2:
  EuclideanSpace ℂ (B×(ι×V×W))) (findSet aa (S ω))≤q:=by
 set w:=fun ω=>(μ ω).toReal
 set f:=fun b i=> ‖querySlice i (φ b)‖ ^2
 have af: ∀ω b,‖O2H.eo (S ω) (φ b)‖ ^2=
  ∑i,f b i*(if i∈S ω then 1 else 0):=by
  intro ω b
  rw [O2H.KC,O2H.Z5]
  simp only [f,mul_ite,mul_one,mul_zero]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter]
 have ab: ∀ω,measureProb (WithLp.toLp 2 fun x:B×(ι×V×W)=>(φ x.1).ofLp x.2:
  EuclideanSpace ℂ (B×(ι×V×W))) (findSet aa (S ω))≤
  ∑b,∑i,f b i*(if i∈S ω then 1 else 0):=by
  intro ω
  rw [EL]
  refine sum_le_sum fun b _=>?_
  rw [←af]
  split_ifs
  ·exact le_rfl
  ·positivity
 calc
  _≤ ∑ω,w ω* ∑b,∑i,f b i*(if i∈S ω then 1 else 0):=
   sum_le_sum fun ω _=>mul_le_mul_of_nonneg_left (ab ω) ENNReal.toReal_nonneg
  _= ∑b,∑i,f b i* ∑ω,w ω*(if i∈S ω then 1 else 0):=by
   simp only [mul_sum]
   rw [sum_comm]
   refine sum_congr rfl fun b _=>?_
   rw [sum_comm]
   exact sum_congr rfl fun i _=>sum_congr rfl fun ω _=>by ring
  _≤ ∑b,∑i,f b i*q:=
   sum_le_sum fun b _=>sum_le_sum fun i _=>
    mul_le_mul_of_nonneg_left (hq i) (sq_nonneg _)
  _=q:=by
   simp only [←sum_mul,f,sum_sq_norm_querySlice,ag,one_mul]
theorem Z3 (ah: ‖ψ‖ =1) {Ω:Type} [Fintype Ω] (μ:PMF Ω) (H:ι→D)
 (S:Ω→Finset ι) (q:ℝ) (hq: ∀x,∑ω,(μ ω).toReal*(if x∈S ω then 1 else 0)≤q)
 {B} [Fintype B] (p:MeasuredPrefix ι D V W B):
 ∑ω,(μ ω).toReal*p.findSum step ψ H (S ω)≤p.queryCount*q:=by
 induction p with
 |start=>simp [findSum,queryCount]
 |localGate p g aa=>exact aa
 | @coherent B _ p ab aj aa=>
  have ag: ∑b,‖p.state step ψ H b‖ ^2=1:=by rw [sum_sq_state,ah,one_pow]
  have af:=aqc μ (p.state step ψ H) ag ab S q hq
  rw [←g8] at af
  simp only [findSum,queryCount,mul_add,sum_add_distrib]
  push_cast
  linarith
 |measure p ak aa=>exact aa
 |service p al K ai aa=>exact aa
theorem ZZ (ab: ‖ψ‖ =1) {Ω:Type} [Fintype Ω] (μ:PMF Ω) (S:Ω→Finset ι)
 (q:ℝ) (hq: ∀x,∑ω,(μ ω).toReal*(if x∈S ω then 1 else 0)≤q):0≤q:=by
 have aa: ∑i,‖querySlice i ψ‖ ^2=1:=by rw [sum_sq_norm_querySlice,ab,one_pow]
 calc
  0≤ ∑i,‖querySlice i ψ‖ ^2* ∑ω,(μ ω).toReal*(if i∈S ω then 1 else 0):=
   sum_nonneg fun i _=>mul_nonneg (sq_nonneg _) (sum_nonneg fun ω _=>
    mul_nonneg ENNReal.toReal_nonneg (by split_ifs<;>norm_num))
  _≤ ∑i,‖querySlice i ψ‖ ^2*q:=
   sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hq i) (sq_nonneg _)
  _=q:=by rw [←sum_mul,aa,one_mul]
end MeasuredPrefix
namespace O2H
open MeasuredPrefix
variable {ι D V W:Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
theorem bL2:SemiClassicalSearchPrefix ι D V W:=by
 intro step ψ ab B _ p H S T aa
 exact MeasuredPrefix.ap2 step ψ ab H S p T aa
theorem KD (Ω:Type) [Fintype Ω]:
 aql ι D V W Ω:=by
 intro μ step ψ aa B _ p H S q hq T ab
 have hq0:=ZZ ψ aa μ S q hq
 have ag:=Z3 step ψ aa μ H S q hq p
 have af: ∀ω,p.findProbSC step ψ H (S ω)≤4*p.findSum step ψ H (S ω):=by
  intro ω
  rw [yZ step ψ aa]
  have h:=Z1 step ψ H (S ω) p
  have ah:0≤ ∑b,‖p.state step ψ H b-p.statePunct step ψ H (S ω) b‖ ^2:=by
   positivity
  linarith
 calc
  _≤ ∑ω,(μ ω).toReal*(4*p.findSum step ψ H (S ω)):=
   sum_le_sum fun ω _=>mul_le_mul_of_nonneg_left (af ω) ENNReal.toReal_nonneg
  _=4* ∑ω,(μ ω).toReal*p.findSum step ψ H (S ω):=by
   rw [mul_sum];exact sum_congr rfl fun _ _=>by ring
  _≤4*(p.queryCount*q):=by linarith
  _≤4*T*q:=by
   have:(p.queryCount:ℝ)≤T:=by exact_mod_cast ab
   nlinarith
theorem aqz (Ω₁ Ω₂:Type) [Fintype Ω₁] [Fintype Ω₂]:
 aqk ι D V W Ω₁ Ω₂:=by
 intro ν μ step ψ af B _ p H S q hq T ab
 calc
  _≤ ∑aa,(ν aa).toReal*(4*T*q):=
   sum_le_sum fun aa _=>mul_le_mul_of_nonneg_left
    (KD Ω₂ (μ aa) step (ψ aa) (af aa) (p aa) (H aa)
     (S aa) q (hq aa) T (ab aa)) ENNReal.toReal_nonneg
  _=4*T*q:=by rw [←sum_mul,Probability.PMF.sum_toReal,one_mul]
theorem Q0 {step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)}
 {ψ:ValueState ι V W} (ab: ‖ψ‖ =1) {B:Type} [Fintype B] (p:MeasuredPrefix ι D V W B)
 (H G:ι→D) (S:Finset ι) (ag: ∀x,x∉S→G x=H x) (ah:p.ServicesAgree H G)
 (T:ℕ) (af:p.queryCount≤T) (aa:Finset (B×(ι×V×W))):
 |p.acceptProb step ψ H aa-p.acceptProb step ψ G aa| ≤
  2*Real.sqrt (T*p.findProbSC step ψ H S):=
 (abs_measureProb_sub_le_norm_sub (Hj step ψ ab p H)
  (Hj step ψ ab p G) aa).trans
  (Z6 ab p H G S ag ah T af)
@[expose] def aqj (ι D V W:Type) [Fintype ι] [Fintype V]
 [Fintype W] [DecidableEq ι]:Prop:=
 ∀(step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ:ValueState ι V W),
  ‖ψ‖ =1→ ∀{B:Type} [Fintype B] (p:MeasuredPrefix ι D V W B) (H G:ι→D)
  (S:Finset ι),(∀x,x∉S→G x=H x)→p.ServicesAgree H G→
  ∀(T:ℕ),p.queryCount≤T→ ∀(aa:Finset (B×(ι×V×W))),
   |p.acceptProb step ψ H aa-p.acceptProb step ψ G aa| ≤
    2*Real.sqrt (T*p.findProbSC step ψ H S)∧
    |Real.sqrt (p.acceptProb step ψ H aa)-Real.sqrt (p.acceptProb step ψ G aa)| ≤
     2*Real.sqrt (T*p.findProbSC step ψ H S)
theorem Q3:aqj ι D V W:=by
 intro step ψ ah B _ p H G S af ag T ab aa
 exact ⟨Q0 ah p H G S af ag T ab aa,
  (KB _ _ aa).trans
   (Z6 ah p H G S af ag T ab)⟩
theorem aqx (Ω₁ Ω₂:Type) [Fintype Ω₁] [Fintype Ω₂]:
 aqi ι D V W Ω₁ Ω₂:=by
 intro ν μ step ψ ag B _ p H G S q aj ao hq T ai af
 set F:=fun aa ab=>(p aa).findProbSC step (ψ aa) (H aa) (S aa ab)
 have ah: ∀aa ab,0≤F aa ab:=fun aa ab=>by
  simp only [F]
  rw [yZ step (ψ aa) (ag aa)]
  exact y0 step (ψ aa) (H aa) (S aa ab) (p aa)
 have ak: ∀aa,|(∑ab,(μ aa ab).toReal*
  (p aa).acceptProb step (ψ aa) (H aa) (af aa ab))-
  ∑ab,(μ aa ab).toReal*(p aa).acceptProb step (ψ aa) (G aa ab) (af aa ab)| ≤
  2*Real.sqrt (∑ab,(μ aa ab).toReal*((T:ℝ)*F aa ab)):=fun aa=>
  CQ (μ aa) _ _ (fun ab=>(T:ℝ)*F aa ab) (by norm_num)
   (fun ab=>mul_nonneg (by positivity) (ah aa ab))
   (fun ab=>(Q3 step (ψ aa) (ag aa) (p aa) (H aa)
    (G aa ab) (S aa ab) (aj aa ab) (ao aa ab) T (ai aa) (af aa ab)).1)
 have an:=CQ ν
  (fun aa=> ∑ab,(μ aa ab).toReal*(p aa).acceptProb step (ψ aa) (H aa) (af aa ab))
  (fun aa=> ∑ab,(μ aa ab).toReal*
   (p aa).acceptProb step (ψ aa) (G aa ab) (af aa ab))
  (fun aa=> ∑ab,(μ aa ab).toReal*((T:ℝ)*F aa ab)) (c:=2) (by norm_num)
  (fun aa=>sum_nonneg fun ab _=>
   mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity) (ah aa ab))) ak
 refine an.trans ?_
 have aq:=aqz Ω₁ Ω₂ ν μ step ψ ag p H S q hq T ai
 have ar:(0:ℝ)≤T:=by positivity
 have al:Real.sqrt (∑aa,(ν aa).toReal*
  ∑ab,(μ aa ab).toReal*((T:ℝ)*F aa ab))≤Real.sqrt (q*(2*T)^2):=by
  refine Real.sqrt_le_sqrt ?_
  have: ∑aa,(ν aa).toReal* ∑ab,(μ aa ab).toReal*((T:ℝ)*F aa ab)=
   T* ∑aa,(ν aa).toReal* ∑ab,(μ aa ab).toReal*F aa ab:=by
   simp only [mul_sum]
   exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring
  rw [this]
  nlinarith
 rw [Real.sqrt_mul' q (sq_nonneg _),Real.sqrt_sq (by positivity)] at al
 nlinarith [Real.sqrt_nonneg q]
end O2H
namespace O2H
open MeasuredPrefix
@[expose] def aqu:Bool→Equiv.Perm Bool:=
 fun a=>if a then Equiv.swap false true else Equiv.refl _
@[expose] noncomputable def bL0:Bool→(EuclideanSpace ℂ Bool≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool):=
 permStep aqu
@[expose] noncomputable def bLZ:ValueState Bool Bool Unit:=
 WithLp.toLp 2 fun x=>if x.2.1 then 0 else (if x.1 then (5/13:ℂ) else 12/13)
@[expose] def bLX:Finset (((Unit×Bool)×Bool)×(Bool×Bool×Unit)):=
 univ.filter fun x=>x.2.2.1=true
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
variable {ι D V W:Type} [Fintype ι] [Fintype V] [Fintype W]
end MeasuredPrefix
namespace QROM
variable {Seed ι D:Type}
noncomputable def z_ (ι D:Type) [Fintype ι] [DecidableEq ι] [Fintype D]
 [Nonempty D]:OracleSim (ι→D) ι D where
 dist:=Cslib.Probability.PMF.uniformOfFintype (ι→D)
 eval:=id
theorem Hq [Fintype ι] [DecidableEq ι] [Fintype D] [Nonempty D] (q:ℕ):
 SimPerfect (z_ ι D) q:=by
 intro V W _ _ step ψ _ B _ p _ aa
 refine Finset.sum_congr rfl fun H _=>?_
 simp [z_,Cslib.Probability.PMF.uniformOfFintype_apply,ENNReal.toReal_inv]
end QROM
end Cslib.Quantum
end
end
section
@[expose] public section
namespace Cslib.Quantum.QROM
open Finset Probability
open scoped BigOperators NNReal ENNReal
section
variable {X₁ X₂ Y₁ Y₂:Type}
@[simp] theorem Hn (G:X₁→Y₁) (J:X₂→Y₂) (x:X₁):
 combine G J (.inl x)= .inl (G x):=rfl
@[simp] theorem aax (G:X₁→Y₁) (J:X₂→Y₂) (x:X₂):
 combine G J (.inr x)= .inr (J x):=rfl
def arj (T:X₁⊕X₂→Y₁⊕Y₂):Prop:=
 (∀x,(T (.inl x)).isLeft)∧ ∀x,(T (.inr x)).isRight
abbrev Q4 (X₁ X₂ Y₁ Y₂:Type):={T:X₁⊕X₂→Y₁⊕Y₂//arj T}
def aaw:(X₁→Y₁)×(X₂→Y₂)≃Q4 X₁ X₂ Y₁ Y₂ where
 toFun p:=⟨combine p.1 p.2,fun _=>rfl,fun _=>rfl⟩
 invFun T:=(fun x=>(T.val (.inl x)).getLeft (T.property.1 x),
  fun x=>(T.val (.inr x)).getRight (T.property.2 x))
 left_inv p:=rfl
 right_inv T:=by
  apply Subtype.ext
  funext i
  cases i with
  |inl x=>exact Sum.inl_getLeft _ (T.property.1 x)
  |inr x=>exact Sum.inr_getRight _ (T.property.2 x)
variable [Fintype X₁] [Fintype X₂] [DecidableEq X₁] [DecidableEq X₂] [Fintype Y₁] [Fintype Y₂]
 [Nonempty Y₁] [Nonempty Y₂]
noncomputable instance bOu:Fintype (Q4 X₁ X₂ Y₁ Y₂):=Fintype.ofEquiv _ aaw
instance bOv:Nonempty (Q4 X₁ X₂ Y₁ Y₂):=
 ⟨aaw (fun _=>Classical.arbitrary _,fun _=>Classical.arbitrary _)⟩
end
section
variable {Y₁ Y₂ V₁ V₂:Type} [Fintype V₁] [Fintype V₂] [AddCommGroup V₁] [AddCommGroup V₂]
end
section
variable (X₁ X₂ V W Q A:Type) [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W] [Fintype A]
 [DecidableEq A]
variable {X₁ X₂ V W Q A}
def Service.Bn {D:Type} (svc:Service X₁ X₂ D Q A) (T:X₁⊕X₂→D)
 (S:Finset (X₁⊕X₂)):Prop:=
 ∀q,∀i∈OracleComp.queriesWith T (svc.run q),i∉S
namespace QAttack
variable {D:Type}
noncomputable def toPrefixOnly (svc : Service X₁ X₂ D Q A) (t : Tag)
 (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (T₀ : X₁ ⊕ X₂ → D) :
 {B : Type} → [Fintype B] → QAttack X₁ X₂ V W Q A B → MeasuredPrefix (X₁ ⊕ X₂) D V W B
 | _, _, .start => .start
 | _, _, .gate (instB := _) p g => .localGate (p.toPrefixOnly svc t step T₀) g
 | _, _, .query (instB := _) p ab ag g =>
  if ab = t then
   .coherent (.measure (p.toPrefixOnly svc t step T₀) fun _ x => tagOf x.1)
    (fun aa => ag aa.1 && decide (aa.2 = ab)) (fun aa => g aa.1)
  else
   .localGate (.measure (p.toPrefixOnly svc t step T₀) fun _ x => tagOf x.1)
    (fun aa => (g aa.1).comp (if ag aa.1 && decide (aa.2 = ab) then
     (valueOracle step T₀).toLinearIsometry else LinearIsometry.id))
 | _, _, .measure (instB := _) (instM := _) (decM := _) p ah =>
  .measure (p.toPrefixOnly svc t step T₀) ah
 | _, _, .classical (instB := _) p af =>
  .service (p.toPrefixOnly svc t step T₀) (fun b => svc.run (af b)) 2
   (fun b => svc.budget (af b))
theorem yc (svc:Service X₁ X₂ D Q A) (t:Tag)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (T₀:X₁⊕X₂→D)
 {B:Type} [Fintype B] (a:QAttack X₁ X₂ V W Q A B):
 (a.toPrefixOnly svc t step T₀).queryCount=a.count t.kind:=by
 induction a with
 |start=>rfl
 |gate p g aa=>exact aa
 |query p af ah g aa=>
  by_cases h:af=t
  ·subst h
   simp [toPrefixOnly,count,MeasuredPrefix.queryCount,aa]
  ·have ab:af.kind≠t.kind:=by cases t<;>cases af<;>simp_all [Tag.kind]
   simp [toPrefixOnly,count,MeasuredPrefix.queryCount,aa,h,ab]
 |measure p ai aa=>exact aa
 |classical p ag aa=>
  have ab:t.kind≠ .d:=by cases t<;>simp [Tag.kind]
  simp [toPrefixOnly,count,MeasuredPrefix.queryCount,aa,ab]
def vj (X₁ X₂ V Q A:Type) [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype A]
 [DecidableEq A] (D:Type):Prop:=
 ∀(W:Type) [Fintype W] (svc:Service X₁ X₂ D Q A) (t:Tag)
  (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (T T₀:X₁⊕X₂→D),
  (∀x,tagOf x≠t→T₀ x=T x)→ ∀(ψ:ValueState (X₁⊕X₂) V W)
  {B:Type} [Fintype B] (a:QAttack X₁ X₂ V W Q A B) (b:B),
   (a.toPrefixOnly svc t step T₀).state step ψ T b=(a.toPrefix svc).state step ψ T b
def aah (X₁ X₂ V Q A:Type) [Fintype X₁] [Fintype X₂] [DecidableEq X₁]
 [DecidableEq X₂] [Fintype V] [Fintype A] [DecidableEq A] (D:Type):Prop:=
 ∀(W:Type) [Fintype W] (svc:Service X₁ X₂ D Q A) (t:Tag)
  (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (T T₀:X₁⊕X₂→D),
  (∀x,tagOf x≠t→T₀ x=T x)→ ∀(S:Finset (X₁⊕X₂)),(∀x∈S,tagOf x=t)→
  ∀(ψ:ValueState (X₁⊕X₂) V W) {B:Type} [Fintype B] (a:QAttack X₁ X₂ V W Q A B) (b:B),
   (a.toPrefixOnly svc t step T₀).statePunct step ψ T S b=
    (a.toPrefix svc).statePunct step ψ T S b
end QAttack
theorem CV (x:ℝ) (aa:0≤x) (ab:x≤1):(bitOf x true).toReal=x:=by
 simp only [bitOf,PMF.ofFintype_apply,Bool.cond_true,min_eq_right ab,
  ENNReal.toReal_ofReal aa]
namespace QAdversary
variable {Ch D:Type} (Adv:QAdversary X₁ X₂ V Q A Ch)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
theorem wD (svc:Service X₁ X₂ D Q A) (T:X₁⊕X₂→D) (aa:Ch):
 0≤Adv.acceptProb step svc T aa:=
 measureProb_nonneg _ _
theorem wC (svc:Service X₁ X₂ D Q A) (T:X₁⊕X₂→D) (aa:Ch):
 Adv.acceptProb step svc T aa≤1:=by
 refine (measureProb_le_measureProb_univ _ _).trans_eq ?_
 rw [measureProb_univ,LinearIsometry.norm_map,Adv.norm_init,one_pow]
end QAdversary
end
end Cslib.Quantum.QROM
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM Finset
open scoped Cslib ENNReal NNReal BigOperators
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
section
variable [AddCommGroup K] [AddCommGroup R]
end
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
section
variable [AddCommGroup K] [AddCommGroup R]
theorem bvv [DecidableEq CT] [DecidableEq (Ciphertext CT Salt)] (pk:PK) (sk:SK)
 (t:(i:TableIdx JointPrefix M Salt RejectPrefix Sigma CT)→
  TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i) (af:Ciphertext CT Salt)
 (T:JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt→
  JointReply K R⊕K)
 (ab:Finset (JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt))
 (ah: ∀x,Sum.inl x∉ab):
 (S.qG1Service pk sk t af).Bn T ab:=by
 intro c i aa
 by_cases ag:c=af
 ·simp [qG1Service,decapsService,ag,OracleComp.queriesWith_pure] at aa
 ·simp only [qG1Service,decapsService,ag,↓reduceIte,qDecapsWith] at aa
  split at aa
  ·simp [OracleComp.queriesWith_pure] at aa
  ·simp only [readG,OracleComp.queriesWith_bind,OracleComp.queriesWith_map,
   OracleComp.queriesWith_query,List.mem_append,List.mem_cons,List.not_mem_nil,
   or_false] at aa
   rcases aa with rfl|aa
   ·exact ah _
   ·split at aa<;>simp [OracleComp.queriesWith_pure] at aa
variable [Fintype K] [Fintype R] [Fintype JointPrefix] [Fintype M] [Fintype Salt]
 [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [DecidableEq K]
 [DecidableEq CT] [DecidableEq (Ciphertext CT Salt)]
omit [Fintype K] [Fintype R] [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix]
 [Fintype Sigma] [Fintype CT] [DecidableEq K] [DecidableEq CT] [DecidableEq (Ciphertext CT Salt)]
 [AddCommGroup K] [AddCommGroup R] in
theorem vc {α:Type} (μ:PMF α) (k:α→Bool→PMF Bool):
 guessWin (fun b=>μ.bind fun a=>k a b)= ∑' a,(μ a).toReal*guessWin (k a):=by
 unfold guessWin
 simp_rw [PMF.map_bind]
 rw [PMF.bind_comm,PMF.bind_apply,
  ENNReal.tsum_toReal_eq (fun a=>ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
   (PMF.apply_ne_top _ _))]
 simp_rw [ENNReal.toReal_mul]
variable [DecidableEq RejectPrefix] [DecidableEq Sigma]
variable [DecidableEq JointPrefix]
variable [DecidableEq M]
end
end JointKEM
end Gamgee.SaltedFO
namespace Cslib.Crypto.Protocols.ExplicitCoinPKE
open Probability Finset
open scoped ENNReal BigOperators
variable {PK SK M R CT:Type}
end Cslib.Crypto.Protocols.ExplicitCoinPKE
namespace Gamgee.SaltedFO
open Cslib
open Probability Cslib.Quantum Cslib.Quantum.QROM
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
end Gamgee.SaltedFO
namespace Cslib.Quantum.QROM
open Finset
def aqB (ι D V W Ω₁ Ω₂:Type) [Fintype ι] [Fintype V] [Fintype W]
 [DecidableEq ι] [Fintype Ω₁] [Fintype Ω₂]:Prop:=
 ∀(ν:PMF Ω₁) (μ:Ω₁→PMF Ω₂) (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (ψ:Ω₁→ValueState ι V W),(∀aa,‖ψ aa‖ =1)→
  ∀{B:Type} [Fintype B] (p:Ω₁→MeasuredPrefix ι D V W B) (H:Ω₁→ι→D)
  (S:Ω₁→Ω₂→Finset ι) (q:ℝ),
   (∀aa x,∑ab,(μ aa ab).toReal*(if x∈S aa ab then 1 else 0)≤q)→
  ∀T:ℕ,0<T→(∀aa,(p aa).queryCount≤T)→
   ∑aa,(ν aa).toReal* ∑ab,(μ aa ab).toReal*
    (p aa).findProb step (ψ aa) (H aa) (S aa ab) T≤q
end Cslib.Quantum.QROM
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM Finset
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
 [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [DecidableEq K] [DecidableEq CT]
 [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
 [DecidableEq JointPrefix] [DecidableEq M]
variable [DecidableEq Salt]
noncomputable def fX (JointPrefix M Salt RejectPrefix Sigma CT K R:Type)
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [Fintype K] [Fintype R] [DecidableEq JointPrefix] [DecidableEq M]
 [DecidableEq CT] [DecidableEq RejectPrefix] [DecidableEq Sigma] [DecidableEq Salt]
 [Nonempty K] [Nonempty R]:
 BSim (JointInput JointPrefix M Salt→R) (Ciphertext CT Salt→K)
  (RejectionInput RejectPrefix Sigma CT Salt→K) (JointInput JointPrefix M Salt→K×R)
  JointPrefix M Salt RejectPrefix Sigma CT K R where
 coin:=z_ _ _
 key:=z_ _ _
 rej:=z_ _ _
 off:=z_ _ _
def wh (pk:PK) (aa:M) (ab:Salt):
 Finset (JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt):=
 {.inl (S.toScheme.jointInput pk aa ab)}
theorem akp {ag ak an ai ah al ao aj:Type}
 (aa:BSim ag ak an ai JointPrefix M Salt RejectPrefix Sigma CT K R)
 (ab:BSim ah al ao aj JointPrefix M Salt RejectPrefix Sigma CT K R)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R)
 (h: ∀pk af c,S.bOut aa A pk af c=S.bOut ab A pk af c):
 S.toScheme.pke.qCpaAdvantage (S.qCpaReduction aa A)=
  S.toScheme.pke.qCpaAdvantage (S.qCpaReduction ab A):=by
 have aq:(S.qCpaReduction aa A).w=(S.qCpaReduction ab A).w:=by
  funext pk ar c b
  simp only [qCpaReduction,h]
 simp only [ExplicitCoinPKE.qCpaAdvantage,ExplicitCoinPKE.qCpaWin,aq]
noncomputable def AO {ag ai aj ah:Type}
 (al:BSim ag ai aj ah JointPrefix M Salt RejectPrefix Sigma CT K R)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R):ℝ:=
 (((ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
  (ProbComp.eval S.sampleMsg).bind fun ab=>
  (ProbComp.eval S.toScheme.pke.sampleCoins).bind fun an=>
  (ProbComp.eval S.sampleSalt).bind fun af=>
  (ProbComp.eval S.toScheme.sampleKey).bind fun ak=>
  bDraw al fun θ h j g=>
   let c:=S.toScheme.pke.encDet aa.1 ab an
   bitOf (S.bFind A aa.1 c af ak θ h j g (S.bSet aa.1 ab c af θ))) true).toReal
noncomputable def Jw {af ah ai ag:Type}
 (an:BSim af ah ai ag JointPrefix M Salt RejectPrefix Sigma CT K R)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R):ℝ:=
 (((ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
  (ProbComp.eval S.sampleMsg).bind fun ak=>
  (ProbComp.eval S.sampleMsg).bind fun al=>
  (ProbComp.eval S.toScheme.pke.sampleCoins).bind fun ao=>
  (ProbComp.eval S.sampleSalt).bind fun ab=>
  (ProbComp.eval S.toScheme.sampleKey).bind fun aj=>
  bDraw an fun θ h j g=>
   bitOf (S.bFind A aa.1 (S.toScheme.pke.encDet aa.1 al ao) ab aj θ h j g
    (S.wh aa.1 ak ab))) true).toReal
noncomputable def Ju {ab ag ah af:Type}
 (al:BSim ab ag ah af JointPrefix M Salt RejectPrefix Sigma CT K R):ℝ:=
 (((ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
  (ProbComp.eval S.sampleMsg).bind fun ai=>
  (ProbComp.eval S.sampleMsg).bind fun aj=>
  (ProbComp.eval S.toScheme.pke.sampleCoins).bind fun an=>
  (ProbComp.eval S.sampleSalt).bind fun ak=>
  bDraw al fun θ _ _ _=>
   PMF.pure (decide (∃m,m≠ai∧
    S.toScheme.pke.encDet aa.1 m (θ (S.toScheme.jointInput aa.1 m ak))=
     S.toScheme.pke.encDet aa.1 aj an))) true).toReal
omit [Fintype K] [Fintype R] [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix]
  [Fintype Sigma] [Fintype CT] [DecidableEq K] [DecidableEq CT] [DecidableEq (Ciphertext CT Salt)]
  [AddCommGroup K] [AddCommGroup R] [DecidableEq RejectPrefix] [DecidableEq Sigma]
  [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt] in
theorem Gl {α : Type} (μ : PMF α) (x y z : α → ℝ) (C : ℝ) (aw : 0 ≤ C)
    (ai : ∀ a, 0 ≤ x a ∧ x a ≤ 1) (aj : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (ag : ∀ a, 0 ≤ z a)
    (aF : ∃ Z, ∀ a, z a ≤ Z) (h : ∀ a ∈ μ.support, |x a - y a| ≤ C * Real.sqrt (z a)) :
    |∑' a, (μ a).toReal * x a - ∑' a, (μ a).toReal * y a| ≤
      C * Real.sqrt (∑' a, (μ a).toReal * z a) := by
  obtain ⟨Z, al⟩ := aF
  have ak : Summable fun a => (μ a).toReal :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have aH : ∑' a, (μ a).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun a => PMF.apply_ne_top μ a), μ.tsum_coe, ENNReal.toReal_one]
  have aa : ∀ a, 0 ≤ (μ a).toReal := fun a => ENNReal.toReal_nonneg
  have ab : ∀ f : α → ℝ, ∀ c : ℝ, (∀ a, 0 ≤ f a) → (∀ a, f a ≤ c) →
      Summable fun a => (μ a).toReal * f a := fun f c af av =>
    Summable.of_nonneg_of_le (fun a => mul_nonneg (aa a) (af a))
      (fun a => mul_le_mul_of_nonneg_left (av a) (aa a)) (ak.mul_right c)
  have aI := ab x 1 (fun a => (ai a).1) (fun a => (ai a).2)
  have aJ := ab y 1 (fun a => (aj a).1) (fun a => (aj a).2)
  have au := ab z Z ag al
  have aB : ∀ a, Real.sqrt (z a) ≤ (z a + 1) / 2 := fun a => by
    nlinarith [Real.sq_sqrt (ag a), sq_nonneg (Real.sqrt (z a) - 1)]
  have ar := ab (fun a => Real.sqrt (z a)) ((Z + 1) / 2) (fun a => Real.sqrt_nonneg _)
    (fun a => (aB a).trans (by linarith [al a]))
  have aq : Summable fun a => (μ a).toReal * |x a - y a| :=
    ab (fun a => |x a - y a|) 1 (fun a => abs_nonneg _) (fun a => by
      rw [abs_le]; constructor <;> linarith [ai a, aj a])
  have aE : ∀ a, (μ a).toReal * |x a - y a| ≤ C * ((μ a).toReal * Real.sqrt (z a)) := by
    intro a
    by_cases an : a ∈ μ.support
    · nlinarith [mul_le_mul_of_nonneg_left (h a an) (aa a)]
    · have : μ a = 0 := by simpa [PMF.mem_support_iff] using an
      simp [this]
  have aD : ∑' a, (μ a).toReal * Real.sqrt (z a) ≤ Real.sqrt (∑' a, (μ a).toReal * z a) := by
    set E := ∑' a, (μ a).toReal * z a with aK
    have ah : 0 ≤ E := tsum_nonneg fun a => mul_nonneg (aa a) (ag a)
    have ao : ∀ t : ℝ, 0 < t → ∑' a, (μ a).toReal * Real.sqrt (z a) ≤ (E + t ^ 2) / (2 * t) := by
      intro t ht
      have ay : ∀ a, Real.sqrt (z a) ≤ (z a + t ^ 2) / (2 * t) := fun a => by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [Real.sq_sqrt (ag a), sq_nonneg (Real.sqrt (z a) - t)]
      calc ∑' a, (μ a).toReal * Real.sqrt (z a)
          ≤ ∑' a, ((μ a).toReal * z a + t ^ 2 * (μ a).toReal) / (2 * t) := by
            refine Summable.tsum_le_tsum (fun a => ?_) ar ?_
            · have := mul_le_mul_of_nonneg_left (ay a) (aa a)
              calc (μ a).toReal * Real.sqrt (z a) ≤ (μ a).toReal * ((z a + t ^ 2) / (2 * t)) :=
                    this
                _ = _ := by ring
            · exact ((au.add (ak.mul_left (t ^ 2))).div_const _)
        _ = (E + t ^ 2) / (2 * t) := by
            rw [tsum_div_const, Summable.tsum_add au (ak.mul_left _), tsum_mul_left, aH, mul_one]
    rcases ah.eq_or_lt with af | ax
    · rw [← af, Real.sqrt_zero]
      refine le_of_forall_pos_le_add fun ε aG => ?_
      have := ao ε aG
      rw [← af] at this
      have : (0 + ε ^ 2) / (2 * ε) = ε / 2 := by field_simp; ring
      linarith
    · have aA := Real.sqrt_pos.mpr ax
      have := ao (Real.sqrt E) aA
      rwa [Real.sq_sqrt ah, show (E + E) / (2 * Real.sqrt E) = Real.sqrt E by
        field_simp; rw [Real.sq_sqrt ah]; ring] at this
  calc |∑' a, (μ a).toReal * x a - ∑' a, (μ a).toReal * y a|
      = |∑' a, (μ a).toReal * (x a - y a)| := by
        rw [← Summable.tsum_sub aI aJ]; simp_rw [mul_sub]
    _ ≤ ∑' a, |(μ a).toReal * (x a - y a)| := by
        have := norm_tsum_le_tsum_norm (f := fun a => (μ a).toReal * (x a - y a))
          (by simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (aa _)] using aq)
        simpa [Real.norm_eq_abs] using this
    _ = ∑' a, (μ a).toReal * |x a - y a| := by
        simp_rw [abs_mul, abs_of_nonneg (aa _)]
    _ ≤ ∑' a, C * ((μ a).toReal * Real.sqrt (z a)) := Summable.tsum_le_tsum aE aq (ar.mul_left C)
    _ = C * ∑' a, (μ a).toReal * Real.sqrt (z a) := tsum_mul_left
    _ ≤ C * Real.sqrt (∑' a, (μ a).toReal * z a) := mul_le_mul_of_nonneg_left aD aw
omit [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R] [Fintype JointPrefix]
 [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [DecidableEq K]
 [DecidableEq CT] [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix]
 [DecidableEq Sigma] [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt] in
theorem Jy [Nonempty M] (P:ExplicitCoinPKE PK SK M R CT) {δ:ℝ}
 (h:P.DeltaCorrect δ):
 ∑' aa:PK×SK,(ProbComp.eval P.keyGen aa).toReal*P.keyPairMaxFailProb aa.1 aa.2
  ≤δ:=by
 unfold ExplicitCoinPKE.DeltaCorrect ProbComp.expect at h
 rw [ENNReal.tsum_toReal_eq (fun a=>ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
  ENNReal.ofReal_ne_top)] at h
 refine le_of_eq_of_le (tsum_congr fun aa=>?_) h
 rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (P.keyPairMaxFailProb_nonneg _ _)]
def Gg [Nonempty M]:Prop:=
 ∀(A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (ab af aa:ℕ),
  A.QueryBounded ab af aa→S.UniformSamplers→
  ∀δ:ℝ,S.toScheme.pke.DeltaCorrect δ→
   |guessWin (S.qG1Game A)-guessWin (S.qG2Game A)| ≤8*(ab+aa+1)^2*δ
def Gh [Nonempty M]:Prop:=
 ∀(A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa af ab:ℕ),
  A.QueryBounded aa af ab→S.UniformSamplers→
  ∀δ:ℝ,S.toScheme.pke.DeltaCorrect δ→
   |guessWin (S.qG4Game A)-S.qG5Win A| ≤8*(aa+1)^2*δ
def Wi:Prop:=
 ∀(A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa af ab:ℕ),
  A.QueryBounded aa af ab→S.UniformSamplers→
   |S.qG5Win A-1/2| ≤2*Real.sqrt ((aa+1)*S.AO (fX _ _ _ _ _ _ _ _) A)
def Wm:Prop:=
 ∀(A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (ab af aa:ℕ),
  A.QueryBounded ab af aa→S.UniformSamplers→
   S.AO (fX _ _ _ _ _ _ _ _) A≤
    2*S.toScheme.pke.qCpaAdvantage (S.qCpaReduction (fX _ _ _ _ _ _ _ _) A)+
     S.Jw (fX _ _ _ _ _ _ _ _) A+S.Ju (fX _ _ _ _ _ _ _ _)
def Wq {aa af ag ab:Type} [Fintype aa] [Fintype af] [Fintype ag] [Fintype ab]
 (al:BSim aa af ag ab JointPrefix M Salt RejectPrefix Sigma CT K R):Prop:=
 ∀(A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aj ak ai:ℕ),
  A.QueryBounded aj ak ai→al.Perfect aj ak ai→
  ∀(pk:PK) (ah:M) (c:CT),
   S.bOut al A pk ah c=S.bOut (fX _ _ _ _ _ _ _ _) A pk ah c
def Wk:Prop:=
 ∀(A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (ab ag af:ℕ),
  A.QueryBounded ab ag af→S.UniformSamplers→
  ∀aa:ℝ,(∀m,(ProbComp.eval S.sampleMsg m).toReal≤aa)→
   S.Jw (fX _ _ _ _ _ _ _ _) A≤4*ab*aa
def Wj [Nonempty M]:Prop:=
 S.UniformSamplers→ ∀ε:ℝ,S.toScheme.pke.CollisionBound ε→
  S.Ju (fX _ _ _ _ _ _ _ _)≤Fintype.card M*ε
def ajq [Nonempty M]:Prop:=
 ∀(A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (ab af aa:ℕ),
  A.QueryBounded ab af aa→S.UniformSamplers→
  ∀(p δ:ℝ),(∀s,(ProbComp.eval S.sampleSigma s).toReal≤p)→
   S.toScheme.pke.DeltaCorrect δ→
   |S.qIndCcaWin A-S.qG5Win A| ≤hopsBoundGDPB ab af aa p δ
def ajp [Nonempty M] {ab ag ah af:Type} [Fintype ab] [Fintype ag] [Fintype ah]
 [Fintype af] (al:BSim ab ag ah af JointPrefix M Salt RejectPrefix Sigma CT K R):Prop:=
 ∀(A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa ak aj:ℕ),
  A.QueryBounded aa ak aj→S.UniformSamplers→al.Perfect aa ak aj→
  ∀(ai ε:ℝ),(∀m,(ProbComp.eval S.sampleMsg m).toReal≤ai)→
   S.toScheme.pke.CollisionBound ε→
   |S.qG5Win A-1/2| ≤
    challengeBound aa (S.toScheme.pke.qCpaAdvantage (S.qCpaReduction al A)) ai
     (Fintype.card M) ε
def Wn [Nonempty M] {ag ai aj ah:Type} [Fintype ag] [Fintype ai] [Fintype aj]
 [Fintype ah] (al:BSim ag ai aj ah JointPrefix M Salt RejectPrefix Sigma CT K R):Prop:=
 ∀(A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa af ab:ℕ),
  A.QueryBounded aa af ab→S.UniformSamplers→al.Perfect aa af ab→
  ∀(p ak δ ε:ℝ),(∀s,(ProbComp.eval S.sampleSigma s).toReal≤p)→
   (∀m,(ProbComp.eval S.sampleMsg m).toReal≤ak)→
   S.toScheme.pke.DeltaCorrect δ→S.toScheme.pke.CollisionBound ε→
   S.qIndCcaAdvantage A≤hopsBoundGDPB aa af ab p δ+
    challengeBound aa (S.toScheme.pke.qCpaAdvantage (S.qCpaReduction al A)) ak
     (Fintype.card M) ε
omit [DecidableEq Salt] in
theorem bNe [Nonempty M] (ak:S.SeedRewrite) (al:S.SeedHop)
 (an:S.GoodCoinsIn) (ao:S.GoodCoinsKeyed) (aq:S.GoodCoinsDecaps)
 (ar:S.GoodCoinsOut):S.HopsBound:=by
 intro A ag ah af ab aa p δ au ai
 rw [ak aa A]
 have av:=al A ag ah af ab aa p au
 have aj:=an A ag ah af ab aa δ ai
 have aw:=ar A ag ah af ab aa δ ai
 rw [ao aa A,aq A] at aj
 have ax:=abs_sub_le (guessWin (S.qG0RGame A)) (guessWin (S.qG1Game A)) (S.qG5Win A)
 have ay:=abs_sub_le (guessWin (S.qG1Game A)) (guessWin (S.qG4Game A)) (S.qG5Win A)
 unfold hopsBound failTermFallback
 linarith
omit [DecidableEq Salt] in
theorem buY [Nonempty M] (ak:S.SeedRewrite) (al:S.SeedHop)
 (an:S.Gg) (ao:S.GoodCoinsKeyed) (aq:S.GoodCoinsDecaps)
 (ar:S.Gh):S.ajq:=by
 intro A ag ah af ab aa p δ au ai
 rw [ak aa A]
 have av:=al A ag ah af ab aa p au
 have aj:=an A ag ah af ab aa δ ai
 have aw:=ar A ag ah af ab aa δ ai
 rw [ao aa A,aq A] at aj
 have ax:=abs_sub_le (guessWin (S.qG0RGame A)) (guessWin (S.qG1Game A)) (S.qG5Win A)
 have ay:=abs_sub_le (guessWin (S.qG1Game A)) (guessWin (S.qG4Game A)) (S.qG5Win A)
 unfold hopsBoundGDPB failTerm
 linarith
theorem bt4 [Nonempty M] {aj al an ak:Type} [Fintype aj] [Fintype al]
 [Fintype an] [Fintype ak]
 (ai:BSim aj al an ak JointPrefix M Salt RejectPrefix Sigma CT K R)
 (aq:S.Wi) (ar:S.Wm) (au:S.Wk) (av:S.Wj)
 (aw:S.Wq ai):S.ajp ai:=by
 intro A ag ah af aa ab ay aB ε ax aA
 refine (aq A ag ah af aa ab).trans ?_
 have ao:=ar A ag ah af aa ab
 have aD:=au A ag ah af aa ab aB ax
 have aE:=av ab ε aA
 rw [←S.akp ai _ A (aw A ag ah af aa ay)] at ao
 unfold challengeBound
 gcongr
 linarith
theorem bvA [Nonempty M] {aa af ag ab:Type} [Fintype aa] [Fintype af]
 [Fintype ag] [Fintype ab]
 (an:BSim aa af ag ab JointPrefix M Salt RejectPrefix Sigma CT K R)
 (au:S.ajq) (ar:S.ajp an):S.Wn an:=by
 intro A ak al aj ah ai ax p aB δ ε av aw ay aA
 have ao:=au A ak al aj ah ai p δ av ay
 have aq:=ar A ak al aj ah ai ax aB ε aw aA
 unfold qIndCcaAdvantage
 calc|S.qIndCcaWin A-1/2|
  ≤ |S.qIndCcaWin A-S.qG5Win A| + |S.qG5Win A-1/2| :=abs_sub_le _ _ _
  _≤_:=add_le_add ao aq
theorem bvz [Nonempty M] {ab ag ah af:Type} [Fintype ab] [Fintype ag]
 [Fintype ah] [Fintype af]
 (aa:BSim ab ag ah af JointPrefix M Salt RejectPrefix Sigma CT K R)
 (al:S.SeedRewrite) (an:S.SeedHop) (ao:S.Gg) (aq:S.GoodCoinsKeyed)
 (ar:S.GoodCoinsDecaps) (au:S.Gh) (c1:S.Wi)
 (c2:S.Wm) (ai:S.Wk) (aj:S.Wj)
 (ak:S.Wq aa):
 S.Wn aa:=
 S.bvA aa (S.buY al an ao aq ar au)
  (S.bt4 aa c1 c2 ai aj ak)
end JointKEM
end Gamgee.SaltedFO
end
end
section
public section
namespace Cslib.Quantum.QROM
open Finset MeasuredPrefix
namespace QAttack
variable {X₁ X₂ V Q A D:Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype A]
 [DecidableEq A]
omit [Fintype A] [DecidableEq A] in
theorem aao {W : Type} [Fintype W]
    (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (T T₀ : X₁ ⊕ X₂ → D) {t aa : Tag}
    (ai : ∀ x, tagOf x ≠ t → T₀ x = T x) (ht : aa ≠ t) (φ : ValueState (X₁ ⊕ X₂) V W) :
    valueOracle step T₀ (projOutcomes (fun x : (X₁ ⊕ X₂) × V × W => tagOf x.1 = aa) φ) =
      valueOracle step T (projOutcomes (fun x : (X₁ ⊕ X₂) × V × W => tagOf x.1 = aa) φ) := by
  ext ⟨i, v, w⟩
  by_cases ab : tagOf i = aa
  · have ah : T₀ i = T i := ai i (by rw [ab]; exact ht)
    simp only [valueOracle_apply, ah]
  · have ag : (WithLp.toLp 2 fun af =>
        (projOutcomes (fun x : (X₁ ⊕ X₂) × V × W => tagOf x.1 = aa) φ).ofLp (i, af, w) :
        EuclideanSpace ℂ V) = 0 := by
      ext af; simp [ab]
    simp only [valueOracle_apply, ag, map_zero]
omit [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype A] [DecidableEq A] in
theorem aqW {W:Type} [DecidableEq X₁] [DecidableEq X₂] (S:Finset (X₁⊕X₂))
 {t aa:Tag} (af: ∀x∈S,tagOf x=t) (ht:aa≠t) (φ:ValueState (X₁⊕X₂) V W):
 O2H.projNotS S (projOutcomes (fun x:(X₁⊕X₂)×V×W=>tagOf x.1=aa) φ)=
  projOutcomes (fun x:(X₁⊕X₂)×V×W=>tagOf x.1=aa) φ:=by
 ext ⟨i,v,w⟩
 by_cases ab:tagOf i=aa
 ·have ag:i∉S:=fun h=>ht (ab.symm.trans (af i h))
  simp [ag]
 ·simp [ab]
theorem Bm:vj X₁ X₂ V Q A D:=by
 intro W _ svc t step T T₀ ah ψ B _ a b
 induction a with
 |start=>rfl
 |gate p g aa=>simp only [toPrefixOnly,toPrefix,state,aa]
 |query p af ag g aa=>
  obtain ⟨b,m⟩:=b
  by_cases h:af=t
  ·subst h
   simp only [toPrefixOnly,toPrefix,↓reduceIte,state,aa]
  ·simp only [toPrefixOnly,toPrefix,h,↓reduceIte,state,aa,LinearIsometry.coe_comp,
   Function.comp_apply]
   by_cases ab:(ag b&&decide (m=af))=true
   ·have aj:m=af:=by simp only [Bool.and_eq_true,decide_eq_true_eq] at ab;exact ab.2
    subst aj
    have ai:ag b=true:=by simpa using ab
    simp only [ai,decide_true,Bool.and_self,↓reduceIte,
     LinearIsometryEquiv.coe_toLinearIsometry]
    rw [aao step T T₀ ah h]
   ·simp only [ab,Bool.false_eq_true,↓reduceIte,LinearIsometry.id_apply]
 |measure p al aa=>
  obtain ⟨b,m⟩:=b
  simp only [toPrefixOnly,toPrefix,state,aa]
 |classical p ak aa=>
  obtain ⟨b,r⟩:=b
  simp only [toPrefixOnly,toPrefix,state,aa]
theorem Ra [DecidableEq X₁] [DecidableEq X₂]:aah X₁ X₂ V Q A D:=by
 intro W _ svc t step T T₀ ai S ah ψ B _ a b
 induction a with
 |start=>rfl
 |gate p g aa=>simp only [toPrefixOnly,toPrefix,statePunct,aa]
 |query p af ag g aa=>
  obtain ⟨b,m⟩:=b
  by_cases h:af=t
  ·subst h
   simp only [toPrefixOnly,toPrefix,↓reduceIte,statePunct,aa]
  ·simp only [toPrefixOnly,toPrefix,h,↓reduceIte,statePunct,aa,LinearIsometry.coe_comp,
   Function.comp_apply]
   by_cases ab:(ag b&&decide (m=af))=true
   ·have ak:m=af:=by simp only [Bool.and_eq_true,decide_eq_true_eq] at ab;exact ab.2
    subst ak
    have aj:ag b=true:=by simpa using ab
    simp only [aj,decide_true,Bool.and_self,↓reduceIte,
     LinearIsometryEquiv.coe_toLinearIsometry,aqW S ah h]
    rw [aao step T T₀ ai h]
   ·simp only [ab,Bool.false_eq_true,↓reduceIte,LinearIsometry.id_apply]
 |measure p an aa=>
  obtain ⟨b,m⟩:=b
  simp only [toPrefixOnly,toPrefix,statePunct,aa]
 |classical p al aa=>
  obtain ⟨b,r⟩:=b
  simp only [toPrefixOnly,toPrefix,statePunct,aa]
end QAttack
theorem aaz (ι D V W Ω₁ Ω₂:Type) [Fintype ι] [Fintype V] [Fintype W]
 [DecidableEq ι] [Fintype Ω₁] [Fintype Ω₂]:aqB ι D V W Ω₁ Ω₂:=by
 intro ν μ step ψ af B _ p H S q hq T ah aj
 have ak: ∀aa,∑ab,(μ aa ab).toReal*(p aa).findProb step (ψ aa) (H aa) (S aa ab) T≤
  q:=by
  intro aa
  have hq0:=ZZ (ψ aa) (af aa) (μ aa) (S aa) q (hq aa)
  have ag:=Z3 step (ψ aa) (af aa) (μ aa) (H aa) (S aa) q (hq aa) (p aa)
  have al:(0:ℝ)<T:=by exact_mod_cast ah
  have ai:((p aa).queryCount:ℝ)≤T:=by exact_mod_cast aj aa
  calc
   _=(T:ℝ)⁻¹ * ∑ab,(μ aa ab).toReal*
    (p aa).findSum step (ψ aa) (H aa) (S aa ab):=by
    rw [mul_sum]
    exact sum_congr rfl fun _ _=>by rw [MeasuredPrefix.findProb];ring
   _≤(T:ℝ)⁻¹ *((p aa).queryCount*q):=
    mul_le_mul_of_nonneg_left ag (by positivity)
   _≤(T:ℝ)⁻¹ *(T*q):=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ai hq0) (by positivity)
   _=q:=by field_simp
 calc
  _≤ ∑aa,(ν aa).toReal*q:=
   sum_le_sum fun aa _=>mul_le_mul_of_nonneg_left (ak aa) ENNReal.toReal_nonneg
  _=q:=by rw [←sum_mul,Probability.PMF.sum_toReal,one_mul]
namespace QAttack
variable {X₁ X₂ V Q A D:Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype A]
 [DecidableEq A]
theorem KM {W:Type} [Fintype W] (svc:Service X₁ X₂ D Q A) (t:Tag)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (T₀ T:X₁⊕X₂→D)
 (ab:Finset (X₁⊕X₂)) (h:svc.Bn T ab) {B:Type} [Fintype B]
 (a:QAttack X₁ X₂ V W Q A B):(a.toPrefixOnly svc t step T₀).ServicesAvoid T ab:=by
 induction a with
 |start=>trivial
 |gate p g aa=>exact aa
 |query p ah ai g aa=>
  by_cases af:ah=t
  ·subst af
   simp only [toPrefixOnly,↓reduceIte]
   exact aa
  ·simp only [toPrefixOnly,af,↓reduceIte]
   exact aa
 |measure p aj aa=>exact aa
 |classical p ag aa=>exact ⟨aa,fun b=>h (ag b)⟩
theorem CR {W:Type} [Fintype W] (svc:Service X₁ X₂ D Q A) (t:Tag)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (T T₀:X₁⊕X₂→D)
 (ab: ∀x,tagOf x≠t→T₀ x=T x) (ψ:ValueState (X₁⊕X₂) V W) {B:Type}
 [Fintype B] (a:QAttack X₁ X₂ V W Q A B) (aa:Finset (B×((X₁⊕X₂)×V×W))):
 measureProb (outcomeIsometry step (a.toPrefixOnly svc t step T₀) T ψ) aa=
  measureProb (outcomeIsometry step (a.toPrefix svc) T ψ) aa:=by
 rw [g8,g8]
 unfold measureProb
 refine sum_congr rfl fun x _=>?_
 simp only [Bm W svc t step T T₀ ab ψ a x.1]
end QAttack
noncomputable def KR {α β:Type} [Fintype α] [Fintype β] (p:PMF α) (q:PMF β):
 PMF (α×β):=
 PMF.ofFintype (fun x=>p x.1*q x.2) (by
  have aa: ∑a,p a=1:=by have h:=p.tsum_coe;rwa [tsum_fintype] at h
  have hq: ∑b,q b=1:=by have h:=q.tsum_coe;rwa [tsum_fintype] at h
  rw [Fintype.sum_prod_type]
  simp_rw [←mul_sum]
  rw [←sum_mul,aa,hq,one_mul])
theorem aaK {α β:Type} [Fintype α] [Fintype β] (p:PMF α) (q:PMF β)
 (f:α×β→ℝ):
 ∑x,(KR p q x).toReal*f x= ∑a,(p a).toReal* ∑b,(q b).toReal*f (a,b):=by
 rw [Fintype.sum_prod_type]
 refine sum_congr rfl fun a _=>?_
 rw [mul_sum]
 refine sum_congr rfl fun b _=>?_
 simp only [KR,PMF.ofFintype_apply,ENNReal.toReal_mul]
 ring
theorem Rk {α β:Type} [Fintype α] (p:PMF α) (g:α→PMF β) (y:β):
 ((p.bind g) y).toReal= ∑a,(p a).toReal*(g a y).toReal:=by
 rw [PMF.bind_apply,tsum_fintype,
  ENNReal.toReal_sum fun a _=>ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
 simp_rw [ENNReal.toReal_mul]
theorem aav (x:ℝ) (ab:0≤x) (aa:x≤1):(bitOf x false).toReal=1-x:=by
 simp only [bitOf,PMF.ofFintype_apply,Bool.cond_false,min_eq_right aa]
 rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr aa) ENNReal.one_ne_top,
  ENNReal.toReal_one,ENNReal.toReal_ofReal ab]
namespace QAdversary
variable {X₁ X₂ V Q A Ch D:Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype A]
 [DecidableEq A]
theorem aqO (Adv:QAdversary X₁ X₂ V Q A Ch)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (svc:Service X₁ X₂ D Q A)
 (T:X₁⊕X₂→D) (ab:Ch) (b:Bool):
 (((Adv.output step svc T ab).map (· ==b)) true).toReal=
  measureProb (outcomeIsometry step ((Adv.prog ab).toPrefix svc) T (Adv.init ab))
   (univ.filter fun aa=>Adv.guess ab aa.1 aa.2=b):=by
 have af:=Adv.wD step svc T ab
 have ag:=Adv.wC step svc T ab
 set v:=outcomeIsometry step ((Adv.prog ab).toPrefix svc) T (Adv.init ab) with aj
 have ah:Adv.acceptProb step svc T ab=
  measureProb v (univ.filter fun aa=>Adv.guess ab aa.1 aa.2=true):=rfl
 have ak:measureProb v (univ.filter fun aa=>Adv.guess ab aa.1 aa.2=true)+
  measureProb v (univ.filter fun aa=>Adv.guess ab aa.1 aa.2=false)=1:=by
  have ai:measureProb v univ=1:=by
   rw [measureProb_univ,aj,LinearIsometry.norm_map,Adv.norm_init,one_pow]
  rw [←ai]
  unfold measureProb
  rw [←sum_filter_add_sum_filter_not univ (fun aa=>Adv.guess ab aa.1 aa.2=true)]
  simp only [Bool.not_eq_true]
 rw [QAdversary.output,PMF.map_apply,tsum_fintype,Fintype.sum_bool]
 cases b
 ·simp only [Bool.true_beq,Bool.false_beq,Bool.not_false,Bool.true_eq_false,
  ↓reduceIte,zero_add]
  rw [aav _ af ag]
  linarith
 ·simp only [Bool.true_beq,Bool.false_beq,Bool.not_true,Bool.true_eq_false,↓reduceIte,
  add_zero]
  rw [CV _ af ag,ah]
end QAdversary
end Cslib.Quantum.QROM
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM Finset MeasuredPrefix
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
theorem ON (aa:Bool→PMF Bool):0≤guessWin aa∧guessWin aa≤1:=
 ⟨ENNReal.toReal_nonneg,ENNReal.toReal_le_of_le_ofReal zero_le_one
  (by rw [ENNReal.ofReal_one];exact PMF.coe_le_one _ _)⟩
theorem zK {α:Type} (μ:PMF α) (k aa:α→Bool→PMF Bool) (C:ℝ)
 (ab:0≤C) (h: ∀a∈μ.support,|guessWin (k a)-guessWin (aa a)| ≤C):
 |guessWin (fun b=>μ.bind fun a=>k a b)-guessWin (fun b=>μ.bind fun a=>aa a b)| ≤
  C:=by
 rw [vc,vc]
 have ah:=Gl μ (fun a=>guessWin (k a)) (fun a=>guessWin (aa a)) (fun _=>1) C
  ab (fun a=>ON _) (fun a=>ON _) (fun _=>zero_le_one)
  ⟨1,fun _=>le_rfl⟩ (fun a af=>by simpa using h a af)
 have ag: ∑' a,(μ a).toReal*1=1:=by
  simp only [mul_one]
  rw [←ENNReal.tsum_toReal_eq (fun a=>PMF.apply_ne_top μ a),μ.tsum_coe,ENNReal.toReal_one]
 rwa [ag,Real.sqrt_one,mul_one] at ah
theorem ajS {X₁ X₂ V Q A Ch ab D:Type} [Fintype X₁] [Fintype X₂] [Fintype V]
 [Fintype A] [DecidableEq A] [Fintype ab] (Adv:QAdversary X₁ X₂ V Q A Ch)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (svc:Service X₁ X₂ D Q A)
 (T:ab→X₁⊕X₂→D) (aa:Bool→Ch) (ag:PMF ab):
 guessWin (fun b=>ag.bind fun σ=>Adv.output step svc (T σ) (aa b))=
  ∑ω,(KR (_root_.Cslib.Probability.PMF.uniformOfFintype Bool) ag ω).toReal*measureProb
   (outcomeIsometry step ((Adv.prog (aa ω.1)).toPrefix svc) (T ω.2) (Adv.init (aa ω.1)))
   (univ.filter fun af=>Adv.guess (aa ω.1) af.1 af.2=ω.1):=by
 rw [aaK]
 unfold guessWin
 simp only [PMF.map_bind,Rk,QAdversary.aqO]
theorem bvP {X₁ X₂ V Q A Ch af D : Type} [Fintype X₁] [Fintype X₂] [Fintype V]
    [Fintype A] [DecidableEq A] [DecidableEq X₁] [DecidableEq X₂] [Fintype af]
    (Adv : QAdversary X₁ X₂ V Q A Ch) (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (svc : Service X₁ X₂ D Q A) (aa : X₁ ⊕ X₂ → D) (ah : af → X₁ ⊕ X₂ → D)
    (ag : af → Finset (X₁ ⊕ X₂)) (ay : ∀ σ x, x ∈ ag σ → tagOf x = .j)
    (an : ∀ σ x, x ∉ ag σ → ah σ x = aa x) (aA : ∀ σ, svc.Bn aa (ag σ))
    (ab : Bool → Ch) (ai : ℕ) (hq : ∀ c, (Adv.prog c).count .j ≤ ai) (aj : PMF af) (p : ℝ)
    (aF : ∀ x, ∑ σ, (aj σ).toReal * (if x ∈ ag σ then 1 else 0) ≤ p) :
    |guessWin (fun b => aj.bind fun σ => Adv.output step svc (ah σ) (ab b)) -
        guessWin (fun b => aj.bind fun _ => Adv.output step svc aa (ab b))| ≤
      2 * ai * Real.sqrt p := by
  have ar := ajS Adv step svc (fun _ => aa) ab aj
  beta_reduce at ar
  rw [ajS Adv step svc ah ab aj, ar, abs_sub_comm]
  set μ : PMF (Bool × af) := KR (_root_.Cslib.Probability.PMF.uniformOfFintype Bool) aj with aI
  set ak : Bool × af → MeasuredPrefix (X₁ ⊕ X₂) D V Adv.W Adv.Lab :=
    fun ω => (Adv.prog (ab ω.1)).toPrefixOnly svc .j step aa with ao
  set al : Bool × af → Finset (Adv.Lab × ((X₁ ⊕ X₂) × V × Adv.W)) :=
    fun ω => univ.filter fun au => Adv.guess (ab ω.1) au.1 au.2 = ω.1 with aK
  have aw : ∑ ω, (μ ω).toReal * measureProb
        (outcomeIsometry step ((Adv.prog (ab ω.1)).toPrefix svc) aa (Adv.init (ab ω.1)))
        (al ω) =
      ∑ ω, (μ ω).toReal * (ak ω).acceptProb step (Adv.init (ab ω.1)) aa (al ω) :=
    sum_congr rfl fun ω _ => by
      rw [MeasuredPrefix.acceptProb, ao,
        QAttack.CR svc .j step aa aa (fun _ _ => rfl)]
  have av : ∑ ω, (μ ω).toReal * measureProb
        (outcomeIsometry step ((Adv.prog (ab ω.1)).toPrefix svc) (ah ω.2) (Adv.init (ab ω.1)))
        (al ω) =
      ∑ ω, (μ ω).toReal * (ak ω).acceptProb step (Adv.init (ab ω.1)) (ah ω.2) (al ω) :=
    sum_congr rfl fun ω _ => by
      rw [MeasuredPrefix.acceptProb, ao,
        QAttack.CR svc .j step (ah ω.2) aa
          (fun x aq => (an ω.2 x fun aE => aq (ay ω.2 x aE)).symm)]
  rw [aw, av]
  have aB : ∀ ω, (ak ω).queryCount ≤ ai := fun ω => by
    rw [ao, QAttack.yc]; exact hq _
  have aH : ∀ ω, (ak ω).ServicesAgree aa (ah ω.2) := fun ω =>
    KA aa (ah ω.2) (ag ω.2) (an ω.2) _
      (QAttack.KM svc .j step aa aa (ag ω.2) (aA ω.2) _)
  have aJ := O2H.Z8 (ι := X₁ ⊕ X₂) (D := D) (V := V) (W := Adv.W)
    (Bool × af) μ step (fun ω => Adv.init (ab ω.1)) (fun ω => Adv.norm_init _) ak
    (fun _ => aa) (fun ω => ah ω.2) (fun ω => ag ω.2) (fun ω x aq => an ω.2 x aq)
    aH ai aB al
  refine le_trans aJ ?_
  rcases Nat.eq_zero_or_pos ai with ax | aG
  · rw [ax, Nat.cast_zero, mul_zero, zero_mul, zero_mul]
  · have aD : ∑ ω, (μ ω).toReal *
        (ak ω).findProb step (Adv.init (ab ω.1)) aa (ag ω.2) ai ≤ p := by
      rw [aI, aaK]
      exact aaz (X₁ ⊕ X₂) D V Adv.W Bool af (_root_.Cslib.Probability.PMF.uniformOfFintype Bool)
        (fun _ => aj) step (fun b => Adv.init (ab b)) (fun b => Adv.norm_init _)
        (fun b => (Adv.prog (ab b)).toPrefixOnly svc .j step aa) (fun _ => aa) (fun _ σ => ag σ)
        p (fun _ x => aF x) ai aG fun b => by
          rw [QAttack.yc]; exact hq _
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt aD) (by positivity)
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
section
variable [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [Fintype Salt]
 [DecidableEq RejectPrefix] [DecidableEq Sigma]
def Ee (pk:PK) (σ:Sigma):
 Finset (JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt):=
 (univ.filter fun j:RejectionInput RejectPrefix Sigma CT Salt=>
  j.keyPrefix=S.toScheme.rejectionPrefix pk∧j.secret=σ).map Function.Embedding.inr
theorem JA (pk:PK) (σ:Sigma) (x:JointInput JointPrefix M Salt):
 Sum.inl x∉S.Ee pk σ:=by
 simp [Ee]
theorem OS (pk:PK) (σ:Sigma) (j:RejectionInput RejectPrefix Sigma CT Salt):
 Sum.inr j∈S.Ee pk σ↔j.keyPrefix=S.toScheme.rejectionPrefix pk∧j.secret=σ:=by
 simp [Ee]
end
variable [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [DecidableEq K] [DecidableEq CT]
 [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
theorem bvM : S.SeedHop := by
  classical
  intro A aq aj ao ak _ p ah
  have ai : 0 ≤ p := by
    obtain ⟨s, -⟩ := (ProbComp.eval S.sampleSigma).support_nonempty
    exact le_trans ENNReal.toReal_nonneg (ah s)
  have aa : 0 ≤ seedTerm aj p := by unfold seedTerm; positivity
  unfold qG0RGame qG1Game qGameOf
  refine zK _ _ _ _ aa fun ab _ => ?_
  simp only [PMF.bind_comm (ProbComp.eval S.sampleSigma)]
  refine zK _ _ _ _ aa fun an _ => ?_
  refine zK _ _ _ _ aa fun ar _ => ?_
  refine zK _ _ _ _ aa fun al _ => ?_
  refine zK _ _ _ _ aa fun t _ => ?_
  refine bvP A foStep _ (combine (gOf t) (jOf t))
    (fun σ => combine (gOf t) (S.jSeedOf ab.1 σ t)) (fun σ => S.Ee ab.1 σ)
    ?_ ?_ ?_ _ aj (fun c => (ak c).2.1) _ p ?_
  · intro σ x af
    rcases x with x | j
    · exact absurd af (S.JA _ _ _)
    · rfl
  · intro σ x af
    rcases x with x | j
    · rfl
    · rw [S.OS] at af
      simp only [aax, jSeedOf, af, ↓reduceIte]
  · intro σ
    exact S.bvv ab.1 ab.2 t _ _ _ fun x => S.JA _ _ x
  · intro x
    rcases x with x | j
    · simp only [S.JA, ↓reduceIte, mul_zero, sum_const_zero]
      exact ai
    · simp only [S.OS]
      by_cases ag : j.keyPrefix = S.toScheme.rejectionPrefix ab.1
      · simp only [ag, true_and, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
        exact ah _
      · simp only [ag, false_and, ↓reduceIte, mul_zero, sum_const_zero]
        exact ai
end JointKEM
end Gamgee.SaltedFO
end
end
section
@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM Finset
open scoped ENNReal NNReal BigOperators
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
section
variable {α β:Type}
theorem WZ (p : PMF α) (k : α → PMF β) (b : β) (c : ℝ≥0∞)
    (h : ∀ a, k a b ≤ c) : p.bind k b ≤ c := by
  rw [PMF.bind_apply]
  calc ∑' a, p a * k a b ≤ ∑' a, p a * c :=
        tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)
    _ = c := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem bv5 {ι:Type} [Fintype ι] (ν:PMF α) (U:PMF β)
 (P Q:ι→α→β→Prop) {hP: ∀a b,Decidable (∃i,P i a b)}
 {hQ: ∀i a b,Decidable (Q i a b)} (ab: ∀i a b,P i a b→Q i a b):
 (ν.bind fun a=>U.bind fun b=>PMF.pure (@decide (∃i,P i a b) (hP a b))) true≤
  ∑i,(ν.bind fun a=>U.bind fun b=>PMF.pure (@decide (Q i a b) (hQ i a b))) true:=by
 have ag: ∀a b,PMF.pure (@decide (∃i,P i a b) (hP a b)) true≤
  ∑i,PMF.pure (@decide (Q i a b) (hQ i a b)) true:=by
  intro a b
  by_cases h: ∃i,P i a b
  ·obtain ⟨i,af⟩:=h
   have aa:PMF.pure (@decide (Q i a b) (hQ i a b)) true=1:=by
    simp [PMF.pure_apply,ab i a b af]
   calc PMF.pure (@decide (∃i,P i a b) (hP a b)) true≤1:=PMF.coe_le_one _ _
    _=PMF.pure (@decide (Q i a b) (hQ i a b)) true:=aa.symm
    _≤_:=Finset.single_le_sum (f:=fun i=>PMF.pure (@decide (Q i a b) (hQ i a b)) true)
     (fun _ _=>by simp) (Finset.mem_univ i)
  ·simp [PMF.pure_apply,h]
 simp only [PMF.bind_apply]
 refine (tsum_le_tsum fun a=>mul_le_mul' le_rfl (tsum_le_tsum fun b=>
  mul_le_mul' le_rfl (ag a b))).trans (le_of_eq ?_)
 simp_rw [Finset.mul_sum]
 rw [←Summable.tsum_finsetSum (fun _ _=>CompleteLattice.summable)]
 congr 1 with a
 rw [←Finset.mul_sum,Summable.tsum_finsetSum (fun _ _=>CompleteLattice.summable),
  Finset.mul_sum]
theorem akL (p:PMF α) (k:α→PMF Bool):
 (p.bind k true).toReal= ∑' a,(p a).toReal*(k a true).toReal:=
 Probability.PMF.bind_apply_toReal_tsum p k true
theorem bwa {ι D:Type} [Fintype ι] [DecidableEq ι] [Fintype D] [Nonempty D]
 (i:ι):(_root_.Cslib.Probability.PMF.uniformOfFintype (ι→D)).map (fun θ=>θ i)=_root_.Cslib.Probability.PMF.uniformOfFintype D:=by
 rw [←Probability.PMF.pi_uniformOfFintype (α:=fun _:ι=>D)]
 exact Probability.PMF.pi_map_eval _ i
theorem AU (p:PMF α) (f g h:α→PMF β) (b:β)
 (aa: ∀a,f a b≤g a b+h a b):p.bind f b≤p.bind g b+p.bind h b:=by
 simp only [PMF.bind_apply]
 rw [←tsum_add]
 exact tsum_le_tsum fun a=>by rw [←mul_add];exact mul_le_mul' le_rfl (aa a)
theorem akI (x:ℝ) (ab:0≤x) (aa:x≤1):bitOf (1-x)=(bitOf x).map not:=by
 have af:ENNReal.ofReal x≤1:=ENNReal.ofReal_le_one.mpr aa
 ext b
 rw [PMF.map_apply,tsum_fintype,Fintype.sum_bool]
 cases b<;>
  simp [bitOf,PMF.ofFintype_apply,min_eq_right aa,
   min_eq_right (show 1-x≤1 by linarith),ENNReal.ofReal_sub 1 ab,
   ENNReal.sub_sub_cancel ENNReal.one_ne_top af]
theorem bv4 (p : PMF α) (f g : α → PMF β) (b : β) (c : ℝ≥0∞)
    (aa : ∀ a, f a b ≤ g a b + c) : p.bind f b ≤ p.bind g b + c := by
  simp only [PMF.bind_apply]
  calc ∑' a, p a * f a b ≤ ∑' a, (p a * g a b + p a * c) :=
        tsum_le_tsum fun a => by rw [← mul_add]; exact mul_le_mul' le_rfl (aa a)
    _ = _ := by rw [tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem W0 (q:PMF Bool) (b:Bool):q.map (· ==b) true=q b:=by
 rw [PMF.map_apply,tsum_fintype,Fintype.sum_bool];cases b<;>simp
theorem bv6 (p:PMF Bool):p.map not true=p false:=by
 simp [PMF.map_apply,tsum_fintype]
theorem Gs [Fintype α] (p:PMF α) (f:α→ℝ) (aa: ∀a,0≤f a)
 (ab: ∀a,f a≤1):
 ((p.bind fun a=>bitOf (f a)) true).toReal= ∑a,(p a).toReal*f a:=by
 rw [Probability.PMF.bind_apply_toReal]
 exact Finset.sum_congr rfl fun a _=>by rw [CV _ (aa a) (ab a)]
theorem Cx {γ δ:Type} [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ]
 (f:α×γ→PMF δ):
 (_root_.Cslib.Probability.PMF.uniformOfFintype (α×γ)).bind f=
  (_root_.Cslib.Probability.PMF.uniformOfFintype α).bind fun a=>(_root_.Cslib.Probability.PMF.uniformOfFintype γ).bind fun c=>f (a,c):=by
 rw [←PMF.uniformOfFintype_prod]
 simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
theorem bv_ {γ δ:Type} [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ]
 (e:α≃γ) (f:α→PMF δ):
 (_root_.Cslib.Probability.PMF.uniformOfFintype α).bind f=(_root_.Cslib.Probability.PMF.uniformOfFintype γ).bind fun c=>f (e.symm c):=by
 rw [←PMF.uniformOfFintype_map_equiv e,PMF.bind_map]
 simp only [Function.comp_def,Equiv.symm_apply_apply]
theorem bvV {γ δ:Type} (p:PMF α) (q:PMF β) (r:PMF δ) (F:α→β→δ→PMF γ):
 (p.bind fun a=>q.bind fun b=>r.bind fun c=>F a b c)=
  r.bind fun c=>p.bind fun a=>q.bind fun b=>F a b c:=by
 have h: ∀a,(q.bind fun b=>r.bind fun c=>F a b c)=
  r.bind fun c=>q.bind fun b=>F a b c:=fun a=>PMF.bind_comm _ _ _
 simp only [h]
 exact PMF.bind_comm _ _ _
theorem bvW {γ δ:Type} (p:PMF α) (q:PMF β) (r:PMF δ)
 (F:α→β→α→δ→PMF γ):
 (p.bind fun k=>q.bind fun θ=>p.bind fun aa=>r.bind fun z=>F aa θ k z)=
  p.bind fun k=>q.bind fun θ=>p.bind fun aa=>r.bind fun z=>F k θ aa z:=by
 rw [PMF.bind_comm p q,PMF.bind_comm p q]
 congr 1
 funext θ
 exact PMF.bind_comm _ _ _
theorem akJ (g:Bool→PMF Bool):
 JointKEM.guessWin g=1/2+((g true true).toReal-(g false true).toReal)/2:=by
 unfold JointKEM.guessWin
 rw [Probability.PMF.bind_apply_toReal,Fintype.sum_bool,W0,W0]
 have h:=JointKEM.pmf_bool_sum (g false)
 have aa:(g false false).toReal=1-(g false true).toReal:=by
  rw [←ENNReal.toReal_one,←h,ENNReal.toReal_add (PMF.apply_ne_top _ _)
   (PMF.apply_ne_top _ _)]
  ring
 have ab:((_root_.Cslib.Probability.PMF.uniformOfFintype Bool) true).toReal=1/2:=by simp
 have af:((_root_.Cslib.Probability.PMF.uniformOfFintype Bool) false).toReal=1/2:=by simp
 rw [aa,ab,af]
 ring
end
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
 [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [DecidableEq K] [DecidableEq CT]
 [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
 [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt]
theorem btG {α:Type} (f:(JointInput JointPrefix M Salt→R)→PMF α):
 bDraw (fX JointPrefix M Salt RejectPrefix Sigma CT K R) (fun θ _ _ _=>f θ)=
  (_root_.Cslib.Probability.PMF.uniformOfFintype _).bind f:=by
 simp [bDraw,fX,z_,PMF.bind_const]
theorem bug (af:S.UniformSamplers) (pk:PK) (m ab:M) (s:Salt):
 ((ProbComp.eval S.toScheme.pke.sampleCoins).bind fun aa=>
  (_root_.Cslib.Probability.PMF.uniformOfFintype (JointInput JointPrefix M Salt→R)).bind fun θ=>
   PMF.pure (decide (S.toScheme.pke.encDet pk m (θ (S.toScheme.jointInput pk m s))=
    S.toScheme.pke.encDet pk ab aa))) true=
  ENNReal.ofReal (S.toScheme.pke.pairCollProb pk m ab):=by
 have e: ∀aa:R,((_root_.Cslib.Probability.PMF.uniformOfFintype (JointInput JointPrefix M Salt→R)).bind fun θ=>
  PMF.pure (decide (S.toScheme.pke.encDet pk m (θ (S.toScheme.jointInput pk m s))=
   S.toScheme.pke.encDet pk ab aa)))=
  (ProbComp.eval S.toScheme.pke.sampleCoins).bind fun r=>
   PMF.pure (decide (S.toScheme.pke.encDet pk m r=S.toScheme.pke.encDet pk ab aa)):=by
  intro aa
  rw [af.2,←bwa (D:=R) (S.toScheme.jointInput pk m s),PMF.bind_map]
  rfl
 simp_rw [e]
 rw [PMF.bind_comm,ExplicitCoinPKE.pairCollProb,ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
 simp only [←PMF.bind_pure_comp,Function.comp_def]
theorem bue [Nonempty M] (ai:S.UniformSamplers) (pk:PK) (ag aa:M) (s:Salt):
    ((ProbComp.eval S.toScheme.pke.sampleCoins).bind fun ab=>
      bDraw (fX JointPrefix M Salt RejectPrefix Sigma CT K R) fun θ _ _ _=>
        PMF.pure (decide (∃m,m≠ag∧
          S.toScheme.pke.encDet pk m (θ (S.toScheme.jointInput pk m s))=
            S.toScheme.pke.encDet pk aa ab))) true≤
      ENNReal.ofReal (Fintype.card M*S.toScheme.pke.keyCollProb pk):=by
  simp only [btG]
  have ah:=bv5 (ProbComp.eval S.toScheme.pke.sampleCoins)
    (_root_.Cslib.Probability.PMF.uniformOfFintype (JointInput JointPrefix M Salt→R)) (fun m ab θ=>m≠ag∧
    S.toScheme.pke.encDet pk m (θ (S.toScheme.jointInput pk m s))=
      S.toScheme.pke.encDet pk aa ab) (fun m ab θ=>
    S.toScheme.pke.encDet pk m (θ (S.toScheme.jointInput pk m s))=
      S.toScheme.pke.encDet pk aa ab) (hP:=fun _ _=>inferInstance)
      (hQ:=fun _ _ _=>inferInstance) fun _ _ _ h=>h.2
  refine le_trans ah ?_
  simp only [S.bug ai]
  calc∑m:M,ENNReal.ofReal (S.toScheme.pke.pairCollProb pk m aa)
      ≤ ∑_m:M,ENNReal.ofReal (S.toScheme.pke.keyCollProb pk):=
        Finset.sum_le_sum fun m _=>ENNReal.ofReal_le_ofReal
          (Finset.le_sup' (fun af:M×M=>S.toScheme.pke.pairCollProb pk af.1 af.2)
            (Finset.mem_univ (m,aa)))
    _=ENNReal.ofReal (Fintype.card M*S.toScheme.pke.keyCollProb pk):=by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
theorem bu9 [Nonempty M] (pk:PK):S.toScheme.pke.keyCollProb pk≤1:=
 Finset.sup'_le _ _ fun aa _=>by
  unfold ExplicitCoinPKE.pairCollProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
   (by rw [ENNReal.ofReal_one];exact PMF.coe_le_one _ _)
theorem ajI [Nonempty M]:S.Wj:=by
  intro an ε ai
  unfold Ju
  have ao: ∀aa:PK×SK,
      ((ProbComp.eval S.sampleMsg).bind fun ab=>
        (ProbComp.eval S.sampleMsg).bind fun af=>
        (ProbComp.eval S.toScheme.pke.sampleCoins).bind fun ah=>
        (ProbComp.eval S.sampleSalt).bind fun ag=>
        bDraw (fX JointPrefix M Salt RejectPrefix Sigma CT K R) fun θ _ _ _=>
          PMF.pure (decide (∃m,m≠ab∧
            S.toScheme.pke.encDet aa.1 m (θ (S.toScheme.jointInput aa.1 m ag))=
              S.toScheme.pke.encDet aa.1 af ah))) true≤
        ENNReal.ofReal (Fintype.card M*S.toScheme.pke.keyCollProb aa.1):=by
    intro aa
    refine WZ _ _ _ _ fun ab=>?_
    refine WZ _ _ _ _ fun af=>?_
    rw [PMF.bind_comm]
    refine WZ _ _ _ _ fun ag=>?_
    exact S.bue an aa.1 ab af ag
  unfold ExplicitCoinPKE.CollisionBound ProbComp.expect at ai
  set E:= ∑' aa:PK×SK,ProbComp.eval S.toScheme.pke.keyGen aa*
    ENNReal.ofReal (S.toScheme.pke.keyCollProb aa.1) with aj
  have ak:E≤1:=by
    calc E≤ ∑' aa:PK×SK,ProbComp.eval S.toScheme.pke.keyGen aa*1:=
          tsum_le_tsum fun aa=>mul_le_mul' le_rfl
            (ENNReal.ofReal_le_one.mpr (S.bu9 aa.1))
      _=1:=by simp
  have al:E.toReal≤ε:=ai
  have aq:((ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
      (ProbComp.eval S.sampleMsg).bind fun ab=>
        (ProbComp.eval S.sampleMsg).bind fun af=>
        (ProbComp.eval S.toScheme.pke.sampleCoins).bind fun ah=>
        (ProbComp.eval S.sampleSalt).bind fun ag=>
        bDraw (fX JointPrefix M Salt RejectPrefix Sigma CT K R) fun θ _ _ _=>
          PMF.pure (decide (∃m,m≠ab∧
            S.toScheme.pke.encDet aa.1 m (θ (S.toScheme.jointInput aa.1 m ag))=
              S.toScheme.pke.encDet aa.1 af ah))) true≤
      ENNReal.ofReal (Fintype.card M)*E:=by
    rw [PMF.bind_apply,aj,←ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun aa=>?_
    calc _≤ProbComp.eval S.toScheme.pke.keyGen aa*
          ENNReal.ofReal (Fintype.card M*S.toScheme.pke.keyCollProb aa.1):=
          mul_le_mul' le_rfl (ao aa)
      _=_:=by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          ring
  calc _≤(ENNReal.ofReal (Fintype.card M)*E).toReal:=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ne_top_of_le_ne_top ENNReal.one_ne_top ak)) aq
    _=Fintype.card M*E.toReal:=by
        rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
    _≤Fintype.card M*ε:=mul_le_mul_of_nonneg_left al (Nat.cast_nonneg _)
theorem Gi (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk:PK)
 (c:CT) (af:Salt) (ab:K) (θ:JointInput JointPrefix M Salt→R)
 (h:Ciphertext CT Salt→K) (j:RejectionInput RejectPrefix Sigma CT Salt→K)
 (g:JointInput JointPrefix M Salt→K×R)
 (aa:Finset (JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt)):
 0≤S.bFind A pk c af ab θ h j g aa:=by
 unfold bFind
 rw [MeasuredPrefix.yZ _ _ (A.norm_init _)]
 exact MeasuredPrefix.y0 _ _ _ _ _
theorem OF (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk:PK)
 (c:CT) (aa:Salt) (ab:K) (θ:JointInput JointPrefix M Salt→R)
 (h:Ciphertext CT Salt→K) (j:RejectionInput RejectPrefix Sigma CT Salt→K)
 (g:JointInput JointPrefix M Salt→K×R)
 (af:Finset (JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt)):
 S.bFind A pk c aa ab θ h j g af≤1:=by
 unfold bFind MeasuredPrefix.findProbSC
 have:=Finset.sum_nonneg fun b (_:b∈univ)=>sq_nonneg
  ‖((A.prog ⟨pk,⟨c,aa⟩,ab⟩).toPrefix (bService h ⟨c,aa⟩)).statePunct foStep
   (A.init ⟨pk,⟨c,aa⟩,ab⟩) (combine (S.bG pk θ h g) j) af b‖
 linarith
theorem btN (pk:PK) (ag:M) (c:CT) (ah:Salt)
 (θ:JointInput JointPrefix M Salt→R)
 (aj: ¬ ∃m,m≠ag∧S.toScheme.pke.encDet pk m (θ (S.toScheme.jointInput pk m ah))=c):
 (S.bSet pk ag c ah θ:Finset (JointInput JointPrefix M Salt⊕
  RejectionInput RejectPrefix Sigma CT Salt))=S.wh pk ag ah:=by
 ext i
 rcases i with x|x
 ·obtain ⟨an,al,ao⟩:=x
  simp only [bSet,wh,Finset.mem_filter,Finset.mem_univ,true_and,Sum.elim_inl,
   decide_eq_true_eq,Finset.mem_singleton,Sum.inl.injEq,Scheme.jointInput,
   JointInput.mk.injEq]
  constructor
  ·rintro ⟨ab,af,aa|aa⟩
   ·exact ⟨ab,aa,af⟩
   ·by_contra ak
    refine aj ⟨al,fun ai=>ak ⟨ab,ai,af⟩,?_⟩
    subst ab af
    exact aa
  ·rintro ⟨ab,aa,af⟩
   exact ⟨ab,af,Or.inl aa⟩
 ·simp [bSet,wh]
theorem ajL (pk:PK) (m:M):
 ProbComp.eval (S.toScheme.pke.encrypt pk m)=
  (ProbComp.eval S.toScheme.pke.sampleCoins).map (S.toScheme.pke.encDet pk m):=by
 simp [ExplicitCoinPKE.encrypt,PMF.map,Function.comp_def]
theorem aka {ab ag ah af α β:Type}
 (aa:BSim ab ag ah af JointPrefix M Salt RejectPrefix Sigma CT K R)
 (f:(JointInput JointPrefix M Salt→R)→(Ciphertext CT Salt→K)→
  (RejectionInput RejectPrefix Sigma CT Salt→K)→(JointInput JointPrefix M Salt→K×R)→
  PMF α) (φ:α→β):
 (bDraw aa f).map φ=bDraw aa fun θ h j g=>(f θ h j g).map φ:=by
 simp [bDraw,PMF.map_bind]
noncomputable def zI {ah aj ak ai:Type}
 (ao:BSim ah aj ak ai JointPrefix M Salt RejectPrefix Sigma CT K R)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R):PMF Bool:=
 (ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
  (ProbComp.eval S.sampleMsg).bind fun an=>
  (ProbComp.eval S.sampleMsg).bind fun ab=>
  (ProbComp.eval S.toScheme.pke.sampleCoins).bind fun ag=>
  (ProbComp.eval S.sampleSalt).bind fun af=>
  (ProbComp.eval S.toScheme.sampleKey).bind fun al=>
  bDraw ao fun θ h j g=>
   bitOf (S.bFind A aa.1 (S.toScheme.pke.encDet aa.1 ab ag) af al θ h j g
    (S.bSet aa.1 an (S.toScheme.pke.encDet aa.1 ab ag) af θ))
noncomputable def Jv {ag ai aj ah:Type}
 (al:BSim ag ai aj ah JointPrefix M Salt RejectPrefix Sigma CT K R)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R):PMF Bool:=
 (ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
  (ProbComp.eval S.sampleMsg).bind fun ab=>
  (ProbComp.eval S.toScheme.pke.sampleCoins).bind fun an=>
  (ProbComp.eval S.sampleSalt).bind fun af=>
  (ProbComp.eval S.toScheme.sampleKey).bind fun ak=>
  bDraw al fun θ h j g=>
   let c:=S.toScheme.pke.encDet aa.1 ab an
   bitOf (S.bFind A aa.1 c af ak θ h j g (S.bSet aa.1 ab c af θ))
theorem btU {ab ag ah af:Type}
 (aa:BSim ab ag ah af JointPrefix M Salt RejectPrefix Sigma CT K R)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R):
 S.AO aa A=(S.Jv aa A true).toReal:=rfl
theorem btJ {ah aj ak ai:Type}
 (ag:BSim ah aj ak ai JointPrefix M Salt RejectPrefix Sigma CT K R)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk:PK) (af:M) (c:CT):
 (S.bOut ag A pk af c).map not=
  (ProbComp.eval S.sampleSalt).bind fun aa=>
  (ProbComp.eval S.toScheme.sampleKey).bind fun ab=>
  bDraw ag fun θ h j g=>
   bitOf (S.bFind A pk c aa ab θ h j g (S.bSet pk af c aa θ)):=by
 unfold bOut
 simp only [PMF.map_bind,aka]
 congr 1;funext aa;congr 1;funext ab;congr 1;funext θ h j g
 rw [akI _ (S.Gi _ _ _ _ _ _ _ _ _ _) (S.OF _ _ _ _ _ _ _ _ _ _),
  PMF.map_comp]
 have:(not∘not)=id:=by funext b;simp
 rw [this,PMF.map_id]
theorem btI {ah aj ak ai:Type}
 (ag:BSim ah aj ak ai JointPrefix M Salt RejectPrefix Sigma CT K R)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk:PK) (af:M) (c:CT):
 S.bOut ag A pk af c=
  (ProbComp.eval S.sampleSalt).bind fun aa=>
  (ProbComp.eval S.toScheme.sampleKey).bind fun ab=>
  bDraw ag fun θ h j g=>
   (bitOf (S.bFind A pk c aa ab θ h j g (S.bSet pk af c aa θ))).map not:=by
 unfold bOut
 congr 1;funext aa;congr 1;funext ab;unfold bDraw
 congr 1;funext al;congr 1;funext ao;congr 1;funext aq;congr 1;funext an
 beta_reduce
 rw [akI _ (S.Gi _ _ _ _ _ _ _ _ _ _) (S.OF _ _ _ _ _ _ _ _ _ _)]
theorem ajx {β:Type} (k:M×M→PMF β):
 S.bMsgs.bind k=(ProbComp.eval S.sampleMsg).bind fun aa=>
  (ProbComp.eval S.sampleMsg).bind fun ab=>k (aa,ab):=by
 simp only [bMsgs,PMF.bind_bind,PMF.bind_map,Function.comp_def]
theorem bvt {ah aj ak ai:Type}
 (ab:BSim ah aj ak ai JointPrefix M Salt RejectPrefix Sigma CT K R)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R):
 S.toScheme.pke.qCpaWin (S.qCpaReduction ab A)=
  2⁻¹ *S.Jv ab A true+2⁻¹ *S.zI ab A false:=by
 have ao: ∀pk,∑aa:M×M,∑' x:Bool×CT,S.toScheme.pke.qCpaChal pk aa x*
  (S.qCpaReduction ab A).w pk aa x.2 x.1=
  (S.bMsgs.bind fun aa=>(S.toScheme.pke.qCpaChal pk aa).bind fun x=>
   (S.bOut ab A pk aa.1 x.2).map (· ==x.1)) true:=by
  intro pk
  rw [PMF.bind_apply,tsum_fintype]
  refine Finset.sum_congr rfl fun aa _=>?_
  rw [PMF.bind_apply,←ENNReal.tsum_mul_left]
  refine tsum_congr fun x=>?_
  simp only [qCpaReduction,W0]
  ring
 have hG: ∀pk,(S.bMsgs.bind fun aa=>(S.toScheme.pke.qCpaChal pk aa).bind fun x=>
  (S.bOut ab A pk aa.1 x.2).map (· ==x.1))=
  (_root_.Cslib.Probability.PMF.uniformOfFintype Bool).bind fun af=>S.bMsgs.bind fun aa=>
   (ProbComp.eval (S.toScheme.pke.encrypt pk (if af then aa.2 else aa.1))).bind fun c=>
    (S.bOut ab A pk aa.1 c).map (· ==af):=by
  intro pk
  simp only [ExplicitCoinPKE.qCpaChal,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  rw [PMF.bind_comm]
 have al:S.toScheme.pke.qCpaWin (S.qCpaReduction ab A)=
  ((ProbComp.eval S.toScheme.pke.keyGen).bind fun ag=>
   (_root_.Cslib.Probability.PMF.uniformOfFintype Bool).bind fun af=>S.bMsgs.bind fun aa=>
   (ProbComp.eval (S.toScheme.pke.encrypt ag.1 (if af then aa.2 else aa.1))).bind
    fun c=>(S.bOut ab A ag.1 aa.1 c).map (· ==af)) true:=by
  unfold ExplicitCoinPKE.qCpaWin
  rw [PMF.bind_apply]
  refine tsum_congr fun ag=>?_
  rw [ao,hG]
 rw [al,PMF.bind_comm,PMF.bind_apply,tsum_fintype,Fintype.sum_bool]
 simp only [_root_.Cslib.Probability.PMF.uniformOfFintype_apply,Fintype.card_bool,Nat.cast_ofNat]
 rw [add_comm]
 congr 2
 ·congr 1
  unfold Jv
  congr 1;funext ag
  have aq:(fun b:Bool=>b==false)=not:=by funext b;cases b<;>rfl
  simp only [ajx,PMF.bind_const,Bool.false_eq_true,↓reduceIte,ajL,
   PMF.bind_map,Function.comp_def,aq,S.btJ]
 ·rw [←bv6]
  congr 1
  unfold zI
  simp only [PMF.map_bind,aka]
  congr 1;funext ag
  have an:(fun b:Bool=>b==true)=id:=by funext b;cases b<;>rfl
  simp only [ajx,↓reduceIte,ajL,PMF.bind_map,Function.comp_def,an,
   PMF.map_id,S.btI]
theorem btT {al ao aq an:Type}
 (ab:BSim al ao aq an JointPrefix M Salt RejectPrefix Sigma CT K R)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R):
 (S.zI ab A true).toReal≤S.Jw ab A+S.Ju ab:=by
 unfold Jw Ju
 rw [←ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
 refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _,PMF.apply_ne_top _ _⟩)
  ?_
 unfold zI
 refine AU _ _ _ _ _ fun aa=>?_
 refine AU _ _ _ _ _ fun ag=>?_
 refine AU _ _ _ _ _ fun ah=>?_
 refine AU _ _ _ _ _ fun ak=>?_
 refine AU _ _ _ _ _ fun ai=>?_
 refine bv4 _ _ _ _ _ fun ar=>?_
 unfold bDraw
 refine AU _ _ _ _ _ fun aj=>?_
 refine AU _ _ _ _ _ fun av=>?_
 refine AU _ _ _ _ _ fun aw=>?_
 refine AU _ _ _ _ _ fun au=>?_
 beta_reduce
 by_cases af: ∃m,m≠ag∧S.toScheme.pke.encDet aa.1 m
  (ab.coin.eval aj (S.toScheme.jointInput aa.1 m ai))=
   S.toScheme.pke.encDet aa.1 ah ak
 ·calc _≤1:=PMF.coe_le_one _ _
  _=PMF.pure (decide (∃m,m≠ag∧S.toScheme.pke.encDet aa.1 m
   (ab.coin.eval aj (S.toScheme.jointInput aa.1 m ai))=
    S.toScheme.pke.encDet aa.1 ah ak)) true:=by simp [PMF.pure_apply,af]
  _≤_:=le_add_self
 ·rw [S.btN _ _ _ _ _ af]
  exact le_self_add
theorem ajP:S.Wm:=by
 intro A al an ak _ _
 have ah:=S.bvt (fX JointPrefix M Salt RejectPrefix Sigma CT K R) A
 have ai:=S.btT (fX JointPrefix M Salt RejectPrefix Sigma CT K R) A
 set U:=fX JointPrefix M Salt RejectPrefix Sigma CT K R
 have ag:=JointKEM.pmf_bool_sum (S.zI U A)
 have ab:=PMF.apply_ne_top (S.Jv U A) true
 have af:=PMF.apply_ne_top (S.zI U A) true
 have aa:=PMF.apply_ne_top (S.zI U A) false
 have aj:(S.toScheme.pke.qCpaWin (S.qCpaReduction U A)).toReal=
  (S.Jv U A true).toReal/2+(1-(S.zI U A true).toReal)/2:=by
  rw [ah,ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) ab)
   (ENNReal.mul_ne_top (by simp) aa),ENNReal.toReal_mul,ENNReal.toReal_mul]
  have:(S.zI U A false).toReal=1-(S.zI U A true).toReal:=by
   have:=congrArg ENNReal.toReal ag
   rw [ENNReal.toReal_add af aa,ENNReal.toReal_one] at this
   linarith
  rw [this]
  simp
  ring
 rw [S.btU]
 unfold ExplicitCoinPKE.qCpaAdvantage
 have:=le_abs_self ((S.toScheme.pke.qCpaWin (S.qCpaReduction U A)).toReal-1/2)
 linarith
theorem buG
 (af:QAttack.aah (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt) ((K×R)×K) (Ciphertext CT Salt) (Option K)
  (JointReply K R⊕K))
 {W:Type} [Fintype W]
 (svc:Service (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
  (JointReply K R⊕K) (Ciphertext CT Salt) (Option K))
 (T:JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt→
  JointReply K R⊕K)
 (aa:Finset (JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt))
 (ab: ∀x∈aa,tagOf x=Tag.g)
 (ψ:ValueState (JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt)
  ((K×R)×K) W) {B:Type} [Fintype B]
 (a:QAttack (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
  ((K×R)×K) W (Ciphertext CT Salt) (Option K) B):
 (a.toPrefixOnly svc Tag.g foStep T).findProbSC foStep ψ T aa=
  (a.toPrefix svc).findProbSC foStep ψ T aa:=by
 unfold MeasuredPrefix.findProbSC
 simp only [af W svc Tag.g foStep T T (fun _ _=>rfl) aa ab ψ a]
section
abbrev ajs (JointPrefix M Salt RejectPrefix Sigma CT K R:Type):=
 (i:TableIdx JointPrefix M Salt RejectPrefix Sigma CT)→
  TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i
abbrev AN (JointPrefix M Salt RejectPrefix Sigma CT K R:Type):=
 (JointInput JointPrefix M Salt→R)×(JointInput JointPrefix M Salt→K)×
  (Ciphertext CT Salt→K)×(RejectionInput RejectPrefix Sigma CT Salt→K)
def Cv:AN JointPrefix M Salt RejectPrefix Sigma CT K R≃
 ajs JointPrefix M Salt RejectPrefix Sigma CT K R where
 toFun q:=fun i=>match i with
  | .inl (.inl (.inl x))=>q.1 x
  | .inl (.inl (.inr x))=>q.2.1 x
  | .inl (.inr c)=>q.2.2.1 c
  | .inr r=>q.2.2.2 r
 invFun t:=(fun x=>t (.inl (.inl (.inl x))),fun x=>t (.inl (.inl (.inr x))),
  fun c=>t (.inl (.inr c)),fun r=>t (.inr r))
 left_inv q:=rfl
 right_inv t:=by
  funext i
  rcases i with ((x|x)|c)|r<;>rfl
end
set_option linter.style.haveILetI false in
theorem bvr (aa:S.UniformSamplers):
 PMF.pi S.tableDist=
  (_root_.Cslib.Probability.PMF.uniformOfFintype (AN JointPrefix M Salt RejectPrefix Sigma CT K R)).map
   Cv:=by
 classical
 letI ab: ∀i,Fintype (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i):=
  fun i=>Fintype.ofFinite _
 haveI af: ∀i,Nonempty (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i):=by
  intro i;rcases i with ((x|x)|c)|r<;>exact inferInstance
 have h:S.tableDist=fun i=>_root_.Cslib.Probability.PMF.uniformOfFintype
  (TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i):=by
  funext i
  rcases i with ((x|x)|c)|r
  ·change ProbComp.eval S.toScheme.pke.sampleCoins=_
   rw [aa.2];congr;exact Subsingleton.elim _ _
  ·change ProbComp.eval S.toScheme.sampleKey=_
   rw [aa.1];congr;exact Subsingleton.elim _ _
  ·change ProbComp.eval S.toScheme.sampleKey=_
   rw [aa.1];congr;exact Subsingleton.elim _ _
  ·change ProbComp.eval S.toScheme.sampleKey=_
   rw [aa.1];congr;exact Subsingleton.elim _ _
 letI hP:Fintype (ajs JointPrefix M Salt RejectPrefix Sigma CT K R):=Fintype.ofFinite _
 rw [h,Probability.PMF.pi_uniformOfFintype,PMF.uniformOfFintype_map_equiv Cv]
 congr 1
 exact Subsingleton.elim _ _
abbrev u8 (JointPrefix M Salt RejectPrefix Sigma CT K R:Type):=
 R×K×(JointInput JointPrefix M Salt→R)×(Ciphertext CT Salt→K)×
  (RejectionInput RejectPrefix Sigma CT Salt→K)×(JointInput JointPrefix M Salt→K×R)
abbrev Ow (JointPrefix M Salt RejectPrefix Sigma CT K R:Type):=
 (JointInput JointPrefix M Salt→R)×(Ciphertext CT Salt→K)×
  (RejectionInput RejectPrefix Sigma CT Salt→K)×(JointInput JointPrefix M Salt→K×R)
abbrev Ox (JointPrefix M Salt RejectPrefix Sigma CT K R:Type):=
 AN JointPrefix M Salt RejectPrefix Sigma CT K R×
  (R×K×(JointInput JointPrefix M Salt→R))
def ik (pk:PK) (m:M) (s:Salt) (aa:R):Ciphertext CT Salt:=
 ⟨S.toScheme.pke.encDet pk m aa,s⟩
def Cm (pk:PK) (m:M) (s:Salt) (y:u8 JointPrefix M Salt RejectPrefix Sigma CT K R)
 (x:JointInput JointPrefix M Salt):R:=
 if x=S.toScheme.jointInput pk m s then y.1
 else if x.keyPrefix=S.toScheme.jointPrefix pk then y.2.2.1 x else (y.2.2.2.2.2 x).2
def Gj (pk:PK) (m:M) (s:Salt) (y:u8 JointPrefix M Salt RejectPrefix Sigma CT K R):
 Ciphertext CT Salt→K:=
 Function.update y.2.2.2.1 (S.ik pk m s y.1) y.2.1
def Wu (pk:PK) (m:M) (s:Salt) (q:Ox JointPrefix M Salt RejectPrefix Sigma CT K R):
 u8 JointPrefix M Salt RejectPrefix Sigma CT K R:=
 (q.1.1 (S.toScheme.jointInput pk m s),
  q.1.2.2.1 (S.ik pk m s (q.1.1 (S.toScheme.jointInput pk m s))),
  fun x=>if x=S.toScheme.jointInput pk m s then q.2.1
   else if x.keyPrefix=S.toScheme.jointPrefix pk then q.1.1 x else q.2.2.2 x,
  Function.update q.1.2.2.1 (S.ik pk m s (q.1.1 (S.toScheme.jointInput pk m s))) q.2.2.1,
  q.1.2.2.2,
  fun x=>(q.1.2.1 x,if x.keyPrefix=S.toScheme.jointPrefix pk then q.2.2.2 x else q.1.1 x))
def xU (pk:PK) (m:M) (s:Salt) (y:u8 JointPrefix M Salt RejectPrefix Sigma CT K R):
 Ox JointPrefix M Salt RejectPrefix Sigma CT K R:=
 ((S.Cm pk m s y,fun x=>(y.2.2.2.2.2 x).1,S.Gj pk m s y,y.2.2.2.2.1),
  (y.2.2.1 (S.toScheme.jointInput pk m s),y.2.2.2.1 (S.ik pk m s y.1),
   fun x=>if x.keyPrefix=S.toScheme.jointPrefix pk then (y.2.2.2.2.2 x).2 else y.2.2.1 x))
theorem OU (pk:PK) (m:M) (s:Salt):
 (S.toScheme.jointInput pk m s).keyPrefix=S.toScheme.jointPrefix pk:=by
 unfold Scheme.jointInput;rfl
def ajy (pk:PK) (m:M) (s:Salt):
 Ox JointPrefix M Salt RejectPrefix Sigma CT K R≃
  u8 JointPrefix M Salt RejectPrefix Sigma CT K R where
 toFun:=S.Wu pk m s
 invFun:=S.xU pk m s
 left_inv q:=by
  obtain ⟨⟨an,ai,ah,ag⟩,ak,U,γ⟩:=q
  have af:=S.OU pk m s
  simp only [Wu,xU,Gj,Function.update_idem,Function.update_eq_self,
   Function.update_self,Prod.mk.injEq,ite_true,and_true,true_and]
  refine ⟨?_,?_⟩
  ·funext x
   by_cases ab:x=S.toScheme.jointInput pk m s
   ·subst ab;simp [Cm]
   ·by_cases aa:x.keyPrefix=S.toScheme.jointPrefix pk<;>simp [Cm,ab,aa]
  ·funext x
   by_cases aa:x.keyPrefix=S.toScheme.jointPrefix pk
   ·simp [aa]
   ·have ab:x≠S.toScheme.jointInput pk m s:=fun h=>aa (h▸af)
    simp [ab,aa]
 right_inv y:=by
  obtain ⟨al,aj,θ,h,j,g⟩:=y
  have af:=S.OU pk m s
  simp only [Wu,xU,Cm,Gj,ite_true,Function.update_self,
   Function.update_idem,Function.update_eq_self,Prod.mk.injEq,true_and]
  refine ⟨?_,?_⟩
  ·funext x
   by_cases ab:x=S.toScheme.jointInput pk m s
   ·subst ab;simp
   ·by_cases aa:x.keyPrefix=S.toScheme.jointPrefix pk<;>simp [ab,aa]
  ·funext x
   by_cases aa:x.keyPrefix=S.toScheme.jointPrefix pk
   ·simp [aa]
   ·have ab:x≠S.toScheme.jointInput pk m s:=fun h=>aa (h▸af)
    simp [ab,aa]
theorem bur
 (f ab:Ciphertext CT Salt→OracleComp (QSpec JointPrefix M Salt RejectPrefix Sigma CT K R)
  (Option K)) (ag: ∀c,(f c).IsQueryBounded 2) (ah: ∀c,(ab c).IsQueryBounded 2)
 (aa:Ciphertext CT Salt) (h: ∀c,c≠aa→f c=ab c):
 decapsService f ag aa=decapsService ab ah aa:=by
 unfold decapsService
 congr 1
 funext c
 by_cases af:c=aa
 ·simp [af]
 ·simp [af,h c af]
theorem btL (h:Ciphertext CT Salt→K) (aa:Ciphertext CT Salt)
 (T:JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt→
  JointReply K R⊕K)
 (ab:Finset (JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt)):
 (bService h aa).Bn T ab:=by
 intro c i ag
 by_cases af:c=aa<;>
  simp [bService,decapsService,af,OracleComp.queriesWith_pure] at ag
@[simp] theorem akD (q:AN JointPrefix M Salt RejectPrefix Sigma CT K R)
 (x:JointInput JointPrefix M Salt):Cv q (.inl (.inl (.inl x)))=q.1 x:=rfl
@[simp] theorem bvU (q:AN JointPrefix M Salt RejectPrefix Sigma CT K R)
 (x:JointInput JointPrefix M Salt):Cv q (.inl (.inl (.inr x)))=q.2.1 x:=rfl
@[simp] theorem akE (q:AN JointPrefix M Salt RejectPrefix Sigma CT K R)
 (c:Ciphertext CT Salt):Cv q (.inl (.inr c))=q.2.2.1 c:=rfl
@[simp] theorem bNf (q:AN JointPrefix M Salt RejectPrefix Sigma CT K R)
 (r:RejectionInput RejectPrefix Sigma CT Salt):Cv q (.inr r)=q.2.2.2 r:=rfl
theorem aj0 (pk:PK) (m:M) (s:Salt):
 (S.toScheme.jointInput pk m s).message=m:=by
 unfold Scheme.jointInput;rfl
theorem aj1 (pk:PK) (m:M) (s:Salt):
 (S.toScheme.jointInput pk m s).salt=s:=by
 unfold Scheme.jointInput;rfl
def D6 (pk:PK) (m:M) (s:Salt)
 (y:u8 JointPrefix M Salt RejectPrefix Sigma CT K R):
 JointInput JointPrefix M Salt→JointReply K R:=
 S.g5Of pk (Cv (S.xU pk m s y).1)
noncomputable def fw (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk:PK)
 (b:Bool) (m:M) (s:Salt) (aa:K)
 (y:u8 JointPrefix M Salt RejectPrefix Sigma CT K R):ℝ:=
 A.acceptProb foStep (bService y.2.2.2.1 (S.ik pk m s y.1))
  (combine (S.D6 pk m s y) y.2.2.2.2.1) ⟨pk,S.ik pk m s y.1,if b then aa else y.2.1⟩
noncomputable def ij (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk:PK)
 (b:Bool) (m:M) (s:Salt) (aa:K)
 (y:u8 JointPrefix M Salt RejectPrefix Sigma CT K R):ℝ:=
 A.acceptProb foStep (bService y.2.2.2.1 (S.ik pk m s y.1))
  (combine (S.bG pk y.2.2.1 y.2.2.2.1 y.2.2.2.2.2) y.2.2.2.2.1)
  ⟨pk,S.ik pk m s y.1,if b then aa else y.2.1⟩
noncomputable def fW (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk:PK)
 (b:Bool) (m:M) (s:Salt) (aa:K)
 (y:u8 JointPrefix M Salt RejectPrefix Sigma CT K R):ℝ:=
 S.bFind A pk (S.toScheme.pke.encDet pk m y.1) s (if b then aa else y.2.1) y.2.2.1 y.2.2.2.1
  y.2.2.2.2.1 y.2.2.2.2.2 (S.bSet pk m (S.toScheme.pke.encDet pk m y.1) s y.2.2.1)
abbrev Wh (JointPrefix M Salt RejectPrefix Sigma CT K R:Type):=
 M×Salt×K×u8 JointPrefix M Salt RejectPrefix Sigma CT K R
noncomputable def gk:PMF (Wh JointPrefix M Salt RejectPrefix Sigma CT K R):=
 (ProbComp.eval S.sampleMsg).bind fun m=>(ProbComp.eval S.sampleSalt).bind fun s=>
 (ProbComp.eval S.toScheme.sampleKey).bind fun k=>
 (_root_.Cslib.Probability.PMF.uniformOfFintype (u8 JointPrefix M Salt RejectPrefix Sigma CT K R)).bind fun y=>
  PMF.pure (m,s,k,y)
def btV (ω:Wh JointPrefix M Salt RejectPrefix Sigma CT K R):
 Wh JointPrefix M Salt RejectPrefix Sigma CT K R:=
 (ω.1,ω.2.1,ω.2.2.2.2.1,(ω.2.2.2.1,ω.2.2.1,ω.2.2.2.2.2))
theorem ajA (pk : PK) (m : M) (s : Salt)
    (y : u8 JointPrefix M Salt RejectPrefix Sigma CT K R)
    (x : JointInput JointPrefix M Salt ⊕ RejectionInput RejectPrefix Sigma CT Salt)
    (hx : x ∉ S.bSet pk m (S.toScheme.pke.encDet pk m y.1) s y.2.2.1) :
    combine (S.D6 pk m s y) y.2.2.2.2.1 x =
      combine (S.bG pk y.2.2.1 y.2.2.2.1 y.2.2.2.2.2) y.2.2.2.2.1 x := by
  obtain ⟨θs, kq, θ, h, j, g⟩ := y
  rcases x with x | r
  · simp only [Hn]
    congr 1
    simp only [bSet, mem_filter, mem_univ, true_and, Sum.elim_inl, decide_eq_true_eq, not_and,
      not_or] at hx
    have hxs := S.OU pk m s
    by_cases hp : x.keyPrefix = S.toScheme.jointPrefix pk
    · have hne : x ≠ S.toScheme.jointInput pk m s := by
        rintro rfl
        exact (hx hp (S.aj1 pk m s)).1 (S.aj0 pk m s)
      have hc : (⟨S.toScheme.pke.encDet pk x.message (θ x), x.salt⟩ : Ciphertext CT Salt) ≠
          S.ik pk m s θs := by
        intro heq
        unfold ik at heq
        injection heq with h1 h2
        exact (hx hp h2).2 h1
      simp only [D6, g5Of, bG, gOf, ldOfTable, hp, ↓reduceIte, akD,
        akE, xU, Cm, hne, Gj]
      rw [Function.update_of_ne hc]
    · have hne : x ≠ S.toScheme.jointInput pk m s := fun h => hp (h ▸ hxs)
      simp only [D6, g5Of, bG, gOf, hp, ↓reduceIte, akD, bvU,
        xU, Cm, hne]
  · rfl
theorem btW (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (ak aD aB:ℕ)
 (ao:A.QueryBounded ak aD aB) (pk:PK) (b:Bool) (m:M) (s:Salt) (ah:K)
 (y:u8 JointPrefix M Salt RejectPrefix Sigma CT K R):
 |S.fw A pk b m s ah y-S.ij A pk b m s ah y| ≤
  2*Real.sqrt (ak*S.fW A pk b m s ah y):=by
 set ab:KEM.Challenge PK (Ciphertext CT Salt) K:=
  ⟨pk,S.ik pk m s y.1,if b then ah else y.2.1⟩ with aG
 set svc:=bService (JointPrefix:=JointPrefix) (M:=M) (RejectPrefix:=RejectPrefix)
  (Sigma:=Sigma) (R:=R) y.2.2.2.1 (S.ik pk m s y.1) with aH
 set aa:=combine (S.bG pk y.2.2.1 y.2.2.2.1 y.2.2.2.2.2) y.2.2.2.2.1 with aF
 set ag:=combine (S.D6 pk m s y) y.2.2.2.2.1 with aE
 set ai:=S.bSet pk m (S.toScheme.pke.encDet pk m y.1) s y.2.2.1 with av
 set p:=(A.prog ab).toPrefixOnly svc Tag.g foStep aa with an
 have al: ∀x,x∉ai→ag x=aa x:=fun x aj=>S.ajA pk m s y x aj
 have ay:p.ServicesAgree aa ag:=
  MeasuredPrefix.KA aa ag ai al p
   (QAttack.KM svc Tag.g foStep aa aa ai
    (btL _ _ _ _) _)
 have aw:p.queryCount≤ak:=by
  rw [an,QAttack.yc]
  exact (ao ab).1
 have aA:=O2H.Q0 (step:=foStep) (A.norm_init ab) p aa ag ai al
  ay ak aw (univ.filter fun af=>A.guess ab af.1 af.2)
 have ax: ∀x,tagOf x≠Tag.g→aa x=ag x:=by
  intro x aj
  rcases x with x|r
  ·exact absurd rfl aj
  ·rfl
 have ar:S.fw A pk b m s ah y=
  p.acceptProb foStep (A.init ab) ag (univ.filter fun af=>A.guess ab af.1 af.2):=
  (QAttack.CR svc Tag.g foStep ag aa ax (A.init ab) (A.prog ab)
   _).symm
 have au:S.ij A pk b m s ah y=
  p.acceptProb foStep (A.init ab) aa (univ.filter fun af=>A.guess ab af.1 af.2):=
  (QAttack.CR svc Tag.g foStep aa aa (fun _ _=>rfl) (A.init ab)
   (A.prog ab) _).symm
 have aq:S.fW A pk b m s ah y=p.findProbSC foStep (A.init ab) aa ai:=by
  rw [an,buG QAttack.Ra]
  ·rfl
  ·intro x aj
   rcases x with x|r
   ·rfl
   ·simp [av,bSet] at aj
 rw [ar,au,aq,abs_sub_comm]
 exact aA
theorem ajz (aa:S.UniformSamplers):
 S.gk.map btV=S.gk:=by
 unfold gk
 simp only [PMF.map_bind,PMF.pure_map]
 congr 1;funext m;congr 1;funext s
 rw [aa.1]
 simp only [Cx (α:=R)
  (γ:=K×Ow JointPrefix M Salt RejectPrefix Sigma CT K R),
  Cx (α:=K) (γ:=Ow JointPrefix M Salt RejectPrefix Sigma CT K R)]
 exact bvW _ _ _ (fun k af ab z=>PMF.pure (m,s,k,(af,ab,z)))
theorem ajE (aa:S.UniformSamplers)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk:PK):
 (S.gk.bind fun ω=>bitOf (S.ij A pk true ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))=
  S.gk.bind fun ω=>bitOf (S.ij A pk false ω.1 ω.2.1 ω.2.2.1 ω.2.2.2):=by
 conv_rhs=>rw [←S.ajz aa,PMF.bind_map]
 rfl
theorem ajC (aa:S.UniformSamplers)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk:PK):
 (S.gk.bind fun ω=>bitOf (S.fW A pk true ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))=
  S.gk.bind fun ω=>bitOf (S.fW A pk false ω.1 ω.2.1 ω.2.2.1 ω.2.2.2):=by
 conv_rhs=>rw [←S.ajz aa,PMF.bind_map]
 rfl
theorem ajB (af:S.UniformSamplers)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk:PK):
 (S.gk.bind fun ω=>bitOf (S.fW A pk true ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))=
  (ProbComp.eval S.sampleMsg).bind fun aa=>
  (ProbComp.eval S.toScheme.pke.sampleCoins).bind fun ah=>
  (ProbComp.eval S.sampleSalt).bind fun ab=>
  (ProbComp.eval S.toScheme.sampleKey).bind fun ag=>
  bDraw (fX JointPrefix M Salt RejectPrefix Sigma CT K R) fun θ h j g=>
   let c:=S.toScheme.pke.encDet pk aa ah
   bitOf (S.bFind A pk c ab ag θ h j g (S.bSet pk aa c ab θ)):=by
 unfold gk
 simp only [PMF.bind_bind,PMF.pure_bind]
 congr 1;funext m
 simp only [Cx (α:=R)
  (γ:=K×Ow JointPrefix M Salt RejectPrefix Sigma CT K R),
  Cx (α:=K) (γ:=Ow JointPrefix M Salt RejectPrefix Sigma CT K R),
  Cx (α:=JointInput JointPrefix M Salt→R),
  Cx (α:=Ciphertext CT Salt→K),
  Cx (α:=RejectionInput RejectPrefix Sigma CT Salt→K)]
 simp only [fW,↓reduceIte,PMF.bind_const]
 rw [af.2,bvV]
 simp only [bDraw,fX,z_,id]
 congr!
theorem ajD (af:S.UniformSamplers)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (b:Bool):
 S.qG5Game A b=(ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
  S.gk.bind fun ω=>bitOf (S.fw A aa.1 b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2):=by
 unfold qG5Game qGameOf gk
 simp only [PMF.bind_bind,PMF.pure_bind,PMF.bind_const]
 congr 1;funext aa;congr 1;funext m;congr 1;funext s;congr 1;funext ao
 rw [S.bvr af,PMF.bind_map]
 rw [show∀F:AN JointPrefix M Salt RejectPrefix Sigma CT K R→PMF Bool,
  (_root_.Cslib.Probability.PMF.uniformOfFintype _).bind F=(_root_.Cslib.Probability.PMF.uniformOfFintype
   (Ox JointPrefix M Salt RejectPrefix Sigma CT K R)).bind fun q=>F q.1 from
  fun F=>by
   rw [Cx (α:=AN JointPrefix M Salt RejectPrefix Sigma CT K R)]
   simp only [PMF.bind_const]]
 rw [bv_ (S.ajy aa.1 m s)]
 congr 1;funext y
 have an:(S.ajy aa.1 m s).symm y=S.xU aa.1 m s y:=rfl
 simp only [Function.comp_apply,an]
 set t:=Cv (S.xU aa.1 m s y).1 with ht
 have ab:=S.OU aa.1 m s
 have ah:(S.g5Of aa.1 t (S.toScheme.jointInput aa.1 m s)).coins=y.1:=by
  simp [ht,g5Of,gOf,ab,xU,Cm]
 have ai:(⟨S.toScheme.pke.encDet aa.1 m
  (S.g5Of aa.1 t (S.toScheme.jointInput aa.1 m s)).coins,s⟩:Ciphertext CT Salt)=
  S.ik aa.1 m s y.1:=by
  rw [ah];rfl
 have ak:(S.g5Of aa.1 t (S.toScheme.jointInput aa.1 m s)).key=y.2.1:=by
  have:(⟨S.toScheme.pke.encDet aa.1 (S.toScheme.jointInput aa.1 m s).message
   (gOf t (S.toScheme.jointInput aa.1 m s)).coins,
   (S.toScheme.jointInput aa.1 m s).salt⟩:Ciphertext CT Salt)=
   S.ik aa.1 m s y.1:=by
   rw [S.aj0,S.aj1]
   simp [ht,gOf,xU,Cm,ik]
  simp only [g5Of,ab,↓reduceIte,ldOfTable]
  rw [this,ht,akE]
  simp [xU,Gj]
 have al:g5Service t (S.ik aa.1 m s y.1)=
  bService y.2.2.2.1 (S.ik aa.1 m s y.1):=by
  refine bur _ _ _ _ _ fun c ag=>?_
  simp [ht,ldOfTable,xU,Gj,Function.update_of_ne ag]
 have aj:jOf t=y.2.2.2.2.1:=rfl
 simp only [fw,D6,QAdversary.output]
 change bitOf (A.acceptProb foStep (g5Service t _) (combine (S.g5Of aa.1 t) (jOf t)) _)=_
 rw [ai,ak,al,aj]
theorem btY (al:S.UniformSamplers)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa aq ao:ℕ)
 (aw:A.QueryBounded aa aq ao) (pk:PK):
 |guessWin (fun b=>S.gk.bind fun ω=>
  bitOf (S.fw A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))-1/2| ≤
  2*Real.sqrt (aa*((S.gk.bind fun ω=>
   bitOf (S.fW A pk true ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)) true).toReal):=by
 rw [akJ]
 set ν:=S.gk with aA
 have ah: ∀b,((ν.bind fun ω=>bitOf (S.fw A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))
  true).toReal= ∑ω,(ν ω).toReal*S.fw A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2:=
  fun b=>Gs _ _ (fun _=>QAdversary.wD _ _ _ _ _)
   (fun _=>QAdversary.wC _ _ _ _ _)
 have ai: ∀b,((ν.bind fun ω=>bitOf (S.ij A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))
  true).toReal= ∑ω,(ν ω).toReal*S.ij A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2:=
  fun b=>Gs _ _ (fun _=>QAdversary.wD _ _ _ _ _)
   (fun _=>QAdversary.wC _ _ _ _ _)
 have ag: ∀b,((ν.bind fun ω=>bitOf (S.fW A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))
  true).toReal= ∑ω,(ν ω).toReal*S.fW A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2:=
  fun b=>Gs _ _ (fun _=>S.Gi _ _ _ _ _ _ _ _ _ _)
   (fun _=>S.OF _ _ _ _ _ _ _ _ _ _)
 have ak:=congrArg (fun q:PMF Bool=>(q true).toReal) (S.ajE al A pk)
 have aj:=congrArg (fun q:PMF Bool=>(q true).toReal) (S.ajC al A pk)
 rw [ai,ai] at ak
 rw [ag,ag] at aj
 have an: ∀b,|(∑ω,(ν ω).toReal*S.fw A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)-
  ∑ω,(ν ω).toReal*S.ij A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2| ≤
  2*Real.sqrt (aa* ∑ω,(ν ω).toReal*S.fW A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2):=by
  intro b
  have h:=O2H.CQ ν
   (fun ω=>S.fw A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)
   (fun ω=>S.ij A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)
   (fun ω=>aa*S.fW A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) (c:=2) (by norm_num)
   (fun ω=>mul_nonneg (Nat.cast_nonneg _) (S.Gi _ _ _ _ _ _ _ _ _ _))
   (fun ω=>S.btW A aa aq ao aw pk b _ _ _ _)
  refine h.trans_eq ?_
  congr 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _=>by ring
 rw [ah,ah,ag]
 have ax:=an true
 have av:=an false
 rw [←aj] at av
 set af:= ∑ω,(ν ω).toReal*S.fw A pk true ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
 set ab:= ∑ω,(ν ω).toReal*S.fw A pk false ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
 set au:= ∑ω,(ν ω).toReal*S.ij A pk true ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
 set ar:= ∑ω,(ν ω).toReal*S.ij A pk false ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
 set E:=2*Real.sqrt (aa* ∑ω,(ν ω).toReal*S.fW A pk true ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)
 have ay: |af-ab| ≤2*E:=by
  have:af-ab=(af-au)-(ab-ar):=by rw [ak];ring
  rw [this]
  exact (abs_sub _ _).trans (by linarith)
 have:1/2+(af-ab)/2-1/2=(af-ab)/2:=by ring
 rw [this,abs_div,abs_two]
 linarith
theorem bt1:S.Wi:=by
 intro A af au ar aj ah
 have hG:S.qG5Game A=fun b=>(ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
  S.gk.bind fun ω=>bitOf (S.fw A aa.1 b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2):=
  funext (S.ajD ah A)
 unfold qG5Win
 rw [hG,vc]
 set μ:=ProbComp.eval S.toScheme.pke.keyGen with av
 set ab:PK×SK→ℝ:=fun aa=>((S.gk.bind fun ω=>
  bitOf (S.fW A aa.1 true ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)) true).toReal with al
 have an:S.AO (fX JointPrefix M Salt RejectPrefix Sigma CT K R) A=
  ∑' aa,(μ aa).toReal*ab aa:=by
  unfold AO
  rw [akL]
  simp only [al,S.ajB ah A]
  rfl
 rw [an]
 have ag: ∀aa,0≤ab aa:=fun _=>ENNReal.toReal_nonneg
 have ak: ∀aa,ab aa≤1:=fun _=>
  ENNReal.toReal_le_of_le_ofReal zero_le_one
   (by rw [ENNReal.ofReal_one];exact PMF.coe_le_one _ _)
 have hq:(0:ℝ)≤af+1:=by positivity
 have ai:=Gl μ
  (fun aa=>guessWin fun b=>S.gk.bind fun ω=>
   bitOf (S.fw A aa.1 b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))
  (fun _=>1/2) (fun aa=>(af+1)*ab aa) 2 (by norm_num)
  (fun _=>ON _) (fun _=>⟨by norm_num,by norm_num⟩)
  (fun aa=>mul_nonneg hq (ag aa))
  ⟨af+1,fun aa=>by nlinarith [ag aa,ak aa]⟩
  (fun aa _=>(S.btY ah A af au ar aj aa.1).trans
   (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (by linarith) (ag aa))) (by norm_num)))
 have aq: ∑' aa,(μ aa).toReal*(1/2:ℝ)=1/2:=by
  rw [tsum_mul_right,←ENNReal.tsum_toReal_eq (fun a=>PMF.apply_ne_top μ a),μ.tsum_coe,
   ENNReal.toReal_one,one_mul]
 have ao: ∑' aa,(μ aa).toReal*((af+1)*ab aa)=
  (af+1)* ∑' aa,(μ aa).toReal*ab aa:=by
  rw [←tsum_mul_left]
  exact tsum_congr fun _=>by ring
 rw [aq,ao] at ai
 exact ai
end JointKEM
end Gamgee.SaltedFO
end
end
section
@[expose] public section
namespace Cslib.Quantum.QROM
open Finset Probability
open scoped BigOperators ENNReal
@[simp] theorem bMf {X₁ X₂:Type} (x:X₁):tagOf (Sum.inl x:X₁⊕X₂)=Tag.g:=rfl
@[simp] theorem bMg {X₁ X₂:Type} (x:X₂):tagOf (Sum.inr x:X₁⊕X₂)=Tag.j:=rfl
section
variable {ι V W:Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι] [DecidableEq V]
 [DecidableEq W]
end
end Cslib.Quantum.QROM
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM Finset
open scoped Cslib ENNReal NNReal BigOperators
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
@[reducible] def Jr (A : Type) : ℕ → Type
 | 0 => Unit
 | n + 1 => Jr A n × A
instance instFintypeHist {A : Type} [Fintype A] : (n : ℕ) → Fintype (Jr A n)
 | 0 => inferInstanceAs (Fintype Unit)
 | n + 1 => letI := instFintypeHist (A := A) n; inferInstanceAs (Fintype (Jr A n × A))
inductive Ge (Q A : Type) : ℕ → Type
 | start : Ge Q A 0
 | ask {n : ℕ} (aa : Ge Q A n) (ask : Jr A n → Q) : Ge Q A (n + 1)
namespace Ge
variable {Q A:Type}
end Ge
structure ajl (Q A Ch:Type) where
 n:ℕ
 prog:Ch→Ge Q A n
 guess:Ch→Jr A n→Bool
@[reducible] def WW (K R : Type) : ℕ → Type
 | 0 => Unit
 | n + 1 => (((WW K R n × Tag) × Tag) × ((K × R) × K)) × Option K
instance instFintypeQH [Fintype K] [Fintype R] : (n : ℕ) → Fintype (WW K R n)
 | 0 => inferInstanceAs (Fintype Unit)
 | n + 1 => letI := instFintypeQH n
  inferInstanceAs (Fintype ((((WW K R n × Tag) × Tag) × ((K × R) × K)) × Option K))
variable [AddCommGroup K] [AddCommGroup R]
section
variable [Fintype K] [Fintype R] [Fintype JointPrefix] [Fintype M] [Fintype Salt]
 [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [DecidableEq K] [DecidableEq R]
 [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)]
namespace ajl
end ajl
end
variable [Fintype K] [Fintype R] [Fintype JointPrefix] [Fintype M] [Fintype Salt]
 [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [DecidableEq K]
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
 [DecidableEq CT] [DecidableEq (Ciphertext CT Salt)]
end JointKEM
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
 [DecidableEq CT] [DecidableEq (Ciphertext CT Salt)]
variable [DecidableEq R] [DecidableEq (JointInput JointPrefix M Salt)]
 [DecidableEq (RejectionInput RejectPrefix Sigma CT Salt)]
end JointKEM
end Gamgee.SaltedFO
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Cslib.Quantum Cslib.Quantum.QROM
namespace JointKEM
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
 (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
 [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [DecidableEq K] [DecidableEq CT]
 [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
 [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt]
end JointKEM
end Gamgee.SaltedFO
open Cslib.Quantum.QROM Gamgee.SaltedFO
end
end
section
@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
namespace Cslib.Quantum.QROM
open Finset
section
variable {X₁ X₂ V W Q A D:Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W] [Fintype A]
 [DecidableEq A]
theorem QAttack.aak (svc:Service X₁ X₂ D Q A) (t:Tag)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (T₀ H ab:X₁⊕X₂→D)
 (ag: ∀q,OracleComp.evalPure ab (svc.run q)=OracleComp.evalPure H (svc.run q))
 {B:Type} [Fintype B] (a:QAttack X₁ X₂ V W Q A B):
 (a.toPrefixOnly svc t step T₀).ServicesAgree H ab:=by
 induction a with
 |start=>trivial
 |gate p g aa=>exact aa
 |query p ah ai g aa=>
  by_cases h:ah=t
  ·simp only [QAttack.toPrefixOnly,h,↓reduceIte]
   exact aa
  ·simp only [QAttack.toPrefixOnly,h,↓reduceIte]
   exact aa
 |measure p aj aa=>exact aa
 |classical p af aa=>exact ⟨aa,fun b=>ag (af b)⟩
theorem QAdversary.EO {Ch:Type} (ag:QAttack.vj X₁ X₂ V Q A D)
 (Adv:QAdversary X₁ X₂ V Q A Ch) (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (svc:Service X₁ X₂ D Q A) (t:Tag) (T T₀:X₁⊕X₂→D)
 (af: ∀x,tagOf x≠t→T₀ x=T x) (aa:Ch):
 Adv.acceptProb step svc T aa=
  ((Adv.prog aa).toPrefixOnly svc t step T₀).acceptProb step (Adv.init aa) T
   (univ.filter fun ab=>Adv.guess aa ab.1 ab.2):=by
 unfold QAdversary.acceptProb MeasuredPrefix.acceptProb
 congr 1
 rw [MeasuredPrefix.g8,MeasuredPrefix.g8]
 congr 1
 funext x
 rw [ag Adv.W svc t step T T₀ af (Adv.init aa) (Adv.prog aa) x.1]
end
section
open Cslib.Quantum.O2H MeasuredPrefix
theorem aro {ι D V W Ω₁ Ω₂:Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
    [Fintype Ω₁] [Fintype Ω₂] (ν:PMF Ω₁) (μ:Ω₁→PMF Ω₂)
    (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (ψ:Ω₁→ValueState ι V W) (ag: ∀aa,‖ψ aa‖ =1)
    (B:Ω₁→Type) [∀aa,Fintype (B aa)] (p: ∀aa,MeasuredPrefix ι D V W (B aa))
    (H:Ω₁→ι→D) (G:Ω₁→Ω₂→ι→D) (S:Ω₁→Ω₂→Finset ι) (q:ℝ)
    (ak: ∀aa ab x,x∉S aa ab→G aa ab x=H aa x)
    (aq: ∀aa ab,(p aa).ServicesAgree (H aa) (G aa ab))
    (hq: ∀aa x,∑ab,(μ aa ab).toReal*(if x∈S aa ab then 1 else 0)≤q)
    (T:ℕ) (ah: ∀aa,(p aa).queryCount≤T)
    (af: ∀aa,Ω₂→Finset (B aa×(ι×V×W))):
    |(∑aa,(ν aa).toReal* ∑ab,(μ aa ab).toReal*
          (p aa).acceptProb step (ψ aa) (H aa) (af aa ab))-
        ∑aa,(ν aa).toReal* ∑ab,(μ aa ab).toReal*
          (p aa).acceptProb step (ψ aa) (G aa ab) (af aa ab)| ≤
      4*T*Real.sqrt q:=by
  have al: ∀aa,|(∑ab,(μ aa ab).toReal*
        (p aa).acceptProb step (ψ aa) (H aa) (af aa ab))-
      ∑ab,(μ aa ab).toReal*(p aa).acceptProb step (ψ aa) (G aa ab) (af aa ab)| ≤
      4*T*Real.sqrt q:=by
    intro aa
    set F:=fun ab=>(p aa).findProbSC step (ψ aa) (H aa) (S aa ab) with au
    have aj: ∀ab,0≤F ab:=fun ab=>by
      simp only [F]
      rw [yZ step (ψ aa) (ag aa)]
      exact y0 step (ψ aa) (H aa) (S aa ab) (p aa)
    have ai:=CQ (μ aa)
      (fun ab=>(p aa).acceptProb step (ψ aa) (H aa) (af aa ab))
      (fun ab=>(p aa).acceptProb step (ψ aa) (G aa ab) (af aa ab))
      (fun ab=>(T:ℝ)*F ab) (c:=2) (by norm_num)
      (fun ab=>mul_nonneg (by positivity) (aj ab))
      (fun ab=>(Q3 step (ψ aa) (ag aa) (p aa) (H aa)
        (G aa ab) (S aa ab) (ak aa ab) (aq aa ab) T (ah aa) (af aa ab)).1)
    have ar:=KD Ω₂ (μ aa) step (ψ aa) (ag aa) (p aa) (H aa)
      (S aa) q (hq aa) T (ah aa)
    refine ai.trans ?_
    have av:(0:ℝ)≤T:=by positivity
    have an:Real.sqrt (∑ab,(μ aa ab).toReal*((T:ℝ)*F ab))≤
        Real.sqrt (q*(2*T)^2):=by
      refine Real.sqrt_le_sqrt ?_
      have: ∑ab,(μ aa ab).toReal*((T:ℝ)*F ab)=
          T* ∑ab,(μ aa ab).toReal*F ab:=by
        rw [mul_sum]
        exact sum_congr rfl fun _ _=>by ring
      rw [this]
      nlinarith
    rw [Real.sqrt_mul' q (sq_nonneg _),Real.sqrt_sq (by positivity)] at an
    nlinarith [Real.sqrt_nonneg q]
  have ao: ∀aa,|(ν aa).toReal*(∑ab,(μ aa ab).toReal*
        (p aa).acceptProb step (ψ aa) (H aa) (af aa ab))-
      (ν aa).toReal* ∑ab,(μ aa ab).toReal*
        (p aa).acceptProb step (ψ aa) (G aa ab) (af aa ab)| ≤
      (ν aa).toReal*(4*T*Real.sqrt q):=fun aa=>by
    rw [←mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (al aa) ENNReal.toReal_nonneg
  calc _= |∑aa,((ν aa).toReal*(∑ab,(μ aa ab).toReal*
          (p aa).acceptProb step (ψ aa) (H aa) (af aa ab))-
        (ν aa).toReal* ∑ab,(μ aa ab).toReal*
          (p aa).acceptProb step (ψ aa) (G aa ab) (af aa ab))| :=by
        rw [sum_sub_distrib]
    _≤_:=abs_sum_le_sum_abs _ _
    _≤ ∑aa,(ν aa).toReal*(4*T*Real.sqrt q):=sum_le_sum fun aa _=>ao aa
    _=4*T*Real.sqrt q:=by rw [←sum_mul,Probability.PMF.sum_toReal,one_mul]
end
section
variable {X₁ X₂ V W:Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W]
abbrev ej (X₁ X₂ V W:Type):=W×Option ((X₁⊕X₂)×V)
def vQ (e:Option ((X₁⊕X₂)×V)) (ψ:ValueState (X₁⊕X₂) V (ej X₁ X₂ V W)):
 ValueState (X₁⊕X₂) V W:=
 WithLp.toLp 2 fun p=>ψ.ofLp (p.1,p.2.1,(p.2.2,e))
def z6 (f:Option ((X₁⊕X₂)×V)→ValueState (X₁⊕X₂) V W):
 ValueState (X₁⊕X₂) V (ej X₁ X₂ V W):=
 WithLp.toLp 2 fun p=>(f p.2.2.2).ofLp (p.1,p.2.1,p.2.2.1)
omit [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W] in
@[simp] theorem KT (f:Option ((X₁⊕X₂)×V)→ValueState (X₁⊕X₂) V W)
 (e:Option ((X₁⊕X₂)×V)):vQ e (z6 f)=f e:=rfl
omit [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W] in
theorem Ho {ψ φ:ValueState (X₁⊕X₂) V (ej X₁ X₂ V W)}
 (h: ∀e,vQ e ψ=vQ e φ):ψ=φ:=by
 ext p
 have:=congrArg (fun χ:ValueState (X₁⊕X₂) V W=>χ.ofLp (p.1,p.2.1,p.2.2.1)) (h p.2.2.2)
 exact this
omit [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W] in
@[simp] theorem arE (e:Option ((X₁⊕X₂)×V))
 (ψ φ:ValueState (X₁⊕X₂) V (ej X₁ X₂ V W)):
 vQ e (ψ+φ)=vQ e ψ+vQ e φ:=rfl
omit [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W] in
@[simp] theorem arF (e:Option ((X₁⊕X₂)×V)) (z:ℂ)
 (ψ:ValueState (X₁⊕X₂) V (ej X₁ X₂ V W)):vQ e (z•ψ)=z•vQ e ψ:=rfl
omit [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W] in
@[simp] theorem bMd (e:Option ((X₁⊕X₂)×V)):
 vQ e (0:ValueState (X₁⊕X₂) V (ej X₁ X₂ V W))=0:=rfl
theorem Rg (ψ:ValueState (X₁⊕X₂) V (ej X₁ X₂ V W)):
 ‖ψ‖ ^2= ∑e,‖vQ e ψ‖ ^2:=by
 let aa:(X₁⊕X₂)×V×ej X₁ X₂ V W≃
  Option ((X₁⊕X₂)×V)×((X₁⊕X₂)×V×W):=
  {toFun:=fun p=>(p.2.2.2,(p.1,p.2.1,p.2.2.1))
   invFun:=fun q=>(q.2.1,q.2.2.1,(q.2.2.2,q.1))
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl}
 rw [EuclideanSpace.norm_sq_eq]
 rw [Fintype.sum_equiv aa (fun p=> ‖ψ.ofLp p‖ ^2)
  (fun q=> ‖ψ.ofLp (q.2.1,q.2.2.1,(q.2.2.2,q.1))‖ ^2) (fun _=>rfl),
  Fintype.sum_prod_type]
 refine Finset.sum_congr rfl fun e _=>?_
 rw [EuclideanSpace.norm_sq_eq]
 rfl
noncomputable def KQ (g:ValueState (X₁⊕X₂) V W→ₗᵢ[ℂ] ValueState (X₁⊕X₂) V W):
 ValueState (X₁⊕X₂) V (ej X₁ X₂ V W)→ₗᵢ[ℂ] ValueState (X₁⊕X₂) V (ej X₁ X₂ V W) where
 toFun ψ:=z6 fun e=>g (vQ e ψ)
 map_add' ψ φ:=Ho fun e=>by simp [map_add]
 map_smul' z ψ:=Ho fun e=>by simp [map_smul]
 norm_map' ψ:=by
  change‖z6 (fun e=>g (vQ e ψ))‖ = ‖ψ‖
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Rg,Rg]
  simp only [KT,LinearIsometry.norm_map]
noncomputable def dX:
 ValueState (X₁⊕X₂) V W→ₗᵢ[ℂ] ValueState (X₁⊕X₂) V (ej X₁ X₂ V W) where
 toFun ψ:=z6 fun e=>if e=none then ψ else 0
 map_add' ψ φ:=Ho fun e=>by
  simp only [KT,arE]
  split_ifs<;>simp
 map_smul' z ψ:=Ho fun e=>by
  simp only [KT,arF,RingHom.id_apply]
  split_ifs<;>simp
 norm_map' ψ:=by
  change‖z6 (fun e=>if e=none then ψ else 0)‖ = ‖ψ‖
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Rg,Fintype.sum_eq_single none]
  ·simp
  ·intro e aa
   simp [aa]
theorem w3 (ψ:ValueState (X₁⊕X₂) V W) (p:(X₁⊕X₂)×V×ej X₁ X₂ V W):
 (dX ψ).ofLp p=if p.2.2.2=none then ψ.ofLp (p.1,p.2.1,p.2.2.1) else 0:=by
 change (z6 (fun e=>if e=none then ψ else 0)).ofLp p=_
 unfold z6
 split_ifs with h<;>simp [h]
theorem Rf (g:ValueState (X₁⊕X₂) V W→ₗᵢ[ℂ] ValueState (X₁⊕X₂) V W)
 (ψ:ValueState (X₁⊕X₂) V W):KQ g (dX ψ)=dX (g ψ):=by
 refine Ho fun e=>?_
 change g (vQ e (z6 fun e=>if e=none then ψ else 0))=
  vQ e (z6 fun e=>if e=none then g ψ else 0)
 simp only [KT]
 split_ifs<;>simp
theorem arK {D : Type} (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (T : X₁ ⊕ X₂ → D) (ψ : ValueState (X₁ ⊕ X₂) V W) :
    valueOracle step T (dX ψ) = dX (valueOracle step T ψ) := by
  ext ⟨i, v, w, e⟩
  rw [valueOracle_apply, w3]
  rcases e with _ | e
  · have : (WithLp.toLp 2 fun aa => (dX ψ).ofLp (i, aa, (w, none)) : EuclideanSpace ℂ V) =
        WithLp.toLp 2 fun aa => ψ.ofLp (i, aa, w) := by
      ext aa
      rw [w3]
      simp
    rw [this]
    simp [valueOracle_apply]
  · have : (WithLp.toLp 2 fun aa => (dX ψ).ofLp (i, aa, (w, some e)) :
        EuclideanSpace ℂ V) = 0 := by
      ext aa
      rw [w3]
      simp
    rw [this, map_zero]
    simp
theorem Rh (P:(X₁⊕X₂)×V×W→Prop) [DecidablePred P]
 (aa:(X₁⊕X₂)×V×ej X₁ X₂ V W→Prop) [DecidablePred aa]
 (hP: ∀p,aa p↔P (p.1,p.2.1,p.2.2.1)) (ψ:ValueState (X₁⊕X₂) V W):
 projOutcomes aa (dX ψ)=dX (projOutcomes P ψ):=by
 ext p
 rw [projOutcomes_apply,w3,w3,projOutcomes_apply]
 by_cases h:P (p.1,p.2.1,p.2.2.1)
 ·simp [(hP p).mpr h,h]
 ·have ab: ¬aa p:=fun ab=>h ((hP p).mp ab)
  simp [h,ab]
variable [DecidableEq X₁] [DecidableEq X₂] [DecidableEq V]
def wF (x : X₁ ⊕ X₂) (af : V) :
 (X₁ ⊕ X₂) × V × ej X₁ X₂ V W → (X₁ ⊕ X₂) × V × ej X₁ X₂ V W
 | (i, v, (w, none)) => (x, af, (w, some (i, v)))
 | (i, v, (w, some (aa, ab))) =>
  if i = x ∧ v = af then (aa, ab, (w, none)) else (i, v, (w, some (aa, ab)))
omit [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W] in
theorem arG (x:X₁⊕X₂) (aa:V):
 Function.Involutive (wF (W:=W) x aa):=by
 rintro ⟨i,v,w,_|⟨ab,af⟩⟩
 ·simp [wF]
 ·by_cases h:i=x∧v=aa
  ·obtain ⟨rfl,rfl⟩:=h
   simp [wF]
  ·simp only [wF,h,↓reduceIte]
noncomputable def y5 (x:X₁⊕X₂) (aa:V):
 ValueState (X₁⊕X₂) V (ej X₁ X₂ V W)→ₗᵢ[ℂ] ValueState (X₁⊕X₂) V (ej X₁ X₂ V W):=
 (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
  (Function.Involutive.toPerm _ (arG (W:=W) x aa))).toLinearIsometry
theorem aaJ (x:X₁⊕X₂) (aa:V) (ψ:ValueState (X₁⊕X₂) V (ej X₁ X₂ V W))
 (p:(X₁⊕X₂)×V×ej X₁ X₂ V W):
 (y5 x aa ψ).ofLp p=ψ.ofLp (wF x aa p):=rfl
theorem arn {D : Type} (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (T : X₁ ⊕ X₂ → D) (ah : D → V) (ag : V)
    (hstep : ∀ d (c : ℂ), step d (WithLp.toLp 2 fun v => if v = ag then c else 0) =
      WithLp.toLp 2 fun v => if v = ah d then c else 0)
    (x : X₁ ⊕ X₂) (m : V) (ψ : ValueState (X₁ ⊕ X₂) V W) :
    y5 x m (projOutcomes (fun p : (X₁ ⊕ X₂) × V × ej X₁ X₂ V W => p.2.1 = m)
        (valueOracle step T (y5 x ag (dX ψ)))) =
      if m = ah (T x) then dX ψ else 0 := by
  have ak : ∀ i v w e, (y5 x ag (dX ψ)).ofLp (i, v, (w, e)) =
      match e with
      | none => 0
      | some (aa, ab) => if i = x ∧ v = ag then ψ.ofLp (aa, ab, w) else 0 := by
    intro i v w e
    rw [aaJ]
    rcases e with _ | ⟨aa, ab⟩
    · simp [wF, w3]
    · by_cases h : i = x ∧ v = ag
      · simp [wF, h, w3]
      · simp [wF, h, w3]
  have al : ∀ i v w e, (valueOracle step T (y5 x ag (dX ψ))).ofLp (i, v, (w, e)) =
      match e with
      | none => 0
      | some (aa, ab) => if i = x ∧ v = ah (T x) then ψ.ofLp (aa, ab, w) else 0 := by
    intro i v w e
    rw [valueOracle_apply]
    rcases e with _ | ⟨aa, ab⟩
    · have : (WithLp.toLp 2 fun af => (y5 x ag (dX ψ)).ofLp (i, af, (w, none)) :
          EuclideanSpace ℂ V) = 0 := by
        ext af
        rw [ak]
        rfl
      rw [this, map_zero]
      rfl
    · by_cases ai : i = x
      · subst ai
        have : (WithLp.toLp 2 fun af =>
            (y5 i ag (dX ψ)).ofLp (i, af, (w, some (aa, ab))) : EuclideanSpace ℂ V) =
              WithLp.toLp 2 fun af => if af = ag then ψ.ofLp (aa, ab, w) else 0 := by
          ext af
          rw [ak]
          simp
        rw [this, hstep]
        simp
      · have : (WithLp.toLp 2 fun af =>
            (y5 x ag (dX ψ)).ofLp (i, af, (w, some (aa, ab))) : EuclideanSpace ℂ V) =
              0 := by
          ext af
          rw [ak]
          simp [ai]
        rw [this, map_zero]
        simp [ai]
  ext ⟨i, v, w, e⟩
  rw [aaJ]
  rcases e with _ | ⟨aa, ab⟩
  · have aj : wF (W := W) x m (i, v, (w, none)) = (x, m, (w, some (i, v))) := rfl
    rw [aj, projOutcomes_apply, al]
    by_cases an : m = ah (T x)
    · simp [an, w3]
    · simp [an]
  · have aq : (if m = ah (T x) then dX ψ else 0).ofLp (i, v, (w, some (aa, ab))) = 0 := by
      split_ifs <;> simp [w3]
    rw [aq]
    by_cases h : i = x ∧ v = m
    · obtain ⟨rfl, rfl⟩ := h
      have aj : wF (W := W) i v (i, v, (w, some (aa, ab))) = (aa, ab, (w, none)) := by
        simp [wF]
      rw [aj, projOutcomes_apply, al]
      simp
    · have aj : wF (W := W) x m (i, v, (w, some (aa, ab))) =
          (i, v, (w, some (aa, ab))) := by
        simp [wF, h]
      rw [aj, projOutcomes_apply, al]
      by_cases ao : v = m
      · subst ao
        have ai : ¬ (i = x ∧ v = ah (T x)) := fun ar => h ⟨ar.1, rfl⟩
        simp [ai]
      · simp [ao]
end
section
variable {X₁ X₂ V W Q A D:Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W] [Fintype A]
 [DecidableEq A] [DecidableEq X₁] [DecidableEq X₂] [DecidableEq V]
namespace QAttack
def histQ : {B : Type} → [Fintype B] → QAttack X₁ X₂ V W Q A B → Type
 | _, _, .start => Unit
 | _, _, .gate (instB := _) p _ => p.histQ
 | _, _, .query (instB := _) p _ _ _ => p.histQ × Tag
 | _, _, .measure (M := M) (instB := _) (instM := _) (decM := _) p _ => p.histQ × M
 | _, _, .classical (instB := _) p _ => (p.histQ × V) × A
set_option warn.classDefReducibility false in
@[instance] def histQFintype : {B : Type} → [Fintype B] → (a : QAttack X₁ X₂ V W Q A B) →
 Fintype a.histQ
 | _, _, .start => inferInstanceAs (Fintype Unit)
 | _, _, .gate (instB := _) p _ => p.histQFintype
 | _, _, .query (instB := _) p _ _ _ => @instFintypeProd _ _ p.histQFintype _
 | _, _, .measure (instB := _) (instM := instM) (decM := _) p _ =>
  @instFintypeProd _ _ p.histQFintype instM
 | _, _, .classical (instB := _) p _ =>
  @instFintypeProd _ _ (@instFintypeProd _ _ p.histQFintype _) _
def projQ : {B : Type} → [Fintype B] → (a : QAttack X₁ X₂ V W Q A B) → a.histQ → B
 | _, _, .start, _ => ()
 | _, _, .gate (instB := _) p _, b => p.projQ b
 | _, _, .query (instB := _) p _ _ _, b => (p.projQ b.1, b.2)
 | _, _, .measure (instB := _) (instM := _) (decM := _) p _, b => (p.projQ b.1, b.2)
 | _, _, .classical (instB := _) p _, b => (p.projQ b.1.1, b.2)
def consB (aa : Q → V) : {B : Type} → [Fintype B] → (a : QAttack X₁ X₂ V W Q A B) →
 a.histQ → Bool
 | _, _, .start, _ => true
 | _, _, .gate (instB := _) p _, b => p.consB aa b
 | _, _, .query (instB := _) p _ _ _, b => p.consB aa b.1
 | _, _, .measure (instB := _) (instM := _) (decM := _) p _, b => p.consB aa b.1
 | _, _, .classical (instB := _) p ab, b =>
  p.consB aa b.1.1 && decide (b.1.2 = aa (ab (p.projQ b.1.1)))
noncomputable def KL (aa:Q→Option (X₁⊕X₂)) (ab:V) (q:Q):
 ValueState (X₁⊕X₂) V (ej X₁ X₂ V W)→ₗᵢ[ℂ] ValueState (X₁⊕X₂) V (ej X₁ X₂ V W):=
 match aa q with
 |none=>LinearIsometry.id
 |some x=>y5 x ab
noncomputable def Rb (aa:Q→Option (X₁⊕X₂)) (q:Q) (m:V):
 ValueState (X₁⊕X₂) V (ej X₁ X₂ V W)→ₗᵢ[ℂ] ValueState (X₁⊕X₂) V (ej X₁ X₂ V W):=
 match aa q with
 |none=>LinearIsometry.id
 |some x=>y5 x m
def Rc (aa:Q→Option (X₁⊕X₂)) (ab:V) (q:Q) (x:(X₁⊕X₂)×V×ej X₁ X₂ V W):V:=
 match aa q with
 |none=>ab
 |some _=>x.2.1
noncomputable def toPrefixQ (ag : Q → V → A) (aa : Q → Option (X₁ ⊕ X₂)) (af : V) (t : Tag)
 (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (T₀ : X₁ ⊕ X₂ → D) :
 {B : Type} → [Fintype B] → (a : QAttack X₁ X₂ V W Q A B) →
  MeasuredPrefix (X₁ ⊕ X₂) D V (ej X₁ X₂ V W) a.histQ
 | _, _, .start => .start
 | _, _, .gate (instB := _) p g =>
  .localGate (p.toPrefixQ ag aa af t step T₀) fun b => KQ (g (p.projQ b))
 | _, _, .query (instB := _) p aj ak g =>
  if aj = t then
   .coherent (.measure (p.toPrefixQ ag aa af t step T₀) fun _ x => tagOf x.1)
    (fun ab => ak (p.projQ ab.1) && decide (ab.2 = aj))
    (fun ab => KQ (g (p.projQ ab.1)))
  else
   .localGate (.measure (p.toPrefixQ ag aa af t step T₀) fun _ x => tagOf x.1)
    (fun ab => KQ ((g (p.projQ ab.1)).comp
     (if ak (p.projQ ab.1) && decide (ab.2 = aj) then
      (valueOracle step T₀).toLinearIsometry else LinearIsometry.id)))
 | _, _, .measure (instB := _) (instM := _) (decM := _) p al =>
  .measure (p.toPrefixQ ag aa af t step T₀) fun b x => al (p.projQ b) (x.1, x.2.1, x.2.2.1)
 | _, _, .classical (instB := _) p ah =>
  .service
   (.localGate
    (.measure
     (.coherent
      (.localGate (p.toPrefixQ ag aa af t step T₀) fun b => KL aa af (ah (p.projQ b)))
      (fun b => (aa (ah (p.projQ b))).isSome) fun _ => LinearIsometry.id)
     fun b x => Rc aa af (ah (p.projQ b)) x)
    fun ai => Rb aa (ah (p.projQ ai.1)) ai.2)
   (fun ai => pure (ag (ah (p.projQ ai.1)) ai.2)) 0 (fun _ => .pure _ _)
def gE (ab:Q→Option (X₁⊕X₂)) (af:V) (aa:D→V) (T:X₁⊕X₂→D) (q:Q):V:=
 match ab q with
 |none=>af
 |some x=>aa (T x)
theorem aqV (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (T:X₁⊕X₂→D) (ag:D→V) (ab:V)
 (hstep: ∀d (c:ℂ),step d (WithLp.toLp 2 fun v=>if v=ab then c else 0)=
  WithLp.toLp 2 fun v=>if v=ag d then c else 0)
 (aa:Q→Option (X₁⊕X₂)) (q:Q) (m:V) (ψ:ValueState (X₁⊕X₂) V W):
 Rb aa q m (projOutcomes (fun x=>Rc aa ab q x=m)
  (if (aa q).isSome then valueOracle step T (KL aa ab q (dX ψ))
   else KL aa ab q (dX ψ)))=
  if m=gE aa ab ag T q then dX ψ else 0:=by
 unfold Rb KL Rc gE
 rcases hq:aa q with _|x
 ·simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,LinearIsometry.id_apply]
  by_cases af:m=ab
  ·subst af
   ext p
   simp
  ·ext p
   simp [Ne.symm af,af]
 ·simp only [Option.isSome_some,↓reduceIte]
  exact arn step T ag ab hstep x m ψ
theorem aq2 (svc:Service X₁ X₂ D Q A) (an:Q→V→A)
 (ag:Q→Option (X₁⊕X₂)) (ab:V) (af:D→V)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (hstep: ∀d (c:ℂ),step d (WithLp.toLp 2 fun v=>if v=ab then c else 0)=
  WithLp.toLp 2 fun v=>if v=af d then c else 0)
 (t:Tag) (T₀ T:X₁⊕X₂→D)
 (aq: ∀q,OracleComp.evalPure T (svc.run q)=an q (gE ag ab af T q))
 (ψ:ValueState (X₁⊕X₂) V W) {B:Type} [Fintype B] (a:QAttack X₁ X₂ V W Q A B):
 ∀b:a.histQ,(a.toPrefixQ an ag ab t step T₀).state step (dX ψ) T b=
  if a.consB (gE ag ab af T) b then
   dX ((a.toPrefixOnly svc t step T₀).state step ψ T (a.projQ b)) else 0:=by
 induction a with
 |start=>intro b;simp [toPrefixQ,toPrefixOnly,MeasuredPrefix.state,consB]
 |gate p g ah=>
  intro b
  have ai:=ah b
  simp only [toPrefixQ,toPrefixOnly,MeasuredPrefix.state,consB,projQ]
  by_cases aa:p.consB (gE ag ab af T) b
  ·simp only [aa,↓reduceIte] at ai⊢
   erw [ai,Rf]
  ·simp only [aa,↓reduceIte,Bool.false_eq_true] at ai⊢
   erw [ai,map_zero]
 |query p ar au g ah=>
  rintro ⟨b,aj⟩
  by_cases ht:ar=t
  ·simp only [toPrefixQ,toPrefixOnly,ht,↓reduceIte,MeasuredPrefix.state,consB,projQ]
   rw [ah]
   by_cases aa:p.consB (gE ag ab af T) b
   ·rw [ite_eq_left aa,ite_eq_left aa,
    Rh (fun y=>tagOf y.1=aj) (fun x=>tagOf x.1=aj)
     (fun _=>Iff.rfl)]
    split_ifs<;>simp [arK,Rf]
   ·simp [aa]
  ·simp only [toPrefixQ,toPrefixOnly,ht,↓reduceIte,MeasuredPrefix.state,consB,projQ]
   rw [ah]
   by_cases aa:p.consB (gE ag ab af T) b
   ·rw [ite_eq_left aa,ite_eq_left aa,
    Rh (fun y=>tagOf y.1=aj) (fun x=>tagOf x.1=aj)
     (fun _=>Iff.rfl),Rf]
   ·simp [aa]
 |measure p al ah=>
  rintro ⟨b,m⟩
  simp only [toPrefixQ,toPrefixOnly,MeasuredPrefix.state,consB,projQ]
  rw [ah]
  by_cases aa:p.consB (gE ag ab af T) b
  ·rw [ite_eq_left aa,ite_eq_left aa,
   Rh (fun y=>al (p.projQ b) y=m)
    (fun x=>al (p.projQ b) (x.1,x.2.1,x.2.2.1)=m) (fun _=>Iff.rfl)]
  ·simp [aa]
 |classical p ao ah=>
  rintro ⟨⟨b,m⟩,r⟩
  simp only [toPrefixQ,toPrefixOnly,MeasuredPrefix.state,consB,projQ,
   OracleComp.evalPure_pure,LinearIsometry.id_apply]
  rw [ah,aq]
  by_cases aa:p.consB (gE ag ab af T) b
  ·simp only [aa,↓reduceIte,Bool.true_and]
   rw [aqV step T af ab hstep ag]
   by_cases ak:m=gE ag ab af T (ao (p.projQ b))
   ·subst ak
    simp only [decide_true,↓reduceIte]
    split_ifs<;>simp
   ·simp [ak]
  ·simp [aa]
def embQ (aa : Q → V) : {B : Type} → [Fintype B] → (a : QAttack X₁ X₂ V W Q A B) → B → a.histQ
 | _, _, .start, _ => ()
 | _, _, .gate (instB := _) p _, b => p.embQ aa b
 | _, _, .query (instB := _) p _ _ _, b => (p.embQ aa b.1, b.2)
 | _, _, .measure (instB := _) (instM := _) (decM := _) p _, b => (p.embQ aa b.1, b.2)
 | _, _, .classical (instB := _) p ab, b => ((p.embQ aa b.1, aa (ab b.1)), b.2)
theorem aai (ab:Q→V) {B:Type} [Fintype B] (a:QAttack X₁ X₂ V W Q A B):
 ∀b,a.projQ (a.embQ ab b)=b:=by
 induction a with
 |start=>intro b;exact Subsingleton.elim _ _
 |gate p g aa=>intro b;exact aa b
 |query p ai ag g aa=>intro b;exact Prod.ext (aa b.1) rfl
 |measure p ah aa=>intro b;exact Prod.ext (aa b.1) rfl
 |classical p af aa=>intro b;exact Prod.ext (aa b.1) rfl
theorem aqQ (aa:Q→V) {B:Type} [Fintype B] (a:QAttack X₁ X₂ V W Q A B):
 ∀b,a.consB aa (a.embQ aa b)=true:=by
 induction a with
 |start=>intro b;rfl
 |gate p g ab=>intro b;exact ab b
 |query p ai ag g ab=>intro b;exact ab b.1
 |measure p ah ab=>intro b;exact ab b.1
 |classical p af ab=>
  intro b
  change (p.consB aa (p.embQ aa b.1)&&
   decide (aa (af b.1)=aa (af (p.projQ (p.embQ aa b.1)))))=true
  rw [ab,aai]
  simp
theorem aqR (ab:Q→V) {B:Type} [Fintype B] (a:QAttack X₁ X₂ V W Q A B):
 ∀b,a.consB ab b=true→a.embQ ab (a.projQ b)=b:=by
 induction a with
 |start=>intro b _;rfl
 |gate p g aa=>intro b h;exact aa b h
 |query p ai ag g aa=>intro b h;exact Prod.ext (aa b.1 h) rfl
 |measure p ah aa=>intro b h;exact Prod.ext (aa b.1 h) rfl
 |classical p af aa=>
  rintro ⟨⟨b,m⟩,r⟩ h
  change (p.consB ab b&&decide (m=ab (af (p.projQ b))))=true at h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  change ((p.embQ ab (p.projQ b),ab (af (p.projQ b))),r)=((b,m),r)
  rw [aa b h.1,←h.2]
theorem aq4 (aa:Q→V) {B:Type} [Fintype B] (a:QAttack X₁ X₂ V W Q A B)
 (f:B→ℝ):
 ∑ab,(if a.consB aa ab=true then f (a.projQ ab) else 0)= ∑b,f b:=by
 rw [←Finset.sum_filter]
 refine Finset.sum_nbij' a.projQ (a.embQ aa) (fun _ _=>mem_univ _)
  (fun b _=>mem_filter.mpr ⟨mem_univ _,a.aqQ aa b⟩)
  (fun ab af=>a.aqR aa ab (mem_filter.mp af).2)
  (fun b _=>a.aai aa b) (fun _ _=>rfl)
theorem aq5 (P:(X₁⊕X₂)×V×W→Prop) [DecidablePred P]
 (ψ:ValueState (X₁⊕X₂) V W):
 ∑aa:(X₁⊕X₂)×V×ej X₁ X₂ V W,
  (if P (aa.1,aa.2.1,aa.2.2.1) then‖(dX ψ).ofLp aa‖ ^2 else 0)=
  ∑x,if P x then‖ψ.ofLp x‖ ^2 else 0:=by
 let ab:(X₁⊕X₂)×V×ej X₁ X₂ V W≃
  Option ((X₁⊕X₂)×V)×((X₁⊕X₂)×V×W):=
  {toFun:=fun p=>(p.2.2.2,(p.1,p.2.1,p.2.2.1))
   invFun:=fun q=>(q.2.1,q.2.2.1,(q.2.2.2,q.1))
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl}
 refine (Fintype.sum_equiv ab _
  (fun q=>if P q.2 then‖(dX ψ).ofLp (q.2.1,q.2.2.1,(q.2.2.2,q.1))‖ ^2 else 0)
  (fun _=>rfl)).trans ?_
 rw [Fintype.sum_prod_type,Fintype.sum_eq_single none]
 ·refine Finset.sum_congr rfl fun x _=>?_
  rw [w3]
  simp
 ·intro e af
  refine Finset.sum_eq_zero fun x _=>?_
  rw [w3]
  simp [af]
theorem aqP (svc:Service X₁ X₂ D Q A) (ai:Q→V→A)
 (ag:Q→Option (X₁⊕X₂)) (ab:V) (af:D→V)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (hstep: ∀d (c:ℂ),step d (WithLp.toLp 2 fun v=>if v=ab then c else 0)=
  WithLp.toLp 2 fun v=>if v=af d then c else 0)
 (t:Tag) (T₀ T:X₁⊕X₂→D)
 (an: ∀q,OracleComp.evalPure T (svc.run q)=ai q (gE ag ab af T q))
 (ψ:ValueState (X₁⊕X₂) V W) {B:Type} [Fintype B] (a:QAttack X₁ X₂ V W Q A B)
 (g:B→(X₁⊕X₂)×V×W→Bool):
 (a.toPrefixQ ai ag ab t step T₀).acceptProb step (dX ψ) T
  (univ.filter fun y=>g (a.projQ y.1) (y.2.1,y.2.2.1,y.2.2.2.1))=
  (a.toPrefixOnly svc t step T₀).acceptProb step ψ T (univ.filter fun ak=>g ak.1 ak.2):=by
 unfold MeasuredPrefix.acceptProb measureProb
 rw [MeasuredPrefix.g8,MeasuredPrefix.g8,Finset.sum_filter,
  Fintype.sum_prod_type]
 simp only [aq2 svc ai ag ab af step hstep t T₀ T an ψ a]
 have al: ∀aa:a.histQ,(∑ah:(X₁⊕X₂)×V×ej X₁ X₂ V W,
  if g (a.projQ aa) (ah.1,ah.2.1,ah.2.2.1)=true then
   ‖(if a.consB (gE ag ab af T) aa=true then
    dX ((a.toPrefixOnly svc t step T₀).state step ψ T (a.projQ aa)) else 0).ofLp ah‖ ^2
  else 0)=if a.consB (gE ag ab af T) aa=true then
   ∑x,(if g (a.projQ aa) x=true then
    ‖((a.toPrefixOnly svc t step T₀).state step ψ T (a.projQ aa)).ofLp x‖ ^2 else 0)
  else 0:=by
  intro aa
  by_cases aj:a.consB (gE ag ab af T) aa=true
  ·simp only [aj,↓reduceIte]
   exact aq5 (fun x=>g (a.projQ aa) x=true) _
  ·simp [aj]
 simp only [al]
 refine (aq4 (gE ag ab af T) a (fun b=> ∑x,if g b x=true then
  ‖((a.toPrefixOnly svc t step T₀).state step ψ T b).ofLp x‖ ^2 else 0)).trans ?_
 rw [Finset.sum_filter,Fintype.sum_prod_type]
theorem aaj (svc:Service X₁ X₂ D Q A) (ah:Q→V→A)
 (ag:Q→Option (X₁⊕X₂)) (ai:V) (t:Tag)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (T₀:X₁⊕X₂→D)
 {B:Type} [Fintype B] (a:QAttack X₁ X₂ V W Q A B):
 (a.toPrefixQ ah ag ai t step T₀).queryCount=
  (a.toPrefixOnly svc t step T₀).queryCount+a.count .d:=by
 induction a with
 |start=>rfl
 |gate p g aa=>exact aa
 |query p ab ak g aa=>
  have af:ab.kind≠ .d:=by cases ab<;>simp [Tag.kind]
  by_cases h:ab=t
  ·subst h
   simp [toPrefixQ,toPrefixOnly,count,MeasuredPrefix.queryCount,aa,af]
   omega
  ·simp [toPrefixQ,toPrefixOnly,count,MeasuredPrefix.queryCount,aa,h,af]
 |measure p al aa=>exact aa
 |classical p aj aa=>
  simp [toPrefixQ,toPrefixOnly,count,MeasuredPrefix.queryCount,aa]
  omega
theorem Rd (ag:Q→V→A)
 (af:Q→Option (X₁⊕X₂)) (ai:V) (t:Tag)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (T₀ H ab:X₁⊕X₂→D)
 {B:Type} [Fintype B] (a:QAttack X₁ X₂ V W Q A B):
 (a.toPrefixQ ag af ai t step T₀).ServicesAgree H ab:=by
 induction a with
 |start=>trivial
 |gate p g aa=>exact aa
 |query p ah ak g aa=>
  by_cases h:ah=t
  ·simp only [toPrefixQ,h,↓reduceIte]
   exact aa
  ·simp only [toPrefixQ,h,↓reduceIte]
   exact aa
 |measure p al aa=>exact aa
 |classical p aj aa=>exact ⟨aa,fun _=>rfl⟩
end QAttack
theorem QAdversary.Hm {Ch:Type} (aj:QAttack.vj X₁ X₂ V Q A D)
 (Adv:QAdversary X₁ X₂ V Q A Ch) (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (svc:Service X₁ X₂ D Q A) (ah:Q→V→A) (ag:Q→Option (X₁⊕X₂)) (ab:V)
 (af:D→V)
 (hstep: ∀d (c:ℂ),step d (WithLp.toLp 2 fun v=>if v=ab then c else 0)=
  WithLp.toLp 2 fun v=>if v=af d then c else 0)
 (t:Tag) (T T₀:X₁⊕X₂→D) (ai: ∀x,tagOf x≠t→T₀ x=T x)
 (ak: ∀q,OracleComp.evalPure T (svc.run q)=ah q (QAttack.gE ag ab af T q))
 (aa:Ch):
 Adv.acceptProb step svc T aa=
  ((Adv.prog aa).toPrefixQ ah ag ab t step T₀).acceptProb step (dX (Adv.init aa)) T
   (univ.filter fun y=>
    Adv.guess aa ((Adv.prog aa).projQ y.1) (y.2.1,y.2.2.1,y.2.2.2.1)):=by
 rw [QAdversary.EO aj Adv step svc t T T₀ ai aa,
  QAttack.aqP svc ah ag ab af step hstep t T₀ T ak (Adv.init aa)
   (Adv.prog aa) (Adv.guess aa)]
end
end Cslib.Quantum.QROM
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM Finset
open scoped ENNReal NNReal
namespace HopCoins
theorem btv {ι:Type} [Fintype ι] {α:ι→Type} [∀i,Finite (α i)] {γ:Type}
 (p: ∀i,PMF (α i)) (C:ι→Prop) [DecidablePred C] (f:(∀i,α i)→PMF γ):
 (Probability.PMF.pi p).bind f=
  (Probability.PMF.pi p).bind fun t=>(Probability.PMF.pi p).bind fun c=>
   f (fun i=>if C i then c i else t i):=by
 have af:(fun i=>(p i).bind fun a=>(p i).map fun b=>if C i then b else a)=p:=by
  funext i
  by_cases h:C i
  ·simp only [h,↓reduceIte,PMF.bind_const]
   exact PMF.map_id (p i)
  ·simp only [h,↓reduceIte]
   have ab: ∀a:α i,(p i).map (fun _=>a)=PMF.pure a:=fun a=>PMF.map_const _ a
   simp only [ab,PMF.bind_pure]
 have aa:=Probability.PMF.pi_bind p (fun i a=>(p i).map fun b=>if C i then b else a)
 rw [af] at aa
 have ag: ∀o: ∀i,α i,
  Probability.PMF.pi (fun i=>(p i).map fun b=>if C i then b else o i)=
   (Probability.PMF.pi p).map (fun c i=>if C i then c i else o i):=fun o=>
  Probability.PMF.pi_map p (fun i b=>if C i then b else o i)
 simp only [ag] at aa
 conv_lhs=>rw [aa]
 simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
theorem ajn {Ω β:Type} [Fintype Ω] (ν:PMF Ω) (k:Ω→PMF β) (y:β):
 ((ν.bind k) y).toReal= ∑ω,(ν ω).toReal*(k ω y).toReal:=by
 rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum
  (fun _ _=>ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
 simp only [ENNReal.toReal_mul]
theorem ajo {Ω:Type} [Fintype Ω] (ν:PMF Ω): ∑ω,(ν ω).toReal=1:=by
 have h:=ν.tsum_coe
 rw [tsum_fintype] at h
 rw [←ENNReal.toReal_sum (fun _ _=>PMF.apply_ne_top _ _),h,ENNReal.toReal_one]
theorem xQ {Ω₁ Ω₂:Type} [Fintype Ω₁] [Fintype Ω₂] (ν:PMF Ω₁)
 (μ:Ω₁→PMF Ω₂) (a:Ω₁→Ω₂→ℝ) (af: ∀aa ab,0≤a aa ab∧a aa ab≤1):
 ((ν.bind fun aa=>(μ aa).bind fun ab=>bitOf (a aa ab)) true).toReal=
  ∑aa,(ν aa).toReal* ∑ab,(μ aa ab).toReal*a aa ab:=by
 rw [ajn]
 refine Finset.sum_congr rfl fun aa _=>?_
 rw [ajn]
 congr 1
 refine Finset.sum_congr rfl fun ab _=>?_
 rw [CV _ (af aa ab).1 (af aa ab).2]
theorem xR (g:Bool→PMF Bool):
 JointKEM.guessWin g=((g true) true).toReal/2+(1-((g false) true).toReal)/2:=by
 have aa:(g false) true+(g false) false=1:=by
  have h:=(g false).tsum_coe
  rwa [tsum_fintype,Fintype.sum_bool] at h
 have ab:((g false) false).toReal=1-((g false) true).toReal:=by
  rw [←ENNReal.toReal_one,←aa,ENNReal.toReal_add (PMF.apply_ne_top _ _)
   (PMF.apply_ne_top _ _)]
  ring
 rw [←ab]
 unfold JointKEM.guessWin
 rw [PMF.bind_apply,tsum_fintype,Fintype.sum_bool]
 simp only [_root_.Cslib.Probability.PMF.uniformOfFintype_apply,Fintype.card_bool,PMF.map_apply,tsum_fintype,
  Fintype.sum_bool]
 simp only [beq_self_eq_true,↓reduceIte,Bool.true_beq,Bool.false_beq,Bool.not_true,
  Bool.true_eq_false,add_zero,zero_add]
 rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
  (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),ENNReal.toReal_mul,
  ENNReal.toReal_mul]
 simp only [Nat.cast_ofNat,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
 ring
theorem fU (g:Bool→PMF Bool):0≤JointKEM.guessWin g:=ENNReal.toReal_nonneg
theorem fT (g:Bool→PMF Bool):JointKEM.guessWin g≤1:=by
 unfold JointKEM.guessWin
 exact ENNReal.toReal_le_of_le_ofReal zero_le_one
  (by rw [ENNReal.ofReal_one];exact PMF.coe_le_one _ _)
theorem btx {R : Type} [Fintype R] [Nonempty R] [DecidableEq R] (G : Finset R)
    (hG : G.Nonempty) (af : PMF R)
    (ah : ∀ θ, af θ = if θ ∈ G then ((G.card : ℝ≥0∞))⁻¹ else 0) :
    (_root_.Cslib.Probability.PMF.uniformOfFintype R).bind (fun a => if a ∈ G then af else PMF.pure a) =
      _root_.Cslib.Probability.PMF.uniformOfFintype R := by
  ext θ
  rw [PMF.bind_apply, tsum_fintype]
  simp only [_root_.Cslib.Probability.PMF.uniformOfFintype_apply]
  by_cases ab : θ ∈ G
  · have ai : ∀ a, (if a ∈ G then af else PMF.pure a) θ =
        if a ∈ G then ((G.card : ℝ≥0∞))⁻¹ else 0 := by
      intro a
      by_cases aa : a ∈ G
      · simp [aa, ah, ab]
      · simp only [aa, ↓reduceIte, PMF.pure_apply]
        have : θ ≠ a := fun h => aa (h ▸ ab)
        simp [this]
    simp only [ai, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hG))
        (ENNReal.natCast_ne_top _), mul_one]
  · rw [Finset.sum_eq_single θ]
    · simp [ab]
    · intro a _ aa
      by_cases ag : a ∈ G
      · simp [ag, ah, ab]
      · simp [ag, PMF.pure_apply, Ne.symm aa]
    · simp
theorem Gf {Ω₁ Ω₂:Type} [Fintype Ω₁] [Fintype Ω₂] (ν:PMF Ω₁)
 (μ:Ω₁→PMF Ω₂) (a af c:Ω₁→Ω₂→ℝ) (h: ∀aa ab,|a aa ab-af aa ab| ≤c aa ab):
 |(∑aa,(ν aa).toReal* ∑ab,(μ aa ab).toReal*a aa ab)-
  ∑aa,(ν aa).toReal* ∑ab,(μ aa ab).toReal*af aa ab| ≤
  ∑aa,(ν aa).toReal* ∑ab,(μ aa ab).toReal*c aa ab:=by
 rw [←Finset.sum_sub_distrib]
 refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun aa _=>?_)
 rw [←mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
 refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
 rw [←Finset.sum_sub_distrib]
 refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ab _=>?_)
 rw [←mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
 exact mul_le_mul_of_nonneg_left (h aa ab) ENNReal.toReal_nonneg
theorem D3 {Ω:Type} [Fintype Ω] (ν:PMF Ω) (X:Ω→ℝ) (q:ℝ) (h: ∀ω,X ω≤q):
 ∑ω,(ν ω).toReal*X ω≤q:=by
 calc∑ω,(ν ω).toReal*X ω≤ ∑ω,(ν ω).toReal*q:=
  Finset.sum_le_sum fun ω _=>mul_le_mul_of_nonneg_left (h ω) ENNReal.toReal_nonneg
  _=q:=by rw [←Finset.sum_mul,ajo,one_mul]
end HopCoins
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
abbrev zH (JointPrefix M Salt RejectPrefix Sigma CT K R:Type):=
 (i:TableIdx JointPrefix M Salt RejectPrefix Sigma CT)→
  TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i
noncomputable def du (JointPrefix M Salt R:Type) [Fintype JointPrefix] [Fintype M]
 [Fintype Salt] [Fintype R] [Nonempty R]:PMF (JointInput JointPrefix M Salt→R):=
 Probability.PMF.pi fun _=>_root_.Cslib.Probability.PMF.uniformOfFintype R
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
 [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [DecidableEq K] [DecidableEq CT]
 [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
 [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt] [DecidableEq R]
noncomputable instance tabFintype:
 Fintype (zH JointPrefix M Salt RejectPrefix Sigma CT K R):=
 Fintype.ofFinite _
abbrev dt (JointPrefix M Salt RejectPrefix Sigma CT K R:Type):=
 M×Salt×K×zH JointPrefix M Salt RejectPrefix Sigma CT K R×
  (JointInput JointPrefix M Salt→R)
def WU (pk:PK):TableIdx JointPrefix M Salt RejectPrefix Sigma CT→Bool
 | .inl (.inl (.inl x))=>decide (x.keyPrefix=S.toScheme.jointPrefix pk)
 |_=>false
def Cn (pk:PK) (t:zH JointPrefix M Salt RejectPrefix Sigma CT K R)
 (v:JointInput JointPrefix M Salt→R):zH JointPrefix M Salt RejectPrefix Sigma CT K R
 | .inl (.inl (.inl x))=>
  if x.keyPrefix=S.toScheme.jointPrefix pk then v x else t (.inl (.inl (.inl x)))
 | .inl (.inl (.inr x))=>t (.inl (.inl (.inr x)))
 | .inl (.inr c)=>t (.inl (.inr c))
 | .inr j=>t (.inr j)
def AR (pk:PK) (sk:SK) (aa u:JointInput JointPrefix M Salt→R)
 (x:JointInput JointPrefix M Salt):R:=
 if u x∈S.goodCoins pk sk x.message then aa x else u x
theorem buM (pk : PK) (sk : SK) (m : M) (h : (S.goodCoins pk sk m).Nonempty)
    (θ : R) : S.goodCoinDist pk sk m θ =
      if θ ∈ S.goodCoins pk sk m then (((S.goodCoins pk sk m).card : ℝ≥0∞))⁻¹ else 0 := by
  rw [goodCoinDist, dite_eq_left_of_eq_true (eq_true h), PMF.map_apply, tsum_fintype]
  simp only [_root_.Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_coe]
  by_cases aa : θ ∈ S.goodCoins pk sk m
  · rw [Finset.sum_eq_single ⟨θ, aa⟩]
    · simp [aa]
    · intro a _ ab
      have : θ ≠ a.val := fun h => ab (Subtype.ext h.symm)
      simp [this]
    · simp
  · simp only [aa, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : θ ≠ a.val := fun h => aa (h ▸ a.property)
    simp [this]
theorem buV (pk:PK) (sk:SK) (m:M) (h:(S.goodCoins pk sk m).Nonempty):
 (S.goodCoinDist pk sk m).bind (fun g=>(_root_.Cslib.Probability.PMF.uniformOfFintype R).map fun a=>
  if a∈S.goodCoins pk sk m then g else a)=_root_.Cslib.Probability.PMF.uniformOfFintype R:=by
 have ab:(fun g=>(_root_.Cslib.Probability.PMF.uniformOfFintype R).map fun a=>
  if a∈S.goodCoins pk sk m then g else a)=fun g=>
   (_root_.Cslib.Probability.PMF.uniformOfFintype R).bind fun a=>
    PMF.pure (if a∈S.goodCoins pk sk m then g else a):=rfl
 rw [ab,PMF.bind_comm]
 have af: ∀a,(S.goodCoinDist pk sk m).bind (fun g=>
  PMF.pure (if a∈S.goodCoins pk sk m then g else a))=
   if a∈S.goodCoins pk sk m then S.goodCoinDist pk sk m else PMF.pure a:=by
  intro a
  by_cases aa:a∈S.goodCoins pk sk m
  ·simp only [aa,↓reduceIte,PMF.bind_pure]
  ·simp only [aa,↓reduceIte,PMF.bind_const]
 simp only [af]
 exact HopCoins.btx _ h _ (S.buM pk sk m h)
theorem bvs (pk:PK) (sk:SK) (aa:S.AllGood pk sk):
    Probability.PMF.pi (fun _:JointInput JointPrefix M Salt=>_root_.Cslib.Probability.PMF.uniformOfFintype R)=
      (S.goodTable pk sk).bind fun ab=>
        (du JointPrefix M Salt R).map (S.AR pk sk ab):=by
  calc Probability.PMF.pi (fun _:JointInput JointPrefix M Salt=>_root_.Cslib.Probability.PMF.uniformOfFintype R)
      =Probability.PMF.pi (fun x:JointInput JointPrefix M Salt=>
          (S.goodCoinDist pk sk x.message).bind (fun g=>(_root_.Cslib.Probability.PMF.uniformOfFintype R).map fun a=>
            if a∈S.goodCoins pk sk x.message then g else a)):=by
        simp only [S.buV pk sk _ (aa _)]
    _=(Probability.PMF.pi fun x:JointInput JointPrefix M Salt=>
          S.goodCoinDist pk sk x.message).bind fun o=>
            Probability.PMF.pi fun x:JointInput JointPrefix M Salt=>
              (_root_.Cslib.Probability.PMF.uniformOfFintype R).map fun a=>
                if a∈S.goodCoins pk sk x.message then o x else a:=
        Probability.PMF.pi_bind _ _
    _=(Probability.PMF.pi fun x:JointInput JointPrefix M Salt=>
          S.goodCoinDist pk sk x.message).bind fun o=>
            (du JointPrefix M Salt R).map (S.AR pk sk o):=by
        refine congrArg (PMF.bind _) (funext fun o=>?_)
        unfold du
        rw [Probability.PMF.pi_map]
        rfl
omit [DecidableEq M] in
theorem bub:
 Function.Injective (fun x:JointInput JointPrefix M Salt=>
  (.inl (.inl (.inl x)):TableIdx JointPrefix M Salt RejectPrefix Sigma CT)):=
 fun x y h=>by simpa using h
theorem akB (ag:S.UniformSamplers) (pk:PK) (sk:SK) (ah:S.AllGood pk sk)
    {γ:Type} (F:zH JointPrefix M Salt RejectPrefix Sigma CT K R→PMF γ):
    (Probability.PMF.pi S.tableDist).bind F=
      (Probability.PMF.pi S.tableDist).bind fun t=>(S.goodTable pk sk).bind fun aa=>
        (du JointPrefix M Salt R).bind fun u=>
          F (S.Cn pk t (S.AR pk sk aa u)):=by
  rw [HopCoins.btv S.tableDist (fun i=>S.WU pk i=true) F]
  congr 1
  funext t
  have ab: ∀c:zH JointPrefix M Salt RejectPrefix Sigma CT K R,
      (fun i=>if S.WU pk i=true then c i else t i)=
        S.Cn pk t (fun x=>c (.inl (.inl (.inl x)))):=by
    intro c
    funext i
    rcases i with ((x|x)|aj)|j<;>simp [WU,Cn]
  simp only [ab]
  have ai:(Probability.PMF.pi S.tableDist).map
      (fun c (x:JointInput JointPrefix M Salt)=>(c (.inl (.inl (.inl x))):R))=
        (S.goodTable pk sk).bind fun aa=>
          (du JointPrefix M Salt R).map (S.AR pk sk aa):=by
    refine (Probability.PMF.pi_map_comp_injective S.tableDist
      (bub (RejectPrefix:=RejectPrefix) (Sigma:=Sigma) (CT:=CT))).trans ?_
    refine Eq.trans ?_ (S.bvs pk sk ah)
    have af:(fun x:JointInput JointPrefix M Salt=>
        (S.tableDist (.inl (.inl (.inl x))):PMF R))=fun _=>_root_.Cslib.Probability.PMF.uniformOfFintype R:=
      funext fun _=>ag.2
    exact congrArg Probability.PMF.pi af
  calc (Probability.PMF.pi S.tableDist).bind
        (fun c=>F (S.Cn pk t (fun x=>c (.inl (.inl (.inl x))))))
      =((Probability.PMF.pi S.tableDist).map
          (fun c (x:JointInput JointPrefix M Salt)=>(c (.inl (.inl (.inl x))):R))).bind
          (fun v=>F (S.Cn pk t v)):=by
        rw [PMF.bind_map]
        rfl
    _=_:=by
        rw [ai]
        simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
noncomputable def gA (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa:PK×SK)
 (b:Bool):PMF Bool:=
 (ProbComp.eval S.sampleMsg).bind fun af=>
 (ProbComp.eval S.sampleSalt).bind fun ag=>
 (ProbComp.eval S.toScheme.sampleKey).bind fun ah=>
 (Probability.PMF.pi S.tableDist).bind fun t=>
  let r:=S.g5Of aa.1 t (S.toScheme.jointInput aa.1 af ag)
  let ab:Ciphertext CT Salt:=⟨S.toScheme.pke.encDet aa.1 af r.coins,ag⟩
  A.output foStep (g5Service t ab) (combine (S.g5Of aa.1 t) (jOf t))
   ⟨aa.1,ab,if b then ah else r.key⟩
theorem WI (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (b:Bool):
 S.qG5Game A b=
  (ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>S.gA A aa b:=by
 unfold qG5Game qGameOf gA
 refine congrArg (PMF.bind _) (funext fun aa=>?_)
 exact PMF.bind_const _ _
noncomputable def dH (aa:PK×SK):PMF (dt JointPrefix M Salt RejectPrefix Sigma CT K R):=
 (ProbComp.eval S.sampleMsg).bind fun m=>
 (ProbComp.eval S.sampleSalt).bind fun s=>
 (ProbComp.eval S.toScheme.sampleKey).bind fun k=>
 (Probability.PMF.pi S.tableDist).bind fun t=>
 (S.goodTable aa.1 aa.2).bind fun ab=>PMF.pure (m,s,k,t,ab)
def O0 (pk:PK) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):JointReply K R:=
 S.g3Of pk ω.2.2.2.2 ω.2.2.2.1 (S.toScheme.jointInput pk ω.1 ω.2.1)
def c4 (pk:PK) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):Ciphertext CT Salt:=
 ⟨S.toScheme.pke.encDet pk ω.1 (S.O0 pk ω).coins,ω.2.1⟩
def eO (pk:PK) (b:Bool) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):
 KEM.Challenge PK (Ciphertext CT Salt) K:=
 ⟨pk,S.c4 pk ω,if b then ω.2.2.1 else (S.O0 pk ω).key⟩
def u9 (pk:PK) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):
 JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt→
  JointReply K R⊕K:=
 combine (S.g3Of pk ω.2.2.2.2 ω.2.2.2.1) (jOf ω.2.2.2.1)
def xV (aa:PK×SK) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
 (u:JointInput JointPrefix M Salt→R):zH JointPrefix M Salt RejectPrefix Sigma CT K R:=
 S.Cn aa.1 ω.2.2.2.1 (S.AR aa.1 aa.2 ω.2.2.2.2 u)
def wP (aa:PK×SK) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
 (u:JointInput JointPrefix M Salt→R):
 JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt→
  JointReply K R⊕K:=
 combine (S.g5Of aa.1 (S.xV aa ω u)) (jOf ω.2.2.2.1)
noncomputable def wg (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk:PK)
 (b:Bool) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):ℝ:=
 A.acceptProb foStep (g5Service ω.2.2.2.1 (S.c4 pk ω)) (S.u9 pk ω) (S.eO pk b ω)
noncomputable def xT (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa:PK×SK)
 (b:Bool) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
 (u:JointInput JointPrefix M Salt→R):ℝ:=
 let t:=S.xV aa ω u
 let r:=S.g5Of aa.1 t (S.toScheme.jointInput aa.1 ω.1 ω.2.1)
 let ab:Ciphertext CT Salt:=⟨S.toScheme.pke.encDet aa.1 ω.1 r.coins,ω.2.1⟩
 A.acceptProb foStep (g5Service t ab) (combine (S.g5Of aa.1 t) (jOf t))
  ⟨aa.1,ab,if b then ω.2.2.1 else r.key⟩
noncomputable def gV (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa:PK×SK)
 (b:Bool) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
 (u:JointInput JointPrefix M Salt→R):ℝ:=
 A.acceptProb foStep (g5Service ω.2.2.2.1 (S.c4 aa.1 ω)) (S.wP aa ω u) (S.eO aa.1 b ω)
theorem Wy (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa:PK×SK)
 (af:S.AllGood aa.1 aa.2) (b:Bool):
 S.qGameGoodAt aa S.g3Of (fun _ t ab=>g5Service t ab) A b=
  (S.dH aa).bind fun ω=>(du JointPrefix M Salt R).bind fun _=>
   bitOf (S.wg A aa.1 b ω):=by
 simp only [PMF.bind_const]
 unfold qGameGoodAt dH
 simp only [af,↓reduceIte,PMF.bind_bind,PMF.pure_bind]
 rfl
theorem Wz (ab:S.UniformSamplers) (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R)
 (aa:PK×SK) (af:S.AllGood aa.1 aa.2) (b:Bool):
 S.gA A aa b=
  (S.dH aa).bind fun ω=>(du JointPrefix M Salt R).bind fun u=>
   bitOf (S.xT A aa b ω u):=by
 unfold gA dH
 simp only [PMF.bind_bind,PMF.pure_bind]
 refine congrArg (PMF.bind _) (funext fun m=>?_)
 refine congrArg (PMF.bind _) (funext fun s=>?_)
 refine congrArg (PMF.bind _) (funext fun k=>?_)
 rw [S.akB ab aa.1 aa.2 af]
 rfl
def yE (aa:PK×SK) (u:JointInput JointPrefix M Salt→R):
 JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt→Bool
 | .inl x=>decide (x.keyPrefix=S.toScheme.jointPrefix aa.1∧
  u x∉S.goodCoins aa.1 aa.2 x.message)
 | .inr _=>false
def gl (aa:PK×SK) (u:JointInput JointPrefix M Salt→R):
 Finset (JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt):=
 univ.filter fun y=>S.yE aa u y=true
theorem Cu (ab:S.UniformSamplers) (pk:PK) (sk:SK)
 (x:JointInput JointPrefix M Salt):
 ∑u,((du JointPrefix M Salt R) u).toReal*
  (if u x∈S.goodCoins pk sk x.message then 0 else 1)=
  S.toScheme.pke.msgFailProb pk sk x.message:=by
 unfold du
 rw [Probability.PMF.sum_pi_mul_eval (fun _=>_root_.Cslib.Probability.PMF.uniformOfFintype R) x
  (fun a=>if a∈S.goodCoins pk sk x.message then (0:ℝ) else 1)]
 rw [ExplicitCoinPKE.msgFailProb,ab.2,PMF.toOuterMeasure_apply,tsum_fintype,
  ENNReal.toReal_sum (fun a _=>by
   unfold Set.indicator
   split_ifs
   ·exact PMF.apply_ne_top _ _
   ·exact ENNReal.zero_ne_top)]
 refine Finset.sum_congr rfl fun a _=>?_
 by_cases aa:a∈S.goodCoins pk sk x.message
 ·have h:S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk x.message a)=some x.message:=
  (Finset.mem_filter.mp aa).2
  simp [aa,Set.indicator,h]
 ·have h:S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk x.message a)≠some x.message:=
  fun h=>aa (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  simp [aa,Set.indicator,h]
theorem hq [Nonempty M] (ag : S.UniformSamplers) (aa : PK × SK)
    (y : JointInput JointPrefix M Salt ⊕ RejectionInput RejectPrefix Sigma CT Salt) :
    ∑ u, ((du JointPrefix M Salt R) u).toReal * (if y ∈ S.gl aa u then 1 else 0) ≤
      S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2 := by
  rcases y with x | j
  · calc ∑ u, ((du JointPrefix M Salt R) u).toReal *
            (if Sum.inl x ∈ S.gl aa u then 1 else 0)
        ≤ ∑ u, ((du JointPrefix M Salt R) u).toReal *
            (if u x ∈ S.goodCoins aa.1 aa.2 x.message then 0 else 1) := by
          refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases ab : u x ∈ S.goodCoins aa.1 aa.2 x.message
          · simp [gl, yE, ab]
          · simp only [ab, ↓reduceIte]
            split_ifs <;> norm_num
      _ = S.toScheme.pke.msgFailProb aa.1 aa.2 x.message := S.Cu ag _ _ x
      _ ≤ _ := S.toScheme.pke.msgFailProb_le_keyPairMaxFailProb _ _ _
  · have af : ∀ u, Sum.inr j ∉ S.gl aa u := fun u => by simp [gl, yE]
    simp only [af, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    exact S.toScheme.pke.keyPairMaxFailProb_nonneg _ _
omit [DecidableEq R] in
theorem Gm [Nonempty M] (pk:PK) (sk:SK) (aa: ¬S.AllGood pk sk):
 S.toScheme.pke.keyPairMaxFailProb pk sk=1:=by
 obtain ⟨m,ab⟩: ∃m,¬(S.goodCoins pk sk m).Nonempty:=by
  simpa only [AllGood,not_forall] using aa
 have ag:S.toScheme.pke.msgFailProb pk sk m=1:=by
  have af:{r|S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk m r)≠some m}=
   Set.univ:=by
   refine Set.eq_univ_of_forall fun r h=>?_
   exact ab ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  rw [ExplicitCoinPKE.msgFailProb,af,
   (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _),ENNReal.toReal_one]
 have ah:=S.toScheme.pke.msgFailProb_le_keyPairMaxFailProb pk sk m
 have ai:=S.toScheme.pke.keyPairMaxFailProb_le_one pk sk
 linarith
noncomputable def AS (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa:PK×SK)
 (b:Bool) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):
 MeasuredPrefix (JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt)
  (JointReply K R⊕K) ((K×R)×K) A.W A.Lab:=
 (A.prog (S.eO aa.1 b ω)).toPrefixOnly (g5Service ω.2.2.2.1 (S.c4 aa.1 ω)) .g foStep
  (S.u9 aa.1 ω)
omit [DecidableEq R] in
theorem aj8 (pk:PK) (t:zH JointPrefix M Salt RejectPrefix Sigma CT K R)
 (v:JointInput JointPrefix M Salt→R):ldOfTable (S.Cn pk t v)=ldOfTable t:=rfl
omit [DecidableEq R] in
theorem Gk (pk:PK) (t:zH JointPrefix M Salt RejectPrefix Sigma CT K R)
 (v:JointInput JointPrefix M Salt→R) (x:JointInput JointPrefix M Salt):
 gOf (S.Cn pk t v) x=⟨(gOf t x).key,
  if x.keyPrefix=S.toScheme.jointPrefix pk then v x else (gOf t x).coins⟩:=rfl
theorem OP (aa : PK × SK) (ω : dt JointPrefix M Salt RejectPrefix Sigma CT K R)
    (u : JointInput JointPrefix M Salt → R)
    (y : JointInput JointPrefix M Salt ⊕ RejectionInput RejectPrefix Sigma CT Salt)
    (ag : y ∉ S.gl aa u) : S.wP aa ω u y = S.u9 aa.1 ω y := by
  rcases y with x | j
  · simp only [wP, u9, Hn, Sum.inl.injEq]
    by_cases af : x.keyPrefix = S.toScheme.jointPrefix aa.1
    · have ab : u x ∈ S.goodCoins aa.1 aa.2 x.message := by
        by_contra ab
        exact ag (by simp [gl, yE, af, ab])
      simp [g5Of, g3Of, xV, Gk, aj8, AR, af, ab]
    · simp [g5Of, g3Of, xV, Gk, af]
  · rfl
theorem WB (aa:PK×SK) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
 (u:JointInput JointPrefix M Salt→R)
 (x:JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt)
 (ab:tagOf x≠ .g):S.u9 aa.1 ω x=S.wP aa ω u x:=by
 rcases x with x|j
 ·exact absurd rfl ab
 ·rfl
theorem ajY (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa:PK×SK)
 (b:Bool) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
 (u:JointInput JointPrefix M Salt→R):
 (S.AS A aa b ω).ServicesAgree (S.u9 aa.1 ω) (S.wP aa ω u):=by
 refine QAttack.aak _ _ _ _ _ _ (fun q=>?_) _
 simp only [g5Service,decapsService]
 split_ifs<;>rfl
theorem ajV (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa ah ag:ℕ)
 (ab:A.QueryBounded aa ah ag) (af:PK×SK) (b:Bool)
 (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):
 (S.AS A af b ω).queryCount≤aa:=by
 unfold AS
 rw [QAttack.yc]
 exact (ab _).1
theorem buJ (aa:PK×SK) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
 (u:JointInput JointPrefix M Salt→R)
 (af:u (S.toScheme.jointInput aa.1 ω.1 ω.2.1)∈
  S.goodCoins aa.1 aa.2 (S.toScheme.jointInput aa.1 ω.1 ω.2.1).message):
 S.g5Of aa.1 (S.xV aa ω u) (S.toScheme.jointInput aa.1 ω.1 ω.2.1)=S.O0 aa.1 ω:=by
 have ab:(S.toScheme.jointInput aa.1 ω.1 ω.2.1).keyPrefix=
  S.toScheme.jointPrefix aa.1:=rfl
 simp [g5Of,g3Of,O0,xV,Gk,aj8,AR,ab,af]
theorem Ws (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa:PK×SK)
 (b:Bool) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
 (u:JointInput JointPrefix M Salt→R)
 (ab:u (S.toScheme.jointInput aa.1 ω.1 ω.2.1)∈
  S.goodCoins aa.1 aa.2 (S.toScheme.jointInput aa.1 ω.1 ω.2.1).message):
 S.xT A aa b ω u=S.gV A aa b ω u:=by
 unfold xT gV
 simp only [S.buJ aa ω u ab]
 rfl
theorem akm [Nonempty M] (an:QAttack.vj (JointInput JointPrefix M Salt)
 (RejectionInput RejectPrefix Sigma CT Salt) ((K×R)×K) (Ciphertext CT Salt) (Option K)
 (JointReply K R⊕K))
 (ah:S.UniformSamplers) (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R)
 (ag ar aq:ℕ) (ay:A.QueryBounded ag ar aq) (aa:PK×SK)
 (ao:S.AllGood aa.1 aa.2) (b:Bool):
 |((S.qGameGoodAt aa S.g3Of (fun _ t au=>g5Service t au) A b) true).toReal-
  ((S.gA A aa b) true).toReal| ≤
  4*ag*Real.sqrt (S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2)+
   S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2:=by
 set ak:=S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2 with aF
 have ai: ∀svc T af,0≤A.acceptProb foStep svc T af∧A.acceptProb foStep svc T af≤1:=
  fun svc T af=>⟨A.wD foStep svc T af,A.wC foStep svc T af⟩
 have ax: ∀(ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
  (_:JointInput JointPrefix M Salt→R),
  0≤S.wg A aa.1 b ω∧S.wg A aa.1 b ω≤1:=fun _ _=>ai _ _ _
 have al: ∀(ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
  (u:JointInput JointPrefix M Salt→R),
  0≤S.xT A aa b ω u∧S.xT A aa b ω u≤1:=fun _ _=>ai _ _ _
 have aA: ∀(ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
  (u:JointInput JointPrefix M Salt→R),
  0≤S.gV A aa b ω u∧S.gV A aa b ω u≤1:=fun _ _=>ai _ _ _
 rw [S.Wy A aa ao b,S.Wz ah A aa ao b,HopCoins.xQ _ _ _ ax,
  HopCoins.xQ _ _ _ al]
 have aE: |(∑ω,((S.dH aa) ω).toReal* ∑u,((du JointPrefix M Salt R) u).toReal*
  S.gV A aa b ω u)-
  ∑ω,((S.dH aa) ω).toReal* ∑u,((du JointPrefix M Salt R) u).toReal*
   S.xT A aa b ω u| ≤ak:=by
  refine (HopCoins.Gf (S.dH aa) (fun _=>du JointPrefix M Salt R) _ _
   (fun ω u=>if u (S.toScheme.jointInput aa.1 ω.1 ω.2.1)∈
    S.goodCoins aa.1 aa.2 (S.toScheme.jointInput aa.1 ω.1 ω.2.1).message
    then 0 else 1) fun ω u=>?_).trans ?_
  ·by_cases aj:u (S.toScheme.jointInput aa.1 ω.1 ω.2.1)∈
   S.goodCoins aa.1 aa.2 (S.toScheme.jointInput aa.1 ω.1 ω.2.1).message
   ·rw [ite_eq_left aj,S.Ws A aa b ω u aj,sub_self,abs_zero]
   ·rw [ite_eq_right aj,abs_le]
    have:=al ω u
    have:=aA ω u
    constructor<;>linarith
  ·refine HopCoins.D3 _ _ _ fun ω=>?_
   rw [S.Cu ah aa.1 aa.2 _]
   exact S.toScheme.pke.msgFailProb_le_keyPairMaxFailProb _ _ _
 have aB: |(∑ω,((S.dH aa) ω).toReal* ∑u,((du JointPrefix M Salt R) u).toReal*
  S.wg A aa.1 b ω)-
  ∑ω,((S.dH aa) ω).toReal* ∑u,((du JointPrefix M Salt R) u).toReal*
   S.gV A aa b ω u| ≤4*ag*Real.sqrt ak:=by
  have h:=Cslib.Quantum.O2H.aqx
   (ι:=JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt)
   (D:=JointReply K R⊕K) (V:=(K×R)×K) (W:=A.W)
   (dt JointPrefix M Salt RejectPrefix Sigma CT K R) (JointInput JointPrefix M Salt→R)
   (S.dH aa) (fun _=>du JointPrefix M Salt R) foStep
   (fun ω=>A.init (S.eO aa.1 b ω)) (fun ω=>A.norm_init _)
   (fun ω=>S.AS A aa b ω) (S.u9 aa.1) (S.wP aa) (fun _ u=>S.gl aa u) ak
   (fun ω u y aD=>S.OP aa ω u y aD) (fun ω u=>S.ajY A aa b ω u)
   (fun _ y=>S.hq ah aa y) ag (fun ω=>S.ajV A ag ar aq ay aa b ω)
   (fun ω _=>univ.filter fun ab=>A.guess (S.eO aa.1 b ω) ab.1 ab.2)
  have av: ∀ω,S.wg A aa.1 b ω=(S.AS A aa b ω).acceptProb foStep
   (A.init (S.eO aa.1 b ω)) (S.u9 aa.1 ω)
   (univ.filter fun ab=>A.guess (S.eO aa.1 b ω) ab.1 ab.2):=fun ω=>
   QAdversary.EO an A foStep _ .g _ _ (fun _ _=>rfl) _
  have aw: ∀ω u,S.gV A aa b ω u=(S.AS A aa b ω).acceptProb foStep
   (A.init (S.eO aa.1 b ω)) (S.wP aa ω u)
   (univ.filter fun ab=>A.guess (S.eO aa.1 b ω) ab.1 ab.2):=fun ω u=>
   QAdversary.EO an A foStep _ .g _ _ (S.WB aa ω u) _
  simp only [av,aw]
  exact h
 calc _≤_:=abs_sub_le _ (∑ω,((S.dH aa) ω).toReal*
  ∑u,((du JointPrefix M Salt R) u).toReal*S.gV A aa b ω u) _
  _≤_:=add_le_add aB aE
theorem bvl [Nonempty M] (ao:QAttack.vj (JointInput JointPrefix M Salt)
 (RejectionInput RejectPrefix Sigma CT Salt) ((K×R)×K) (Ciphertext CT Salt) (Option K)
 (JointReply K R⊕K))
 (an:S.UniformSamplers) (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R)
 (af ak aj:ℕ) (al:A.QueryBounded af ak aj) (aa:PK×SK):
 |guessWin (fun b=>S.qGameGoodAt aa S.g3Of (fun _ t ag=>g5Service t ag) A b)-
  guessWin (fun b=>S.gA A aa b)| ≤
  4*(af+1)*Real.sqrt (S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2):=by
 set ab:=S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2 with ax
 have aq:0≤ab:=S.toScheme.pke.keyPairMaxFailProb_nonneg _ _
 have ar:ab≤1:=S.toScheme.pke.keyPairMaxFailProb_le_one _ _
 by_cases ai:S.AllGood aa.1 aa.2
 ·have ht:=S.akm ao an A af ak aj al aa ai true
  have ah:=S.akm ao an A af ak aj al aa ai false
  rw [←ax] at ht ah
  have aE:ab≤Real.sqrt ab:=by
   have av:=Real.sqrt_nonneg ab
   have aF:Real.sqrt ab≤1:=Real.sqrt_le_one.mpr ar
   have aD:Real.sqrt ab*Real.sqrt ab=ab:=Real.mul_self_sqrt aq
   nlinarith
  have au:4*((af:ℝ)+1)*Real.sqrt ab=4*af*Real.sqrt ab+4*Real.sqrt ab:=by
   ring
  rw [HopCoins.xR,HopCoins.xR,au]
  rw [abs_le] at ht ah⊢
  have av:=Real.sqrt_nonneg ab
  constructor<;>linarith [ht.1,ht.2,ah.1,ah.2]
 ·have aw:ab=1:=S.Gm aa.1 aa.2 ai
  rw [aw,Real.sqrt_one,mul_one]
  have a0:=HopCoins.fU
   (fun b=>S.qGameGoodAt aa S.g3Of (fun _ t ag=>g5Service t ag) A b)
  have ay:=HopCoins.fT
   (fun b=>S.qGameGoodAt aa S.g3Of (fun _ t ag=>g5Service t ag) A b)
  have aA:=HopCoins.fU (fun b=>S.gA A aa b)
  have aB:=HopCoins.fT (fun b=>S.gA A aa b)
  have hq:(0:ℝ)≤af:=Nat.cast_nonneg af
  rw [abs_le]
  constructor<;>linarith
omit [DecidableEq R] in
theorem buU [Nonempty M] (al:QAttack.vj (JointInput JointPrefix M Salt)
 (RejectionInput RejectPrefix Sigma CT Salt) ((K×R)×K) (Ciphertext CT Salt) (Option K)
 (JointReply K R⊕K)):
 S.GoodCoinsOut:=by
 classical
 intro A af aq ao ai ak δ an
 have ag:guessWin (S.qG4Game A)= ∑' aa,(ProbComp.eval S.toScheme.pke.keyGen aa).toReal*
  guessWin (fun b=>S.qGameGoodAt aa S.g3Of (fun _ t ab=>g5Service t ab) A b):=
  vc (ProbComp.eval S.toScheme.pke.keyGen)
   (fun aa b=>S.qGameGoodAt aa S.g3Of (fun _ t ab=>g5Service t ab) A b)
 have ah:S.qG5Win A= ∑' aa,(ProbComp.eval S.toScheme.pke.keyGen aa).toReal*
  guessWin (fun b=>S.gA A aa b):=by
  unfold qG5Win
  rw [show S.qG5Game A=fun b=>(ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
   S.gA A aa b from funext (S.WI A)]
  exact vc _ _
 rw [ag,ah]
 have aj:(0:ℝ)≤4*(af+1):=by positivity
 refine (Gl (ProbComp.eval S.toScheme.pke.keyGen) _ _
  (fun aa=>S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2) _ aj
  (fun _=>⟨HopCoins.fU _,HopCoins.fT _⟩)
  (fun _=>⟨HopCoins.fU _,HopCoins.fT _⟩)
  (fun aa=>S.toScheme.pke.keyPairMaxFailProb_nonneg aa.1 aa.2)
  ⟨1,fun aa=>S.toScheme.pke.keyPairMaxFailProb_le_one aa.1 aa.2⟩
  (fun aa _=>S.bvl al ak A af aq ao ai aa)).trans ?_
 gcongr
 exact Jy _ an
omit [DecidableEq R] in
theorem bNd [Nonempty M]:S.GoodCoinsOut:=
 S.buU QAttack.Bm
def zL:JointReply K R⊕K→(K×R)×K
 | .inl r=>((r.key,r.coins),0)
 | .inr k=>(0,k)
theorem OK (d:JointReply K R⊕K) (c:ℂ):
 foStep d (WithLp.toLp 2 fun v:(K×R)×K=>if v=0 then c else 0)=
  WithLp.toLp 2 fun v=>if v=zL d then c else 0:=by
 ext v
 rcases d with r|k
 ·simp only [foStep,combinedStep,zL,addStep_apply,sub_eq_zero]
  split_ifs<;>simp_all
 ·simp only [foStep,combinedStep,zL,addStep_apply,sub_eq_zero,id_eq]
  split_ifs<;>simp_all
def WG (pk:PK) (sk:SK) (aa c:Ciphertext CT Salt):
 Option (JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt):=
 if c=aa then none else
  match S.toScheme.pke.dec sk c.pke with
  |none=>none
  |some ab=>some (.inl (S.toScheme.jointInput pk ab c.salt))
def O6 (pk:PK) (sk:SK) (aa:Ciphertext CT Salt→K) (ab c:Ciphertext CT Salt)
 (v:(K×R)×K):Option K:=
 if c=ab then none else
  match S.toScheme.pke.dec sk c.pke with
  |none=>some (aa c)
  |some af=>if S.toScheme.pke.encDet pk af v.1.2=c.pke then some v.1.1 else some (aa c)
theorem OY (pk:PK) (sk:SK) (t:zH JointPrefix M Salt RejectPrefix Sigma CT K R)
 (aa:Ciphertext CT Salt)
 (T:JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt→
  JointReply K R⊕K) (c:Ciphertext CT Salt):
 OracleComp.evalPure T ((S.qG1Service pk sk t aa).run c)=
  S.O6 pk sk (ldOfTable t) aa c (QAttack.gE (S.WG pk sk aa) 0 zL T c):=by
 by_cases af:c=aa
 ·simp [qG1Service,decapsService,O6,af]
 ·simp only [qG1Service,decapsService,af,↓reduceIte,O6,QAttack.gE,WG,qDecapsWith]
  rcases ag:S.toScheme.pke.dec sk c.pke with _|ab
  ·simp
  ·simp only [readG,OracleComp.evalPure_bind,OracleComp.evalPure_map,
   OracleComp.evalPure_query]
   rcases T (.inl (S.toScheme.jointInput pk ab c.salt)) with r|k
   ·simp only [Sum.elim_inl,id_eq,zL]
    by_cases h:S.toScheme.pke.encDet pk ab r.coins=c.pke<;>simp [h]
   ·simp only [Sum.elim_inr,zL]
    by_cases h:S.toScheme.pke.encDet pk ab 0=c.pke<;>simp [h]
noncomputable def gz (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa:PK×SK)
 (b:Bool):PMF Bool:=
 (ProbComp.eval S.sampleMsg).bind fun af=>
 (ProbComp.eval S.sampleSalt).bind fun ag=>
 (ProbComp.eval S.toScheme.sampleKey).bind fun ah=>
 (Probability.PMF.pi S.tableDist).bind fun t=>
  let r:=gOf t (S.toScheme.jointInput aa.1 af ag)
  let ab:Ciphertext CT Salt:=⟨S.toScheme.pke.encDet aa.1 af r.coins,ag⟩
  A.output foStep (S.qG1Service aa.1 aa.2 t ab) (combine (gOf t) (jOf t))
   ⟨aa.1,ab,if b then ah else r.key⟩
theorem WH (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (b:Bool):
 S.qG1Game A b=
  (ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>S.gz A aa b:=by
 unfold qG1Game qGameOf gz
 refine congrArg (PMF.bind _) (funext fun aa=>?_)
 exact PMF.bind_const _ _
def r2 (pk:PK) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):JointReply K R:=
 S.g2Of pk ω.2.2.2.2 ω.2.2.2.1 (S.toScheme.jointInput pk ω.1 ω.2.1)
def c2 (pk:PK) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):Ciphertext CT Salt:=
 ⟨S.toScheme.pke.encDet pk ω.1 (S.r2 pk ω).coins,ω.2.1⟩
def dQ (pk:PK) (b:Bool) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):
 KEM.Challenge PK (Ciphertext CT Salt) K:=
 ⟨pk,S.c2 pk ω,if b then ω.2.2.1 else (S.r2 pk ω).key⟩
def vE (pk:PK) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):
 JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt→
  JointReply K R⊕K:=
 combine (S.g2Of pk ω.2.2.2.2 ω.2.2.2.1) (jOf ω.2.2.2.1)
def xS (aa:PK×SK) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
 (u:JointInput JointPrefix M Salt→R):
 JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt→
  JointReply K R⊕K:=
 combine (gOf (S.xV aa ω u)) (jOf ω.2.2.2.1)
noncomputable def we (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa:PK×SK)
 (b:Bool) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):ℝ:=
 A.acceptProb foStep (S.qG1Service aa.1 aa.2 ω.2.2.2.1 (S.c2 aa.1 ω)) (S.vE aa.1 ω)
  (S.dQ aa.1 b ω)
noncomputable def acc1 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa:PK×SK)
 (b:Bool) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
 (u:JointInput JointPrefix M Salt→R):ℝ:=
 let t:=S.xV aa ω u
 let r:=gOf t (S.toScheme.jointInput aa.1 ω.1 ω.2.1)
 let ab:Ciphertext CT Salt:=⟨S.toScheme.pke.encDet aa.1 ω.1 r.coins,ω.2.1⟩
 A.acceptProb foStep (S.qG1Service aa.1 aa.2 t ab) (combine (gOf t) (jOf t))
  ⟨aa.1,ab,if b then ω.2.2.1 else r.key⟩
noncomputable def gW (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R)
 (aa:PK×SK) (b:Bool) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
 (u:JointInput JointPrefix M Salt→R):ℝ:=
 A.acceptProb foStep (S.qG1Service aa.1 aa.2 ω.2.2.2.1 (S.c2 aa.1 ω)) (S.xS aa ω u)
  (S.dQ aa.1 b ω)
theorem Wx (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa:PK×SK)
 (af:S.AllGood aa.1 aa.2) (b:Bool):
 S.qGameGoodAt aa S.g2Of (fun aa t ab=>S.qG1Service aa.1 aa.2 t ab) A b=
  (S.dH aa).bind fun ω=>(du JointPrefix M Salt R).bind fun _=>
   bitOf (S.we A aa b ω):=by
 simp only [PMF.bind_const]
 unfold qGameGoodAt dH
 simp only [af,↓reduceIte,PMF.bind_bind,PMF.pure_bind]
 rfl
theorem Ww (ab:S.UniformSamplers) (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R)
 (aa:PK×SK) (af:S.AllGood aa.1 aa.2) (b:Bool):
 S.gz A aa b=
  (S.dH aa).bind fun ω=>(du JointPrefix M Salt R).bind fun u=>
   bitOf (S.acc1 A aa b ω u):=by
 unfold gz dH
 simp only [PMF.bind_bind,PMF.pure_bind]
 refine congrArg (PMF.bind _) (funext fun m=>?_)
 refine congrArg (PMF.bind _) (funext fun s=>?_)
 refine congrArg (PMF.bind _) (funext fun k=>?_)
 rw [S.akB ab aa.1 aa.2 af]
 rfl
theorem buK (aa:PK×SK) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
 (u:JointInput JointPrefix M Salt→R)
 (af:u (S.toScheme.jointInput aa.1 ω.1 ω.2.1)∈
  S.goodCoins aa.1 aa.2 (S.toScheme.jointInput aa.1 ω.1 ω.2.1).message):
 gOf (S.xV aa ω u) (S.toScheme.jointInput aa.1 ω.1 ω.2.1)=S.r2 aa.1 ω:=by
 have ab:(S.toScheme.jointInput aa.1 ω.1 ω.2.1).keyPrefix=
  S.toScheme.jointPrefix aa.1:=rfl
 simp [g2Of,r2,xV,Gk,AR,ab,af]
theorem Wr (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa:PK×SK)
 (b:Bool) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
 (u:JointInput JointPrefix M Salt→R)
 (ab:u (S.toScheme.jointInput aa.1 ω.1 ω.2.1)∈
  S.goodCoins aa.1 aa.2 (S.toScheme.jointInput aa.1 ω.1 ω.2.1).message):
 S.acc1 A aa b ω u=S.gW A aa b ω u:=by
 unfold acc1 gW
 simp only [S.buK aa ω u ab]
 rfl
theorem OQ (aa : PK × SK) (ω : dt JointPrefix M Salt RejectPrefix Sigma CT K R)
    (u : JointInput JointPrefix M Salt → R)
    (y : JointInput JointPrefix M Salt ⊕ RejectionInput RejectPrefix Sigma CT Salt)
    (ag : y ∉ S.gl aa u) : S.xS aa ω u y = S.vE aa.1 ω y := by
  rcases y with x | j
  · simp only [xS, vE, Hn, Sum.inl.injEq]
    by_cases af : x.keyPrefix = S.toScheme.jointPrefix aa.1
    · have ab : u x ∈ S.goodCoins aa.1 aa.2 x.message := by
        by_contra ab
        exact ag (by simp [gl, yE, af, ab])
      simp [g2Of, xV, Gk, AR, af, ab]
    · simp [g2Of, xV, Gk, af]
  · rfl
theorem WC (aa:PK×SK) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
 (u:JointInput JointPrefix M Salt→R)
 (x:JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt)
 (ab:tagOf x≠ .g):S.vE aa.1 ω x=S.xS aa ω u x:=by
 rcases x with x|j
 ·exact absurd rfl ab
 ·rfl
noncomputable def Cr (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (aa:PK×SK)
 (b:Bool) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):
 MeasuredPrefix (JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt)
  (JointReply K R⊕K) ((K×R)×K)
  (ej (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
   ((K×R)×K) A.W) (A.prog (S.dQ aa.1 b ω)).histQ:=
 (A.prog (S.dQ aa.1 b ω)).toPrefixQ
  (S.O6 aa.1 aa.2 (ldOfTable ω.2.2.2.1) (S.c2 aa.1 ω))
  (S.WG aa.1 aa.2 (S.c2 aa.1 ω)) 0 .g foStep (S.vE aa.1 ω)
theorem ajW (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (ag ah af:ℕ)
 (ab:A.QueryBounded ag ah af) (aa:PK×SK) (b:Bool)
 (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):
 (S.Cr A aa b ω).queryCount≤ag+af:=by
 unfold Cr
 rw [QAttack.aaj (S.qG1Service aa.1 aa.2 ω.2.2.2.1 (S.c2 aa.1 ω)),
  QAttack.yc]
 exact add_le_add (ab _).1 (ab _).2.2
theorem akj [Nonempty M] (an:QAttack.vj (JointInput JointPrefix M Salt)
 (RejectionInput RejectPrefix Sigma CT Salt) ((K×R)×K) (Ciphertext CT Salt) (Option K)
 (JointReply K R⊕K))
 (ah:S.UniformSamplers) (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R)
 (ag aq af:ℕ) (ax:A.QueryBounded ag aq af) (aa:PK×SK)
 (ao:S.AllGood aa.1 aa.2) (b:Bool):
 |((S.qGameGoodAt aa S.g2Of (fun aa t ar=>S.qG1Service aa.1 aa.2 t ar) A b)
  true).toReal-((S.gz A aa b) true).toReal| ≤
  4*((ag+af:ℕ):ℝ)*Real.sqrt (S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2)+
   S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2:=by
 set ak:=S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2 with aE
 have ai: ∀svc T ab,0≤A.acceptProb foStep svc T ab∧A.acceptProb foStep svc T ab≤1:=
  fun svc T ab=>⟨A.wD foStep svc T ab,A.wC foStep svc T ab⟩
 have aw: ∀(ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
  (_:JointInput JointPrefix M Salt→R),
  0≤S.we A aa b ω∧S.we A aa b ω≤1:=fun _ _=>ai _ _ _
 have al: ∀(ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
  (u:JointInput JointPrefix M Salt→R),
  0≤S.acc1 A aa b ω u∧S.acc1 A aa b ω u≤1:=fun _ _=>ai _ _ _
 have ay: ∀(ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
  (u:JointInput JointPrefix M Salt→R),
  0≤S.gW A aa b ω u∧S.gW A aa b ω u≤1:=fun _ _=>ai _ _ _
 rw [S.Wx A aa ao b,S.Ww ah A aa ao b,HopCoins.xQ _ _ _ aw,
  HopCoins.xQ _ _ _ al]
 have aD: |(∑ω,((S.dH aa) ω).toReal* ∑u,((du JointPrefix M Salt R) u).toReal*
  S.gW A aa b ω u)-
  ∑ω,((S.dH aa) ω).toReal* ∑u,((du JointPrefix M Salt R) u).toReal*
   S.acc1 A aa b ω u| ≤ak:=by
  refine (HopCoins.Gf (S.dH aa) (fun _=>du JointPrefix M Salt R) _ _
   (fun ω u=>if u (S.toScheme.jointInput aa.1 ω.1 ω.2.1)∈
    S.goodCoins aa.1 aa.2 (S.toScheme.jointInput aa.1 ω.1 ω.2.1).message
    then 0 else 1) fun ω u=>?_).trans ?_
  ·by_cases aj:u (S.toScheme.jointInput aa.1 ω.1 ω.2.1)∈
   S.goodCoins aa.1 aa.2 (S.toScheme.jointInput aa.1 ω.1 ω.2.1).message
   ·rw [ite_eq_left aj,S.Wr A aa b ω u aj,sub_self,abs_zero]
   ·rw [ite_eq_right aj,abs_le]
    have:=al ω u
    have:=ay ω u
    constructor<;>linarith
  ·refine HopCoins.D3 _ _ _ fun ω=>?_
   rw [S.Cu ah aa.1 aa.2 _]
   exact S.toScheme.pke.msgFailProb_le_keyPairMaxFailProb _ _ _
 have aA: |(∑ω,((S.dH aa) ω).toReal* ∑u,((du JointPrefix M Salt R) u).toReal*
  S.we A aa b ω)-
  ∑ω,((S.dH aa) ω).toReal* ∑u,((du JointPrefix M Salt R) u).toReal*
   S.gW A aa b ω u| ≤4*((ag+af:ℕ):ℝ)*Real.sqrt ak:=by
  have h:=aro
   (ι:=JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt)
   (D:=JointReply K R⊕K) (V:=(K×R)×K)
   (W:=ej (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
    ((K×R)×K) A.W)
   (Ω₁:=dt JointPrefix M Salt RejectPrefix Sigma CT K R)
   (Ω₂:=JointInput JointPrefix M Salt→R)
   (S.dH aa) (fun _=>du JointPrefix M Salt R) foStep
   (fun ω=>dX (A.init (S.dQ aa.1 b ω)))
   (fun ω=>(LinearIsometry.norm_map _ _).trans (A.norm_init _))
   (fun ω=>(A.prog (S.dQ aa.1 b ω)).histQ)
   (fun ω=>S.Cr A aa b ω) (S.vE aa.1) (S.xS aa) (fun _ u=>S.gl aa u) ak
   (fun ω u y aB=>S.OQ aa ω u y aB)
   (fun ω u=>QAttack.Rd _ _ _ _ _ _ _ _ _)
   (fun _ y=>S.hq ah aa y) (ag+af) (fun ω=>S.ajW A ag aq af ax aa b ω)
   (fun ω _=>univ.filter fun (y:(A.prog (S.dQ aa.1 b ω)).histQ×_)=>
    A.guess (S.dQ aa.1 b ω) ((A.prog (S.dQ aa.1 b ω)).projQ y.1)
     (y.2.1,y.2.2.1,y.2.2.2.1))
  have au: ∀ω,S.we A aa b ω=(S.Cr A aa b ω).acceptProb foStep
   (dX (A.init (S.dQ aa.1 b ω))) (S.vE aa.1 ω)
   (univ.filter fun y=>A.guess (S.dQ aa.1 b ω)
    ((A.prog (S.dQ aa.1 b ω)).projQ y.1) (y.2.1,y.2.2.1,y.2.2.2.1)):=fun ω=>
   QAdversary.Hm an A foStep _ _ _ 0 zL OK .g _ _
    (fun _ _=>rfl) (S.OY _ _ _ _ _) _
  have av: ∀ω u,S.gW A aa b ω u=(S.Cr A aa b ω).acceptProb foStep
   (dX (A.init (S.dQ aa.1 b ω))) (S.xS aa ω u)
   (univ.filter fun y=>A.guess (S.dQ aa.1 b ω)
    ((A.prog (S.dQ aa.1 b ω)).projQ y.1) (y.2.1,y.2.2.1,y.2.2.2.1)):=fun ω u=>
   QAdversary.Hm an A foStep _ _ _ 0 zL OK .g _ _
    (S.WC aa ω u) (S.OY _ _ _ _ _) _
  simp only [au,av]
  exact h
 calc _≤_:=abs_sub_le _ (∑ω,((S.dH aa) ω).toReal*
  ∑u,((du JointPrefix M Salt R) u).toReal*S.gW A aa b ω u) _
  _≤_:=add_le_add aA aD
theorem bvm [Nonempty M] (ao:QAttack.vj (JointInput JointPrefix M Salt)
 (RejectionInput RejectPrefix Sigma CT Salt) ((K×R)×K) (Ciphertext CT Salt) (Option K)
 (JointReply K R⊕K))
 (an:S.UniformSamplers) (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R)
 (ag ak af:ℕ) (al:A.QueryBounded ag ak af) (aa:PK×SK):
 |guessWin (fun b=>S.gz A aa b)-
  guessWin (fun b=>S.qGameGoodAt aa S.g2Of
   (fun aa t ah=>S.qG1Service aa.1 aa.2 t ah) A b)| ≤
  4*(ag+af+1)*Real.sqrt (S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2):=by
 set ab:=S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2 with ax
 have aq:0≤ab:=S.toScheme.pke.keyPairMaxFailProb_nonneg _ _
 have ar:ab≤1:=S.toScheme.pke.keyPairMaxFailProb_le_one _ _
 by_cases aj:S.AllGood aa.1 aa.2
 ·have ht:=S.akj ao an A ag ak af al aa aj true
  have ai:=S.akj ao an A ag ak af al aa aj false
  rw [←ax] at ht ai
  have aF:ab≤Real.sqrt ab:=by
   have av:=Real.sqrt_nonneg ab
   have aG:Real.sqrt ab≤1:=Real.sqrt_le_one.mpr ar
   have aD:Real.sqrt ab*Real.sqrt ab=ab:=Real.mul_self_sqrt aq
   nlinarith
  have au:4*((ag:ℝ)+af+1)*Real.sqrt ab=
   4*((ag+af:ℕ):ℝ)*Real.sqrt ab+4*Real.sqrt ab:=by
   push_cast
   ring
  rw [HopCoins.xR,HopCoins.xR,au]
  rw [abs_le] at ht ai⊢
  have av:=Real.sqrt_nonneg ab
  constructor<;>linarith [ht.1,ht.2,ai.1,ai.2]
 ·have aw:ab=1:=S.Gm aa.1 aa.2 aj
  rw [aw,Real.sqrt_one,mul_one]
  have a0:=HopCoins.fU (fun b=>S.gz A aa b)
  have ay:=HopCoins.fT (fun b=>S.gz A aa b)
  have aA:=HopCoins.fU (fun b=>S.qGameGoodAt aa S.g2Of
   (fun aa t ah=>S.qG1Service aa.1 aa.2 t ah) A b)
  have aB:=HopCoins.fT (fun b=>S.qGameGoodAt aa S.g2Of
   (fun aa t ah=>S.qG1Service aa.1 aa.2 t ah) A b)
  have hq:(0:ℝ)≤ag:=Nat.cast_nonneg ag
  have aE:(0:ℝ)≤af:=Nat.cast_nonneg af
  rw [abs_le]
  constructor<;>linarith
omit [DecidableEq R] in
theorem buQ [Nonempty M] (an:QAttack.vj (JointInput JointPrefix M Salt)
 (RejectionInput RejectPrefix Sigma CT Salt) ((K×R)×K) (Ciphertext CT Salt) (Option K)
 (JointReply K R⊕K)):
 S.GoodCoinsIn:=by
 classical
 intro A ag aq af aj al δ ao
 have ah:guessWin (S.qG1Game A)= ∑' aa,(ProbComp.eval S.toScheme.pke.keyGen aa).toReal*
  guessWin (fun b=>S.gz A aa b):=by
  rw [show S.qG1Game A=fun b=>(ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
   S.gz A aa b from funext (S.WH A)]
  exact vc _ _
 have ai:guessWin (S.qG2Game A)= ∑' aa,(ProbComp.eval S.toScheme.pke.keyGen aa).toReal*
  guessWin (fun b=>S.qGameGoodAt aa S.g2Of
   (fun aa t ab=>S.qG1Service aa.1 aa.2 t ab) A b):=
  vc (ProbComp.eval S.toScheme.pke.keyGen)
   (fun aa b=>S.qGameGoodAt aa S.g2Of
    (fun aa t ab=>S.qG1Service aa.1 aa.2 t ab) A b)
 rw [ah,ai]
 have ak:(0:ℝ)≤4*(ag+af+1):=by positivity
 refine (Gl (ProbComp.eval S.toScheme.pke.keyGen) _ _
  (fun aa=>S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2) _ ak
  (fun _=>⟨HopCoins.fU _,HopCoins.fT _⟩)
  (fun _=>⟨HopCoins.fU _,HopCoins.fT _⟩)
  (fun aa=>S.toScheme.pke.keyPairMaxFailProb_nonneg aa.1 aa.2)
  ⟨1,fun aa=>S.toScheme.pke.keyPairMaxFailProb_le_one aa.1 aa.2⟩
  (fun aa _=>S.bvm an al A ag aq af aj aa)).trans ?_
 gcongr
 exact Jy _ ao
omit [DecidableEq R] in
theorem bNc [Nonempty M]:S.GoodCoinsIn:=
 S.buQ QAttack.Bm
end JointKEM
end Gamgee.SaltedFO
open Cslib.Quantum.QROM Gamgee.SaltedFO
end
end
section
public section
namespace Cslib.Quantum.QROM
open Finset MeasuredPrefix
namespace QAttack
variable {X₁ X₂ V Q A D:Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype A]
 [DecidableEq A] [DecidableEq X₁] [DecidableEq X₂]
theorem aqU {W:Type} [Fintype W] (svc:Service X₁ X₂ D Q A) (t:Tag)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (T T₀:X₁⊕X₂→D)
 (ab: ∀x,tagOf x≠t→T₀ x=T x) (S:Finset (X₁⊕X₂)) (aa: ∀x∈S,tagOf x=t)
 (ψ:ValueState (X₁⊕X₂) V W) {B:Type} [Fintype B] (a:QAttack X₁ X₂ V W Q A B):
 (a.toPrefixOnly svc t step T₀).findProbSC step ψ T S=
  (a.toPrefix svc).findProbSC step ψ T S:=by
 unfold MeasuredPrefix.findProbSC
 simp only [Ra W svc t step T T₀ ab S aa ψ a]
end QAttack
theorem aaA {ι D V W:Type} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) {ψ:ValueState ι V W}
 (aa: ‖ψ‖ =1) {B:Type} [Fintype B] (p:MeasuredPrefix ι D V W B) (H:ι→D)
 (S:Finset ι):0≤p.findProbSC step ψ H S∧p.findProbSC step ψ H S≤1:=by
 constructor
 ·rw [MeasuredPrefix.yZ step ψ aa]
  exact y0 step ψ H S p
 ·unfold MeasuredPrefix.findProbSC
  have:0≤ ∑b,‖p.statePunct step ψ H S b‖ ^2:=sum_nonneg fun _ _=>sq_nonneg _
  linarith
theorem z7 {α β:Type} (μ:PMF α) (f:α→PMF β) (y:β) (C:ℝ)
 (ab:0≤C) (h: ∀a∈μ.support,(f a y).toReal≤C):((μ.bind f) y).toReal≤C:=by
 apply ENNReal.toReal_le_of_le_ofReal ab
 rw [PMF.bind_apply]
 calc
  ∑' a,μ a*f a y≤ ∑' a,μ a*ENNReal.ofReal C:=by
   refine tsum_le_tsum fun a=>?_
   by_cases aa:a∈μ.support
   ·gcongr
    exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) ab).mpr (h a aa)
   ·rw [PMF.mem_support_iff,not_not] at aa
    simp [aa]
  _=ENNReal.ofReal C:=by rw [ENNReal.tsum_mul_right,μ.tsum_coe,one_mul]
end Cslib.Quantum.QROM
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM Finset MeasuredPrefix
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
 [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [DecidableEq K] [DecidableEq CT]
 [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
 [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt]
theorem buH (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (an : ℕ)
    (ar : ∀ af, (A.prog af).count .g ≤ an) (pk : PK) (c : CT) (ab : Salt) (al : K)
    (θ : JointInput JointPrefix M Salt → R) (h : Ciphertext CT Salt → K)
    (j : RejectionInput RejectPrefix Sigma CT Salt → K) (g : JointInput JointPrefix M Salt → K × R)
    (ah : ℝ) (aw : ∀ m, (ProbComp.eval S.sampleMsg m).toReal ≤ ah) (ax : 0 ≤ ah) :
    (((ProbComp.eval S.sampleMsg).bind fun aa =>
      bitOf (S.bFind A pk c ab al θ h j g (S.wh pk aa ab))) true).toReal ≤
      4 * an * ah := by
  set af : KEM.Challenge PK (Ciphertext CT Salt) K := ⟨pk, ⟨c, ab⟩, al⟩ with aA
  set ag := combine (S.bG pk θ h g) j with ay
  set svc := bService (JointPrefix := JointPrefix) (M := M) (RejectPrefix := RejectPrefix)
    (Sigma := Sigma) (R := R) h ⟨c, ab⟩ with aB
  set aj := (A.prog af).toPrefixOnly svc .g foStep ag with ao
  have au : ∀ aa, ∀ x ∈ S.wh pk aa ab, tagOf x = .g := by
    intro aa x aq
    simp only [wh, mem_singleton] at aq
    subst aq; rfl
  have av : ∀ aa, S.bFind A pk c ab al θ h j g (S.wh pk aa ab) =
      aj.findProbSC foStep (A.init af) ag (S.wh pk aa ab) := by
    intro aa
    rw [ao, QAttack.aqU svc .g foStep ag ag (fun _ _ => rfl) _ (au aa)]
    rfl
  rw [Rk]
  simp only [av]
  rw [sum_congr rfl fun aa _ => by
    rw [CV _ (aaA foStep (A.norm_init af) aj ag _).1
      (aaA foStep (A.norm_init af) aj ag _).2]]
  refine O2H.KD M (ProbComp.eval S.sampleMsg) foStep
    (A.init af) (A.norm_init af) aj ag (fun aa => S.wh pk aa ab) ah ?_ an ?_
  · intro x
    rcases x with y | i
    · calc
        _ ≤ ∑ m, (ProbComp.eval S.sampleMsg m).toReal * (if y.message = m then 1 else 0) := by
          refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases ak : y.message = m
          · simp only [ak, ↓reduceIte]
            exact ite_le_one le_rfl zero_le_one
          · have ai : Sum.inl y ∉ S.wh pk m ab := by
              intro ai
              simp only [wh, mem_singleton, Sum.inl.injEq] at ai
              exact ak (by rw [ai]; rfl)
            simp only [ak, ai, ↓reduceIte, le_refl]
        _ ≤ ah := by
          simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
          exact aw _
    · have : ∀ m, Sum.inr i ∉ S.wh pk m ab := by simp [wh]
      simp only [this, ↓reduceIte, mul_zero, sum_const_zero]
      exact ax
  · rw [ao, QAttack.yc]
    exact ar af
theorem ajO:S.Wk:=by
 intro A ag aq ao ai _ ab af
 have aj:0≤ab:=by
  obtain ⟨m,-⟩:=(ProbComp.eval S.sampleMsg).support_nonempty
  exact le_trans ENNReal.toReal_nonneg (af m)
 have aa:0≤4*(ag:ℝ)*ab:=by positivity
 unfold Jw bDraw
 refine z7 _ _ _ _ aa fun al _=>?_
 rw [PMF.bind_comm (ProbComp.eval S.sampleMsg) (ProbComp.eval S.sampleMsg)]
 refine z7 _ _ _ _ aa fun an _=>?_
 simp only [PMF.bind_comm (ProbComp.eval S.sampleMsg)]
 refine z7 _ _ _ _ aa fun ay _=>?_
 refine z7 _ _ _ _ aa fun ar _=>?_
 refine z7 _ _ _ _ aa fun ak _=>?_
 refine z7 _ _ _ _ aa fun au _=>?_
 refine z7 _ _ _ _ aa fun aw _=>?_
 refine z7 _ _ _ _ aa fun ax _=>?_
 refine z7 _ _ _ _ aa fun av _=>?_
 exact S.buH A ag (fun ah=>(ai ah).1) _ _ _ _ _ _ _ _ ab af aj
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
variable {ι D V W:Type} [Fintype ι] [Fintype V] [Fintype W]
@[expose] def serviceReads {B} [Fintype B]:MeasuredPrefix ι D V W B→ℕ
 | .start=>0
 | .localGate (history:=_) p _=>p.serviceReads
 | .coherent (history:=_) p _ _=>p.serviceReads
 | .measure (history:=_) (labels:=_) (eqLabel:=_) p _=>p.serviceReads
 | .service (history:=_) (labels:=_) (eqLabel:=_) p _ K _=>p.serviceReads+K
end MeasuredPrefix
namespace Zhandry
section
variable {ι α Ω:Type} [Fintype ι] [Fintype α] [Fintype Ω] [DecidableEq α]
@[expose] noncomputable def yd (ι α:Type) [Fintype ι] [Fintype α] [DecidableEq ι]
 [Nonempty α]:PMF (ι→α):=
 Probability.PMF.uniformOfFintype (ι→α)
@[expose] noncomputable def Bs (ab:PMF Ω) (aa:Ω→ι→α) (f:(ι→α)→ℝ):ℝ:=
 ∑ω,(ab ω).toReal*f (aa ω)
end
@[expose] def bMh (ι V W α Ω:Type) [Fintype ι] [Fintype V] [Fintype W] [Fintype α]
 [Fintype Ω] [DecidableEq ι] [DecidableEq α] [Nonempty α]:Prop:=
 ∀(af:PMF Ω) (ab:Ω→ι→α) (q:ℕ),KWiseUniform af ab (2*q)→
  ∀(step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
   (U:ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ψ:ValueState ι V W)
   (T:ℕ),T≤q→ ∀aa:Finset (ι×V×W),
   Bs af ab (fun H=>measureProb (runValue step U ψ H T) aa)=
    Bs (yd ι α) id (fun H=>measureProb (runValue step U ψ H T) aa)
@[expose] def ar0 (ι V W α Ω:Type) [Fintype ι] [Fintype V] [Fintype W] [Fintype α]
 [Fintype Ω] [DecidableEq ι] [DecidableEq α] [Nonempty α]:Prop:=
 ∀(af:PMF Ω) (ab:Ω→ι→α) (k:ℕ),KWiseUniform af ab k→
  ∀(step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ:ValueState ι V W)
   {B:Type} [Fintype B] (p:MeasuredPrefix ι α V W B),
   2*p.queryCount+p.serviceReads≤k→ ∀aa:Finset (B×(ι×V×W)),
   Bs af ab (fun H=>p.acceptProb step ψ H aa)=
    Bs (yd ι α) id (fun H=>p.acceptProb step ψ H aa)
@[expose] def arX (ι F:Type) [Fintype ι] [Field F] [Fintype F] [DecidableEq F]:
 Prop:=
 ∀(k:ℕ) (aa:ι↪F),
  KWiseUniform (Probability.PMF.uniformOfFintype (Fin k→F)) (polyEval k aa) k
@[expose] def arY (ι β α Ω:Type) [Fintype ι] [Fintype β] [Fintype α]
 [Fintype Ω] [DecidableEq β] [DecidableEq α]:Prop:=
 ∀(ab:PMF Ω) (aa:Ω→ι→β) (k:ℕ),KWiseUniform ab aa k→
  ∀r:β→α,(∀a,(univ.filter fun b=>r b=a).card*Fintype.card α=Fintype.card β)→
   KWiseUniform ab (fun ω i=>r (aa ω i)) k
section
variable {ι α:Type} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
@[expose] def f_ (S:Finset ι) (g:ι→α) (H:ι→α):ℂ:=
 if∀i∈S,H i=g i then 1 else 0
variable (ι α) in
@[expose] noncomputable def ff (d:ℕ):Submodule ℂ ((ι→α)→ℂ):=
 Submodule.span ℂ {f| ∃S:Finset ι,S.card≤d∧ ∃g,f=f_ S g}
theorem KU {S:Finset ι} {d:ℕ} (h:S.card≤d) (g:ι→α):
 f_ S g∈ff ι α d:=
 Submodule.subset_span ⟨S,h,g,rfl⟩
theorem Hu {d e:ℕ} (h:d≤e):ff ι α d≤ff ι α e:=
 Submodule.span_mono fun _ ⟨S,aa,g,ab⟩=>⟨S,aa.trans h,g,ab⟩
theorem ar3 (S ag : Finset ι) (g ah : ι → α) :
    f_ S g * f_ ag ah ∈ ff ι α (S.card + ag.card) := by
  by_cases ak : ∀ i ∈ S, i ∈ ag → g i = ah i
  · have al : f_ S g * f_ ag ah =
        f_ (S ∪ ag) (fun i => if i ∈ S then g i else ah i) := by
      funext H
      simp only [Pi.mul_apply, f_]
      by_cases ab : ∀ i ∈ S, H i = g i <;> by_cases ai : ∀ i ∈ ag, H i = ah i
      · rw [ite_eq_left ab, ite_eq_left ai, ite_eq_left, mul_one]
        intro i aa
        by_cases af : i ∈ S
        · simp [af, ab i af]
        · simp [af, ai i ((Finset.mem_union.mp aa).resolve_left af)]
      · rw [ite_eq_left ab, ite_eq_right ai, mul_zero, ite_eq_right]
        intro aj
        apply ai
        intro i aa
        have := aj i (Finset.mem_union_right _ aa)
        by_cases af : i ∈ S
        · rw [this, ite_eq_left af]
          exact ak i af aa
        · rwa [ite_eq_right af] at this
      · rw [ite_eq_right ab, zero_mul, ite_eq_right]
        intro aj
        apply ab
        intro i aa
        simpa [aa] using aj i (Finset.mem_union_left _ aa)
      · rw [ite_eq_right ab, zero_mul, ite_eq_right]
        intro aj
        apply ab
        intro i aa
        simpa [aa] using aj i (Finset.mem_union_left _ aa)
    rw [al]
    exact KU (Finset.card_union_le _ _) _
  · have al : f_ S g * f_ ag ah = 0 := by
      funext H
      simp only [Pi.mul_apply, Pi.zero_apply, f_]
      push Not at ak
      obtain ⟨i, aa, an, ao⟩ := ak
      by_cases ab : ∀ i ∈ S, H i = g i
      · rw [ite_eq_left ab, ite_eq_right, mul_zero]
        intro ai
        exact ao ((ab i aa).symm.trans (ai i an))
      · rw [ite_eq_right ab, zero_mul]
    rw [al]
    exact Submodule.zero_mem _
theorem Br {d e:ℕ} {f aa:(ι→α)→ℂ} (ai:f∈ff ι α d)
 (aj:aa∈ff ι α e):f*aa∈ff ι α (d+e):=by
 have ak:ff ι α d*ff ι α e≤ff ι α (d+e):=by
  rw [ff,ff,Submodule.span_mul_span,Submodule.span_le]
  rintro _ ⟨f,⟨S,ag,g,rfl⟩,aa,⟨ab,ah,af,rfl⟩,rfl⟩
  exact Hu (add_le_add ag ah) (ar3 S ab g af)
 exact ak (Submodule.mul_mem_mul ai aj)
theorem aa0 {d:ℕ} {f:(ι→α)→ℂ} (aa:f∈ff ι α d):
 star f∈ff ι α d:=by
 induction aa using Submodule.span_induction with
 |mem f aa=>
  obtain ⟨S,af,g,rfl⟩:=aa
  have ag:star (f_ S g)=f_ S g:=by
   funext H
   simp only [Pi.star_apply,f_]
   split_ifs<;>simp
  rw [ag]
  exact KU af g
 |zero=>simp
 |add f ah _ _ h ab=>
  rw [star_add]
  exact Submodule.add_mem _ h ab
 |smul c f _ h=>
  rw [star_smul]
  exact Submodule.smul_mem _ _ h
variable [Nonempty α]
theorem Ht (c : ℂ) (d : ℕ) : (fun _ => c : (ι → α) → ℂ) ∈ ff ι α d := by
 have aa : (fun _ => c : (ι → α) → ℂ) = c • f_ ∅ (fun _ => Classical.arbitrary α) := by
  funext H
  simp [f_]
 rw [aa]
 exact Submodule.smul_mem _ _ (KU (by simp) _)
theorem Rn (i:ι) (c:α→ℂ):
 (fun H:ι→α=>c (H i))∈ff ι α 1:=by
 have aa:(fun H:ι→α=>c (H i))= ∑a,c a•f_ {i} (fun _=>a):=by
  funext H
  simp [f_,Finset.sum_apply]
 rw [aa]
 exact Submodule.sum_mem _ fun a _=>Submodule.smul_mem _ _ (KU (by simp) _)
theorem ase (S:Finset ι) (c:ι→α→ℂ):
 (fun H:ι→α=> ∏i∈S,c i (H i))∈ff ι α S.card:=by
 induction S using Finset.induction_on with
 |empty=>simpa using Ht (ι:=ι) (α:=α) 1 0
 |insert a S aa af=>
  have ab:(fun H:ι→α=> ∏i∈insert a S,c i (H i))=
   (fun H:ι→α=>c a (H a))*fun H=> ∏i∈S,c i (H i):=by
   funext H
   simp [Finset.prod_insert aa]
  rw [ab,Finset.card_insert_of_notMem aa,add_comm]
  exact Br (Rn a (c a)) af
end
section
variable {ι α Ω:Type} [Fintype ι] [Fintype α] [Fintype Ω] [DecidableEq ι] [DecidableEq α]
@[expose] noncomputable def mN (ab:PMF Ω) (aa:Ω→ι→α) (f:(ι→α)→ℂ):ℂ:=
 ∑ω,((ab ω).toReal:ℂ)*f (aa ω)
theorem KV (aa:PMF Ω): ∑ω,(aa ω).toReal=1:=by
 have h:=aa.tsum_coe
 rw [tsum_fintype] at h
 rw [←ENNReal.toReal_sum (fun ω _=>aa.apply_ne_top ω),h,ENNReal.toReal_one]
theorem ar5 {ι:Type} [Fintype ι] [DecidableEq ι] (S:Finset ι) {p:ι→Prop}
 {aa:DecidablePred p} {ab:Decidable (∀i∈S,p i)}:
 (if∀i∈S,p i then (1:ℝ) else 0)=
  ∏i,(if i∈S then (if p i then (1:ℝ) else 0) else 1):=by
 rw [Finset.prod_ite_mem_eq,Finset.prod_boole]
 by_cases h: ∀i∈S,p i<;>simp [h]
theorem aaT (ab:PMF Ω) (aa:Ω→ι→α) (S:Finset ι) (g:ι→α):
 mN ab aa (f_ S g)=(agreeProb ab aa S g:ℂ):=by
 rw [mN,agreeProb,Complex.ofReal_sum]
 refine Finset.sum_congr rfl fun ω _=>?_
 simp only [f_]
 by_cases h: ∀i∈S,aa ω i=g i
 ·rw [ite_eq_left h,ite_eq_left h]
  simp
 ·rw [ite_eq_right h,ite_eq_right h]
  simp
variable [Nonempty α]
theorem aa1 (f:ι→α→ℝ):
 ∑H:ι→α,((yd ι α) H).toReal* ∏i,f i (H i)=
  ∏i,((Fintype.card α:ℝ)⁻¹ * ∑a,f i a):=by
 have aa: ∀H:ι→α,((yd ι α) H).toReal= ∏_i:ι,(Fintype.card α:ℝ)⁻¹ :=by
  intro H
  simp [yd,Probability.PMF.uniformOfFintype_apply,ENNReal.toReal_inv,
   Finset.prod_const]
 simp_rw [aa,←Finset.prod_mul_distrib,Finset.mul_sum]
 rw [Finset.prod_univ_sum]
 simp
theorem ar7 (k:ℕ):
 KWiseUniform (yd ι α) id k:=by
 intro S _ g
 have ab:(Fintype.card α:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
 rw [agreeProb]
 simp only [id]
 simp_rw [ar5 S]
 rw [aa1 (fun i a=>if i∈S then (if a=g i then (1:ℝ) else 0) else 1)]
 have af: ∀i,((Fintype.card α:ℝ)⁻¹ *
  ∑a,(if i∈S then (if a=g i then (1:ℝ) else 0) else 1))=
  if i∈S then (Fintype.card α:ℝ)⁻¹else 1:=by
  intro i
  by_cases aa:i∈S
  ·simp [aa]
  ·simp [aa,ab]
 simp_rw [af]
 rw [Finset.prod_ite_mem_eq,Finset.prod_const]
theorem aaS (ab:PMF Ω) (aa:Ω→ι→α) (f af:(ι→α)→ℂ):
 mN ab aa (f+af)=mN ab aa f+mN ab aa af:=by
 simp [mN,mul_add,Finset.sum_add_distrib]
theorem aaV (ab:PMF Ω) (aa:Ω→ι→α) (c:ℂ) (f:(ι→α)→ℂ):
 mN ab aa (c•f)=c*mN ab aa f:=by
 simp [mN,Finset.mul_sum,mul_left_comm]
theorem aaU {ag:PMF Ω} {ab:Ω→ι→α} {k:ℕ}
 (ai:KWiseUniform ag ab k) {f:(ι→α)→ℂ} (aa:f∈ff ι α k):
 mN ag ab f=mN (yd ι α) id f:=by
 induction aa using Submodule.span_induction with
 |mem f aa=>
  obtain ⟨S,af,g,rfl⟩:=aa
  rw [aaT,aaT,ai S af g,ar7 k S af g]
 |zero=>simp [mN]
 |add f aj _ _ h ah=>rw [aaS,aaS,h,ah]
 |smul c f _ h=>rw [aaV,aaV,h]
theorem asj {ab:PMF Ω} {aa:Ω→ι→α} {k:ℕ}
 (ag:KWiseUniform ab aa k) (f:(ι→α)→ℝ)
 (af:(fun H=>(f H:ℂ))∈ff ι α k):
 Bs ab aa f=Bs (yd ι α) id f:=by
 have h:=aaU ag af
 simp only [mN,Bs,id] at h⊢
 exact_mod_cast h
end
section
variable {ι α:Type} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
theorem aaW {X Y:Type} [Fintype X] [DecidableEq X] {F:Type} [FunLike F
 (EuclideanSpace ℂ X) (EuclideanSpace ℂ Y)] [LinearMapClass F ℂ (EuclideanSpace ℂ X)
 (EuclideanSpace ℂ Y)] (L:F) (φ:EuclideanSpace ℂ X) (y:Y):
 (L φ).ofLp y= ∑x,φ.ofLp x*(L (EuclideanSpace.single x 1)).ofLp y:=by
 conv_lhs=>rw [←(EuclideanSpace.basisFun X ℂ).sum_repr φ]
 simp [map_sum,map_smul,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr]
@[expose] def vm {X:Type} (d:ℕ) (φ:(ι→α)→EuclideanSpace ℂ X):Prop:=
 ∀x,(fun H=>(φ H).ofLp x)∈ff ι α d
theorem vm.aaP {X:Type} {d e:ℕ} {φ:(ι→α)→EuclideanSpace ℂ X}
 (h:vm d φ) (aa:d≤e):vm e φ:=
 fun x=>Hu aa (h x)
theorem vm.Bp {X Y:Type} [Fintype X] [DecidableEq X] {d:ℕ}
 {φ:(ι→α)→EuclideanSpace ℂ X} (h:vm d φ) {F:Type}
 [FunLike F (EuclideanSpace ℂ X) (EuclideanSpace ℂ Y)]
 [LinearMapClass F ℂ (EuclideanSpace ℂ X) (EuclideanSpace ℂ Y)] (L:F):
 vm d (fun H=>L (φ H)):=by
 intro y
 have aa:(fun H=>(L (φ H)).ofLp y)=
  ∑x,(L (EuclideanSpace.single x 1)).ofLp y•(fun H=>(φ H).ofLp x):=by
  funext H
  rw [aaW]
  simp [Finset.sum_apply,mul_comm]
 rw [aa]
 exact Submodule.sum_mem _ fun x _=>Submodule.smul_mem _ _ (h x)
variable [Nonempty α]
theorem vm.aaO {X:Type} (ψ:EuclideanSpace ℂ X) (d:ℕ):
 vm (ι:=ι) (α:=α) d (fun _=>ψ):=
 fun _=>Ht _ _
theorem vm.aaQ {V W:Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
 {d:ℕ}
 {φ:(ι→α)→ValueState ι V W} (h:vm d φ)
 (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)):
 vm (d+1) (fun H=>valueOracle step H (φ H)):=by
 rintro ⟨i,v,w⟩
 have ab:(fun H=>(valueOracle step H (φ H)).ofLp (i,v,w))=
  ∑aa,(fun H=>(φ H).ofLp (i,aa,w))*
   (fun H:ι→α=>(step (H i) (EuclideanSpace.single aa 1)).ofLp v):=by
  funext H
  rw [valueOracle_apply,aaW (step (H i))]
  simp [Finset.sum_apply]
 rw [ab]
 exact Submodule.sum_mem _ fun aa _=>Br (h _)
  (Rn i fun a=>(step a (EuclideanSpace.single aa 1)).ofLp v)
theorem aaX (z:ℂ):((‖z‖ ^2:ℝ):ℂ)=z*star z:=by
 rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
end
section
variable {ι α:Type} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] [Nonempty α]
theorem ar4 {R:Type} [DecidableEq R]
 {aa:OracleComp (fun _:ι=>α) R} {K:ℕ} (h:aa.IsQueryBounded K) (r:R):
 (fun H:ι→α=>if OracleComp.evalPure H aa=r then (1:ℂ) else 0)∈
  ff ι α K:=by
 induction h with
 |pure a n=>
  simp only [OracleComp.evalPure_pure]
  exact Ht (ι:=ι) (α:=α) (if a=r then (1:ℂ) else 0) n
 |liftBind q cont n ah ag=>
  have af:(fun H:ι→α=>
   if OracleComp.evalPure H (OracleComp.query q>>=cont)=r then (1:ℂ) else 0)=
   ∑a,(fun H:ι→α=>if H q=a then (1:ℂ) else 0)*
    (fun H=>if OracleComp.evalPure H (cont a)=r then (1:ℂ) else 0):=by
   funext H
   simp only [OracleComp.evalPure_bind,OracleComp.evalPure_query,Finset.sum_apply,
    Pi.mul_apply]
   rw [Finset.sum_eq_single (H q) (fun b _ ab=>by simp [Ne.symm ab]) (by simp)]
   simp
  rw [af,show n+1=1+n from add_comm _ _]
  exact Submodule.sum_mem _ fun a _=>
   Br (Rn q (fun b=>if b=a then (1:ℂ) else 0)) (ag a)
variable {V W:Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
theorem asc (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (ψ:ValueState ι V W) {B:Type} [Fintype B] (p:MeasuredPrefix ι α V W B):
 ∀b,∃e:(ι→α)→ℂ,∃Φ:(ι→α)→ValueState ι V W,
  e∈ff ι α p.serviceReads∧(∀H,e H=0∨e H=1)∧
   vm p.queryCount Φ∧ ∀H,p.state step ψ H b=e H•Φ H:=by
 induction p with
 |start=>
  intro b
  exact ⟨fun _=>1,fun _=>ψ,Ht 1 0,fun _=>Or.inr rfl,
   vm.aaO ψ 0,fun H=>by simp [MeasuredPrefix.state]⟩
 |localGate p g ah=>
  intro b
  obtain ⟨e,Φ,ab,af,aa,ag⟩:=ah b
  refine ⟨e,fun H=>g b (Φ H),ab,af,aa.Bp (g b),fun H=>?_⟩
  simp only [MeasuredPrefix.state,ag,map_smul]
 |coherent p ak al ah=>
  intro b
  obtain ⟨e,Φ,ab,af,aa,ag⟩:=ah b
  refine ⟨e,fun H=>al b (if ak b then valueOracle step H (Φ H) else Φ H),ab,af,
   ?_,fun H=>?_⟩
  ·simp only [MeasuredPrefix.queryCount]
   cases aj:ak b
   ·simpa [aj] using (aa.aaP (Nat.le_succ _)).Bp (al b)
   ·simpa [aj] using (aa.aaQ step).Bp (al b)
  ·cases aj:ak b<;>simp [MeasuredPrefix.state,aj,ag,map_smul]
 |measure p ao ah=>
  rintro ⟨b,m⟩
  obtain ⟨e,Φ,ab,af,aa,ag⟩:=ah b
  refine ⟨e,fun H=>projOutcomes (fun x=>ao b x=m) (Φ H),ab,af,
   aa.Bp (projOutcomes (fun x=>ao b x=m)),fun H=>?_⟩
  simp only [MeasuredPrefix.state,ag,map_smul]
 |service p an K aq ah=>
  rintro ⟨b,r⟩
  obtain ⟨e,Φ,ab,af,aa,ag⟩:=ah b
  refine ⟨e*fun H=>if OracleComp.evalPure H (an b)=r then (1:ℂ) else 0,Φ,
   Br ab (ar4 (aq b) r),fun H=>?_,aa,fun H=>?_⟩
  ·by_cases ai:OracleComp.evalPure H (an b)=r
   ·simpa [ai] using af H
   ·simp [ai]
  ·by_cases ai:OracleComp.evalPure H (an b)=r
   ·simp [MeasuredPrefix.state,ai,ag]
   ·simp [MeasuredPrefix.state,ai]
theorem ar2 (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (ψ:ValueState ι V W) {B:Type} [Fintype B] (p:MeasuredPrefix ι α V W B)
 (aa:Finset (B×(ι×V×W))):
 (fun H=>(p.acceptProb step ψ H aa:ℂ))∈
  ff ι α (2*p.queryCount+p.serviceReads):=by
 have ah:(fun H=>(p.acceptProb step ψ H aa:ℂ))=
  ∑y∈aa,fun H=>((‖(p.state step ψ H y.1).ofLp y.2‖ ^2:ℝ):ℂ):=by
  funext H
  simp only [MeasuredPrefix.acceptProb,measureProb,Complex.ofReal_sum,Finset.sum_apply]
  rfl
 rw [ah]
 refine Submodule.sum_mem _ fun ⟨b,x⟩ _=>?_
 obtain ⟨e,Φ,af,ag,ab,aj⟩:=asc step ψ p b
 have ai:(fun H=>((‖(p.state step ψ H b).ofLp x‖ ^2:ℝ):ℂ))=
  e*((fun H=>(Φ H).ofLp x)*star (fun H=>(Φ H).ofLp x)):=by
  funext H
  simp only [Pi.mul_apply,Pi.star_apply,aj H,aaX]
  rcases ag H with ak|al<;>simp [*]
 rw [ai]
 exact Hu (by omega) (Br af (Br (ab x) (aa0 (ab x))))
end
theorem asl (ι V W α Ω:Type) [Fintype ι] [Fintype V] [Fintype W] [Fintype α]
 [Fintype Ω] [DecidableEq ι] [DecidableEq α] [Nonempty α]:ar0 ι V W α Ω:=by
 classical
 intro ah ag k ab step ψ B _ p af aa
 exact asj ab _ (Hu af (ar2 step ψ p aa))
section
theorem ar6 {ι α Ω:Type} [Finite ι] [Fintype α] [Fintype Ω]
 [DecidableEq α] [AddCommGroup Ω] [AddCommGroup α] [Nonempty Ω] (ab:Ω→ι→α)
 (ag: ∀ω ak i,ab (ω-ak) i=ab ω i-ab ak i) (k:ℕ)
 (aw: ∀S:Finset ι,S.card≤k→ ∀g:ι→α,∃ω,∀i∈S,ab ω i=g i):
 KWiseUniform (Probability.PMF.uniformOfFintype Ω) ab k:=by
 have:=Fintype.ofFinite ι
 classical
 intro S an g
 set μ:=Probability.PMF.uniformOfFintype Ω with ax
 have ai: ∀af,agreeProb μ ab S af=agreeProb μ ab S 0:=by
  intro af
  obtain ⟨ay,aj⟩:=aw S an af
  simp only [agreeProb]
  refine Fintype.sum_equiv (Equiv.subRight ay) _ _ fun ω=>?_
  simp only [ax,Probability.PMF.uniformOfFintype_apply,Equiv.subRight_apply,Pi.zero_apply]
  congr 1
  by_cases h: ∀i∈S,ab ω i=af i
  ·rw [ite_eq_left h,ite_eq_left]
   intro i aa
   rw [ag,h i aa,aj i aa,sub_self]
  ·rw [ite_eq_right h,ite_eq_right]
   intro al
   apply h
   intro i aa
   have:=al i aa
   rw [ag,sub_eq_zero] at this
   rw [this,aj i aa]
 let G:Finset (ι→α):=Fintype.piFinset fun i=>if i∈S then univ else {0}
 have av: ∑af∈G,agreeProb μ ab S af=1:=by
  simp only [agreeProb]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun ω _=>?_).trans (KV μ)
  rw [←Finset.mul_sum,Finset.sum_eq_single (fun i=>if i∈S then ab ω i else 0)]
  ·rw [ite_eq_left (fun i aa=>by simp [aa]),mul_one]
  ·intro af aq au
   rw [ite_eq_right]
   intro ao
   apply au
   funext i
   by_cases aa:i∈S
   ·simp [aa,ao i aa]
   ·have:=Fintype.mem_piFinset.mp aq i
    simp only [aa,ite_false,Finset.mem_singleton] at this
    simp [aa,this]
  ·intro ar
   exact absurd (Fintype.mem_piFinset.mpr fun i=>by by_cases aa:i∈S<;>simp [aa]) ar
 have hG:(G.card:ℝ)=(Fintype.card α:ℝ)^S.card:=by
  rw [show G.card= ∏i,(if i∈S then Fintype.card α else 1) from by
   simp only [G,Fintype.card_piFinset]
   exact Finset.prod_congr rfl fun i _=>by split_ifs<;>simp]
  push_cast
  rw [Finset.prod_ite_mem_eq,Finset.prod_const]
 have ah: ∑af∈G,agreeProb μ ab S af=G.card*agreeProb μ ab S 0:=by
  simp_rw [ai]
  simp
 have aA:(Fintype.card α:ℝ)≠0:=by
  have:Nonempty α:=⟨0⟩
  exact_mod_cast Fintype.card_ne_zero
 rw [ai,inv_pow]
 rw [av,hG] at ah
 field_simp
 linarith [ah]
theorem asb (ι F:Type) [Fintype ι] [Field F] [Fintype F] [DecidableEq F]:
 arX ι F:=by
 classical
 intro k aa
 refine ar6 (polyEval k aa) (fun c an i=>?_) k ?_
 ·simp [polyEval,sub_mul,Finset.sum_sub_distrib]
 ·intro S ab g
  rcases Finset.eq_empty_or_nonempty S with rfl|al
  ·exact ⟨0,by simp⟩
  have af:Set.InjOn aa S:=fun a _ b _ h=>aa.injective h
  set P:=Lagrange.interpolate S aa g with ag
  have aj:0<k:=lt_of_lt_of_le (Finset.card_pos.mpr al) ab
  have ah:P.degree<k:=lt_of_lt_of_le (Lagrange.degree_interpolate_lt (r:=g) af)
   (by exact_mod_cast ab)
  have ak:P.natDegree<k:=by
   by_cases hP:P=0
   ·rw [hP,Polynomial.natDegree_zero]
    exact aj
   ·exact (Polynomial.natDegree_lt_iff_degree_lt hP).mpr ah
  refine ⟨fun j=>P.coeff j,fun i ai=>?_⟩
  simp only [polyEval]
  rw [Fin.sum_univ_eq_sum_range (fun j=>P.coeff j*aa i^j) k,
   ←Polynomial.eval_eq_sum_range' ak,ag,
   Lagrange.eval_interpolate_at_node (r:=g) af ai]
theorem ash (ι β α Ω:Type) [Fintype ι] [Fintype β] [Fintype α]
 [Fintype Ω] [DecidableEq β] [DecidableEq α]:arY ι β α Ω:=by
 classical
 intro ab aa k an r au S aj g
 rcases Finset.eq_empty_or_nonempty S with rfl|⟨ag,ay⟩
 ·simp [agreeProb,KV]
 obtain ⟨ah,-⟩:=ab.support_nonempty
 have:Nonempty β:=⟨aa ah ag⟩
 have:Nonempty α:=⟨r (aa ah ag)⟩
 let c:ι→β→ℝ:=fun i b=>if r b=g i then 1 else 0
 let F:(ι→β)→ℂ:=fun H=>((∏i∈S,c i (H i):ℝ):ℂ)
 have aq:F∈ff ι β S.card:=by
  have h:=ase (α:=β) S (fun i b=>(c i b:ℂ))
  convert h using 2 with H
  simp [F]
 have ak:=aaU an (Hu aj aq)
 have ao:(agreeProb ab (fun ω i=>r (aa ω i)) S g:ℂ)=mN ab aa F:=by
  rw [agreeProb,mN,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ω _=>?_
  simp only [F,c]
  rw [Finset.prod_boole]
  by_cases h: ∀i∈S,r (aa ω i)=g i
  ·rw [ite_eq_left h]
   simp
  ·rw [ite_eq_right h]
   simp
 have ax:(Fintype.card β:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
 have aw:mN (yd ι β) id F=(((Fintype.card α:ℝ)⁻¹ ^S.card:ℝ):ℂ):=by
  have ar: ∀H:ι→β,(∏i∈S,c i (H i))=
   ∏i,(if i∈S then c i (H i) else 1):=fun H=>(Finset.prod_ite_mem_eq _ _).symm
  have av:(∑H:ι→β,((yd ι β) H).toReal* ∏i∈S,c i (H i))=
   (Fintype.card α:ℝ)⁻¹ ^S.card:=by
   simp_rw [ar]
   rw [aa1 (fun i b=>if i∈S then c i b else 1)]
   have al: ∀i,((Fintype.card β:ℝ)⁻¹ * ∑b,(if i∈S then c i b else 1))=
    if i∈S then (Fintype.card α:ℝ)⁻¹else 1:=by
    intro i
    by_cases af:i∈S
    ·simp only [af,ite_true,c]
     rw [Finset.sum_boole]
     have ai:((univ.filter fun b=>r b=g i).card:ℝ)*Fintype.card α=
      Fintype.card β:=by exact_mod_cast au (g i)
     have aA:(Fintype.card α:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
     field_simp
     linarith [ai]
    ·simp [af,ax]
   simp_rw [al]
   rw [Finset.prod_ite_mem_eq,Finset.prod_const]
  rw [←av,mN,Complex.ofReal_sum]
  simp [F]
 exact_mod_cast ao.trans (ak.trans aw)
end
theorem asn {Seed ι D:Type} [Fintype Seed] [Fintype ι] [DecidableEq ι] [Fintype D]
 [DecidableEq D] [Nonempty D] (ab:PMF Seed) (af:Seed→ι→D) (k:ℕ)
 (ag:KWiseUniform ab af k) (V W:Type) [Fintype V] [Fintype W]
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ:ValueState ι V W)
 {B:Type} [Fintype B] (p:MeasuredPrefix ι D V W B)
 (ah:2*p.queryCount+p.serviceReads≤k) (aa:Finset (B×(ι×V×W))):
 ∑s,(ab s).toReal*p.acceptProb step ψ (af s) aa=
  ∑H:ι→D,(Fintype.card (ι→D):ℝ)⁻¹ *p.acceptProb step ψ H aa:=by
 have h:=asl ι V W D Seed ab af k ag step ψ p ah aa
 simp only [Bs,id] at h
 rw [h]
 refine Finset.sum_congr rfl fun H _=>?_
 simp [yd,Probability.PMF.uniformOfFintype_apply,ENNReal.toReal_inv]
end Zhandry
end Cslib.Quantum
end
end
section
public section
namespace Cslib.Quantum.QROM
open Finset Zhandry
theorem arB {ι D V W:Type} [Fintype ι] [Fintype V] [Fintype W] {B:Type}
 [Fintype B] (p:MeasuredPrefix ι D V W B):
 p.queryCount+p.serviceReads=p.readCount:=by
 induction p with
 |start=>rfl
 |localGate p _ aa=>exact aa
 |coherent p _ _ aa=>
  simp only [MeasuredPrefix.queryCount,MeasuredPrefix.serviceReads,MeasuredPrefix.readCount]
  omega
 |measure p _ aa=>exact aa
 |service p _ K _ aa=>
  simp only [MeasuredPrefix.queryCount,MeasuredPrefix.serviceReads,MeasuredPrefix.readCount]
  omega
theorem arC {Seed ι D:Type} [Fintype Seed] [Fintype ι] [DecidableEq ι]
 [Fintype D] [DecidableEq D] [Nonempty D] (aa:OracleSim Seed ι D) (q:ℕ)
 (h:KWiseUniform aa.dist aa.eval (2*q)):SimPerfect aa q:=by
 intro V W _ _ step ψ _ B _ p af ab
 have:=arB p
 exact asn aa.dist aa.eval (2*q) h V W step ψ p (by omega) ab
theorem arD (F:Type) [Field F] [Fintype F] {ι D:Type}
 [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] [Nonempty D] (q:ℕ) (aa:ι↪F)
 (r:F→D) (ab: ∀d,(univ.filter fun b=>r b=d).card*Fintype.card D=Fintype.card F):
 SimPerfect (polySim F (2*q) aa r) q:=by
 classical
 exact arC _ q
  (ash ι F D _ _ _ _ (asb ι F (2*q) aa) r ab)
@[expose] def fe {Seed X:Type} [Fintype Seed] [Fintype X] (ab:PMF Seed)
 (aa:Seed→X) (ν:X→ℝ) (f:X→ℝ):Prop:=
 ∑s,(ab s).toReal*f (aa s)= ∑x,ν x*f x
@[expose] noncomputable def z8 {aa ab:Type} (af:PMF aa) (ag:PMF ab):PMF (aa×ab):=
 af.bind fun a=>ag.bind fun b=>PMF.pure (a,b)
theorem aaE {aa ab:Type} (af:PMF aa) (ag:PMF ab) (s:aa×ab):
 (z8 af ag s).toReal=(af s.1).toReal*(ag s.2).toReal:=by
 obtain ⟨a,b⟩:=s
 rw [z8,Cslib.Probability.PMF.bind_pair_apply,ENNReal.toReal_mul]
theorem Ri {ag ah X₁ X₂:Type} [Fintype ag] [Fintype ah] [Fintype X₁] [Fintype X₂]
    (ab:PMF ag) (aa:ag→X₁) (ak:X₁→ℝ) (aj:PMF ah) (ai:ah→X₂) (af:X₂→ℝ)
    (f:X₁×X₂→ℝ) (al: ∀x₂,fe ab aa ak fun x₁=>f (x₁,x₂))
    (an: ∀x₁,fe aj ai af fun x₂=>f (x₁,x₂)):
    fe (z8 ab aj) (fun s=>(aa s.1,ai s.2)) (fun x=>ak x.1*af x.2) f:=by
  simp only [fe] at al an⊢
  simp only [aaE,Fintype.sum_prod_type]
  calc∑a,∑b,(ab a).toReal*(aj b).toReal*f (aa a,ai b)
      = ∑a,(ab a).toReal* ∑x₂,af x₂*f (aa a,x₂):=by
        refine sum_congr rfl fun a _=>?_
        rw [←an (aa a),mul_sum]
        exact sum_congr rfl fun b _=>by ring
    _= ∑x₂,af x₂* ∑a,(ab a).toReal*f (aa a,x₂):=by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring
    _= ∑x₁,∑x₂,ak x₁*af x₂*f (x₁,x₂):=by
        simp_rw [al]
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring
@[expose] noncomputable def eE (ι D:Type) [Fintype ι] [DecidableEq ι] [Fintype D]
 (_:ι→D):ℝ:=
 (Fintype.card (ι→D):ℝ)⁻¹
@[expose] def wE {ι D:Type} [Fintype ι] [DecidableEq ι] (q:ℕ) (f:(ι→D)→ℝ):
 Prop:=
 ∃(V W:Type) (_:Fintype V) (_:Fintype W)
  (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ:ValueState ι V W),
  ‖ψ‖ =1∧ ∃(B:Type) (_:Fintype B) (p:MeasuredPrefix ι D V W B),p.readCount≤q∧
   ∃aa:Finset (B×(ι×V×W)),∀H,f H=p.acceptProb step ψ H aa
theorem Bo {Seed ι D:Type} [Fintype Seed] [Fintype ι] [DecidableEq ι]
 [Fintype D] {aa:OracleSim Seed ι D} {q:ℕ} (ai:SimPerfect aa q)
 {f:(ι→D)→ℝ} (af:wE q f):
 fe aa.dist aa.eval (eE ι D) f:=by
 obtain ⟨V,W,_,_,step,ψ,aj,B,_,p,ah,ab,ag⟩:=af
 simp only [fe,eE,ag]
 exact ai V W step ψ aj p ah ab
example {ι D:Type} [Fintype ι] [DecidableEq ι] [Fintype D] [Nonempty D] (q:ℕ):
 SimPerfect (z_ ι D) q:=
 Hq q
end Cslib.Quantum.QROM
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
@[expose] public section
namespace Cslib.Quantum.QROM.HopSim
open Finset
section
variable {N:Type} [Fintype N]
noncomputable def vi (σ:Equiv.Perm N):EuclideanSpace ℂ N≃ₗᵢ[ℂ] EuclideanSpace ℂ N:=
 LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ
@[simp] theorem bL9 (σ:Equiv.Perm N) (v:EuclideanSpace ℂ N) (y:N):
 (vi σ v).ofLp y=v.ofLp (σ.symm y):=rfl
theorem KG (σ ρ:Equiv.Perm N) (v:EuclideanSpace ℂ N):
 vi σ (vi ρ v)=vi (σ*ρ) v:=by
 ext y
 simp [Equiv.Perm.mul_def]
theorem aqI (v:EuclideanSpace ℂ N):vi 1 v=v:=by
 ext y
 rfl
end
section
variable {bOz bOA V W Q A:Type} [Fintype bOz] [Fintype bOA] [Fintype V] [Fintype W] [Fintype A]
 [DecidableEq A] [DecidableEq bOz] [DecidableEq bOA]
 {ι' V' W' Cb D D':Type} [Fintype ι'] [Fintype V'] [Fintype W'] [Fintype Cb] [DecidableEq ι']
 [DecidableEq Cb] {Nf:ℕ}
 (τ:ι'×V'×W'≃(Cb×Fin (Nf+1))×((bOz⊕bOA)×V×W)) (cb₀:Cb)
noncomputable def gD:ValueState (bOz⊕bOA) V W→ₗᵢ[ℂ] ValueState ι' V' W' where
 toFun φ:=WithLp.toLp 2 fun y=>if (τ y).1=(cb₀,0) then φ.ofLp (τ y).2 else 0
 map_add' φ ψ:=by
  ext y
  simp only [WithLp.ofLp_add,Pi.add_apply]
  split_ifs<;>simp
 map_smul' z φ:=by
  ext y
  simp only [WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
  split_ifs<;>simp
 norm_map' φ:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,←τ.symm.sum_comp]
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single ((cb₀,0):Cb×Fin (Nf+1))]
  ·simp
  ·intro c aa
   simp [aa]
theorem EM (φ:ValueState (bOz⊕bOA) V W) (y:ι'×V'×W'):
 (gD τ cb₀ φ).ofLp y=if (τ y).1=(cb₀,0) then φ.ofLp (τ y).2 else 0:=rfl
noncomputable def y3 (c:Cb×Fin (Nf+1)):
 ValueState ι' V' W'→ₗ[ℂ] ValueState (bOz⊕bOA) V W where
 toFun v:=WithLp.toLp 2 fun o=>v.ofLp (τ.symm (c,o))
 map_add' v w:=by ext o;simp
 map_smul' z v:=by ext o;simp
theorem Q8 (c:Cb×Fin (Nf+1)) (v:ValueState ι' V' W') (o:(bOz⊕bOA)×V×W):
 (y3 τ c v).ofLp o=v.ofLp (τ.symm (c,o)):=rfl
noncomputable def Hl (g:ValueState (bOz⊕bOA) V W→ₗᵢ[ℂ] ValueState (bOz⊕bOA) V W):
    ValueState ι' V' W'→ₗᵢ[ℂ] ValueState ι' V' W' where
  toFun v:=WithLp.toLp 2 fun y=>(g (y3 τ (τ y).1 v)).ofLp (τ y).2
  map_add' v w:=by ext y;simp [map_add]
  map_smul' z v:=by ext y;simp [map_smul]
  norm_map' v:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    calc∑y,‖(WithLp.toLp 2 fun y=>(g (y3 τ (τ y).1 v)).ofLp (τ y).2:
            ValueState ι' V' W').ofLp y‖ ^2
        = ∑p:(Cb×Fin (Nf+1))×((bOz⊕bOA)×V×W),
            ‖(g (y3 τ p.1 v)).ofLp p.2‖ ^2:=by
          rw [←τ.symm.sum_comp];simp
      _= ∑c:Cb×Fin (Nf+1),∑o:(bOz⊕bOA)×V×W,
            ‖(g (y3 τ c v)).ofLp o‖ ^2:=
          Fintype.sum_prod_type (fun p=> ‖(g (y3 τ p.1 v)).ofLp p.2‖ ^2)
      _= ∑c:Cb×Fin (Nf+1),∑o:(bOz⊕bOA)×V×W,
            ‖(y3 τ c v).ofLp o‖ ^2:=sum_congr rfl fun c _=>by
          rw [←EuclideanSpace.norm_sq_eq,←EuclideanSpace.norm_sq_eq,g.norm_map]
      _= ∑c:Cb×Fin (Nf+1),∑o:(bOz⊕bOA)×V×W,
            ‖v.ofLp (τ.symm (c,o))‖ ^2:=by simp only [Q8]
      _= ∑p:(Cb×Fin (Nf+1))×((bOz⊕bOA)×V×W),‖v.ofLp (τ.symm p)‖ ^2:=
          (Fintype.sum_prod_type (fun p=> ‖v.ofLp (τ.symm p)‖ ^2)).symm
      _= ∑y,‖v.ofLp y‖ ^2:=τ.symm.sum_comp fun y=> ‖v.ofLp y‖ ^2
theorem aac (g:ValueState (bOz⊕bOA) V W→ₗᵢ[ℂ] ValueState (bOz⊕bOA) V W)
 (v:ValueState ι' V' W') (y:ι'×V'×W'):
 (Hl τ g v).ofLp y=(g (y3 τ (τ y).1 v)).ofLp (τ y).2:=rfl
theorem aad (g:ValueState (bOz⊕bOA) V W→ₗᵢ[ℂ] ValueState (bOz⊕bOA) V W)
 (φ:ValueState (bOz⊕bOA) V W):Hl τ g (gD τ cb₀ φ)=gD τ cb₀ (g φ):=by
 have aa: ∀c,y3 τ c (gD τ cb₀ φ)=if c=(cb₀,0) then φ else 0:=by
  intro c
  ext o
  simp only [Q8,EM,Equiv.apply_symm_apply]
  split_ifs<;>simp
 ext y
 rw [aac,EM,aa]
 split_ifs<;>simp
theorem aaf (P:(bOz⊕bOA)×V×W→Prop) [DecidablePred P]
 (φ:ValueState (bOz⊕bOA) V W):
 projOutcomes (fun y=>P (τ y).2) (gD τ cb₀ φ)=gD τ cb₀ (projOutcomes P φ):=by
 ext y
 simp only [projOutcomes_apply,EM]
 split_ifs<;>simp
def fN (v:ValueState ι' V' W') (n:ℕ):Prop:=
 ∀y,¬(0<((τ y).1.2:ℕ)∧((τ y).1.2:ℕ)≤n)→v.ofLp y=0
theorem fN.aab (n:ℕ):fN τ (0:ValueState ι' V' W') n:=fun _ _=>rfl
theorem fN.add {u v:ValueState ι' V' W'} {n:ℕ} (ab:fN τ u n) (af:fN τ v n):
 fN τ (u+v) n:=fun y aa=>by simp [ab y aa,af y aa]
theorem fN.aaa {v : ValueState ι' V' W'} {n m : ℕ} (af : fN τ v n) (h : n ≤ m) :
 fN τ v m := fun y ag => af y fun ⟨aa, ab⟩ => ag ⟨aa, ab.trans h⟩
theorem fN.Z_ {v:ValueState ι' V' W'} {n:ℕ} (ab:fN τ v n)
 (g:ValueState (bOz⊕bOA) V W→ₗᵢ[ℂ] ValueState (bOz⊕bOA) V W):
 fN τ (HopSim.Hl τ g v) n:=by
 intro y af
 have aa:y3 τ (τ y).1 v=0:=by
  ext o
  simp only [Q8,WithLp.ofLp_zero,Pi.zero_apply]
  exact ab _ (by simpa only [Equiv.apply_symm_apply] using af)
 rw [aac,aa,map_zero]
 rfl
theorem fN.proj {v:ValueState ι' V' W'} {n:ℕ} (aa:fN τ v n)
 (P:ι'×V'×W'→Prop) [DecidablePred P]:fN τ (projOutcomes P v) n:=by
 intro y ab
 simp [projOutcomes_apply,aa y ab]
inductive iK (Cb bOz bOA V W:Type) where
 |test (aa:Cb→(bOz⊕bOA)×V×W→Bool)
 |add (a:Cb→bOz⊕bOA→V)
 |ctrl (κ:(bOz⊕bOA)×V×W→Equiv.Perm Cb)
 |query
def Q9 (aa:Cb→(bOz⊕bOA)×V×W→Bool):
 Equiv.Perm ((Cb×Fin (Nf+1))×((bOz⊕bOA)×V×W)) where
 toFun p:=((p.1.1,p.1.2+if aa p.1.1 p.2 then 1 else 0),p.2)
 invFun p:=((p.1.1,p.1.2-if aa p.1.1 p.2 then 1 else 0),p.2)
 left_inv p:=by simp
 right_inv p:=by simp
def Q5 [AddGroup V] (a:Cb→bOz⊕bOA→V):
 Equiv.Perm ((Cb×Fin (Nf+1))×((bOz⊕bOA)×V×W)) where
 toFun p:=(p.1,(p.2.1,p.2.2.1+a p.1.1 p.2.1,p.2.2.2))
 invFun p:=(p.1,(p.2.1,p.2.2.1-a p.1.1 p.2.1,p.2.2.2))
 left_inv p:=by simp
 right_inv p:=by simp
def Q6 (κ:(bOz⊕bOA)×V×W→Equiv.Perm Cb):
 Equiv.Perm ((Cb×Fin (Nf+1))×((bOz⊕bOA)×V×W)) where
 toFun p:=((κ p.2 p.1.1,p.1.2),p.2)
 invFun p:=(((κ p.2).symm p.1.1,p.1.2),p.2)
 left_inv p:=by simp
 right_inv p:=by simp
@[simp] theorem aag (aa:Cb→(bOz⊕bOA)×V×W→Bool) (c:Cb×Fin (Nf+1))
 (o:(bOz⊕bOA)×V×W):
 Q9 aa (c,o)=((c.1,c.2+if aa c.1 o then 1 else 0),o):=rfl
@[simp] theorem bL3 [AddGroup V] (a:Cb→bOz⊕bOA→V) (c:Cb×Fin (Nf+1))
 (x:bOz⊕bOA) (v:V) (w:W):Q5 a (c,(x,v,w))=(c,(x,v+a c.1 x,w)):=rfl
@[simp] theorem bL4 (κ:(bOz⊕bOA)×V×W→Equiv.Perm Cb) (c:Cb×Fin (Nf+1))
 (o:(bOz⊕bOA)×V×W):
 Q6 κ (c,o)=((κ o c.1,c.2),o):=rfl
variable [AddGroup V] (π:D'→Equiv.Perm V')
def KH (H:ι'→D'):Equiv.Perm (ι'×V'×W'):=
 Equiv.prodShear (Equiv.refl ι') fun i=>Equiv.prodCongr (π (H i)) (Equiv.refl W')
def wA (H:ι'→D'):Equiv.Perm ((Cb×Fin (Nf+1))×((bOz⊕bOA)×V×W)):=
 (τ.symm.trans (KH π H)).trans τ
def EN:iK Cb bOz bOA V W→Equiv.Perm ((Cb×Fin (Nf+1))×((bOz⊕bOA)×V×W))
 | .test p=>Q9 p
 | .add a=>Q5 a
 | .ctrl κ=>Q6 κ
 | .query=>1
def eT (H:ι'→D'):
 iK Cb bOz bOA V W→Equiv.Perm ((Cb×Fin (Nf+1))×((bOz⊕bOA)×V×W))
 | .test p=>Q9 p
 | .add a=>Q5 a
 | .ctrl κ=>Q6 κ
 | .query=>wA τ π H
def eD (H : ι' → D') :
 List (iK Cb bOz bOA V W) → Equiv.Perm ((Cb × Fin (Nf + 1)) × ((bOz ⊕ bOA) × V × W))
 | [] => 1
 | s :: l => eD H l * eT τ π H s
def iL (ρ:Equiv.Perm ((Cb×Fin (Nf+1))×((bOz⊕bOA)×V×W))):
 Equiv.Perm (ι'×V'×W'):=
 (τ.trans ρ).trans τ.symm
theorem KF (aa ab:Equiv.Perm ((Cb×Fin (Nf+1))×((bOz⊕bOA)×V×W))):
 iL τ (aa*ab)=iL τ aa*iL τ ab:=by
 ext y<;>simp [iL,Equiv.Perm.mul_apply]
theorem aqE:iL τ (1:Equiv.Perm ((Cb×Fin (Nf+1))×((bOz⊕bOA)×V×W)))=1:=by
 ext y<;>simp [iL]
theorem aqF (H:ι'→D'):iL τ (wA τ π H)=KH π H:=by
 ext y<;>simp [iL,wA]
theorem aqL (H:ι'→D') (v:ValueState ι' V' W'):
 valueOracle (permStep π) H v=vi (KH π H) v:=by
 ext ⟨i,x,w⟩
 simp [valueOracle_apply,permStep_apply,KH,Equiv.prodShear,Equiv.prodCongr]
def vg : List (iK Cb bOz bOA V W) → ℕ
 | [] => 0
 | .query :: l => vg l + 1
 | .test _ :: l => vg l
 | .add _ :: l => vg l
 | .ctrl _ :: l => vg l
def g_ : List (iK Cb bOz bOA V W) → ℕ
 | [] => 0
 | .test _ :: l => g_ l + 1
 | .query :: l => g_ l
 | .add _ :: l => g_ l
 | .ctrl _ :: l => g_ l
noncomputable def uD {B : Type} [Fintype B] (aa : B → Bool) :
 MeasuredPrefix ι' D' V' W' B → List (iK Cb bOz bOA V W) → MeasuredPrefix ι' D' V' W' B
 | p, [] => p
 | p, .query :: l => uD aa (.coherent p aa fun _ => LinearIsometry.id) l
 | p, .test q :: l => uD aa (.localGate p fun b =>
  if aa b then (vi (iL τ (EN (.test q)))).toLinearIsometry else LinearIsometry.id) l
 | p, .add a :: l => uD aa (.localGate p fun b =>
  if aa b then (vi (iL τ (EN (.add a)))).toLinearIsometry else LinearIsometry.id) l
 | p, .ctrl κ :: l => uD aa (.localGate p fun b =>
  if aa b then (vi (iL τ (EN (.ctrl κ)))).toLinearIsometry else LinearIsometry.id) l
theorem aqK {B:Type} [Fintype B] (aa:B→Bool) (af:ValueState ι' V' W')
 (H:ι'→D') (l:List (iK Cb bOz bOA V W)) (p:MeasuredPrefix ι' D' V' W' B) (b:B):
 (uD τ aa p l).state (permStep π) af H b=
  if aa b then vi (iL τ (eD τ π H l)) (p.state (permStep π) af H b)
  else p.state (permStep π) af H b:=by
 induction l generalizing p with
 |nil=>simp [uD,eD,aqE,aqI]
 |cons s l ab=>
  cases s with
  |query=>
   rw [uD,ab]
   simp only [MeasuredPrefix.state,LinearIsometry.id_apply]
   cases aa b<;>simp [eD,eT,KF,←KG,aqF,
    aqL]
  |test ag=>
   rw [uD,ab]
   simp only [MeasuredPrefix.state]
   cases aa b<;>simp [eD,eT,EN,KF,←KG]
  |add a=>
   rw [uD,ab]
   simp only [MeasuredPrefix.state]
   cases aa b<;>simp [eD,eT,EN,KF,←KG]
  |ctrl κ=>
   rw [uD,ab]
   simp only [MeasuredPrefix.state]
   cases aa b<;>simp [eD,eT,EN,KF,←KG]
theorem aqJ {B:Type} [Fintype B] (ab:B→Bool)
 (l:List (iK Cb bOz bOA V W)) (p:MeasuredPrefix ι' D' V' W' B):
 (uD τ ab p l).readCount=p.readCount+vg l:=by
 induction l generalizing p with
 |nil=>rfl
 |cons s l aa=>
  cases s with
  |query=>
   simp only [uD,aa,vg,MeasuredPrefix.readCount]
   omega
  |test _=>simp only [uD,aa,vg,MeasuredPrefix.readCount]
  |add _=>simp only [uD,aa,vg,MeasuredPrefix.readCount]
  |ctrl _=>simp only [uD,aa,vg,MeasuredPrefix.readCount]
noncomputable def g9 (af : Tag → List (iK Cb bOz bOA V W))
 (ab : Q → OracleComp (fun _ : ι' => D') A) (aa : ℕ)
 (ag : ∀ q, (ab q).IsQueryBounded aa) :
 {B : Type} → [Fintype B] → QAttack bOz bOA V W Q A B → MeasuredPrefix ι' D' V' W' B
 | _, _, .start => .start
 | _, _, .gate (instB := _) p g => .localGate (g9 af ab aa ag p) fun b => Hl τ (g b)
 | _, _, .query (instB := _) p t aj g =>
  .localGate (uD τ (fun ah => aj ah.1 && decide (ah.2 = t))
   (.measure (g9 af ab aa ag p) fun _ y => tagOf (τ y).2.1) (af t))
   fun ah => Hl τ (g ah.1)
 | _, _, .measure (instB := _) (instM := _) (decM := _) p ak =>
  .measure (g9 af ab aa ag p) fun b y => ak b (τ y).2
 | _, _, .classical (instB := _) p ai =>
  .service (g9 af ab aa ag p) (fun b => ab (ai b)) aa fun b => ag (ai b)
def h_ : {B : Type} → [Fintype B] → QAttack bOz bOA V W Q A B → ℕ
 | _, _, .start => 0
 | _, _, .gate (instB := _) p _ => h_ p
 | _, _, .query (instB := _) p _ _ _ => h_ p + 1
 | _, _, .measure (instB := _) (instM := _) (decM := _) p _ => h_ p
 | _, _, .classical (instB := _) p _ => h_ p
theorem KI (af:Tag→List (iK Cb bOz bOA V W))
 (ag:Q→OracleComp (fun _:ι'=>D') A) (ab:ℕ)
 (ah: ∀q,(ag q).IsQueryBounded ab) {B:Type} [Fintype B]
 (a:QAttack bOz bOA V W Q A B):
 (g9 τ af ag ab ah a).readCount=
  a.count .g*vg (af .g)+a.count .j*vg (af .j)+a.count .d*ab:=by
 induction a with
 |start=>simp [g9,MeasuredPrefix.readCount,QAttack.count]
 |gate p g aa=>simpa only [g9,MeasuredPrefix.readCount,QAttack.count] using aa
 |query p t aj g aa=>
  simp only [g9,MeasuredPrefix.readCount,aqJ,aa,QAttack.count]
  cases t<;>simp [Tag.kind]<;>ring
 |measure p ak aa=>simpa only [g9,MeasuredPrefix.readCount,QAttack.count] using aa
 |classical p ai aa=>
  simp only [g9,MeasuredPrefix.readCount,aa,QAttack.count]
  simp
  ring
theorem aqG (f:Fin (Nf+1)) (b:Bool) (h:(f:ℕ)<Nf):
 ((f+if b then 1 else 0:Fin (Nf+1)):ℕ)=f+if b then 1 else 0:=by
 cases b
 ·simp
 ·simp only [ite_true]
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega:1<Nf+1),
   Nat.mod_eq_of_lt (by omega)]
theorem aqD (H:ι'→D') (hq: ∀c o,(wA τ π H (c,o)).2.1=o.1)
 (l:List (iK Cb bOz bOA V W)):
 ∀c o,(eD τ π H l (c,o)).2.1=o.1:=by
 induction l with
 |nil=>intro c o;rfl
 |cons s l aa=>
  intro c o
  simp only [eD,Equiv.Perm.mul_apply]
  have h:=aa (eT τ π H s (c,o)).1 (eT τ π H s (c,o)).2
  rw [Prod.mk.eta] at h
  rw [h]
  obtain ⟨x,v,w⟩:=o
  cases s<;>simp [eT,hq]
theorem aqC (H:ι'→D') (hq: ∀c o,(wA τ π H (c,o)).1.2=c.2)
 (l:List (iK Cb bOz bOA V W)):
 ∀c o,(c.2:ℕ)+g_ l≤Nf→
  ∃d≤g_ l,((eD τ π H l (c,o)).1.2:ℕ)=c.2+d:=by
 induction l with
 |nil=>intro c o _;exact ⟨0,le_rfl,rfl⟩
 |cons s l ah=>
  intro c o af
  simp only [eD,Equiv.Perm.mul_apply]
  have h:=ah (eT τ π H s (c,o)).1 (eT τ π H s (c,o)).2
  rw [Prod.mk.eta] at h
  obtain ⟨x,v,w⟩:=o
  cases s with
  |test p=>
   simp only [g_] at af
   have ag:=aqG c.2 (p c.1 (x,v,w)) (by omega)
   obtain ⟨d,ab,aa⟩:=h (by simp only [eT,aag];rw [ag];split_ifs<;>omega)
   refine ⟨d+if p c.1 (x,v,w) then 1 else 0,?_,?_⟩
   ·simp only [g_];split_ifs<;>omega
   ·rw [aa];simp only [eT,aag];rw [ag];ring
  |add a=>
   obtain ⟨d,ab,aa⟩:=h (by simpa [eT,g_] using af)
   exact ⟨d,by simpa [g_] using ab,by simpa [eT] using aa⟩
  |ctrl κ=>
   obtain ⟨d,ab,aa⟩:=h (by simpa [eT,g_] using af)
   exact ⟨d,by simpa [g_] using ab,by simpa [eT] using aa⟩
  |query=>
   obtain ⟨d,ab,aa⟩:=h (by simpa [eT,g_,hq] using af)
   exact ⟨d,by simpa [g_] using ab,by simpa [eT,hq] using aa⟩
variable (π₀:D→Equiv.Perm V)
theorem aae (ρ:Equiv.Perm ((Cb×Fin (Nf+1))×((bOz⊕bOA)×V×W)))
 (v:ValueState ι' V' W') (y:ι'×V'×W'):
 (vi (iL τ ρ) v).ofLp y=v.ofLp (τ.symm (ρ.symm (τ y))):=by
 simp [iL]
theorem Q7 (T:bOz⊕bOA→D) (S:Finset (bOz⊕bOA)) (φ:ValueState (bOz⊕bOA) V W)
 (x:bOz⊕bOA) (v:V) (w:W):
 (valueOracle (permStep π₀) T (O2H.projNotS S φ)).ofLp (x,v,w)=
  if x∈S then 0 else φ.ofLp (x,(π₀ (T x)).symm v,w):=by
 simp only [valueOracle_apply,permStep_apply,O2H.projNotS,projOutcomes_apply]
 split_ifs<;>simp_all
theorem aqH (H:ι'→D') (T:bOz⊕bOA→D) (S:Finset (bOz⊕bOA)) (t:Tag)
 (l:List (iK Cb bOz bOA V W))
 (hq: ∀c o,(wA τ π H (c,o)).1.2=c.2∧(wA τ π H (c,o)).2.1=o.1)
 (ak: ∀o:(bOz⊕bOA)×V×W,tagOf o.1=t→eD τ π H l ((cb₀,0),o)=
  ((cb₀,if o.1∈S then 1 else 0),(o.1,π₀ (T o.1) o.2.1,o.2.2)))
 (aJ:g_ l≤1) (n:ℕ) (aK:n<Nf) (φ:ValueState (bOz⊕bOA) V W)
 (aj: ∀o:(bOz⊕bOA)×V×W,tagOf o.1≠t→φ.ofLp o=0)
 (v:ValueState ι' V' W') (ax:fN τ (v-gD τ cb₀ φ) n):
 fN τ (vi (iL τ (eD τ π H l)) v-
  gD τ cb₀ (valueOracle (permStep π₀) T (O2H.projNotS S φ))) (n+1):=by
 set aa:=eD τ π H l with aH
 have aB:=aqD τ π H (fun c o=>(hq c o).2) l
 have au:=aqC τ π H (fun c o=>(hq c o).1) l
 have aE:vi (iL τ aa) v-gD τ cb₀ (valueOracle (permStep π₀) T (O2H.projNotS S φ))=
  vi (iL τ aa) (v-gD τ cb₀ φ)+
   (vi (iL τ aa) (gD τ cb₀ φ)-
    gD τ cb₀ (valueOracle (permStep π₀) T (O2H.projNotS S φ))):=by
  rw [map_sub];abel
 rw [aE]
 refine fN.add τ ?_ (fN.aaa τ ?_ (by omega:1≤n+1))
 ·
  intro y af
  rw [aae]
  apply ax
  rw [Equiv.apply_symm_apply]
  rintro ⟨aF,aG⟩
  obtain ⟨d,aI,av⟩:=au (aa.symm (τ y)).1 (aa.symm (τ y)).2 (by omega)
  rw [Prod.mk.eta,Equiv.apply_symm_apply] at av
  exact af ⟨by omega,by omega⟩
 ·
  intro y af
  obtain ⟨⟨c,o⟩,rfl⟩: ∃p,τ.symm p=y:=⟨τ y,by simp⟩
  rw [Equiv.apply_symm_apply] at af
  simp only at af
  have aq:(c.2:ℕ)≠1:=fun h=>af ⟨by omega,by omega⟩
  have aw:((1:Fin (Nf+1)):ℕ)=1:=by
   rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  obtain ⟨x,ag,w⟩:=o
  rw [WithLp.ofLp_sub,Pi.sub_apply,aae,Equiv.apply_symm_apply,EM,
   EM,Equiv.apply_symm_apply,Equiv.apply_symm_apply,sub_eq_zero]
  set z:=aa.symm (c,(x,ag,w)) with aD
  have an:aa z=(c,(x,ag,w)):=by simp [z]
  have ai:z.2.1=x:=by
   have:=aB z.1 z.2
   rw [Prod.mk.eta,an] at this
   exact this.symm
  by_cases ah:z.1=(cb₀,0)
  ·rw [ite_eq_left ah]
   by_cases ht:tagOf z.2.1=t
   ·have ab:=ak z.2 ht
    rw [←ah,Prod.mk.eta,an] at ab
    simp only [Prod.mk.injEq] at ab
    obtain ⟨al,aL,ay,aA⟩:=ab
    have ar:c.2=if z.2.1∈S then 1 else 0:=by rw [al]
    have hxS:x∉S:=by
     intro ao
     apply aq
     rw [ar,ai,ite_eq_left ao,aw]
    have hcc:c=(cb₀,0):=by rw [al,ai,ite_eq_right hxS]
    rw [ite_eq_left hcc,Q7,ite_eq_right hxS]
    refine congrArg φ.ofLp ?_
    rw [←ai,ay,Equiv.symm_apply_apply,aA]
   ·rw [aj _ ht]
    symm
    split_ifs with hcc
    ·rw [Q7]
     split_ifs
     ·rfl
     ·exact aj _ (by rw [ai] at ht;exact ht)
    ·rfl
  ·rw [ite_eq_right ah]
   symm
   split_ifs with hcc
   ·rw [Q7]
    split_ifs with hxS
    ·rfl
    ·by_cases ht:tagOf x=t
     ·exfalso
      apply ah
      have ab:=ak (x,(π₀ (T x)).symm ag,w) ht
      simp only [ite_eq_right hxS,Equiv.apply_symm_apply] at ab
      rw [←hcc] at ab
      have:z=((cb₀,0),(x,(π₀ (T x)).symm ag,w)):=by
       rw [aD,←ab,Equiv.symm_apply_apply]
       exact congrArg (fun q=>(q,(x,(π₀ (T x)).symm ag,w))) hcc
      rw [this]
     ·exact aj _ ht
   ·rfl
theorem KK (H:ι'→D') (T:bOz⊕bOA→D) (S:Finset (bOz⊕bOA))
 (svc:Service bOz bOA D Q A) (ψ:ValueState (bOz⊕bOA) V W)
 (ag:Tag→List (iK Cb bOz bOA V W)) (aj:Q→OracleComp (fun _:ι'=>D') A)
 (ak:ℕ) (aw: ∀q,(aj q).IsQueryBounded ak)
 (hq: ∀c o,(wA τ π H (c,o)).1.2=c.2∧(wA τ π H (c,o)).2.1=o.1)
 (av: ∀t,∀o:(bOz⊕bOA)×V×W,tagOf o.1=t→eD τ π H (ag t) ((cb₀,0),o)=
  ((cb₀,if o.1∈S then 1 else 0),(o.1,π₀ (T o.1) o.2.1,o.2.2)))
 (ay: ∀t,g_ (ag t)≤1)
 (aB: ∀q,OracleComp.evalPure H (aj q)=OracleComp.evalPure T (svc.run q))
 {B:Type} [Fintype B] (a:QAttack bOz bOA V W Q A B):
 h_ a≤Nf→ ∀b,
  fN τ ((g9 τ ag aj ak aw a).state (permStep π) (gD τ cb₀ ψ) H b-
   gD τ cb₀ ((a.toPrefix svc).statePunct (permStep π₀) ψ T S b)) (h_ a):=by
 induction a with
 |start=>
  intro _ b
  simp only [g9,QAttack.toPrefix,MeasuredPrefix.state,MeasuredPrefix.statePunct,
   sub_self]
  exact fN.aab τ _
 |gate p g af=>
  intro aa b
  simp only [g9,QAttack.toPrefix,MeasuredPrefix.state,MeasuredPrefix.statePunct,
   h_] at aa⊢
  rw [←aad,←map_sub]
  exact (af aa b).Z_ τ (g b)
 |query p t al g af=>
  intro aa au
  obtain ⟨b,ab⟩:=au
  simp only [h_] at aa⊢
  simp only [g9,QAttack.toPrefix,MeasuredPrefix.state,MeasuredPrefix.statePunct,
   aqK]
  rw [←aad,←map_sub]
  refine fN.Z_ τ ?_ (g b)
  have ai:=(af (by omega) b).proj τ (fun y=>tagOf (τ y).2.1=ab)
  rw [map_sub,aaf τ cb₀ (fun x=>tagOf x.1=ab)] at ai
  by_cases ah:(al b&&decide (ab=t))=true
  ·simp only [ah,↓reduceIte]
   simp only [Bool.and_eq_true,decide_eq_true_eq] at ah
   obtain ⟨_,rfl⟩:=ah
   refine aqH τ cb₀ π π₀ H T S ab (ag ab) hq (av ab) (ay ab) (h_ p) (by omega) _ ?_ _ ai
   intro o aA
   simp [projOutcomes_apply,aA]
  ·have ax:(al b&&decide (ab=t))=false:=by simpa using ah
   simp only [ax,Bool.false_eq_true,↓reduceIte]
   exact ai.aaa τ (by omega)
 |measure p an af=>
  intro aa aq
  obtain ⟨b,m⟩:=aq
  simp only [g9,QAttack.toPrefix,MeasuredPrefix.state,MeasuredPrefix.statePunct,
   h_] at aa⊢
  have h:=(af aa b).proj τ (fun y=>an b (τ y).2=m)
  rwa [map_sub,aaf τ cb₀ (fun x=>an b x=m)] at h
 |classical p ao af=>
  intro aa ar
  obtain ⟨b,r⟩:=ar
  simp only [g9,QAttack.toPrefix,MeasuredPrefix.state,MeasuredPrefix.statePunct,
   h_] at aa⊢
  rw [aB (ao b)]
  split_ifs
  ·exact af aa b
  ·rw [map_zero,sub_zero]
   exact fN.aab τ (h_ p)
private theorem bFx {B:Type} [Fintype B] (p:MeasuredPrefix ι' D' V' W' B)
 (step:D'→(EuclideanSpace ℂ V'≃ₗᵢ[ℂ] EuclideanSpace ℂ V')) (H:ι'→D')
 (aa:ValueState ι' V' W') (b:B) (y:ι'×V'×W'):
 (p.outcomeIsometry step H aa).ofLp (b,y)=(p.state step aa H b).ofLp y:=rfl
theorem KE {B : Type} [Fintype B] (p' : MeasuredPrefix ι' D' V' W' B)
    (step : D' → (EuclideanSpace ℂ V' ≃ₗᵢ[ℂ] EuclideanSpace ℂ V')) (ψ' : ValueState ι' V' W')
    (H : ι' → D') (sp : B → ValueState (bOz ⊕ bOA) V W) (n : ℕ)
    (h : ∀ b, fN τ (p'.state step ψ' H b - gD τ cb₀ (sp b)) n) :
    p'.acceptProb step ψ' H (univ.filter fun x : B × (ι' × V' × W') => ((τ x.2).1.2 : ℕ) = 0) =
      ∑ b, ‖sp b‖ ^ 2 := by
  rw [MeasuredPrefix.acceptProb, measureProb, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [← (gD τ cb₀).norm_map (sp b), EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun y _ => ?_
  rw [bFx]
  split_ifs with h0
  · have h0' : ((τ y).1.2 : ℕ) = 0 := h0
    have hy := h b y (by omega)
    rw [WithLp.ofLp_sub, Pi.sub_apply, sub_eq_zero] at hy
    rw [hy]
  · have : (gD τ cb₀ (sp b)).ofLp y = 0 := by
      rw [EM, ite_eq_right_iff]
      intro hc
      exact absurd (by rw [hc]; rfl) h0
    rw [this, norm_zero]
    simp
end
theorem hybrid_four_slices {ax ay aA aB au al af ag av an ah ai:Type}
 [Fintype ax] [Fintype ay] [Fintype aA] [Fintype aB]
 [Fintype au] [Fintype al] [Fintype af] [Fintype ag]
 [DecidableEq au] [DecidableEq al] [DecidableEq af] [DecidableEq ag]
 [Fintype av] [Fintype an] [Fintype ah] [Fintype ai]
 (aw:OracleSim ax au av) (ar:OracleSim ay al an) (ao:OracleSim aA af ah)
 (aq:OracleSim aB ag ai)
 (F:(au→av)→(al→an)→(af→ah)→(ag→ai)→ℝ)
 (aJ: ∀ab aj ak,fe aw.dist aw.eval (eE au av)
  fun aa=>F aa ab aj ak)
 (aK: ∀aa aj ak,fe ar.dist ar.eval (eE al an)
  fun ab=>F aa ab aj ak)
 (aL: ∀aa ab ak,fe ao.dist ao.eval (eE af ah)
  fun aj=>F aa ab aj ak)
 (aM: ∀aa ab aj,fe aq.dist aq.eval (eE ag ai)
  fun ak=>F aa ab aj ak):
 ∑aD,∑aE,∑aF,∑aG,(aw.dist aD).toReal*(ar.dist aE).toReal*
  (ao.dist aF).toReal*(aq.dist aG).toReal*
  F (aw.eval aD) (ar.eval aE) (ao.eval aF) (aq.eval aG)=
  ∑aa,∑ab,∑aj,∑ak,eE au av aa*eE al an ab*
   eE af ah aj*eE ag ai ak*F aa ab aj ak:=by
 have aI: ∀aa ab,fe (z8 ao.dist aq.dist)
  (fun s=>(ao.eval s.1,aq.eval s.2))
  (fun x=>eE af ah x.1*eE ag ai x.2)
  (fun x=>F aa ab x.1 x.2):=fun aa ab=>
  Ri _ _ _ _ _ _ _ (fun ak=>aL aa ab ak) (fun aj=>aM aa ab aj)
 have aH: ∀aa,fe (z8 ar.dist (z8 ao.dist aq.dist))
  (fun s=>(ar.eval s.1,(ao.eval s.2.1,aq.eval s.2.2)))
  (fun x=>eE al an x.1*
   (eE af ah x.2.1*eE ag ai x.2.2))
  (fun x=>F aa x.1 x.2.1 x.2.2):=fun aa=>
  Ri _ _ _ _ _ _ (fun x:(al→an)×((af→ah)×(ag→ai))=>
   F aa x.1 x.2.1 x.2.2)
   (fun x:(af→ah)×(ag→ai)=>aK aa x.1 x.2) (fun ab=>aI aa ab)
 have e:fe (z8 aw.dist (z8 ar.dist (z8 ao.dist aq.dist)))
  (fun s=>(aw.eval s.1,(ar.eval s.2.1,(ao.eval s.2.2.1,aq.eval s.2.2.2))))
  (fun x=>eE au av x.1*(eE al an x.2.1*
   (eE af ah x.2.2.1*eE ag ai x.2.2.2)))
  (fun x=>F x.1 x.2.1 x.2.2.1 x.2.2.2):=
  Ri _ _ _ _ _ _
   (fun x:(au→av)×((al→an)×((af→ah)×(ag→ai)))=>
    F x.1 x.2.1 x.2.2.1 x.2.2.2)
   (fun x:(al→an)×((af→ah)×(ag→ai))=>aJ x.1 x.2.1 x.2.2)
   (fun aa=>aH aa)
 simp only [fe,aaE,Fintype.sum_prod_type] at e
 refine Eq.trans ?_ (e.trans ?_)<;>
  exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>
   sum_congr rfl fun _ _=>by ring
theorem sliceExact_of_isEmpty {Seed ι D:Type} [Fintype Seed] [Fintype ι] [DecidableEq ι]
 [Fintype D] [IsEmpty ι] (af:PMF Seed) (aa:Seed→ι→D) (f:(ι→D)→ℝ):
 fe af aa (eE ι D) f:=by
 simp only [fe,eE]
 have ab: ∀H:ι→D,H=default:=fun H=>Subsingleton.elim _ _
 simp_rw [ab,←sum_mul,Zhandry.KV,Fintype.sum_unique,Fintype.card_unique,
  Nat.cast_one,inv_one]
theorem bind_apply_toReal {α β:Type} [Fintype α] (μ:PMF α) (f:α→PMF β) (b:β):
 (μ.bind f b).toReal= ∑a,(μ a).toReal*(f a b).toReal:=by
 rw [PMF.bind_apply,tsum_fintype,
  ENNReal.toReal_sum fun a _=>ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
 simp only [ENNReal.toReal_mul]
theorem pmf_bool_ext {p q:PMF Bool} (h:(p true).toReal=(q true).toReal):p=q:=by
 have ht:p true=q true:=
  (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp h
 have aa:=p.tsum_coe
 have hq:=q.tsum_coe
 rw [tsum_fintype,Fintype.sum_bool] at aa hq
 have ab:p false=q false:=by
  rw [ht] at aa
  exact (ENNReal.add_right_inj (PMF.apply_ne_top q true)).mp (aa.trans hq.symm)
 ext b
 cases b
 ·exact ab
 ·exact ht
def wZ {aa:Type} [AddGroup aa] (m:Fin 3) (d:aa):aa:=
 if m=1 then d else if m=2 then-d else 0
def wz {aa:Type} [AddGroup aa] (d:aa):Equiv.Perm (aa×Fin 3) where
 toFun p:=(p.1+wZ p.2 d,p.2)
 invFun p:=(p.1-wZ p.2 d,p.2)
 left_inv p:=by simp
 right_inv p:=by simp
@[simp] theorem bL8 {aa:Type} [AddGroup aa] (d v:aa) (m:Fin 3):
 wz d (v,m)=(v+wZ m d,m):=rfl
@[simp] theorem bL7 {aa:Type} [AddGroup aa] (d:aa):wZ 0 d=0:=by
 simp [wZ]
@[simp] theorem bL5 {aa:Type} [AddGroup aa] (d:aa):wZ 1 d=d:=by
 simp [wZ]
@[simp] theorem bL6 {aa:Type} [AddGroup aa] (d:aa):wZ 2 d= -d:=by
 simp [wZ]
end Cslib.Quantum.QROM.HopSim
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM Cslib.Quantum.QROM.HopSim Finset
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
def gC [AddCommGroup K] [AddCommGroup R]:JointReply K R⊕K→(K×R)×K
 | .inl y=>((y.key,y.coins),0)
 | .inr k=>(0,k)
theorem O9 [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]:
 (foStep:JointReply K R⊕K→_)=permStep fun d=>Equiv.addRight (gC d):=by
 funext d
 cases d<;>rfl
theorem bv9 [Fintype JointPrefix] [Fintype M] [Fintype Salt]
 [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [Fintype K] [Fintype R]
 [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq CT] [DecidableEq RejectPrefix]
 [DecidableEq Sigma] [DecidableEq Salt] [Nonempty K] [Nonempty R] (q:ℕ):
 SimPerfect (JointKEM.fX JointPrefix M Salt RejectPrefix Sigma CT K R).key q:=
 Hq q
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
 [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [DecidableEq K] [DecidableEq CT]
 [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
 [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt]
local notation "bOz" =>JointInput JointPrefix M Salt
local notation "bOA" =>RejectionInput RejectPrefix Sigma CT Salt
local notation "bOB" =>Ciphertext CT Salt
def u_ (pk:PK) (c:CT) (ab:Salt) (aa:K):
 KEM.Challenge PK (Ciphertext CT Salt) K:=
 ⟨pk,⟨c,ab⟩,aa⟩
noncomputable def wj (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk : PK)
    (af : M) (c : CT) (aa : Salt) (ab : K) (θ : bOz → R) (h : bOB → K) (j : bOA → K)
    (g : bOz → K × R) : ℝ :=
  ∑ b, ‖((A.prog (u_ pk c aa ab)).toPrefix (bService h ⟨c, aa⟩)).statePunct foStep
    (A.init (u_ pk c aa ab)) (combine (S.bG pk θ h g) j) (S.bSet pk af c aa θ) b‖ ^ 2
theorem btH (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk : PK)
    (af : M) (c : CT) (aa : Salt) (ab : K) (θ : bOz → R) (h : bOB → K) (j : bOA → K)
    (g : bOz → K × R) :
    S.bFind A pk c aa ab θ h j g (S.bSet pk af c aa θ) =
      1 - S.wj A pk af c aa ab θ h j g := rfl
theorem btP (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk : PK)
    (ab : M) (c : CT) (af : Salt) (aa : K) (θ : bOz → R) (h : bOB → K) (j : bOA → K)
    (g : bOz → K × R) : 0 ≤ S.wj A pk ab c af aa θ h j g :=
  sum_nonneg fun _ _ => sq_nonneg _
theorem btO (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk : PK)
    (af : M) (c : CT) (aa : Salt) (ab : K) (θ : bOz → R) (h : bOB → K) (j : bOA → K)
    (g : bOz → K × R) : S.wj A pk af c aa ab θ h j g ≤ 1 := by
  have ag := MeasuredPrefix.yZ foStep (A.init (u_ pk c aa ab))
    (A.norm_init _) (combine (S.bG pk θ h g) j) (S.bSet pk af c aa θ)
    ((A.prog (u_ pk c aa ab)).toPrefix (bService h ⟨c, aa⟩))
  have ah := MeasuredPrefix.y0 foStep (A.init (u_ pk c aa ab))
    (combine (S.bG pk θ h g) j) (S.bSet pk af c aa θ)
    ((A.prog (u_ pk c aa ab)).toPrefix (bService h ⟨c, aa⟩))
  rw [MeasuredPrefix.findProbSC] at ag
  simp only [wj]
  linarith
theorem ajw (pk : PK) {θ θ' : bOz → R} (h : bOB → K) (g : bOz → K × R) (x : bOz)
    (aa : x.keyPrefix = S.toScheme.jointPrefix pk → θ x = θ' x) :
    S.bG pk θ h g x = S.bG pk θ' h g x := by
  unfold bG
  split_ifs with ht
  · rw [aa ht]
  · rfl
theorem akb (pk : PK) (aa : M) (c : CT) (ab : Salt) (θ : bOz → R) (x : bOz) :
    (Sum.inl x : bOz ⊕ bOA) ∈ S.bSet pk aa c ab θ ↔
      x.keyPrefix = S.toScheme.jointPrefix pk ∧ x.salt = ab ∧
        (x.message = aa ∨ S.toScheme.pke.encDet pk x.message (θ x) = c) := by
  simp [bSet]
theorem OW (pk : PK) (aa : M) (c : CT) (ab : Salt) (θ : bOz → R) (y : bOA) :
    (Sum.inr y : bOz ⊕ bOA) ∉ S.bSet pk aa c ab θ := by
  simp [bSet]
def D4 (h : bOB → K) (aa : bOB) (q : bOB) : Option K := if q = aa then none else some (h q)
omit [DecidableEq K] [DecidableEq CT] [DecidableEq RejectPrefix] [DecidableEq Sigma]
  [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt] in
theorem OH (h : bOB → K) (aa : bOB)
    (T : bOz ⊕ bOA → JointReply K R ⊕ K) (q : bOB) :
    OracleComp.evalPure T ((bService h aa).run q) = D4 h aa q := by
  simp only [bService, decapsService, D4]
  split_ifs <;> simp [OracleComp.evalPure_pure]
section
variable (Nf:ℕ) (W:Type) [Fintype W]
def D8 : bOz × (R × Fin 3) × (((bOz ⊕ bOA) × ((K × R) × K) × W) × Fin (Nf + 1)) ≃
    ((bOz × R × Fin 3) × Fin (Nf + 1)) × ((bOz ⊕ bOA) × ((K × R) × K) × W) where
  toFun y := (((y.1, y.2.1.1, y.2.1.2), y.2.2.2), y.2.2.1)
  invFun p := (p.1.1.1, (p.1.1.2.1, p.1.1.2.2), (p.2, p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl
theorem ajH (H : bOz → R) (i : bOz) (r : R) (m : Fin 3) (f : Fin (Nf + 1))
    (o : (bOz ⊕ bOA) × ((K × R) × K) × W) :
    wA (D8 Nf W) (fun d : R => wz d) H (((i, r, m), f), o) =
      (((i, r + wZ m (H i), m), f), o) := rfl
def Jx (pk : PK) (ab : bOz) (aa : Bool) (e : Equiv.Perm (Fin 3)) :
    bOz ⊕ bOA → Equiv.Perm (bOz × R × Fin 3)
  | .inl x₁ => if x₁.keyPrefix = S.toScheme.jointPrefix pk then
      Equiv.prodCongr (if aa then Equiv.swap ab x₁ else 1) (Equiv.prodCongr 1 e) else 1
  | .inr _ => 1
def D7 (pk : PK) (ab : M) (c : CT) (af : Salt) (aa : bOz) (h : bOB → K) (j : bOA → K)
    (g : bOz → K × R) : Tag → List (iK (bOz × R × Fin 3) bOz bOA ((K × R) × K) W)
  | .g => [.ctrl fun o => S.Jx pk aa true (Equiv.swap 0 1) o.1, .query,
      .test fun cb o => decide (o.1 ∈ S.bSet pk ab c af fun _ => cb.2.1),
      .add fun cb x => gC (combine (S.bG pk (fun _ => cb.2.1) h g) j x),
      .ctrl fun o => S.Jx pk aa false (Equiv.swap 1 2) o.1, .query,
      .ctrl fun o => S.Jx pk aa true (Equiv.swap 0 2) o.1]
  | .j => [.add fun _ x => gC (combine (S.bG pk (fun _ => 0) h g) j x)]
theorem buc (pk : PK) (af : M) (c : CT) (ag : Salt) (aa : bOz) (h : bOB → K) (j : bOA → K)
    (g : bOz → K × R) (θ : bOz → R) (t : Tag) (o : (bOz ⊕ bOA) × ((K × R) × K) × W)
    (ab : tagOf o.1 = t) :
    eD (D8 Nf W) (fun d : R => wz d) θ (S.D7 W pk af c ag aa h j g t)
        (((aa, 0, 0), 0), o) =
      (((aa, 0, 0), if o.1 ∈ S.bSet pk af c ag θ then 1 else 0),
        (o.1, (fun d => Equiv.addRight (gC d)) (combine (S.bG pk θ h g) j o.1) o.2.1,
          o.2.2)) := by
  obtain ⟨x, v, w⟩ := o
  cases t with
  | g =>
    cases x with
    | inr y => simp [tagOf] at ab
    | inl x₁ =>
      by_cases ht : x₁.keyPrefix = S.toScheme.jointPrefix pk
      · simp [D7, eD, eT, Jx, ht, ajH, akb,
          S.ajw pk (θ := fun _ => θ x₁) (θ' := θ) h g x₁ fun _ => rfl]
      · simp [D7, eD, eT, Jx, ht, ajH, akb,
          S.ajw pk (θ := fun _ => (0 : R)) (θ' := θ) h g x₁ fun ah => absurd ah ht]
  | j =>
    cases x with
    | inl x₁ => simp [tagOf] at ab
    | inr y =>
      simp [D7, eD, eT, OW]
theorem bud (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk : PK)
    (af : M) (c : CT) (aa : Salt) (ai : K) (h : bOB → K) (j : bOA → K) (g : bOz → K × R) :
    wE (2 * (A.prog (u_ pk c aa ai)).count .g)
      fun θ => S.wj A pk af c aa ai θ h j g := by
  classical
  set ab := u_ pk c aa ai
  set Nf := h_ (A.prog ab)
  let ag : bOz := S.toScheme.jointInput pk af aa
  let ah : bOB → OracleComp (fun _ : bOz => R) (Option K) := fun q => pure (D4 h ⟨c, aa⟩ q)
  have aj : ∀ q, (ah q).IsQueryBounded 0 := fun q => .pure _ _
  refine ⟨R × Fin 3, ((bOz ⊕ bOA) × ((K × R) × K) × A.W) × Fin (Nf + 1), inferInstance,
    inferInstance, permStep (fun d : R => wz d), gD (D8 Nf A.W) (ag, 0, 0) (A.init ab),
    by rw [LinearIsometry.norm_map, A.norm_init], A.Lab, inferInstance,
    g9 (D8 Nf A.W) (S.D7 A.W pk af c aa ag h j g) ah 0 aj (A.prog ab), ?_,
    univ.filter fun x => ((D8 Nf A.W x.2).1.2 : ℕ) = 0, fun θ => ?_⟩
  · rw [KI]
    simp only [D7, vg]
    omega
  · rw [KE (D8 Nf A.W) (ag, 0, 0) _ _ _ θ _ (h_ (A.prog ab))
      (KK (D8 Nf A.W) (ag, 0, 0) (fun d : R => wz d)
        (fun d => Equiv.addRight (gC d)) θ (combine (S.bG pk θ h g) j)
        (S.bSet pk af c aa θ) (bService h ⟨c, aa⟩) (A.init ab) _ ah 0 aj
        (fun _ _ => ⟨rfl, rfl⟩) (fun t o ak => S.buc Nf A.W pk af c aa ag h j g θ t o ak)
        (fun t => by cases t <;> simp [D7, g_])
        (fun q => by simp [ah, OH, OracleComp.evalPure_pure])
        (A.prog ab) le_rfl)]
    simp only [wj, O9]
    rfl
end
section
variable (Nf:ℕ) (W:Type) [Fintype W]
def D_ : bOB × (K × Fin 3) × (((bOz ⊕ bOA) × R × K × W) × Fin (Nf + 1)) ≃
    ((bOB × Fin 3) × Fin (Nf + 1)) × ((bOz ⊕ bOA) × ((K × R) × K) × W) where
  toFun y := (((y.1, y.2.1.2), y.2.2.2),
    (y.2.2.1.1, ((y.2.1.1, y.2.2.1.2.1), y.2.2.1.2.2.1), y.2.2.1.2.2.2))
  invFun p := (p.1.1.1, (p.2.2.1.1.1, p.1.1.2),
    ((p.2.1, p.2.2.1.1.2, p.2.2.1.2, p.2.2.2), p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl
theorem aj5 (H : bOB → K) (i : bOB) (m : Fin 3) (f : Fin (Nf + 1)) (x : bOz ⊕ bOA) (k : K)
    (r : R) (aa : K) (w : W) :
    wA (D_ Nf W) (fun d : K => wz d) H (((i, m), f), (x, ((k, r), aa), w)) =
      (((i, m), f), (x, ((k + wZ m (H i), r), aa), w)) := rfl
def OV (pk : PK) (θ : bOz → R) (aa : bOB) : bOz ⊕ bOA → Equiv.Perm (bOB × Fin 3)
  | .inl x₁ => if x₁.keyPrefix = S.toScheme.jointPrefix pk then
      Equiv.prodCongr (Equiv.swap aa ⟨S.toScheme.pke.encDet pk x₁.message (θ x₁), x₁.salt⟩)
        (Equiv.swap 0 1) else 1
  | .inr _ => 1
def D9 (pk : PK) (ab : M) (c : CT) (aa : Salt) (θ : bOz → R) (j : bOA → K)
    (g : bOz → K × R) : Tag → List (iK (bOB × Fin 3) bOz bOA ((K × R) × K) W)
  | .g => [.test fun _ o => decide (o.1 ∈ S.bSet pk ab c aa θ),
      .ctrl fun o => S.OV pk θ ⟨c, aa⟩ o.1, .query,
      .ctrl fun o => S.OV pk θ ⟨c, aa⟩ o.1,
      .add fun _ x => gC (combine (S.bG pk θ (fun _ => 0) g) j x)]
  | .j => [.add fun _ x => gC (combine (S.bG pk θ (fun _ => 0) g) j x)]
theorem bu_ (pk : PK) (af : M) (c : CT) (aa : Salt) (θ : bOz → R) (j : bOA → K)
    (g : bOz → K × R) (H : bOB → K) (t : Tag) (o : (bOz ⊕ bOA) × ((K × R) × K) × W)
    (ab : tagOf o.1 = t) :
    eD (D_ Nf W) (fun d : K => wz d) H (S.D9 W pk af c aa θ j g t)
        (((⟨c, aa⟩, 0), 0), o) =
      (((⟨c, aa⟩, 0), if o.1 ∈ S.bSet pk af c aa θ then 1 else 0),
        (o.1, (fun d => Equiv.addRight (gC d)) (combine (S.bG pk θ H g) j o.1) o.2.1,
          o.2.2)) := by
  obtain ⟨x, ⟨⟨k, r⟩, ag⟩, w⟩ := o
  cases t with
  | g =>
    cases x with
    | inr y => simp [tagOf] at ab
    | inl x₁ =>
      by_cases ht : x₁.keyPrefix = S.toScheme.jointPrefix pk
      · simp [D9, eD, eT, OV, ht, aj5, bG, gC]
      · simp [D9, eD, eT, OV, ht, aj5, bG, gC]
  | j =>
    cases x with
    | inl x₁ => simp [tagOf] at ab
    | inr y => simp [D9, eD, eT, OW]
def Gn (aa : bOB) (q : bOB) : OracleComp (fun _ : bOB => K) (Option K) :=
  if q = aa then pure none else (fun d => some d) <$> OracleComp.query (spec := fun _ : bOB => K) q
theorem aj4 (aa q : bOB) : (Gn (K := K) aa q).IsQueryBounded 1 := by
  unfold Gn
  split_ifs
  · exact .pure _ _
  · exact .liftBind _ _ 0 fun _ => .pure _ _
theorem buv (H : bOB → K) (aa q : bOB) :
    OracleComp.evalPure H (Gn aa q) = D4 H aa q := by
  unfold Gn D4
  split_ifs <;> simp [OracleComp.evalPure_pure, OracleComp.evalPure_map,
    OracleComp.evalPure_query]
theorem bva (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk : PK)
    (ah : M) (c : CT) (ab : Salt) (ag : K) (θ : bOz → R) (j : bOA → K) (g : bOz → K × R) :
    wE ((A.prog (u_ pk c ab ag)).count .g +
        (A.prog (u_ pk c ab ag)).count .d)
      fun h => S.wj A pk ah c ab ag θ h j g := by
  classical
  set af := u_ pk c ab ag
  set Nf := h_ (A.prog af)
  let aa : bOB := ⟨c, ab⟩
  refine ⟨K × Fin 3, ((bOz ⊕ bOA) × R × K × A.W) × Fin (Nf + 1), inferInstance,
    inferInstance, permStep (fun d : K => wz d), gD (D_ Nf A.W) (aa, 0) (A.init af),
    by rw [LinearIsometry.norm_map, A.norm_init], A.Lab, inferInstance,
    g9 (D_ Nf A.W) (S.D9 A.W pk ah c ab θ j g) (Gn aa) 1 (aj4 aa)
      (A.prog af), ?_,
    univ.filter fun x => ((D_ Nf A.W x.2).1.2 : ℕ) = 0, fun h => ?_⟩
  · rw [KI]
    simp only [D9, vg]
    omega
  · rw [KE (D_ Nf A.W) (aa, 0) _ _ _ h _ (h_ (A.prog af))
      (KK (D_ Nf A.W) (aa, 0) (fun d : K => wz d)
        (fun d => Equiv.addRight (gC d)) h (combine (S.bG pk θ h g) j)
        (S.bSet pk ah c ab θ) (bService h aa) (A.init af) _ (Gn aa) 1
        (aj4 aa)
        (fun _ _ => ⟨rfl, rfl⟩) (fun t o ai => S.bu_ Nf A.W pk ah c ab θ j g h t o ai)
        (fun t => by cases t <;> simp [D9, g_])
        (fun q => by rw [buv, OH])
        (A.prog af) le_rfl)]
    simp only [wj, O9]
    rfl
end
section
variable (Nf:ℕ) (W:Type) [Fintype W]
def Ed : bOA × K × (((bOz ⊕ bOA) × (K × R) × W) × Fin (Nf + 1)) ≃
    (bOA × Fin (Nf + 1)) × ((bOz ⊕ bOA) × ((K × R) × K) × W) where
  toFun y := ((y.1, y.2.2.2), (y.2.2.1.1, (y.2.2.1.2.1, y.2.1), y.2.2.1.2.2))
  invFun p := (p.1.1, p.2.2.1.2, ((p.2.1, p.2.2.1.1, p.2.2.2), p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl
theorem bvF (H : bOA → K) (i : bOA) (f : Fin (Nf + 1)) (x : bOz ⊕ bOA) (ab : K × R) (aa : K)
    (w : W) :
    wA (Ed Nf W) (fun d : K => Equiv.addRight d) H ((i, f), (x, (ab, aa), w)) =
      ((i, f), (x, (ab, aa + H i), w)) := rfl
def WL (aa : bOA) : bOz ⊕ bOA → Equiv.Perm bOA
  | .inl _ => 1
  | .inr y => Equiv.swap aa y
def Gr (pk : PK) (ab : M) (c : CT) (af : Salt) (aa : bOA) (θ : bOz → R) (h : bOB → K)
    (g : bOz → K × R) : Tag → List (iK bOA bOz bOA ((K × R) × K) W)
  | .g => [.test fun _ o => decide (o.1 ∈ S.bSet pk ab c af θ),
      .add fun _ x => gC (combine (S.bG pk θ h g) (fun _ => 0) x)]
  | .j => [.ctrl fun o => WL aa o.1, .query, .ctrl fun o => WL aa o.1]
theorem bvE (pk : PK) (af : M) (c : CT) (ag : Salt) (aa : bOA) (θ : bOz → R) (h : bOB → K)
    (g : bOz → K × R) (H : bOA → K) (t : Tag) (o : (bOz ⊕ bOA) × ((K × R) × K) × W)
    (ab : tagOf o.1 = t) :
    eD (Ed Nf W) (fun d : K => Equiv.addRight d) H (S.Gr W pk af c ag aa θ h g t)
        ((aa, 0), o) =
      ((aa, if o.1 ∈ S.bSet pk af c ag θ then 1 else 0),
        (o.1, (fun d => Equiv.addRight (gC d)) (combine (S.bG pk θ h g) H o.1) o.2.1,
          o.2.2)) := by
  obtain ⟨x, ⟨ai, ah⟩, w⟩ := o
  cases t with
  | g =>
    cases x with
    | inr y => simp [tagOf] at ab
    | inl x₁ => simp [Gr, eD, eT, gC]
  | j =>
    cases x with
    | inl x₁ => simp [tagOf] at ab
    | inr y => simp [Gr, eD, eT, WL, bvF, OW, gC]
theorem bvG (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk : PK)
    (ag : M) (c : CT) (aa : Salt) (ai : K) (θ : bOz → R) (h : bOB → K) (g : bOz → K × R)
    (af : bOA) :
    wE ((A.prog (u_ pk c aa ai)).count .j)
      fun j => S.wj A pk ag c aa ai θ h j g := by
  classical
  set ab := u_ pk c aa ai
  set Nf := h_ (A.prog ab)
  let ah : bOB → OracleComp (fun _ : bOA => K) (Option K) := fun q => pure (D4 h ⟨c, aa⟩ q)
  have aj : ∀ q, (ah q).IsQueryBounded 0 := fun q => .pure _ _
  refine ⟨K, ((bOz ⊕ bOA) × (K × R) × A.W) × Fin (Nf + 1), inferInstance,
    inferInstance, permStep (fun d : K => Equiv.addRight d), gD (Ed Nf A.W) af (A.init ab),
    by rw [LinearIsometry.norm_map, A.norm_init], A.Lab, inferInstance,
    g9 (Ed Nf A.W) (S.Gr A.W pk ag c aa af θ h g) ah 0 aj (A.prog ab), ?_,
    univ.filter fun x => ((Ed Nf A.W x.2).1.2 : ℕ) = 0, fun j => ?_⟩
  · rw [KI]
    simp only [Gr, vg]
    omega
  · rw [KE (Ed Nf A.W) af _ _ _ j _ (h_ (A.prog ab))
      (KK (Ed Nf A.W) af (fun d : K => Equiv.addRight d)
        (fun d => Equiv.addRight (gC d)) j (combine (S.bG pk θ h g) j)
        (S.bSet pk ag c aa θ) (bService h ⟨c, aa⟩) (A.init ab) _ ah 0 aj
        (fun _ _ => ⟨rfl, rfl⟩) (fun t o ak => S.bvE Nf A.W pk ag c aa af θ h g j t o ak)
        (fun t => by cases t <;> simp [Gr, g_])
        (fun q => by simp [ah, OH, OracleComp.evalPure_pure])
        (A.prog ab) le_rfl)]
    simp only [wj, O9]
    rfl
end
section
variable (Nf:ℕ) (W:Type) [Fintype W]
def Ec : bOz × ((K × R) × Fin 3) × (((bOz ⊕ bOA) × K × W) × Fin (Nf + 1)) ≃
    ((bOz × Fin 3) × Fin (Nf + 1)) × ((bOz ⊕ bOA) × ((K × R) × K) × W) where
  toFun y := (((y.1, y.2.1.2), y.2.2.2), (y.2.2.1.1, (y.2.1.1, y.2.2.1.2.1), y.2.2.1.2.2))
  invFun p := (p.1.1.1, (p.2.2.1.1, p.1.1.2), ((p.2.1, p.2.2.1.2, p.2.2.2), p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl
theorem akf (H : bOz → K × R) (i : bOz) (m : Fin 3) (f : Fin (Nf + 1)) (x : bOz ⊕ bOA)
    (ab : K × R) (aa : K) (w : W) :
    wA (Ec Nf W) (fun d : K × R => wz d) H (((i, m), f), (x, (ab, aa), w)) =
      (((i, m), f), (x, (ab + wZ m (H i), aa), w)) := rfl
def OX (pk : PK) (aa : bOz) : bOz ⊕ bOA → Equiv.Perm (bOz × Fin 3)
  | .inl x₁ => if x₁.keyPrefix = S.toScheme.jointPrefix pk then 1 else
      Equiv.prodCongr (Equiv.swap aa x₁) (Equiv.swap 0 1)
  | .inr _ => 1
def Eb (pk : PK) (ab : M) (c : CT) (af : Salt) (aa : bOz) (θ : bOz → R) (h : bOB → K)
    (j : bOA → K) : Tag → List (iK (bOz × Fin 3) bOz bOA ((K × R) × K) W)
  | .g => [.test fun _ o => decide (o.1 ∈ S.bSet pk ab c af θ),
      .ctrl fun o => S.OX pk aa o.1, .query, .ctrl fun o => S.OX pk aa o.1,
      .add fun _ x => gC (combine (S.bG pk θ h (fun _ => 0)) j x)]
  | .j => [.add fun _ x => gC (combine (S.bG pk θ h (fun _ => 0)) j x)]
theorem bvg (pk : PK) (af : M) (c : CT) (ag : Salt) (aa : bOz) (θ : bOz → R) (h : bOB → K)
    (j : bOA → K) (H : bOz → K × R) (t : Tag) (o : (bOz ⊕ bOA) × ((K × R) × K) × W)
    (ab : tagOf o.1 = t) :
    eD (Ec Nf W) (fun d : K × R => wz d) H (S.Eb W pk af c ag aa θ h j t)
        (((aa, 0), 0), o) =
      (((aa, 0), if o.1 ∈ S.bSet pk af c ag θ then 1 else 0),
        (o.1, (fun d => Equiv.addRight (gC d)) (combine (S.bG pk θ h H) j o.1) o.2.1,
          o.2.2)) := by
  obtain ⟨x, ⟨ai, ah⟩, w⟩ := o
  cases t with
  | g =>
    cases x with
    | inr y => simp [tagOf] at ab
    | inl x₁ =>
      by_cases ht : x₁.keyPrefix = S.toScheme.jointPrefix pk
      · simp [Eb, eD, eT, OX, ht, akf, bG, gC]
      · simp [Eb, eD, eT, OX, ht, akf, bG, gC]
  | j =>
    cases x with
    | inl x₁ => simp [tagOf] at ab
    | inr y => simp [Eb, eD, eT, OW]
theorem bvh (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (pk : PK)
    (af : M) (c : CT) (aa : Salt) (ai : K) (θ : bOz → R) (h : bOB → K) (j : bOA → K) :
    wE ((A.prog (u_ pk c aa ai)).count .g)
      fun g => S.wj A pk af c aa ai θ h j g := by
  classical
  set ab := u_ pk c aa ai
  set Nf := h_ (A.prog ab)
  let ag : bOz := S.toScheme.jointInput pk af aa
  let ah : bOB → OracleComp (fun _ : bOz => K × R) (Option K) :=
    fun q => pure (D4 h ⟨c, aa⟩ q)
  have aj : ∀ q, (ah q).IsQueryBounded 0 := fun q => .pure _ _
  refine ⟨(K × R) × Fin 3, ((bOz ⊕ bOA) × K × A.W) × Fin (Nf + 1), inferInstance,
    inferInstance, permStep (fun d : K × R => wz d), gD (Ec Nf A.W) (ag, 0) (A.init ab),
    by rw [LinearIsometry.norm_map, A.norm_init], A.Lab, inferInstance,
    g9 (Ec Nf A.W) (S.Eb A.W pk af c aa ag θ h j) ah 0 aj (A.prog ab), ?_,
    univ.filter fun x => ((Ec Nf A.W x.2).1.2 : ℕ) = 0, fun g => ?_⟩
  · rw [KI]
    simp only [Eb, vg]
    omega
  · rw [KE (Ec Nf A.W) (ag, 0) _ _ _ g _ (h_ (A.prog ab))
      (KK (Ec Nf A.W) (ag, 0) (fun d : K × R => wz d)
        (fun d => Equiv.addRight (gC d)) g (combine (S.bG pk θ h g) j)
        (S.bSet pk af c aa θ) (bService h ⟨c, aa⟩) (A.init ab) _ ah 0 aj
        (fun _ _ => ⟨rfl, rfl⟩) (fun t o ak => S.bvg Nf A.W pk af c aa ag θ h j g t o ak)
        (fun t => by cases t <;> simp [Eb, g_])
        (fun q => by simp [ah, OH, OracleComp.evalPure_pure])
        (A.prog ab) le_rfl)]
    simp only [wj, O9]
    rfl
end
section
theorem bvR {Seed ι D:Type} {a₁ a₂:Fintype Seed} {aa ab:Fintype ι}
 {af ag:DecidableEq ι} {ah ai:Fintype D} {aj:OracleSim Seed ι D} {q:ℕ}
 (h: @SimPerfect Seed ι D a₁ aa af ah aj q): @SimPerfect Seed ι D a₂ ab ag ai aj q:=by
 obtain rfl:=Subsingleton.elim a₁ a₂
 obtain rfl:=Subsingleton.elim aa ab
 obtain rfl:=Subsingleton.elim af ag
 obtain rfl:=Subsingleton.elim ah ai
 exact h
theorem O4 {ι D:Type} [Fintype ι] [DecidableEq ι] {q aa:ℕ}
 {f:(ι→D)→ℝ} (af:wE q f) (h:q≤aa):wE aa f:=by
 obtain ⟨V,W,ak,al,step,ψ,ai,B,aj,p,ah,ab,ag⟩:=af
 exact ⟨V,W,ak,al,step,ψ,ai,B,aj,p,ah.trans h,ab,ag⟩
theorem btF {ab ag ah af : Type} [Fintype ab] [Fintype ag] [Fintype ah]
    [Fintype af] (aa : BSim ab ag ah af JointPrefix M Salt RejectPrefix Sigma CT K R)
    (F : (bOz → R) → (bOB → K) → (bOA → K) → (bOz → K × R) → ℝ)
    (an : ∀ θ h j g, 0 ≤ F θ h j g) (ao : ∀ θ h j g, F θ h j g ≤ 1) :
    (bDraw aa (fun θ h j g => bitOf (F θ h j g)) true).toReal =
      ∑ ai, ∑ aj, ∑ ak, ∑ al, (aa.coin.dist ai).toReal * (aa.key.dist aj).toReal *
        (aa.rej.dist ak).toReal * (aa.off.dist al).toReal *
        F (aa.coin.eval ai) (aa.key.eval aj) (aa.rej.eval ak) (aa.off.eval al) := by
  have aq : ∀ θ h j g, (bitOf (F θ h j g) true).toReal = F θ h j g :=
    fun θ h j g => CV _ (an θ h j g) (ao θ h j g)
  simp only [bDraw, bind_apply_toReal, aq, mul_sum, mul_assoc]
theorem ajv {an aq ar ao : Type} [Fintype an] [Fintype aq] [Fintype ar]
    [Fintype ao] (af : BSim an aq ar ao JointPrefix M Salt RejectPrefix Sigma CT K R)
    (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (ah av au : ℕ)
    (aw : A.QueryBounded ah av au) (aA : SimPerfect af.coin (4 * ah))
    (aB : SimPerfect af.key (ah + au)) (aD : SimPerfect af.rej av)
    (aE : SimPerfect af.off ah) (pk : PK) (ag : M) (c : CT) (aa : Salt) (ab : K) :
    (bDraw af (fun θ h j g =>
        bitOf (1 - S.bFind A pk c aa ab θ h j g (S.bSet pk ag c aa θ))) true).toReal =
      ∑ ai, ∑ aj, ∑ ak, ∑ al, eE bOz R ai * eE bOB K aj *
        eE bOA K ak * eE bOz (K × R) al *
        S.wj A pk ag c aa ab ai aj ak al := by
  simp only [btH, sub_sub_cancel]
  rw [btF af (fun θ h j g => S.wj A pk ag c aa ab θ h j g)
    (fun θ h j g => S.btP A pk ag c aa ab θ h j g)
    (fun θ h j g => S.btO A pk ag c aa ab θ h j g)]
  obtain ⟨ax, ay, aH⟩ := aw (u_ pk c aa ab)
  refine hybrid_four_slices af.coin af.key af.rej af.off _ ?_ ?_ ?_ ?_
  · intro h j g
    exact Bo aA
      (O4 (S.bud A pk ag c aa ab h j g) (by omega))
  · intro θ j g
    exact Bo aB
      (O4 (S.bva A pk ag c aa ab θ j g) (by omega))
  · intro θ h g
    rcases isEmpty_or_nonempty bOA with aG | ⟨⟨aF⟩⟩
    · exact sliceExact_of_isEmpty _ _ _
    · exact Bo aD
        (O4 (S.bvG A pk ag c aa ab θ h g aF) ay)
  · intro θ h j
    exact Bo aE
      (O4 (S.bvh A pk ag c aa ab θ h j) ax)
theorem aks {aa af ag ab:Type} [Fintype aa] [Fintype af] [Fintype ag]
 [Fintype ab] (al:BSim aa af ag ab JointPrefix M Salt RejectPrefix Sigma CT K R):
 S.Wq al:=by
 intro A aj ak ai ah hP pk av c
 obtain ⟨an,ao,aq,ar⟩:=hP
 simp only [bOut]
 refine congrArg _ (funext fun aw=>congrArg _ (funext fun au=>pmf_bool_ext ?_))
 rw [S.ajv al A aj ak ai ah an ao aq ar,
  S.ajv (fX _ _ _ _ _ _ _ _) A aj ak ai ah
   (Hq _)
   (bvR (bv9 _))
   (Hq _) (Hq _)]
end
end JointKEM
end Gamgee.SaltedFO
end
end
section
@[expose] public section
namespace Cslib.Quantum.QROM
open Finset
section
variable {X₁ X₂ V W Q A D:Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W] [Fintype A]
 [DecidableEq A] (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
theorem QAttack.aq3 (svc svc':Service X₁ X₂ D Q A) (T:X₁⊕X₂→D)
 (h: ∀q,OracleComp.evalPure T (svc.run q)=OracleComp.evalPure T (svc'.run q))
 (ψ:ValueState (X₁⊕X₂) V W) {B:Type} [Fintype B] (a:QAttack X₁ X₂ V W Q A B) (b:B):
 (a.toPrefix svc).state step ψ T b=(a.toPrefix svc').state step ψ T b:=by
 induction a with
 |start=>rfl
 |gate p g aa=>simp only [QAttack.toPrefix,MeasuredPrefix.state,aa]
 |query p t af g aa=>
  obtain ⟨b,ah⟩:=b
  simp only [QAttack.toPrefix,MeasuredPrefix.state,aa]
 |measure p ag aa=>
  obtain ⟨b,m⟩:=b
  simp only [QAttack.toPrefix,MeasuredPrefix.state,aa]
 |classical p ab aa=>
  obtain ⟨b,r⟩:=b
  simp only [QAttack.toPrefix,MeasuredPrefix.state,aa,h]
theorem QAdversary.Q_ {Ch:Type} (Adv:QAdversary X₁ X₂ V Q A Ch)
 (svc svc':Service X₁ X₂ D Q A) (T:X₁⊕X₂→D)
 (h: ∀q,OracleComp.evalPure T (svc.run q)=OracleComp.evalPure T (svc'.run q)) (aa:Ch):
 Adv.output step svc T aa=Adv.output step svc' T aa:=by
 unfold QAdversary.output QAdversary.acceptProb
 rw [MeasuredPrefix.g8,MeasuredPrefix.g8]
 simp_rw [QAttack.aq3 step svc svc' T h]
end
end Cslib.Quantum.QROM
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
 [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [DecidableEq K] [DecidableEq CT]
 [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
 [DecidableEq JointPrefix] [DecidableEq M]
omit [Fintype K] [Fintype R] [Fintype JointPrefix] [Fintype M] [Fintype Salt]
 [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [DecidableEq K]
 [DecidableEq RejectPrefix] [DecidableEq Sigma] [DecidableEq M] in
theorem buw (pk:PK) (sk:SK) (θg:JointInput JointPrefix M Salt→R)
 (t:(i:TableIdx JointPrefix M Salt RejectPrefix Sigma CT)→
  TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i)
 (cStar c:Ciphertext CT Salt):
 OracleComp.evalPure (combine (S.g3Of pk θg t) (jOf t)) ((S.qG1Service pk sk t cStar).run c)=
  OracleComp.evalPure (combine (S.g3Of pk θg t) (jOf t)) ((g5Service t cStar).run c):=by
 by_cases hc:c=cStar
 ·simp [qG1Service,g5Service,decapsService,hc]
 ·simp only [qG1Service,g5Service,decapsService,hc,↓reduceIte,qDecapsWith]
  split
  ·simp
  ·simp only [readG,OracleComp.evalPure_bind,OracleComp.evalPure_map,
   OracleComp.evalPure_query,Hn,Sum.elim_inl,id]
   simp only [g3Of,Scheme.jointInput,↓reduceIte]
   split_ifs with he
   ·simp only [OracleComp.evalPure_pure];rw [he]
   ·simp
omit [DecidableEq RejectPrefix] [DecidableEq Sigma] in
theorem ajQ:S.GoodCoinsDecaps:=by
 intro A
 congr 1
 funext b
 unfold qG3Game qG4Game qGameGood qGameGoodAt
 congr 1
 funext aa
 by_cases ab:S.AllGood aa.1 aa.2
 ·simp only [ab,↓reduceIte]
  congr 1;funext ah;congr 1;funext ai;congr 1;funext ag
  congr 1;funext t;congr 1;funext af
  exact A.Q_ foStep _ _ _
   (fun c=>S.buw aa.1 aa.2 af t _ c) _
 ·simp only [ab,↓reduceIte]
section
variable [DecidableEq Salt]
omit [Fintype K] [Fintype R] [Fintype JointPrefix] [Fintype M] [Fintype Salt]
 [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [DecidableEq K]
 [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt] in
theorem buy (pk:PK) (sk:SK) (σ:Sigma)
 (g:JointInput JointPrefix M Salt→JointReply K R)
 (t:(i:TableIdx JointPrefix M Salt RejectPrefix Sigma CT)→
  TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i)
 (aa c:Ciphertext CT Salt):
 OracleComp.evalPure (combine g (S.jSeedOf pk σ t)) ((S.qService pk sk σ aa).run c)=
  OracleComp.evalPure (combine g (S.jSeedOf pk σ t)) ((S.qG1Service pk sk t aa).run c):=by
 by_cases ab:c=aa
 ·simp [qService,qG1Service,decapsService,ab]
 ·simp only [qService,qG1Service,decapsService,ab,↓reduceIte,qDecaps,qDecapsWith]
  split
  ·simp [readJ,jSeedOf]
  ·simp only [readG,OracleComp.evalPure_bind,OracleComp.evalPure_map,
   OracleComp.evalPure_query,Hn,Sum.elim_inl,id]
   split_ifs<;>simp [readJ,jSeedOf]
omit [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt] in
theorem akx:S.SeedRewrite:=by
 intro _ A
 change guessWin (S.qIndCcaGame A)=_
 congr 1
 funext b
 unfold qIndCcaGame qG0RGame qGameOf
 congr 1;funext aa;congr 1;funext σ;congr 1;funext av;congr 1;funext aw
 congr 1;funext au
 rw [S.zN,S.zN]
 congr 1;funext C;congr 1;funext af
 have ag: ∀(G:(Ciphertext CT Salt→K)→(RejectionInput RejectPrefix Sigma CT Salt→K)→
  PMF Bool),
  ((PMF.pi fun _:Ciphertext CT Salt=>ProbComp.eval S.toScheme.sampleKey).bind
   fun ai=>(PMF.pi fun _:RejectionInput RejectPrefix Sigma CT Salt=>
    ProbComp.eval S.toScheme.sampleKey).bind fun J=>G ai J)=
  (PMF.pi fun _:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt=>
   ProbComp.eval S.toScheme.sampleKey).bind fun f=>
    G (fun c=>f (.inl c)) (fun j=>f (.inr j)):=
  fun G=>(PMF.bind_pi_sum (fun _=>ProbComp.eval S.toScheme.sampleKey) G).symm
 rw [ag,ag]
 have al:(PMF.pi fun _:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt=>
  ProbComp.eval S.toScheme.sampleKey).map
   (fun a k=>a (rowSwap (S.toScheme.rejectionPrefix aa.1) σ k))=
  PMF.pi fun _:Ciphertext CT Salt⊕RejectionInput RejectPrefix Sigma CT Salt=>
   ProbComp.eval S.toScheme.sampleKey:=
  PMF.pi_map_comp_injective _ (akt _ σ)
 conv_lhs=>rw [←al,PMF.bind_map]
 congr 1;funext f
 simp only [Function.comp_apply]
 set ah:(i:TableIdx JointPrefix M Salt RejectPrefix Sigma CT)→
  TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i:=
  mkTable C af (fun c=>f (rowSwap (S.toScheme.rejectionPrefix aa.1) σ (.inl c)))
   (fun j=>f (rowSwap (S.toScheme.rejectionPrefix aa.1) σ (.inr j))) with an
 set ab:(i:TableIdx JointPrefix M Salt RejectPrefix Sigma CT)→
  TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i:=
  mkTable C af (fun c=>f (.inl c)) (fun j=>f (.inr j)) with ao
 have aj:gOf ah=gOf ab:=rfl
 have ak:jOf ah=S.jSeedOf aa.1 σ ab:=by
  funext j
  obtain ⟨aq,ar,c⟩:=j
  simp only [an,ao,jOf,jSeedOf,mkTable,ldOfTable,rowSwap]
  by_cases h:aq=S.toScheme.rejectionPrefix aa.1∧ar=σ<;>simp [h]
 rw [aj,ak]
 exact A.Q_ foStep _ _ _ (fun c=>S.buy _ _ σ _ ab _ c) _
end
omit [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [DecidableEq K] [DecidableEq CT] [DecidableEq (Ciphertext CT Salt)]
 [DecidableEq RejectPrefix] [DecidableEq Sigma] [DecidableEq JointPrefix] in
theorem bup (pk:PK) (sk:SK) (af:S.AllGood pk sk)
 (aa:JointInput JointPrefix M Salt→R) (ag:aa∈(S.goodTable pk sk).support)
 (x:JointInput JointPrefix M Salt):
 S.toScheme.pke.dec sk (S.toScheme.pke.encDet pk x.message (aa x))=some x.message:=by
 have ab:=(PMF.mem_support_pi_iff _ aa).mp ag x
 simp only [goodCoinDist,af x.message,↓reduceDIte,PMF.support_map,Set.mem_image] at ab
 obtain ⟨⟨θ,ah⟩,-,rfl⟩:=ab
 simpa [goodCoins] using ah
omit [Fintype K] [Fintype R] [Fintype JointPrefix] [Fintype M] [Fintype Salt]
 [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [DecidableEq K]
 [DecidableEq RejectPrefix] [DecidableEq Sigma] [DecidableEq JointPrefix] [DecidableEq M] in
theorem bux (pk:PK) (sk:SK) (θg:JointInput JointPrefix M Salt→R)
 (C:JointInput JointPrefix M Salt→R)
 (f:JointInput JointPrefix M Salt⊕Ciphertext CT Salt→K)
 (J:RejectionInput RejectPrefix Sigma CT Salt→K)
 (T:JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt→
  JointReply K R⊕K)
 (hT: ∀m salt,T (.inl (S.toScheme.jointInput pk m salt))=
  .inl ⟨f (.inr ⟨S.toScheme.pke.encDet pk m (θg (S.toScheme.jointInput pk m salt)),salt⟩),
   θg (S.toScheme.jointInput pk m salt)⟩)
 (cStar c:Ciphertext CT Salt):
 OracleComp.evalPure T ((S.qG1Service pk sk
  (mkTable C (fun x=>f (S.readIndex pk sk θg (.inl x)))
   (fun c=>f (S.readIndex pk sk θg (.inr c))) J) cStar).run c)=
  OracleComp.evalPure T ((S.qG1Service pk sk (mkTable C (fun x=>f (.inl x))
   (fun c=>f (.inr c)) J) cStar).run c):=by
 by_cases hc:c=cStar
 ·simp [qG1Service,decapsService,hc]
 ·simp only [qG1Service,decapsService,hc,↓reduceIte,qDecapsWith]
  split
  next _ hd=>
   simp [ldOfTable,mkTable,S.O3 pk sk θg c hd]
  next _ m hd=>
   simp only [readG,OracleComp.evalPure_bind,OracleComp.evalPure_map,
    OracleComp.evalPure_query,hT,Sum.elim_inl,id]
   split_ifs with he
   ·rfl
   ·simp [ldOfTable,mkTable,S.O2 pk sk θg c m hd he]
omit [DecidableEq RejectPrefix] [DecidableEq Sigma] in
theorem ajR : S.GoodCoinsKeyed := by
  intro _ A
  congr 1
  funext b
  unfold qG2Game qG3Game qGameGood qGameGoodAt
  congr 1
  funext keys
  by_cases hk : S.AllGood keys.1 keys.2
  · simp only [hk, ↓reduceIte]
    congr 1; funext mStar; congr 1; funext saltStar; congr 1; funext kRand
    rw [PMF.bind_comm _ (S.goodTable keys.1 keys.2), PMF.bind_comm _ (S.goodTable keys.1 keys.2)]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun θg hθ => ?_
    have hgood := S.bup keys.1 keys.2 hk θg hθ
    rw [S.zN, S.zN]
    congr 1; funext C
    have key : ∀ (G : (JointInput JointPrefix M Salt → K) → (Ciphertext CT Salt → K) → PMF Bool),
        ((PMF.pi fun _ : JointInput JointPrefix M Salt => ProbComp.eval S.toScheme.sampleKey).bind
          fun KJ => (PMF.pi fun _ : Ciphertext CT Salt =>
            ProbComp.eval S.toScheme.sampleKey).bind fun LD => G KJ LD) =
        (PMF.pi fun _ : JointInput JointPrefix M Salt ⊕ Ciphertext CT Salt =>
          ProbComp.eval S.toScheme.sampleKey).bind fun f =>
            G (fun x => f (.inl x)) (fun c => f (.inr c)) :=
      fun G => (PMF.bind_pi_sum (fun _ => ProbComp.eval S.toScheme.sampleKey) G).symm
    rw [key, key]
    have hpi : (PMF.pi fun _ : JointInput JointPrefix M Salt ⊕ Ciphertext CT Salt =>
          ProbComp.eval S.toScheme.sampleKey).map (fun a k => a (S.readIndex keys.1 keys.2 θg k)) =
        PMF.pi fun _ : JointInput JointPrefix M Salt ⊕ Ciphertext CT Salt =>
          ProbComp.eval S.toScheme.sampleKey :=
      PMF.pi_map_comp_injective _ (S.akq keys.1 keys.2 θg)
    conv_lhs => rw [← hpi, PMF.bind_map]
    congr 1; funext f
    simp only [Function.comp_apply]
    congr 1; funext J
    set t2 : (i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
        TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i :=
      mkTable C (fun x => f (S.readIndex keys.1 keys.2 θg (.inl x)))
        (fun c => f (S.readIndex keys.1 keys.2 θg (.inr c))) J with ht2
    set t1 : (i : TableIdx JointPrefix M Salt RejectPrefix Sigma CT) →
        TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i :=
      mkTable C (fun x => f (.inl x)) (fun c => f (.inr c)) J with ht1
    have hg : S.g2Of keys.1 θg t2 = S.g3Of keys.1 θg t1 := by
      funext x
      unfold g2Of g3Of
      split_ifs with hx
      · have hxj : x = S.toScheme.jointInput keys.1 x.message x.salt := by
          obtain ⟨kp, m, s⟩ := x
          simp only [Scheme.jointInput] at hx ⊢
          rw [hx]
        simp only [ht2, ht1, gOf, mkTable, ldOfTable,
          S.WK keys.1 keys.2 θg x ⟨hxj, hgood x⟩]
      · have hnv : ¬ (x = S.toScheme.jointInput keys.1 x.message x.salt ∧
            S.toScheme.pke.dec keys.2 (S.toScheme.pke.encDet keys.1 x.message (θg x)) =
              some x.message) := fun h => hx (congrArg JointInput.keyPrefix h.1)
        simp only [ht2, ht1, gOf, mkTable, S.JG keys.1 keys.2 θg x hnv]
    have hj : jOf t2 = jOf t1 := rfl
    rw [hg, hj]
    refine A.Q_ foStep _ _ _ (fun c => ?_) _
    refine S.bux keys.1 keys.2 θg C f J _ (fun m salt => ?_) _ c
    simp [g3Of, Scheme.jointInput, ht1, mkTable, ldOfTable]
  · simp only [hk, ↓reduceIte]
end JointKEM
end Gamgee.SaltedFO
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
theorem IsRegularMap.bty {F D:Type} [Fintype F] [Fintype D] [DecidableEq D]
 {r:F→D} (h:IsRegularMap r) (d:D):
 (univ.filter fun b=>r b=d).card*Fintype.card D=Fintype.card F:=by
 have:=h d
 rwa [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
  Fintype.card_subtype] at this
theorem PolyTable.fY {ι D:Type} [Fintype ι] [DecidableEq ι] [Fintype D]
 (t:PolyTable ι D) (q:ℕ):SimPerfect (polySim t.F (2*q) t.emb t.r) q:=by
 classical
 have:Nonempty D:=⟨t.r 0⟩
 exact arD t.F q t.emb t.r t.regular.bty
namespace JointKEM
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
variable [Fintype K] [Fintype R] [Fintype JointPrefix] [Fintype M] [Fintype Salt]
 [Fintype RejectPrefix] [Fintype Sigma] [Fintype CT] [DecidableEq K] [DecidableEq CT]
 [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
 [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt]
theorem akn (aa af ab:ℕ) (ag:PolyTable (JointInput JointPrefix M Salt) R)
 (ai:PolyTable (Ciphertext CT Salt) K)
 (aj:PolyTable (RejectionInput RejectPrefix Sigma CT Salt) K)
 (ah:PolyTable (JointInput JointPrefix M Salt) (K×R)):
 (polyBSim aa af ab ag ai aj ah).Perfect aa af ab:=by
 refine ⟨?_,ai.fY _,aj.fY _,ah.fY _⟩
 have h:=ag.fY (4*aa)
 rwa [show 2*(4*aa)=8*aa by ring] at h
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K) [AddCommGroup K]
 [AddCommGroup R]
end JointKEM
end Gamgee.SaltedFO
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
@[expose] public section
namespace Cslib.Quantum.Zhandry
open Polynomial
def Ro:Prop:=
 ∀(d:ℕ) (P:ℝ[X]),P.natDegree≤d→
  (∀t∈Set.Icc (0:ℝ) 1,0≤P.eval t∧P.eval t≤1)→
  ∀aa∈Set.Icc (0:ℝ) 1,|P.eval aa-P.eval 0| ≤2*(d:ℝ)^2*aa
def fO {ι κ Θ D:Type} (aa:ι→D) (c:ι→Option κ) (g:ι→Θ→D) (u:κ→Θ):
 ι→D:=
 fun y=>match c y with
  |none=>aa y
  |some k=>g y (u k)
def Rp (ι κ Θ D:Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
 [Fintype Θ] [Fintype D] [DecidableEq D]:Prop:=
 ∀(aa:ι→D) (c:ι→Option κ) (g:ι→Θ→D) (a b:κ→Θ→ℝ),
  (∀k,∑θ,a k θ=1)→(∀k,∑θ,b k θ=1)→
  ∀(d:ℕ) (f:(ι→D)→ℝ),(fun H=>(f H:ℂ))∈ff ι D d→
   ∃P:ℝ[X],P.natDegree≤d∧ ∀t:ℝ,
    P.eval t= ∑u:κ→Θ,
     (∏k,((1-t)*a k (u k)+t*b k (u k)))*f (fO aa c g u)
open MeasuredPrefix in
open Classical in
def aaZ (ι D V W κ Θ:Type) [Fintype ι] [DecidableEq ι] [Fintype D]
 [DecidableEq D] [Fintype V] [Fintype W] [Fintype κ] [DecidableEq κ] [Fintype Θ]:Prop:=
 ∀(step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ:ValueState ι V W),
  ‖ψ‖ =1→
  ∀{B:Type} [Fintype B] (p:MeasuredPrefix ι D V W B) (aa:ι→D) (c:ι→Option κ)
   (g:ι→Θ→D) (ag:κ→PMF Θ) (ab:ℝ),0≤ab→ab≤1→
   (∀k,∑θ,(ag k θ).toReal*(if∃y,c y=some k∧g y θ≠aa y then 1 else 0)≤ab)→
   (∀u:κ→Θ,p.ServicesAgree aa (fO aa c g u))→
   ∀T:ℕ,p.queryCount≤T→ ∀af:Finset (B×(ι×V×W)),
    |(∑u:κ→Θ,(∏k,(ag k (u k)).toReal)*
     p.acceptProb step ψ (fO aa c g u) af)-
     p.acceptProb step ψ aa af| ≤8*(T:ℝ)^2*ab
end Cslib.Quantum.Zhandry
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
 [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [DecidableEq K] [DecidableEq CT]
 [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
 [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt]
end JointKEM
def bvZ:Prop:=
 ∀(a b δ:ℝ),0≤a→0≤b→
  8*a^2*δ+8*b^2*δ≤4*a*Real.sqrt δ+4*b*Real.sqrt δ∨
   1<4*a*Real.sqrt δ+4*b*Real.sqrt δ
end Gamgee.SaltedFO
end
end
section
@[expose] public section
namespace Cslib.Quantum.Zhandry
open Polynomial
private theorem bFy {d:ℕ} {P:ℝ[X]} (ar:P.natDegree≤d)
 (hP: ∀t∈Set.Icc (0:ℝ) 1,0≤P.eval t∧P.eval t≤1) {y:ℝ} (aB:0≤y)
 (aD:y≤1): |(1-y)*(derivative P).eval y| ≤(d:ℝ)^2:=by
 set aa:ℝ:=(1-y)/2 with aj
 set φ:ℝ[X]:=C (y+aa)-C aa*X with ak
 set Q:ℝ[X]:=C 2*P.comp φ-1 with ai
 have au: ∀x,φ.eval x=y+aa*(1-x):=by
  intro x
  simp only [ak,eval_sub,eval_C,eval_mul,eval_X]
  ring
 have ao: ∀x,Q.eval x=2*P.eval (y+aa*(1-x))-1:=by
  intro x
  simp only [ai,eval_sub,eval_mul,eval_C,eval_comp,eval_one,au]
 have av:φ.natDegree≤1:=by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  ·simp
  ·exact (natDegree_C_mul_le _ _).trans (by simp)
 have al:Q.degree≤(d:ℕ):=by
  apply degree_le_of_natDegree_le
  have ab:(P.comp φ).natDegree≤d:=
   natDegree_comp_le.trans ((Nat.mul_le_mul ar av).trans (by simp))
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans ab) ?_)
  simp
 have ah: ∀x∈Set.Icc (-1:ℝ) 1,|Q.eval x| ≤1:=by
  intro x ag
  obtain ⟨ay,aA⟩:=ag
  have ax:0≤aa:=by rw [aj];linarith
  obtain ⟨aw,ab⟩:=hP (y+aa*(1-x))
   ⟨by nlinarith,by nlinarith⟩
  rw [ao,abs_le]
  constructor<;>linarith
 have an:(derivative Q).eval 1= -((1-y)*(derivative P).eval y):=by
  simp only [ai,ak,derivative_sub,derivative_one,derivative_C_mul,derivative_comp,
   derivative_C,derivative_X,eval_sub,eval_mul,eval_C,eval_comp,sub_zero,
   zero_sub,eval_neg,mul_one]
  have af:y+aa-aa*eval 1 X=y:=by rw [eval_X];ring
  rw [af,aj]
  ring
 have aq:(derivative (Chebyshev.T ℝ ((d:ℕ):ℤ))).eval 1=(d:ℝ)^2:=by
  rw [Chebyshev.derivative_T_eval_one]
  push_cast
  ring
 have ab:=Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k:=1) (le_refl (1:ℝ))
  al ah
 have af:=Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k:=1) (le_refl (1:ℝ))
  (P:= -Q) (by rwa [degree_neg]) (by
   intro x ag
   rw [eval_neg,abs_neg]
   exact ah x ag)
 simp only [Function.iterate_one,derivative_neg,eval_neg,aq,an] at ab af
 rw [abs_le]
 constructor<;>linarith
theorem ar9 : Ro := by
  intro d P ah hP aa ar
  obtain ⟨ak, aq⟩ := ar
  by_cases aj : aa ≤ 1 / 2
  · rcases eq_or_lt_of_le ak with h | ab
    · subst h
      simp
    · obtain ⟨ξ, ag, ai⟩ := exists_deriv_eq_slope (fun x => P.eval x) ab
        (Polynomial.continuousOn P) (Polynomial.differentiableOn P)
      rw [Polynomial.deriv] at ai
      have an := bFy ah hP ag.1.le (by linarith [ag.2])
      have ao : P.eval aa - P.eval 0 = (derivative P).eval ξ * aa := by
        rw [ai, sub_zero, div_mul_cancel₀ _ ab.ne']
      have au : (1 / 2 : ℝ) ≤ 1 - ξ := by linarith [ag.2]
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - ξ)] at an
      have al : |(derivative P).eval ξ| ≤ 2 * (d : ℝ) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right au (abs_nonneg ((derivative P).eval ξ))]
      rw [ao, abs_mul, abs_of_pos ab]
      exact mul_le_mul_of_nonneg_right al ab.le
  · replace aj : 1 / 2 < aa := not_le.mp aj
    rcases Nat.eq_zero_or_pos d with af | af
    · subst af
      rw [eq_C_of_natDegree_le_zero ah]
      simp
    · have ay : (1 : ℝ) ≤ d := by exact_mod_cast af
      obtain ⟨a0, av⟩ := hP 0 ⟨le_refl _, zero_le_one⟩
      obtain ⟨aw, ax⟩ := hP aa ⟨ak, aq⟩
      have aA : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      rw [abs_le]
      constructor <;> nlinarith
section
variable {ι κ Θ D:Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
 [Fintype Θ] [Fintype D] [DecidableEq D]
omit [Fintype D] in
private theorem bFz (h0 : ι → D) (c : ι → Option κ) (g : ι → Θ → D)
    (a b : κ → Θ → ℝ) (ha : ∀ k, ∑ θ, a k θ = 1) (hb : ∀ k, ∑ θ, b k θ = 1) (S : Finset ι)
    (g' : ι → D) :
    ∃ P : ℝ[X], P.natDegree ≤ S.card ∧ ∀ t : ℝ, P.eval t = ∑ u : κ → Θ,
      (∏ k, ((1 - t) * a k (u k) + t * b k (u k))) *
        (if ∀ y ∈ S, fO h0 c g u y = g' y then (1 : ℝ) else 0) := by
  set R : Finset κ := S.biUnion fun y => (c y).toFinset with hRdef
  have hmemR : ∀ k, k ∈ R ↔ ∃ y ∈ S, c y = some k := by
    intro k
    simp [hRdef, Option.mem_toFinset]
  have hRcard : R.card ≤ S.card := by
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.card_eq_sum_ones S]
    refine Finset.sum_le_sum fun y _ => ?_
    cases c y <;> simp
  set A0 : ℝ := if ∀ y ∈ S, c y = none → h0 y = g' y then 1 else 0 with hA0
  set e : κ → Θ → ℝ := fun k θ => if ∀ y ∈ S, c y = some k → g y θ = g' y then 1 else 0
    with he
  set α : κ → ℝ := fun k => ∑ θ, a k θ * e k θ with hα
  set β : κ → ℝ := fun k => ∑ θ, b k θ * e k θ with hβ
  refine ⟨C A0 * ∏ k ∈ R, (C (β k - α k) * X + C (α k)), ?_, ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    refine le_trans ?_ hRcard
    rw [Finset.card_eq_sum_ones R]
    exact Finset.sum_le_sum fun k _ => natDegree_linear_le
  · intro t
    have hind : ∀ u : κ → Θ, (if ∀ y ∈ S, fO h0 c g u y = g' y then (1 : ℝ) else 0) =
        A0 * ∏ k, e k (u k) := by
      intro u
      have hiff : (∀ y ∈ S, fO h0 c g u y = g' y) ↔
          ((∀ y ∈ S, c y = none → h0 y = g' y) ∧
            ∀ k, ∀ y ∈ S, c y = some k → g y (u k) = g' y) := by
        constructor
        · intro h
          refine ⟨fun y hy hc => ?_, fun k y hy hc => ?_⟩
          · have := h y hy
            simpa [fO, hc] using this
          · have := h y hy
            simpa [fO, hc] using this
        · rintro ⟨h1, h2⟩ y hy
          rcases hc : c y with _ | k
          · simp only [fO, hc]
            exact h1 y hy hc
          · simp only [fO, hc]
            exact h2 k y hy hc
      rw [hA0, he]
      simp only [Finset.prod_boole, Finset.mem_univ, true_implies, ite_zero_mul_ite_zero, mul_one]
      exact if_congr hiff rfl rfl
    have hfac : ∀ k, ∑ θ, ((1 - t) * a k θ + t * b k θ) * e k θ = (β k - α k) * t + α k := by
      intro k
      simp only [hα, hβ, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      ring
    have hone : ∀ k ∉ R, ∑ θ, ((1 - t) * a k θ + t * b k θ) * e k θ = 1 := by
      intro k hk
      have he1 : ∀ θ, e k θ = 1 := by
        intro θ
        rw [he]
        dsimp only
        refine ite_eq_left_iff.mpr fun hn => absurd ?_ hn
        intro y hy hc
        exact absurd ((hmemR k).2 ⟨y, hy, hc⟩) hk
      simp only [he1, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hb]
      ring
    calc (C A0 * ∏ k ∈ R, (C (β k - α k) * X + C (α k))).eval t
        = A0 * ∏ k ∈ R, ((β k - α k) * t + α k) := by
          simp [eval_prod]
      _ = A0 * ∏ k, ∑ θ, ((1 - t) * a k θ + t * b k θ) * e k θ := by
          congr 1
          rw [← Finset.prod_subset (Finset.subset_univ R) (fun k _ hk => hone k hk)]
          exact Finset.prod_congr rfl fun k _ => (hfac k).symm
      _ = ∑ u : κ → Θ, (∏ k, ((1 - t) * a k (u k) + t * b k (u k))) *
            (A0 * ∏ k, e k (u k)) := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.prod_mul_distrib]
          ring
      _ = _ := by simp only [hind]
end
theorem asg (ι κ Θ D:Type) [Fintype ι] [DecidableEq ι] [Fintype κ]
 [DecidableEq κ] [Fintype Θ] [Fintype D] [DecidableEq D]:Rp ι κ Θ D:=by
 intro ai c g a b ak al d f an
 obtain ⟨n,ag,ah,au⟩:=Submodule.mem_span_set'.mp an
 have ar: ∀i,∃S:Finset ι,S.card≤d∧ ∃aa,(ah i:(ι→D)→ℂ)=f_ S aa:=
  fun i=>(ah i).2
 choose S aj aa aq using ar
 have hP: ∀i,∃P:ℝ[X],P.natDegree≤d∧ ∀t:ℝ,P.eval t= ∑u:κ→Θ,
  (∏k,((1-t)*a k (u k)+t*b k (u k)))*
   (if∀y∈S i,fO ai c g u y=aa i y then (1:ℝ) else 0):=by
  intro i
  obtain ⟨P,ab,af⟩:=bFz ai c g a b ak al (S i) (aa i)
  exact ⟨P,ab.trans (aj i),af⟩
 choose P ab af using hP
 have ao: ∀H,f H= ∑i,(ag i).re*(if∀y∈S i,H y=aa i y then (1:ℝ) else 0):=by
  intro H
  have h:=congrFun au H
  rw [←Complex.ofReal_re (f H),←h]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,aq,f_,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  split_ifs<;>simp
 refine ⟨∑i,C (ag i).re*P i,?_,?_⟩
 ·exact natDegree_sum_le_of_forall_le _ _ fun i _=>(natDegree_C_mul_le _ _).trans (ab i)
 ·intro t
  simp only [eval_finsetSum,eval_mul,eval_C,af,ao,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _=>Finset.sum_congr rfl fun i _=>?_
  ring
end Cslib.Quantum.Zhandry
namespace Gamgee.SaltedFO
theorem bv0 : bvZ := by
  intro a b δ af ag
  by_cases aa : δ ≤ 0
  · left
    rw [Real.sqrt_eq_zero'.mpr aa]
    nlinarith [sq_nonneg a, sq_nonneg b]
  · replace aa : 0 < δ := not_le.mp aa
    set s := Real.sqrt δ with ak
    have al : 0 ≤ s := Real.sqrt_nonneg δ
    have ah : s ^ 2 = δ := Real.sq_sqrt aa.le
    by_cases ab : 1 < 4 * a * s + 4 * b * s
    · exact Or.inr ab
    · left
      replace ab : 4 * a * s + 4 * b * s ≤ 1 := not_lt.mp ab
      set x := 4 * a * s + 4 * b * s with ai
      have an : 0 ≤ x := by positivity
      have aj : 8 * a ^ 2 * δ + 8 * b ^ 2 * δ ≤ x ^ 2 / 2 := by
        rw [← ah, ai]
        nlinarith [mul_nonneg af ag, sq_nonneg s, mul_nonneg (mul_nonneg af ag) (sq_nonneg s)]
      nlinarith
end Gamgee.SaltedFO
end
end
section
@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
namespace Cslib.Quantum.Zhandry
open Finset Polynomial
section
variable {ι α V W:Type} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] [Nonempty α]
 [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
theorem asi {B:Type} [Fintype B] (p:MeasuredPrefix ι α V W B) (H:ι→α):
 p.ServicesAgree H H:=by
 induction p with
 |start=>trivial
 |localGate p _ aa=>exact aa
 |coherent p _ _ aa=>exact aa
 |measure p _ aa=>exact aa
 |service p _ _ _ aa=>exact ⟨aa,fun _=>rfl⟩
theorem asd (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (ψ:ValueState ι V W) {B:Type} [Fintype B] (p:MeasuredPrefix ι α V W B) (ak:ι→α):
 ∀b,∃e:ℂ,∃Φ:(ι→α)→ValueState ι V W,(e=0∨e=1)∧
  vm p.queryCount Φ∧ ∀H,p.ServicesAgree ak H→p.state step ψ H b=e•Φ H:=by
 induction p with
 |start=>
  intro b
  exact ⟨1,fun _=>ψ,Or.inr rfl,vm.aaO ψ 0,
   fun H _=>by simp [MeasuredPrefix.state]⟩
 |localGate p g ai=>
  intro b
  obtain ⟨e,Φ,af,aa,ah⟩:=ai b
  refine ⟨e,fun H=>g b (Φ H),af,aa.Bp (g b),fun H ab=>?_⟩
  simp only [MeasuredPrefix.state,ah H ab,map_smul]
 |coherent p an ao ai=>
  intro b
  obtain ⟨e,Φ,af,aa,ah⟩:=ai b
  refine ⟨e,fun H=>ao b (if an b then valueOracle step H (Φ H) else Φ H),af,
   ?_,fun H ab=>?_⟩
  ·simp only [MeasuredPrefix.queryCount]
   cases al:an b
   ·simpa [al] using (aa.aaP (Nat.le_succ _)).Bp (ao b)
   ·simpa [al] using (aa.aaQ step).Bp (ao b)
  ·cases al:an b<;>simp [MeasuredPrefix.state,al,ah H ab,map_smul]
 |measure p au ai=>
  rintro ⟨b,m⟩
  obtain ⟨e,Φ,af,aa,ah⟩:=ai b
  refine ⟨e,fun H=>projOutcomes (fun x=>au b x=m) (Φ H),af,
   aa.Bp (projOutcomes (fun x=>au b x=m)),fun H ab=>?_⟩
  simp only [MeasuredPrefix.state,ah H ab,map_smul]
 |service p aj K aw ai=>
  rintro ⟨b,r⟩
  obtain ⟨e,Φ,af,aa,ah⟩:=ai b
  refine ⟨e*(if OracleComp.evalPure ak (aj b)=r then (1:ℂ) else 0),Φ,?_,aa,
   fun H ab=>?_⟩
  ·by_cases ag:OracleComp.evalPure ak (aj b)=r
   ·simpa [ag] using af
   ·simp [ag]
  ·obtain ⟨av,ar⟩:=ab
   by_cases ag:OracleComp.evalPure ak (aj b)=r
   ·have aq:OracleComp.evalPure H (aj b)=r:=(ar b).trans ag
    simp [MeasuredPrefix.state,ag,aq,ah H av]
   ·have aq: ¬OracleComp.evalPure H (aj b)=r:=by rw [ar b];exact ag
    simp [MeasuredPrefix.state,ag,aq]
theorem ar1 (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (ψ : ValueState ι V W) {B : Type} [Fintype B] (p : MeasuredPrefix ι α V W B) (ab : ι → α)
    (aa : Finset (B × (ι × V × W))) :
    ∃ f : (ι → α) → ℝ, (fun H => (f H : ℂ)) ∈ ff ι α (2 * p.queryCount) ∧
      ∀ H, p.ServicesAgree ab H → p.acceptProb step ψ H aa = f H := by
  choose e Φ ai af ak using asd step ψ p ab
  refine ⟨fun H => ∑ y ∈ aa, ‖(e y.1 • Φ y.1 H).ofLp y.2‖ ^ 2, ?_, fun H ah => ?_⟩
  · have aj : (fun H => ((∑ y ∈ aa, ‖(e y.1 • Φ y.1 H).ofLp y.2‖ ^ 2 : ℝ) : ℂ)) =
        ∑ y ∈ aa, (fun _ => e y.1) *
          ((fun H => (Φ y.1 H).ofLp y.2) * star (fun H => (Φ y.1 H).ofLp y.2)) := by
      funext H
      simp only [Complex.ofReal_sum, Finset.sum_apply, Pi.mul_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      rcases ai y.1 with h | h
      · simp [h]
      · rw [h, one_smul, one_mul]
        exact aaX _
    rw [aj]
    refine Submodule.sum_mem _ fun y _ => ?_
    have := Br (Ht (ι := ι) (α := α) (e y.1) 0)
      (Br (af y.1 y.2) (aa0 (af y.1 y.2)))
    simpa [two_mul] using this
  · have ag : p.acceptProb step ψ H aa =
        ∑ y ∈ aa, ‖(p.state step ψ H y.1).ofLp y.2‖ ^ 2 := rfl
    rw [ag]
    exact Finset.sum_congr rfl fun y _ => by rw [ak y.1 H ah]
end
theorem ar8 {ι α:Type} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
 {f:(ι→α)→ℂ} (aa:f∈ff ι α 0) (H ab:ι→α):f H=f ab:=by
 induction aa using Submodule.span_induction with
 |mem f aa=>
  obtain ⟨S,ag,g,rfl⟩:=aa
  have ah:S= ∅ :=Finset.card_eq_zero.mp (Nat.le_zero.mp ag)
  subst ah
  simp [f_]
 |zero=>rfl
 |add f ai _ _ h af=>simp [h,af]
 |smul c f _ h=>simp [h]
theorem Rq {κ Θ:Type} [Fintype κ] [DecidableEq κ] [Fintype Θ]
 (w:κ→Θ→ℝ) (h: ∀k,∑θ,w k θ=1): ∑u:κ→Θ,∏k,w k (u k)=1:=by
 have:=Finset.sum_prod_piFinset (Finset.univ:Finset Θ) w
 rw [Fintype.piFinset_univ] at this
 rw [this]
 simp [h]
theorem aa2 {Ω:Type} [Fintype Ω] (w F:Ω→ℝ) (ab: ∀u,0≤w u)
 (af: ∑u,w u=1) (aa: ∀u,0≤F u∧F u≤1):
 0≤ ∑u,w u*F u∧ ∑u,w u*F u≤1:=by
 refine ⟨Finset.sum_nonneg fun u _=>mul_nonneg (ab u) (aa u).1,?_⟩
 calc∑u,w u*F u≤ ∑u,w u:=Finset.sum_le_sum fun u _=>
  mul_le_of_le_one_right (ab u) (aa u).2
  _=1:=af
open MeasuredPrefix in
open Classical in
theorem asa (hM : Ro) (ι D V W κ Θ : Type) [Fintype ι] [DecidableEq ι]
    [Fintype D] [DecidableEq D] [Fintype V] [Fintype W] [Fintype κ] [DecidableEq κ] [Fintype Θ]
    (hP : Rp ι κ Θ D) : aaZ ι D V W κ Θ := by
  intro step ψ hψ B _ p h0 c g law lam hlam0 hlam1 hbad hserv T hT accept
  have acc01 : ∀ H, 0 ≤ p.acceptProb step ψ H accept ∧ p.acceptProb step ψ H accept ≤ 1 := by
    intro H
    refine ⟨measureProb_nonneg _ _, ?_⟩
    calc p.acceptProb step ψ H accept
        ≤ measureProb (p.outcomeIsometry step H ψ) univ := measureProb_le_measureProb_univ _ _
      _ = 1 := by rw [measureProb_univ, (p.outcomeIsometry step H).norm_map, hψ]; norm_num
  have hlaw1 : ∀ k, ∑ θ, (law k θ).toReal = 1 := fun k => KV (law k)
  have hlaw0 : ∀ k θ, 0 ≤ (law k θ).toReal := fun _ _ => ENNReal.toReal_nonneg
  have hW1 : ∑ u : κ → Θ, ∏ k, (law k (u k)).toReal = 1 := Rq _ hlaw1
  by_cases hD : Nonempty D
  swap
  · have hι : IsEmpty ι := ⟨fun y => hD ⟨h0 y⟩⟩
    have hct : ∀ u, fO h0 c g u = h0 := fun u => funext fun y => isEmptyElim y
    simp_rw [hct, ← Finset.sum_mul, hW1, one_mul, sub_self, abs_zero]
    positivity
  obtain ⟨f, hf, hfeq⟩ := ar1 step ψ p h0 accept
  have hfu : ∀ u, p.acceptProb step ψ (fO h0 c g u) accept = f (fO h0 c g u) :=
    fun u => hfeq _ (hserv u)
  have hf0 : p.acceptProb step ψ h0 accept = f h0 := hfeq _ (asi p h0)
  simp_rw [hfu, hf0]
  have f01 : ∀ u, 0 ≤ f (fO h0 c g u) ∧ f (fO h0 c g u) ≤ 1 :=
    fun u => hfu u ▸ acc01 _
  have f001 : 0 ≤ f h0 ∧ f h0 ≤ 1 := hf0 ▸ acc01 _
  by_cases hq : p.queryCount = 0
  · have hc : ∀ H, f H = f h0 := by
      intro H
      have h := ar8 (by simpa [hq] using hf) H h0
      exact_mod_cast h
    simp_rw [hc, ← Finset.sum_mul, hW1, one_mul, sub_self, abs_zero]
    positivity
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hq).trans hT
  set bad : κ → Θ → Prop := fun k θ => ∃ y, c y = some k ∧ g y θ ≠ h0 y with hbad_def
  set ρ : κ → ℝ := fun k => ∑ θ, (law k θ).toReal * (if bad k θ then 1 else 0) with hρ_def
  have hρ0 : ∀ k, 0 ≤ ρ k := fun k =>
    Finset.sum_nonneg fun θ _ => mul_nonneg (hlaw0 k θ) (by split_ifs <;> norm_num)
  have hρlam : ∀ k, ρ k ≤ lam := hbad
  by_cases hρ1 : ∃ k, ρ k = 1
  · obtain ⟨k, hk⟩ := hρ1
    have hl : lam = 1 := le_antisymm hlam1 (hk ▸ hρlam k)
    have hA := aa2 _ _ (fun u => Finset.prod_nonneg fun k _ => hlaw0 k (u k)) hW1 f01
    rw [hl, abs_le]
    constructor <;> nlinarith [f001.1, f001.2, hA.1, hA.2]
  push Not at hρ1
  have hρlt : ∀ k, ρ k < 1 := fun k => lt_of_le_of_ne ((hρlam k).trans hlam1) (hρ1 k)
  set a : κ → Θ → ℝ := fun k θ => (if bad k θ then 0 else (law k θ).toReal) / (1 - ρ k) with ha_def
  set b : κ → Θ → ℝ := fun k θ =>
    if lam = 0 then a k θ else ((law k θ).toReal - (1 - lam) * a k θ) / lam with hb_def
  have hsplit : ∀ k, ∑ θ, (if bad k θ then 0 else (law k θ).toReal) = 1 - ρ k := by
    intro k
    have : ∀ θ, (law k θ).toReal =
        (law k θ).toReal * (if bad k θ then 1 else 0) + (if bad k θ then 0 else (law k θ).toReal) :=
      fun θ => by split_ifs <;> ring
    have h := hlaw1 k
    rw [Finset.sum_congr rfl fun θ _ => this θ, Finset.sum_add_distrib] at h
    simp only [hρ_def]
    linarith
  have ha1 : ∀ k, ∑ θ, a k θ = 1 := by
    intro k
    simp only [ha_def]
    rw [← Finset.sum_div, hsplit k, div_self (by linarith [hρlt k])]
  have ha0 : ∀ k θ, 0 ≤ a k θ := fun k θ =>
    div_nonneg (by split_ifs; exacts [le_rfl, hlaw0 k θ]) (by linarith [hρlt k])
  have hmix : ∀ k θ, (1 - lam) * a k θ + lam * b k θ = (law k θ).toReal := by
    intro k θ
    by_cases hl : lam = 0
    · have hρk : ρ k = 0 := le_antisymm (hl ▸ hρlam k) (hρ0 k)
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun θ _ =>
        mul_nonneg (hlaw0 k θ) (by split_ifs <;> norm_num))).mp hρk θ (Finset.mem_univ θ)
      simp only [hb_def, ha_def, hl, ite_true, hρk, sub_zero, div_one, one_mul, zero_mul,
        add_zero]
      split_ifs with hb
      · simp [hb] at hz
        exact hz.symm
      · rfl
    · simp only [hb_def, hl, ite_false]
      field_simp
      ring
  have hb1 : ∀ k, ∑ θ, b k θ = 1 := by
    intro k
    by_cases hl : lam = 0
    · simp only [hb_def, hl, ite_true]; exact ha1 k
    · simp only [hb_def, hl, ite_false]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hlaw1 k, ha1 k]
      field_simp
      ring
  have hb0 : ∀ k θ, 0 ≤ b k θ := by
    intro k θ
    by_cases hl : lam = 0
    · simp only [hb_def, hl, ite_true]; exact ha0 k θ
    · simp only [hb_def, hl, ite_false]
      have hlpos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hl)
      refine div_nonneg ?_ hlpos.le
      have hq1 : (1 - lam) / (1 - ρ k) ≤ 1 :=
        (div_le_one (by linarith [hρlt k])).mpr (by linarith [hρlam k])
      have hq0 : 0 ≤ (1 - lam) / (1 - ρ k) := div_nonneg (by linarith) (by linarith [hρlt k])
      simp only [ha_def]
      split_ifs
      · simp [hlaw0 k θ]
      · have : (1 - lam) * ((law k θ).toReal / (1 - ρ k)) =
            (law k θ).toReal * ((1 - lam) / (1 - ρ k)) := by ring
        rw [this]
        nlinarith [hlaw0 k θ]
  obtain ⟨P, hPdeg, hPeval⟩ := hP h0 c g a b ha1 hb1 (2 * p.queryCount) f hf
  have hPlam : P.eval lam = ∑ u : κ → Θ, (∏ k, (law k (u k)).toReal) * f (fO h0 c g u) := by
    rw [hPeval]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.prod_congr rfl fun k _ => hmix k (u k)]
  have hct : ∀ u : κ → Θ, (∀ k, ¬ bad k (u k)) → fO h0 c g u = h0 := by
    intro u hu
    funext y
    simp only [fO]
    cases hcy : c y with
    | none => rfl
    | some k =>
      by_contra hne
      exact hu k ⟨y, hcy, hne⟩
  have hP0 : P.eval 0 = f h0 := by
    rw [hPeval]
    have : ∀ u : κ → Θ, (∏ k, ((1 - 0) * a k (u k) + 0 * b k (u k))) * f (fO h0 c g u) =
        (∏ k, a k (u k)) * f h0 := by
      intro u
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      by_cases hu : ∀ k, ¬ bad k (u k)
      · rw [hct u hu]
      · push Not at hu
        obtain ⟨k, hk⟩ := hu
        have hz : a k (u k) = 0 := by simp [ha_def, hk]
        rw [Finset.prod_eq_zero (Finset.mem_univ k) hz, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl fun u _ => this u, ← Finset.sum_mul, Rq a ha1, one_mul]
  have hP01 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.eval t ∧ P.eval t ≤ 1 := by
    rintro t ⟨ht0, ht1⟩
    rw [hPeval]
    have hw0 : ∀ k θ, 0 ≤ (1 - t) * a k θ + t * b k θ := fun k θ =>
      add_nonneg (mul_nonneg (by linarith) (ha0 k θ)) (mul_nonneg ht0 (hb0 k θ))
    have hw1 : ∀ k, ∑ θ, ((1 - t) * a k θ + t * b k θ) = 1 := by
      intro k
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha1 k, hb1 k]
      ring
    exact aa2 _ _ (fun u => Finset.prod_nonneg fun k _ => hw0 k (u k))
      (Rq _ hw1) f01
  have hMk := hM (2 * p.queryCount) P hPdeg hP01 lam ⟨hlam0, hlam1⟩
  rw [hPlam, hP0] at hMk
  refine hMk.trans ?_
  have hqT : (p.queryCount : ℝ) ≤ T := by exact_mod_cast hT
  have hq0 : (0 : ℝ) ≤ p.queryCount := Nat.cast_nonneg _
  have hsq : (p.queryCount : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ hq0 hqT 2
  push_cast
  nlinarith
def Aa:Prop:=
 ∀(ι D V W κ Θ:Type) [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] [Fintype V]
  [Fintype W] [Fintype κ] [DecidableEq κ] [Fintype Θ],aaZ ι D V W κ Θ
def aaR:Prop:=
 ∀(ι κ Θ D:Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Θ]
  [Fintype D] [DecidableEq D],Rp ι κ Θ D
theorem ar_ (hM:Ro) (hP:aaR):Aa:=by
 intro ι D V W κ Θ _ _ _ _ _ _ _ _ _
 exact asa hM ι D V W κ Θ (hP ι κ Θ D)
theorem asf:aaR:=by
 intro ι κ Θ D _ _ _ _ _ _ _
 exact asg ι κ Θ D
theorem aaY:Aa:=ar_ ar9 asf
end Cslib.Quantum.Zhandry
end
end
section
@[expose] public section
set_option linter.unusedSectionVars false
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Finset Probability Cslib.Quantum Cslib.Quantum.QROM Cslib.Quantum.Zhandry
namespace HopCoins
theorem ajm {Ω₁ Ω₂:Type} [Fintype Ω₁] [Fintype Ω₂] (ν:PMF Ω₁) (μ:PMF Ω₂)
 (X:Ω₁→ℝ) (Y:Ω₁→Ω₂→ℝ) (C:ℝ)
 (h: ∀ω,|X ω- ∑u,(μ u).toReal*Y ω u| ≤C):
 |(∑ω,(ν ω).toReal* ∑u,(μ u).toReal*X ω)-
  ∑ω,(ν ω).toReal* ∑u,(μ u).toReal*Y ω u| ≤C:=by
 have aa: ∀ω,∑u,(μ u).toReal*X ω=X ω:=fun ω=>by
  rw [←Finset.sum_mul,ajo,one_mul]
 simp_rw [aa]
 rw [←Finset.sum_sub_distrib]
 refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
 simp_rw [←mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
 exact D3 ν _ C h
end HopCoins
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
theorem aj3 {α : Type} (μ : PMF α) (x y z : α → ℝ) (C : ℝ)
    (af : ∀ a, 0 ≤ x a ∧ x a ≤ 1) (ag : ∀ a, 0 ≤ y a ∧ y a ≤ 1) (ao : ∀ a, 0 ≤ z a)
    (aq : ∃ Z, ∀ a, z a ≤ Z) (h : ∀ a ∈ μ.support, |x a - y a| ≤ C * z a) :
    |∑' a, (μ a).toReal * x a - ∑' a, (μ a).toReal * y a| ≤
      C * ∑' a, (μ a).toReal * z a := by
  obtain ⟨Z, al⟩ := aq
  have ar : Summable fun a => (μ a).toReal :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have aa : ∀ a, 0 ≤ (μ a).toReal := fun a => ENNReal.toReal_nonneg
  have ab : ∀ f : α → ℝ, ∀ c : ℝ, (∀ a, 0 ≤ f a) → (∀ a, f a ≤ c) →
      Summable fun a => (μ a).toReal * f a := fun f c aj ak =>
    Summable.of_nonneg_of_le (fun a => mul_nonneg (aa a) (aj a))
      (fun a => mul_le_mul_of_nonneg_left (ak a) (aa a)) (ar.mul_right c)
  have au := ab x 1 (fun a => (af a).1) (fun a => (af a).2)
  have av := ab y 1 (fun a => (ag a).1) (fun a => (ag a).2)
  have aw := ab z Z ao al
  have ai : Summable fun a => (μ a).toReal * |x a - y a| :=
    ab (fun a => |x a - y a|) 1 (fun a => abs_nonneg _) (fun a => by
      rw [abs_le]; constructor <;> linarith [af a, ag a])
  have an : ∀ a, (μ a).toReal * |x a - y a| ≤ C * ((μ a).toReal * z a) := by
    intro a
    by_cases ah : a ∈ μ.support
    · nlinarith [mul_le_mul_of_nonneg_left (h a ah) (aa a)]
    · have : μ a = 0 := by simpa [PMF.mem_support_iff] using ah
      simp [this]
  calc |∑' a, (μ a).toReal * x a - ∑' a, (μ a).toReal * y a|
      = |∑' a, (μ a).toReal * (x a - y a)| := by
        rw [← Summable.tsum_sub au av]; simp_rw [mul_sub]
    _ ≤ ∑' a, |(μ a).toReal * (x a - y a)| := by
        have := norm_tsum_le_tsum_norm (f := fun a => (μ a).toReal * (x a - y a))
          (by simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (aa _)] using ai)
        simpa [Real.norm_eq_abs] using this
    _ = ∑' a, (μ a).toReal * |x a - y a| := by
        simp_rw [abs_mul, abs_of_nonneg (aa _)]
    _ ≤ ∑' a, C * ((μ a).toReal * z a) := Summable.tsum_le_tsum an ai (aw.mul_left C)
    _ = C * ∑' a, (μ a).toReal * z a := tsum_mul_left
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
 [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [DecidableEq K] [DecidableEq CT]
 [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
 [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt] [DecidableEq R]
@[instance_reducible] noncomputable def bu8:Fintype (JointReply K R):=
 Fintype.ofEquiv (K×R) ⟨fun p=>⟨p.1,p.2⟩,fun r=>(r.key,r.coins),fun _=>rfl,
  fun _=>rfl⟩
attribute [local instance] bu8
def yF (pk:PK):
 JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt→
  Option (JointInput JointPrefix M Salt)
 | .inl x=>if x.keyPrefix=S.toScheme.jointPrefix pk then some x else none
 | .inr _=>none
theorem akd [Nonempty M] (hpoly:Aa) (hU:S.UniformSamplers) (keys:PK×SK)
 {W B:Type} [Fintype W] [Fintype B]
 (step:JointReply K R⊕K→
  (EuclideanSpace ℂ ((K×R)×K)≃ₗᵢ[ℂ] EuclideanSpace ℂ ((K×R)×K)))
 (ψ:ValueState (JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt)
  ((K×R)×K) W) (hψ: ‖ψ‖ =1)
 (p:MeasuredPrefix (JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt)
  (JointReply K R⊕K) ((K×R)×K) W B)
 (h0:JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt→
  JointReply K R⊕K)
 (F:(JointInput JointPrefix M Salt→R)→
  JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt→
   JointReply K R⊕K)
 (hFin: ∀u x,x.keyPrefix=S.toScheme.jointPrefix keys.1→
  F u (.inl x)=F (fun _=>u x) (.inl x))
 (hFout: ∀u y,S.yF keys.1 y=none→F u y=h0 y)
 (hgood: ∀u x,x.keyPrefix=S.toScheme.jointPrefix keys.1→
  u x∈S.goodCoins keys.1 keys.2 x.message→F u (.inl x)=h0 (.inl x))
 (hserv: ∀u,p.ServicesAgree h0 (F u)) (T:ℕ) (hT:p.queryCount≤T)
 (accept:Finset (B×((JointInput JointPrefix M Salt⊕
  RejectionInput RejectPrefix Sigma CT Salt)×((K×R)×K)×W))):
 |(∑u,((du JointPrefix M Salt R) u).toReal*p.acceptProb step ψ (F u) accept)-
  p.acceptProb step ψ h0 accept| ≤
  8*(T:ℝ)^2*S.toScheme.pke.keyPairMaxFailProb keys.1 keys.2:=by
 classical
 have hct: ∀u,fO h0 (S.yF keys.1) (fun y θ=>F (fun _=>θ) y) u=F u:=by
  intro u
  funext y
  rcases y with x|j
  ·by_cases hx:x.keyPrefix=S.toScheme.jointPrefix keys.1
   ·simp only [fO,yF,hx,ite_true]
    exact (hFin u x hx).symm
   ·simp only [fO,yF,hx,ite_false]
    exact (hFout u _ (by simp [yF,hx])).symm
  ·simp only [fO,yF]
   exact (hFout u _ rfl).symm
 have hsum: ∀k:JointInput JointPrefix M Salt,
  ∑θ,((_root_.Cslib.Probability.PMF.uniformOfFintype R) θ).toReal*
   (if θ∈S.goodCoins keys.1 keys.2 k.message then 0 else 1)≤
   S.toScheme.pke.keyPairMaxFailProb keys.1 keys.2:=by
  intro k
  have h1:=S.Cu hU keys.1 keys.2 k
  unfold du at h1
  rw [Probability.PMF.sum_pi_mul_eval (fun _=>_root_.Cslib.Probability.PMF.uniformOfFintype R) k
   (fun a=>if a∈S.goodCoins keys.1 keys.2 k.message then (0:ℝ) else 1)] at h1
  rw [h1]
  exact S.toScheme.pke.msgFailProb_le_keyPairMaxFailProb _ _ _
 have hmu: ∀u:JointInput JointPrefix M Salt→R,((du JointPrefix M Salt R) u).toReal=
  ∏k,((_root_.Cslib.Probability.PMF.uniformOfFintype R) (u k)).toReal:=by
  intro u
  unfold du
  rw [Probability.PMF.pi_apply,ENNReal.toReal_prod]
 have h:=hpoly _ _ _ _ _ _ step ψ hψ p h0 (S.yF keys.1) (fun y θ=>F (fun _=>θ) y)
  (fun _=>_root_.Cslib.Probability.PMF.uniformOfFintype R) (S.toScheme.pke.keyPairMaxFailProb keys.1 keys.2)
  (S.toScheme.pke.keyPairMaxFailProb_nonneg _ _) (S.toScheme.pke.keyPairMaxFailProb_le_one _ _)
  (fun k=>le_trans (Finset.sum_le_sum fun θ _=>mul_le_mul_of_nonneg_left (by
   split_ifs with h1 h2 h2
   ·exfalso
    obtain ⟨y,hy,hne⟩:=h1
    rcases y with x|j
    ·simp only [yF] at hy
     split_ifs at hy with hx
     obtain rfl:=Option.some.inj hy
     exact hne (hgood (fun _=>θ) x hx h2)
    ·simp [yF] at hy
   all_goals norm_num) ENNReal.toReal_nonneg) (hsum k))
  (fun u=>(hct u).symm▸hserv u) T hT accept
 simp_rw [hct] at h
 simp_rw [hmu]
 exact h
theorem akk [Nonempty M] (aE : Aa)
    (an : QAttack.vj (JointInput JointPrefix M Salt)
      (RejectionInput RejectPrefix Sigma CT Salt) ((K × R) × K) (Ciphertext CT Salt) (Option K)
      (JointReply K R ⊕ K))
    (aj : S.UniformSamplers) (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R)
    (ai ar aq : ℕ) (aA : A.QueryBounded ai ar aq) (aa : PK × SK)
    (ao : S.AllGood aa.1 aa.2) (b : Bool) :
    |((S.qGameGoodAt aa S.g3Of (fun _ t av => g5Service t av) A b) true).toReal -
        ((S.gA A aa b) true).toReal| ≤
      8 * (ai : ℝ) ^ 2 * S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2 +
        S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2 := by
  set au := S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2 with aH
  have ak : ∀ svc T ab, 0 ≤ A.acceptProb foStep svc T ab ∧ A.acceptProb foStep svc T ab ≤ 1 :=
    fun svc T ab => ⟨A.wD foStep svc T ab, A.wC foStep svc T ab⟩
  have ay : ∀ (ω : dt JointPrefix M Salt RejectPrefix Sigma CT K R)
      (_ : JointInput JointPrefix M Salt → R),
      0 ≤ S.wg A aa.1 b ω ∧ S.wg A aa.1 b ω ≤ 1 := fun _ _ => ak _ _ _
  have al : ∀ (ω : dt JointPrefix M Salt RejectPrefix Sigma CT K R)
      (u : JointInput JointPrefix M Salt → R),
      0 ≤ S.xT A aa b ω u ∧ S.xT A aa b ω u ≤ 1 := fun _ _ => ak _ _ _
  have aB : ∀ (ω : dt JointPrefix M Salt RejectPrefix Sigma CT K R)
      (u : JointInput JointPrefix M Salt → R),
      0 ≤ S.gV A aa b ω u ∧ S.gV A aa b ω u ≤ 1 := fun _ _ => ak _ _ _
  rw [S.Wy A aa ao b, S.Wz aj A aa ao b, HopCoins.xQ _ _ _ ay,
    HopCoins.xQ _ _ _ al]
  have aG : |(∑ ω, ((S.dH aa) ω).toReal * ∑ u, ((du JointPrefix M Salt R) u).toReal *
        S.gV A aa b ω u) -
      ∑ ω, ((S.dH aa) ω).toReal * ∑ u, ((du JointPrefix M Salt R) u).toReal *
        S.xT A aa b ω u| ≤ au := by
    refine (HopCoins.Gf (S.dH aa) (fun _ => du JointPrefix M Salt R) _ _
      (fun ω u => if u (S.toScheme.jointInput aa.1 ω.1 ω.2.1) ∈
        S.goodCoins aa.1 aa.2 (S.toScheme.jointInput aa.1 ω.1 ω.2.1).message
        then 0 else 1) fun ω u => ?_).trans ?_
    · by_cases af : u (S.toScheme.jointInput aa.1 ω.1 ω.2.1) ∈
          S.goodCoins aa.1 aa.2 (S.toScheme.jointInput aa.1 ω.1 ω.2.1).message
      · rw [ite_eq_left af, S.Ws A aa b ω u af, sub_self, abs_zero]
      · rw [ite_eq_right af, abs_le]
        have := al ω u
        have := aB ω u
        constructor <;> linarith
    · refine HopCoins.D3 _ _ _ fun ω => ?_
      rw [S.Cu aj aa.1 aa.2 _]
      exact S.toScheme.pke.msgFailProb_le_keyPairMaxFailProb _ _ _
  have aD : |(∑ ω, ((S.dH aa) ω).toReal * ∑ u, ((du JointPrefix M Salt R) u).toReal *
        S.wg A aa.1 b ω) -
      ∑ ω, ((S.dH aa) ω).toReal * ∑ u, ((du JointPrefix M Salt R) u).toReal *
        S.gV A aa b ω u| ≤ 8 * (ai : ℝ) ^ 2 * au := by
    refine HopCoins.ajm _ _ _ _ _ fun ω => ?_
    have aw : S.wg A aa.1 b ω = (S.AS A aa b ω).acceptProb foStep
        (A.init (S.eO aa.1 b ω)) (S.u9 aa.1 ω)
        (univ.filter fun ah => A.guess (S.eO aa.1 b ω) ah.1 ah.2) :=
      QAdversary.EO an A foStep _ .g _ _ (fun _ _ => rfl) _
    have ax : ∀ u, S.gV A aa b ω u = (S.AS A aa b ω).acceptProb foStep
        (A.init (S.eO aa.1 b ω)) (S.wP aa ω u)
        (univ.filter fun ah => A.guess (S.eO aa.1 b ω) ah.1 ah.2) := fun u =>
      QAdversary.EO an A foStep _ .g _ _ (S.WB aa ω u) _
    simp only [aw, ax]
    rw [abs_sub_comm]
    refine S.akd aE aj aa foStep (A.init (S.eO aa.1 b ω)) (A.norm_init _)
      (S.AS A aa b ω) (S.u9 aa.1 ω) (S.wP aa ω) (fun u x _ => rfl) ?_ ?_
      (fun u => S.ajY A aa b ω u) ai (S.ajV A ai ar aq aA aa b ω) _
    · intro u y aF
      refine S.OP aa ω u y ?_
      rcases y with x | j
      · have ag : ¬ x.keyPrefix = S.toScheme.jointPrefix aa.1 := by
          intro ag
          simp [yF, ag] at aF
        simp [gl, yE, ag]
      · simp [gl, yE]
    · intro u x ag af
      exact S.OP aa ω u (.inl x) (by simp [gl, yE, ag, af])
  calc _ ≤ _ := abs_sub_le _ (∑ ω, ((S.dH aa) ω).toReal *
          ∑ u, ((du JointPrefix M Salt R) u).toReal * S.gV A aa b ω u) _
    _ ≤ _ := add_le_add aD aG
theorem bvp [Nonempty M] (aq:Aa)
 (ao:QAttack.vj (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt) ((K×R)×K) (Ciphertext CT Salt) (Option K)
  (JointReply K R⊕K))
 (an:S.UniformSamplers) (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R)
 (ab ak aj:ℕ) (al:A.QueryBounded ab ak aj) (aa:PK×SK):
 |guessWin (fun b=>S.qGameGoodAt aa S.g3Of (fun _ t af=>g5Service t af) A b)-
  guessWin (fun b=>S.gA A aa b)| ≤
  8*((ab:ℝ)+1)^2*S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2:=by
 set ag:=S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2 with au
 have ay:0≤ag:=S.toScheme.pke.keyPairMaxFailProb_nonneg _ _
 have hq:(0:ℝ)≤ab:=Nat.cast_nonneg ab
 by_cases ai:S.AllGood aa.1 aa.2
 ·have ht:=S.akk aq ao an A ab ak aj al aa ai true
  have ah:=S.akk aq ao an A ab ak aj al aa ai false
  rw [←au] at ht ah
  have aA:8*(ab:ℝ)^2*ag+ag≤8*((ab:ℝ)+1)^2*ag:=by nlinarith
  rw [HopCoins.xR,HopCoins.xR]
  rw [abs_le] at ht ah⊢
  constructor<;>linarith [ht.1,ht.2,ah.1,ah.2]
 ·have ar:ag=1:=S.Gm aa.1 aa.2 ai
  rw [ar,mul_one]
  have a0:=HopCoins.fU
   (fun b=>S.qGameGoodAt aa S.g3Of (fun _ t af=>g5Service t af) A b)
  have av:=HopCoins.fT
   (fun b=>S.qGameGoodAt aa S.g3Of (fun _ t af=>g5Service t af) A b)
  have aw:=HopCoins.fU (fun b=>S.gA A aa b)
  have ax:=HopCoins.fT (fun b=>S.gA A aa b)
  rw [abs_le]
  constructor<;>nlinarith
omit [DecidableEq R] in
theorem buT [Nonempty M] (an:Aa)
 (al:QAttack.vj (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt) ((K×R)×K) (Ciphertext CT Salt) (Option K)
  (JointReply K R⊕K)):
 S.Gh:=by
 classical
 intro A af ar aq ai ak δ ao
 have ag:guessWin (S.qG4Game A)= ∑' aa,(ProbComp.eval S.toScheme.pke.keyGen aa).toReal*
  guessWin (fun b=>S.qGameGoodAt aa S.g3Of (fun _ t ab=>g5Service t ab) A b):=
  vc (ProbComp.eval S.toScheme.pke.keyGen)
   (fun aa b=>S.qGameGoodAt aa S.g3Of (fun _ t ab=>g5Service t ab) A b)
 have ah:S.qG5Win A= ∑' aa,(ProbComp.eval S.toScheme.pke.keyGen aa).toReal*
  guessWin (fun b=>S.gA A aa b):=by
  unfold qG5Win
  rw [show S.qG5Game A=fun b=>(ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
   S.gA A aa b from funext (S.WI A)]
  exact vc _ _
 rw [ag,ah]
 have aj:(0:ℝ)≤8*((af:ℝ)+1)^2:=by positivity
 refine (aj3 (ProbComp.eval S.toScheme.pke.keyGen) _ _
  (fun aa=>S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2) _
  (fun _=>⟨HopCoins.fU _,HopCoins.fT _⟩)
  (fun _=>⟨HopCoins.fU _,HopCoins.fT _⟩)
  (fun aa=>S.toScheme.pke.keyPairMaxFailProb_nonneg aa.1 aa.2)
  ⟨1,fun aa=>S.toScheme.pke.keyPairMaxFailProb_le_one aa.1 aa.2⟩
  (fun aa _=>S.bvp an al ak A af ar aq ai aa)).trans ?_
 exact mul_le_mul_of_nonneg_left (Jy _ ao) aj
theorem aki [Nonempty M] (aD : Aa)
    (an : QAttack.vj (JointInput JointPrefix M Salt)
      (RejectionInput RejectPrefix Sigma CT Salt) ((K × R) × K) (Ciphertext CT Salt) (Option K)
      (JointReply K R ⊕ K))
    (aj : S.UniformSamplers) (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R)
    (ai aq ah : ℕ) (ay : A.QueryBounded ai aq ah) (aa : PK × SK)
    (ao : S.AllGood aa.1 aa.2) (b : Bool) :
    |((S.qGameGoodAt aa S.g2Of (fun aa t au => S.qG1Service aa.1 aa.2 t au) A b)
          true).toReal - ((S.gz A aa b) true).toReal| ≤
      8 * ((ai + ah : ℕ) : ℝ) ^ 2 * S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2 +
        S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2 := by
  set ar := S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2 with aG
  have ak : ∀ svc T ab, 0 ≤ A.acceptProb foStep svc T ab ∧ A.acceptProb foStep svc T ab ≤ 1 :=
    fun svc T ab => ⟨A.wD foStep svc T ab, A.wC foStep svc T ab⟩
  have ax : ∀ (ω : dt JointPrefix M Salt RejectPrefix Sigma CT K R)
      (_ : JointInput JointPrefix M Salt → R),
      0 ≤ S.we A aa b ω ∧ S.we A aa b ω ≤ 1 := fun _ _ => ak _ _ _
  have al : ∀ (ω : dt JointPrefix M Salt RejectPrefix Sigma CT K R)
      (u : JointInput JointPrefix M Salt → R),
      0 ≤ S.acc1 A aa b ω u ∧ S.acc1 A aa b ω u ≤ 1 := fun _ _ => ak _ _ _
  have aA : ∀ (ω : dt JointPrefix M Salt RejectPrefix Sigma CT K R)
      (u : JointInput JointPrefix M Salt → R),
      0 ≤ S.gW A aa b ω u ∧ S.gW A aa b ω u ≤ 1 := fun _ _ => ak _ _ _
  rw [S.Wx A aa ao b, S.Ww aj A aa ao b, HopCoins.xQ _ _ _ ax,
    HopCoins.xQ _ _ _ al]
  have aF : |(∑ ω, ((S.dH aa) ω).toReal * ∑ u, ((du JointPrefix M Salt R) u).toReal *
        S.gW A aa b ω u) -
      ∑ ω, ((S.dH aa) ω).toReal * ∑ u, ((du JointPrefix M Salt R) u).toReal *
        S.acc1 A aa b ω u| ≤ ar := by
    refine (HopCoins.Gf (S.dH aa) (fun _ => du JointPrefix M Salt R) _ _
      (fun ω u => if u (S.toScheme.jointInput aa.1 ω.1 ω.2.1) ∈
        S.goodCoins aa.1 aa.2 (S.toScheme.jointInput aa.1 ω.1 ω.2.1).message
        then 0 else 1) fun ω u => ?_).trans ?_
    · by_cases af : u (S.toScheme.jointInput aa.1 ω.1 ω.2.1) ∈
          S.goodCoins aa.1 aa.2 (S.toScheme.jointInput aa.1 ω.1 ω.2.1).message
      · rw [ite_eq_left af, S.Wr A aa b ω u af, sub_self, abs_zero]
      · rw [ite_eq_right af, abs_le]
        have := al ω u
        have := aA ω u
        constructor <;> linarith
    · refine HopCoins.D3 _ _ _ fun ω => ?_
      rw [S.Cu aj aa.1 aa.2 _]
      exact S.toScheme.pke.msgFailProb_le_keyPairMaxFailProb _ _ _
  have aB : |(∑ ω, ((S.dH aa) ω).toReal * ∑ u, ((du JointPrefix M Salt R) u).toReal *
        S.we A aa b ω) -
      ∑ ω, ((S.dH aa) ω).toReal * ∑ u, ((du JointPrefix M Salt R) u).toReal *
        S.gW A aa b ω u| ≤ 8 * ((ai + ah : ℕ) : ℝ) ^ 2 * ar := by
    refine HopCoins.ajm _ _ _ _ _ fun ω => ?_
    have av : S.we A aa b ω = (S.Cr A aa b ω).acceptProb foStep
        (dX (A.init (S.dQ aa.1 b ω))) (S.vE aa.1 ω)
        (univ.filter fun y => A.guess (S.dQ aa.1 b ω)
          ((A.prog (S.dQ aa.1 b ω)).projQ y.1) (y.2.1, y.2.2.1, y.2.2.2.1)) :=
      QAdversary.Hm an A foStep _ _ _ 0 zL OK .g _ _
        (fun _ _ => rfl) (S.OY _ _ _ _ _) _
    have aw : ∀ u, S.gW A aa b ω u = (S.Cr A aa b ω).acceptProb foStep
        (dX (A.init (S.dQ aa.1 b ω))) (S.xS aa ω u)
        (univ.filter fun y => A.guess (S.dQ aa.1 b ω)
          ((A.prog (S.dQ aa.1 b ω)).projQ y.1) (y.2.1, y.2.2.1, y.2.2.2.1)) := fun u =>
      QAdversary.Hm an A foStep _ _ _ 0 zL OK .g _ _
        (S.WC aa ω u) (S.OY _ _ _ _ _) _
    simp only [av, aw]
    rw [abs_sub_comm]
    refine S.akd aD aj aa foStep (dX (A.init (S.dQ aa.1 b ω)))
      ((LinearIsometry.norm_map _ _).trans (A.norm_init _))
      (S.Cr A aa b ω) (S.vE aa.1 ω) (S.xS aa ω) (fun u x _ => rfl) ?_ ?_
      (fun u => QAttack.Rd _ _ _ _ _ _ _ _ _) (ai + ah)
      (S.ajW A ai aq ah ay aa b ω) _
    · intro u y aE
      refine S.OQ aa ω u y ?_
      rcases y with x | j
      · have ag : ¬ x.keyPrefix = S.toScheme.jointPrefix aa.1 := by
          intro ag
          simp [yF, ag] at aE
        simp [gl, yE, ag]
      · simp [gl, yE]
    · intro u x ag af
      exact S.OQ aa ω u (.inl x) (by simp [gl, yE, ag, af])
  calc _ ≤ _ := abs_sub_le _ (∑ ω, ((S.dH aa) ω).toReal *
          ∑ u, ((du JointPrefix M Salt R) u).toReal * S.gW A aa b ω u) _
    _ ≤ _ := add_le_add aB aF
theorem bvo [Nonempty M] (aq:Aa)
 (ao:QAttack.vj (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt) ((K×R)×K) (Ciphertext CT Salt) (Option K)
  (JointReply K R⊕K))
 (an:S.UniformSamplers) (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R)
 (af ak ab:ℕ) (al:A.QueryBounded af ak ab) (aa:PK×SK):
 |guessWin (fun b=>S.gz A aa b)-
  guessWin (fun b=>S.qGameGoodAt aa S.g2Of
   (fun aa t ag=>S.qG1Service aa.1 aa.2 t ag) A b)| ≤
  8*((af:ℝ)+ab+1)^2*S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2:=by
 set ai:=S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2 with au
 have ay:0≤ai:=S.toScheme.pke.keyPairMaxFailProb_nonneg _ _
 have hq:(0:ℝ)≤af:=Nat.cast_nonneg af
 have aB:(0:ℝ)≤ab:=Nat.cast_nonneg ab
 by_cases aj:S.AllGood aa.1 aa.2
 ·have ht:=S.aki aq ao an A af ak ab al aa aj true
  have ah:=S.aki aq ao an A af ak ab al aa aj false
  rw [←au] at ht ah
  push_cast at ht ah
  have aA:8*((af:ℝ)+ab)^2*ai+ai≤8*((af:ℝ)+ab+1)^2*ai:=by
   nlinarith
  rw [HopCoins.xR,HopCoins.xR]
  rw [abs_le] at ht ah⊢
  constructor<;>linarith [ht.1,ht.2,ah.1,ah.2]
 ·have ar:ai=1:=S.Gm aa.1 aa.2 aj
  rw [ar,mul_one]
  have a0:=HopCoins.fU (fun b=>S.gz A aa b)
  have av:=HopCoins.fT (fun b=>S.gz A aa b)
  have aw:=HopCoins.fU (fun b=>S.qGameGoodAt aa S.g2Of
   (fun aa t ag=>S.qG1Service aa.1 aa.2 t ag) A b)
  have ax:=HopCoins.fT (fun b=>S.qGameGoodAt aa S.g2Of
   (fun aa t ag=>S.qG1Service aa.1 aa.2 t ag) A b)
  rw [abs_le]
  constructor<;>nlinarith
omit [DecidableEq R] in
theorem buP [Nonempty M] (ao:Aa)
 (an:QAttack.vj (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt) ((K×R)×K) (Ciphertext CT Salt) (Option K)
  (JointReply K R⊕K)):
 S.Gg:=by
 classical
 intro A ag ar af aj al δ aq
 have ah:guessWin (S.qG1Game A)= ∑' aa,(ProbComp.eval S.toScheme.pke.keyGen aa).toReal*
  guessWin (fun b=>S.gz A aa b):=by
  rw [show S.qG1Game A=fun b=>(ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
   S.gz A aa b from funext (S.WH A)]
  exact vc _ _
 have ai:guessWin (S.qG2Game A)= ∑' aa,(ProbComp.eval S.toScheme.pke.keyGen aa).toReal*
  guessWin (fun b=>S.qGameGoodAt aa S.g2Of
   (fun aa t ab=>S.qG1Service aa.1 aa.2 t ab) A b):=
  vc (ProbComp.eval S.toScheme.pke.keyGen)
   (fun aa b=>S.qGameGoodAt aa S.g2Of
    (fun aa t ab=>S.qG1Service aa.1 aa.2 t ab) A b)
 rw [ah,ai]
 have ak:(0:ℝ)≤8*((ag:ℝ)+af+1)^2:=by positivity
 refine (aj3 (ProbComp.eval S.toScheme.pke.keyGen) _ _
  (fun aa=>S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2) _
  (fun _=>⟨HopCoins.fU _,HopCoins.fT _⟩)
  (fun _=>⟨HopCoins.fU _,HopCoins.fT _⟩)
  (fun aa=>S.toScheme.pke.keyPairMaxFailProb_nonneg aa.1 aa.2)
  ⟨1,fun aa=>S.toScheme.pke.keyPairMaxFailProb_le_one aa.1 aa.2⟩
  (fun aa _=>S.bvo ao an al A ag ar af aj aa)).trans ?_
 exact mul_le_mul_of_nonneg_left (Jy _ aq) ak
omit [DecidableEq R] in
theorem buO [Nonempty M]:S.Gg:=
 S.buP aaY QAttack.Bm
omit [DecidableEq R] in
theorem buS [Nonempty M]:S.Gh:=
 S.buT aaY QAttack.Bm
end JointKEM
end Gamgee.SaltedFO
end
end
section
@[expose] public section
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
 [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [DecidableEq K] [DecidableEq CT]
 [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
 [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt]
theorem bvy [Nonempty M] {ab ag ah af:Type} [Fintype ab] [Fintype ag]
 [Fintype ah] [Fintype af]
 (aa:BSim ab ag ah af JointPrefix M Salt RejectPrefix Sigma CT K R)
 (ai:S.Gg) (aj:S.Gh):S.Wn aa:=
 S.bvz aa S.akx S.bvM ai S.ajR S.ajQ aj
  S.bt1 S.ajP S.ajO S.ajI (S.aks aa)
theorem bvB [Nonempty M] (an:S.Gg)
 (ao:S.Gh) (aa af ab:ℕ)
 (ah:PolyTable (JointInput JointPrefix M Salt) R) (aj:PolyTable (Ciphertext CT Salt) K)
 (ak:PolyTable (RejectionInput RejectPrefix Sigma CT Salt) K)
 (ai:PolyTable (JointInput JointPrefix M Salt) (K×R))
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (al:A.QueryBounded aa af ab)
 (aq:S.UniformSamplers) (p ag δ ε:ℝ)
 (ar: ∀s,(ProbComp.eval S.sampleSigma s).toReal≤p)
 (au: ∀m,(ProbComp.eval S.sampleMsg m).toReal≤ag)
 (av:S.toScheme.pke.DeltaCorrect δ) (aw:S.toScheme.pke.CollisionBound ε):
 S.qIndCcaAdvantage A≤hopsBoundGDPB aa af ab p δ+
  challengeBound aa
   (S.toScheme.pke.qCpaAdvantage (S.qCpaReduction (polyBSim aa af ab ah aj ak ai) A)) ag
   (Fintype.card M) ε:=
 S.bvy (polyBSim aa af ab ah aj ak ai) an ao A aa af ab al aq
  (akn aa af ab ah aj ak ai) p ag δ ε ar au av aw
theorem OZ [Nonempty M] (aa af ab:ℕ)
 (ah:PolyTable (JointInput JointPrefix M Salt) R) (aj:PolyTable (Ciphertext CT Salt) K)
 (ak:PolyTable (RejectionInput RejectPrefix Sigma CT Salt) K)
 (ai:PolyTable (JointInput JointPrefix M Salt) (K×R))
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (al:A.QueryBounded aa af ab)
 (an:S.UniformSamplers) (p ag δ ε:ℝ)
 (ao: ∀s,(ProbComp.eval S.sampleSigma s).toReal≤p)
 (aq: ∀m,(ProbComp.eval S.sampleMsg m).toReal≤ag)
 (ar:S.toScheme.pke.DeltaCorrect δ) (au:S.toScheme.pke.CollisionBound ε):
 S.qIndCcaAdvantage A≤hopsBoundGDPB aa af ab p δ+
  challengeBound aa
   (S.toScheme.pke.qCpaAdvantage (S.qCpaReduction (polyBSim aa af ab ah aj ak ai) A)) ag
   (Fintype.card M) ε:=
 S.bvB S.buO S.buS aa af ab ah aj ak ai A al an
  p ag δ ε ao aq ar au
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
section
variable {X₁ X₂ D:Type}
theorem Hp [Fintype X₁] [Fintype X₂] [DecidableEq X₁] [DecidableEq X₂] (k:ℕ)
 (S:Finset (X₁⊕X₂)) (T aa:X₁⊕X₂→D) (h: ∀x,x∉S→aa x=T x):
 ∀z,z∉powSet k S→powTable k aa z=powTable k T z:=by
 intro z ab
 funext i
 simp only [powSet,mem_filter,mem_univ,true_and,not_exists] at ab
 exact h _ (ab i)
end
section
variable {D V:Type} [Fintype V] [AddCommGroup V]
end
section
variable {X₁ X₂ D Q A:Type}
structure ServiceGJ (X₁ X₂ D Q A:Type) where
 gAt:Q→Option X₁
 jAt:Q→Option D→Option X₂
 reply:Q→Option D→Option D→A
namespace ServiceGJ
def iM (x:Option (X₁⊕X₂)):OracleComp (fun _:X₁⊕X₂=>D) (Option D):=
 match x with
 |none=>pure none
 |some x=>some<$>OracleComp.query (spec:=fun _:X₁⊕X₂=>D) x
theorem aas (x:Option (X₁⊕X₂)):(iM (D:=D) x).IsQueryBounded 1:=by
 cases x with
 |none=>exact .pure _ _
 |some x=>exact .liftBind _ _ 0 fun _=> .pure _ _
def mM (svc:ServiceGJ X₁ X₂ D Q A):Service X₁ X₂ D Q A where
 run q:=iM ((svc.gAt q).map Sum.inl)>>=fun aa=>
  iM ((svc.jAt q aa).map Sum.inr)>>=fun ab=>pure (svc.reply q aa ab)
 budget _:=(aas _).bind (m:=1) fun _=>
  ((aas _).bind (m:=0) fun _=> .pure _ _)
def z5 {k:ℕ} {X:Type} (aa:Fin k→Option X):Option X:=
 (List.finRange k).findSome? aa
def vO {k:ℕ} {X:Type} (af:(Fin k→X)→PIdx k X₁ X₂) (aa:Fin k→Option X):
 OracleComp (fun _:PIdx k X₁ X₂=>Fin k→D) (Fin k→Option D):=
 match z5 aa with
 |none=>pure fun _=>none
 |some ag=>(fun ab i=>(aa i).map fun _=>ab i)<$>
  OracleComp.query (spec:=fun _:PIdx k X₁ X₂=>Fin k→D) (af fun i=>(aa i).getD ag)
theorem aat {k:ℕ} {X:Type} (aa:(Fin k→X)→PIdx k X₁ X₂)
 (ab:Fin k→Option X):(vO (D:=D) aa ab).IsQueryBounded 1:=by
 unfold vO
 split
 ·exact .pure _ _
 ·exact .liftBind _ _ 0 fun _=> .pure _ _
def eV (k:ℕ) (svc:ServiceGJ X₁ X₂ D Q A):
 Service (Fin k→X₁) (Fin k→X₂) (Fin k→D) (Fin k→Q) (Fin k→A) where
 run aa:=vO (X₁:=X₁) (X₂:=X₂) Sum.inl (fun i=>svc.gAt (aa i))>>=fun ab=>
  vO (X₁:=X₁) (X₂:=X₂) Sum.inr (fun i=>svc.jAt (aa i) (ab i))>>=fun af=>
   pure fun i=>svc.reply (aa i) (ab i) (af i)
 budget _:=(aat _ _).bind (m:=1) fun _=>
  ((aat _ _).bind (m:=0) fun _=> .pure _ _)
end ServiceGJ
def Service.EP (svc:Service X₁ X₂ D Q A) (aa:ServiceGJ X₁ X₂ D Q A):Prop:=
 ∀(T:X₁⊕X₂→D) (q:Q),
  OracleComp.evalPure T (svc.run q)=OracleComp.evalPure T (aa.mM.run q)∧
   OracleComp.queriesWith T (svc.run q)=OracleComp.queriesWith T (aa.mM.run q)
end
section
variable (k:ℕ) (X₁ X₂ V Q A:Type) [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype A]
 [DecidableEq A]
variable {k X₁ X₂ V Q A}
namespace ParRun
variable {D:Type} (P:ParRun k X₁ X₂ V Q A)
 (step:(Fin k→D)→(EuclideanSpace ℂ (Fin k→V)≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k→V)))
 (svc:Service (Fin k→X₁) (Fin k→X₂) (Fin k→D) (Fin k→Q) (Fin k→A))
variable [DecidableEq X₁] [DecidableEq X₂]
end ParRun
namespace QAdversary
variable {Ch D:Type} [DecidableEq X₁] [DecidableEq X₂] (Adv:QAdversary X₁ X₂ V Q A Ch)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (svc:Service X₁ X₂ D Q A)
end QAdversary
end
section
variable {E P:Type} [Fintype E] [Fintype P]
end
section
variable {k:ℕ} {X₁ X₂ V Wb Wp:Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype Wb]
 [Fintype Wp] [DecidableEq X₁] [DecidableEq X₂]
end
section
variable {α:Type}
end
section
variable {k:ℕ} {X₁ X₂ V W Wb Q A:Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W]
 [Fintype Wb] [Fintype A] [DecidableEq A] [Inhabited A] [DecidableEq X₁] [DecidableEq X₂]
namespace QAttack
end QAttack
end
section
variable (X₁ X₂ V Q A:Type) [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype A] [DecidableEq A]
 [Inhabited A] [DecidableEq X₁] [DecidableEq X₂] [DecidableEq V]
def w0 (D:Type):Prop:=
 ∀(k:ℕ) (svc:ServiceGJ X₁ X₂ D Q A),svc.mM.Matches k (svc.eV k)
def Bl:Prop:=
 ∀(k:ℕ) (Ω:Type) [Fintype Ω] (μ:PMF Ω) (S:Ω→Finset (X₁⊕X₂)) (q:ℝ),
  (∀x,∑ω,(μ ω).toReal*(if x∈S ω then 1 else 0)≤q)→
   ∀z:PIdx k X₁ X₂,∑ω,(μ ω).toReal*(if z∈powSet k (S ω) then 1 else 0)≤k*q
end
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
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
theorem Cw [Fintype K] [Fintype R] [AddCommGroup K] [AddCommGroup R]:
 (foStep:JointReply K R⊕K→_)=transStep foEnc:=by
 funext d
 cases d<;>rfl
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
 [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [DecidableEq K] [DecidableEq CT]
 [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
 [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt]
def JF (pk:PK) (sk:SK) (σ:Sigma) (ab:Ciphertext CT Salt):
 ServiceGJ (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
  (JointReply K R⊕K) (Ciphertext CT Salt) (Option K) where
 gAt c:=if c=ab then none else
  (S.toScheme.pke.dec sk c.pke).map fun aa=>S.toScheme.jointInput pk aa c.salt
 jAt c af:=if c=ab then none else
  match S.toScheme.pke.dec sk c.pke,af with
  |none,_=>some ⟨S.toScheme.rejectionPrefix pk,σ,c⟩
  |some aa,some d=>
   if S.toScheme.pke.encDet pk aa (Sum.elim id (fun _=>⟨0,0⟩) d).coins=c.pke then none
   else some ⟨S.toScheme.rejectionPrefix pk,σ,c⟩
  |some _,none=>none
 reply c af ag:=if c=ab then none else
  match S.toScheme.pke.dec sk c.pke,af with
  |some aa,some d=>
   if S.toScheme.pke.encDet pk aa (Sum.elim id (fun _=>⟨0,0⟩) d).coins=c.pke then
    some (Sum.elim id (fun _=>⟨0,0⟩) d).key
   else some ((ag.map (Sum.elim (fun _=>0) id)).getD 0)
  |_,_=>some ((ag.map (Sum.elim (fun _=>0) id)).getD 0)
def zO (pk:PK) (sk:SK)
 (t:(i:TableIdx JointPrefix M Salt RejectPrefix Sigma CT)→
  TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i)
 (ab:Ciphertext CT Salt):
 ServiceGJ (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
  (JointReply K R⊕K) (Ciphertext CT Salt) (Option K) where
 gAt c:=if c=ab then none else
  (S.toScheme.pke.dec sk c.pke).map fun aa=>S.toScheme.jointInput pk aa c.salt
 jAt _ _:=none
 reply c af _:=if c=ab then none else
  match S.toScheme.pke.dec sk c.pke,af with
  |some aa,some d=>
   if S.toScheme.pke.encDet pk aa (Sum.elim id (fun _=>⟨0,0⟩) d).coins=c.pke then
    some (Sum.elim id (fun _=>⟨0,0⟩) d).key
   else some (ldOfTable t c)
  |_,_=>some (ldOfTable t c)
omit [AddCommGroup K] [AddCommGroup R] in
def OM
 (t:(i:TableIdx JointPrefix M Salt RejectPrefix Sigma CT)→
  TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i)
 (aa:Ciphertext CT Salt):
 ServiceGJ (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
  (JointReply K R⊕K) (Ciphertext CT Salt) (Option K) where
 gAt _:=none
 jAt _ _:=none
 reply c _ _:=if c=aa then none else some (ldOfTable t c)
def Cl:Prop:=
 (∀(pk:PK) (sk:SK) (σ:Sigma) (aa:Ciphertext CT Salt),
  (S.qService pk sk σ aa).EP (S.JF pk sk σ aa))∧
  (∀(pk:PK) (sk:SK)
   (t:(i:TableIdx JointPrefix M Salt RejectPrefix Sigma CT)→
    TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i)
   (aa:Ciphertext CT Salt),
   (S.qG1Service pk sk t aa).EP (S.zO pk sk t aa))∧
  (∀(t:(i:TableIdx JointPrefix M Salt RejectPrefix Sigma CT)→
   TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i)
   (aa:Ciphertext CT Salt),
   (g5Service t aa).EP (OM t aa))
def OE : Prop :=
 ∀ (A : QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (k af aa ab : ℕ)
  (P : KEM.Challenge PK (Ciphertext CT Salt) K →
   QPar k JointPrefix M Salt RejectPrefix Sigma CT K R),
  Presents k foEnc A P → (∀ ag, (P ag).QueryBounded af aa ab) →
  A.QueryBounded (k * af) (k * aa) (k * ab) → S.UniformSamplers →
  ∀ p : ℝ, (∀ s, (ProbComp.eval S.sampleSigma s).toReal ≤ p) →
   |guessWin (S.qG0RGame A) - guessWin (S.qG1Game A)| ≤ seedTerm aa (k * p)
def OB [Nonempty M]:Prop:=
 ∀(A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (k ab af aa:ℕ)
  (P:KEM.Challenge PK (Ciphertext CT Salt) K→
   QPar k JointPrefix M Salt RejectPrefix Sigma CT K R),
  0<k→Presents k foEnc A P→(∀ag,(P ag).QueryBounded ab af aa)→
  A.QueryBounded (k*ab) (k*af) (k*aa)→S.UniformSamplers→
  ∀δ:ℝ,S.toScheme.pke.DeltaCorrect δ→
   |guessWin (S.qG1Game A)-guessWin (S.qG2Game A)| ≤
    4*(ab+aa+1)*Real.sqrt (k*δ)
def OC [Nonempty M]:Prop:=
 ∀(A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (k aa af ab:ℕ)
  (P:KEM.Challenge PK (Ciphertext CT Salt) K→
   QPar k JointPrefix M Salt RejectPrefix Sigma CT K R),
  0<k→Presents k foEnc A P→(∀ag,(P ag).QueryBounded aa af ab)→
  A.QueryBounded (k*aa) (k*af) (k*ab)→S.UniformSamplers→
  ∀δ:ℝ,S.toScheme.pke.DeltaCorrect δ→
   |guessWin (S.qG4Game A)-S.qG5Win A| ≤4*(aa+1)*Real.sqrt (k*δ)
def Oy:Prop:=
 ∀(A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (k aa af ab:ℕ)
  (P:KEM.Challenge PK (Ciphertext CT Salt) K→
   QPar k JointPrefix M Salt RejectPrefix Sigma CT K R),
  Presents k foEnc A P→(∀ag,(P ag).QueryBounded aa af ab)→
  A.QueryBounded (k*aa) (k*af) (k*ab)→S.UniformSamplers→
   |S.qG5Win A-1/2| ≤
    2*Real.sqrt ((aa+1)*S.AO (fX _ _ _ _ _ _ _ _) A)
def btD [Nonempty M]:Prop:=
 ∀(k aa af ab:ℕ) (ai:PolyTable (JointInput JointPrefix M Salt) R)
  (ak:PolyTable (Ciphertext CT Salt) K)
  (al:PolyTable (RejectionInput RejectPrefix Sigma CT Salt) K)
  (aj:PolyTable (JointInput JointPrefix M Salt) (K×R))
  (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R)
  (P:KEM.Challenge PK (Ciphertext CT Salt) K→
   QPar k JointPrefix M Salt RejectPrefix Sigma CT K R),
  0<k→Presents k foEnc A P→(∀ah,(P ah).QueryBounded aa af ab)→
  A.QueryBounded (k*aa) (k*af) (k*ab)→S.UniformSamplers→
  ∀(p ag δ ε:ℝ),(∀s,(ProbComp.eval S.sampleSigma s).toReal≤p)→
   (∀m,(ProbComp.eval S.sampleMsg m).toReal≤ag)→
   S.toScheme.pke.DeltaCorrect δ→S.toScheme.pke.CollisionBound ε→
   S.qIndCcaAdvantage A≤hopsBound aa af ab (k*p) (k*δ)+
    challengeBound aa
     (S.toScheme.pke.qCpaAdvantage
      (S.qCpaReduction (polyBSim (k*aa) (k*af) (k*ab) ai ak al aj) A))
     (k*ag) (Fintype.card M) ε
end JointKEM
end Gamgee.SaltedFO
end
end
section
@[expose] public section
namespace Cslib.Quantum.QROM
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
section
variable {α H A:Type} {k:ℕ}
def TagIter.vP (b : H) (t : Tag) : (l : List α) → TagIter H l
 | [] => b
 | _ :: l => (vP b t l, t)
@[simp] theorem TagIter.bMb (b : H) (t : Tag) (l : List α) :
 base l (vP b t l) = b := by
 induction l <;> simp [vP, base, *]
def RepIter.mL (b : H) (r : Fin k → A) : (l : List (Fin k)) → RepIter H A l
 | [] => b
 | i :: l => (mL b r l, r i)
@[simp] theorem RepIter.bL_ (b : H) (r : Fin k → A) (l : List (Fin k)) :
 base l (mL b r l) = b := by
 induction l <;> simp [mL, base, *]
theorem RepIter.aq6 [Inhabited A] (b:H) (r:Fin k→A)
 (l:List (Fin k)) (i:Fin k) (aa:i∈l):collect l (mL b r l) i=r i:=by
 induction l with
 |nil=>simp at aa
 |cons j l ab=>
  by_cases h:i=j
  ·subst j;simp [mL,collect]
  ·simp [mL,collect,Function.update_of_ne h,ab ((List.mem_cons.mp aa).resolve_left h)]
@[simp] theorem RepIter.bMa [Inhabited A] (b:H) (r:Fin k→A):
 collect (List.finRange k) (mL b r _)=r:=
 funext fun i=>aq6 b r _ i (List.mem_finRange i)
theorem RepIter.aq8 (b:H) (r s:Fin k→A) (l:List (Fin k))
 (aa: ∀i∈l,r i=s i):mL b r l=mL b s l:=by
 induction l with
 |nil=>rfl
 |cons i l af=>
  exact Prod.ext (af fun j ab=>aa j (List.mem_cons_of_mem _ ab))
   (aa i List.mem_cons_self)
theorem RepIter.aq7 [Inhabited A] (l:List (Fin k)) (ag:l.Nodup)
 (h:RepIter H A l):mL (base l h) (collect l h) l=h:=by
 induction l with
 |nil=>rfl
 |cons i l ai=>
  obtain ⟨p,r⟩:=h
  obtain ⟨aa,ah⟩:=List.nodup_cons.mp ag
  apply Prod.ext
  ·refine (aq8 _ _ (collect l p) l ?_).trans (ai ah p)
   intro j ab
   have af:j≠i:=fun e=>aa (e▸ab)
   simp [collect,Function.update_of_ne af]
  ·simp [mL,collect]
end
section
variable {k:ℕ} {X₁ X₂ V W Wb Q A D:Type} [Fintype X₁] [Fintype X₂] [Fintype V]
 [Fintype W] [Fintype Wb] [Fintype A] [DecidableEq A] [Inhabited A]
 [DecidableEq X₁] [DecidableEq X₂] [DecidableEq V]
local notation "bOz" =>QAttack (Fin k→X₁) (Fin k→X₂) (Fin k→V) W (Fin k→Q) (Fin k→A)
local notation "bOA"  =>PIdx k X₁ X₂×(Fin k→V)×W
local notation "bOB" =>ValueState (PIdx k X₁ X₂) (Fin k→V) W
def QAttack.embSeq : {B : Type} → [Fintype B] → (a : bOz B) → B → a.histSeq
  | _, _, .start, _ => ()
  | _, _, .gate (instB := _) p _, b => p.embSeq b
  | _, _, .query (instB := _) p t _ _, b => TagIter.vP (p.embSeq b.1, b.2) t _
  | _, _, .measure (instB := _) (instM := _) (decM := _) p _, b => (p.embSeq b.1, b.2)
  | _, _, .classical (instB := _) p _, b => RepIter.mL (p.embSeq b.1) b.2 _
@[simp] theorem QAttack.aqX {B : Type} [Fintype B] (a : bOz B) (b : B) :
    a.projSeq (a.embSeq b) = b := by
  induction a with
  | start => rfl
  | gate p g aa => exact aa b
  | query p t af g aa => simp [projSeq, embSeq, aa]
  | measure p ag aa => exact Prod.ext (aa _) rfl
  | classical p ab aa => simp [projSeq, embSeq, aa]
open Classical in
theorem QAttack.aan {B : Type} [Fintype B] (a : bOz B) (f : B → ℝ) :
    ∑ h, (if a.embSeq (a.projSeq h) = h then f (a.projSeq h) else 0) = ∑ b, f b := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_nbij' a.projSeq a.embSeq (fun _ _ => mem_univ _)
    (fun b _ => by simp) (fun h aa => (mem_filter.mp aa).2)
    (fun b _ => a.aqX b) (fun _ _ => rfl)
variable (lay:Wb≃PIdx k X₁ X₂×(Fin k→V)×W) (e:(X₁⊕X₂)×V)
theorem z9 {α β:Type} [Fintype α] [Fintype β] (f:α≃β)
 (φ:EuclideanSpace ℂ β) (x:α):((reindex f).symm φ).ofLp x=φ.ofLp (f x):=by
 unfold reindex
 rw [LinearIsometryEquiv.piLpCongrLeft_symm]
 rfl
@[simp] theorem KP (φ : bOB) (x : (X₁ ⊕ X₂) × V × Wb) :
    (embP lay e φ).ofLp x = if (x.1, x.2.1) = e then φ.ofLp (lay x.2.2) else 0 := by
  change ((reindex (seqEquiv lay)).symm (embSlice e φ)).ofLp x = _
  rw [z9]
  rfl
@[simp] theorem aaC (g : bOB →ₗᵢ[ℂ] bOB) (φ : bOB) :
    liftP lay g (embP lay e φ) = embP lay e (g φ) := by
  have aa (u : (X₁ ⊕ X₂) × V) :
      sliceAt u (embSlice e φ) = if u = e then φ else 0 := by
    ext p
    change (if u = e then φ.ofLp p else 0) = _
    split_ifs <;> rfl
  let f := reindex (seqEquiv lay)
  change f.symm (liftSlice g (f (f.symm (embSlice e φ)))) = f.symm (embSlice e (g φ))
  rw [f.apply_symm_apply]
  apply congrArg f.symm
  ext x
  change (g (sliceAt x.1 (embSlice e φ))).ofLp x.2 =
    if x.1 = e then (g φ).ofLp x.2 else 0
  rw [aa]
  split_ifs <;> simp
@[simp] theorem aaF (R : bOA  → Prop) [DecidablePred R] (φ : bOB) :
    projOutcomes (fun x => R (lay x.2.2)) (embP lay e φ) =
      embP lay e (projOutcomes R φ) := by
  ext x
  simp only [projOutcomes_apply, KP]
  split_ifs <;> rfl
def CX (x₁:X₁) (x₂:X₂):Tag→X₁⊕X₂
 | .g=> .inl x₁
 | .j=> .inr x₂
@[simp] theorem ark (x₁ : X₁) (x₂ : X₂) (t : Tag) (v : V) (φ : bOB) :
    flipG (Wb := Wb) (V := V) x₁ x₂ t (embP lay (.inl x₁, v) φ) =
      embP lay (CX x₁ x₂ t, v) φ := by
  cases t with
  | g => rfl
  | j =>
    ext ⟨x, u, w⟩
    change (embP lay (Sum.inl x₁, v) φ).ofLp (Equiv.swap (.inl x₁) (.inr x₂) x, u, w) = _
    simp [CX, Equiv.swap_apply_eq_iff]
@[simp] theorem arl (x₁ : X₁) (x₂ : X₂) (t : Tag) (v : V) (φ : bOB) :
    flipG (Wb := Wb) (V := V) x₁ x₂ t (embP lay (CX x₁ x₂ t, v) φ) =
      embP lay (.inl x₁, v) φ := by
  cases t with
  | g => rfl
  | j =>
    ext ⟨x, u, w⟩
    change (embP lay (Sum.inr x₂, v) φ).ofLp (Equiv.swap (.inl x₁) (.inr x₂) x, u, w) = _
    simp [Equiv.swap_apply_eq_iff]
theorem arH (R : bOA  → Prop) [DecidablePred R] (φ : bOB) :
    ∑ x : (X₁ ⊕ X₂) × V × Wb, (if R (lay x.2.2) then ‖(embP lay e φ).ofLp x‖ ^ 2 else 0) =
      ∑ y, if R y then ‖φ.ofLp y‖ ^ 2 else 0 := by
  refine (Fintype.sum_equiv (seqEquiv lay) _
    (fun p => if p.1 = e then (if R p.2 then ‖φ.ofLp p.2‖ ^ 2 else 0) else 0) ?_).trans ?_
  · intro x
    change _ = if (x.1, x.2.1) = e then _ else _
    rw [KP]
    split_ifs <;> simp_all [seqEquiv]
  · rw [Fintype.sum_prod_type, Fintype.sum_eq_single e] <;> simp_all
variable [AddCommGroup V] (enc:D→V) (T:X₁⊕X₂→D) (S:Finset (X₁⊕X₂))
noncomputable def y4 (l : List (Fin k)) (φ : bOB) : bOB :=
  WithLp.toLp 2 fun ⟨z, aa, w⟩ =>
    if ∃ i ∈ l, coordOf z i ∈ S then 0 else
      φ.ofLp (z, fun i => if i ∈ l then aa i - enc (T (coordOf z i)) else aa i, w)
@[simp] theorem arv (φ : bOB) : y4 enc T S [] φ = φ := by
  ext ⟨z, aa, w⟩
  simp [y4]
theorem aru (φ : bOB) : y4 enc T S (List.finRange k) φ =
    valueOracle (parStep k enc) (powTable k T) (O2H.projNotS (powSet k S) φ) := by
  ext ⟨z, ab, w⟩
  by_cases aa : ∃ i, coordOf z i ∈ S <;>
    simp [-not_exists, aa, y4, parStep, powTable, O2H.projNotS, powSet, Pi.sub_def]
@[simp] theorem aaD : powSet (X₁ := X₁) (X₂ := X₂) k ∅ = ∅ := by
 ext z
 simp [powSet]
variable {H:Type} [Fintype H] (svc:Service X₁ X₂ D Q A)
local notation "bOC" =>ValueState (X₁⊕X₂) V Wb
theorem RepIter.aq9 (b:H) (r:Fin k→A) (i:Fin k) (l:List (Fin k))
 (h:RepIter H A l) (a:A):mL b r (i::l)=(h,a)↔mL b r l=h∧r i=a:=
 Prod.mk.injEq .. |>.to_iff
theorem TagIter.arh (b:H) (t:Tag) (i:Fin k) (l:List (Fin k))
 (h:TagIter H l) (aa:Tag):vP b t (i::l)=(h,aa)↔vP b t l=h∧t=aa:=
 Prod.mk.injEq .. |>.to_iff
open Classical in
theorem QAttack.aq0 (aa : H → Fin k → Q) (p : QAttack X₁ X₂ V Wb Q A H)
    (ψ : bOC) (l : List (Fin k)) (h : RepIter H A l) :
    ((classicalChain aa p l).toPrefix svc).statePunct (transStep enc) ψ T S h =
    if RepIter.mL (RepIter.base l h)
        (fun i => OracleComp.evalPure T (svc.run (aa (RepIter.base l h) i))) l = h
    then (p.toPrefix svc).statePunct (transStep enc) ψ T S (RepIter.base l h) else 0 := by
  induction l with
  | nil =>
    simp only [RepIter.mL, RepIter.base, ite_true, eq_self]
    rfl
  | cons i l ab =>
    obtain ⟨h, r⟩ := h
    simp only [classicalChain, QAttack.toPrefix, MeasuredPrefix.statePunct, RepIter.base,
      RepIter.aq9, ab]
    split_ifs <;> first | rfl | tauto
theorem RepIter.aq_ (h:RepIter H A (List.finRange k)) (b:H) (r:Fin k→A):
 RepIter.mL b r (List.finRange k)=h↔
  b=RepIter.base _ h∧r=RepIter.collect _ h:=by
 constructor
 ·rintro rfl
  simp
 ·rintro ⟨rfl,rfl⟩
  exact RepIter.aq7 _ (List.nodup_finRange _) h
theorem Rj (i : Fin k) (φ : bOC) (x : X₁ ⊕ X₂) (v : V) (p : bOA ) :
    (swapG lay i φ).ofLp (x, v, lay.symm p) =
      let q := swapCoreFun i (x, v, p)
      φ.ofLp (q.1, q.2.1, lay.symm q.2.2) := by
  unfold swapG conjG
  change ((reindex _).symm _).ofLp _ = _
  rw [z9]
  change (let q := swapCoreFun i (x, v, lay (lay.symm p))
          ; φ.ofLp (q.1, q.2.1, lay.symm q.2.2)) = _
  rw [lay.apply_symm_apply]
@[simp] theorem bMe (i : Fin k) (φ : bOC) : swapG lay i (swapG lay i φ) = φ := by
  ext ⟨x, v, aa⟩
  obtain ⟨p, rfl⟩ := lay.symm.surjective aa
  simp only [Rj]
  exact congrArg (fun q => φ.ofLp (q.1, q.2.1, lay.symm q.2.2))
    (swapCoreFun_involutive i (x, v, p))
theorem ary (i : Fin k) (φ : bOB) (aa : Tag) :
    projOutcomes (fun x => tagOf x.1 = aa) (swapG lay i (embP lay e φ)) =
    if tagOf e.1 = aa then swapG lay i (embP lay e φ) else 0 := by
  ext ⟨x, u, ab⟩
  obtain ⟨⟨z, af, w⟩, rfl⟩ := lay.symm.surjective ab
  rw [projOutcomes_apply]
  obtain ⟨a, v⟩ := e
  cases a <;> cases x <;> cases z <;> cases aa <;>
    simp [tagOf, Rj, swapCoreFun, KP]
noncomputable def KS (i : Fin k) (φ : bOB) : bOB :=
  WithLp.toLp 2 fun ⟨z, aa, w⟩ => if coordOf z i ∈ S then 0 else
    φ.ofLp (z, Function.update aa i (aa i - enc (T (coordOf z i))), w)
theorem arI (i : Fin k) (φ : bOB)
    (af : ∀ (z : PIdx k X₁ X₂) aa w, sideOf z ≠ tagOf e.1 → φ.ofLp (z, aa, w) = 0) :
    swapG lay i (valueOracle (transStep enc) T (O2H.projNotS S (swapG lay i (embP lay e φ)))) =
      embP lay e (KS enc T S i φ) := by
  ext ⟨x, u, ab⟩
  obtain ⟨⟨z, aa, w⟩, rfl⟩ := lay.symm.surjective ab
  obtain ⟨a, v⟩ := e
  cases a <;> cases x <;> cases z <;>
    simp [Rj, swapCoreFun, transStep, O2H.projNotS, KP, KS, coordOf] <;>
      split_ifs <;> simp_all [tagOf, sideOf]
theorem arz (i : Fin k) (l : List (Fin k)) (ag : i ∉ l) (φ : bOB) :
    KS enc T S i (y4 enc T S l φ) = y4 enc T S (i :: l) φ := by
  ext ⟨z, ai, w⟩
  have af : (∃ j ∈ i :: l, coordOf z j ∈ S) ↔ coordOf z i ∈ S ∨ ∃ j ∈ l, coordOf z j ∈ S := by
    simp
  simp only [KS, y4, WithLp.ofLp_toLp, af]
  by_cases aa : coordOf z i ∈ S
  · simp [aa]
  by_cases ab : ∃ j ∈ l, coordOf z j ∈ S
  · simp [aa, ab]
  simp only [aa, ab, or_self, ↓reduceIte]
  apply congrArg (fun u : Fin k → V => φ.ofLp (z, u, w))
  funext j
  by_cases ah : j = i
  · subst j; simp [ag]
  · simp [ah, Function.update_of_ne]
theorem arw (l : List (Fin k)) (φ : bOB) (t : Tag)
    (ab : ∀ (z : PIdx k X₁ X₂) aa w, sideOf z ≠ t → φ.ofLp (z, aa, w) = 0)
    (z : PIdx k X₁ X₂) (aa : Fin k → V) (w : W) (af : sideOf z ≠ t) :
    (y4 enc T S l φ).ofLp (z, aa, w) = 0 := by
  simp [y4, ab z _ w af]
@[simp] theorem arJ (x₁:X₁) (x₂:X₂) (t:Tag):
 tagOf (CX x₁ x₂ t)=t:=by cases t<;>rfl
open Classical in
theorem QAttack.aq1 (t : Tag) (ht : tagOf e.1 = t) (aa : H → Bool)
    (p : QAttack X₁ X₂ V Wb Q A H) (ψ : bOC) (φ : H → bOB)
    (an : ∀ b, (p.toPrefix svc).statePunct (transStep enc) ψ T S b = embP lay e (φ b))
    (ao : ∀ b, aa b = true → ∀ (z : PIdx k X₁ X₂) af w,
      sideOf z ≠ t → (φ b).ofLp (z, af, w) = 0)
    (l : List (Fin k)) (al : l.Nodup) (h : TagIter H l) :
    ((queryChain t aa (swapG lay) p l).toPrefix svc).statePunct (transStep enc) ψ T S h =
    if TagIter.vP (TagIter.base l h) t l = h then embP lay e
      (if aa (TagIter.base l h) then y4 enc T S l (φ (TagIter.base l h))
       else φ (TagIter.base l h)) else 0 := by
  induction l with
  | nil =>
    simp only [queryChain, TagIter.vP, TagIter.base, eq_self, ite_true, arv, ite_self]
    exact an h
  | cons i l ar =>
    obtain ⟨b, ai⟩ := h
    obtain ⟨aj, ak⟩ := List.nodup_cons.mp al
    simp only [queryChain, QAttack.toPrefix, MeasuredPrefix.statePunct, TagIter.base,
      TagIter.arh, ar ak b]
    by_cases ag : TagIter.vP (TagIter.base l b) t l = b
    · simp only [ag, true_and, ↓reduceIte, ary, ht]
      by_cases ah : t = ai
      · subst ai
        by_cases ab : aa (TagIter.base l b) = true
        · simp only [ab, decide_true, Bool.and_self, ↓reduceIte]
          rw [arI, arz _ _ _ _ _ aj]
          intro z af w aq
          exact arw _ _ _ _ _ t (ao _ ab) z af w (ht ▸ aq)
        · simp [ab]
      · simp [ah, Ne.symm ah]
    · simp [ag]
theorem TagIter.ari {β:Type} (l:List β) (h:TagIter H l) (b:H) (t:Tag):
 TagIter.vP b t l=h↔b=TagIter.base l h∧TagIter.vP (TagIter.base l h) t l=h:=by
 constructor
 ·rintro rfl
  simp
 ·rintro ⟨rfl,e⟩
  exact e
@[simp] theorem aaI (z:PIdx k X₁ X₂):sideOf z=tagOf z:=by cases z<;>rfl
variable (svc':Service (Fin k→X₁) (Fin k→X₂) (Fin k→D) (Fin k→Q) (Fin k→A))
 (hM:svc.Matches k svc') (x₁:X₁) (x₂:X₂) (v:V)
include hM
open Classical in
theorem QAttack.aal (ψ : bOB) {B : Type} [Fintype B] (a : bOz B) (h : a.histSeq) :
    ((a.seq lay x₁ x₂).toPrefix svc).statePunct (transStep enc)
        (embP lay (.inl x₁, v) ψ) T S h =
    embP lay (.inl x₁, v) (if a.embSeq (a.projSeq h) = h then
      (a.toPrefix svc').statePunct (parStep k enc) ψ (powTable k T) (powSet k S) (a.projSeq h)
      else 0) := by
  induction a with
  | start =>
    cases h
    simp [seq, toPrefix, MeasuredPrefix.statePunct, embSeq, projSeq]; tauto
  | gate p g aa =>
    simp only [seq, toPrefix, MeasuredPrefix.statePunct, embSeq, projSeq]
    erw [aa, aaC]
    split_ifs <;> simp only [map_zero] <;> contradiction
  | measure p aw aa =>
    dsimp only [histSeq, histSeqFintype] at h ⊢
    obtain ⟨b, m⟩ := h
    simp only [seq, toPrefix, MeasuredPrefix.statePunct, embSeq, projSeq]
    erw [aa b, aaF lay _ (fun y => aw (p.projSeq b) y = m)]
    by_cases ag : p.embSeq (p.projSeq b) = b <;> simp [ag, Prod.mk.injEq]
  | classical p ay aa =>
    dsimp only [histSeq, histSeqFintype] at h ⊢
    simp only [seq, embSeq, projSeq]
    erw [aq0]
    simp only [RepIter.aq_]
    erw [aa]
    simp only [toPrefix, MeasuredPrefix.statePunct, hM T, true_and, and_true]
    split_ifs <;> simp only [map_zero]
  | query p t ai g aa =>
    dsimp only [histSeq, histSeqFintype] at h ⊢
    let f := fun b : p.histSeq => if p.embSeq (p.projSeq b) = b then
      (p.toPrefix svc').statePunct (parStep k enc) ψ (powTable k T) (powSet k S) (p.projSeq b)
      else 0
    let ab := fun b : p.histSeq × Tag => projOutcomes (fun y : bOA  => sideOf y.1 = b.2) (f b.1)
    let af := fun b : p.histSeq × Tag => ai (p.projSeq b.1) && decide (b.2 = t)
    let ak := (p.seq lay x₁ x₂).gate (fun _ => flipG x₁ x₂ t)
    let ah := ak.measure fun _ x => sideOf (lay x.2.2).1
    have au (b : p.histSeq × Tag) : (ah.toPrefix svc).statePunct (transStep enc)
        (embP lay (.inl x₁, v) ψ) T S b = embP lay (CX x₁ x₂ t, v) (ab b) := by
      obtain ⟨b, m⟩ := b
      simp only [ah, ak, toPrefix, MeasuredPrefix.statePunct]
      erw [aa b, ark, aaF lay _ (fun y => sideOf y.1 = m)]
    have av (b : p.histSeq × Tag) (an : af b = true) (z : PIdx k X₁ X₂)
        (ax : Fin k → V) (w : W) (aj : sideOf z ≠ t) : (ab b).ofLp (z, ax, w) = 0 := by
      have ht : b.2 = t := of_decide_eq_true (Bool.and_eq_true_iff.mp an).2
      rw [aaI] at aj
      simp [ab, projOutcomes_apply, ht, aj]
    have al := aq1 lay (CX x₁ x₂ t, v) enc T S svc t
      (arJ _ _ _) af ah _ ab au av _ (List.nodup_finRange _) h
    simp only [seq, embSeq, projSeq, toPrefix, MeasuredPrefix.statePunct]
    erw [al]
    let b := TagIter.base (List.finRange k) h
    have ag : TagIter.vP (p.embSeq (p.projSeq b.1), b.2) t (List.finRange k) = h ↔
        p.embSeq (p.projSeq b.1) = b.1 ∧ TagIter.vP b t (List.finRange k) = h := by
      refine (TagIter.ari _ h _ t).trans ?_
      apply and_congr _ Iff.rfl
      exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩
    by_cases ao : p.embSeq (p.projSeq b.1) = b.1 <;>
      by_cases aq : TagIter.vP b t (List.finRange k) = h <;>
      by_cases ar : af b = true <;>
      simp only [show TagIter.base (List.finRange k) h = b from rfl, ag, ao, aq, ar, ab, f,
        show (ai (p.projSeq b.1) && decide (b.2 = t)) = af b from rfl,
        aru, aaI, ↓reduceIte, and_true, false_and, map_zero,
        Bool.false_eq_true]
    all_goals
      change liftP lay _ (flipG x₁ x₂ t (embP lay (CX x₁ x₂ t, v) _)) = _
      rw [arl, aaC]
theorem QAttack.aqS (ψ : bOB) {B : Type} [Fintype B] (a : bOz B) :
    ((a.seq lay x₁ x₂).toPrefix svc).findProbSC (transStep enc) (embP lay (.inl x₁, v) ψ) T S =
      (a.toPrefix svc').findProbSC (parStep k enc) ψ (powTable k T) (powSet k S) := by
  unfold MeasuredPrefix.findProbSC
  congr 1
  refine Eq.trans ?_ (a.aan (fun b =>
    ‖(a.toPrefix svc').statePunct (parStep k enc) ψ (powTable k T) (powSet k S) b‖ ^ 2))
  apply sum_congr rfl
  intro h _
  rw [aal lay enc T S svc svc' hM x₁ x₂ v, LinearIsometry.norm_map]
  split_ifs <;> simp
open Classical in
theorem QAttack.aqY (ψ : bOB) {B : Type} [Fintype B] (a : bOz B) (g : B → bOA  → Bool) :
    ((a.seq lay x₁ x₂).toPrefix svc).rightProbSC (transStep enc) (embP lay (.inl x₁, v) ψ) T S
      (univ.filter fun p => g (a.projSeq p.1) (lay p.2.2.2)) =
    (a.toPrefix svc').rightProbSC (parStep k enc) ψ (powTable k T) (powSet k S)
      (univ.filter fun p => g p.1 p.2) := by
  unfold MeasuredPrefix.rightProbSC measureProb
  simp only [MeasuredPrefix.y2, Finset.sum_filter, WithLp.ofLp_toLp]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (a.aan (fun b => ∑ y, if g b y then
    ‖((a.toPrefix svc').statePunct (parStep k enc) ψ (powTable k T) (powSet k S) b).ofLp y‖ ^ 2
    else 0))
  apply sum_congr rfl
  intro h _
  simp only [aal lay enc T S svc svc' hM x₁ x₂ v]
  by_cases aa : a.embSeq (a.projSeq h) = h
  · simp only [aa, ↓reduceIte]
    exact arH lay _ (fun y => g (a.projSeq h) y = true) _
  · simp [aa]
end
theorem aaH {ι D V W B : Type} [Fintype ι] [Fintype V] [Fintype W]
 [Fintype B] [DecidableEq ι] (p : MeasuredPrefix ι D V W B)
 (step : D → EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)
 (ψ : ValueState ι V W) (T : ι → D) :
 p.punctVec step ψ T ∅ = p.outcomeIsometry step T ψ := by
 simp only [MeasuredPrefix.y2, MeasuredPrefix.g8,
  MeasuredPrefix.aqb]
section
variable (X₁ X₂ V Q A:Type) [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype A]
 [DecidableEq A] [Inhabited A] [DecidableEq X₁] [DecidableEq X₂] [DecidableEq V]
theorem bMc [AddCommGroup V] (D : Type) : SeqPresents X₁ X₂ V Q A D := by
  intro k enc Ch P x₁ x₂ v svc svc' hM T aa
  have ab := fun S => P.prog.aqY seqLay enc T S svc svc' hM x₁ x₂ v
    (P.init aa) (P.guess aa)
  constructor
  · have h := ab ∅
    simp only [aaD, MeasuredPrefix.rightProbSC, aaH] at h
    exact h
  · intro S
    exact ⟨P.prog.aqS seqLay enc T S svc svc' hM x₁ x₂ v (P.init aa), ab S⟩
end
open Finset
section
variable {k:ℕ} {X₁ X₂ V Wb Q A:Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype Wb]
 [Fintype A] [DecidableEq A]
variable {W:Type} [Fintype W] [Inhabited A] [DecidableEq X₁] [DecidableEq X₂]
end
section
variable {X₁ X₂:Type} [Fintype X₁] [Fintype X₂] [DecidableEq X₁] [DecidableEq X₂]
theorem arp (k:ℕ) (S:Finset (X₁⊕X₂)) (z:PIdx k X₁ X₂):
 (if z∈powSet k S then (1:ℝ) else 0)≤
  ∑i:Fin k,(if coordOf z i∈S then (1:ℝ) else 0):=by
 by_cases aa:z∈powSet k S
 ·obtain ⟨i,ab⟩: ∃i,coordOf z i∈S:=by simpa [powSet] using aa
  rw [if_pos aa]
  calc (1:ℝ)=(if coordOf z i∈S then (1:ℝ) else 0):=by rw [if_pos ab]
   _≤ ∑j:Fin k,(if coordOf z j∈S then (1:ℝ) else 0):=
    Finset.single_le_sum (f:=fun j=>if coordOf z j∈S then (1:ℝ) else 0)
     (fun j _=>by split_ifs<;>norm_num) (mem_univ i)
 ·rw [if_neg aa]
  exact Finset.sum_nonneg fun j _=>by split_ifs<;>norm_num
end
theorem arx (X₁ X₂:Type) [Fintype X₁] [Fintype X₂] [DecidableEq X₁]
 [DecidableEq X₂]:Bl X₁ X₂:=by
 intro k Ω _ μ S q hq z
 calc∑ω,(μ ω).toReal*(if z∈powSet k (S ω) then 1 else 0)
  ≤ ∑ω,(μ ω).toReal* ∑i:Fin k,(if coordOf z i∈S ω then (1:ℝ) else 0):=
   Finset.sum_le_sum fun ω _=>
    mul_le_mul_of_nonneg_left (arp k (S ω) z) ENNReal.toReal_nonneg
  _= ∑i:Fin k,∑ω,(μ ω).toReal*(if coordOf z i∈S ω then (1:ℝ) else 0):=by
   simp_rw [Finset.mul_sum]
   exact Finset.sum_comm
  _≤ ∑_i:Fin k,q:=Finset.sum_le_sum fun i _=>hq (coordOf z i)
  _=k*q:=by simp
section
variable {X₁ X₂ D Q A:Type}
namespace ServiceGJ
theorem arc (T:X₁⊕X₂→D) (o:Option X₁):
 OracleComp.evalPure T (iM (o.map Sum.inl))=o.map fun x=>T (Sum.inl x):=by
 cases o<;>simp [iM]
theorem ard (T:X₁⊕X₂→D) (o:Option X₂):
 OracleComp.evalPure T (iM (o.map Sum.inr))=o.map fun x=>T (Sum.inr x):=by
 cases o<;>simp [iM]
theorem aaq {k:ℕ} {X:Type} (af:(Fin k→X)→PIdx k X₁ X₂)
 (ab:X→X₁⊕X₂) (ah: ∀ag i,coordOf (af ag) i=ab (ag i))
 (T:X₁⊕X₂→D) (aa:Fin k→Option X):
 OracleComp.evalPure (powTable k T) (vO (D:=D) af aa)=
  fun i=>(aa i).map fun x=>T (ab x):=by
 unfold vO
 split
 ·rename_i h
  funext i
  have ai:aa i=none:=by
   by_contra aj
   obtain ⟨x,ak⟩:=Option.ne_none_iff_exists'.mp aj
   have:(List.finRange k).findSome? aa≠none:=by
    rw [Ne,List.findSome?_eq_none_iff]
    push Not
    exact ⟨i,List.mem_finRange i,by rw [ak];simp⟩
   exact this h
  simp [ai]
 ·rename_i al _
  funext i
  simp only [OracleComp.evalPure_map,OracleComp.evalPure_query,powTable,ah]
  cases aa i<;>simp
end ServiceGJ
end
theorem ars (X₁ X₂ Q A D:Type):w0 X₁ X₂ Q A D:=by
 intro k svc T aa
 simp only [ServiceGJ.eV,ServiceGJ.mM,OracleComp.evalPure_bind,
  OracleComp.evalPure_pure]
 rw [ServiceGJ.aaq Sum.inl Sum.inl (fun _ _=>rfl)]
 rw [ServiceGJ.aaq Sum.inr Sum.inr (fun _ _=>rfl)]
 funext i
 rw [ServiceGJ.arc,ServiceGJ.ard]
section
variable {X₁ X₂ V W Q A:Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W]
 [Fintype A] [DecidableEq A]
local notation "bOD"     =>(X₁⊕X₂)×V×W
local notation "bOE"    =>PIdx 1 X₁ X₂×(Fin 1→V)×W
local notation "bOF"       =>ValueState (X₁⊕X₂) V W
def dT : bOE    ≃ bOD     :=
  ((Equiv.funUnique (Fin 1) X₁).sumCongr (Equiv.funUnique (Fin 1) X₂)).prodCongr
    ((Equiv.funUnique (Fin 1) V).prodCongr (Equiv.refl W))
theorem aau (z:PIdx 1 X₁ X₂) (v:Fin 1→V) (w:W):
 dT (z,v,w)=(coordOf z 0,v 0,w):=by
 cases z<;>rfl
namespace QAttack
def hist1 : {B : Type} → [Fintype B] → QAttack X₁ X₂ V W Q A B → Type
 | _, _, .start => Unit
 | _, _, .gate (instB := _) p _ => p.hist1
 | _, _, .query (instB := _) p _ _ _ => p.hist1 × Tag
 | _, _, .measure (M := M) (instB := _) (instM := _) (decM := _) p _ => p.hist1 × M
 | _, _, .classical (instB := _) p _ => p.hist1 × (Fin 1 → A)
set_option warn.classDefReducibility false in
@[instance] def hist1Fintype : {B : Type} → [Fintype B] → (a : QAttack X₁ X₂ V W Q A B) →
 Fintype a.hist1
 | _, _, .start => inferInstanceAs (Fintype Unit)
 | _, _, .gate (instB := _) p _ => p.hist1Fintype
 | _, _, .query (instB := _) p _ _ _ => @instFintypeProd _ _ p.hist1Fintype _
 | _, _, .measure (instB := _) (instM := instM) (decM := _) p _ =>
  @instFintypeProd _ _ p.hist1Fintype instM
 | _, _, .classical (instB := _) p _ => @instFintypeProd _ _ p.hist1Fintype _
def proj1 : {B : Type} → [Fintype B] → (a : QAttack X₁ X₂ V W Q A B) → a.hist1 ≃ B
 | _, _, .start => Equiv.refl _
 | _, _, .gate (instB := _) p _ => p.proj1
 | _, _, .query (instB := _) p _ _ _ => p.proj1.prodCongr (Equiv.refl Tag)
 | _, _, .measure (instB := _) (instM := _) (decM := _) p _ => p.proj1.prodCongr (Equiv.refl _)
 | _, _, .classical (instB := _) p _ => p.proj1.prodCongr (Equiv.funUnique (Fin 1) A)
noncomputable def to1 : {B : Type} → [Fintype B] → (a : QAttack X₁ X₂ V W Q A B) →
 QAttack (Fin 1 → X₁) (Fin 1 → X₂) (Fin 1 → V) W (Fin 1 → Q) (Fin 1 → A) a.hist1
 | _, _, .start => .start
 | _, _, .gate (instB := _) p g => .gate p.to1 fun h => conjG dT (g (p.proj1 h))
 | _, _, .query (instB := _) p t ab g =>
  .query p.to1 t (fun h => ab (p.proj1 h)) fun h => conjG dT (g (p.proj1 h))
 | _, _, .measure (instB := _) (instM := _) (decM := _) p af =>
  .measure p.to1 fun h x => af (p.proj1 h) (dT x)
 | _, _, .classical (instB := _) p aa => .classical p.to1 fun h _ => aa (p.proj1 h)
end QAttack
theorem aay {α β:Type} [Fintype α] [Fintype β] (e:α≃β)
 (g:EuclideanSpace ℂ β→ₗᵢ[ℂ] EuclideanSpace ℂ β) (φ:EuclideanSpace ℂ β):
 conjG e g ((reindex e).symm φ)=(reindex e).symm (g φ):=by
 change (reindex e).symm (g ((reindex e) ((reindex e).symm φ)))=_
 rw [LinearIsometryEquiv.apply_symm_apply]
theorem aaG {α β:Type} [Fintype α] [Fintype β] (e:α≃β)
 (R:β→Prop) [DecidablePred R] (φ:EuclideanSpace ℂ β):
 projOutcomes (fun x=>R (e x)) ((reindex e).symm φ)=
  (reindex e).symm (projOutcomes R φ):=by
 ext x
 simp only [projOutcomes_apply,z9]
variable [DecidableEq X₁] [DecidableEq X₂] [AddCommGroup V] {D:Type}
 (enc:D→V) (T:X₁⊕X₂→D) (S:Finset (X₁⊕X₂))
theorem arq (z:PIdx 1 X₁ X₂):z∈powSet 1 S↔coordOf z 0∈S:=by
 simp only [powSet,mem_filter,mem_univ,true_and]
 exact ⟨fun ⟨i,aa⟩=>Subsingleton.elim i (0:Fin 1)▸aa,fun h=>⟨0,h⟩⟩
theorem arA (φ : bOF      ) :
    valueOracle (parStep 1 enc) (powTable 1 T)
        (O2H.projNotS (powSet 1 S) ((reindex dT).symm φ)) =
    (reindex dT).symm (valueOracle (transStep enc) T (O2H.projNotS S φ)) := by
  ext ⟨z, v, w⟩
  simp [parStep, transStep, O2H.projNotS, powTable, aau, z9,
    Pi.sub_apply, arq]
variable (svc:Service X₁ X₂ D Q A)
 (svc':Service (Fin 1→X₁) (Fin 1→X₂) (Fin 1→D) (Fin 1→Q) (Fin 1→A))
 (hM:svc.Matches 1 svc')
include hM
theorem QAttack.aam (ψ : bOF      ) {B : Type} [Fintype B]
    (a : QAttack X₁ X₂ V W Q A B) (h : a.hist1) :
    (a.to1.toPrefix svc').statePunct (parStep 1 enc) ((reindex dT).symm ψ)
        (powTable 1 T) (powSet 1 S) h =
    (reindex dT).symm ((a.toPrefix svc).statePunct (transStep enc) ψ T S (a.proj1 h)) := by
  induction a with
  | start => rfl
  | gate p g aa =>
    simp only [to1, toPrefix, MeasuredPrefix.statePunct, proj1]
    erw [aa, aay]
    rfl
  | measure p ai aa =>
    obtain ⟨b, m⟩ := h
    simp only [to1, toPrefix, MeasuredPrefix.statePunct, proj1]
    erw [aa, aaG dT (fun x => ai (p.proj1 b) x = m)]
    rfl
  | classical p ag aa =>
    obtain ⟨b, r⟩ := h
    have ah (v : A) : (fun _ : Fin 1 => v) = r ↔ v = r 0 :=
      (Equiv.funUnique (Fin 1) A).injective.eq_iff.symm
    simp only [to1, toPrefix, proj1, MeasuredPrefix.statePunct, hM T, ah]
    let af := OracleComp.evalPure T (svc.run (ag (p.proj1 b)))
    change (if af = r 0 then _ else _) = (reindex dT).symm (if af = r 0 then _ else _)
    split_ifs
    · exact aa b
    · exact (map_zero _).symm
  | query p t ab g aa =>
    obtain ⟨b, u⟩ := h
    have ht (x : bOE   ) : tagOf x.1 = tagOf (dT x).1 := by
      obtain ⟨z, v, w⟩ := x
      cases z <;> rfl
    simp only [to1, toPrefix, proj1, MeasuredPrefix.statePunct]
    erw [aa b]
    simp_rw [ht]
    erw [aaG dT (fun x => tagOf x.1 = u)]
    change conjG dT _ (if ab (p.proj1 b) && decide (u = t) then _ else _) =
      (reindex dT).symm ((g (p.proj1 b)) (if ab (p.proj1 b) && decide (u = t) then _ else _))
    split_ifs <;> simp only [arA, aay] <;> rfl
theorem QAttack.aqT (ψ : bOF      ) {B : Type} [Fintype B]
    (a : QAttack X₁ X₂ V W Q A B) :
    (a.to1.toPrefix svc').findProbSC (parStep 1 enc) ((reindex dT).symm ψ)
        (powTable 1 T) (powSet 1 S) =
    (a.toPrefix svc).findProbSC (transStep enc) ψ T S := by
  unfold MeasuredPrefix.findProbSC
  congr 1
  apply Fintype.sum_equiv a.proj1
  intro h
  rw [a.aam enc T S svc svc' hM, LinearIsometryEquiv.norm_map]
open Classical in
theorem QAttack.aqZ (ψ : bOF      ) {B : Type} [Fintype B]
    (a : QAttack X₁ X₂ V W Q A B) (g : B → bOD     → Bool) :
    (a.to1.toPrefix svc').rightProbSC (parStep 1 enc) ((reindex dT).symm ψ)
        (powTable 1 T) (powSet 1 S) (univ.filter fun p => g (a.proj1 p.1) (dT p.2)) =
    (a.toPrefix svc).rightProbSC (transStep enc) ψ T S (univ.filter fun p => g p.1 p.2) := by
  unfold MeasuredPrefix.rightProbSC measureProb
  simp only [MeasuredPrefix.y2, Finset.sum_filter, WithLp.ofLp_toLp]
  apply Fintype.sum_equiv (a.proj1.prodCongr dT)
  intro x
  simp only [a.aam enc T S svc svc' hM, z9]
  rfl
end
end Cslib.Quantum.QROM
end
end
section
@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
namespace Cslib.Quantum.QROM
open Finset
theorem ParRun.aqM {k:ℕ} {X₁ X₂ V Q A D:Type} [Fintype X₁] [Fintype X₂]
 [Fintype V] [Fintype A] [DecidableEq A] [DecidableEq X₁] [DecidableEq X₂]
 (P:ParRun k X₁ X₂ V Q A)
 (step:(Fin k→D)→(EuclideanSpace ℂ (Fin k→V)≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k→V)))
 (svc:Service (Fin k→X₁) (Fin k→X₂) (Fin k→D) (Fin k→Q) (Fin k→A))
 (H G:PIdx k X₁ X₂→Fin k→D) (S:Finset (PIdx k X₁ X₂))
 (ab: ∀z,z∉S→G z=H z) (an: ∀z,tagOf z≠Tag.g→H z=G z)
 (ai: ∀z∈S,tagOf z=Tag.g) (al:svc.Bn H S) (T:ℕ)
 (aj:P.prog.count .g≤T):
 |P.acceptProb step svc H-P.acceptProb step svc G| ≤
  2*Real.sqrt (T*P.findProb step svc H S):=by
 set p:=P.prog.toPrefixOnly svc Tag.g step H with af
 have ao:p.ServicesAgree H G:=
  MeasuredPrefix.KA H G S ab p
   (QAttack.KM svc Tag.g step H H S al _)
 have ak:p.queryCount≤T:=by
  rw [af,QAttack.yc]
  exact aj
 have aq:=O2H.Q0 (step:=step) P.norm_init p H G S ab ao T ak
  (univ.filter fun aa=>P.guess aa.1 aa.2)
 have ah:P.acceptProb step svc H=
  p.acceptProb step P.init H (univ.filter fun aa=>P.guess aa.1 aa.2):=
  (QAttack.CR svc Tag.g step H H (fun _ _=>rfl) P.init P.prog _).symm
 have hG:P.acceptProb step svc G=
  p.acceptProb step P.init G (univ.filter fun aa=>P.guess aa.1 aa.2):=
  (QAttack.CR svc Tag.g step G H an P.init P.prog _).symm
 have ag:P.findProb step svc H S=p.findProbSC step P.init H S:=by
  unfold ParRun.findProb MeasuredPrefix.findProbSC
  simp only [af,QAttack.Ra P.W svc Tag.g step H H (fun _ _=>rfl) S ai P.init
   P.prog]
 rw [ah,hG,ag]
 exact aq
end Cslib.Quantum.QROM
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM Finset
open scoped ENNReal NNReal BigOperators
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
 [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [DecidableEq K] [DecidableEq CT]
 [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
 [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt]
omit [AddCommGroup K] [AddCommGroup R] in
def Js (h:Ciphertext CT Salt→K) (aa:Ciphertext CT Salt):
 ServiceGJ (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
  (JointReply K R⊕K) (Ciphertext CT Salt) (Option K) where
 gAt _:=none
 jAt _ _:=none
 reply c _ _:=if c=aa then none else some (h c)
omit [AddCommGroup K] [AddCommGroup R] in
theorem btM
 (af:w0 (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt) (Ciphertext CT Salt) (Option K)
  (JointReply K R⊕K))
 (k:ℕ) (h:Ciphertext CT Salt→K) (aa:Ciphertext CT Salt):
 (bService (JointPrefix:=JointPrefix) (M:=M) (RejectPrefix:=RejectPrefix)
  (Sigma:=Sigma) (R:=R) h aa).Matches k
  ((Js (JointPrefix:=JointPrefix) (M:=M) (RejectPrefix:=RejectPrefix)
   (Sigma:=Sigma) (R:=R) h aa).eV k):=by
 intro T ab
 rw [af k _ T ab]
 funext i
 by_cases ag:ab i=aa<;>
  simp [bService,decapsService,ServiceGJ.mM,ServiceGJ.iM,Js,ag,
   OracleComp.evalPure_pure]
theorem buI {k:ℕ} {X:Type}:
 ServiceGJ.z5 (k:=k) (fun _:Fin k=>(none:Option X))=none:=by
 unfold ServiceGJ.z5
 exact List.findSome?_eq_none_iff.2 fun _ _=>rfl
omit [AddCommGroup K] [AddCommGroup R] in
theorem btK (k:ℕ) (h:Ciphertext CT Salt→K) (ag:Ciphertext CT Salt)
 (T:PIdx k (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)→
  Fin k→JointReply K R⊕K)
 (af:Finset (PIdx k (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt))):
 ((Js (JointPrefix:=JointPrefix) (M:=M) (RejectPrefix:=RejectPrefix)
  (Sigma:=Sigma) (R:=R) h ag).eV k).Bn T af:=by
 intro ai i aa
 have ah: ∀(X:Type) (ab:(Fin k→X)→PIdx k (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt)),
  ServiceGJ.vO (D:=JointReply K R⊕K) ab (fun _:Fin k=>(none:Option X))=
   pure fun _=>none:=by
  intro X ab
  unfold ServiceGJ.vO
  rw [buI]
 simp only [ServiceGJ.eV,Js,ah,pure_bind,OracleComp.queriesWith_pure] at aa
 simp at aa
theorem btX
 (au:w0 (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt) (Ciphertext CT Salt) (Option K)
  (JointReply K R⊕K))
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (k ai al ak:ℕ)
 (P:KEM.Challenge PK (Ciphertext CT Salt) K→
  QPar k JointPrefix M Salt RejectPrefix Sigma CT K R)
 (hP:Presents k foEnc A P) (av: ∀aa,(P aa).QueryBounded ai al ak) (pk:PK)
 (b:Bool) (m:M) (s:Salt) (af:K)
 (y:u8 JointPrefix M Salt RejectPrefix Sigma CT K R):
 |S.fw A pk b m s af y-S.ij A pk b m s af y| ≤
  2*Real.sqrt (ai*S.fW A pk b m s af y):=by
 set aa:KEM.Challenge PK (Ciphertext CT Salt) K:=
  ⟨pk,S.ik pk m s y.1,if b then af else y.2.1⟩ with aK
 set svc:=bService (JointPrefix:=JointPrefix) (M:=M) (RejectPrefix:=RejectPrefix)
  (Sigma:=Sigma) (R:=R) y.2.2.2.1 (S.ik pk m s y.1) with aL
 set svc':=(Js (JointPrefix:=JointPrefix) (M:=M) (RejectPrefix:=RejectPrefix)
  (Sigma:=Sigma) (R:=R) y.2.2.2.1 (S.ik pk m s y.1)).eV k with aM
 set ab:=combine (S.bG pk y.2.2.1 y.2.2.2.1 y.2.2.2.2.2) y.2.2.2.2.1 with aJ
 set ah:=combine (S.D6 pk m s y) y.2.2.2.2.1 with aI
 set ag:=S.bSet pk m (S.toScheme.pke.encDet pk m y.1) s y.2.2.1 with aB
 have hM:svc.Matches k svc':=btM au k _ _
 obtain ⟨aw,ay⟩:=hP svc svc' hM ab aa
 obtain ⟨aq,-⟩:=hP svc svc' hM ah aa
 have an:=(ay ag).1
 have aD: ∀x,x∉ag→ah x=ab x:=fun x aF=>S.ajA pk m s y x aF
 have ar:S.fw A pk b m s af y=A.acceptProb (transStep foEnc) svc ah aa:=by
  rw [←Cw];rfl
 have ax:S.ij A pk b m s af y=A.acceptProb (transStep foEnc) svc ab aa:=by
  rw [←Cw];rfl
 have ao:S.fW A pk b m s af y=A.findProb (transStep foEnc) svc ab ag aa:=by
  rw [←Cw];rfl
 have aE: ∀z,tagOf z≠Tag.g→powTable k ab z=powTable k ah z:=by
  rintro (aG|aH) aj
  ·exact absurd rfl aj
  ·rfl
 have aA: ∀z∈powSet k ag,tagOf z=Tag.g:=by
  rintro (aG|aH) aj
  ·rfl
  ·simp [powSet,_root_.Cslib.Quantum.QROM.coordOf,aB,bSet] at aj
 rw [ar,ax,ao,aq,aw,an,abs_sub_comm]
 exact ParRun.aqM (P aa) (parStep k foEnc) svc' (powTable k ab)
  (powTable k ah) (powSet k ag) (Hp k ag ab ah aD) aE aA
  (btK k _ _ _ _) ai (av aa).1
theorem btZ (al:S.UniformSamplers)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (T:ℕ) (pk:PK)
 (au: ∀(b:Bool) (m:M) (s:Salt) (ag:K)
  (y:u8 JointPrefix M Salt RejectPrefix Sigma CT K R),
  |S.fw A pk b m s ag y-S.ij A pk b m s ag y| ≤
   2*Real.sqrt (T*S.fW A pk b m s ag y)):
 |guessWin (fun b=>S.gk.bind fun ω=>
  bitOf (S.fw A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))-1/2| ≤
  2*Real.sqrt (T*((S.gk.bind fun ω=>
   bitOf (S.fW A pk true ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)) true).toReal):=by
 rw [akJ]
 set ν:=S.gk with ax
 have ah: ∀b,((ν.bind fun ω=>bitOf (S.fw A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))
  true).toReal= ∑ω,(ν ω).toReal*S.fw A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2:=
  fun b=>Gs _ _ (fun _=>QAdversary.wD _ _ _ _ _)
   (fun _=>QAdversary.wC _ _ _ _ _)
 have ai: ∀b,((ν.bind fun ω=>bitOf (S.ij A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))
  true).toReal= ∑ω,(ν ω).toReal*S.ij A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2:=
  fun b=>Gs _ _ (fun _=>QAdversary.wD _ _ _ _ _)
   (fun _=>QAdversary.wC _ _ _ _ _)
 have af: ∀b,((ν.bind fun ω=>bitOf (S.fW A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))
  true).toReal= ∑ω,(ν ω).toReal*S.fW A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2:=
  fun b=>Gs _ _ (fun _=>S.Gi _ _ _ _ _ _ _ _ _ _)
   (fun _=>S.OF _ _ _ _ _ _ _ _ _ _)
 have ak:=congrArg (fun q:PMF Bool=>(q true).toReal) (S.ajE al A pk)
 have aj:=congrArg (fun q:PMF Bool=>(q true).toReal) (S.ajC al A pk)
 rw [ai,ai] at ak
 rw [af,af] at aj
 have an: ∀b,|(∑ω,(ν ω).toReal*S.fw A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)-
  ∑ω,(ν ω).toReal*S.ij A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2| ≤
  2*Real.sqrt (T* ∑ω,(ν ω).toReal*S.fW A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2):=by
  intro b
  have h:=O2H.CQ ν
   (fun ω=>S.fw A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)
   (fun ω=>S.ij A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)
   (fun ω=>T*S.fW A pk b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) (c:=2) (by norm_num)
   (fun ω=>mul_nonneg (Nat.cast_nonneg _) (S.Gi _ _ _ _ _ _ _ _ _ _))
   (fun ω=>au b _ _ _ _)
  refine h.trans_eq ?_
  congr 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _=>by ring
 rw [ah,ah,af]
 have av:=an true
 have ar:=an false
 rw [←aj] at ar
 set ab:= ∑ω,(ν ω).toReal*S.fw A pk true ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
 set aa:= ∑ω,(ν ω).toReal*S.fw A pk false ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
 set aq:= ∑ω,(ν ω).toReal*S.ij A pk true ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
 set ao:= ∑ω,(ν ω).toReal*S.ij A pk false ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
 set E:=2*Real.sqrt (T* ∑ω,(ν ω).toReal*S.fW A pk true ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)
 have aw: |ab-aa| ≤2*E:=by
  have:ab-aa=(ab-aq)-(aa-ao):=by rw [ak];ring
  rw [this]
  exact (abs_sub _ _).trans (by linarith)
 have:1/2+(ab-aa)/2-1/2=(ab-aa)/2:=by ring
 rw [this,abs_div,abs_two]
 linarith
theorem bt3 (ag:S.UniformSamplers)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (T:ℕ)
 (an: ∀(pk:PK) (b:Bool) (m:M) (s:Salt) (ah:K)
  (y:u8 JointPrefix M Salt RejectPrefix Sigma CT K R),
  |S.fw A pk b m s ah y-S.ij A pk b m s ah y| ≤
   2*Real.sqrt (T*S.fW A pk b m s ah y)):
 |S.qG5Win A-1/2| ≤
  2*Real.sqrt ((T+1)*S.AO (fX _ _ _ _ _ _ _ _) A):=by
 have hG:S.qG5Game A=fun b=>(ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
  S.gk.bind fun ω=>bitOf (S.fw A aa.1 b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2):=
  funext (S.ajD ag A)
 unfold qG5Win
 rw [hG,vc]
 set μ:=ProbComp.eval S.toScheme.pke.keyGen with ar
 set ab:PK×SK→ℝ:=fun aa=>((S.gk.bind fun ω=>
  bitOf (S.fW A aa.1 true ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)) true).toReal with ak
 have al:S.AO (fX JointPrefix M Salt RejectPrefix Sigma CT K R) A=
  ∑' aa,(μ aa).toReal*ab aa:=by
  unfold AO
  rw [akL]
  simp only [ak,S.ajB ag A]
  rfl
 rw [al]
 have af: ∀aa,0≤ab aa:=fun _=>ENNReal.toReal_nonneg
 have aj: ∀aa,ab aa≤1:=fun _=>
  ENNReal.toReal_le_of_le_ofReal zero_le_one
   (by rw [ENNReal.ofReal_one];exact PMF.coe_le_one _ _)
 have hq:(0:ℝ)≤T+1:=by positivity
 have ai:=Gl μ
  (fun aa=>guessWin fun b=>S.gk.bind fun ω=>
   bitOf (S.fw A aa.1 b ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))
  (fun _=>1/2) (fun aa=>(T+1)*ab aa) 2 (by norm_num)
  (fun _=>ON _) (fun _=>⟨by norm_num,by norm_num⟩)
  (fun aa=>mul_nonneg hq (af aa))
  ⟨T+1,fun aa=>by nlinarith [af aa,aj aa]⟩
  (fun aa _=>(S.btZ ag A T aa.1 (an aa.1)).trans
   (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (by linarith) (af aa))) (by norm_num)))
 have aq: ∑' aa,(μ aa).toReal*(1/2:ℝ)=1/2:=by
  rw [tsum_mul_right,←ENNReal.tsum_toReal_eq (fun a=>PMF.apply_ne_top μ a),μ.tsum_coe,
   ENNReal.toReal_one,one_mul]
 have ao: ∑' aa,(μ aa).toReal*((T+1)*ab aa)=
  (T+1)* ∑' aa,(μ aa).toReal*ab aa:=by
  rw [←tsum_mul_left]
  exact tsum_congr fun _=>by ring
 rw [aq,ao] at ai
 exact ai
theorem bt2
 (ag:w0 (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt) (Ciphertext CT Salt) (Option K)
  (JointReply K R⊕K)):
 S.Oy:=by
 intro A k aa af ab P hP ah _ ai
 exact S.bt3 ai A aa fun pk b m s aj y=>
  S.btX ag A k aa af ab P hP ah pk b m s aj y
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
section
open Cslib.Quantum.O2H MeasuredPrefix
theorem aaB {ι D V Ω₁ Ω₂:Type} [Fintype ι] [Fintype V] [DecidableEq ι]
    [Fintype Ω₁] [Fintype Ω₂] (ν:PMF Ω₁) (μ:Ω₁→PMF Ω₂)
    (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (W:Ω₁→Type) [∀aa,Fintype (W aa)]
    (ψ: ∀aa,ValueState ι V (W aa)) (ag: ∀aa,‖ψ aa‖ =1)
    (B:Ω₁→Type) [∀aa,Fintype (B aa)] (p: ∀aa,MeasuredPrefix ι D V (W aa) (B aa))
    (H:Ω₁→ι→D) (G:Ω₁→Ω₂→ι→D) (S:Ω₁→Ω₂→Finset ι) (q:ℝ)
    (ak: ∀aa ab x,x∉S aa ab→G aa ab x=H aa x)
    (aq: ∀aa ab,(p aa).ServicesAgree (H aa) (G aa ab))
    (hq: ∀aa x,∑ab,(μ aa ab).toReal*(if x∈S aa ab then 1 else 0)≤q)
    (T:ℕ) (ah: ∀aa,(p aa).queryCount≤T)
    (af: ∀aa,Ω₂→Finset (B aa×(ι×V×W aa))):
    |(∑aa,(ν aa).toReal* ∑ab,(μ aa ab).toReal*
          (p aa).acceptProb step (ψ aa) (H aa) (af aa ab))-
        ∑aa,(ν aa).toReal* ∑ab,(μ aa ab).toReal*
          (p aa).acceptProb step (ψ aa) (G aa ab) (af aa ab)| ≤
      4*T*Real.sqrt q:=by
  have al: ∀aa,|(∑ab,(μ aa ab).toReal*
        (p aa).acceptProb step (ψ aa) (H aa) (af aa ab))-
      ∑ab,(μ aa ab).toReal*(p aa).acceptProb step (ψ aa) (G aa ab) (af aa ab)| ≤
      4*T*Real.sqrt q:=by
    intro aa
    set F:=fun ab=>(p aa).findProbSC step (ψ aa) (H aa) (S aa ab) with au
    have aj: ∀ab,0≤F ab:=fun ab=>by
      simp only [F]
      rw [yZ step (ψ aa) (ag aa)]
      exact y0 step (ψ aa) (H aa) (S aa ab) (p aa)
    have ai:=CQ (μ aa)
      (fun ab=>(p aa).acceptProb step (ψ aa) (H aa) (af aa ab))
      (fun ab=>(p aa).acceptProb step (ψ aa) (G aa ab) (af aa ab))
      (fun ab=>(T:ℝ)*F ab) (c:=2) (by norm_num)
      (fun ab=>mul_nonneg (by positivity) (aj ab))
      (fun ab=>(Q3 step (ψ aa) (ag aa) (p aa) (H aa)
        (G aa ab) (S aa ab) (ak aa ab) (aq aa ab) T (ah aa) (af aa ab)).1)
    have ar:=KD Ω₂ (μ aa) step (ψ aa) (ag aa) (p aa) (H aa)
      (S aa) q (hq aa) T (ah aa)
    refine ai.trans ?_
    have av:(0:ℝ)≤T:=by positivity
    have an:Real.sqrt (∑ab,(μ aa ab).toReal*((T:ℝ)*F ab))≤
        Real.sqrt (q*(2*T)^2):=by
      refine Real.sqrt_le_sqrt ?_
      have: ∑ab,(μ aa ab).toReal*((T:ℝ)*F ab)=
          T* ∑ab,(μ aa ab).toReal*F ab:=by
        rw [mul_sum]
        exact sum_congr rfl fun _ _=>by ring
      rw [this]
      nlinarith
    rw [Real.sqrt_mul' q (sq_nonneg _),Real.sqrt_sq (by positivity)] at an
    nlinarith [Real.sqrt_nonneg q]
  have ao: ∀aa,|(ν aa).toReal*(∑ab,(μ aa ab).toReal*
        (p aa).acceptProb step (ψ aa) (H aa) (af aa ab))-
      (ν aa).toReal* ∑ab,(μ aa ab).toReal*
        (p aa).acceptProb step (ψ aa) (G aa ab) (af aa ab)| ≤
      (ν aa).toReal*(4*T*Real.sqrt q):=fun aa=>by
    rw [←mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (al aa) ENNReal.toReal_nonneg
  calc _= |∑aa,((ν aa).toReal*(∑ab,(μ aa ab).toReal*
          (p aa).acceptProb step (ψ aa) (H aa) (af aa ab))-
        (ν aa).toReal* ∑ab,(μ aa ab).toReal*
          (p aa).acceptProb step (ψ aa) (G aa ab) (af aa ab))| :=by
        rw [sum_sub_distrib]
    _≤_:=abs_sum_le_sum_abs _ _
    _≤ ∑aa,(ν aa).toReal*(4*T*Real.sqrt q):=sum_le_sum fun aa _=>ao aa
    _=4*T*Real.sqrt q:=by rw [←sum_mul,Probability.PMF.sum_toReal,one_mul]
end
section
variable {k:ℕ} {X₁ X₂ D Q A:Type}
namespace ServiceGJ
theorem are {X:Type} {aa:Fin k→Option X} (h:z5 aa=none)
 (i:Fin k):aa i=none:=
 List.findSome?_eq_none_iff.mp h i (List.mem_finRange i)
theorem Re {X:Type} (aa:(Fin k→X)→PIdx k X₁ X₂):
 vO (D:=D) aa (fun _:Fin k=>(none:Option X))=pure fun _=>none:=by
 have h:z5 (fun _:Fin k=>(none:Option X))=none:=
  List.findSome?_eq_none_iff.mpr fun _ _=>rfl
 unfold vO
 rw [h]
theorem aap (aa:ServiceGJ X₁ X₂ D Q A) (af: ∀q,aa.gAt q=none)
 (ag: ∀q d,aa.jAt q d=none) (T:PIdx k X₁ X₂→Fin k→D) (ab:Fin k→Q):
 OracleComp.evalPure T ((aa.eV k).run ab)=fun i=>aa.reply (ab i) none none:=by
 simp only [eV,af,ag,Re,OracleComp.evalPure_bind,
  OracleComp.evalPure_pure]
def ER (aa:ServiceGJ X₁ X₂ D Q A) (ab:Fin k→Q):Option (PIdx k X₁ X₂):=
 (z5 fun i=>aa.gAt (ab i)).map fun af=> .inl fun i=>(aa.gAt (ab i)).getD af
def KN {V:Type} (enc:D→V) (aa:Fin k→D):Fin k→V:=
 fun i=>enc (aa i)
def KO {V:Type} (aa:ServiceGJ X₁ X₂ D Q A) (af:V→D) (ab:Fin k→Q)
 (v:Fin k→V):Fin k→A:=
 fun i=>aa.reply (ab i) ((aa.gAt (ab i)).map fun _=>af (v i)) none
theorem arb {V : Type} (aa : ServiceGJ X₁ X₂ D Q A) (enc : D → V)
    (ag : V → D) (ah : ∀ q d, aa.jAt q d = none)
    (aj : ∀ q d, aa.reply q (some (ag (enc d))) none = aa.reply q (some d) none)
    (ak : Fin k → V) (T : X₁ ⊕ X₂ → D) (ab : Fin k → Q) :
    OracleComp.evalPure (powTable k T) ((aa.eV k).run ab) =
      aa.KO ag ab (QAttack.gE (aa.ER) ak (KN enc) (powTable k T) ab) := by
  rcases h : z5 (fun i => aa.gAt (ab i)) with _ | al
  · have ai := fun i => are h i
    have af : aa.ER ab = none := by simp only [ER, h, Option.map_none]
    simp only [eV, ah, Re]
    simp only [vO, h, OracleComp.evalPure_bind, OracleComp.evalPure_pure]
    funext i
    simp only [KO, QAttack.gE, af, ai i, Option.map_none]
  · have af : aa.ER ab = some (.inl fun i => (aa.gAt (ab i)).getD al) := by
      simp only [ER, h, Option.map_some]
    simp only [eV, ah, Re]
    simp only [vO, h, OracleComp.evalPure_bind, OracleComp.evalPure_map,
      OracleComp.evalPure_query, OracleComp.evalPure_pure]
    funext i
    simp only [KO, QAttack.gE, af, KN, powTable, coordOf]
    rcases an : aa.gAt (ab i) with _ | x
    · rfl
    · simp only [Option.map_some, Option.getD_some]
      exact (aj _ _).symm
theorem aar [Fintype X₁] [Fintype X₂] [Fintype Q] [Fintype A] [DecidableEq A]
 [DecidableEq X₁] [DecidableEq X₂] (af:w0 X₁ X₂ Q A D)
 (svc:Service X₁ X₂ D Q A) (aa:ServiceGJ X₁ X₂ D Q A) (h:svc.EP aa):
 svc.Matches k (aa.eV k):=by
 intro T ab
 rw [af k aa T ab]
 funext i
 exact (h T (ab i)).1.symm
end ServiceGJ
theorem art {V:Type} [Fintype V] [AddCommGroup V] [DecidableEq V] (enc:D→V)
 (aa:Fin k→D) (c:ℂ):
 parStep k enc aa (WithLp.toLp 2 fun v:Fin k→V=>if v=0 then c else 0)=
  WithLp.toLp 2 fun v=>if v=ServiceGJ.KN enc aa then c else 0:=by
 ext v
 simp only [parStep,addStep_apply,sub_eq_zero]
 rfl
end
end Cslib.Quantum.QROM
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM Finset
open scoped ENNReal NNReal
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
 [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [DecidableEq K] [DecidableEq CT]
 [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
 [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt] [DecidableEq R]
def Wv (v:(K×R)×K):JointReply K R⊕K:=
 .inl ⟨v.1.1,v.1.2⟩
theorem bvu (pk:PK) (sk:SK)
 (t:(i:TableIdx JointPrefix M Salt RejectPrefix Sigma CT)→
  TableSpec JointPrefix M Salt RejectPrefix Sigma CT K R i)
 (aa c:Ciphertext CT Salt) (d:JointReply K R⊕K):
 (S.zO pk sk t aa).reply c (some (Wv (foEnc d))) none=
  (S.zO pk sk t aa).reply c (some d) none:=by
 simp only [zO]
 split_ifs
 ·rfl
 ·rcases S.toScheme.pke.dec sk c.pke with _|ab
  ·rfl
  ·rcases d with r|y<;>rfl
theorem aj9 {k:ℕ} (af:0<k) {x:ℝ} (aa:0≤x) (ab:x≤1):
 x≤Real.sqrt (k*x):=by
 have ah:(1:ℝ)≤k:=by exact_mod_cast af
 have ag:x≤Real.sqrt x:=by
  have ak:=Real.sqrt_nonneg x
  have aj:Real.sqrt x≤1:=Real.sqrt_le_one.mpr ab
  have ai:Real.sqrt x*Real.sqrt x=x:=Real.mul_self_sqrt aa
  nlinarith
 exact ag.trans (Real.sqrt_le_sqrt (by nlinarith))
theorem akg {k:ℕ} (aa:0<k):(1:ℝ)≤Real.sqrt k:=by
 have ab:(1:ℝ)≤k:=by exact_mod_cast aa
 rw [show (1:ℝ)=Real.sqrt 1 by simp]
 exact Real.sqrt_le_sqrt ab
theorem aj2 [Nonempty M] {k:ℕ} (x y:PK×SK→ℝ) (C:ℝ) (ab:0≤C)
 (af: ∀a,0≤x a∧x a≤1) (ag: ∀a,0≤y a∧y a≤1) {δ:ℝ}
 (ah:S.toScheme.pke.DeltaCorrect δ)
 (h: ∀aa:PK×SK,|x aa-y aa| ≤
  C*Real.sqrt (k*S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2)):
 |∑' aa,(ProbComp.eval S.toScheme.pke.keyGen aa).toReal*x aa-
  ∑' aa,(ProbComp.eval S.toScheme.pke.keyGen aa).toReal*y aa| ≤
  C*Real.sqrt (k*δ):=by
 refine (Gl (ProbComp.eval S.toScheme.pke.keyGen) x y
  (fun aa=>k*S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2) C ab af ag
  (fun aa=>mul_nonneg (Nat.cast_nonneg k)
   (S.toScheme.pke.keyPairMaxFailProb_nonneg aa.1 aa.2))
  ⟨k,fun aa=>by
   have:=S.toScheme.pke.keyPairMaxFailProb_le_one aa.1 aa.2
   have ai:(0:ℝ)≤k:=Nat.cast_nonneg k
   nlinarith⟩
  (fun aa _=>h aa)).trans ?_
 gcongr
 have e: ∑' aa,(ProbComp.eval S.toScheme.pke.keyGen aa).toReal*
  (k*S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2)=
  k* ∑' aa,(ProbComp.eval S.toScheme.pke.keyGen aa).toReal*
   S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2:=by
  rw [←tsum_mul_left]
  exact tsum_congr fun _=>by ring
 rw [e]
 exact mul_le_mul_of_nonneg_left (Jy _ ah) (Nat.cast_nonneg k)
def Jz (aa:PK×SK) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):
 ServiceGJ (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
  (JointReply K R⊕K) (Ciphertext CT Salt) (Option K):=
 S.zO aa.1 aa.2 ω.2.2.2.1 (S.c2 aa.1 ω)
noncomputable def JC {k:ℕ}
 (P:KEM.Challenge PK (Ciphertext CT Salt) K→
  QPar k JointPrefix M Salt RejectPrefix Sigma CT K R)
 (aa:PK×SK) (b:Bool) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):=
 (P (S.dQ aa.1 b ω)).prog.toPrefixQ ((S.Jz aa ω).KO Wv) (S.Jz aa ω).ER 0 .g
  (parStep k foEnc) (powTable k (S.vE aa.1 ω))
theorem ajt {k:ℕ}
 (P:KEM.Challenge PK (Ciphertext CT Salt) K→
  QPar k JointPrefix M Salt RejectPrefix Sigma CT K R)
 (aa:PK×SK) (b:Bool) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
 (T:JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt→
  JointReply K R⊕K)
 (ab: ∀x,tagOf x≠ .g→S.vE aa.1 ω x=T x):
 (P (S.dQ aa.1 b ω)).acceptProb (parStep k foEnc) ((S.Jz aa ω).eV k)
  (powTable k T)=
  (S.JC P aa b ω).acceptProb (parStep k foEnc) (dX (P (S.dQ aa.1 b ω)).init)
   (powTable k T)
   (univ.filter fun y=>(P (S.dQ aa.1 b ω)).guess
    ((P (S.dQ aa.1 b ω)).prog.projQ y.1) (y.2.1,y.2.2.1,y.2.2.2.1)):=
 QAdversary.Hm QAttack.Bm (P (S.dQ aa.1 b ω)).toQAdv (parStep k foEnc)
  _ _ _ 0 (ServiceGJ.KN foEnc) (art foEnc) .g _ _
  (fun z af=>by
   rcases z with ai|ah
   ·exact absurd rfl af
   ·funext i
    exact ab (.inr (ah i)) (by simp [tagOf]))
  (fun ag=>ServiceGJ.arb _ foEnc Wv (fun _ _=>rfl)
   (fun c d=>S.bvu _ _ _ _ c d) 0 T ag) ()
theorem akh [Nonempty M]
 (aA:w0 (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt) (Ciphertext CT Salt) (Option K)
  (JointReply K R⊕K))
 (aB:Bl (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt))
 (ax:S.Cl) (ai:S.UniformSamplers)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (k ag ar af:ℕ)
 (P:KEM.Challenge PK (Ciphertext CT Salt) K→
  QPar k JointPrefix M Salt RejectPrefix Sigma CT K R)
 (an:Presents k foEnc A P) (hP: ∀ab,(P ab).QueryBounded ag ar af)
 (aa:PK×SK) (ao:S.AllGood aa.1 aa.2) (b:Bool):
 |((S.qGameGoodAt aa S.g2Of (fun aa t aq=>S.qG1Service aa.1 aa.2 t aq) A b)
  true).toReal-((S.gz A aa b) true).toReal| ≤
  4*((ag+af:ℕ):ℝ)*
   Real.sqrt (k*S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2)+
   S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2:=by
 set ah:=S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2 with aH
 have aj: ∀svc T ab,0≤A.acceptProb foStep svc T ab∧A.acceptProb foStep svc T ab≤1:=
  fun svc T ab=>⟨A.wD foStep svc T ab,A.wC foStep svc T ab⟩
 have aw: ∀(ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
  (_:JointInput JointPrefix M Salt→R),
  0≤S.we A aa b ω∧S.we A aa b ω≤1:=fun _ _=>aj _ _ _
 have al: ∀(ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
  (u:JointInput JointPrefix M Salt→R),
  0≤S.acc1 A aa b ω u∧S.acc1 A aa b ω u≤1:=fun _ _=>aj _ _ _
 have ay: ∀(ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
  (u:JointInput JointPrefix M Salt→R),
  0≤S.gW A aa b ω u∧S.gW A aa b ω u≤1:=fun _ _=>aj _ _ _
 rw [S.Wx A aa ao b,S.Ww ai A aa ao b,HopCoins.xQ _ _ _ aw,
  HopCoins.xQ _ _ _ al]
 have aF: |(∑ω,((S.dH aa) ω).toReal* ∑u,((du JointPrefix M Salt R) u).toReal*
  S.gW A aa b ω u)-
  ∑ω,((S.dH aa) ω).toReal* ∑u,((du JointPrefix M Salt R) u).toReal*
   S.acc1 A aa b ω u| ≤ah:=by
  refine (HopCoins.Gf (S.dH aa) (fun _=>du JointPrefix M Salt R) _ _
   (fun ω u=>if u (S.toScheme.jointInput aa.1 ω.1 ω.2.1)∈
    S.goodCoins aa.1 aa.2 (S.toScheme.jointInput aa.1 ω.1 ω.2.1).message
    then 0 else 1) fun ω u=>?_).trans ?_
  ·by_cases ak:u (S.toScheme.jointInput aa.1 ω.1 ω.2.1)∈
   S.goodCoins aa.1 aa.2 (S.toScheme.jointInput aa.1 ω.1 ω.2.1).message
   ·rw [ite_eq_left ak,S.Wr A aa b ω u ak,sub_self,abs_zero]
   ·rw [ite_eq_right ak,abs_le]
    have:=al ω u
    have:=ay ω u
    constructor<;>linarith
  ·refine HopCoins.D3 _ _ _ fun ω=>?_
   rw [S.Cu ai aa.1 aa.2 _]
   exact S.toScheme.pke.msgFailProb_le_keyPairMaxFailProb _ _ _
 have hM: ∀ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R,
  (S.qG1Service aa.1 aa.2 ω.2.2.2.1 (S.c2 aa.1 ω)).Matches k
   ((S.Jz aa ω).eV k):=fun ω=>
  ServiceGJ.aar aA _ _ (ax.2.1 _ _ _ _)
 have aD: |(∑ω,((S.dH aa) ω).toReal* ∑u,((du JointPrefix M Salt R) u).toReal*
  S.we A aa b ω)-
  ∑ω,((S.dH aa) ω).toReal* ∑u,((du JointPrefix M Salt R) u).toReal*
   S.gW A aa b ω u| ≤4*((ag+af:ℕ):ℝ)*Real.sqrt (k*ah):=by
  have h:=aaB
   (ι:=PIdx k (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt))
   (D:=Fin k→JointReply K R⊕K) (V:=Fin k→(K×R)×K)
   (Ω₁:=dt JointPrefix M Salt RejectPrefix Sigma CT K R)
   (Ω₂:=JointInput JointPrefix M Salt→R)
   (S.dH aa) (fun _=>du JointPrefix M Salt R) (parStep k foEnc)
   (fun ω=>ej (Fin k→JointInput JointPrefix M Salt)
    (Fin k→RejectionInput RejectPrefix Sigma CT Salt) (Fin k→(K×R)×K)
    (P (S.dQ aa.1 b ω)).W)
   (fun ω=>dX (P (S.dQ aa.1 b ω)).init)
   (fun ω=>(LinearIsometry.norm_map _ _).trans (P (S.dQ aa.1 b ω)).norm_init)
   (fun ω=>(P (S.dQ aa.1 b ω)).prog.histQ)
   (fun ω=>S.JC P aa b ω) (fun ω=>powTable k (S.vE aa.1 ω))
   (fun ω u=>powTable k (S.xS aa ω u)) (fun _ u=>powSet k (S.gl aa u)) (k*ah)
   (fun ω u z aG=>Hp k (S.gl aa u) (S.vE aa.1 ω) (S.xS aa ω u)
    (fun y aE=>S.OQ aa ω u y aE) z aG)
   (fun ω u=>QAttack.Rd _ _ _ _ _ _ _ _ _)
   (fun _ z=>aB k _ (du JointPrefix M Salt R) (fun u=>S.gl aa u) ah
    (fun y=>S.hq ai aa y) z)
   (ag+af)
   (fun ω=>by
    unfold JC
    rw [QAttack.aaj ((S.Jz aa ω).eV k),
     QAttack.yc]
    exact add_le_add (hP _).1 (hP _).2.2)
   (fun ω _=>univ.filter fun y=>(P (S.dQ aa.1 b ω)).guess
    ((P (S.dQ aa.1 b ω)).prog.projQ y.1) (y.2.1,y.2.2.1,y.2.2.2.1))
  have au: ∀ω,S.we A aa b ω=(S.JC P aa b ω).acceptProb (parStep k foEnc)
   (dX (P (S.dQ aa.1 b ω)).init) (powTable k (S.vE aa.1 ω))
   (univ.filter fun y=>(P (S.dQ aa.1 b ω)).guess
    ((P (S.dQ aa.1 b ω)).prog.projQ y.1) (y.2.1,y.2.2.1,y.2.2.2.1)):=fun ω=>by
   unfold we
   rw [Cw,(an _ _ (hM ω) (S.vE aa.1 ω) (S.dQ aa.1 b ω)).1]
   exact S.ajt P aa b ω _ fun _ _=>rfl
  have av: ∀ω u,S.gW A aa b ω u=(S.JC P aa b ω).acceptProb (parStep k foEnc)
   (dX (P (S.dQ aa.1 b ω)).init) (powTable k (S.xS aa ω u))
   (univ.filter fun y=>(P (S.dQ aa.1 b ω)).guess
    ((P (S.dQ aa.1 b ω)).prog.projQ y.1) (y.2.1,y.2.2.1,y.2.2.2.1)):=fun ω u=>by
   unfold gW
   rw [Cw,(an _ _ (hM ω) (S.xS aa ω u) (S.dQ aa.1 b ω)).1]
   exact S.ajt P aa b ω _ (S.WC aa ω u)
  simp only [au,av]
  exact h
 calc _≤_:=abs_sub_le _ (∑ω,((S.dH aa) ω).toReal*
  ∑u,((du JointPrefix M Salt R) u).toReal*S.gW A aa b ω u) _
  _≤_:=add_le_add aD aF
theorem bvn [Nonempty M]
 (an:w0 (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt) (Ciphertext CT Salt) (Option K)
  (JointReply K R⊕K))
 (ao:Bl (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt))
 (al:S.Cl) (ar:S.UniformSamplers)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (k af aj ab:ℕ) (au:0<k)
 (P:KEM.Challenge PK (Ciphertext CT Salt) K→
  QPar k JointPrefix M Salt RejectPrefix Sigma CT K R)
 (aq:Presents k foEnc A P) (hP: ∀av,(P av).QueryBounded af aj ab)
 (aa:PK×SK):
 |guessWin (fun b=>S.gz A aa b)-
  guessWin (fun b=>S.qGameGoodAt aa S.g2Of
   (fun aa t ah=>S.qG1Service aa.1 aa.2 t ah) A b)| ≤
  4*(af+ab+1)*Real.sqrt (k*S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2):=by
 set ag:=S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2 with aB
 have aw:0≤ag:=S.toScheme.pke.keyPairMaxFailProb_nonneg _ _
 have ax:ag≤1:=S.toScheme.pke.keyPairMaxFailProb_le_one _ _
 by_cases ak:S.AllGood aa.1 aa.2
 ·have ht:=S.akh an ao al ar A k af aj ab P aq hP aa ak true
  have ai:=S.akh an ao al ar A k af aj ab P aq hP aa ak false
  rw [←aB] at ht ai
  have aI:ag≤Real.sqrt (k*ag):=aj9 au aw ax
  have ay:4*((af:ℝ)+ab+1)*Real.sqrt (k*ag)=
   4*((af+ab:ℕ):ℝ)*Real.sqrt (k*ag)+4*Real.sqrt (k*ag):=by
   push_cast
   ring
  rw [HopCoins.xR,HopCoins.xR,ay]
  rw [abs_le] at ht ai⊢
  have aK:=Real.sqrt_nonneg (k*ag)
  constructor<;>linarith [ht.1,ht.2,ai.1,ai.2]
 ·have aA:ag=1:=S.Gm aa.1 aa.2 ak
  rw [aA,mul_one]
  have aJ:=akg au
  have a0:=HopCoins.fU (fun b=>S.gz A aa b)
  have aD:=HopCoins.fT (fun b=>S.gz A aa b)
  have aE:=HopCoins.fU (fun b=>S.qGameGoodAt aa S.g2Of
   (fun aa t ah=>S.qG1Service aa.1 aa.2 t ah) A b)
  have aF:=HopCoins.fT (fun b=>S.qGameGoodAt aa S.g2Of
   (fun aa t ah=>S.qG1Service aa.1 aa.2 t ah) A b)
  have hq:(0:ℝ)≤af:=Nat.cast_nonneg af
  have aH:(0:ℝ)≤ab:=Nat.cast_nonneg ab
  have aG:(4:ℝ)≤4*(af+ab+1)*Real.sqrt k:=by nlinarith
  rw [abs_le]
  constructor<;>linarith
omit [DecidableEq R] in
theorem buN [Nonempty M]
 (al:w0 (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt) (Ciphertext CT Salt) (Option K)
  (JointReply K R⊕K))
 (an:Bl (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt))
 (ak:S.Cl):
 S.OB:=by
 classical
 intro A k ag ah af P ar ao hP _ aq δ au
 have ai:guessWin (S.qG1Game A)= ∑' aa,(ProbComp.eval S.toScheme.pke.keyGen aa).toReal*
  guessWin (fun b=>S.gz A aa b):=by
  rw [show S.qG1Game A=fun b=>(ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
   S.gz A aa b from funext (S.WH A)]
  exact vc _ _
 have aj:guessWin (S.qG2Game A)= ∑' aa,(ProbComp.eval S.toScheme.pke.keyGen aa).toReal*
  guessWin (fun b=>S.qGameGoodAt aa S.g2Of
   (fun aa t ab=>S.qG1Service aa.1 aa.2 t ab) A b):=
  vc (ProbComp.eval S.toScheme.pke.keyGen)
   (fun aa b=>S.qGameGoodAt aa S.g2Of
    (fun aa t ab=>S.qG1Service aa.1 aa.2 t ab) A b)
 rw [ai,aj]
 exact S.aj2 _ _ _ (by positivity)
  (fun _=>⟨HopCoins.fU _,HopCoins.fT _⟩)
  (fun _=>⟨HopCoins.fU _,HopCoins.fT _⟩) au
  (fun aa=>S.bvn al an ak aq A k ag ah af ar P ao hP aa)
def WA (aa:PK×SK) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):
 ServiceGJ (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt)
  (JointReply K R⊕K) (Ciphertext CT Salt) (Option K):=
 OM ω.2.2.2.1 (S.c4 aa.1 ω)
noncomputable def JE {k:ℕ}
 (P:KEM.Challenge PK (Ciphertext CT Salt) K→
  QPar k JointPrefix M Salt RejectPrefix Sigma CT K R)
 (aa:PK×SK) (b:Bool) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R):=
 (P (S.eO aa.1 b ω)).prog.toPrefixOnly ((S.WA aa ω).eV k) .g
  (parStep k foEnc) (powTable k (S.u9 aa.1 ω))
theorem aju {k:ℕ}
 (P:KEM.Challenge PK (Ciphertext CT Salt) K→
  QPar k JointPrefix M Salt RejectPrefix Sigma CT K R)
 (aa:PK×SK) (b:Bool) (ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
 (T:JointInput JointPrefix M Salt⊕RejectionInput RejectPrefix Sigma CT Salt→
  JointReply K R⊕K)
 (af: ∀x,tagOf x≠ .g→S.u9 aa.1 ω x=T x):
 (P (S.eO aa.1 b ω)).acceptProb (parStep k foEnc) ((S.WA aa ω).eV k)
  (powTable k T)=
  (S.JE P aa b ω).acceptProb (parStep k foEnc) (P (S.eO aa.1 b ω)).init
   (powTable k T) (univ.filter fun ab=>(P (S.eO aa.1 b ω)).guess ab.1 ab.2):=
 QAdversary.EO QAttack.Bm (P (S.eO aa.1 b ω)).toQAdv
  (parStep k foEnc) _ .g _ _
  (fun z ag=>by
   rcases z with ai|ah
   ·exact absurd rfl ag
   ·funext i
    exact af (.inr (ah i)) (by simp [tagOf])) ()
theorem akl [Nonempty M]
 (aB:w0 (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt) (Ciphertext CT Salt) (Option K)
  (JointReply K R⊕K))
 (aD:Bl (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt))
 (ay:S.Cl) (ai:S.UniformSamplers)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (k ag au ar:ℕ)
 (P:KEM.Challenge PK (Ciphertext CT Salt) K→
  QPar k JointPrefix M Salt RejectPrefix Sigma CT K R)
 (an:Presents k foEnc A P) (hP: ∀af,(P af).QueryBounded ag au ar)
 (aa:PK×SK) (ao:S.AllGood aa.1 aa.2) (b:Bool):
 |((S.qGameGoodAt aa S.g3Of (fun _ t aq=>g5Service t aq) A b) true).toReal-
  ((S.gA A aa b) true).toReal| ≤
  4*(ag:ℝ)*Real.sqrt (k*S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2)+
   S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2:=by
 set ah:=S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2 with aI
 have aj: ∀svc T af,0≤A.acceptProb foStep svc T af∧A.acceptProb foStep svc T af≤1:=
  fun svc T af=>⟨A.wD foStep svc T af,A.wC foStep svc T af⟩
 have ax: ∀(ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
  (_:JointInput JointPrefix M Salt→R),
  0≤S.wg A aa.1 b ω∧S.wg A aa.1 b ω≤1:=fun _ _=>aj _ _ _
 have al: ∀(ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
  (u:JointInput JointPrefix M Salt→R),
  0≤S.xT A aa b ω u∧S.xT A aa b ω u≤1:=fun _ _=>aj _ _ _
 have aA: ∀(ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R)
  (u:JointInput JointPrefix M Salt→R),
  0≤S.gV A aa b ω u∧S.gV A aa b ω u≤1:=fun _ _=>aj _ _ _
 rw [S.Wy A aa ao b,S.Wz ai A aa ao b,HopCoins.xQ _ _ _ ax,
  HopCoins.xQ _ _ _ al]
 have aG: |(∑ω,((S.dH aa) ω).toReal* ∑u,((du JointPrefix M Salt R) u).toReal*
  S.gV A aa b ω u)-
  ∑ω,((S.dH aa) ω).toReal* ∑u,((du JointPrefix M Salt R) u).toReal*
   S.xT A aa b ω u| ≤ah:=by
  refine (HopCoins.Gf (S.dH aa) (fun _=>du JointPrefix M Salt R) _ _
   (fun ω u=>if u (S.toScheme.jointInput aa.1 ω.1 ω.2.1)∈
    S.goodCoins aa.1 aa.2 (S.toScheme.jointInput aa.1 ω.1 ω.2.1).message
    then 0 else 1) fun ω u=>?_).trans ?_
  ·by_cases ak:u (S.toScheme.jointInput aa.1 ω.1 ω.2.1)∈
   S.goodCoins aa.1 aa.2 (S.toScheme.jointInput aa.1 ω.1 ω.2.1).message
   ·rw [ite_eq_left ak,S.Ws A aa b ω u ak,sub_self,abs_zero]
   ·rw [ite_eq_right ak,abs_le]
    have:=al ω u
    have:=aA ω u
    constructor<;>linarith
  ·refine HopCoins.D3 _ _ _ fun ω=>?_
   rw [S.Cu ai aa.1 aa.2 _]
   exact S.toScheme.pke.msgFailProb_le_keyPairMaxFailProb _ _ _
 have hM: ∀ω:dt JointPrefix M Salt RejectPrefix Sigma CT K R,
  (g5Service ω.2.2.2.1 (S.c4 aa.1 ω)).Matches k ((S.WA aa ω).eV k):=
  fun ω=>ServiceGJ.aar aB _ _ (ay.2.2 _ _)
 have aE: |(∑ω,((S.dH aa) ω).toReal* ∑u,((du JointPrefix M Salt R) u).toReal*
  S.wg A aa.1 b ω)-
  ∑ω,((S.dH aa) ω).toReal* ∑u,((du JointPrefix M Salt R) u).toReal*
   S.gV A aa b ω u| ≤4*(ag:ℝ)*Real.sqrt (k*ah):=by
  have h:=aaB
   (ι:=PIdx k (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt))
   (D:=Fin k→JointReply K R⊕K) (V:=Fin k→(K×R)×K)
   (Ω₁:=dt JointPrefix M Salt RejectPrefix Sigma CT K R)
   (Ω₂:=JointInput JointPrefix M Salt→R)
   (S.dH aa) (fun _=>du JointPrefix M Salt R) (parStep k foEnc)
   (fun ω=>(P (S.eO aa.1 b ω)).W)
   (fun ω=>(P (S.eO aa.1 b ω)).init)
   (fun ω=>(P (S.eO aa.1 b ω)).norm_init)
   (fun ω=>(P (S.eO aa.1 b ω)).Lab)
   (fun ω=>S.JE P aa b ω) (fun ω=>powTable k (S.u9 aa.1 ω))
   (fun ω u=>powTable k (S.wP aa ω u)) (fun _ u=>powSet k (S.gl aa u)) (k*ah)
   (fun ω u z aH=>Hp k (S.gl aa u) (S.u9 aa.1 ω) (S.wP aa ω u)
    (fun y aF=>S.OP aa ω u y aF) z aH)
   (fun ω u=>QAttack.aak _ _ _ _ _ _ (fun aJ=>by
    rw [ServiceGJ.aap _ (fun _=>rfl) (fun _ _=>rfl),
     ServiceGJ.aap _ (fun _=>rfl) (fun _ _=>rfl)]) _)
   (fun _ z=>aD k _ (du JointPrefix M Salt R) (fun u=>S.gl aa u) ah
    (fun y=>S.hq ai aa y) z)
   ag
   (fun ω=>by
    unfold JE
    rw [QAttack.yc]
    exact (hP _).1)
   (fun ω _=>univ.filter fun ab=>(P (S.eO aa.1 b ω)).guess ab.1 ab.2)
  have av: ∀ω,S.wg A aa.1 b ω=(S.JE P aa b ω).acceptProb (parStep k foEnc)
   (P (S.eO aa.1 b ω)).init (powTable k (S.u9 aa.1 ω))
   (univ.filter fun ab=>(P (S.eO aa.1 b ω)).guess ab.1 ab.2):=fun ω=>by
   unfold wg
   rw [Cw,(an _ _ (hM ω) (S.u9 aa.1 ω) (S.eO aa.1 b ω)).1]
   exact S.aju P aa b ω _ fun _ _=>rfl
  have aw: ∀ω u,S.gV A aa b ω u=(S.JE P aa b ω).acceptProb (parStep k foEnc)
   (P (S.eO aa.1 b ω)).init (powTable k (S.wP aa ω u))
   (univ.filter fun ab=>(P (S.eO aa.1 b ω)).guess ab.1 ab.2):=fun ω u=>by
   unfold gV
   rw [Cw,(an _ _ (hM ω) (S.wP aa ω u) (S.eO aa.1 b ω)).1]
   exact S.aju P aa b ω _ (S.WB aa ω u)
  simp only [av,aw]
  exact h
 calc _≤_:=abs_sub_le _ (∑ω,((S.dH aa) ω).toReal*
  ∑u,((du JointPrefix M Salt R) u).toReal*S.gV A aa b ω u) _
  _≤_:=add_le_add aE aG
theorem bvq [Nonempty M]
 (an:w0 (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt) (Ciphertext CT Salt) (Option K)
  (JointReply K R⊕K))
 (ao:Bl (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt))
 (al:S.Cl) (ar:S.UniformSamplers)
 (A:QAdv PK JointPrefix M Salt RejectPrefix Sigma CT K R) (k ab aj ai:ℕ) (au:0<k)
 (P:KEM.Challenge PK (Ciphertext CT Salt) K→
  QPar k JointPrefix M Salt RejectPrefix Sigma CT K R)
 (aq:Presents k foEnc A P) (hP: ∀av,(P av).QueryBounded ab aj ai)
 (aa:PK×SK):
 |guessWin (fun b=>S.qGameGoodAt aa S.g3Of (fun _ t ag=>g5Service t ag) A b)-
  guessWin (fun b=>S.gA A aa b)| ≤
  4*(ab+1)*Real.sqrt (k*S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2):=by
 set af:=S.toScheme.pke.keyPairMaxFailProb aa.1 aa.2 with aB
 have aw:0≤af:=S.toScheme.pke.keyPairMaxFailProb_nonneg _ _
 have ax:af≤1:=S.toScheme.pke.keyPairMaxFailProb_le_one _ _
 by_cases ak:S.AllGood aa.1 aa.2
 ·have ht:=S.akl an ao al ar A k ab aj ai P aq hP aa ak true
  have ah:=S.akl an ao al ar A k ab aj ai P aq hP aa ak false
  rw [←aB] at ht ah
  have aH:af≤Real.sqrt (k*af):=aj9 au aw ax
  have ay:4*((ab:ℝ)+1)*Real.sqrt (k*af)=
   4*ab*Real.sqrt (k*af)+4*Real.sqrt (k*af):=by
   ring
  rw [HopCoins.xR,HopCoins.xR,ay]
  rw [abs_le] at ht ah⊢
  have aJ:=Real.sqrt_nonneg (k*af)
  constructor<;>linarith [ht.1,ht.2,ah.1,ah.2]
 ·have aA:af=1:=S.Gm aa.1 aa.2 ak
  rw [aA,mul_one]
  have aI:=akg au
  have a0:=HopCoins.fU
   (fun b=>S.qGameGoodAt aa S.g3Of (fun _ t ag=>g5Service t ag) A b)
  have aD:=HopCoins.fT
   (fun b=>S.qGameGoodAt aa S.g3Of (fun _ t ag=>g5Service t ag) A b)
  have aE:=HopCoins.fU (fun b=>S.gA A aa b)
  have aF:=HopCoins.fT (fun b=>S.gA A aa b)
  have hq:(0:ℝ)≤ab:=Nat.cast_nonneg ab
  have aG:(4:ℝ)≤4*(ab+1)*Real.sqrt k:=by nlinarith
  rw [abs_le]
  constructor<;>linarith
omit [DecidableEq R] in
theorem buR [Nonempty M]
 (al:w0 (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt) (Ciphertext CT Salt) (Option K)
  (JointReply K R⊕K))
 (an:Bl (JointInput JointPrefix M Salt) (RejectionInput RejectPrefix Sigma CT Salt))
 (ak:S.Cl):
 S.OC:=by
 classical
 intro A k ag ah af P ar ao hP _ aq δ au
 have ai:guessWin (S.qG4Game A)= ∑' aa,(ProbComp.eval S.toScheme.pke.keyGen aa).toReal*
  guessWin (fun b=>S.qGameGoodAt aa S.g3Of (fun _ t ab=>g5Service t ab) A b):=
  vc (ProbComp.eval S.toScheme.pke.keyGen)
   (fun aa b=>S.qGameGoodAt aa S.g3Of (fun _ t ab=>g5Service t ab) A b)
 have aj:S.qG5Win A= ∑' aa,(ProbComp.eval S.toScheme.pke.keyGen aa).toReal*
  guessWin (fun b=>S.gA A aa b):=by
  unfold qG5Win
  rw [show S.qG5Game A=fun b=>(ProbComp.eval S.toScheme.pke.keyGen).bind fun aa=>
   S.gA A aa b from funext (S.WI A)]
  exact vc _ _
 rw [ai,aj]
 exact S.aj2 _ _ _ (by positivity)
  (fun _=>⟨HopCoins.fU _,HopCoins.fT _⟩)
  (fun _=>⟨HopCoins.fU _,HopCoins.fT _⟩) au
  (fun aa=>S.bvq al an ak aq A k ag ah af ar P ao hP aa)
end JointKEM
end Gamgee.SaltedFO
end
end
section
public section
namespace Cslib.Quantum.QROM
open Finset MeasuredPrefix
section
variable {X₁ X₂ D Q A:Type} [Fintype X₁] [Fintype X₂] [DecidableEq X₁] [DecidableEq X₂]
theorem ServiceGJ.arf (k:ℕ) (af:ServiceGJ X₁ X₂ D Q A)
 (ai: ∀q d,af.jAt q d=none) (T:PIdx k X₁ X₂→Fin k→D) (ab:Finset (X₁⊕X₂))
 (ag: ∀x,Sum.inl x∉ab):(af.eV k).Bn T (powSet k ab):=by
 intro aj z aa
 have ah:ServiceGJ.z5 (fun _:Fin k=>(none:Option X₂))=none:=by
  simp [ServiceGJ.z5,List.findSome?_eq_none_iff]
 simp only [ServiceGJ.eV,ai] at aa
 rw [OracleComp.queriesWith_bind,List.mem_append] at aa
 rcases aa with aa|aa
 ·unfold ServiceGJ.vO at aa
  split at aa
  ·simp at aa
  ·simp only [OracleComp.queriesWith_map,OracleComp.queriesWith_query,
   List.mem_singleton] at aa
   subst aa
   simp only [powSet,mem_filter,mem_univ,true_and,not_exists]
   intro i h
   exact ag _ h
 ·rw [OracleComp.queriesWith_bind,List.mem_append] at aa
  rcases aa with aa|aa
  ·unfold ServiceGJ.vO at aa
   rw [ah] at aa
   simp at aa
  ·simp at aa
omit [Fintype X₁] [Fintype X₂] [DecidableEq X₁] [DecidableEq X₂] in
theorem Service.ara {k:ℕ} (svc:Service X₁ X₂ D Q A) (aa:ServiceGJ X₁ X₂ D Q A)
 (h:svc.EP aa)
 (svc':Service (Fin k→X₁) (Fin k→X₂) (Fin k→D) (Fin k→Q) (Fin k→A))
 (hM:aa.mM.Matches k svc'):svc.Matches k svc':=by
 intro T ab
 rw [hM T ab]
 funext i
 exact ((h T (ab i)).1).symm
end
section
variable {X₁ X₂ V D Q A:Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype A]
 [DecidableEq A] [DecidableEq X₁] [DecidableEq X₂]
theorem ParRun.aqN {k : ℕ} {ah : Type} [Fintype ah] (aa : ParRun k X₁ X₂ V Q A)
    (step : (Fin k → D) → (EuclideanSpace ℂ (Fin k → V) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k → V)))
    (svc' : Service (Fin k → X₁) (Fin k → X₂) (Fin k → D) (Fin k → Q) (Fin k → A))
    (ab : X₁ ⊕ X₂ → D) (ai : ah → X₁ ⊕ X₂ → D) (af : ah → Finset (X₁ ⊕ X₂))
    (ax : ∀ σ x, x ∈ af σ → tagOf x = .j) (an : ∀ σ x, x ∉ af σ → ai σ x = ab x)
    (aD : ∀ σ, svc'.Bn (powTable k ab) (powSet k (af σ)))
    (aj : ℕ) (hq : aa.prog.count .j ≤ aj) (ag : PMF ah) (q : ℝ)
    (aI : ∀ z : PIdx k X₁ X₂,
      ∑ σ, (ag σ).toReal * (if z ∈ powSet k (af σ) then 1 else 0) ≤ q) :
    |∑ σ, (ag σ).toReal * aa.acceptProb step svc' (powTable k (ai σ)) -
        ∑ σ, (ag σ).toReal * aa.acceptProb step svc' (powTable k ab)| ≤
      2 * aj * Real.sqrt q := by
  set ak : ah → MeasuredPrefix (PIdx k X₁ X₂) (Fin k → D) (Fin k → V) aa.W aa.Lab :=
    fun _ => aa.prog.toPrefixOnly svc' .j step (powTable k ab) with aq
  set al : ah → Finset (aa.Lab × (PIdx k X₁ X₂ × (Fin k → V) × aa.W)) :=
    fun _ => univ.filter fun ar => aa.guess ar.1 ar.2 with aA
  have ao : ∀ (σ : ah) (T : X₁ ⊕ X₂ → D), (∀ x, tagOf x ≠ .j → T x = ab x) →
      aa.acceptProb step svc' (powTable k T) =
        (ak σ).acceptProb step aa.init (powTable k T) (al σ) := by
    intro σ T ay
    have aB : ∀ z : PIdx k X₁ X₂, tagOf z ≠ .j → powTable k ab z = powTable k T z := by
      intro z aL
      funext i
      rcases z with aN | aO
      · exact (ay (Sum.inl (aN i)) fun h => by cases h).symm
      · exact absurd rfl aL
    rw [MeasuredPrefix.acceptProb, aq, aA,
      QAttack.CR svc' .j step (powTable k T) (powTable k ab) aB]
    rfl
  have au : ∑ σ, (ag σ).toReal * aa.acceptProb step svc' (powTable k (ai σ)) =
      ∑ σ, (ag σ).toReal * (ak σ).acceptProb step aa.init (powTable k (ai σ)) (al σ) :=
    sum_congr rfl fun σ _ => by
      rw [ao σ (ai σ) fun x aK => an σ x fun aG => aK (ax σ x aG)]
  have av : ∑ σ, (ag σ).toReal * aa.acceptProb step svc' (powTable k ab) =
      ∑ σ, (ag σ).toReal * (ak σ).acceptProb step aa.init (powTable k ab) (al σ) :=
    sum_congr rfl fun σ _ => by rw [ao σ ab fun _ _ => rfl]
  rw [au, av, abs_sub_comm]
  have aJ : ∀ σ, (ak σ).ServicesAgree (powTable k ab) (powTable k (ai σ)) := fun σ =>
    KA _ _ (powSet k (af σ))
      (Hp k (af σ) ab (ai σ) (an σ)) _
      (QAttack.KM svc' .j step (powTable k ab) (powTable k ab) _
        (aD σ) _)
  have aE : ∀ σ, (ak σ).queryCount ≤ aj := fun σ => by
    rw [aq, QAttack.yc]; exact hq
  have aM := O2H.Z8 (ι := PIdx k X₁ X₂) (D := Fin k → D)
    (V := Fin k → V) (W := aa.W) ah ag step (fun _ => aa.init) (fun _ => aa.norm_init) ak
    (fun _ => powTable k ab) (fun σ => powTable k (ai σ)) (fun σ => powSet k (af σ))
    (fun σ => Hp k (af σ) ab (ai σ) (an σ)) aJ aj aE al
  refine le_trans aM ?_
  rcases Nat.eq_zero_or_pos aj with aw | aH
  · rw [aw, Nat.cast_zero, mul_zero, zero_mul, zero_mul]
  · have aF : ∑ σ, (ag σ).toReal *
        (ak σ).findProb step aa.init (powTable k ab) (powSet k (af σ)) aj ≤ q := by
      have h := aaz (PIdx k X₁ X₂) (Fin k → D) (Fin k → V) aa.W Unit ah
        (PMF.pure ()) (fun _ => ag) step (fun _ => aa.init) (fun _ => aa.norm_init)
        (fun _ => aa.prog.toPrefixOnly svc' .j step (powTable k ab)) (fun _ => powTable k ab)
        (fun _ σ => powSet k (af σ)) q (fun _ z => aI z) aj aH fun _ => by
          rw [QAttack.yc]; exact hq
      simpa [PMF.pure_apply] using h
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt aF) (by positivity)
end
end Cslib.Quantum.QROM
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM Finset MeasuredPrefix
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
theorem btE {ι:Type} [Fintype ι] (u:ι→ℝ) (aa: ∀i,0≤u i)
 (ab: ∑i,u i=1) (x y:ι→ℝ) (B:ℝ) (h: ∀i,|x i-y i| ≤B):
 |∑i,u i*x i- ∑i,u i*y i| ≤B:=by
 rw [←sum_sub_distrib]
 simp_rw [←mul_sub]
 calc|∑i,u i*(x i-y i)| ≤ ∑i,|u i*(x i-y i)| :=abs_sum_le_sum_abs _ _
  _≤ ∑i,u i*B:=sum_le_sum fun i _=>by
   rw [abs_mul,abs_of_nonneg (aa i)]
   exact mul_le_mul_of_nonneg_left (h i) (aa i)
  _=B:=by rw [←sum_mul,ab,one_mul]
theorem bvO {X₁ X₂ V Q A Ch ai D:Type} [Fintype X₁] [Fintype X₂] [Fintype V]
 [AddCommGroup V] [Fintype A] [DecidableEq A] [DecidableEq X₁] [DecidableEq X₂] [Fintype ai]
 (Adv:QAdversary X₁ X₂ V Q A Ch) (enc:D→V)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (hstep:step=transStep enc)
 (k:ℕ) (P:Ch→ParRun k X₁ X₂ V Q A) (aB:Presents k enc Adv P)
 (svc:Service X₁ X₂ D Q A) (ab:ServiceGJ X₁ X₂ D Q A) (ay:svc.EP ab)
 (aA: ∀q d,ab.jAt q d=none) (au:ab.mM.Matches k (ab.eV k))
 (ah:X₁⊕X₂→D) (ag:ai→X₁⊕X₂→D) (aj:ai→Finset (X₁⊕X₂))
 (ao: ∀σ x,x∈aj σ→tagOf x= .j) (av: ∀σ x,x∉aj σ→ag σ x=ah x)
 (aa:Bool→Ch) (ak:ℕ) (hq: ∀c,(P c).prog.count .j≤ak) (af:PMF ai) (q:ℝ)
 (aD: ∀z:PIdx k X₁ X₂,
  ∑σ,(af σ).toReal*(if z∈powSet k (aj σ) then 1 else 0)≤q):
 |guessWin (fun b=>af.bind fun σ=>Adv.output step svc (ag σ) (aa b))-
  guessWin (fun b=>af.bind fun _=>Adv.output step svc ah (aa b))| ≤
  2*ak*Real.sqrt q:=by
 subst hstep
 have hM:svc.Matches k (ab.eV k):=Service.ara svc ab ay _ au
 have aw: ∀(T:X₁⊕X₂→D) (b:Bool),
  (((Adv.output (transStep enc) svc T (aa b)).map (· ==b)) true).toReal=
   if b then (P (aa b)).acceptProb (parStep k enc) (ab.eV k) (powTable k T)
   else 1-(P (aa b)).acceptProb (parStep k enc) (ab.eV k) (powTable k T):=by
  intro T b
  rw [←(aB svc (ab.eV k) hM T (aa b)).1]
  have an:=Adv.wD (transStep enc) svc T (aa b)
  have al:=Adv.wC (transStep enc) svc T (aa b)
  rw [QAdversary.output,PMF.map_apply,tsum_fintype,Fintype.sum_bool]
  cases b
  ·simp only [Bool.true_beq,Bool.false_beq,Bool.not_false,Bool.true_eq_false,
   Bool.false_eq_true,↓reduceIte,zero_add]
   exact aav _ an al
  ·simp only [Bool.true_beq,Bool.false_beq,Bool.not_true,Bool.true_eq_false,↓reduceIte,
   add_zero]
   exact CV _ an al
 have aq: ∀T:ai→X₁⊕X₂→D,
  guessWin (fun b=>af.bind fun σ=>Adv.output (transStep enc) svc (T σ) (aa b))=
   ∑b,((_root_.Cslib.Probability.PMF.uniformOfFintype Bool) b).toReal* ∑σ,(af σ).toReal*
    (((Adv.output (transStep enc) svc (T σ) (aa b)).map (· ==b)) true).toReal:=by
  intro T
  unfold guessWin
  simp only [PMF.map_bind,Rk]
 have ar: ∀b,|∑σ,(af σ).toReal*
  (P (aa b)).acceptProb (parStep k enc) (ab.eV k) (powTable k (ag σ))-
  ∑σ,(af σ).toReal*
   (P (aa b)).acceptProb (parStep k enc) (ab.eV k) (powTable k ah)| ≤
  2*ak*Real.sqrt q:=fun b=>
  ParRun.aqN (P (aa b)) (parStep k enc) (ab.eV k) ah ag aj ao av
   (fun σ=>ServiceGJ.arf k ab aA _ (aj σ)
    fun x aE=>by have:=ao σ _ aE;cases this)
   ak (hq _) af q aD
 have ax: ∀b,|∑σ,(af σ).toReal*
  (((Adv.output (transStep enc) svc (ag σ) (aa b)).map (· ==b)) true).toReal-
  ∑σ,(af σ).toReal*
   (((Adv.output (transStep enc) svc ah (aa b)).map (· ==b)) true).toReal| ≤
  2*ak*Real.sqrt q:=by
  intro b
  simp only [aw]
  cases b
  ·simp only [Bool.false_eq_true,↓reduceIte]
   have h:=ar false
   rw [abs_sub_comm] at h
   convert h using 2
   simp only [mul_sub,mul_one,sum_sub_distrib]
   ring
  ·simpa using ar true
 have al:=aq (fun _=>ah)
 beta_reduce at al
 rw [aq ag,al]
 exact btE _ (fun _=>ENNReal.toReal_nonneg) (Probability.PMF.sum_toReal _) _ _
  _ ax
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
 [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [DecidableEq K] [DecidableEq CT]
 [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
 [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt]
theorem bvN (ao : S.Cl)
    (aq : w0 (JointInput JointPrefix M Salt)
      (RejectionInput RejectPrefix Sigma CT Salt) (Ciphertext CT Salt) (Option K)
      (JointReply K R ⊕ K))
    (ar : Bl (JointInput JointPrefix M Salt)
      (RejectionInput RejectPrefix Sigma CT Salt)) :
    S.OE := by
  classical
  intro A k ay ah ax P aw au _ _ p aj
  have ak : 0 ≤ p := by
    obtain ⟨s, -⟩ := (ProbComp.eval S.sampleSigma).support_nonempty
    exact le_trans ENNReal.toReal_nonneg (aj s)
  have ab : 0 ≤ seedTerm ah (k * p) := by unfold seedTerm; positivity
  unfold qG0RGame qG1Game qGameOf
  refine zK _ _ _ _ ab fun aa _ => ?_
  simp only [PMF.bind_comm (ProbComp.eval S.sampleSigma)]
  refine zK _ _ _ _ ab fun al _ => ?_
  refine zK _ _ _ _ ab fun an _ => ?_
  refine zK _ _ _ _ ab fun aB _ => ?_
  refine zK _ _ _ _ ab fun t _ => ?_
  have av : ∀ x, ∑ σ, (ProbComp.eval S.sampleSigma σ).toReal *
      (if x ∈ S.Ee aa.1 σ then 1 else 0) ≤ p := by
    intro x
    rcases x with x | j
    · simp only [S.JA, ↓reduceIte, mul_zero, sum_const_zero]
      exact ak
    · simp only [S.OS]
      by_cases ai : j.keyPrefix = S.toScheme.rejectionPrefix aa.1
      · simp only [ai, true_and, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
        exact aj _
      · simp only [ai, false_and, ↓reduceIte, mul_zero, sum_const_zero]
        exact ak
  set ag : Ciphertext CT Salt := ⟨S.toScheme.pke.encDet aa.1 al
    (gOf t (S.toScheme.jointInput aa.1 al an)).coins, an⟩ with aA
  refine bvO A foEnc foStep Cw k P aw
    (S.qG1Service aa.1 aa.2 t ag) (S.zO aa.1 aa.2 t ag)
    (ao.2.1 _ _ _ _) (fun _ _ => rfl) (aq k _)
    (combine (gOf t) (jOf t)) (fun σ => combine (gOf t) (S.jSeedOf aa.1 σ t))
    (fun σ => S.Ee aa.1 σ) ?_ ?_ _ ah (fun c => (au c).2.1) _ (k * p)
    (ar k Sigma _ _ p av)
  · intro σ x af
    rcases x with x | j
    · exact absurd af (S.JA _ _ _)
    · rfl
  · intro σ x af
    rcases x with x | j
    · rfl
    · rw [S.OS] at af
      simp only [aax, jSeedOf, af, ↓reduceIte]
end JointKEM
end Gamgee.SaltedFO
end
end
section
@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
namespace Gamgee.SaltedFO
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Probability Cslib.Quantum Cslib.Quantum.QROM
variable {PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type}
namespace JointKEM
variable (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
 [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
 [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
 [Fintype CT] [DecidableEq K] [DecidableEq CT]
 [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
 [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt]
theorem buL : S.Cl := by
  refine ⟨fun pk sk σ af T c => ?_, fun pk sk t af T c => ?_, fun t af T c => ?_⟩
  · by_cases aa : c = af
    · simp [qService, decapsService, JF, ServiceGJ.mM, ServiceGJ.iM, aa]
    · rcases ab : S.toScheme.pke.dec sk c.pke with _ | ah
      · simp [qService, decapsService, JF, ServiceGJ.mM, ServiceGJ.iM, aa,
          ab, qDecaps, qDecapsWith, readJ]
      · by_cases ag : S.toScheme.pke.encDet pk ah
            (Sum.elim id (fun _ => (⟨0, 0⟩ : JointReply K R))
              (T (.inl (S.toScheme.jointInput pk ah c.salt)))).coins = c.pke
        · simp [qService, decapsService, JF, ServiceGJ.mM, ServiceGJ.iM, aa,
            ab, qDecaps, qDecapsWith, readJ, readG, ag]
        · simp [qService, decapsService, JF, ServiceGJ.mM, ServiceGJ.iM, aa,
            ab, qDecaps, qDecapsWith, readJ, readG, ag]
  · by_cases aa : c = af
    · simp [qG1Service, decapsService, zO, ServiceGJ.mM, ServiceGJ.iM, aa]
    · rcases ab : S.toScheme.pke.dec sk c.pke with _ | ah
      · simp [qG1Service, decapsService, zO, ServiceGJ.mM, ServiceGJ.iM,
          aa, ab, qDecapsWith]
      · by_cases ag : S.toScheme.pke.encDet pk ah
            (Sum.elim id (fun _ => (⟨0, 0⟩ : JointReply K R))
              (T (.inl (S.toScheme.jointInput pk ah c.salt)))).coins = c.pke
        · simp [qG1Service, decapsService, zO, ServiceGJ.mM, ServiceGJ.iM,
            aa, ab, qDecapsWith, readG, ag]
        · simp [qG1Service, decapsService, zO, ServiceGJ.mM, ServiceGJ.iM,
            aa, ab, qDecapsWith, readG, ag]
  · by_cases aa : c = af
    · simp [g5Service, decapsService, OM, ServiceGJ.mM, ServiceGJ.iM, aa]
    · simp [g5Service, decapsService, OM, ServiceGJ.mM, ServiceGJ.iM, aa]
theorem bvx [Nonempty M] {al ao aq an:Type} [Fintype al] [Fintype ao]
 [Fintype aq] [Fintype an]
 (ak:BSim al ao aq an JointPrefix M Salt RejectPrefix Sigma CT K R)
 (aA:S.OE) (ax:S.OB) (ay:S.OC)
 (aw:S.Oy):S.QIndCcaBoundDepth ak:=by
 intro A k ab ah ag P ar hP ai af aa aG p aj δ ε aD aE au aH
 have aK:=aA A k ab ah ag P hP ai af aa p aD
 have av:=ax A k ab ah ag P ar hP ai af aa δ au
 have aL:=ay A k ab ah ag P ar hP ai af aa δ au
 rw [S.ajR aa A,S.ajQ A] at av
 have aF: |S.qIndCcaWin A-S.qG5Win A| ≤hopsBound ab ah ag (k*p) (k*δ):=by
  rw [S.akx aa A]
  have aN:=abs_sub_le (guessWin (S.qG0RGame A)) (guessWin (S.qG1Game A)) (S.qG5Win A)
  have aO:=abs_sub_le (guessWin (S.qG1Game A)) (guessWin (S.qG4Game A)) (S.qG5Win A)
  unfold hopsBound failTermFallback
  linarith
 have c1:=aw A k ab ah ag P hP ai af aa
 have c2:=S.ajP A _ _ _ af aa
 have aI:=S.ajO A _ _ _ af aa aj aE
 have aJ:=S.ajI aa ε aH
 rw [←S.akp ak _ A
  (S.aks ak A _ _ _ af aG)] at c2
 have aM:(4:ℝ)*((k*ab:ℕ):ℝ)*aj=4*ab*(k*aj):=by push_cast;ring
 have aB: |S.qG5Win A-1/2| ≤
  challengeBound ab (S.toScheme.pke.qCpaAdvantage (S.qCpaReduction ak A)) (k*aj)
   (Fintype.card M) ε:=by
  refine c1.trans ?_
  unfold challengeBound
  gcongr
  linarith
 unfold qIndCcaAdvantage
 calc|S.qIndCcaWin A-1/2|
  ≤ |S.qIndCcaWin A-S.qG5Win A| + |S.qG5Win A-1/2| :=abs_sub_le _ _ _
  _≤_:=add_le_add aF aB
theorem bvw [Nonempty M] (al:S.OE)
 (ai:S.OB) (aj:S.OC) (ah:S.Oy):
 S.btD:=by
 intro k ab af aa ax aA aB ay A P ao hP ak ag an p aw δ ε aq ar au av
 exact S.bvx _ al ai aj ah A k ab af aa P ao hP ak ag an
  (akn _ _ _ ax aA aB ay) p aw δ ε aq ar au av
end JointKEM
def btu:Prop:=
 ∀(PK SK M R CT JointPrefix Salt RejectPrefix Sigma K:Type)
  (S:JointKEM PK SK M R CT JointPrefix Salt RejectPrefix Sigma K)
  [AddCommGroup K] [AddCommGroup R] [Fintype K] [Fintype R]
  [Fintype JointPrefix] [Fintype M] [Fintype Salt] [Fintype RejectPrefix] [Fintype Sigma]
  [Fintype CT] [DecidableEq K] [DecidableEq CT]
  [DecidableEq (Ciphertext CT Salt)] [DecidableEq RejectPrefix] [DecidableEq Sigma]
  [DecidableEq JointPrefix] [DecidableEq M] [DecidableEq Salt] [DecidableEq R] [Nonempty M],
  S.OE∧S.OB∧S.OC∧S.Oy
theorem bvY:btu:=by
 intro PK SK M R CT JointPrefix Salt RejectPrefix Sigma K S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 have ab:=S.buL
 have aa:=ars (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt) (Ciphertext CT Salt) (Option K)
  (JointReply K R⊕K)
 have af:=arx (JointInput JointPrefix M Salt)
  (RejectionInput RejectPrefix Sigma CT Salt)
 exact ⟨S.bvN ab aa af,S.buN aa af ab,
  S.buR aa af ab,S.bt2 aa⟩
end Gamgee.SaltedFO
end
end
section
public section
namespace Cslib.Quantum.O2H
open Finset
open scoped BigOperators
@[expose] def bLL (ι V W α Ω:Type*) [Fintype ι] [Fintype V] [Fintype W]
 [DecidableEq ι] [Fintype Ω]:Prop:=
 ∀(μ:PMF Ω) (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (U:ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ψ:ValueState ι V W),‖ψ‖ =1→
  ∀(H:ι→α) (G:Ω→ι→α) (S:Ω→Finset ι) (p:ℝ),
   (∀ω x,x∉S ω→G ω x=H x)→
   (∀x,∑ω,(μ ω).toReal*(if x∈S ω then 1 else 0)≤p)→
  ∀(T:ℕ) (aa:Ω→Finset (ι×V×W)),
   |(∑ω,(μ ω).toReal*gq step U ψ H T (aa ω))-
    ∑ω,(μ ω).toReal*gq step U ψ (G ω) T (aa ω)| ≤
    4*T*Real.sqrt p
@[expose] def bLN (ι V W α Ω:Type*) [Fintype ι] [Fintype V]
 [Fintype W] [DecidableEq ι] [Fintype Ω]:Prop:=
 ∀(μ:PMF Ω) (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (U:ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ψ:ValueState ι V W),‖ψ‖ =1→
  ∀(H:ι→α) (G:Ω→ι→α) (S:Ω→Finset ι) (p:ℝ),
   (∀ω x,x∉S ω→G ω x=H x)→
   (∀x,∑ω,(μ ω).toReal*(if x∈S ω then 1 else 0)≤p)→
  ∀(T:ℕ) (aa:Ω→Finset (ι×V×W)),
   |(∑ω,(μ ω).toReal*gq step U ψ H T (aa ω))-
    ∑ω,(μ ω).toReal*gq step U ψ (G ω) T (aa ω)| ≤
    2*Real.sqrt ((T+1)*(4*T*p))
variable {ι V W α:Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]
@[expose] def bLU (ι V W α Ω₁ Ω₂:Type*) [Fintype ι] [Fintype V]
 [Fintype W] [DecidableEq ι] [Fintype Ω₁] [Fintype Ω₂]:Prop:=
 ∀(ν:PMF Ω₁) (μ:Ω₁→PMF Ω₂) (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (U:Ω₁→ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ψ:Ω₁→ValueState ι V W),
  (∀aa,‖ψ aa‖ =1)→
  ∀(H:Ω₁→ι→α) (S:Ω₁→Ω₂→Finset ι) (p:ℝ),
   (∀aa x,∑ab,(μ aa ab).toReal*(if x∈S aa ab then 1 else 0)≤p)→
  ∀T:ℕ,∑aa,(ν aa).toReal* ∑ab,(μ aa ab).toReal*
   Bj step (U aa) (ψ aa) (H aa) (S aa ab) T≤4*T*p
@[expose] def bLM (ι V W α Ω₁ Ω₂:Type*) [Fintype ι] [Fintype V]
 [Fintype W] [DecidableEq ι] [Fintype Ω₁] [Fintype Ω₂]:Prop:=
 ∀(ν:PMF Ω₁) (μ:Ω₁→PMF Ω₂) (step:α→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
  (U:Ω₁→ℕ→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ψ:Ω₁→ValueState ι V W),
  (∀aa,‖ψ aa‖ =1)→
  ∀(H:Ω₁→ι→α) (G:Ω₁→Ω₂→ι→α) (S:Ω₁→Ω₂→Finset ι) (p:ℝ),
   (∀aa ab x,x∉S aa ab→G aa ab x=H aa x)→
   (∀aa x,∑ab,(μ aa ab).toReal*(if x∈S aa ab then 1 else 0)≤p)→
  ∀(T:ℕ) (af:Ω₁→Ω₂→Finset (ι×V×W)),
   |(∑aa,(ν aa).toReal* ∑ab,(μ aa ab).toReal*
    gq step (U aa) (ψ aa) (H aa) T (af aa ab))-
    ∑aa,(ν aa).toReal* ∑ab,(μ aa ab).toReal*
     gq step (U aa) (ψ aa) (G aa ab) T (af aa ab)| ≤
    4*T*Real.sqrt p
end Cslib.Quantum.O2H
end
end
section
public section
namespace Cslib.Quantum.Zhandry.arZ
open Finset
instance bOw:Fact (Nat.Prime 5):=⟨Nat.prime_five⟩
end Cslib.Quantum.Zhandry.arZ
end
end
section
public section
namespace Cslib.Quantum.QuantumGL
open Finset BitString
variable {K W:Type} [Fintype K] [DecidableEq K] [Fintype W]
noncomputable def Rm
 (U:(K→Bool)→EuclideanSpace ℂ (Bool×W)≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool×W))
 (α:EuclideanSpace ℂ (Bool×W)) (s r:K→Bool):ℝ:=
 ∑w:W,‖(U r α).ofLp (s⬝ᵥ r,w)‖ ^2
noncomputable def Hr
 (U:(K→Bool)→EuclideanSpace ℂ (Bool×W)≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool×W))
 (α:EuclideanSpace ℂ (Bool×W)) (s:K→Bool):ℝ:=
 (∑r:K→Bool,Rm U α s r)/2^Fintype.card K-1/2
def arM (K W : Type) [Fintype K] [DecidableEq K] [Fintype W] : Prop :=
 ∀ (U : (K → Bool) → EuclideanSpace ℂ (Bool × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × W))
  (α : EuclideanSpace ℂ (Bool × W)), ‖α‖ = 1 → ∀ s : K → Bool,
   4 * Hr U α s ^ 2 ≤ measureProb (glRun U α) (univ.filter fun p => p.1 = s)
def arL (K W:Type) [Fintype K] [DecidableEq K] [Fintype W]:Prop:=
 ∀(U:(K→Bool)→EuclideanSpace ℂ (Bool×W)≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool×W))
  (α:EuclideanSpace ℂ (Bool×W)),‖α‖ =1→ ∀s:K→Bool,
   ∑w:Bool×W,star (α.ofLp w)*(glRun U α).ofLp (s,w)=((2*Hr U α s:ℝ):ℂ)
noncomputable def vk (φ:EuclideanSpace ℂ (Reg K W)) (r:K→Bool):
 EuclideanSpace ℂ (Bool×W):=
 WithLp.toLp 2 fun x=>φ.ofLp (r,x)
noncomputable def y6 (ψ:EuclideanSpace ℂ (Bool×W)):EuclideanSpace ℂ (Bool×W):=
 WithLp.toLp 2 fun x=>((signVal x.1:ℝ):ℂ)*ψ.ofLp x
omit [Fintype K] [DecidableEq K] in
theorem aaN
 (U:(K→Bool)→EuclideanSpace ℂ (Bool×W)≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool×W))
 (φ:EuclideanSpace ℂ (Reg K W)) (r:K→Bool):
 vk (ctrlApply U φ) r=U r (vk φ r):=by ext;rfl
omit [Fintype K] [DecidableEq K] [Fintype W] in
theorem arV (φ:EuclideanSpace ℂ (Reg K W)) (r:K→Bool):
 vk (phaseOut φ) r=y6 (vk φ r):=by ext;rfl
omit [Fintype W] in
theorem arQ (c:ℂ) (ψ:EuclideanSpace ℂ (Bool×W)):
 y6 (c•ψ)=c•y6 ψ:=by
 ext x
 simp only [y6,PiLp.smul_apply,smul_eq_mul]
 ring
noncomputable abbrev hc (K:Type) [Fintype K]:ℂ:=(((Real.sqrt (2^Fintype.card K))⁻¹ :ℝ):ℂ)
omit [DecidableEq K] in
theorem arN:hc K*hc K=(((2:ℝ)^Fintype.card K)⁻¹ :ℝ):=by
 rw [←Complex.ofReal_mul,←mul_inv,Real.mul_self_sqrt (by positivity)]
theorem aaL (φ:EuclideanSpace ℂ (Reg K W)) (p:Reg K W):
 (hadamardR φ).ofLp p=
  hc K* ∑a:K→Bool,((signVal (a⬝ᵥ p.1):ℝ):ℂ)*φ.ofLp (a,p.2):=by
 rw [hadamardR,hadamardTransform_apply]
 rfl
theorem arU (α:EuclideanSpace ℂ (Bool×W)) (r:K→Bool):
 vk (hadamardR (startState (K:=K) α)) r=hc K•α:=by
 ext x
 simp only [vk,PiLp.smul_apply,smul_eq_mul]
 rw [aaL,sum_eq_single 0 (fun a _ ab=>by simp [startState,ab]) (by simp)]
 have aa:signVal (0:Bool)=1:=rfl
 simp [startState,aa]
omit [Fintype K] [DecidableEq K] in
theorem Rl {ι:Type} [Fintype ι] (x y:EuclideanSpace ℂ ι):
 inner ℂ x y= ∑i,star (x.ofLp i)*y.ofLp i:=by
 rw [EuclideanSpace.inner_eq_star_dotProduct]
 simp only [dotProduct,Pi.star_apply]
 exact sum_congr rfl fun _ _=>mul_comm _ _
omit [Fintype K] [DecidableEq K] in
theorem arO (ψ:EuclideanSpace ℂ (Bool×W)):
 inner ℂ ψ (y6 ψ)=
  (((∑w,‖ψ.ofLp (false,w)‖ ^2)- ∑w,‖ψ.ofLp (true,w)‖ ^2:ℝ):ℂ):=by
 rw [Rl,Fintype.sum_prod_type,Fintype.sum_bool]
 have aa: ∀(b:ℝ) (z:ℂ),star z*((b:ℂ)*z)=((b* ‖z‖ ^2:ℝ):ℂ):=by
  intro b z
  rw [show star z*((b:ℂ)*z)=(b:ℂ)*((starRingEnd ℂ) z*z) by
   rw [Complex.star_def];ring,Complex.conj_mul']
  push_cast;ring
 simp only [y6,aa,signVal_true,signVal_false]
 push_cast
 rw [sub_eq_add_neg,←sum_neg_distrib,add_comm]
 congr 1<;>exact sum_congr rfl fun _ _=>by ring
omit [Fintype K] [DecidableEq K] in
theorem arW (ψ:EuclideanSpace ℂ (Bool×W)):
 (∑w,‖ψ.ofLp (false,w)‖ ^2)+ ∑w,‖ψ.ofLp (true,w)‖ ^2= ‖ψ‖ ^2:=by
 rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
omit [DecidableEq K] in
theorem arT
 (U:(K→Bool)→EuclideanSpace ℂ (Bool×W)≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool×W))
 (α:EuclideanSpace ℂ (Bool×W)) (ab: ‖α‖ =1) (s r:K→Bool):
 signVal (r⬝ᵥ s)*((∑w,‖(U r α).ofLp (false,w)‖ ^2)-
  ∑w,‖(U r α).ofLp (true,w)‖ ^2)=2*Rm U α s r-1:=by
 have aa:=arW (U r α)
 rw [LinearIsometryEquiv.norm_map,ab,one_pow] at aa
 rw [dotProduct_comm,Rm]
 cases s⬝ᵥ r
 ·rw [signVal_false];linarith
 ·rw [signVal_true];linarith
theorem arR:arL K W:=by
 intro U α ah s
 have af: ∀a,vk (ctrlApply (fun r=>(U r).symm)
  (phaseOut (ctrlApply U (hadamardR (startState (K:=K) α))))) a=
   hc K•(U a).symm (y6 (U a α)):=by
  intro a
  rw [aaN,arV,aaN,arU,map_smul,
   arQ,map_smul]
 set aa:=ctrlApply (fun r=>(U r).symm)
  (phaseOut (ctrlApply U (hadamardR (startState (K:=K) α)))) with aj
 have ag: ∀a,∑w,star (α.ofLp w)*(aa.ofLp (a,w))=
  hc K*(((∑w,‖(U a α).ofLp (false,w)‖ ^2)- ∑w,‖(U a α).ofLp (true,w)‖ ^2:ℝ):
   ℂ):=by
  intro a
  have ab: ∀w,aa.ofLp (a,w)=(vk aa a).ofLp w:=fun _=>rfl
  simp only [ab,af,PiLp.smul_apply,smul_eq_mul]
  have ai:inner ℂ (U a α) (y6 (U a α))=inner ℂ α ((U a).symm (y6 (U a α))):=by
   conv_lhs=>rw [←LinearIsometryEquiv.apply_symm_apply (U a) (y6 (U a α))]
   rw [LinearIsometryEquiv.inner_map_map]
  rw [←arO,ai,Rl,mul_sum]
  exact sum_congr rfl fun _ _=>by ring
 calc
  _= ∑w,star (α.ofLp w)*(hc K* ∑a:K→Bool,((signVal (a⬝ᵥ s):ℝ):ℂ)*
   aa.ofLp (a,w)):=sum_congr rfl fun w _=>by rw [glRun,aaL]
  _=hc K* ∑a:K→Bool,((signVal (a⬝ᵥ s):ℝ):ℂ)*
   ∑w,star (α.ofLp w)*aa.ofLp (a,w):=by
   simp only [mul_sum]
   rw [sum_comm]
   exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring
  _=hc K*hc K* ∑a:K→Bool,(((signVal (a⬝ᵥ s)*
   ((∑w,‖(U a α).ofLp (false,w)‖ ^2)- ∑w,‖(U a α).ofLp (true,w)‖ ^2)):ℝ):
    ℂ):=by
   simp only [ag,mul_sum]
   exact sum_congr rfl fun _ _=>by push_cast;ring
  _=_:=by
   simp only [arT U α ah s,arN]
   rw [←Complex.ofReal_sum,←Complex.ofReal_mul]
   congr 1
   rw [Hr,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fun,
    Fintype.card_bool,nsmul_eq_mul,mul_one]
   push_cast
   field_simp
omit [Fintype K] [DecidableEq K] in
theorem arP (φ:EuclideanSpace ℂ (Reg K W)) (r:K→Bool):
 ‖vk φ r‖ ^2= ∑w,‖φ.ofLp (r,w)‖ ^2:=by
 rw [EuclideanSpace.norm_sq_eq]
 rfl
theorem arS:arM K W:=by
 intro U α ab s
 have af:=arR U α ab s
 have ah:measureProb (glRun U α) (univ.filter fun p=>p.1=s)=
  ‖vk (glRun U α) s‖ ^2:=by
  rw [arP,measureProb,sum_filter,Fintype.sum_prod_type,
   sum_eq_single s (fun b _ ag=>by simp [ag]) (by simp)]
  simp
 rw [ah]
 have aa: ‖inner ℂ α (vk (glRun U α) s)‖ ≤ ‖vk (glRun U α) s‖ :=by
  have:=norm_inner_le_norm (𝕜:=ℂ) α (vk (glRun U α) s)
  rwa [ab,one_mul] at this
 have ai:inner ℂ α (vk (glRun U α) s)=((2*Hr U α s:ℝ):ℂ):=by
  rw [Rl,←af]
  rfl
 rw [ai,Complex.norm_real,Real.norm_eq_abs] at aa
 have aj:(2*Hr U α s)^2≤ ‖vk (glRun U α) s‖ ^2:=by
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) aa 2
 nlinarith
theorem aaM
 (U : (K → Bool) → EuclideanSpace ℂ (Bool × W) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × W))
 (α : EuclideanSpace ℂ (Bool × W)) (aa : ‖α‖ = 1) (s : K → Bool) :
 4 * ((∑ r : K → Bool, ∑ w : W, ‖(U r α).ofLp (s ⬝ᵥ r, w)‖ ^ 2) / 2 ^ Fintype.card K -
  1 / 2) ^ 2 ≤ measureProb (glRun U α) (univ.filter fun p => p.1 = s) :=
 arS U α aa s
end Cslib.Quantum.QuantumGL
end
end
