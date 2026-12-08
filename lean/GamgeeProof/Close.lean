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
import GamgeeProof.Spec
import GamgeeProof.Dense
import GamgeeProof.C001
import GamgeeProof.C002
import GamgeeProof.C003
import GamgeeProof.C004
import GamgeeProof.C005
import GamgeeProof.C006
import GamgeeProof.C007
import GamgeeProof.C008
import GamgeeProof.C009
import GamgeeProof.C010
import GamgeeProof.C011
import GamgeeProof.C012
import GamgeeProof.C013
import GamgeeProof.C014
import GamgeeProof.C015
import GamgeeProof.C016
import GamgeeProof.C017
import GamgeeProof.C018
import GamgeeProof.C019
import GamgeeProof.C020
import GamgeeProof.C021
import GamgeeProof.C022
import GamgeeProof.C023
import GamgeeProof.C024
import GamgeeProof.C025
import GamgeeProof.C026
import GamgeeProof.C027
import GamgeeProof.C028
import GamgeeProof.C029
import GamgeeProof.C030
import GamgeeProof.C031
import GamgeeProof.C032
import GamgeeProof.C033
import GamgeeProof.C034
import GamgeeProof.C035
import GamgeeProof.C036
import GamgeeProof.C037
import GamgeeProof.C038
import GamgeeProof.C039
import GamgeeProof.C040
import GamgeeProof.C041
import GamgeeProof.C042
import GamgeeProof.C043
import GamgeeProof.C044
import GamgeeProof.C045
import GamgeeProof.C046
import GamgeeProof.C047
import GamgeeProof.C048
import GamgeeProof.C049
import GamgeeProof.C050
import GamgeeProof.C051
import GamgeeProof.C052
import GamgeeProof.C053
import GamgeeProof.C054
import GamgeeProof.C055
import GamgeeProof.C056
import GamgeeProof.C057
import GamgeeProof.C058
import GamgeeProof.C059
import GamgeeProof.C060
import GamgeeProof.C061
import GamgeeProof.C062
import GamgeeProof.C063
import GamgeeProof.C064
import GamgeeProof.C065
import GamgeeProof.C066
import GamgeeProof.C067
import GamgeeProof.C068
import GamgeeProof.C069
import GamgeeProof.C070
import GamgeeProof.C071
import GamgeeProof.C072
import GamgeeProof.C073
import GamgeeProof.C074
import GamgeeProof.C075
import GamgeeProof.C076
import GamgeeProof.C077
import GamgeeProof.C078
import GamgeeProof.C079
import GamgeeProof.C080
import GamgeeProof.C081
import GamgeeProof.C082
import GamgeeProof.C083
import GamgeeProof.C084
import GamgeeProof.C085
import GamgeeProof.C086
import GamgeeProof.C087
import GamgeeProof.C088
import GamgeeProof.C089
import GamgeeProof.C090
import GamgeeProof.C091
import GamgeeProof.C092
import GamgeeProof.C093
import GamgeeProof.C094
import GamgeeProof.C095
import GamgeeProof.C096
import GamgeeProof.C097
import GamgeeProof.C098
import GamgeeProof.C099
import GamgeeProof.C100
import GamgeeProof.C101
import GamgeeProof.C102
import GamgeeProof.C103
import GamgeeProof.C104
import GamgeeProof.C105
import GamgeeProof.C106
import GamgeeProof.C107
import GamgeeProof.C108
section
namespace Gamgee.DFR.cB
open Gamgee.DFR Finset
def De (w:ℕ):ℕ:=co.getD (HS.getD w 0) 0
theorem aAo (d:Idx) (k:ℕ) (aa:k<8):
 sig gamgee128 d (iO k)=(b8.getD (HS.getD (vo d).val 0) []).getD k 0:=by
 rw [aAn d k aa]
 exact aw3 (vo d) ⟨k,aa⟩
theorem aAi:
 ∑d:Idx,((De (vo d).val:ℕ):ℝ)/2^160≤ym:=by
 have aa:Set.InjOn (vo) (univ:Finset Idx):=fun a _ b _ h=>bfI h
 rw [←Finset.sum_image (f:=fun w:Fin 254=>((De w.val:ℕ):ℝ)/2^160) aa]
 refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
  (fun _ _ _=>by positivity)) (le_of_eq ?_)
 have ht:((List.range 254).map De).sum=1940197264201666001923366677339878521500948:=
  aAj
 rw [←Finset.sum_div,Fin.sum_univ_eq_sum_range (fun w=>((De w:ℕ):ℝ)),←Nat.cast_sum,
  ←list_range_sum_nat,ht]
 unfold ym
 norm_num
where
 list_range_sum_nat: ∀(n:ℕ),((List.range n).map De).sum= ∑i∈range n,De i:=by
  intro n
  induction n with
  |zero=>simp
  |succ n ab=>rw [List.range_succ,List.map_append,List.sum_append,ab,Finset.sum_range_succ];simp
theorem ab_:Iw gamgee128 qG 8 ym:=by
 refine ⟨fun d=>((De (vo d).val:ℕ):ℝ)/2^160,aAi,fun d=>⟨by positivity,?_⟩⟩
 have aa:=bfJ (vo d)
 exact awY (aue d) (bfH d) (aAo d) (auf _ aa)
end Gamgee.DFR.cB
end
section
namespace Gamgee.DFR
section
variable (P:Params)
open Gamgee.ReedMuller
theorem bkv {q Rtot : ℝ}
 (af : 16 ≤ P.n1) (ag : P.n1 ≤ 255)
 (aA : P.n1 = 2 * ((P.n1 - 16) / 2) + 16)
 (av : MS P ((P.n1 - 16) / 2))
 (aq : MQ P ((P.n1 - 16) / 2 + 1))
 (an : TY P ((P.n1 - 16) / 2 + 1))
 (al : MeasureChange P q ((P.n1 - 16) / 2 + 1))
 (ak : FI P ((P.n1 - 16) / 2 + 1))
 (aj : ConditionalTilt P q ((P.n1 - 16) / 2 + 1))
 (ao : MR P q ((P.n1 - 16) / 2 + 1))
 (ai : Lc P q)
 (ar : Ix P q ((P.n1 - 16) / 2 + 1))
 (au : Iw P q ((P.n1 - 16) / 2 + 1) Rtot)
 (α : Concrete.GF256) (aG : orderOf α = 255) (e : Concrete.GF256 ≃ code 7 P.mult) (M : Matrix (Fin P.n) (Fin P.n) (ZMod 2))
 (aa : Fin 16 → Concrete.GF256) :
 prob (FAIL α e M aa) ≤ (P.n1.choose ((P.n1 - 16) / 2 + 1) : ℝ) * Rtot ^ ((P.n1 - 16) / 2 + 1) := by
 set m := (P.n1 - 16) / 2 + 1 with aI
 have ax : m ≠ 0 := by omega
 obtain ⟨r, aD, ab⟩ := au
 have ah : ∀ d, Ajoint P m d ≤ r d ^ m := by
  intro d
  obtain ⟨_, aH, aF, aw⟩ := ab d
  refine le_trans (le_min (ID _) ?_) aw
  refine (al d).trans ?_
  exact mul_le_mul_of_nonneg_left
   (abh P ak aj ao ai ar d aH aF) (aep _ _ _ _)
 have aB : ∀ d, (avg fun K : Key P => ux P d K ^ m) ^ ((m : ℝ)⁻¹) ≤ r d := by
  intro d
  rw [an d]
  calc Ajoint P m d ^ ((m : ℝ)⁻¹) ≤ (r d ^ m) ^ ((m : ℝ)⁻¹) :=
   Real.rpow_le_rpow (xF _) (ah d) (by positivity)
   _ = r d := Real.pow_rpow_inv_natCast (ab d).1 ax
 have aE : ∑ d : Idx, (avg fun K : Key P => ux P d K ^ m) ^ ((m : ℝ)⁻¹) ≤ Rtot :=
  (Finset.sum_le_sum fun d _ => aB d).trans aD
 have ay : avg (fun K : Key P => AA P K ^ m) ≤ Rtot ^ m :=
  aq.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun d _ =>
   Real.rpow_nonneg (avg_nonneg fun K => pow_nonneg (xF _) _) _) aE m)
 calc prob (FAIL α e M aa) ≤ prob (BAD (P := P) ((P.n1 - 16) / 2)) := bk4 af ag aA α aG e M aa
  _ ≤ _ := av
  _ ≤ _ := mul_le_mul_of_nonneg_left ay (Nat.cast_nonneg _)
end
theorem M8:0≤qG:=by unfold qG;norm_num
theorem M7:qG≤1/2:=by unfold qG;norm_num
theorem aeZ:0<qG:=by unfold qG;norm_num
theorem aeY:qG<1:=by unfold qG;norm_num
theorem bMs
 (α : Concrete.GF256) (ab : orderOf α = 255)
 (e : Concrete.GF256 ≃ ReedMuller.code 7 gamgee128.mult)
 (M : Matrix (Fin gamgee128.n) (Fin gamgee128.n) (ZMod 2))
 (aa : Fin 16 → Concrete.GF256) :
 prob (FAIL α e M aa) ≤ (2 : ℝ) ^ (-(133701 : ℝ) / 1000) := by
 have h := bkv gamgee128 (q := qG) (Rtot := ym) (by decide) (by decide)
  (by decide)
  (Na gamgee128 (by decide) _)
  (MX gamgee128 _) (M6 gamgee128 _)
  (M5 gamgee128 aeZ aeY _) ae1 aeE
  (M4 gamgee128 M8 M7 _)
  (MW gamgee128 M8 M7) (ae2 qG) cB.ab_ α ab e M aa
 rw [bkT, aeA] at h
 exact h.trans (by exact_mod_cast aeL)
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
theorem Ub (P:Params) {q Rtot:ℝ} (delta:ℕ)
 (aq:MS P delta) (al:MQ P (delta+1))
 (aj:TY P (delta+1)) (ai:MeasureChange P q (delta+1))
 (ah:FI P (delta+1)) (ag:ConditionalTilt P q (delta+1))
 (ak:MR P q (delta+1)) (af:Lc P q)
 (an:Ix P q (delta+1)) (ao:Iw P q (delta+1) Rtot):
 prob (BAD (P:=P) delta)≤(P.n1.choose (delta+1):ℝ)*Rtot^(delta+1):=by
 set m:=delta+1 with aD
 have au:m≠0:=by omega
 obtain ⟨r,ax,aa⟩:=ao
 have ab: ∀d,Ajoint P m d≤r d^m:=by
  intro d
  obtain ⟨_,aB,aA,ar⟩:=aa d
  refine le_trans (le_min (ID _) ?_) ar
  refine (ai d).trans ?_
  exact mul_le_mul_of_nonneg_left
   (abh P ah ag ak af an d aB aA) (aep _ _ _ _)
 have aw: ∀d,(avg fun K:Key P=>ux P d K^m)^((m:ℝ)⁻¹)≤r d:=by
  intro d
  rw [aj d]
  calc Ajoint P m d^((m:ℝ)⁻¹)≤(r d^m)^((m:ℝ)⁻¹):=
   Real.rpow_le_rpow (xF _) (ab d) (by positivity)
   _=r d:=Real.pow_rpow_inv_natCast (aa d).1 au
 have ay: ∑d:Idx,(avg fun K:Key P=>ux P d K^m)^((m:ℝ)⁻¹)≤Rtot:=
  (Finset.sum_le_sum fun d _=>aw d).trans ax
 have av:avg (fun K:Key P=>AA P K^m)≤Rtot^m:=
  al.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun d _=>
   Real.rpow_nonneg (avg_nonneg fun K=>pow_nonneg (xF _) _) _) ay m)
 exact aq.trans (mul_le_mul_of_nonneg_left av (Nat.cast_nonneg _))
theorem IA:
 prob (BAD (P:=gamgee128) ((gamgee128.n1-16)/2))≤(2:ℝ)^(-(133701:ℝ)/1000):=by
 have h:prob (BAD (P:=gamgee128) 7)≤(gamgee128.n1.choose 8:ℝ)*ym^8:=
  Ub gamgee128 (q:=qG) (Rtot:=ym) 7
   (Na gamgee128 (by decide) _)
   (MX gamgee128 _) (M6 gamgee128 _)
   (M5 gamgee128 aeZ aeY _) ae1 aeE
   (M4 gamgee128 M8 M7 _)
   (MW gamgee128 M8 M7) (ae2 qG) cB.ab_
 rw [aeA] at h
 exact h.trans (by exact_mod_cast aeL)
section
variable {P:Params}
theorem bk3 (aa : 16 ≤ P.n1) (ab : P.n1 ≤ 255)
 (af : P.n1 = 2 * ((P.n1 - 16) / 2) + 16)
 (α : Concrete.GF256) (ag : orderOf α = 255) (e : Ω P → Concrete.GF256 ≃ code 7 P.mult) (M : Ω P → Matrix (Fin P.n) (Fin P.n) (ZMod 2))
 (ah : Ω P → Fin 16 → Concrete.GF256) :
 prob (fun ω => FAIL α (e ω) (M ω) (ah ω) ω) ≤ prob (BAD (P := P) ((P.n1 - 16) / 2)) :=
 zv fun ω h => IB aa ab af α ag _ _ _ ω h
theorem bk5 (ah:16≤P.n1) (ai:P.n1≤255)
 (aj:P.n1=2*((P.n1-16)/2)+16)
 (α:Concrete.GF256) (al:orderOf α=255) (aa:Ω P→PMF (Choice P)):
 avg (fun ω=>((aa ω).toOuterMeasure {x|FAIL α x.1 x.2.1 x.2.2 ω}).toReal)≤
  prob (BAD (P:=P) ((P.n1-16)/2)):=by
 classical
 unfold prob
 refine avg_mono fun ω=>?_
 by_cases ab:BAD (P:=P) ((P.n1-16)/2) ω
 ·simp only [ab,↓reduceIte]
  have ag:(aa ω).toOuterMeasure {x|FAIL α x.1 x.2.1 x.2.2 ω}≤1:=
   (MeasureTheory.measure_mono (Set.subset_univ _)).trans
    (le_of_eq (((aa ω).toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)))
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top ag
 ·simp only [ab,↓reduceIte]
  have af:(aa ω).toOuterMeasure {x|FAIL α x.1 x.2.1 x.2.2 ω}=0:=
   ((aa ω).toOuterMeasure_apply_eq_zero_iff _).mpr
    (Set.disjoint_left.mpr fun x _ ak=>ab (IB ah ai aj α al _ _ _ ω ak))
  rw [af,ENNReal.toReal_zero]
theorem bk2 (E:Ω P→Prop):
 prob E=avg fun K:Key P=>prob fun β:Fin P.n1→Blk P=>E (K,β):=by
 unfold prob
 exact avg_prod _
theorem bkJ (ab : 16 ≤ P.n1) (af : P.n1 ≤ 255)
 (ag : P.n1 = 2 * ((P.n1 - 16) / 2) + 16)
 (α : Concrete.GF256) (ah : orderOf α = 255) (e : Key P → Concrete.GF256 ≃ code 7 P.mult) (M : Key P → Matrix (Fin P.n) (Fin P.n) (ZMod 2)) :
 avg (fun K : Key P => Finset.univ.sup' Finset.univ_nonempty
  fun aa : Fin 16 → Concrete.GF256 =>
   prob fun β : Fin P.n1 → Blk P => FAIL α (e K) (M K) aa (K, β)) ≤
  prob (BAD (P := P) ((P.n1 - 16) / 2)) := by
 rw [bk2]
 exact avg_mono fun K => Finset.sup'_le _ _ fun aa _ =>
  zv fun β h => IB ab af ag α ah _ _ _ (K, β) h
end
theorem bMp (α : Concrete.GF256) (ab : orderOf α = 255) :
 (∀ aa : Ω gamgee128 → PMF (Choice gamgee128),
  avg (fun ω => ((aa ω).toOuterMeasure {x | FAIL α x.1 x.2.1 x.2.2 ω}).toReal) ≤
   (2 : ℝ) ^ (-(133701 : ℝ) / 1000)) ∧
 (∀ (e : Key gamgee128 → Concrete.GF256 ≃ code 7 gamgee128.mult)
  (M : Key gamgee128 → Matrix (Fin gamgee128.n) (Fin gamgee128.n) (ZMod 2)),
  avg (fun K : Key gamgee128 => Finset.univ.sup' Finset.univ_nonempty
   fun af : Fin 16 → Concrete.GF256 =>
    prob fun β : Fin gamgee128.n1 → Blk gamgee128 => FAIL α (e K) (M K) af (K, β)) ≤
   (2 : ℝ) ^ (-(133701 : ℝ) / 1000)) :=
 ⟨fun aa => (bk5 (by decide) (by decide) (by decide) α ab aa).trans IA,
  fun e M => (bkJ (by decide) (by decide) (by decide) α ab e M).trans IA⟩
theorem bku (α : Concrete.GF256) (ab : orderOf α = 255)
 (e : Ω gamgee128 → Concrete.GF256 ≃ code 7 gamgee128.mult)
 (M : Ω gamgee128 → Matrix (Fin gamgee128.n) (Fin gamgee128.n) (ZMod 2))
 (aa : Ω gamgee128 → Fin 16 → Concrete.GF256) :
 prob (fun ω => FAIL α (e ω) (M ω) (aa ω) ω) ≤ (2 : ℝ) ^ (-(133701 : ℝ) / 1000) :=
 (bk3 (by decide) (by decide) (by decide) α ab e M aa).trans IA
theorem bMo (α : Concrete.GF256) (ab : orderOf α = 255)
 (e : Key gamgee128 → Concrete.GF256 ≃ code 7 gamgee128.mult)
 (M : Key gamgee128 → Matrix (Fin gamgee128.n) (Fin gamgee128.n) (ZMod 2))
 (aa : Key gamgee128 → Fin 16 → Concrete.GF256) :
 prob (fun ω : Ω gamgee128 => FAIL α (e ω.1) (M ω.1) (aa ω.1) ω) ≤
  (2 : ℝ) ^ (-(133701 : ℝ) / 1000) :=
 bku α ab (fun ω => e ω.1) (fun ω => M ω.1) (fun ω => aa ω.1)
end Gamgee.DFR
end
section
open Finset
open Gamgee.HQCRelation (WVec wt wt_indicator unif)
open Gamgee.DFR (avg prob FAIL BAD avg_equiv avg_const avg_prod avg_mono avg_nonneg)
namespace Gamgee.CPA
theorem K8:asP:=by
 intro q aa h
 have ah:=congrArg Prod.fst h
 have ag:=finProdFinEquiv.injective (congrArg Prod.snd h)
 have ab:=congrArg Prod.fst ag
 have af:=congrArg Prod.snd ag
 simp only [layout128] at ah ab af
 have an:=congrArg Fin.val ah
 have al:=congrArg Fin.val af
 simp only [DFR.gamgee128] at an al
 have ak:DFR.bitIdx q.2=DFR.bitIdx aa.2:=by omega
 have ar:=DFR.index_lt q.2.2
 have au:=DFR.index_lt aa.2.2
 have ao:=q.2.1.isLt
 have aq:=aa.2.1.isLt
 unfold DFR.bitIdx at ak
 have ai:q.2.1=aa.2.1:=Fin.ext (by simp only [DFR.gamgee128] at ao aq⊢;omega)
 have aj:q.2.2=aa.2.2:=DFR.cB.EY 7 (by omega)
 exact Prod.ext ab (Prod.ext ai aj)
theorem Ae {n w:ℕ} (v:WVec (Fin n) w):DFR.ind (suppEquiv n w v).1=v.1:=
 congrArg Subtype.val ((suppEquiv n w).left_inv v)
theorem Rx {P:Params} {Pos Msg:Type} (C:Code Pos Msg P.a P.b) (M:Mat P.n)
 (X Y:KeyRows P) (r:Rand P) (m:Msg) (p:Pos):
 noisy C (rowsV Y) (enc C r (M,Gamgee.S M (rowsV X) (rowsV Y)) m) p=
  decInputAt M (rowsV X) (rowsV Y) (rowsV r.1) (rowsV r.2) C.layout (C.encode m) p:=rfl
theorem Rv {F ι ρ γ ag Q:Type*} [CommRing F] [Fintype ι] (M:Matrix ι ι F)
 (X Y:ρ→ι→F) (aa ab:γ→ι→F) (f:ag→γ) (L:Q→ρ×ag) (af:Q→F) (p:Q):
 decInputAt M X Y (fun j=>aa (f j)) (fun j=>ab (f j)) L af p=
  decInputAt M X Y aa ab (fun p=>((L p).1,f (L p).2)) af p:=rfl
theorem as1:
 layout128=fun q=>((DFR.layout DFR.gamgee128 q).1,blkCol (DFR.layout DFR.gamgee128 q).2):=
 rfl
theorem as2 (α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult)
 (M:Mat P128.n) (t:Sample128) (aa:Msg128) (q:Pos128):
 noisy (code128 α e) (rowsV t.1.2) (enc (code128 α e) t.2 (M,Gamgee.S M (rowsV t.1.1) (rowsV t.1.2)) aa) q=
  decInputAt M (DFR.Xv (toΩ t)) (DFR.Yv (toΩ t)) (DFR.R1v (toΩ t)) (DFR.R2v (toΩ t))
   (DFR.layout DFR.gamgee128)
   (fun q=>(Concrete.concatEnc e α ((DFR.gamgee128.n1-16)/2) 16 DFR.gamgee128.n1
    aa q.1:ReedMuller.Pos 7 DFR.gamgee128.mult→ZMod 2) q.2) q:=by
 have ah:DFR.Xv (toΩ t)=rowsV t.1.1:=funext fun i=>Ae (t.1.1 i)
 have ai:DFR.Yv (toΩ t)=rowsV t.1.2:=funext fun i=>Ae (t.1.2 i)
 have af:DFR.R1v (toΩ t)=fun j=>rowsV t.2.1 (blkCol j):=
  funext fun j=>Ae (t.2.1 (blkCol j))
 have ag:DFR.R2v (toΩ t)=fun j=>rowsV t.2.2 (blkCol j):=
  funext fun j=>Ae (t.2.2 (blkCol j))
 rw [Rx,ah,ai,af,ag,Rv]
 have ab:(code128 α e).layout=layout128:=rfl
 rw [ab,as1]
 rfl
open Classical in
theorem abb (α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult)
 (M:Mat P128.n) (t:Sample128) (aa:Msg128):
 dec (code128 α e) (rowsV t.1.2)
  (enc (code128 α e) t.2 (M,Gamgee.S M (rowsV t.1.1) (rowsV t.1.2)) aa)≠some aa↔
  FAIL α e M aa (toΩ t):=by
 unfold dec FAIL
 rw [ne_eq,Option.some_inj]
 have h:(fun k ab=>noisy (code128 α e) (rowsV t.1.2)
  (enc (code128 α e) t.2 (M,Gamgee.S M (rowsV t.1.1) (rowsV t.1.2)) aa) (k,ab))=
  fun b ab=>decInputAt M (DFR.Xv (toΩ t)) (DFR.Yv (toΩ t)) (DFR.R1v (toΩ t)) (DFR.R2v (toΩ t))
   (DFR.layout DFR.gamgee128)
   (fun q=>(Concrete.concatEnc e α ((DFR.gamgee128.n1-16)/2) 16 DFR.gamgee128.n1
    aa q.1:ReedMuller.Pos 7 DFR.gamgee128.mult→ZMod 2) q.2) (b,ab):=
  funext fun k=>funext fun ab=>as2 α e M t aa (k,ab)
 exact Iff.of_eq (congrArg (fun y=> ¬Decoding.decode ReedMuller.hadamardDecode
  (Concrete.concatOuterDec e α ((DFR.gamgee128.n1-16)/2) 16 DFR.gamgee128.n1) y=aa) h)
end Gamgee.CPA
end
section
namespace Gamgee.CPA
section
variable {P:Params} {Pos Msg:Type} (C:Code Pos Msg P.a P.b)
theorem abd (aa:Function.Injective C.layout) {σ:Type}
 (A:Adversary P Pos Msg σ):
 |pr (CPA C A)-1/2| ≤
  ∑i∈Finset.range P.a,advK1 P (BKH (BK C A) i)+
   ∑j∈Finset.range P.b,advC1 P (BCH (BC C A) j):=
 abe (K5 C) (K6 C) (K4 C) (K3 C) K7 K2
  aa A
theorem gamgee_ind_cpa_single_eps (ah:Function.Injective C.layout) {σ:Type}
 (A:Adversary P Pos Msg σ) (ab aa:ℝ)
 (ag: ∀i<P.a,advK1 P (BKH (BK C A) i)≤ab)
 (af: ∀j<P.b,advC1 P (BCH (BC C A) j)≤aa):
 |pr (CPA C A)-1/2| ≤P.a*ab+P.b*aa:=
 Rw (K5 C) (K6 C) (K4 C) (K3 C) K7
  K2 ah A ab aa ag af
theorem gamgee_ind_cpa_lr_eps (ah:Function.Injective C.layout) {σ:Type}
 (A:Adversary P Pos Msg σ) (ab aa:ℝ)
 (ag: ∀i<P.a,advK1 P (BKH (BK C A) i)≤ab)
 (af: ∀j<P.b,advC1 P (BCH (BC C A) j)≤aa):
 |pr (CPA_L C A)-pr (CPA_R C A)| ≤2*(P.a*ab+P.b*aa):=
 asX (K5 C) (K6 C) (K4 C) (K3 C) (asU C) K7
  K2 ah A ab aa ag af
end
end Gamgee.CPA
end
section
open scoped ENNReal
namespace Gamgee.FO
open Gamgee.CPA
open Gamgee.HQCRelation (unif)
section
variable (P:Params) (Sd:Type)
variable {P Sd}
def blr (aa:PK P×SK P) (ab:Sd):PKms P Sd×SK P:=
 ((ab,aa.1.1,aa.1.2),aa.2)
variable (P Sd) [Fintype Sd] [Nonempty Sd]
variable {P Sd} {Pos Msg Θ:Type} [Fintype Θ] [Nonempty Θ]
noncomputable def encPMS (C:Code Pos Msg P.a P.b) (aa:Θ→Rand P) (pk:PKms P Sd) (m:Msg):
 PMF (CT P Pos):=
 (unif Θ).bind fun ab=>PMF.pure (encMS C aa ab pk m)
end
section
variable {P:Params} {Pos Msg Sd Θ:Type} [Fintype Sd] [Nonempty Sd] [Fintype Θ] [Nonempty Θ]
variable (P Msg Sd) in
abbrev Up:=PKms P Sd→SK P→PMF (Option Msg)
noncomputable def cpaMS (C:Code Pos Msg P.a P.b) (ag:Θ→Rand P) {σ:Type}
 (B:CpaAttacker P Pos Msg Sd σ):PMF Bool:=
 (kgMS P Sd).bind fun ab=>(B.choose ab.1).bind fun t=>coin.bind fun aa=>
  (encPMS C ag ab.1 (if aa then t.2.1 else t.1)).bind fun c=>
   (B.guess t.2.2 c).bind fun af=>PMF.pure (decide (af=aa))
noncomputable def cpaAdv (C:Code Pos Msg P.a P.b) (aa:Θ→Rand P) {σ:Type}
 (B:CpaAttacker P Pos Msg Sd σ):ℝ:=
 |pr (cpaMS C aa B)-1/2|
open Classical in
noncomputable def bls (C:Code Pos Msg P.a P.b) (ag:Θ→Rand P)
 (ab:Up P Msg Sd):PMF Bool:=
 (kgMS P Sd).bind fun aa=>(ab aa.1 aa.2).bind fun af=>
  af.elim (PMF.pure false) fun m=>
   (encPMS C ag aa.1 m).bind fun c=>PMF.pure (decide (dec C aa.2 c≠some m))
noncomputable def Nh (C:Code Pos Msg P.a P.b) (ab:Θ→Rand P)
 (aa:Up P Msg Sd):ℝ:=
 pr (bls C ab aa)
end
section
variable {P:Params} {Pos Msg Sd Θ:Type} [Fintype Sd] [Nonempty Sd] [Fintype Θ] [Nonempty Θ]
noncomputable def AC (aa:Θ→Rand P) (D:PrgDist P):PMF Bool:=
 (unif Θ).bind fun ab=>D (aa ab)
noncomputable def BV (D:PrgDist P):PMF Bool:=
 (randd P).bind D
noncomputable def zw (aa:Θ→Rand P) (D:PrgDist P):ℝ:=
 |pr (AC aa D)-pr (BV D)|
end
structure bMv {P : Params} {Pos Msg : Type} (aa : Code Pos Msg P.a P.b) (Sd Θ : Type)
 [Fintype Sd] [Nonempty Sd] [Fintype Θ] [Nonempty Θ] (ab : Θ → Rand P) where
 Att : Type
 queries : Att → ℕ
 ccaAdv : Att → ℝ
 prgXof : Att → ℝ
 prfJ : Att → ℝ
 σ₁ : Att → Type
 σ₂ : Att → Type
 B₁ : (A : Att) → CpaAttacker P Pos Msg Sd (σ₁ A)
 B₂ : (A : Att) → CpaAttacker P Pos Msg Sd (σ₂ A)
 C : Fin 4 → (A : Att) → Up P Msg Sd
 bound : ∀ A, 2 * queries A + 2 < 2 ^ 128 * 2 ^ 128 - 1 →
  ccaAdv A ≤ prgXof A + prfJ A
   + 2 * cpaAdv aa ab (B₁ A)
   + 2 * cpaAdv aa ab (B₂ A)
   + (2 * queries A + 3 : ℝ) * Nh aa ab (C 0 A)
   + (2 * queries A + 3 : ℝ) * Nh aa ab (C 1 A)
   + (2 * queries A + 3 : ℝ) * Nh aa ab (C 2 A)
   + Nh aa ab (C 3 A)
   + (4 * queries A + 4 : ℝ) / (2 ^ 128 : ℝ)
   + (4 * queries A + 4 : ℝ) / ((2 ^ 128 : ℝ) * (2 ^ 128 : ℝ))
end Gamgee.FO
end
section
namespace Gamgee.FO
open Gamgee.CPA
open Gamgee.HQCRelation (unif)
section
variable (P:Params) (Pos Msg Sd:Type) [Fintype Sd] [Nonempty Sd]
def afc:Prop:=
 kgMS P Sd=(kg P).bind fun aa=>(unif Sd).bind fun ab=>PMF.pure (blr aa ab)
variable {P Pos Msg Sd} {Θ:Type} [Fintype Θ] [Nonempty Θ]
def afb (C:Code Pos Msg P.a P.b) (aa:Θ→Rand P):Prop:=
 ∀{σ:Type} (B:CpaAttacker P Pos Msg Sd σ),pr (cpaMS C aa B)=pr (AC aa (DE Sd C B))
def afa (C:Code Pos Msg P.a P.b):Prop:=
 ∀{σ:Type} (B:CpaAttacker P Pos Msg Sd σ),pr (BV (DE Sd C B))=pr (CPA C (SP B))
theorem blx {C:Code Pos Msg P.a P.b} {aa:Θ→Rand P}
 (af:afb (Sd:=Sd) C aa) (ab:afa (Sd:=Sd) C)
 {σ:Type} (B:CpaAttacker P Pos Msg Sd σ):
 cpaAdv C aa B≤zw aa (DE Sd C B)+ |pr (CPA C (SP B))-1/2| :=by
 unfold cpaAdv zw
 rw [af B,←ab B]
 have:=abs_sub_le (pr (AC aa (DE Sd C B))) (pr (BV (DE Sd C B))) (1/2)
 linarith
end
section
variable {Sd Θ:Type} [Fintype Sd] [Nonempty Sd] [Fintype Θ] [Nonempty Θ]
end
end Gamgee.FO
end
section
open scoped ENNReal
namespace Gamgee.FO
open Gamgee.CPA
open Gamgee.HQCRelation (unif)
section
variable {P:Params} {Pos Msg Sd Θ:Type} [Fintype Sd] [Nonempty Sd] [Fintype Θ] [Nonempty Θ]
variable (P Sd) in
theorem bly:afc P Sd:=by
 unfold afc kgMS kg
 simp only [PMF.bind_bind,PMF.pure_bind]
 simp only [PMF.bind_comm (unif Sd)]
 simp only [PMF.bind_comm (unif (KeyRows P)) (unif (Mat P.n))]
 rfl
theorem afd (C:Code Pos Msg P.a P.b) (aa:Θ→Rand P) {σ:Type}
 (B:CpaAttacker P Pos Msg Sd σ):cpaMS C aa B=AC aa (DE Sd C B):=by
 unfold cpaMS AC DE encPMS encMS
 simp only [PMF.bind_bind,PMF.pure_bind]
 simp only [PMF.bind_comm _ (unif Θ)]
theorem blv (C:Code Pos Msg P.a P.b) (aa:Θ→Rand P):afb (Sd:=Sd) C aa:=
 fun B=>congrArg pr (afd C aa B)
theorem afe (C:Code Pos Msg P.a P.b) {σ:Type} (B:CpaAttacker P Pos Msg Sd σ):
 BV (DE Sd C B)=CPA C (SP B):=by
 unfold BV DE CPA SP encP
 rw [bly P Sd]
 simp only [PMF.bind_bind,PMF.pure_bind]
 simp only [PMF.bind_comm (randd P)]
 rfl
theorem blu (C:Code Pos Msg P.a P.b):afa (Sd:=Sd) C:=
 fun B=>congrArg pr (afe C B)
end
end Gamgee.FO
end
section
namespace Gamgee.FO
open Gamgee.CPA
section
variable {P:Params} {Pos Msg Sd Θ:Type} [Fintype Sd] [Nonempty Sd] [Fintype Θ] [Nonempty Θ]
theorem blw (C:Code Pos Msg P.a P.b) (aa:Θ→Rand P) {σ:Type}
 (B:CpaAttacker P Pos Msg Sd σ):
 cpaAdv C aa B≤zw aa (DE Sd C B)+ |pr (CPA C (SP B))-1/2| :=
 blx (blv C aa) (blu C) B
end
section
variable {Sd Θ:Type} [Fintype Sd] [Nonempty Sd] [Fintype Θ] [Nonempty Θ]
end
end Gamgee.FO
end
section
open Gamgee.DFR (avg avg_mono avg_const avg_sub)
open Gamgee.HQCRelation (unif unif_apply)
open Gamgee.CPA (pr Ry pr_bind_unif)
namespace Gamgee.Join
noncomputable def bp5 (c:ℕ):Coin c≃Fin (2^c):=
 Fintype.equivFinOfCardEq (by simp [Coin,Gamgee.S2D.Coin])
noncomputable def ah1 (c:ℕ) (p:ℝ) (ω:Coin c):Bool:=
 decide ((((bp5 c ω:Fin (2^c)):ℕ):ℝ)<p*2^c)
noncomputable def ahT {c:ℕ} {X:Type*} (D:Coin c→X→Bool):X→PMF Bool:=
 fun x=>(unif (Coin c)).map fun ω=>D ω x
theorem ahY {c:ℕ} {X:Type*} (D:Coin c→X→Bool) (x:X):
 pr (ahT D x)=avg fun ω:Coin c=>Gamgee.S2D.cX (D ω x):=by
 unfold ahT
 rw [PMF.map,pr_bind_unif]
 refine congrArg avg (funext fun ω=>?_)
 rw [Function.comp_apply,Gamgee.CPA.pr_pure]
 cases D ω x<;>rfl
theorem F9 (g:PMF Bool):pr (g.map not)=1-pr g:=by
 rw [←Ry g]
 unfold pr
 rw [PMF.map_apply,tsum_fintype,Fintype.sum_bool]
 simp
theorem ahK (K:ℕ) (ah:1≤K):
 1≤Nat.clog 2 (K+1)∧K≤2^Nat.clog 2 (K+1)-1∧
  2^Nat.clog 2 (K+1)-1≤2*K:=by
 set l:=Nat.clog 2 (K+1)
 have aa:K+1≤2^l:=Nat.le_pow_clog (by norm_num) _
 have ab:1≤l:=by
  by_contra af
  have:l=0:=by omega
  rw [this] at aa
  simp at aa
  omega
 have ai:2^(l-1)<K+1:=by
  have:=Nat.pow_pred_clog_lt_self 2 (x:=K+1) (by omega)
  simpa [l,Nat.pred_eq_sub_one] using this
 have ag:2^l=2*2^(l-1):=by
  rw [←pow_succ'];congr 1;omega
 exact ⟨ab,by omega,by omega⟩
end Gamgee.Join
end
section
open Matrix
open Gamgee.DFR (avg avg_mono avg_const avg_prod)
open Gamgee.HQCRelation (WVec Secret unif)
open Gamgee.CPA (Params AdvK1 K1_real K1_ideal advK1 pr pr_bind_unif vn instNonemptyW)
open Gamgee.S2D (Dist wd wa realPc idealPc pubRow cX decWin lChoice p0)
namespace Gamgee.Join
theorem VN {α β:Type*} [Fintype α] [Fintype β] (f:α→β→ℝ):
 (∑a,∑b,f a b)/(Fintype.card α*Fintype.card β)=avg fun a=>avg fun b=>f a b:=by
 unfold avg
 rw [←Finset.sum_div,div_div,mul_comm (Fintype.card β:ℝ)]
variable {n c:ℕ}
theorem VK (w:ℕ) (D:Dist n c):
 realPc w D=avg fun M:Gamgee.S2D.Mat n=>avg fun z:Secret (Fin n) w=>
  avg fun ω:Coin c=>cX (D ω M (pubRow z M)):=by
 have aa:realPc w D=avg fun ω:Coin c=>wd w (D ω):=rfl
 rw [aa]
 simp only [wd,VN]
 rw [vn]
 refine congrArg avg (funext fun M=>?_)
 rw [vn]
theorem VE (D:Dist n c):
 idealPc D=avg fun M:Gamgee.S2D.Mat n=>avg fun v:Gamgee.S2D.Vec n=>
  avg fun ω:Coin c=>cX (D ω M v):=by
 have aa:idealPc D=avg fun ω:Coin c=>wa (D ω):=rfl
 rw [aa]
 simp only [wa,VN]
 rw [vn]
 refine congrArg avg (funext fun M=>?_)
 rw [vn]
variable {P:Params}
theorem Cd (D:AdvK1 P):
 pr (K1_real P D)=avg fun M:Gamgee.CPA.Mat P.n=>avg fun z:Secret (Fin P.n) P.w=>
  pr (D M (pubRow z M)):=by
 simp only [K1_real,pr_bind_unif]
 refine congrArg avg (funext fun M=>?_)
 rw [avg_prod]
 rfl
theorem Cc (D:AdvK1 P):
 pr (K1_ideal P D)=avg fun M:Gamgee.CPA.Mat P.n=>avg fun v:Gamgee.CPA.Vec P.n=>
  pr (D M v):=by
 simp only [K1_ideal,pr_bind_unif]
noncomputable def DT (aa:Dist P.n c):AdvK1 P:=
 fun M s=>(unif (Coin c)).map fun ω=>aa ω M s
theorem ahW (aa:Dist P.n c):
 pr (K1_real P (DT aa))=realPc P.w aa∧pr (K1_ideal P (DT aa))=idealPc aa:=by
 have ab: ∀M s,pr (DT aa M s)=avg fun ω:Coin c=>cX (aa ω M s):=
  fun M s=>ahY (fun ω (x:Gamgee.CPA.Mat P.n×Gamgee.CPA.Vec P.n)=>aa ω x.1 x.2) (M,s)
 rw [Cd,Cc,VK,VE]
 simp only [ab,and_self]
noncomputable def thrK (c:ℕ) (D:AdvK1 P):Dist P.n c:=
 fun ω M s=>ah1 c (pr (D M s)) ω
noncomputable def negK (D:AdvK1 P):AdvK1 P:=fun M s=>(D M s).map not
theorem VI (D:AdvK1 P):
 pr (K1_real P (negK D))=1-pr (K1_real P D)∧
  pr (K1_ideal P (negK D))=1-pr (K1_ideal P D):=by
 constructor
 ·rw [←F9];simp only [K1_real,negK,PMF.map_bind]
 ·rw [←F9];simp only [K1_ideal,negK,PMF.map_bind]
theorem VG {n:ℕ} (aa:1≤n):p0 n<1:=by
 unfold p0
 rw [div_lt_one (by positivity)]
 exact one_lt_pow₀ (by norm_num) (by omega)
theorem ahU (n:ℕ):0≤p0 n:=by unfold p0;positivity
end Gamgee.Join
end
section
open Matrix
open Gamgee.DFR (avg avg_mono avg_const avg_prod)
open Gamgee.HQCRelation (WVec Secret unif)
open Gamgee.CPA (Params AdvC1 C1_real C1_ideal advC1 pr pr_bind_unif vn instNonemptyWr)
open Gamgee.S2D (DistC u7 mv realPCc idealPCc pubU pubG cX decWinC lChoiceC p0 MatS Col)
namespace Gamgee.Join
theorem VO {α β γ:Type*} [Fintype α] [Fintype β] [Fintype γ] (f:α→β→γ→ℝ):
 (∑a,∑b,∑c,f a b c)/(Fintype.card α*Fintype.card β*Fintype.card γ)=
  avg fun a=>avg fun b=>avg fun c=>f a b c:=by
 have h:((Fintype.card α:ℝ)*Fintype.card β*Fintype.card γ)=
  (Fintype.card β*Fintype.card γ)*Fintype.card α:=by ring
 rw [h,←div_div,Finset.sum_div]
 simp only [VN]
 rfl
theorem ah0 {α β γ δ:Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
 (f:α→β→γ→δ→ℝ):
 (∑a,∑b,∑c,∑d,f a b c d)/
  (Fintype.card α*Fintype.card β*Fintype.card γ*Fintype.card δ)=
  avg fun a=>avg fun b=>avg fun c=>avg fun d=>f a b c d:=by
 have h:((Fintype.card α:ℝ)*Fintype.card β*Fintype.card γ*Fintype.card δ)=
  (Fintype.card β*Fintype.card γ*Fintype.card δ)*Fintype.card α:=by ring
 rw [h,←div_div,Finset.sum_div]
 simp only [VO]
 rfl
variable {n a c:ℕ}
theorem VJ (w:ℕ) (D:DistC n a c):
 realPCc w D=avg fun M:Gamgee.S2D.Mat n=>avg fun S:MatS n a=>
  avg fun z:Secret (Fin n) w=>avg fun ω:Coin c=>cX (D ω M S (pubU z M) (pubG z S)):=by
 have aa:realPCc w D=avg fun ω:Coin c=>u7 w (D ω):=rfl
 rw [aa]
 simp only [u7,VO]
 rw [vn]
 refine congrArg avg (funext fun M=>?_)
 rw [vn]
 refine congrArg avg (funext fun S=>?_)
 rw [vn]
theorem VD (D:DistC n a c):
 idealPCc D=avg fun M:Gamgee.S2D.Mat n=>avg fun S:MatS n a=>
  avg fun v:Gamgee.S2D.Vec n=>avg fun g:Col a=>avg fun ω:Coin c=>cX (D ω M S v g):=by
 have aa:idealPCc D=avg fun ω:Coin c=>mv (D ω):=rfl
 rw [aa]
 simp only [mv,ah0]
 rw [vn]
 refine congrArg avg (funext fun M=>?_)
 rw [vn]
 refine congrArg avg (funext fun S=>?_)
 rw [vn]
 refine congrArg avg (funext fun v=>?_)
 rw [vn]
variable {P:Params}
theorem B_ (D:AdvC1 P):
 pr (C1_real P D)=avg fun M:Gamgee.CPA.Mat P.n=>avg fun S:MatS P.n P.a=>
  avg fun z:Secret (Fin P.n) P.wr=>pr (D M S (pubU z M) (pubG z S)):=by
 simp only [C1_real,pr_bind_unif]
 refine congrArg avg (funext fun M=>congrArg avg (funext fun S=>?_))
 rw [avg_prod]
 rfl
theorem B9 (D:AdvC1 P):
 pr (C1_ideal P D)=avg fun M:Gamgee.CPA.Mat P.n=>avg fun S:MatS P.n P.a=>
  avg fun v:Gamgee.CPA.Vec P.n=>avg fun g:Col P.a=>pr (D M S v g):=by
 simp only [C1_ideal,pr_bind_unif]
 rfl
noncomputable def DS (aa:DistC P.n P.a c):AdvC1 P:=
 fun M S u g=>(unif (Coin c)).map fun ω=>aa ω M S u g
theorem ahV (aa:DistC P.n P.a c):
 pr (C1_real P (DS aa))=realPCc P.wr aa∧
  pr (C1_ideal P (DS aa))=idealPCc aa:=by
 have ab: ∀M S u g,pr (DS aa M S u g)=avg fun ω:Coin c=>cX (aa ω M S u g):=
  fun M S u g=>ahY
   (fun ω (x:Gamgee.CPA.Mat P.n×MatS P.n P.a×Gamgee.CPA.Vec P.n×Col P.a)=>
    aa ω x.1 x.2.1 x.2.2.1 x.2.2.2) (M,S,u,g)
 rw [B_,B9,VJ,VD]
 refine ⟨congrArg avg (funext fun M=>congrArg avg (funext fun S=>congrArg avg (funext fun z=>
  ab M S _ _))),congrArg avg (funext fun M=>congrArg avg (funext fun S=>congrArg avg
  (funext fun v=>congrArg avg (funext fun g=>ab M S v g))))⟩
noncomputable def thrC (c:ℕ) (D:AdvC1 P):DistC P.n P.a c:=
 fun ω M S u g=>ah1 c (pr (D M S u g)) ω
noncomputable def negC (D:AdvC1 P):AdvC1 P:=fun M S u g=>(D M S u g).map not
theorem VH (D:AdvC1 P):
 pr (C1_real P (negC D))=1-pr (C1_real P D)∧
  pr (C1_ideal P (negC D))=1-pr (C1_ideal P D):=by
 constructor
 ·rw [←F9];simp only [C1_real,negC,PMF.map_bind]
 ·rw [←F9];simp only [C1_ideal,negC,PMF.map_bind]
end Gamgee.Join
end
section
open Gamgee.CPA
open Gamgee.S2D (p0 decWin decWinC lChoice lChoiceC)
namespace Gamgee.Join
theorem I7 (n:ℕ):0≤p0 n-p0 n*p0 n:=by
 have aa:=ahU n
 have ab:p0 n≤1:=by unfold p0;rw [div_le_one (by positivity)];exact one_le_pow₀ (by norm_num)
 nlinarith
theorem F8 {n c:ℕ} (w:ℕ) (D:Gamgee.S2D.Dist n c) (l:ℕ):0≤decWin w D l:=
 div_nonneg (Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>
  Finset.sum_nonneg fun _ _=>Gamgee.S2D.GL.Gc _) (by positivity)
theorem F7 {n a c:ℕ} (w:ℕ) (D:Gamgee.S2D.DistC n a c) (l:ℕ):
 0≤decWinC w D l:=
 div_nonneg (Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>
  Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>Gamgee.S2D.GL.Gc _)
  (by positivity)
section
variable {P:Params} {Pos Msg:Type} (C:Code Pos Msg P.a P.b)
theorem ahP (ak : Function.Injective C.layout) {σ : Type}
    (A : Adversary P Pos Msg σ) (N : ℝ) (ai : (P.a : ℝ) + P.b = N) (al : 0 < P.a + P.b)
    (aa : ℝ) (av : aa ≤ |pr (CPA C A) - 1 / 2|) :
    (∃ i < P.a, aa / N ≤ advK1 P (BKH (BK C A) i)) ∨
      (∃ j < P.b, aa / N ≤ advC1 P (BCH (BC C A) j)) := by
  have ax := abd C ak A
  have au : 0 < N := by rw [← ai]; exact_mod_cast al
  by_contra h
  push Not at h
  obtain ⟨ah, ag⟩ := h
  have an : ∑ i ∈ Finset.range P.a, advK1 P (BKH (BK C A) i) ≤ P.a * (aa / N) := by
    have := Finset.sum_le_sum fun i ab => (ah i (Finset.mem_range.mp ab)).le
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
  have aq : ∑ j ∈ Finset.range P.b, advC1 P (BCH (BC C A) j) ≤ P.b * (aa / N) := by
    have := Finset.sum_le_sum fun j af => (ag j (Finset.mem_range.mp af)).le
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
  have ay : (P.a : ℝ) * (aa / N) + P.b * (aa / N) = aa := by
    rw [← add_mul, ai]; field_simp
  rcases Nat.eq_zero_or_pos P.a with aj | aj
  · have aw : 0 < P.b := by omega
    have ar : ∑ j ∈ Finset.range P.b, advC1 P (BCH (BC C A) j) < P.b * (aa / N) := by
      have := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
        fun j af => ag j (Finset.mem_range.mp af)
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
    linarith
  · have ao : ∑ i ∈ Finset.range P.a, advK1 P (BKH (BK C A) i) < P.a * (aa / N) := by
      have := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
        fun i ab => ah i (Finset.mem_range.mp ab)
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
    linarith
end
end Gamgee.Join
end
section
open Gamgee.CPA
open Gamgee.S2D (p0 decWin decWinC lChoice lChoiceC)
namespace Gamgee.Join
theorem ahJ:(P128.a:ℝ)+P128.b=176:=by
 show ((86:ℕ):ℝ)+((90:ℕ):ℝ)=176
 norm_num
end Gamgee.Join
end
section
open Finset
namespace Gamgee.Sampler
open Gamgee.DFR (Supp prob avg avg_prod Key Ω BAD gamgee128 IA)
open Gamgee.HQCRelation (WVec unif)
open Gamgee.CPA (pr pr_bind_unif pr_pure randd Rand suppEquiv P128)
abbrev Gy (P:DFR.Params) (k:ℕ):=
 Key P×(Fin P.n1→Fin P.c→Words k P.wr×Words k P.wr)
def Gx {P:DFR.Params} (k:ℕ) (aa:P.wr≤P.n):Gy P k→Ω P:=
 Prod.map (fun K=>K) (fun u i=>(fun ab j=>Prod.map (sample k aa) (sample k aa) (ab j)) (u i))
theorem bwy {P:DFR.Params} (k:ℕ) (aa:P.wr≤P.n):
 Dominated (Gx (P:=P) k aa) (U P.n P.wr k^(2*P.c*P.n1)):=by
 have ag:=(likelihood_le k aa).JI (likelihood_le k aa) (U_nonneg _ _ _)
 have ah:Dominated (fun (u:Fin P.c→Words k P.wr×Words k P.wr) j=>
  Prod.map (sample k aa) (sample k aa) (u j)) ((U P.n P.wr k*U P.n P.wr k)^P.c):=by
  have:=ag.JH (ι:=Fin P.c);rwa [Fintype.card_fin] at this
 have ab:=ah.JH (ι:=Fin P.n1)
 rw [Fintype.card_fin] at ab
 have af:=(akN (Y:=Key P)).JI ab zero_le_one
 rw [one_mul,←sq,←pow_mul,←pow_mul,←mul_assoc] at af
 convert af
 rfl
theorem bwx {P:DFR.Params} (k:ℕ) (aa:P.wr≤P.n) (E:Ω P→Prop):
 prob (fun ω:Gy P k=>E (Gx k aa ω))≤U P.n P.wr k^(2*P.c*P.n1)*prob E:=
 (bwy k aa).Eg (pow_nonneg (U_nonneg _ _ _) _) E
theorem bwn:
 (1+1/2^98:ℝ)*(2:ℝ)^(-(133701:ℝ)/1000)≤(2:ℝ)^(-(1337:ℝ)/10):=by
 have aa:(0:ℝ)<2:=by norm_num
 have af:(2:ℝ)^(-(1337:ℝ)/10)=
  (2:ℝ)^((1:ℝ)/1000)*(2:ℝ)^(-(133701:ℝ)/1000):=by
  rw [←Real.rpow_add aa];norm_num
 have ab:(1+1/2^98:ℝ)≤(2:ℝ)^((1:ℝ)/1000):=by
  rw [Real.rpow_def_of_pos aa]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have:=Real.log_two_gt_d9
  nlinarith
 rw [af]
 exact mul_le_mul_of_nonneg_right ab (by positivity)
theorem akO:
 prob (fun ω:Gy gamgee128 128=>
  BAD (P:=gamgee128) ((gamgee128.n1-16)/2) (Gx 128 (by decide) ω))≤
  (2:ℝ)^(-(1337:ℝ)/10):=by
 have h:=bwx (P:=gamgee128) 128 (by decide) (BAD (P:=gamgee128) ((gamgee128.n1-16)/2))
 have aa:U gamgee128.n gamgee128.wr 128^(2*gamgee128.c*gamgee128.n1)=
  U 24704 66 128^180:=rfl
 rw [aa] at h
 have ab:=IA
 have ag:=Pb
 have af:(0:ℝ)≤prob (BAD (P:=gamgee128) ((gamgee128.n1-16)/2)):=Xa _
 calc _≤U 24704 66 128^180*prob (BAD (P:=gamgee128) ((gamgee128.n1-16)/2)):=h
  _≤(1+1/2^98)*(2:ℝ)^(-(133701:ℝ)/1000):=
   mul_le_mul (by linarith) ab af (by positivity)
  _≤_:=bwn
theorem bwu {T:Type*} [Fintype T] [Nonempty T] (D:T→Bool):
 pr ((unif T).bind fun t=>PMF.pure (D t))=prob (fun t=>D t=true):=by
 rw [pr_bind_unif]
 unfold prob
 congr 1
 funext t
 rw [pr_pure]
 cases h:D t<;>simp [h]
theorem bwv (P:CPA.Params) (D:Rand P→Bool):
 pr ((randd P).bind fun r=>PMF.pure (D r))=prob (fun r=>D r=true):=by
 unfold randd
 simp only [PMF.bind_bind,PMF.pure_bind]
 rw [pr_bind_unif]
 simp only [pr_bind_unif,pr_pure]
 conv_rhs=>rw [prob,avg_prod]
 congr 1;funext aa;congr 1;funext ab
 cases D (aa,ab)<;>simp
theorem randW_dominated (P:CPA.Params) (k:ℕ):
 Dominated (randW P k) (U P.n P.wr k^(2*P.b)):=by
 have af:Dominated (sampleW (n:=P.n) k P.hwr) (U P.n P.wr k):=
  (likelihood_le k P.hwr).W3 (suppEquiv P.n P.wr).symm
 have aa:=af.JH (ι:=Fin P.b)
 rw [Fintype.card_fin] at aa
 have ab:=aa.JI aa (pow_nonneg (U_nonneg _ _ _) _)
 rw [←pow_add,←two_mul] at ab
 exact ab
theorem akR (P:CPA.Params) (k:ℕ) (D:Rand P→Bool):
 |pr ((unif ((Fin P.b→Words k P.wr)×(Fin P.b→Words k P.wr))).bind
  fun u=>PMF.pure (D (randW P k u)))-pr ((randd P).bind fun r=>PMF.pure (D r))| ≤
  U P.n P.wr k^(2*P.b)-1:=by
 rw [bwu,bwv]
 exact (randW_dominated P k).akM (pow_nonneg (U_nonneg _ _ _) _) (fun r=>D r=true)
theorem bNg (D:Rand P128→Bool):
 |pr ((unif ((Fin P128.b→Words 128 P128.wr)×(Fin P128.b→Words 128 P128.wr))).bind
  fun u=>PMF.pure (D (randW P128 128 u)))-pr ((randd P128).bind fun r=>PMF.pure (D r))| ≤
  1/2^98:=by
 have h:=akR P128 128 D
 have aa:U P128.n P128.wr 128^(2*P128.b)=U 24704 66 128^180:=rfl
 rw [aa] at h
 exact h.trans Pb
end Gamgee.Sampler
end
section
open Gamgee.DFR (avg)
open Gamgee.CPA
open Gamgee.S2D (Dist DistC realPc idealPc realPCc idealPCc decWin decWinC lChoice lChoiceC p0)
namespace Gamgee.Join
section
variable {P:Params} {c:ℕ}
theorem bqi (aa:Dist P.n c):DT (flipK aa)=negK (DT aa):=by
 funext M s
 simp only [DT,negK,flipK,PMF.map_comp]
 rfl
theorem bqh (aa:DistC P.n P.a c):DS (flipC aa)=negC (DS aa):=by
 funext M S u g
 simp only [DS,negC,flipC,PMF.map_comp]
 rfl
theorem bqe (aa:Dist P.n c):
 realPc P.w (flipK aa)-idealPc (flipK aa)= -(realPc P.w aa-idealPc aa):=by
 have ab:=ahW (P:=P) (flipK aa)
 have af:=ahW (P:=P) aa
 have ag:=VI (DT (P:=P) aa)
 rw [bqi] at ab
 linarith [ab.1,ab.2,af.1,af.2,ag.1,ag.2]
theorem bqd (aa:DistC P.n P.a c):
 realPCc P.wr (flipC aa)-idealPCc (flipC aa)= -(realPCc P.wr aa-idealPCc aa):=by
 have ab:=ahV (P:=P) (flipC aa)
 have af:=ahV (P:=P) aa
 have ag:=VH (DS (P:=P) aa)
 rw [bqh] at ab
 linarith [ab.1,ab.2,af.1,af.2,ag.1,ag.2]
end
theorem VB {n c : ℕ} (w : ℕ) (aj : 1 ≤ w) (ak : w ≤ n) (af : Dist n c) (aa : ℝ)
 (ag : 0 < aa) (ai : aa ≤ realPc w af - idealPc af) :
 (1 - p0 n) * aa / 4 ≤ decWin w af (lChoice n aa) := by
 set ab := realPc w af - idealPc af with aE
 have ah : 1 ≤ n := le_trans aj ak
 have aH := VG ah
 have aA : 0 < 1 - p0 n := by linarith
 set q := (1 - p0 n) ^ 2 * aa ^ 2 with aw
 have hq : 0 < q := by positivity
 have aG : (1 : ℝ) ≤ n := by exact_mod_cast ah
 set K := ⌈16 * n / q⌉₊ with an
 have ar : 1 ≤ K := by rw [an, Nat.one_le_ceil_iff]; positivity
 obtain ⟨av, aq, _⟩ := ahK K ar
 have au : lChoice n aa = Nat.clog 2 (K + 1) := rfl
 rw [au]
 set l := Nat.clog 2 (K + 1)
 set m : ℝ := ((2 ^ l - 1 : ℕ) : ℝ)
 have aF : (K : ℝ) ≤ m := Nat.cast_le.mpr aq
 have ao : 16 * n / q ≤ (K : ℝ) := Nat.le_ceil _
 have ay : 16 * (n : ℝ) ≤ K * q := by rwa [div_le_iff₀ hq] at ao
 have aD : aa ^ 2 ≤ ab ^ 2 := pow_le_pow_left₀ ag.le ai 2
 have ax : (4 * n : ℝ) ≤ ((1 - p0 n) / 2 * ab) ^ 2 * m := by
  have al : ((1 - p0 n) / 2 * ab) ^ 2 * m = (1 - p0 n) ^ 2 * ab ^ 2 * m / 4 := by ring
  rw [al, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have : q * K ≤ (1 - p0 n) ^ 2 * ab ^ 2 * m := by
   rw [aw]
   have aI : 0 ≤ (1 - p0 n) ^ 2 := by positivity
   calc (1 - p0 n) ^ 2 * aa ^ 2 * K ≤ (1 - p0 n) ^ 2 * ab ^ 2 * K := by gcongr
    _ ≤ (1 - p0 n) ^ 2 * ab ^ 2 * m := by gcongr
  nlinarith
 have aB := Gamgee.S2D.btd n w c l aj ak av af
  (lt_of_lt_of_le ag ai) ax
 have : (1 - p0 n) * aa / 4 ≤ (1 - p0 n) * ab / 4 := by gcongr
 linarith
theorem VA {n a c : ℕ} (w : ℕ) (aj : 1 ≤ w) (ak : w ≤ n) (ab : DistC n a c)
 (aa : ℝ) (ah : 0 < aa) (aH : aa + (p0 n - p0 n * p0 n) ≤ realPCc w ab - idealPCc ab) :
 aa / 4 ≤ decWinC w ab (lChoiceC n aa) := by
 set δ := p0 n - p0 n * p0 n with al
 set e := realPCc w ab - idealPCc ab - δ with ai
 have ag : aa ≤ e := by rw [ai]; linarith
 have ay : 1 ≤ n := le_trans aj ak
 have aG : (1 : ℝ) ≤ n := by exact_mod_cast ay
 have hq : 0 < aa ^ 2 := by positivity
 set K := ⌈16 * n / aa ^ 2⌉₊ with ao
 have af : 1 ≤ K := by rw [ao, Nat.one_le_ceil_iff]; positivity
 obtain ⟨aw, ar, _⟩ := ahK K af
 have av : lChoiceC n aa = Nat.clog 2 (K + 1) := rfl
 rw [av]
 set l := Nat.clog 2 (K + 1)
 set m : ℝ := ((2 ^ l - 1 : ℕ) : ℝ)
 have ax : (K : ℝ) ≤ m := Nat.cast_le.mpr ar
 have aq : 16 * n / aa ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
 have an : 16 * (n : ℝ) ≤ K * aa ^ 2 := by rwa [div_le_iff₀ hq] at aq
 have aE : aa ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ ah.le ag 2
 have au := Gamgee.S2D.btb n a c w l aj ak aw ab (by rw [← al]; linarith)
 rw [← al, ← ai] at au
 have aF : 0 < e := lt_of_lt_of_le ah ag
 have aA : 0 < (e / 2) ^ 2 * m := by
  have : (0 : ℝ) < K := by exact_mod_cast af
  have : 0 < m := lt_of_lt_of_le this ax
  positivity
 have aD : 16 * (n : ℝ) ≤ m * e ^ 2 := by
  calc 16 * (n : ℝ) ≤ K * aa ^ 2 := an
   _ ≤ m * e ^ 2 := by gcongr
 have aB : (2 * n : ℝ) / ((e / 2) ^ 2 * m) ≤ 1 / 2 := by
  rw [div_le_iff₀ aA]; nlinarith
 have : e / 2 / 2 ≤ e / 2 * (1 - (2 * n : ℝ) / ((e / 2) ^ 2 * m)) := by nlinarith
 linarith
theorem ahM {P:Params} {c:ℕ} (ah:1≤P.w) (aa:Dist P.n c) (ab:ℝ)
 (ag:0<ab) (af:ab≤ |realPc P.w aa-idealPc aa|):
 (1-p0 P.n)*ab/4≤decWin P.w aa (lChoice P.n ab)∨
  (1-p0 P.n)*ab/4≤decWin P.w (flipK aa) (lChoice P.n ab):=by
 rcases le_or_gt 0 (realPc P.w aa-idealPc aa) with h|h
 ·left
  rw [abs_of_nonneg h] at af
  exact VB P.w ah P.hw aa ab ag af
 ·right
  rw [abs_of_neg h] at af
  exact VB P.w ah P.hw (flipK aa) ab ag (by rw [bqe];exact af)
theorem ahL {P:Params} {c:ℕ} (ah:1≤P.wr) (aa:DistC P.n P.a c)
 (ab:ℝ) (ag:0<ab)
 (af:ab+(p0 P.n-p0 P.n*p0 P.n)≤ |realPCc P.wr aa-idealPCc aa|):
 ab/4≤decWinC P.wr aa (lChoiceC P.n ab)∨
  ab/4≤decWinC P.wr (flipC aa) (lChoiceC P.n ab):=by
 rcases le_or_gt 0 (realPCc P.wr aa-idealPCc aa) with h|h
 ·left
  rw [abs_of_nonneg h] at af
  exact VA P.wr ah P.hwr aa ab ag af
 ·right
  rw [abs_of_neg h] at af
  exact VA P.wr ah P.hwr (flipC aa) ab ag (by rw [bqd];exact af)
theorem ahS {n c : ℕ} (w l k : ℕ) (aa : ℕ → Dist n c) (i : ℕ) (ab : i < k) (x : ℝ)
    (h : x ≤ decWin w (aa i) l ∨ x ≤ decWin w (flipK (aa i)) l) :
    x / (2 * k) ≤ mixWinK w l k aa := by
  have af : (0 : ℝ) < 2 * k := by have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
                                  linarith
  have ah : x ≤ decWin w (aa i) l + decWin w (flipK (aa i)) l := by
    have := F8 w (aa i) l
    have := F8 w (flipK (aa i)) l
    rcases h with h | h <;> linarith
  have ag : decWin w (aa i) l + decWin w (flipK (aa i)) l ≤
      ∑ i ∈ Finset.range k, (decWin w (aa i) l + decWin w (flipK (aa i)) l) :=
    Finset.single_le_sum (f := fun i => decWin w (aa i) l + decWin w (flipK (aa i)) l)
      (fun j _ => add_nonneg (F8 _ _ _) (F8 _ _ _))
      (Finset.mem_range.mpr ab)
  exact div_le_div_of_nonneg_right (ah.trans ag) af.le
theorem ahR {n a c : ℕ} (w l k : ℕ) (aa : ℕ → DistC n a c) (j : ℕ) (ab : j < k) (x : ℝ)
    (h : x ≤ decWinC w (aa j) l ∨ x ≤ decWinC w (flipC (aa j)) l) :
    x / (2 * k) ≤ mixWinC w l k aa := by
  have af : (0 : ℝ) < 2 * k := by have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
                                  linarith
  have ah : x ≤ decWinC w (aa j) l + decWinC w (flipC (aa j)) l := by
    have := F7 w (aa j) l
    have := F7 w (flipC (aa j)) l
    rcases h with h | h <;> linarith
  have ag : decWinC w (aa j) l + decWinC w (flipC (aa j)) l ≤
      ∑ j ∈ Finset.range k, (decWinC w (aa j) l + decWinC w (flipC (aa j)) l) :=
    Finset.single_le_sum (f := fun j => decWinC w (aa j) l + decWinC w (flipC (aa j)) l)
      (fun j _ => add_nonneg (F7 _ _ _) (F7 _ _ _))
      (Finset.mem_range.mpr ab)
  exact div_le_div_of_nonneg_right (ah.trans ag) af.le
def NX (P:Params) {c:ℕ} (η:ℝ) (D:AdvK1 P) (aa:Dist P.n c):Prop:=
 |pr (K1_real P D)-realPc P.w aa| ≤η∧ |pr (K1_ideal P D)-idealPc aa| ≤η
def NW (P:Params) {c:ℕ} (η:ℝ) (D:AdvC1 P) (aa:DistC P.n P.a c):Prop:=
 |pr (C1_real P D)-realPCc P.wr aa| ≤η∧ |pr (C1_ideal P D)-idealPCc aa| ≤η
theorem NY (r i R I η:ℝ) (ab: |r-R| ≤η) (af: |i-I| ≤η):
 |r-i| -2*η≤ |R-I| :=by
 have e:r-i=(r-R)+(R-I)+(I-i):=by ring
 have aa: |r-i| ≤ |r-R| + |R-I| + |I-i| :=by
  rw [e]
  have:=abs_add_le (r-R) (R-I)
  have:=abs_add_le (r-R+(R-I)) (I-i)
  linarith
 rw [abs_sub_comm I i] at aa
 linarith
theorem dj {α : Type*} [Fintype α] [Nonempty α] {f g : α → ℝ} {η : ℝ}
    (h : ∀ a, |f a - g a| ≤ η) : |avg f - avg g| ≤ η := by
  rw [← Gamgee.DFR.avg_sub, abs_le]
  constructor
  · have := Gamgee.DFR.avg_mono (f := fun _ => -η) (g := fun a => f a - g a)
      fun a => (abs_le.mp (h a)).1
    rwa [Gamgee.DFR.avg_const] at this
  · have := Gamgee.DFR.avg_mono (f := fun a => f a - g a) (g := fun _ => η)
      fun a => (abs_le.mp (h a)).2
    rwa [Gamgee.DFR.avg_const] at this
theorem bqo {P:Params} {c:ℕ} (D:AdvK1 P) (aa:Dist P.n c) (η:ℝ)
 (h: ∀M s,|pr (D M s)-avg (fun ω:Coin c=>Gamgee.S2D.cX (aa ω M s))| ≤η):
 NX P η D aa:=by
 refine ⟨?_,?_⟩
 ·rw [Cd,VK]
  exact dj fun M=>dj fun z=>h M _
 ·rw [Cc,VE]
  exact dj fun M=>dj fun v=>h M v
theorem bqn {P:Params} {c:ℕ} (D:AdvC1 P) (aa:DistC P.n P.a c) (η:ℝ)
 (h: ∀M S u g,
  |pr (D M S u g)-avg (fun ω:Coin c=>Gamgee.S2D.cX (aa ω M S u g))| ≤η):
 NW P η D aa:=by
 refine ⟨?_,?_⟩
 ·rw [B_,VJ]
  exact dj fun M=>dj fun S=>dj fun z=>h M S _ _
 ·rw [B9,VD]
  exact dj fun M=>dj fun S=>dj fun v=>dj fun g=>h M S v g
section
open Gamgee.Sampler (Dominated)
variable {X Y:Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
theorem ahO [Nonempty X] {S:X→Y} {L:ℝ} (h:Dominated S L) (f:Y→ℝ)
 (aa: ∀y,0≤f y):avg (fun x=>f (S x))≤L*avg f:=by
 classical
 have ab:Nonempty X:=inferInstance
 have aj:Nonempty Y:=ab.map S
 have af:(0:ℝ)<Fintype.card X:=by exact_mod_cast Fintype.card_pos
 have ag:(0:ℝ)<Fintype.card Y:=by exact_mod_cast Fintype.card_pos
 unfold avg
 rw [←Finset.sum_fiberwise' Finset.univ S f]
 have ah: ∀y,∑x∈Finset.univ.filter (fun x=>S x=y),f y=
  ((Finset.univ.filter fun x=>S x=y).card:ℝ)*f y:=by
  intro y;rw [Finset.sum_const,nsmul_eq_mul]
 simp only [ah]
 rw [div_le_iff₀ af]
 have ai: ∀y,((Finset.univ.filter fun x=>S x=y).card:ℝ)*f y≤
  L*Fintype.card X/Fintype.card Y*f y:=fun y=>
  mul_le_mul_of_nonneg_right ((le_div_iff₀ ag).2 (h y)) (aa y)
 calc∑y,((Finset.univ.filter fun x=>S x=y).card:ℝ)*f y
  ≤ ∑y,L*Fintype.card X/Fintype.card Y*f y:=Finset.sum_le_sum fun y _=>ai y
  _=L*((∑y,f y)/Fintype.card Y)*Fintype.card X:=by
   rw [←Finset.mul_sum];field_simp
theorem ahN [Nonempty X] {S:X→Y} {L:ℝ} (h:Dominated S L)
 (af:0≤L) (f:Y→ℝ) (aa: ∀y,0≤f y) (ab: ∀y,f y≤1):
 |avg (fun x=>f (S x))-avg f| ≤L-1:=by
 have ak:Nonempty Y:=(inferInstance:Nonempty X).map S
 have aj:=h.W4 af
 have al:=ahO h f aa
 have ag:=ahO h (fun y=>1-f y) (fun y=>by linarith [ab y])
 rw [Gamgee.DFR.avg_sub (fun _=>(1:ℝ)) (fun y=>f (S y)),Gamgee.DFR.avg_sub,
  Gamgee.DFR.avg_const,Gamgee.DFR.avg_const] at ag
 have ah:0≤avg f:=Gamgee.DFR.avg_nonneg aa
 have ai:avg f≤1:=by
  have:=Gamgee.DFR.avg_mono (f:=f) (g:=fun _=>(1:ℝ)) ab
  rwa [Gamgee.DFR.avg_const] at this
 rw [abs_le]
 constructor<;>nlinarith
end
open Gamgee.Sampler (Words sampleW randW randW_dominated likelihood_le U_nonneg one_le_U)
theorem bqg (P:Params) (k:ℕ):
 Gamgee.Sampler.Dominated (keyW P k) (Gamgee.Sampler.U P.n P.w k^(2*P.a)):=by
 have af:Gamgee.Sampler.Dominated (sampleW (n:=P.n) k P.hw) (Gamgee.Sampler.U P.n P.w k):=
  (likelihood_le k P.hw).W3 (suppEquiv P.n P.w).symm
 have aa:=af.JH (ι:=Fin P.a)
 rw [Fintype.card_fin] at aa
 have ab:=aa.JI aa (pow_nonneg (U_nonneg _ _ _) _)
 rw [←pow_add,←two_mul] at ab
 exact ab
theorem VF (P:Params) (k:ℕ) (g:KeyRows P→KeyRows P→ℝ) (ag: ∀X Y,0≤g X Y)
 (ah: ∀X Y,g X Y≤1):
 |(avg fun ab:Fin P.a→Words k P.w=>avg fun af:Fin P.a→Words k P.w=>
  g (keyW P k (ab,af)).1 (keyW P k (ab,af)).2)-
  avg (fun X:KeyRows P=>avg fun Y:KeyRows P=>g X Y)| ≤Gamgee.Sampler.U P.n P.w k^(2*P.a)-1:=by
 rw [←Gamgee.DFR.avg_prod (fun w:(Fin P.a→Words k P.w)×(Fin P.a→Words k P.w)=>
  g (keyW P k w).1 (keyW P k w).2),
  ←Gamgee.DFR.avg_prod (fun aa:KeyRows P×KeyRows P=>g aa.1 aa.2)]
 exact ahN (bqg P k) (pow_nonneg (U_nonneg _ _ _) _)
  (fun aa:KeyRows P×KeyRows P=>g aa.1 aa.2) (fun _=>ag _ _) (fun _=>ah _ _)
theorem F_ (P:Params) (k:ℕ) (g:Rand P→ℝ) (af: ∀R,0≤g R)
 (ag: ∀R,g R≤1):
 |(avg fun ah:Fin P.b→Words k P.wr=>avg fun ai:Fin P.b→Words k P.wr=>
  g (randW P k (ah,ai)))-
  avg (fun aa:EncRows P=>avg fun ab:EncRows P=>g (aa,ab))| ≤
   Gamgee.Sampler.U P.n P.wr k^(2*P.b)-1:=by
 rw [←Gamgee.DFR.avg_prod (fun w:(Fin P.b→Words k P.wr)×(Fin P.b→Words k P.wr)=>
  g (randW P k w)),←Gamgee.DFR.avg_prod g]
 exact ahN (randW_dominated P k) (pow_nonneg (U_nonneg _ _ _) _) g af ag
section
variable {P:Params} {Pos Msg σ:Type} {c1 c2:ℕ} (C:Code Pos Msg P.a P.b)
 (A:CoinAdversary P Pos Msg σ c1 c2)
@[irreducible] noncomputable def etaK (P:Params) (k:ℕ):ℝ:=
 (Gamgee.Sampler.U P.n P.w k^(2*P.a)-1)+(Gamgee.Sampler.U P.n P.wr k^(2*P.b)-1)
@[irreducible] noncomputable def etaC (P:Params) (k:ℕ):ℝ:=Gamgee.Sampler.U P.n P.wr k^(2*P.b)-1
theorem ahX (b:Bool):pr (PMF.pure b)=Gamgee.S2D.cX b:=by
 rw [pr_pure];rfl
theorem v7 (b:Bool):0≤Gamgee.S2D.cX b:=by
 unfold Gamgee.S2D.cX;split_ifs<;>norm_num
theorem v5 (b:Bool):Gamgee.S2D.cX b≤1:=by
 unfold Gamgee.S2D.cX;split_ifs<;>norm_num
theorem d_ {α:Type*} [Fintype α] [Nonempty α] (f:α→ℝ) (aa: ∀a,0≤f a)
 (ab: ∀a,f a≤1):0≤avg f∧avg f≤1:=by
 refine ⟨Gamgee.DFR.avg_nonneg aa,?_⟩
 have:=Gamgee.DFR.avg_mono (f:=f) (g:=fun _=>(1:ℝ)) ab
 rwa [Gamgee.DFR.avg_const] at this
theorem N3 {T β:Type*} [Fintype T] [Nonempty T] (f:T→β) (g:β→PMF Bool):
 pr (((Gamgee.HQCRelation.unif T).map f).bind g)=avg fun t=>pr (g (f t)):=by
 rw [PMF.bind_map,pr_bind_unif];rfl
theorem N0 (f:Bool→PMF Bool):pr (coin.bind f)=avg fun b=>pr (f b):=
 pr_bind_unif f
theorem ahZ (P:Params) (f:Rand P→PMF Bool):
 pr ((randd P).bind f)=
  avg fun aa:EncRows P=>avg fun ab:EncRows P=>pr (f (aa,ab)):=by
 unfold randd
 rw [PMF.bind_bind,pr_bind_unif];refine congrArg avg (funext fun aa=>?_)
 rw [PMF.bind_bind,pr_bind_unif];refine congrArg avg (funext fun ab=>?_)
 rw [PMF.pure_bind]
theorem Vz {a b c aa ab:ℝ} (af: |a-b| ≤aa) (ag: |b-c| ≤ab): |a-c| ≤aa+ab:=
 (abs_sub_le a b c).trans (add_le_add af ag)
theorem bqk (i:ℕ) (M:Gamgee.CPA.Mat P.n) (s:Gamgee.CPA.Vec P.n):
 pr (BKH (BK C A.toAdv) i M s)=
  avg fun u:Fin P.a→Gamgee.CPA.Vec P.n=>avg fun X:KeyRows P=>avg fun Y:KeyRows P=>
   avg fun ag:Coin c1=>avg fun af:Bool=>avg fun aa:EncRows P=>
    avg fun ab:EncRows P=>avg fun ah:Coin c2=>
     Gamgee.S2D.cX (bodyK C A i M s u X Y ag af (aa,ab) ah):=by
 unfold BKH
 rw [pr_bind_unif];refine congrArg avg (funext fun u=>?_)
 rw [pr_bind_unif];refine congrArg avg (funext fun X=>?_)
 rw [pr_bind_unif];refine congrArg avg (funext fun Y=>?_)
 dsimp only [BK,CoinAdversary.toAdv]
 rw [N3];refine congrArg avg (funext fun ag=>?_)
 rw [N0];refine congrArg avg (funext fun af=>?_)
 rw [ahZ];refine congrArg avg (funext fun aa=>congrArg avg (funext fun ab=>?_))
 rw [N3];refine congrArg avg (funext fun ah=>?_)
 rw [ahX]
 rfl
theorem bqj (j:ℕ) (M:Gamgee.CPA.Mat P.n) (S:Fin P.a→Gamgee.CPA.Vec P.n)
 (u:Gamgee.CPA.Vec P.n) (g:Fin P.a→ZMod 2):
 pr (BCH (BC C A.toAdv) j M S u g)=
  avg fun ag:Fin P.b→Gamgee.CPA.Vec P.n=>avg fun aa:Fin P.b→Fin P.a→ZMod 2=>
   avg fun ab:EncRows P=>avg fun af:EncRows P=>avg fun ai:Coin c1=>
    avg fun ah:Bool=>avg fun aj:Coin c2=>
     Gamgee.S2D.cX (bodyC C A j M S u g ag aa (ab,af) ai ah aj):=by
 unfold BCH
 rw [pr_bind_unif];refine congrArg avg (funext fun ag=>?_)
 rw [pr_bind_unif];refine congrArg avg (funext fun aa=>?_)
 rw [pr_bind_unif];refine congrArg avg (funext fun ab=>?_)
 rw [pr_bind_unif];refine congrArg avg (funext fun af=>?_)
 dsimp only [BC,CoinAdversary.toAdv]
 rw [N3];refine congrArg avg (funext fun ai=>?_)
 rw [N0];refine congrArg avg (funext fun ah=>?_)
 rw [N3];refine congrArg avg (funext fun aj=>?_)
 rw [ahX]
 rfl
theorem bqm (k i : ℕ) (M : Gamgee.CPA.Mat P.n) (s : Gamgee.CPA.Vec P.n) :
 |pr (BKH (BK C A.toAdv) i M s) -
  avg (fun o : CoinsK P k c1 c2 => Gamgee.S2D.cX (progK C A k i o M s))| ≤ etaK P k := by
 rw [bqk]
 simp only [Gamgee.DFR.avg_prod, progK]
 set ai : (Fin P.a → Gamgee.CPA.Vec P.n) → KeyRows P → KeyRows P → Coin c1 → Bool → ℝ :=
  fun u X Y ab aa => avg fun an : EncRows P => avg fun ao : EncRows P =>
   avg fun aj : Coin c2 => Gamgee.S2D.cX (bodyK C A i M s u X Y ab aa (an, ao) aj) with ax
 have af : ∀ u X Y ab aa, 0 ≤ ai u X Y ab aa ∧ ai u X Y ab aa ≤ 1 := fun u X Y ab aa =>
  d_ _ (fun _ => (d_ _ (fun _ => (d_ _ (fun _ => v7 _)
   (fun _ => v5 _)).1) (fun _ => (d_ _ (fun _ => v7 _)
   (fun _ => v5 _)).2)).1)
   (fun _ => (d_ _ (fun _ => (d_ _ (fun _ => v7 _)
   (fun _ => v5 _)).1) (fun _ => (d_ _ (fun _ => v7 _)
   (fun _ => v5 _)).2)).2)
 have au : ∀ u X Y ab aa,
  |(avg fun ak : Fin P.b → Words k P.wr => avg fun al : Fin P.b → Words k P.wr =>
   avg fun aj : Coin c2 => Gamgee.S2D.cX
    (bodyK C A i M s u X Y ab aa (randW P k (ak, al)) aj)) - ai u X Y ab aa| ≤
   Gamgee.Sampler.U P.n P.wr k ^ (2 * P.b) - 1 := fun u X Y ab aa =>
  F_ P k (fun R => avg fun aj : Coin c2 =>
   Gamgee.S2D.cX (bodyK C A i M s u X Y ab aa R aj))
   (fun R => (d_ _ (fun _ => v7 _) (fun _ => v5 _)).1)
   (fun R => (d_ _ (fun _ => v7 _) (fun _ => v5 _)).2)
 have aw : ∀ u,
  |(avg fun ag : Fin P.a → Words k P.w => avg fun ah : Fin P.a → Words k P.w =>
   avg fun ab : Coin c1 => avg fun aa : Bool =>
    ai u (keyW P k (ag, ah)).1 (keyW P k (ag, ah)).2 ab aa) -
   avg (fun X : KeyRows P => avg fun Y : KeyRows P => avg fun ab : Coin c1 =>
    avg fun aa : Bool => ai u X Y ab aa)| ≤ Gamgee.Sampler.U P.n P.w k ^ (2 * P.a) - 1 := fun u =>
  VF P k (fun X Y => avg fun ab : Coin c1 => avg fun aa : Bool => ai u X Y ab aa)
   (fun X Y => (d_ _ (fun _ => (d_ _ (fun _ => (af u X Y _ _).1)
    (fun _ => (af u X Y _ _).2)).1) (fun _ => (d_ _ (fun _ => (af u X Y _ _).1)
    (fun _ => (af u X Y _ _).2)).2)).1)
   (fun X Y => (d_ _ (fun _ => (d_ _ (fun _ => (af u X Y _ _).1)
    (fun _ => (af u X Y _ _).2)).1) (fun _ => (d_ _ (fun _ => (af u X Y _ _).1)
    (fun _ => (af u X Y _ _).2)).2)).2)
 have av : ∀ u,
  |(avg fun ag : Fin P.a → Words k P.w => avg fun ah : Fin P.a → Words k P.w =>
   avg fun ab : Coin c1 => avg fun aa : Bool =>
    avg fun ak : Fin P.b → Words k P.wr => avg fun al : Fin P.b → Words k P.wr =>
     avg fun aj : Coin c2 => Gamgee.S2D.cX (bodyK C A i M s u (keyW P k (ag, ah)).1
      (keyW P k (ag, ah)).2 ab aa (randW P k (ak, al)) aj)) -
   avg (fun X : KeyRows P => avg fun Y : KeyRows P => avg fun ab : Coin c1 =>
    avg fun aa : Bool => ai u X Y ab aa)| ≤ etaK P k := by
  intro u
  have aq := dj fun ag : Fin P.a → Words k P.w => dj fun ah : Fin P.a → Words k P.w =>
   dj fun ab : Coin c1 => dj fun aa : Bool =>
    au u (keyW P k (ag, ah)).1 (keyW P k (ag, ah)).2 ab aa
  have ar := aw u
  exact (Vz aq ar).trans (le_of_eq (by unfold etaK; ring))
 rw [abs_sub_comm]
 exact dj av
theorem bql (k j:ℕ) (M:Gamgee.CPA.Mat P.n) (S:Fin P.a→Gamgee.CPA.Vec P.n)
 (u:Gamgee.CPA.Vec P.n) (g:Fin P.a→ZMod 2):
 |pr (BCH (BC C A.toAdv) j M S u g)-
  avg (fun o:CoinsC P k c1 c2=>Gamgee.S2D.cX (progC C A k j o M S u g))| ≤
  etaC P k:=by
 rw [bqj]
 simp only [Gamgee.DFR.avg_prod,progC]
 unfold etaC
 rw [abs_sub_comm]
 refine dj fun ab=>dj fun aa=>?_
 exact F_ P k (fun R=>avg fun ag:Coin c1=>avg fun af:Bool=>
  avg fun ah:Coin c2=>Gamgee.S2D.cX (bodyC C A j M S u g ab aa R ag af ah))
  (fun R=>(d_ _ (fun _=>(d_ _ (fun _=>(d_ _ (fun _=>v7 _)
   (fun _=>v5 _)).1) (fun _=>(d_ _ (fun _=>v7 _)
   (fun _=>v5 _)).2)).1) (fun _=>(d_ _ (fun _=>
   (d_ _ (fun _=>v7 _) (fun _=>v5 _)).1) (fun _=>
   (d_ _ (fun _=>v7 _) (fun _=>v5 _)).2)).2)).1)
  (fun R=>(d_ _ (fun _=>(d_ _ (fun _=>(d_ _ (fun _=>v7 _)
   (fun _=>v5 _)).1) (fun _=>(d_ _ (fun _=>v7 _)
   (fun _=>v5 _)).2)).1) (fun _=>(d_ _ (fun _=>
   (d_ _ (fun _=>v7 _) (fun _=>v5 _)).1) (fun _=>
   (d_ _ (fun _=>v7 _) (fun _=>v5 _)).2)).2)).2)
theorem VM (k:ℕ) {aa:ℕ} (e:Coin aa≃CoinsK P k c1 c2) (i:ℕ):
 NX P (etaK P k) (BKH (BK C A.toAdv) i) (DKc C A k e i):=by
 refine bqo _ _ _ fun M s=>?_
 have h:(avg fun ω:Coin aa=>Gamgee.S2D.cX (DKc C A k e i ω M s))=
  avg fun o=>Gamgee.S2D.cX (progK C A k i o M s):=
  Gamgee.DFR.avg_equiv e (fun o=>Gamgee.S2D.cX (progK C A k i o M s))
 rw [h]
 exact bqm C A k i M s
theorem VL (k:ℕ) {aa:ℕ} (e:Coin aa≃CoinsC P k c1 c2) (j:ℕ):
 NW P (etaC P k) (BCH (BC C A.toAdv) j) (DCc C A k e j):=by
 refine bqn _ _ _ fun M S u g=>?_
 have h:(avg fun ω:Coin aa=>Gamgee.S2D.cX (DCc C A k e j ω M S u g))=
  avg fun o=>Gamgee.S2D.cX (progC C A k j o M S u g):=
  Gamgee.DFR.avg_equiv e (fun o=>Gamgee.S2D.cX (progC C A k j o M S u g))
 rw [h]
 exact bql C A k j M S u g
end
section
variable {P:Params} {Pos Msg:Type} (C:Code Pos Msg P.a P.b)
theorem ahQ (aD : Function.Injective C.layout) (aF : 1 ≤ P.w) (aG : 1 ≤ P.wr)
    {σ : Type} (A : Adversary P Pos Msg σ) (N : ℝ) (ay : (P.a : ℝ) + P.b = N)
    (aE : 0 < P.a + P.b) {av au : ℕ} (ag : ℕ → Dist P.n av) (af : ℕ → DistC P.n P.a au)
    (an al : ℝ) (ax : ∀ i < P.a, NX P an (BKH (BK C A) i) (ag i))
    (aw : ∀ j < P.b, NW P al (BCH (BC C A) j) (af j))
    (ab : ℝ) (aA : ab ≤ |pr (CPA C A) - 1 / 2|) (aa : ℝ) (ao : 0 < aa)
    (aI : aa + 2 * an ≤ ab / N) (aH : aa + (p0 P.n - p0 P.n * p0 P.n) + 2 * al ≤ ab / N) :
    (1 - p0 P.n) * aa / 4 / (2 * P.a) ≤ mixWinK P.w (lChoice P.n aa) P.a ag ∨
      aa / 4 / (2 * P.b) ≤ mixWinC P.wr (lChoiceC P.n aa) P.b af := by
  rcases ahP C aD A N ay aE ab aA with ⟨i, aq, aj⟩ | ⟨j, ar, aj⟩
  · left
    obtain ⟨ah, ai⟩ := ax i aq
    have aB := NY _ _ _ _ an ah ai
    have ak := ahM aF (ag i) aa ao (by unfold advK1 at aj; linarith)
    exact ahS _ _ _ _ i aq _ ak
  · right
    obtain ⟨ah, ai⟩ := aw j ar
    have aB := NY _ _ _ _ al ah ai
    have ak := ahL aG (af j) aa ao (by unfold advC1 at aj; linarith)
    exact ahR _ _ _ _ j ar _ ak
theorem bqc (ax:Function.Injective C.layout) (aA:1≤P.w)
 (aB:1≤P.wr) {σ:Type} (A:Adversary P Pos Msg σ) (N:ℝ) (ak:(P.a:ℝ)+P.b=N)
 (au:0<P.a) (av:0<P.b) {aq ao:ℕ} (ah:ℕ→Dist P.n aq)
 (ag:ℕ→DistC P.n P.a ao) (af ab:ℝ)
 (aj: ∀i<P.a,NX P af (BKH (BK C A) i) (ah i))
 (ai: ∀j<P.b,NW P ab (BCH (BC C A) j) (ag j)) (aa:ℝ) (aw:0<aa) (an al:ℝ)
 (aF:mixWinK P.w (lChoice P.n aa) P.a ah≤an)
 (aE:mixWinC P.wr (lChoiceC P.n aa) P.b ag≤al)
 (aH:an<(1-p0 P.n)*aa/4/(2*P.a)) (aG:al<aa/4/(2*P.b)):
 |pr (CPA C A)-1/2| <N*(aa+(p0 P.n-p0 P.n*p0 P.n)+2*af+2*ab):=by
 have ar:0<N:=by rw [←ak];positivity
 have aK:0≤af:=(abs_nonneg _).trans (aj 0 au).1
 have aJ:0≤ab:=(abs_nonneg _).trans (ai 0 av).1
 have aI:=I7 P.n
 by_contra ay
 push Not at ay
 have aD:aa+(p0 P.n-p0 P.n*p0 P.n)+2*af+2*ab≤
  |pr (CPA C A)-1/2| /N:=by rw [le_div_iff₀ ar];linarith
 rcases ahQ C ax aA aB A N ak (by omega) ah ag af ab aj ai _ le_rfl aa aw
  (by linarith) (by linarith) with h|h
 ·linarith
 ·linarith
theorem bqa (aq : Function.Injective C.layout) (au : 1 ≤ P.w) (av : 1 ≤ P.wr)
 {σ : Type} {c1 c2 : ℕ} (A : CoinAdversary P Pos Msg σ c1 c2) (k : ℕ) {ai ah : ℕ}
 (ag : Coin ai ≃ CoinsK P k c1 c2) (af : Coin ah ≃ CoinsC P k c1 c2)
 (N : ℝ) (aj : (P.a : ℝ) + P.b = N) (ar : 0 < P.a + P.b)
 (ab : ℝ) (ak : ab ≤ |pr (CPA C A.toAdv) - 1 / 2|) (aa : ℝ) (al : 0 < aa)
 (ao : aa + 2 * etaK P k ≤ ab / N)
 (an : aa + (p0 P.n - p0 P.n * p0 P.n) + 2 * etaC P k ≤ ab / N) :
 (1 - p0 P.n) * aa / 4 / (2 * P.a) ≤ mixWinK P.w (lChoice P.n aa) P.a (DKc C A k ag) ∨
  aa / 4 / (2 * P.b) ≤ mixWinC P.wr (lChoiceC P.n aa) P.b (DCc C A k af) :=
 ahQ C aq au av A.toAdv N aj ar (DKc C A k ag) (DCc C A k af) (etaK P k)
  (etaC P k) (fun i _ => VM C A k ag i) (fun j _ => VL C A k af j) ab ak
  aa al ao an
theorem bqb (aq:Function.Injective C.layout) (av:1≤P.w)
 (aw:1≤P.wr) {σ:Type} {c1 c2:ℕ} (A:CoinAdversary P Pos Msg σ c1 c2) (k:ℕ)
 {aj ai:ℕ} (af:Coin aj≃CoinsK P k c1 c2) (ab:Coin ai≃CoinsC P k c1 c2)
 (N:ℝ) (ak:(P.a:ℝ)+P.b=N) (al:0<P.a) (an:0<P.b) (aa:ℝ) (ao:0<aa)
 (ah ag:ℝ) (au:mixWinK P.w (lChoice P.n aa) P.a (DKc C A k af)≤ah)
 (ar:mixWinC P.wr (lChoiceC P.n aa) P.b (DCc C A k ab)≤ag)
 (ay:ah<(1-p0 P.n)*aa/4/(2*P.a)) (ax:ag<aa/4/(2*P.b)):
 |pr (CPA C A.toAdv)-1/2| <
  N*(aa+(p0 P.n-p0 P.n*p0 P.n)+2*etaK P k+2*etaC P k):=
 bqc C aq av aw A.toAdv N ak al an (DKc C A k af) (DCc C A k ab)
  (etaK P k) (etaC P k) (fun i _=>VM C A k af i)
  (fun j _=>VL C A k ab j) aa ao ah ag au ar ay ax
end
theorem VC:etaK P128 128≤2/2^98:=by
 have af:=one_le_U (n:=24704) (w:=66) 128 (by norm_num)
 have ag:=Gamgee.Sampler.Pb
 have aa:Gamgee.Sampler.U P128.n P128.w 128^(2*P128.a)=Gamgee.Sampler.U 24704 66 128^172:=rfl
 have ab:Gamgee.Sampler.U P128.n P128.wr 128^(2*P128.b)=Gamgee.Sampler.U 24704 66 128^180:=rfl
 have ah:Gamgee.Sampler.U 24704 66 128^172≤Gamgee.Sampler.U 24704 66 128^180:=
  pow_le_pow_right₀ af (by norm_num)
 unfold etaK
 rw [aa,ab]
 have:(2:ℝ)/2^98=1/2^98+1/2^98:=by ring
 linarith
theorem NZ:etaC P128 128≤1/2^98:=by
 have aa:Gamgee.Sampler.U P128.n P128.wr 128^(2*P128.b)=Gamgee.Sampler.U 24704 66 128^180:=rfl
 unfold etaC
 rw [aa]
 exact Gamgee.Sampler.Pb
theorem bp_:2*etaK P128 128+2*etaC P128 128≤1/2^95:=by
 have ab:=VC
 have aa:=NZ
 have:(2:ℝ)*(2/2^98)+2*(1/2^98)≤1/2^95:=by norm_num
 linarith
set_option linter.constructorNameAsVariable false in
theorem bqf (α:Concrete.GF256)
 (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult) {σ:Type} {c1 c2:ℕ}
 (A:CoinAdversary P128 Pos128 Msg128 σ c1 c2) {ag af:ℕ}
 (ai:Coin ag≃CoinsK P128 128 c1 c2) (ah:Coin af≃CoinsC P128 128 c1 c2)
 (ab:ℝ) (aj:ab≤ |pr (CPA (code128 α e) A.toAdv)-1/2|) (aa:ℝ) (ak:0<aa)
 (ar:aa+(p0 P128.n-p0 P128.n*p0 P128.n)+1/2^95≤ab/176):
 (1-p0 P128.n)*aa/4/(2*P128.a)≤
  mixWinK P128.w (lChoice P128.n aa) P128.a (DKc (code128 α e) A 128 ai)∨
  aa/4/(2*P128.b)≤
   mixWinC P128.wr (lChoiceC P128.n aa) P128.b (DCc (code128 α e) A 128 ah):=by
 have aq:=VC
 have ao:=NZ
 have au:=I7 P128.n
 have al:(2:ℝ)*(2/2^98)≤1/2^95:=by norm_num
 have an:(2:ℝ)*(1/2^98)≤1/2^95:=by norm_num
 exact@bqa P128 Pos128 Msg128 (code128 α e) K8 (by decide) (by decide)
  σ c1 c2 A 128 ag af ai ah 176 ahJ (by decide) ab aj aa ak (by linarith) (by linarith)
set_option linter.constructorNameAsVariable false in
theorem bM6 (α:Concrete.GF256)
 (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult) {σ:Type} {c1 c2:ℕ}
 (A:CoinAdversary P128 Pos128 Msg128 σ c1 c2) {aj ai:ℕ}
 (af:Coin aj≃CoinsK P128 128 c1 c2) (ab:Coin ai≃CoinsC P128 128 c1 c2)
 (aa:ℝ) (al:0<aa) (ah ag:ℝ)
 (aq:mixWinK P128.w (lChoice P128.n aa) P128.a (DKc (code128 α e) A 128 af)≤ah)
 (ao:mixWinC P128.wr (lChoiceC P128.n aa) P128.b (DCc (code128 α e) A 128 ab)≤ag)
 (au:ah<(1-p0 P128.n)*aa/4/(2*P128.a)) (ar:ag<aa/4/(2*P128.b)):
 |pr (CPA (code128 α e) A.toAdv)-1/2| <
  176*(aa+(p0 P128.n-p0 P128.n*p0 P128.n)+1/2^95):=by
 by_contra ak
 have an:aa+(p0 P128.n-p0 P128.n*p0 P128.n)+1/2^95≤
  |pr (CPA (code128 α e) A.toAdv)-1/2| /176:=by
  have:=not_lt.mp ak
  rw [le_div_iff₀ (by norm_num)]
  linarith
 rcases bqf α e A af ab _ le_rfl aa al (by with_reducible exact an) with h|h
 ·linarith
 ·linarith
end Gamgee.Join
end
section
open scoped ENNReal
namespace Gamgee.CCA
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM rejectionCost JointBounded
 RejectionBounded)
open Gamgee.CPA (P128 Pos128 Msg128 code128 KeyRows Rand Mat Vec rowsV pr)
open Gamgee.FO (Word PKms kgsMS encMS)
open Gamgee.HQCRelation (unif)
section
variable (α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult)
 (xofBytes:Sd→EncBytes) (hek:PKs→Sd)
end
section
variable (α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult)
 (xofBytes:Sd→EncBytes) (hek:PKs→Sd)
noncomputable def aa8 (A:SeededAdversary):PMF Bool:=
 (unif KeyMat).bind (seededGameWith α e xofBytes hek A)
end
section
variable (α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult)
 (xofBytes:Sd→EncBytes) (hek:PKs→Sd)
end
end Gamgee.CCA
end
section
open scoped ENNReal
namespace Gamgee.CCA
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM JointBounded
 RejectionBounded)
open Gamgee.CPA (P128 Pos128 Msg128 code128 KeyRows Rand Mat Vec pr advK1 advC1 BKH BK BCH BC)
open Gamgee.FO (SP DE)
def asp:Prop:=
 ∀(α:Concrete.GF256),orderOf α=255→
  ∀(e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult) (xofBytes:Sd→EncBytes),
   (gamgeePKE α e xofBytes).DeltaCorrect (xofAdv xofBytes DBad+(2:ℝ)^(-(1337:ℝ)/10))
theorem asu:(Fintype.card Salt:ℝ)=2^128:=by
 simp only [Salt,Gamgee.FO.Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
 norm_num
theorem KW:(Fintype.card Msg:ℝ)=2^128:=by
 have h:Fintype.card Msg=2^128:=by
  rw [Fintype.card_fun,Concrete.RB,Fintype.card_fin];norm_num
 rw [h];norm_num
end Gamgee.CCA
end
section
namespace Gamgee.CCA
open Gamgee.CPA (P128 pr Bu)
open Gamgee.HQCRelation (unif)
theorem aa6:Function.Injective le128:=by
 intro f g h
 rw [le128,le128,Fin.mk.injEq] at h
 have ag:=h
 have af:=Nat.ofDigits_inj_of_len_eq (b:=256) (by norm_num) (by simp)
  (by
   intro x aa
   rw [List.mem_ofFn] at aa
   obtain ⟨l,rfl⟩:=aa
   exact (f l).2)
  (by
   intro x aa
   rw [List.mem_ofFn] at aa
   obtain ⟨l,rfl⟩:=aa
   exact (g l).2) ag
 have ab:=List.ofFn_injective af
 funext l
 exact Fin.ext (congrFun ab l)
theorem asr (p:Fin encByteCount):
 ∃s j i l,byteIdx s j i l=p:=by
 have aa:p.val<190080:=p.2
 refine ⟨⟨p.val/16/66%2,Nat.mod_lt _ (by norm_num)⟩,
  ⟨p.val/16/66/2,by show p.val/16/66/2<90;omega⟩,
  ⟨p.val/16%66,Nat.mod_lt _ (by norm_num)⟩,
  ⟨p.val%16,Nat.mod_lt _ (by norm_num)⟩,?_⟩
 apply Fin.ext
 show ((2*(p.val/16/66/2)+p.val/16/66%2)*66+p.val/16%66)*16+
  p.val%16=p.val
 omega
theorem asC:Function.Injective parseWords:=by
 intro b aa h
 have af: ∀j i,le128 (fun l=>b (byteIdx 1 j i l))=le128 (fun l=>aa (byteIdx 1 j i l)):=
  fun j i=>congrFun (congrFun (congrArg Prod.fst h) j) i
 have ab: ∀j i,le128 (fun l=>b (byteIdx 0 j i l))=le128 (fun l=>aa (byteIdx 0 j i l)):=
  fun j i=>congrFun (congrFun (congrArg Prod.snd h) j) i
 funext p
 obtain ⟨s,j,i,l,rfl⟩:=asr p
 match s with
 |⟨0,_⟩=>exact congrFun (aa6 (ab j i)) l
 |⟨1,_⟩=>exact congrFun (aa6 (af j i)) l
theorem ass:Fintype.card EncBytes=2^(128*(2*(90*66))):=by
 rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
  show (256:ℕ)=2^8 by norm_num,←pow_mul]
 exact congrArg (fun k=>2^k) (by norm_num)
theorem ast:Fintype.card EncWords=2^(128*(2*(90*66))):=by
 simp only [EncWords,Words128,Gamgee.Sampler.Words,Fintype.card_prod,Fintype.card_fun,
  Fintype.card_fin,-Nat.reducePow,-Nat.reduceMul,-Nat.reduceAdd]
 rw [←pow_mul,←pow_mul,←pow_add]
 exact congrArg (fun k=>2^k) (by decide)
theorem asB:Function.Bijective parseWords:=
 (Fintype.bijective_iff_injective_and_card parseWords).2
  ⟨asC,ass.trans ast.symm⟩
noncomputable def asA:EncBytes≃EncWords:=Equiv.ofBijective parseWords asB
theorem asF {α:Type} (f:EncWords→PMF α):
 (unif EncBytes).bind (fun b=>f (parseWords b))=(unif EncWords).bind f:=
 Bu asA f
end Gamgee.CCA
end
section
open Finset
open scoped ENNReal
namespace Gamgee.CCA
open Cslib Cslib.Crypto.Protocols
open Gamgee.CPA (P128 pr pr_bind_unif pr_pure Rand KeyRows EncRows toΩ abb suppEquiv
 blkCol rowsV)
open Gamgee.HQCRelation (unif)
open Gamgee.DFR (avg prob avg_equiv avg_prod yo avg_nonneg BAD gamgee128)
open Gamgee.Sampler (Gy Gx randW sampleW Words akO)
open Gamgee.FO (kgsMS)
theorem y7 {α β:Type*} [Fintype α] [Fintype β] (f:α→β→ℝ):
 (avg fun a=>avg fun b=>f a b)=avg fun b=>avg fun a=>f a b:=
 (avg_prod (fun p:α×β=>f p.1 p.2)).symm.trans (yo _)
theorem Hv {T:Type} [Fintype T] [Nonempty T] (f:T→ℝ)
 (aa: ∀t,0≤f t):
 ProbComp.expect (ProbComp.uniform T) (fun t=>ENNReal.ofReal (f t))=ENNReal.ofReal (avg f):=by
 rw [ProbComp.expect_uniform]
 unfold avg
 rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
  ENNReal.ofReal_sum_of_nonneg (fun t _=>aa t),ENNReal.ofReal_natCast]
theorem Rt {T:Type} [Fintype T] [Nonempty T] (s:Set T)
 [DecidablePred (· ∈s)]:
 ((ProbComp.eval (ProbComp.uniform T)).toOuterMeasure s).toReal=
  avg fun t=>if t∈s then 1 else 0:=by
 rw [ProbComp.eval_uniform,PMF.toOuterMeasure_apply,tsum_fintype,
  ENNReal.toReal_sum (fun t _=>ne_top_of_le_ne_top (PMF.apply_ne_top _ t)
   (Set.indicator_le_self _ _ t))]
 unfold avg
 rw [Finset.sum_div]
 refine Finset.sum_congr rfl fun t _=>?_
 by_cases ht:t∈s<;>simp [Set.indicator_apply,ht]
noncomputable def y8 (α:Concrete.GF256)
 (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult) {Θ:Type} [Fintype Θ]
 [Nonempty Θ] (ab:Θ→EncBytes):ExplicitCoinPKE PK SK Msg Θ CT where
 keyGen:=do
  let aa←ProbComp.uniform Sd
  let X←ProbComp.uniform (KeyRows P128)
  let Y←ProbComp.uniform (KeyRows P128)
  let M←ProbComp.uniform (Gamgee.CPA.Mat P128.n)
  return kgsMS ((aa,(X,Y)),M)
 sampleCoins:=ProbComp.uniform Θ
 encDet pk m θ:=
  Gamgee.FO.encMS (Gamgee.CPA.code128 α e) (fun θ=>sampleEncrypt (ab θ)) θ pk m
 dec sk c:=Gamgee.CPA.dec (Gamgee.CPA.code128 α e) sk c
open Classical in
def Bt (X Y:KeyRows P128) (r:Rand P128):Prop:=
 BAD (P:=gamgee128) ((gamgee128.n1-16)/2) (toΩ ((X,Y),r))
theorem asw (α:Concrete.GF256) (af:orderOf α=255)
 (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult) {Θ:Type} [Fintype Θ]
 [Nonempty Θ] (aa:Θ→EncBytes)
 (ab:Sd) (X Y:KeyRows P128) (M:Gamgee.CPA.Mat P128.n) (m:Msg) (θ:Θ)
 (h:(y8 α e aa).dec (kgsMS ((ab,(X,Y)),M)).2
  ((y8 α e aa).encDet (kgsMS ((ab,(X,Y)),M)).1 m θ)≠some m):
 Bt X Y (sampleEncrypt (aa θ)):=
 DFR.IB (by decide) (by decide) (by decide) α af e M m _
  ((abb α e M ((X,Y),sampleEncrypt (aa θ)) m).1 h)
open Classical in
noncomputable def y9 {Θ:Type} [Fintype Θ] (aa:Θ→EncBytes) (X Y:KeyRows P128):ℝ:=
 avg fun θ:Θ=>if Bt X Y (sampleEncrypt (aa θ)) then 1 else 0
theorem Rs {Θ:Type} [Fintype Θ] (aa:Θ→EncBytes) (X Y:KeyRows P128):
 0≤y9 aa X Y:=
 avg_nonneg fun θ=>by split_ifs<;>norm_num
open Classical in
theorem asz (α:Concrete.GF256) (ah:orderOf α=255)
 (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult) {Θ:Type} [Fintype Θ]
 [Nonempty Θ] (aa:Θ→EncBytes)
 (ab:Sd) (X Y:KeyRows P128) (M:Gamgee.CPA.Mat P128.n):
 (y8 α e aa).keyPairMaxFailProb (kgsMS ((ab,(X,Y)),M)).1
  (kgsMS ((ab,(X,Y)),M)).2≤y9 aa X Y:=by
 refine Finset.sup'_le _ _ fun m _=>?_
 unfold ExplicitCoinPKE.msgFailProb y9
 have ag:{r|(y8 α e aa).dec (kgsMS ((ab,(X,Y)),M)).2
  ((y8 α e aa).encDet (kgsMS ((ab,(X,Y)),M)).1 m r)≠some m}⊆
  {θ|Bt X Y (sampleEncrypt (aa θ))}:=
  fun θ h=>asw α ah e aa ab X Y M m θ h
 have af:(y8 α e aa).sampleCoins=ProbComp.uniform Θ:=rfl
 rw [af]
 refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
  (MeasureTheory.measure_mono ag)).trans ?_
 rw [Rt]
 rfl
open Classical in
theorem asv (α:Concrete.GF256) (ah:orderOf α=255)
 (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult) {Θ:Type} [Fintype Θ]
 [Nonempty Θ] (aa:Θ→EncBytes):
 ((y8 α e aa).keyGen.expect fun (pk,sk)=>
  ENNReal.ofReal ((y8 α e aa).keyPairMaxFailProb pk sk)).toReal≤
  avg fun X:KeyRows P128=>avg fun Y:KeyRows P128=>y9 aa X Y:=by
 have af:(y8 α e aa).keyGen=
  (ProbComp.uniform Sd>>=fun ab=>ProbComp.uniform (KeyRows P128)>>=fun X=>
   ProbComp.uniform (KeyRows P128)>>=fun Y=>ProbComp.uniform (Gamgee.CPA.Mat P128.n)>>=
    fun M=>pure (kgsMS ((ab,(X,Y)),M))):=rfl
 have ag:ProbComp.expect (ProbComp.uniform Sd) (fun _=>
  ProbComp.expect (ProbComp.uniform (KeyRows P128)) fun X=>
   ProbComp.expect (ProbComp.uniform (KeyRows P128)) fun Y=>
    ProbComp.expect (ProbComp.uniform (Gamgee.CPA.Mat P128.n)) fun _=>
     ENNReal.ofReal (y9 aa X Y))=
  ENNReal.ofReal (avg fun X:KeyRows P128=>avg fun Y:KeyRows P128=>y9 aa X Y):=by
  simp only [ProbComp.expect_const]
  rw [show (fun X:KeyRows P128=>ProbComp.expect (ProbComp.uniform (KeyRows P128))
   fun Y=>ENNReal.ofReal (y9 aa X Y))=
   fun X=>ENNReal.ofReal (avg fun Y=>y9 aa X Y) from
   funext fun X=>Hv _ (Rs aa X)]
  exact Hv _ fun X=>avg_nonneg (Rs aa X)
 rw [af]
 simp only [ProbComp.expect_bind,ProbComp.expect_pure]
 refine ENNReal.toReal_le_of_le_ofReal
  (avg_nonneg fun X=>avg_nonneg (Rs aa X)) ?_
 rw [←ag]
 exact ProbComp.expect_mono fun ab=>ProbComp.expect_mono fun X=>ProbComp.expect_mono fun Y=>
  ProbComp.expect_mono fun M=>ENNReal.ofReal_le_ofReal
   (asz α ah e aa ab X Y M)
open Classical in
theorem asq {Θ:Type} [Fintype Θ] [Nonempty Θ] (aa:Θ→EncBytes):
 (avg fun X:KeyRows P128=>avg fun Y:KeyRows P128=>y9 aa X Y)=
  pr ((unif Θ).bind fun θ=>DBad (aa θ)):=by
 unfold y9
 rw [show (fun X:KeyRows P128=>avg fun Y:KeyRows P128=>avg fun θ:Θ=>
  if Bt X Y (sampleEncrypt (aa θ)) then (1:ℝ) else 0)=
  fun X=>avg fun θ:Θ=>avg fun Y:KeyRows P128=>
   if Bt X Y (sampleEncrypt (aa θ)) then (1:ℝ) else 0 from
  funext fun X=>y7 _,y7]
 rw [pr_bind_unif]
 refine congrArg avg (funext fun θ=>?_)
 unfold DBad
 rw [pr_bind_unif]
 refine congrArg avg (funext fun X=>?_)
 rw [pr_bind_unif]
 refine congrArg avg (funext fun Y=>?_)
 rw [pr_pure]
 by_cases ab:Bt X Y (sampleEncrypt (aa θ))
 ·rw [if_pos ab,if_pos (by simpa [Bt] using ab)]
 ·rw [if_neg ab,if_neg (by simpa [Bt] using ab)]
def asy:KeyRows P128×KeyRows P128≃DFR.Key gamgee128 where
 toFun t i:=(suppEquiv P128.n P128.w (t.1 i),suppEquiv P128.n P128.w (t.2 i))
 invFun K:=(fun i=>(suppEquiv P128.n P128.w).symm (K i).1,
  fun i=>(suppEquiv P128.n P128.w).symm (K i).2)
 left_inv t:=by simp
 right_inv K:=by
  funext i
  exact Prod.ext ((suppEquiv P128.n P128.w).apply_symm_apply _)
   ((suppEquiv P128.n P128.w).apply_symm_apply _)
def asG:EncWords≃
 (Fin gamgee128.n1→Fin gamgee128.c→Words 128 gamgee128.wr×Words 128 gamgee128.wr) where
 toFun u k c:=(u.2 (blkCol (k,c)),u.1 (blkCol (k,c)))
 invFun f:=(fun j=>(f (blkCol.symm j).1 (blkCol.symm j).2).2,
  fun j=>(f (blkCol.symm j).1 (blkCol.symm j).2).1)
 left_inv u:=by simp
 right_inv f:=by funext k c;simp
def aa7:(KeyRows P128×KeyRows P128)×EncWords≃Gy gamgee128 128:=
 asy.prodCongr asG
theorem asE (p:(KeyRows P128×KeyRows P128)×EncWords):
 Gx 128 (by decide) (aa7 p)=toΩ (p.1,randW P128 128 p.2):=by
 refine Prod.ext rfl (funext fun k=>funext fun c=>Prod.ext ?_ ?_)
 ·exact ((suppEquiv P128.n P128.wr).apply_symm_apply _).symm
 ·exact ((suppEquiv P128.n P128.wr).apply_symm_apply _).symm
open Classical in
noncomputable def aa3:EncWords→PMF Bool:=
 fun u=>(unif (KeyRows P128)).bind fun X=>(unif (KeyRows P128)).bind fun Y=>
  PMF.pure (decide (DFR.BAD (P:=DFR.gamgee128) ((DFR.gamgee128.n1-16)/2)
   (Gamgee.CPA.toΩ ((X,Y),randW P128 128 u))))
theorem aso:DBad=fun b=>aa3 (parseWords b):=rfl
open Classical in
theorem asD:
 pr ((unif EncBytes).bind DBad)=
  prob (fun ω:Gy gamgee128 128=>
   BAD (P:=gamgee128) ((gamgee128.n1-16)/2) (Gx 128 (by decide) ω)):=by
 rw [aso,asF]
 unfold prob
 rw [←avg_equiv aa7]
 simp only [asE]
 rw [avg_prod,avg_prod]
 rw [show (fun X:KeyRows P128=>avg fun Y:KeyRows P128=>avg fun u:EncWords=>
  if BAD (P:=gamgee128) ((gamgee128.n1-16)/2) (toΩ ((X,Y),randW P128 128 u))
  then (1:ℝ) else 0)=
  fun X=>avg fun u:EncWords=>avg fun Y:KeyRows P128=>
  if BAD (P:=gamgee128) ((gamgee128.n1-16)/2) (toΩ ((X,Y),randW P128 128 u))
  then (1:ℝ) else 0 from funext fun X=>y7 _,y7]
 rw [pr_bind_unif]
 refine congrArg avg (funext fun u=>?_)
 unfold aa3
 rw [pr_bind_unif]
 refine congrArg avg (funext fun X=>?_)
 rw [pr_bind_unif]
 refine congrArg avg (funext fun Y=>?_)
 rw [pr_pure]
 by_cases aa:BAD (P:=gamgee128) ((gamgee128.n1-16)/2) (toΩ ((X,Y),randW P128 128 u))
  <;>simp [aa]
theorem Rr (α:Concrete.GF256) (af:orderOf α=255)
 (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult) {Θ:Type} [Fintype Θ]
 [Nonempty Θ] (aa:Θ→EncBytes):
 (y8 α e aa).DeltaCorrect
  (|pr ((unif Θ).bind fun θ=>DBad (aa θ))-pr ((unif EncBytes).bind DBad)| +
   (2:ℝ)^(-(1337:ℝ)/10)):=by
 unfold ExplicitCoinPKE.DeltaCorrect
 have ab:=asv α af e aa
 rw [asq] at ab
 have ag:=le_abs_self (pr ((unif Θ).bind fun θ=>DBad (aa θ))-
  pr ((unif EncBytes).bind DBad))
 have ah:pr ((unif EncBytes).bind DBad)≤(2:ℝ)^(-(1337:ℝ)/10):=by
  rw [asD]
  exact akO
 linarith
theorem aa4:asp:=
 fun α aa e xofBytes=>Rr α aa e xofBytes
end Gamgee.CCA
end
section
namespace Gamgee.Fam
open Gamgee.CPA (Params Code Rand KeyRows EncRows suppEquiv)
open Gamgee.DFR.Asym (GParams)
theorem boP (P:Params):Nonempty (EncRows P):=
 ⟨fun _=>Classical.choice (Gamgee.CPA.instNonemptyWr P)⟩
namespace FamSpec
variable (F:FamSpec)
instance instNonemptyEncRows:Nonempty (EncRows F.P):=boP F.P
end FamSpec
end Gamgee.Fam
end
section
namespace Gamgee.Fam
open Gamgee.CPA (Mat rowsV enc dec KeyRows Rand Ae Rx
 Rv)
open Gamgee.DFR.Asym (GFAIL glayout)
namespace FamSpec
variable (F:FamSpec)
def ii:Prop:=Function.Injective F.layout
noncomputable def afz (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (M:Mat F.P.n)
 (aa:Fin F.G.k→F.S) (ω:DFR.Ω F.G.toSpace):Fin F.G.k→F.S:=
 Decoding.decode ReedMuller.hadamardDecode
  (Concrete.concatOuterDec e α ((F.G.n1-F.G.k)/2) F.G.k F.G.n1)
  (fun b t=>decInputAt M (DFR.Xv ω) (DFR.Yv ω) (DFR.R1v ω) (DFR.R2v ω) (glayout F.G)
   (fun q=>(Concrete.concatEnc e α ((F.G.n1-F.G.k)/2) F.G.k F.G.n1 aa q.1:
    ReedMuller.Pos F.G.m F.G.mult→ZMod 2) q.2) (b,t))
def Uy (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (M:Mat F.P.n) (aa:F.Msg)
 (ω:DFR.Ω F.G.toSpace):Prop:=
 (fun i=>F.unembed (F.afz α e M (fun j=>F.embed (aa j)) ω i))≠aa
def blU:Prop:=
 ∀(α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (M:Mat F.P.n) (t:F.Sample)
  (aa:F.Msg),
  dec (F.code α e) (rowsV t.1.2)
   (enc (F.code α e) t.2 (M,Gamgee.S M (rowsV t.1.1) (rowsV t.1.2)) aa)≠some aa↔
   F.Uy α e M aa (F.toΩ t)
theorem bme (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (M:Mat F.P.n)
 (aa:F.Msg) (ω:DFR.Ω F.G.toSpace) (h:F.Uy α e M aa ω):
 GFAIL F.G α e M (fun j=>F.embed (aa j)) ω:=by
 intro ab
 have af:F.afz α e M (fun j=>F.embed (aa j)) ω=fun j=>F.embed (aa j):=ab
 apply h
 funext i
 rw [af]
 exact F.unembed_embed (aa i)
theorem bmi (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (M:Mat F.P.n)
 (t:F.Sample) (aa:F.Msg) (q:F.Pos):
 Gamgee.CPA.noisy (F.code α e) (rowsV t.1.2)
  (enc (F.code α e) t.2 (M,Gamgee.S M (rowsV t.1.1) (rowsV t.1.2)) aa) q=
  decInputAt M (DFR.Xv (F.toΩ t)) (DFR.Yv (F.toΩ t)) (DFR.R1v (F.toΩ t)) (DFR.R2v (F.toΩ t))
   (glayout F.G)
   (fun q=>(Concrete.concatEnc e α ((F.G.n1-F.G.k)/2) F.G.k F.G.n1
    (fun j=>F.embed (aa j)) q.1:ReedMuller.Pos F.G.m F.G.mult→ZMod 2) q.2) q:=by
 have ag:DFR.Xv (F.toΩ t)=rowsV t.1.1:=funext fun i=>Ae (t.1.1 i)
 have ah:DFR.Yv (F.toΩ t)=rowsV t.1.2:=funext fun i=>Ae (t.1.2 i)
 have ab:DFR.R1v (F.toΩ t)=fun j=>rowsV t.2.1 (F.blkCol j):=
  funext fun j=>Ae (t.2.1 (F.blkCol j))
 have af:DFR.R2v (F.toΩ t)=fun j=>rowsV t.2.2 (F.blkCol j):=
  funext fun j=>Ae (t.2.2 (F.blkCol j))
 rw [Rx,ag,ah,ab,af,Rv]
 rfl
theorem bmb:F.blU:=by
 intro α e M t ab
 unfold dec Uy
 rw [ne_eq,Option.some_inj,ne_eq]
 have h:(fun k aa=>Gamgee.CPA.noisy (F.code α e) (rowsV t.1.2)
  (enc (F.code α e) t.2 (M,Gamgee.S M (rowsV t.1.1) (rowsV t.1.2)) ab) (k,aa))=
  fun b aa=>decInputAt M (DFR.Xv (F.toΩ t)) (DFR.Yv (F.toΩ t)) (DFR.R1v (F.toΩ t))
   (DFR.R2v (F.toΩ t)) (glayout F.G)
   (fun q=>(Concrete.concatEnc e α ((F.G.n1-F.G.k)/2) F.G.k F.G.n1
    (fun j=>F.embed (ab j)) q.1:ReedMuller.Pos F.G.m F.G.mult→ZMod 2) q.2) (b,aa):=
  funext fun k=>funext fun aa=>F.bmi α e M t ab (k,aa)
 exact Iff.of_eq (congrArg (fun y=> ¬(fun i=>F.unembed (Decoding.decode
  ReedMuller.hadamardDecode (Concrete.concatOuterDec e α ((F.G.n1-F.G.k)/2) F.G.k F.G.n1)
  y i))=ab) h)
theorem bmc (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (M:Mat F.P.n)
 (t:F.Sample) (aa:F.Msg)
 (h:dec (F.code α e) (rowsV t.1.2)
  (enc (F.code α e) t.2 (M,Gamgee.S M (rowsV t.1.1) (rowsV t.1.2)) aa)≠some aa):
 GFAIL F.G α e M (fun j=>F.embed (aa j)) (F.toΩ t):=
 F.bme α e M aa _ ((F.bmb α e M t aa).1 h)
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
variable (F:FamSpec)
end FamSpec
namespace CoinSpec
variable {F:FamSpec}
theorem AE (D:F.EncBytes→PMF Bool):F.byteCoins.adv D=0:=by
 unfold adv
 simp
end CoinSpec
end Gamgee.Fam
end
section
open Finset
open scoped ENNReal
namespace Gamgee.Fam
open Cslib Cslib.Crypto.Protocols
open Gamgee.CPA (KeyRows Rand suppEquiv rowsV)
open Gamgee.DFR (avg prob avg_equiv avg_prod avg_nonneg avg_mono Key Blk)
open Gamgee.DFR.Asym (GParams GBAD famParams famBound famBound_nonneg Ah
 RL RJ)
open Gamgee.CCA (y7 Hv Rt)
open Gamgee.FO (kgsMS)
def blQ (r:ℕ):Prop:=
 ∀F:FamSpec,F.G=famParams r→
  ∀(α:F.S),α≠0→(∀i j:ℕ,i<F.G.n1→j<F.G.n1→α^i=α^j→i=j)→
  ∀(e:F.S≃ReedMuller.code F.G.m F.G.mult) (xofBytes:F.Th→F.EncBytes),
   (F.pke α e xofBytes).DeltaCorrect (famBound r)
def blR (r:ℕ):Prop:=
 ∀F:FamSpec,F.G=famParams r→
  ∀(α:F.S),α≠0→(∀i j:ℕ,i<F.G.n1→j<F.G.n1→α^i=α^j→i=j)→
  ∀(e:F.S≃ReedMuller.code F.G.m F.G.mult) (C:CoinSpec F),
   (F.pkeC C α e).DeltaCorrect (famBound r)
namespace FamSpec
variable (F:FamSpec)
def bmg:KeyRows F.P×KeyRows F.P≃Key F.G.toSpace where
 toFun t i:=(suppEquiv F.P.n F.P.w (t.1 i),suppEquiv F.P.n F.P.w (t.2 i))
 invFun K:=(fun i=>(suppEquiv F.P.n F.P.w).symm (K i).1,
  fun i=>(suppEquiv F.P.n F.P.w).symm (K i).2)
 left_inv t:=by simp
 right_inv K:=by
  funext i
  exact Prod.ext ((suppEquiv F.P.n F.P.w).apply_symm_apply _)
   ((suppEquiv F.P.n F.P.w).apply_symm_apply _)
def blY (R:Rand F.P):Fin F.G.n1→Blk F.G.toSpace:=
 fun k c=>(suppEquiv F.P.n F.P.wr (R.2 (F.blkCol (k,c))),
  suppEquiv F.P.n F.P.wr (R.1 (F.blkCol (k,c))))
def yr (X Y:KeyRows F.P) (R:Rand F.P):Prop:=
 GBAD F.G ((F.G.n1-F.G.k)/2) (F.toΩ ((X,Y),R))
theorem bmf {α:F.S} (ah:α≠0)
 (ab: ∀i j:ℕ,i<F.G.n1→j<F.G.n1→α^i=α^j→i=j) (af:F.G.k≤F.G.n1)
 (ag:F.G.n1=2*((F.G.n1-F.G.k)/2)+F.G.k)
 (e:F.S≃ReedMuller.code F.G.m F.G.mult) (C:CoinSpec F)
 (aa:F.Sd) (X Y:KeyRows F.P) (M:Gamgee.CPA.Mat F.P.n) (m:F.Msg) (θ:C.R)
 (h:(F.pkeC C α e).dec (kgsMS ((aa,(X,Y)),M)).2
  ((F.pkeC C α e).encDet (kgsMS ((aa,(X,Y)),M)).1 m θ)≠some m):
 F.yr X Y (F.sampEnc (C.toBytes θ)):=
 Ah F.G ah ab af ag e M _ _
  (F.bmc α e M ((X,Y),F.sampEnc (C.toBytes θ)) m h)
open Classical in
noncomputable def yt (C:CoinSpec F) (X Y:KeyRows F.P):ℝ:=
 avg fun θ:C.R=>if F.yr X Y (F.sampEnc (C.toBytes θ)) then 1 else 0
theorem UD (C:CoinSpec F) (X Y:KeyRows F.P):0≤F.yt C X Y:=
 avg_nonneg fun θ=>by split_ifs<;>norm_num
open Classical in
theorem bmh {α:F.S} (aj:α≠0)
 (af: ∀i j:ℕ,i<F.G.n1→j<F.G.n1→α^i=α^j→i=j) (ag:F.G.k≤F.G.n1)
 (ah:F.G.n1=2*((F.G.n1-F.G.k)/2)+F.G.k)
 (e:F.S≃ReedMuller.code F.G.m F.G.mult) (C:CoinSpec F)
 (aa:F.Sd) (X Y:KeyRows F.P) (M:Gamgee.CPA.Mat F.P.n):
 (F.pkeC C α e).keyPairMaxFailProb (kgsMS ((aa,(X,Y)),M)).1
  (kgsMS ((aa,(X,Y)),M)).2≤F.yt C X Y:=by
 refine Finset.sup'_le _ _ fun m _=>?_
 unfold ExplicitCoinPKE.msgFailProb yt
 have ai:{r|(F.pkeC C α e).dec (kgsMS ((aa,(X,Y)),M)).2
  ((F.pkeC C α e).encDet (kgsMS ((aa,(X,Y)),M)).1 m r)≠some m}⊆
  {θ|F.yr X Y (F.sampEnc (C.toBytes θ))}:=
  fun θ h=>F.bmf aj af ag ah e C aa X Y M m θ h
 have ab:(F.pkeC C α e).sampleCoins=ProbComp.uniform C.R:=rfl
 rw [ab]
 refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
  (MeasureTheory.measure_mono ai)).trans ?_
 rw [Rt]
 rfl
open Classical in
theorem afy {α:F.S} (aj:α≠0)
 (ab: ∀i j:ℕ,i<F.G.n1→j<F.G.n1→α^i=α^j→i=j) (af:F.G.k≤F.G.n1)
 (ah:F.G.n1=2*((F.G.n1-F.G.k)/2)+F.G.k)
 (e:F.S≃ReedMuller.code F.G.m F.G.mult) (C:CoinSpec F):
 ((F.pkeC C α e).keyGen.expect fun (pk,sk)=>
  ENNReal.ofReal ((F.pkeC C α e).keyPairMaxFailProb pk sk)).toReal≤
  avg fun X:KeyRows F.P=>avg fun Y:KeyRows F.P=>F.yt C X Y:=by
 have ag:(F.pkeC C α e).keyGen=
  (ProbComp.uniform F.Sd>>=fun aa=>ProbComp.uniform (KeyRows F.P)>>=fun X=>
   ProbComp.uniform (KeyRows F.P)>>=fun Y=>ProbComp.uniform (Gamgee.CPA.Mat F.P.n)>>=
    fun M=>pure (kgsMS ((aa,(X,Y)),M))):=rfl
 have ai:ProbComp.expect (ProbComp.uniform F.Sd) (fun _=>
  ProbComp.expect (ProbComp.uniform (KeyRows F.P)) fun X=>
   ProbComp.expect (ProbComp.uniform (KeyRows F.P)) fun Y=>
    ProbComp.expect (ProbComp.uniform (Gamgee.CPA.Mat F.P.n)) fun _=>
     ENNReal.ofReal (F.yt C X Y))=
  ENNReal.ofReal (avg fun X:KeyRows F.P=>avg fun Y:KeyRows F.P=>
   F.yt C X Y):=by
  simp only [ProbComp.expect_const]
  rw [show (fun X:KeyRows F.P=>ProbComp.expect (ProbComp.uniform (KeyRows F.P))
   fun Y=>ENNReal.ofReal (F.yt C X Y))=
   fun X=>ENNReal.ofReal (avg fun Y=>F.yt C X Y) from
   funext fun X=>Hv _ (F.UD C X)]
  exact Hv _ fun X=>avg_nonneg (F.UD C X)
 rw [ag]
 simp only [ProbComp.expect_bind,ProbComp.expect_pure]
 refine ENNReal.toReal_le_of_le_ofReal
  (avg_nonneg fun X=>avg_nonneg (F.UD C X)) ?_
 rw [←ai]
 exact ProbComp.expect_mono fun aa=>ProbComp.expect_mono fun X=>ProbComp.expect_mono fun Y=>
  ProbComp.expect_mono fun M=>ENNReal.ofReal_le_ofReal
   (F.bmh aj ab af ah e C aa X Y M)
open Classical in
theorem blW (R:Rand F.P):
 (avg fun X:KeyRows F.P=>avg fun Y:KeyRows F.P=>
  if F.yr X Y R then (1:ℝ) else 0)=
  prob (fun K:Key F.G.toSpace=>GBAD F.G ((F.G.n1-F.G.k)/2) (K,F.blY R)):=by
 unfold prob
 rw [←avg_equiv F.bmg,avg_prod]
 rfl
open Classical in
theorem bmd (δ:ℝ) (ai:0≤δ) (af:F.G.k≤F.G.n1)
 (ag:F.G.n1=2*((F.G.n1-F.G.k)/2)+F.G.k)
 (aa: ∀β:Fin F.G.n1→Blk F.G.toSpace,
  prob (fun K:Key F.G.toSpace=>GBAD F.G ((F.G.n1-F.G.k)/2) (K,β))≤δ)
 {α:F.S} (ah:α≠0)
 (ab: ∀i j:ℕ,i<F.G.n1→j<F.G.n1→α^i=α^j→i=j)
 (e:F.S≃ReedMuller.code F.G.m F.G.mult) (C:CoinSpec F):
 (F.pkeC C α e).DeltaCorrect δ:=by
 unfold ExplicitCoinPKE.DeltaCorrect
 refine (F.afy ah ab af ag e C).trans ?_
 unfold yt
 rw [show (fun X:KeyRows F.P=>avg fun Y:KeyRows F.P=>avg fun θ:C.R=>
  if F.yr X Y (F.sampEnc (C.toBytes θ)) then (1:ℝ) else 0)=
  fun X=>avg fun θ:C.R=>avg fun Y:KeyRows F.P=>
   if F.yr X Y (F.sampEnc (C.toBytes θ)) then (1:ℝ) else 0 from
  funext fun X=>y7 _,y7]
 refine RJ ai fun θ=>?_
 rw [F.blW]
 exact aa _
end FamSpec
theorem agx (r:ℕ) (ah:2≤r):blR r:=by
 intro F hG α ai ab e C
 have aj: ∀G:GParams,G=famParams r→ ∀β:Fin G.n1→Blk G.toSpace,
  prob (fun K:Key G.toSpace=>GBAD G ((G.n1-G.k)/2) (K,β))≤famBound r:=by
  intro G aa
  subst aa
  exact RL r ah
 have af:F.G.k≤F.G.n1:=by
  rw [hG]
  show 16*r≤30*r
  omega
 have ag:F.G.n1=2*((F.G.n1-F.G.k)/2)+F.G.k:=by
  rw [hG]
  show 30*r=2*((30*r-16*r)/2)+16*r
  omega
 exact F.bmd (famBound r) (famBound_nonneg r) af ag (aj F.G hG) ai ab e C
theorem U0 (r:ℕ) (ab:2≤r):blQ r:=
 fun F hG α af aa e xofBytes=>agx r ab F hG α af aa e (F.seedCoins xofBytes)
end Gamgee.Fam
end
section
namespace Gamgee.Fam
open Gamgee.CPA (Params Rand pr Bu randd)
open Gamgee.DFR.Asym (GParams)
open Gamgee.HQCRelation (unif)
open Gamgee.Sampler (Words randW)
theorem agV (L:ℕ):Function.Injective (leW L):=by
 intro f g h
 rw [leW,leW,Fin.mk.injEq] at h
 have af:=Nat.ofDigits_inj_of_len_eq (b:=256) (by norm_num) (by simp)
  (by
   intro x aa
   rw [List.mem_ofFn] at aa
   obtain ⟨l,rfl⟩:=aa
   exact (f l).2)
  (by
   intro x aa
   rw [List.mem_ofFn] at aa
   obtain ⟨l,rfl⟩:=aa
   exact (g l).2) h
 have ab:=List.ofFn_injective af
 funext l
 exact Fin.ext (congrFun ab l)
theorem bnG (P:Params) (L:ℕ) (p:Fin (2*P.b*P.wr*L)):
 ∃s j i l,byteIdxW P L s j i l=p:=by
 have ab:=p.2
 have af:0<L:=Nat.pos_of_ne_zero fun aa=>
  Nat.not_lt_zero _ (lt_of_lt_of_eq ab (by rw [aa,mul_zero]))
 have ag:0<P.wr:=Nat.pos_of_ne_zero fun aa=>
  Nat.not_lt_zero _ (lt_of_lt_of_eq ab (by rw [aa,mul_zero,zero_mul]))
 have hq:p.val/L/P.wr<2*P.b:=by
  rw [Nat.div_div_eq_div_mul]
  exact Nat.div_lt_of_lt_mul (by rw [mul_comm L P.wr,←mul_assoc];linarith [ab])
 refine ⟨⟨p.val/L/P.wr%2,Nat.mod_lt _ (by norm_num)⟩,
  ⟨p.val/L/P.wr/2,by omega⟩,
  ⟨p.val/L%P.wr,Nat.mod_lt _ ag⟩,⟨p.val%L,Nat.mod_lt _ af⟩,?_⟩
 apply Fin.ext
 show ((2*(p.val/L/P.wr/2)+p.val/L/P.wr%2)*P.wr+p.val/L%P.wr)*L+
  p.val%L=p.val
 rw [Nat.div_add_mod (p.val/L/P.wr) 2,Nat.div_add_mod' (p.val/L) P.wr,
  Nat.div_add_mod' p.val L]
theorem boS (P:Params) (L:ℕ):Function.Injective (parseW P L):=by
 intro b aa h
 have af: ∀j i,leW L (fun l=>b (byteIdxW P L 1 j i l))=
  leW L (fun l=>aa (byteIdxW P L 1 j i l)):=
  fun j i=>congrFun (congrFun (congrArg Prod.fst h) j) i
 have ab: ∀j i,leW L (fun l=>b (byteIdxW P L 0 j i l))=
  leW L (fun l=>aa (byteIdxW P L 0 j i l)):=
  fun j i=>congrFun (congrFun (congrArg Prod.snd h) j) i
 funext p
 obtain ⟨s,j,i,l,rfl⟩:=bnG P L p
 match s with
 |⟨0,_⟩=>exact congrFun (agV L (ab j i)) l
 |⟨1,_⟩=>exact congrFun (agV L (af j i)) l
theorem agn (P:Params) (L:ℕ):
 Fintype.card (BytesW P L)=2^(8*(2*P.b*P.wr*L)):=by
 rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
  show (256:ℕ)=2^8 by norm_num,←pow_mul]
theorem ago (P:Params) (L:ℕ):
 Fintype.card (WordsW P L)=2^(8*(2*P.b*P.wr*L)):=by
 simp only [WordsW,Words,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
 rw [←pow_mul,←pow_mul,←pow_add]
 congr 1
 ring
theorem boR (P:Params) (L:ℕ):Function.Bijective (parseW P L):=
 (Fintype.bijective_iff_injective_and_card _).2
  ⟨boS P L,(agn P L).trans (ago P L).symm⟩
noncomputable def U9 (P:Params) (L:ℕ):BytesW P L≃WordsW P L:=
 Equiv.ofBijective _ (boR P L)
theorem bpo (P:Params) (L:ℕ) (D:Rand P→Bool):
 |pr ((unif (BytesW P L)).bind fun b=>PMF.pure (D (sampleEncW P L b)))-
  pr ((randd P).bind fun r=>PMF.pure (D r))| ≤Gamgee.Sampler.U P.n P.wr (8*L)^(2*P.b)-1:=by
 have h:(unif (BytesW P L)).bind (fun b=>PMF.pure (D (sampleEncW P L b)))=
  (unif (WordsW P L)).bind fun u=>PMF.pure (D (randW P (8*L) u)):=
  Bu (U9 P L) (fun u=>PMF.pure (D (randW P (8*L) u)))
 rw [h]
 exact Gamgee.Sampler.akR P (8*L) D
theorem boO {G aa:GParams} (hG:G=aa) (ah:G.w≤G.n) (aj:G.wr≤G.n)
 (ai:aa.w≤aa.n) (ak:aa.wr≤aa.n) (S:Type) [Field S] [Fintype S] [DecidableEq S] [CharP S 2]
 (MsgSym:Type) [Fintype MsgSym] [DecidableEq MsgSym] (embed:MsgSym→S)
 (unembed:S→MsgSym) (h: ∀x,unembed (embed x)=x) (af ag ab L:ℕ):
 mkSpec G ah aj S MsgSym embed unembed h af ag ab L=
  mkSpec aa ai ak S MsgSym embed unembed h af ag ab L:=by
 subst hG;rfl
theorem U3 (G:GParams) (aa:G.w≤G.n) (ab:G.wr≤G.n) (S:Type) [Field S]
 [Fintype S] [DecidableEq S] [CharP S 2] (MsgSym:Type) [Fintype MsgSym] [DecidableEq MsgSym]
 (embed:MsgSym→S) (unembed:S→MsgSym) (h: ∀x,unembed (embed x)=x)
 (ag ah af L:ℕ):
 (mkSpec G aa ab S MsgSym embed unembed h ag ah af L).EncClose
  (Gamgee.Sampler.U G.n G.wr (8*L)^(2*(G.n1*G.c))-1):=
 fun D=>bpo ⟨G.n,G.w,G.wr,G.a,G.n1*G.c,aa,ab⟩ L D
end Gamgee.Fam
end
section
namespace Gamgee.Fam
open Gamgee.CPA (Params)
open Gamgee.DFR.Asym (GParams famParams famParams_w_le)
theorem boT (C E:ℕ) (af:C≤2^(4+E)):
 ∀r:ℕ,1≤r→C*r^4≤2^(4*r+E):=by
 intro r aa
 induction r,aa using Nat.le_induction with
 |base=>simpa using af
 |succ r aa ag=>
  have ab:(r+1)^4≤16*r^4:=by
   have:(r+1)^4≤(2*r)^4:=Nat.pow_le_pow_left (by omega) 4
   calc (r+1)^4≤(2*r)^4:=this
    _=16*r^4:=by ring
  calc C*(r+1)^4≤C*(16*r^4):=Nat.mul_le_mul_left _ ab
   _=16*(C*r^4):=by ring
   _≤16*2^(4*r+E):=Nat.mul_le_mul_left _ ag
   _=2^(4*r+E)*2^4:=by ring
   _=2^(4*(r+1)+E):=by rw [←pow_add];congr 1;ring
theorem af_ (n w t r C E:ℕ) (an:1≤r) (ao:E≤64) (ah:C≤2^(4+E))
 (ai:2*w*t*n≤C*r^4):
 Gamgee.Sampler.U n w (famWidth r)^t-1≤1/2^(60*r+(64-E)):=by
 have aj:=boT C E ah r an
 have aa:2*w*t*n≤2^(4*r+E):=ai.trans aj
 have af:2^(4*r+E)*2^(60*r+(64-E))=2^famWidth r:=by
  rw [←pow_add];congr 1;unfold famWidth;omega
 have al:2*w*t*n≤2^famWidth r:=
  aa.trans (by rw [←af];exact Nat.le_mul_of_pos_right _ (by positivity))
 refine (Gamgee.Sampler.O_ n w (famWidth r) t al).trans ?_
 have ag:(0:ℝ)<2^(60*r+(64-E)):=by positivity
 rw [div_le_div_iff₀ (by positivity) ag,one_mul]
 have ab:((2*w*t*n:ℕ):ℝ)≤((2^(4*r+E):ℕ):ℝ):=by exact_mod_cast aa
 have ak:((2:ℝ)^(4*r+E))*2^(60*r+(64-E))=2^famWidth r:=by
  exact_mod_cast af
 push_cast at ab
 rw [←ak]
 exact mul_le_mul_of_nonneg_right ab ag.le
theorem NV (r:ℕ) (aa:1≤r):
    Gamgee.Sampler.U (famParams r).n (famParams r).wr (famWidth r)^
      (2*((famParams r).n1*(famParams r).c))-1≤1/2^(60*r+38):=
  af_ _ _ _ r 586967040 26 aa (by norm_num) (by norm_num)
    (by show 2*(66*r)*(2*(30*r*3))*(24704*r^2)≤586967040*r^4
        ring_nf;exact le_refl _)
def IW (r:ℕ):Params:=
 ⟨(famParams r).n,(famParams r).w,(famParams r).wr,(famParams r).a,
  (famParams r).n1*(famParams r).c,famParams_w_le r,famParams_w_le r⟩
theorem DL (F:FamSpec) (r:ℕ) (hG:F.G=famParams r):F.P=IW r:=by
 obtain ⟨G,aa,ab,_⟩:=F
 dsimp only at hG
 subst hG
 rfl
theorem bpU (r : ℕ) (ag : 1 ≤ r) : 2 ^ Nat.clog 2 r ≤ 2 * r := by
  rcases Nat.lt_or_ge r 2 with h | h
  · interval_cases r; simp
  · have af := Nat.pow_pred_clog_lt_self 2 (show 1 < r by omega)
    have aa : 1 ≤ Nat.clog 2 r := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))
    have ab : Nat.clog 2 r = (Nat.clog 2 r).pred + 1 := (Nat.succ_pred_eq_of_pos aa).symm
    calc 2 ^ Nat.clog 2 r = 2 * 2 ^ (Nat.clog 2 r).pred := by
          conv_lhs => rw [ab]
          rw [pow_succ]; ring
      _ ≤ 2 * r := by omega
theorem agI (r:ℕ) (aa:1≤r):(famParams r).a≤512*r:=by
 have h:=bpU r aa
 show (2^(7+Nat.clog 2 r+1)+2)/3≤512*r
 have:2^(7+Nat.clog 2 r+1)=256*2^Nat.clog 2 r:=by
  rw [show 7+Nat.clog 2 r+1=8+Nat.clog 2 r by ring,pow_add];norm_num
 rw [this]
 omega
theorem bnT (r:ℕ) (aa:1≤r):Gamgee.Join.etaC (IW r) (famWidth r)≤
 1/2^(60*r+38):=by
 unfold Gamgee.Join.etaC
 exact NV r aa
theorem bnU (r:ℕ) (aa:1≤r):Gamgee.Join.etaK (IW r) (famWidth r)≤
 1/2^(60*r+35):=by
 unfold Gamgee.Join.etaK
 have aj:=agI r aa
 have ai:Gamgee.Sampler.U (famParams r).n (famParams r).w (famWidth r)^
  (2*(famParams r).a)-1≤1/2^(60*r+36):=
  af_ _ _ _ r 3339190272 28 aa (by norm_num) (by norm_num) (by
   show 2*(66*r)*(2*(famParams r).a)*(24704*r^2)≤3339190272*r^4
   have:2*(66*r)*(2*(famParams r).a)*(24704*r^2)=
    6521856*r^3*(famParams r).a:=by ring
   rw [this]
   calc 6521856*r^3*(famParams r).a≤6521856*r^3*(512*r):=
    Nat.mul_le_mul_left _ aj
    _=3339190272*r^4:=by ring)
 have ah:=NV r aa
 have ab:(1:ℝ)/2^(60*r+36)+1/2^(60*r+38)≤1/2^(60*r+35):=by
  have ht:(0:ℝ)<2^(60*r+35):=by positivity
  have af:(2:ℝ)^(60*r+36)=2^(60*r+35)*2:=by
   rw [show 60*r+36=(60*r+35)+1 by ring,pow_succ]
  have ag:(2:ℝ)^(60*r+38)=2^(60*r+35)*8:=by
   rw [show 60*r+38=(60*r+35)+3 by ring,pow_add];norm_num
  rw [af,ag]
  generalize (2:ℝ)^(60*r+35)=t at ht⊢
  rw [div_add_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) ht]
  nlinarith [ht]
 exact (add_le_add ai ah).trans ab
end Gamgee.Fam
end
section
namespace Gamgee.Fam
open Gamgee.CPA (P128 Pos128 Msg128 layout128 code128 KeyRows)
open Gamgee.DFR (gamgee128)
open Gamgee.DFR.Asym (GParams toG famParams RN famParams_w_le Lb
 famBound atw)
theorem F6:
 specE 1 Concrete.GF256 Concrete.GF256 id id (fun _=>rfl)=spec128:=
 boO RN _ _ _ _ Concrete.GF256 Concrete.GF256 id id (fun _=>rfl) 256 256 128 16
theorem spec128_layoutInj:spec128.ii:=Gamgee.CPA.K8
theorem I5 (r:ℕ) (aa:1≤r) (S:Type) [Field S] [Fintype S] [DecidableEq S] [CharP S 2]
 (MsgSym:Type) [Fintype MsgSym] [DecidableEq MsgSym] (embed:MsgSym→S)
 (unembed:S→MsgSym) (h: ∀x,unembed (embed x)=x):
 (specE r S MsgSym embed unembed h).EncClose (1/2^(60*r+38)):=fun D=>
 (U3 (famParams r) (famParams_w_le r) (famParams_w_le r) S MsgSym embed unembed h
  (256*r) (256*r) (128*r) (8*(r+1)) D).trans (NV r aa)
end Gamgee.Fam
end
section
open scoped ENNReal
namespace Gamgee.Fam
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM rejectionCost JointBounded
 RejectionBounded)
open Gamgee.CPA (KeyRows Rand Mat Vec pr)
open Gamgee.FO (Word PKms kgsMS encMS)
open Gamgee.HQCRelation (unif)
open Gamgee.CCA (onFst onSnd)
namespace FamSpec
variable (F:FamSpec)
section
variable (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (xofBytes:F.Th→F.EncBytes)
 (hek:F.PKs→F.Sd)
noncomputable def DI (A:F.SeededAdversary):PMF Bool:=
 (unif F.KeyMat).bind (F.gameSeededGameWith α e xofBytes hek A)
end
section
variable (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (xofBytes:F.Th→F.EncBytes)
 (hek:F.PKs→F.Sd)
end
end FamSpec
def spec128AdvEquiv:spec128.SeededAdversary≃CCA.SeededAdversary where
 toFun A:=⟨A.Coins,A.coins,A.run⟩
 invFun A:=⟨A.Coins,A.coins,A.run⟩
 left_inv _:=rfl
 right_inv _:=rfl
theorem bpx:spec128.gameJointCost=CCA.seededJointCost:=by
 funext q;cases q<;>rfl
theorem bpD:spec128.gameRejectionCost=CCA.seededRejectionCost:=by
 funext q;cases q<;>rfl
theorem bpE:spec128.gameRowCost=CCA.seededRowCost:=by
 funext q;cases q<;>rfl
theorem spec128_jointBounded (A:spec128.SeededAdversary) (ω:A.Coins) (q:ℕ):
 spec128.gameJointBounded (A.run ω) q↔CCA.JointBoundedS ((spec128AdvEquiv A).run ω) q:=by
 unfold FamSpec.gameJointBounded CCA.JointBoundedS
 rw [bpx]
 rfl
theorem spec128_rejectionBounded (A:spec128.SeededAdversary) (ω:A.Coins) (q:ℕ):
 spec128.gameRejectionBounded (A.run ω) q↔
  CCA.RejectionBoundedS ((spec128AdvEquiv A).run ω) q:=by
 unfold FamSpec.gameRejectionBounded CCA.RejectionBoundedS
 rw [bpD]
 rfl
theorem spec128_rowBounded (A:spec128.SeededAdversary) (ω:A.Coins) (q:ℕ):
 spec128.gameRowBounded (A.run ω) q↔CCA.RowBoundedS ((spec128AdvEquiv A).run ω) q:=by
 unfold FamSpec.gameRowBounded CCA.RowBoundedS
 rw [bpE]
 rfl
set_option linter.auxLemma false in
theorem ahB:spec128.gameLazyRow=CCA.lazyRow:=by
 funext s
 unfold FamSpec.gameLazyRow CCA.lazyRow
 delta FamSpec.gameLazyRow.match_1 CCA.lazyRow.match_1
 rfl
set_option linter.auxLemma false in
theorem bpy:spec128.gameProgRow=CCA.progRow:=by
 funext qRow T seedEk M s L
 unfold FamSpec.gameProgRow CCA.progRow
 delta FamSpec.gameLazyRow.match_1 CCA.lazyRow.match_1
 rfl
section
variable (α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult)
 (xofBytes:CCA.Sd→CCA.EncBytes) (hek:CCA.PKs→CCA.Sd)
theorem bpG:
 spec128.gameSeededHandler α e xofBytes hek=CCA.seededHandler α e xofBytes hek:=by
 funext pk sk σ aa
 unfold FamSpec.gameSeededHandler CCA.seededHandler
 rw [ahB]
 rfl
theorem bpH (A:spec128.SeededAdversary) (ω:A.Coins) (x:CCA.KeyMat)
 (b:Bool):
 spec128.seededRun α e xofBytes hek A ω x b=
  CCA.seededRun α e xofBytes hek (spec128AdvEquiv A) ω x b:=by
 unfold FamSpec.seededRun CCA.seededRun
 rw [ahB,bpG]
 rfl
theorem Vq (A:spec128.SeededAdversary):
 spec128.gameSeededGameWith α e xofBytes hek A=
  CCA.seededGameWith α e xofBytes hek (spec128AdvEquiv A):=by
 funext x
 unfold FamSpec.gameSeededGameWith CCA.seededGameWith
 have h: ∀ω b,spec128.seededRun α e xofBytes hek A ω x b=
  CCA.seededRun α e xofBytes hek (spec128AdvEquiv A) ω x b:=
  fun ω b=>bpH α e xofBytes hek A ω x b
 simp only [h]
 rfl
theorem bpF (aa:CCA.Sd→CCA.KeyMat) (A:spec128.SeededAdversary):
 spec128.seededGuessGame α e xofBytes hek aa A=
  CCA.seededGuessGame α e xofBytes hek aa (spec128AdvEquiv A):=by
 unfold FamSpec.seededGuessGame CCA.seededGuessGame
 rw [Vq]
 rfl
theorem spec128_seededIdealGuessGame (A:spec128.SeededAdversary):
 spec128.DI α e xofBytes hek A=
  CCA.aa8 α e xofBytes hek (spec128AdvEquiv A):=by
 unfold FamSpec.DI CCA.aa8
 rw [Vq]
 rfl
theorem spec128_Prog (qRow:ℕ) (A:spec128.SeededAdversary):
 spec128.Prog qRow A=CCA.Prog qRow (spec128AdvEquiv A):=by
 unfold FamSpec.Prog CCA.Prog
 rw [bpy]
 rfl
theorem ahA (qRow:ℕ) (A:spec128.SeededAdversary):
 spec128.cpaB α e xofBytes hek qRow A=CCA.cpaB α e xofBytes hek qRow (spec128AdvEquiv A):=by
 unfold FamSpec.cpaB CCA.cpaB
 rw [spec128_Prog]
 rfl
theorem bpv (qRow:ℕ) (A:spec128.SeededAdversary):
 spec128.DCpa α e xofBytes hek qRow A=CCA.DCpa α e xofBytes hek qRow (spec128AdvEquiv A):=by
 unfold FamSpec.DCpa CCA.DCpa
 rw [ahA]
 rfl
end
end Gamgee.Fam
end
section
open scoped ENNReal
namespace Gamgee.Fam
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM JointBounded
 RejectionBounded)
open Gamgee.CPA (KeyRows Rand Mat Vec pr advK1 advC1 BKH BK BCH BC)
open Gamgee.FO (SP DE)
open Gamgee.DFR.Asym (famParams famBound)
namespace FamSpec
variable (F:FamSpec)
def Ux:Prop:=
 ∀(α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (xofBytes:F.Th→F.EncBytes)
  (hek:F.PKs→F.Sd) (A:F.SeededAdversary) (qRow:ℕ),
  (∀ω,F.gameRowBounded (A.run ω) qRow)→
  F.DI α e xofBytes hek A=
   (F.kem α e xofBytes hek).Co (F.Prog qRow A)
def Uv:Prop:=
 ∀(A:F.SeededAdversary) (qRow aa:ℕ),(∀ω,F.gameJointBounded (A.run ω) aa)→
  ∀ω,JointBounded ((F.Prog qRow A).run ω) aa
def Uw:Prop:=
 ∀(A:F.SeededAdversary) (qRow aa:ℕ),(∀ω,F.gameRejectionBounded (A.run ω) aa)→
  ∀ω,RejectionBounded ((F.Prog qRow A).run ω) aa
def No:Prop:=
 ∀(α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (xofBytes:F.Th→F.EncBytes)
  {σ:Type} (B:TwoStage F.PK (MessagePair F.Msg) F.CT Bool σ),
  ((F.pke α e xofBytes).cpaAdvantage B:ℝ)=
   2*Gamgee.FO.cpaAdv (F.code α e) (F.prgEnc xofBytes) (F.gameToCpaAttacker B)
def Nq:Prop:=
 ∀ε:ℝ,F.EncClose ε→ ∀(xofBytes:F.Th→F.EncBytes) (D:Gamgee.FO.PrgDist F.P),
  Gamgee.FO.zw (F.prgEnc xofBytes) D≤
   F.xofAdv xofBytes (fun aa=>D (F.sampEnc aa))+ε
def Np:Prop:=
 F.ii→ ∀(α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (af:F.Th→Rand F.P)
  {σ:Type} (B:Gamgee.FO.CpaAttacker F.P F.Pos F.Msg F.Sd σ) (ab aa:ℝ),
  (∀i<F.P.a,advK1 F.P (BKH (BK (F.code α e) (SP B)) i)≤ab)→
  (∀j<F.P.b,advC1 F.P (BCH (BC (F.code α e) (SP B)) j)≤aa)→
   Gamgee.FO.cpaAdv (F.code α e) af B≤
    Gamgee.FO.zw af (DE F.Sd (F.code α e) B)+(F.P.a*ab+F.P.b*aa)
def blT (ε:ℝ):Prop:=
 ∀(α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (xofBytes:F.Th→F.EncBytes)
  {σ:Type} (B:TwoStage F.PK (MessagePair F.Msg) F.CT Bool σ) (ab aa:ℝ),
  (∀i<F.P.a,advK1 F.P (BKH (BK (F.code α e) (SP (F.gameToCpaAttacker B))) i)≤ab)→
  (∀j<F.P.b,advC1 F.P (BCH (BC (F.code α e) (SP (F.gameToCpaAttacker B))) j)≤aa)→
   ((F.pke α e xofBytes).cpaAdvantage B:ℝ)≤
    2*(F.xofAdv xofBytes (F.gameDCpaOf α e (F.gameToCpaAttacker B))+ε)+
     2*(F.P.a*ab+F.P.b*aa)
theorem bl1 (ε:ℝ) (aj:F.EncClose ε) (an:F.ii)
 (ak:F.No) (ao:F.Nq) (aq:F.Np):
 F.blT ε:=by
 intro α e xofBytes σ B af ab al ai
 rw [ak α e xofBytes B]
 have ar:=aq an α e (F.prgEnc xofBytes) (F.gameToCpaAttacker B) af ab al ai
 have ag:=ao ε aj xofBytes (DE F.Sd (F.code α e) (F.gameToCpaAttacker B))
 have ah:F.xofAdv xofBytes (fun aa=>DE F.Sd (F.code α e) (F.gameToCpaAttacker B)
  (F.sampEnc aa))=F.xofAdv xofBytes (F.gameDCpaOf α e (F.gameToCpaAttacker B)):=rfl
 rw [ah] at ag
 linarith
theorem bl5 (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
 (xofBytes:F.Th→F.EncBytes) (hek:F.PKs→F.Sd) (aa:F.Sd→F.KeyMat)
 (A:F.SeededAdversary):
 |pr (F.seededGuessGame α e xofBytes hek aa A)-1/2| ≤
  F.prgKAdv aa (F.gameSeededGameWith α e xofBytes hek A)+
   |pr (F.DI α e xofBytes hek A)-1/2| :=
 abs_sub_le _ _ _
def Uu:Prop:=
 ∀ai:ℝ,F.EncClose ai→F.ii→
  ∀(α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (ah:F.Sd→F.KeyMat)
   (hek:F.PKs→F.Sd) (xofBytes:F.Th→F.EncBytes) (δ:ℝ),
   (F.pke α e xofBytes).DeltaCorrect δ→
   ∀(A:F.SeededAdversary) (aa ag qRow:ℕ),
    (∀ω,F.gameJointBounded (A.run ω) aa)→(∀ω,F.gameRejectionBounded (A.run ω) ag)→
    (∀ω,F.gameRowBounded (A.run ω) qRow)→
    ∀(af ab:ℝ),
     (∀i<F.P.a,
      advK1 F.P (BKH (BK (F.code α e) (SP (F.cpaB α e xofBytes hek qRow A))) i)≤af)→
     (∀j<F.P.b,
      advC1 F.P (BCH (BC (F.code α e) (SP (F.cpaB α e xofBytes hek qRow A))) j)≤ab)→
      |pr (F.seededGuessGame α e xofBytes hek ah A)-1/2| ≤
       F.prgKAdv ah (F.gameSeededGameWith α e xofBytes hek A)
       +2*(F.xofAdv xofBytes (F.DCpa α e xofBytes hek qRow A)+ai)
       +2*(F.P.a*af+F.P.b*ab)
       +ag/2^F.saltBits+aa/Fintype.card F.Msg
       +aa*δ
theorem bl0:(Fintype.card F.Salt:ℝ)=2^F.saltBits:=by
 simp only [FamSpec.Salt,Gamgee.FO.Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
 norm_num
theorem afo (ag:F.Ux) (ah:F.Uv)
 (ai:F.Uw) (al:F.No) (av:F.Nq)
 (aw:F.Np):F.Uu:=by
 intro aH ak aq α e aG hek xofBytes δ aD A aF aE qRow ar an au af ab ao aj
 have ay:=F.bl5 α e xofBytes hek aG A
 have aa:=(F.kem α e xofBytes hek).bu5
  (ProbComp.eval_uniform F.Salt) (ProbComp.eval_uniform F.Msg) (F.Prog qRow A)
  (ah A qRow aF ar) (ai A qRow aE an) aD
 rw [←ag α e xofBytes hek A qRow au,F.bl0] at aa
 have aI:=F.bl1 aH ak aq al av aw α e xofBytes
  ((F.kem α e xofBytes hek).owCpaReduction (F.Prog qRow A)) af ab ao aj
 have aB:pr (F.DI α e xofBytes hek A)=
  ((F.DI α e xofBytes hek A) true).toReal:=rfl
 have ax:F.DCpa α e xofBytes hek qRow A=F.gameDCpaOf α e
  (F.gameToCpaAttacker ((F.kem α e xofBytes hek).owCpaReduction (F.Prog qRow A))):=rfl
 have aA:(F.kem α e xofBytes hek).toScheme.pke=F.pke α e xofBytes:=rfl
 rw [aA] at aa
 rw [ax]
 rw [aB] at ay
 linarith
end FamSpec
def Uq (r:ℕ):Prop:=
 ∀F:FamSpec,F.G=famParams r→F.ii
theorem bom (r:ℕ) (af: ∀F:FamSpec,F.Ux)
 (ag: ∀F:FamSpec,F.Uv)
 (ah: ∀F:FamSpec,F.Uw)
 (ak: ∀F:FamSpec,F.No) (au: ∀F:FamSpec,F.Nq)
 (av: ∀F:FamSpec,F.Np) (ao:Uq r):GamgeeFamCca r:=by
 intro ax F hG aE aj α ay aw e aD hek xofBytes A aB aA qRow aq al ar ab aa an ai
 exact F.afo (af F) (ag F) (ah F) (ak F) (au F) (av F) aE aj (ao F hG) α e
  aD hek xofBytes (famBound r) (U0 r ax F hG α ay aw e xofBytes) A aB aA
  qRow aq al ar ab aa an ai
theorem spec128_encClose:spec128.EncClose (1/2^98):=by
 have h:=I5 1 le_rfl Concrete.GF256 Concrete.GF256 id id (fun _=>rfl)
 rw [F6] at h
 simpa using h
theorem bpw:(Fintype.card spec128.Msg:ℝ)=2^128:=CCA.KW
theorem agp (h:spec128.Uu):CCA.Gamgee128Cca:=by
 intro α aH e ab hek xofBytes A ah ag qRow av ao ax aj ai ar al
 let aa:=spec128AdvEquiv.symm A
 have aw: ∀ω,spec128.gameJointBounded (aa.run ω) ah:=fun ω=>
  (spec128_jointBounded aa ω ah).mpr (av ω)
 have aq: ∀ω,spec128.gameRejectionBounded (aa.run ω) ag:=fun ω=>
  (spec128_rejectionBounded aa ω ag).mpr (ao ω)
 have ay: ∀ω,spec128.gameRowBounded (aa.run ω) qRow:=fun ω=>
  (spec128_rowBounded aa ω qRow).mpr (ax ω)
 have ak:spec128.cpaB α e xofBytes hek qRow aa=CCA.cpaB α e xofBytes hek qRow A:=
  ahA α e xofBytes hek qRow aa
 have au: ∀i<spec128.P.a,
  advK1 spec128.P (BKH (BK (spec128.code α e)
   (SP (spec128.cpaB α e xofBytes hek qRow aa))) i)≤aj:=by
  rw [ak];exact ar
 have an: ∀j<spec128.P.b,
  advC1 spec128.P (BCH (BC (spec128.code α e)
   (SP (spec128.cpaB α e xofBytes hek qRow aa))) j)≤ai:=by
  rw [ak];exact al
 have af:=h (1/2^98) spec128_encClose spec128_layoutInj α e ab hek xofBytes
  (CCA.xofAdv xofBytes CCA.DBad+(2:ℝ)^(-(1337:ℝ)/10))
  (CCA.aa4 α aH e xofBytes) aa ah ag qRow aw aq ay aj ai au an
 have aE:spec128.seededGuessGame α e xofBytes hek ab aa=
  CCA.seededGuessGame α e xofBytes hek ab A:=
  bpF α e xofBytes hek ab aa
 have aG:spec128.gameSeededGameWith α e xofBytes hek aa=
  CCA.seededGameWith α e xofBytes hek A:=
  Vq α e xofBytes hek aa
 have aD:spec128.DCpa α e xofBytes hek qRow aa=CCA.DCpa α e xofBytes hek qRow A:=
  bpv α e xofBytes hek qRow aa
 rw [aE,aG,aD,bpw] at af
 have aA:((spec128.P.a:ℕ):ℝ)=86:=by
  rw [show spec128.P.a=86 from rfl];norm_num
 have aB:((spec128.P.b:ℕ):ℝ)=90:=by
  rw [show spec128.P.b=90 from rfl];norm_num
 have aF:spec128.saltBits=128:=rfl
 rw [aA,aB,aF] at af
 exact af
end Gamgee.Fam
end
section
namespace Gamgee.Fam
open Gamgee.CPA (pr ye w4 pr_pure Rand randd)
open Gamgee.HQCRelation (unif)
section
variable {X:Type*} [Fintype X]
theorem agk (μ:PMF X) (D:X→PMF Bool):
 pr (μ.bind D)= ∑x,(μ x).toReal*pr (D x):=by
 unfold pr
 rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum fun x _=>
  ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
 simp only [ENNReal.toReal_mul]
theorem bnF (μ:PMF X): ∑x,(μ x).toReal=1:=by
 rw [←ENNReal.toReal_sum fun x _=>PMF.apply_ne_top _ _]
 have h: ∑x,μ x=1:=by rw [←PMF.tsum_coe μ,tsum_fintype]
 rw [h,ENNReal.toReal_one]
theorem bnE (μ ν:PMF X) {ε:ℝ}
 (h: ∀D:X→Bool,
  |pr (μ.bind fun x=>PMF.pure (D x))-pr (ν.bind fun x=>PMF.pure (D x))| ≤ε)
 (D:X→PMF Bool): |pr (μ.bind D)-pr (ν.bind D)| ≤ε:=by
 classical
 set a:X→ℝ:=fun x=>(μ x).toReal-(ν x).toReal with ag
 have aj: ∑x,a x=0:=by
  simp only [ag,Finset.sum_sub_distrib,bnF,sub_self]
 have af: ∀D:X→PMF Bool,pr (μ.bind D)-pr (ν.bind D)= ∑x,a x*pr (D x):=by
  intro D
  rw [agk,agk,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _=>?_
  simp only [ag]
  ring
 set P:= ∑x,max (a x) 0 with ak
 have ai:0≤P:=Finset.sum_nonneg fun x _=>le_max_right _ _
 have hP:P≤ε:=by
  have ab:=h (fun x=>decide (0<a x))
  rw [af] at ab
  have e: ∑x,a x*pr (PMF.pure (decide (0<a x)))=P:=by
   refine Finset.sum_congr rfl fun x _=>?_
   rw [pr_pure]
   by_cases aa:0<a x
   ·simp [aa,max_eq_left aa.le]
   ·simp [aa,max_eq_right (not_lt.mp aa)]
  rw [e,abs_of_nonneg ai] at ab
  exact ab
 rw [af]
 have an: ∑x,a x*pr (D x)≤P:=Finset.sum_le_sum fun x _=>by
  have ah:=ye (D x)
  have ab:=w4 (D x)
  rcases le_total 0 (a x) with aa|aa
  ·rw [max_eq_left aa];nlinarith
  ·rw [max_eq_right aa];nlinarith
 have al: -P≤ ∑x,a x*pr (D x):=by
  have e: -P= ∑x,(a x-max (a x) 0):=by
   rw [Finset.sum_sub_distrib,aj];ring
  rw [e]
  refine Finset.sum_le_sum fun x _=>?_
  have ah:=ye (D x)
  have ab:=w4 (D x)
  rcases le_total 0 (a x) with aa|aa
  ·rw [max_eq_left aa];nlinarith
  ·rw [max_eq_right aa];nlinarith
 exact abs_le.mpr ⟨by linarith,by linarith⟩
end
namespace FamSpec
variable (F:FamSpec)
theorem afn {ε:ℝ} (aa:F.EncClose ε) (D:Rand F.P→PMF Bool):
 |pr ((unif F.EncBytes).bind fun b=>D (F.sampEnc b))-pr ((randd F.P).bind D)| ≤ε:=by
 have ab:=bnE ((unif F.EncBytes).bind fun b=>PMF.pure (F.sampEnc b))
  (randd F.P) (ε:=ε) (fun D'=>by
   simpa only [PMF.bind_bind,PMF.pure_bind] using aa D') D
 simpa only [PMF.bind_bind,PMF.pure_bind] using ab
end FamSpec
end Gamgee.Fam
end
section
open scoped ENNReal
namespace Gamgee.Quantum
open Gamgee.CPA
theorem N9 (p : ℝ≥0∞) (h : p ≤ 1) (b : Bool) : bern p h b = cond b p (1 - p) := rfl
section
variable {P:Params} {Pos Msg:Type} [Fintype Msg]
variable (W:TwoStageWeights P Pos Msg)
theorem brk (pk:PK P) (aa:Msg×Msg):marg W pk aa≤1:=by
 rw [←W.total pk c₀]
 exact Finset.single_le_sum (f:=fun aa=>W.w pk aa c₀ true+W.w pk aa c₀ false)
  (fun _ _=>zero_le) (Finset.mem_univ aa)
theorem brl (pk:PK P) (aa:Msg×Msg):marg W pk aa≠ ⊤ :=
 ne_top_of_le_ne_top ENNReal.one_ne_top (brk W pk aa)
theorem bq8 (pk:PK P) (aa:Msg×Msg):first W pk aa=marg W pk aa:=rfl
theorem aiy (pk : PK P) (aa : Msg × Msg) (c : CT P Pos) (b : Bool) :
    W.w pk aa c b = marg W pk aa * bern (acc W pk aa c) (acc_le_one W pk aa c) b := by
  have af := marg_eq W pk aa c
  have ab := brl W pk aa
  have ai : marg W pk aa = 0 → W.w pk aa c true = 0 := fun ah => by
    have : W.w pk aa c true ≤ marg W pk aa := af ▸ le_self_add
    rw [ah] at this; exact le_antisymm this zero_le
  have ag : marg W pk aa * acc W pk aa c = W.w pk aa c true :=
    ENNReal.mul_div_cancel' ai (fun h => absurd h ab)
  cases b
  · rw [N9, Bool.cond_false, ENNReal.mul_sub (fun _ _ => ab), mul_one, ag, af]
    exact (ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ab (af ▸ le_self_add))).symm
  · rw [N9, Bool.cond_true, ag]
theorem brD {X Y:Type} (pk:PK P) (af:Msg×Msg→PMF X) (ab:X→CT P Pos)
 (ag:Msg×Msg→X→Bool→PMF Y) (y:Y):
 ((shadow W).choose pk).bind (fun t=>(af (t.1,t.2.1)).bind fun x=>
  ((shadow W).guess t.2.2 (ab x)).bind fun b=>ag (t.1,t.2.1) x b) y=
  ∑aa,∑' x,af aa x* ∑b:Bool,W.w pk aa (ab x) b*ag aa x b y:=by
 simp only [shadow,PMF.bind_bind,PMF.pure_bind]
 rw [PMF.bind_apply,tsum_fintype]
 refine Finset.sum_congr rfl fun aa _=>?_
 simp only [PMF.bind_apply,tsum_fintype]
 rw [bq8,←ENNReal.tsum_mul_left]
 refine tsum_congr fun x=>?_
 rw [mul_left_comm,Finset.mul_sum]
 congr 1
 refine Finset.sum_congr rfl fun b _=>?_
 rw [←mul_assoc,←aiy W pk aa (ab x) b]
theorem brF (pk:PK P) (aa:Msg×Msg) (x:Bool×CT P Pos):
 ∑b:Bool,W.w pk aa x.2 b*(PMF.pure (decide (b=x.1))) true=W.w pk aa x.2 x.1:=by
 rcases x with ⟨ab,c⟩
 cases ab<;>simp [PMF.pure_apply]
theorem Oa (C:Code Pos Msg P.a P.b):CPA C (shadow W) true=qCPAWin W C:=by
 unfold CPA qCPAWin
 rw [PMF.bind_apply]
 refine tsum_congr fun aa=>?_
 congr 1
 have h:=brD W aa.1 (chalCPA C aa.1) (fun x=>x.2)
  (fun _ x b=>PMF.pure (decide (b=x.1))) true
 simp only [brF] at h
 rw [←h]
 simp only [chalCPA,PMF.bind_bind,PMF.pure_bind]
end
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
section
variable {X:Type} [Fintype X] [DecidableEq X]
def v9 (aa:X→ℝ):Prop:= ∀x,0≤aa x∧aa x≤1
noncomputable def fJ (aa:X→ℝ) (T:X→Bool):ℝ:=
 ∏x,if T x then aa x else 1-aa x
end
noncomputable def vC (w:ℕ) {n:ℕ} (aa:Gamgee.S2D.Mat n×Gamgee.S2D.Vec n→ℝ)
 (l:ℕ):ℝ:=
 ∑T,fJ aa T*decWin w (tableK T) l
noncomputable def vD (w:ℕ) {n a:ℕ}
 (aa:Gamgee.S2D.Mat n×MatS n a×Gamgee.S2D.Vec n×Col a→ℝ) (l:ℕ):ℝ:=
 ∑T,fJ aa T*decWinC w (tableC T) l
noncomputable def Jj (w:ℕ) {n:ℕ} (aa:Gamgee.S2D.Mat n×Gamgee.S2D.Vec n→ℝ):ℝ:=
 avg fun M:Gamgee.S2D.Mat n=>avg fun z:Secret (Fin n) w=>aa (M,pubRow z M)
noncomputable def Ja {n:ℕ} (aa:Gamgee.S2D.Mat n×Gamgee.S2D.Vec n→ℝ):ℝ:=
 avg fun M:Gamgee.S2D.Mat n=>avg fun v:Gamgee.S2D.Vec n=>aa (M,v)
noncomputable def Jk (w:ℕ) {n a:ℕ}
 (aa:Gamgee.S2D.Mat n×MatS n a×Gamgee.S2D.Vec n×Col a→ℝ):ℝ:=
 avg fun M:Gamgee.S2D.Mat n=>avg fun S:MatS n a=>avg fun z:Secret (Fin n) w=>
  aa (M,S,pubU z M,pubG z S)
noncomputable def Jb {n a:ℕ}
 (aa:Gamgee.S2D.Mat n×MatS n a×Gamgee.S2D.Vec n×Col a→ℝ):ℝ:=
 avg fun M:Gamgee.S2D.Mat n=>avg fun S:MatS n a=>avg fun v:Gamgee.S2D.Vec n=>
  avg fun g:Col a=>aa (M,S,v,g)
def N8:Prop:=
 ∀(n w:ℕ),1≤w→w≤n→ ∀aa:Gamgee.S2D.Mat n×Gamgee.S2D.Vec n→ℝ,v9 aa→
  ∀ab t:ℝ,0<ab→0<t→ab+t≤Jj w aa-Ja aa→
   (1-p0 n)*ab/4*tLoss n t≤vC w aa (lChoice n ab)
def N7:Prop:=
 ∀(n a w:ℕ),1≤w→w≤n→
  ∀aa:Gamgee.S2D.Mat n×MatS n a×Gamgee.S2D.Vec n×Col a→ℝ,v9 aa→
   ∀ab t:ℝ,0<ab→0<t→ab+(p0 n-p0 n*p0 n)+t≤Jk w aa-Jb aa→
    ab/4*tLoss n t≤vD w aa (lChoiceC n ab)
def I_:Prop:=
 ∀(n w l:ℕ) (aa:Gamgee.S2D.Mat n×Gamgee.S2D.Vec n→ℝ),v9 aa→
  qDecWinLazy w aa l=vC w aa l
def I9:Prop:=
 ∀(n a w l:ℕ) (aa:Gamgee.S2D.Mat n×MatS n a×Gamgee.S2D.Vec n×Col a→ℝ),
  v9 aa→qDecWinLazyC w aa l=vD w aa l
section
variable {P:Params} {Pos Msg:Type}
end
def N6:Prop:=
 ∀(P:Params) (Pos Msg:Type) (C:Code Pos Msg P.a P.b) (σ:Type)
  (A:Adversary P Pos Msg σ) (k i:ℕ) (M:Mat P.n) (s:Vec P.n),
  |pr (BKHs (BKs C A k) k i M s)-pr (BKH (BK C A) i M s)| ≤Gamgee.Join.etaK P k
def N5:Prop:=
 ∀(P:Params) (Pos Msg:Type) (C:Code Pos Msg P.a P.b) (σ:Type)
  (A:Adversary P Pos Msg σ) (k j:ℕ) (M:Mat P.n) (S:Fin P.a→Vec P.n) (u:Vec P.n)
  (g:Fin P.a→ZMod 2),
  |pr (BCHs (BC C A) k j M S u g)-pr (BCH (BC C A) j M S u g)| ≤Gamgee.Join.etaC P k
set_option linter.constructorNameAsVariable false in
def Ga:Prop:=
 ∀(α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult)
  (W:TwoStageWeights P128 Pos128 Msg128) (aa af ab:ℝ),0<aa→
  qMixKLazy P128.w (lChoice P128.n aa) P128.a (qaccK α e W)≤af→
  qMixCLazy P128.wr (lChoiceC P128.n aa) P128.b (qaccC α e W)≤ab→
  af<(1-p0 P128.n)*aa/4*qLoss128/(2*P128.a)→
  ab<aa/4*qLoss128/(2*P128.b)→
  |(qCPAWin W (code128 α e)).toReal-1/2| <
   176*(aa+(p0 P128.n-p0 P128.n*p0 P128.n)+p0 P128.n+1/2^95)
def bq3:Prop:=
 N8→N7→N6→N5→I_→I9→
  Gamgee128QSearch∧Ga
section
variable {X:Type} [Fintype X] [DecidableEq X]
theorem VV {aa:X→ℝ} (h:v9 aa) (T:X→Bool):
 0≤fJ aa T:=
 Finset.prod_nonneg fun x _=>by split_ifs<;>linarith [(h x).1,(h x).2]
theorem ais (aa:X→ℝ) (F:X→Bool→ℝ):
 ∑T:X→Bool,fJ aa T* ∏x,F x (T x)=
  ∏x,(aa x*F x true+(1-aa x)*F x false):=by
 have h: ∀x,aa x*F x true+(1-aa x)*F x false=
  ∑b:Bool,(if b then aa x else 1-aa x)*F x b:=fun x=>by
  rw [Fintype.sum_bool];simp
 simp only [h]
 rw [Fintype.prod_sum]
 refine Finset.sum_congr rfl fun T _=>?_
 unfold fJ
 rw [Finset.prod_mul_distrib]
theorem air (aa:X→ℝ): ∑T:X→Bool,fJ aa T=1:=by
 have h:=ais aa (fun _ _=>1)
 simp only [Finset.prod_const_one,mul_one] at h
 rw [h]
 exact Finset.prod_eq_one fun x _=>by ring
noncomputable def fv (aa:X→ℝ) (x:X) (b:Bool):ℝ:=Gamgee.S2D.cX b-aa x
theorem brn (acc:X→ℝ) (x y:X):
 ∑T:X→Bool,fJ acc T*(fv acc x (T x)*fv acc y (T y))=
  if x=y then acc x*(1-acc x) else 0:=by
 have hprod: ∀T:X→Bool,fv acc x (T x)*fv acc y (T y)=
  ∏z,((if z=x then fv acc x (T z) else 1)*(if z=y then fv acc y (T z) else 1)):=
  fun T=>by simp only [Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,if_true]
 simp only [hprod]
 rw [ais acc
  (fun z b=>(if z=x then fv acc x b else 1)*(if z=y then fv acc y b else 1))]
 split_ifs with hxy
 ·subst hxy
  rw [Finset.prod_eq_single x]
  ·simp only [if_true,fv,Gamgee.S2D.cX,Bool.false_eq_true,ite_false,↓reduceIte];ring
  ·intro z _ hz;simp only [hz,if_false];ring
  ·simp
 ·apply Finset.prod_eq_zero (Finset.mem_univ x)
  simp only [if_true,hxy,if_false,fv,Gamgee.S2D.cX,Bool.false_eq_true,ite_false,
   ↓reduceIte];ring
theorem brP (aa:X→ℝ) (ab:v9 aa) (c:X→ℝ):
 ∑T:X→Bool,fJ aa T*(∑x,c x*fv aa x (T x))^2≤
  (∑x,c x^2)/4:=by
 have e: ∑T:X→Bool,fJ aa T*(∑x,c x*fv aa x (T x))^2=
  ∑x,∑y,c x*c y*
   ∑T:X→Bool,fJ aa T*(fv aa x (T x)*fv aa y (T y)):=by
  simp_rw [sq,Finset.sum_mul_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _=>?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _=>?_
  refine Finset.sum_congr rfl fun T _=>?_
  ring
 rw [e]
 simp only [brn,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
 rw [Finset.sum_div]
 refine Finset.sum_le_sum fun x _=>?_
 have af:aa x*(1-aa x)≤1/4:=by nlinarith [sq_nonneg (aa x-1/2)]
 have ag:0≤c x*c x:=mul_self_nonneg _
 have ah:0≤aa x*(1-aa x):=mul_nonneg (ab x).1 (by linarith [(ab x).2])
 nlinarith
theorem aiw (aa : X → ℝ) (ag : v9 aa) (c : X → ℝ) (β : ℝ) (ay : 0 ≤ β)
    (al : ∀ x, |c x| ≤ β) (av : ∑ x, |c x| ≤ 2) (ab : (X → Bool) → ℝ) (an : ∀ T, 0 ≤ ab T)
    (B af t : ℝ) (ai : 0 ≤ B) (ht : 0 < t) (aI : af + t ≤ ∑ x, c x * aa x)
    (aq : ∀ T : X → Bool, af ≤ ∑ x, c x * Gamgee.S2D.cX (T x) → B ≤ ab T) :
    B * (1 - β / (2 * t ^ 2)) ≤ ∑ T, fJ aa T * ab T := by
  have aE := brP aa ag c
  have ax := air aa
  have ak : ∀ T : X → Bool, ∑ x, c x * fv aa x (T x) =
      ∑ x, c x * Gamgee.S2D.cX (T x) - ∑ x, c x * aa x := fun T => by
    simp only [fv, mul_sub, Finset.sum_sub_distrib]
  have aw : 0 < t ^ 2 := by positivity
  have au : ∀ T : X → Bool,
      B * (1 - (∑ x, c x * fv aa x (T x)) ^ 2 / t ^ 2) ≤ ab T := by
    intro T
    by_cases ah : af ≤ ∑ x, c x * Gamgee.S2D.cX (T x)
    · have aA := aq T ah
      have : 0 ≤ (∑ x, c x * fv aa x (T x)) ^ 2 / t ^ 2 := by positivity
      nlinarith
    · push Not at ah
      have aF : ∑ x, c x * fv aa x (T x) < -t := by rw [ak]; linarith
      have aG : t ^ 2 ≤ (∑ x, c x * fv aa x (T x)) ^ 2 := by nlinarith
      have : 1 ≤ (∑ x, c x * fv aa x (T x)) ^ 2 / t ^ 2 := by rw [le_div_iff₀ aw]; linarith
      have : B * (1 - (∑ x, c x * fv aa x (T x)) ^ 2 / t ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ai (by linarith)
      linarith [an T]
  have aH : ∑ x, c x ^ 2 ≤ 2 * β := by
    calc ∑ x, c x ^ 2 ≤ ∑ x, β * |c x| := Finset.sum_le_sum fun x _ => by
          rw [← sq_abs]; nlinarith [abs_nonneg (c x), al x]
      _ = β * ∑ x, |c x| := by rw [Finset.mul_sum]
      _ ≤ β * 2 := mul_le_mul_of_nonneg_left av ay
      _ = 2 * β := by ring
  have ar : ∑ T, fJ aa T * (B * (1 - (∑ x, c x * fv aa x (T x)) ^ 2 / t ^ 2)) ≤
      ∑ T, fJ aa T * ab T :=
    Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (au T) (VV ag T)
  have ao : ∑ T, fJ aa T * (B * (1 - (∑ x, c x * fv aa x (T x)) ^ 2 / t ^ 2)) =
      B * ∑ T, fJ aa T -
        B / t ^ 2 * ∑ T, fJ aa T * (∑ x, c x * fv aa x (T x)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    field_simp
  rw [ao, ax] at ar
  have aj : 0 ≤ B / t ^ 2 := by positivity
  have aB : B / t ^ 2 * ∑ T, fJ aa T * (∑ x, c x * fv aa x (T x)) ^ 2 ≤
      B / t ^ 2 * (β / 2) := mul_le_mul_of_nonneg_left (by linarith) aj
  have aD : B * (1 - β / (2 * t ^ 2)) = B * 1 - B / t ^ 2 * (β / 2) := by field_simp
  linarith
end
section
variable {X:Type} [Fintype X] [DecidableEq X]
theorem VU {Y:Type*} [Fintype Y] (aa:Y→X) (f:X→ℝ):
 avg (fun y=>f (aa y))= ∑x,f x*avg (fun y=>if aa y=x then (1:ℝ) else 0):=by
 unfold avg
 simp only [mul_div_assoc',Finset.mul_sum]
 rw [←Finset.sum_div,Finset.sum_comm]
 congr 1
 refine Finset.sum_congr rfl fun y _=>?_
 simp [mul_ite]
theorem aic {α:Type*} [Fintype α] {k:ℝ} (aa:0≤k):avg (fun _:α=>k)≤k:=by
 unfold avg
 rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
 by_cases h:(Fintype.card α:ℝ)=0
 ·rw [h];simpa using aa
 ·rw [mul_div_cancel_left₀ _ h]
theorem N_ {Z W : Type*} [Fintype Z] [Fintype W] [DecidableEq Z] (aa : Z × W → X)
    (π : X → Z) (ab : ∀ p, π (aa p) = p.1) (x : X) :
    0 ≤ avg (fun p => if aa p = x then (1 : ℝ) else 0) ∧
      avg (fun p => if aa p = x then (1 : ℝ) else 0) ≤ 1 / Fintype.card Z := by
  refine ⟨Gamgee.DFR.avg_nonneg fun p => by split_ifs <;> norm_num, ?_⟩
  calc avg (fun p => if aa p = x then (1 : ℝ) else 0)
      ≤ avg (fun p : Z × W => if p.1 = π x then (1 : ℝ) else 0) :=
        Gamgee.DFR.avg_mono fun p => by
          by_cases h : aa p = x
          · have : p.1 = π x := by rw [← ab p, h]
            simp [h, this]
          · simp only [h, if_false]; split_ifs <;> norm_num
    _ = avg (fun z : Z => avg fun _ : W => if z = π x then (1 : ℝ) else 0) := Gamgee.DFR.avg_prod _
    _ ≤ avg (fun z : Z => if z = π x then (1 : ℝ) else 0) :=
        Gamgee.DFR.avg_mono fun z => aic (by split_ifs <;> norm_num)
    _ = 1 / Fintype.card Z := by
        unfold avg; simp [Finset.sum_ite_eq']
theorem aif {Y:Type*} [Fintype Y] (aa:Y→X):
 ∑x,avg (fun y=>if aa y=x then (1:ℝ) else 0)≤1:=by
 have h:=VU aa (fun _=>(1:ℝ))
 simp only [one_mul] at h
 rw [←h]
 exact aic zero_le_one
theorem aiq {Z af ag : Type*} [Fintype Z] [Fintype af] [Fintype ag] [DecidableEq Z]
    (aa : Z × af → X) (ab : Z × ag → X) (π : X → Z) (ah : ∀ p, π (aa p) = p.1)
    (ai : ∀ p, π (ab p) = p.1) :
    ∃ c : X → ℝ, (∀ f : X → ℝ, avg (fun p => f (aa p)) - avg (fun p => f (ab p)) =
        ∑ x, c x * f x) ∧ (∀ x, |c x| ≤ 1 / Fintype.card Z) ∧ ∑ x, |c x| ≤ 2 := by
  refine ⟨fun x => avg (fun p => if aa p = x then (1 : ℝ) else 0) -
      avg (fun p => if ab p = x then (1 : ℝ) else 0), fun f => ?_, fun x => ?_, ?_⟩
  · rw [VU aa, VU ab, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  · obtain ⟨aj, ak⟩ := N_ aa π ah x
    obtain ⟨al, an⟩ := N_ ab π ai x
    rw [abs_le]; constructor <;> linarith
  · have ar := aif aa
    have au := aif ab
    calc ∑ x, |avg (fun p => if aa p = x then (1 : ℝ) else 0) -
          avg (fun p => if ab p = x then (1 : ℝ) else 0)|
        ≤ ∑ x, (avg (fun p => if aa p = x then (1 : ℝ) else 0) +
          avg (fun p => if ab p = x then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun x _ => by
            have ao := (N_ aa π ah x).1
            have aq := (N_ ab π ai x).1
            rw [abs_le]; constructor <;> linarith
      _ ≤ 2 := by rw [Finset.sum_add_distrib]; linarith
end
theorem aie (n:ℕ):(Fintype.card (Gamgee.S2D.Mat n):ℝ)=2^(n*n):=by
 rw [Fintype.card_eq_nat_card]
 simp [Gamgee.S2D.Mat,Matrix,Nat.card_fun,←pow_mul]
theorem brw (w:ℕ) {n:ℕ} (f:Gamgee.S2D.Mat n×Gamgee.S2D.Vec n→ℝ):
 Jj w f=avg (fun p:Gamgee.S2D.Mat n×Secret (Fin n) w=>f (p.1,pubRow p.2 p.1)):=by
 rw [Gamgee.DFR.avg_prod];rfl
theorem brd {n:ℕ} (f:Gamgee.S2D.Mat n×Gamgee.S2D.Vec n→ℝ):
 Ja f=avg (fun p:Gamgee.S2D.Mat n×Gamgee.S2D.Vec n=>f p):=by
 rw [Gamgee.DFR.avg_prod];rfl
theorem brv (w:ℕ) {n a:ℕ}
 (f:Gamgee.S2D.Mat n×MatS n a×Gamgee.S2D.Vec n×Col a→ℝ):
 Jk w f=avg (fun p:Gamgee.S2D.Mat n×(MatS n a×Secret (Fin n) w)=>
  f (p.1,p.2.1,pubU p.2.2 p.1,pubG p.2.2 p.2.1)):=by
 rw [Gamgee.DFR.avg_prod]
 refine congrArg avg (funext fun M=>?_)
 rw [Gamgee.DFR.avg_prod]
theorem brc {n a:ℕ} (f:Gamgee.S2D.Mat n×MatS n a×Gamgee.S2D.Vec n×Col a→ℝ):
 Jb f=avg (fun p:Gamgee.S2D.Mat n×(MatS n a×(Gamgee.S2D.Vec n×Col a))=>
  f (p.1,p.2.1,p.2.2.1,p.2.2.2)):=by
 rw [Gamgee.DFR.avg_prod]
 refine congrArg avg (funext fun M=>?_)
 rw [Gamgee.DFR.avg_prod]
 refine congrArg avg (funext fun S=>?_)
 rw [Gamgee.DFR.avg_prod]
theorem brA (w:ℕ) {n:ℕ} (T:Gamgee.S2D.Mat n×Gamgee.S2D.Vec n→Bool):
 Gamgee.S2D.realPc w (tableK T)=Jj w (fun x=>Gamgee.S2D.cX (T x)):=by
 rw [Gamgee.Join.VK];simp only [tableK,Gamgee.DFR.avg_const];rfl
theorem brh {n:ℕ} (T:Gamgee.S2D.Mat n×Gamgee.S2D.Vec n→Bool):
 Gamgee.S2D.idealPc (tableK T)=Ja (fun x=>Gamgee.S2D.cX (T x)):=by
 rw [Gamgee.Join.VE];simp only [tableK,Gamgee.DFR.avg_const];rfl
theorem bry (w:ℕ) {n a:ℕ}
 (T:Gamgee.S2D.Mat n×MatS n a×Gamgee.S2D.Vec n×Col a→Bool):
 Gamgee.S2D.realPCc w (tableC T)=Jk w (fun x=>Gamgee.S2D.cX (T x)):=by
 rw [Gamgee.Join.VJ];simp only [tableC,Gamgee.DFR.avg_const];rfl
theorem brf {n a:ℕ}
 (T:Gamgee.S2D.Mat n×MatS n a×Gamgee.S2D.Vec n×Col a→Bool):
 Gamgee.S2D.idealPCc (tableC T)=Jb (fun x=>Gamgee.S2D.cX (T x)):=by
 rw [Gamgee.Join.VD];simp only [tableC,Gamgee.DFR.avg_const];rfl
theorem aiv (n:ℕ) (t:ℝ) (ht:0<t):
 tLoss n t≤1-1/2^(n*n)/(2*t^2):=by
 unfold tLoss
 have aa:(0:ℝ)<2^(n*n):=by positivity
 have:1/2^(n*n)/(2*t^2)≤1/(2^(n*n)*t^2):=by
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [sq_nonneg t]
 linarith
theorem Ji:N8:=by
 intro n w ah ai aj al aa t ao ht an
 obtain ⟨c,ar,af,au⟩:=aiq
  (fun p:Gamgee.S2D.Mat n×Secret (Fin n) w=>(p.1,pubRow p.2 p.1))
  (fun p:Gamgee.S2D.Mat n×Gamgee.S2D.Vec n=>p) Prod.fst (fun _=>rfl) (fun _=>rfl)
 have ag: ∀f,Jj w f-Ja f= ∑x,c x*f x:=fun f=>by
  rw [brw,brd];exact ar f
 rw [aie] at af
 have av:=Gamgee.Join.VG (le_trans ah ai)
 have ab:0≤(1-p0 n)*aa/4:=by
  have:0≤1-p0 n:=by linarith
  positivity
 have aq:=aiw aj al c (1/2^(n*n)) (by positivity) af au
  (fun T=>decWin w (tableK T) (lChoice n aa)) (fun T=>Gamgee.Join.F8 _ _ _)
  _ aa t ab ht (by rw [←ag];exact an)
  (fun T ak=>Gamgee.Join.VB w ah ai (tableK T) aa ao
   (by rw [brA,brh,ag];exact ak))
 unfold vC
 refine le_trans ?_ aq
 exact mul_le_mul_of_nonneg_left (aiv n t ht) ab
theorem Jh:N7:=by
 intro n a w ar au ah aj aa t al ht ak
 obtain ⟨c,ao,af,aq⟩:=aiq
  (fun p:Gamgee.S2D.Mat n×(MatS n a×Secret (Fin n) w)=>
   (p.1,p.2.1,pubU p.2.2 p.1,pubG p.2.2 p.2.1))
  (fun p:Gamgee.S2D.Mat n×(MatS n a×(Gamgee.S2D.Vec n×Col a))=>
   (p.1,p.2.1,p.2.2.1,p.2.2.2)) Prod.fst (fun _=>rfl) (fun _=>rfl)
 have ag: ∀f,Jk w f-Jb f= ∑x,c x*f x:=fun f=>by
  rw [brv,brc];exact ao f
 rw [aie] at af
 have ab:0≤aa/4:=by positivity
 have an:=aiw ah aj c (1/2^(n*n)) (by positivity) af aq
  (fun T=>decWinC w (tableC T) (lChoiceC n aa)) (fun T=>Gamgee.Join.F7 _ _ _)
  _ (aa+(p0 n-p0 n*p0 n)) t ab ht (by rw [←ag];exact ak)
  (fun T ai=>Gamgee.Join.VA w ar au (tableC T) aa al
   (by rw [bry,brf,ag];exact ai))
 unfold vD
 refine le_trans ?_ an
 exact mul_le_mul_of_nonneg_left (aiv n t ht) ab
section
variable {X:Type} [Fintype X] [DecidableEq X]
theorem ait (aa:X→ℝ) (A:Finset X) (h:(A→Bool)→ℝ):
    ∑T:X→Bool,fJ aa T*h (fun x=>T x.1)=
      ∑b:A→Bool,(∏x:A,if b x then aa x.1 else 1-aa x.1)*h b:=by
  let e:=Equiv.piEquivPiSubtypeProd (fun x=>x∈A) (fun _=>Bool)
  rw [←e.symm.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _=>?_
  have af: ∀ab:{x//x∉A}→Bool,(fun x:A=>e.symm (b,ab) x.1)=b:=fun ab=>
    funext fun x=>by simp [e,Equiv.piEquivPiSubtypeProd_symm_apply,x.2]
  have ag: ∀ab:{x//x∉A}→Bool,fJ aa (e.symm (b,ab))=
      (∏x:A,if b x then aa x.1 else 1-aa x.1)*
        fJ (fun x:{x//x∉A}=>aa x.1) ab:=fun ab=>by
    unfold fJ
    rw [←Fintype.prod_subtype_mul_prod_subtype (fun x=>x∈A)]
    congr 1
    ·exact Finset.prod_congr (by ext;simp) fun x _=>by
        simp [e,Equiv.piEquivPiSubtypeProd_symm_apply,x.2]
    ·exact Finset.prod_congr (by ext;simp) fun x _=>by
        simp [e,Equiv.piEquivPiSubtypeProd_symm_apply,x.2]
  simp only [af,ag]
  calc∑ab:{x//x∉A}→Bool,(∏x:A,(if b x then aa x.1 else 1-aa x.1))*
        fJ (fun x:{x//x∉A}=>aa x.1) ab*h b
      = ∑ab:{x//x∉A}→Bool,((∏x:A,(if b x then aa x.1 else 1-aa x.1))*h b)*
        fJ (fun x:{x//x∉A}=>aa x.1) ab:=
        Finset.sum_congr rfl fun ab _=>by ring
    _=(∏x:A,(if b x then aa x.1 else 1-aa x.1))*h b:=by
        rw [←Finset.mul_sum,air,mul_one]
end
theorem DX {ι α:Type*} [Fintype ι] [Fintype α] (a:ι→ℝ) (F:ι→α→ℝ):
 ∑i,a i*avg (F i)=avg (fun y=> ∑i,a i*F i y):=by
 rw [Gamgee.DFR.avg_finset_sum];simp only [Gamgee.DFR.avg_const_mul]
theorem brj (w l:ℕ) {n:ℕ} (aa:Gamgee.S2D.Mat n×Gamgee.S2D.Vec n→ℝ)
 (M:Gamgee.S2D.Mat n) (S:Gamgee.S2D.Vec n) (s:Fin l→Query n 0):
 lazyWinK w l aa M S s=
  ∑T,fJ aa T*ind (IsSolution w M S (Dec (tableK T) w l M S s)):=by
 unfold lazyWinK
 rw [←ait aa (callSetK M S s) (fun b=>ind (IsSolution w M S
  (Dec (tableK fun y=>if h:y∈callSetK M S s then b ⟨y,h⟩ else false) w l M S s)))]
 refine Finset.sum_congr rfl fun T _=>?_
 have ab:Dec (tableK fun y=>if h:y∈callSetK M S s then T y else false) w l M S s=
  Dec (tableK T) w l M S s:=by
  apply Gamgee.S2D.bs9
  intro k
  have af:((callInput M S s k).2.1,(callInput M S s k).2.2)∈callSetK M S s:=
   Finset.mem_image_of_mem _ (Finset.mem_univ k)
  simp only [tableK,dif_pos af]
 simp only [ab]
open scoped Classical in
theorem bri (w l:ℕ) {n a:ℕ}
 (aa:Gamgee.S2D.Mat n×MatS n a×Gamgee.S2D.Vec n×Col a→ℝ) (M:Gamgee.S2D.Mat n)
 (S:MatS n a) (U:Gamgee.S2D.Vec n) (G:Col a) (s:Fin l→QueryC n a 0):
 lazyWinC w l aa M S U G s=
  ∑T,fJ aa T*ind (IsSolutionC w M S U G (DecC (tableC T) w l M S U G s)):=by
 have af: ∀T:Gamgee.S2D.Mat n×MatS n a×Gamgee.S2D.Vec n×Col a→Bool,
  DecC (tableC fun y=>if h:y∈callSetC M S U G s then T y else false) w l M S U G s=
   DecC (tableC T) w l M S U G s:=by
  intro T
  apply Gamgee.S2D.bs_
  intro k
  have ag:((callInputC M S U G s k).2.1,(callInputC M S U G s k).2.2.1,
   (callInputC M S U G s k).2.2.2.1,(callInputC M S U G s k).2.2.2.2)∈callSetC M S U G s:=
   Finset.mem_image_of_mem _ (Finset.mem_univ k)
  simp only [tableC,dif_pos ag]
 have ab:=ait aa (callSetC M S U G s) (fun b=>ind (IsSolutionC w M S U G
  (DecC (tableC fun y=>if h:y∈callSetC M S U G s then b ⟨y,h⟩ else false) w l M S U G s)))
 simp only [af] at ab
 unfold lazyWinC
 convert ab.symm
theorem Og:I_:=by
 intro n w l aa _
 unfold vC qDecWinLazy decWin
 simp only [Gamgee.Join.VO]
 rw [DX];refine congrArg avg (funext fun M=>?_)
 rw [DX];refine congrArg avg (funext fun z=>?_)
 rw [DX];refine congrArg avg (funext fun s=>?_)
 exact brj w l aa M (pubRow z M) s
theorem Of:I9:=by
 intro n a w l aa _
 unfold vD qDecWinLazyC decWinC
 simp only [Gamgee.Join.ah0]
 rw [DX];refine congrArg avg (funext fun M=>?_)
 rw [DX];refine congrArg avg (funext fun S=>?_)
 rw [DX];refine congrArg avg (funext fun z=>?_)
 rw [DX];refine congrArg avg (funext fun s=>?_)
 exact bri w l aa M S (pubU z M) (pubG z S) s
theorem aik {α:Type*} (p:PMF α) (f g:α→PMF Bool) {η:ℝ} (aa:0≤η)
 (h: ∀a,pr (f a)≤pr (g a)+η):pr (p.bind f)≤pr (p.bind g)+η:=by
 unfold pr at*
 have ab: ∀a,f a true≤g a true+ENNReal.ofReal η:=fun a=>by
  rw [←ENNReal.ofReal_toReal (PMF.apply_ne_top (f a) true),
   ←ENNReal.ofReal_toReal (PMF.apply_ne_top (g a) true),
   ←ENNReal.ofReal_add ENNReal.toReal_nonneg aa]
  exact ENNReal.ofReal_le_ofReal (h a)
 have af:(p.bind f) true≤(p.bind g) true+ENNReal.ofReal η:=by
  rw [PMF.bind_apply,PMF.bind_apply]
  calc∑' a,p a*f a true≤ ∑' a,(p a*g a true+p a*ENNReal.ofReal η):=
   ENNReal.tsum_le_tsum fun a=>by rw [←mul_add];exact mul_le_mul_right (ab a) _
   _=_:=by rw [ENNReal.tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
 have:=ENNReal.toReal_mono
  (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,ENNReal.ofReal_ne_top⟩) af
 rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top,
  ENNReal.toReal_ofReal aa] at this
theorem brp {α:Type*} (p:PMF α) (f g:α→PMF Bool) {η:ℝ}
 (h: ∀a,|pr (f a)-pr (g a)| ≤η): |pr (p.bind f)-pr (p.bind g)| ≤η:=by
 have aa:0≤η:=(abs_nonneg _).trans (h p.support_nonempty.some)
 have ab:=aik p f g aa fun a=>by linarith [(abs_le.mp (h a)).2]
 have af:=aik p g f aa fun a=>by linarith [(abs_le.mp (h a)).1]
 rw [abs_le];constructor<;>linarith
section
variable {P:Params} {Pos Msg:Type}
theorem bq5 (C:Code Pos Msg P.a P.b) {σ:Type} (A:Adversary P Pos Msg σ) (k:ℕ)
 (M:Mat P.n) (S:Fin P.a→Vec P.n):
 |pr (BKs C A k M S)-pr (BK C A M S)| ≤Gamgee.Sampler.U P.n P.wr k^(2*P.b)-1:=by
 unfold BKs BK
 apply brp
 intro t
 rw [Gamgee.Join.N0,Gamgee.Join.N0]
 apply Gamgee.Join.dj
 intro aa
 rw [pr_bind_unif,Gamgee.Join.ahZ,Gamgee.DFR.avg_prod]
 exact Gamgee.Join.F_ P k (fun R=>pr ((A.guess t.2.2
  (enc C R (M,S) (if aa then t.2.1 else t.1))).bind fun ab=>PMF.pure (decide (ab=aa))))
  (fun _=>ye _) (fun _=>w4 _)
theorem Jg : N6 := by
 intro P Pos Msg C σ A k i M s
 have aa : |pr (BKHs (BKs C A k) k i M s) - pr (BKH (BKs C A k) i M s)| ≤
  Gamgee.Sampler.U P.n P.w k ^ (2 * P.a) - 1 := by
  unfold BKHs BKH
  rw [pr_bind_unif, pr_bind_unif]
  apply Gamgee.Join.dj
  intro u
  simp only [pr_bind_unif]
  rw [Gamgee.DFR.avg_prod]
  exact Gamgee.Join.VF P k (fun X Y => pr (BKs C A k M (fun j => if j.val < i then u j
   else if j.val = i then s else Gamgee.S M (rowsV X) (rowsV Y) j)))
   (fun _ _ => ye _) (fun _ _ => w4 _)
 have ab : |pr (BKH (BKs C A k) i M s) - pr (BKH (BK C A) i M s)| ≤
  Gamgee.Sampler.U P.n P.wr k ^ (2 * P.b) - 1 := by
  unfold BKH
  simp only [pr_bind_unif]
  exact Gamgee.Join.dj fun u => Gamgee.Join.dj fun X =>
   Gamgee.Join.dj fun Y => bq5 C A k M _
 have := Gamgee.Join.Vz aa ab
 unfold Gamgee.Join.etaK
 linarith
theorem Jf:N5:=by
 intro P Pos Msg C σ A k j M S u g
 unfold BCHs BCH
 simp only [pr_bind_unif]
 unfold Gamgee.Join.etaC
 refine Gamgee.Join.dj fun ag=>Gamgee.Join.dj fun af=>?_
 rw [Gamgee.DFR.avg_prod]
 exact Gamgee.Join.F_ P k (fun R=>pr (BC C A M S
  (fun aa=>if aa.val<j then ag aa else if aa.val=j then u
   else Gamgee.U M (rowsV R.1) (rowsV R.2) aa)
  (fun ab aa=>if aa.val<j then af aa ab else if aa.val=j then g ab
   else mask S (rowsV R.2) ab aa)))
  (fun _=>ye _) (fun _=>w4 _)
end
theorem xL {X:Type} (D:X→PMF Bool):v9 (fun x=>pr (D x)):=
 fun _=>⟨ye _,w4 _⟩
theorem zD {X:Type} {aa:X→ℝ} (h:v9 aa):v9 (fun x=>1-aa x):=
 fun x=>⟨by linarith [(h x).2],by linarith [(h x).1]⟩
theorem Oe (w:ℕ) {n:ℕ} {aa:Gamgee.S2D.Mat n×Gamgee.S2D.Vec n→ℝ}
 (h:v9 aa) (l:ℕ):0≤vC w aa l:=
 Finset.sum_nonneg fun T _=>mul_nonneg (VV h T) (Gamgee.Join.F8 _ _ _)
theorem Od (w:ℕ) {n a:ℕ}
 {aa:Gamgee.S2D.Mat n×MatS n a×Gamgee.S2D.Vec n×Col a→ℝ} (h:v9 aa) (l:ℕ):
 0≤vD w aa l:=
 Finset.sum_nonneg fun T _=>
  mul_nonneg (VV h T) (Gamgee.Join.F7 _ _ _)
theorem ain (af:I_) (w l k:ℕ) {n:ℕ}
 (aa:ℕ→Gamgee.S2D.Mat n×Gamgee.S2D.Vec n→ℝ) (ab: ∀i,v9 (aa i)) (i:ℕ)
 (ag:i<k) (x:ℝ)
 (h:x≤vC w (aa i) l∨x≤vC w (fun y=>1-aa i y) l):
 x/(2*k)≤qMixKLazy w l k aa:=by
 have e: ∀j,qDecWinLazy w (aa j) l+qDecWinLazy w (fun y=>1-aa j y) l=
  vC w (aa j) l+vC w (fun y=>1-aa j y) l:=fun j=>by
  rw [af _ _ _ _ (ab j),af _ _ _ _ (zD (ab j))]
 unfold qMixKLazy
 simp only [e]
 have ah:(0:ℝ)<2*k:=by
  have:(0:ℝ)<k:=by exact_mod_cast (by omega:0<k)
  linarith
 have ai: ∀j,0≤vC w (aa j) l+vC w (fun y=>1-aa j y) l:=fun j=>
  add_nonneg (Oe _ (ab j) _) (Oe _ (zD (ab j)) _)
 have ak:x≤vC w (aa i) l+vC w (fun y=>1-aa i y) l:=by
  have:=Oe w (ab i) l
  have:=Oe w (zD (ab i)) l
  rcases h with h|h<;>linarith
 have aj:=Finset.single_le_sum (f:=fun j=>
  vC w (aa j) l+vC w (fun y=>1-aa j y) l) (fun j _=>ai j)
  (Finset.mem_range.mpr ag)
 exact div_le_div_of_nonneg_right (ak.trans aj) ah.le
theorem aim (af:I9) (w l k:ℕ) {n a:ℕ}
 (aa:ℕ→Gamgee.S2D.Mat n×MatS n a×Gamgee.S2D.Vec n×Col a→ℝ)
 (ab: ∀i,v9 (aa i)) (i:ℕ) (ag:i<k) (x:ℝ)
 (h:x≤vD w (aa i) l∨x≤vD w (fun y=>1-aa i y) l):
 x/(2*k)≤qMixCLazy w l k aa:=by
 have e: ∀j,qDecWinLazyC w (aa j) l+qDecWinLazyC w (fun y=>1-aa j y) l=
  vD w (aa j) l+vD w (fun y=>1-aa j y) l:=fun j=>by
  rw [af _ _ _ _ _ (ab j),af _ _ _ _ _ (zD (ab j))]
 unfold qMixCLazy
 simp only [e]
 have ah:(0:ℝ)<2*k:=by
  have:(0:ℝ)<k:=by exact_mod_cast (by omega:0<k)
  linarith
 have ai: ∀j,0≤vD w (aa j) l+vD w (fun y=>1-aa j y) l:=fun j=>
  add_nonneg (Od _ (ab j) _) (Od _ (zD (ab j)) _)
 have ak:x≤vD w (aa i) l+vD w (fun y=>1-aa i y) l:=by
  have:=Od w (ab i) l
  have:=Od w (zD (ab i)) l
  rcases h with h|h<;>linarith
 have aj:=Finset.single_le_sum (f:=fun j=>
  vD w (aa j) l+vD w (fun y=>1-aa j y) l) (fun j _=>ai j)
  (Finset.mem_range.mpr ag)
 exact div_le_div_of_nonneg_right (ak.trans aj) ah.le
section
variable {P:Params} {Pos Msg:Type}
theorem Oi (D:AdvK1 P):Jj P.w (fun x=>pr (D x.1 x.2))=pr (K1_real P D):=by
 rw [Gamgee.Join.Cd];rfl
theorem Oc (D:AdvK1 P):Ja (fun x=>pr (D x.1 x.2))=pr (K1_ideal P D):=by
 rw [Gamgee.Join.Cc];rfl
theorem Oh (D:AdvC1 P):
 Jk P.wr (fun x=>pr (D x.1 (fun i=>x.2.1 i) x.2.2.1 x.2.2.2))=pr (C1_real P D):=by
 rw [Gamgee.Join.B_];rfl
theorem Ob (D:AdvC1 P):
 Jb (fun x=>pr (D x.1 (fun i=>x.2.1 i) x.2.2.1 x.2.2.2))=pr (C1_ideal P D):=by
 rw [Gamgee.Join.B9];rfl
theorem aij (D:AdvK1 P):
 (fun x:Gamgee.S2D.Mat P.n×Gamgee.S2D.Vec P.n=>1-pr (D x.1 x.2))=
  fun x=>pr (Gamgee.Join.negK D x.1 x.2):=by
 funext x;rw [Gamgee.Join.negK,Gamgee.Join.F9]
theorem aii (D:AdvC1 P):
 (fun x:Gamgee.S2D.Mat P.n×MatS P.n P.a×Gamgee.S2D.Vec P.n×Col P.a=>
  1-pr (D x.1 (fun i=>x.2.1 i) x.2.2.1 x.2.2.2))=
  fun x=>pr (Gamgee.Join.negC D x.1 (fun i=>x.2.1 i) x.2.2.1 x.2.2.2):=by
 funext x;rw [Gamgee.Join.negC,Gamgee.Join.F9]
theorem aio (aq:N8) (ao:N7) (an:N6) (al:N5)
 (aw:I_) (av:I9) (C:Code Pos Msg P.a P.b)
 (aD:Function.Injective C.layout) (ar:1≤P.w) (au:1≤P.wr) {σ:Type}
 (A:Adversary P Pos Msg σ) (N:ℝ) (ax:(P.a:ℝ)+P.b=N) (aF:0<P.a+P.b)
 (k:ℕ) (af:ℝ) (ay:af≤ |pr (CPA C A)-1/2|) (aa t:ℝ) (ag:0<aa)
 (ht:0<t) (aI:aa+t+2*Gamgee.Join.etaK P k≤af/N)
 (aH:aa+(p0 P.n-p0 P.n*p0 P.n)+t+2*Gamgee.Join.etaC P k≤af/N):
 (1-p0 P.n)*aa/4*tLoss P.n t/(2*P.a)≤
  qMixKLazy P.w (lChoice P.n aa) P.a (fun i x=>pr (BKHs (BKs C A k) k i x.1 x.2))∨
  aa/4*tLoss P.n t/(2*P.b)≤
   qMixCLazy P.wr (lChoiceC P.n aa) P.b
    (fun j x=>pr (BCHs (BC C A) k j x.1 (fun i=>x.2.1 i) x.2.2.1 x.2.2.2)):=by
 rcases Gamgee.Join.ahP C aD A N ax aF af ay with
  ⟨i,aA,aj⟩|⟨j,aE,aj⟩
 ·left
  unfold advK1 at aj
  have ai: |pr (K1_real P (BKHs (BKs C A k) k i))-pr (K1_real P (BKH (BK C A) i))| ≤
   Gamgee.Join.etaK P k:=by
   rw [Gamgee.Join.Cd,Gamgee.Join.Cd]
   exact Gamgee.Join.dj fun M=>Gamgee.Join.dj fun z=>
    an P Pos Msg C σ A k i M _
  have ah: |pr (K1_ideal P (BKHs (BKs C A k) k i))-pr (K1_ideal P (BKH (BK C A) i))| ≤
   Gamgee.Join.etaK P k:=by
   rw [Gamgee.Join.Cc,Gamgee.Join.Cc]
   exact Gamgee.Join.dj fun M=>Gamgee.Join.dj fun v=>
    an P Pos Msg C σ A k i M v
  have aG:=abs_le.mp ai
  have aB:=abs_le.mp ah
  have ab:=Gamgee.Join.VI (BKHs (BKs C A k) k i)
  refine ain aw _ _ _ _ (fun i=>xL _) i aA _ ?_
  beta_reduce
  rcases abs_cases (pr (K1_real P (BKH (BK C A) i))-pr (K1_ideal P (BKH (BK C A) i))) with
   ⟨ak,_⟩|⟨ak,_⟩
  ·left
   refine aq P.n P.w ar P.hw _ (xL _) aa t ag ht ?_
   rw [Oi,Oc]
   linarith
  ·right
   refine aq P.n P.w ar P.hw _ (zD (xL _)) aa t ag ht ?_
   rw [aij,Oi,Oc,ab.1,ab.2]
   linarith
 ·right
  unfold advC1 at aj
  have ai: |pr (C1_real P (BCHs (BC C A) k j))-pr (C1_real P (BCH (BC C A) j))| ≤
   Gamgee.Join.etaC P k:=by
   rw [Gamgee.Join.B_,Gamgee.Join.B_]
   exact Gamgee.Join.dj fun M=>Gamgee.Join.dj fun S=>
    Gamgee.Join.dj fun z=>al P Pos Msg C σ A k j M _ _ _
  have ah: |pr (C1_ideal P (BCHs (BC C A) k j))-pr (C1_ideal P (BCH (BC C A) j))| ≤
   Gamgee.Join.etaC P k:=by
   rw [Gamgee.Join.B9,Gamgee.Join.B9]
   exact Gamgee.Join.dj fun M=>Gamgee.Join.dj fun S=>
    Gamgee.Join.dj fun v=>Gamgee.Join.dj fun g=>al P Pos Msg C σ A k j M _ _ _
  have aG:=abs_le.mp ai
  have aB:=abs_le.mp ah
  have ab:=Gamgee.Join.VH (BCHs (BC C A) k j)
  refine aim av _ _ _ _ (fun i=>xL _) j aE _ ?_
  beta_reduce
  rcases abs_cases (pr (C1_real P (BCH (BC C A) j))-pr (C1_ideal P (BCH (BC C A) j))) with
   ⟨ak,_⟩|⟨ak,_⟩
  ·left
   refine ao P.n P.a P.wr au P.hwr _ (xL _) aa t ag ht ?_
   rw [Oh,Ob]
   linarith
  ·right
   refine ao P.n P.a P.wr au P.hwr _ (zD (xL _)) aa t ag ht ?_
   rw [aii,Oh,Ob,ab.1,ab.2]
   linarith
end
set_option linter.constructorNameAsVariable false in
theorem brb (ak:N8) (aj:N7) (ai:N6)
 (ah:N5) (ag:I_) (af:I9):Gamgee128QSearch:=by
 intro α e W aa ab al ao aw
 have an:aa≤ |pr (CPA (code128 α e) (shadow W))-1/2| :=by
  rw [pr,Oa];exact al
 have av:=Gamgee.Join.VC
 have au:=Gamgee.Join.NZ
 have ax:=Gamgee.Join.I7 P128.n
 have aq:(2:ℝ)*(2/2^98)≤1/2^95:=by norm_num
 have ar:(2:ℝ)*(1/2^98)≤1/2^95:=by norm_num
 have ht:0<p0 P128.n:=by unfold p0;positivity
 unfold qLoss128 qaccK qaccC
 exact aio ak aj ai ah ag af (code128 α e) Gamgee.CPA.K8 (by decide)
  (by decide) (shadow W) 176 Gamgee.Join.ahJ (by decide) 128 aa an ab (p0 P128.n) ao
  (by with_reducible exact ht) (by linarith) (by linarith)
set_option linter.constructorNameAsVariable false in
theorem bq_ (h:Gamgee128QSearch):Ga:=by
 intro α e W aa ao an ag aj ai al ak
 by_contra af
 have ah:aa+(p0 P128.n-p0 P128.n*p0 P128.n)+p0 P128.n+1/2^95≤
  |(qCPAWin W (code128 α e)).toReal-1/2| /176:=by
  have:=not_lt.mp af;rw [le_div_iff₀ (by norm_num)];linarith
 rcases h α e W _ aa le_rfl ag (by with_reducible exact ah) with ab|ab
 ·linarith
 ·linarith
set_option linter.constructorNameAsVariable false in
theorem ail:bq3:=by
 intro ak aj ai ah ag af
 have aa:Gamgee128QSearch:=brb ak aj ai ah ag af
 have ab:Ga:=by with_reducible exact bq_ aa
 with_reducible exact And.intro aa ab
set_option linter.constructorNameAsVariable false in
theorem bNa:Gamgee128QSearch:=by
 have h:=ail Ji Jh Jg Jf Og Of
 with_reducible exact h.1
set_option linter.constructorNameAsVariable false in
theorem bq9:Ga:=by
 have h:=ail Ji Jh Jg Jf Og Of
 with_reducible exact h.2
end Gamgee.Quantum
end
section
namespace Gamgee.Fam
open Gamgee.CPA (Params Code Adversary CPA pr)
open Gamgee.S2D (p0 lChoice lChoiceC)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC etaK etaC)
open Gamgee.Quantum (TwoStageWeights shadow qCPAWin qMixKLazy qMixCLazy BKHs BKs BCHs tLoss)
open Gamgee.DFR.Asym (famParams RM)
theorem Vm (F:FamSpec) (h:Gamgee.DFR.Asym.Bv F.G):F.ii:=by
 intro q ai hq
 simp only [FamSpec.layout,Prod.mk.injEq] at hq
 obtain ⟨ah,af⟩:=hq
 have aa:=F.blkCol.injective af
 simp only [Prod.mk.injEq] at aa
 obtain ⟨ab,ag⟩:=aa
 exact Prod.ext ab (h q.2 ai.2 ag ah)
theorem agU (F:FamSpec) (r:ℕ) (hG:F.G=famParams r):F.ii:=by
 apply Vm
 have aa: ∀G,G=famParams r→Gamgee.DFR.Asym.Bv G:=by
  intro G h;subst h;exact RM r
 exact aa F.G hG
theorem ahw (F:FamSpec) (r:ℕ) (hG:F.G=famParams r):F.P.w=66*r:=by
 rw [DL F r hG];rfl
theorem ahx (F:FamSpec) (r:ℕ) (hG:F.G=famParams r):F.P.wr=66*r:=by
 rw [DL F r hG];rfl
theorem Vn (F:FamSpec) (r:ℕ) (hG:F.G=famParams r):F.P.b=90*r:=by
 rw [DL F r hG];show 30*r*3=90*r;ring
theorem ahv (F:FamSpec) (r:ℕ) (hG:F.G=famParams r):0<F.P.a:=by
 rw [DL F r hG]
 show 0<(2^(7+Nat.clog 2 r+1)+2)/3
 have:2^8≤2^(7+Nat.clog 2 r+1):=Nat.pow_le_pow_right (by norm_num) (by omega)
 omega
theorem bpq (F:FamSpec) (r:ℕ) (aa:1≤r) (hG:F.G=famParams r):
 F.P.a≤512*r:=by
 rw [DL F r hG];exact agI r aa
theorem Vl (P:Params) (k:ℕ):0≤etaK P k:=by
 unfold etaK
 have aa:=one_le_pow₀ (n:=2*P.a) (Gamgee.Sampler.one_le_U (n:=P.n) (w:=P.w) k P.hw)
 have ab:=one_le_pow₀ (n:=2*P.b) (Gamgee.Sampler.one_le_U (n:=P.n) (w:=P.wr) k P.hwr)
 linarith
theorem Vk (P:Params) (k:ℕ):0≤etaC P k:=by
 unfold etaC
 have aa:=one_le_pow₀ (n:=2*P.b) (Gamgee.Sampler.one_le_U (n:=P.n) (w:=P.wr) k P.hwr)
 linarith
theorem ahu (F:FamSpec) (r:ℕ) (af:1≤r) (hG:F.G=famParams r):
 2*etaK F.P (famWidth r)+2*etaC F.P (famWidth r)≤1/2^(60*r+33):=by
 rw [DL F r hG]
 have ab:=bnU r af
 have aa:=bnT r af
 have ht:(0:ℝ)<2^(60*r+33):=by positivity
 have ag:(2:ℝ)^(60*r+35)=2^(60*r+33)*4:=by
  rw [show 60*r+35=(60*r+33)+2 by ring,pow_add];norm_num
 have ah:(2:ℝ)^(60*r+38)=2^(60*r+33)*32:=by
  rw [show 60*r+38=(60*r+33)+5 by ring,pow_add];norm_num
 rw [ag] at ab;rw [ah] at aa
 generalize (2:ℝ)^(60*r+33)=T at ab aa ht⊢
 have e:2*(1/(T*4))+2*(1/(T*32))≤1/T:=by
  have:2*(1/(T*4))+2*(1/(T*32))=(9/16)*(1/T):=by
   field_simp;ring
  rw [this]
  have:0<1/T:=by positivity
  linarith
 calc 2*etaK (IW r) (famWidth r)+2*etaC (IW r) (famWidth r)
  ≤2*(1/(T*4))+2*(1/(T*32)):=by linarith
  _≤1/T:=e
section
attribute [local irreducible] Gamgee.S2D.p0
end
theorem bpr (F:FamSpec) (aj:F.ii) (au:1≤F.P.w)
 (av:1≤F.P.wr) (ay:0<F.P.a) (aB:0<F.P.b) (α:F.S)
 (e:F.S≃ReedMuller.code F.G.m F.G.mult) (W:TwoStageWeights F.P F.Pos F.Msg) (k:ℕ)
 (ai ah:ℝ) (aI:etaK F.P k≤ai) (aH:etaC F.P k≤ah) (aa ag af:ℝ) (ao:0<aa)
 (ar:qMixKLazy F.P.w (lChoice F.P.n aa) F.P.a (searchQaccK F k α e W)≤ag)
 (aq:qMixCLazy F.P.wr (lChoiceC F.P.n aa) F.P.b (searchQaccC F k α e W)≤af)
 (aF:ag<(1-p0 F.P.n)*aa/4*tLoss F.P.n (p0 F.P.n)/(2*F.P.a))
 (aE:af<aa/4*tLoss F.P.n (p0 F.P.n)/(2*F.P.b)):
 |(qCPAWin W (F.code α e)).toReal-1/2| <
  (F.P.a+F.P.b)*(aa+(p0 F.P.n-p0 F.P.n*p0 F.P.n)+p0 F.P.n+2*ai+2*ah):=by
 have aG:=Gamgee.Join.I7 F.P.n
 have ax:=Vl F.P k
 have aw:=Vk F.P k
 have ak:(0:ℝ)<F.P.a+F.P.b:=by positivity
 have ht:0<p0 F.P.n:=by unfold p0;positivity
 by_contra an
 push Not at an
 set ab:= |(qCPAWin W (F.code α e)).toReal-1/2|with aA
 have aD:aa+(p0 F.P.n-p0 F.P.n*p0 F.P.n)+p0 F.P.n+2*ai+2*ah≤
  ab/(F.P.a+F.P.b):=by
  rw [le_div_iff₀ ak];linarith
 have al:ab≤ |pr (CPA (F.code α e) (shadow W))-1/2| :=by
  rw [pr,Gamgee.Quantum.Oa]
 rcases Gamgee.Quantum.aio Gamgee.Quantum.Ji Gamgee.Quantum.Jh
  Gamgee.Quantum.Jg Gamgee.Quantum.Jf Gamgee.Quantum.Og
  Gamgee.Quantum.Of (F.code α e) aj au av (shadow W)
  (F.P.a+F.P.b) rfl (by omega) k ab al aa (p0 F.P.n) ao ht
  (by linarith) (by linarith) with h|h
 ·have:(1-p0 F.P.n)*aa/4*tLoss F.P.n (p0 F.P.n)/(2*F.P.a)≤ag:=
  h.trans ar
  linarith
 ·have:aa/4*tLoss F.P.n (p0 F.P.n)/(2*F.P.b)≤af:=h.trans aq
  linarith
section
attribute [local irreducible] Gamgee.S2D.p0
end
theorem bpt {P:Params} {Pos Msg:Type} (C:Code Pos Msg P.a P.b) (ao:1≤P.w)
 {σ:Type} {c1 c2:ℕ} (A:CoinAdversary P Pos Msg σ c1 c2) (k:ℕ) {ah:ℕ}
 (ab:Coin ah≃CoinsK P k c1 c2) (aa:ℝ) (al:0<aa) (ag:ℝ)
 (ar:mixWinK P.w (lChoice P.n aa) P.a (DKc C A k ab)≤ag)
 (au:ag<(1-p0 P.n)*aa/4/(2*P.a)):
 ∀i<P.a,Gamgee.CPA.advK1 P (Gamgee.CPA.BKH (Gamgee.CPA.BK C A.toAdv) i)<
  aa+2*etaK P k:=by
 intro i an
 by_contra af
 push Not at af
 obtain ⟨ai,aj⟩:=Gamgee.Join.VM C A k ab i
 have aq:=Gamgee.Join.NY _ _ _ _ _ ai aj
 have ak:=Gamgee.Join.ahM ao (DKc C A k ab i) aa al
  (by unfold Gamgee.CPA.advK1 at af;linarith)
 have:=Gamgee.Join.ahS _ _ _ _ i an _ ak
 linarith
theorem bps {P:Params} {Pos Msg:Type} (C:Code Pos Msg P.a P.b) (ao:1≤P.wr)
 {σ:Type} {c1 c2:ℕ} (A:CoinAdversary P Pos Msg σ c1 c2) (k:ℕ) {ah:ℕ}
 (ab:Coin ah≃CoinsC P k c1 c2) (aa:ℝ) (al:0<aa) (ag:ℝ)
 (ar:mixWinC P.wr (lChoiceC P.n aa) P.b (DCc C A k ab)≤ag)
 (au:ag<aa/4/(2*P.b)):
 ∀j<P.b,Gamgee.CPA.advC1 P (Gamgee.CPA.BCH (Gamgee.CPA.BC C A.toAdv) j)<
  aa+(p0 P.n-p0 P.n*p0 P.n)+2*etaC P k:=by
 intro j an
 by_contra af
 push Not at af
 obtain ⟨ai,aj⟩:=Gamgee.Join.VL C A k ab j
 have aq:=Gamgee.Join.NY _ _ _ _ _ ai aj
 have ak:=Gamgee.Join.ahL ao (DCc C A k ab j) aa al
  (by unfold Gamgee.CPA.advC1 at af;linarith)
 have:=Gamgee.Join.ahR _ _ _ _ j an _ ak
 linarith
open Gamgee.Quantum in
theorem ahz {P:Params} {Pos Msg:Type} (C:Code Pos Msg P.a P.b) (ah:1≤P.w)
 {σ:Type} (A:Adversary P Pos Msg σ) (k:ℕ) (aa t ai:ℝ) (af:0<aa) (ht:0<t)
 (ar:qMixKLazy P.w (lChoice P.n aa) P.a (fun i x=>pr (BKHs (BKs C A k) k i x.1 x.2))≤ai)
 (av:ai<(1-p0 P.n)*aa/4*tLoss P.n t/(2*P.a)):
 ∀i<P.a,Gamgee.CPA.advK1 P (Gamgee.CPA.BKH (Gamgee.CPA.BK C A) i)<
  aa+t+2*etaK P k:=by
 intro i an
 by_contra ab
 push Not at ab
 unfold Gamgee.CPA.advK1 at ab
 have ak: |pr (Gamgee.CPA.K1_real P (BKHs (BKs C A k) k i))-
  pr (Gamgee.CPA.K1_real P (Gamgee.CPA.BKH (Gamgee.CPA.BK C A) i))| ≤etaK P k:=by
  rw [Gamgee.Join.Cd,Gamgee.Join.Cd]
  exact Gamgee.Join.dj fun M=>Gamgee.Join.dj fun z=>
   Jg P Pos Msg C σ A k i M _
 have aj: |pr (Gamgee.CPA.K1_ideal P (BKHs (BKs C A k) k i))-
  pr (Gamgee.CPA.K1_ideal P (Gamgee.CPA.BKH (Gamgee.CPA.BK C A) i))| ≤etaK P k:=by
  rw [Gamgee.Join.Cc,Gamgee.Join.Cc]
  exact Gamgee.Join.dj fun M=>Gamgee.Join.dj fun v=>
   Jg P Pos Msg C σ A k i M v
 have au:=abs_le.mp ak
 have aq:=abs_le.mp aj
 have ag:=Gamgee.Join.VI (BKHs (BKs C A k) k i)
 have ao:(1-p0 P.n)*aa/4*tLoss P.n t/(2*P.a)≤
  qMixKLazy P.w (lChoice P.n aa) P.a (fun i x=>pr (BKHs (BKs C A k) k i x.1 x.2)):=by
  refine ain Og _ _ _ _ (fun i=>xL _) i an _ ?_
  rcases abs_cases (pr (Gamgee.CPA.K1_real P (Gamgee.CPA.BKH (Gamgee.CPA.BK C A) i))-
   pr (Gamgee.CPA.K1_ideal P (Gamgee.CPA.BKH (Gamgee.CPA.BK C A) i))) with
   ⟨al,_⟩|⟨al,_⟩
  ·left
   refine Ji P.n P.w ah P.hw _ (xL _) aa t af ht ?_
   rw [Oi,Oc]
   linarith
  ·right
   refine Ji P.n P.w ah P.hw _ (zD (xL _)) aa t af ht ?_
   rw [aij,Oi,Oc,ag.1,ag.2]
   linarith
 linarith
open Gamgee.Quantum in
theorem ahy {P:Params} {Pos Msg:Type} (C:Code Pos Msg P.a P.b) (ah:1≤P.wr)
 {σ:Type} (A:Adversary P Pos Msg σ) (k:ℕ) (aa t ai:ℝ) (af:0<aa) (ht:0<t)
 (ar:qMixCLazy P.wr (lChoiceC P.n aa) P.b
  (fun j x=>pr (BCHs (Gamgee.CPA.BC C A) k j x.1 (fun i=>x.2.1 i) x.2.2.1 x.2.2.2))≤ai)
 (av:ai<aa/4*tLoss P.n t/(2*P.b)):
 ∀j<P.b,Gamgee.CPA.advC1 P (Gamgee.CPA.BCH (Gamgee.CPA.BC C A) j)<
  aa+(p0 P.n-p0 P.n*p0 P.n)+t+2*etaC P k:=by
 intro j an
 by_contra ab
 push Not at ab
 unfold Gamgee.CPA.advC1 at ab
 have ak: |pr (Gamgee.CPA.C1_real P (BCHs (Gamgee.CPA.BC C A) k j))-
  pr (Gamgee.CPA.C1_real P (Gamgee.CPA.BCH (Gamgee.CPA.BC C A) j))| ≤etaC P k:=by
  rw [Gamgee.Join.B_,Gamgee.Join.B_]
  exact Gamgee.Join.dj fun M=>Gamgee.Join.dj fun S=>
   Gamgee.Join.dj fun z=>Jf P Pos Msg C σ A k j M _ _ _
 have aj: |pr (Gamgee.CPA.C1_ideal P (BCHs (Gamgee.CPA.BC C A) k j))-
  pr (Gamgee.CPA.C1_ideal P (Gamgee.CPA.BCH (Gamgee.CPA.BC C A) j))| ≤etaC P k:=by
  rw [Gamgee.Join.B9,Gamgee.Join.B9]
  exact Gamgee.Join.dj fun M=>Gamgee.Join.dj fun S=>
   Gamgee.Join.dj fun v=>Gamgee.Join.dj fun g=>
    Jf P Pos Msg C σ A k j M _ _ _
 have au:=abs_le.mp ak
 have aq:=abs_le.mp aj
 have ag:=Gamgee.Join.VH (BCHs (Gamgee.CPA.BC C A) k j)
 have ao:aa/4*tLoss P.n t/(2*P.b)≤qMixCLazy P.wr (lChoiceC P.n aa) P.b
  (fun j x=>pr (BCHs (Gamgee.CPA.BC C A) k j x.1 (fun i=>x.2.1 i) x.2.2.1 x.2.2.2)):=by
  refine aim Of _ _ _ _ (fun i=>xL _) j an _ ?_
  rcases abs_cases (pr (Gamgee.CPA.C1_real P (Gamgee.CPA.BCH (Gamgee.CPA.BC C A) j))-
   pr (Gamgee.CPA.C1_ideal P (Gamgee.CPA.BCH (Gamgee.CPA.BC C A) j))) with
   ⟨al,_⟩|⟨al,_⟩
  ·left
   refine Jh P.n P.a P.wr ah P.hwr _ (xL _) aa t af ht ?_
   rw [Oh,Ob]
   linarith
  ·right
   refine Jh P.n P.a P.wr ah P.hwr _ (zD (xL _)) aa t af ht ?_
   rw [aii,Oh,Ob,ag.1,ag.2]
   linarith
 linarith
section
variable (F:FamSpec) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
 (xofBytes:F.Th→F.EncBytes) (hek:F.PKs→F.Sd)
end
def US:Prop:=
 ∀(F:FamSpec) (t:ℕ),Fintype.card F.MsgSym=2^t→
  ∀(α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (xofBytes:F.Th→F.EncBytes)
   (hek:F.PKs→F.Sd) (A:F.SeededAdversary) (ag:ℕ) (ah:A.Coins≃Coin ag)
   (af ab aa qRow:ℕ),
   searchFairTape F A ah→
   (∀ω,F.gameJointBounded (A.run ω) af)→(∀ω,F.gameRejectionBounded (A.run ω) ab)→
   (∀ω,searchDecapsBounded F (A.run ω) aa)→(∀ω,F.gameRowBounded (A.run ω) qRow)→
   searchC1 F t+(ag+searchC2 F af ab aa qRow)≤ag+(1+af+ab+aa+qRow)*
    (F.P.n^2+F.sdBits+max F.sdBits F.thetaBits+F.saltBits+2*t*F.G.k)∧
    (searchCpaBProg F α e xofBytes hek t qRow A ah af ab aa).toAdv=
     Gamgee.FO.SP (F.cpaB α e xofBytes hek qRow A)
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
 JointBounded RejectionBounded)
open Gamgee.CPA (KeyRows Rand Mat pr coin advK1 advC1 BKH BK BCH BC)
open Gamgee.FO (kgMS encPMS cpaMS cpaAdv SP DE)
open Gamgee.HQCRelation (unif)
open Gamgee.CCA (onFst onSnd)
local notation "U" =>Cslib.Probability.PMF.uniformOfFintype
namespace CcaProofs
theorem IF (T : Type) [Fintype T] [Nonempty T] : unif T = U T := by
  ext t
  simp [unif, PMF.ofFintype_apply, Cslib.Probability.PMF.uniformOfFintype_apply]
theorem aff (T:Type) [Fintype T] [Nonempty T]:
 ProbComp.eval (ProbComp.uniform T)=unif T:=by
 rw [ProbComp.eval_uniform,IF]
end CcaProofs
namespace FamSpec
variable (F:FamSpec)
theorem afq:F.Np:=by
 intro ah α e ai σ B ab aa ag af
 exact (Gamgee.FO.blw (F.code α e) ai B).trans (add_le_add le_rfl
  (Gamgee.CPA.Rw (C:=F.code α e) (Gamgee.CPA.K5 _)
   (Gamgee.CPA.K6 _) (Gamgee.CPA.K4 _) (Gamgee.CPA.K3 _) Gamgee.CPA.K7
   Gamgee.CPA.K2 ah (SP B) ab aa ag af))
theorem afs:F.Nq:=by
 intro ε aa xofBytes D
 have ab:=F.afn aa D
 unfold Gamgee.FO.zw xofAdv Gamgee.FO.AC Gamgee.FO.BV FamSpec.prgEnc
 exact (abs_sub_le _ (pr ((unif F.EncBytes).bind fun b=>D (F.sampEnc b))) _).trans
  (add_le_add le_rfl ab)
section
variable (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (xofBytes:F.Th→F.EncBytes)
theorem bl4:ProbComp.eval (F.pke α e xofBytes).keyGen=kgMS F.P F.Sd:=by
 simp only [FamSpec.pke,kgMS,ProbComp.eval_bind,ProbComp.eval_pure,
  CcaProofs.aff]
theorem bl3 (pk:F.PK) (m:F.Msg):
 ProbComp.eval ((F.pke α e xofBytes).encrypt pk m)=
  encPMS (F.code α e) (F.prgEnc xofBytes) pk m:=by
 simp only [ExplicitCoinPKE.encrypt,FamSpec.pke,encPMS,ProbComp.eval_bind,
  ProbComp.eval_pure,CcaProofs.aff]
variable {σ:Type} (B:TwoStage F.PK (MessagePair F.Msg) F.CT Bool σ)
noncomputable def IG (b:Bool):PMF Bool:=
 (kgMS F.P F.Sd).bind fun aa=>((F.gameToCpaAttacker B).choose aa.1).bind fun t=>
  (encPMS (F.code α e) (F.prgEnc xofBytes) aa.1 (if b then t.2.1 else t.1)).bind fun c=>
   (F.gameToCpaAttacker B).guess t.2.2 c
theorem afr (b:Bool):
 ProbComp.eval ((F.pke α e xofBytes).toPKE.cpaExperiment (fun _ _ _=>true) B b)=
  F.IG α e xofBytes B b:=by
 rw [PKE.eval_cpaExperiment]
 change Game.withSetup (PMF.map Prod.fst (ProbComp.eval (F.pke α e xofBytes).keyGen)) _=_
 rw [bl4]
 cases b<;>
  simp [Game.withSetup,IG,FamSpec.gameToCpaAttacker,PMF.bind_map,eval_lrExperiment,
   ExplicitCoinPKE.toPKE,bl3,Function.comp_def]
theorem bl2 :
    cpaMS (F.code α e) (F.prgEnc xofBytes) (F.gameToCpaAttacker B) =
      (U Bool).bind fun b => (F.IG α e xofBytes B b).map fun g => g == b := by
  unfold cpaMS IG coin
  rw [CcaProofs.IF]
  simp only [PMF.map_bind]
  rw [PMF.bind_comm (U Bool) (kgMS F.P F.Sd)]
  congr 1; funext af
  rw [PMF.bind_comm (U Bool)]
  refine congrArg _ (funext fun t => congrArg _ (funext fun ab => congrArg _ (funext fun c => ?_)))
  rw [PMF.map]
  refine congrArg _ (funext fun aa => ?_)
  cases aa <;> cases ab <;> rfl
end
theorem afp:F.No:=by
 intro α e xofBytes σ B
 have h:=Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
  (F.IG α e xofBytes B)
 rw [←F.bl2] at h
 unfold ExplicitCoinPKE.cpaAdvantage Experiment.advantage
 rw [F.afr,F.afr,h,NNReal.coe_mul,
  Game.coe_guessingAdvantage]
 rfl
theorem afv (A : F.SeededAdversary) (qRow n : ℕ) (c : F.gameSQuery → ℕ)
    (ab : F.gameSQuery ⊕ F.Sd → ℕ) (af : ∀ q, c q ≤ ab (.inl q)) (ω : (F.Prog qRow A).Coins)
    (aa : KEM.Challenge F.PK (Ciphertext F.CT F.Salt) F.Sd)
    (h : OracleComp.IsCostBounded ab (A.run ω.1 ⟨(aa.pk.1, aa.pk.2.2), aa.ct, aa.key⟩) n) :
    OracleComp.IsCostBounded c ((F.Prog qRow A).run ω aa) n := by
  show OracleComp.IsCostBounded c (StateT.run' _ []) n
  rw [StateT.run', OracleComp.isCostBounded_map_iff]
  refine OracleComp.IsCostBounded.run_interpret (fun q L => ?_) h []
  rcases q with q | s
  · have hq := (OracleComp.IsCostBounded.query (cost := c) (spec := F.gameSResponse) q).bind
      fun a => OracleComp.IsCostBounded.pure (cost := c) (a, L) 0
    exact hq.mono (af q)
  · exact OracleComp.IsCostBounded.pure _ _
theorem aft:F.Uv:=by
 intro A qRow af ab ω aa
 exact F.afv A qRow af _ F.gameJointCost (fun _=>le_rfl) ω aa (ab ω.1 _)
theorem afu:F.Uw:=by
 intro A qRow af ab ω aa
 exact F.afv A qRow af _ F.gameRejectionCost (fun _=>le_rfl) ω aa (ab ω.1 _)
end FamSpec
namespace CcaProofs
def Ut {V:Type} {q:ℕ} (j:Fin q):(Fin q→V)×V≃(Fin q→V)×V where
 toFun p:=(Function.update p.1 j p.2,p.1 j)
 invFun p:=(Function.update p.1 j p.2,p.1 j)
 left_inv p:=by simp
 right_inv p:=by simp
theorem blE {V γ : Type} [Fintype V] [Nonempty V] {q : ℕ} (j : Fin q)
    (G : V → (Fin q → V) → PMF γ) (hG : ∀ N T X, G N (Function.update T j X) = G N T) :
    (U (Fin q → V)).bind (fun T => G (T j) T) =
      (U V).bind fun N => (U (Fin q → V)).bind fun T => G N T := by
  have aa : ((U V).bind fun N => (U (Fin q → V)).bind fun T => G N T) =
      (U V).bind fun N => (U (Fin q → V)).bind fun T => G N (Function.update T j N) := by
    simp only [hG]
  rw [aa, PMF.bind_comm]
  have ab : ((U (Fin q → V)).bind fun T => (U V).bind fun N => G N (Function.update T j N)) =
      (U ((Fin q → V) × V)).bind fun p => G p.2 (Function.update p.1 j p.2) := by
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have af : ((U ((Fin q → V) × V)).bind fun p => G p.2 (Function.update p.1 j p.2)) =
      ((U ((Fin q → V) × V)).map (Ut j)).bind fun p => G (p.1 j) p.1 := by
    rw [PMF.bind_map]
    congr 1
    funext p
    simp [Ut]
  have ag : (U ((Fin q → V) × V)).map (Ut j) = U ((Fin q → V) × V) :=
    Cslib.Probability.PMF.uniformOfFintype_map_equiv _
  rw [ab, af, ag, ← Cslib.Probability.PMF.uniformOfFintype_prod]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.bind_const]
theorem blA {α β γ:Type} (p:PMF α) (q:PMF β) (f:α×β→PMF γ):
 (p.bind fun a=>q.bind fun b=>PMF.pure (a,b)).bind f=
  p.bind fun a=>q.bind fun b=>f (a,b):=by
 simp only [PMF.bind_bind,PMF.pure_bind]
variable (F:FamSpec)
abbrev fI:=List (F.Sd×Mat F.P.n)
theorem afh {s : F.Sd} {N : Mat F.P.n} :
 ∀ {L : fI F} (R : fI F), L.lookup s = some N → (L ++ R).lookup s = some N
 | [], _, h => by simp [List.lookup] at h
 | (k, b) :: L, R, h => by
  simp only [List.cons_append, List.lookup] at h ⊢
  cases aa : (s == k) with
  | true => simp only [aa] at h ⊢; exact h
  | false => simp only [aa] at h ⊢; exact afh R h
theorem Ur {s : F.Sd} :
 ∀ {L : fI F} (R : fI F), L.lookup s = none → (L ++ R).lookup s = R.lookup s
 | [], _, _ => rfl
 | (k, b) :: L, R, h => by
  simp only [List.cons_append, List.lookup] at h ⊢
  cases aa : (s == k) with
  | true => simp only [aa] at h; exact absurd h (by simp)
  | false => simp only [aa] at h ⊢; exact Ur R h
theorem blL (s:F.Sd) (M:Mat F.P.n):[(s,M)].lookup s=some M:=by
 simp [List.lookup]
theorem afi {s t:F.Sd} (N:Mat F.P.n) (L:fI F) (h:s≠t):
 ((t,N)::L).lookup s=L.lookup s:=by
 have aa:(s==t)=false:=by simpa using h
 simp only [List.lookup,aa]
theorem blK {s t:F.Sd} (M:Mat F.P.n) (h:s≠t):
 [(t,M)].lookup s=none:=by
 rw [afi F _ _ h];rfl
section
variable (qRow:ℕ) (T:Fin qRow→Mat F.P.n) (seedEk:F.Sd) (M:Mat F.P.n)
theorem Nj (L:fI F):F.gameProgRow qRow T seedEk M seedEk L=(M,L):=by
 simp [FamSpec.gameProgRow]
theorem Nk {s:F.Sd} {L:fI F} {N:Mat F.P.n} (ab:s≠seedEk)
 (aa:L.lookup s=some N):F.gameProgRow qRow T seedEk M s L=(N,L):=by
 simp [FamSpec.gameProgRow,ab,aa]
theorem Ni {s:F.Sd} {L:fI F} (af:s≠seedEk) (ab:L.lookup s=none)
 (aa:L.length<qRow):
 F.gameProgRow qRow T seedEk M s L=(T ⟨L.length,aa⟩,(s,T ⟨L.length,aa⟩)::L):=by
 simp [FamSpec.gameProgRow,af,ab,aa]
theorem Us {s:F.Sd} {L:fI F} (af:s≠seedEk) (aa:L.lookup s=none)
 (ab: ¬L.length<qRow):F.gameProgRow qRow T seedEk M s L=(0,(s,0)::L):=by
 simp [FamSpec.gameProgRow,af,aa,ab]
theorem blJ (s:F.Sd) (L:fI F):
 L.length≤(F.gameProgRow qRow T seedEk M s L).2.length:=by
 by_cases aa:s=seedEk
 ·subst aa;rw [Nj]
 ·cases ab:L.lookup s with
  |some N=>rw [Nk F qRow T seedEk M aa ab]
  |none=>
   by_cases af:L.length<qRow
   ·rw [Ni F qRow T seedEk M aa ab af];simp
   ·rw [Us F qRow T seedEk M aa ab af];simp
theorem blM (af : Fin qRow → Mat F.P.n) (s : F.Sd) (L : fI F)
 (ah : ∀ i : Fin qRow, L.length ≤ i.val → T i = af i) :
 F.gameProgRow qRow T seedEk M s L = F.gameProgRow qRow af seedEk M s L := by
 by_cases aa : s = seedEk
 · subst aa; rw [Nj, Nj]
 · cases ab : L.lookup s with
  | some N =>
   rw [Nk F qRow T seedEk M aa ab, Nk F qRow af seedEk M aa ab]
  | none =>
   by_cases ag : L.length < qRow
   · rw [Ni F qRow T seedEk M aa ab ag, Ni F qRow af seedEk M aa ab ag,
    ah ⟨L.length, ag⟩ le_rfl]
   · rw [Us F qRow T seedEk M aa ab ag, Us F qRow af seedEk M aa ab ag]
end
theorem afg {s:F.Sd} {L:fI F} {N:Mat F.P.n} (aa:L.lookup s=some N):
 F.gameLazyRow s L=PMF.pure (N,L):=by
 simp [FamSpec.gameLazyRow,aa]
theorem blI {s : F.Sd} {L : fI F} (aa : L.lookup s = none) :
    F.gameLazyRow s L = (U (Mat F.P.n)).map fun N => (N, (s, N) :: L) := by
  simp [FamSpec.gameLazyRow, aa, IF]
section
variable {σ:Type}
noncomputable abbrev afj (qRow:ℕ) (T:Fin qRow→Mat F.P.n) (seedEk:F.Sd)
 (M:Mat F.P.n):=
 OracleComp.sumHandler (m:=StateT (fI F) (OracleComp F.gameSResponse))
  (fun q=>StateT.lift (OracleComp.query q))
  (fun s=>modifyGet (F.gameProgRow qRow T seedEk M s))
noncomputable abbrev AD (h:(q:F.gameSQuery)→StateT σ PMF (F.gameSResponse q))
 (f:F.Sd→fI F→Mat F.P.n×fI F):=
 OracleComp.sumHandler (m:=StateT (σ×fI F) PMF) (fun q=>onFst (h q))
  (fun s=>onSnd (fun L=>PMF.pure (f s L)))
noncomputable abbrev yp (h:(q:F.gameSQuery)→StateT σ PMF (F.gameSResponse q))
 (qRow:ℕ) (T:Fin qRow→Mat F.P.n) (seedEk:F.Sd) (M:Mat F.P.n):=
 AD F h (F.gameProgRow qRow T seedEk M)
noncomputable abbrev FR (h:(q:F.gameSQuery)→StateT σ PMF (F.gameSResponse q)):=
 OracleComp.sumHandler (m:=StateT (σ×fI F) PMF) (fun q=>onFst (h q))
  (fun s=>onSnd (F.gameLazyRow s))
theorem blN {β:Type}
 (h:(q:F.gameSQuery)→StateT σ PMF (F.gameSResponse q))
 (f:F.Sd→fI F→Mat F.P.n×fI F) (ab:OracleComp F.gameSeededSpec β)
 (L:fI F) (st:σ):
 (OracleComp.interpret h
  ((OracleComp.interpret
   (OracleComp.sumHandler (m:=StateT (fI F) (OracleComp F.gameSResponse))
    (fun q=>StateT.lift (OracleComp.query q)) (fun s=>modifyGet (f s))) ab).run L)).run
   st=
 ((OracleComp.interpret (AD F h f) ab).run (st,L)).map
  (fun p=>((p.1,p.2.2),p.2.1)):=by
 induction ab using OracleComp.induction generalizing L st with
 |pure a=>
  simp [StateT.run_pure]
 |query_bind q cont aa=>
  rw [PFunctor.FreeM.bind_eq_bind]
  cases q with
  |inl q=>
   simp only [OracleComp.interpret_bind,OracleComp.interpret_query,StateT.run_bind,
    StateT.run_lift,bind_assoc,pure_bind]
   simp only [StateT.run] at aa
   simp only [OracleComp.sumHandler,AD,onFst,StateT.run,aa,pmf_norm,
    Function.comp_def]
  |inr s=>
   simp only [OracleComp.interpret_bind,OracleComp.interpret_query,StateT.run_bind,
    StateT.run_modifyGet,pure_bind]
   simp only [StateT.run] at aa
   simp only [OracleComp.sumHandler,AD,onSnd,StateT.run,aa,pmf_norm]
theorem blO {β : Type}
 (h : (q : F.gameSQuery) → StateT σ PMF (F.gameSResponse q))
 (qRow : ℕ) (seedEk : F.Sd) (M : Mat F.P.n) (af : OracleComp F.gameSeededSpec β) :
 ∀ (L : fI F) (T aa : Fin qRow → Mat F.P.n),
  (∀ i : Fin qRow, L.length ≤ i.val → T i = aa i) → ∀ st : σ,
  (OracleComp.interpret (yp F h qRow T seedEk M) af).run (st, L) =
   (OracleComp.interpret (yp F h qRow aa seedEk M) af).run (st, L) := by
 induction af using OracleComp.induction with
 | pure a => intro L T aa _ st; rfl
 | query_bind q cont ag =>
  intro L T aa ab st
  rw [PFunctor.FreeM.bind_eq_bind]
  cases q with
  | inl q =>
   simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
   simp only [OracleComp.sumHandler, yp, AD, onFst, StateT.run, pmf_norm]
   congr 1
   funext p
   exact ag p.1 L T aa ab p.2
  | inr s =>
   simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
   simp only [OracleComp.sumHandler, yp, AD, onSnd, StateT.run, pmf_norm]
   rw [blM F qRow T seedEk M aa s L ab]
   exact ag _ _ T aa (fun i ah => ab i
    ((blJ F qRow aa seedEk M s L).trans ah)) st
theorem blD {β : Type}
    (h : (q : F.gameSQuery) → StateT σ PMF (F.gameSResponse q))
    (qRow : ℕ) (seedEk : F.Sd) (M : Mat F.P.n) (ak : OracleComp F.gameSeededSpec β) :
    ∀ n : ℕ, OracleComp.IsCostBounded F.gameRowCost ak n →
      ∀ L : fI F, L.length + n ≤ qRow → L.lookup seedEk = none → ∀ st : σ,
      (U (Fin qRow → Mat F.P.n)).bind (fun T =>
          ((OracleComp.interpret (yp F h qRow T seedEk M) ak).run (st, L)).map
            Prod.fst) =
        ((OracleComp.interpret (FR F h) ak).run (st, L ++ [(seedEk, M)])).map
          Prod.fst := by
  induction ak using OracleComp.induction with
  | pure a =>
    intro n _ L _ _ st
    simp [StateT.run_pure, PMF.bind_const]
  | query_bind q cont aq =>
    intro n aw L av ab st
    have aj := (OracleComp.IsCostBounded.liftBind_iff (cost := F.gameRowCost)).1 aw
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q with
    | inl q =>
      simp only [FamSpec.gameRowCost, Nat.sub_zero] at aj
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      simp only [OracleComp.sumHandler, yp, AD, FR, onFst, StateT.run,
        pmf_norm]
      rw [PMF.bind_comm]
      congr 1
      funext p
      have := aq p.1 n (aj.2 p.1) L av ab p.2
      simp only [StateT.run, yp, AD, FR] at this
      exact this
    | inr s =>
      simp only [FamSpec.gameRowCost] at aj
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      simp only [OracleComp.sumHandler, yp, AD, FR, onSnd, StateT.run,
        pmf_norm]
      have al : ∀ (N : Mat F.P.n) (aa : fI F), aa.length + (n - 1) ≤ qRow →
          aa.lookup seedEk = none →
          (U (Fin qRow → Mat F.P.n)).bind (fun T =>
            (OracleComp.interpret (yp F h qRow T seedEk M) (cont N) (st, aa)).map
              Prod.fst) =
          (OracleComp.interpret (FR F h) (cont N) (st, aa ++ [(seedEk, M)])).map
            Prod.fst := by
        intro N aa ar au
        have := aq N (n - 1) (aj.2 N) aa ar au st
        simpa only [StateT.run] using this
      by_cases ah : s = seedEk
      · subst ah
        have af : (L ++ [(s, M)]).lookup s = some M := by
          rw [Ur F _ ab]; exact blL F s M
        have hP : ∀ T, F.gameProgRow qRow T s M s L = (M, L) := fun T =>
          Nj F qRow T s M L
        simp only [hP, afg F af, pmf_norm]
        exact al M L (by omega) ab
      · cases ai : L.lookup s with
        | some N =>
          have af : (L ++ [(seedEk, M)]).lookup s = some N := afh F _ ai
          have hP : ∀ T, F.gameProgRow qRow T seedEk M s L = (N, L) := fun T =>
            Nk F qRow T seedEk M ah ai
          simp only [hP, afg F af, pmf_norm]
          exact al N L (by omega) ab
        | none =>
          have af : (L ++ [(seedEk, M)]).lookup s = none := by
            rw [Ur F _ ai]; exact blK F M ah
          have ag : L.length < qRow := by omega
          have hP : ∀ T, F.gameProgRow qRow T seedEk M s L =
              (T ⟨L.length, ag⟩, (s, T ⟨L.length, ag⟩) :: L) := fun T =>
            Ni F qRow T seedEk M ah ai ag
          simp only [hP, blI F af, pmf_norm]
          let G : Mat F.P.n → (Fin qRow → Mat F.P.n) → PMF β := fun N T =>
            (OracleComp.interpret (yp F h qRow T seedEk M) (cont N)
              (st, (s, N) :: L)).map Prod.fst
          have ao := blE ⟨L.length, ag⟩ G (fun N T X => by
            simp only [G]
            congr 1
            have := blO F h qRow seedEk M (cont N) ((s, N) :: L)
              (Function.update T ⟨L.length, ag⟩ X) T (fun i an => by
                rw [Function.update_of_ne]
                intro ax
                rw [ax] at an
                simp at an) st
            simpa only [StateT.run] using this)
          simp only [G] at ao
          rw [ao]
          congr 1
          funext N
          exact al N ((s, N) :: L) (by simp; omega)
            (by rw [afi F _ _ (Ne.symm ah)]; exact ab)
theorem blC (h : (q : F.gameSQuery) → StateT σ PMF (F.gameSResponse q))
    (qRow : ℕ) (seedEk : F.Sd) (M : Mat F.P.n) (aa : OracleComp F.gameSeededSpec Bool)
    (af : OracleComp.IsCostBounded F.gameRowCost aa qRow) (st : σ) :
    (U (Fin qRow → Mat F.P.n)).bind (fun T =>
        ((OracleComp.interpret h
          ((OracleComp.interpret (afj F qRow T seedEk M) aa).run' [])).run st).map
            Prod.fst) =
      ((OracleComp.interpret (FR F h) aa).run (st, [(seedEk, M)])).map Prod.fst := by
  have ab : ∀ T : Fin qRow → Mat F.P.n,
      ((OracleComp.interpret h
          ((OracleComp.interpret (afj F qRow T seedEk M) aa).run' [])).run st).map
            Prod.fst =
        ((OracleComp.interpret (yp F h qRow T seedEk M) aa).run (st, [])).map
          Prod.fst := by
    intro T
    rw [StateT.run'_eq, OracleComp.interpret_map, StateT.run_map, blN]
    simp only [PMF.monad_map_eq_map, PMF.map_comp]
    rfl
  simp only [ab]
  exact blD F h qRow seedEk M aa qRow af [] (by simp) rfl st
end
section
variable (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (xofBytes:F.Th→F.EncBytes)
 (hek:F.PKs→F.Sd)
theorem blF :
    ProbComp.eval (F.kem α e xofBytes hek).toScheme.pke.keyGen =
      (U F.Sd).bind fun aa => (U (KeyRows F.P)).bind fun X => (U (KeyRows F.P)).bind fun Y =>
        (U (Mat F.P.n)).bind fun M => PMF.pure (Gamgee.FO.kgsMS ((aa, (X, Y)), M)) := by
  simp only [FamSpec.kem, FamSpec.pke, pmf_norm, ProbComp.eval_uniform]
theorem blH :
    ProbComp.eval (F.kem α e xofBytes hek).sampleSigma = U F.Salt := by
  simp only [FamSpec.kem, ProbComp.eval_uniform]
theorem blG (A : F.SeededAdversary) (qRow : ℕ) :
    ProbComp.eval (F.Prog qRow A).coins =
      (ProbComp.eval A.coins).bind fun ω => (U (Fin qRow → Mat F.P.n)).bind fun T =>
        PMF.pure ((ω, T) : (F.Prog qRow A).Coins) := by
  simp only [FamSpec.Prog, pmf_norm, ProbComp.eval_uniform]
theorem blP :
    unif F.KeyMat = (U F.Sd).bind fun aa => (U (KeyRows F.P)).bind fun X =>
      (U (KeyRows F.P)).bind fun Y => (U F.Salt).bind fun σ => PMF.pure ((aa, (X, Y)), σ) := by
  rw [IF, ← Cslib.Probability.PMF.uniformOfFintype_prod,
    ← Cslib.Probability.PMF.uniformOfFintype_prod, ← Cslib.Probability.PMF.uniformOfFintype_prod]
  simp only [pmf_norm, Function.comp_def]
  rfl
theorem blB (A : F.SeededAdversary) (qRow : ℕ)
    (hRow : ∀ ω, F.gameRowBounded (A.run ω) qRow) (ω : A.Coins) (b : Bool) :
    (unif F.KeyMat).bind (fun x => F.seededRun α e xofBytes hek A ω x b) =
      (U (Fin qRow → Mat F.P.n)).bind fun T =>
        (F.kem α e xofBytes hek).gX ((F.Prog qRow A).run (ω, T)) b := by
  unfold FamSpec.seededRun JointKEM.gX JointKEM.AP
  rw [blP, blF, blH]
  simp only [FamSpec.gameLazyRow, List.lookup, IF, pmf_norm]
  peel_binds sd X Y σ M mStar saltStar z kRand
  exact (blC F ((F.kem α e xofBytes hek).romHandler _ _ σ _) qRow sd M
    (A.run ω _) (hRow ω _) z.2).symm
end
end CcaProofs
namespace FamSpec
variable (F:FamSpec)
open CcaProofs in
theorem afw : F.Ux := by
  intro α e xofBytes hek A qRow aa
  unfold FamSpec.DI FamSpec.gameSeededGameWith JointKEM.Co
  rw [PMF.bind_comm]
  congr 1
  funext b
  rw [← PMF.map_bind]
  congr 1
  rw [PMF.bind_comm, blG]
  simp only [blB F α e xofBytes hek A qRow aa]
  exact (blA (ProbComp.eval A.coins)
    (U (Fin qRow → Mat F.P.n))
    (fun ab => (F.kem α e xofBytes hek).gX
      ((F.Prog qRow A).run (ab : (F.Prog qRow A).Coins)) b)).symm
theorem Nr:F.Uu:=
 F.afo F.afw F.aft F.afu
  F.afp F.afs F.afq
end FamSpec
theorem agK (r:ℕ):GamgeeFamCca r:=
 bom r (fun F=>F.afw) (fun F=>F.aft)
  (fun F=>F.afu) (fun F=>F.afp)
  (fun F=>F.afs) (fun F=>F.afq) (fun F hG=>agU F r hG)
end Gamgee.Fam
end
section
namespace Gamgee.CCA
open Gamgee.Fam (spec128 spec128AdvEquiv spec128_seededIdealGuessGame spec128_Prog
 spec128_rowBounded spec128_jointBounded spec128_rejectionBounded)
theorem asx:Gamgee128Cca:=
 Gamgee.Fam.agp spec128.Nr
end Gamgee.CCA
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
section
variable {ι V W Ω:Type} [Fintype ι] [Fintype V] [Fintype W] [Fintype Ω]
end
namespace SAttack
variable {W:Type} [Fintype W]
theorem VP (Ω:Type) [Fintype Ω] (U:Ω→RowTable) (k:Kind) {B:Type} [Fintype B]
 (a:SAttack W B):(a.lift Ω U).count k=a.count k:=by
 induction a with
 |start=>rfl
 |gate p g aa=>simp only [lift,QAttack.count,count,aa]
 |query p t ab g aa=>simp only [lift,QAttack.count,count,aa]
 |measure p ag aa=>simp only [lift,QAttack.count,count,aa]
 |classical p af aa=>simp only [lift,QAttack.count,count,aa]
 |row p ab aa=>simp only [lift,QAttack.count,count,aa]
end SAttack
namespace SQAdversary
end SQAdversary
section
variable (α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult)
 (xofBytes:Sd→EncBytes) (hek:PKs→Sd)
noncomputable def DU (A:SQAdversary):ℝ:=
 pr ((unif KeyMat).bind (qSeededGameWith α e xofBytes hek (romLaw α e xofBytes hek) A))
end
theorem bqx {ah:Type} [Fintype ah] (an:OracleSim ah RowIn RowVal)
 (A:SQAdversary) (af ag ab qRow:ℕ) (al:A.QueryBounded af ag ab qRow):
 (progRow an A).QueryBounded af ag ab:=by
 intro aa
 obtain ⟨ai,aj,ak,-⟩:=al ⟨(aa.pk.1,aa.pk.2.2),aa.ct,aa.key⟩
 refine ⟨?_,?_,?_⟩
 ·show ((A.prog _).lift _ _).count .g≤af
  rw [SAttack.VP];exact ai
 ·show ((A.prog _).lift _ _).count .j≤ag
  rw [SAttack.VP];exact aj
 ·show ((A.prog _).lift _ _).count .d≤ab
  rw [SAttack.VP];exact ak
def bqr:Prop:=
 ∀(α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult)
  (xofBytes:Sd→EncBytes) (hek:PKs→Sd) (A:SQAdversary) (ag ah af qRow:ℕ),
  A.QueryBounded ag ah af qRow→
  ∀{aa:Type} [Fintype aa] (ab:OracleSim aa RowIn RowVal),SimPerfect ab (2*qRow)→
   DU α e xofBytes hek A=(gamgeeKEM α e xofBytes hek).qIndCcaWin (progRow ab A)
def bqq:Prop:=
 ∀(α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult)
  (xofBytes:Sd→EncBytes) (hek:PKs→Sd) (A:SQAdversary) (ah ai aa qRow:ℕ),
  A.QueryBounded ah ai aa qRow→
  ∀{ab af ag:Type} [Fintype ab] [Fintype af] [Fintype ag] (aj:OracleSim ab JIn (Sd×Sd))
   (ak:OracleSim af RIn Sd) (al:OracleSim ag RowIn RowVal),
   SimPerfect aj (ah+2*aa+1)→SimPerfect ak (ai+2*aa)→
   SimPerfect al (qRow+P128.n)→
   ∀x:KeyMat,qSeededGameWith α e xofBytes hek (romLaw α e xofBytes hek) A x=
    qSeededGameWith α e xofBytes hek (simLaw aj ak al) A x
theorem bqz (α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult)
 (xofBytes:Sd→EncBytes) (hek:PKs→Sd) (aa:Sd→KeyMat) (A:SQAdversary)
 (τ:PMF (Tables×RowTable))
 (h: ∀x,qSeededGameWith α e xofBytes hek (romLaw α e xofBytes hek) A x=
  qSeededGameWith α e xofBytes hek τ A x):
 |qSeededWin α e xofBytes hek aa A-1/2| ≤
  prgKAdv aa (qSeededGameWith α e xofBytes hek τ A)+
   |DU α e xofBytes hek A-1/2| :=by
 have ag:qSeededWin α e xofBytes hek aa A=
  pr ((unif Sd).bind fun af=>qSeededGameWith α e xofBytes hek τ A (aa af)):=by
  have ab:qSeededGameWith α e xofBytes hek (romLaw α e xofBytes hek) A=
   qSeededGameWith α e xofBytes hek τ A:=funext h
  unfold qSeededWin;rw [ab]
 have ah:DU α e xofBytes hek A=
  pr ((unif KeyMat).bind (qSeededGameWith α e xofBytes hek τ A)):=by
  have ab:qSeededGameWith α e xofBytes hek (romLaw α e xofBytes hek) A=
   qSeededGameWith α e xofBytes hek τ A:=funext h
  unfold DU;rw [ab]
 rw [ag,ah]
 unfold prgKAdv
 exact abs_sub_le _ _ _
theorem bqD (α:Concrete.GF256)
 (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult) (xofBytes:Sd→EncBytes)
 (hek:PKs→Sd):(gamgeeKEM α e xofBytes hek).UniformSamplers:=
 ⟨ProbComp.eval_uniform Sd,ProbComp.eval_uniform Sd⟩
theorem bqC (α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult)
 (xofBytes:Sd→EncBytes) (hek:PKs→Sd) (s:Salt):
 (ProbComp.eval (gamgeeKEM α e xofBytes hek).sampleSigma s).toReal≤1/2^128:=by
 change (ProbComp.eval (ProbComp.uniform Salt) s).toReal≤_
 rw [ProbComp.eval_uniform,Probability.PMF.uniformOfFintype_apply,ENNReal.toReal_inv,
  ENNReal.toReal_natCast,asu,one_div]
theorem bqw (α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult)
 (xofBytes:Sd→EncBytes) (hek:PKs→Sd) (m:Msg):
 (ProbComp.eval (gamgeeKEM α e xofBytes hek).sampleMsg m).toReal≤1/2^128:=by
 change (ProbComp.eval (ProbComp.uniform Msg) m).toReal≤_
 rw [ProbComp.eval_uniform,Probability.PMF.uniformOfFintype_apply,ENNReal.toReal_inv,
  ENNReal.toReal_natCast,KW,one_div]
theorem ah3 (α:Concrete.GF256) (aa:orderOf α=255)
 (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult) (xofBytes:Sd→EncBytes)
 (hek:PKs→Sd):
 (gamgeeKEM α e xofBytes hek).toScheme.pke.DeltaCorrect
  (xofAdv xofBytes DBad+(2:ℝ)^(-(1337:ℝ)/10)):=
 aa4 α aa e xofBytes
noncomputable def N4:ℝ:=pr ((unif EncBytes).bind DColl2)
def bqp:Prop:=
 ∀(α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult)
  (xofBytes:Sd→EncBytes),
  (gamgeePKE α e xofBytes).CollisionBound
   (xofAdv xofBytes (DColl1 xofBytes)+xofAdv xofBytes DColl2+N4+1/2^24704)
def ah2:Prop:=N4≤1/2^10000
section
variable (W:ExplicitCoinPKE.QCpaWeights PK Msg CT)
end
theorem ah4:Real.sqrt (1/2^128:ℝ)=1/2^64:=by
 rw [show (1/2^128:ℝ)=(1/2^64)^2 by norm_num]
 exact Real.sqrt_sq (by norm_num)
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
variable (F:FamSpec)
abbrev bmj:=F.qVC F.Th
noncomputable instance instFintypeQV:Fintype F.bmj:=inferInstance
end FamSpec
abbrev eg (F:FamSpec) (W:Type) [Fintype W]:=SAttackC F F.Th W
namespace SAttackC
variable {F:FamSpec} {R:Type} [Fintype R] {W:Type} [Fintype W]
theorem NG (Ω:Type) [Fintype Ω] (U:Ω→F.qRowTable) (k:Kind) {B:Type}
 [Fintype B] (a:SAttackC F R W B):(a.lift Ω U).count k=a.count k:=by
 induction a with
 |start=>rfl
 |gate p g aa=>simp only [lift,QAttack.count,count,aa]
 |query p t ab g aa=>simp only [lift,QAttack.count,count,aa]
 |measure p ag aa=>simp only [lift,QAttack.count,count,aa]
 |classical p af aa=>simp only [lift,QAttack.count,count,aa]
 |row p ab aa=>simp only [lift,QAttack.count,count,aa]
end SAttackC
namespace SQAdversaryC
variable {F:FamSpec} {R:Type} [Fintype R]
end SQAdversaryC
section
variable (F:FamSpec) (C:CoinSpec F) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
 (hek:F.PKs→F.Sd)
end
section
variable (F:FamSpec) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
 (xofBytes:F.Th→F.EncBytes) (hek:F.PKs→F.Sd)
noncomputable def I0:PMF (F.qTables×F.qRowTable):=
 romLawC F (F.seedCoins xofBytes) α e hek
noncomputable def Vd (τ:PMF (F.qTables×F.qRowTable)) (A:SQAdversary F)
 (x:F.KeyMat) (b:Bool):PMF Bool:=
 qSeededRunC F (F.seedCoins xofBytes) α e hek τ A x b
end
section
variable (F:FamSpec) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
 (xofBytes:F.Th→F.EncBytes) (hek:F.PKs→F.Sd)
theorem boY (aa:F.Sd→F.KeyMat) (A:SQAdversary F):
 qSeededWin F α e xofBytes hek aa A=qSeededWinC F (F.seedCoins xofBytes) α e hek aa A:=
 rfl
end
theorem U_ (F:FamSpec) {R:Type} [Fintype R] {ah:Type} [Fintype ah]
 (an:OracleSim ah F.qRowIn F.qRowVal) (A:SQAdversaryC F R) (af ag ab qRow:ℕ)
 (al:A.QueryBounded af ag ab qRow):(progRowC F an A).QueryBounded af ag ab:=by
 intro aa
 obtain ⟨ai,aj,ak,-⟩:=al ⟨(aa.pk.1,aa.pk.2.2),aa.ct,aa.key⟩
 refine ⟨?_,?_,?_⟩
 ·show ((A.prog _).lift _ _).count .g≤af
  rw [SAttackC.NG];exact ai
 ·show ((A.prog _).lift _ _).count .j≤ag
  rw [SAttackC.NG];exact aj
 ·show ((A.prog _).lift _ _).count .d≤ab
  rw [SAttackC.NG];exact ak
theorem ag1 (F:FamSpec) {ag:Type} [Fintype ag]
 (ah:OracleSim ag F.qRowIn F.qRowVal) (A:SQAdversary F) (ab af aa qRow:ℕ)
 (ai:A.QueryBounded ab af aa qRow):(progRow F ah A).QueryBounded ab af aa:=
 U_ F ah A ab af aa qRow ai
namespace FamSpec
variable (F:FamSpec)
theorem blZ:(Fintype.card F.Salt:ℝ)=2^F.saltBits:=by
 simp only [FamSpec.Salt,Gamgee.FO.Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
 norm_num
theorem IJ (C:CoinSpec F) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
 (hek:F.PKs→F.Sd):(F.kemC C α e hek).UniformSamplers:=
 ⟨ProbComp.eval_uniform F.Sd,ProbComp.eval_uniform C.R⟩
theorem UE (C:CoinSpec F) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
 (hek:F.PKs→F.Sd) (s:F.Salt):
 (ProbComp.eval (F.kemC C α e hek).sampleSigma s).toReal≤1/2^F.saltBits:=by
 change (ProbComp.eval (ProbComp.uniform F.Salt) s).toReal≤_
 rw [ProbComp.eval_uniform,Probability.PMF.uniformOfFintype_apply,ENNReal.toReal_inv,
  ENNReal.toReal_natCast,F.blZ,one_div]
theorem UC (C:CoinSpec F) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
 (hek:F.PKs→F.Sd) (m:F.Msg):
 (ProbComp.eval (F.kemC C α e hek).sampleMsg m).toReal≤1/(Fintype.card F.Msg:ℝ):=by
 change (ProbComp.eval (ProbComp.uniform F.Msg) m).toReal≤_
 rw [ProbComp.eval_uniform,Probability.PMF.uniformOfFintype_apply,ENNReal.toReal_inv,
  ENNReal.toReal_natCast,one_div]
theorem afE (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
 (xofBytes:F.Th→F.EncBytes) (hek:F.PKs→F.Sd):
 (F.kem α e xofBytes hek).UniformSamplers:=
 F.IJ (F.seedCoins xofBytes) α e hek
theorem afD (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
 (xofBytes:F.Th→F.EncBytes) (hek:F.PKs→F.Sd) (s:F.Salt):
 (ProbComp.eval (F.kem α e xofBytes hek).sampleSigma s).toReal≤1/2^F.saltBits:=
 F.UE (F.seedCoins xofBytes) α e hek s
theorem afA (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
 (xofBytes:F.Th→F.EncBytes) (hek:F.PKs→F.Sd) (m:F.Msg):
 (ProbComp.eval (F.kem α e xofBytes hek).sampleMsg m).toReal≤
  1/(Fintype.card F.Msg:ℝ):=
 F.UC (F.seedCoins xofBytes) α e hek m
section
variable (W:ExplicitCoinPKE.QCpaWeights F.PK F.Msg F.CT)
end
noncomputable def Nt (aa ak aj:ℕ) (δ af ε ai ah ab ag:ℝ):ℝ:=
 2*ak*Real.sqrt (1/2^F.saltBits)
 +(4*(aa+aj+1)+4*(aa+1))*Real.sqrt δ
 +2*Real.sqrt ((aa+1)*(2*(af+ε+(F.P.a*ai+F.P.b*ah))
  +4*aa/(Fintype.card F.Msg:ℝ)
  +(Fintype.card F.Msg:ℝ)*(ab+ag+1/2^F.P.n)))
end FamSpec
section
open Gamgee.CPA (P128)
noncomputable def eg.of128 {W : Type} [Fintype W] :
 {B : Type} → [Fintype B] → Gamgee.QCCA.SAttack W B → eg spec128 W B
 | _, _, .start => .start
 | _, _, .gate (instB := _) p g => .gate (eg.of128 p) g
 | _, _, .query (instB := _) p t aa g => .query (eg.of128 p) t aa g
 | _, _, .measure (instB := _) (instM := _) (decM := _) p af =>
  .measure (eg.of128 p) af
 | _, _, .classical (instB := _) p ab => .classical (eg.of128 p) ab
 | _, _, .row (instB := _) p aa => .row (eg.of128 p) aa
theorem eg.bno {W:Type} [Fintype W] (k:Kind) {B:Type} [Fintype B]
 (a:Gamgee.QCCA.SAttack W B):(eg.of128 a).count k=a.count k:=by
 induction a with
 |start=>rfl
 |gate p g aa=>simp only [eg.of128,SAttackC.count,Gamgee.QCCA.SAttack.count,aa]
 |query p t ab g aa=>simp only [eg.of128,SAttackC.count,Gamgee.QCCA.SAttack.count,aa]
 |measure p ag aa=>simp only [eg.of128,SAttackC.count,Gamgee.QCCA.SAttack.count,aa]
 |classical p af aa=>simp only [eg.of128,SAttackC.count,Gamgee.QCCA.SAttack.count,aa]
 |row p ab aa=>simp only [eg.of128,SAttackC.count,Gamgee.QCCA.SAttack.count,aa]
theorem eg.bnq {W:Type} [Fintype W] {B:Type} [Fintype B]
 (a:Gamgee.QCCA.SAttack W B):(eg.of128 a).rowCount=a.rowCount:=by
 induction a with
 |start=>rfl
 |gate p g aa=>simp only [eg.of128,SAttackC.rowCount,Gamgee.QCCA.SAttack.rowCount,aa]
 |query p t ab g aa=>
  simp only [eg.of128,SAttackC.rowCount,Gamgee.QCCA.SAttack.rowCount,aa]
 |measure p ag aa=>
  simp only [eg.of128,SAttackC.rowCount,Gamgee.QCCA.SAttack.rowCount,aa]
 |classical p af aa=>
  simp only [eg.of128,SAttackC.rowCount,Gamgee.QCCA.SAttack.rowCount,aa]
 |row p ab aa=>simp only [eg.of128,SAttackC.rowCount,Gamgee.QCCA.SAttack.rowCount,aa]
theorem eg.bnp {W:Type} [Fintype W] (Ω:Type) [Fintype Ω]
 (U:Ω→Gamgee.QCCA.RowTable) {B:Type} [Fintype B] (a:Gamgee.QCCA.SAttack W B):
 (eg.of128 a).lift Ω U=a.lift Ω U:=by
 induction a with
 |start=>rfl
 |gate p g aa=>
  simp only [eg.of128,SAttackC.lift,Gamgee.QCCA.SAttack.lift,aa]
  rfl
 |query p t ab g aa=>
  simp only [eg.of128,SAttackC.lift,Gamgee.QCCA.SAttack.lift,aa]
  rfl
 |measure p ag aa=>
  simp only [eg.of128,SAttackC.lift,Gamgee.QCCA.SAttack.lift,aa]
  rfl
 |classical p af aa=>
  simp only [eg.of128,SAttackC.lift,Gamgee.QCCA.SAttack.lift,aa]
  rfl
 |row p ab aa=>
  simp only [eg.of128,SAttackC.lift,Gamgee.QCCA.SAttack.lift,aa]
  rfl
noncomputable def SQAdversary.of128 (A:Gamgee.QCCA.SQAdversary):SQAdversary spec128 where
 W:=A.W
 Lab:=A.Lab
 init:=A.init
 norm_init:=A.norm_init
 prog aa:=eg.of128 (A.prog aa)
 guess:=A.guess
theorem SQAdversary.queryBounded_of128 (A:Gamgee.QCCA.SQAdversary) (al an ak qRow:ℕ):
 (SQAdversary.of128 A).QueryBounded al an ak qRow↔A.QueryBounded al an ak qRow:=by
 have ab: ∀k aa,((SQAdversary.of128 A).prog aa).count k=(A.prog aa).count k:=
  fun k aa=>eg.bno k (A.prog aa)
 have aj: ∀aa,((SQAdversary.of128 A).prog aa).rowCount=(A.prog aa).rowCount:=
  fun aa=>eg.bnq (A.prog aa)
 constructor
 ·intro h aa
  obtain ⟨af,ag,ah,ai⟩:=h aa
  exact ⟨(ab .g aa).symm.trans_le af,(ab .j aa).symm.trans_le ag,(ab .d aa).symm.trans_le ah,
   (aj aa).symm.trans_le ai⟩
 ·intro h aa
  obtain ⟨af,ag,ah,ai⟩:=h aa
  exact ⟨(ab .g aa).trans_le af,(ab .j aa).trans_le ag,(ab .d aa).trans_le ah,
   (aj aa).trans_le ai⟩
theorem SQAdversary.af9 {Ch Ω:Type} [Fintype Ω] (A:Gamgee.QCCA.SQAdversary)
 (μ:PMF Ω) (ab:Ch→Gamgee.QCCA.SChal) (U:Ch→Ω→Gamgee.QCCA.RowTable):
 (SQAdversary.of128 A).toQAdv μ ab U=A.toQAdv μ ab U:=by
 have h:(fun aa=>(eg.of128 (A.prog (ab aa))).lift Ω (U aa))=
  fun aa=>(A.prog (ab aa)).lift Ω (U aa):=funext fun aa=>eg.bnp _ _ _
 unfold SQAdversaryC.toQAdv Gamgee.QCCA.SQAdversary.toQAdv
 simp only [SQAdversary.of128]
 congr 1
theorem SQAdversary.bnr (A:Gamgee.QCCA.SQAdversary) (T:Gamgee.QCCA.RowTable):
 (SQAdversary.of128 A).withRow T=A.withRow T:=
 SQAdversary.af9 A _ _ _
variable (α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult)
 (xofBytes:CCA.Sd→CCA.EncBytes) (hek:CCA.PKs→CCA.Sd)
theorem spec128_romLaw:I0 spec128 α e xofBytes hek=Gamgee.QCCA.romLaw α e xofBytes hek:=
 rfl
theorem spec128_simLaw {ag ah ai:Type} (aa:OracleSim ag Gamgee.QCCA.JIn (CCA.Sd×CCA.Sd))
 (ab:OracleSim ah Gamgee.QCCA.RIn CCA.Sd)
 (af:OracleSim ai Gamgee.QCCA.RowIn Gamgee.QCCA.RowVal):
 simLaw spec128 aa ab af=Gamgee.QCCA.simLaw aa ab af:=rfl
theorem bpA (τ:PMF (Gamgee.QCCA.Tables×Gamgee.QCCA.RowTable))
 (A:Gamgee.QCCA.SQAdversary) (x:CCA.KeyMat) (b:Bool):
 Vd spec128 α e xofBytes hek τ (SQAdversary.of128 A) x b=
  Gamgee.QCCA.qSeededRun α e xofBytes hek τ A x b:=by
 have h:(SQAdversary.of128 A).withRow=A.withRow:=funext (SQAdversary.bnr A)
 unfold Vd qSeededRunC
 rw [h]
 rfl
theorem spec128_qSeededGameWith (τ:PMF (Gamgee.QCCA.Tables×Gamgee.QCCA.RowTable))
 (A:Gamgee.QCCA.SQAdversary) (x:CCA.KeyMat):
 qSeededGameWith spec128 α e xofBytes hek τ (SQAdversary.of128 A) x=
  Gamgee.QCCA.qSeededGameWith α e xofBytes hek τ A x:=by
 show (Probability.PMF.uniformOfFintype Bool).bind (fun b=>
  (Vd spec128 α e xofBytes hek τ (SQAdversary.of128 A) x b).map (· ==b))=_
 unfold Gamgee.QCCA.qSeededGameWith
 simp only [bpA]
theorem bpB (aa:CCA.Sd→CCA.KeyMat) (A:Gamgee.QCCA.SQAdversary):
 qSeededWin spec128 α e xofBytes hek aa (SQAdversary.of128 A)=
  Gamgee.QCCA.qSeededWin α e xofBytes hek aa A:=by
 show pr ((unif spec128.Sd).bind fun ab=>qSeededGameWith spec128 α e xofBytes hek
  (I0 spec128 α e xofBytes hek) (SQAdversary.of128 A) (aa ab))=_
 unfold Gamgee.QCCA.qSeededWin
 simp only [spec128_romLaw,spec128_qSeededGameWith]
 rfl
theorem spec128_qSeededIdealWin (A:Gamgee.QCCA.SQAdversary):
 qSeededIdealWin spec128 α e xofBytes hek (SQAdversary.of128 A)=
  Gamgee.QCCA.DU α e xofBytes hek A:=by
 have h:qSeededGameWith spec128 α e xofBytes hek (Gamgee.QCCA.romLaw α e xofBytes hek)
  (SQAdversary.of128 A)=
  Gamgee.QCCA.qSeededGameWith α e xofBytes hek (Gamgee.QCCA.romLaw α e xofBytes hek) A:=
  funext fun x=>spec128_qSeededGameWith α e xofBytes hek _ A x
 show pr ((unif spec128.KeyMat).bind (qSeededGameWith spec128 α e xofBytes hek
  (I0 spec128 α e xofBytes hek) (SQAdversary.of128 A)))=_
 unfold Gamgee.QCCA.DU
 rw [spec128_romLaw,h]
 rfl
theorem spec128_qProgRow {ab:Type} [Fintype ab]
 (aa:OracleSim ab Gamgee.QCCA.RowIn Gamgee.QCCA.RowVal) (A:Gamgee.QCCA.SQAdversary):
 progRow spec128 aa (SQAdversary.of128 A)=Gamgee.QCCA.progRow aa A:=by
 unfold progRow progRowC Gamgee.QCCA.progRow
 exact SQAdversary.af9 A aa.dist _ _
theorem bpC (W:ExplicitCoinPKE.QCpaWeights CCA.PK CCA.Msg CCA.CT):
 spec128.qShadow W=Gamgee.QCCA.qShadow W:=rfl
theorem bpz (W:ExplicitCoinPKE.QCpaWeights CCA.PK CCA.Msg CCA.CT):
 spec128.qSeedAvg W=Gamgee.QCCA.seedAvg W:=rfl
theorem ag6 (aj ak ai:ℕ) (aa af ah ag ab:ℝ):
 spec128.qccaBound aj ak ai (aa+(2:ℝ)^(-(1337:ℝ)/10)) af (1/2^98) ah ag
  ab (1/2^10000)=Gamgee.QCCA.qccaBound aj ak ai aa af ah ag ab:=by
 have av:spec128.saltBits=128:=rfl
 have an:spec128.P.a=86:=rfl
 have aq:spec128.P.b=90:=rfl
 have al:(spec128.P.a:ℝ)=86:=by rw [an];norm_num
 have ao:(spec128.P.b:ℝ)=90:=by rw [aq];norm_num
 have au:spec128.P.n=24704:=rfl
 have ar:(Fintype.card spec128.Msg:ℝ)=2^128:=CCA.KW
 unfold FamSpec.qccaBound Gamgee.QCCA.qccaBound
 rw [av,Gamgee.QCCA.ah4,al,ao,au,ar]
 ring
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
open Gamgee.CPA (KeyRows Rand Mat Vec pr advK1 advC1 BKH BK BCH BC)
open Gamgee.HQCRelation (unif)
open Gamgee.DFR.Asym (famParams famBound famBound_nonneg)
theorem Vc (F:FamSpec) (C:CoinSpec F) (α:F.S)
 (e:F.S≃ReedMuller.code F.G.m F.G.mult) (hek:F.PKs→F.Sd) (aa:F.Sd→F.KeyMat)
 (A:SQAdversaryC F C.R) (τ:PMF (F.qTablesC C.R×F.qRowTable))
 (h: ∀x,qSeededGameWithC F C α e hek (romLawC F C α e hek) A x=
  qSeededGameWithC F C α e hek τ A x):
 |qSeededWinC F C α e hek aa A-1/2| ≤
  F.prgKAdv aa (qSeededGameWithC F C α e hek τ A)+
   |qSeededIdealWinC F C α e hek A-1/2| :=by
 have ab:qSeededGameWithC F C α e hek (romLawC F C α e hek) A=
  qSeededGameWithC F C α e hek τ A:=funext h
 have ag:qSeededWinC F C α e hek aa A=
  pr ((unif F.Sd).bind fun af=>qSeededGameWithC F C α e hek τ A (aa af)):=by
  unfold qSeededWinC;rw [ab]
 have ah:qSeededIdealWinC F C α e hek A=
  pr ((unif F.KeyMat).bind (qSeededGameWithC F C α e hek τ A)):=by
  unfold qSeededIdealWinC;rw [ab]
 rw [ag,ah]
 unfold FamSpec.prgKAdv
 exact abs_sub_le _ _ _
theorem ag4 (F:FamSpec) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
 (xofBytes:F.Th→F.EncBytes) (hek:F.PKs→F.Sd) (aa:F.Sd→F.KeyMat)
 (A:SQAdversary F) (τ:PMF (F.qTables×F.qRowTable))
 (h: ∀x,qSeededGameWith F α e xofBytes hek (I0 F α e xofBytes hek) A x=
  qSeededGameWith F α e xofBytes hek τ A x):
 |qSeededWin F α e xofBytes hek aa A-1/2| ≤
  F.prgKAdv aa (qSeededGameWith F α e xofBytes hek τ A)+
   |qSeededIdealWin F α e xofBytes hek A-1/2| :=
 Vc F (F.seedCoins xofBytes) α e hek aa A τ h
def yu:Prop:=
 ∀(F:FamSpec) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
  (xofBytes:F.Th→F.EncBytes) (hek:F.PKs→F.Sd) (A:SQAdversary F) (ah ai aa qRow:ℕ),
  A.QueryBounded ah ai aa qRow→
  ∀{ab af ag:Type} [Fintype ab] [Fintype af] [Fintype ag]
   (aj:OracleSim ab F.qJIn (F.Sd×F.Th)) (ak:OracleSim af F.qRIn F.Sd)
   (al:OracleSim ag F.qRowIn F.qRowVal),
   SimPerfect aj (ah+2*aa+1)→SimPerfect ak (ai+2*aa)→
   SimPerfect al (qRow+F.P.n)→
   ∀x:F.KeyMat,qSeededGameWith F α e xofBytes hek (I0 F α e xofBytes hek) A x=
    qSeededGameWith F α e xofBytes hek (simLaw F aj ak al) A x
def BW:Prop:=
 ∀(F:FamSpec) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
  (xofBytes:F.Th→F.EncBytes),
  (F.pke α e xofBytes).CollisionBound
   (F.xofAdv xofBytes (F.qDColl1 xofBytes)+F.xofAdv xofBytes F.qDColl2+F.qCollUU+
    1/2^F.P.n)
def Nl (r:ℕ):Prop:=
 ∀(S:Type) [Field S] [Fintype S] [DecidableEq S] [CharP S 2] (MsgSym:Type) [Fintype MsgSym]
  [DecidableEq MsgSym] (embed:MsgSym→S) (unembed:S→MsgSym)
  (h: ∀x,unembed (embed x)=x),
  (specE r S MsgSym embed unembed h).qCollUU≤1/2^(10000*r^2)
def bnn:Prop:=
 ∀(F:FamSpec) (W:ExplicitCoinPKE.QCpaWeights F.PK F.Msg F.CT) {X Y:Type} (pk:F.PK)
  (af:F.Msg×F.Msg→PMF X) (ab:X→F.CT) (ag:F.Msg×F.Msg→X→Bool→PMF Y)
  (y:Y),
  ((F.qShadow W).choose pk).bind (fun t=>(af (t.1,t.2.1)).bind fun x=>
   ((F.qShadow W).guess t.2.2 (ab x)).bind fun b=>ag (t.1,t.2.1) x b) y=
   ∑aa,∑' x,af aa x* ∑b:Bool,W.w pk aa (ab x) b*ag aa x b y
def yv:Prop:=
 ∀(F:FamSpec) (ε:ℝ),F.EncClose ε→F.ii→
  ∀(α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (xofBytes:F.Th→F.EncBytes)
   (W:ExplicitCoinPKE.QCpaWeights F.PK F.Msg F.CT) (ab aa:ℝ),
   (∀i<F.P.a,advK1 F.P (BKH (BK (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg W))) i)≤
    ab)→
   (∀j<F.P.b,advC1 F.P (BCH (BC (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg W))) j)≤
    aa)→
    (F.pke α e xofBytes).qCpaAdvantage W≤
     F.xofAdv xofBytes (F.gameDCpaOf α e (F.qShadow W))+ε+(F.P.a*ab+F.P.b*aa)
def UG (F:FamSpec) (δ:(F.Th→F.EncBytes)→ℝ) (ε aa:ℝ):Prop:=
 ∀(α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (ab:F.Sd→F.KeyMat)
  (hek:F.PKs→F.Sd) (xofBytes:F.Th→F.EncBytes),
  (F.pke α e xofBytes).DeltaCorrect (δ xofBytes)→
   QCcaBoundAt F α e ab hek xofBytes (δ xofBytes) ε aa
theorem ag5 (ay:SeededProgramming) (aw:yu) (ar:BW)
 (au:yv) (F:FamSpec) (δ:(F.Th→F.EncBytes)→ℝ) (ε ah:ℝ)
 (ax:F.ii) (aJ:F.EncClose ε) (aA:F.qCollUU≤ah):UG F δ ε ah:=by
 intro α e aM hek xofBytes aI A aa ag af qRow ai aK aL ao an ab ak aj B av aq
 set S:=F.kem α e xofBytes hek with aN
 have aE:=ag4 F α e xofBytes hek aM A _
  (aw F α e xofBytes hek A aa ag af qRow ai _ _ _ (an.fY _) (ao.fY _)
   (ab.fY _))
 have aG:=ay F α e xofBytes hek A aa ag af qRow ai _ (ab.fY (2*qRow))
 have al:=S.OZ aa ag af aK aL ao an
  (progRow F (polySim ab.F (2*(2*qRow)) ab.emb ab.r) A)
  (ag1 F _ A aa ag af qRow ai) (F.afE α e xofBytes hek)
  (1/2^F.saltBits) (1/(Fintype.card F.Msg:ℝ)) (δ xofBytes)
  (F.xofAdv xofBytes (F.qDColl1 xofBytes)+F.xofAdv xofBytes F.qDColl2+F.qCollUU+
   1/2^F.P.n)
  (F.afD α e xofBytes hek) (F.afA α e xofBytes hek) aI (ar F α e xofBytes)
 have aD:=au F ε aJ ax α e xofBytes B ak aj av aq
 have aF:S.toScheme.pke=F.pke α e xofBytes:=rfl
 rw [aF] at al
 have aB: |qSeededIdealWin F α e xofBytes hek A-1/2| =
  S.qIndCcaAdvantage (progRow F (polySim ab.F (2*(2*qRow)) ab.emb ab.r) A):=by
  rw [aG];rfl
 refine aE.trans (add_le_add le_rfl (aB.le.trans (al.trans ?_)))
 unfold hopsBoundGDPB seedTerm failTerm challengeBound FamSpec.qccaBound
 have hM:(0:ℝ)≤Fintype.card F.Msg:=Nat.cast_nonneg _
 have aH:=Real.sqrt_le_sqrt (h:=show ((aa:ℝ)+1)*(2*
  (F.pke α e xofBytes).qCpaAdvantage B+4*aa*(1/(Fintype.card F.Msg:ℝ))+
  (Fintype.card F.Msg:ℝ)*(F.xofAdv xofBytes (F.qDColl1 xofBytes)+
   F.xofAdv xofBytes F.qDColl2+F.qCollUU+1/2^F.P.n))≤
  (aa+1)*(2*(F.xofAdv xofBytes (F.gameDCpaOf α e (F.qShadow B))+ε+
   (F.P.a*ak+F.P.b*aj))+4*aa/(Fintype.card F.Msg:ℝ)+
   (Fintype.card F.Msg:ℝ)*(F.xofAdv xofBytes (F.qDColl1 xofBytes)+
    F.xofAdv xofBytes F.qDColl2+ah+1/2^F.P.n)) by
  have hq:(0:ℝ)≤aa+1:=by positivity
  refine mul_le_mul_of_nonneg_left ?_ hq
  have:(4*aa*(1/(Fintype.card F.Msg:ℝ)):ℝ)=4*aa/(Fintype.card F.Msg:ℝ):=by
   ring
  rw [this]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left aD (by norm_num)) le_rfl)
   (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl aA) le_rfl) hM))
 exact add_le_add (add_le_add le_rfl (le_of_eq (by ring)))
  (mul_le_mul_of_nonneg_left aH (by norm_num))
def NH:Prop:=
 ∀(F:FamSpec) (C:CoinSpec F) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
  (hek:F.PKs→F.Sd) (A:SQAdversaryC F C.R) (ag ah af qRow:ℕ),
  A.QueryBounded ag ah af qRow→
  ∀{aa:Type} [Fintype aa] (ab:OracleSim aa F.qRowIn F.qRowVal),SimPerfect ab (2*qRow)→
   qSeededIdealWinC F C α e hek A=(F.kemC C α e hek).qIndCcaWin (progRowC F ab A)
def Nu:Prop:=
 ∀(F:FamSpec) (C:CoinSpec F) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
  (hek:F.PKs→F.Sd) (A:SQAdversaryC F C.R) (ah ai aa qRow:ℕ),
  A.QueryBounded ah ai aa qRow→
  ∀{ab af ag:Type} [Fintype ab] [Fintype af] [Fintype ag]
   (aj:OracleSim ab F.qJIn (F.Sd×C.R)) (ak:OracleSim af F.qRIn F.Sd)
   (al:OracleSim ag F.qRowIn F.qRowVal),
   SimPerfect aj (ah+2*aa+1)→SimPerfect ak (ai+2*aa)→
   SimPerfect al (qRow+F.P.n)→
   ∀x:F.KeyMat,qSeededGameWithC F C α e hek (romLawC F C α e hek) A x=
    qSeededGameWithC F C α e hek (simLawC F C aj ak al) A x
def Nm:Prop:=
 ∀(F:FamSpec) (C:CoinSpec F) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult),
  (F.pkeC C α e).CollisionBound
   (C.adv (F.qDColl1C C)+C.adv F.qDColl2+F.qCollUU+1/2^F.P.n)
def Nv:Prop:=
 ∀(F:FamSpec) (ε:ℝ),F.EncClose ε→F.ii→
  ∀(C:CoinSpec F) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
   (W:ExplicitCoinPKE.QCpaWeights F.PK F.Msg F.CT) (ab aa:ℝ),
   (∀i<F.P.a,advK1 F.P (BKH (BK (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg W))) i)≤
    ab)→
   (∀j<F.P.b,advC1 F.P (BCH (BC (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg W))) j)≤
    aa)→
    (F.pkeC C α e).qCpaAdvantage W≤
     C.adv (F.gameDCpaOf α e (F.qShadow W))+ε+(F.P.a*ab+F.P.b*aa)
theorem bpu (h:NH):SeededProgramming:=
 fun F α e xofBytes hek A ag ah af qRow aa _ _ ai ab=>
  h F (F.seedCoins xofBytes) α e hek A ag ah af qRow aa ai ab
theorem boz (h:Nu):yu:=
 fun F α e xofBytes hek A ah ai ag qRow aa _ _ _ _ _ _ aj ak al hG ab af x=>
  h F (F.seedCoins xofBytes) α e hek A ah ai ag qRow aa aj ak al hG ab af x
theorem bnQ (h:Nm):BW:=
 fun F α e xofBytes=>h F (F.seedCoins xofBytes) α e
theorem boX (h:Nv):yv:=
 fun F ε ai ah α e xofBytes W ab aa ag af=>
  h F ε ai ah (F.seedCoins xofBytes) α e W ab aa ag af
def bmv (F:FamSpec) (C:CoinSpec F) (δ ε aa:ℝ):Prop:=
 ∀(α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (ab:F.Sd→F.KeyMat)
  (hek:F.PKs→F.Sd),
  (F.pkeC C α e).DeltaCorrect δ→QCcaBoundAtC F C α e ab hek δ ε aa
theorem F2 (ay:NH) (aw:Nu)
 (ar:Nm) (au:Nv) (F:FamSpec) (C:CoinSpec F)
 (δ ε ah:ℝ) (ax:F.ii) (aJ:F.EncClose ε) (aA:F.qCollUU≤ah):
 bmv F C δ ε ah:=by
 intro α e aM hek aI A aa ag af qRow ai aK aL ao an ab ak aj B av aq
 set S:=F.kemC C α e hek with aN
 have aE:=Vc F C α e hek aM A _
  (aw F C α e hek A aa ag af qRow ai _ _ _ (an.fY _) (ao.fY _)
   (ab.fY _))
 have aG:=ay F C α e hek A aa ag af qRow ai _ (ab.fY (2*qRow))
 have al:=S.OZ aa ag af aK aL ao an
  (progRowC F (polySim ab.F (2*(2*qRow)) ab.emb ab.r) A)
  (U_ F _ A aa ag af qRow ai) (F.IJ C α e hek)
  (1/2^F.saltBits) (1/(Fintype.card F.Msg:ℝ)) δ
  (C.adv (F.qDColl1C C)+C.adv F.qDColl2+F.qCollUU+1/2^F.P.n)
  (F.UE C α e hek) (F.UC C α e hek) aI (ar F C α e)
 have aD:=au F ε aJ ax C α e B ak aj av aq
 have aF:S.toScheme.pke=F.pkeC C α e:=rfl
 rw [aF] at al
 have aB: |qSeededIdealWinC F C α e hek A-1/2| =
  S.qIndCcaAdvantage (progRowC F (polySim ab.F (2*(2*qRow)) ab.emb ab.r) A):=by
  rw [aG];rfl
 refine aE.trans (add_le_add le_rfl (aB.le.trans (al.trans ?_)))
 unfold hopsBoundGDPB seedTerm failTerm challengeBound FamSpec.qccaBound
 have hM:(0:ℝ)≤Fintype.card F.Msg:=Nat.cast_nonneg _
 have aH:=Real.sqrt_le_sqrt (h:=show ((aa:ℝ)+1)*(2*
  (F.pkeC C α e).qCpaAdvantage B+4*aa*(1/(Fintype.card F.Msg:ℝ))+
  (Fintype.card F.Msg:ℝ)*(C.adv (F.qDColl1C C)+
   C.adv F.qDColl2+F.qCollUU+1/2^F.P.n))≤
  (aa+1)*(2*(C.adv (F.gameDCpaOf α e (F.qShadow B))+ε+
   (F.P.a*ak+F.P.b*aj))+4*aa/(Fintype.card F.Msg:ℝ)+
   (Fintype.card F.Msg:ℝ)*(C.adv (F.qDColl1C C)+
    C.adv F.qDColl2+ah+1/2^F.P.n)) by
  have hq:(0:ℝ)≤aa+1:=by positivity
  refine mul_le_mul_of_nonneg_left ?_ hq
  have:(4*aa*(1/(Fintype.card F.Msg:ℝ)):ℝ)=4*aa/(Fintype.card F.Msg:ℝ):=by
   ring
  rw [this]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left aD (by norm_num)) le_rfl)
   (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl aA) le_rfl) hM))
 exact add_le_add (add_le_add le_rfl (le_of_eq (by ring)))
  (mul_le_mul_of_nonneg_left aH (by norm_num))
theorem agM (r:ℕ) (ai:SeededProgramming)
 (ag:yu) (ab:BW) (af:yv)
 (ah:Uq r):GamgeeFamQCca r:=by
 intro al F hG ε aa ao aj α an ak e aq hek xofBytes
 exact ag5 ai ag ab af F (fun _=>famBound r) ε aa (ah F hG) ao aj α e aq
  hek xofBytes (U0 r al F hG α an ak e xofBytes)
theorem IV (h:Nl 1):Gamgee.QCCA.ah2:=by
 have aa:=h Concrete.GF256 Concrete.GF256 id id (fun _=>rfl)
 rw [F6] at aa
 have e:(10000*1^2:ℕ)=10000:=by norm_num
 rw [e] at aa
 exact aa
theorem bn8
 (h:UG spec128 (fun aE=>spec128.xofAdv aE spec128.DBad+(2:ℝ)^(-(1337:ℝ)/10))
  (1/2^98) (1/2^10000)):Gamgee.QCCA.Gamgee128QCca:=by
 intro α aD e aF hek xofBytes A ah ai ag qRow aw aj ak af ab aa aq ao B aA ax
 have ar:=h α e aF hek xofBytes (Gamgee.QCCA.ah3 α aD e xofBytes hek)
  (SQAdversary.of128 A) ah ai ag qRow ((SQAdversary.queryBounded_of128 A ah ai ag qRow).2 aw)
  aj ak af ab aa aq ao
 have hP:progRow spec128 (polySim aa.F (2*(2*qRow)) aa.emb aa.r)
  (SQAdversary.of128 A)=
  Gamgee.QCCA.progRow (polySim aa.F (2*(2*qRow)) aa.emb aa.r) A:=
  spec128_qProgRow _ A
 have hG:qSeededGameWith spec128 α e xofBytes hek
  (simLaw spec128 (polySim ab.F (2*(ah+2*ag+1)) ab.emb ab.r)
   (polySim af.F (2*(ai+2*ag)) af.emb af.r)
   (polySim aa.F (2*(qRow+spec128.P.n)) aa.emb aa.r)) (SQAdversary.of128 A)=
  Gamgee.QCCA.qSeededGameWith α e xofBytes hek
   (Gamgee.QCCA.simLaw (polySim ab.F (2*(ah+2*ag+1)) ab.emb ab.r)
    (polySim af.F (2*(ai+2*ag)) af.emb af.r)
    (polySim aa.F (2*(qRow+Gamgee.CPA.P128.n)) aa.emb aa.r)) A:=
  funext fun x=>spec128_qSeededGameWith α e xofBytes hek _ A x
 have al:(spec128.kem α e xofBytes hek).qCpaReduction (polyBSim ah ai ag aj ak af ab)
  (Gamgee.QCCA.progRow (polySim aa.F (2*(2*qRow)) aa.emb aa.r) A)=B:=rfl
 have an:spec128.qSeedAvg ((spec128.kem α e xofBytes hek).qCpaReduction
  (polyBSim ah ai ag aj ak af ab)
  (Gamgee.QCCA.progRow (polySim aa.F (2*(2*qRow)) aa.emb aa.r) A))=
  Gamgee.QCCA.seedAvg B:=
  (bpz _).trans (congrArg Gamgee.QCCA.seedAvg al)
 have au:spec128.qShadow ((spec128.kem α e xofBytes hek).qCpaReduction
  (polyBSim ah ai ag aj ak af ab)
  (Gamgee.QCCA.progRow (polySim aa.F (2*(2*qRow)) aa.emb aa.r) A))=
  Gamgee.QCCA.qShadow B:=
  (bpC _).trans (congrArg Gamgee.QCCA.qShadow al)
 have aB: ∀i<spec128.P.a,advK1 spec128.P (BKH (BK (spec128.code α e)
  (Gamgee.Quantum.shadow (spec128.qSeedAvg ((spec128.kem α e xofBytes hek).qCpaReduction
   (polyBSim ah ai ag aj ak af ab)
   (Gamgee.QCCA.progRow (polySim aa.F (2*(2*qRow)) aa.emb aa.r) A))))) i)≤
  aq:=by
  rw [an];exact aA
 have ay: ∀j<spec128.P.b,advC1 spec128.P (BCH (BC (spec128.code α e)
  (Gamgee.Quantum.shadow (spec128.qSeedAvg ((spec128.kem α e xofBytes hek).qCpaReduction
   (polyBSim ah ai ag aj ak af ab)
   (Gamgee.QCCA.progRow (polySim aa.F (2*(2*qRow)) aa.emb aa.r) A))))) j)≤
  ao:=by
  rw [an];exact ax
 rw [hP] at ar
 have av:=ar aB ay
 rw [←bpB,←hG,←ag6,←au]
 exact av
theorem boZ (ag:SeededProgramming) (af:yu)
 (aa:BW) (ab:yv) (ah:Nl 1):
 UG spec128 (fun aj=>spec128.xofAdv aj spec128.DBad+(2:ℝ)^(-(1337:ℝ)/10))
  (1/2^98) (1/2^10000):=by
 have ai:spec128.EncClose (1/2^98):=by
  have h:=I5 1 le_rfl Concrete.GF256 Concrete.GF256 id id (fun _=>rfl)
  rw [F6] at h
  exact h
 exact ag5 ag af aa ab spec128 _ _ _ spec128_layoutInj ai
  (IV ah)
end Gamgee.Fam
end
section
namespace Gamgee.Fam
open Filter Topology
open Gamgee.DFR.Asym (famParams famParamsAt famBound famBound_nonneg)
theorem bnz (r:ℕ):((famParams r).w:ℝ)=66*r:=by
 show ((66*r:ℕ):ℝ)=66*r
 push_cast;ring
theorem wH (m:ℝ) (r:ℕ):0<asymRate m r:=Real.rpow_pos_of_pos (by norm_num) _
theorem xH {m aa : ℝ} (h : m ≤ aa) (r : ℕ) : asymRate aa r ≤ asymRate m r := by
 unfold asymRate
 apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
 have : (0 : ℝ) ≤ 66 * r := by positivity
 nlinarith
theorem agj (m:ℝ) (r:ℕ):Real.sqrt (asymRate m r)=asymRate (m/2) r:=by
 rw [Real.sqrt_eq_rpow,asymRate,asymRate,←Real.rpow_mul (by norm_num)]
 congr 1;ring
theorem vZ (r k:ℕ) (ab:6*r≤k):1/(2:ℝ)^k≤asymRate (1/11) r:=by
 have aa: -((1/11:ℝ)*(66*(r:ℝ)))= -((6*r:ℕ):ℝ):=by push_cast;ring
 rw [asymRate,aa,Real.rpow_neg (by norm_num),Real.rpow_natCast,one_div]
 exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) ab)
theorem UV (r:ℕ) (aa:8≤r):famBound r=asymRate (1/11) r:=by
 unfold famBound;simp only [aa,↓reduceIte];rw [asymRate,bnz];congr 1;ring
theorem UT (F:FamSpec) (r:ℕ) (hG:F.G=famParams r)
 (ab:Fintype.card F.MsgSym=256):(Fintype.card F.Msg:ℝ)=2^(128*r):=by
 have aa:F.G.k=16*r:=by rw [hG];rfl
 have:Fintype.card F.Msg=2^(128*r):=by
  show Fintype.card (Fin F.G.k→F.MsgSym)=_
  rw [Fintype.card_fun,Fintype.card_fin,ab,aa,
   show (256:ℕ)=2^8 by norm_num,←pow_mul]
  ring_nf
 rw [this];push_cast;ring
theorem NI (F:FamSpec) (r:ℕ) (aa:1≤r) (hG:F.G=famParams r):
 2*((F.P.a:ℝ)+F.P.b)+8≤1204*r+8:=by
 have ab:(F.P.a:ℝ)≤512*r:=by exact_mod_cast bpq F r aa hG
 have af:(F.P.b:ℝ)=90*r:=by exact_mod_cast Vn F r hG
 linarith
theorem bnA (r:ℕ) (c C:ℝ) (aq:0≤C) (q a b af aa:ℕ) (ay:af≤q)
 (aA:aa≤q) (an ao ε ah ag ai:ℝ) (ax:an≤C*asymRate c r)
 (aB:ao≤C*asymRate c r) (aD:ε≤asymRate (1/11) r) (av:ah≤C*asymRate c r)
 (au:ag≤C*asymRate c r) (aw:ai≤asymRate (1/11) r):
 an+2*(ao+ε)+2*(a*ah+b*ag)+af/2^(128*r)+aa/2^(128*r)+
  aa*ai≤
  (q+1)*(2*((a:ℝ)+b)+8)*(C+1)*asymRate (min c (1/11)) r:=by
 set X:=asymRate (min c (1/11)) r with aJ
 have ar:0<X:=wH _ _
 have ab:C*asymRate c r≤C*X:=
  mul_le_mul_of_nonneg_left (xH (min_le_left _ _) r) aq
 have aj:asymRate (1/11) r≤X:=xH (min_le_right _ _) r
 have al:1/(2:ℝ)^(128*r)≤X:=(vZ r _ (by omega)).trans aj
 have hq:(af:ℝ)≤q:=by exact_mod_cast ay
 have ak:(aa:ℝ)≤q:=by exact_mod_cast aA
 have aH:(af:ℝ)/2^(128*r)≤q*X:=by
  rw [div_eq_mul_one_div]
  exact mul_le_mul hq al (by positivity) (by positivity)
 have aI:(aa:ℝ)/2^(128*r)≤q*X:=by
  rw [div_eq_mul_one_div]
  exact mul_le_mul ak al (by positivity) (by positivity)
 have aG:(aa:ℝ)*ai≤q*X:=
  (mul_le_mul_of_nonneg_left (aw.trans aj) (Nat.cast_nonneg _)).trans
   (mul_le_mul_of_nonneg_right ak ar.le)
 have aE:(a:ℝ)*ah≤a*(C*X):=mul_le_mul_of_nonneg_left (av.trans ab) (by positivity)
 have aF:(b:ℝ)*ag≤b*(C*X):=mul_le_mul_of_nonneg_left (au.trans ab) (by positivity)
 have aK:C*X+2*(C*X+X)+2*(a*(C*X)+b*(C*X))+q*X+q*X+q*X≤
  (q+1)*(2*((a:ℝ)+b)+8)*(C+1)*X:=by
  rw [←sub_nonneg]
  have e:(q+1)*(2*((a:ℝ)+b)+8)*(C+1)*X-
   (C*X+2*(C*X+X)+2*(a*(C*X)+b*(C*X))+q*X+q*X+q*X)=
   X*(q*(2*(a+b)*C+2*(a+b)+8*C+5)+2*(a+b)+5*C+6):=by
   ring
  rw [e];positivity
 linarith [ax.trans ab,aB.trans ab,aD.trans aj]
theorem bnC (r:ℕ) (c C:ℝ) (av:0≤C) (q a b aa an al n:ℕ) (aK:aa≤q)
 (aL:an≤q) (aJ:al≤q) (bf:128*r+6*r≤n) (δ aj ε ah ag ab af:ℝ)
 (aM:δ≤asymRate (1/11) r) (aB:aj≤C*asymRate c r)
 (aN:ε≤asymRate (1/11) r) (aF:ah≤C*asymRate c r) (aE:ag≤C*asymRate c r)
 (aA:2^(128*r)*ab≤C*asymRate c r)
 (aD:2^(128*r)*af≤asymRate (1/11) r):
 2*an*Real.sqrt (1/2^(128*r))
  +(4*(aa+al+1)+4*(aa+1))*Real.sqrt δ
  +2*Real.sqrt ((aa+1)*(2*(aj+ε+(a*ah+b*ag))
   +4*aa/(2^(128*r):ℝ)
   +(2^(128*r):ℝ)*(ab+af+1/2^n)))≤
  (q+1)*(4*((a:ℝ)+b)+28)*(C+1)*asymRate (min c (1/11)/2) r:=by
 set m:=min c (1/11) with bd
 set X:=asymRate m r with bb
 have ba:0<X:=wH _ _
 have ak:C*asymRate c r≤C*X:=
  mul_le_mul_of_nonneg_left (xH (min_le_left _ _) r) av
 have ai:asymRate (1/11) r≤X:=xH (min_le_right _ _) r
 have ao:Real.sqrt X=asymRate (m/2) r:=agj m r
 set Y:=asymRate (m/2) r with bc
 have ay:0<Y:=wH _ _
 have aI:(aa:ℝ)≤q:=by exact_mod_cast aK
 have bg:(an:ℝ)≤q:=by exact_mod_cast aL
 have bh:(al:ℝ)≤q:=by exact_mod_cast aJ
 have ax:Real.sqrt (1/2^(128*r))≤Y:=by
  rw [←ao];exact Real.sqrt_le_sqrt ((vZ r _ (by omega)).trans ai)
 have aY:2*(an:ℝ)*Real.sqrt (1/2^(128*r))≤2*q*Y:=
  mul_le_mul (by linarith) ax (Real.sqrt_nonneg _) (by positivity)
 have aw:Real.sqrt δ≤Y:=by rw [←ao];exact Real.sqrt_le_sqrt (aM.trans ai)
 have aZ:(4*((aa:ℝ)+al+1)+4*(aa+1))*Real.sqrt δ≤(12*q+8)*Y:=
  mul_le_mul (by linarith) aw (Real.sqrt_nonneg _) (by positivity)
 have hM:(2:ℝ)^(128*r)*(1/2^n)≤X:=by
  have h:(2:ℝ)^(128*r)*(1/2^n)=1/2^(n-128*r):=by
   rw [mul_one_div,div_eq_div_iff (by positivity) (by positivity),one_mul,←pow_add]
   congr 1;omega
  rw [h];exact (vZ r _ (by omega)).trans ai
 have aW:4*(aa:ℝ)/2^(128*r)≤4*q*X:=by
  rw [mul_div_assoc]
  have:(aa:ℝ)/2^(128*r)≤q*X:=by
   rw [div_eq_mul_one_div]
   exact mul_le_mul aI ((vZ r _ (by omega)).trans ai) (by positivity)
    (by positivity)
  nlinarith
 have aU:(a:ℝ)*ah≤a*(C*X):=mul_le_mul_of_nonneg_left (aF.trans ak) (by positivity)
 have aV:(b:ℝ)*ag≤b*(C*X):=mul_le_mul_of_nonneg_left (aE.trans ak) (by positivity)
 set K:=(2*((a:ℝ)+b)+7)*(C+1) with aq
 have aX:1≤K:=by
  have:(1:ℝ)≤2*((a:ℝ)+b)+7:=by
   have:(0:ℝ)≤(a:ℝ)+b:=by positivity
   linarith
  nlinarith
 have aG:2*(aj+ε+(a*ah+b*ag))+4*aa/(2^(128*r):ℝ)
  +(2^(128*r):ℝ)*(ab+af+1/2^n)≤(q+1)*K*X:=by
  have ar:(2^(128*r):ℝ)*(ab+af+1/2^n)=
   2^(128*r)*ab+2^(128*r)*af+2^(128*r)*(1/2^n):=by ring
  rw [ar]
  have aO:2*(C*X+X+(a*(C*X)+b*(C*X)))+4*q*X+(C*X+X+X)≤
   (q+1)*K*X:=by
   rw [←sub_nonneg,aq]
   have e:(q+1)*((2*((a:ℝ)+b)+7)*(C+1))*X-
    (2*(C*X+X+(a*(C*X)+b*(C*X)))+4*q*X+(C*X+X+X))=
    X*(q*((2*(a+b)+7)*(C+1)-4)+2*(a+b)+4*C+3):=by ring
   rw [e]
   have:(0:ℝ)≤(2*(a+b)+7)*(C+1)-4:=by
    have:(7:ℝ)≤(2*(a+b)+7)*(C+1):=by
     have aT:(7:ℝ)≤2*(a+b)+7:=by
      have:(0:ℝ)≤(a:ℝ)+b:=by positivity
      linarith
     nlinarith
    linarith
   positivity
  linarith [aB.trans ak,aN.trans ai,aA.trans ak,aD.trans ai]
 have aH:((aa:ℝ)+1)*(2*(aj+ε+(a*ah+b*ag))+
  4*aa/(2^(128*r):ℝ)+(2^(128*r):ℝ)*(ab+af+1/2^n))≤
  (q+1)^2*K*X:=by
  calc _≤((aa:ℝ)+1)*((q+1)*K*X):=mul_le_mul_of_nonneg_left aG (by positivity)
   _≤((q:ℝ)+1)*((q+1)*K*X):=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
   _=_:=by ring
 have a_:2*Real.sqrt (((aa:ℝ)+1)*(2*(aj+ε+(a*ah+b*ag))+
  4*aa/(2^(128*r):ℝ)+(2^(128*r):ℝ)*(ab+af+1/2^n)))≤
  2*((q+1)*K*Y):=by
  have aP:=Real.sqrt_le_sqrt aH
  have aQ:Real.sqrt ((q+1)^2*K*X)=(q+1)*Real.sqrt K*Y:=by
   rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity),ao]
  have au:Real.sqrt K≤K:=by
   rw [Real.sqrt_le_left (by linarith)];nlinarith
  have aR:(q+1)*Real.sqrt K*Y≤(q+1)*K*Y:=
   mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left au (by positivity)) ay.le
  linarith
 have aO:2*q*Y+(12*q+8)*Y+2*((q+1)*K*Y)≤
  (q+1)*(4*((a:ℝ)+b)+28)*(C+1)*Y:=by
  rw [←sub_nonneg,aq]
  have e:(q+1)*(4*((a:ℝ)+b)+28)*(C+1)*Y-
   (2*q*Y+(12*q+8)*Y+2*((q+1)*((2*((a:ℝ)+b)+7)*(C+1))*Y))=
   Y*(14*(q+1)*C+6):=by ring
  rw [e];positivity
 linarith
theorem agd (r j k:ℕ) (h:j+6*r≤k):
 (2:ℝ)^j*(1/2^k)≤asymRate (1/11) r:=by
 have e:(2:ℝ)^j*(1/2^k)=1/2^(k-j):=by
  rw [mul_one_div,div_eq_div_iff (by positivity) (by positivity),one_mul,←pow_add]
  congr 1;omega
 rw [e];exact vZ r _ (by omega)
theorem IS (F:FamSpec) (r:ℕ) (hG:F.G=famParams r):F.P.n=24704*r^2:=by
 rw [DL F r hG];rfl
theorem agf (F:FamSpec) (r:ℕ) (ab:1≤r) (hG:F.G=famParams r):
 Gamgee.S2D.p0 F.P.n≤1/2:=by
 have aa:1≤F.P.n:=by rw [IS F r hG];nlinarith
 unfold Gamgee.S2D.p0
 apply one_div_le_one_div_of_le (by norm_num)
 calc (2:ℝ)=2^1:=by norm_num
  _≤2^F.P.n:=pow_le_pow_right₀ (by norm_num) aa
theorem agg (F:FamSpec) (r:ℕ) (aa:1≤r) (hG:F.G=famParams r):
 Gamgee.S2D.p0 F.P.n≤asymRate (1/11) r:=by
 unfold Gamgee.S2D.p0
 exact vZ r _ (by rw [IS F r hG];nlinarith)
theorem aga (F:FamSpec) (r:ℕ) (aa:1≤r) (hG:F.G=famParams r):
 4*((F.P.a:ℝ)+F.P.b)+28≤2408*r+28:=by
 have:=NI F r aa hG;linarith
theorem bny (n:ℕ) (ab:3≤n):
 1/2≤Gamgee.Quantum.tLoss n (Gamgee.S2D.p0 n):=by
 unfold Gamgee.Quantum.tLoss Gamgee.S2D.p0
 have aa:(2:ℝ)≤2^(n*n)*(1/2^n)^2:=by
  rw [div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity),←pow_mul]
  calc (2:ℝ)*2^(n*2)=2^(n*2+1):=by rw [pow_succ];ring
   _≤2^(n*n):=pow_le_pow_right₀ (by norm_num) (by nlinarith)
 have:1/(2^(n*n)*(1/2^n)^2:ℝ)≤1/2:=
  one_div_le_one_div_of_le (by norm_num) aa
 linarith
theorem bnx (a b C X aa p al ak aj ai:ℝ) (aE:1≤a) (aG:0<b) (aw:0≤C)
 (ay:0<X) (ah:X≤aa) (aI:p≤1/2) (aJ:p≤aa)
 (aK:2*al+2*ak≤aa) (aM:0≤al) (aL:0≤ak)
 (aD:aj≤C*X) (aB:ai≤C*X):
 0<16*(a+b)*(C+1)*X∧
 aj<(1-p)*(16*(a+b)*(C+1)*X)/4/(2*a)∧
 ai<16*(a+b)*(C+1)*X/4/(2*b)∧
 16*(a+b)*(C+1)*X+2*al≤(16*(a+b)*(C+1)+2)*aa∧
 16*(a+b)*(C+1)*X+(p-p*p)+2*ak≤(16*(a+b)*(C+1)+2)*aa∧
 C*X≤(16*(a+b)*(C+1)+2)*aa:=by
 have ar:0<(C+1)*X:=by positivity
 have aF:0<a+b:=by linarith
 have ax:16*(a+b)*(C+1)*X=16*(a+b)*((C+1)*X):=by ring
 have au:C*X<(C+1)*X:=by nlinarith
 have av:0≤16*(a+b)*(C+1):=by positivity
 have aH:16*(a+b)*(C+1)*X≤16*(a+b)*(C+1)*aa:=
  mul_le_mul_of_nonneg_left ah av
 have aq:(16*(a+b)*(C+1)+2)*aa=16*(a+b)*(C+1)*aa+2*aa:=by ring
 have aA:0<aa:=lt_of_lt_of_le ay ah
 refine ⟨by rw [ax];positivity,?_,?_,?_,?_,?_⟩
 ·rw [lt_div_iff₀ (by positivity)]
  have an:aj*(2*a)≤C*X*(2*a):=mul_le_mul_of_nonneg_right aD (by positivity)
  have af:C*X*(2*a)<(C+1)*X*(2*a):=mul_lt_mul_of_pos_right au (by positivity)
  have ab:(1-p)*(16*(a+b)*(C+1)*X)/4=
   ((1-p)*(4*(a+b)))*((C+1)*X):=by
   ring
  have ag:2*a≤(1-p)*(4*(a+b)):=by nlinarith
  have ao:=mul_le_mul_of_nonneg_right ag ar.le
  rw [ab];nlinarith
 ·rw [lt_div_iff₀ (by positivity)]
  have an:ai*(2*b)≤C*X*(2*b):=mul_le_mul_of_nonneg_right aB (by positivity)
  have af:C*X*(2*b)<(C+1)*X*(2*b):=mul_lt_mul_of_pos_right au (by positivity)
  have ab:16*(a+b)*(C+1)*X/4=(4*(a+b))*((C+1)*X):=by ring
  have ag:2*b≤4*(a+b):=by linarith
  have ao:=mul_le_mul_of_nonneg_right ag ar.le
  rw [ab];nlinarith
 ·rw [aq];linarith
 ·have:p-p*p≤p:=by nlinarith
  rw [aq];linarith
 ·have an:C*X≤C*aa:=mul_le_mul_of_nonneg_left ah aw
  have af:C≤16*(a+b)*(C+1)+2:=by nlinarith
  have ao:=mul_le_mul_of_nonneg_right af aA.le
  linarith
theorem bnw (a b C X aa p L al ak aj ai:ℝ) (aF:1≤a) (aH:0<b)
 (aw:0≤C) (ay:0<X) (ah:X≤aa) (aJ:p≤1/2) (aK:p≤aa)
 (aE:1/2≤L) (aM:2*al+2*ak≤aa) (aO:0≤al) (aN:0≤ak)
 (aD:aj≤C*X) (aB:ai≤C*X):
 0<32*(a+b)*(C+1)*X∧
 aj<(1-p)*(32*(a+b)*(C+1)*X)/4*L/(2*a)∧
 ai<32*(a+b)*(C+1)*X/4*L/(2*b)∧
 32*(a+b)*(C+1)*X+p+2*al≤(32*(a+b)*(C+1)+3)*aa∧
 32*(a+b)*(C+1)*X+(p-p*p)+p+2*ak≤(32*(a+b)*(C+1)+3)*aa∧
 C*X≤(32*(a+b)*(C+1)+3)*aa:=by
 have ar:0<(C+1)*X:=by positivity
 have aG:0<a+b:=by linarith
 have ax:32*(a+b)*(C+1)*X=32*(a+b)*((C+1)*X):=by ring
 have au:C*X<(C+1)*X:=by nlinarith
 have av:0≤32*(a+b)*(C+1):=by positivity
 have aI:32*(a+b)*(C+1)*X≤32*(a+b)*(C+1)*aa:=
  mul_le_mul_of_nonneg_left ah av
 have aq:(32*(a+b)*(C+1)+3)*aa=32*(a+b)*(C+1)*aa+3*aa:=by ring
 have aA:0<aa:=lt_of_lt_of_le ay ah
 refine ⟨by rw [ax];positivity,?_,?_,?_,?_,?_⟩
 ·rw [lt_div_iff₀ (by positivity)]
  have an:aj*(2*a)≤C*X*(2*a):=mul_le_mul_of_nonneg_right aD (by positivity)
  have af:C*X*(2*a)<(C+1)*X*(2*a):=mul_lt_mul_of_pos_right au (by positivity)
  have ab:(1-p)*(32*(a+b)*(C+1)*X)/4*L=
   ((1-p)*L*(8*(a+b)))*((C+1)*X):=by ring
  have aL:1/4≤(1-p)*L:=by nlinarith
  have ag:2*a≤(1-p)*L*(8*(a+b)):=by nlinarith
  have ao:=mul_le_mul_of_nonneg_right ag ar.le
  rw [ab];nlinarith
 ·rw [lt_div_iff₀ (by positivity)]
  have an:ai*(2*b)≤C*X*(2*b):=mul_le_mul_of_nonneg_right aB (by positivity)
  have af:C*X*(2*b)<(C+1)*X*(2*b):=mul_lt_mul_of_pos_right au (by positivity)
  have ab:32*(a+b)*(C+1)*X/4*L=(L*(8*(a+b)))*((C+1)*X):=by ring
  have ag:2*b≤L*(8*(a+b)):=by nlinarith
  have ao:=mul_le_mul_of_nonneg_right ag ar.le
  rw [ab];nlinarith
 ·rw [aq];linarith
 ·have:p-p*p≤p:=by nlinarith
  rw [aq];linarith
 ·have an:C*X≤C*aa:=mul_le_mul_of_nonneg_left ah aw
  have af:C≤32*(a+b)*(C+1)+3:=by nlinarith
  have ao:=mul_le_mul_of_nonneg_right af aA.le
  linarith
theorem NJ (r:ℕ):Uq r:=fun F hG=>agU F r hG
section
open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Cslib.Quantum Cslib.Quantum.QROM
open Gamgee.CPA (Params pr advK1 advC1 BKH BK BCH BC)
open Gamgee.FO (SP)
open Gamgee.S2D (p0 lChoice lChoiceC)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC etaK etaC)
open Gamgee.Quantum (qMixKLazy qMixCLazy)
theorem agb (F:FamSpec) (r:ℕ) (aF:8≤r) (hG:F.G=famParams r)
 (h:GamgeeFamCca r)
 (al:F.EncClose (1/2^(60*r+38))) (aG:F.saltBits=128*r)
 (aA:Fintype.card F.MsgSym=256) (α:F.S) (aI:α≠0)
 (ay: ∀i j:ℕ,i<F.G.n1→j<F.G.n1→α^i=α^j→i=j)
 (e:F.S≃ReedMuller.code F.G.m F.G.mult) (ah:F.Sd→F.KeyMat) (hek:F.PKs→F.Sd)
 (xofBytes:F.Th→F.EncBytes) (A:F.SeededAdversary) (q ag af qRow:ℕ)
 (aE:ag≤q) (aD:af≤q) (aq: ∀ω,F.gameJointBounded (A.run ω) ag)
 (an: ∀ω,F.gameRejectionBounded (A.run ω) af) (ar: ∀ω,F.gameRowBounded (A.run ω) qRow)
 (c C:ℝ) (aj:0≤C) (ab aa:ℝ)
 (ao: ∀i<F.P.a,
  advK1 F.P (BKH (BK (F.code α e) (SP (F.cpaB α e xofBytes hek qRow A))) i)≤ab)
 (ak: ∀j<F.P.b,
  advC1 F.P (BCH (BC (F.code α e) (SP (F.cpaB α e xofBytes hek qRow A))) j)≤aa)
 (ax:ab≤C*asymRate c r) (aw:aa≤C*asymRate c r)
 (aB:F.prgKAdv ah (F.gameSeededGameWith α e xofBytes hek A)≤C*asymRate c r)
 (aH:F.xofAdv xofBytes (F.DCpa α e xofBytes hek qRow A)≤C*asymRate c r):
 |pr (F.seededGuessGame α e xofBytes hek ah A)-1/2| ≤
  (q+1)*(1204*r+8)*(C+1)*asymRate (min c (1/11)) r:=by
 have av:=h (by omega) F hG (1/2^(60*r+38)) al α aI ay e ah hek xofBytes A ag af
  qRow aq an ar ab aa ao ak
 rw [aG,UT F r hG aA] at av
 have ht:=bnA r c C aj q F.P.a F.P.b af ag aD aE
  (F.prgKAdv ah (F.gameSeededGameWith α e xofBytes hek A))
  (F.xofAdv xofBytes (F.DCpa α e xofBytes hek qRow A)) (1/2^(60*r+38)) ab aa
  (famBound r) aB aH (vZ r _ (by omega)) ax aw (UV r aF).le
 have au:=NI F r (by omega) hG
 have aK:=wH (min c (1/11)) r
 have aL:((q:ℝ)+1)*(2*((F.P.a:ℝ)+F.P.b)+8)*(C+1)*
  asymRate (min c (1/11)) r≤(q+1)*(1204*r+8)*(C+1)*
  asymRate (min c (1/11)) r:=by
  have ai:(0:ℝ)≤(q+1):=by positivity
  have aJ:(0:ℝ)≤(C+1)*asymRate (min c (1/11)) r:=by positivity
  have:=mul_le_mul_of_nonneg_left au ai
  nlinarith
 linarith
theorem bok (h: ∀r,8≤r→GamgeeFamCca r):
 GamgeeFamCcaAsymptotic:=by
 intro F hG ai _hsd _hth ay au α aB ar e aF hek xofBytes A q aE aD qRow ax aw al aj an c C
  ag af ab ak ah aq ao av aA r aa
 exact agb (F r) r aa (hG r aa) (h r aa) (ai r aa) (ay r aa) (au r aa) (α r) (aB r aa)
  (ar r aa) (e r)
  (aF r) (hek r) (xofBytes r) (A r) (q r) (aE r) (aD r) (qRow r) (ax r) (aw r) (al r)
  (aj r) (an r) c C ag (af r) (ab r) (ak r) (ah r) (aq r aa) (ao r aa) (av r aa)
  (aA r aa)
theorem bns (F:FamSpec) (r:ℕ) (aY:8≤r) (hG:F.G=famParams r)
 (h:GamgeeFamCca r) (aK:F.EncClose (1/2^(60*r+38))) (_hsd:F.sdBits=256*r)
 (_hth:F.thetaBits=256*r)
 (aZ:F.saltBits=128*r)
 (ax:Fintype.card F.MsgSym=256) (α:F.S) (bf:α≠0)
 (aQ: ∀i j:ℕ,i<F.G.n1→j<F.G.n1→α^i=α^j→i=j)
 (e:F.S≃ReedMuller.code F.G.m F.G.mult) (ak:F.Sd→F.KeyMat) (hek:F.PKs→F.Sd)
 (xofBytes:F.Th→F.EncBytes) (A:F.SeededAdversary) (q ab aa qRow:ℕ)
 (aX:ab≤q) (aW:aa≤q) (au: ∀ω,F.gameJointBounded (A.run ω) ab)
 (ar: ∀ω,F.gameRejectionBounded (A.run ω) aa) (av: ∀ω,F.gameRowBounded (A.run ω) qRow)
 (c C:ℝ) (aG:0≤C) (aI:US) (af:ℕ)
 (aJ: ∀ω,searchDecapsBounded F (A.run ω) af) {ag:ℕ} (ah:A.Coins≃Coin ag)
 (aM:searchFairTape F A ah) {aE aD:ℕ}
 (an:Coin aE≃CoinsK F.P (famWidth r) (searchC1 F 8) (ag+searchC2 F ab aa af qRow))
 (al:Coin aD≃CoinsC F.P (famWidth r) (searchC1 F 8) (ag+searchC2 F ab aa af qRow))
 (aj ai:ℝ)
 (aU:mixWinK F.P.w (lChoice F.P.n (asymE0 F.P C c r)) F.P.a
  (DKc (F.code α e) (searchCpaBProg F α e xofBytes hek 8 qRow A ah ab aa af)
   (famWidth r) an)≤aj)
 (aT:mixWinC F.P.wr (lChoiceC F.P.n (asymE0 F.P C c r)) F.P.b
  (DCc (F.code α e) (searchCpaBProg F α e xofBytes hek 8 qRow A ah ab aa af)
   (famWidth r) al)≤ai)
 (bh:aj≤C*asymRate c r) (bg:ai≤C*asymRate c r)
 (aV:F.prgKAdv ak (F.gameSeededGameWith α e xofBytes hek A)≤C*asymRate c r)
 (bd:F.xofAdv xofBytes (F.DCpa α e xofBytes hek qRow A)≤C*asymRate c r):
 |pr (F.seededGuessGame α e xofBytes hek ak A)-1/2| ≤
  (q+1)*(1204*r+8)*(9632*r+3)*(C+1)*asymRate (min c (1/11)) r:=by
 have aN:(1:ℝ)≤F.P.a:=by exact_mod_cast ahv F r hG
 have aO:(0:ℝ)<F.P.b:=by
  have:=Vn F r hG;have:0<F.P.b:=by omega
  exact_mod_cast this
 have bb:1≤F.P.w:=by rw [ahw F r hG];omega
 have bc:1≤F.P.wr:=by rw [ahx F r hG];omega
 have bo:0≤p0 F.P.n:=by unfold p0;positivity
 have ao:asymRate (1/11) r≤asymRate (min c (1/11)) r:=
  xH (min_le_right _ _) r
 have bj:=ahu F r (by omega) hG
 obtain ⟨aw,ba,a_,aL,aH,aq⟩:=bnx F.P.a F.P.b C (asymRate c r)
  (asymRate (min c (1/11)) r) (p0 F.P.n) (etaK F.P (famWidth r)) (etaC F.P (famWidth r)) aj ai
  aN aO aG (wH _ _) (xH (min_le_left _ _) r)
  (agf F r (by omega) hG) ((agg F r (by omega) hG).trans ao)
  (bj.trans ((vZ r _ (by omega)).trans ao))
  (Vl F.P (famWidth r)) (Vk F.P (famWidth r)) bh bg
 have aF:=(aI F 8 (by rw [ax];norm_num) α e xofBytes hek A ag ah ab aa af qRow
  aM au ar aJ av).2
 have aB:=bpt (F.code α e) bb _ (famWidth r) an (asymE0 F.P C c r) aw aj aU ba
 have aA:=bps (F.code α e) bc _ (famWidth r) al (asymE0 F.P C c r) aw ai aT a_
 rw [aF] at aB aA
 have ay:=agb F r aY hG h aK aZ ax α bf aQ e ak hek xofBytes A q ab aa
  qRow aX aW au ar av (min c (1/11)) (16*((F.P.a:ℝ)+F.P.b)*(C+1)+2)
  (by positivity) _ _ (fun i aP=>(aB i aP).le) (fun j aR=>(aA j aR).le) aL aH
  (aV.trans aq) (bd.trans aq)
 rw [min_eq_left (min_le_right c (1/11))] at ay
 have bk:=wH (min c (1/11)) r
 have bl:=NI F r (by omega) hG
 have bn:16*((F.P.a:ℝ)+F.P.b)*(C+1)+2+1≤(9632*r+3)*(C+1):=by
  have:16*((F.P.a:ℝ)+F.P.b)≤9632*r:=by linarith
  nlinarith
 calc _≤((q:ℝ)+1)*(1204*r+8)*(16*((F.P.a:ℝ)+F.P.b)*(C+1)+2+1)*
  asymRate (min c (1/11)) r:=ay
  _≤((q:ℝ)+1)*(1204*r+8)*((9632*r+3)*(C+1))*
   asymRate (min c (1/11)) r:=by gcongr
  _=_:=by ring
theorem FamSpec.blV (F:FamSpec) {p K:ℝ} {aa ak ab:ℕ}
 {δ ag ε aj ai af ah:ℝ}
 (h: |p-1/2| ≤K+F.qccaBound aa ak ab δ ag ε aj ai af ah)
 (av:0≤p) (aw:p≤1) (aq:0≤K):
 |p-1/2| ≤K+F.Nt aa ak ab δ ag ε aj ai af ah:=by
 rcases bv0 ((aa:ℝ)+ab+1) ((aa:ℝ)+1) δ (by positivity)
  (by positivity) with al|ar
 ·refine h.trans (add_le_add le_rfl ?_)
  unfold FamSpec.qccaBound FamSpec.Nt
  have:(8*((aa:ℝ)+ab+1)^2+8*((aa:ℝ)+1)^2)*δ≤
   (4*((aa:ℝ)+ab+1)+4*((aa:ℝ)+1))*Real.sqrt δ:=by
   calc (8*((aa:ℝ)+ab+1)^2+8*((aa:ℝ)+1)^2)*δ
    =8*((aa:ℝ)+ab+1)^2*δ+8*((aa:ℝ)+1)^2*δ:=by ring
    _≤4*((aa:ℝ)+ab+1)*Real.sqrt δ+4*((aa:ℝ)+1)*Real.sqrt δ:=al
    _=(4*((aa:ℝ)+ab+1)+4*((aa:ℝ)+1))*Real.sqrt δ:=by ring
  linarith
 ·have au: |p-1/2| ≤1/2:=abs_le.mpr ⟨by linarith,by linarith⟩
  have an:0≤2*(ak:ℝ)*Real.sqrt (1/2^F.saltBits):=by positivity
  have ao:0≤2*Real.sqrt (((aa:ℝ)+1)*(2*(ag+ε+(F.P.a*aj+F.P.b*ai))
   +4*aa/(Fintype.card F.Msg:ℝ)
   +(Fintype.card F.Msg:ℝ)*(af+ah+1/2^F.P.n))):=by positivity
  have e:(4*((aa:ℝ)+ab+1)+4*((aa:ℝ)+1))*Real.sqrt δ=
   4*((aa:ℝ)+ab+1)*Real.sqrt δ+4*((aa:ℝ)+1)*Real.sqrt δ:=by ring
  unfold FamSpec.Nt
  rw [e]
  linarith
theorem NK (r:ℕ):(1:ℝ)/2^(10000*r^2)≤1/2^(10000*r):=
 one_div_pow_le_one_div_pow_of_le (by norm_num) (by nlinarith [Nat.le_self_pow (two_ne_zero) r])
theorem agh (F : FamSpec) (r : ℕ) (aN : 8 ≤ r) (hG : F.G = famParams r)
 (C : CoinSpec F) (aP : F.saltBits = 128 * r)
 (aH : Fintype.card F.MsgSym = 256) (α : F.S)
 (e : F.S ≃ ReedMuller.code F.G.m F.G.mult) (an : F.Sd → F.KeyMat) (hek : F.PKs → F.Sd)
 (al : QCcaBoundAtC F C α e an hek (famBound r) (1 / 2 ^ (60 * r + 38))
  (1 / 2 ^ (10000 * r)))
 (A : SQAdversaryC F C.R) (q ah ai ab qRow : ℕ) (aL : ah ≤ q)
 (aM : ai ≤ q) (aK : ab ≤ q) (av : A.QueryBounded ah ai ab qRow)
 (aq : PolyTable F.qJIn C.R) (ar : PolyTable (Ciphertext F.CT F.Salt) F.Sd)
 (ag : PolyTable F.qRIn F.Sd) (af : PolyTable F.qJIn (F.Sd × C.R))
 (aa : PolyTable F.qRowIn F.qRowVal) (c K : ℝ) (aE : 0 ≤ c) (ao : 0 ≤ K)
 (ak aj : ℝ) :
 let B := (F.kemC C α e hek).qCpaReduction (polyBSim ah ai ab aq ar ag af)
  (progRowC F (polySim aa.F (2 * (2 * qRow)) aa.emb aa.r) A)
 (∀ i < F.P.a, advK1 F.P (BKH (BK (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) i) ≤
  ak) →
 (∀ j < F.P.b, advC1 F.P (BCH (BC (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) j) ≤
  aj) →
 ak ≤ K * asymRate c r → aj ≤ K * asymRate c r →
 F.prgKAdv an (qSeededGameWithC F C α e hek
  (simLawC F C (polySim af.F (2 * (ah + 2 * ab + 1)) af.emb af.r)
   (polySim ag.F (2 * (ai + 2 * ab)) ag.emb ag.r)
   (polySim aa.F (2 * (qRow + F.P.n)) aa.emb aa.r)) A) ≤ K * asymRate c r →
 C.adv (F.gameDCpaOf α e (F.qShadow B)) ≤ K * asymRate c r →
 2 ^ (128 * r) * (C.adv (F.qDColl1C C) + C.adv F.qDColl2) ≤
  K * asymRate c r →
 |qSeededWinC F C α e hek an A - 1 / 2| ≤
  (q + 1) * (2408 * r + 29) * (K + 1) * asymRate (min c (1 / 11) / 2) r := by
 intro B ay ax aG aF aJ aQ aw
 have al := F.blV (al A ah ai ab qRow av aq ar ag af aa ak aj ay ax)
  (Gamgee.CPA.ye _) (Gamgee.CPA.w4 _) (abs_nonneg _)
 unfold FamSpec.Nt at al
 have aO : Real.sqrt (1 / 2 ^ F.saltBits) = Real.sqrt (1 / 2 ^ (128 * r)) := by rw [aP]
 rw [aO, UT F r hG aH] at al
 have aI : 128 * r + 6 * r ≤ F.P.n := by rw [IS F r hG]; nlinarith
 have hq := bnC r c K ao q F.P.a F.P.b ah ai ab F.P.n aL aM aK aI (famBound r)
  (C.adv (F.gameDCpaOf α e (F.qShadow B))) (1 / 2 ^ (60 * r + 38)) ak aj
  (C.adv (F.qDColl1C C) + C.adv F.qDColl2)
  (1 / 2 ^ (10000 * r)) (UV r aN).le aQ
  (vZ r _ (by omega)) aG aF aw (agd r _ _ (by omega))
 set m := min c (1 / 11) with aV
 have aW : 0 ≤ m := le_min aE (by norm_num)
 set Y := asymRate (m / 2) r with aT
 have aB : 0 < Y := wH _ _
 have aA : asymRate c r ≤ Y := xH (by linarith [min_le_left c (1 / 11)]) r
 have aY : F.prgKAdv an (qSeededGameWithC F C α e hek
  (simLawC F C (polySim af.F (2 * (ah + 2 * ab + 1)) af.emb af.r)
   (polySim ag.F (2 * (ai + 2 * ab)) ag.emb ag.r)
   (polySim aa.F (2 * (qRow + F.P.n)) aa.emb aa.r)) A) ≤ K * Y :=
  aJ.trans (mul_le_mul_of_nonneg_left aA ao)
 have aD := aga F r (by omega) hG
 have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
 have aX : ((q : ℝ) + 1) * (4 * ((F.P.a : ℝ) + F.P.b) + 28) * (K + 1) * Y ≤
  (q + 1) * (2408 * r + 28) * (K + 1) * Y := by
  have aR : (0 : ℝ) ≤ (K + 1) * Y := by positivity
  have := mul_le_mul_of_nonneg_left aD (show (0 : ℝ) ≤ q + 1 by positivity)
  nlinarith
 have aU : K * Y ≤ (q + 1) * (K + 1) * Y := by
  have : K ≤ (q + 1) * (K + 1) := by nlinarith
  exact mul_le_mul_of_nonneg_right this aB.le
 have au : ((q : ℝ) + 1) * (2408 * r + 29) * (K + 1) * Y =
  (q + 1) * (2408 * r + 28) * (K + 1) * Y + (q + 1) * (K + 1) * Y := by ring
 rw [au]
 linarith
theorem bnt (F:FamSpec) (r:ℕ) (aK:8≤r) (hG:F.G=famParams r)
 (h:GamgeeFamQCca r) (aw:F.EncClose (1/2^(60*r+38)))
 (ay:F.qCollUU≤1/2^(10000*r^2)) (aL:F.saltBits=128*r)
 (aF:Fintype.card F.MsgSym=256) (α:F.S) (aN:α≠0)
 (aE: ∀i j:ℕ,i<F.G.n1→j<F.G.n1→α^i=α^j→i=j)
 (e:F.S≃ReedMuller.code F.G.m F.G.mult) (aj:F.Sd→F.KeyMat) (hek:F.PKs→F.Sd)
 (xofBytes:F.Th→F.EncBytes) (A:SQAdversary F) (q af ag ab qRow:ℕ) (aI:af≤q)
 (aJ:ag≤q) (aH:ab≤q) (aq:A.QueryBounded af ag ab qRow)
 (an:PolyTable F.qJIn F.Th) (ao:PolyTable (Ciphertext F.CT F.Salt) F.Sd)
 (ai:PolyTable F.qRIn F.Sd) (ah:PolyTable F.qJIn (F.Sd×F.Th))
 (aa:PolyTable F.qRowIn F.qRowVal) (c C:ℝ) (aA:0≤c) (ar:0≤C)
 (al ak:ℝ):
 let B:=(F.kem α e xofBytes hek).qCpaReduction (polyBSim af ag ab an ao ai ah)
  (progRow F (polySim aa.F (2*(2*qRow)) aa.emb aa.r) A)
 (∀i<F.P.a,advK1 F.P (BKH (BK (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) i)≤
  al)→
 (∀j<F.P.b,advC1 F.P (BCH (BC (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) j)≤
  ak)→
 al≤C*asymRate c r→ak≤C*asymRate c r→
 F.prgKAdv aj (qSeededGameWith F α e xofBytes hek
  (simLaw F (polySim ah.F (2*(af+2*ab+1)) ah.emb ah.r)
   (polySim ai.F (2*(ag+2*ab)) ai.emb ai.r)
   (polySim aa.F (2*(qRow+F.P.n)) aa.emb aa.r)) A)≤C*asymRate c r→
 F.xofAdv xofBytes (F.gameDCpaOf α e (F.qShadow B))≤C*asymRate c r→
 2^(128*r)*(F.xofAdv xofBytes (F.qDColl1 xofBytes)+F.xofAdv xofBytes F.qDColl2)≤
  C*asymRate c r→
 |qSeededWin F α e xofBytes hek aj A-1/2| ≤
  (q+1)*(2408*r+29)*(C+1)*asymRate (min c (1/11)/2) r:=by
 intro B ax av aD aB aG aM au
 exact agh F r aK hG (F.seedCoins xofBytes) aL aF α e aj hek
  (h (by omega) F hG (1/2^(60*r+38)) (1/2^(10000*r)) aw
   (ay.trans (NK r)) α aN aE e aj hek xofBytes)
  A q af ag ab qRow aI aJ aH aq an ao ai ah aa c C aA ar al ak ax av aD aB aG aM
  au
theorem bop (h: ∀r,8≤r→GamgeeFamQCca r):
 GamgeeFamQCcaAsymptotic:=by
 intro F hG ak an _hsd _hth aB av α aE au e aN hek xofBytes A q aG aH aF qRow ay aA ax ag aJ aL
  aM aK aI B c C ao ah af ab al aj ar aq aw aD ai r aa
 exact bnt (F r) r aa (hG r aa) (h r aa) (ak r aa) (an r aa) (aB r aa) (av r aa) (α r)
  (aE r aa) (au r aa) (e r) (aN r) (hek r) (xofBytes r) (A r) (q r) (aG r) (aH r) (aF r)
  (qRow r)
  (ay r) (aA r) (ax r) (ag r) (aJ r) (aL r) (aM r) (aK r) (aI r) c C ao ah (af r)
  (ab r) (al r) (aj r) (ar r aa) (aq r aa) (aw r aa) (aD r aa) (ai r aa)
theorem bor (ag:SeededProgramming) (af:yu)
 (aa:BW) (ab:yv):GamgeeFamQCcaAsymptotic:=
 bop fun r _=>
  agM r ag af aa ab (NJ r)
theorem bnv (F:FamSpec) (r:ℕ) (aR:8≤r) (hG:F.G=famParams r)
 (C:CoinSpec F)
 (aV:F.saltBits=128*r)
 (aM:Fintype.card F.MsgSym=256) (α:F.S)
 (e:F.S≃ReedMuller.code F.G.m F.G.mult) (aj:F.Sd→F.KeyMat) (hek:F.PKs→F.Sd)
 (aF:QCcaBoundAtC F C α e aj hek (famBound r) (1/2^(60*r+38))
  (1/2^(10000*r)))
 (A:SQAdversaryC F C.R) (q af ag ab qRow:ℕ) (aP:af≤q)
 (aQ:ag≤q) (aO:ab≤q) (ax:A.QueryBounded af ag ab qRow)
 (av:PolyTable F.qJIn C.R) (aw:PolyTable (Ciphertext F.CT F.Salt) F.Sd)
 (ai:PolyTable F.qRIn F.Sd) (ah:PolyTable F.qJIn (F.Sd×C.R))
 (aa:PolyTable F.qRowIn F.qRowVal) (c K:ℝ) (aH:0≤c) (ay:0≤K) (al ak:ℝ):
 let B:=(F.kemC C α e hek).qCpaReduction (polyBSim af ag ab av aw ai ah)
  (progRowC F (polySim aa.F (2*(2*qRow)) aa.emb aa.r) A)
 qMixKLazy F.P.w (lChoice F.P.n (asymQE0 F.P K c r)) F.P.a
  (searchQaccK F (famWidth r) α e (F.qSeedAvg B))≤al→
 qMixCLazy F.P.wr (lChoiceC F.P.n (asymQE0 F.P K c r)) F.P.b
  (searchQaccC F (famWidth r) α e (F.qSeedAvg B))≤ak→
 al≤K*asymRate c r→ak≤K*asymRate c r→
 F.prgKAdv aj (qSeededGameWithC F C α e hek
  (simLawC F C (polySim ah.F (2*(af+2*ab+1)) ah.emb ah.r)
   (polySim ai.F (2*(ag+2*ab)) ai.emb ai.r)
   (polySim aa.F (2*(qRow+F.P.n)) aa.emb aa.r)) A)≤K*asymRate c r→
 C.adv (F.gameDCpaOf α e (F.qShadow B))≤K*asymRate c r→
 2^(128*r)*(C.adv (F.qDColl1C C)+C.adv F.qDColl2)≤
  K*asymRate c r→
 |qSeededWinC F C α e hek aj A-1/2| ≤
  (q+1)*(2408*r+29)*(19264*r+4)*(K+1)*asymRate (min c (1/11)/2) r:=by
 intro B aL aK bb ba aN a_ aB
 have aE:(1:ℝ)≤F.P.a:=by exact_mod_cast ahv F r hG
 have aG:(0:ℝ)<F.P.b:=by
  have:=Vn F r hG;have:0<F.P.b:=by omega
  exact_mod_cast this
 have aY:1≤F.P.w:=by rw [ahw F r hG];omega
 have aZ:1≤F.P.wr:=by rw [ahx F r hG];omega
 have ar:0<p0 F.P.n:=by unfold p0;positivity
 have ao:asymRate (1/11) r≤asymRate (min c (1/11)) r:=
  xH (min_le_right _ _) r
 have bc:=ahu F r (by omega) hG
 obtain ⟨aq,aX,aW,aD,aA,an⟩:=bnw F.P.a F.P.b K (asymRate c r)
  (asymRate (min c (1/11)) r) (p0 F.P.n) (Gamgee.Quantum.tLoss F.P.n (p0 F.P.n))
  (etaK F.P (famWidth r)) (etaC F.P (famWidth r)) al ak
  aE aG ay (wH _ _) (xH (min_le_left _ _) r)
  (agf F r (by omega) hG) ((agg F r (by omega) hG).trans ao)
  (bny F.P.n (by rw [IS F r hG];nlinarith))
  (bc.trans ((vZ r _ (by omega)).trans ao))
  (Vl F.P (famWidth r)) (Vk F.P (famWidth r)) bb ba
 have aU:=ahz (F.code α e) aY (Gamgee.Quantum.shadow (F.qSeedAvg B)) (famWidth r)
  (asymQE0 F.P K c r) (p0 F.P.n) al aq ar aL aX
 have aT:=ahy (F.code α e) aZ (Gamgee.Quantum.shadow (F.qSeedAvg B)) (famWidth r)
  (asymQE0 F.P K c r) (p0 F.P.n) ak aq ar aK aW
 have au:=agh F r aR hG C aV aM α e aj hek aF A q af ag
  ab qRow aP aQ aO ax av aw ai ah aa (min c (1/11))
  (32*((F.P.a:ℝ)+F.P.b)*(K+1)+3) (le_min aH (by norm_num)) (by positivity) _ _
  (fun i aI=>(aU i aI).le) (fun j aJ=>(aT j aJ).le) aD aA (aN.trans an)
  (a_.trans an) (aB.trans an)
 rw [min_eq_left (min_le_right c (1/11))] at au
 have bd:=wH (min c (1/11)/2) r
 have bf:=NI F r (by omega) hG
 have bg:32*((F.P.a:ℝ)+F.P.b)*(K+1)+3+1≤(19264*r+4)*(K+1):=by
  have:32*((F.P.a:ℝ)+F.P.b)≤19264*r:=by linarith
  nlinarith
 calc _≤((q:ℝ)+1)*(2408*r+29)*(32*((F.P.a:ℝ)+F.P.b)*(K+1)+3+1)*
  asymRate (min c (1/11)/2) r:=au
  _≤((q:ℝ)+1)*(2408*r+29)*((19264*r+4)*(K+1))*
   asymRate (min c (1/11)/2) r:=by gcongr
  _=_:=by ring
theorem bnu (F:FamSpec) (r:ℕ) (aI:8≤r) (hG:F.G=famParams r)
 (h:GamgeeFamQCca r) (av:F.EncClose (1/2^(60*r+38)))
 (aw:F.qCollUU≤1/2^(10000*r^2)) (_hsd:F.sdBits=256*r)
 (_hth:F.thetaBits=256*r)
 (aJ:F.saltBits=128*r)
 (aD:Fintype.card F.MsgSym=256) (α:F.S) (aL:α≠0)
 (ay: ∀i j:ℕ,i<F.G.n1→j<F.G.n1→α^i=α^j→i=j)
 (e:F.S≃ReedMuller.code F.G.m F.G.mult) (aj:F.Sd→F.KeyMat) (hek:F.PKs→F.Sd)
 (xofBytes:F.Th→F.EncBytes) (A:SQAdversary F) (q af ag ab qRow:ℕ) (aG:af≤q)
 (aH:ag≤q) (aF:ab≤q) (aq:A.QueryBounded af ag ab qRow)
 (an:PolyTable F.qJIn F.Th) (ao:PolyTable (Ciphertext F.CT F.Salt) F.Sd)
 (ai:PolyTable F.qRIn F.Sd) (ah:PolyTable F.qJIn (F.Sd×F.Th))
 (aa:PolyTable F.qRowIn F.qRowVal) (c C:ℝ) (ax:0≤c) (ar:0≤C) (al ak:ℝ):
 let B:=(F.kem α e xofBytes hek).qCpaReduction (polyBSim af ag ab an ao ai ah)
  (progRow F (polySim aa.F (2*(2*qRow)) aa.emb aa.r) A)
 qMixKLazy F.P.w (lChoice F.P.n (asymQE0 F.P C c r)) F.P.a
  (searchQaccK F (famWidth r) α e (F.qSeedAvg B))≤al→
 qMixCLazy F.P.wr (lChoiceC F.P.n (asymQE0 F.P C c r)) F.P.b
  (searchQaccC F (famWidth r) α e (F.qSeedAvg B))≤ak→
 al≤C*asymRate c r→ak≤C*asymRate c r→
 F.prgKAdv aj (qSeededGameWith F α e xofBytes hek
  (simLaw F (polySim ah.F (2*(af+2*ab+1)) ah.emb ah.r)
   (polySim ai.F (2*(ag+2*ab)) ai.emb ai.r)
   (polySim aa.F (2*(qRow+F.P.n)) aa.emb aa.r)) A)≤C*asymRate c r→
 F.xofAdv xofBytes (F.gameDCpaOf α e (F.qShadow B))≤C*asymRate c r→
 2^(128*r)*(F.xofAdv xofBytes (F.qDColl1 xofBytes)+F.xofAdv xofBytes F.qDColl2)≤
  C*asymRate c r→
 |qSeededWin F α e xofBytes hek aj A-1/2| ≤
  (q+1)*(2408*r+29)*(19264*r+4)*(C+1)*asymRate (min c (1/11)/2) r:=by
 intro B aB aA aN aM aE aK au
 exact bnv F r aI hG (F.seedCoins xofBytes) aJ aD α e aj hek
  (h (by omega) F hG (1/2^(60*r+38)) (1/2^(10000*r)) av
   (aw.trans (NK r)) α aL ay e aj hek xofBytes)
  A q af ag ab qRow aG aH aF aq an ao ai ah aa c C ax ar al ak aB aA aN aM aE aK
  au
section
open Cslib Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM)
open Gamgee.CPA (BK BC BKH BCH advK1 advC1 K1_real K1_ideal C1_real C1_ideal)
end
end
end Gamgee.Fam
end
section
open scoped ENNReal
namespace Gamgee.Fam
open Cslib Cslib.Crypto Cslib.Crypto.Protocols
open Gamgee.CPA (Params Rand Mat Vec pr pr_bind_unif pr_pure w4)
open Gamgee.HQCRelation (unif WVec)
open Gamgee.DFR (prob avg prob_eq_card)
open Gamgee.DFR.Asym (famParams)
open Gamgee.Sampler (randW)
open Finset Matrix
theorem AJ {α:Type*} [Fintype α] [Nonempty α] {f:α→ℝ} {c:ℝ}
 (h: ∀x,f x≤c):avg f≤c:=by
 unfold avg
 rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
 calc∑x,f x≤ ∑_x:α,c:=sum_le_sum fun x _=>h x
  _=c*Fintype.card α:=by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
theorem NS {α:Type*} [Fintype α] {f g:α→ℝ} (h: ∀x,f x≤g x):
 avg f≤avg g:=by
 unfold avg
 exact div_le_div_of_nonneg_right (sum_le_sum fun x _=>h x) (Nat.cast_nonneg _)
theorem aha {α:Type*} [Fintype α] {f:α→ℝ} (h: ∀x,0≤f x):
 0≤avg f:=by
 unfold avg
 exact div_nonneg (sum_nonneg fun x _=>h x) (Nat.cast_nonneg _)
theorem Vg {α β:Type*} [Fintype α] [Fintype β] (f:α→β→ℝ):
 avg (fun a=>avg fun b=>f a b)=avg fun b=>avg fun a=>f a b:=by
 unfold avg
 rw [←Finset.sum_div,←Finset.sum_div,Finset.sum_comm]
 ring
theorem ag_ {α:Type*} [Fintype α] [Nonempty α] (f:α→ℝ) (c:ℝ):
 avg (fun x=>f x+c)=avg f+c:=by
 unfold avg
 have h:(Fintype.card α:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
 rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ h]
theorem xJ {α:Type*} [Fintype α] (E:α→Prop):
 prob E=avg fun x=> @ite ℝ (E x) (Classical.propDecidable (E x)) 1 0:=rfl
theorem zC {α:Type*} [Fintype α] {E F:α→Prop} (h: ∀x,E x→F x):
 prob E≤prob F:=by
 rw [xJ,xJ]
 refine NS fun x=>?_
 by_cases aa:E x
 ·rw [ite_eq_left aa,ite_eq_left (h x aa)]
 ·rw [ite_eq_right aa]
  split_ifs<;>norm_num
theorem Vj {α:Type*} [Fintype α] (E:α→Prop):0≤prob E:=by
 rw [xJ]
 exact aha fun x=>by split_ifs<;>norm_num
theorem bpa {α:Type*} [Fintype α] [Nonempty α] (E:α→Prop):
 prob E≤1:=by
 rw [xJ]
 exact AJ fun x=>by split_ifs<;>norm_num
theorem bo_ {α:Type*} [Fintype α] (e:α≃α) (E:α→Prop):
 prob (fun x=>E (e x))=prob E:=by
 rw [xJ,xJ]
 unfold avg
 rw [Equiv.sum_comp e (fun x=> @ite ℝ (E x) (Classical.propDecidable (E x)) 1 0)]
theorem IZ {T:Type*} [Fintype T] [Nonempty T] (D:T→Bool):
 pr ((unif T).map D)=prob fun t=>D t=true:=by
 rw [←PMF.bind_pure_comp,pr_bind_unif]
 unfold prob
 congr 1
 funext t
 rw [Function.comp_apply,pr_pure]
 cases h:D t<;>simp [h]
theorem ahf (T:Type) [Fintype T] [Nonempty T]:
 ProbComp.eval (ProbComp.uniform T)=unif T:=by
 rw [ProbComp.eval_uniform]
 ext t
 simp [unif,PMF.ofFintype_apply,Cslib.Probability.PMF.uniformOfFintype_apply]
theorem ahh {T:Type} [Fintype T] [Nonempty T] (f:T→ℝ)
 (aa: ∀t,0≤f t):
 (ProbComp.expect (ProbComp.uniform T) fun t=>ENNReal.ofReal (f t)).toReal=avg f:=by
 unfold ProbComp.expect
 rw [ahf,tsum_fintype,ENNReal.toReal_sum fun t _=>
  ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
 unfold avg
 rw [div_eq_inv_mul,Finset.mul_sum]
 refine Finset.sum_congr rfl fun t _=>?_
 rw [Gamgee.HQCRelation.unif_apply,ENNReal.toReal_mul,ENNReal.toReal_inv,
  ENNReal.toReal_natCast,ENNReal.toReal_ofReal (aa t)]
theorem bpg {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι → ZMod 2)
    (ag : y ≠ 0) :
    ((univ.filter fun M : Matrix ι ι (ZMod 2) => x + y ᵥ* M = 0).card : ℝ) /
        Fintype.card (Matrix ι ι (ZMod 2)) = (Fintype.card (ι → ZMod 2) : ℝ)⁻¹ := by
  have h := Gamgee.HQCRelation.ahH x y ag (fun t => if t = 0 then 1 else 0)
  beta_reduce at h
  have ab : ∑ M : Matrix ι ι (ZMod 2), (if x + y ᵥ* M = 0 then (1 : ℝ≥0∞) else 0) =
      ((univ.filter fun M : Matrix ι ι (ZMod 2) => x + y ᵥ* M = 0).card : ℝ≥0∞) :=
    (Finset.natCast_card_filter _ _).symm
  have af : ∑ t : ι → ZMod 2, (if t = 0 then (1 : ℝ≥0∞) else 0) = 1 := by simp
  rw [ab, af, mul_one] at h
  have aa := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast] at aa
  rw [div_eq_inv_mul]
  exact aa
def B5 (P:Params) (M:Mat P.n) (r aa:Rand P):Prop:=
 Gamgee.U M (Gamgee.CPA.rowsV r.1) (Gamgee.CPA.rowsV r.2)=
  Gamgee.U M (Gamgee.CPA.rowsV aa.1) (Gamgee.CPA.rowsV aa.2)
theorem aho {k n w:ℕ}:
 Function.Injective (Gamgee.CPA.rowsV:(Fin k→WVec (Fin n) w)→Fin k→Vec n):=by
 intro X aa h
 funext i
 exact Subtype.ext (congrFun h i)
theorem bo9 (P : Params) (r aa : Rand P) (h : r ≠ aa) :
    prob (fun M : Mat P.n => B5 P M r aa) ≤ (Fintype.card (Vec P.n) : ℝ)⁻¹ := by
  by_cases ag : Gamgee.CPA.rowsV r.2 = Gamgee.CPA.rowsV aa.2
  · have af : Gamgee.CPA.rowsV r.1 ≠ Gamgee.CPA.rowsV aa.1 := fun af =>
      h (Prod.ext (aho af) (aho ag))
    have aj : ∀ M, ¬ B5 P M r aa := by
      intro M ai
      apply af
      funext j
      have ab := congrFun ai j
      simp only [Gamgee.U, ag] at ab
      exact add_right_cancel ab
    calc prob (fun M : Mat P.n => B5 P M r aa) ≤ prob (fun _ : Mat P.n => False) :=
          zC fun M hM => aj M hM
      _ ≤ 0 := by
          rw [xJ]
          exact AJ fun _ => (ite_eq_right not_false).le
      _ ≤ _ := by positivity
  · obtain ⟨j, ab⟩ := Function.ne_iff.1 ag
    have ak : Gamgee.CPA.rowsV r.2 j - Gamgee.CPA.rowsV aa.2 j ≠ 0 := sub_ne_zero.2 ab
    calc prob (fun M : Mat P.n => B5 P M r aa)
        ≤ prob (fun M : Mat P.n => (Gamgee.CPA.rowsV r.1 j - Gamgee.CPA.rowsV aa.1 j) +
            (Gamgee.CPA.rowsV r.2 j - Gamgee.CPA.rowsV aa.2 j) ᵥ* Mᵀ = 0) := by
          refine zC fun M hM => ?_
          have ah := congrFun hM j
          simp only [Gamgee.U] at ah
          rw [Matrix.sub_vecMul, sub_add_sub_comm, ah, sub_self]
      _ = prob (fun M : Mat P.n => (Gamgee.CPA.rowsV r.1 j - Gamgee.CPA.rowsV aa.1 j) +
            (Gamgee.CPA.rowsV r.2 j - Gamgee.CPA.rowsV aa.2 j) ᵥ* M = 0) :=
          bo_ (Matrix.transposeAddEquiv (Fin P.n) (Fin P.n) (ZMod 2)).toEquiv
            (fun M : Mat P.n => (Gamgee.CPA.rowsV r.1 j - Gamgee.CPA.rowsV aa.1 j) +
              (Gamgee.CPA.rowsV r.2 j - Gamgee.CPA.rowsV aa.2 j) ᵥ* M = 0)
      _ = _ := by rw [prob_eq_card]; exact bpg _ _ ak
section
variable (F:FamSpec) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
 (xofBytes:F.Th→F.EncBytes) (C:CoinSpec F)
noncomputable def yC (M:Mat F.P.n):ℝ:=
 avg fun r:C.R=>prob fun aa:C.R=>
  B5 F.P M (F.sampEnc (C.toBytes r)) (F.sampEnc (C.toBytes aa))
noncomputable def B4 (M:Mat F.P.n):ℝ:=
 yC F (F.seedCoins xofBytes) M
theorem ahn (M:Mat F.P.n):0≤yC F C M:=
 aha fun _=>Vj _
theorem bpf (M:Mat F.P.n):0≤B4 F xofBytes M:=
 ahn F (F.seedCoins xofBytes) M
theorem bo8 (pk:F.PK) (m aa:F.Msg):
 (F.pkeC C α e).pairCollProb pk m aa≤yC F C pk.2.1:=by
 unfold ExplicitCoinPKE.pairCollProb
 rw [show (F.pkeC C α e).sampleCoins=ProbComp.uniform C.R from rfl,ahf]
 change pr _≤_
 rw [pr_bind_unif]
 refine NS fun θ=>?_
 refine (IZ _).trans_le (zC fun θ' af=>?_)
 have ab:((F.pkeC C α e).encDet pk m θ).1=
  ((F.pkeC C α e).encDet pk aa θ').1:=congrArg Prod.fst (of_decide_eq_true af)
 simpa only [FamSpec.pkeC,Gamgee.FO.encMS,Gamgee.CPA.enc,B5] using ab
theorem ahi (pk:F.PK):
 (F.pkeC C α e).keyCollProb pk≤yC F C pk.2.1:=
 Finset.sup'_le _ _ fun aa _=>bo8 F α e C pk aa.1 aa.2
theorem bo7 (pk:F.PK):
 (F.pke α e xofBytes).keyCollProb pk≤B4 F xofBytes pk.2.1:=
 ahi F α e (F.seedCoins xofBytes) pk
theorem Vh:
 (F.pkeC C α e).keyGen.expect
  (fun a=>ENNReal.ofReal (yC F C a.1.2.1))=
  (ProbComp.uniform (Mat F.P.n)).expect fun M=>ENNReal.ofReal (yC F C M):=by
 simp only [FamSpec.pkeC,ProbComp.expect_bind,ProbComp.expect_pure,Gamgee.FO.kgsMS,
  ProbComp.expect_const]
theorem ahg:
 (F.pke α e xofBytes).keyGen.expect
  (fun a=>ENNReal.ofReal (B4 F xofBytes a.1.2.1))=
  (ProbComp.uniform (Mat F.P.n)).expect fun M=>ENNReal.ofReal (B4 F xofBytes M):=
 Vh F α e (F.seedCoins xofBytes)
theorem ahb:
 avg (fun M:Mat F.P.n=>yC F C M)≤
  avg (fun θ:C.R=>prob fun θ':C.R=>
   F.sampEnc (C.toBytes θ)=F.sampEnc (C.toBytes θ'))+
   (Fintype.card (Vec F.P.n):ℝ)⁻¹ :=by
 have aa:(0:ℝ)≤(Fintype.card (Vec F.P.n):ℝ)⁻¹ :=by positivity
 unfold yC
 rw [Vg,←ag_]
 refine NS fun θ=>?_
 have ab:avg (fun M:Mat F.P.n=>
  prob fun θ':C.R=>
   B5 F.P M (F.sampEnc (C.toBytes θ)) (F.sampEnc (C.toBytes θ')))=
  avg (fun θ':C.R=>
   prob fun M:Mat F.P.n=>
    B5 F.P M (F.sampEnc (C.toBytes θ)) (F.sampEnc (C.toBytes θ'))):=by
  simp only [xJ]
  exact Vg _
 rw [ab,xJ (fun θ':C.R=>
  F.sampEnc (C.toBytes θ)=F.sampEnc (C.toBytes θ')),←ag_]
 refine NS fun θ'=>?_
 by_cases h:F.sampEnc (C.toBytes θ)=F.sampEnc (C.toBytes θ')
 ·rw [ite_eq_left h]
  exact (bpa _).trans (le_add_of_nonneg_right aa)
 ·rw [ite_eq_right h,zero_add]
  exact bo9 _ _ _ h
theorem bo5:
 avg (fun M:Mat F.P.n=>B4 F xofBytes M)≤
  avg (fun θ:F.Th=>prob fun θ':F.Th=>F.prgEnc xofBytes θ=F.prgEnc xofBytes θ')+
   (Fintype.card (Vec F.P.n):ℝ)⁻¹ :=
 ahb F (F.seedCoins xofBytes)
theorem ahk:
 avg (fun θ:C.R=>prob fun θ':C.R=>
  F.sampEnc (C.toBytes θ)=F.sampEnc (C.toBytes θ'))=
  pr ((unif C.R).bind fun θ=>F.qDColl1C C (C.toBytes θ)):=by
 rw [pr_bind_unif]
 refine congrArg avg (funext fun θ=>?_)
 unfold FamSpec.qDColl1C
 rw [IZ]
 simp only [decide_eq_true_eq]
theorem bpb:
 avg (fun θ:F.Th=>prob fun θ':F.Th=>F.prgEnc xofBytes θ=F.prgEnc xofBytes θ')=
  pr ((unif F.Th).bind fun θ=>F.qDColl1 xofBytes (xofBytes θ)):=
 ahk F (F.seedCoins xofBytes)
theorem ahl:
 pr ((unif F.EncBytes).bind (F.qDColl1C C))=
  pr ((unif C.R).bind fun θ=>F.qDColl2 (C.toBytes θ)):=by
 rw [pr_bind_unif,pr_bind_unif]
 simp only [FamSpec.qDColl1C,FamSpec.qDColl2,IZ,decide_eq_true_eq,
  xJ]
 rw [Vg]
 refine congrArg avg (funext fun θ=>congrArg avg (funext fun β=>?_))
 by_cases h:F.sampEnc β=F.sampEnc (C.toBytes θ)
 ·rw [ite_eq_left h,ite_eq_left h.symm]
 ·rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
theorem bpd:
 pr ((unif F.EncBytes).bind (F.qDColl1 xofBytes))=
  pr ((unif F.Th).bind fun θ=>F.qDColl2 (xofBytes θ)):=
 ahl F (F.seedCoins xofBytes)
theorem bpc:
 avg (fun θ:C.R=>prob fun θ':C.R=>
  F.sampEnc (C.toBytes θ)=F.sampEnc (C.toBytes θ'))≤
  C.adv (F.qDColl1C C)+C.adv F.qDColl2+F.qCollUU:=by
 rw [ahk]
 unfold CoinSpec.adv FamSpec.qCollUU
 have h:=ahl F C
 have aa:=le_abs_self (pr ((unif C.R).bind fun θ=>F.qDColl1C C (C.toBytes θ))-
  pr ((unif F.EncBytes).bind (F.qDColl1C C)))
 have ab:=le_abs_self (pr ((unif C.R).bind fun θ=>F.qDColl2 (C.toBytes θ))-
  pr ((unif F.EncBytes).bind F.qDColl2))
 linarith
theorem ahd:(Fintype.card (Vec F.P.n):ℝ)⁻¹ =1/2^F.P.n:=by
 rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,one_div]
end
theorem B0:Nm:=by
 intro F C α e
 unfold ExplicitCoinPKE.CollisionBound
 have aa:(F.pkeC C α e).keyGen.expect
  (fun a=>ENNReal.ofReal (yC F C a.1.2.1))≠ ⊤ :=by
  rw [Vh]
  unfold ProbComp.expect
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun _ _=>
   ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top
 calc _≤((F.pkeC C α e).keyGen.expect
  (fun a=>ENNReal.ofReal (yC F C a.1.2.1))).toReal:=
  ENNReal.toReal_mono aa (ProbComp.expect_mono fun ⟨pk,_⟩=>
   ENNReal.ofReal_le_ofReal (ahi F α e C pk))
  _=avg (fun M:Mat F.P.n=>yC F C M):=by
   rw [Vh,ahh _ (ahn F C)]
  _≤avg (fun θ:C.R=>prob fun θ':C.R=>
   F.sampEnc (C.toBytes θ)=F.sampEnc (C.toBytes θ'))+
   (Fintype.card (Vec F.P.n):ℝ)⁻¹ :=ahb F C
  _≤C.adv (F.qDColl1C C)+C.adv F.qDColl2+F.qCollUU+
   (Fintype.card (Vec F.P.n):ℝ)⁻¹ :=by
   have:=bpc F C
   linarith
  _=_:=by rw [ahd]
theorem NN:BW:=
 bnQ B0
theorem ahm (F:FamSpec) (B:ℝ)
 (h: ∀x,prob (fun β:F.EncBytes=>F.sampEnc β=x)≤B):F.qCollUU≤B:=by
 unfold FamSpec.qCollUU
 rw [pr_bind_unif]
 refine AJ fun β=>?_
 unfold FamSpec.qDColl2
 simp only [IZ,decide_eq_true_eq]
 calc prob (fun t:F.EncBytes=>F.sampEnc β=F.sampEnc t)
  =prob (fun t:F.EncBytes=>F.sampEnc t=F.sampEnc β):=
   congrArg prob (funext fun t=>propext eq_comm)
  _≤B:=h _
theorem ahj (P:Params) (L:ℕ) (x:Rand P):
 prob (fun β:BytesW P L=>sampleEncW P L β=x)≤
  Gamgee.Sampler.U P.n P.wr (8*L)^(2*P.b)/Fintype.card (Rand P):=by
 rw [prob_eq_card]
 have ag:(univ.filter fun β:BytesW P L=>sampleEncW P L β=x).card=
  (univ.filter fun u:WordsW P L=>randW P (8*L) u=x).card:=by
  refine Finset.card_equiv (U9 P L) fun β=>?_
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact Iff.rfl
 have aa:=Gamgee.Sampler.randW_dominated P (8*L) x
 have af:(0:ℝ)<Fintype.card (BytesW P L):=by exact_mod_cast Fintype.card_pos
 have ab:(0:ℝ)<Fintype.card (Rand P):=by exact_mod_cast Fintype.card_pos
 rw [ag,div_le_div_iff₀ af ab,agn,←ago]
 exact aa
theorem ahc (P:Params):
 (Fintype.card (Rand P):ℝ)=((P.n.choose P.wr:ℕ):ℝ)^(2*P.b):=by
 rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
  Fintype.card_congr (Gamgee.CPA.suppEquiv P.n P.wr),Gamgee.Sampler.Pa]
 push_cast
 rw [←pow_add,two_mul]
theorem ahe (n k:ℕ) (h:257*k≤n+1):(2:ℝ)^(8*k)≤n.choose k:=by
 have aa:=Nat.pow_le_choose (α:=ℝ) k n
 have ag:(256*k:ℝ)≤((n+1-k:ℕ):ℝ):=by
  have:256*k≤n+1-k:=by omega
  exact_mod_cast this
 have ab:((Nat.factorial k:ℕ):ℝ)≤(k:ℝ)^k:=by
  exact_mod_cast Nat.factorial_le_pow k
 have af:(0:ℝ)<(Nat.factorial k:ℕ):=by exact_mod_cast Nat.factorial_pos k
 refine le_trans ?_ aa
 rw [le_div_iff₀ af]
 calc (2:ℝ)^(8*k)*((Nat.factorial k:ℕ):ℝ)≤2^(8*k)*(k:ℝ)^k:=
  mul_le_mul_of_nonneg_left ab (by positivity)
  _=(256*k:ℝ)^k:=by rw [mul_pow,pow_mul];norm_num
  _≤_:=pow_le_pow_left₀ (by positivity) ag k
section
variable (r:ℕ) (S:Type) [Field S] [Fintype S] [DecidableEq S] [CharP S 2] (MsgSym:Type)
 [Fintype MsgSym] [DecidableEq MsgSym] (embed:MsgSym→S) (unembed:S→MsgSym)
 (h: ∀x,unembed (embed x)=x)
theorem bo6:
    (2:ℝ)^(95040*r^2)≤
      Fintype.card (Rand (specE r S MsgSym embed unembed h).P):=by
  rw [ahc]
  have af:(specE r S MsgSym embed unembed h).P.n=24704*r^2:=rfl
  have ag:(specE r S MsgSym embed unembed h).P.wr=66*r:=rfl
  have aa:(specE r S MsgSym embed unembed h).P.b=30*r*3:=rfl
  rw [af,ag,aa]
  have ah:r≤r^2:=Nat.le_self_pow two_ne_zero r
  have ab:=ahe (24704*r^2) (66*r) (by linarith)
  calc (2:ℝ)^(95040*r^2)=((2:ℝ)^(8*(66*r)))^(2*(30*r*3)):=by
        rw [←pow_mul];congr 1;ring
    _≤_:=pow_le_pow_left₀ (by positivity) ab _
theorem bo4 (ab:1≤r):
 Gamgee.Sampler.U (specE r S MsgSym embed unembed h).P.n
  (specE r S MsgSym embed unembed h).P.wr (8*(8*(r+1)))^
  (2*(specE r S MsgSym embed unembed h).P.b)≤2:=by
 have af:Gamgee.Sampler.U (famParams r).n (famParams r).wr (famWidth r)^
  (2*((famParams r).n1*(famParams r).c))-1≤1/2^(60*r+38):=NV r ab
 have ag:(1:ℝ)/2^(60*r+38)≤1:=by
  rw [div_le_one (by positivity)];exact one_le_pow₀ (by norm_num)
 have aa:Gamgee.Sampler.U (famParams r).n (famParams r).wr (famWidth r)^
  (2*((famParams r).n1*(famParams r).c))≤2:=by linarith
 exact aa
theorem Vi (ah:1≤r) (x:Rand (specE r S MsgSym embed unembed h).P):
    prob (fun β:(specE r S MsgSym embed unembed h).EncBytes=>
        (specE r S MsgSym embed unembed h).sampEnc β=x)≤2/2^(95040*r^2):=by
  have ag:=ahj (specE r S MsgSym embed unembed h).P (8*(r+1)) x
  have af:=bo4 r S MsgSym embed unembed h ah
  have aa:=bo6 r S MsgSym embed unembed h
  have ab:(0:ℝ)<2^(95040*r^2):=by positivity
  refine ag.trans ?_
  calc Gamgee.Sampler.U (specE r S MsgSym embed unembed h).P.n
          (specE r S MsgSym embed unembed h).P.wr (8*(8*(r+1)))^
          (2*(specE r S MsgSym embed unembed h).P.b)/
          Fintype.card (Rand (specE r S MsgSym embed unembed h).P)
        ≤2/Fintype.card (Rand (specE r S MsgSym embed unembed h).P):=
          div_le_div_of_nonneg_right af (Nat.cast_nonneg _)
    _≤2/2^(95040*r^2):=div_le_div_of_nonneg_left (by norm_num) ab aa
theorem bpe (aa:1≤r):
 (specE r S MsgSym embed unembed h).qCollUU≤2/2^(95040*r^2):=
 ahm _ _ (Vi r S MsgSym embed unembed h aa)
theorem ahp (E:ℕ) (aa:E+1≤95040*r^2):
 (2:ℝ)/2^(95040*r^2)≤1/2^E:=by
 rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
 calc (2:ℝ)*2^E=2^(E+1):=by rw [pow_succ,mul_comm]
  _≤2^(95040*r^2):=pow_le_pow_right₀ (by norm_num) aa
end
theorem IU (r : ℕ) : Nl r := by
  intro S _ _ _ _ MsgSym _ _ embed unembed h
  rcases Nat.eq_zero_or_pos r with rfl | aa
  · refine (w4 _).trans (le_of_eq ?_)
    simp
  · refine (bpe r S MsgSym embed unembed h aa).trans
      (ahp r _ (by nlinarith))
end Gamgee.Fam
end
section
open Finset
open scoped ENNReal
namespace Gamgee.Fam
open Cslib Cslib.Crypto.Protocols
open Gamgee.CPA (KeyRows EncRows Rand Mat pr pr_bind_unif pr_pure as5 Bu
 rowsV)
open Gamgee.HQCRelation (unif)
open Gamgee.DFR (avg prob avg_equiv avg_prod avg_nonneg avg_mono)
open Gamgee.DFR.Asym (GParams GBAD Ah)
open Gamgee.CCA (y7)
open Gamgee.Sampler (randW)
namespace FamSpec
variable (F:FamSpec)
open Classical in
theorem blX (C:CoinSpec F):
 (avg fun X:KeyRows F.P=>avg fun Y:KeyRows F.P=>F.yt C X Y)=
  pr ((unif C.R).bind fun θ=>F.DBad (C.toBytes θ)):=by
 unfold yt
 rw [show (fun X:KeyRows F.P=>avg fun Y:KeyRows F.P=>avg fun θ:C.R=>
  if F.yr X Y (F.sampEnc (C.toBytes θ)) then (1:ℝ) else 0)=
  fun X=>avg fun θ:C.R=>avg fun Y:KeyRows F.P=>
   if F.yr X Y (F.sampEnc (C.toBytes θ)) then (1:ℝ) else 0 from
  funext fun X=>y7 _,y7]
 rw [pr_bind_unif]
 refine congrArg avg (funext fun θ=>?_)
 unfold DBad
 rw [pr_bind_unif]
 refine congrArg avg (funext fun X=>?_)
 rw [pr_bind_unif]
 refine congrArg avg (funext fun Y=>?_)
 rw [pr_pure]
 by_cases aa:F.yr X Y (F.sampEnc (C.toBytes θ))
 ·rw [ite_eq_left aa,ite_eq_left (by simpa [yr] using aa)]
 ·rw [ite_eq_right aa,ite_eq_right (by simpa [yr] using aa)]
theorem afx {α:F.S} (ah:α≠0)
 (ab: ∀i j:ℕ,i<F.G.n1→j<F.G.n1→α^i=α^j→i=j)
 (af:F.G.k≤F.G.n1) (ag:F.G.n1=2*((F.G.n1-F.G.k)/2)+F.G.k)
 (e:F.S≃ReedMuller.code F.G.m F.G.mult) (C:CoinSpec F):
 (F.pkeC C α e).DeltaCorrect (C.adv F.DBad+pr ((unif F.EncBytes).bind F.DBad)):=by
 unfold ExplicitCoinPKE.DeltaCorrect
 have aa:=F.afy ah ab af ag e C
 rw [F.blX C] at aa
 have ai:=le_abs_self (pr ((unif C.R).bind fun θ=>F.DBad (C.toBytes θ))-
  pr ((unif F.EncBytes).bind F.DBad))
 unfold CoinSpec.adv
 linarith
end FamSpec
theorem bnS (F:FamSpec) (L:ℕ):
 Gamgee.Sampler.Dominated
  (fun p:(KeyRows F.P×KeyRows F.P)×WordsW F.P L=>F.toΩ (p.1,randW F.P (8*L) p.2))
  (Gamgee.Sampler.U F.P.n F.P.wr (8*L)^(2*F.P.b)):=by
 let _:DecidableEq ((KeyRows F.P×KeyRows F.P)×Rand F.P):=instDecidableEqProd
 have h:=((Gamgee.Sampler.akN (Y:=KeyRows F.P×KeyRows F.P)).JI
  (Gamgee.Sampler.randW_dominated F.P (8*L)) zero_le_one).W3 F.toΩ
 rw [one_mul] at h
 exact h
open Classical in
theorem ag0 (G:GParams) (ai:G.w≤G.n) (aj:G.wr≤G.n) (S:Type) [Field S]
 [Fintype S] [DecidableEq S] [CharP S 2] (MsgSym:Type) [Fintype MsgSym] [DecidableEq MsgSym]
 (embed:MsgSym→S) (unembed:S→MsgSym) (h: ∀x,unembed (embed x)=x)
 (al an ak L:ℕ):
 let F:=mkSpec G ai aj S MsgSym embed unembed h al an ak L
 pr ((unif F.EncBytes).bind F.DBad)≤
  Gamgee.Sampler.U G.n G.wr (8*L)^(2*G.c*G.n1)*
   prob (fun ω:DFR.Ω G.toSpace=>GBAD G ((G.n1-G.k)/2) ω):=by
 intro F
 have af:(unif F.EncBytes).bind F.DBad=
  (unif (WordsW F.P L)).bind fun u=>(unif (KeyRows F.P)).bind fun X=>
   (unif (KeyRows F.P)).bind fun Y=>PMF.pure (decide (GBAD G ((G.n1-G.k)/2)
    (F.toΩ ((X,Y),randW F.P (8*L) u)))):=
  Bu (U9 F.P L) (fun u=>(unif (KeyRows F.P)).bind fun X=>
   (unif (KeyRows F.P)).bind fun Y=>PMF.pure (decide (GBAD G ((G.n1-G.k)/2)
    (F.toΩ ((X,Y),randW F.P (8*L) u)))))
 have ab:pr ((unif F.EncBytes).bind F.DBad)=
  prob (fun p:(KeyRows F.P×KeyRows F.P)×WordsW F.P L=>
   GBAD G ((G.n1-G.k)/2) (F.toΩ (p.1,randW F.P (8*L) p.2))):=by
  rw [af,pr_bind_unif]
  unfold prob
  conv_rhs=>rw [Gamgee.DFR.yo]
  refine congrArg avg (funext fun u=>?_)
  conv_rhs=>rw [avg_prod]
  rw [pr_bind_unif]
  refine congrArg avg (funext fun X=>?_)
  rw [pr_bind_unif]
  refine congrArg avg (funext fun Y=>?_)
  rw [pr_pure]
  by_cases ah:GBAD G ((G.n1-G.k)/2) (F.toΩ ((X,Y),randW F.P (8*L) u))<;>simp [ah]
 have aa:=(bnS F L).Eg (pow_nonneg (Gamgee.Sampler.U_nonneg _ _ _) _)
  (fun ω=>GBAD G ((G.n1-G.k)/2) ω)
 have ag:2*F.P.b=2*G.c*G.n1:=by
  show 2*(G.n1*G.c)=2*G.c*G.n1
  ring
 rw [ab]
 rw [ag] at aa
 exact aa
theorem ag3 (G:GParams) (af:G.w≤G.n) (ag:G.wr≤G.n) (S:Type) [Field S]
    [Fintype S] [DecidableEq S] [CharP S 2] (MsgSym:Type) [Fintype MsgSym] [DecidableEq MsgSym]
    (embed:MsgSym→S) (unembed:S→MsgSym) (h: ∀x,unembed (embed x)=x)
    (ai aj ah L:ℕ)
    (aq:257*G.wr≤G.n+1)
    (ab:2*G.wr*(2*(G.n1*G.c))*G.n≤2^(8*L))
    (an:10001≤16*G.wr*(G.n1*G.c)):
    (mkSpec G af ag S MsgSym embed unembed h ai aj ah L).qCollUU≤
      1/2^10000:=by
  set F:=mkSpec G af ag S MsgSym embed unembed h ai aj ah L with aw
  have al:Gamgee.Sampler.U F.P.n F.P.wr (8*L)^(2*F.P.b)≤2:=by
    have au:=Gamgee.Sampler.O_ G.n G.wr (8*L) (2*(G.n1*G.c)) ab
    have av:(2*G.wr*((2*(G.n1*G.c):ℕ):ℝ)*G.n)/2^(8*L)≤1:=by
      rw [div_le_one (by positivity)];exact_mod_cast ab
    show Gamgee.Sampler.U G.n G.wr (8*L)^(2*(G.n1*G.c))≤2
    linarith
  refine ahm F _ fun x=>?_
  have ar:=ahj F.P L x
  have ak:(2:ℝ)^(16*G.wr*(G.n1*G.c))≤Fintype.card (Rand F.P):=by
    rw [ahc]
    have ao:=ahe G.n G.wr aq
    calc (2:ℝ)^(16*G.wr*(G.n1*G.c))=((2:ℝ)^(8*G.wr))^(2*(G.n1*G.c)):=by
          rw [←pow_mul];congr 1;ring
      _≤_:=pow_le_pow_left₀ (by positivity) ao _
  have aa:(0:ℝ)<2^(16*G.wr*(G.n1*G.c)):=by positivity
  calc prob (fun β:F.EncBytes=>F.sampEnc β=x)
      ≤Gamgee.Sampler.U F.P.n F.P.wr (8*L)^(2*F.P.b)/Fintype.card (Rand F.P):=ar
    _≤2/Fintype.card (Rand F.P):=div_le_div_of_nonneg_right al (Nat.cast_nonneg _)
    _≤2/2^(16*G.wr*(G.n1*G.c)):=div_le_div_of_nonneg_left (by norm_num) aa ak
    _≤1/2^10000:=by
        rw [div_le_div_iff₀ aa (by positivity),one_mul]
        calc (2:ℝ)*2^10000=2^10001:=by rw [←pow_succ']
          _≤2^(16*G.wr*(G.n1*G.c)):=pow_le_pow_right₀ (by norm_num) an
end Gamgee.Fam
end
section
open scoped ENNReal
namespace Gamgee.Fam
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM rejectionCost)
open Gamgee.Join (Coin CoinAdversary)
open Gamgee.HQCRelation (unif)
open Gamgee.CPA (Mat)
local notation "U" =>Cslib.Probability.PMF.uniformOfFintype
theorem IT (T : Type*) [Fintype T] [Nonempty T] : unif T = U T := by
  ext x
  simp [unif, PMF.ofFintype_apply, Cslib.Probability.PMF.uniformOfFintype_apply]
def xI (m n : ℕ) : Coin (m + n) ≃ Coin m × Coin n where
  toFun ω := (fun j => ω ⟨j, by omega⟩, fun j => ω ⟨j + m, by omega⟩)
  invFun x := fun i => if h : (i : ℕ) < m then x.1 ⟨i, h⟩ else x.2 ⟨i - m, by omega⟩
  left_inv ω := by
    funext i
    by_cases h : (i : ℕ) < m
    · simp [h]
    · simp only [h, dite_false]
      congr 1
      ext
      simp only
      omega
  right_inv x := by
    rcases x with ⟨aa, ab⟩
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · simp [j.isLt]
    · have : ¬ ((j : ℕ) + m < m) := by omega
      simp only [this, dite_false]
      congr 1
      ext
      simp
theorem ags {m n : ℕ} (ω : Coin (m + n)) (t : ℕ → ZMod 2) (j : Fin m) :
 searchTape ω t j = (xI m n ω).1 j := by
 simp [searchTape, xI, show (j : ℕ) < m + n by omega]
theorem agt {m n : ℕ} (ω : Coin (m + n)) (t : ℕ → ZMod 2) :
 (fun i => searchTape ω t (i + m)) = searchTape (xI m n ω).2 t := by
 funext i
 simp only [searchTape, xI, Equiv.coe_fn_mk]
 by_cases h : i < n
 · simp [h, show i + m < m + n by omega]
 · simp [h, show ¬ (i + m < m + n) by omega, show i + m - (m + n) = i - n by omega]
theorem agu {β : Type*} (m n : ℕ) (f : Coin m × Coin n → β) :
    (unif (Coin (m + n))).map (fun ω => f (xI m n ω)) =
      (unif (Coin m)).bind fun aa => (unif (Coin n)).map fun af => f (aa, af) := by
  have ab : (unif (Coin (m + n))).map (fun ω => f (xI m n ω)) =
      ((U (Coin (m + n))).map (xI m n)).map f := by
    rw [IT, PMF.map_comp]
    rfl
  rw [ab, Cslib.Probability.PMF.uniformOfFintype_map_equiv,
    ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind, IT, IT]
  congr 1
  funext aa
  rw [PMF.map_comp]
  rfl
def UZ (n:ℕ):Prop:=n+1=2^searchBits n
def iz {α:Type} (p:ProbComp α) (n:ℕ):Prop:=
 OracleComp.IsCostBounded searchBits p n∧OracleComp.QueriesSatisfy UZ p
theorem zA {α:Type} (a:α) (n:ℕ):iz (pure a:ProbComp α) n:=
 ⟨.pure a n,OracleComp.QueriesSatisfy.pure a⟩
theorem yA {α β:Type} {p:ProbComp α} {q:α→ProbComp β} {n m:ℕ}
 (aa:iz p n) (hq: ∀a,iz (q a) m):iz (p>>=q) (n+m):=
 ⟨aa.1.bind fun a=>(hq a).1,aa.2.bind fun a=>(hq a).2⟩
theorem agr {α : Type} {p : ProbComp α} {n m : ℕ} (aa : iz p n) (h : n ≤ m) :
 iz p m :=
 ⟨aa.1.mono h, aa.2⟩
theorem bnL {α β:Type} {p:ProbComp α} {n:ℕ} (f:α→β) (aa:iz p n):
 iz (f<$>p) n:=by
 refine ⟨(OracleComp.isCostBounded_map_iff f p n).mpr aa.1,?_⟩
 unfold OracleComp.QueriesSatisfy
 exact (OracleComp.isCostBounded_map_iff f p 0).mpr aa.2
theorem DQ (X : Type) [Fintype X] [Nonempty X] {m : ℕ}
    (h : Fintype.card X = 2 ^ m) : iz (ProbComp.uniform X) m := by
  have ab : Fintype.card X - 1 + 1 = 2 ^ m := by
    have := Fintype.card_pos (α := X); omega
  have aa : searchBits (Fintype.card X - 1) = m := by
    rw [searchBits, ab, Nat.log_pow (by norm_num)]
  unfold ProbComp.uniform
  rw [PFunctor.FreeM.map_eq_map]
  refine bnL _ ⟨?_, ?_⟩
  · have := OracleComp.IsCostBounded.query (cost := searchBits) (spec := unifSpec)
      (Fintype.card X - 1)
    rw [aa] at this
    exact this
  · exact OracleComp.QueriesSatisfy.query (by rw [UZ, aa, ab])
theorem bnM {ι:Type} {spec:OracleSpec.{0,0} ι} {σ α:Type}
 {handler:(q:ι)→StateT σ ProbComp (spec q)} {cost:ι→ℕ}
 (ab: ∀q s,iz ((handler q).run s) (cost q))
 {aa:OracleComp spec α} {n:ℕ} (h:OracleComp.IsCostBounded cost aa n)
 (s:σ):iz ((OracleComp.interpret handler aa).run s) n:=by
 refine ⟨OracleComp.IsCostBounded.run_interpret (fun q s=>(ab q s).1) h s,?_⟩
 unfold OracleComp.QueriesSatisfy
 exact OracleComp.IsCostBounded.run_interpret (cost:=fun _=>0) (fun q s=>(ab q s).2)
  (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun _=>rfl) aa) s
theorem bnO {α:Type} (a:α) (s:ℕ→ZMod 2):
 searchCoinRun (pure a:ProbComp α) s=a:=rfl
theorem bnP {α:Type} (q:ℕ) (cont:Fin (q+1)→ProbComp α)
 (s:ℕ→ZMod 2):
 searchCoinRun (OracleComp.query (spec:=unifSpec) q>>=cont) s=
  searchCoinRun (cont (searchReadBits q s).1) (searchReadBits q s).2:=by
 simp only [searchCoinRun,interp_norm]
 rfl
theorem bnN (q : ℕ) (hq : UZ q) :
    (unif (Coin (searchBits q))).map
        (fun x : Coin (searchBits q) => (searchReadBits q (searchTape x 0)).1) =
      U (Fin (q + 1)) := by
  let aa : Coin (searchBits q) ≃ Fin (q + 1) :=
    (finFunctionFinEquiv : (Fin (searchBits q) → Fin 2) ≃ Fin (2 ^ searchBits q)).trans
      (finCongr hq.symm)
  have ab : (fun x : Coin (searchBits q) => (searchReadBits q (searchTape x 0)).1) = aa := by
    funext x
    have af : (fun j : Fin (searchBits q) => (searchTape x 0 j : Fin 2)) =
        (fun j => (x j : Fin 2)) := by
      funext j
      simp [searchTape, j.isLt]
    simp only [searchReadBits, af]
    split
    · rfl
    · rename_i h
      exact (h (lt_of_lt_of_eq (finFunctionFinEquiv _).isLt hq.symm)).elim
  rw [ab, IT, Cslib.Probability.PMF.uniformOfFintype_map_equiv]
theorem agq {α:Type} {p:ProbComp α} {n:ℕ} (h:iz p n) (t:ℕ→ZMod 2):
 ProbComp.eval p=(unif (Coin n)).map (fun ω=>searchCoinRun p (searchTape ω t)):=by
 obtain ⟨ah,aa⟩:=h
 induction ah generalizing t with
 |pure a n=>
  simp only [bnO,ProbComp.eval_pure]
  rw [show (fun _:Coin n=>a)=Function.const _ a from rfl,PMF.map_const]
 |liftBind q cont n _ ak=>
  rw [show (OracleComp.query (spec:=unifSpec) q>>=cont)=
   PFunctor.FreeM.liftBind q cont from rfl] at aa
  obtain ⟨hq,ai⟩:=OracleComp.QueriesSatisfy.liftBind_iff.mp aa
  simp only [bnP]
  rw [show (OracleComp.query (spec:=unifSpec) q:ProbComp _)=ProbComp.unifFin q from rfl,
   ProbComp.eval_bind,ProbComp.eval_unifFin]
  rw [Nat.add_comm n]
  have ag: ∀ω:Coin (searchBits q+n),
   searchCoinRun (cont (searchReadBits q (searchTape ω t)).1)
    (searchReadBits q (searchTape ω t)).2=
    (fun x:Coin (searchBits q)×Coin n=>
     searchCoinRun (cont (searchReadBits q (searchTape x.1 0)).1) (searchTape x.2 t))
     (xI _ _ ω):=by
   intro ω
   have ab:(searchReadBits q (searchTape ω t)).1=
    (searchReadBits q (searchTape (xI _ n ω).1 0)).1:=by
    have aj:(fun j:Fin (searchBits q)=>searchTape ω t j)=
     (fun j:Fin (searchBits q)=>searchTape (xI _ n ω).1 0 j):=by
     funext j
     rw [ags]
     simp [searchTape,j.isLt]
    simp only [searchReadBits]
    rw [aj]
   have af:(searchReadBits q (searchTape ω t)).2=searchTape (xI _ n ω).2 t:=
    agt ω t
   simp only [ab,af]
  simp only [ag]
  rw [agu (searchBits q) n (fun x=>
   searchCoinRun (cont (searchReadBits q (searchTape x.1 0)).1) (searchTape x.2 t))]
  rw [←bnN q hq,PMF.bind_map]
  congr 1
  funext al
  exact ak _ t (ai _)
namespace FamSpec
variable (F:FamSpec)
theorem Uz:Fintype.card F.Sd=2^F.sdBits:=by
 simp [FamSpec.Sd,Gamgee.FO.Word]
theorem bl9:Fintype.card F.Th=2^F.thetaBits:=by
 simp [FamSpec.Th,Gamgee.FO.Word]
theorem bl7:Fintype.card F.Salt=2^F.saltBits:=by
 simp [FamSpec.Salt,Gamgee.FO.Word]
theorem bl6 (t:ℕ) (ht:Fintype.card F.MsgSym=2^t):
 Fintype.card F.Msg=2^(t*F.G.k):=by
 simp [FamSpec.Msg,ht,←pow_mul]
theorem bl8 (qRow:ℕ):
 Fintype.card (Fin qRow→Mat F.P.n)=2^(qRow*(F.P.n*F.P.n)):=by
 rw [←Nat.card_eq_fintype_card,Nat.card_fun,Nat.card_eq_fintype_card (α:=Fin qRow),
  Fintype.card_fin]
 show Nat.card (Fin F.P.n→Fin F.P.n→ZMod 2)^qRow=_
 rw [Nat.card_fun,Nat.card_fun,Nat.card_zmod,Nat.card_eq_fintype_card (α:=Fin F.P.n),
  Fintype.card_fin,←pow_mul,←pow_mul]
 congr 1
 ring
def Ns:F.gameSQuery→ℕ
 | .joint _=>F.sdBits+F.thetaBits
 | .rejection _=>F.sdBits
 | .decaps _=>F.sdBits
theorem UB (A : F.SeededAdversary) (qRow n : ℕ) (c : F.gameSQuery → ℕ)
    (ab : F.gameSQuery ⊕ F.Sd → ℕ) (af : ∀ q, c q ≤ ab (.inl q)) (ω : (F.Prog qRow A).Coins)
    (aa : KEM.Challenge F.PK (Ciphertext F.CT F.Salt) F.Sd)
    (h : OracleComp.IsCostBounded ab (A.run ω.1 ⟨(aa.pk.1, aa.pk.2.2), aa.ct, aa.key⟩) n) :
    OracleComp.IsCostBounded c ((F.Prog qRow A).run ω aa) n := by
  show OracleComp.IsCostBounded c (StateT.run' _ []) n
  rw [StateT.run', OracleComp.isCostBounded_map_iff]
  refine OracleComp.IsCostBounded.run_interpret (fun q L => ?_) h []
  rcases q with q | s
  · have hq := (OracleComp.IsCostBounded.query (cost := c) (spec := F.gameSResponse) q).bind
      fun a => OracleComp.IsCostBounded.pure (cost := c) (a, L) 0
    exact hq.mono (af q)
  · exact OracleComp.IsCostBounded.pure _ _
theorem UA {ι:Type} {spec:OracleSpec.{0,0} ι} {α:Type} {cost:ι→ℕ}
 {aa:OracleComp spec α} {n:ℕ} (k:ℕ)
 (h:OracleComp.IsCostBounded cost aa n):
 OracleComp.IsCostBounded (fun q=>k*cost q) aa (k*n):=by
 induction h with
 |pure a n=>exact .pure a _
 |liftBind q cont n _ ab=>
  rw [mul_add]
  exact .liftBind q cont _ ab
theorem bl_ (A:F.SeededAdversary) (qRow ag af ab:ℕ)
 (al: ∀ω,F.gameJointBounded (A.run ω) ag) (an: ∀ω,F.gameRejectionBounded (A.run ω) af)
 (ak: ∀ω,searchDecapsBounded F (A.run ω) ab) (ω:(F.Prog qRow A).Coins)
 (aa:KEM.Challenge F.PK (Ciphertext F.CT F.Salt) F.Sd):
 OracleComp.IsCostBounded F.Ns ((F.Prog qRow A).run ω aa)
  ((F.sdBits+F.thetaBits)*ag+F.sdBits*af+F.sdBits*ab):=by
 have ah:=UA (F.sdBits+F.thetaBits)
  (F.UB A qRow ag _ F.gameJointCost (fun _=>le_rfl) ω aa (al ω.1 _))
 have ai:=UA F.sdBits
  (F.UB A qRow af _ F.gameRejectionCost (fun _=>le_rfl) ω aa (an ω.1 _))
 have aj:=UA F.sdBits
  (F.UB A qRow ab _ (searchDecapsCost F) (fun _=>le_rfl) ω aa (ak ω.1 _))
 refine ((ah.add ai).add aj).of_le fun q=>?_
 cases q<;>simp [Ns,FamSpec.gameJointCost,FamSpec.gameRejectionCost,searchDecapsCost,
  rejectionCost,Query.jointCost,Query.decapsCost]
variable (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (xofBytes:F.Th→F.EncBytes)
 (hek:F.PKs→F.Sd)
theorem bma (pk:F.PK) (c:Ciphertext F.CT F.Salt) (q:F.gameSQuery)
 (st:CacheState F.Sd F.Msg F.Salt F.Sd F.Salt F.CT F.Sd F.Th):
 iz (((F.kem α e xofBytes hek).simHandlerComp pk c q).run st) (F.Ns q):=by
 have ag:=DQ F.Sd F.Uz
 have af:=DQ F.Th F.bl9
 have aa: ∀{β:Type} (g:F.Sd→β),
  iz (ProbComp.uniform F.Sd>>=fun k=>pure (g k)) F.sdBits:=by
  intro β g
  simpa using yA (m:=0) ag fun k=>zA (g k) 0
 rcases q with ah|ah|ab
 ·simp only [JointKEM.simHandlerComp,Query.dispatch,JointKEM.simJointComp,StateT.run]
  split
  ·exact zA _ _
  ·rw [Ns,Nat.add_comm]
   refine yA af fun ai=>?_
   split
   ·split
    ·exact zA _ _
    ·exact aa _
   ·exact aa _
 ·simp only [JointKEM.simHandlerComp,Query.dispatch,JointKEM.rejectionComp,StateT.run]
  split
  ·exact zA _ _
  ·exact aa _
 ·simp only [JointKEM.simHandlerComp,Query.dispatch]
  split
  ·exact zA _ _
  ·simp only [StateT.run,Functor.map,StateT.map]
   show iz _ F.sdBits
   have h:iz ((F.kem α e xofBytes hek).decapsKeyComp ab st) F.sdBits:=by
    simp only [JointKEM.decapsKeyComp]
    split
    ·exact zA _ _
    ·exact aa _
   simpa using yA (m:=0) h fun x=>zA (some x.1,x.2) 0
end FamSpec
theorem bnK (N aa af ab t k aj ai ah ag qRow : ℕ) :
 aa + 2 * (t * k) + (aj + (ab + qRow * (N * N) + aa +
  ((aa + af) * ai + aa * ah + aa * ag))) ≤
 aj + (1 + ai + ah + ag + qRow) * (N ^ 2 + aa + max aa af + ab + 2 * t * k) := by
 have aw : aa ≤ max aa af := le_max_left _ _
 have ax : af ≤ max aa af := le_max_right _ _
 set m := max aa af with av
 have al : qRow * (N * N) ≤ qRow * (N ^ 2 + aa + m + ab + 2 * t * k) :=
  Nat.mul_le_mul_left _ (by rw [sq]; omega)
 have an : (aa + af) * ai ≤ ai * (N ^ 2 + aa + m + ab + 2 * t * k) := by
  rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
 have ao : aa * ah ≤ ah * (N ^ 2 + aa + m + ab + 2 * t * k) := by
  rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
 have aq : aa * ag ≤ ag * (N ^ 2 + aa + m + ab + 2 * t * k) := by
  rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
 have au : 2 * t * k = 2 * (t * k) := by ring
 set X := N ^ 2 + aa + m + ab + 2 * t * k with ar
 have ak : (1 + ai + ah + ag + qRow) * X = X + ai * X + ah * X + ag * X + qRow * X := by ring
 rw [ak]
 omega
theorem bpp:US:=by
 intro F t ht α e xofBytes hek A ab ak ai ah ag qRow av ar au aq _hRow
 refine ⟨bnK F.P.n F.sdBits F.thetaBits F.saltBits t F.G.k ab ai ah ag qRow,?_⟩
 set S:=F.kem α e xofBytes hek
 set B:=F.cpaB α e xofBytes hek qRow A
 have al:=DQ F.Msg (F.bl6 t ht)
 have aw: ∀pk,(Gamgee.FO.SP B).choose pk=
  (unif (Coin (searchC1 F t))).map fun ω=>
   searchCoinRun (searchCpaBChoose F α e xofBytes hek qRow A pk) (searchTape ω 0):=by
  intro pk
  have aj:iz (searchCpaBChoose F α e xofBytes hek qRow A pk) (searchC1 F t):=by
   refine agr (yA (DQ F.Sd F.Uz) fun an=>
    yA (?_:iz _ (t*F.G.k+(t*F.G.k+0))) fun r=>zA _ 0)
    (by simp only [searchC1];omega)
   simp only [JointKEM.owCpaReduction]
   exact yA al fun _=>yA al fun _=>zA _ 0
  rw [←agq aj 0]
  show (unif F.Sd).bind (fun an=>(ProbComp.eval
   ((S.owCpaReduction (F.Prog qRow A)).choose (an,pk.1,pk.2))).map _)=_
  simp only [searchCpaBChoose,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,
   IT,PMF.map]
  rfl
 have ax: ∀st aa,(Gamgee.FO.SP B).guess st aa=
  (unif (Coin (ab+searchC2 F ai ah ag qRow))).map fun ω=>
   searchCoinRun (searchCpaBGuess F α e xofBytes hek qRow A
    (ak.symm fun j=>searchTape ω 0 j) st aa) (fun i=>searchTape ω 0 (i+ab)):=by
  rintro ⟨pk,af⟩ aa
  have aj: ∀a,iz (searchCpaBGuess F α e xofBytes hek qRow A a (pk,af) aa)
   (searchC2 F ai ah ag qRow):=by
   intro a
   refine agr (yA (DQ F.Salt F.bl7) fun aA=>
    yA (DQ _ (F.bl8 qRow)) fun T=>
    yA (DQ F.Sd F.Uz) fun k=>
    yA (bnM (fun q s=>F.bma α e xofBytes hek pk _ q s)
     (F.bl_ A qRow ai ah ag ar au aq (a,T) _) _) fun z=>
    zA _ 0) (by simp only [searchC2];omega)
  have ay:(Gamgee.FO.SP B).guess (pk,af) aa=(ProbComp.eval A.coins).bind fun a=>
   ProbComp.eval (searchCpaBGuess F α e xofBytes hek qRow A a (pk,af) aa):=by
   show ProbComp.eval ((S.owCpaReduction (F.Prog qRow A)).guess (pk,af) aa)=_
   simp only [JointKEM.owCpaReduction,searchCpaBGuess,FamSpec.Prog,ProbComp.eval_bind,
    ProbComp.eval_pure,PMF.bind_bind,PMF.pure_bind]
   exact PMF.bind_comm _ _ _
  rw [ay,av,PMF.bind_map]
  simp only [Function.comp_def,fun a=>agq (aj a) 0]
  rw [←agu ab (searchC2 F ai ah ag qRow)
   (fun x=>searchCoinRun (searchCpaBGuess F α e xofBytes hek qRow A (ak.symm x.1)
    (pk,af) aa) (searchTape x.2 0))]
  congr 1
  funext ω
  have ao:(fun j:Fin ab=>searchTape ω 0 j)=(xI ab _ ω).1:=
   funext fun j=>ags ω 0 j
  rw [ao,agt]
 show Gamgee.CPA.Adversary.mk _ _=
  Gamgee.CPA.Adversary.mk (Gamgee.FO.SP B).choose (Gamgee.FO.SP B).guess
 congr 1
 ·funext pk
  exact (aw pk).symm
 ·funext st aa
  exact (ax st aa).symm
end Gamgee.Fam
end
section
open Gamgee.HQCRelation (WVec wt unif)
open Gamgee.CPA (Params KeyRows pr)
open Gamgee.DFR (avg)
namespace Gamgee.Fam
section
variable (P:Params) (cb L:ℕ) {Sd Salt:Type} [Fintype Sd] [Nonempty Sd] [Fintype Salt]
 [Nonempty Salt]
end
section
variable (P:Params) (cb L:ℕ) {Sd Salt:Type} [Fintype Sd] [Nonempty Sd] [Fintype Salt]
 [Nonempty Salt]
omit [Nonempty Sd] [Nonempty Salt] in
theorem UW {α β:Type*} [Fintype α] [Fintype β] (f:α→β→ℝ):
 avg (fun a=>avg fun b=>f a b)=avg fun b=>avg fun a=>f a b:=by
 rw [←Gamgee.DFR.avg_prod (fun x:α×β=>f x.1 x.2),
  Gamgee.DFR.yo (fun x:α×β=>f x.1 x.2)]
omit [Fintype Sd] [Nonempty Sd] [Fintype Salt] [Nonempty Salt] in
theorem bnD (aa:KeySampExact P cb L) (φ:Option (KeyRows P×KeyRows P)→ℝ):
 avg (fun c:KeyCands cb L=>φ (keySampL P cb L c))=
  (1-keyFail P cb L)*avg (fun k:KeyRows P×KeyRows P=>φ (some k))
   +keyFail P cb L*φ none:=by
 classical
 have af: ∀o:Option (KeyRows P×KeyRows P),
  avg (fun c:KeyCands cb L=>if keySampL P cb L c=o then (1:ℝ) else 0)=
   match o with
   |some k=>(1-keyFail P cb L)/(Fintype.card (KeyRows P):ℝ)^2
   |none=>keyFail P cb L:=by
  intro o
  cases o with
  |some k=>
   rw [←aa k,Gamgee.CPA.pr_bind_unif]
   congr 1;funext c
   rw [Gamgee.CPA.pr_pure]
   by_cases h:keySampL P cb L c=some k<;>simp [h]
  |none=>
   unfold keyFail
   rw [Gamgee.CPA.pr_bind_unif]
   congr 1;funext c
   rw [Gamgee.CPA.pr_pure]
   cases keySampL P cb L c<;>simp
 have ag:(fun c:KeyCands cb L=>φ (keySampL P cb L c))=
  fun c=> ∑o,φ o*(if keySampL P cb L c=o then (1:ℝ) else 0):=by
  funext c
  rw [Finset.sum_eq_single (keySampL P cb L c)]
  ·simp
  ·intro o _ ab;rw [if_neg (Ne.symm ab),mul_zero]
  ·intro h;exact absurd (Finset.mem_univ _) h
 rw [ag,Gamgee.DFR.avg_finset_sum]
 simp only [Gamgee.DFR.avg_const_mul,af,Fintype.sum_option]
 unfold avg
 rw [Fintype.card_prod,Nat.cast_mul,←sq]
 beta_reduce
 rw [←Finset.sum_mul]
 ring
theorem boC (ab:Sd→Sd×Sd) (aa:Sd→KeyCands cb L) (D:KeyMatOf P Sd Salt→PMF Bool):
 pr ((unif (Sd×Salt)).bind (keyD1 P cb L ab aa D))=
  pr ((unif Sd).bind fun s=>keyDI P cb L aa D (ab s)):=by
 simp only [Gamgee.CPA.pr_bind_unif,keyD1,keyDI]
 rw [Gamgee.DFR.avg_prod]
theorem boD (aa:Sd→KeyCands cb L) (D:KeyMatOf P Sd Salt→PMF Bool):
 pr ((unif (Sd×Sd)).bind (keyDI P cb L aa D))=
  pr ((unif Sd).bind fun s=>keyD3 P cb L D (aa s)):=by
 simp only [Gamgee.CPA.pr_bind_unif,keyDI,keyD3]
 rw [Gamgee.DFR.avg_prod]
theorem boE (af:KeySampExact P cb L) (D:KeyMatOf P Sd Salt→PMF Bool):
 |pr ((unif (KeyCands cb L)).bind (keyD3 P cb L D))-pr ((unif (KeyMatOf P Sd Salt)).bind D)| ≤
  keyFail P cb L:=by
 have ag:pr ((unif (KeyCands cb L)).bind (keyD3 P cb L D))=
  avg fun e:Sd=>avg fun σ:Salt=>avg fun c:KeyCands cb L=>
   pr (D (keyOfChain P cb L (e,σ,c))):=by
  simp only [Gamgee.CPA.pr_bind_unif,keyD3]
  rw [UW (fun (c:KeyCands cb L) (e:Sd)=>avg fun σ:Salt=>
   pr (D (keyOfChain P cb L (e,σ,c))))]
  exact congrArg avg (funext fun e=>
   UW (fun (c:KeyCands cb L) (σ:Salt)=>pr (D (keyOfChain P cb L (e,σ,c)))))
 have ah:pr ((unif (KeyMatOf P Sd Salt)).bind D)=avg fun e:Sd=>avg fun σ:Salt=>
  avg fun k:KeyRows P×KeyRows P=>pr (D ((e,k),σ)):=by
  rw [Gamgee.CPA.pr_bind_unif,Gamgee.DFR.avg_prod,Gamgee.DFR.avg_prod]
  exact congrArg avg (funext fun e=>
   UW (fun (k:KeyRows P×KeyRows P) (σ:Salt)=>pr (D ((e,k),σ))))
 have ab: ∀(e:Sd) (σ:Salt),
  |avg (fun c:KeyCands cb L=>pr (D (keyOfChain P cb L (e,σ,c))))-
   avg (fun k:KeyRows P×KeyRows P=>pr (D ((e,k),σ)))| ≤keyFail P cb L:=by
  intro e σ
  have h:=bnD P cb L af (fun o=>pr (D ((e,keyRowsOf P o),σ)))
  have aj:avg (fun k:KeyRows P×KeyRows P=>pr (D ((e,keyRowsOf P (some k)),σ)))=
   avg (fun k:KeyRows P×KeyRows P=>pr (D ((e,k),σ))):=
   Gamgee.DFR.avg_equiv (Equiv.prodComm _ _) (fun k=>pr (D ((e,k),σ)))
  have ai:(fun c:KeyCands cb L=>pr (D (keyOfChain P cb L (e,σ,c))))=
   fun c=>pr (D ((e,keyRowsOf P (keySampL P cb L c)),σ)):=rfl
  rw [ai,h,aj]
  have ak:0≤avg (fun k:KeyRows P×KeyRows P=>pr (D ((e,k),σ))):=
   Gamgee.DFR.avg_nonneg fun _=>Gamgee.CPA.ye _
  have al:avg (fun k:KeyRows P×KeyRows P=>pr (D ((e,k),σ)))≤1:=
   (Gamgee.DFR.avg_mono fun _=>Gamgee.CPA.w4 _).trans
    (le_of_eq (Gamgee.DFR.avg_const 1))
  have an:=Gamgee.CPA.ye (D ((e,keyRowsOf P none),σ))
  have ao:=Gamgee.CPA.w4 (D ((e,keyRowsOf P none),σ))
  have aa:0≤keyFail P cb L:=Gamgee.CPA.ye _
  generalize avg (fun k:KeyRows P×KeyRows P=>pr (D ((e,k),σ)))=A at*
  generalize pr (D ((e,keyRowsOf P none),σ))=b at*
  generalize keyFail P cb L=f at*
  rw [show (1-f)*A+f*b-A=f*(b-A) by ring,abs_mul,abs_of_nonneg aa]
  exact mul_le_of_le_one_right aa (abs_le.2 ⟨by linarith,by linarith⟩)
 rw [ag,ah,abs_le]
 constructor
 ·rw [←Gamgee.DFR.avg_sub]
  refine le_trans (le_of_eq (Gamgee.DFR.avg_const (α:=Sd) (-keyFail P cb L)).symm)
   (Gamgee.DFR.avg_mono fun e=>?_)
  rw [←Gamgee.DFR.avg_sub]
  exact le_trans (le_of_eq (Gamgee.DFR.avg_const (α:=Salt) (-keyFail P cb L)).symm)
   (Gamgee.DFR.avg_mono fun σ=>(abs_le.1 (ab e σ)).1)
 ·rw [←Gamgee.DFR.avg_sub]
  refine le_trans (Gamgee.DFR.avg_mono fun e=>?_) (le_of_eq (Gamgee.DFR.avg_const (α:=Sd) _))
  rw [←Gamgee.DFR.avg_sub]
  exact le_trans (Gamgee.DFR.avg_mono fun σ=>(abs_le.1 (ab e σ)).2)
   (le_of_eq (Gamgee.DFR.avg_const (α:=Salt) _))
theorem bow (ai:KeySampExact P cb L) (af:Sd→Sd×Salt) (ab:Sd→Sd×Sd)
 (aa:Sd→KeyCands cb L) (D:KeyMatOf P Sd Salt→PMF Bool):
 |pr ((unif Sd).bind fun s=>D (realXofS P cb L af ab aa s))-
  pr ((unif (KeyMatOf P Sd Salt)).bind D)| ≤
  prgAdv af (keyD1 P cb L ab aa D)+prgAdv ab (keyDI P cb L aa D)
   +prgAdv aa (keyD3 P cb L D)+keyFail P cb L:=by
 have ah:pr ((unif Sd).bind fun s=>D (realXofS P cb L af ab aa s))=
  pr ((unif Sd).bind fun s=>keyD1 P cb L ab aa D (af s)):=rfl
 have aj:=abs_sub_le (pr ((unif Sd).bind fun s=>keyD1 P cb L ab aa D (af s)))
  (pr ((unif (Sd×Salt)).bind (keyD1 P cb L ab aa D))) (pr ((unif (KeyMatOf P Sd Salt)).bind D))
 have ag:=abs_sub_le (pr ((unif (Sd×Salt)).bind (keyD1 P cb L ab aa D)))
  (pr ((unif (Sd×Sd)).bind (keyDI P cb L aa D))) (pr ((unif (KeyMatOf P Sd Salt)).bind D))
 have ak:=abs_sub_le (pr ((unif (Sd×Sd)).bind (keyDI P cb L aa D)))
  (pr ((unif (KeyCands cb L)).bind (keyD3 P cb L D))) (pr ((unif (KeyMatOf P Sd Salt)).bind D))
 have al:=boE P cb L ai D
 unfold prgAdv
 rw [ah]
 rw [boC] at aj ag⊢
 rw [boD] at ag ak⊢
 linarith
theorem agN (af:Sd→Sd×Salt) (ab:Sd→Sd×Sd) (aa:Sd→KeyCands cb L)
 (D:KeyMatOf P Sd Salt→PMF Bool):
 |pr ((unif Sd).bind fun s=>D (realXofS P cb L af ab aa s))-
  pr ((unif (KeyMatOf P Sd Salt)).bind D)| ≤
  prgAdv af (keyD1 P cb L ab aa D)+prgAdv ab (keyDI P cb L aa D)
   +prgAdv aa (keyD3 P cb L D)+keyFail P cb L:=
 bow P cb L (boK P cb L) af ab aa D
end
namespace FamSpec
variable (F:FamSpec) (cb L:ℕ)
theorem prgKAdv_realXofS_le (aa:F.Sd→F.Sd×F.Salt) (af:F.Sd→F.Sd×F.Sd)
 (ab:F.Sd→KeyCands cb L) (D:F.KeyMat→PMF Bool):
 F.prgKAdv (F.realXofS cb L aa af ab) D≤F.realKeyTerm cb L aa af ab D:=
 agN F.P cb L aa af ab D
end FamSpec
end Gamgee.Fam
namespace Gamgee.CCA
open Gamgee.Fam (KeyCands prgAdv keyD1 keyDI keyD3 keyFail)
open Gamgee.CPA (P128)
variable (cb L:ℕ)
theorem prgKAdv_realXofS_le (aa:Sd→Sd×Salt) (af:Sd→Sd×Sd) (ab:Sd→KeyCands cb L)
 (D:KeyMat→PMF Bool):
 prgKAdv (realXofS cb L aa af ab) D≤realKeyTerm cb L aa af ab D:=
 Fam.agN P128 cb L aa af ab D
end Gamgee.CCA
end
section
namespace Gamgee.DFR.dI
open Gamgee.DFR Finset
def Dp (w:ℕ):ℕ:=H8.getD (Ib.getD w 0) 0
theorem bgY (d:Idx) (k:ℕ) (aa:k<8):
 sig gamgee192 d (mi k)=(fG.getD (Ib.getD (vq d).val 0) []).getD k 0:=by
 rw [bgX d k aa]
 exact bgb (vq d) ⟨k,aa⟩
theorem bgR:
 ∑d:Idx,((Dp (vq d).val:ℕ):ℝ)/2^160≤zt:=by
 have aa:Set.InjOn (vq) (univ:Finset Idx):=fun a _ b _ h=>bhL h
 rw [←Finset.sum_image (f:=fun w:Fin 254=>((Dp w.val:ℕ):ℝ)/2^160) aa]
 refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
  (fun _ _ _=>by positivity)) (le_of_eq ?_)
 have ht:((List.range 254).map Dp).sum=20535150294209459030516833242282275063548:=
  bgS
 rw [←Finset.sum_div,Fin.sum_univ_eq_sum_range (fun w=>((Dp w:ℕ):ℝ)),←Nat.cast_sum,
  ←list_range_sum_nat,ht]
 unfold zt
 norm_num
where
 list_range_sum_nat: ∀(n:ℕ),((List.range n).map Dp).sum= ∑i∈range n,Dp i:=by
  intro n
  induction n with
  |zero=>simp
  |succ n ab=>rw [List.range_succ,List.map_append,List.sum_append,ab,Finset.sum_range_succ];simp
theorem bgV:Iw gamgee192 vu 9 zt:=by
 refine ⟨fun d=>((Dp (vq d).val:ℕ):ℝ)/2^160,bgR,fun d=>⟨by positivity,?_⟩⟩
 have aa:=bhM (vq d)
 exact bf7 (acA d) (Te d) (bgY d) (bf2 _ aa)
end Gamgee.DFR.dI
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller Asym
theorem Uk:0≤vu:=by unfold vu;norm_num
theorem Uj:vu≤1/2:=by unfold vu;norm_num
theorem bk8:0<vu:=by unfold vu;norm_num
theorem bk7:vu<1:=by unfold vu;norm_num
theorem bkr: ∀x:ℕ,x<28→
 ∃p∈BS (MY 27),p.1<(x:ℤ)∧x≤p.2:=by decide
theorem bkO: ∀x:ℕ,x<197→
 ∃p∈BS (M3 27 98),p.1<(x:ℤ)∧x≤p.2:=by decide+kernel
theorem blb:FI gamgee192 9:=by
 intro d S
 have hact:=dI.acA d
 have ah:wG gamgee192 d S<28:=by
  have:=TV gamgee192 d S
  rw [hact,Finset.card_univ,Fintype.card_fin] at this
  have an:gamgee192.c=3:=rfl
  omega
 obtain ⟨ak,ai,aa,ab⟩:=bkO (Tmax gamgee192 d S)
  (Nat.lt_succ_of_le (T8 gamgee192 d S))
 obtain ⟨al,aj,af,ag⟩:=bkr _ ah
 refine ⟨(ak,al),?_,aa,ab,af,ag⟩
 unfold uX
 rw [hact,Finset.card_univ,Fintype.card_fin]
 exact List.mem_product.mpr ⟨ai,aj⟩
theorem bkn:ConditionalTilt gamgee192 vu 9:=
 aeF gamgee192 Uk Uj 9 M1
  fun d=>⟨by rw [dI.Te d];decide,by rw [dI.Te d];decide⟩
theorem bkg:prob (BAD (P:=gamgee192) 8)≤(2:ℝ)^(-(206736:ℝ)/1000):=by
 have h:prob (BAD (P:=gamgee192) 8)≤(gamgee192.n1.choose 9:ℝ)*zt^9:=
  Ub gamgee192 (q:=vu) (Rtot:=zt) 8
   (Na gamgee192 (by decide) _)
   (MX gamgee192 _) (M6 gamgee192 _)
   (M5 gamgee192 bk8 bk7 _) blb bkn
   (M4 gamgee192 Uk Uj _)
   (MW gamgee192 Uk Uj)
   (Un gamgee192 vu 9 (by norm_num) (by decide) (by decide))
   dI.bgV
 exact h.trans bkA
theorem MZ:prob (Asym.GBAD G192 ((G192.n1-G192.k)/2))≤
 (2:ℝ)^(-(206736:ℝ)/1000):=
 bkg
theorem bMt (α : Concrete.GF256) (aa : orderOf α = 255)
 (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (M : Matrix (Fin 49152) (Fin 49152) (ZMod 2))
 (ab : Fin 24 → Concrete.GF256) :
 prob (Asym.GFAIL G192 α e M ab) ≤ (2 : ℝ) ^ (-(206736 : ℝ) / 1000) :=
 (zv fun ω h => Ah G192 (Concrete.Af aa)
  (Concrete.Ag aa 40 (by norm_num)) (by decide) (by decide) e M ab ω h).trans MZ
theorem bMq (α : Concrete.GF256) (aa : orderOf α = 255) :
 (∀ ab : Ω G192.toSpace → PMF (GChoice G192 Concrete.GF256),
  avg (fun ω => ((ab ω).toOuterMeasure {x | Asym.GFAIL G192 α x.1 x.2.1 x.2.2 ω}).toReal) ≤
   (2 : ℝ) ^ (-(206736 : ℝ) / 1000)) ∧
 (∀ (e : Key G192.toSpace → Concrete.GF256 ≃ ReedMuller.code 7 3)
  (M : Key G192.toSpace → Matrix (Fin 49152) (Fin 49152) (ZMod 2)),
  avg (fun K : Key G192.toSpace => Finset.univ.sup' Finset.univ_nonempty
   fun af : Fin 24 → Concrete.GF256 =>
    prob fun β : Fin 40 → Blk G192.toSpace => Asym.GFAIL G192 α (e K) (M K) af (K, β)) ≤
   (2 : ℝ) ^ (-(206736 : ℝ) / 1000)) :=
 ⟨fun ab => (abq G192 (Concrete.Af aa)
  (Concrete.Ag aa 40 (by norm_num)) (by decide) (by decide) ab).trans MZ,
  fun e M => (abo G192 (Concrete.Af aa)
   (Concrete.Ag aa 40 (by norm_num)) (by decide) (by decide) e M).trans MZ⟩
end Gamgee.DFR
end
section
open scoped ENNReal
namespace Gamgee.CCA
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols
open Gamgee.CPA (P128 Pos128 code128 KeyRows Mat pr coin)
open Gamgee.FO (kgMS encPMS cpaMS cpaAdv)
open Gamgee.HQCRelation (unif)
theorem Ru (T:Type) [Fintype T] [Nonempty T]:
 unif T=Cslib.Probability.PMF.uniformOfFintype T:=by
 ext t
 simp [unif,PMF.ofFintype_apply,Cslib.Probability.PMF.uniformOfFintype_apply]
theorem aa5 (T:Type) [Fintype T] [Nonempty T]:
 ProbComp.eval (ProbComp.uniform T)=unif T:=by
 rw [ProbComp.eval_uniform,Ru]
section
variable (α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult)
 (xofBytes:Sd→EncBytes)
variable {σ:Type} (B:TwoStage PK (MessagePair Msg) CT Bool σ)
end
end Gamgee.CCA
end
section
open scoped ENNReal
namespace Gamgee.Fam
open Cslib Cslib.Crypto Cslib.Crypto.Protocols
open Gamgee.CPA (pr coin kg encP randd Rand)
open Gamgee.HQCRelation (unif)
namespace FamSpec
variable (F:FamSpec)
section
variable (W:ExplicitCoinPKE.QCpaWeights F.PK F.Msg F.CT)
theorem bmq (pk:F.PK) (aa:F.Msg×F.Msg):F.qMarg W pk aa≤1:=by
 rw [←W.total pk F.qC₀]
 exact Finset.single_le_sum (f:=fun aa=>W.w pk aa F.qC₀ true+W.w pk aa F.qC₀ false)
  (fun _ _=>zero_le) (Finset.mem_univ aa)
theorem bmr (pk:F.PK) (aa:F.Msg×F.Msg):F.qMarg W pk aa≠ ⊤ :=
 ne_top_of_le_ne_top ENNReal.one_ne_top (F.bmq W pk aa)
theorem bmp (pk:F.PK) (aa:F.Msg×F.Msg):F.qFirst W pk aa=F.qMarg W pk aa:=
 rfl
theorem bmt (pk:F.PK) (aa:F.Msg×F.Msg) (c:F.CT) (b:Bool):
 W.w pk aa c b=
  F.qMarg W pk aa*Gamgee.Quantum.bern (F.qAcc W pk aa c) (F.qAcc_le_one W pk aa c) b:=by
 have af:=F.qMarg_eq W pk aa c
 have ab:=F.bmr W pk aa
 have ai:F.qMarg W pk aa=0→W.w pk aa c true=0:=fun ah=>by
  have:W.w pk aa c true≤F.qMarg W pk aa:=af▸le_self_add
  rw [ah] at this;exact le_antisymm this zero_le
 have ag:F.qMarg W pk aa*F.qAcc W pk aa c=W.w pk aa c true:=
  ENNReal.mul_div_cancel' ai (fun h=>absurd h ab)
 cases b
 ·rw [Gamgee.Quantum.N9,Bool.cond_false,ENNReal.mul_sub (fun _ _=>ab),mul_one,
  ag,af]
  exact (ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ab (af▸le_self_add))).symm
 ·rw [Gamgee.Quantum.N9,Bool.cond_true,ag]
theorem afC (pk:F.PK) (aa:F.Msg×F.Msg) (x:Bool×F.CT):
 ∑b:Bool,W.w pk aa x.2 b*(PMF.pure (decide (b=x.1))) true=W.w pk aa x.2 x.1:=by
 rcases x with ⟨ab,c⟩
 cases ab<;>simp [PMF.pure_apply]
end
end FamSpec
theorem Ve:bnn:=by
 intro F W X Y pk af aa ag y
 simp only [FamSpec.qShadow,PMF.bind_bind,PMF.pure_bind]
 rw [PMF.bind_apply,tsum_fintype]
 refine Finset.sum_congr rfl fun ab _=>?_
 simp only [PMF.bind_apply,tsum_fintype]
 rw [F.bmp,←ENNReal.tsum_mul_left]
 refine tsum_congr fun x=>?_
 rw [mul_left_comm,Finset.mul_sum]
 congr 1
 refine Finset.sum_congr rfl fun b _=>?_
 rw [←mul_assoc,←F.bmt W pk ab (aa x) b]
namespace FamSpec
variable (F:FamSpec)
section
variable (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (xofBytes:F.Th→F.EncBytes)
 (W:ExplicitCoinPKE.QCpaWeights F.PK F.Msg F.CT) (C:CoinSpec F)
theorem bmo:ProbComp.eval (F.pkeC C α e).keyGen=Gamgee.FO.kgMS F.P F.Sd:=by
 simp only [FamSpec.pkeC,Gamgee.FO.kgMS,ProbComp.eval_bind,ProbComp.eval_pure,
  Gamgee.CCA.aa5]
theorem bmn (pk:F.PK) (m:F.Msg):
 ProbComp.eval ((F.pkeC C α e).encrypt pk m)=
  Gamgee.FO.encPMS (F.code α e) (fun r=>F.sampEnc (C.toBytes r)) pk m:=by
 simp only [ExplicitCoinPKE.encrypt,FamSpec.pkeC,Gamgee.FO.encPMS,ProbComp.eval_bind,
  ProbComp.eval_pure,Gamgee.CCA.aa5]
theorem bml:
 (F.pkeC C α e).qCpaWin W=
  Gamgee.FO.cpaMS (F.code α e) (fun r=>F.sampEnc (C.toBytes r)) (F.qShadow W) true:=by
 unfold ExplicitCoinPKE.qCpaWin Gamgee.FO.cpaMS
 rw [F.bmo α e C,PMF.bind_apply]
 refine tsum_congr fun aa=>?_
 congr 1
 have h:=Ve F W aa.1 ((F.pkeC C α e).qCpaChal aa.1) (fun x=>x.2)
  (fun _ x b=>PMF.pure (decide (b=x.1))) true
 simp only [F.afC] at h
 rw [←h]
 refine congrArg (fun f=>(((F.qShadow W).choose aa.1).bind f) true) (funext fun t=>?_)
 unfold ExplicitCoinPKE.qCpaChal
 simp only [F.bmn α e C,coin,Gamgee.CCA.Ru,PMF.map,
  Function.comp_def,PMF.bind_bind,PMF.pure_bind]
theorem bms (ε:ℝ) (ab:F.EncClose ε) (D:Gamgee.FO.PrgDist F.P):
 Gamgee.FO.zw (fun r:C.R=>F.sampEnc (C.toBytes r)) D≤
  C.adv (fun aa=>D (F.sampEnc aa))+ε:=by
 have af: |pr ((unif F.EncBytes).bind fun b=>D (F.sampEnc b))-pr ((randd F.P).bind D)| ≤
  ε:=
  F.afn ab D
 unfold Gamgee.FO.zw CoinSpec.adv Gamgee.FO.AC Gamgee.FO.BV
 exact (abs_sub_le _ (pr ((unif F.EncBytes).bind fun b=>D (F.sampEnc b))) _).trans
  (add_le_add le_rfl af)
theorem bmm :
    Gamgee.CPA.CPA (F.code α e) (Gamgee.FO.SP (F.qShadow W)) true =
      Gamgee.Quantum.qCPAWin (F.qSeedAvg W) (F.code α e) := by
  unfold Gamgee.CPA.CPA Gamgee.Quantum.qCPAWin
  rw [PMF.bind_apply]
  refine tsum_congr fun aa => ?_
  congr 1
  have ai : ∀ ab : F.Sd,
      ((F.qShadow W).choose (ab, aa.1.1, aa.1.2)).bind (fun t =>
          coin.bind fun ag => (encP (F.code α e) aa.1 (if ag then t.2.1 else t.1)).bind
            fun c => ((F.qShadow W).guess t.2.2 c).bind fun ah => PMF.pure (decide (ah = ag))) true =
        ∑ af, ∑' x, Gamgee.Quantum.chalCPA (F.code α e) aa.1 af x *
          W.w (ab, aa.1.1, aa.1.2) af x.2 x.1 := fun ab => by
    have h := Ve F W (ab, aa.1.1, aa.1.2) (Gamgee.Quantum.chalCPA (F.code α e) aa.1)
      (fun x => x.2) (fun _ x b => PMF.pure (decide (b = x.1))) true
    simp only [F.afC] at h
    rw [← h]
    simp only [Gamgee.Quantum.chalCPA, PMF.bind_bind, PMF.pure_bind]
  unfold Gamgee.FO.SP
  simp only [PMF.bind_bind]
  rw [PMF.bind_apply, tsum_fintype]
  simp only [ai, FamSpec.qSeedAvg]
  have aj : ∀ ab : F.Sd, unif F.Sd ab = (Fintype.card F.Sd : ℝ≥0∞)⁻¹ := fun ab => by
    rw [Gamgee.CCA.Ru, Cslib.Probability.PMF.uniformOfFintype_apply]
  simp only [aj]
  calc ∑ ab : F.Sd, (Fintype.card F.Sd : ℝ≥0∞)⁻¹ * ∑ af, ∑' x,
          Gamgee.Quantum.chalCPA (F.code α e) aa.1 af x * W.w (ab, aa.1.1, aa.1.2) af x.2 x.1
      = ∑ ab : F.Sd, ∑ af, ∑' x, Gamgee.Quantum.chalCPA (F.code α e) aa.1 af x *
          ((Fintype.card F.Sd : ℝ≥0∞)⁻¹ * W.w (ab, aa.1.1, aa.1.2) af x.2 x.1) := by
        refine Finset.sum_congr rfl fun ab _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun af _ => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun x => mul_left_comm _ _ _
    _ = ∑ af, ∑ ab : F.Sd, ∑' x, Gamgee.Quantum.chalCPA (F.code α e) aa.1 af x *
          ((Fintype.card F.Sd : ℝ≥0∞)⁻¹ * W.w (ab, aa.1.1, aa.1.2) af x.2 x.1) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun af _ => ?_
        rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        exact tsum_congr fun x => (Finset.mul_sum _ _ _).symm
theorem afB (ε:ℝ) (ag:F.EncClose ε):
 (F.pkeC C α e).qCpaAdvantage W≤
  C.adv (F.gameDCpaOf α e (F.qShadow W))+ε+
   |(Gamgee.Quantum.qCPAWin (F.qSeedAvg W) (F.code α e)).toReal-1/2| :=by
 have aa:Gamgee.FO.zw (fun r:C.R=>F.sampEnc (C.toBytes r))
  (Gamgee.FO.DE F.Sd (F.code α e) (F.qShadow W))≤
  C.adv (F.gameDCpaOf α e (F.qShadow W))+ε:=
  F.bms C ε ag (Gamgee.FO.DE F.Sd (F.code α e) (F.qShadow W))
 have ab:(Gamgee.FO.cpaMS (F.code α e) (fun r:C.R=>F.sampEnc (C.toBytes r))
  (F.qShadow W) true).toReal=
  pr (Gamgee.FO.AC (fun r:C.R=>F.sampEnc (C.toBytes r))
   (Gamgee.FO.DE F.Sd (F.code α e) (F.qShadow W))):=by
  rw [Gamgee.FO.afd];rfl
 have af:pr (Gamgee.FO.BV (Gamgee.FO.DE F.Sd (F.code α e) (F.qShadow W)))=
  (Gamgee.Quantum.qCPAWin (F.qSeedAvg W) (F.code α e)).toReal:=by
  rw [Gamgee.FO.afe];unfold pr;rw [F.bmm α e W]
 unfold Gamgee.FO.zw at aa
 rw [af] at aa
 unfold ExplicitCoinPKE.qCpaAdvantage
 rw [F.bml α e W C,ab]
 calc _≤ |pr (Gamgee.FO.AC (fun r:C.R=>F.sampEnc (C.toBytes r))
  (Gamgee.FO.DE F.Sd (F.code α e) (F.qShadow W)))-
  (Gamgee.Quantum.qCPAWin (F.qSeedAvg W) (F.code α e)).toReal| +
  |(Gamgee.Quantum.qCPAWin (F.qSeedAvg W) (F.code α e)).toReal-1/2| :=abs_sub_le _ _ _
  _≤_:=by linarith
theorem bmk (ε:ℝ) (aa:F.EncClose ε):
 (F.pke α e xofBytes).qCpaAdvantage W≤
  F.xofAdv xofBytes (F.gameDCpaOf α e (F.qShadow W))+ε+
   |(Gamgee.Quantum.qCPAWin (F.qSeedAvg W) (F.code α e)).toReal-1/2| :=by
 exact F.afB α e W (F.seedCoins xofBytes) ε aa
end
end FamSpec
theorem B3:Nv:=by
 intro F ε ag ai C α e W ab aa ah af
 have aj:=F.afB α e W C ε ag
 have hq: |(Gamgee.Quantum.qCPAWin (F.qSeedAvg W) (F.code α e)).toReal-1/2| ≤
  F.P.a*ab+F.P.b*aa:=by
  have h:=Gamgee.CPA.gamgee_ind_cpa_single_eps (F.code α e) ai
   (Gamgee.Quantum.shadow (F.qSeedAvg W)) ab aa ah af
  rwa [pr,Gamgee.Quantum.Oa] at h
 linarith
theorem IY:yv:=by
 exact boX B3
end Gamgee.Fam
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
variable {FS:FamSpec} {CS:CoinSpec FS}
set_option linter.unusedSectionVars false
theorem bm7 (Seed I aa : Type) [Fintype Seed] [DecidableEq Seed] [Fintype I]
    [DecidableEq I] [Fintype aa] [Nonempty aa] (s : Seed) (c : ℝ)
    (Ψ : (I → aa) → (Seed × I → aa) → ℝ) :
    ∑ F : Seed × I → aa, c * Ψ (fun i => F (s, i)) F =
      ∑ ai : Seed × I → aa, ∑ af : I → aa, c * (Fintype.card (I → aa) : ℝ)⁻¹ *
        Ψ af (fun p => if p.1 = s then af p.2 else ai p) := by
  let ab : (Seed × I → aa) → (I → aa) → (Seed × I → aa) :=
    fun F M p => if p.1 = s then M p.2 else F p
  let e : (Seed × I → aa) × (I → aa) ≃ (Seed × I → aa) × (I → aa) :=
    { toFun := fun q => (ab q.1 q.2, fun i => q.1 (s, i))
      invFun := fun q => (ab q.1 q.2, fun i => q.1 (s, i))
      left_inv := fun q => by
        obtain ⟨F, M⟩ := q
        refine Prod.ext (funext fun p => ?_) (funext fun i => ?_)
        · by_cases ah : p.1 = s
          · obtain ⟨aj, ak⟩ := p
            simp only at ah
            subst ah
            simp [ab]
          · simp [ab, ah]
        · simp [ab]
      right_inv := fun q => by
        obtain ⟨F, M⟩ := q
        refine Prod.ext (funext fun p => ?_) (funext fun i => ?_)
        · by_cases ah : p.1 = s
          · obtain ⟨aj, ak⟩ := p
            simp only at ah
            subst ah
            simp [ab]
          · simp [ab, ah]
        · simp [ab] }
  set ag := (Fintype.card (I → aa) : ℝ)⁻¹
  have hM : (Fintype.card (I → aa) : ℝ) * ag = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  calc ∑ F : Seed × I → aa, c * Ψ (fun i => F (s, i)) F
      = ∑ F : Seed × I → aa, ∑ _M : I → aa, c * ag * Ψ (fun i => F (s, i)) F := by
        refine Finset.sum_congr rfl fun F _ => ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc c * Ψ (fun i => F (s, i)) F
            = ((Fintype.card (I → aa) : ℝ) * ag) * (c * Ψ (fun i => F (s, i)) F) := by
              rw [hM, one_mul]
          _ = _ := by ring
    _ = ∑ q : (Seed × I → aa) × (I → aa), c * ag * Ψ (fun i => q.1 (s, i)) q.1 :=
        (Fintype.sum_prod_type' (fun F (_ : I → aa) => c * ag * Ψ (fun i => F (s, i)) F)).symm
    _ = ∑ q : (Seed × I → aa) × (I → aa), c * ag * Ψ q.2 (ab q.1 q.2) := by
        refine (Fintype.sum_equiv e _ _ fun q => ?_).symm
        simp only [e, Equiv.coe_fn_mk]
        congr 2
        funext i
        simp [ab]
    _ = ∑ ai : Seed × I → aa, ∑ af : I → aa, c * ag * Ψ af (ab ai af) :=
        Fintype.sum_prod_type' (fun ai af => c * ag * Ψ af (ab ai af))
section
variable {ιo Vo Wo ι V W:Type} [Fintype ιo] [Fintype Vo] [Fintype Wo] [Fintype ι] [Fintype V]
 [Fintype W] [DecidableEq ι] [DecidableEq V] [DecidableEq W]
 (e:ιo×Vo×Wo→ι×V×W) (pr:ι×V×W→ιo×Vo×Wo)
theorem ND (hpe: ∀x,pr (e x)=x) (f:ιo×Vo×Wo→ℝ):
 ∑y,(if e (pr y)=y then f (pr y) else 0)= ∑x,f x:=by
 rw [←Finset.sum_filter]
 refine Finset.sum_nbij' pr e (fun _ _=>mem_univ _)
  (fun x _=>mem_filter.mpr ⟨mem_univ _,by rw [hpe]⟩)
  (fun y aa=>(mem_filter.mp aa).2) (fun x _=>hpe x) (fun _ _=>rfl)
noncomputable def dP (φ:ValueState ιo Vo Wo):ValueState ι V W:=
 WithLp.toLp 2 fun y=>if e (pr y)=y then φ.ofLp (pr y) else 0
noncomputable def vz (Ψ:ValueState ι V W):ValueState ιo Vo Wo:=
 WithLp.toLp 2 fun x=>Ψ.ofLp (e x)
theorem BX (φ:ValueState ιo Vo Wo) (y:ι×V×W):
 (dP e pr φ).ofLp y=if e (pr y)=y then φ.ofLp (pr y) else 0:=rfl
theorem bm6 (hpe: ∀x,pr (e x)=x) (φ:ValueState ιo Vo Wo):
 vz e (dP e pr φ)=φ:=by
 ext x
 simp [vz,dP,hpe]
theorem afQ:dP e pr (0:ValueState ιo Vo Wo)=0:=by
 ext y
 simp [dP]
theorem UL (hpe: ∀x,pr (e x)=x) (φ:ValueState ιo Vo Wo):
 ‖dP e pr φ‖ ^2= ‖φ‖ ^2:=by
 rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,←ND e pr hpe]
 refine Finset.sum_congr rfl fun y _=>?_
 simp only [dP]
 split_ifs<;>simp
noncomputable def AF (g:ValueState ιo Vo Wo→ₗᵢ[ℂ] ValueState ιo Vo Wo)
 (Ψ:ValueState ι V W):ValueState ι V W:=
 WithLp.toLp 2 fun y=>if e (pr y)=y then (g (vz e Ψ)).ofLp (pr y) else Ψ.ofLp y
noncomputable def FT (hpe : ∀ x, pr (e x) = x)
    (g : ValueState ιo Vo Wo →ₗᵢ[ℂ] ValueState ιo Vo Wo) :
    ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W where
  toFun := AF e pr g
  map_add' Ψ Χ := by
    have ab : vz e (Ψ + Χ) = vz e Ψ + vz e Χ := by ext x; simp [vz]
    ext y
    simp only [AF, ab, map_add, PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c Ψ := by
    have ab : vz e (c • Ψ) = c • vz e Ψ := by ext x; simp [vz]
    ext y
    simp only [AF, ab, map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' Ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖AF e pr g Ψ‖ ^ 2 = ‖Ψ‖ ^ 2
    have af : ∀ (F : ι × V × W → ℝ), ∑ y, F y =
        ∑ y, (if e (pr y) = y then F y else 0) + ∑ y, (if e (pr y) = y then 0 else F y) := by
      intro F
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, af, af (fun y => ‖Ψ.ofLp y‖ ^ 2)]
    congr 1
    · have ag : ∑ y, (if e (pr y) = y then ‖(AF e pr g Ψ).ofLp y‖ ^ 2 else 0) =
          ∑ y, (if e (pr y) = y then ‖(g (vz e Ψ)).ofLp (pr y)‖ ^ 2 else 0) :=
        Finset.sum_congr rfl fun y _ => by
          by_cases aa : e (pr y) = y <;> simp [AF, aa]
      have ah : ∑ y, (if e (pr y) = y then ‖Ψ.ofLp y‖ ^ 2 else 0) =
          ∑ y, (if e (pr y) = y then ‖(vz e Ψ).ofLp (pr y)‖ ^ 2 else 0) :=
        Finset.sum_congr rfl fun y _ => by
          by_cases aa : e (pr y) = y
          · simp only [aa, ↓reduceIte, vz]
          · simp [aa]
      rw [ag, ah, ND e pr hpe (fun x => ‖(g (vz e Ψ)).ofLp x‖ ^ 2),
        ND e pr hpe (fun x => ‖(vz e Ψ).ofLp x‖ ^ 2), ← EuclideanSpace.norm_sq_eq,
        ← EuclideanSpace.norm_sq_eq, LinearIsometry.norm_map]
    · exact Finset.sum_congr rfl fun y _ => by
        by_cases aa : e (pr y) = y <;> simp [AF, aa]
theorem FU (hpe: ∀x,pr (e x)=x)
 (g:ValueState ιo Vo Wo→ₗᵢ[ℂ] ValueState ιo Vo Wo) (φ:ValueState ιo Vo Wo):
 FT e pr hpe g (dP e pr φ)=dP e pr (g φ):=by
 ext y
 change (AF e pr g (dP e pr φ)).ofLp y=_
 simp only [AF,WithLp.ofLp_toLp]
 rw [bm6 e pr hpe,BX,BX]
 by_cases h:e (pr y)=y<;>simp [h]
theorem IQ (P:ιo×Vo×Wo→Prop) [DecidablePred P] (φ:ValueState ιo Vo Wo):
 projOutcomes (fun y=>P (pr y)) (dP e pr φ)=dP e pr (projOutcomes P φ):=by
 ext y
 rw [projOutcomes_apply]
 simp only [dP,projOutcomes_apply]
 split_ifs<;>simp
theorem af5 (hpe: ∀x,pr (e x)=x) (P:ιo×Vo×Wo→Prop) [DecidablePred P]
 (φ:ValueState ιo Vo Wo):
 ∑y,(if P (pr y) then‖(dP e pr φ).ofLp y‖ ^2 else 0)=
  ∑x,(if P x then‖φ.ofLp x‖ ^2 else 0):=by
 rw [←ND e pr hpe]
 refine Finset.sum_congr rfl fun y _=>?_
 simp only [dP]
 split_ifs<;>simp
end
section
variable {X₁ X₂ V W ι:Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W] [Fintype ι]
 [DecidableEq X₁] [DecidableEq X₂] [DecidableEq V] [DecidableEq W] [DecidableEq ι]
def gd (a0:ι) (x:(X₁⊕X₂)×V×W):ι×V×((X₁⊕X₂)×W):=(a0,x.2.1,(x.1,x.2.2))
def eM (y:ι×V×((X₁⊕X₂)×W)):(X₁⊕X₂)×V×W:=(y.2.2.1,y.2.1,y.2.2.2)
theorem IP (a0:ι) (x:(X₁⊕X₂)×V×W):eM (gd a0 x)=x:=rfl
variable (sel:X₁⊕X₂→Option ι) (idx:ι→X₁⊕X₂)
def AG (y:ι×V×((X₁⊕X₂)×W)):ι×V×((X₁⊕X₂)×W):=
 match sel y.2.2.1 with
 |some i=>(i,y.2.1,(idx y.1,y.2.2.2))
 |none=>y
theorem af6 (hsel: ∀i,sel (idx i)=some i)
 (hidx: ∀x i,sel x=some i→idx i=x):
 Function.Involutive (AG (V:=V) (W:=W) sel idx):=by
 rintro ⟨a,v,x,w⟩
 rcases aa:sel x with _|i
 ·simp [AG,aa]
 ·simp only [AG,aa,hsel]
  rw [hidx x i aa]
noncomputable def zz (hsel: ∀i,sel (idx i)=some i)
 (hidx: ∀x i,sel x=some i→idx i=x):
 ValueState ι V ((X₁⊕X₂)×W)→ₗᵢ[ℂ] ValueState ι V ((X₁⊕X₂)×W):=
 (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
  (Function.Involutive.toPerm _ (af6 (V:=V) (W:=W) sel idx hsel hidx))
  ).toLinearIsometry
theorem FY (hsel: ∀i,sel (idx i)=some i)
 (hidx: ∀x i,sel x=some i→idx i=x) (Ψ:ValueState ι V ((X₁⊕X₂)×W))
 (y:ι×V×((X₁⊕X₂)×W)):
 (zz sel idx hsel hidx Ψ).ofLp y=Ψ.ofLp (AG sel idx y):=rfl
theorem bnk (hsel: ∀i,sel (idx i)=some i)
 (hidx: ∀x i,sel x=some i→idx i=x) (Ψ:ValueState ι V ((X₁⊕X₂)×W)):
 zz sel idx hsel hidx (zz sel idx hsel hidx Ψ)=Ψ:=by
 ext y
 rw [FY,FY,af6 sel idx hsel hidx y]
theorem bmM {D E : Type} (hsel : ∀ i, sel (idx i) = some i)
    (hidx : ∀ x i, sel x = some i → idx i = x) (a0 : ι)
    (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (step' : E → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (Tc : X₁ ⊕ X₂ → D) (H : ι → E) (al : ∀ i, step (Tc (idx i)) = step' (H i))
    (φ : ValueState (X₁ ⊕ X₂) V W) (aj : ∀ x v w, sel x = none → φ.ofLp (x, v, w) = 0) :
    zz sel idx hsel hidx (valueOracle step' H (zz sel idx hsel hidx
        (dP (gd a0) eM φ))) = dP (gd a0) eM (valueOracle step Tc φ) := by
  ext ⟨a, v, x, w⟩
  rw [FY, BX]
  simp only [gd, eM]
  rcases ab : sel x with _ | i
  · simp only [AG, ab, valueOracle_apply]
    have af : (WithLp.toLp 2 fun aa => (zz sel idx hsel hidx
        (dP (gd a0) eM φ)).ofLp (a, aa, (x, w)) : EuclideanSpace ℂ V) = 0 := by
      ext aa
      rw [FY, BX]
      simp only [AG, ab, gd, eM]
      split_ifs <;> simp [aj x aa w ab]
    have ak : (WithLp.toLp 2 fun aa => φ.ofLp (x, aa, w) : EuclideanSpace ℂ V) = 0 := by
      ext aa
      simp [aj x aa w ab]
    rw [af, map_zero]
    split_ifs <;> simp [ak]
  · have ai : idx i = x := hidx x i ab
    simp only [AG, ab, valueOracle_apply]
    by_cases ag : a = a0
    · subst ag
      have af : (WithLp.toLp 2 fun aa => (zz sel idx hsel hidx
          (dP (gd a) eM φ)).ofLp (i, aa, (idx a, w)) : EuclideanSpace ℂ V) =
            WithLp.toLp 2 fun aa => φ.ofLp (x, aa, w) := by
        ext aa
        rw [FY, BX]
        simp [AG, hsel, gd, eM, ai]
      rw [af, ← ai, al]
      simp
    · have af : (WithLp.toLp 2 fun aa => (zz sel idx hsel hidx
          (dP (gd a0) eM φ)).ofLp (i, aa, (idx a, w)) : EuclideanSpace ℂ V) = 0 := by
        ext aa
        rw [FY, BX]
        have ah : a0 ≠ a := Ne.symm ag
        simp [AG, hsel, gd, eM, ah]
      rw [af, map_zero]
      have ah : a0 ≠ a := Ne.symm ag
      simp [ah]
end
section
variable {X₁ X₂ V W Q A D E ι:Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype W]
 [Fintype A] [DecidableEq A] [Fintype ι]
 [DecidableEq X₁] [DecidableEq X₂] [DecidableEq V] [DecidableEq W] [DecidableEq ι]
 (sel:X₁⊕X₂→Option ι) (idx:ι→X₁⊕X₂) (hsel: ∀i,sel (idx i)=some i)
 (hidx: ∀x i,sel x=some i→idx i=x) (a0:ι)
noncomputable def mo (ab : Q → OracleComp (fun _ : ι => E) A) (K : ℕ)
 (af : ∀ q, (ab q).IsQueryBounded K) (t : Tag)
 (step : D → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (T₀ : X₁ ⊕ X₂ → D) :
 {B : Type} → [Fintype B] → QAttack X₁ X₂ V W Q A B →
  MeasuredPrefix ι E V ((X₁ ⊕ X₂) × W) B
 | _, _, .start => .start
 | _, _, .gate (instB := _) p g =>
  .localGate (mo ab K af t step T₀ p) fun b =>
   FT (gd a0) eM (IP a0) (g b)
 | _, _, .query (instB := _) p ag ai g =>
  if ag = t then
   .coherent (.localGate (.measure (mo ab K af t step T₀ p)
    fun _ y => tagOf (eM y).1) fun _ => zz sel idx hsel hidx)
    (fun aa => ai aa.1 && decide (aa.2 = ag))
    (fun aa => (FT (gd a0) eM (IP a0) (g aa.1)).comp (zz sel idx hsel hidx))
  else
   .localGate (.measure (mo ab K af t step T₀ p) fun _ y => tagOf (eM y).1)
    (fun aa => FT (gd a0) eM (IP a0) ((g aa.1).comp
     (if ai aa.1 && decide (aa.2 = ag) then
      (valueOracle step T₀).toLinearIsometry else LinearIsometry.id)))
 | _, _, .measure (instB := _) (instM := _) (decM := _) p aj =>
  .measure (mo ab K af t step T₀ p) fun b y => aj b (eM y)
 | _, _, .classical (instB := _) p ah =>
  .service (mo ab K af t step T₀ p) (fun b => ab (ah b)) K
   (fun b => af (ah b))
theorem bni (svc:Service X₁ X₂ D Q A) (ag:Q→OracleComp (fun _:ι=>E) A)
 (K:ℕ) (aj: ∀q,(ag q).IsQueryBounded K) (t:Tag)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (step':E→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (T₀ Tc:X₁⊕X₂→D) (H:ι→E) (ak: ∀i,step (Tc (idx i))=step' (H i))
 (htag: ∀x,sel x=none→tagOf x≠t)
 (al: ∀q,OracleComp.evalPure H (ag q)=OracleComp.evalPure Tc (svc.run q))
 (ψ:ValueState (X₁⊕X₂) V W) {B:Type} [Fintype B] (a:QAttack X₁ X₂ V W Q A B):
 ∀b,(mo sel idx hsel hidx a0 ag K aj t step T₀ a).state step'
  (dP (gd a0) eM ψ) H b=
  dP (gd a0) eM ((a.toPrefixOnly svc t step T₀).state step ψ Tc b):=by
 induction a with
 |start=>intro b;rfl
 |gate p g aa=>
  intro b
  simp only [mo,QAttack.toPrefixOnly,MeasuredPrefix.state]
  erw [aa b,FU]
 |query p ar ai g aa=>
  rintro ⟨b,af⟩
  by_cases ht:ar=t
  ·simp only [mo,QAttack.toPrefixOnly,ht,↓reduceIte,MeasuredPrefix.state]
   rw [aa b,IQ (gd a0) eM (fun x=>tagOf x.1=af)]
   by_cases ab:(ai b&&decide (af=t))=true
   ·rw [if_pos ab,if_pos ab]
    have an:af=t:=by
     simp only [Bool.and_eq_true,decide_eq_true_eq] at ab;exact ab.2
    rw [LinearIsometry.coe_comp,Function.comp_apply,bmM sel idx hsel hidx a0 step step' Tc H ak,FU]
    intro x v w ao
    rw [projOutcomes_apply]
    simp [an,htag x ao]
   ·rw [if_neg ab,if_neg ab,LinearIsometry.coe_comp,Function.comp_apply,bnk,FU]
  ·simp only [mo,QAttack.toPrefixOnly,ht,↓reduceIte,MeasuredPrefix.state]
   rw [aa b,IQ (gd a0) eM (fun x=>tagOf x.1=af),FU]
 |measure p aq aa=>
  rintro ⟨b,m⟩
  simp only [mo,QAttack.toPrefixOnly,MeasuredPrefix.state]
  rw [aa b,IQ (gd a0) eM (fun x=>aq b x=m)]
 |classical p ah aa=>
  rintro ⟨b,r⟩
  simp only [mo,QAttack.toPrefixOnly,MeasuredPrefix.state]
  rw [aa b,al]
  by_cases h:OracleComp.evalPure Tc (svc.run (ah b))=r<;>simp [h,afQ]
theorem bmz (svc:Service X₁ X₂ D Q A)
 (aa:Q→OracleComp (fun _:ι=>E) A)
 (K:ℕ) (ab: ∀q,(aa q).IsQueryBounded K) (t:Tag)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (step':E→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (T₀ Tc:X₁⊕X₂→D) (H:ι→E) (af: ∀i,step (Tc (idx i))=step' (H i))
 (htag: ∀x,sel x=none→tagOf x≠t)
 (ag: ∀q,OracleComp.evalPure H (aa q)=OracleComp.evalPure Tc (svc.run q))
 (ψ:ValueState (X₁⊕X₂) V W) {B:Type} [Fintype B] (a:QAttack X₁ X₂ V W Q A B)
 (g:B→(X₁⊕X₂)×V×W→Bool):
 (mo sel idx hsel hidx a0 aa K ab t step T₀ a).acceptProb step'
  (dP (gd a0) eM ψ) H (univ.filter fun y=>g y.1 (eM y.2))=
  (a.toPrefixOnly svc t step T₀).acceptProb step ψ Tc (univ.filter fun y=>g y.1 y.2):=by
 unfold MeasuredPrefix.acceptProb measureProb
 rw [MeasuredPrefix.g8,MeasuredPrefix.g8,Finset.sum_filter,
  Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type]
 refine Finset.sum_congr rfl fun b _=>?_
 simp only [WithLp.ofLp_toLp,
  bni sel idx hsel hidx a0 svc aa K ab t step step' T₀ Tc H af htag ag ψ a b]
 exact af5 (gd a0) eM (IP a0) (fun x=>g b x=true) _
theorem af1 (ah:Q→OracleComp (fun _:ι=>E) A)
 (K:ℕ) (ai: ∀q,(ah q).IsQueryBounded K) (t:Tag)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (T₀:X₁⊕X₂→D)
 {B:Type} [Fintype B] (a:QAttack X₁ X₂ V W Q A B):
 (mo sel idx hsel hidx a0 ah K ai t step T₀ a).readCount=
  a.count t.kind+K*a.count .d:=by
 induction a with
 |start=>rfl
 |gate p g aa=>exact aa
 |query p ab ak g aa=>
  have ag:ab.kind≠ .d:=by cases ab<;>simp [Tag.kind]
  by_cases h:ab=t
  ·subst h
   simp [mo,QAttack.count,MeasuredPrefix.readCount,aa,ag]
   omega
  ·have af:ab.kind≠t.kind:=by cases t<;>cases ab<;>simp_all [Tag.kind]
   simp [mo,QAttack.count,MeasuredPrefix.readCount,aa,h,af,ag]
 |measure p al aa=>exact aa
 |classical p aj aa=>
  have af:t.kind≠ .d:=by cases t<;>simp [Tag.kind]
  simp [mo,QAttack.count,MeasuredPrefix.readCount,aa,af]
  ring
end
section
variable {Vp Wp:Type} [Fintype Vp] [Fintype Wp] [DecidableEq Vp] [DecidableEq Wp]
 {W Ω:Type} [Fintype W] [Fintype Ω]
 (e:(FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowReg×W)×Ω)→FS.qRowIn×Vp×Wp)
 (pr:FS.qRowIn×Vp×Wp→(FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowReg×W)×Ω)) (hpe: ∀x,pr (e x)=x)
 (rowGad: ∀{B:Type} [Fintype B],MeasuredPrefix FS.qRowIn FS.qRowVal Vp Wp B→(B→Bool)→
  MeasuredPrefix FS.qRowIn FS.qRowVal Vp Wp B)
 (svc:Service FS.qJIn FS.qRIn (JointReply FS.Sd CS.R⊕FS.Sd) (Ciphertext FS.CT FS.Salt) (Option FS.Sd))
 (Tc:FS.qJIn⊕FS.qRIn→JointReply FS.Sd CS.R⊕FS.Sd)
noncomputable def uy :
 {B : Type} → [Fintype B] → SAttackC FS CS.R W B → MeasuredPrefix FS.qRowIn FS.qRowVal Vp Wp B
 | _, _, .start => .start
 | _, _, .gate (instB := _) p g =>
  .localGate (uy p) fun b => FT e pr hpe (blockDiag fun _ : Ω => g b)
 | _, _, .query (instB := _) p t ab g =>
  .localGate (.measure (uy p) fun _ y => tagOf (pr y).1)
   (fun aa => FT e pr hpe ((blockDiag fun _ : Ω => g aa.1).comp
    (if ab aa.1 && decide (aa.2 = t) then
     (valueOracle foStep Tc).toLinearIsometry else LinearIsometry.id)))
 | _, _, .measure (instB := _) (instM := _) (decM := _) p ag =>
  .measure (uy p) fun b y => ag b ((pr y).1, (pr y).2.1, (pr y).2.2.1)
 | _, _, .classical (instB := _) p af =>
  .service (uy p) (fun b => pure (OracleComp.evalPure Tc (svc.run (af b)))) 0
   (fun _ => .pure _ _)
 | _, _, .row (instB := _) p ab => rowGad (uy p) ab
variable {step':FS.qRowVal→(EuclideanSpace ℂ Vp≃ₗᵢ[ℂ] EuclideanSpace ℂ Vp)}
omit [DecidableEq Vp] [DecidableEq Wp] in
theorem bmS {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (c:Bool)
 (f:E→ₗᵢ[ℂ] E) (ψ:E):
 (if c then f else LinearIsometry.id) ψ=if c then f ψ else ψ:=by
 cases c<;>rfl
theorem bnh (U:(FS.qRowIn→FS.qRowVal)→FS.qRowTable) (H:FS.qRowIn→FS.qRowVal)
 (af:Bool→ValueState FS.qRowIn Vp Wp→ValueState FS.qRowIn Vp Wp)
 (aj: ∀{B:Type} [Fintype B] (p:MeasuredPrefix FS.qRowIn FS.qRowVal Vp Wp B) (ab:B→Bool)
  (ag:ValueState FS.qRowIn Vp Wp) (b:B),
  (rowGad p ab).state step' ag H b=af (ab b) (p.state step' ag H b))
 (ai: ∀(c:Bool) (φ:ValueState (FS.qJIn⊕FS.qRIn) (FS.qVC CS.R) ((FS.qRowReg×W)×Ω)),
  af c (dP e pr φ)=dP e pr
   ((if c then blockDiag (fun _:Ω=>FS.qRowOracle (U H)) else LinearIsometry.id) φ))
 (ψ:ValueState (FS.qJIn⊕FS.qRIn) (FS.qVC CS.R) ((FS.qRowReg×W)×Ω)) {B:Type} [Fintype B]
 (a:SAttackC FS CS.R W B):
 ∀b,(uy e pr hpe rowGad svc Tc a).state step' (dP e pr ψ) H b=
  dP e pr (((a.lift Ω fun _=>U H).toPrefix svc).state foStep ψ Tc b):=by
 induction a with
 |start=>intro b;rfl
 |gate p g aa=>
  intro b
  simp only [uy,SAttackC.lift,QAttack.toPrefix,MeasuredPrefix.state]
  rw [aa b,FU]
 |query p t ab g aa=>
  rintro ⟨b,al⟩
  simp only [uy,SAttackC.lift,QAttack.toPrefix,MeasuredPrefix.state]
  rw [aa b,IQ e pr (fun x=>tagOf x.1=al),FU,
   LinearIsometry.coe_comp,Function.comp_apply,bmS]
  rfl
 |measure p ak aa=>
  rintro ⟨b,m⟩
  simp only [uy,SAttackC.lift,QAttack.toPrefix,MeasuredPrefix.state]
  rw [aa b,IQ e pr (fun x=>ak b (x.1,x.2.1,x.2.2.1)=m)]
 |classical p ah aa=>
  rintro ⟨b,r⟩
  simp only [uy,SAttackC.lift,QAttack.toPrefix,MeasuredPrefix.state,
   OracleComp.evalPure_pure]
  rw [aa b]
  by_cases h:OracleComp.evalPure Tc (svc.run (ah b))=r<;>simp [h,afQ]
 |row p ab aa=>
  intro b
  simp only [uy,SAttackC.lift,QAttack.toPrefix,MeasuredPrefix.state]
  rw [aj,aa b,ai]
theorem afM (U:(FS.qRowIn→FS.qRowVal)→FS.qRowTable) (H:FS.qRowIn→FS.qRowVal)
 (aa:Bool→ValueState FS.qRowIn Vp Wp→ValueState FS.qRowIn Vp Wp)
 (ah: ∀{B:Type} [Fintype B] (p:MeasuredPrefix FS.qRowIn FS.qRowVal Vp Wp B) (ab:B→Bool)
  (af:ValueState FS.qRowIn Vp Wp) (b:B),
  (rowGad p ab).state step' af H b=aa (ab b) (p.state step' af H b))
 (ag: ∀(c:Bool) (φ:ValueState (FS.qJIn⊕FS.qRIn) (FS.qVC CS.R) ((FS.qRowReg×W)×Ω)),
  aa c (dP e pr φ)=dP e pr
   ((if c then blockDiag (fun _:Ω=>FS.qRowOracle (U H)) else LinearIsometry.id) φ))
 (ψ:ValueState (FS.qJIn⊕FS.qRIn) (FS.qVC CS.R) ((FS.qRowReg×W)×Ω)) {B:Type} [Fintype B]
 (a:SAttackC FS CS.R W B) (g:B→(FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowReg×W)×Ω)→Bool):
 (uy e pr hpe rowGad svc Tc a).acceptProb step' (dP e pr ψ) H
  (univ.filter fun y=>g y.1 (pr y.2))=
  ((a.lift Ω fun _=>U H).toPrefix svc).acceptProb foStep ψ Tc
   (univ.filter fun y=>g y.1 y.2):=by
 unfold MeasuredPrefix.acceptProb measureProb
 rw [MeasuredPrefix.g8,MeasuredPrefix.g8,Finset.sum_filter,
  Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type]
 refine Finset.sum_congr rfl fun b _=>?_
 simp only [WithLp.ofLp_toLp,bnh e pr hpe rowGad svc Tc U H aa ah ag ψ a b]
 exact af5 e pr hpe (fun x=>g b x=true) _
theorem af0 (k:ℕ)
 (af: ∀{B:Type} [Fintype B] (p:MeasuredPrefix FS.qRowIn FS.qRowVal Vp Wp B) (ab:B→Bool),
  (rowGad p ab).readCount=p.readCount+k) {B:Type} [Fintype B] (a:SAttackC FS CS.R W B):
 (uy e pr hpe rowGad svc Tc a).readCount=k*a.rowCount:=by
 induction a with
 |start=>rfl
 |gate p g aa=>exact aa
 |query p t ab g aa=>exact aa
 |measure p ah aa=>exact aa
 |classical p ag aa=>exact aa
 |row p ab aa=>
  simp only [uy,SAttackC.rowCount]
  rw [af,aa]
  ring
end
section
variable {ι D V W:Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype W]
theorem IL (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (ψ:ValueState ι V W) (H:ι→D) {B:Type} [Fintype B] (p:MeasuredPrefix ι D V W B)
 (g:B→ι×V×W→Bool):
 p.acceptProb step ψ H (univ.filter fun y=>g y.1 y.2)=
  ∑b,∑y,if g b y then‖(p.state step ψ H b).ofLp y‖ ^2 else 0:=by
 unfold MeasuredPrefix.acceptProb measureProb
 rw [MeasuredPrefix.g8,Finset.sum_filter,Fintype.sum_prod_type]
theorem afL (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (ψ:ValueState ι V W) (H:ι→D) {B:Type} [Fintype B] (p:MeasuredPrefix ι D V W B)
 (aa:OracleComp (fun _:ι=>D) Bool) (K:ℕ) (ab:aa.IsQueryBounded K)
 (g:B→ι×V×W→Bool):
 (MeasuredPrefix.service p (fun _=>aa) K fun _=>ab).acceptProb step ψ H
  (univ.filter fun y=>y.1.2&&g y.1.1 y.2)=
  (if OracleComp.evalPure H aa=true then 1 else 0)*
   p.acceptProb step ψ H (univ.filter fun y=>g y.1 y.2):=by
 rw [IL step ψ H (MeasuredPrefix.service p (fun _=>aa) K fun _=>ab)
  (fun b y=>b.2&&g b.1 y),IL step ψ H p g,Fintype.sum_prod_type]
 simp only [Fintype.sum_bool,Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte,
  Finset.sum_const_zero,add_zero]
 by_cases h:OracleComp.evalPure H aa=true
 ·simp only [MeasuredPrefix.state,h,↓reduceIte,one_mul]
 ·have af:OracleComp.evalPure H aa=false:=by simpa using h
  simp only [MeasuredPrefix.state,af,Bool.true_eq_false,↓reduceIte,h,zero_mul]
  simp
end
theorem bmH {ι κ:Type} {spec:ι→Type} {ab:κ→Type} {α:Type}
 (h:(q:ι)→OracleComp ab (spec q)) (H:(k:κ)→ab k)
 (aa:OracleComp spec α):
 OracleComp.evalPure H (OracleComp.interpret h aa)=
  OracleComp.evalPure (fun q=>OracleComp.evalPure H (h q)) aa:=by
 induction aa with
 |pure a=>rfl
 |liftBind q cont af=>
  show OracleComp.evalPure H (OracleComp.interpret h (OracleComp.query q>>=cont))=
   OracleComp.evalPure _ (OracleComp.query q>>=cont)
  rw [OracleComp.interpret_bind,OracleComp.interpret_query,OracleComp.evalPure_bind,
   OracleComp.evalPure_bind,OracleComp.evalPure_query,af]
def BZ {X ι E D:Type} (sel:X→Option ι) (conv:ι→E→D) (T₀:X→D) (q:X):
 OracleComp (fun _:ι=>E) D:=
 match sel q with
 |some i=>conv i<$>OracleComp.query i
 |none=>pure (T₀ q)
theorem bnj {X ι E D:Type} (sel:X→Option ι) (conv:ι→E→D) (T₀:X→D)
 (q:X):(BZ sel conv T₀ q).IsQueryBounded 1:=by
 unfold BZ
 split
 ·exact isQueryBounded_map _ (OracleComp.IsCostBounded.query _)
 ·exact OracleComp.IsCostBounded.pure _ _
theorem bmI {X ι E D:Type} (sel:X→Option ι) (conv:ι→E→D) (T₀:X→D)
 (H:ι→E) (q:X):
 OracleComp.evalPure H (BZ sel conv T₀ q)=
  match sel q with
  |some i=>conv i (H i)
  |none=>T₀ q:=by
 unfold BZ
 split<;>simp
theorem afU {X ι E D A:Type} (sel:X→Option ι) (conv:ι→E→D)
 (T₀:X→D) {aa:OracleComp (fun _:X=>D) A} {n:ℕ} (h:aa.IsQueryBounded n):
 (OracleComp.interpret (BZ sel conv T₀) aa).IsQueryBounded n:=
 OracleComp.IsCostBounded.interpret (fun q=>bnj sel conv T₀ q) h
theorem bmK {ι:Type} {spec:ι→Type} {α γ:Type}
 (f:α→γ→OracleComp spec α) (ab: ∀a x,(f a x).IsQueryBounded 1) (l:List γ):
 ∀aa,(l.foldlM f aa).IsQueryBounded l.length:=by
 induction l with
 |nil=>intro aa;exact OracleComp.IsCostBounded.pure _ _
 |cons x ag af=>
  intro aa
  rw [List.foldlM_cons,List.length_cons,Nat.add_comm]
  exact (ab aa x).bind fun a=>af a
theorem bmL {γ:Type} (p:γ→Bool) (l:List γ):
 ∀b,l.foldl (fun aa i=>aa&&p i) b=(b&&l.all p):=by
 induction l with
 |nil=>intro b;simp
 |cons x af ab=>intro b;rw [List.foldl_cons,ab,List.all_cons,Bool.and_assoc]
def DM (s:FS.Sd) (M:Mat FS.P.n):OracleComp (fun _:FS.qRowIn=>FS.qRowVal) Bool:=
 (List.finRange FS.P.n).foldlM
  (fun aa i=>(fun y=>aa&&decide (y=M i))<$>OracleComp.query (s,i)) true
theorem afP (s:FS.Sd) (M:Mat FS.P.n):(DM s M).IsQueryBounded FS.P.n:=by
 have h:=bmK (spec:=fun _:FS.qRowIn=>FS.qRowVal)
  (fun aa i=>(fun y=>aa&&decide (y=M i))<$>OracleComp.query (s,i))
  (fun _ _=>isQueryBounded_map _ (OracleComp.IsCostBounded.query _)) (List.finRange FS.P.n) true
 rwa [List.length_finRange] at h
open Classical in
theorem afR (s:FS.Sd) (M:Mat FS.P.n) (H:FS.qRowTable):
 OracleComp.evalPure H (DM s M)=decide (∀i,H (s,i)=M i):=by
 unfold DM
 rw [OracleComp.evalPure_foldlM]
 simp only [OracleComp.evalPure_map,OracleComp.evalPure_query]
 refine (bmL _ _ true).trans ?_
 rw [Bool.true_and]
 by_cases h: ∀i,H (s,i)=M i
 ·rw [decide_eq_true h,List.all_eq_true]
  intro i _
  exact decide_eq_true (h i)
 ·rw [decide_eq_false h,Bool.eq_false_iff]
  intro aa
  rw [List.all_eq_true] at aa
  exact h fun i=>of_decide_eq_true (aa i (List.mem_finRange i))
theorem NC {Seed X κ:Type} [Fintype Seed] [Fintype X] [Fintype κ] (ab:PMF Seed)
    (aa:Seed→X) (ν:X→ℝ) (c:κ→ℝ) (f:κ→X→ℝ)
    (h: ∀k,fe ab aa ν (f k)):
    fe ab aa ν fun x=> ∑k,c k*f k x:=by
  unfold fe at h⊢
  calc∑s,(ab s).toReal* ∑k,c k*f k (aa s)
      = ∑k,c k* ∑s,(ab s).toReal*f k (aa s):=by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring
    _= ∑k,c k* ∑x,ν x*f k x:=Finset.sum_congr rfl fun k _=>by rw [h k]
    _= ∑x,ν x* ∑k,c k*f k x:=by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring
theorem DO {Seed X:Type} [Fintype Seed] [Fintype X] {ab:PMF Seed}
 {aa:Seed→X} {ν:X→ℝ} {f g:X→ℝ} (af: ∀x,f x=g x)
 (h:fe ab aa ν g):fe ab aa ν f:=by
 have:f=g:=funext af
 rwa [this]
theorem NB {ι D:Type} [Fintype ι] [DecidableEq ι] {q:ℕ}
 (f:(ι→D)→ℝ) (V W:Type) [Fintype V] [Fintype W]
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (ψ:ValueState ι V W)
 (ag: ‖ψ‖ =1) {B:Type} [Fintype B] (p:MeasuredPrefix ι D V W B) (af:p.readCount≤q)
 (aa:Finset (B×(ι×V×W))) (ab: ∀H,f H=p.acceptProb step ψ H aa):
 wE q f:=
 ⟨V,W,inferInstance,inferInstance,step,ψ,ag,B,inferInstance,p,af,aa,ab⟩
def vY {X ι E D:Type} (sel:X→Option ι) (conv:ι→E→D) (T₀:X→D) (H:ι→E)
 (q:X):D:=
 match sel q with
 |some i=>conv i (H i)
 |none=>T₀ q
section
variable {X₁ X₂ V Q A D E ι Ch:Type} [Fintype X₁] [Fintype X₂] [Fintype V]
 [Fintype A] [DecidableEq A] [Fintype ι]
 [DecidableEq X₁] [DecidableEq X₂] [DecidableEq V] [DecidableEq ι]
 (sel:X₁⊕X₂→Option ι) (idx:ι→X₁⊕X₂) (hsel: ∀i,sel (idx i)=some i)
 (hidx: ∀x i,sel x=some i→idx i=x) (a0:ι) (conv:ι→E→D) (T₀:X₁⊕X₂→D)
 (t:Tag) (hselt: ∀q,tagOf q≠t→sel q=none) (htag: ∀q,sel q=none→tagOf q≠t)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (step':E→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (hstep: ∀i e,step (conv i e)=step' e)
include hsel hidx a0 hselt htag hstep in
theorem afN (Adv:QAdversary X₁ X₂ V Q A Ch) [DecidableEq Adv.W]
 (svc:Service X₁ X₂ D Q A) (aa:Ch) (H:ι→E):
 Adv.acceptProb step svc (vY sel conv T₀ H) aa=
  (mo sel idx hsel hidx a0
   (fun q=>OracleComp.interpret (BZ sel conv T₀) (svc.run q)) 2
   (fun q=>afU sel conv T₀ (svc.budget q)) t step T₀
   (Adv.prog aa)).acceptProb step' (dP (gd a0) eM (Adv.init aa)) H
   (univ.filter fun y=>Adv.guess aa y.1 (eM y.2)):=by
 have af: ∀i,step (vY sel conv T₀ H (idx i))=step' (H i):=fun i=>by
  simp only [vY,hsel,hstep]
 have ag: ∀q,OracleComp.evalPure H (OracleComp.interpret (BZ sel conv T₀) (svc.run q))=
  OracleComp.evalPure (vY sel conv T₀ H) (svc.run q):=fun q=>by
  rw [bmH]
  congr 1
  funext ah
  rw [bmI]
  rfl
 rw [bmz sel idx hsel hidx a0 svc _ 2 _ t step step' T₀ (vY sel conv T₀ H) H
  af htag ag (Adv.init aa) (Adv.prog aa) (Adv.guess aa)]
 unfold QAdversary.acceptProb
 change MeasuredPrefix.acceptProb step (Adv.init aa) ((Adv.prog aa).toPrefix svc)
  (vY sel conv T₀ H) (univ.filter fun ab=>Adv.guess aa ab.1 ab.2)=_
 rw [IL,IL]
 refine Finset.sum_congr rfl fun b _=>?_
 rw [QAttack.Bm _ svc t step (vY sel conv T₀ H) T₀ (fun q hq=>by
  simp only [vY,hselt q hq]) (Adv.init aa) (Adv.prog aa) b]
theorem afW (Adv:QAdversary X₁ X₂ V Q A Ch) [DecidableEq Adv.W] (aa:Ch):
 ‖dP (gd a0) eM (Adv.init aa)‖ =1:=by
 refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
 rw [UL (gd a0) eM (IP a0),Adv.norm_init]
include hsel hidx a0 hselt htag hstep in
theorem bm4 (Adv:QAdversary X₁ X₂ V Q A Ch) [DecidableEq Adv.W]
 (svc:Service X₁ X₂ D Q A) (aa:Ch) (q:ℕ)
 (hq:(Adv.prog aa).count t.kind+2*(Adv.prog aa).count .d≤q):
 wE q fun H=>Adv.acceptProb step svc (vY sel conv T₀ H) aa:=
 NB _ V ((X₁⊕X₂)×Adv.W) step' _
  (afW a0 Adv aa) _
  (by rw [af1];exact hq) _
  (afN sel idx hsel hidx a0 conv T₀ t hselt htag step step' hstep Adv svc aa)
include hsel hidx a0 hselt htag hstep in
theorem bm5 (Adv:QAdversary X₁ X₂ V Q A Ch) [DecidableEq Adv.W]
 (svc:Service X₁ X₂ D Q A) (aa:Ch) (ab:OracleComp (fun _:ι=>E) Bool) (K:ℕ)
 (af:ab.IsQueryBounded K) (q:ℕ)
 (hq:(Adv.prog aa).count t.kind+2*(Adv.prog aa).count .d+K≤q):
 wE q fun H=>(if OracleComp.evalPure H ab=true then 1 else 0)*
  Adv.acceptProb step svc (vY sel conv T₀ H) aa:=by
 refine NB _ V ((X₁⊕X₂)×Adv.W) step' _ (afW a0 Adv aa)
  (MeasuredPrefix.service (mo sel idx hsel hidx a0
   (fun q=>OracleComp.interpret (BZ sel conv T₀) (svc.run q)) 2
   (fun q=>afU sel conv T₀ (svc.budget q)) t step T₀ (Adv.prog aa))
   (fun _=>ab) K fun _=>af) ?_
  (univ.filter fun y=>y.1.2&&Adv.guess aa y.1.1 (eM y.2)) fun H=>?_
 ·simp only [MeasuredPrefix.readCount]
  rw [af1]
  exact hq
 ·rw [afL step' _ H _ ab K af (fun b y=>Adv.guess aa b (eM y)),
  ←afN sel idx hsel hidx a0 conv T₀ t hselt htag step step' hstep Adv svc aa]
end
noncomputable instance instDecEqQV:DecidableEq (FS.qVC CS.R):=Classical.decEq _
section
variable {W:Type} [Fintype W] [DecidableEq W]
def eK (p:(FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowReg×W)×Unit)):
 FS.qRowIn×FS.qRowVal×((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×(W×Unit)):=
 (p.2.2.1.1.1,p.2.2.1.1.2,(p.1,p.2.1,(p.2.2.1.2,p.2.2.2)))
def gP (y:FS.qRowIn×FS.qRowVal×((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×(W×Unit))):
 (FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowReg×W)×Unit):=
 (y.2.2.1,y.2.2.2.1,(((y.1,y.2.1),y.2.2.2.2.1),y.2.2.2.2.2))
theorem IN (p:(FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowReg×W)×Unit)):gP (eK p)=p:=rfl
theorem bmG (y:FS.qRowIn×FS.qRowVal×((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×(W×Unit))):eK (gP y)=y:=rfl
noncomputable def IR {B:Type} [Fintype B]
 (p:MeasuredPrefix FS.qRowIn FS.qRowVal FS.qRowVal ((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×(W×Unit)) B) (aa:B→Bool):
 MeasuredPrefix FS.qRowIn FS.qRowVal FS.qRowVal ((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×(W×Unit)) B:=
 .coherent p aa fun _=>LinearIsometry.id
theorem UP {ι V W' Ω:Type} (ω:Ω) (ψ:ValueState ι V (W'×Ω)) (a:ι) (v:V)
 (w:W'):(slice ω ψ).ofLp (a,v,w)=ψ.ofLp (a,v,(w,ω)):=rfl
theorem bmO (H:FS.qRowTable) (c:Bool) (φ:ValueState (FS.qJIn⊕FS.qRIn) (FS.qVC CS.R) ((FS.qRowReg×W)×Unit)):
 (if c then valueOracle addStep H (dP eK gP φ) else dP eK gP φ)=
  dP eK gP ((if c then blockDiag (fun _:Unit=>FS.qRowOracle H) else LinearIsometry.id) φ):=by
 cases c
 ·rfl
 ·ext ⟨r,y,x,v,w,u⟩
  simp only [↓reduceIte,valueOracle_apply,addStep_apply,BX,bmG]
  rfl
theorem bmB (A:(SQAdversaryC FS CS.R)) [DecidableEq A.W]
 (svc:Service FS.qJIn FS.qRIn (JointReply FS.Sd CS.R⊕FS.Sd) (Ciphertext FS.CT FS.Salt) (Option FS.Sd))
 (T:FS.qJIn⊕FS.qRIn→JointReply FS.Sd CS.R⊕FS.Sd) (aa:FS.qSChal) (H:FS.qRowTable):
 (A.withRow H).acceptProb foStep svc T aa=
  (uy eK gP IN (fun p ab=>IR p ab) svc T (A.prog aa)).acceptProb addStep
   (dP eK gP (spread (PMF.pure ()) (A.init aa))) H
   (univ.filter fun y=>A.guess aa y.1 ((gP y.2).1,(gP y.2).2.1,(gP y.2).2.2.1)):=by
 rw [afM eK gP IN (fun p ab=>IR p ab) svc T id H
  (fun c ψ=>if c then valueOracle addStep H ψ else ψ) (fun p ab af b=>rfl)
  (fun c φ=>bmO H c φ) (spread (PMF.pure ()) (A.init aa)) (A.prog aa)
  (fun b x=>A.guess aa b (x.1,x.2.1,x.2.2.1))]
 unfold QAdversary.acceptProb
 rfl
theorem bmT (A:(SQAdversaryC FS CS.R)) [DecidableEq A.W] (aa:FS.qSChal):
 ‖dP eK gP (spread (PMF.pure ()) (A.init aa))‖ =1:=by
 refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
 rw [UL eK gP IN,norm_spread,A.norm_init]
theorem bm3 (A:(SQAdversaryC FS CS.R)) [DecidableEq A.W]
 (svc:Service FS.qJIn FS.qRIn (JointReply FS.Sd CS.R⊕FS.Sd) (Ciphertext FS.CT FS.Salt) (Option FS.Sd))
 (T:FS.qJIn⊕FS.qRIn→JointReply FS.Sd CS.R⊕FS.Sd) (aa:FS.qSChal) (s:FS.Sd) (M:Mat FS.P.n) (qRow:ℕ)
 (hq:(A.prog aa).rowCount≤qRow):
 wE (qRow+FS.P.n) fun H=>
  (if OracleComp.evalPure H (DM s M)=true then 1 else 0)*
   (A.withRow H).acceptProb foStep svc T aa:=by
 refine NB _ FS.qRowVal ((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×(A.W×Unit)) addStep _
  (bmT A aa)
  (MeasuredPrefix.service (uy eK gP IN (fun p ab=>IR p ab) svc T (A.prog aa))
   (fun _=>DM s M) FS.P.n fun _=>afP s M) ?_
  (univ.filter fun y=>y.1.2&&
   A.guess aa y.1.1 ((gP y.2).1,(gP y.2).2.1,(gP y.2).2.2.1)) fun H=>?_
 ·simp only [MeasuredPrefix.readCount]
  rw [af0 eK gP IN (fun p ab=>IR p ab) svc T 1 (fun p ab=>by simp only [IR,MeasuredPrefix.readCount]),
   one_mul]
  omega
 ·rw [afL addStep _ H _ (DM s M) FS.P.n (afP s M)
  (fun b y=>A.guess aa b ((gP y).1,(gP y).2.1,(gP y).2.2.1)),
  bmB]
end
theorem UQ (T:Type) [Fintype T] [Nonempty T]:
 Gamgee.HQCRelation.unif T=Probability.PMF.uniformOfFintype T:=by
 ext a
 simp [Gamgee.HQCRelation.unif,PMF.ofFintype_apply,Probability.PMF.uniformOfFintype_apply]
theorem afO {X Y Z β:Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z]
 [Nonempty Y] [Nonempty Z] (f:(X→Y)→(X→Z)→PMF β):
 ((Probability.PMF.uniformOfFintype (X→Y)).bind fun C=>(Probability.PMF.uniformOfFintype (X→Z)).bind fun K=>
  f C K)=
  (Probability.PMF.uniformOfFintype (X→Z×Y)).bind fun G=>f (fun y=>(G y).2) (fun y=>(G y).1):=by
 let aa:(X→Z×Y)≃(X→Y)×(X→Z):=
  {toFun:=fun G=>(fun y=>(G y).2,fun y=>(G y).1)
   invFun:=fun p y=>(p.2 y,p.1 y)
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl}
 have ab:(Probability.PMF.uniformOfFintype (X→Z×Y)).bind (fun G=>f (fun y=>(G y).2)
  (fun y=>(G y).1))=((Probability.PMF.uniformOfFintype (X→Z×Y)).map aa).bind
   fun p=>f p.1 p.2:=by
  rw [PMF.bind_map];rfl
 rw [ab,Cslib.Probability.PMF.uniformOfFintype_map_equiv,
  ←Cslib.Probability.PMF.uniformOfFintype_prod]
 simp only [PMF.bind_bind,PMF.bind_map]
 rfl
theorem afX {X₁ X₂ V Q aa Ch D:Type} [Fintype X₁] [Fintype X₂] [Fintype V] [Fintype aa]
 [DecidableEq aa] (Adv:QAdversary X₁ X₂ V Q aa Ch)
 (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)) (svc:Service X₁ X₂ D Q aa)
 (T:X₁⊕X₂→D) (ab:Ch):
 (Adv.output step svc T ab true).toReal=Adv.acceptProb step svc T ab:=
 CV _ (Adv.wD step svc T ab) (Adv.wC step svc T ab)
section
variable (CS) (α:FS.S) (e:FS.S≃ReedMuller.code FS.G.m FS.G.mult)
 (hek:FS.PKs→FS.Sd) (A:(SQAdversaryC FS CS.R))
def mn {R:Type} (G:FS.qJIn→FS.Sd×R) (y:FS.qJIn):JointReply FS.Sd R:=⟨(G y).1,(G y).2⟩
noncomputable def dR (x:FS.KeyMat) (F:FS.qRowTable):FS.PK×FS.SK:=
 Gamgee.FO.kgsMS (P:=FS.P) ((x.1.1,x.1.2),Matrix.of fun i j=>F (x.1.1,i) j)
noncomputable def gx (aa:FS.PK×FS.SK) (m:FS.Msg) (s:FS.Salt):FS.qJIn:=
 (FS.kemC CS α e hek).toScheme.jointInput aa.1 m s
noncomputable def uY (aa:FS.PK×FS.SK) (m:FS.Msg) (s:FS.Salt) (θ:CS.R):Ciphertext FS.CT FS.Salt:=
 ⟨(FS.kemC CS α e hek).toScheme.pke.encDet aa.1 m θ,s⟩
noncomputable def UI (x:FS.KeyMat) (aa:FS.PK×FS.SK) (ab:Ciphertext FS.CT FS.Salt) (ag:FS.Sd)
 (af:FS.qJIn→JointReply FS.Sd CS.R) (J:FS.qRIn→FS.Sd) (F:FS.qRowTable):ℝ:=
 (A.withRow F).acceptProb foStep
  ((FS.kemC CS α e hek).qService aa.1 aa.2 x.2 ab) (combine af J)
  ⟨(aa.1.1,aa.1.2.2),ab,ag⟩
noncomputable def IK (x:FS.KeyMat) (b:Bool) (aa:FS.qJIn→JointReply FS.Sd CS.R) (J:FS.qRIn→FS.Sd)
 (F:FS.qRowTable) (m:FS.Msg) (s:FS.Salt) (k:FS.Sd):ℝ:=
 UI CS α e hek A x (dR x F)
  (uY CS α e hek (dR x F) m s (aa (gx CS α e hek (dR x F) m s)).coins)
  (if b then k else (aa (gx CS α e hek (dR x F) m s)).key) aa J F
noncomputable def BY (x:FS.KeyMat) (b:Bool) (af:FS.qJIn→JointReply FS.Sd CS.R) (J:FS.qRIn→FS.Sd)
 (F:FS.qRowTable):PMF Bool:=
 let S:=FS.kemC CS α e hek
 let aa:=Gamgee.FO.kgsMS (P:=FS.P) ((x.1.1,x.1.2),Matrix.of fun i j=>F (x.1.1,i) j)
 (ProbComp.eval S.sampleMsg).bind fun ag=>
 (ProbComp.eval S.sampleSalt).bind fun ah=>
 (ProbComp.eval S.toScheme.sampleKey).bind fun ai=>
  let r:=af (S.toScheme.jointInput aa.1 ag ah)
  let ab:Ciphertext FS.CT FS.Salt:=⟨S.toScheme.pke.encDet aa.1 ag r.coins,ah⟩
  (A.withRow F).output foStep (S.qService aa.1 aa.2 x.2 ab) (combine af J)
   ⟨(aa.1.1,aa.1.2.2),ab,if b then ai else r.key⟩
theorem afY (τ:PMF ((FS.qTablesC CS.R)×FS.qRowTable)) (x:FS.KeyMat) (b:Bool):
 qSeededRunC FS CS α e hek τ A x b=
  τ.bind fun aa=>BY CS α e hek A x b (gOf aa.1) (jOf aa.1) aa.2:=rfl
noncomputable def af8 (p:FS.Msg×FS.Salt×FS.Sd):ℝ:=
 (ProbComp.eval (FS.kemC CS α e hek).sampleMsg p.1).toReal*
  (ProbComp.eval (FS.kemC CS α e hek).sampleSalt p.2.1).toReal*
  (ProbComp.eval (FS.kemC CS α e hek).toScheme.sampleKey p.2.2).toReal
theorem UN (x:FS.KeyMat) (b:Bool) (aa:FS.qJIn→JointReply FS.Sd CS.R) (J:FS.qRIn→FS.Sd)
 (F:FS.qRowTable):
 (BY CS α e hek A x b aa J F true).toReal=
  ∑p:FS.Msg×FS.Salt×FS.Sd,af8 CS α e hek p*
   IK CS α e hek A x b aa J F p.1 p.2.1 p.2.2:=by
 unfold BY
 simp only [bind_apply_toReal,afX]
 rw [Fintype.sum_prod_type]
 refine Finset.sum_congr rfl fun m _=>?_
 rw [Fintype.sum_prod_type,Finset.mul_sum]
 refine Finset.sum_congr rfl fun s _=>?_
 rw [Finset.mul_sum,Finset.mul_sum]
 refine Finset.sum_congr rfl fun k _=>?_
 simp only [af8,IK,UI,dR,gx,uY]
 ring
theorem afZ (x:FS.KeyMat) (b:Bool):
 qSeededRunC FS CS α e hek (romLawC FS CS α e hek) A x b=
  (Probability.PMF.uniformOfFintype (FS.qJIn→FS.Sd×CS.R)).bind fun G=>
   (Probability.PMF.uniformOfFintype (FS.qRIn→FS.Sd)).bind fun J=>
    (Probability.PMF.uniformOfFintype FS.qRowTable).bind fun F=>
     BY CS α e hek A x b (mn G) J F:=by
 rw [afY]
 unfold romLawC
 simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
 rw [(FS.kemC CS α e hek).zN]
 have af:=FS.IJ CS α e hek
 rw [af.1,af.2]
 simp only [Probability.PMF.pi_uniformOfFintype,UQ]
 have ag: ∀(C:FS.qJIn→CS.R) (aa:FS.qJIn→FS.Sd) (ab:Ciphertext FS.CT FS.Salt→FS.Sd) (J:FS.qRIn→FS.Sd),
  gOf (mkTable C aa ab J)=fun y=>(⟨aa y,C y⟩:JointReply FS.Sd CS.R):=fun _ _ _ _=>rfl
 have ah: ∀(C:FS.qJIn→CS.R) (aa:FS.qJIn→FS.Sd) (ab:Ciphertext FS.CT FS.Salt→FS.Sd) (J:FS.qRIn→FS.Sd),
  jOf (mkTable C aa ab J)=J:=fun _ _ _ _=>rfl
 simp only [ag,ah,PMF.bind_const]
 exact afO (X:=FS.qJIn) (Y:=CS.R) (Z:=FS.Sd) fun C aa=>
  (Probability.PMF.uniformOfFintype (FS.qRIn→FS.Sd)).bind fun J=>(Probability.PMF.uniformOfFintype FS.qRowTable).bind fun F=>
   BY CS α e hek A x b (fun y=>⟨aa y,C y⟩) J F
theorem bm1 {ag ah ai:Type} (aa:OracleSim ag FS.qJIn (FS.Sd×CS.R))
 (ab:OracleSim ah FS.qRIn FS.Sd) (af:OracleSim ai FS.qRowIn FS.qRowVal) (x:FS.KeyMat) (b:Bool):
 qSeededRunC FS CS α e hek (simLawC FS CS aa ab af) A x b=
  aa.dist.bind fun a=>ab.dist.bind fun c=>af.dist.bind fun d=>
   BY CS α e hek A x b (mn (aa.eval a)) (ab.eval c) (af.eval d):=by
 rw [afY]
 unfold simLawC
 simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
 rfl
end
def zx:FS.qJIn⊕FS.qRIn→Option FS.qJIn:=Sum.elim some fun _=>none
def zy:FS.qJIn⊕FS.qRIn→Option FS.qRIn:=Sum.elim (fun _=>none) some
def UJ (_:FS.qJIn) (aa:FS.Sd×CS.R):JointReply FS.Sd CS.R⊕FS.Sd:=Sum.inl ⟨aa.1,aa.2⟩
def UK (_:FS.qRIn) (v:FS.Sd):JointReply FS.Sd CS.R⊕FS.Sd:=Sum.inr v
theorem bm_ (i:FS.qJIn):zx (Sum.inl i)=some i:=rfl
theorem bnc (i:FS.qRIn):zy (Sum.inr i)=some i:=rfl
theorem bm9 (q:FS.qJIn⊕FS.qRIn) (i:FS.qJIn) (h:zx q=some i):Sum.inl i=q:=by
 cases q with
 |inl y=>simp only [zx,Sum.elim_inl,Option.some.injEq] at h;rw [h]
 |inr y=>simp [zx] at h
theorem bnb (q:FS.qJIn⊕FS.qRIn) (i:FS.qRIn) (h:zy q=some i):Sum.inr i=q:=by
 cases q with
 |inl y=>simp [zy] at h
 |inr y=>simp only [zy,Sum.elim_inr,Option.some.injEq] at h;rw [h]
theorem bna (q:FS.qJIn⊕FS.qRIn) (h:tagOf q≠ .g):zx q=none:=by
 cases q with
 |inl y=>exact absurd rfl h
 |inr y=>rfl
theorem bnl (q:FS.qJIn⊕FS.qRIn) (h:zx q=none):tagOf q≠ .g:=by
 cases q with
 |inl y=>simp [zx] at h
 |inr y=>simp [tagOf]
theorem bnd (q:FS.qJIn⊕FS.qRIn) (h:tagOf q≠ .j):zy q=none:=by
 cases q with
 |inl y=>rfl
 |inr y=>exact absurd rfl h
theorem bnm (q:FS.qJIn⊕FS.qRIn) (h:zy q=none):tagOf q≠ .j:=by
 cases q with
 |inl y=>simp [tagOf]
 |inr y=>simp [zy] at h
theorem bmE (G:FS.qJIn→FS.Sd×CS.R) (J:FS.qRIn→FS.Sd):
 combine (mn G) J=vY zx UJ (combine (fun _=>(⟨0,0⟩:JointReply FS.Sd CS.R)) J) G:=
 funext fun q=>by cases q<;>rfl
theorem bmF (aa:FS.qJIn→JointReply FS.Sd CS.R) (J:FS.qRIn→FS.Sd):
 combine aa J=vY zy UK (combine aa fun _=>(0:FS.Sd)) J:=
 funext fun q=>by cases q<;>rfl
def IM (ab:FS.qJIn) (aa:FS.Sd×CS.R):OracleComp (fun _:FS.qJIn=>FS.Sd×CS.R) Bool:=
 (fun d=>decide (d=aa))<$>OracleComp.query ab
theorem bmD (ab:FS.qJIn) (aa:FS.Sd×CS.R):(IM ab aa).IsQueryBounded 1:=
 isQueryBounded_map _ (OracleComp.IsCostBounded.query _)
theorem afS (ab:FS.qJIn) (aa:FS.Sd×CS.R) (G:FS.qJIn→FS.Sd×CS.R):
 OracleComp.evalPure G (IM ab aa)=true↔G ab=aa:=by
 simp only [IM,OracleComp.evalPure_map,OracleComp.evalPure_query]
 exact decide_eq_true_iff
theorem af2 {Seed X κ:Type} [Fintype Seed] [Fintype X] [Fintype κ] (ab:PMF Seed)
 (aa:Seed→X) (ν:X→ℝ) (f:κ→X→ℝ) (h: ∀k,fe ab aa ν (f k)):
 fe ab aa ν fun x=> ∑k,f k x:=
 DO (fun x=>Finset.sum_congr rfl fun k _=>(one_mul (f k x)).symm)
  (NC ab aa ν (fun _=>1) f h)
theorem Nw (A:(SQAdversaryC FS CS.R)) (F:FS.qRowTable) (aa:FS.qSChal) (k:Kind):
 ((A.withRow F).prog aa).count k=(A.prog aa).count k:=
 SAttackC.NG Unit _ k (A.prog aa)
section
variable (CS) (α:FS.S) (e:FS.S≃ReedMuller.code FS.G.m FS.G.mult)
 (hek:FS.PKs→FS.Sd) (A:(SQAdversaryC FS CS.R))
theorem bmw (x:FS.KeyMat) (b:Bool) (G:FS.qJIn→FS.Sd×CS.R) (J:FS.qRIn→FS.Sd) (F:FS.qRowTable)
 (m:FS.Msg) (s:FS.Salt) (k:FS.Sd):
 IK CS α e hek A x b (mn G) J F m s k=
  ∑aa:FS.Sd×CS.R,
   (if OracleComp.evalPure G (IM (gx CS α e hek (dR x F) m s) aa)=true then
    1 else 0)*
   (A.withRow F).acceptProb foStep
    ((FS.kemC CS α e hek).qService (dR x F).1 (dR x F).2 x.2
     (uY CS α e hek (dR x F) m s aa.2))
    (vY zx UJ (combine (fun _=>(⟨0,0⟩:JointReply FS.Sd CS.R)) J) G)
    ⟨((dR x F).1.1,(dR x F).1.2.2),uY CS α e hek (dR x F) m s aa.2,
     if b then k else aa.1⟩:=by
 rw [Finset.sum_eq_single (G (gx CS α e hek (dR x F) m s))]
 ·rw [if_pos ((afS _ _ G).mpr rfl),one_mul,←bmE]
  rfl
 ·intro aa _ ab
  rw [if_neg (fun h=>ab ((afS _ _ G).mp h).symm),zero_mul]
 ·intro h;exact absurd (Finset.mem_univ _) h
theorem bmx (x:FS.KeyMat) (b:Bool) (aa:FS.qJIn→JointReply FS.Sd CS.R) (J:FS.qRIn→FS.Sd)
 (F:FS.qRowTable) (m:FS.Msg) (s:FS.Salt) (k:FS.Sd):
 IK CS α e hek A x b aa J F m s k=
  ∑M:Mat FS.P.n,
   (if OracleComp.evalPure F (DM x.1.1 M)=true then 1 else 0)*
   UI CS α e hek A x (Gamgee.FO.kgsMS (P:=FS.P) ((x.1.1,x.1.2),M))
    (uY CS α e hek (Gamgee.FO.kgsMS (P:=FS.P) ((x.1.1,x.1.2),M)) m s
     (aa (gx CS α e hek (Gamgee.FO.kgsMS (P:=FS.P) ((x.1.1,x.1.2),M)) m s)).coins)
    (if b then k else
     (aa (gx CS α e hek (Gamgee.FO.kgsMS (P:=FS.P) ((x.1.1,x.1.2),M)) m s)).key)
    aa J F:=by
 classical
 rw [Finset.sum_eq_single (Matrix.of fun i j=>F (x.1.1,i) j)]
 ·rw [if_pos (by rw [afR];exact decide_eq_true fun i=>rfl),one_mul]
  rfl
 ·intro M _ hM
  rw [if_neg,zero_mul]
  rw [afR,decide_eq_true_iff]
  intro ab
  exact hM (Matrix.ext fun i j=>by rw [←ab i];rfl)
 ·intro h;exact absurd (Finset.mem_univ _) h
noncomputable def Nz (x:FS.KeyMat) (b:Bool) (G:FS.qJIn→FS.Sd×CS.R) (J:FS.qRIn→FS.Sd)
 (F:FS.qRowTable):ℝ:=
 (BY CS α e hek A x b (mn G) J F true).toReal
theorem bmy (x:FS.KeyMat) (b:Bool) (aa:FS.qJIn→JointReply FS.Sd CS.R) (J:FS.qRIn→FS.Sd)
 (F:FS.qRowTable) (m:FS.Msg) (s:FS.Salt) (k:FS.Sd):
 IK CS α e hek A x b aa J F m s k=
  (A.withRow F).acceptProb foStep
   ((FS.kemC CS α e hek).qService (dR x F).1 (dR x F).2 x.2
    (uY CS α e hek (dR x F) m s
     (aa (gx CS α e hek (dR x F) m s)).coins))
   (vY zy UK (combine aa fun _=>(0:FS.Sd)) J)
   ⟨((dR x F).1.1,(dR x F).1.2.2),
    uY CS α e hek (dR x F) m s
     (aa (gx CS α e hek (dR x F) m s)).coins,
    if b then k else (aa (gx CS α e hek (dR x F) m s)).key⟩:=by
 rw [←bmF]
 rfl
noncomputable def UO:OracleSim Unit Empty Unit:=⟨PMF.pure (),fun _ e=>e.elim⟩
theorem af7 (T:Type) [Fintype T] [Nonempty T] (a:T):
 (Probability.PMF.uniformOfFintype T a).toReal=(Fintype.card T:ℝ)⁻¹ :=by
 rw [Cslib.Probability.PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast]
theorem bm0 (ay aA aq qRow:ℕ) (ao:A.QueryBounded ay aA aq qRow)
 {ag ah ai:Type} [Fintype ag] [Fintype ah] [Fintype ai] (aa:OracleSim ag FS.qJIn (FS.Sd×CS.R))
 (ab:OracleSim ah FS.qRIn FS.Sd) (af:OracleSim ai FS.qRowIn FS.qRowVal)
 (hG:SimPerfect aa (ay+2*aq+1)) (aD:SimPerfect ab (aA+2*aq))
 (aF:SimPerfect af (qRow+FS.P.n)) (x:FS.KeyMat) (b:Bool):
 qSeededRunC FS CS α e hek (romLawC FS CS α e hek) A x b=
  qSeededRunC FS CS α e hek (simLawC FS CS aa ab af) A x b:=by
 classical
 have aH: ∀(J:FS.qRIn→FS.Sd) (F:FS.qRowTable) (_:Empty→Unit),
  fe aa.dist aa.eval (eE FS.qJIn (FS.Sd×CS.R))
   fun G=>Nz CS α e hek A x b G J F:=by
  intro J F _
  refine DO (fun G=>UN CS α e hek A x b (mn G) J F) ?_
  refine NC _ _ _ _ _ fun p=>?_
  refine DO
   (fun G=>bmw CS α e hek A x b G J F p.1 p.2.1 p.2.2) ?_
  refine af2 _ _ _ _ fun aj=>Bo hG ?_
  obtain ⟨aK,-,aB,-⟩:=ao ⟨((dR x F).1.1,(dR x F).1.2.2),
   uY CS α e hek (dR x F) p.1 p.2.1 aj.2,if b then p.2.2 else aj.1⟩
  exact bm5 zx Sum.inl bm_ bm9
   (gx CS α e hek (dR x F) p.1 p.2.1) UJ
   (combine (fun _=>(⟨0,0⟩:JointReply FS.Sd CS.R)) J) Tag.g bna bnl foStep
   (fun ax=>foStep (Sum.inl ⟨ax.1,ax.2⟩)) (fun _ _=>rfl) (A.withRow F) _ _
   (IM _ aj) 1 (bmD _ aj) _
   (by rw [Nw,Nw];simp only [Tag.kind];omega)
 have aI: ∀(G:FS.qJIn→FS.Sd×CS.R) (F:FS.qRowTable) (_:Empty→Unit),
  fe ab.dist ab.eval (eE FS.qRIn FS.Sd)
   fun J=>Nz CS α e hek A x b G J F:=by
  intro G F _
  refine DO (fun J=>UN CS α e hek A x b (mn G) J F) ?_
  refine NC _ _ _ _ _ fun p=>?_
  refine DO
   (fun J=>bmy CS α e hek A x b (mn G) J F p.1 p.2.1 p.2.2) ?_
  refine Bo aD ?_
  obtain ⟨-,aL,aB,-⟩:=ao ⟨((dR x F).1.1,(dR x F).1.2.2),
   uY CS α e hek (dR x F) p.1 p.2.1
    (mn G (gx CS α e hek (dR x F) p.1 p.2.1)).coins,
   if b then p.2.2 else (mn G (gx CS α e hek (dR x F) p.1 p.2.1)).key⟩
  exact bm4 zy Sum.inr bnc bnb
   (⟨x.1.1,x.2,uY CS α e hek (dR x F) p.1 p.2.1 0⟩:FS.qRIn) UK
   (combine (mn G) fun _=>(0:FS.Sd)) Tag.j bnd bnm foStep
   (fun v=>foStep (Sum.inr v)) (fun _ _=>rfl) (A.withRow F) _ _ _
   (by rw [Nw,Nw];simp only [Tag.kind];omega)
 have aJ: ∀(G:FS.qJIn→FS.Sd×CS.R) (J:FS.qRIn→FS.Sd) (_:Empty→Unit),
  fe af.dist af.eval (eE FS.qRowIn FS.qRowVal)
   fun F=>Nz CS α e hek A x b G J F:=by
  intro G J _
  refine DO (fun F=>UN CS α e hek A x b (mn G) J F) ?_
  refine NC _ _ _ _ _ fun p=>?_
  refine DO
   (fun F=>bmx CS α e hek A x b (mn G) J F p.1 p.2.1 p.2.2) ?_
  refine af2 _ _ _ _ fun M=>Bo aF ?_
  exact bm3 A _ _ _ x.1.1 M qRow (ao _).2.2.2
 have aw:=hybrid_four_slices aa ab af UO
  (fun G J F (_:Empty→Unit)=>Nz CS α e hek A x b G J F) aH aI aJ
  (fun _ _ _=>sliceExact_of_isEmpty _ _ _)
 apply pmf_bool_ext
 rw [afZ,bm1]
 simp only [bind_apply_toReal,af7]
 have aE: ∀(T:FS.qRowTable→ℝ) (ak al an:ℝ)
  (Φ:(FS.qJIn→FS.Sd×CS.R)→(FS.qRIn→FS.Sd)→FS.qRowTable→ℝ),
  ∑G:FS.qJIn→FS.Sd×CS.R,ak* ∑J:FS.qRIn→FS.Sd,al* ∑F:FS.qRowTable,an*Φ G J F=
   ∑G:FS.qJIn→FS.Sd×CS.R,∑J:FS.qRIn→FS.Sd,∑F:FS.qRowTable,∑_H:Empty→Unit,
    ak*al*an*1*Φ G J F:=by
  intro _ ak al an Φ
  refine Finset.sum_congr rfl fun G _=>?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _=>?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _=>?_
  rw [Fintype.sum_unique]
  ring
 rw [aE (fun _=>0)]
 simp only [eE,Fintype.card_unique,Nat.cast_one,inv_one] at aw
 have aG: ∀(ar:PMF ag) (au:PMF ah) (av:PMF ai) (Φ:ag→ah→ai→ℝ),
  ∑a,(ar a).toReal* ∑c,(au c).toReal* ∑d,(av d).toReal*Φ a c d=
   ∑a,∑c,∑d,∑u:Unit,(ar a).toReal*(au c).toReal*(av d).toReal*
    (UO.dist u).toReal*Φ a c d:=by
  intro ar au av Φ
  refine Finset.sum_congr rfl fun a _=>?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _=>?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _=>?_
  rw [Fintype.sum_unique]
  simp only [UO,PMF.pure_apply,↓reduceIte,ENNReal.toReal_one,mul_one]
  ring
 rw [aG]
 exact aw.symm
end
section
variable {ι V W Ω:Type} [Fintype ι] [Fintype V] [Fintype W] [Fintype Ω]
theorem FW (U:Ω→ValueState ι V W→ₗᵢ[ℂ] ValueState ι V W) (ω:Ω)
 (X:ValueState ι V (W×Ω)):slice ω (blockDiag U X)=U ω (slice ω X):=by
 ext ⟨a,v,w⟩;rfl
theorem af3 {D:Type} (step:D→(EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
 (T:ι→D) (ω:Ω) (X:ValueState ι V (W×Ω)):
 slice ω (valueOracle step T X)=valueOracle step T (slice ω X):=by
 ext ⟨a,v,w⟩;rfl
theorem FX (P:ι×V×(W×Ω)→Prop) (aa:ι×V×W→Prop) [DecidablePred P]
 [DecidablePred aa] (ω:Ω) (hP: ∀a v w,P (a,v,(w,ω))↔aa (a,v,w))
 (X:ValueState ι V (W×Ω)):slice ω (projOutcomes P X)=projOutcomes aa (slice ω X):=by
 ext ⟨a,v,w⟩
 rw [UP,projOutcomes_apply,projOutcomes_apply,UP]
 by_cases h:aa (a,v,w)
 ·rw [if_pos ((hP a v w).mpr h),if_pos h]
 ·rw [if_neg (fun ab=>h ((hP a v w).mp ab)),if_neg h]
theorem af4 (ω:Ω):slice ω (0:ValueState ι V (W×Ω))=0:=by
 ext ⟨a,v,w⟩;rfl
theorem bnf (μ:PMF Ω) (ψ:ValueState ι V W) (ω:Ω):
 slice ω (spread μ ψ)=
  (Real.sqrt (μ ω).toReal:ℂ)•slice () (spread (PMF.pure ()) ψ):=by
 ext ⟨a,v,w⟩
 simp only [UP,spread,PiLp.smul_apply,smul_eq_mul,PMF.pure_apply,↓reduceIte,
  ENNReal.toReal_one,Real.sqrt_one,Complex.ofReal_one,mul_one]
 ring
end
theorem bng {D W Ω:Type} [Fintype W] [Fintype Ω]
 (step:D→(EuclideanSpace ℂ (FS.qVC CS.R)≃ₗᵢ[ℂ] EuclideanSpace ℂ (FS.qVC CS.R)))
 (svc:Service FS.qJIn FS.qRIn D (Ciphertext FS.CT FS.Salt) (Option FS.Sd)) (T:FS.qJIn⊕FS.qRIn→D)
 (U:Ω→FS.qRowTable) (ω:Ω) (c:ℂ) (Ψ:ValueState (FS.qJIn⊕FS.qRIn) (FS.qVC CS.R) ((FS.qRowReg×W)×Ω))
 (Φ:ValueState (FS.qJIn⊕FS.qRIn) (FS.qVC CS.R) ((FS.qRowReg×W)×Unit)) (h:slice ω Ψ=c•slice () Φ)
 {B:Type} [Fintype B] (a:SAttackC FS CS.R W B):
 ∀b,slice ω (((a.lift Ω U).toPrefix svc).state step Ψ T b)=
  c•slice () (((a.lift Unit fun _=>U ω).toPrefix svc).state step Φ T b):=by
 induction a with
 |start=>intro b;exact h
 |gate p g aa=>
  intro b
  simp only [SAttackC.lift,QAttack.toPrefix,MeasuredPrefix.state]
  rw [FW,FW,aa b,map_smul]
 |query p t af g aa=>
  rintro ⟨b,ab⟩
  simp only [SAttackC.lift,QAttack.toPrefix,MeasuredPrefix.state]
  rw [FW,FW]
  split_ifs
  ·rw [af3,af3,
   FX _ (fun x=>tagOf x.1=ab) ω (fun _ _ _=>Iff.rfl),
   FX _ (fun x=>tagOf x.1=ab) () (fun _ _ _=>Iff.rfl),aa b,map_smul,
   map_smul,map_smul]
  ·rw [FX _ (fun x=>tagOf x.1=ab) ω (fun _ _ _=>Iff.rfl),
   FX _ (fun x=>tagOf x.1=ab) () (fun _ _ _=>Iff.rfl),aa b,map_smul,
   map_smul]
 |measure p ah aa=>
  rintro ⟨b,m⟩
  simp only [SAttackC.lift,QAttack.toPrefix,MeasuredPrefix.state]
  rw [FX _ (fun x=>ah b x=m) ω (fun _ _ _=>Iff.rfl),
   FX _ (fun x=>ah b x=m) () (fun _ _ _=>Iff.rfl),aa b,map_smul]
 |classical p ai aa=>
  rintro ⟨b,r⟩
  simp only [SAttackC.lift,QAttack.toPrefix,MeasuredPrefix.state]
  split_ifs
  ·exact aa b
  ·rw [af4,af4,smul_zero]
 |row p af aa=>
  intro b
  simp only [SAttackC.lift,QAttack.toPrefix,MeasuredPrefix.state]
  by_cases ag:af b=true
  ·simp only [ag,↓reduceIte]
   rw [FW,FW,aa b,map_smul]
  ·simp only [ag,Bool.false_eq_true,↓reduceIte,LinearIsometry.id_apply]
   exact aa b
theorem afV {D W af:Type} [Fintype W] [Fintype af]
 (step:D→(EuclideanSpace ℂ (FS.qVC CS.R)≃ₗᵢ[ℂ] EuclideanSpace ℂ (FS.qVC CS.R)))
 (ψ:ValueState (FS.qJIn⊕FS.qRIn) (FS.qVC CS.R) ((FS.qRowReg×W)×af)) (H:FS.qJIn⊕FS.qRIn→D) {B:Type}
 [Fintype B] (p:MeasuredPrefix (FS.qJIn⊕FS.qRIn) D (FS.qVC CS.R) ((FS.qRowReg×W)×af) B)
 (ab:B→(FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×(FS.qRowReg×W)→Bool):
 measureProb (p.outcomeIsometry step H ψ)
  (univ.filter fun aa=>ab aa.1 (aa.2.1,aa.2.2.1,aa.2.2.2.1))=
  ∑b,∑y,if ab b (y.1,y.2.1,y.2.2.1) then‖(p.state step ψ H b).ofLp y‖ ^2 else 0:=
 IL step ψ H p fun b y=>ab b (y.1,y.2.1,y.2.2.1)
theorem bmA {Ch Ω D:Type} [Fintype Ω] (A:(SQAdversaryC FS CS.R)) (μ:PMF Ω)
    (ab:Ch→FS.qSChal) (U:Ch→Ω→FS.qRowTable)
    (step:D→(EuclideanSpace ℂ (FS.qVC CS.R)≃ₗᵢ[ℂ] EuclideanSpace ℂ (FS.qVC CS.R)))
    (svc:Service FS.qJIn FS.qRIn D (Ciphertext FS.CT FS.Salt) (Option FS.Sd)) (T:FS.qJIn⊕FS.qRIn→D) (aa:Ch):
    (A.toQAdv μ ab U).acceptProb step svc T aa=
      ∑ω,(μ ω).toReal*(A.withRow (U aa ω)).acceptProb step svc T (ab aa):=by
  have ag:=fun ω=>bng step svc T (U aa) ω (Real.sqrt (μ ω).toReal:ℂ)
    (spread μ (A.init (ab aa))) (spread (PMF.pure ()) (A.init (ab aa)))
    (bnf μ (A.init (ab aa)) ω) (A.prog (ab aa))
  unfold QAdversary.acceptProb
  show measureProb (MeasuredPrefix.outcomeIsometry step
      (((A.prog (ab aa)).lift Ω (U aa)).toPrefix svc) T (spread μ (A.init (ab aa))))
      (univ.filter fun af:A.Lab×((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowReg×A.W)×Ω))=>
        A.guess (ab aa) af.1 (af.2.1,af.2.2.1,af.2.2.2.1))=
    ∑ω,(μ ω).toReal*measureProb (MeasuredPrefix.outcomeIsometry step
      (((A.prog (ab aa)).lift Unit fun _=>U aa ω).toPrefix svc) T
        (spread (PMF.pure ()) (A.init (ab aa))))
      (univ.filter fun af:A.Lab×((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowReg×A.W)×Unit))=>
        A.guess (ab aa) af.1 (af.2.1,af.2.2.1,af.2.2.2.1))
  rw [afV step _ T _ (A.guess (ab aa))]
  simp only [afV step _ T _ (A.guess (ab aa))]
  calc _= ∑b,∑ω,(μ ω).toReal* ∑q:(FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×(FS.qRowReg×A.W),
        (if A.guess (ab aa) b q then‖(slice () ((((A.prog (ab aa)).lift Unit
          fun _=>U aa ω).toPrefix svc).state step (spread (PMF.pure ()) (A.init (ab aa))) T
            b)).ofLp q‖ ^2 else 0):=by
        refine Finset.sum_congr rfl fun b _=>?_
        rw [sum_split]
        refine Finset.sum_congr rfl fun ω _=>?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _=>?_
        have hq:=congrArg (fun X=>X.ofLp q) (ag ω b)
        simp only [PiLp.smul_apply,smul_eq_mul] at hq
        change (if A.guess (ab aa) b (q.1,q.2.1,q.2.2) then
          ‖(slice ω ((((A.prog (ab aa)).lift Ω (U aa)).toPrefix svc).state step
            (spread μ (A.init (ab aa))) T b)).ofLp q‖ ^2 else 0)=_
        rw [hq,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
          Real.sq_sqrt ENNReal.toReal_nonneg]
        split_ifs<;>simp
    _= ∑ω,(μ ω).toReal* ∑b,∑y:(FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowReg×A.W)×Unit),
        (if A.guess (ab aa) b (y.1,y.2.1,y.2.2.1) then‖((((A.prog (ab aa)).lift Unit
          fun _=>U aa ω).toPrefix svc).state step (spread (PMF.pure ()) (A.init (ab aa))) T
            b).ofLp y‖ ^2 else 0):=by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _=>?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _=>?_
        rw [sum_split (ι:=FS.qJIn⊕FS.qRIn) (V:=(FS.qVC CS.R)) (W:=FS.qRowReg×A.W) (Ω:=Unit),
          Fintype.sum_unique (ι:=Unit)]
        exact congrArg _ (Finset.sum_congr rfl fun q _=>rfl)
section
variable {W:Type} [Fintype W] [DecidableEq W]
noncomputable local instance instDecEqWP:
 DecidableEq ((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowVal×W)×Unit)):=Classical.decEq _
def yw (p:(FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowReg×W)×Unit)):
 FS.qRowIn×FS.qRowVal×((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowVal×W)×Unit)):=
 (p.2.2.1.1.1,0,(p.1,p.2.1,((p.2.2.1.1.2,p.2.2.1.2),p.2.2.2)))
def vX (y:FS.qRowIn×FS.qRowVal×((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowVal×W)×Unit))):
 (FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowReg×W)×Unit):=
 (y.2.2.1,y.2.2.2.1,(((y.1,y.2.2.2.2.1.1),y.2.2.2.2.1.2),y.2.2.2.2.2))
theorem NA (p:(FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowReg×W)×Unit)):vX (yw p)=p:=rfl
def afT (aa:FS.Sd) (M:Mat FS.P.n) (r:FS.qRowIn) (z:FS.qRowVal):FS.qRowVal:=
 if r.1=aa then M r.2 else z
def UM (aa:FS.Sd) (M:Mat FS.P.n):
 FS.qRowIn×FS.qRowVal×((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowVal×W)×Unit))≃
  FS.qRowIn×FS.qRowVal×((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowVal×W)×Unit)) where
 toFun y:=(y.1,-y.2.1,(y.2.2.1,y.2.2.2.1,
  ((y.2.2.2.2.1.1+afT aa M y.1 y.2.1,y.2.2.2.2.1.2),y.2.2.2.2.2)))
 invFun y:=(y.1,-y.2.1,(y.2.2.1,y.2.2.2.1,
  ((y.2.2.2.2.1.1-afT aa M y.1 (-y.2.1),y.2.2.2.2.1.2),y.2.2.2.2.2)))
 left_inv y:=by simp
 right_inv y:=by simp
noncomputable def Nx (aa:FS.Sd) (M:Mat FS.P.n):
 ValueState FS.qRowIn FS.qRowVal ((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowVal×W)×Unit))→ₗᵢ[ℂ]
  ValueState FS.qRowIn FS.qRowVal ((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowVal×W)×Unit)):=
 (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (UM (W:=W) aa M)).toLinearIsometry
theorem bmN (aa:FS.Sd) (M:Mat FS.P.n)
 (X:ValueState FS.qRowIn FS.qRowVal ((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowVal×W)×Unit)))
 (y:FS.qRowIn×FS.qRowVal×((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowVal×W)×Unit))):
 (Nx aa M X).ofLp y=X.ofLp ((UM aa M).symm y):=rfl
noncomputable def FV (ab:FS.Sd) (M:Mat FS.P.n) {B:Type} [Fintype B]
 (p:MeasuredPrefix FS.qRowIn FS.qRowVal FS.qRowVal ((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowVal×W)×Unit)) B)
 (aa:B→Bool):
 MeasuredPrefix FS.qRowIn FS.qRowVal FS.qRowVal ((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowVal×W)×Unit)) B:=
 .coherent (.coherent p aa fun b=>if aa b then Nx ab M else LinearIsometry.id) aa
  fun _=>LinearIsometry.id
theorem bmP (ab : FS.Sd) (M : Mat FS.P.n) (H : FS.qRowTable) (c : Bool)
    (φ : ValueState (FS.qJIn ⊕ FS.qRIn) (FS.qVC CS.R) ((FS.qRowReg × W) × Unit)) :
    (if c then valueOracle addStep H (Nx ab M (valueOracle addStep H (dP yw vX φ)))
      else dP yw vX φ) =
      dP yw vX ((if c then blockDiag (fun _ : Unit => FS.qRowOracle (qOverwrite FS H ab M))
        else LinearIsometry.id) φ) := by
  cases c
  · rfl
  · ext ⟨r, z, x, v, ⟨y, w⟩, u⟩
    simp only [↓reduceIte, valueOracle_apply, addStep_apply, bmN, UM,
      Equiv.coe_fn_symm_mk, BX, yw, vX, Prod.mk.injEq, true_and, and_true]
    by_cases aa : z = 0
    · subst aa
      rw [if_pos (by abel), if_pos rfl, zero_sub, neg_neg]
      rfl
    · have ag : ¬ ((0 : FS.qRowVal) = -(z - H r) - H r) := by
        intro h
        apply aa
        have af : -(z - H r) - H r = -z := by abel
        rw [af] at h
        exact neg_eq_zero.mp h.symm
      rw [if_neg ag, if_neg (fun h => aa h.symm)]
theorem bmC (A:(SQAdversaryC FS CS.R)) [DecidableEq A.W] (ab:FS.Sd) (M:Mat FS.P.n)
 (svc:Service FS.qJIn FS.qRIn (JointReply FS.Sd CS.R⊕FS.Sd) (Ciphertext FS.CT FS.Salt) (Option FS.Sd))
 (T:FS.qJIn⊕FS.qRIn→JointReply FS.Sd CS.R⊕FS.Sd) (aa:FS.qSChal) (H:FS.qRowTable):
 (A.withRow (qOverwrite FS H ab M)).acceptProb foStep svc T aa=
  (uy yw vX NA (fun p af=>FV ab M p af) svc T (A.prog aa)).acceptProb
   addStep (dP yw vX (spread (PMF.pure ()) (A.init aa))) H
   (univ.filter fun y=>A.guess aa y.1 ((vX y.2).1,(vX y.2).2.1,(vX y.2).2.2.1)):=by
 rw [afM yw vX NA (fun p af=>FV ab M p af) svc T
  (fun H=>qOverwrite FS H ab M) H
  (fun c ψ=>if c then valueOracle addStep H (Nx ab M (valueOracle addStep H ψ)) else ψ)
  (fun p af ag b=>by
   by_cases h:af b=true
   ·simp only [FV,MeasuredPrefix.state,h,↓reduceIte,LinearIsometry.id_apply]
   ·simp only [FV,MeasuredPrefix.state,h,Bool.false_eq_true,↓reduceIte,
    LinearIsometry.id_apply])
  (fun c φ=>bmP ab M H c φ) (spread (PMF.pure ()) (A.init aa)) (A.prog aa)
  (fun b x=>A.guess aa b (x.1,x.2.1,x.2.2.1))]
 unfold QAdversary.acceptProb
 rfl
theorem bmU (A:(SQAdversaryC FS CS.R)) [DecidableEq A.W] (aa:FS.qSChal):
 ‖dP yw vX (spread (PMF.pure ()) (A.init aa))‖ =1:=by
 refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
 rw [UL yw vX NA,norm_spread,A.norm_init]
theorem bm2 (A:(SQAdversaryC FS CS.R)) [DecidableEq A.W] (ab:FS.Sd) (M:Mat FS.P.n)
 (svc:Service FS.qJIn FS.qRIn (JointReply FS.Sd CS.R⊕FS.Sd) (Ciphertext FS.CT FS.Salt) (Option FS.Sd))
 (T:FS.qJIn⊕FS.qRIn→JointReply FS.Sd CS.R⊕FS.Sd) (aa:FS.qSChal) (qRow:ℕ)
 (hq:(A.prog aa).rowCount≤qRow):
 wE (2*qRow) fun H=>(A.withRow (qOverwrite FS H ab M)).acceptProb foStep svc T aa:=
 NB _ FS.qRowVal ((FS.qJIn⊕FS.qRIn)×(FS.qVC CS.R)×((FS.qRowVal×A.W)×Unit)) addStep _
  (bmU A aa) _
  (by
   rw [af0 yw vX NA (fun p af=>FV ab M p af) svc T 2
    (fun p af=>by simp only [FV,MeasuredPrefix.readCount])]
   omega)
  _ (bmC A ab M svc T aa)
end
theorem UR {X Y β:Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
 [aa:Fintype (X×Y)] [Nonempty (X×Y)] (f:X×Y→PMF β):
 (Probability.PMF.uniformOfFintype (X×Y)).bind f=
  (Probability.PMF.uniformOfFintype X).bind fun a=>
   (Probability.PMF.uniformOfFintype Y).bind fun b=>f (a,b):=by
 obtain rfl:aa=instFintypeProd X Y:=Subsingleton.elim _ _
 ext z
 rw [PMF.bind_apply,PMF.bind_apply,tsum_fintype,tsum_fintype,Fintype.sum_prod_type]
 refine Finset.sum_congr rfl fun a _=>?_
 rw [PMF.bind_apply,tsum_fintype,Finset.mul_sum]
 refine Finset.sum_congr rfl fun b _=>?_
 rw [Cslib.Probability.PMF.uniformOfFintype_apply,Cslib.Probability.PMF.uniformOfFintype_apply,
  Cslib.Probability.PMF.uniformOfFintype_apply,Fintype.card_prod,Nat.cast_mul,
  ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
  mul_assoc]
theorem bmW {ag:Type} [Fintype ag] (af:OracleSim ag FS.qRowIn FS.qRowVal) (q:ℕ)
 (ak:SimPerfect af q) (aa:FS.Sd) (Ψ:Mat FS.P.n→FS.qRowTable→ℝ)
 (an: ∀M,wE q fun H=>Ψ M (qOverwrite FS H aa M)):
 ∑F:FS.qRowTable,(Fintype.card FS.qRowTable:ℝ)⁻¹ *Ψ (Matrix.of fun i j=>F (aa,i) j) F=
  ∑M:Mat FS.P.n,(Fintype.card (Mat FS.P.n):ℝ)⁻¹ *
   ∑ω,(af.dist ω).toReal*Ψ M (qOverwrite FS (af.eval ω) aa M):=by
 have ah:=bm7 FS.Sd (Fin FS.P.n) (Vec FS.P.n) aa (Fintype.card FS.qRowTable:ℝ)⁻¹
  (fun ab F=>Ψ (Matrix.of ab) F)
 have al:(Fintype.card (Fin FS.P.n→Vec FS.P.n):ℝ)=Fintype.card (Mat FS.P.n):=
  congrArg Nat.cast (Fintype.card_congr Matrix.of)
 rw [al] at ah
 refine ah.trans ?_
 rw [Finset.sum_comm]
 refine Fintype.sum_equiv Matrix.of _ _ fun ab=>?_
 have ai:=Bo ak (an (Matrix.of ab))
 unfold fe eE at ai
 rw [ai,Finset.mul_sum]
 refine Finset.sum_congr rfl fun F _=>?_
 have aj:(fun p:FS.qRowIn=>if p.1=aa then ab p.2 else F p)=
  qOverwrite FS F aa (Matrix.of ab):=rfl
 rw [aj]
 ring
section
variable (CS) (α:FS.S) (e:FS.S≃ReedMuller.code FS.G.m FS.G.mult)
 (hek:FS.PKs→FS.Sd) (A:(SQAdversaryC FS CS.R))
theorem bmV {β:Type} (f:(FS.qJIn→JointReply FS.Sd CS.R)→(FS.qRIn→FS.Sd)→PMF β):
 (Probability.PMF.pi (FS.kemC CS α e hek).tableDist).bind (fun t=>f (gOf t) (jOf t))=
  (Probability.PMF.uniformOfFintype (FS.qJIn→FS.Sd×CS.R)).bind fun G=>
   (Probability.PMF.uniformOfFintype (FS.qRIn→FS.Sd)).bind fun J=>f (mn G) J:=by
 rw [(FS.kemC CS α e hek).zN]
 have af:=FS.IJ CS α e hek
 rw [af.1,af.2]
 simp only [Probability.PMF.pi_uniformOfFintype,UQ]
 have ag: ∀(C:FS.qJIn→CS.R) (aa:FS.qJIn→FS.Sd) (ab:Ciphertext FS.CT FS.Salt→FS.Sd) (J:FS.qRIn→FS.Sd),
  gOf (mkTable C aa ab J)=fun y=>(⟨aa y,C y⟩:JointReply FS.Sd CS.R):=fun _ _ _ _=>rfl
 have ah: ∀(C:FS.qJIn→CS.R) (aa:FS.qJIn→FS.Sd) (ab:Ciphertext FS.CT FS.Salt→FS.Sd) (J:FS.qRIn→FS.Sd),
  jOf (mkTable C aa ab J)=J:=fun _ _ _ _=>rfl
 simp only [ag,ah,PMF.bind_const]
 exact afO (X:=FS.qJIn) (Y:=CS.R) (Z:=FS.Sd) fun C aa=>
  (Probability.PMF.uniformOfFintype (FS.qRIn→FS.Sd)).bind fun J=>f (fun y=>⟨aa y,C y⟩) J
noncomputable def Ny (x:FS.KeyMat) (b:Bool) (aa:FS.qJIn→JointReply FS.Sd CS.R) (J:FS.qRIn→FS.Sd)
 (F:FS.qRowTable) (m:FS.Msg) (s:FS.Salt) (k:FS.Sd):PMF Bool:=
 (A.withRow F).output foStep
  ((FS.kemC CS α e hek).qService (dR x F).1 (dR x F).2 x.2
   (uY CS α e hek (dR x F) m s
    (aa (gx CS α e hek (dR x F) m s)).coins))
  (combine aa J)
  ⟨((dR x F).1.1,(dR x F).1.2.2),
   uY CS α e hek (dR x F) m s (aa (gx CS α e hek (dR x F) m s)).coins,
   if b then k else (aa (gx CS α e hek (dR x F) m s)).key⟩
theorem bm8 (x:FS.KeyMat) (b:Bool) (aa:FS.qJIn→JointReply FS.Sd CS.R) (J:FS.qRIn→FS.Sd)
 (F:FS.qRowTable):
 BY CS α e hek A x b aa J F=
  (ProbComp.eval (FS.kemC CS α e hek).sampleMsg).bind fun m=>
  (ProbComp.eval (FS.kemC CS α e hek).sampleSalt).bind fun s=>
  (ProbComp.eval (FS.kemC CS α e hek).toScheme.sampleKey).bind fun k=>
   Ny CS α e hek A x b aa J F m s k:=rfl
noncomputable def DN {af:Type} [Fintype af] (ag:OracleSim af FS.qRowIn FS.qRowVal)
 (aa:FS.PK×FS.SK) (σ:FS.Salt) (b:Bool) (m:FS.Msg) (s:FS.Salt) (k:FS.Sd)
 (ab:FS.qJIn→JointReply FS.Sd CS.R) (J:FS.qRIn→FS.Sd):PMF Bool:=
 (progRowC FS ag A).output foStep
  ((FS.kemC CS α e hek).qService aa.1 aa.2 σ
   (uY CS α e hek aa m s (ab (gx CS α e hek aa m s)).coins))
  (combine ab J)
  ⟨aa.1,uY CS α e hek aa m s (ab (gx CS α e hek aa m s)).coins,
   if b then k else (ab (gx CS α e hek aa m s)).key⟩
theorem bmJ:
 ProbComp.eval (FS.kemC CS α e hek).toScheme.pke.keyGen=
  (Probability.PMF.uniformOfFintype FS.Sd).bind fun aa=>
  (Probability.PMF.uniformOfFintype (KeyRows FS.P)).bind fun X=>
  (Probability.PMF.uniformOfFintype (KeyRows FS.P)).bind fun Y=>
  (Probability.PMF.uniformOfFintype (Mat FS.P.n)).bind fun M=>
   PMF.pure (Gamgee.FO.kgsMS (P:=FS.P) ((aa,(X,Y)),M)):=by
 show ProbComp.eval (FS.pkeC CS α e).keyGen=_
 simp only [FamSpec.pkeC,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform]
 try rfl
theorem bmZ {af:Type} [Fintype af] (aa:OracleSim af FS.qRowIn FS.qRowVal) (b:Bool):
 (FS.kemC CS α e hek).qIndCcaGame (progRowC FS aa A) b=
  (Probability.PMF.uniformOfFintype FS.Sd).bind fun aj=>
  (Probability.PMF.uniformOfFintype (KeyRows FS.P)).bind fun X=>
  (Probability.PMF.uniformOfFintype (KeyRows FS.P)).bind fun Y=>
  (Probability.PMF.uniformOfFintype (Mat FS.P.n)).bind fun M=>
  (Probability.PMF.uniformOfFintype FS.Salt).bind fun σ=>
  (ProbComp.eval (FS.kemC CS α e hek).sampleMsg).bind fun m=>
  (ProbComp.eval (FS.kemC CS α e hek).sampleSalt).bind fun s=>
  (ProbComp.eval (FS.kemC CS α e hek).toScheme.sampleKey).bind fun k=>
  (Probability.PMF.uniformOfFintype (FS.qJIn→FS.Sd×CS.R)).bind fun G=>
  (Probability.PMF.uniformOfFintype (FS.qRIn→FS.Sd)).bind fun J=>
   DN CS α e hek A aa (Gamgee.FO.kgsMS (P:=FS.P) ((aj,(X,Y)),M)) σ b m s k
    (mn G) J:=by
 have ag:(FS.kemC CS α e hek).qIndCcaGame (progRowC FS aa A) b=
  (ProbComp.eval (FS.kemC CS α e hek).toScheme.pke.keyGen).bind fun ab=>
  (ProbComp.eval (FS.kemC CS α e hek).sampleSigma).bind fun σ=>
  (ProbComp.eval (FS.kemC CS α e hek).sampleMsg).bind fun m=>
  (ProbComp.eval (FS.kemC CS α e hek).sampleSalt).bind fun s=>
  (ProbComp.eval (FS.kemC CS α e hek).toScheme.sampleKey).bind fun k=>
  (Probability.PMF.pi (FS.kemC CS α e hek).tableDist).bind fun t=>
   DN CS α e hek A aa ab σ b m s k (gOf t) (jOf t):=rfl
 have ai:ProbComp.eval (FS.kemC CS α e hek).sampleSigma=
  Probability.PMF.uniformOfFintype FS.Salt:=ProbComp.eval_uniform FS.Salt
 have ah: ∀(ab:FS.PK×FS.SK) (σ:FS.Salt) (m:FS.Msg) (s:FS.Salt) (k:FS.Sd),
  (Probability.PMF.pi (FS.kemC CS α e hek).tableDist).bind
   (fun t=>DN CS α e hek A aa ab σ b m s k (gOf t) (jOf t))=
   (Probability.PMF.uniformOfFintype (FS.qJIn→FS.Sd×CS.R)).bind fun G=>
    (Probability.PMF.uniformOfFintype (FS.qRIn→FS.Sd)).bind fun J=>
     DN CS α e hek A aa ab σ b m s k (mn G) J:=
  fun ab σ m s k=>bmV CS α e hek (DN CS α e hek A aa ab σ b m s k)
 rw [ag,bmJ,ai]
 simp only [PMF.bind_bind,PMF.pure_bind,ah]
theorem bmQ (b:Bool):
 (Gamgee.HQCRelation.unif FS.KeyMat).bind (fun x=>qSeededRunC FS CS α e hek (romLawC FS CS α e hek) A x b)=
  (Probability.PMF.uniformOfFintype FS.Sd).bind fun aa=>
  (Probability.PMF.uniformOfFintype (KeyRows FS.P)).bind fun X=>
  (Probability.PMF.uniformOfFintype (KeyRows FS.P)).bind fun Y=>
  (Probability.PMF.uniformOfFintype FS.Salt).bind fun σ=>
  (Probability.PMF.uniformOfFintype (FS.qJIn→FS.Sd×CS.R)).bind fun G=>
  (Probability.PMF.uniformOfFintype (FS.qRIn→FS.Sd)).bind fun J=>
  (Probability.PMF.uniformOfFintype FS.qRowTable).bind fun F=>
  (ProbComp.eval (FS.kemC CS α e hek).sampleMsg).bind fun m=>
  (ProbComp.eval (FS.kemC CS α e hek).sampleSalt).bind fun s=>
  (ProbComp.eval (FS.kemC CS α e hek).toScheme.sampleKey).bind fun k=>
   Ny CS α e hek A ((aa,(X,Y)),σ) b (mn G) J F m s k:=by
 rw [UQ]
 simp only [afZ CS α e hek A,bm8 CS α e hek A]
 rw [UR (X:=FS.Sd×(KeyRows FS.P×KeyRows FS.P)) (Y:=FS.Salt)]
 simp only [UR (X:=FS.Sd) (Y:=KeyRows FS.P×KeyRows FS.P),
  UR (X:=KeyRows FS.P) (Y:=KeyRows FS.P)]
noncomputable def bmY (aa:FS.Sd) (X Y:KeyRows FS.P) (σ:FS.Salt) (b:Bool)
 (ab:FS.qJIn→JointReply FS.Sd CS.R) (J:FS.qRIn→FS.Sd) (m:FS.Msg) (s:FS.Salt) (k:FS.Sd) (M:Mat FS.P.n)
 (F:FS.qRowTable):ℝ:=
 (A.withRow F).acceptProb foStep
  ((FS.kemC CS α e hek).qService (Gamgee.FO.kgsMS (P:=FS.P) ((aa,(X,Y)),M)).1
   (Gamgee.FO.kgsMS (P:=FS.P) ((aa,(X,Y)),M)).2 σ
   (uY CS α e hek (Gamgee.FO.kgsMS (P:=FS.P) ((aa,(X,Y)),M)) m s
    (ab (gx CS α e hek (Gamgee.FO.kgsMS (P:=FS.P) ((aa,(X,Y)),M)) m s)).coins))
  (combine ab J)
  ⟨((Gamgee.FO.kgsMS (P:=FS.P) ((aa,(X,Y)),M)).1.1,
   (Gamgee.FO.kgsMS (P:=FS.P) ((aa,(X,Y)),M)).1.2.2),
   uY CS α e hek (Gamgee.FO.kgsMS (P:=FS.P) ((aa,(X,Y)),M)) m s
    (ab (gx CS α e hek (Gamgee.FO.kgsMS (P:=FS.P) ((aa,(X,Y)),M)) m s)).coins,
   if b then k
    else (ab (gx CS α e hek (Gamgee.FO.kgsMS (P:=FS.P) ((aa,(X,Y)),M)) m s)).key⟩
theorem bmR (ak al aj qRow:ℕ) (ah:A.QueryBounded ak al aj qRow) {ag:Type} [Fintype ag]
 (af:OracleSim ag FS.qRowIn FS.qRowVal) (ai:SimPerfect af (2*qRow)) (aa:FS.Sd)
 (X Y:KeyRows FS.P) (σ:FS.Salt) (b:Bool) (ab:FS.qJIn→JointReply FS.Sd CS.R) (J:FS.qRIn→FS.Sd)
 (m:FS.Msg) (s:FS.Salt) (k:FS.Sd):
 (Probability.PMF.uniformOfFintype FS.qRowTable).bind
  (fun F=>Ny CS α e hek A ((aa,(X,Y)),σ) b ab J F m s k)=
  (Probability.PMF.uniformOfFintype (Mat FS.P.n)).bind
   (fun M=>DN CS α e hek A af (Gamgee.FO.kgsMS (P:=FS.P) ((aa,(X,Y)),M)) σ b
    m s k ab J):=by
 classical
 apply pmf_bool_ext
 rw [bind_apply_toReal,bind_apply_toReal]
 simp only [af7,Ny,DN,afX,progRowC,bmA]
 exact bmW af (2*qRow) ai aa (bmY CS α e hek A aa X Y σ b ab J m s k)
  fun M=>bm2 A aa M _ _ _ qRow (ah _).2.2.2
theorem bmX (ag ah af qRow:ℕ) (ai:A.QueryBounded ag ah af qRow) {ab:Type}
 [Fintype ab] (aa:OracleSim ab FS.qRowIn FS.qRowVal) (aj:SimPerfect aa (2*qRow)) (b:Bool):
 (Gamgee.HQCRelation.unif FS.KeyMat).bind (fun x=>qSeededRunC FS CS α e hek (romLawC FS CS α e hek) A x b)=
  (FS.kemC CS α e hek).qIndCcaGame (progRowC FS aa A) b:=by
 rw [bmQ,bmZ]
 refine congrArg (PMF.bind _) (funext fun ak=>?_)
 refine congrArg (PMF.bind _) (funext fun X=>?_)
 refine congrArg (PMF.bind _) (funext fun Y=>?_)
 conv_lhs=>simp only [PMF.bind_comm (Probability.PMF.uniformOfFintype FS.qRowTable)]
 conv_rhs=>simp only [PMF.bind_comm (ProbComp.eval (FS.kemC CS α e hek).sampleMsg)]
 conv_rhs=>simp only [PMF.bind_comm (ProbComp.eval (FS.kemC CS α e hek).sampleSalt)]
 conv_rhs=>
  simp only [PMF.bind_comm (ProbComp.eval (FS.kemC CS α e hek).toScheme.sampleKey)]
 conv_rhs=>simp only [PMF.bind_comm (Probability.PMF.uniformOfFintype (Mat FS.P.n))]
 refine congrArg (PMF.bind _) (funext fun σ=>?_)
 refine congrArg (PMF.bind _) (funext fun G=>?_)
 refine congrArg (PMF.bind _) (funext fun J=>?_)
 refine congrArg (PMF.bind _) (funext fun m=>?_)
 refine congrArg (PMF.bind _) (funext fun s=>?_)
 refine congrArg (PMF.bind _) (funext fun k=>?_)
 exact bmR CS α e hek A ag ah af qRow ai aa aj ak X Y σ b (mn G) J m s k
end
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
theorem B1:Gamgee.Fam.Nu:=by
 intro FS CS α e hek A ah ai ag qRow aa an ao aq _ _ _ aj ak al hG ab af x
 unfold qSeededGameWithC
 congr 1
 funext b
 rw [bm0 CS α e hek A ah ai ag qRow aa aj ak al hG ab af x b]
theorem B6:Gamgee.Fam.NH:=by
 intro FS CS α e hek A ai aj ah qRow ab ak _ aa af
 show (((Gamgee.HQCRelation.unif FS.KeyMat).bind fun x=>(Probability.PMF.uniformOfFintype Bool).bind fun b=>
  (qSeededRunC FS CS α e hek (romLawC FS CS α e hek) A x b).map (· ==b)) true).toReal=
  (((Probability.PMF.uniformOfFintype Bool).bind fun b=>
   ((FS.kemC CS α e hek).qIndCcaGame (progRowC FS aa A) b).map (· ==b)) true).toReal
 have ag: ∀b:Bool,((Gamgee.HQCRelation.unif FS.KeyMat).bind fun x=>
  (qSeededRunC FS CS α e hek (romLawC FS CS α e hek) A x b).map (· ==b))=
  ((FS.kemC CS α e hek).qIndCcaGame (progRowC FS aa A) b).map (· ==b):=fun b=>by
  rw [←bmX CS α e hek A ai aj ah qRow ab aa af b,PMF.map_bind]
 rw [PMF.bind_comm]
 simp only [ag]
theorem FZ:Gamgee.Fam.yu:=by
 exact boz B1
theorem F3:Gamgee.Fam.SeededProgramming:=by
 exact bpu B6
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
theorem bpm (ag:SeededProgramming) (af:yu)
 (aa:BW) (ab:yv) (r:ℕ):GamgeeFamQCca r:=
 agM r ag af aa ab (NJ r)
theorem bpl (ag:SeededProgramming) (af:yu)
 (aa:BW) (ab:yv) (ah:Nl 1):
 Gamgee.QCCA.Gamgee128QCca:=
 bn8 (boZ ag af aa ab ah)
theorem bpk (ai:US) (h: ∀r,8≤r→GamgeeFamCca r) (r:ℕ):
 GamgeeFamCcaSearch r:=by
 intro aa F hG ak aD aE aB aw α aG ar e aM hek xofBytes A q aL aK qRow aA ay an al
  ao c C ah aJ aj aP ag aq aR aQ af ab aO aN av au aI aH ax aF
 exact bns F r aa hG (h r aa) ak aD aE aB aw α aG ar e aM hek xofBytes A q aL
  aK qRow aA ay an al ao c C ah ai aJ aj ag aq af ab aO aN av au aI aH ax
  aF
theorem bpn (h: ∀r,8≤r→GamgeeFamQCca r) (r:ℕ):
 GamgeeFamQCcaSearch r:=
 fun aa F hG ag ah ar au aq ak α av aj e aG hek xofBytes A q ax ay aw qRow an ao al ab
  aB aE aF aD aA c C ai af aI aH=>
 bnu F r aa hG (h r aa) ag ah ar au aq ak α av aj e aG hek xofBytes A q ax ay
  aw qRow an ao al ab aB aE aF aD aA c C ai af aI aH
theorem agL (r:ℕ):GamgeeFamQCca r:=
 bpm F3 FZ NN IY r
theorem bon:GamgeeFamQCcaAsymptotic:=
 bor F3 FZ NN
  IY
theorem bMY (r:ℕ):GamgeeFamQCcaSearch r:=
 bpn (fun r _=>agL r) r
theorem bob:Gamgee.QCCA.Gamgee128QCca:=
 bpl F3 FZ NN IY (IU 1)
theorem bMy:Gamgee.CCA.Gamgee128Cca:=agp spec128.Nr
theorem bn9:Gamgee.QCCA.QShadowRun:=
 fun W _ _ pk ab aa af y=>Ve spec128 W pk ab aa af y
theorem bMT:GamgeeFamCcaAsymptotic:=
 bok fun r _=>agK r
theorem bMU (r:ℕ):GamgeeFamCcaSearch r:=
 bpk bpp (fun r _=>agK r) r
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
theorem Vf (F:FamSpec) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
 (ab:F.Sd→F.KeyMat) (hek:F.PKs→F.Sd) (δ ε aa:ℝ)
 (ak:QCcaBoundAtC F F.byteCoins α e ab hek δ ε aa):
 QCcaMergedAt F α e ab hek δ ε aa:=by
 intro A an ao al qRow ah ar av aw au aq ag af B aj ai
 have h:=ak A an ao al qRow ah ar av aw au aq ag af aj ai
 rw [CoinSpec.AE,CoinSpec.AE,CoinSpec.AE,add_zero] at h
 exact h
theorem agw (α:Concrete.GF256) (af:orderOf α=255)
 (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult):
 (spec128.pkeC spec128.byteCoins α e).DeltaCorrect ((2:ℝ)^(-(1337:ℝ)/10)):=by
 have h:=CCA.Rr α af e (Θ:=spec128.byteCoins.R) spec128.byteCoins.toBytes
 have ab:spec128.byteCoins.adv spec128.DBad=0:=CoinSpec.AE _
 have aa:(2:ℝ)^(-(1337:ℝ)/10)=
  spec128.byteCoins.adv spec128.DBad+(2:ℝ)^(-(1337:ℝ)/10):=by
  rw [ab,zero_add]
 rw [aa]
 exact h
theorem bM2 (ag ah af:ℕ) (ab aa:ℝ):
 spec128.qccaBound ag ah af ((2:ℝ)^(-(1337:ℝ)/10)) 0 (1/2^98) ab aa 0
  (1/2^10000)=Gamgee.QCCA.qccaBound ag ah af 0 0 ab aa 0:=by
 have h:=ag6 ag ah af 0 0 ab aa 0
 rw [zero_add] at h
 exact h
theorem boa:Gamgee128QCcaMerged:=by
 intro α ab e aa hek
 have af:spec128.EncClose (1/2^98):=by
  have h:=I5 1 le_rfl Concrete.GF256 Concrete.GF256 id id (fun _=>rfl)
  rw [F6] at h
  exact h
 exact Vf spec128 α e aa hek _ _ _
  (F2 B6 B1 B0 B3 spec128
   spec128.byteCoins _ _ _ spec128_layoutInj af (IV (IU 1)) α e aa
   hek (agw α ab e))
def afH:Prop:=
 ∀(F:ℕ→FamSpec),(∀r,8≤r→(F r).G=famParams r)→
  (∀r,8≤r→(F r).EncClose (1/2^(60*r+38)))→
  (∀r,8≤r→(F r).qCollUU≤1/2^(10000*r^2))→
  (∀r,8≤r→(F r).saltBits=128*r)→(∀r,8≤r→Fintype.card (F r).MsgSym=256)→
  ∀(α: ∀r,(F r).S),(∀r,8≤r→α r≠0)→
  (∀r,8≤r→ ∀i j,i<(F r).G.n1→j<(F r).G.n1→α r^i=α r^j→i=j)→
  ∀(e: ∀r,(F r).S≃ReedMuller.code (F r).G.m (F r).G.mult)
   (al: ∀r,(F r).Sd→(F r).KeyMat) (hek: ∀r,(F r).PKs→(F r).Sd)
   (A: ∀r,SQAdversaryC (F r) (F r).EncBytes)
   (q af ag ab qRow:ℕ→ℕ),(∀r,af r≤q r)→(∀r,ag r≤q r)→(∀r,ab r≤q r)→
   (∀r,(A r).QueryBounded (af r) (ag r) (ab r) (qRow r))→
   ∀(an: ∀r,PolyTable (F r).qJIn (F r).EncBytes)
    (ao: ∀r,PolyTable (Ciphertext (F r).CT (F r).Salt) (F r).Sd)
    (ai: ∀r,PolyTable (F r).qRIn (F r).Sd)
    (ah: ∀r,PolyTable (F r).qJIn ((F r).Sd×(F r).EncBytes))
    (aa: ∀r,PolyTable (F r).qRowIn (F r).qRowVal),
   let B:=fun r=>((F r).kemC (F r).byteCoins (α r) (e r) (hek r)).qCpaReduction
    (polyBSim (af r) (ag r) (ab r) (an r) (ao r) (ai r) (ah r))
    (progRowC (F r) (polySim (aa r).F (2*(2*qRow r)) (aa r).emb (aa r).r) (A r))
   ∀(c C:ℝ),0≤c→0≤C→ ∀(ak aj:ℕ→ℝ),
    (∀r,∀i<(F r).P.a,advK1 (F r).P (BKH (BK ((F r).code (α r) (e r))
     (Gamgee.Quantum.shadow ((F r).qSeedAvg (B r)))) i)≤ak r)→
    (∀r,∀j<(F r).P.b,advC1 (F r).P (BCH (BC ((F r).code (α r) (e r))
     (Gamgee.Quantum.shadow ((F r).qSeedAvg (B r)))) j)≤aj r)→
    ExpSmall c C ak→ExpSmall c C aj→
    ExpSmall c C (fun r=>(F r).prgKAdv (al r) (qSeededGameWithC (F r) (F r).byteCoins
     (α r) (e r) (hek r)
     (simLawC (F r) (F r).byteCoins
      (polySim (ah r).F (2*(af r+2*ab r+1)) (ah r).emb (ah r).r)
      (polySim (ai r).F (2*(ag r+2*ab r)) (ai r).emb (ai r).r)
      (polySim (aa r).F (2*(qRow r+(F r).P.n)) (aa r).emb (aa r).r)) (A r)))→
    ∀r,8≤r→
     |qSeededWinC (F r) (F r).byteCoins (α r) (e r) (hek r) (al r) (A r)-1/2| ≤
      (q r+1)*(2408*r+29)*(C+1)*asymRate (min c (1/11)/2) r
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
namespace PSAttackC
variable {F:FamSpec} {R:Type} [Fintype R] {k:ℕ} {W:Type} [Fintype W]
def rowCount : {B : Type} → [Fintype B] → PSAttackC F R k W B → ℕ
 | _, _, .start => 0
 | _, _, .gate (instB := _) p _ => p.rowCount
 | _, _, .layer (instB := _) p _ _ _ => p.rowCount
 | _, _, .measure (instB := _) (instM := _) (decM := _) p _ => p.rowCount
 | _, _, .classical (instB := _) p _ => p.rowCount
 | _, _, .row (instB := _) p _ => p.rowCount + 1
end PSAttackC
namespace PSRun
variable {F:FamSpec} {R:Type} [Fintype R] {k:ℕ}
end PSRun
structure afJ (F:FamSpec) (R:Type) [Fintype R] (k:ℕ) where
 W:Type
 [fintypeW:Fintype W]
 Lab:Type
 [fintypeLab:Fintype Lab]
 init:F.qSChal→ValueState (PIdx k F.qJIn F.qRIn) (Fin k→F.qVC R) (F.qRowReg×W)
 norm_init: ∀aa,‖init aa‖ =1
 prog:PSAttackC F R k W Lab
 guess:F.qSChal→Lab→PIdx k F.qJIn F.qRIn×(Fin k→F.qVC R)×(F.qRowReg×W)→Bool
attribute [instance] afJ.fintypeW afJ.fintypeLab
section
variable {F:FamSpec} {R:Type} [Fintype R] [AddCommGroup R] [DecidableEq R] {k:ℕ}
 {W:Type} [Fintype W]
def NO:F.qRowReg×SeqWS k F.qJIn F.qRIn (F.qVC R) W≃
 PIdx k F.qJIn F.qRIn×(Fin k→F.qVC R)×(F.qRowReg×W) where
 toFun p:=(p.2.1.1,p.2.1.2,(p.1,p.2.2))
 invFun q:=(q.2.2.1,((q.1,q.2.1),q.2.2.2))
 left_inv _:=rfl
 right_inv _:=rfl
namespace SAttackC
end SAttackC
namespace PSAttackC
def histSeq : {B : Type} → [Fintype B] → PSAttackC F R k W B → Type
 | _, _, .start => Unit
 | _, _, .gate (instB := _) p _ => p.histSeq
 | _, _, .layer (instB := _) p _ _ _ => TagIter (p.histSeq × Tag) (List.finRange k)
 | _, _, .measure (M := M) (instB := _) (instM := _) (decM := _) p _ => p.histSeq × M
 | _, _, .classical (instB := _) p _ => RepIter p.histSeq (Option F.Sd) (List.finRange k)
 | _, _, .row (instB := _) p _ => p.histSeq
set_option warn.classDefReducibility false in
@[instance] def histSeqFintype : {B : Type} → [Fintype B] → (a : PSAttackC F R k W B) →
 Fintype a.histSeq
 | _, _, .start => inferInstanceAs (Fintype Unit)
 | _, _, .gate (instB := _) p _ => p.histSeqFintype
 | _, _, .layer (instB := _) p _ _ _ =>
  @tagIterFintype _ _ (@instFintypeProd _ _ p.histSeqFintype _) _
 | _, _, .measure (instB := _) (instM := instM) (decM := _) p _ =>
  @instFintypeProd _ _ p.histSeqFintype instM
 | _, _, .classical (instB := _) p _ => @repIterFintype _ _ _ p.histSeqFintype _ _
 | _, _, .row (instB := _) p _ => p.histSeqFintype
end PSAttackC
end
def blS:Prop:=
 ∀(F:FamSpec) (R:Type) [Fintype R] [AddCommGroup R] [DecidableEq R]
  (A:SQAdversaryC F R),
  ∃P:F.qSChal→PSRun F R 1,FamPresents A P∧
   ∀aa,(∀κ:Kind,(P aa).prog.count κ=(A.prog aa).count κ)∧
    (P aa).prog.rowCount=(A.prog aa).rowCount
namespace FamSpec
variable (F:FamSpec)
end FamSpec
def afK (F:FamSpec) (C:CoinSpec F) (δ ε aa:ℝ):Prop:=
 ∀(α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (ab:F.Sd→F.KeyMat)
  (hek:F.PKs→F.Sd),
  (F.pkeC C α e).DeltaCorrect δ→QCcaDepthBoundAtC F C α e ab hek δ ε aa
end Gamgee.Fam
end
section
namespace Gamgee.Fam
open Cslib.Crypto Cslib.Crypto.Protocols
open Cslib Cslib.Quantum Cslib.Quantum.QROM
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO
open Gamgee.SaltedFO.JointKEM
open Gamgee.QCCA (blockDiag spread)
set_option synthInstance.maxSize 1024
section
variable {F:FamSpec} {R W H:Type} [Fintype R] [Fintype W] [Fintype H] {k:ℕ}
end
section
variable {F:FamSpec} {R W Ω:Type} {k:ℕ} [Fintype R] [Fintype W] [Fintype Ω]
local notation "bOz" =>F.qJIn⊕F.qRIn
local notation "bOA"    =>F.qVC R
local notation "bOB" => SeqWS k F.qJIn F.qRIn bOA    W
local notation "bOC"  =>PIdx k F.qJIn F.qRIn
local notation "bOD" => ValueState bOC  (Fin k → bOA   ) (F.qRowReg × W)
def bn2 : (F.qRowReg × bOB) × Ω ≃ bOC  × (Fin k → bOA   ) × ((F.qRowReg × W) × Ω) where
  toFun p := ((NO p.1).1, (NO p.1).2.1, ((NO p.1).2.2, p.2))
  invFun q := (NO.symm (q.1, q.2.1, q.2.2.1), q.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
end
structure yq (X Y V W Q A B:Type) [Fintype X] [Fintype Y] [Fintype V]
 [Fintype W] [Fintype A] [DecidableEq A] where
 H:Type
 [fin:Fintype H]
 prog:QAttack X Y V W Q A H
 proj:H→B
attribute [instance] yq.fin
section
variable {F:FamSpec} {R W Ω B:Type} [Fintype R] [Fintype W] [Fintype Ω] [Fintype B]
 [AddCommGroup R] [DecidableEq R] {k:ℕ}
local notation "bOA"    =>F.qVC R
local notation "bOB" => SeqWS k F.qJIn F.qRIn bOA    W
local notation "bOE" =>bn2 (F:=F) (R:=R) (k:=k) (W:=W) (Ω:=Ω)
local notation "bOF"      => yq F.qJIn F.qRIn bOA    ((F.qRowReg × bOB) × Ω)
  (Ciphertext F.CT F.Salt) (Option F.Sd)
variable (U:Ω→F.qRowTable) (x₁:F.qJIn) (x₂:F.qRIn)
end
section
variable {X Y V W Q A D B:Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
 [Fintype A] [DecidableEq A] [DecidableEq X] [DecidableEq Y]
 (step:D→EuclideanSpace ℂ V≃ₗᵢ[ℂ] EuclideanSpace ℂ V)
 (svc:Service X Y D Q A) (ψ:ValueState (X⊕Y) V W) (T:X⊕Y→D) (S:Finset (X⊕Y))
noncomputable def yq.afk (s:yq X Y V W Q A B):=
 (s.prog.toPrefix svc).findProbSC step ψ T S
noncomputable def yq.afl (g:B→(X⊕Y)×V×W→Bool)
 (s:yq X Y V W Q A B):=
 (s.prog.toPrefix svc).rightProbSC step ψ T S (Finset.univ.filter fun p=>g (s.proj p.1) p.2)
end
section
variable {F:FamSpec} {R W B Ω:Type} [Fintype R] [Fintype W] [Fintype B] [Fintype Ω]
structure afF (F:FamSpec) (R W B:Type) [Fintype R] [Fintype W] where
 H:Type
 [fin:Fintype H]
 prog:PSAttackC F R 1 W H
 proj:H→B
attribute [instance] afF.fin
noncomputable def vA : {B : Type} → [Fintype B] → SAttackC F R W B → afF F R W B
 | _, _, .start => ⟨Unit, .start, id⟩
 | _, _, .gate (instB := _) p g =>
  let s := vA p
  ⟨_, s.prog.gate fun h => conjG dT (g (s.proj h)), s.proj⟩
 | _, _, .query (instB := _) p t aa g =>
  let s := vA p
  ⟨_, s.prog.layer t (fun h => aa (s.proj h)) (fun h => conjG dT (g (s.proj h))),
   fun h => (s.proj h.1, h.2)⟩
 | _, _, .measure (instB := _) (instM := _) (decM := _) p af =>
  let s := vA p
  ⟨_, s.prog.measure (fun h x => af (s.proj h) (dT x)),
   fun h => (s.proj h.1, h.2)⟩
 | _, _, .classical (instB := _) p ab =>
  let s := vA p
  ⟨_, s.prog.classical (fun h _ => ab (s.proj h)), fun h => (s.proj h.1, h.2 0)⟩
 | _, _, .row (instB := _) p aa =>
  let s := vA p
  ⟨_, s.prog.row (fun h => aa (s.proj h)), s.proj⟩
theorem agG (a:SAttackC F R W B) (κ:Kind):
 (vA a).prog.count κ=a.count κ∧(vA a).prog.rowCount=a.rowCount:=by
 induction a with
 |start=>exact ⟨rfl,rfl⟩
 |gate _ _ aa|measure _ _ aa=>exact aa
 |query _ _ _ _ aa|classical _ _ aa=>exact ⟨congrArg (· +_) aa.1,aa.2⟩
 |row _ _ aa=>exact ⟨aa.1,congrArg (· +1) aa.2⟩
local notation "I" =>F.qJIn⊕F.qRIn
local notation "bOA"    =>F.qVC R
local notation "bOG"  => ValueState I bOA    (F.qRowReg × W)
local notation "bOF"      => yq (Fin 1 → F.qJIn) (Fin 1 → F.qRIn) (Fin 1 → bOA   )
  ((F.qRowReg × W) × Ω) (Fin 1 → Ciphertext F.CT F.Salt) (Fin 1 → Option F.Sd)
theorem bn6 (μ : PMF Ω) (ψ : bOG ) :
    spread μ ((reindex dT).symm ψ) = (reindex dT).symm (spread μ ψ) := by
  ext ⟨z, v, w, ω⟩
  simp only [spread, WithLp.ofLp_toLp, z9, aau]
theorem agF (g : bOG  →ₗᵢ[ℂ] bOG ) :
    blockDiag (Ω := Ω) (fun _ => conjG dT g) = conjG dT (blockDiag fun _ => g) := by
  apply LinearIsometry.ext
  intro ψ
  ext p
  change ((reindex dT).symm _).ofLp _ = ((reindex dT).symm _).ofLp p
  rw [z9, z9]
  rfl
theorem bn4 (U : Ω → F.qRowTable) :
    blockDiag (fun ω => F.qRowOracle (ι := PIdx 1 F.qJIn F.qRIn) (V := Fin 1 → bOA   ) (W := W) (U ω)) =
      conjG dT (blockDiag (fun ω => F.qRowOracle (U ω))) := by
  apply LinearIsometry.ext
  intro ψ
  ext ⟨z, v, w, ω⟩
  change _ = ((reindex dT).symm _).ofLp _
  rw [z9]
  obtain ⟨ab, rfl⟩ := (Equiv.funUnique (Fin 1) _).symm.surjective v
  cases z with
  | inl aa | inr aa =>
    obtain ⟨af, rfl⟩ := (Equiv.funUnique (Fin 1) _).symm.surjective aa
    rfl
theorem bnR {α β:Type} [Fintype α] [Fintype β] (e:α≃β):
 conjG e LinearIsometry.id=LinearIsometry.id:=by
 apply LinearIsometry.ext
 intro ψ
 exact (reindex e).symm_apply_apply ψ
theorem bn3 (U : Ω → F.qRowTable) (a : SAttackC F R W B) :
    (⟨_, (vA a).prog.lift Ω U, (vA a).proj⟩ : bOF      B) =
    ⟨_, (a.lift Ω U).to1, (a.lift Ω U).proj1⟩ := by
  induction a with
  | start => rfl
  | gate p g aa =>
    simp only [vA, PSAttackC.lift, agF]
    exact congrArg (fun s : bOF      _ => (⟨_, s.prog.gate
      (fun h => conjG dT (blockDiag fun _ => g (s.proj h))), s.proj⟩ : bOF      _)) aa
  | query p t ab g aa =>
    simp only [vA, PSAttackC.lift, agF]
    exact congrArg (fun s : bOF      _ => (⟨_, s.prog.query t (fun h => ab (s.proj h))
      (fun h => conjG dT (blockDiag fun _ => g (s.proj h))), fun h => (s.proj h.1, h.2)⟩ :
        bOF      _)) aa
  | measure p ah aa =>
    exact congrArg (fun s : bOF      _ => (⟨_, s.prog.measure
      (fun h x => ah (s.proj h) (dT (x.1, x.2.1, x.2.2.1))),
      fun h => (s.proj h.1, h.2)⟩ : bOF      _)) aa
  | classical p af aa =>
    exact congrArg (fun s : bOF      _ => (⟨_, s.prog.classical
      (fun h _ => af (s.proj h)), fun h => (s.proj h.1, h.2 0)⟩ : bOF      _)) aa
  | row p ab aa =>
    have ag (b : _) :
        (if ab b then blockDiag (fun ω => F.qRowOracle (ι := PIdx 1 F.qJIn F.qRIn)
          (V := Fin 1 → bOA   ) (W := W) (U ω)) else LinearIsometry.id) =
          conjG dT (if ab b then blockDiag (fun ω => F.qRowOracle (U ω)) else LinearIsometry.id) := by
      split_ifs
      · exact bn4 U
      · exact (bnR _).symm
    simp only [vA, PSAttackC.lift, ag]
    exact congrArg (fun s : bOF      _ => (⟨_, s.prog.gate (fun h => conjG dT
      (if ab (s.proj h) then blockDiag (fun ω => F.qRowOracle (U ω)) else LinearIsometry.id)),
      s.proj⟩ : bOF      _)) aa
noncomputable def bn5 (A:SQAdversaryC F R) (aa:F.qSChal):PSRun F R 1 where
 W:=A.W
 Lab:=(vA (A.prog aa)).H
 prog:=(vA (A.prog aa)).prog
 init:=(reindex dT).symm (A.init aa)
 norm_init:=by rw [LinearIsometryEquiv.norm_map];exact A.norm_init aa
 guess h x:=A.guess aa ((vA (A.prog aa)).proj h) (dT x)
end
theorem bn1 : blS := by
  intro F R _ _ _ A
  refine ⟨bn5 A, ?_, fun aa => ⟨fun κ => (agG (A.prog aa) κ).1,
    (agG (A.prog aa) .g).2⟩⟩
  intro Ch Ω _ μ ab U svc svc' ai T aa
  let a := (A.prog (ab aa)).lift Ω (U aa)
  let ψ := spread μ (A.init (ab aa))
  let guess := (A.toQAdv μ ab U).guess aa
  have ah := bn3 (U aa) (A.prog (ab aa))
  have af (S) := (congrArg (yq.afl (parStep 1 foEnc) svc'
      ((reindex dT).symm ψ) (powTable 1 T) (powSet 1 S) (fun b x => guess b (dT x))) ah).trans
    (a.aqZ foEnc T S svc svc' ai ψ guess)
  have ag (S) := (congrArg (yq.afk (parStep 1 foEnc) svc'
      ((reindex dT).symm ψ) (powTable 1 T) (powSet 1 S)) ah).trans
    (a.aqT foEnc T S svc svc' ai ψ)
  dsimp only [yq.afk] at ag
  dsimp only [yq.afl] at af
  simp only [ψ, ← bn6] at af ag
  constructor
  · have h := af ∅
    simp only [aaD, MeasuredPrefix.rightProbSC, aaH] at h
    exact h.symm
  · intro S
    exact ⟨(ag S).symm, (af S).symm⟩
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
open Gamgee.DFR.Asym (famParams famBound)
theorem boU {k:ℕ} {X₁ X₂ V Q A Ch D:Type} [Fintype X₁] [Fintype X₂]
 [Fintype V] [Fintype A] [DecidableEq A] [AddCommGroup V] (aa ab:DecidableEq X₁)
 (af ag:DecidableEq X₂) (enc:D→V) (Adv:QAdversary X₁ X₂ V Q A Ch)
 (P:Ch→ParRun k X₁ X₂ V Q A)
 (h:letI:=aa;letI:=af;Presents k enc Adv P):
 letI:=ab;letI:=ag;Presents k enc Adv P:=by
 obtain rfl:=Subsingleton.elim aa ab
 obtain rfl:=Subsingleton.elim af ag
 exact h
theorem PSAttackC.UF {F:FamSpec} {R:Type} [Fintype R] {k:ℕ} {W:Type}
 [Fintype W] (Ω:Type) [Fintype Ω] (U:Ω→F.qRowTable) (κ:Kind) {B:Type} [Fintype B]
 (a:PSAttackC F R k W B):(a.lift Ω U).count κ=a.count κ:=by
 induction a with
 |start=>rfl
 |gate p g aa=>simp only [PSAttackC.lift,QAttack.count,PSAttackC.count,aa]
 |layer p t ab g aa=>simp only [PSAttackC.lift,QAttack.count,PSAttackC.count,aa]
 |measure p ag aa=>simp only [PSAttackC.lift,QAttack.count,PSAttackC.count,aa]
 |classical p af aa=>simp only [PSAttackC.lift,QAttack.count,PSAttackC.count,aa]
 |row p ab aa=>simp only [PSAttackC.lift,QAttack.count,PSAttackC.count,aa]
theorem PSRun.bmu {F:FamSpec} {R:Type} [Fintype R] {k:ℕ} {Ω:Type}
 [Fintype Ω] (P:PSRun F R k) (μ:PMF Ω) (U:Ω→F.qRowTable) {ab af aa:ℕ}
 (h:P.QueryBounded ab af aa):(P.toRun μ U).QueryBounded ab af aa:=by
 obtain ⟨ag,ah,ai⟩:=h
 refine ⟨?_,?_,?_⟩
 ·change (P.prog.lift Ω U).count .g≤ab
  rw [PSAttackC.UF];exact ag
 ·change (P.prog.lift Ω U).count .j≤af
  rw [PSAttackC.UF];exact ah
 ·change (P.prog.lift Ω U).count .d≤aa
  rw [PSAttackC.UF];exact ai
theorem bo0 (aO:NH)
 (aL:Nu) (aI:Nm) (aJ:Nv) (F:FamSpec)
 (C:CoinSpec F) (δ ε ag:ℝ) (aM:F.ii) (a_:F.EncClose ε)
 (aP:F.qCollUU≤ag):afK F C δ ε ag:=by
 intro α e bc hek aZ A k af aj ai qRow P aT hP aN ah ba bb aq ao aa al ak B aK aH
 set S:=F.kemC C α e hek with bd
 have aU:=Vc F C α e hek bc A _
  (aL F C α e hek A (k*af) (k*aj) (k*ai) qRow ah _ _ _ (ao.fY _)
   (aq.fY _) (aa.fY _))
 have aX:=aO F C α e hek A _ _ _ qRow ah _ (aa.fY (2*qRow))
 obtain ⟨aD,aE,aF,aG⟩:=bvY _ _ _ _ _ _ _ _ _ _ S
 have aW:=hP F.qGChal _ (polySim aa.F (2*(2*qRow)) aa.emb aa.r).dist
  (fun ab:F.qGChal=>(⟨(ab.pk.1,ab.pk.2.2),ab.ct,ab.key⟩:F.qSChal))
  (fun ab ω=>qOverwrite F ((polySim aa.F (2*(2*qRow)) aa.emb aa.r).eval ω)
   ab.pk.1 ab.pk.2.1)
 have ar:=S.bvw aD aE aF aG k af aj ai ba bb aq ao
  (progRowC F (polySim aa.F (2*(2*qRow)) aa.emb aa.r) A)
  (fun ab=>(P ⟨(ab.pk.1,ab.pk.2.2),ab.ct,ab.key⟩).toRun
   (polySim aa.F (2*(2*qRow)) aa.emb aa.r).dist
   (fun ω=>qOverwrite F ((polySim aa.F (2*(2*qRow)) aa.emb aa.r).eval ω)
    ab.pk.1 ab.pk.2.1))
 have au:=ar aT (boU _ _ _ _ _ _ _ aW)
 have av:=au (fun ab=>PSRun.bmu _ _ _ (aN _))
 have aw:=av (U_ F _ A _ _ _ qRow ah) (F.IJ C α e hek)
 have ax:=aw (1/2^F.saltBits) (1/(Fintype.card F.Msg:ℝ)) δ
  (C.adv (F.qDColl1C C)+C.adv F.qDColl2+F.qCollUU+1/2^F.P.n)
 have ay:=ax (F.UE C α e hek)
 have aA:=ay (F.UC C α e hek)
 have aB:=aA aZ
 have an:=aB (aI F C α e)
 have aR:=aJ F ε a_ aM C α e B al ak aK aH
 have aV:S.toScheme.pke=F.pkeC C α e:=rfl
 rw [aV] at an
 have aQ: |qSeededIdealWinC F C α e hek A-1/2| =
  S.qIndCcaAdvantage (progRowC F (polySim aa.F (2*(2*qRow)) aa.emb aa.r) A):=by
  rw [aX];rfl
 refine aU.trans (add_le_add le_rfl (aQ.le.trans (an.trans ?_)))
 unfold hopsBound seedTerm failTermFallback challengeBound FamSpec.qccaBoundDepth
 have hM:(0:ℝ)≤Fintype.card F.Msg:=Nat.cast_nonneg _
 have aY:=Real.sqrt_le_sqrt (h:=show ((af:ℝ)+1)*(2*
  (F.pkeC C α e).qCpaAdvantage B+4*af*(k*(1/(Fintype.card F.Msg:ℝ)))+
  (Fintype.card F.Msg:ℝ)*(C.adv (F.qDColl1C C)+
   C.adv F.qDColl2+F.qCollUU+1/2^F.P.n))≤
  (af+1)*(2*(C.adv (F.gameDCpaOf α e (F.qShadow B))+ε+
   (F.P.a*al+F.P.b*ak))+4*(k*af)/(Fintype.card F.Msg:ℝ)+
   (Fintype.card F.Msg:ℝ)*(C.adv (F.qDColl1C C)+
    C.adv F.qDColl2+ag+1/2^F.P.n)) by
  have hq:(0:ℝ)≤af+1:=by positivity
  refine mul_le_mul_of_nonneg_left ?_ hq
  have:(4*af*(k*(1/(Fintype.card F.Msg:ℝ))):ℝ)=
   4*(k*af)/(Fintype.card F.Msg:ℝ):=by
   ring
  rw [this]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left aR (by norm_num)) le_rfl)
   (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl aP) le_rfl) hM))
 exact add_le_add (add_le_add le_rfl (le_of_eq (by ring)))
  (mul_le_mul_of_nonneg_left aY (by norm_num))
theorem DR (F:FamSpec) (C:CoinSpec F) (δ ε aa:ℝ)
 (ab:F.ii) (ag:F.EncClose ε) (af:F.qCollUU≤aa):
 afK F C δ ε aa:=
 bo0 B6 B1 B0 B3 F C δ ε
  aa ab ag af
theorem ag7 (r:ℕ) (ah:2≤r) (F:FamSpec)
 (hG:F.G=famParams r) (ε aa:ℝ) (aj:F.EncClose ε) (af:F.qCollUU≤aa) (α:F.S)
 (ai:α≠0) (ag: ∀i j:ℕ,i<F.G.n1→j<F.G.n1→α^i=α^j→i=j)
 (e:F.S≃ReedMuller.code F.G.m F.G.mult) (C:CoinSpec F) (ab:F.Sd→F.KeyMat)
 (hek:F.PKs→F.Sd):
 QCcaDepthBoundAtC F C α e ab hek (famBound r) ε aa:=
 DR F C (famBound r) ε aa (NJ r F hG) aj af α e ab hek
  (agx r ah F hG α ai ag e C)
theorem bo2 (r:ℕ) (ah:2≤r) (F:FamSpec)
 (hG:F.G=famParams r) (ε aa:ℝ) (aj:F.EncClose ε) (af:F.qCollUU≤aa) (α:F.S)
 (ai:α≠0) (ag: ∀i j:ℕ,i<F.G.n1→j<F.G.n1→α^i=α^j→i=j)
 (e:F.S≃ReedMuller.code F.G.m F.G.mult) (xofBytes:F.Th→F.EncBytes)
 (ab:F.Sd→F.KeyMat) (hek:F.PKs→F.Sd):
 QCcaDepthBoundAtC F (F.seedCoins xofBytes) α e ab hek (famBound r) ε aa:=
 ag7 r ah F hG ε aa aj af α ai ag e _ ab hek
theorem bo1 (r:ℕ) (ah:2≤r) (F:FamSpec)
 (hG:F.G=famParams r) (ε aa:ℝ) (aj:F.EncClose ε) (af:F.qCollUU≤aa) (α:F.S)
 (ai:α≠0) (ag: ∀i j:ℕ,i<F.G.n1→j<F.G.n1→α^i=α^j→i=j)
 (e:F.S≃ReedMuller.code F.G.m F.G.mult) (ab:F.Sd→F.KeyMat) (hek:F.PKs→F.Sd):
 QCcaDepthBoundAtC F F.byteCoins α e ab hek (famBound r) ε aa:=
 ag7 r ah F hG ε aa aj af α ai ag e _ ab hek
theorem agy:spec128.EncClose (1/2^98):=by
 have h:=I5 1 le_rfl Concrete.GF256 Concrete.GF256 id id (fun _=>rfl)
 rw [F6] at h
 exact h
theorem bn_:Gamgee128QCcaDepth:=by
 intro α aa e ab hek xofBytes
 exact DR spec128 (spec128.seedCoins xofBytes) _ _ _ spec128_layoutInj
  agy (IV (IU 1)) α e ab hek
  (CCA.Rr α aa e (Θ:=spec128.Th) xofBytes)
theorem bMB:Gamgee128QCcaMergedDepth:=by
 intro α aa e ab hek
 exact DR spec128 spec128.byteCoins _ _ _ spec128_layoutInj agy
  (IV (IU 1)) α e ab hek (agw α aa e)
end Gamgee.Fam
end
section
namespace Gamgee.QCCA
open Gamgee.Fam (spec128 SQAdversary.of128 SQAdversary.queryBounded_of128 spec128_qSeededIdealWin
 spec128_qProgRow spec128_qSeededGameWith spec128_romLaw spec128_simLaw spec128_encClose
 spec128_layoutInj)
theorem bqB:bqr:=by
 intro α e xofBytes hek A ab af aa qRow ag aj _ ai ah
 have h:=Gamgee.Fam.F3 spec128 α e xofBytes hek (SQAdversary.of128 A) ab af aa
  qRow ((SQAdversary.queryBounded_of128 A ab af aa qRow).mpr ag) ai ah
 rw [spec128_qSeededIdealWin,spec128_qProgRow] at h
 exact h
theorem bqv:bqq:=by
 intro α e xofBytes hek A ab af aa qRow ag an ao aq _ _ _ aj ak al hG ah ai x
 have h:=Gamgee.Fam.FZ spec128 α e xofBytes hek (SQAdversary.of128 A) ab af aa
  qRow ((SQAdversary.queryBounded_of128 A ab af aa qRow).mpr ag) aj ak al hG ah ai x
 rw [spec128_romLaw,spec128_simLaw,spec128_qSeededGameWith,spec128_qSeededGameWith] at h
 exact h
theorem bqt:bqp:=fun α e xofBytes=>
 Gamgee.Fam.NN spec128 α e xofBytes
theorem bqs:ah2:=Gamgee.Fam.IV (Gamgee.Fam.IU 1)
theorem bqA:QShadowRun:=Gamgee.Fam.bn9
theorem bqu:Gamgee128QCca:=Gamgee.Fam.bob
theorem bM7:QShadowRun:=bqA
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
theorem bqy (α:Concrete.GF256)
 (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult) (xofBytes:Sd→EncBytes)
 (W:ExplicitCoinPKE.QCpaWeights PK Msg CT):
 (gamgeePKE α e xofBytes).qCpaAdvantage W≤
  xofAdv xofBytes (DCpaOf α e (qShadow W))+1/2^98+
   |(Gamgee.Quantum.qCPAWin (seedAvg W) (code128 α e)).toReal-1/2| :=
 Gamgee.Fam.FamSpec.bmk Gamgee.Fam.spec128 α e xofBytes W _
  Gamgee.Fam.spec128_encClose
set_option linter.constructorNameAsVariable false in
theorem bM9:Gamgee128QCcaSearch:=by
 intro α aD e aI hek xofBytes A aa ag af qRow ai aG aH an al ab ah aK aJ B ao ar aq aF aE
 have ak:Gamgee.Quantum.Ga:=by
  with_reducible exact Gamgee.Quantum.bq9
 unfold Gamgee.Quantum.Ga at ak
 have hq: |(Gamgee.Quantum.qCPAWin (seedAvg B) (code128 α e)).toReal-1/2| <
  176*(ah+(p0 P128.n-p0 P128.n*p0 P128.n)+p0 P128.n+1/2^95):=by
  with_reducible exact ak α e (seedAvg B) ah aK aJ ao ar aq aF aE
 generalize (ah+(p0 P128.n-p0 P128.n*p0 P128.n)+p0 P128.n+1/2^95)=X at hq⊢
 set S:=gamgeeKEM α e xofBytes hek with aL
 have ax:=bqz α e xofBytes hek aI A _
  (bqv α e xofBytes hek A aa ag af qRow ai _ _ _ (al.fY _)
   (an.fY _) (ab.fY _))
 have aA:=bqB α e xofBytes hek A aa ag af qRow ai _
  (ab.fY (2*qRow))
 have aj:=S.OZ aa ag af aG aH an al
  (progRow (polySim ab.F (2*(2*qRow)) ab.emb ab.r) A)
  (bqx _ A aa ag af qRow ai) (bqD α e xofBytes hek)
  (1/2^128) (1/2^128)
  (xofAdv xofBytes DBad+(2:ℝ)^(-(1337:ℝ)/10))
  (xofAdv xofBytes (DColl1 xofBytes)+xofAdv xofBytes DColl2+N4+1/2^24704)
  (bqC α e xofBytes hek) (bqw α e xofBytes hek)
  (ah3 α aD e xofBytes hek) (bqt α e xofBytes)
 have aw:(gamgeePKE α e xofBytes).qCpaAdvantage B≤
  xofAdv xofBytes (DCpaOf α e (qShadow B))+1/2^98+(86*X+90*X):=by
  have aM:=bqy α e xofBytes B
  linarith
 have av:(Fintype.card Msg:ℝ)=2^128:=KW
 have ay:S.toScheme.pke=gamgeePKE α e xofBytes:=rfl
 rw [ay] at aj
 have au: |DU α e xofBytes hek A-1/2| =
  S.qIndCcaAdvantage (progRow (polySim ab.F (2*(2*qRow)) ab.emb ab.r) A):=by
  rw [aA];rfl
 refine ax.trans (add_le_add le_rfl (au.le.trans (aj.trans ?_)))
 unfold hopsBoundGDPB seedTerm failTerm challengeBound qccaBound
 rw [ah4,av]
 have aB:=Real.sqrt_le_sqrt (h:=show ((aa:ℝ)+1)*(2*
  (gamgeePKE α e xofBytes).qCpaAdvantage B+4*aa*(1/2^128)+2^128*
  (xofAdv xofBytes (DColl1 xofBytes)+xofAdv xofBytes DColl2+N4+1/2^24704))≤
  (aa+1)*(2*(xofAdv xofBytes (DCpaOf α e (qShadow B))+1/2^98+
   (86*X+90*X))+4*aa/2^128+2^128*
   (xofAdv xofBytes (DColl1 xofBytes)+xofAdv xofBytes DColl2+1/2^10000+
    1/2^24704)) by
  have hq:(0:ℝ)≤aa+1:=by positivity
  refine mul_le_mul_of_nonneg_left ?_ hq
  have:(4*aa*(1/2^128):ℝ)=4*aa/2^128:=by ring
  rw [this]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left aw (by norm_num)) le_rfl)
   (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl bqs) le_rfl)
    (by positivity)))
 exact add_le_add (add_le_add (le_of_eq (by ring)) (le_of_eq (by ring)))
  (mul_le_mul_of_nonneg_left aB (by norm_num))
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
theorem ag9 (F:FamSpec) (C:CoinSpec F) (α:F.S)
 (e:F.S≃ReedMuller.code F.G.m F.G.mult) (af:F.Sd→F.KeyMat) (hek:F.PKs→F.Sd)
 (δ ε aa:ℝ) (k:ℕ) (η:ℝ)
 (aD:(F.pkeC C α e).DeltaCorrect δ) (aE:F.EncClose ε) (al:F.qCollUU≤aa)
 (ax:1≤F.P.w) (ay:1≤F.P.wr) (ak:F.ii)
 (aR:2*Gamgee.Join.etaK F.P k≤η) (aQ:2*Gamgee.Join.etaC F.P k≤η):
 QCcaSearchBoundAtC F C α e af hek δ ε aa k η:=by
 have an:QCcaBoundAtC F C α e af hek δ ε aa:=
  F2 B6 B1 B0 B3 F C δ ε aa ak aE
   al α e af hek aD
 intro A aG aH aF qRow aj aJ aL aM aK aI ab aO aN B S ah au ar aB aA
 have ag:S=ab+(p0 F.P.n-p0 F.P.n*p0 F.P.n)+p0 F.P.n+η:=rfl
 have ai:0<p0 F.P.n:=by unfold p0;positivity
 have aP:=Gamgee.Join.I7 F.P.n
 have aw:=ahz (F.code α e) ax (Gamgee.Quantum.shadow (F.qSeedAvg B)) k ab
  (p0 F.P.n) aO ah ai au aB
 have av:=ahy (F.code α e) ay (Gamgee.Quantum.shadow (F.qSeedAvg B)) k ab
  (p0 F.P.n) aN ah ai ar aA
 exact an A aG aH aF qRow aj aJ aL aM aK aI S S
  (fun i ao=>(aw i ao).le.trans (by rw [ag];linarith))
  (fun j aq=>(av j aq).le.trans (by rw [ag];linarith))
section
attribute [local irreducible] Gamgee.S2D.p0
end
end Gamgee.Fam
end
section
namespace Gamgee.Fam
open Gamgee.CPA (Adversary CPA pr AdvK1 AdvC1 BKH BK BCH BC)
open Gamgee.S2D (p0 decWin decWinC lChoice lChoiceC)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC etaK etaC thrK thrC
 negK negC)
open Gamgee.Quantum (TwoStageWeights qCPAWin qMixKLazy qMixCLazy tLoss)
theorem agH (F:FamSpec) (al:F.ii) (aA:1≤F.P.w)
 (aB:1≤F.P.wr) (a b n:ℕ) (N:ℝ) (k:ℕ) (η:ℝ) (ao:F.P.a=a) (ar:F.P.b=b)
 (ay:F.P.n=n) (ai:(a:ℝ)+b=N) (aq:0<a) (au:0<b)
 (aF:2*etaK F.P k+2*etaC F.P k≤η)
 (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) {σ:Type} {c1 c2:ℕ}
 (A:CoinAdversary F.P F.Pos F.Msg σ c1 c2) {ak aj:ℕ}
 (ah:Coin ak≃CoinsK F.P k c1 c2) (ag:Coin aj≃CoinsC F.P k c1 c2)
 (aa:ℝ) (av:0<aa) (af ab:ℝ)
 (ax:mixWinK F.P.w (lChoice n aa) a (DKc (F.code α e) A k ah)≤af)
 (aw:mixWinC F.P.wr (lChoiceC n aa) b (DCc (F.code α e) A k ag)≤ab)
 (aE:af<(1-p0 n)*aa/4/(2*a)) (aD:ab<aa/4/(2*b)):
 |pr (CPA (F.code α e) A.toAdv)-1/2| <N*(aa+(p0 n-p0 n*p0 n)+η):=by
 subst ao ar ay
 have h:=Gamgee.Join.bqb (F.code α e) al aA aB A k ah ag N ai aq
  au aa av af ab ax aw aE aD
 have an:(0:ℝ)≤N:=by rw [←ai];positivity
 calc _<N*(aa+(p0 F.P.n-p0 F.P.n*p0 F.P.n)+2*etaK F.P k+2*etaC F.P k):=h
  _≤_:=mul_le_mul_of_nonneg_left (by linarith) an
theorem agJ (F:FamSpec) (ah:F.ii) (av:1≤F.P.w) (aw:1≤F.P.wr)
 (a b n:ℕ) (N:ℝ) (k:ℕ) (η:ℝ) (aj:F.P.a=a) (al:F.P.b=b) (au:F.P.n=n)
 (ag:(a:ℝ)+b=N) (ak:0<a) (an:0<b)
 (aA:2*etaK F.P k+2*etaC F.P k≤η)
 (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (W:TwoStageWeights F.P F.Pos F.Msg)
 (aa af ab:ℝ) (ao:0<aa)
 (ar:qMixKLazy F.P.w (lChoice n aa) a (searchQaccK F k α e W)≤af)
 (aq:qMixCLazy F.P.wr (lChoiceC n aa) b (searchQaccC F k α e W)≤ab)
 (ay:af<(1-p0 n)*aa/4*tLoss n (p0 n)/(2*a))
 (ax:ab<aa/4*tLoss n (p0 n)/(2*b)):
 |(qCPAWin W (F.code α e)).toReal-1/2| <N*(aa+(p0 n-p0 n*p0 n)+p0 n+η):=by
 subst aj al au
 have h:=bpr F ah av aw ak an α e W k _ _ le_rfl le_rfl aa af ab ao ar
  aq ay ax
 rw [ag] at h
 have ai:(0:ℝ)≤N:=by rw [←ag];positivity
 calc _<N*(aa+(p0 F.P.n-p0 F.P.n*p0 F.P.n)+p0 F.P.n+2*etaK F.P k+
  2*etaC F.P k):=h
  _≤_:=mul_le_mul_of_nonneg_left (by linarith) ai
section
attribute [local irreducible] Gamgee.S2D.p0
open Gamgee.CPA (P128 Pos128 Msg128 code128)
end
end Gamgee.Fam
end
section
open Finset
set_option exponentiation.threshold 600
namespace Gamgee.Sampler
def AV (n w k:ℕ):ℕ:= ∑j∈Finset.range w,((n-j)*cmax n k j-2^k)
theorem bwp (n k j:ℕ):
 ((n-j:ℕ):ℝ)*(cmax n k j:ℝ)/2^k≤
  1+(((n-j)*cmax n k j-2^k:ℕ):ℝ)/2^k:=by
 have aa:(0:ℝ)<2^k:=by positivity
 have ab:(n-j)*cmax n k j≤2^k+((n-j)*cmax n k j-2^k):=by omega
 have af:((n-j:ℕ):ℝ)*(cmax n k j:ℝ)≤
  2^k+(((n-j)*cmax n k j-2^k:ℕ):ℝ):=by exact_mod_cast ab
 rw [div_le_iff₀ aa,add_mul,one_mul,div_mul_cancel₀ _ aa.ne']
 exact af
theorem bwf (n w k:ℕ):U n w k≤Real.exp ((AV n w k:ℝ)/2^k):=by
 unfold U AV
 rw [Fin.prod_univ_eq_prod_range (fun j=>((n-j:ℕ):ℝ)*(cmax n k j:ℝ)/2^k) w,
  Nat.cast_sum,Finset.sum_div,Real.exp_sum]
 refine prod_le_prod₀ (fun j _=>by positivity) (fun j _=>?_)
 refine (bwp n k j).trans ?_
 rw [add_comm]
 exact Real.add_one_le_exp _
set_option linter.unusedVariables false in
theorem Gu (n w k r : ℕ) (aj : w ≤ n) (h : r * AV n w k ≤ 2 ^ k) :
 U n w k ^ r - 1 ≤
  (r * AV n w k : ℝ) / 2 ^ k * (1 + (r * AV n w k : ℝ) / 2 ^ k) := by
 have ab : (0 : ℝ) < 2 ^ k := by positivity
 set s : ℝ := (r * AV n w k : ℝ) / 2 ^ k with aa
 have ag : 0 ≤ s := by positivity
 have ah : s ≤ 1 := by
  rw [aa, div_le_one ab]; exact_mod_cast h
 have ai : U n w k ^ r ≤ Real.exp s := by
  calc U n w k ^ r ≤ Real.exp ((AV n w k : ℝ) / 2 ^ k) ^ r :=
   pow_le_pow_left₀ (U_nonneg n w k) (bwf n w k) r
   _ = Real.exp s := by
    rw [← Real.exp_natCast_mul, aa, mul_div_assoc]
 have af : |Real.exp s - 1 - s| ≤ s ^ 2 :=
  Real.abs_exp_sub_one_sub_id_le (by rw [abs_of_nonneg ag]; exact ah)
 have := (abs_le.mp af).2
 nlinarith
theorem Gv:AV 49152 98 224=2849326:=by decide+kernel
theorem Gw:AV 82944 130 288=5731798:=by decide+kernel
theorem W5:Gamgee.Sampler.U 49152 98 224^240≤1+1/2^194:=by
 have h:=Gu 49152 98 224 240 (by norm_num)
  (by rw [Gv];norm_num)
 rw [Gv] at h
 have aa:((240:ℕ)*(2849326:ℕ):ℝ)/2^224*
  (1+((240:ℕ)*(2849326:ℕ):ℝ)/2^224)≤1/2^194:=by norm_num
 linarith
theorem W6:Gamgee.Sampler.U 82944 130 288^336≤1+1/2^257:=by
 have h:=Gu 82944 130 288 336 (by norm_num)
  (by rw [Gw];norm_num)
 rw [Gw] at h
 have aa:((336:ℕ)*(5731798:ℕ):ℝ)/2^288*
  (1+((336:ℕ)*(5731798:ℕ):ℝ)/2^288)≤1/2^257:=by norm_num
 linarith
theorem bwl:Gamgee.Sampler.U 49152 98 224^256-1≤
 ((256:ℕ)*(2849326:ℕ):ℝ)/2^224*
  (1+((256:ℕ)*(2849326:ℕ):ℝ)/2^224):=by
 have h:=Gu 49152 98 224 256 (by norm_num)
  (by rw [Gv];norm_num)
 rwa [Gv] at h
theorem bwm:Gamgee.Sampler.U 82944 130 288^256-1≤
 ((256:ℕ)*(5731798:ℕ):ℝ)/2^288*
  (1+((256:ℕ)*(5731798:ℕ):ℝ)/2^288):=by
 have h:=Gu 82944 130 288 256 (by norm_num)
  (by rw [Gw];norm_num)
 rwa [Gw] at h
end Gamgee.Sampler
namespace Gamgee.Join
open Gamgee.CPA (Params)
theorem bp6 (P:Params) (ab:P.n=49152) (af:P.wr=98) (aa:P.b=120):
 etaC P 224≤1/2^194:=by
 unfold etaC
 rw [ab,af,aa]
 have:=Gamgee.Sampler.W5
 norm_num at this⊢
 linarith
theorem bp8 (P:Params) (ah:P.n=49152) (ai:P.w=98) (aj:P.wr=98)
 (af:P.a=128) (ag:P.b=120):etaK P 224≤1/2^193:=by
 unfold etaK
 rw [ah,ai,aj,af,ag]
 have aa:=Gamgee.Sampler.Gu 49152 98 224 240 (by norm_num)
  (by rw [Gamgee.Sampler.Gv];norm_num)
 have ab:=Gamgee.Sampler.bwl
 rw [Gamgee.Sampler.Gv] at aa
 have ak:((256:ℕ)*(2849326:ℕ):ℝ)/2^224*
  (1+((256:ℕ)*(2849326:ℕ):ℝ)/2^224)+
  ((240:ℕ)*(2849326:ℕ):ℝ)/2^224*
   (1+((240:ℕ)*(2849326:ℕ):ℝ)/2^224)≤1/2^193:=by norm_num
 norm_num only [Nat.reduceMul] at aa ab⊢
 linarith
theorem bp7 (P:Params) (ab:P.n=82944) (af:P.wr=130) (aa:P.b=168):
 etaC P 288≤1/2^257:=by
 unfold etaC
 rw [ab,af,aa]
 have:=Gamgee.Sampler.W6
 norm_num at this⊢
 linarith
theorem bp9 (P:Params) (ah:P.n=82944) (ai:P.w=130) (aj:P.wr=130)
 (af:P.a=128) (ag:P.b=168):etaK P 288≤1/2^256:=by
 unfold etaK
 rw [ah,ai,aj,af,ag]
 have aa:=Gamgee.Sampler.Gu 82944 130 288 336 (by norm_num)
  (by rw [Gamgee.Sampler.Gw];norm_num)
 have ab:=Gamgee.Sampler.bwm
 rw [Gamgee.Sampler.Gw] at aa
 have ak:((256:ℕ)*(5731798:ℕ):ℝ)/2^288*
  (1+((256:ℕ)*(5731798:ℕ):ℝ)/2^288)+
  ((336:ℕ)*(5731798:ℕ):ℝ)/2^288*
   (1+((336:ℕ)*(5731798:ℕ):ℝ)/2^288)≤1/2^256:=by norm_num
 norm_num only [Nat.reduceMul] at aa ab⊢
 linarith
end Gamgee.Join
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
theorem B7:spec192.ii:=
 Vm spec192 fun _ _ aa ab=>Gamgee.DFR.M1 (Prod.ext ab aa)
theorem F4:spec192.EncClose (1/2^194):=by
 have h:=U3 G192 (by decide) (by decide) Concrete.GF256 Concrete.GF256 id id
  (fun _=>rfl) 256 512 192 28
 have aa:Gamgee.Sampler.U G192.n G192.wr (8*28)^(2*(G192.n1*G192.c))=
  Gamgee.Sampler.U 49152 98 224^240:=by
  rw [show G192.n=49152 from rfl,show G192.wr=98 from rfl,show 8*28=224 from rfl,
   show 2*(G192.n1*G192.c)=240 from rfl]
 have ab:=Gamgee.Sampler.W5
 exact fun D=>(h D).trans (by rw [aa];linarith)
theorem I2:spec192.qCollUU≤1/2^10000:=
 ag3 G192 (by decide) (by decide) Concrete.GF256 Concrete.GF256 id id (fun _=>rfl)
  256 512 192 28 (by decide) (by decide) (by decide)
theorem bnZ:
 (1+1/2^194:ℝ)*(2:ℝ)^(-(206736:ℝ)/1000)≤(2:ℝ)^(-(206735:ℝ)/1000):=by
 have aa:(0:ℝ)<2:=by norm_num
 have af:(2:ℝ)^(-(206735:ℝ)/1000)=
  (2:ℝ)^((1:ℝ)/1000)*(2:ℝ)^(-(206736:ℝ)/1000):=by
  rw [←Real.rpow_add aa];norm_num
 have ab:(1+1/2^194:ℝ)≤(2:ℝ)^((1:ℝ)/1000):=by
  rw [Real.rpow_def_of_pos aa]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have:=Real.log_two_gt_d9
  nlinarith
 rw [af]
 exact mul_le_mul_of_nonneg_right ab (by positivity)
open Classical in
theorem bpL:pr ((unif spec192.EncBytes).bind spec192.DBad)≤
 (2:ℝ)^(-(206735:ℝ)/1000):=by
 have aa:=ag0 G192 (by decide) (by decide) Concrete.GF256 Concrete.GF256 id id
  (fun _=>rfl) 256 512 192 28
 dsimp only at aa
 have ab:Gamgee.Sampler.U G192.n G192.wr (8*28)^(2*G192.c*G192.n1)=
  Gamgee.Sampler.U 49152 98 224^240:=by
  rw [show G192.n=49152 from rfl,show G192.wr=98 from rfl,show 8*28=224 from rfl,
   show 2*G192.c*G192.n1=240 from rfl]
 rw [ab] at aa
 exact aa.trans ((mul_le_mul Gamgee.Sampler.W5 Gamgee.DFR.MZ
  (DFR.xF _) (by positivity)).trans bnZ)
theorem I1 (α:Concrete.GF256) (aa:orderOf α=255)
 (e:Concrete.GF256≃ReedMuller.code 7 3) (C:CoinSpec spec192):
 (spec192.pkeC C α e).DeltaCorrect (C.adv spec192.DBad+(2:ℝ)^(-(206735:ℝ)/1000)):=by
 have h:=spec192.afx (Concrete.Af aa)
  (Concrete.Ag aa 40 (by norm_num)) (by decide) (by decide) e C
 unfold ExplicitCoinPKE.DeltaCorrect at h⊢
 exact h.trans (by linarith [bpL])
theorem agB:Gamgee.Join.etaK spec192.P 224≤1/2^193:=
 Gamgee.Join.bp8 spec192.P rfl rfl rfl rfl rfl
theorem agz:Gamgee.Join.etaC spec192.P 224≤1/2^194:=
 Gamgee.Join.bp6 spec192.P rfl rfl rfl
theorem bpI : (Fintype.card spec192.Msg : ℝ) = 2 ^ 192 := by
 have h : Fintype.card spec192.Msg = 2 ^ 192 := by
  show Fintype.card (Fin 24 → Concrete.GF256) = 2 ^ 192
  rw [Fintype.card_fun, Concrete.RB, Fintype.card_fin]; norm_num
 rw [h]; norm_num
theorem boc:Gamgee192Cca:=by
 intro α aq e aw hek xofBytes A av au qRow aj ah ak af ab ai ag
 have ar:(spec192.pke α e xofBytes).DeltaCorrect
  (spec192.xofAdv xofBytes spec192.DBad+(2:ℝ)^(-(206735:ℝ)/1000)):=
  I1 α aq e (spec192.seedCoins xofBytes)
 have aa:=spec192.Nr (1/2^194) F4 B7 α e aw hek
  xofBytes _ ar A av au qRow aj ah ak af ab ai ag
 have al:((spec192.P.a:ℕ):ℝ)=128:=by rw [show spec192.P.a=128 from rfl];norm_num
 have an:((spec192.P.b:ℕ):ℝ)=120:=by rw [show spec192.P.b=120 from rfl];norm_num
 have ao:spec192.saltBits=192:=rfl
 rw [al,an,ao,bpI] at aa
 exact aa
theorem bod:Gamgee192QCca:=by
 intro α aa e ab hek xofBytes
 exact F2 B6 B1 B0 B3 spec192
  (spec192.seedCoins xofBytes) _ _ _ B7 F4 I2 α e ab
  hek (I1 α aa e _)
theorem boe:Gamgee192QCcaDepth:=by
 intro α aa e ab hek xofBytes
 exact DR spec192 (spec192.seedCoins xofBytes) _ _ _ B7
  F4 I2 α e ab hek (I1 α aa e _)
theorem ahC (α:Concrete.GF256) (aa:orderOf α=255)
 (e:Concrete.GF256≃ReedMuller.code 7 3):
 (spec192.pkeC spec192.byteCoins α e).DeltaCorrect ((2:ℝ)^(-(206735:ℝ)/1000)):=by
 have h:=I1 α aa e spec192.byteCoins
 rwa [CoinSpec.AE,zero_add] at h
theorem bof:Gamgee192QCcaMerged:=by
 intro α ab e aa hek
 exact Vf spec192 α e aa hek _ _ _
  (F2 B6 B1 B0 B3 spec192
   spec192.byteCoins _ _ _ B7 F4 I2 α e aa hek
   (ahC α ab e))
theorem bMG:Gamgee192QCcaMergedDepth:=by
 intro α aa e ab hek
 exact DR spec192 spec192.byteCoins _ _ _ B7 F4
  I2 α e ab hek (ahC α aa e)
section
attribute [local irreducible] Gamgee.S2D.p0
open Gamgee.CPA (AdvK1 AdvC1)
open Gamgee.S2D (p0 decWin decWinC lChoice lChoiceC)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC thrK thrC negK negC)
open Gamgee.Quantum (TwoStageWeights qCPAWin qMixKLazy qMixCLazy tLoss)
theorem Vr : 1 ≤ spec192.P.w := by decide
theorem Vs : 1 ≤ spec192.P.wr := by decide
theorem bpK:2*Gamgee.Join.etaK spec192.P 224≤1/2^192:=
 le_trans (mul_le_mul_of_nonneg_left agB (by norm_num)) (by norm_num)
theorem bpJ:2*Gamgee.Join.etaC spec192.P 224≤1/2^192:=
 le_trans (mul_le_mul_of_nonneg_left agz (by norm_num)) (by norm_num)
theorem ahD:
 2*Gamgee.Join.etaK spec192.P 224+2*Gamgee.Join.etaC spec192.P 224≤1/2^191:=by
 have ab:=agB
 have aa:=agz
 norm_num at ab aa⊢
 linarith
theorem bMJ:Gamgee192QCcaSearch:=fun α aa e ab hek xofBytes=>
 ag9 spec192 (spec192.seedCoins xofBytes) α e ab hek _ _ _ 224 _
  (I1 α aa e _) F4 I2 Vr Vs
  B7 bpK bpJ
set_option maxRecDepth 4000 in
set_option linter.constructorNameAsVariable false in
theorem bME (α:Concrete.GF256)
 (e:Concrete.GF256≃ReedMuller.code 7 3) {σ:Type} {c1 c2:ℕ}
 (A:CoinAdversary spec192.P spec192.Pos spec192.Msg σ c1 c2) {aj ai:ℕ}
 (ah:Coin aj≃CoinsK spec192.P 224 c1 c2) (ag:Coin ai≃CoinsC spec192.P 224 c1 c2)
 (aa:ℝ) (ak:0<aa) (af ab:ℝ)
 (an:mixWinK spec192.P.w (lChoice 49152 aa) 128 (DKc (spec192.code α e) A 224 ah)≤af)
 (al:mixWinC spec192.P.wr (lChoiceC 49152 aa) 120 (DCc (spec192.code α e) A 224 ag)≤ab)
 (aq:af<(1-p0 49152)*aa/4/(2*128)) (ao:ab<aa/4/(2*120)):
 |pr (CPA (spec192.code α e) A.toAdv)-1/2| <
  248*(aa+(p0 49152-p0 49152*p0 49152)+1/2^191):=
 agH spec192 B7 Vr Vs 128 120 49152 248 224
  (1/2^191) rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) ahD α e A ah ag
  aa ak af ab an al (by exact_mod_cast aq) (by exact_mod_cast ao)
set_option maxRecDepth 4000 in
set_option linter.constructorNameAsVariable false in
theorem bMK (α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 3)
 (W:TwoStageWeights spec192.P spec192.Pos spec192.Msg) (aa af ab:ℝ) (ai:0<aa)
 (ak:qMixKLazy spec192.P.w (lChoice 49152 aa) 128 (searchQaccK spec192 224 α e W)≤af)
 (aj:qMixCLazy spec192.P.wr (lChoiceC 49152 aa) 120 (searchQaccC spec192 224 α e W)≤ab)
 (an:af<(1-p0 49152)*aa/4*tLoss 49152 (p0 49152)/(2*128))
 (al:ab<aa/4*tLoss 49152 (p0 49152)/(2*120)):
 |(qCPAWin W (spec192.code α e)).toReal-1/2| <
  248*(aa+(p0 49152-p0 49152*p0 49152)+p0 49152+1/2^191):=by
 have ag:((128:ℕ):ℝ)=128:=by norm_num
 have ah:((120:ℕ):ℝ)=120:=by norm_num
 exact agJ spec192 B7 Vr Vs 128 120 49152 248 224
  (1/2^191) rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) ahD α e W
  aa af ab ai ak aj (by rw [ag];with_reducible exact an) (by rw [ah];with_reducible exact al)
end
end Gamgee.Fam
end
section
namespace Gamgee.DFR.dz
open Gamgee.DFR Finset
def DB (w:ℕ):ℕ:=Ip.getD (Iu.getD w 0) 0
theorem bi6 (d:Idx) (k:ℕ) (aa:k<8):
 sig gamgee256 d (ml k)=(eJ.getD (Iu.getD (vr d).val 0) []).getD k 0:=by
 rw [bi5 d k aa]
 exact bie (vr d) ⟨k,aa⟩
theorem biZ:
 ∑d:Idx,((DB (vr d).val:ℕ):ℝ)/2^160≤zu:=by
 have aa:Set.InjOn (vr) (univ:Finset Idx):=fun a _ b _ h=>bjY h
 rw [←Finset.sum_image (f:=fun w:Fin 254=>((DB w.val:ℕ):ℝ)/2^160) aa]
 refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
  (fun _ _ _=>by positivity)) (le_of_eq ?_)
 have ht:((List.range 254).map DB).sum=118701193495580256844287172732190630374466:=
  bi0
 rw [←Finset.sum_div,Fin.sum_univ_eq_sum_range (fun w=>((DB w:ℕ):ℝ)),←Nat.cast_sum,
  ←list_range_sum_nat,ht]
 unfold zu
 norm_num
where
 list_range_sum_nat: ∀(n:ℕ),((List.range n).map DB).sum= ∑i∈range n,DB i:=by
  intro n
  induction n with
  |zero=>simp
  |succ n ab=>rw [List.range_succ,List.map_append,List.sum_append,ab,Finset.sum_range_succ];simp
theorem bi3:Iw gamgee256 vw 13 zu:=by
 refine ⟨fun d=>((DB (vr d).val:ℕ):ℝ)/2^160,biZ,fun d=>⟨by positivity,?_⟩⟩
 have aa:=bjZ (vr d)
 exact bh_ (ady d) (TT d) (bi6 d) (bh5 _ aa)
end Gamgee.DFR.dz
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller Asym
theorem Um:0≤vw:=by unfold vw;norm_num
theorem Ul:vw≤1/2:=by unfold vw;norm_num
theorem bk_:0<vw:=by unfold vw;norm_num
theorem bk9:vw<1:=by unfold vw;norm_num
theorem bks: ∀x:ℕ,x<40→
 ∃p∈BS (MY 39),p.1<(x:ℤ)∧x≤p.2:=by decide
theorem bkP: ∀x:ℕ,x<261→
 ∃p∈BS (M3 39 130),p.1<(x:ℤ)∧x≤p.2:=by decide+kernel
theorem blc:FI gamgee256 13:=by
 intro d S
 have hact:=dz.ady d
 have ah:wG gamgee256 d S<40:=by
  have:=TV gamgee256 d S
  rw [hact,Finset.card_univ,Fintype.card_fin] at this
  have an:gamgee256.c=3:=rfl
  omega
 obtain ⟨ak,ai,aa,ab⟩:=bkP (Tmax gamgee256 d S)
  (Nat.lt_succ_of_le (T8 gamgee256 d S))
 obtain ⟨al,aj,af,ag⟩:=bks _ ah
 refine ⟨(ak,al),?_,aa,ab,af,ag⟩
 unfold uX
 rw [hact,Finset.card_univ,Fintype.card_fin]
 exact List.mem_product.mpr ⟨ai,aj⟩
theorem bko:ConditionalTilt gamgee256 vw 13:=
 aeF gamgee256 Um Ul 13 M1
  fun d=>⟨by rw [dz.TT d];decide,by rw [dz.TT d];decide⟩
theorem bkh:prob (BAD (P:=gamgee256) 12)≤(2:ℝ)^(-(265415:ℝ)/1000):=by
 have h:prob (BAD (P:=gamgee256) 12)≤(gamgee256.n1.choose 13:ℝ)*zu^13:=
  Ub gamgee256 (q:=vw) (Rtot:=zu) 12
   (Na gamgee256 (by decide) _)
   (MX gamgee256 _) (M6 gamgee256 _)
   (M5 gamgee256 bk_ bk9 _) blc bko
   (M4 gamgee256 Um Ul _)
   (MW gamgee256 Um Ul)
   (Un gamgee256 vw 13 (by norm_num) (by decide) (by decide))
   dz.bi3
 exact h.trans bkB
theorem M0:prob (Asym.GBAD G256 ((G256.n1-G256.k)/2))≤
 (2:ℝ)^(-(265415:ℝ)/1000):=
 bkh
theorem bMu (α : Concrete.GF256) (aa : orderOf α = 255)
 (e : Concrete.GF256 ≃ ReedMuller.code 7 3) (M : Matrix (Fin 82944) (Fin 82944) (ZMod 2))
 (ab : Fin 32 → Concrete.GF256) :
 prob (Asym.GFAIL G256 α e M ab) ≤ (2 : ℝ) ^ (-(265415 : ℝ) / 1000) :=
 (zv fun ω h => Ah G256 (Concrete.Af aa)
  (Concrete.Ag aa 56 (by norm_num)) (by decide) (by decide) e M ab ω h).trans M0
theorem bMr (α : Concrete.GF256) (aa : orderOf α = 255) :
 (∀ ab : Ω G256.toSpace → PMF (GChoice G256 Concrete.GF256),
  avg (fun ω => ((ab ω).toOuterMeasure {x | Asym.GFAIL G256 α x.1 x.2.1 x.2.2 ω}).toReal) ≤
   (2 : ℝ) ^ (-(265415 : ℝ) / 1000)) ∧
 (∀ (e : Key G256.toSpace → Concrete.GF256 ≃ ReedMuller.code 7 3)
  (M : Key G256.toSpace → Matrix (Fin 82944) (Fin 82944) (ZMod 2)),
  avg (fun K : Key G256.toSpace => Finset.univ.sup' Finset.univ_nonempty
   fun af : Fin 32 → Concrete.GF256 =>
    prob fun β : Fin 56 → Blk G256.toSpace => Asym.GFAIL G256 α (e K) (M K) af (K, β)) ≤
   (2 : ℝ) ^ (-(265415 : ℝ) / 1000)) :=
 ⟨fun ab => (abq G256 (Concrete.Af aa)
  (Concrete.Ag aa 56 (by norm_num)) (by decide) (by decide) ab).trans M0,
  fun e M => (abo G256 (Concrete.Af aa)
   (Concrete.Ag aa 56 (by norm_num)) (by decide) (by decide) e M).trans M0⟩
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
theorem B8:spec256.ii:=
 Vm spec256 fun _ _ aa ab=>Gamgee.DFR.M1 (Prod.ext ab aa)
theorem F5:spec256.EncClose (1/2^257):=by
 have h:=U3 G256 (by decide) (by decide) Concrete.GF256 Concrete.GF256 id id
  (fun _=>rfl) 256 512 256 36
 have aa:Gamgee.Sampler.U G256.n G256.wr (8*36)^(2*(G256.n1*G256.c))=
  Gamgee.Sampler.U 82944 130 288^336:=by
  rw [show G256.n=82944 from rfl,show G256.wr=130 from rfl,show 8*36=288 from rfl,
   show 2*(G256.n1*G256.c)=336 from rfl]
 have ab:=Gamgee.Sampler.W6
 exact fun D=>(h D).trans (by rw [aa];linarith)
theorem I4:spec256.qCollUU≤1/2^10000:=
 ag3 G256 (by decide) (by decide) Concrete.GF256 Concrete.GF256 id id (fun _=>rfl)
  256 512 256 36 (by decide) (by decide) (by decide)
theorem bn0:
 (1+1/2^257:ℝ)*(2:ℝ)^(-(265415:ℝ)/1000)≤(2:ℝ)^(-(265414:ℝ)/1000):=by
 have aa:(0:ℝ)<2:=by norm_num
 have af:(2:ℝ)^(-(265414:ℝ)/1000)=
  (2:ℝ)^((1:ℝ)/1000)*(2:ℝ)^(-(265415:ℝ)/1000):=by
  rw [←Real.rpow_add aa];norm_num
 have ab:(1+1/2^257:ℝ)≤(2:ℝ)^((1:ℝ)/1000):=by
  rw [Real.rpow_def_of_pos aa]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have:=Real.log_two_gt_d9
  nlinarith
 rw [af]
 exact mul_le_mul_of_nonneg_right ab (by positivity)
open Classical in
theorem bpP:pr ((unif spec256.EncBytes).bind spec256.DBad)≤
 (2:ℝ)^(-(265414:ℝ)/1000):=by
 have aa:=ag0 G256 (by decide) (by decide) Concrete.GF256 Concrete.GF256 id id
  (fun _=>rfl) 256 512 256 36
 dsimp only at aa
 have ab:Gamgee.Sampler.U G256.n G256.wr (8*36)^(2*G256.c*G256.n1)=
  Gamgee.Sampler.U 82944 130 288^336:=by
  rw [show G256.n=82944 from rfl,show G256.wr=130 from rfl,show 8*36=288 from rfl,
   show 2*G256.c*G256.n1=336 from rfl]
 rw [ab] at aa
 exact aa.trans ((mul_le_mul Gamgee.Sampler.W6 Gamgee.DFR.M0
  (DFR.xF _) (by positivity)).trans bn0)
theorem I3 (α:Concrete.GF256) (aa:orderOf α=255)
 (e:Concrete.GF256≃ReedMuller.code 7 3) (C:CoinSpec spec256):
 (spec256.pkeC C α e).DeltaCorrect (C.adv spec256.DBad+(2:ℝ)^(-(265414:ℝ)/1000)):=by
 have h:=spec256.afx (Concrete.Af aa)
  (Concrete.Ag aa 56 (by norm_num)) (by decide) (by decide) e C
 unfold ExplicitCoinPKE.DeltaCorrect at h⊢
 exact h.trans (by linarith [bpP])
theorem agC:Gamgee.Join.etaK spec256.P 288≤1/2^256:=
 Gamgee.Join.bp9 spec256.P rfl rfl rfl rfl rfl
theorem agA:Gamgee.Join.etaC spec256.P 288≤1/2^257:=
 Gamgee.Join.bp7 spec256.P rfl rfl rfl
theorem bpM : (Fintype.card spec256.Msg : ℝ) = 2 ^ 256 := by
 have h : Fintype.card spec256.Msg = 2 ^ 256 := by
  show Fintype.card (Fin 32 → Concrete.GF256) = 2 ^ 256
  rw [Fintype.card_fun, Concrete.RB, Fintype.card_fin]; norm_num
 rw [h]; norm_num
theorem bog:Gamgee256Cca:=by
 intro α aq e aw hek xofBytes A av au qRow aj ah ak af ab ai ag
 have ar:(spec256.pke α e xofBytes).DeltaCorrect
  (spec256.xofAdv xofBytes spec256.DBad+(2:ℝ)^(-(265414:ℝ)/1000)):=
  I3 α aq e (spec256.seedCoins xofBytes)
 have aa:=spec256.Nr (1/2^257) F5 B8 α e aw hek
  xofBytes _ ar A av au qRow aj ah ak af ab ai ag
 have al:((spec256.P.a:ℕ):ℝ)=128:=by rw [show spec256.P.a=128 from rfl];norm_num
 have an:((spec256.P.b:ℕ):ℝ)=168:=by rw [show spec256.P.b=168 from rfl];norm_num
 have ao:spec256.saltBits=256:=rfl
 rw [al,an,ao,bpM] at aa
 exact aa
theorem boh:Gamgee256QCca:=by
 intro α aa e ab hek xofBytes
 exact F2 B6 B1 B0 B3 spec256
  (spec256.seedCoins xofBytes) _ _ _ B8 F5 I4 α e ab
  hek (I3 α aa e _)
theorem boi:Gamgee256QCcaDepth:=by
 intro α aa e ab hek xofBytes
 exact DR spec256 (spec256.seedCoins xofBytes) _ _ _ B8
  F5 I4 α e ab hek (I3 α aa e _)
theorem ahE (α:Concrete.GF256) (aa:orderOf α=255)
 (e:Concrete.GF256≃ReedMuller.code 7 3):
 (spec256.pkeC spec256.byteCoins α e).DeltaCorrect ((2:ℝ)^(-(265414:ℝ)/1000)):=by
 have h:=I3 α aa e spec256.byteCoins
 rwa [CoinSpec.AE,zero_add] at h
theorem boj:Gamgee256QCcaMerged:=by
 intro α ab e aa hek
 exact Vf spec256 α e aa hek _ _ _
  (F2 B6 B1 B0 B3 spec256
   spec256.byteCoins _ _ _ B8 F5 I4 α e aa hek
   (ahE α ab e))
theorem bMO:Gamgee256QCcaMergedDepth:=by
 intro α aa e ab hek
 exact DR spec256 spec256.byteCoins _ _ _ B8 F5
  I4 α e ab hek (ahE α aa e)
section
attribute [local irreducible] Gamgee.S2D.p0
open Gamgee.CPA (AdvK1 AdvC1)
open Gamgee.S2D (p0 decWin decWinC lChoice lChoiceC)
open Gamgee.Join (CoinAdversary Coin CoinsK CoinsC DKc DCc mixWinK mixWinC thrK thrC negK negC)
open Gamgee.Quantum (TwoStageWeights qCPAWin qMixKLazy qMixCLazy tLoss)
theorem Vu : 1 ≤ spec256.P.w := by decide
theorem Vv : 1 ≤ spec256.P.wr := by decide
theorem bpO:2*Gamgee.Join.etaK spec256.P 288≤1/2^255:=
 le_trans (mul_le_mul_of_nonneg_left agC (by norm_num)) (by norm_num)
theorem bpN:2*Gamgee.Join.etaC spec256.P 288≤1/2^255:=
 le_trans (mul_le_mul_of_nonneg_left agA (by norm_num)) (by norm_num)
theorem ahF:
 2*Gamgee.Join.etaK spec256.P 288+2*Gamgee.Join.etaC spec256.P 288≤1/2^254:=by
 have ab:=agC
 have aa:=agA
 norm_num at ab aa⊢
 linarith
theorem bMR:Gamgee256QCcaSearch:=fun α aa e ab hek xofBytes=>
 ag9 spec256 (spec256.seedCoins xofBytes) α e ab hek _ _ _ 288 _
  (I3 α aa e _) F5 I4 Vu Vv
  B8 bpO bpN
set_option maxRecDepth 4000 in
set_option linter.constructorNameAsVariable false in
theorem bMM (α:Concrete.GF256)
 (e:Concrete.GF256≃ReedMuller.code 7 3) {σ:Type} {c1 c2:ℕ}
 (A:CoinAdversary spec256.P spec256.Pos spec256.Msg σ c1 c2) {aj ai:ℕ}
 (ah:Coin aj≃CoinsK spec256.P 288 c1 c2) (ag:Coin ai≃CoinsC spec256.P 288 c1 c2)
 (aa:ℝ) (ak:0<aa) (af ab:ℝ)
 (an:mixWinK spec256.P.w (lChoice 82944 aa) 128 (DKc (spec256.code α e) A 288 ah)≤af)
 (al:mixWinC spec256.P.wr (lChoiceC 82944 aa) 168 (DCc (spec256.code α e) A 288 ag)≤ab)
 (aq:af<(1-p0 82944)*aa/4/(2*128)) (ao:ab<aa/4/(2*168)):
 |pr (CPA (spec256.code α e) A.toAdv)-1/2| <
  296*(aa+(p0 82944-p0 82944*p0 82944)+1/2^254):=
 agH spec256 B8 Vu Vv 128 168 82944 296 288
  (1/2^254) rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) ahF α e A ah ag
  aa ak af ab an al (by exact_mod_cast aq) (by exact_mod_cast ao)
set_option maxRecDepth 4000 in
set_option linter.constructorNameAsVariable false in
theorem bMS (α:Concrete.GF256) (e:Concrete.GF256≃ReedMuller.code 7 3)
 (W:TwoStageWeights spec256.P spec256.Pos spec256.Msg) (aa af ab:ℝ) (ai:0<aa)
 (ak:qMixKLazy spec256.P.w (lChoice 82944 aa) 128 (searchQaccK spec256 288 α e W)≤af)
 (aj:qMixCLazy spec256.P.wr (lChoiceC 82944 aa) 168 (searchQaccC spec256 288 α e W)≤ab)
 (an:af<(1-p0 82944)*aa/4*tLoss 82944 (p0 82944)/(2*128))
 (al:ab<aa/4*tLoss 82944 (p0 82944)/(2*168)):
 |(qCPAWin W (spec256.code α e)).toReal-1/2| <
  296*(aa+(p0 82944-p0 82944*p0 82944)+p0 82944+1/2^254):=by
 have ag:((128:ℕ):ℝ)=128:=by norm_num
 have ah:((168:ℕ):ℝ)=168:=by norm_num
 exact agJ spec256 B8 Vu Vv 128 168 82944 296 288
  (1/2^254) rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) ahF α e W
  aa af ab ai ak aj (by rw [ag];with_reducible exact an) (by rw [ah];with_reducible exact al)
end
end Gamgee.Fam
end
section
open Gamgee.CPA (Params P128)
namespace Gamgee.Fam
theorem NP (P:Params) (cb R E Q:ℕ) (af:0<P.w) (hQ:v3 P cb=Q)
 (h:(2*P.a*P.w+R).descFactorial (R+1)*Q^(R+1)*2^E≤
  (R+1).factorial*(2^(8*cb))^(R+1)):
 keyFail P cb (2*P.a*P.w+R)≤1/2^E:=by
 refine (boA P cb R af).trans ?_
 set L:=2*P.a*P.w+R
 have aa:L.choose (R+1)*Q^(R+1)*2^E≤(2^(8*cb))^(R+1):=by
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos (R+1))
  calc (R+1).factorial*(L.choose (R+1)*Q^(R+1)*2^E)
   =(R+1).factorial*L.choose (R+1)*Q^(R+1)*2^E:=by ring
   _≤_:=h
 have ab:(L.choose (R+1):ℝ)*(Q:ℝ)^(R+1)*2^E≤((2:ℝ)^(8*cb))^(R+1):=by
  exact_mod_cast aa
 unfold U5
 rw [hQ,div_pow,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
 exact ab
theorem keyFail_P128:keyFail P128 3 (2*86*66+1000)≤1/2^3471:=
 NP P128 3 1000 3471 47335 (by decide) (by decide+kernel) (by decide+kernel)
theorem bMZ:keyFail spec128.P 3 (2*86*66+1000)≤1/2^3471:=
 NP spec128.P 3 1000 3471 47335 (by decide+kernel) (by decide+kernel)
  (by decide+kernel)
theorem bM0:keyFail spec192.P 3 (2*128*98+1000)≤1/2^2296:=
 NP spec192.P 3 1000 2296 49461 (by decide+kernel) (by decide+kernel)
  (by decide+kernel)
theorem bM1:keyFail spec256.P 3 (2*128*130+1000)≤1/2^1000:=
 NP spec256.P 3 1000 1000 48586 (by decide+kernel) (by decide+kernel)
  (by decide+kernel)
end Gamgee.Fam
namespace Gamgee.CCA
open Gamgee.Fam (KeyCands prgAdv keyD1 keyDI keyD3 keyFail_P128)
end Gamgee.CCA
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
def blz:Prop:=
 ∀(F:FamSpec) (r:ℕ),8≤r→F.G=famParams r→ ∀(C:CoinSpec F),
  F.saltBits=128*r→Fintype.card F.MsgSym=256→
  ∀(α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult) (aj:F.Sd→F.KeyMat)
   (hek:F.PKs→F.Sd),
  QCcaDepthBoundAtC F C α e aj hek (famBound r) (1/2^(60*r+38))
   (1/2^(10000*r))→
  ∀(A:SQAdversaryC F C.R) (k d af ag aa qRow:ℕ) (P:F.qSChal→PSRun F C.R k),
  0<k→af≤d→ag≤d→aa≤d→FamPresents A P→
  (∀an,(P an).QueryBounded af ag aa)→
  A.QueryBounded (k*af) (k*ag) (k*aa) qRow→
  ∀(ao:PolyTable F.qJIn C.R) (aq:PolyTable (Ciphertext F.CT F.Salt) F.Sd)
   (ai:PolyTable F.qRIn F.Sd) (ah:PolyTable F.qJIn (F.Sd×C.R))
   (ab:PolyTable F.qRowIn F.qRowVal) (c K:ℝ),0≤c→0≤K→ ∀(al ak:ℝ),
  let B:=(F.kemC C α e hek).qCpaReduction
   (polyBSim (k*af) (k*ag) (k*aa) ao aq ai ah)
   (progRowC F (polySim ab.F (2*(2*qRow)) ab.emb ab.r) A)
  (∀i<F.P.a,advK1 F.P (BKH (BK (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) i)≤
   al)→
  (∀j<F.P.b,advC1 F.P (BCH (BC (F.code α e) (Gamgee.Quantum.shadow (F.qSeedAvg B))) j)≤
   ak)→
  al≤K*asymRate c r→ak≤K*asymRate c r→
  F.prgKAdv aj (qSeededGameWithC F C α e hek
   (simLawC F C (polySim ah.F (2*(k*af+2*(k*aa)+1)) ah.emb ah.r)
    (polySim ai.F (2*(k*ag+2*(k*aa))) ai.emb ai.r)
    (polySim ab.F (2*(qRow+F.P.n)) ab.emb ab.r)) A)≤K*asymRate c r→
  C.adv (F.gameDCpaOf α e (F.qShadow B))≤K*asymRate c r→
  2^(128*r)*(C.adv (F.qDColl1C C)+C.adv F.qDColl2)≤K*asymRate c r→
  |qSeededWinC F C α e hek aj A-1/2| ≤
   Real.sqrt k*(d+1)*(2408*r+29)*(K+1)*asymRate (min c (1/11)/2) r
def afG:Prop:=
 ∀(F:ℕ→FamSpec),(∀r,8≤r→(F r).G=famParams r)→
  (∀r,8≤r→(F r).EncClose (1/2^(60*r+38)))→
  (∀r,8≤r→(F r).qCollUU≤1/2^(10000*r^2))→
  (∀r,8≤r→(F r).sdBits=256*r)→
  (∀r,8≤r→(F r).thetaBits=256*r)→
  (∀r,8≤r→(F r).saltBits=128*r)→(∀r,8≤r→Fintype.card (F r).MsgSym=256)→
  ∀(α: ∀r,(F r).S),(∀r,8≤r→α r≠0)→
  (∀r,8≤r→ ∀i j,i<(F r).G.n1→j<(F r).G.n1→α r^i=α r^j→i=j)→
  ∀(e: ∀r,(F r).S≃ReedMuller.code (F r).G.m (F r).G.mult)
   (al: ∀r,(F r).Sd→(F r).KeyMat) (hek: ∀r,(F r).PKs→(F r).Sd)
   (xofBytes: ∀r,(F r).Th→(F r).EncBytes)
   (A: ∀r,SQAdversaryC (F r) ((F r).seedCoins (xofBytes r)).R)
   (k d af ag aa qRow:ℕ→ℕ)
   (P: ∀r,(F r).qSChal→PSRun (F r) ((F r).seedCoins (xofBytes r)).R (k r)),
   (∀r,0<k r)→(∀r,af r≤d r)→(∀r,ag r≤d r)→(∀r,aa r≤d r)→
   (∀r,FamPresents (A r) (P r))→(∀r an,(P r an).QueryBounded (af r) (ag r) (aa r))→
   (∀r,(A r).QueryBounded (k r*af r) (k r*ag r) (k r*aa r) (qRow r))→
   ∀(ao: ∀r,PolyTable (F r).qJIn ((F r).seedCoins (xofBytes r)).R)
    (aq: ∀r,PolyTable (Ciphertext (F r).CT (F r).Salt) (F r).Sd)
    (ai: ∀r,PolyTable (F r).qRIn (F r).Sd)
    (ah: ∀r,PolyTable (F r).qJIn ((F r).Sd×((F r).seedCoins (xofBytes r)).R))
    (ab: ∀r,PolyTable (F r).qRowIn (F r).qRowVal),
   let B:=fun r=>
    ((F r).kemC ((F r).seedCoins (xofBytes r)) (α r) (e r) (hek r)).qCpaReduction
    (polyBSim (k r*af r) (k r*ag r) (k r*aa r) (ao r) (aq r) (ai r) (ah r))
    (progRowC (F r) (polySim (ab r).F (2*(2*qRow r)) (ab r).emb (ab r).r) (A r))
   ∀(c C:ℝ),0≤c→0≤C→ ∀(ak aj:ℕ→ℝ),
    (∀r,∀i<(F r).P.a,advK1 (F r).P (BKH (BK ((F r).code (α r) (e r))
     (Gamgee.Quantum.shadow ((F r).qSeedAvg (B r)))) i)≤ak r)→
    (∀r,∀j<(F r).P.b,advC1 (F r).P (BCH (BC ((F r).code (α r) (e r))
     (Gamgee.Quantum.shadow ((F r).qSeedAvg (B r)))) j)≤aj r)→
    ExpSmall c C ak→ExpSmall c C aj→
    ExpSmall c C (fun r=>(F r).prgKAdv (al r) (qSeededGameWithC (F r)
     ((F r).seedCoins (xofBytes r)) (α r) (e r) (hek r)
     (simLawC (F r) ((F r).seedCoins (xofBytes r))
      (polySim (ah r).F (2*(k r*af r+2*(k r*aa r)+1)) (ah r).emb (ah r).r)
      (polySim (ai r).F (2*(k r*ag r+2*(k r*aa r))) (ai r).emb (ai r).r)
      (polySim (ab r).F (2*(qRow r+(F r).P.n)) (ab r).emb (ab r).r)) (A r)))→
    ExpSmall c C (fun r=>((F r).seedCoins (xofBytes r)).adv
     ((F r).gameDCpaOf (α r) (e r) ((F r).qShadow (B r))))→
    ExpSmall c C (fun r=>2^(128*r)*(((F r).seedCoins (xofBytes r)).adv
     ((F r).qDColl1C ((F r).seedCoins (xofBytes r)))+
      ((F r).seedCoins (xofBytes r)).adv (F r).qDColl2))→
    ∀r,8≤r→
     |qSeededWinC (F r) ((F r).seedCoins (xofBytes r)) (α r) (e r) (hek r) (al r) (A r)
      -1/2| ≤
      Real.sqrt (k r)*(d r+1)*(2408*r+29)*(C+1)*
       asymRate (min c (1/11)/2) r
def afI:Prop:=
 ∀(F:ℕ→FamSpec),(∀r,8≤r→(F r).G=famParams r)→
  (∀r,8≤r→(F r).EncClose (1/2^(60*r+38)))→
  (∀r,8≤r→(F r).qCollUU≤1/2^(10000*r^2))→
  (∀r,8≤r→(F r).saltBits=128*r)→(∀r,8≤r→Fintype.card (F r).MsgSym=256)→
  ∀(α: ∀r,(F r).S),(∀r,8≤r→α r≠0)→
  (∀r,8≤r→ ∀i j,i<(F r).G.n1→j<(F r).G.n1→α r^i=α r^j→i=j)→
  ∀(e: ∀r,(F r).S≃ReedMuller.code (F r).G.m (F r).G.mult)
   (al: ∀r,(F r).Sd→(F r).KeyMat) (hek: ∀r,(F r).PKs→(F r).Sd)
   (A: ∀r,SQAdversaryC (F r) (F r).EncBytes)
   (k d af ag aa qRow:ℕ→ℕ) (P: ∀r,(F r).qSChal→PSRun (F r) (F r).EncBytes (k r)),
   (∀r,0<k r)→(∀r,af r≤d r)→(∀r,ag r≤d r)→(∀r,aa r≤d r)→
   (∀r,FamPresents (A r) (P r))→(∀r an,(P r an).QueryBounded (af r) (ag r) (aa r))→
   (∀r,(A r).QueryBounded (k r*af r) (k r*ag r) (k r*aa r) (qRow r))→
   ∀(ao: ∀r,PolyTable (F r).qJIn (F r).EncBytes)
    (aq: ∀r,PolyTable (Ciphertext (F r).CT (F r).Salt) (F r).Sd)
    (ai: ∀r,PolyTable (F r).qRIn (F r).Sd)
    (ah: ∀r,PolyTable (F r).qJIn ((F r).Sd×(F r).EncBytes))
    (ab: ∀r,PolyTable (F r).qRowIn (F r).qRowVal),
   let B:=fun r=>((F r).kemC (F r).byteCoins (α r) (e r) (hek r)).qCpaReduction
    (polyBSim (k r*af r) (k r*ag r) (k r*aa r) (ao r) (aq r) (ai r) (ah r))
    (progRowC (F r) (polySim (ab r).F (2*(2*qRow r)) (ab r).emb (ab r).r) (A r))
   ∀(c C:ℝ),0≤c→0≤C→ ∀(ak aj:ℕ→ℝ),
    (∀r,∀i<(F r).P.a,advK1 (F r).P (BKH (BK ((F r).code (α r) (e r))
     (Gamgee.Quantum.shadow ((F r).qSeedAvg (B r)))) i)≤ak r)→
    (∀r,∀j<(F r).P.b,advC1 (F r).P (BCH (BC ((F r).code (α r) (e r))
     (Gamgee.Quantum.shadow ((F r).qSeedAvg (B r)))) j)≤aj r)→
    ExpSmall c C ak→ExpSmall c C aj→
    ExpSmall c C (fun r=>(F r).prgKAdv (al r) (qSeededGameWithC (F r) (F r).byteCoins
     (α r) (e r) (hek r)
     (simLawC (F r) (F r).byteCoins
      (polySim (ah r).F (2*(k r*af r+2*(k r*aa r)+1)) (ah r).emb (ah r).r)
      (polySim (ai r).F (2*(k r*ag r+2*(k r*aa r))) (ai r).emb (ai r).r)
      (polySim (ab r).F (2*(qRow r+(F r).P.n)) (ab r).emb (ab r).r)) (A r)))→
    ∀r,8≤r→
     |qSeededWinC (F r) (F r).byteCoins (α r) (e r) (hek r) (al r) (A r)-1/2| ≤
      Real.sqrt (k r)*(d r+1)*(2408*r+29)*(C+1)*
       asymRate (min c (1/11)/2) r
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
open Gamgee.DFR.Asym (famParams famBound)
set_option maxHeartbeats 1000000 in
theorem bnB (r:ℕ) (c C:ℝ) (aD:0≤C) (k d a b aa al ak n:ℕ)
 (aY:1≤k) (aR:aa≤d) (aT:al≤d) (aQ:ak≤d) (bu:128*r+6*r≤n)
 (δ aj ε ah ag ab af:ℝ)
 (bb:δ≤asymRate (1/11) r) (aN:aj≤C*asymRate c r)
 (bc:ε≤asymRate (1/11) r) (aV:ah≤C*asymRate c r) (aU:ag≤C*asymRate c r)
 (aM:2^(128*r)*ab≤C*asymRate c r)
 (aO:2^(128*r)*af≤asymRate (1/11) r):
 2*al*Real.sqrt (k*(1/2^(128*r)))
  +(4*(aa+ak+1)+4*(aa+1))*Real.sqrt (k*δ)
  +2*Real.sqrt ((aa+1)*(2*(aj+ε+(a*ah+b*ag))
   +4*(k*aa)/(2^(128*r):ℝ)
   +(2^(128*r):ℝ)*(ab+af+1/2^n)))≤
  Real.sqrt k*(d+1)*(4*((a:ℝ)+b)+28)*(C+1)*
   asymRate (min c (1/11)/2) r:=by
 set m:=min c (1/11) with bs
 set X:=asymRate m r with bk
 have aK:0<X:=wH _ _
 have an:C*asymRate c r≤C*X:=
  mul_le_mul_of_nonneg_left (xH (min_le_left _ _) r) aD
 have ai:asymRate (1/11) r≤X:=xH (min_le_right _ _) r
 have aq:Real.sqrt X=asymRate (m/2) r:=agj m r
 set Y:=asymRate (m/2) r with bl
 have aL:0<Y:=wH _ _
 set S:=Real.sqrt (k:ℝ) with aJ
 have aZ:(1:ℝ)≤k:=by exact_mod_cast aY
 have bj:1≤S:=by rw [aJ,Real.one_le_sqrt];exact aZ
 have aP:(aa:ℝ)≤d:=by exact_mod_cast aR
 have bo:(al:ℝ)≤d:=by exact_mod_cast aT
 have bq:(ak:ℝ)≤d:=by exact_mod_cast aQ
 have bn:(0:ℝ)≤d:=Nat.cast_nonneg _
 have aI:Real.sqrt (k*(1/2^(128*r)))≤S*Y:=by
  rw [Real.sqrt_mul (by positivity),←aq]
  exact mul_le_mul_of_nonneg_left
   (Real.sqrt_le_sqrt ((vZ r _ (by omega)).trans ai)) (Real.sqrt_nonneg _)
 have aF:2*(al:ℝ)*Real.sqrt (k*(1/2^(128*r)))≤2*d*(S*Y):=
  mul_le_mul (by linarith) aI (Real.sqrt_nonneg _) (by positivity)
 have aE:Real.sqrt (k*δ)≤S*Y:=by
  rw [Real.sqrt_mul (by positivity),←aq]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (bb.trans ai)) (Real.sqrt_nonneg _)
 have aG:(4*((aa:ℝ)+ak+1)+4*(aa+1))*Real.sqrt (k*δ)≤
  (12*d+8)*(S*Y):=
  mul_le_mul (by linarith) aE (Real.sqrt_nonneg _) (by positivity)
 have hM:(2:ℝ)^(128*r)*(1/2^n)≤X:=by
  have h:(2:ℝ)^(128*r)*(1/2^n)=1/2^(n-128*r):=by
   rw [mul_one_div,div_eq_div_iff (by positivity) (by positivity),one_mul,←pow_add]
   congr 1;omega
  rw [h];exact (vZ r _ (by omega)).trans ai
 have a_:(k:ℝ)*aa≤k*d:=mul_le_mul_of_nonneg_left aP (by positivity)
 have bh:4*((k:ℝ)*aa)/2^(128*r)≤4*(k*d)*X:=by
  rw [mul_div_assoc]
  have:((k:ℝ)*aa)/2^(128*r)≤(k*d)*X:=by
   rw [div_eq_mul_one_div]
   exact mul_le_mul a_ ((vZ r _ (by omega)).trans ai) (by positivity)
    (by positivity)
  nlinarith
 have bf:(a:ℝ)*ah≤a*(C*X):=mul_le_mul_of_nonneg_left (aV.trans an) (by positivity)
 have bg:(b:ℝ)*ag≤b*(C*X):=mul_le_mul_of_nonneg_left (aU.trans an) (by positivity)
 set K:=(2*((a:ℝ)+b)+7)*(C+1) with ar
 have ao:1≤K:=by
  have:(1:ℝ)≤2*((a:ℝ)+b)+7:=by
   have:(0:ℝ)≤(a:ℝ)+b:=by positivity
   linarith
  nlinarith
 set q:ℝ:=k*d with hq
 have hq0:0≤q:=by positivity
 have aW:2*(aj+ε+(a*ah+b*ag))+4*((k:ℝ)*aa)/(2^(128*r):ℝ)
  +(2^(128*r):ℝ)*(ab+af+1/2^n)≤(q+1)*K*X:=by
  have av:(2^(128*r):ℝ)*(ab+af+1/2^n)=
   2^(128*r)*ab+2^(128*r)*af+2^(128*r)*(1/2^n):=by ring
  rw [av]
  have au:2*(C*X+X+(a*(C*X)+b*(C*X)))+4*q*X+(C*X+X+X)≤
   (q+1)*K*X:=by
   rw [←sub_nonneg,ar]
   have e:(q+1)*((2*((a:ℝ)+b)+7)*(C+1))*X-
    (2*(C*X+X+(a*(C*X)+b*(C*X)))+4*q*X+(C*X+X+X))=
    X*(q*((2*(a+b)+7)*(C+1)-4)+2*(a+b)+4*C+3):=by ring
   rw [e]
   have:(0:ℝ)≤(2*(a+b)+7)*(C+1)-4:=by
    have:(7:ℝ)≤(2*(a+b)+7)*(C+1):=by
     have bd:(7:ℝ)≤2*(a+b)+7:=by
      have:(0:ℝ)≤(a:ℝ)+b:=by positivity
      linarith
     nlinarith
    linarith
   positivity
  linarith [aN.trans an,bc.trans ai,aM.trans an,aO.trans ai]
 have ba:q+1≤k*(d+1):=by rw [hq];nlinarith
 have aX:((aa:ℝ)+1)*(2*(aj+ε+(a*ah+b*ag))+
  4*((k:ℝ)*aa)/(2^(128*r):ℝ)+(2^(128*r):ℝ)*(ab+af+1/2^n))
  ≤k*(d+1)^2*K*X:=by
  calc _≤((aa:ℝ)+1)*((q+1)*K*X):=mul_le_mul_of_nonneg_left aW (by positivity)
   _≤((d:ℝ)+1)*((k*(d+1))*K*X):=by
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ba (by positivity))
     aK.le
   _=_:=by ring
 have aH:2*Real.sqrt (((aa:ℝ)+1)*(2*(aj+ε+(a*ah+b*ag))+
  4*((k:ℝ)*aa)/(2^(128*r):ℝ)+
   (2^(128*r):ℝ)*(ab+af+1/2^n)))≤
  2*(S*(d+1)*K*Y):=by
  have aw:=Real.sqrt_le_sqrt aX
  have ax:Real.sqrt (k*(d+1)^2*K*X)=S*(d+1)*Real.sqrt K*Y:=by
   rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),aq]
  have ay:Real.sqrt K≤K:=by
   rw [Real.sqrt_le_left (by linarith only [ao]),sq]
   exact le_mul_of_one_le_left (by linarith only [ao]) ao
  have aA:S*(d+1)*Real.sqrt K*Y≤S*(d+1)*K*Y:=
   mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ay (by positivity)) aL.le
  have aB:=aw.trans (ax.le.trans aA)
  linarith only [aB]
 have au:2*d*(S*Y)+(12*d+8)*(S*Y)+2*(S*(d+1)*K*Y)≤
  S*(d+1)*(4*((a:ℝ)+b)+28)*(C+1)*Y:=by
  rw [←sub_nonneg,ar]
  have e:S*(d+1)*(4*((a:ℝ)+b)+28)*(C+1)*Y-
   (2*d*(S*Y)+(12*d+8)*(S*Y)+
    2*(S*(d+1)*((2*((a:ℝ)+b)+7)*(C+1))*Y))=
   S*Y*(14*(d+1)*C+6):=by ring
  rw [e];have:(0:ℝ)≤S:=by positivity
  positivity
 linarith only [aF,aG,aH,au]
theorem agi : blz := by
 intro F r aL hG C aN aI α e bf hek aa A k d ag ah af qRow P ab aE aF aD hP av ao
  aQ aT aU aR aP c K aB ak aj ai B au ar aH aG aK aO aq
 have aa := aa A k ag ah af qRow P ab hP av ao aQ aT aU aR aP aj ai au ar
 unfold FamSpec.qccaBoundDepth at aa
 have aM : Real.sqrt (k * (1 / 2 ^ F.saltBits)) = Real.sqrt (k * (1 / 2 ^ (128 * r))) := by
  rw [aN]
 rw [aM, UT F r hG aI] at aa
 have aJ : 128 * r + 6 * r ≤ F.P.n := by rw [IS F r hG]; nlinarith
 have hq := bnB r c K ak k d F.P.a F.P.b ag ah af F.P.n ab aE aF aD aJ
  (famBound r) (C.adv (F.gameDCpaOf α e (F.qShadow B))) (1 / 2 ^ (60 * r + 38)) aj ai
  (C.adv (F.qDColl1C C) + C.adv F.qDColl2)
  (1 / 2 ^ (10000 * r)) (UV r aL).le aO
  (vZ r _ (by omega)) aH aG aq (agd r _ _ (by omega))
 set m := min c (1 / 11) with ba
 have bb : 0 ≤ m := le_min aB (by norm_num)
 set Y := asymRate (m / 2) r with aY
 have ay : 0 < Y := wH _ _
 have ax : asymRate c r ≤ Y := xH (by linarith [min_le_left c (1 / 11)]) r
 have bd := aK.trans (mul_le_mul_of_nonneg_left ax ak)
 have aA := aga F r (by omega) hG
 set S := Real.sqrt (k : ℝ) with aw
 have aX : 1 ≤ S := by
  rw [aw, Real.one_le_sqrt]; exact_mod_cast ab
 have aZ : (0 : ℝ) ≤ d := Nat.cast_nonneg _
 have bc : S * ((d : ℝ) + 1) * (4 * ((F.P.a : ℝ) + F.P.b) + 28) * (K + 1) * Y ≤
  S * (d + 1) * (2408 * r + 28) * (K + 1) * Y := by
  have aW : (0 : ℝ) ≤ (K + 1) * Y := by positivity
  have an : (0 : ℝ) ≤ S * (d + 1) := by positivity
  have := mul_le_mul_of_nonneg_left aA an
  nlinarith
 have a_ : K * Y ≤ S * (d + 1) * (K + 1) * Y := by
  have aV : (1 : ℝ) ≤ S * (d + 1) := by nlinarith
  have : K ≤ S * (d + 1) * (K + 1) := by nlinarith
  exact mul_le_mul_of_nonneg_right this ay.le
 have al : S * ((d : ℝ) + 1) * (2408 * r + 29) * (K + 1) * Y =
  S * (d + 1) * (2408 * r + 28) * (K + 1) * Y + S * (d + 1) * (K + 1) * Y := by ring
 rw [al]
 linarith
theorem boo:afG:=by
 intro F hG aq av _hsd _hth aJ aH α aL aF e ab hek xofBytes A k d ag ah af qRow P aG aA aB ay
  hP au ak aN aP aQ aO aM B c C ax al aj ai ar ao aE aD aI aK an r aa
 have aw:=bo2 r (by omega) (F r) (hG r aa) _ _ (aq r aa)
  ((av r aa).trans (NK r)) (α r) (aL r aa) (aF r aa) (e r) (xofBytes r) (ab r)
  (hek r)
 exact agi (F r) r aa (hG r aa) _ (aJ r aa) (aH r aa) (α r) (e r) (ab r) (hek r)
  aw (A r) (k r) (d r) (ag r) (ah r) (af r) (qRow r) (P r) (aG r) (aA r) (aB r) (ay r) (hP r)
  (au r) (ak r) (aN r) (aP r) (aQ r) (aO r) (aM r) c C ax al (aj r) (ai r) (ar r)
  (ao r) (aE r aa) (aD r aa) (aI r aa) (aK r aa) (an r aa)
theorem bou:afI:=by
 intro F hG aq av aJ aH α aK aF e ag hek A k d ai aj ah qRow P aG aA aB ay hP au an aM
  aO aP aN aL B c C ax ab al ak ar ao aE aD aI r aa
 have aw:=bo1 r (by omega) (F r) (hG r aa) _ _ (aq r aa)
  ((av r aa).trans (NK r)) (α r) (aK r aa) (aF r aa) (e r) (ag r) (hek r)
 have af:0≤C*asymRate c r:=mul_nonneg ab (wH c r).le
 exact agi (F r) r aa (hG r aa) _ (aJ r aa) (aH r aa) (α r) (e r) (ag r) (hek r)
  aw (A r) (k r) (d r) (ai r) (aj r) (ah r) (qRow r) (P r) (aG r) (aA r) (aB r) (ay r) (hP r)
  (au r) (an r) (aM r) (aO r) (aP r) (aN r) (aL r) c C ax ab (al r) (ak r) (ar r)
  (ao r) (aE r aa) (aD r aa) (aI r aa) (by rw [CoinSpec.AE];exact af)
  (by rw [CoinSpec.AE,CoinSpec.AE,add_zero,mul_zero];exact af)
theorem agc {F:FamSpec} {R:Type} [Fintype R] [AddCommGroup R]
 [DecidableEq R] (A:SQAdversaryC F R) {ag ah af qRow:ℕ}
 (ai:A.QueryBounded ag ah af qRow):
 ∃P:F.qSChal→PSRun F R 1,FamPresents A P∧(∀aa,(P aa).QueryBounded ag ah af)∧
  A.QueryBounded (1*ag) (1*ah) (1*af) qRow:=by
 obtain ⟨P,hP,an⟩:=bn1 F R A
 refine ⟨P,hP,fun aa=>?_,by simpa only [one_mul] using ai⟩
 obtain ⟨ab,-⟩:=an aa
 obtain ⟨aj,ak,al,-⟩:=ai aa
 exact ⟨(ab .g).symm▸aj,(ab .j).symm▸ak,(ab .d).symm▸al⟩
theorem bov (h:afI):
 afH:=by
 intro F hG ao au aG aA α aH ay e aN hek A q ab af aa qRow aE aF aD ah aJ aL aM aK
  aI B c C av al aj ai aq an ax aw aB r ag
 choose P hP ar _ using fun r=>agc (A r) (ah r)
 have ak:=h F hG ao au aG aA α aH ay e aN hek A (fun _=>1) q ab af aa qRow P
  (fun _=>one_pos) aE aF aD hP ar
  (fun r=>by simp only [one_mul];exact ah r) aJ aL aM aK aI c C av al aj ai
  (fun r=>by
   simp only
   rw [Nat.one_mul (ab r),Nat.one_mul (af r),Nat.one_mul (aa r)]
   exact aq r)
  (fun r=>by
   simp only
   rw [Nat.one_mul (ab r),Nat.one_mul (af r),Nat.one_mul (aa r)]
   exact an r)
  ax aw
  (fun r ag=>by
   simp only
   rw [Nat.one_mul (ab r),Nat.one_mul (af r),Nat.one_mul (aa r)]
   exact aB r ag) r ag
 simpa only [Nat.cast_one,Real.sqrt_one,one_mul] using ak
theorem boV (F:FamSpec) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
 (xofBytes:F.Th→F.EncBytes) (hek:F.PKs→F.Sd) (ag:F.Sd→F.KeyMat)
 (A:SQAdversary F) {ah ai aj:Type} (aa:OracleSim ah F.qJIn (F.Sd×F.Th))
 (ab:OracleSim ai F.qRIn F.Sd) (af:OracleSim aj F.qRowIn F.qRowVal):
 F.prgKAdv ag (qSeededGameWith F α e xofBytes hek (simLaw F aa ab af) A)=
  F.prgKAdv ag (qSeededGameWithC F (F.seedCoins xofBytes) α e hek
   (simLawC F (F.seedCoins xofBytes) aa ab af) A):=rfl
theorem boq (h:afG):
 GamgeeFamQCcaAsymptotic:=by
 intro F hG ar aw aJ aK aI aD α aM aB e aT hek xofBytes A q af ag ab qRow aG aH aF ai aO
  aQ aR aP aN B c C ax an ak aj au aq aA ay aE aL ao r aa
 choose P hP av _ using fun r=>agc (A r) (ai r)
 have al:=h F hG ar aw aJ aK aI aD α aM aB e aT hek xofBytes A (fun _=>1) q af ag ab qRow
  P (fun _=>one_pos) aG aH aF hP av
  (fun r=>by simp only [one_mul];exact ai r) aO aQ aR aP aN c C ax an ak aj
  (fun r=>by
   simp only
   rw [Nat.one_mul (af r),Nat.one_mul (ag r),Nat.one_mul (ab r)]
   exact au r)
  (fun r=>by
   simp only
   rw [Nat.one_mul (af r),Nat.one_mul (ag r),Nat.one_mul (ab r)]
   exact aq r)
  aA ay
  (fun r aa=>by
   simp only
   rw [Nat.one_mul (af r),Nat.one_mul (ag r),Nat.one_mul (ab r)]
   have ah:=aE r aa
   beta_reduce at ah
   rw [boV] at ah
   exact ah)
  (fun r aa=>by
   simp only
   rw [Nat.one_mul (af r),Nat.one_mul (ag r),Nat.one_mul (ab r)]
   exact aL r aa)
  ao r aa
 rw [boY]
 simpa only [Nat.cast_one,Real.sqrt_one,one_mul] using al
example:GamgeeFamQCcaAsymptotic:=
 boq boo
example:afH:=
 bov bou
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
open Gamgee.DFR (prob avg prob_eq_card)
open Gamgee.DFR.Asym (famParams famBound)
open Gamgee.S2D (p0 lChoice lChoiceC)
open Gamgee.Join (etaK etaC)
open Gamgee.Quantum (qMixKLazy qMixCLazy)
open Finset
def Nn:Prop:=
 ∀(F:FamSpec) (α:F.S) (e:F.S≃ReedMuller.code F.G.m F.G.mult)
  (xofBytes:F.Th→F.EncBytes),F.ExpInjective xofBytes→
  (F.pke α e xofBytes).CollisionBound (1/2^F.thetaBits+1/2^F.P.n)
theorem ag8 (ax:SeededProgramming) (av:yu)
 (aq:Nn) (ar:yv) (F:FamSpec) (δ:(F.Th→F.EncBytes)→ℝ)
 (ε:ℝ) (aw:F.ii) (aI:F.EncClose ε):QCcaInjAt F δ ε:=by
 intro α e aL hek xofBytes aH ay A aa ag af qRow ah aJ aK an al ab aj ai B au ao
 set S:=F.kem α e xofBytes hek with aM
 have aD:=ag4 F α e xofBytes hek aL A _
  (av F α e xofBytes hek A aa ag af qRow ah _ _ _ (al.fY _) (an.fY _)
   (ab.fY _))
 have aF:=ax F α e xofBytes hek A aa ag af qRow ah _ (ab.fY (2*qRow))
 have ak:=S.OZ aa ag af aJ aK an al
  (progRow F (polySim ab.F (2*(2*qRow)) ab.emb ab.r) A)
  (ag1 F _ A aa ag af qRow ah) (F.afE α e xofBytes hek)
  (1/2^F.saltBits) (1/(Fintype.card F.Msg:ℝ)) (δ xofBytes)
  (1/2^F.thetaBits+1/2^F.P.n)
  (F.afD α e xofBytes hek) (F.afA α e xofBytes hek) aH
  (aq F α e xofBytes ay)
 have aB:=ar F ε aI aw α e xofBytes B aj ai au ao
 have aE:S.toScheme.pke=F.pke α e xofBytes:=rfl
 rw [aE] at ak
 have aA: |qSeededIdealWin F α e xofBytes hek A-1/2| =
  S.qIndCcaAdvantage (progRow F (polySim ab.F (2*(2*qRow)) ab.emb ab.r) A):=by
  rw [aF];rfl
 refine aD.trans (add_le_add le_rfl (aA.le.trans (ak.trans ?_)))
 unfold hopsBoundGDPB seedTerm failTerm challengeBound FamSpec.qccaBound
 have aG:=Real.sqrt_le_sqrt (h:=show ((aa:ℝ)+1)*(2*
  (F.pke α e xofBytes).qCpaAdvantage B+4*aa*(1/(Fintype.card F.Msg:ℝ))+
  (Fintype.card F.Msg:ℝ)*(1/2^F.thetaBits+1/2^F.P.n))≤
  (aa+1)*(2*(F.xofAdv xofBytes (F.gameDCpaOf α e (F.qShadow B))+ε+
   (F.P.a*aj+F.P.b*ai))+4*aa/(Fintype.card F.Msg:ℝ)+
   (Fintype.card F.Msg:ℝ)*(0+1/2^F.thetaBits+1/2^F.P.n)) by
  have hq:(0:ℝ)≤aa+1:=by positivity
  refine mul_le_mul_of_nonneg_left ?_ hq
  have:(4*aa*(1/(Fintype.card F.Msg:ℝ)):ℝ)=4*aa/(Fintype.card F.Msg:ℝ):=by
   ring
  rw [this,zero_add]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left aB (by norm_num)) le_rfl) le_rfl)
 exact add_le_add (add_le_add le_rfl (le_of_eq (by ring)))
  (mul_le_mul_of_nonneg_left aG (by norm_num))
theorem bos (r:ℕ) (ag:SeededProgramming) (af:yu)
 (aa:Nn) (ab:yv):GamgeeFamQCcaInj r:=by
 intro aj F hG ε al α ak ai e an hek xofBytes ah
 exact ag8 ag af aa ab F (fun _=>famBound r) ε (NJ r F hG) al
  α e an hek xofBytes (U0 r aj F hG α ak ai e xofBytes) ah
theorem bo3 (ag:SeededProgramming) (af:yu)
 (aa:Nn) (ab:yv):
 QCcaInjAt spec128 (fun ai=>spec128.xofAdv ai spec128.DBad+(2:ℝ)^(-(1337:ℝ)/10))
  (1/2^98):=by
 have ah:spec128.EncClose (1/2^98):=by
  have h:=I5 1 le_rfl Concrete.GF256 Concrete.GF256 id id (fun _=>rfl)
  rw [F6] at h
  exact h
 exact ag8 ag af aa ab spec128 _ _ spec128_layoutInj ah
def afm:Prop:=
 ∀(F:FamSpec) (B:ℝ),(∀x,prob (fun β:F.EncBytes=>F.sampEnc β=x)≤B)→
  prob (fun X:F.Th→F.EncBytes=> ¬F.ExpInjective X)≤(Fintype.card F.Th:ℝ)^2*B
theorem bnX (h:afm) (r:ℕ) (ag:1≤r) (S:Type) [Field S]
 [Fintype S] [DecidableEq S] [CharP S 2] (MsgSym:Type) [Fintype MsgSym] [DecidableEq MsgSym]
 (embed:MsgSym→S) (unembed:S→MsgSym) (aa: ∀x,unembed (embed x)=x):
 prob (fun X:(specE r S MsgSym embed unembed aa).Th→
  (specE r S MsgSym embed unembed aa).EncBytes=>
  ¬(specE r S MsgSym embed unembed aa).ExpInjective X)≤
  2^(512*r)/2^(10000*r^2):=by
 have ab:=h _ _ (Vi r S MsgSym embed unembed aa ag)
 have af:(Fintype.card (specE r S MsgSym embed unembed aa).Th:ℝ)^2=2^(512*r):=by
  have:Fintype.card (specE r S MsgSym embed unembed aa).Th=2^(256*r):=by
   rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin];rfl
  rw [this];push_cast;rw [←pow_mul];congr 1;ring
 rw [af] at ab
 refine ab.trans ?_
 rw [div_eq_mul_one_div (2^(512*r):ℝ)]
 exact mul_le_mul_of_nonneg_left
  (ahp r _ (by nlinarith [Nat.le_self_pow two_ne_zero r])) (by positivity)
theorem aht (F:FamSpec) (θ:F.Th):
 prob (fun θ':F.Th=>θ=θ')=1/2^F.thetaBits:=by
 rw [prob_eq_card]
 have aa:(Finset.univ.filter fun θ':F.Th=>θ=θ')={θ}:=by
  ext t;simp [eq_comm]
 rw [aa,Finset.card_singleton,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
 push_cast
 rfl
theorem agv:Nn:=by
 intro F α e xofBytes aa
 unfold ExplicitCoinPKE.CollisionBound
 have ab:(F.pke α e xofBytes).keyGen.expect
  (fun a=>ENNReal.ofReal (B4 F xofBytes a.1.2.1))≠ ⊤ :=by
  rw [ahg]
  unfold ProbComp.expect
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun _ _=>
   ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top
 have af:avg (fun θ:F.Th=>prob fun θ':F.Th=>
  F.prgEnc xofBytes θ=F.prgEnc xofBytes θ')≤1/2^F.thetaBits:=
  AJ fun θ=>
   (zC fun θ' h=>aa θ θ' h).trans (le_of_eq (aht F θ))
 calc _≤((F.pke α e xofBytes).keyGen.expect
  (fun a=>ENNReal.ofReal (B4 F xofBytes a.1.2.1))).toReal:=
  ENNReal.toReal_mono ab (ProbComp.expect_mono fun ⟨pk,_⟩=>
   ENNReal.ofReal_le_ofReal (bo7 F α e xofBytes pk))
  _=avg (fun M:Mat F.P.n=>B4 F xofBytes M):=by
   rw [ahg,ahh _ (bpf F xofBytes)]
  _≤avg (fun θ:F.Th=>prob fun θ':F.Th=>F.prgEnc xofBytes θ=F.prgEnc xofBytes θ')+
   (Fintype.card (Vec F.P.n):ℝ)⁻¹ :=bo5 F xofBytes
  _≤1/2^F.thetaBits+(Fintype.card (Vec F.P.n):ℝ)⁻¹ :=by linarith
  _=_:=by rw [ahd]
theorem ahq {α γ:Type*} [Fintype α] [Fintype γ] (e:α≃γ) (g:γ→ℝ):
 avg (fun x=>g (e x))=avg g:=by
 unfold avg
 rw [Equiv.sum_comp e g,Fintype.card_congr e]
theorem ahr {α γ:Type*} [Fintype α] [Fintype γ] (g:α→γ→ℝ):
 avg (fun p:α×γ=>g p.1 p.2)=avg fun a=>avg fun c=>g a c:=by
 unfold avg
 rw [Fintype.sum_prod_type,Fintype.card_prod,←Finset.sum_div,div_div,Nat.cast_mul,
  mul_comm]
theorem bph {α γ:Type*} [Fintype α] [Fintype γ] [Nonempty γ] (g:α→ℝ):
 avg (fun p:α×γ=>g p.1)=avg g:=by
 rw [ahr (fun a (_:γ)=>g a)]
 congr 1
 funext a
 unfold avg
 have h:(Fintype.card γ:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
 rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ h]
theorem bpi {ι β:Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β]
 (i j:ι) (aa:i≠j) (G:β→β→ℝ):
 avg (fun X:ι→β=>G (X i) (X j))=avg fun a=>avg fun b=>G a b:=by
 have ab:=ahq (Equiv.piSplitAt i (fun _=>β))
  (fun p=>G p.1 (p.2 ⟨j,aa.symm⟩))
 refine ab.trans ?_
 rw [ahr (fun a (f:{k//k≠i}→β)=>G a (f ⟨j,aa.symm⟩))]
 refine congrArg avg (funext fun a=>?_)
 have af:=ahq (Equiv.piSplitAt (⟨j,aa.symm⟩:{k//k≠i}) (fun _=>β))
  (fun q=>G a q.1)
 exact af.trans (bph (fun b=>G a b))
theorem bpj {α ι:Type*} [Fintype α] [Fintype ι] (D:ι→α→Prop):
 prob (fun x=> ∃i,D i x)≤ ∑i,prob (D i):=by
 simp only [xJ]
 unfold avg
 rw [←Finset.sum_div,Finset.sum_comm]
 refine div_le_div_of_nonneg_right (sum_le_sum fun x _=>?_) (Nat.cast_nonneg _)
 have ab: ∀i,(0:ℝ)≤ @ite ℝ (D i x) (Classical.propDecidable (D i x)) 1 0:=fun i=>by
  split_ifs<;>norm_num
 by_cases h: ∃i,D i x
 ·obtain ⟨i,aa⟩:=h
  rw [ite_eq_left ⟨i,aa⟩]
  calc (1:ℝ)= @ite ℝ (D i x) (Classical.propDecidable (D i x)) 1 0:=(ite_eq_left aa).symm
   _≤_:=Finset.single_le_sum (fun i _=>ab i) (Finset.mem_univ i)
 ·rw [ite_eq_right h]
  exact sum_nonneg fun i _=>ab i
theorem               bnV:              afm:=by
 intro F B h
 have  af:0≤B:=(Vj                _).trans (h (F.sampEnc default))
 let D:F.Th×F.Th→(F.Th→F.EncBytes)→Prop:=fun p X=>
  p.1≠p.2∧F.prgEnc X p.1=F.prgEnc X p.2
 have   aj:prob (fun X:F.Th→F.EncBytes=> ¬F.ExpInjective X)≤
  prob (fun X=> ∃p,D p X):=by
  refine zC              fun X aa=>?_
  unfold FamSpec.ExpInjective at aa
  push Not at aa
  obtain ⟨θ,θ', ah, ab⟩:=aa
  exact ⟨(θ,θ'), ab, ah⟩
 have    ai: ∀p,prob (D p)≤B:=by
  rintro ⟨θ,θ'⟩
  by_cases  ab:θ=θ'
  ·calc prob (D (θ,θ'))≤prob (fun _:F.Th→F.EncBytes=>False):=
   zC              fun X aa=>aa.1 ab 
   _≤0:=by
    rw [               xJ]
    exact AJ                 fun _=>(ite_eq_right not_false).le
   _≤B:=af 
  ·calc prob (D (θ,θ'))
   ≤prob (fun X:F.Th→F.EncBytes=>F.sampEnc (X θ)=F.sampEnc (X θ')):=
    zC              fun X aa=>aa.2
   _=avg fun a:F.EncBytes=>avg fun b:F.EncBytes=>
    @ite ℝ (F.sampEnc a=F.sampEnc b) (Classical.propDecidable _) 1 0:=
    bpi           θ θ' ab 
     (fun a b=> @ite ℝ (F.sampEnc a=F.sampEnc b) (Classical.propDecidable _) 1 0)
   _≤B:=AJ                 fun a=>
    (zC              (E:=fun b:F.EncBytes=>F.sampEnc a=F.sampEnc b)
     fun b ag=>ag.symm).trans (h (F.sampEnc a))
 calc prob (fun X:F.Th→F.EncBytes=> ¬F.ExpInjective X)≤prob (fun X=> ∃p,D p X):=aj  
  _≤ ∑p,prob (D p):=bpj                 D
  _≤ ∑_p:F.Th×F.Th,B:=sum_le_sum fun p _=>ai    p
  _=(Fintype.card F.Th:ℝ)^2*B:=by
   rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,sq]
theorem ahs (F:FamSpec) {B:ℝ}
 (h: ∀x,prob (fun β:F.EncBytes=>F.sampEnc β=x)≤B) (β:F.EncBytes):
 pr (F.qDColl2 β)≤B:=by
 unfold FamSpec.qDColl2
 rw [IZ]
 simp only [decide_eq_true_eq]
 exact (zC fun b aa=>aa.symm).trans (h (F.sampEnc β))
theorem bnW (F:FamSpec) (xofBytes:F.Th→F.EncBytes) {B:ℝ}
 (h: ∀x,prob (fun β:F.EncBytes=>F.sampEnc β=x)≤B) (ag:F.ExpInjective xofBytes):
 F.xofAdv xofBytes (F.qDColl1 xofBytes)+F.xofAdv xofBytes F.qDColl2≤
  1/2^F.thetaBits+2*B:=by
 have af:0≤B:=(Vj _).trans (h (F.sampEnc default))
 have ak:(0:ℝ)≤1/2^F.thetaBits:=by positivity
 have aj:pr ((unif F.Th).bind fun θ=>F.qDColl1 xofBytes (xofBytes θ))≤
  1/2^F.thetaBits:=by
  rw [←bpb F xofBytes]
  exact AJ fun θ=>
   (zC fun θ' h=>ag θ θ' h).trans (le_of_eq (aht F θ))
 have ab:pr ((unif F.Th).bind fun θ=>F.qDColl2 (xofBytes θ))≤B:=by
  rw [Gamgee.CPA.pr_bind_unif];exact AJ fun θ=>ahs F h _
 have al:pr ((unif F.EncBytes).bind F.qDColl2)≤B:=by
  rw [Gamgee.CPA.pr_bind_unif];exact AJ fun β=>ahs F h β
 unfold FamSpec.xofAdv
 rw [bpd F xofBytes]
 have ah:0≤pr ((unif F.Th).bind fun θ=>F.qDColl1 xofBytes (xofBytes θ)):=
  ENNReal.toReal_nonneg
 have aa:0≤pr ((unif F.Th).bind fun θ=>F.qDColl2 (xofBytes θ)):=ENNReal.toReal_nonneg
 have ai:0≤pr ((unif F.EncBytes).bind F.qDColl2):=ENNReal.toReal_nonneg
 have an:=abs_sub_le_iff.2 (show _∧_ from ⟨(sub_le_self _ aa).trans (aj.trans
  (le_add_of_nonneg_right af)),(sub_le_self _ ah).trans (ab.trans
  (le_add_of_nonneg_left ak))⟩)
 have ao:=abs_sub_le_iff.2 (show _∧_ from ⟨(sub_le_self _ ai).trans ab,
  (sub_le_self _ aa).trans al⟩)
 linarith
theorem bMw (r:ℕ) (af:1≤r) (S:Type) [Field S] [Fintype S]
 [DecidableEq S] [CharP S 2] (MsgSym:Type) [Fintype MsgSym] [DecidableEq MsgSym] (embed:MsgSym→S)
 (unembed:S→MsgSym) (aa: ∀x,unembed (embed x)=x)
 (xofBytes:(specE r S MsgSym embed unembed aa).Th→
  (specE r S MsgSym embed unembed aa).EncBytes)
 (ab:(specE r S MsgSym embed unembed aa).ExpInjective xofBytes):
 (specE r S MsgSym embed unembed aa).xofAdv xofBytes
  ((specE r S MsgSym embed unembed aa).qDColl1 xofBytes)+
  (specE r S MsgSym embed unembed aa).xofAdv xofBytes
   (specE r S MsgSym embed unembed aa).qDColl2≤
  1/2^(256*r)+4/2^(95040*r^2):=by
 have h:=bnW _ xofBytes
  (Vi r S MsgSym embed unembed aa af) ab
 have ag:(specE r S MsgSym embed unembed aa).thetaBits=256*r:=rfl
 rw [ag] at h
 have ah:(2:ℝ)*(2/2^(95040*r^2))=4/2^(95040*r^2):=by ring
 linarith
theorem bMW (r:ℕ):GamgeeFamQCcaInj r:=
 bos r F3 FZ agv IY
theorem bMA:
 QCcaInjAt spec128 (fun aa=>spec128.xofAdv aa spec128.DBad+(2:ℝ)^(-(1337:ℝ)/10))
  (1/2^98):=
 bo3 F3 FZ agv IY
theorem bMx (r:ℕ) (ab:1≤r) (S:Type) [Field S] [Fintype S]
 [DecidableEq S] [CharP S 2] (MsgSym:Type) [Fintype MsgSym] [DecidableEq MsgSym] (embed:MsgSym→S)
 (unembed:S→MsgSym) (aa: ∀x,unembed (embed x)=x):
 prob (fun X:(specE r S MsgSym embed unembed aa).Th→
  (specE r S MsgSym embed unembed aa).EncBytes=>
  ¬(specE r S MsgSym embed unembed aa).ExpInjective X)≤
  2^(512*r)/2^(10000*r^2):=
 bnX bnV r ab S MsgSym embed unembed aa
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
theorem bnY {c C:ℝ} {f g:ℕ→ℝ} (aa:ExpSmall c C g) (h: ∀r,f r≤g r):
 ExpSmall c C f:=
 fun r ab=>(h r).trans (aa r ab)
theorem boW {F:FamSpec} {α:F.S} {e:F.S≃ReedMuller.code F.G.m F.G.mult}
 {cb L:ℕ} {h1:F.Sd→F.Sd×F.Salt} {hI:F.Sd→F.Sd×F.Sd}
  {h3:F.Sd→KeyCands cb L} {hek:F.PKs→F.Sd} {xofBytes:F.Th→F.EncBytes}
 {δ ε aa:ℝ}
 (h:QCcaBoundAt F α e (F.realXofS cb L h1 hI h3) hek xofBytes δ ε aa):
 QCcaBoundAtReal F α e cb L h1 hI h3 hek xofBytes δ ε aa:=by
 unfold QCcaBoundAtReal
 unfold QCcaBoundAt at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible refine h.trans ?_;gcongr;exact FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _)
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L h1 hI h3;with_reducible replace h:=h (FamSpec.realXofS _ cb L h1 hI h3))
  |(intro hx;with_reducible replace h:=h ((FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _).trans hx)))
theorem ag2 {F:FamSpec} {C:CoinSpec F} {α:F.S}
 {e:F.S≃ReedMuller.code F.G.m F.G.mult} {cb L:ℕ} {h1:F.Sd→F.Sd×F.Salt} {hI:F.Sd→F.Sd×F.Sd}
  {h3:F.Sd→KeyCands cb L} {hek:F.PKs→F.Sd}
 {δ ε aa:ℝ}
 (h:QCcaBoundAtC F C α e (F.realXofS cb L h1 hI h3) hek δ ε aa):
 QCcaBoundAtCReal F C α e cb L h1 hI h3 hek δ ε aa:=by
 unfold QCcaBoundAtCReal
 unfold QCcaBoundAtC at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible refine h.trans ?_;gcongr;exact FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _)
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L h1 hI h3;with_reducible replace h:=h (FamSpec.realXofS _ cb L h1 hI h3))
  |(intro hx;with_reducible replace h:=h ((FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _).trans hx)))
theorem Vb {F:FamSpec} {α:F.S} {e:F.S≃ReedMuller.code F.G.m F.G.mult}
 {cb L:ℕ} {h1:F.Sd→F.Sd×F.Salt} {hI:F.Sd→F.Sd×F.Sd}
  {h3:F.Sd→KeyCands cb L} {hek:F.PKs→F.Sd} {δ ε aa:ℝ}
 (h:QCcaMergedAt F α e (F.realXofS cb L h1 hI h3) hek δ ε aa):
 QCcaMergedAtReal F α e cb L h1 hI h3 hek δ ε aa:=by
 unfold QCcaMergedAtReal
 unfold QCcaMergedAt at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible refine h.trans ?_;gcongr;exact FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _)
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L h1 hI h3;with_reducible replace h:=h (FamSpec.realXofS _ cb L h1 hI h3))
  |(intro hx;with_reducible replace h:=h ((FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _).trans hx)))
theorem Va {F:FamSpec} {C:CoinSpec F} {α:F.S}
 {e:F.S≃ReedMuller.code F.G.m F.G.mult} {cb L:ℕ} {h1:F.Sd→F.Sd×F.Salt} {hI:F.Sd→F.Sd×F.Sd}
  {h3:F.Sd→KeyCands cb L} {hek:F.PKs→F.Sd}
 {δ ε aa:ℝ}
 (h:QCcaDepthBoundAtC F C α e (F.realXofS cb L h1 hI h3) hek δ ε aa):
 QCcaDepthBoundAtCReal F C α e cb L h1 hI h3 hek δ ε aa:=by
 unfold QCcaDepthBoundAtCReal
 unfold QCcaDepthBoundAtC at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible refine h.trans ?_;gcongr;exact FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _)
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L h1 hI h3;with_reducible replace h:=h (FamSpec.realXofS _ cb L h1 hI h3))
  |(intro hx;with_reducible replace h:=h ((FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _).trans hx)))
theorem bMD:Gamgee192CcaReal:=by
 have h:=boc
 unfold Gamgee192CcaReal
 unfold Gamgee192Cca at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible refine h.trans ?_;gcongr;exact FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _)
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L h1 hI h3;with_reducible replace h:=h (FamSpec.realXofS _ cb L h1 hI h3))
  |(intro hx;with_reducible replace h:=h ((FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _).trans hx)))
theorem bML:Gamgee256CcaReal:=by
 have h:=bog
 unfold Gamgee256CcaReal
 unfold Gamgee256Cca at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible refine h.trans ?_;gcongr;exact FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _)
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L h1 hI h3;with_reducible replace h:=h (FamSpec.realXofS _ cb L h1 hI h3))
  |(intro hx;with_reducible replace h:=h ((FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _).trans hx)))
theorem bMX (r:ℕ):GamgeeFamQCcaReal r:=by
 have h:=agL r
 unfold GamgeeFamQCcaReal
 unfold GamgeeFamQCca at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible exact boW h)
  |(with_reducible refine h.trans ?_;gcongr;exact FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _)
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L h1 hI h3;with_reducible replace h:=h (FamSpec.realXofS _ cb L h1 hI h3))
  |(intro hx;with_reducible replace h:=h ((FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _).trans hx)))
theorem bMV:GamgeeFamQCcaAsymptoticReal:=by
 have h:=bon
 unfold GamgeeFamQCcaAsymptoticReal
 unfold GamgeeFamQCcaAsymptotic at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L aa af ab;with_reducible replace h:=h (fun r=>FamSpec.realXofS _ (cb r) (L r) (aa r) (af r) (ab r)))
  |(intro ag;with_reducible replace h:=h (bnY ag fun r=>
   FamSpec.prgKAdv_realXofS_le _ (cb r) (L r) (aa r) (af r) (ab r) _)))
theorem bMC:Gamgee128QCcaMergedReal:=by
 have h:=boa
 unfold Gamgee128QCcaMergedReal
 unfold Gamgee128QCcaMerged at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible exact Vb h)
  |(with_reducible refine h.trans ?_;gcongr;exact FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _)
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L h1 hI h3;with_reducible replace h:=h (FamSpec.realXofS _ cb L h1 hI h3))
  |(intro hx;with_reducible replace h:=h ((FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _).trans hx)))
theorem bMz:Gamgee128QCcaDepthReal:=by
 have h:=bn_
 unfold Gamgee128QCcaDepthReal
 unfold Gamgee128QCcaDepth at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible exact Va h)
  |(with_reducible refine h.trans ?_;gcongr;exact FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _)
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L h1 hI h3;with_reducible replace h:=h (FamSpec.realXofS _ cb L h1 hI h3))
  |(intro hx;with_reducible replace h:=h ((FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _).trans hx)))
theorem bMI:Gamgee192QCcaReal:=by
 have h:=bod
 unfold Gamgee192QCcaReal
 unfold Gamgee192QCca at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible exact ag2 h)
  |(with_reducible refine h.trans ?_;gcongr;exact FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _)
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L h1 hI h3;with_reducible replace h:=h (FamSpec.realXofS _ cb L h1 hI h3))
  |(intro hx;with_reducible replace h:=h ((FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _).trans hx)))
theorem bMF:Gamgee192QCcaDepthReal:=by
 have h:=boe
 unfold Gamgee192QCcaDepthReal
 unfold Gamgee192QCcaDepth at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible exact Va h)
  |(with_reducible refine h.trans ?_;gcongr;exact FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _)
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L h1 hI h3;with_reducible replace h:=h (FamSpec.realXofS _ cb L h1 hI h3))
  |(intro hx;with_reducible replace h:=h ((FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _).trans hx)))
theorem bMH:Gamgee192QCcaMergedReal:=by
 have h:=bof
 unfold Gamgee192QCcaMergedReal
 unfold Gamgee192QCcaMerged at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible exact Vb h)
  |(with_reducible refine h.trans ?_;gcongr;exact FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _)
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L h1 hI h3;with_reducible replace h:=h (FamSpec.realXofS _ cb L h1 hI h3))
  |(intro hx;with_reducible replace h:=h ((FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _).trans hx)))
theorem bMQ:Gamgee256QCcaReal:=by
 have h:=boh
 unfold Gamgee256QCcaReal
 unfold Gamgee256QCca at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible exact ag2 h)
  |(with_reducible refine h.trans ?_;gcongr;exact FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _)
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L h1 hI h3;with_reducible replace h:=h (FamSpec.realXofS _ cb L h1 hI h3))
  |(intro hx;with_reducible replace h:=h ((FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _).trans hx)))
theorem bMN:Gamgee256QCcaDepthReal:=by
 have h:=boi
 unfold Gamgee256QCcaDepthReal
 unfold Gamgee256QCcaDepth at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible exact Va h)
  |(with_reducible refine h.trans ?_;gcongr;exact FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _)
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L h1 hI h3;with_reducible replace h:=h (FamSpec.realXofS _ cb L h1 hI h3))
  |(intro hx;with_reducible replace h:=h ((FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _).trans hx)))
theorem bMP:Gamgee256QCcaMergedReal:=by
 have h:=boj
 unfold Gamgee256QCcaMergedReal
 unfold Gamgee256QCcaMerged at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible exact Vb h)
  |(with_reducible refine h.trans ?_;gcongr;exact FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _)
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L h1 hI h3;with_reducible replace h:=h (FamSpec.realXofS _ cb L h1 hI h3))
  |(intro hx;with_reducible replace h:=h ((FamSpec.prgKAdv_realXofS_le _ cb L h1 hI h3 _).trans hx)))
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
theorem bMi:Gamgee128CcaReal:=by
 have h:=Gamgee.CCA.asx
 unfold Gamgee128CcaReal
 unfold Gamgee128Cca at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible refine h.trans ?_;gcongr;exact Gamgee.CCA.prgKAdv_realXofS_le cb L h1 hI h3 _)
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L h1 hI h3;with_reducible replace h:=h (Gamgee.CCA.realXofS cb L h1 hI h3))
  |(intro hx;with_reducible replace h:=h ((Gamgee.CCA.prgKAdv_realXofS_le cb L h1 hI h3 _).trans hx)))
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
theorem bM8:Gamgee128QCcaReal:=by
 have h:=Gamgee.QCCA.bqu
 unfold Gamgee128QCcaReal
 unfold Gamgee128QCca at h
 try dsimp only at h⊢
 repeat (first
  |(with_reducible refine h.trans ?_;gcongr;exact Gamgee.CCA.prgKAdv_realXofS_le cb L h1 hI h3 _)
  |(with_reducible exact h)
  |(intro x;with_reducible replace h:= @h x)
  |(intro cb L h1 hI h3;with_reducible replace h:=h (Gamgee.CCA.realXofS cb L h1 hI h3))
  |(intro hx;with_reducible replace h:=h ((Gamgee.CCA.prgKAdv_realXofS_le cb L h1 hI h3 _).trans hx)))
end Gamgee.QCCA
end
section
open scoped ENNReal
open Finset
open Cslib.Quantum (measureProb)
open Cslib.Quantum.QuantumGL (glRun aaM)
open Gamgee.DFR (avg)
namespace Gamgee.Quantum
open Gamgee.CPA
section
variable {I Y:Type} [Fintype I] [Fintype Y]
theorem bq7 (G:I→EuclideanSpace ℂ Y≃ₗᵢ[ℂ] EuclideanSpace ℂ Y)
 (φ:EuclideanSpace ℂ (I×Y)) (p:I×Y):
 (ctrlEquiv G φ).ofLp p=(G p.1 (blk φ p.1)).ofLp p.2:=rfl
end
theorem brB {ι ι':Type} [Fintype ι] [Fintype ι'] (e:ι≃ι')
 (v:EuclideanSpace ℂ ι) (i:ι'):(reidx e v).ofLp i=v.ofLp (e.symm i):=rfl
theorem brC {ι ι':Type} [Fintype ι] [Fintype ι'] (e:ι≃ι')
 (v:EuclideanSpace ℂ ι') (i:ι):((reidx e).symm v).ofLp i=v.ofLp (e i):=by
 have h:(reidx e).symm v=reidx e.symm v:=by
  rw [reidx,LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl
 rw [h,brB,Equiv.symm_symm]
namespace CircuitAttacker
variable {P:Params} {Pos Msg V:Type} [Fintype Msg] [Fintype V]
variable (A:CircuitAttacker P Pos Msg V)
noncomputable def VR (pk:PK P) (aa:Msg×Msg) (c:CT P Pos):EuclideanSpace ℂ (Bool×V):=
 A.stage2 c aa (blk (A.stage1 pk A.advice) aa)
noncomputable def eN (pk:PK P) (aa:Msg×Msg) (c:CT P Pos) (b:Bool):ℝ:=
 ∑v:V,‖(A.VR pk aa c).ofLp (b,v)‖ ^2
theorem xK (pk:PK P) (aa:Msg×Msg) (c:CT P Pos) (b:Bool):
 0≤A.eN pk aa c b:=
 sum_nonneg fun _ _=>by positivity
theorem VQ (pk:PK P) (aa:Msg×Msg) (c:CT P Pos):
 A.eN pk aa c true+A.eN pk aa c false= ‖blk (A.stage1 pk A.advice) aa‖ ^2:=by
 rw [←(A.stage2 c aa).norm_map (blk (A.stage1 pk A.advice) aa),EuclideanSpace.norm_sq_eq,
  Fintype.sum_prod_type,Fintype.sum_bool]
 rfl
theorem aib (pk:PK P) (c:Msg×Msg→CT P Pos):
 ∑aa,(A.eN pk aa (c aa) true+A.eN pk aa (c aa) false)=1:=by
 simp only [VQ]
 rw [←norm_sq_eq_sum_blk,LinearIsometryEquiv.norm_map,A.norm_advice,one_pow]
noncomputable def gQ:TwoStageWeights P Pos Msg where
 w pk aa c b:=ENNReal.ofReal (A.eN pk aa c b)
 noSignal pk aa c ab:=by
  rw [←ENNReal.ofReal_add (A.xK _ _ _ _) (A.xK _ _ _ _),
   ←ENNReal.ofReal_add (A.xK _ _ _ _) (A.xK _ _ _ _),VQ,VQ]
 total pk c:=by
  simp only [←ENNReal.ofReal_add (A.xK _ _ _ _) (A.xK _ _ _ _)]
  rw [←ENNReal.ofReal_sum_of_nonneg fun aa _=>
   add_nonneg (A.xK _ _ _ _) (A.xK _ _ _ _),A.aib pk fun _=>c,
   ENNReal.ofReal_one]
theorem bq2 (pk:PK P) (aa:Msg×Msg) (c:CT P Pos) (b:Bool):
 A.gQ.w pk aa c b=ENNReal.ofReal (A.eN pk aa c b):=rfl
omit [Fintype Msg] in
theorem bqQ (φ:EuclideanSpace ℂ (AReg Msg V)) (b:Bool) [Fintype Msg]:
 measureProb φ (univ.filter fun p=>p.2.1=b)= ∑aa,∑v,‖φ.ofLp (aa,(b,v))‖ ^2:=by
 rw [measureProb,sum_filter,Fintype.sum_prod_type]
 refine sum_congr rfl fun aa _=>?_
 rw [Fintype.sum_prod_type,Fintype.sum_bool]
 cases b<;>simp
theorem bqP (C:Code Pos Msg P.a P.b) (pk:PK P) (aa:Bool) (r:Rand P):
 measureProb (A.gameState C pk aa r) (univ.filter fun p=>p.2.1=aa)=
  ∑ab,A.eN pk ab (enc C r pk (if aa then ab.2 else ab.1)) aa:=by
 rw [bqQ]
 rfl
theorem bq0 {α β : Type} (p : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) :
    ∑' b, (p.bind f) b * g b = ∑' a, p a * ∑' b, f a b * g b := by
  calc ∑' b, (p.bind f) b * g b = ∑' b, ∑' a, p a * f a b * g b := by
        simp only [PMF.bind_apply, ENNReal.tsum_mul_right]
    _ = ∑' a, ∑' b, p a * f a b * g b := tsum_comm
    _ = _ := by simp only [mul_assoc, ENNReal.tsum_mul_left]
theorem bq1 {α : Type} (a : α) (g : α → ℝ≥0∞) : ∑' b, (PMF.pure a) b * g b = g a := by
  simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
theorem bqJ (C:Code Pos Msg P.a P.b):A.circuitCPAWin C=qCPAWin A.gQ C:=by
 unfold circuitCPAWin qCPAWin
 refine tsum_congr fun ab=>?_
 congr 1
 simp only [bqP]
 have af: ∀x:Bool×Rand P,ENNReal.ofReal
  (∑aa,A.eN ab.1 aa (enc C x.2 ab.1 (if x.1 then aa.2 else aa.1)) x.1)=
  ∑aa,A.gQ.w ab.1 aa (enc C x.2 ab.1 (if x.1 then aa.2 else aa.1)) x.1:=fun x=>
  ENNReal.ofReal_sum_of_nonneg fun aa _=>A.xK _ _ _ _
 simp only [af]
 have ag: ∀aa:Msg×Msg,∑' x:Bool×CT P Pos,chalCPA C ab.1 aa x*A.gQ.w ab.1 aa x.2 x.1=
  ∑' y:Bool×Rand P,chalDraw P y*
   A.gQ.w ab.1 aa (enc C y.2 ab.1 (if y.1 then aa.2 else aa.1)) y.1:=by
  intro aa
  simp only [chalCPA,chalDraw,encP,PMF.bind_bind,PMF.pure_bind,bq0,bq1]
 simp only [ag,Finset.mul_sum,tsum_fintype]
 exact Finset.sum_comm
end CircuitAttacker
namespace CircuitAttacker
variable {P:Params} {Pos Msg V:Type} [Fintype Msg] [Fintype V]
variable (A:CircuitAttacker P Pos Msg V)
theorem bqX (pk:PK P) (ab:Msg×Msg→CT P Pos) (af:Bool) (aa:Msg×Msg)
 (b:Bool) (v:V):
 (A.runOp pk ab af A.advice).ofLp (aa,(b,v))=(A.VR pk aa (ab aa)).ofLp (xor af b,v):=
 rfl
variable {Ω Q:Type} [Fintype Ω]
omit [Fintype Msg] [Fintype V] in
theorem ah8 [Fintype Msg] [Fintype V] (α:EuclideanSpace ℂ (AReg Msg V)) (ω:Ω):
 blk (reidx (lay Ω) (coinStart Ω α)) ω=(((Real.sqrt (Fintype.card Ω))⁻¹ :ℝ):ℂ)•α:=by
 ext p
 rw [coinStart,LinearIsometryEquiv.apply_symm_apply]
 rfl
theorem bqR [Nonempty Ω] (α:EuclideanSpace ℂ (AReg Msg V)):
 ‖coinStart Ω α‖ = ‖α‖ :=by
 rw [←(reidx (lay Ω)).norm_map]
 refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
 rw [norm_sq_eq_sum_blk]
 simp only [ah8,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
  sum_const,card_univ,nsmul_eq_mul]
 rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),←mul_assoc,mul_inv_cancel₀ (by positivity),
  one_mul]
theorem bqU (ag:Q→Ω→PK P) (ab:Q→Ω→Msg×Msg→CT P Pos)
 (af:Q→Ω→Bool) (r:Q) (b:Bool) (ω:Ω) (aa:Msg×Msg) (v:V):
 (A.predU ag ab af r (coinStart Ω A.advice)).ofLp (b,(ω,(aa,v)))=
  (((Real.sqrt (Fintype.card Ω))⁻¹ :ℝ):ℂ)*
   (A.VR (ag r ω) aa (ab r ω aa)).ofLp (xor (af r ω) b,v):=by
 change ((reidx (lay Ω)).symm (ctrlEquiv (fun ω=>A.runOp (ag r ω) (ab r ω) (af r ω))
  (reidx (lay Ω) (coinStart Ω A.advice)))).ofLp (b,(ω,(aa,v)))=_
 rw [brC,bq7]
 change (A.runOp (ag r ω) (ab r ω) (af r ω) (blk (reidx (lay Ω) (coinStart Ω A.advice)) ω)).ofLp
  (aa,(b,v))=_
 rw [ah8,map_smul]
 simp only [WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
 rw [bqX]
theorem bqV [Nonempty Ω] (ag:Q→Ω→PK P) (ab:Q→Ω→Msg×Msg→CT P Pos)
 (af:Q→Ω→Bool) (r:Q) (b:Bool):
 ∑w:PW Ω Msg V,‖(A.predU ag ab af r (coinStart Ω A.advice)).ofLp (b,w)‖ ^2=
  avg fun ω=> ∑aa,A.eN (ag r ω) aa (ab r ω aa) (xor (af r ω) b):=by
 rw [Fintype.sum_prod_type]
 unfold avg
 rw [Finset.sum_div]
 refine sum_congr rfl fun ω _=>?_
 rw [Fintype.sum_prod_type,Finset.sum_div]
 refine sum_congr rfl fun aa _=>?_
 unfold eN
 rw [Finset.sum_div]
 refine sum_congr rfl fun v _=>?_
 rw [bqU,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,
  Real.sq_sqrt (Nat.cast_nonneg _),inv_mul_eq_div]
theorem ah9 {K:Type} [Fintype K] [DecidableEq K] [Nonempty Ω]
 (af:(K→Bool)→Ω→PK P) (aa:(K→Bool)→Ω→Msg×Msg→CT P Pos)
 (ab:(K→Bool)→Ω→Bool) (s:K→Bool):
 4*((avg fun r:K→Bool=>avg fun ω=>
  ∑ag,A.eN (af r ω) ag (aa r ω ag) (xor (ab r ω) (s⬝ᵥ r)))-1/2)^2≤
  measureProb (glRun (A.predU af aa ab) (coinStart Ω A.advice))
   (univ.filter fun p=>p.1=s):=by
 have h:=aaM (A.predU af aa ab) (coinStart Ω A.advice)
  ((bqR (Ω:=Ω) A.advice).trans A.norm_advice) s
 simp only [bqV] at h
 convert h using 4
 unfold avg
 rw [Fintype.card_fun,Fintype.card_bool]
 push_cast
 rfl
end CircuitAttacker
end Gamgee.Quantum
end
section
open Finset Matrix
open Gamgee.DFR (avg avg_prod avg_equiv avg_const avg_sub avg_mono avg_finset_sum)
open Gamgee.HQCRelation (WVec Secret Cand)
open Gamgee.S2D (Mat Vec MatS Col pubRow pubU pubG bitK tM ts tMC tS tG perpU predBit predC
 wc wd wa wO u7 wN mv p0 cX We Wc)
open Gamgee.S2D.GL (ind)
namespace Gamgee.Quantum
def aiz:ZMod 2→+*Bool where
 toFun:=zb
 map_one':=by decide
 map_mul':=by decide
 map_zero':=by decide
 map_add':=by decide
variable {n:ℕ}
def zE (x y:Vec n):Fin n⊕Fin n→Bool:=qEquiv.symm (x,y)
theorem aid (x y:Vec n):candOf (zE x y)=(x,y):=by
 simp [candOf,zE]
theorem aip (x y ρ σ:Vec n):
 zE x y⬝ᵥ qEquiv.symm (ρ,σ)=zb (x⬝ᵥ ρ+y⬝ᵥ σ):=by
 have aa:zE x y=aiz∘Sum.elim x y:=by
  funext k;cases k<;>rfl
 have ab:qEquiv.symm (ρ,σ)=aiz∘Sum.elim ρ σ:=by
  funext k;cases k<;>rfl
 rw [aa,ab,←RingHom.map_dotProduct,sumElim_dotProduct_sumElim]
 rfl
section
variable {X:Type} [Fintype X] [DecidableEq X]
noncomputable def gS (f:X→ℝ) (T:X→Bool):ℝ:= ∏x,if T x then f x else 1-f x
theorem aix (f:X→ℝ) (F:X→Bool→ℝ):
 ∑T:X→Bool,gS f T* ∏x,F x (T x)= ∏x,(f x*F x true+(1-f x)*F x false):=by
 have h: ∀x,f x*F x true+(1-f x)*F x false=
  ∑b:Bool,(if b then f x else 1-f x)*F x b:=fun x=>by
  rw [Fintype.sum_bool];simp
 simp only [h]
 rw [Fintype.prod_sum]
 refine sum_congr rfl fun T _=>?_
 unfold gS
 rw [prod_mul_distrib]
theorem aiu (f:X→ℝ): ∑T:X→Bool,gS f T=1:=by
 have h:=aix f (fun _ _=>1)
 simp only [prod_const_one,mul_one] at h
 rw [h]
 exact prod_eq_one fun x _=>by ring
def Gb (aa:X) (a b:ℝ) (x:X) (c:Bool):ℝ:=if x=aa then (if c then a else b) else 1
theorem DY (f:X→ℝ) (aa:X) (a b:ℝ):
 ∑T:X→Bool,gS f T*(if T aa then a else b)=f aa*a+(1-f aa)*b:=by
 have h:=aix f (Gb aa a b)
 have ab: ∀T:X→Bool,∏x,Gb aa a b x (T x)=if T aa then a else b:=fun T=>by
  unfold Gb
  rw [Fintype.prod_ite_eq']
 have af: ∏x,(f x*Gb aa a b x true+(1-f x)*Gb aa a b x false)=
  f aa*a+(1-f aa)*b:=by
  rw [←Fintype.prod_ite_eq' aa fun x=>f x*a+(1-f x)*b]
  refine prod_congr rfl fun x _=>?_
  unfold Gb
  simp only [↓reduceIte,Bool.false_eq_true]
  split_ifs<;>ring
 rw [←af,←h]
 exact sum_congr rfl fun T _=>by rw [ab]
theorem EA {α:Type} [Fintype α] (c:(X→Bool)→ℝ) (h:(X→Bool)→α→ℝ):
 ∑T,c T*avg (h T)=avg fun x=> ∑T,c T*h T x:=by
 unfold avg
 simp only [mul_div_assoc',Finset.mul_sum,←Finset.sum_div]
 rw [Finset.sum_comm]
end
section
variable {w:ℕ}
noncomputable def u5 (w:ℕ) (f:Mat n×Vec n→ℝ):ℝ:=
 avg fun M:Mat n=>avg fun z:Secret (Fin n) w=>f (M,pubRow z M)
noncomputable def uZ (f:Mat n×Vec n→ℝ):ℝ:=
 avg fun M:Mat n=>avg fun v:Vec n=>f (M,v)
noncomputable def DW (f:Mat n×Vec n→ℝ) (z:Secret (Fin n) w) (M:Mat n)
 (ρ σ t:Vec n):ℝ:=
 if bitK z ρ σ=0 then f (tM ρ σ (perpU ρ t) M,ts ρ (perpU ρ t) (pubRow z M))
 else 1-f (tM ρ σ (perpU ρ t) M,ts ρ (perpU ρ t) (pubRow z M))
noncomputable def Je (w:ℕ) (f:Mat n×Vec n→ℝ):ℝ:=
 avg fun M:Mat n=>avg fun z:Secret (Fin n) w=>avg fun ρ:Vec n=>avg fun σ:Vec n=>
  avg fun t:Vec n=>DW f z M ρ σ t
def vB (T:Mat n×Vec n→Bool):Mat n→Vec n→Bool:=fun M S=>T (M,S)
theorem bru (D:Mat n→Vec n→Bool):
 wc w D=avg fun M:Mat n=>avg fun z:Secret (Fin n) w=>avg fun ρ:Vec n=>
  avg fun σ:Vec n=>avg fun t:Vec n=>
   ind (predBit D M (pubRow z M) ρ σ t=bitK z ρ σ):=by
 unfold wc avg
 simp only [←Finset.sum_div,div_div]
 congr 1
 ring
theorem brz (D:Mat n→Vec n→Bool):
 wd w D=avg fun M:Mat n=>avg fun z:Secret (Fin n) w=>cX (D M (pubRow z M)):=by
 unfold wd avg
 simp only [←Finset.sum_div,div_div]
 congr 1
 ring
theorem brg (D:Mat n→Vec n→Bool):
 wa D=avg fun M:Mat n=>avg fun v:Vec n=>cX (D M v):=by
 unfold wa avg
 simp only [←Finset.sum_div,div_div]
 congr 1
 ring
theorem Jc (c:Bool):cX c=if c then 1 else 0:=rfl
theorem aih (b:ZMod 2) (y:ℝ):
 y*ind (0=b)+(1-y)*ind (1=b)=if b=0 then y else 1-y:=by
 rcases Gamgee.S2D.GL.xP b with h|h<;>subst h<;>simp [ind]
theorem brG (f:Mat n×Vec n→ℝ) (M:Mat n) (S ρ σ t:Vec n) (b:ZMod 2):
 ∑T,gS f T*ind (predBit (vB T) M S ρ σ t=b)=
  if b=0 then f (tM ρ σ (perpU ρ t) M,ts ρ (perpU ρ t) S)
  else 1-f (tM ρ σ (perpU ρ t) M,ts ρ (perpU ρ t) S):=by
 have h: ∀T:Mat n×Vec n→Bool,ind (predBit (vB T) M S ρ σ t=b)=
  if T (tM ρ σ (perpU ρ t) M,ts ρ (perpU ρ t) S) then ind (0=b) else ind (1=b):=by
  intro T
  unfold predBit vB
  split_ifs<;>rfl
 rw [sum_congr rfl fun T _=>by rw [h T],DY,aih]
theorem brM (f:Mat n×Vec n→ℝ):
 ∑T,gS f T*wc w (vB T)=Je w f:=by
 simp only [bru,EA]
 unfold Je DW
 refine congrArg avg (funext fun M=>congrArg avg (funext fun z=>congrArg avg (funext fun ρ=>
  congrArg avg (funext fun σ=>congrArg avg (funext fun t=>?_)))))
 exact brG f M (pubRow z M) ρ σ t (bitK z ρ σ)
theorem brO (f:Mat n×Vec n→ℝ):
 ∑T,gS f T*wd w (vB T)=u5 w f:=by
 simp only [brz,EA]
 unfold u5
 refine congrArg avg (funext fun M=>congrArg avg (funext fun z=>?_))
 simp only [vB,Jc,DY]
 ring
theorem brJ (f:Mat n×Vec n→ℝ):
 ∑T,gS f T*wa (vB T)=uZ f:=by
 simp only [brg,EA]
 unfold uZ
 refine congrArg avg (funext fun M=>congrArg avg (funext fun v=>?_))
 simp only [vB,Jc,DY]
 ring
theorem brs (af:1≤w) (ag:w≤n) (f:Mat n×Vec n→ℝ):
 Je w f-1/2=(1-p0 n)/2*(u5 w f-uZ f):=by
 have ah: ∑T,gS f T*(wc w (vB T)-1/2)=
  ∑T,gS f T*((1-p0 n)/2*(wd w (vB T)-wa (vB T))):=
  sum_congr rfl fun T _=>by rw [We (vB T) af ag]
 have aa: ∑T,gS f T*(wc w (vB T)-1/2)=Je w f-1/2:=by
  simp only [mul_sub,sum_sub_distrib,brM,←sum_mul,aiu,one_mul]
 have ab: ∑T,gS f T*((1-p0 n)/2*(wd w (vB T)-wa (vB T)))=
  (1-p0 n)/2*(u5 w f-uZ f):=by
  rw [←brO,←brJ,mul_sub,Finset.mul_sum,Finset.mul_sum,
   ←sum_sub_distrib]
  exact sum_congr rfl fun T _=>by ring
 rw [←aa,ah,ab]
end
section
variable {a w:ℕ}
noncomputable def u4 (w:ℕ) (f:Mat n×MatS n a×Vec n×Col a→ℝ):ℝ:=
 avg fun M:Mat n=>avg fun S:MatS n a=>avg fun z:Secret (Fin n) w=>
  f (M,S,pubU z M,pubG z S)
noncomputable def v_ (w:ℕ) (f:Mat n×MatS n a×Vec n×Col a→ℝ):ℝ:=
 avg fun M:Mat n=>avg fun S:MatS n a=>avg fun z:Secret (Fin n) w=>
  avg fun g:Col a=>f (M,S,pubU z M,g)
noncomputable def gy (f:Mat n×MatS n a×Vec n×Col a→ℝ):ℝ:=
 avg fun M:Mat n=>avg fun S:MatS n a=>avg fun v:Vec n=>avg fun g:Col a=>
  f (M,S,v,g)
noncomputable def DV (f:Mat n×MatS n a×Vec n×Col a→ℝ) (z:Secret (Fin n) w)
 (M:Mat n) (S:MatS n a) (ρ σ t:Vec n) (aa:Col a):ℝ:=
 if bitK z ρ σ=0 then
  f (tMC ρ σ (perpU ρ t) M,tS ρ σ aa M S,ts ρ (perpU ρ t) (pubU z M),tG ρ aa (pubU z M) (pubG z S))
 else 1-
  f (tMC ρ σ (perpU ρ t) M,tS ρ σ aa M S,ts ρ (perpU ρ t) (pubU z M),tG ρ aa (pubU z M) (pubG z S))
noncomputable def Jd (w:ℕ) (f:Mat n×MatS n a×Vec n×Col a→ℝ):ℝ:=
 avg fun M:Mat n=>avg fun S:MatS n a=>avg fun z:Secret (Fin n) w=>
  avg fun ρ:Vec n=>avg fun σ:Vec n=>avg fun t:Vec n=>avg fun aa:Col a=>
   DV f z M S ρ σ t aa
def iA (T : Mat n × MatS n a × Vec n × Col a → Bool) : Mat n → MatS n a → Vec n → Col a → Bool :=
 fun M S U G => T (M, S, U, G)
theorem brt (D : Mat n → MatS n a → Vec n → Col a → Bool) :
 wO w D = avg fun M : Mat n => avg fun S : MatS n a => avg fun z : Secret (Fin n) w =>
  avg fun ρ : Vec n => avg fun σ : Vec n => avg fun t : Vec n => avg fun aa : Col a =>
   ind (predC D M S (pubU z M) (pubG z S) ρ σ t aa = bitK z ρ σ) := by
 unfold wO avg
 simp only [← Finset.sum_div, div_div]
 congr 1
 ring
theorem brx (D : Mat n → MatS n a → Vec n → Col a → Bool) :
 u7 w D = avg fun M : Mat n => avg fun S : MatS n a => avg fun z : Secret (Fin n) w =>
  cX (D M S (pubU z M) (pubG z S)) := by
 unfold u7 avg
 simp only [← Finset.sum_div, div_div]
 congr 1
 ring
theorem brm (D : Mat n → MatS n a → Vec n → Col a → Bool) :
 wN w D = avg fun M : Mat n => avg fun S : MatS n a => avg fun z : Secret (Fin n) w =>
  avg fun g : Col a => cX (D M S (pubU z M) g) := by
 unfold wN avg
 simp only [← Finset.sum_div, div_div]
 congr 1
 ring
theorem bre (D : Mat n → MatS n a → Vec n → Col a → Bool) :
 mv D = avg fun M : Mat n => avg fun S : MatS n a => avg fun v : Vec n =>
  avg fun g : Col a => cX (D M S v g) := by
 unfold mv avg
 simp only [← Finset.sum_div, div_div]
 congr 1
 ring
theorem brH (f:Mat n×MatS n a×Vec n×Col a→ℝ) (M:Mat n) (S:MatS n a)
 (U:Vec n) (G:Col a) (ρ σ t:Vec n) (aa:Col a) (b:ZMod 2):
 ∑T,gS f T*ind (predC (iA T) M S U G ρ σ t aa=b)=
  if b=0 then f (tMC ρ σ (perpU ρ t) M,tS ρ σ aa M S,ts ρ (perpU ρ t) U,tG ρ aa U G)
  else 1-f (tMC ρ σ (perpU ρ t) M,tS ρ σ aa M S,ts ρ (perpU ρ t) U,tG ρ aa U G):=by
 have h: ∀T:Mat n×MatS n a×Vec n×Col a→Bool,
  ind (predC (iA T) M S U G ρ σ t aa=b)=
   if T (tMC ρ σ (perpU ρ t) M,tS ρ σ aa M S,ts ρ (perpU ρ t) U,tG ρ aa U G) then
    ind (0=b) else ind (1=b):=by
  intro T
  unfold predC iA
  split_ifs<;>rfl
 rw [sum_congr rfl fun T _=>by rw [h T],DY,aih]
theorem brL (f:Mat n×MatS n a×Vec n×Col a→ℝ):
 ∑T,gS f T*wO w (iA T)=Jd w f:=by
 simp only [brt,EA]
 unfold Jd DV
 refine congrArg avg (funext fun M=>congrArg avg (funext fun S=>congrArg avg (funext fun z=>
  congrArg avg (funext fun ρ=>congrArg avg (funext fun σ=>congrArg avg (funext fun t=>
   congrArg avg (funext fun aa=>?_)))))))
 exact brH f M S (pubU z M) (pubG z S) ρ σ t aa (bitK z ρ σ)
theorem brN (f:Mat n×MatS n a×Vec n×Col a→ℝ):
 ∑T,gS f T*u7 w (iA T)=u4 w f:=by
 simp only [brx,EA]
 unfold u4
 refine congrArg avg (funext fun M=>congrArg avg (funext fun S=>congrArg avg
  (funext fun z=>?_)))
 simp only [iA,Jc,DY]
 ring
theorem brK (f:Mat n×MatS n a×Vec n×Col a→ℝ):
 ∑T,gS f T*wN w (iA T)=v_ w f:=by
 simp only [brm,EA]
 unfold v_
 refine congrArg avg (funext fun M=>congrArg avg (funext fun S=>congrArg avg
  (funext fun z=>congrArg avg (funext fun g=>?_))))
 simp only [iA,Jc,DY]
 ring
theorem brI (f:Mat n×MatS n a×Vec n×Col a→ℝ):
 ∑T,gS f T*mv (iA T)=gy f:=by
 simp only [bre,EA]
 unfold gy
 refine congrArg avg (funext fun M=>congrArg avg (funext fun S=>congrArg avg
  (funext fun v=>congrArg avg (funext fun g=>?_))))
 simp only [iA,Jc,DY]
 ring
theorem brr (af:1≤w) (ag:w≤n) (f:Mat n×MatS n a×Vec n×Col a→ℝ):
 Jd w f-1/2=(u4 w f-(p0 n*v_ w f+(1-p0 n)*gy f))/2:=by
 have ah: ∑T,gS f T*(wO w (iA T)-1/2)=
  ∑T,gS f T*((u7 w (iA T)-
   (p0 n*wN w (iA T)+(1-p0 n)*mv (iA T)))/2):=
  sum_congr rfl fun T _=>by rw [Wc (iA T) af ag]
 have aa: ∑T,gS f T*(wO w (iA T)-1/2)=Jd w f-1/2:=by
  simp only [mul_sub,sum_sub_distrib,brL,←sum_mul,aiu,one_mul]
 have ab: ∑T,gS f T*((u7 w (iA T)-
  (p0 n*wN w (iA T)+(1-p0 n)*mv (iA T)))/2)=
  (u4 w f-(p0 n*v_ w f+(1-p0 n)*gy f))/2:=by
  rw [←brN,←brK,←brI,Finset.mul_sum,Finset.mul_sum,
   ←sum_add_distrib,←sum_sub_distrib,Finset.sum_div]
  exact sum_congr rfl fun T _=>by ring
 rw [←aa,ah,ab]
end
end Gamgee.Quantum
end
section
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
theorem Jl {α:Type} [Fintype α] (f:α→ℝ):avg f^2≤avg fun x=>f x^2:=by
 unfold avg
 rcases Nat.eq_zero_or_pos (Fintype.card α) with h|h
 ·simp [h]
 have aa:(0:ℝ)<Fintype.card α:=by exact_mod_cast h
 have ab:=sq_sum_le_card_mul_sum_sq (s:=(univ:Finset α)) (f:=f)
 rw [card_univ] at ab
 rw [div_pow,div_le_div_iff₀ (by positivity) aa]
 nlinarith
theorem bq4 {α:Type} [Fintype α] [Nonempty α] {f:α→ℝ} (h: ∀x,f x≤1):
 avg f≤1:=
 (avg_mono h).trans_eq (avg_const 1)
theorem AK {α:Type} [Fintype α] [Nonempty α] {f:α→ℝ} (h: ∀x,0≤f x∧f x≤1):
 0≤avg f∧avg f≤1:=
 ⟨avg_nonneg fun x=>(h x).1,bq4 fun x=>(h x).2⟩
theorem brq {α:Type} [Fintype α] (p:PMF α) (g:α→PMF Bool):
 pr (p.bind g)= ∑a,(p a).toReal*pr (g a):=by
 unfold pr
 rw [PMF.bind_apply,tsum_fintype,
  ENNReal.toReal_sum fun a _=>ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
 simp only [ENNReal.toReal_mul]
theorem bro (p : ℝ≥0∞) (ab : p ≤ 1) (aa : Bool) :
    pr ((bern p ab).bind fun af => PMF.pure (decide (af = aa))) = (bern p ab aa).toReal := by
  unfold pr
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  cases aa <;> simp [PMF.pure_apply]
namespace CircuitAttacker
variable {P:Params} {Pos Msg V:Type} [Fintype Msg] [Fintype V]
variable (A:CircuitAttacker P Pos Msg V)
theorem ah_ (pk:PK P) (aa:Msg×Msg) (c:CT P Pos) (ab:Bool):
 (marg A.gQ pk aa).toReal*
  pr ((bern (acc A.gQ pk aa c) (acc_le_one A.gQ pk aa c)).bind
   fun af=>PMF.pure (decide (af=ab)))=A.eN pk aa c ab:=by
 rw [bro,←ENNReal.toReal_mul,←aiy,bq2,
  ENNReal.toReal_ofReal (A.xK _ _ _ _)]
theorem aia (pk:PK P) (g:Msg×Msg→PMF Bool):
 pr ((first A.gQ pk).bind g)= ∑aa,(marg A.gQ pk aa).toReal*pr (g aa):=by
 rw [brq]
 rfl
theorem VT (pk:PK P) (c:Msg×Msg→CT P Pos) (b:Bool):
 ∑aa,A.eN pk aa (c aa) (!b)=1- ∑aa,A.eN pk aa (c aa) b:=by
 have h:=A.aib pk c
 rw [sum_add_distrib] at h
 cases b<;>simp only [Bool.not_false,Bool.not_true]<;>linarith
noncomputable def wJ (C:Code Pos Msg P.a P.b) (i:ℕ) (x:Mat P.n×Vec P.n):ℝ:=
 avg fun ω:CoinsK P=> ∑aa,A.eN (pkK i x.1 x.2 ω) aa (ctK C i x.1 x.2 ω aa) (flK P ω)
theorem bqT (C:Code Pos Msg P.a P.b) (M:Mat P.n) (S:Fin P.a→Vec P.n):
 pr (BK C (shadow A.gQ) M S)= ∑aa,avg fun b:Bool=>avg fun ab:EncRows P=>
  avg fun af:EncRows P=>A.eN (M,S) aa (enc C (ab,af) (M,S) (if b then aa.2 else aa.1)) b:=by
 simp only [BK,shadow,PMF.bind_bind,PMF.pure_bind]
 rw [aia]
 refine sum_congr rfl fun aa _=>?_
 simp only [coin,randd,PMF.bind_bind,PMF.pure_bind,pr_bind_unif,←avg_const_mul,
  ah_]
theorem ah6 (C:Code Pos Msg P.a P.b) (i:ℕ) (M:Mat P.n) (s:Vec P.n):
 A.wJ C i (M,s)=pr (BKH (BK C (shadow A.gQ)) i M s):=by
 simp only [BKH,pr_bind_unif,bqT]
 unfold wJ
 simp only [avg_prod,avg_finset_sum]
 rfl
theorem VS (pk:PK P) (c:Msg×Msg→CT P Pos) (b:Bool):
 0≤ ∑aa,A.eN pk aa (c aa) b∧ ∑aa,A.eN pk aa (c aa) b≤1:=by
 have h:=A.VT pk c b
 have ab:0≤ ∑aa,A.eN pk aa (c aa) (!b):=sum_nonneg fun aa _=>A.xK _ _ _ _
 exact ⟨sum_nonneg fun aa _=>A.xK _ _ _ _,by linarith⟩
theorem bqL (P:Params) (k:ℕ) (g:CoinsK P→ℝ) (af: ∀ω,0≤g ω∧g ω≤1):
 |avg (fun o:CoinsKW P k=>g (keyCoins P k o))-avg g| ≤Gamgee.Join.etaK P k:=by
 simp only [avg_prod,keyCoins]
 set ab:(Fin P.a→Vec P.n)→KeyRows P→KeyRows P→Bool→ℝ:=
  fun u X Y aa=>avg fun al:EncRows P=>avg fun an:EncRows P=>
   g (u,(X,(Y,(aa,(al,an))))) with au
 have ai: ∀u X Y aa,0≤ab u X Y aa∧ab u X Y aa≤1:=fun u X Y aa=>
  Gamgee.Join.d_ _
   (fun _=>(Gamgee.Join.d_ _ (fun _=>(af _).1) (fun _=>(af _).2)).1)
   (fun _=>(Gamgee.Join.d_ _ (fun _=>(af _).1) (fun _=>(af _).2)).2)
 have aq: ∀u X Y aa,
  |(avg fun aj:Fin P.b→Words k P.wr=>avg fun ak:Fin P.b→Words k P.wr=>
   g (u,(X,(Y,(aa,((randW P k (aj,ak)).1,(randW P k (aj,ak)).2))))))-
   ab u X Y aa| ≤Gamgee.Sampler.U P.n P.wr k^(2*P.b)-1:=fun u X Y aa=>
  Gamgee.Join.F_ P k (fun R=>g (u,(X,(Y,(aa,(R.1,R.2))))))
   (fun _=>(af _).1) (fun _=>(af _).2)
 have ar: ∀u,
  |(avg fun ag:Fin P.a→Words k P.w=>avg fun ah:Fin P.a→Words k P.w=>
   avg fun aa:Bool=>
    ab u (Gamgee.Join.keyW P k (ag,ah)).1 (Gamgee.Join.keyW P k (ag,ah)).2 aa)-
   avg (fun X:KeyRows P=>avg fun Y:KeyRows P=>avg fun aa:Bool=>ab u X Y aa)| ≤
   Gamgee.Sampler.U P.n P.w k^(2*P.a)-1:=fun u=>
  Gamgee.Join.VF P k (fun X Y=>avg fun aa:Bool=>ab u X Y aa)
   (fun X Y=>(Gamgee.Join.d_ _ (fun _=>(ai u X Y _).1)
    (fun _=>(ai u X Y _).2)).1)
   (fun X Y=>(Gamgee.Join.d_ _ (fun _=>(ai u X Y _).1)
    (fun _=>(ai u X Y _).2)).2)
 refine Gamgee.Join.dj fun u=>?_
 have ao:=Gamgee.Join.dj fun ag:Fin P.a→Words k P.w=>
  Gamgee.Join.dj fun ah:Fin P.a→Words k P.w=>Gamgee.Join.dj fun aa:Bool=>
   aq u (Gamgee.Join.keyW P k (ag,ah)).1 (Gamgee.Join.keyW P k (ag,ah)).2 aa
 exact (Gamgee.Join.Vz ao (ar u)).trans (le_of_eq (by unfold Gamgee.Join.etaK;ring))
variable {Ω:Type} [Fintype Ω] [Nonempty Ω]
noncomputable def uB (κ : Ω → CoinsK P) (C : Code Pos Msg P.a P.b) (i : ℕ)
 (x : Mat P.n × Vec P.n) : ℝ :=
 avg fun ω : Ω => ∑ aa, A.eN (pkK i x.1 x.2 (κ ω)) aa (ctK C i x.1 x.2 (κ ω) aa) (flK P (κ ω))
omit [Nonempty Ω] in
theorem ah7 (κ : Ω → CoinsK P) (η : ℝ)
 (ab : ∀ g : CoinsK P → ℝ, (∀ ω, 0 ≤ g ω ∧ g ω ≤ 1) → |avg (fun o => g (κ o)) - avg g| ≤ η)
 (C : Code Pos Msg P.a P.b) (i : ℕ) (x : Mat P.n × Vec P.n) :
 |A.uB κ C i x - A.wJ C i x| ≤ η :=
 ab (fun ω => ∑ aa, A.eN (pkK i x.1 x.2 ω) aa (ctK C i x.1 x.2 ω aa) (flK P ω))
  fun _ => A.VS _ _ _
theorem bqO (κ : Ω → CoinsK P) (C : Code Pos Msg P.a P.b) (i : ℕ) (M : Mat P.n)
    (z : Secret (Fin P.n) P.w) (ρ σ : Vec P.n) :
    (avg fun ω : OmK P Ω => ∑ aa, A.eN (pkFK κ i M (pubRow z M) (qEquiv.symm (ρ, σ)) ω) aa
        (ctFK κ C i M (pubRow z M) (qEquiv.symm (ρ, σ)) ω aa)
        (xor (flFK κ (qEquiv.symm (ρ, σ)) ω) (zE z.1.1 z.2.1 ⬝ᵥ qEquiv.symm (ρ, σ)))) =
      avg fun t : Vec P.n => Gamgee.Quantum.DW (A.uB κ C i) z M ρ σ t := by
  rw [avg_prod]
  refine congrArg avg (funext fun t => ?_)
  simp only [pkFK, ctFK, flFK, Equiv.apply_symm_apply, aip]
  rw [show z.1.1 ⬝ᵥ ρ + z.2.1 ⬝ᵥ σ = bitK z ρ σ from rfl]
  unfold Gamgee.Quantum.DW
  rcases Gamgee.S2D.GL.xP (bitK z ρ σ) with h | h <;> rw [h]
  · simp only [show zb 0 = false from rfl, Bool.xor_false, ↓reduceIte]
    rfl
  · simp only [show zb 1 = true from rfl, Bool.xor_true, one_ne_zero, ↓reduceIte]
    simp only [VT]
    rw [avg_sub, avg_const]
    rfl
theorem bqM (κ : Ω → CoinsK P) (C : Code Pos Msg P.a P.b) (i : ℕ) (M : Mat P.n)
 (z : Secret (Fin P.n) P.w) :
 (avg fun r : Fin P.n ⊕ Fin P.n → Bool => avg fun ω : OmK P Ω =>
  ∑ aa, A.eN (pkFK κ i M (pubRow z M) r ω) aa (ctFK κ C i M (pubRow z M) r ω aa)
   (xor (flFK κ r ω) (zE z.1.1 z.2.1 ⬝ᵥ r))) =
  avg fun ρ : Vec P.n => avg fun σ : Vec P.n => avg fun t : Vec P.n =>
   Gamgee.Quantum.DW (A.uB κ C i) z M ρ σ t := by
 rw [← avg_equiv qEquiv.symm, avg_prod]
 exact congrArg avg (funext fun ρ => congrArg avg (funext fun σ =>
  A.bqO κ C i M z ρ σ))
open Classical in
theorem bqN (κ : Ω → CoinsK P) (C : Code Pos Msg P.a P.b) (i : ℕ) (M : Mat P.n)
 (z : Secret (Fin P.n) P.w) :
 4 * ((avg fun ρ : Vec P.n => avg fun σ : Vec P.n => avg fun t : Vec P.n =>
  Gamgee.Quantum.DW (A.uB κ C i) z M ρ σ t) - 1 / 2) ^ 2 ≤
  measureProb (A.decK κ C i M (pubRow z M))
   (univ.filter fun p => IsSolution P.w M (pubRow z M) (candOf p.1)) := by
 have h := A.ah9 (pkFK κ i M (pubRow z M)) (ctFK κ C i M (pubRow z M)) (flFK κ)
  (zE z.1.1 z.2.1)
 rw [bqM] at h
 refine h.trans (measureProb_mono _ fun p aa => ?_)
 simp only [mem_filter, mem_univ, true_and] at aa ⊢
 rw [aa, aid]
 exact ⟨z.1.2, z.2.2, rfl⟩
theorem bqZ (κ : Ω → CoinsK P) (C : Code Pos Msg P.a P.b) (i : ℕ) (ai : 1 ≤ P.w) :
 (1 - p0 P.n) ^ 2 * (u5 P.w (A.uB κ C i) - uZ (A.uB κ C i)) ^ 2 ≤
  A.succKi κ C i := by
 set f := A.uB κ C i
 have ag := brs ai P.hw f
 set b : Mat P.n → Secret (Fin P.n) P.w → ℝ := fun M z =>
  (avg fun ρ : Vec P.n => avg fun σ : Vec P.n => avg fun t : Vec P.n =>
   Gamgee.Quantum.DW f z M ρ σ t) - 1 / 2 with af
 have ah : (avg fun M => avg fun z => b M z) = Je P.w f - 1 / 2 := by
  simp only [af, avg_sub, avg_const]
  rfl
 have aa : (avg fun M => avg fun z => b M z) ^ 2 ≤ avg fun M => avg fun z => b M z ^ 2 :=
  (Jl _).trans (avg_mono fun M => Jl _)
 have ab : (avg fun M : Mat P.n => avg fun z : Secret (Fin P.n) P.w => 4 * b M z ^ 2) ≤
  A.succKi κ C i :=
  avg_mono fun M => avg_mono fun z => A.bqN κ C i M z
 simp only [avg_const_mul] at ab
 rw [ah, ag] at aa
 nlinarith
noncomputable def Ce (C:Code Pos Msg P.a P.b) (j:ℕ)
 (x:Mat P.n×MatS P.n P.a×Vec P.n×Col P.a):ℝ:=
 avg fun ω:CoinsC P=> ∑aa,A.eN (x.1,x.2.1) aa (ctC C j x.1 x.2.1 x.2.2.1 x.2.2.2 ω aa)
  (flC P ω)
theorem bqS (C:Code Pos Msg P.a P.b) (M:Mat P.n) (S:MatS P.n P.a)
 (U:Fin P.b→Vec P.n) (G:Fin P.a→Fin P.b→ZMod 2):
 pr (BC C (shadow A.gQ) M S U G)= ∑aa,avg fun b:Bool=>
  A.eN (M,S) aa (U,wire C G (if b then aa.2 else aa.1)) b:=by
 simp only [BC,shadow,PMF.bind_bind,PMF.pure_bind]
 rw [aia]
 refine sum_congr rfl fun aa _=>?_
 simp only [coin,pr_bind_unif,←avg_const_mul,ah_]
theorem bqE (C:Code Pos Msg P.a P.b) (j:ℕ) (M:Mat P.n) (S:MatS P.n P.a)
 (u:Vec P.n) (g:Col P.a):
 A.Ce C j (M,S,u,g)=pr (BCH (BC C (shadow A.gQ)) j M S u g):=by
 simp only [BCH,pr_bind_unif,bqS]
 unfold Ce
 simp only [avg_prod,avg_finset_sum]
 rfl
theorem bqK (P:Params) (k:ℕ) (g:CoinsC P→ℝ) (aa: ∀ω,0≤g ω∧g ω≤1):
 |avg (fun o:CoinsCW P k=>g (encCoins P k o))-avg g| ≤Gamgee.Join.etaC P k:=by
 simp only [avg_prod,encCoins]
 unfold Gamgee.Join.etaC
 refine Gamgee.Join.dj fun af=>Gamgee.Join.dj fun ab=>?_
 exact Gamgee.Join.F_ P k (fun R=>avg fun ag:Bool=>g (af,(ab,(R.1,(R.2,ag)))))
  (fun _=>(Gamgee.Join.d_ _ (fun _=>(aa _).1) (fun _=>(aa _).2)).1)
  (fun _=>(Gamgee.Join.d_ _ (fun _=>(aa _).1) (fun _=>(aa _).2)).2)
noncomputable def uA (κ : Ω → CoinsC P) (C : Code Pos Msg P.a P.b) (j : ℕ)
 (x : Mat P.n × MatS P.n P.a × Vec P.n × Col P.a) : ℝ :=
 avg fun ω : Ω => ∑ aa, A.eN (x.1, x.2.1) aa
  (ctC C j x.1 x.2.1 x.2.2.1 x.2.2.2 (κ ω) aa) (flC P (κ ω))
omit [Nonempty Ω] in
theorem bqF (κ : Ω → CoinsC P) (η : ℝ)
 (ab : ∀ g : CoinsC P → ℝ, (∀ ω, 0 ≤ g ω ∧ g ω ≤ 1) → |avg (fun o => g (κ o)) - avg g| ≤ η)
 (C : Code Pos Msg P.a P.b) (j : ℕ) (x : Mat P.n × MatS P.n P.a × Vec P.n × Col P.a) :
 |A.uA κ C j x - A.Ce C j x| ≤ η :=
 ab (fun ω => ∑ aa, A.eN (x.1, x.2.1) aa (ctC C j x.1 x.2.1 x.2.2.1 x.2.2.2 ω aa) (flC P ω))
  fun _ => A.VS _ _ _
theorem ah5 (κ : Ω → CoinsC P) (C : Code Pos Msg P.a P.b) (j : ℕ)
 (x : Mat P.n × MatS P.n P.a × Vec P.n × Col P.a) :
 0 ≤ A.uA κ C j x ∧ A.uA κ C j x ≤ 1 :=
 AK fun _ => A.VS _ _ _
theorem bqI (κ : Ω → CoinsC P) (C : Code Pos Msg P.a P.b) (j : ℕ) (M : Mat P.n)
    (S : MatS P.n P.a) (z : Secret (Fin P.n) P.wr) (ρ σ : Vec P.n) :
    (avg fun ω : OmC P Ω => ∑ aa, A.eN (pkFC M S (qEquiv.symm (ρ, σ)) ω) aa
        (ctFC κ C j M S (pubU z M) (pubG z S) (qEquiv.symm (ρ, σ)) ω aa)
        (xor (flFC κ (qEquiv.symm (ρ, σ)) ω) (zE z.1.1 z.2.1 ⬝ᵥ qEquiv.symm (ρ, σ)))) =
      avg fun t : Vec P.n => avg fun ab : Col P.a =>
        Gamgee.Quantum.DV (A.uA κ C j) z M S ρ σ t ab := by
  rw [avg_prod]
  refine congrArg avg (funext fun t => ?_)
  rw [avg_prod]
  refine congrArg avg (funext fun ab => ?_)
  simp only [pkFC, ctFC, flFC, Equiv.apply_symm_apply, aip]
  rw [show z.1.1 ⬝ᵥ ρ + z.2.1 ⬝ᵥ σ = bitK z ρ σ from rfl]
  unfold Gamgee.Quantum.DV
  rcases Gamgee.S2D.GL.xP (bitK z ρ σ) with h | h <;> rw [h]
  · simp only [show zb 0 = false from rfl, Bool.xor_false, ↓reduceIte]
    rfl
  · simp only [show zb 1 = true from rfl, Bool.xor_true, one_ne_zero, ↓reduceIte]
    simp only [VT]
    rw [avg_sub, avg_const]
    rfl
theorem bqG (κ : Ω → CoinsC P) (C : Code Pos Msg P.a P.b) (j : ℕ) (M : Mat P.n)
 (S : MatS P.n P.a) (z : Secret (Fin P.n) P.wr) :
 (avg fun r : Fin P.n ⊕ Fin P.n → Bool => avg fun ω : OmC P Ω =>
  ∑ aa, A.eN (pkFC M S r ω) aa (ctFC κ C j M S (pubU z M) (pubG z S) r ω aa)
   (xor (flFC κ r ω) (zE z.1.1 z.2.1 ⬝ᵥ r))) =
  avg fun ρ : Vec P.n => avg fun σ : Vec P.n => avg fun t : Vec P.n => avg fun ab : Col P.a =>
   Gamgee.Quantum.DV (A.uA κ C j) z M S ρ σ t ab := by
 rw [← avg_equiv qEquiv.symm, avg_prod]
 exact congrArg avg (funext fun ρ => congrArg avg (funext fun σ =>
  A.bqI κ C j M S z ρ σ))
open Classical in
theorem bqH (κ : Ω → CoinsC P) (C : Code Pos Msg P.a P.b) (j : ℕ) (M : Mat P.n)
 (S : MatS P.n P.a) (z : Secret (Fin P.n) P.wr) :
 4 * ((avg fun ρ : Vec P.n => avg fun σ : Vec P.n => avg fun t : Vec P.n =>
  avg fun ab : Col P.a => Gamgee.Quantum.DV (A.uA κ C j) z M S ρ σ t ab) - 1 / 2) ^ 2 ≤
  measureProb (A.decC κ C j M S (pubU z M) (pubG z S))
   (univ.filter fun p => IsSolutionC P.wr M S (pubU z M) (pubG z S) (candOf p.1)) := by
 have h := A.ah9 (pkFC M S) (ctFC κ C j M S (pubU z M) (pubG z S)) (flFC κ)
  (zE z.1.1 z.2.1)
 rw [bqG] at h
 refine h.trans (measureProb_mono _ fun p aa => ?_)
 simp only [mem_filter, mem_univ, true_and] at aa ⊢
 rw [aa, aid]
 exact ⟨z.1.2, z.2.2, rfl, rfl⟩
theorem bqY (κ : Ω → CoinsC P) (C : Code Pos Msg P.a P.b) (j : ℕ) (ai : 1 ≤ P.wr) :
 (u4 P.wr (A.uA κ C j) - (p0 P.n * v_ P.wr (A.uA κ C j) +
  (1 - p0 P.n) * gy (A.uA κ C j))) ^ 2 ≤ A.succCj κ C j := by
 set f := A.uA κ C j
 have ag := brr ai P.hwr f
 set b : Mat P.n → MatS P.n P.a → Secret (Fin P.n) P.wr → ℝ := fun M S z =>
  (avg fun ρ : Vec P.n => avg fun σ : Vec P.n => avg fun t : Vec P.n => avg fun aj : Col P.a =>
   Gamgee.Quantum.DV f z M S ρ σ t aj) - 1 / 2 with af
 have ah : (avg fun M => avg fun S => avg fun z => b M S z) = Jd P.wr f - 1 / 2 := by
  simp only [af, avg_sub, avg_const]
  rfl
 have aa : (avg fun M => avg fun S => avg fun z => b M S z) ^ 2 ≤
  avg fun M => avg fun S => avg fun z => b M S z ^ 2 :=
  (Jl _).trans (avg_mono fun M => (Jl _).trans (avg_mono fun S => Jl _))
 have ab : (avg fun M : Mat P.n => avg fun S : MatS P.n P.a =>
  avg fun z : Secret (Fin P.n) P.wr => 4 * b M S z ^ 2) ≤ A.succCj κ C j :=
  avg_mono fun M => avg_mono fun S => avg_mono fun z => A.bqH κ C j M S z
 simp only [avg_const_mul] at ab
 rw [ah, ag] at aa
 nlinarith
end CircuitAttacker
theorem bq6 {ι : Type} [Fintype ι] (s d : ι → ℝ) (p aa : ℝ) (au : p ≤ 1)
 (al : ∀ k, max 0 ((1 - p) * (d k - p)) ^ 2 ≤ s k) (ao : aa ≤ ∑ k, d k)
 (af : 0 < Fintype.card ι) (ak : p ≤ aa / Fintype.card ι) :
 (Fintype.card ι : ℝ) * ((1 - p) ^ 2 * (aa / Fintype.card ι - p) ^ 2) ≤ ∑ k, s k := by
 set N : ℝ := (Fintype.card ι : ℝ) with ag
 have ab : (0 : ℝ) < N := by simp only [ag]; exact_mod_cast af
 set m : ι → ℝ := fun k => max 0 ((1 - p) * (d k - p)) with aq
 have ah := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := m)
 rw [card_univ] at ah
 have an : (1 - p) * (aa - N * p) ≤ ∑ k, m k := by
  have : ∑ k, (1 - p) * (d k - p) = (1 - p) * (∑ k, d k - N * p) := by
   rw [← Finset.mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  calc (1 - p) * (aa - N * p) ≤ (1 - p) * (∑ k, d k - N * p) :=
   mul_le_mul_of_nonneg_left (by linarith) (by linarith)
   _ = ∑ k, (1 - p) * (d k - p) := this.symm
   _ ≤ ∑ k, m k := sum_le_sum fun k _ => le_max_right _ _
 have aj : 0 ≤ (1 - p) * (aa - N * p) := by
  have : N * p ≤ aa := by rw [le_div_iff₀ ab] at ak; linarith
  exact mul_nonneg (by linarith) (by linarith)
 have av : ((1 - p) * (aa - N * p)) ^ 2 ≤ (∑ k, m k) ^ 2 := pow_le_pow_left₀ aj an 2
 have ar : ∑ k, m k ^ 2 ≤ ∑ k, s k := sum_le_sum fun k _ => al k
 have ai : N * ((1 - p) ^ 2 * (aa / N - p) ^ 2) = ((1 - p) * (aa - N * p)) ^ 2 / N := by
  field_simp
 rw [ai, div_le_iff₀ ab]
 nlinarith
namespace CircuitAttacker
variable {P:Params} {Pos Msg V:Type} [Fintype Msg] [Fintype V]
variable (A:CircuitAttacker P Pos Msg V)
theorem bqW (C : Code Pos Msg P.a P.b) (aP : Function.Injective C.layout) (aV : 1 ≤ P.w)
    (aW : 1 ≤ P.wr) (aQ : 1 ≤ P.n) (aG : 0 < P.a + P.b)
    {aq ao : Type} [Fintype aq] [Nonempty aq] [Fintype ao] [Nonempty ao]
    (aa : aq → CoinsK P) (af : ao → CoinsC P) (ag ab : ℝ)
    (ay : ∀ g : CoinsK P → ℝ, (∀ ω, 0 ≤ g ω ∧ g ω ≤ 1) → |avg (fun o => g (aa o)) - avg g| ≤ ag)
    (aX : ∀ g : CoinsC P → ℝ, (∀ ω, 0 ≤ g ω ∧ g ω ≤ 1) → |avg (fun o => g (af o)) - avg g| ≤ ab)
    (aj : ℝ) (aH : aj ≤ |(A.circuitCPAWin C).toReal - 1 / 2|)
    (aT : p0 P.n ≤ (aj - (2 * P.a * ag + 2 * P.b * ab)) / (P.a + P.b)) :
    ((P.a + P.b : ℕ) : ℝ) * ((1 - p0 P.n) ^ 2 *
        ((aj - (2 * P.a * ag + 2 * P.b * ab)) / (P.a + P.b) - p0 P.n) ^ 2) ≤
      ∑ i : Fin P.a, A.succKi aa C i + ∑ j : Fin P.b, A.succCj af C j := by
  have ax := Gamgee.Join.ahU P.n
  have aR := (Gamgee.Join.VG aQ).le
  have al := abd C aP (shadow A.gQ)
  rw [pr, Oa, ← A.bqJ] at al
  set e : Fin P.a → ℝ := fun i => pr (K1_real P (BKH (BK C (shadow A.gQ)) i)) -
    pr (K1_ideal P (BKH (BK C (shadow A.gQ)) i)) with aK
  set f : Fin P.b → ℝ := fun j => u4 P.wr (A.Ce C j) - gy (A.Ce C j) with au
  have aF : ∑ i ∈ range P.a, advK1 P (BKH (BK C (shadow A.gQ)) i) = ∑ i, |e i| := by
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  have aE : ∑ j ∈ range P.b, advC1 P (BCH (BC C (shadow A.gQ)) j) = ∑ j, |f j| := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    simp only [advC1, au, Gamgee.Join.B_, Gamgee.Join.B9, u4, gy,
      CircuitAttacker.bqE]
  rw [aF, aE] at al
  have aL : ∀ i : Fin P.a, |e i| - 2 * ag ≤
      |u5 P.w (A.uB aa C i) - uZ (A.uB aa C i)| := by
    intro i
    have aU : pr (K1_real P (BKH (BK C (shadow A.gQ)) i)) = u5 P.w (A.wJ C i) := by
      simp only [Gamgee.Join.Cd, u5, ah6]
    have aO : pr (K1_ideal P (BKH (BK C (shadow A.gQ)) i)) = uZ (A.wJ C i) := by
      simp only [Gamgee.Join.Cc, uZ, ah6]
    have aM : e i = u5 P.w (A.wJ C i) - uZ (A.wJ C i) := by
      simp only [aK]; rw [aU, aO]
    have ah : |u5 P.w (A.uB aa C i) - u5 P.w (A.wJ C i)| ≤ ag :=
      Gamgee.Join.dj fun M => Gamgee.Join.dj fun z =>
        A.ah7 aa ag ay C i _
    have ai : |uZ (A.uB aa C i) - uZ (A.wJ C i)| ≤ ag :=
      Gamgee.Join.dj fun M => Gamgee.Join.dj fun v =>
        A.ah7 aa ag ay C i _
    rw [aM]
    have aB := abs_sub_abs_le_abs_sub (u5 P.w (A.wJ C i) - uZ (A.wJ C i))
      (u5 P.w (A.uB aa C i) - uZ (A.uB aa C i))
    rw [abs_le] at ah ai
    have aD : |u5 P.w (A.wJ C i) - uZ (A.wJ C i) -
        (u5 P.w (A.uB aa C i) - uZ (A.uB aa C i))| ≤ 2 * ag := by
      rw [abs_le]; constructor <;> linarith [ah.1, ah.2, ai.1, ai.2]
    linarith
  have aN : ∀ j : Fin P.b, |f j| - 2 * ab - p0 P.n ≤
      |u4 P.wr (A.uA af C j) - (p0 P.n * v_ P.wr (A.uA af C j) +
        (1 - p0 P.n) * gy (A.uA af C j))| := by
    intro j
    set g := A.uA af C j with a_
    have ar : ∀ x, |g x - A.Ce C j x| ≤ ab := A.bqF af ab aX C j
    have ah : |u4 P.wr g - u4 P.wr (A.Ce C j)| ≤ ab :=
      Gamgee.Join.dj fun M => Gamgee.Join.dj fun S =>
        Gamgee.Join.dj fun z => ar _
    have ai : |gy g - gy (A.Ce C j)| ≤ ab :=
      Gamgee.Join.dj fun M => Gamgee.Join.dj fun S =>
        Gamgee.Join.dj fun v => Gamgee.Join.dj fun u => ar _
    have aw : 0 ≤ v_ P.wr g ∧ v_ P.wr g ≤ 1 :=
      AK (α := Mat P.n) fun M => AK fun S : MatS P.n P.a =>
        AK fun z : Secret (Fin P.n) P.wr => AK fun u : Col P.a =>
          A.ah5 af C j (M, S, pubU z M, u)
    have av : 0 ≤ gy g ∧ gy g ≤ 1 :=
      AK (α := Mat P.n) fun M => AK fun S : MatS P.n P.a =>
        AK fun v : Vec P.n => AK fun u : Col P.a => A.ah5 af C j (M, S, v, u)
    have aJ : |v_ P.wr g - gy g| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [aw.1, aw.2, av.1, av.2]
    have ba : |p0 P.n * (v_ P.wr g - gy g)| ≤ p0 P.n := by
      rw [abs_mul, abs_of_nonneg ax]
      exact mul_le_of_le_one_right ax aJ
    have aI : u4 P.wr g - (p0 P.n * v_ P.wr g + (1 - p0 P.n) * gy g) =
        (u4 P.wr g - gy g) - p0 P.n * (v_ P.wr g - gy g) := by ring
    rw [aI]
    have aB := abs_sub_abs_le_abs_sub (u4 P.wr g - gy g) (p0 P.n * (v_ P.wr g - gy g))
    have aD := abs_sub_abs_le_abs_sub (f j) (u4 P.wr g - gy g)
    have aY : |f j - (u4 P.wr g - gy g)| ≤ 2 * ab := by
      rw [abs_le] at ah ai
      rw [abs_le]
      simp only [au]
      constructor <;> linarith [ah.1, ah.2, ai.1, ai.2]
    linarith
  have ak : Fintype.card (Fin P.a ⊕ Fin P.b) = P.a + P.b := by simp
  have h := bq6 (ι := Fin P.a ⊕ Fin P.b)
    (Sum.elim (fun i => A.succKi aa C i) fun j => A.succCj af C j)
    (Sum.elim (fun i => |e i| - 2 * ag) fun j => |f j| - 2 * ab) (p0 P.n)
    (aj - (2 * P.a * ag + 2 * P.b * ab)) aR ?_ ?_ (by rw [ak]; exact aG)
    (by rw [ak]; push_cast; exact aT)
  · rw [ak, Fintype.sum_sum_type] at h
    simpa using h
  · intro k
    cases k with
    | inl i =>
      refine le_trans ?_ (A.bqZ aa C i aV)
      set y := u5 P.w (A.uB aa C i) - uZ (A.uB aa C i)
      have bb := aL i
      have an : max 0 ((1 - p0 P.n) * (|e i| - 2 * ag - p0 P.n)) ≤ (1 - p0 P.n) * |y| :=
        max_le (mul_nonneg (by linarith) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      calc max 0 ((1 - p0 P.n) * (|e i| - 2 * ag - p0 P.n)) ^ 2 ≤ ((1 - p0 P.n) * |y|) ^ 2 :=
            pow_le_pow_left₀ (le_max_left _ _) an 2
        _ = (1 - p0 P.n) ^ 2 * y ^ 2 := by rw [mul_pow, sq_abs]
    | inr j =>
      refine le_trans ?_ (A.bqY af C j aW)
      set c := u4 P.wr (A.uA af C j) - (p0 P.n * v_ P.wr (A.uA af C j) +
        (1 - p0 P.n) * gy (A.uA af C j))
      have aZ := aN j
      have an : max 0 ((1 - p0 P.n) * (|f j| - 2 * ab - p0 P.n)) ≤ |c| := by
        refine max_le (abs_nonneg _) ?_
        rcases le_total 0 (|f j| - 2 * ab - p0 P.n) with aA | aA
        · nlinarith
        · nlinarith [abs_nonneg c]
      calc max 0 ((1 - p0 P.n) * (|f j| - 2 * ab - p0 P.n)) ^ 2 ≤ |c| ^ 2 :=
            pow_le_pow_left₀ (le_max_left _ _) an 2
        _ = c ^ 2 := sq_abs c
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have := al.trans' aH
    linarith
end CircuitAttacker
theorem brE (q c d af ab aa:ℝ) (ak:0≤c) (ag:d=c/8)
 (ah:2*af+2*ab≤c) (ai:ab≤d) (aj:c+q≤aa/176):
 q≤(aa-(172*af+180*ab))/176∧
  aa/176-c-q≤(aa-(172*af+180*ab))/176-q∧0≤aa/176-c-q:=by
 subst ag
 refine ⟨?_,?_,?_⟩<;>linarith
set_option linter.constructorNameAsVariable false in
theorem bM_ {V:Type} [Fintype V] (α:Concrete.GF256)
    (e:Concrete.GF256≃ReedMuller.code 7 DFR.gamgee128.mult)
    (A:CircuitAttacker P128 Pos128 Msg128 V) (aa:ℝ)
    (ar:aa≤ |(A.circuitCPAWin (code128 α e)).toReal-1/2|)
    (ax:1/2^95+p0 P128.n≤aa/176):
    (1-p0 P128.n)^2*(aa/176-1/2^95-p0 P128.n)^2≤
      86/176*A.succK (CircuitAttacker.keyCoins P128 128) (code128 α e)+
        90/176*A.succC (CircuitAttacker.encCoins P128 128) (code128 α e):=by
  have ab:P128.a=86:=rfl
  have af:P128.b=90:=rfl
  have aj:(P128.a:ℝ)+P128.b=176:=by rw [ab,af];norm_num
  have aq:((P128.a+P128.b:ℕ):ℝ)=176:=by rw [ab,af];norm_num
  have ah:(2:ℝ)*P128.a=172:=by rw [ab];norm_num
  have ai:(2:ℝ)*P128.b=180:=by rw [af];norm_num
  have al:(0:ℝ)≤1/2^95:=by positivity
  obtain ⟨aw,ak,ag⟩:=brE (p0 P128.n) (1/2^95) (1/2^98)
    (Gamgee.Join.etaK P128 128) (Gamgee.Join.etaC P128 128) aa al (by norm_num)
    Gamgee.Join.bp_ Gamgee.Join.NZ ax
  have ay:p0 P128.n≤(aa-(2*P128.a*Gamgee.Join.etaK P128 128+
      2*P128.b*Gamgee.Join.etaC P128 128))/(P128.a+P128.b):=by
    rw [ah,ai,aj];exact aw
  have h:=A.bqW (code128 α e) K8 (by decide) (by decide) (by decide) (by decide)
    (CircuitAttacker.keyCoins P128 128) (CircuitAttacker.encCoins P128 128)
    (Gamgee.Join.etaK P128 128) (Gamgee.Join.etaC P128 128)
    (CircuitAttacker.bqL P128 128) (CircuitAttacker.bqK P128 128)
    aa ar ay
  rw [aq,ah,ai,aj] at h
  have ao:86/176*A.succK (CircuitAttacker.keyCoins P128 128) (code128 α e)=
      (∑i:Fin P128.a,A.succKi (CircuitAttacker.keyCoins P128 128) (code128 α e) i)/176:=by
    have au:((P128.a:ℕ):ℝ)=86:=by rw [ab];norm_num
    unfold CircuitAttacker.succK avg
    rw [Fintype.card_fin,au]
    ring
  have an:90/176*A.succC (CircuitAttacker.encCoins P128 128) (code128 α e)=
      (∑j:Fin P128.b,A.succCj (CircuitAttacker.encCoins P128 128) (code128 α e) j)/176:=by
    have av:((P128.b:ℕ):ℝ)=90:=by rw [af];norm_num
    unfold CircuitAttacker.succC avg
    rw [Fintype.card_fin,av]
    ring
  rw [ao,an,←add_div,le_div_iff₀ (by norm_num)]
  generalize p0 P128.n=q at h ak ag⊢
  generalize (∑i:Fin P128.a,A.succKi (CircuitAttacker.keyCoins P128 128) (code128 α e) i)+
    ∑j:Fin P128.b,A.succCj (CircuitAttacker.encCoins P128 128) (code128 α e) j=T at h⊢
  calc (1-q)^2*(aa/176-1/2^95-q)^2*176
      ≤(1-q)^2*((aa-(172*Gamgee.Join.etaK P128 128+
          180*Gamgee.Join.etaC P128 128))/176-q)^2*176:=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ag ak 2) (sq_nonneg _)) (by norm_num)
    _=176*((1-q)^2*((aa-(172*Gamgee.Join.etaK P128 128+
          180*Gamgee.Join.etaC P128 128))/176-q)^2):=by ring
    _≤T:=h
end Gamgee.Quantum
end
