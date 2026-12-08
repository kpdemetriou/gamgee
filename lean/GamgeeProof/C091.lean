import Mathlib
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.MeanInequalities
import GamgeeProof.SpecM
import GamgeeProof.Spec
import GamgeeProof.Dense
import GamgeeProof.C090
section
namespace Gamgee.DFR.dI
open Gamgee.DFR Finset
theorem bgO:vu=cN:=by unfold vu cN;rw [BE,yi];norm_num
theorem bhy:Sy eW:=⟨bhx,bhv,bhw⟩
theorem ac_ {W:BF} {aa:List ℕ} {ab T dl1 D t e v:ℕ}
 (h:fQ W aa ab T dl1 D t e v=true):
 dv (d7 (iq T t e).base 9) (Fj W (H6 (xg aa (iq T t e).hf D)) ab dl1)=v∧
  (iq T t e).ok=true∧
  HX (xg aa (iq T t e).hf D) (H6 (xg aa (iq T t e).hf D))=true:=by
 unfold fQ ada at h
 simp only [Bool.and_eq_true,beq_iff_eq] at h
 exact ⟨h.1,h.2.1,h.2.2⟩
theorem acU {T t e:ℕ} (h:(iq T t e).ok=true):100<t:=by
 have aa:L6 T t e=true:=h
 unfold L6 at aa
 simp only [Bool.and_eq_true,decide_eq_true_eq] at aa
 exact aa.2
theorem bf1 {t p:ℝ} (ht:1≤t) (ab:0≤p) (af:p≤1):Vt t p≤1/2:=by
 unfold Vt bt
 have aa:0<1+(t-1)*p:=by nlinarith
 rw [div_le_iff₀ (by positivity)]
 have e:(1+(t-1)*p)^2-2*(t*p*(1-p))=(1-p)^2+(t*p)^2:=by ring
 nlinarith [sq_nonneg (1-p),sq_nonneg (t*p)]
theorem bf3 {t:ℕ} (ht:100<t) (T:ℕ) (af:T≤196):
 0≤base 192 cN 98 ((t:ℝ)/100) T:=by
 have ai:=Me ht
 have aa:=H5 0 (by norm_num)
 have ak:=L_ 0
 have ab:=H5 T af
 have al:=L_ T
 have aj:=SD rfl ht aa
 have ag:0≤v0 cN 98 ((t:ℝ)/100) T:=
  le_min (acz rfl ht ab (by linarith)) (acz rfl ht aa (by linarith))
 have ah:v0 cN 98 ((t:ℝ)/100) T≤1/2:=
  (min_le_left _ _).trans (bf1 ai.le ab (by linarith))
 have hM:=acx ag ah
 unfold base
 refine mul_nonneg (div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) ?_
 exact le_min zero_le_one (div_nonneg (mul_nonneg hM (by linarith)) (by linarith))
theorem bhl {d:Idx} (hact:active gamgee192 d=univ) (aj:Wd gamgee192 d=192)
    {aa:List ℕ} (aB: ∀k<8,sig gamgee192 d (mi k)=aa.getD k 0)
    (aD: ∀k<8,aa.getD k 0<2^19) {ab T dl1 D t e v:ℕ} (ag:T≤196) (an:D≤27)
    (aG:ab≤133) (h:fQ eW aa ab T dl1 D t e v=true) {ai af:ℤ}
    (aF:(ab:ℤ)=ai+1) (av:(dl1:ℤ)=af+1):
    vx gamgee192 d 9 cN ((t:ℝ)/100) ai T af D≤cv v:=by
  obtain ⟨aH,ah,al⟩:=ac_ h
  have ht:=acU ah
  have ao:=bgl T t e _ rfl ag ah
  have au:=(acL T t e _ rfl ag ah).1
  have aE: ∀k<8,aa.getD k 0<2^20:=fun k ay=>by have:=aD k ay;omega
  have aw:=fun i (ax:i<1000)=>bgv hact aj aB aE ao an al ax
  have aq:=(acO al).len
  have aA:=bgJ hact aq aw bhy aF aG av
  unfold vx
  rw [aj,Tf,←aH]
  have ak:=bf3 ht T ag
  have ar:=vU 9 ak au (by norm_num)
  calc base 192 cN 98 ((t:ℝ)/100) T^9*xE gamgee192 d 9 cN ((t:ℝ)/100) ai T af D
      ≤base 192 cN 98 ((t:ℝ)/100) T^9*
          cv (Fj eW (H6 (xg aa (iq T t e).hf D)) ab dl1):=
        mul_le_mul_of_nonneg_left aA (pow_nonneg ak _)
    _≤cv (d7 (iq T t e).base 9)*
          cv (Fj eW (H6 (xg aa (iq T t e).hf D)) ab dl1):=
        mul_le_mul_of_nonneg_right ar (gK _)
    _≤_:=L4 _ _
def ga (a:ℕ):ℕ:=(acS.getD a (0,0)).1
def fF (a:ℕ):ℕ:=(acS.getD a (0,0)).2
def gu (b:ℕ):ℕ:=(acF.getD b (0,0)).1
def fD (b:ℕ):ℕ:=(acF.getD b (0,0)).2
def S9 (T D:ℕ):ℕ:=
 4*(bif T==22 then 0 else bif T==42 then 1 else bif T==72 then 2 else bif T==132 then 3 else 4)+
  (bif D==7 then 0 else bif D==12 then 1 else bif D==18 then 2 else 3)
def Md:List ((ℤ×ℕ)×(ℤ×ℕ)):=
 (List.range 20).map fun i=>(((ga (i/4):ℤ)-1,fF (i/4)),((gu (i%4):ℤ)-1,fD (i%4)))
theorem bhj {d:Idx} (hact:active gamgee192 d=univ):uX gamgee192 d 9=Md:=by
 unfold uX
 rw [hact,Finset.card_univ,Fintype.card_fin]
 decide
theorem bhk: ∀i:Fin 20,S9 (fF (i.val/4)) (fD (i.val%4))=i.val∧fF (i.val/4)≤196∧
 fD (i.val%4)≤27∧ga (i.val/4)≤133:=by decide
noncomputable def Dr (aa:List ℕ) (T D:ℕ):ℝ:=((max 101 (aa.getD (S9 T D) 0):ℕ):ℝ)/100
theorem bhB (aa:List ℕ) (T D:ℕ):1<Dr aa T D:=by
 unfold Dr
 have:(101:ℝ)≤((max 101 (aa.getD (S9 T D) 0):ℕ):ℝ):=by exact_mod_cast le_max_left _ _
 rw [lt_div_iff₀ (by norm_num)];linarith
theorem bgW (d:Idx) (τ:Finset (Fin gamgee192.c)):sig gamgee192 d τ≤128:=by
 unfold sig
 exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ,Fintype.card_fin];exact le_rfl)
theorem bgo {M r:ℕ} (h:M*2^1440≤r^9*cI):cv M≤((r:ℝ)/2^160)^9:=by
 rw [show ((r:ℝ)/2^160)^9=((r^9:ℕ):ℝ)/((2^1440:ℕ):ℝ) by rw [div_pow,←pow_mul];push_cast;norm_num]
 unfold cv
 refine (div_le_div_iff₀ (by exact_mod_cast yj) (by positivity)).mpr ?_
 exact_mod_cast h
def St (aa:List ℕ) (r:ℕ):Prop:=
 ∃ag af ab:List ℕ,
  (∀i<20,fQ eW aa (ga (i/4)) (fF (i/4)) (gu (i%4)) (fD (i%4))
   (ag.getD i 0) (af.getD i 0) (ab.getD i 0)=true)∧
  dv (HT aa LM LN LO) ((List.range 20).map fun i=>ab.getD i 0).sum*2^1440≤r^9*cI
theorem bf7 {d:Idx} (hact:active gamgee192 d=univ) (au:Wd gamgee192 d=192)
 {ab:List ℕ} (af: ∀k<8,sig gamgee192 d (mi k)=ab.getD k 0) {r:ℕ}
 (av:St ab r):
 ∃an:ℕ→ℕ→ℝ,(∀T D,1<an T D)∧
  min 1 (DH gamgee192 d 9 vu an)≤((r:ℝ)/2^160)^9:=by
 obtain ⟨aa,aF,ao,aB,ax⟩:=av
 have aj: ∀k<8,ab.getD k 0<2^19:=fun k aA=>by
  have:=bgW d (mi k);rw [af k aA] at this;omega
 refine ⟨Dr aa,bhB aa,?_⟩
 unfold DH
 rw [bgO,bhj hact]
 have aD:(Md.map fun σ=>vx gamgee192 d 9 cN (Dr aa σ.1.2 σ.2.2) σ.1.1 σ.1.2 σ.2.1 σ.2.2).sum
  ≤cv ((List.range 20).map fun i=>ao.getD i 0).sum:=by
  unfold Md
  rw [List.map_map,H9,List.map_map,Fh,Fh]
  refine Finset.sum_le_sum fun i ay=>?_
  have ai:=mem_range.mp ay
  obtain ⟨hidx,ah,ag,al⟩:=bhk ⟨i,ai⟩
  dsimp only at hidx ah ag al
  simp only [Function.comp]
  have ak:=aB i ai
  have ht:=acU (ac_ ak).2.1
  have aE:Dr aa (fF (i/4)) (fD (i%4))=((aa.getD i 0:ℕ):ℝ)/100:=by
   unfold Dr;rw [hidx,max_eq_right (by omega:101≤aa.getD i 0)]
  rw [aE]
  exact bhl hact au af aj ah ag al ak (by ring) (by ring)
 have aq:=bfR af aj bfM bfN bfO
 have ar:0≤Hd gamgee192 d cN 9:=
  Finset.prod_nonneg fun τ _=>Even.pow_nonneg (even_two_mul _) _
 have aw:Hd gamgee192 d cN 9*
  (Md.map fun σ=>vx gamgee192 d 9 cN (Dr aa σ.1.2 σ.2.2) σ.1.1 σ.1.2 σ.2.1 σ.2.2).sum≤
  cv (dv (HT ab LM LN LO) ((List.range 20).map fun i=>ao.getD i 0).sum):=
  (mul_le_mul_of_nonneg_left aD ar).trans
   ((mul_le_mul_of_nonneg_right aq (gK _)).trans (L4 _ _))
 refine (min_le_right _ _).trans (aw.trans ?_)
 exact bgo ax
end Gamgee.DFR.dI
end
