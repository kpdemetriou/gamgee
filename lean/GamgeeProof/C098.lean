import Mathlib
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.MeanInequalities
import GamgeeProof.SpecM
import GamgeeProof.Spec
import GamgeeProof.Dense
import GamgeeProof.C097
section
namespace Gamgee.DFR.dz
open Gamgee.DFR Finset
theorem biW:vw=cP:=by unfold vw cP;rw [BL,yk];norm_num
theorem bjL:Tk ef:=⟨bjK,bjI,bjJ⟩
theorem ad_ {W:BM} {aa:List ℕ} {ab T dl1 D t e v:ℕ}
 (h:eU W aa ab T dl1 D t e v=true):
 dy (d8 (ir T t e).base 13) (Fz W (Im (xt aa (ir T t e).hf D)) ab dl1)=v∧
  (ir T t e).ok=true∧
  Ih (xt aa (ir T t e).hf D) (Im (xt aa (ir T t e).hf D))=true:=by
 unfold eU aea at h
 simp only [Bool.and_eq_true,beq_iff_eq] at h
 exact ⟨h.1,h.2.1,h.2.2⟩
theorem adU {T t e:ℕ} (h:(ir T t e).ok=true):100<t:=by
 have aa:MB T t e=true:=h
 unfold MB at aa
 simp only [Bool.and_eq_true,decide_eq_true_eq] at aa
 exact aa.2
theorem bh4 {t p:ℝ} (ht:1≤t) (ab:0≤p) (af:p≤1):Vt t p≤1/2:=by
 unfold Vt bt
 have aa:0<1+(t-1)*p:=by nlinarith
 rw [div_le_iff₀ (by positivity)]
 have e:(1+(t-1)*p)^2-2*(t*p*(1-p))=(1-p)^2+(t*p)^2:=by ring
 nlinarith [sq_nonneg (1-p),sq_nonneg (t*p)]
theorem bh6 {t:ℕ} (ht:100<t) (T:ℕ) (af:T≤260):
 0≤base 192 cP 130 ((t:ℝ)/100) T:=by
 have ai:=ML ht
 have aa:=Il 0 (by norm_num)
 have ak:=MF 0
 have ab:=Il T af
 have al:=MF T
 have aj:=To rfl ht aa
 have ag:0≤v0 cP 130 ((t:ℝ)/100) T:=
  le_min (adx rfl ht ab (by linarith)) (adx rfl ht aa (by linarith))
 have ah:v0 cP 130 ((t:ℝ)/100) T≤1/2:=
  (min_le_left _ _).trans (bh4 ai.le ab (by linarith))
 have hM:=adu ag ah
 unfold base
 refine mul_nonneg (div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) ?_
 exact le_min zero_le_one (div_nonneg (mul_nonneg hM (by linarith)) (by linarith))
theorem bjy {d:Idx} (hact:active gamgee256 d=univ) (aj:Wd gamgee256 d=192)
    {aa:List ℕ} (aB: ∀k<8,sig gamgee256 d (ml k)=aa.getD k 0)
    (aD: ∀k<8,aa.getD k 0<2^19) {ab T dl1 D t e v:ℕ} (ag:T≤260) (an:D≤39)
    (aG:ab≤133) (h:eU ef aa ab T dl1 D t e v=true) {ai af:ℤ}
    (aF:(ab:ℤ)=ai+1) (av:(dl1:ℤ)=af+1):
    vx gamgee256 d 13 cP ((t:ℝ)/100) ai T af D≤cx v:=by
  obtain ⟨aH,ah,al⟩:=ad_ h
  have ht:=adU ah
  have ao:=bis T t e _ rfl ag ah
  have au:=(adL T t e _ rfl ag ah).1
  have aE: ∀k<8,aa.getD k 0<2^20:=fun k ay=>by have:=aD k ay;omega
  have aw:=fun i (ax:i<2744)=>biD hact aj aB aE ao an al ax
  have aq:=(adO al).len
  have aA:=biR hact aq aw bjL aF aG av
  unfold vx
  rw [aj,TU,←aH]
  have ak:=bh6 ht T ag
  have ar:=vW 13 ak au (by norm_num)
  calc base 192 cP 130 ((t:ℝ)/100) T^13*xE gamgee256 d 13 cP ((t:ℝ)/100) ai T af D
      ≤base 192 cP 130 ((t:ℝ)/100) T^13*
          cx (Fz ef (Im (xt aa (ir T t e).hf D)) ab dl1):=
        mul_le_mul_of_nonneg_left aA (pow_nonneg ak _)
    _≤cx (d8 (ir T t e).base 13)*
          cx (Fz ef (Im (xt aa (ir T t e).hf D)) ab dl1):=
        mul_le_mul_of_nonneg_right ar (gN _)
    _≤_:=Mz _ _
def eZ (a:ℕ):ℕ:=(adS.getD a (0,0)).1
def eI (a:ℕ):ℕ:=(adS.getD a (0,0)).2
def fk (b:ℕ):ℕ:=(adD.getD b (0,0)).1
def eG (b:ℕ):ℕ:=(adD.getD b (0,0)).2
def TO (T D:ℕ):ℕ:=
 5*(bif T==22 then 0 else bif T==42 then 1 else bif T==72 then 2 else bif T==132 then 3 else 4)+
  (bif D==7 then 0 else bif D==12 then 1 else bif D==18 then 2 else bif D==27 then 3 else 4)
def MK:List ((ℤ×ℕ)×(ℤ×ℕ)):=
 (List.range 25).map fun i=>(((eZ (i/5):ℤ)-1,eI (i/5)),((fk (i%5):ℤ)-1,eG (i%5)))
theorem bjw {d:Idx} (hact:active gamgee256 d=univ):uX gamgee256 d 13=MK:=by
 unfold uX
 rw [hact,Finset.card_univ,Fintype.card_fin]
 decide
theorem bjx: ∀i:Fin 25,TO (eI (i.val/5)) (eG (i.val%5))=i.val∧eI (i.val/5)≤260∧
 eG (i.val%5)≤39∧eZ (i.val/5)≤133:=by decide
noncomputable def DF (aa:List ℕ) (T D:ℕ):ℝ:=((max 101 (aa.getD (TO T D) 0):ℕ):ℝ)/100
theorem bjO (aa:List ℕ) (T D:ℕ):1<DF aa T D:=by
 unfold DF
 have:(101:ℝ)≤((max 101 (aa.getD (TO T D) 0):ℕ):ℝ):=by exact_mod_cast le_max_left _ _
 rw [lt_div_iff₀ (by norm_num)];linarith
theorem bi4 (d:Idx) (τ:Finset (Fin gamgee256.c)):sig gamgee256 d τ≤128:=by
 unfold sig
 exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ,Fintype.card_fin];exact le_rfl)
theorem biw {M r:ℕ} (h:M*2^2080≤r^13*cJ):cx M≤((r:ℝ)/2^160)^13:=by
 rw [show ((r:ℝ)/2^160)^13=((r^13:ℕ):ℝ)/((2^2080:ℕ):ℝ) by rw [div_pow,←pow_mul];push_cast;norm_num]
 unfold cx
 refine (div_le_div_iff₀ (by exact_mod_cast yl) (by positivity)).mpr ?_
 exact_mod_cast h
def Tg (aa:List ℕ) (r:ℕ):Prop:=
 ∃ag af ab:List ℕ,
  (∀i<25,eU ef aa (eZ (i/5)) (eI (i/5)) (fk (i%5)) (eG (i%5))
   (ag.getD i 0) (af.getD i 0) (ab.getD i 0)=true)∧
  dy (Ic aa Mj Mk Ml) ((List.range 25).map fun i=>ab.getD i 0).sum*2^2080≤r^13*cJ
theorem bh_ {d:Idx} (hact:active gamgee256 d=univ) (au:Wd gamgee256 d=192)
 {ab:List ℕ} (af: ∀k<8,sig gamgee256 d (ml k)=ab.getD k 0) {r:ℕ}
 (av:Tg ab r):
 ∃an:ℕ→ℕ→ℝ,(∀T D,1<an T D)∧
  min 1 (DH gamgee256 d 13 vw an)≤((r:ℝ)/2^160)^13:=by
 obtain ⟨aa,aF,ao,aB,ax⟩:=av
 have aj: ∀k<8,ab.getD k 0<2^19:=fun k aA=>by
  have:=bi4 d (ml k);rw [af k aA] at this;omega
 refine ⟨DF aa,bjO aa,?_⟩
 unfold DH
 rw [biW,bjw hact]
 have aD:(MK.map fun σ=>vx gamgee256 d 13 cP (DF aa σ.1.2 σ.2.2) σ.1.1 σ.1.2 σ.2.1 σ.2.2).sum
  ≤cx ((List.range 25).map fun i=>ao.getD i 0).sum:=by
  unfold MK
  rw [List.map_map,Iq,List.map_map,Fx,Fx]
  refine Finset.sum_le_sum fun i ay=>?_
  have ai:=mem_range.mp ay
  obtain ⟨hidx,ah,ag,al⟩:=bjx ⟨i,ai⟩
  dsimp only at hidx ah ag al
  simp only [Function.comp]
  have ak:=aB i ai
  have ht:=adU (ad_ ak).2.1
  have aE:DF aa (eI (i/5)) (eG (i%5))=((aa.getD i 0:ℕ):ℝ)/100:=by
   unfold DF;rw [hidx,max_eq_right (by omega:101≤aa.getD i 0)]
  rw [aE]
  exact bjy hact au af aj ah ag al ak (by ring) (by ring)
 have aq:=bhU af aj bhP bhQ bhR
 have ar:0≤Hd gamgee256 d cP 13:=
  Finset.prod_nonneg fun τ _=>Even.pow_nonneg (even_two_mul _) _
 have aw:Hd gamgee256 d cP 13*
  (MK.map fun σ=>vx gamgee256 d 13 cP (DF aa σ.1.2 σ.2.2) σ.1.1 σ.1.2 σ.2.1 σ.2.2).sum≤
  cx (dy (Ic ab Mj Mk Ml) ((List.range 25).map fun i=>ao.getD i 0).sum):=
  (mul_le_mul_of_nonneg_left aD ar).trans
   ((mul_le_mul_of_nonneg_right aq (gN _)).trans (Mz _ _))
 refine (min_le_right _ _).trans (aw.trans ?_)
 exact biw ax
end Gamgee.DFR.dz
end
