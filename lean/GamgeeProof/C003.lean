import Mathlib
import GamgeeProof.SpecM
import GamgeeProof.Spec
import GamgeeProof.Dense
import GamgeeProof.C002
section
namespace Gamgee.DFR.cB
open Gamgee.DFR Finset
theorem aAf:qG=cL:=by unfold qG cL;rw [Bx,yg];norm_num
theorem bfu:RT b9:=⟨bft,bfq,bfr⟩
theorem aca {W:By} {aa:List ℕ} {ab T dl1 D t e v:ℕ}
 (h:cj W aa ab T dl1 D t e v=true):
 cy (d6 (ip T t e).base 8) (E1 W (HN (w6 aa (ip T t e).hf D)) ab dl1)=v∧
  (ip T t e).ok=true∧
  HJ (w6 aa (ip T t e).hf D) (HN (w6 aa (ip T t e).hf D))=true:=by
 unfold cj acb at h
 simp only [Bool.and_eq_true,beq_iff_eq] at h
 exact ⟨h.1,h.2.1,h.2.2⟩
theorem abU {T t e:ℕ} (h:(ip T t e).ok=true):100<t:=by
 have aa:Lu T t e=true:=h
 unfold Lu at aa
 simp only [Bool.and_eq_true,decide_eq_true_eq] at aa
 exact aa.2
theorem aud {t p:ℝ} (ht:1≤t) (ab:0≤p) (af:p≤1):Vt t p≤1/2:=by
 unfold Vt bt
 have aa:0<1+(t-1)*p:=by nlinarith
 rw [div_le_iff₀ (by positivity)]
 have e:(1+(t-1)*p)^2-2*(t*p*(1-p))=(1-p)^2+(t*p)^2:=by ring
 nlinarith [sq_nonneg (1-p),sq_nonneg (t*p)]
theorem aug {t:ℕ} (ht:100<t) (T:ℕ) (af:T≤132):
 0≤base 128 cL 66 ((t:ℝ)/100) T:=by
 have ai:=LH ht
 have aa:=HM 0 (by norm_num)
 have ak:=Ly 0
 have ab:=HM T af
 have al:=Ly T
 have aj:=RX rfl ht aa
 have ag:0≤v0 cL 66 ((t:ℝ)/100) T:=
  le_min (abA rfl ht ab (by linarith)) (abA rfl ht aa (by linarith))
 have ah:v0 cL 66 ((t:ℝ)/100) T≤1/2:=
  (min_le_left _ _).trans (aud ai.le ab (by linarith))
 have hM:=aby ag ah
 unfold base
 refine mul_nonneg (div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) ?_
 exact le_min zero_le_one (div_nonneg (mul_nonneg hM (by linarith)) (by linarith))
theorem bfg {d:Idx} (hact:active gamgee128 d=univ) (aj:Wd gamgee128 d=128)
    {aa:List ℕ} (aB: ∀k<8,sig gamgee128 d (iO k)=aa.getD k 0)
    (aD: ∀k<8,aa.getD k 0<2^19) {ab T dl1 D t e v:ℕ} (ag:T≤132) (an:D≤24)
    (aG:ab≤73) (h:cj b9 aa ab T dl1 D t e v=true) {ai af:ℤ}
    (aF:(ab:ℤ)=ai+1) (av:(dl1:ℤ)=af+1):
    vx gamgee128 d 8 cL ((t:ℝ)/100) ai T af D≤cu v:=by
  obtain ⟨aH,ah,al⟩:=aca h
  have ht:=abU ah
  have ao:=axc T t e _ rfl ag ah
  have au:=(abL T t e _ rfl ag ah).1
  have aE: ∀k<8,aa.getD k 0<2^20:=fun k ay=>by have:=aD k ay;omega
  have aw:=fun i (ax:i<729)=>azX hact aj aB aE ao an al ax
  have aq:=(abO al).len
  have aA:=aAa hact aq aw bfu aF aG av
  unfold vx
  rw [aj,Ss,←aH]
  have ak:=aug ht T ag
  have ar:=vS 8 ak au (by norm_num)
  calc base 128 cL 66 ((t:ℝ)/100) T^8*xE gamgee128 d 8 cL ((t:ℝ)/100) ai T af D
      ≤base 128 cL 66 ((t:ℝ)/100) T^8*
          cu (E1 b9 (HN (w6 aa (ip T t e).hf D)) ab dl1):=
        mul_le_mul_of_nonneg_left aA (pow_nonneg ak _)
    _≤cu (d6 (ip T t e).base 8)*
          cu (E1 b9 (HN (w6 aa (ip T t e).hf D)) ab dl1):=
        mul_le_mul_of_nonneg_right ar (gH _)
    _≤_:=Ls _ _
def ck (a:ℕ):ℕ:=(abS.getD a (0,0)).1
def ca (a:ℕ):ℕ:=(abS.getD a (0,0)).2
def cm (b:ℕ):ℕ:=(abF.getD b (0,0)).1
def b_ (b:ℕ):ℕ:=(abF.getD b (0,0)).2
def So (T D:ℕ):ℕ:=
 4*(bif T==22 then 0 else bif T==42 then 1 else bif T==72 then 2 else 3)+
  (bif D==7 then 0 else bif D==12 then 1 else bif D==18 then 2 else 3)
def LG:List ((ℤ×ℕ)×(ℤ×ℕ)):=
 (List.range 16).map fun i=>(((ck (i/4):ℤ)-1,ca (i/4)),((cm (i%4):ℤ)-1,b_ (i%4)))
theorem bfe {d:Idx} (hact:active gamgee128 d=univ):uX gamgee128 d 8=LG:=by
 unfold uX
 rw [hact,Finset.card_univ,Fintype.card_fin]
 decide
theorem bff: ∀i:Fin 16,So (ca (i.val/4)) (b_ (i.val%4))=i.val∧ca (i.val/4)≤132∧
 b_ (i.val%4)≤24∧ck (i.val/4)≤73:=by decide
noncomputable def Dg (aa:List ℕ) (T D:ℕ):ℝ:=((max 101 (aa.getD (So T D) 0):ℕ):ℝ)/100
theorem bfx (aa:List ℕ) (T D:ℕ):1<Dg aa T D:=by
 unfold Dg
 have:(101:ℝ)≤((max 101 (aa.getD (So T D) 0):ℕ):ℝ):=by exact_mod_cast le_max_left _ _
 rw [lt_div_iff₀ (by norm_num)];linarith
theorem aAm (d:Idx) (τ:Finset (Fin gamgee128.c)):sig gamgee128 d τ≤86:=by
 unfold sig
 exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ,Fintype.card_fin];exact le_rfl)
theorem azQ {M r:ℕ} (h:M*2^1280≤r^8*cq):cu M≤((r:ℝ)/2^160)^8:=by
 rw [show ((r:ℝ)/2^160)^8=((r^8:ℕ):ℝ)/((2^1280:ℕ):ℝ) by rw [div_pow,←pow_mul];push_cast;norm_num]
 unfold cu
 refine (div_le_div_iff₀ (by exact_mod_cast yh) (by positivity)).mpr ?_
 exact_mod_cast h
def cH (aa:List ℕ) (r:ℕ):Prop:=
 ∃ag af ab:List ℕ,
  (∀i<16,cj b9 aa (ck (i/4)) (ca (i/4)) (cm (i%4)) (b_ (i%4))
   (ag.getD i 0) (af.getD i 0) (ab.getD i 0)=true)∧
  cy (cD aa cE cF cG) ((List.range 16).map fun i=>ab.getD i 0).sum*2^1280≤r^8*cq
theorem awY {d:Idx} (hact:active gamgee128 d=univ) (au:Wd gamgee128 d=128)
 {ab:List ℕ} (af: ∀k<8,sig gamgee128 d (iO k)=ab.getD k 0) {r:ℕ}
 (av:cH ab r):
 ∃an:ℕ→ℕ→ℝ,(∀T D,1<an T D)∧
  min 1 (DH gamgee128 d 8 qG an)≤((r:ℝ)/2^160)^8:=by
 obtain ⟨aa,aF,ao,aB,ax⟩:=av
 have aj: ∀k<8,ab.getD k 0<2^19:=fun k aA=>by
  have:=aAm d (iO k);rw [af k aA] at this;omega
 refine ⟨Dg aa,bfx aa,?_⟩
 unfold DH
 rw [aAf,bfe hact]
 have aD:(LG.map fun σ=>vx gamgee128 d 8 cL (Dg aa σ.1.2 σ.2.2) σ.1.1 σ.1.2 σ.2.1 σ.2.2).sum
  ≤cu ((List.range 16).map fun i=>ao.getD i 0).sum:=by
  unfold LG
  rw [List.map_map,HP,List.map_map,EZ,EZ]
  refine Finset.sum_le_sum fun i ay=>?_
  have ai:=mem_range.mp ay
  obtain ⟨hidx,ah,ag,al⟩:=bff ⟨i,ai⟩
  dsimp only at hidx ah ag al
  simp only [Function.comp]
  have ak:=aB i ai
  have ht:=abU (aca ak).2.1
  have aE:Dg aa (ca (i/4)) (b_ (i%4))=((aa.getD i 0:ℕ):ℝ)/100:=by
   unfold Dg;rw [hidx,max_eq_right (by omega:101≤aa.getD i 0)]
  rw [aE]
  exact bfg hact au af aj ah ag al ak (by ring) (by ring)
 have aq:=at4 af aj atZ at0 at1
 have ar:0≤Hd gamgee128 d cL 8:=
  Finset.prod_nonneg fun τ _=>Even.pow_nonneg (even_two_mul _) _
 have aw:Hd gamgee128 d cL 8*
  (LG.map fun σ=>vx gamgee128 d 8 cL (Dg aa σ.1.2 σ.2.2) σ.1.1 σ.1.2 σ.2.1 σ.2.2).sum≤
  cu (cy (cD ab cE cF cG) ((List.range 16).map fun i=>ao.getD i 0).sum):=
  (mul_le_mul_of_nonneg_left aD ar).trans
   ((mul_le_mul_of_nonneg_right aq (gH _)).trans (Ls _ _))
 refine (min_le_right _ _).trans (aw.trans ?_)
 exact azQ ax
end Gamgee.DFR.cB
end
