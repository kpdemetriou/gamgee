import Mathlib
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.MeanInequalities
import GamgeeProof.SpecM
import GamgeeProof.Spec
import GamgeeProof.DenseM
section
open Matrix
namespace Gamgee
namespace Decoding
variable {P:Type*} [Fintype P]
def ae8 (C:Set (P→ZMod 2)):Prop:=
 ∀a∈C,∀b∈C,a+b∈C
def ae9 (C:Set (P→ZMod 2)) (aa:(P→ZMod 2)→C):Prop:=
 ∀y,∀c∈C,hammingDist y (aa y:P→ZMod 2)≤hammingDist y c
variable {Msg:Type*} {n1:ℕ}
open Classical in
noncomputable def Ng {C:Set (P→ZMod 2)} (enc:Msg→Fin n1→C) (m:Msg)
 (w:Fin n1→C):Finset (Fin n1):=
 Finset.univ.filter fun k=>w k≠enc m k
def Uo {C : Set (P → ZMod 2)} (delta : ℕ) (enc : Msg → Fin n1 → C)
 (aa : (Fin n1 → C) → Msg) : Prop :=
 ∀ m w, (Ng enc m w).card ≤ delta → aa w = m
def blq {C:Set (P→ZMod 2)} (enc:Msg→Fin n1→C) (m:Msg)
 (N:Fin n1→P→ZMod 2):Fin n1→P→ZMod 2:=
 fun k=>(enc m k:P→ZMod 2)+N k
end Decoding
variable {F:Type*} [CommRing F] {ι ρ γ Pos:Type*} [Fintype ι]
def Eh (X Y:ρ→ι→F) (aa ab:γ→ι→F):ρ→γ→F:=
 fun i j=>X i⬝ᵥ ab j+Y i⬝ᵥ aa j
end Gamgee
end
section
open Matrix
namespace HQC
variable {F:Type*} [CommRing F] {n:ℕ} [NeZero n]
def aot (v u y:ZMod n→F):ZMod n→F:=v-cmul u y
abbrev bEC (F:Type*) [CommRing F] (n:ℕ):Type _:=
 AdjoinRoot (Polynomial.X^n-1:Polynomial F)
namespace Instance
end Instance
end HQC
end
section
open Matrix
namespace Gamgee
variable {F:Type*} [CommRing F]
theorem bwE {ι ρ γ:Type*} [Fintype ι] (M:Matrix ι ι F) (X Y:ρ→ι→F)
 (ab aa:γ→ι→F) (af E:ρ→γ→F) (i:ρ) (j:γ):
 V M X Y aa af E i j-Y i⬝ᵥ U M ab aa j
  =af i j+X i⬝ᵥ aa j-Y i⬝ᵥ ab j+E i j:=by
 simp only [V,U,S,add_dotProduct,dotProduct_add,dotProduct_comm (Y i ᵥ*M),
  vecMul_transpose,dotProduct_mulVec]
 ring
theorem bwD [CharP F 2] {ι ρ γ:Type*} [Fintype ι] (M:Matrix ι ι F)
 (X Y:ρ→ι→F) (aa ab:γ→ι→F) (af E:ρ→γ→F) (i:ρ) (j:γ):
 noisy M X Y aa ab af E i j=af i j+X i⬝ᵥ ab j+Y i⬝ᵥ aa j+E i j:=by
 have h:=bwE M X Y aa ab af E i j
 simp only [CharTwo.sub_eq_add] at h
 exact h
end Gamgee
namespace HQC
variable {F:Type*} [CommRing F] {n:ℕ} [NeZero n]
open Instance
theorem aor (f g:ZMod n→F):cmul f g=cmul g f:=by
 funext t
 simp only [cmul]
 rw [←Equiv.sum_comp (Equiv.subLeft t) (fun k=>g k*f (t-k))]
 refine Finset.sum_congr rfl fun k _=>?_
 simp only [Equiv.subLeft_apply,sub_sub_cancel]
 ring
omit [CommRing F] [NeZero n] in
theorem bEF (f:ZMod n→F):sigma (sigma f)=f:=by
 funext k;simp [sigma]
theorem aow (f g:ZMod n→F) (t:ZMod n):
 rot (-t) f⬝ᵥ sigma g=cmul f g t:=by
 simp only [dotProduct,rot,sigma,cmul]
 rw [←Equiv.sum_comp (Equiv.addRight t) (fun k=>f k*g (t-k))]
 refine Finset.sum_congr rfl fun k _=>?_
 simp only [Equiv.coe_addRight]
 congr 2<;>ring
theorem aou (x y h:ZMod n→F) (t:ZMod n):
 Gamgee.S (M h) (X x) (Y y) t=rot (-t) (s x y h):=by
 funext l
 simp only [Gamgee.S,X,Y,M,circulant,rot,s,Pi.add_apply,vecMul,dotProduct,of_apply,
  aor h y,cmul]
 congr 1
 rw [←Equiv.sum_comp (Equiv.addRight t) (fun k=>y k*h (l- -t-k))]
 refine Finset.sum_congr rfl fun k _=>?_
 simp only [Equiv.coe_addRight]
 congr 2<;>ring
theorem aov (x y h:ZMod n→F):
 Gamgee.S (M h) (X x) (Y y) 0=s x y h:=by
 rw [aou];funext l;simp [rot]
theorem aos (ab aa h:ZMod n→F):
 sigma (Gamgee.U (M h) (R1 ab) (R2 aa) 0)=u ab aa h:=by
 funext l
 simp only [sigma,Gamgee.U,R1,R2,M,circulant,u,Pi.add_apply,vecMul,dotProduct,
  transpose_apply,of_apply,neg_neg,cmul]
 congr 1
 rw [←Equiv.sum_comp (Equiv.addRight l) (fun k=>h k*aa (l-k))]
 refine Finset.sum_congr rfl fun k _=>?_
 simp only [Equiv.coe_addRight]
 rw [mul_comm]
 congr 2<;>ring
theorem mask (x y h aa e:ZMod n→F) (t:ZMod n):
 Gamgee.S (M h) (X x) (Y y) t⬝ᵥ R2 aa 0+E e t 0=(cmul (s x y h) aa+e) t:=by
 rw [aou,R2,E,aow]
 rfl
theorem aoq (x y h aa e ab:ZMod n→F) (t:ZMod n):
 Gamgee.V (M h) (X x) (Y y) (R2 aa) (CW ab) (E e) t 0=v ab (s x y h) aa e t:=by
 have af:=mask x y h aa e t
 simp only [Gamgee.V,v,CW,Pi.add_apply] at*
 rw [add_assoc,af,add_assoc]
theorem bEE [CharP F 2] (x y h ab aa e af:ZMod n→F) (t:ZMod n):
 Gamgee.noisy (M h) (X x) (Y y) (R1 ab) (R2 aa) (CW af) (E e) t 0
  =aot (v af (s x y h) aa e) (u ab aa h) y t:=by
 have ag:Gamgee.U (M h) (R1 ab) (R2 aa) 0=sigma (u ab aa h):=by
  rw [←aos,bEF]
 simp only [Gamgee.noisy,aot,Pi.sub_apply,CharTwo.sub_eq_add]
 rw [aoq,ag,Y,aow,aor y]
theorem bED [CharP F 2] (h x y af aa e ab:ZMod n→F):
 let s:=s x y h
 let u:=u af aa h
 let v:=v ab s aa e
 Gamgee.S (M h) (X x) (Y y) 0=s∧
 sigma (Gamgee.U (M h) (R1 af) (R2 aa) 0)=u∧
 (∀t,Gamgee.V (M h) (X x) (Y y) (R2 aa) (CW ab) (E e) t 0=v t)∧
 (∀t,Gamgee.noisy (M h) (X x) (Y y) (R1 af) (R2 aa) (CW ab) (E e) t 0=(v-cmul u y) t):=
 ⟨aov x y h,aos af aa h,aoq x y h aa e ab,bEE x y h af aa e ab⟩
section
open Polynomial
example:bEC F n=(F[X]⧸Ideal.span {(Polynomial.X^n-1:F[X])}):=rfl
end
end HQC
example {n:ℕ} [NeZero n] (h x y ab af e aa:ZMod n→ZMod 2):=
 HQC.bED h x y ab af e aa
end
section
open Matrix
namespace Gamgee
namespace Decoding
variable {P:Type*} [Fintype P]
theorem bFv: ∀a b c:ZMod 2,a+b≠c↔b≠a+c:=by decide
theorem bFw: ∀a:ZMod 2,a+a=0:=by decide
theorem bFu: ∀a b:ZMod 2,a+b=0→b=a:=by decide
theorem ae_ (c e d:P→ZMod 2):
 hammingDist (c+e) d=hammingDist e (c+d):=by
 classical
 unfold hammingDist
 congr 1
 ext i
 simp only [Finset.mem_filter,Finset.mem_univ,true_and,Pi.add_apply]
 exact bFv _ _ _
theorem blm (C:Set (P→ZMod 2)) (e:P→ZMod 2):
 innerBad C e↔ ¬innerGood C e:=by
 simp only [innerBad,innerGood,not_forall,not_lt,exists_prop]
theorem blp {C:Set (P→ZMod 2)} (af:ae8 C) {aa:(P→ZMod 2)→C}
 (al:ae9 C aa):InnerDecoderSpec C aa:=by
 intro c ab e aj
 by_contra an
 have ai:(aa (c+e):P→ZMod 2)∈C:=(aa (c+e)).2
 have ah:c+(aa (c+e):P→ZMod 2)≠0:=by
  intro h
  apply an
  funext i
  exact bFu _ _ (congrFun h i)
 have ao:=aj _ (af c ab _ ai) ah
 have ak:=al (c+e) c ab
 have ag:c+c=0:=funext fun i=>bFw (c i)
 rw [ae_,ae_,ag] at ak
 omega
theorem bln {C:Set (P→ZMod 2)} {aa:(P→ZMod 2)→C}
 (ag:InnerDecoderSpec C aa) {c e:P→ZMod 2} (ab:c∈C)
 (af:(aa (c+e):P→ZMod 2)≠c):innerBad C e:=by
 rw [blm]
 exact fun h=>af (ag c ab e h)
variable {Msg:Type*} {n1:ℕ}
theorem blo {C:Set (P→ZMod 2)} {aa:(P→ZMod 2)→C} {delta:ℕ}
 {enc:Msg→Fin n1→C} {af:(Fin n1→C)→Msg}
 (ah:InnerDecoderSpec C aa) (ak:Uo delta enc af)
 (m:Msg) (N:Fin n1→P→ZMod 2) (ag:decode aa af (blq enc m N)≠m):
 delta<(badBlocks C N).card:=by
 classical
 by_contra aj
 have ai:=not_lt.mp aj
 apply ag
 apply ak
 refine le_trans (Finset.card_le_card ?_) ai
 intro k ab
 simp only [Ng,badBlocks,Finset.mem_filter,Finset.mem_univ,true_and] at ab⊢
 exact bln ah (enc m k).2 fun h=>ab (Subtype.ext h)
end Decoding
variable {F:Type*} [CommRing F] {ι ρ γ Pos:Type*} [Fintype ι]
theorem bwF [CharP F 2] (M:Matrix ι ι F) (X Y:ρ→ι→F) (aa ab:γ→ι→F)
 (L:Pos→ρ×γ) (af:Pos→F) (p:Pos):
 decInputAt M X Y aa ab L af p=af p+Eh X Y aa ab (L p).1 (L p).2:=by
 have h:=bwD M X Y aa ab (fun _ _=>af p) 0 (L p).1 (L p).2
 simp only [noisy,V,Pi.zero_apply,add_zero] at h
 simp only [decInputAt,Eh]
 rw [h,add_assoc]
theorem bwG {P Msg:Type*} [Fintype P] {n1:ℕ}
 {C:Set (P→ZMod 2)} {af:(P→ZMod 2)→C} {delta:ℕ}
 {enc:Msg→Fin n1→C} {ag:(Fin n1→C)→Msg}
 (ai:Decoding.InnerDecoderSpec C af) (aj:Decoding.Uo delta enc ag)
 (M:Matrix ι ι (ZMod 2)) (X Y:ρ→ι→ZMod 2) (aa ab:γ→ι→ZMod 2)
 (L:Fin n1×P→ρ×γ) (m:Msg)
 (ah:Decoding.decode af ag
  (fun k t=>decInputAt M X Y aa ab L (fun q=>(enc m q.1:P→ZMod 2) q.2) (k,t))≠m):
 delta<(Decoding.badBlocks C
  (fun k t=>Eh X Y aa ab (L (k,t)).1 (L (k,t)).2)).card:=by
 apply Decoding.blo ai aj m
 convert ah using 2
 funext k t
 rw [bwF]
 rfl
end Gamgee
end
section
open Matrix
namespace Gamgee
namespace ReedMuller
open Decoding
variable {m mult:ℕ}
theorem bsJ (u ab:Fin m→ZMod 2) (b aa:ZMod 2):
 (word u b+word ab aa:Pos m mult→ZMod 2)=word (u+ab) (b+aa):=by
 funext p
 simp only [word,Pi.add_apply,add_dotProduct]
 ring
theorem bsw:ae8 (code m mult):=by
 rintro _ ⟨⟨u,b⟩,rfl⟩ _ ⟨⟨ab,aa⟩,rfl⟩
 exact ⟨(u+ab,b+aa),(bsJ u ab b aa).symm⟩
theorem D0: ∀a b:ZMod 2,sgn (a+b)=sgn a*sgn b:=by unfold sgn;decide
theorem bsH: ∀a b:ZMod 2,sgn (a+b)=1-2*(if a≠b then 1 else 0):=by
 unfold sgn;decide
theorem bsI (y c:Pos m mult→ZMod 2):
 ∑p,sgn (y p+c p)=(Fintype.card (Pos m mult):ℤ)-2*hammingDist y c:=by
 classical
 simp only [bsH,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole,
  Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
 rfl
theorem aiU (y:Pos m mult→ZMod 2) (u:Fin m→ZMod 2):
 transform y u=(Fintype.card (Pos m mult):ℤ)-2*hammingDist y (word u 0):=by
 rw [←bsI]
 unfold transform summed
 simp only [Finset.sum_mul,←D0,Fintype.sum_prod_type,word,add_zero]
 exact Finset.sum_comm
theorem aiT (y:Pos m mult→ZMod 2) (u:Fin m→ZMod 2):
 hammingDist y (word u 1)+hammingDist y (word u 0)=Fintype.card (Pos m mult):=by
 classical
 have aa: ∀p,(y p≠word u 1 p)↔ ¬(y p≠word u 0 p):=by
  intro p
  simp only [word]
  generalize y p=a
  generalize u⬝ᵥ p.2=c
  revert a c
  decide
 unfold hammingDist
 rw [Finset.filter_congr (fun p _=>aa p),add_comm,←Finset.card_univ]
 exact Finset.card_filter_add_card_filter_not _
theorem bsv (y:Pos m mult→ZMod 2) (v:Fin m→ZMod 2) (c:ZMod 2):
 (Fintype.card (Pos m mult):ℤ)- |transform y v| ≤2*hammingDist y (word v c):=by
 have ab:=aiU y v
 have aa:=aiT y v
 rcases (by decide: ∀c:ZMod 2,c=0∨c=1) c with rfl|rfl
 ·have:=le_abs_self (transform y v);omega
 ·have:=neg_le_abs (transform y v);omega
theorem bsu (y:Pos m mult→ZMod 2) (v:Fin m→ZMod 2):
 (Fintype.card (Pos m mult):ℤ)- |transform y v|
  =2*hammingDist y (word v (signBit (transform y v))):=by
 have ab:=aiU y v
 have aa:=aiT y v
 unfold signBit
 split_ifs with h
 ·rw [abs_of_neg h];omega
 ·rw [abs_of_nonneg (not_lt.mp h)];omega
theorem bsA (y:Pos m mult→ZMod 2) (u:Fin m→ZMod 2)
 (af: ∀v,|transform y v| ≤ |transform y u|) (c:Pos m mult→ZMod 2)
 (ab:c∈code m mult):
 hammingDist y (word u (signBit (transform y u)))≤hammingDist y c:=by
 obtain ⟨⟨v,b⟩,rfl⟩:=ab
 have ag:=bsu y u
 have aa:=bsv y v b
 have ah:=af v
 simp only at aa⊢
 omega
theorem Jp (y:Pos m mult→ZMod 2):firstPeak y∈peaks y:=
 (Classical.choose_spec (exists_first_peak y)).1
theorem Os (y : Pos m mult → ZMod 2) (u : Fin m → ZMod 2) (aa : u ∈ peaks y) :
 index (firstPeak y) ≤ index u :=
 (Classical.choose_spec (exists_first_peak y)).2 u aa
theorem bsy:ae9 (code m mult) (hadamardDecode (m:=m) (mult:=mult)):=
 fun y c aa=>
  bsA y _ (Finset.mem_filter.1 (Jp y)).2 c aa
theorem bsz:InnerDecoderSpec (code m mult) (hadamardDecode (m:=m) (mult:=mult)):=
 blp bsw bsy
def u6 (y:Pos m mult→ZMod 2) (x:Fin m→ZMod 2):ℤ:=
 ∑r:Fin mult,if y (r,x)=0 then 0 else 1
def Jq (y:Pos m mult→ZMod 2) (u:Fin m→ZMod 2):ℤ:=
 (∑x,u6 y x*sgn (u⬝ᵥ x))-if u=0 then 2^(m-1)*mult else 0
theorem Ot (u : Fin m → ZMod 2) :
    ∑ x : Fin m → ZMod 2, sgn (u ⬝ᵥ x) = if u = 0 then 2 ^ m else 0 := by
  classical
  split_ifs with hu
  · subst hu
    simp [sgn, ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h
      exact hu (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
    have hi1 : u i = 1 := by
      revert hi; generalize u i = a; revert a; decide
    have hflip : ∀ a : ZMod 2, sgn (a + 1) = - sgn a := by unfold sgn; decide
    have hS : ∑ x : Fin m → ZMod 2, sgn (u ⬝ᵥ x)
        = ∑ x : Fin m → ZMod 2, sgn (u ⬝ᵥ (x + Pi.single i 1)) :=
      (Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ (fun _ => rfl)).symm
    simp only [dotProduct_add, dotProduct_single, hi1, mul_one, hflip, Finset.sum_neg_distrib] at hS
    omega
theorem V8 (ag : 0 < m) (y : Pos m mult → ZMod 2) (u : Fin m → ZMod 2) :
 2 * Jq y u = - transform y u := by
 have aa : ∀ x, 2 * u6 y x = mult - summed y x := by
  intro x
  unfold u6 summed
  rw [Finset.mul_sum]
  have h : ∀ a : ZMod 2, 2 * (if a = 0 then (0 : ℤ) else 1) = 1 - sgn a := by unfold sgn; decide
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
   nsmul_eq_mul, mul_one]
 have af : 2 * ∑ x, u6 y x * sgn (u ⬝ᵥ x)
  = mult * (if u = 0 then 2 ^ m else 0) - transform y u := by
  rw [Finset.mul_sum, ← Ot, Finset.mul_sum, transform, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, aa]
  ring
 have ab : (2 : ℤ) ^ m = 2 * 2 ^ (m - 1) := by
  rw [← pow_succ']; congr 1; omega
 unfold Jq
 rw [mul_sub, af]
 split_ifs <;> (try rw [ab]) <;> push_cast <;> ring
end ReedMuller
end Gamgee
end
section
open Matrix
namespace Gamgee
namespace ReedMuller
variable {m:ℕ}
def AL (c:Fin m) (h:(Fin m→ZMod 2)→ℤ):(Fin m→ZMod 2)→ℤ:=
 fun y=> ∑t:ZMod 2,sgn (y c*t)*h (Function.update y c t)
def Cj (h : (Fin m → ZMod 2) → ℤ) : ℕ → (Fin m → ZMod 2) → ℤ
 | 0 => h
 | r + 1 => if aa : r < m then AL ⟨r, aa⟩ (Cj h r) else Cj h r
theorem bsC (h : (Fin m → ZMod 2) → ℤ) (r : ℕ) (ar : r ≤ m) (y : Fin m → ZMod 2) :
    Cj h r y = ∑ x, if (∀ k : Fin m, r ≤ k.val → x k = y k)
      then h x * sgn (∑ k : Fin m, if k.val < r then x k * y k else 0) else 0 := by
  classical
  induction r generalizing y with
  | zero =>
    have aj : ∀ x : Fin m → ZMod 2, (∀ k : Fin m, 0 ≤ k.val → x k = y k) ↔ x = y :=
      fun x => ⟨fun h => funext fun k => h k (Nat.zero_le _), fun h k _ => h ▸ rfl⟩
    simp only [aj, Nat.not_lt_zero, ite_false, Finset.sum_const_zero]
    rw [Finset.sum_ite_eq']
    simp [Cj, sgn]
  | succ r ao =>
    have ah : r < m := by omega
    simp only [Cj, dite_eq_left ah, AL]
    simp only [ao (by omega), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    set c : Fin m := ⟨r, ah⟩ with aa
    rw [Finset.sum_eq_single (x c)]
    ·
      have ai : (∀ k : Fin m, r ≤ k.val → x k = Function.update y c (x c) k)
          ↔ (∀ k : Fin m, r + 1 ≤ k.val → x k = y k) := by
        constructor
        · intro H k hk
          have := H k (by omega)
          rwa [Function.update_of_ne (by intro h; rw [h] at hk; simp [aa] at hk)] at this
        · intro H k hk
          by_cases ag : k = c
          · subst ag; simp
          · rw [Function.update_of_ne ag]
            exact H k (by
              rcases Nat.lt_or_ge r k.val with h | h
              · omega
              · exact absurd (Fin.ext (by simp [aa]; omega)) ag)
      have al : (∑ k : Fin m, if k.val < r then x k * Function.update y c (x c) k else 0)
          = ∑ k : Fin m, if k.val < r then x k * y k else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hk
        · rw [Function.update_of_ne (by intro h; rw [h] at hk; simp [aa] at hk)]
        · rfl
      have an : (∑ k : Fin m, if k.val < r + 1 then x k * y k else 0)
          = (∑ k : Fin m, if k.val < r then x k * y k else 0) + x c * y c := by
        have ak : ∀ k : Fin m, (if k.val < r + 1 then x k * y k else 0)
            = (if k.val < r then x k * y k else 0) + (if c = k then x k * y k else 0) := by
          intro k
          by_cases ab : k.val < r
          · have : c ≠ k := by intro h; rw [← h] at ab; simp [aa] at ab
            simp [ab, this, show k.val < r + 1 by omega]
          · by_cases af : c = k
            · subst af; simp [aa]
            · have : ¬ k.val < r + 1 := by
                intro aq; exact af (Fin.ext (by simp [aa]; omega))
              simp [ab, af, this]
        rw [Finset.sum_congr rfl fun k _ => ak k, Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp
      rw [an, al]
      simp only [ai]
      split_ifs
      · rw [D0, mul_comm (y c) (x c)]; ring
      · simp
    · intro t _ ht
      have : ¬ (∀ k : Fin m, r ≤ k.val → x k = Function.update y c t k) := by
        intro H
        have := H c (by simp [aa])
        simp at this
        exact ht this.symm
      simp [this]
    · simp
theorem bsD (h : (Fin m → ZMod 2) → ℤ) (u : Fin m → ZMod 2) :
 Cj h m u = ∑ x, h x * sgn (u ⬝ᵥ x) := by
 rw [bsC h m le_rfl]
 refine Finset.sum_congr rfl fun x _ => ?_
 rw [ite_eq_left fun k aa => absurd k.2 (by omega)]
 congr 2
 rw [dotProduct_comm]
 simp [dotProduct, k_lt]
where
 k_lt : ∀ k : Fin m, k.val < m := fun k => k.2
def Ck (h:(Fin (m+1)→ZMod 2)→ℤ):(Fin (m+1)→ZMod 2)→ℤ:=
 fun y=> ∑t:ZMod 2,sgn (y (Fin.last m)*t)*h (Fin.cons t (Fin.init y))
def iE (y:Fin (m+1)→ZMod 2):Fin (m+1)→ZMod 2:=
 y∘(finRotate (m+1)).symm
theorem bsx (t : ZMod 2) (y : Fin (m + 1) → ZMod 2) :
    (Fin.cons t (Fin.init y) : Fin (m + 1) → ZMod 2)
      = iE (Function.update y (Fin.last m) t) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · have : (finRotate (m + 1)).symm 0 = Fin.last m := by
      rw [Equiv.symm_apply_eq, finRotate_last]
    simp [iE, this]
  · have : (finRotate (m + 1)).symm i.succ = i.castSucc := by
      rw [Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]
    simp only [iE, Function.comp_apply, this, Fin.cons_succ, Fin.init]
    rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]
theorem bsG (h:(Fin (m+1)→ZMod 2)→ℤ):Ck h=AL (Fin.last m) (h∘iE):=by
 funext y
 simp only [Ck,AL,bsx,Function.comp_apply]
theorem bsF (y:Fin (m+1)→ZMod 2) (c:Fin (m+1)) (t:ZMod 2):
 iE (Function.update y c t)=Function.update (iE y) (finRotate (m+1) c) t:=by
 unfold iE
 rw [Function.update_comp_equiv]
 simp
theorem bss (c:Fin (m+1)) (h:(Fin (m+1)→ZMod 2)→ℤ):
 AL c (h∘iE)=AL (finRotate (m+1) c) h∘iE:=by
 funext y
 simp only [AL,Function.comp_apply,bsF]
 congr 1
 funext t
 congr 2
 simp [iE]
theorem bst (n:ℕ) (c:Fin (m+1)) (h:(Fin (m+1)→ZMod 2)→ℤ):
 AL c (h∘iE^[n])=AL ((finRotate (m+1))^[n] c) h∘iE^[n]:=by
 induction n generalizing c with
 |zero=>rfl
 |succ n aa=>
  rw [Function.iterate_succ,←Function.comp_assoc,bss,aa,
   Function.comp_assoc,←Function.iterate_succ,Function.iterate_succ_apply]
theorem aiS (n:ℕ) (k:Fin (m+1)):
 ((finRotate (m+1))^[n] k).val=(k.val+n)%(m+1):=by
 induction n with
 |zero=>simp [Nat.mod_eq_of_lt k.2]
 |succ n aa=>
  rw [Function.iterate_succ_apply',finRotate_apply,Fin.val_add,aa,Fin.val_one',
   Nat.mod_add_mod,Nat.add_mod_mod,add_assoc]
theorem bsB (h : (Fin (m + 1) → ZMod 2) → ℤ) (r : ℕ) (ag : r ≤ m + 1) :
 Ck^[r] h = Cj h r ∘ iE^[r] := by
 induction r with
 | zero => rfl
 | succ r af =>
  have aa : r < m + 1 := by omega
  rw [Function.iterate_succ_apply', af (by omega), bsG, Function.comp_assoc,
   ← Function.iterate_succ, bst]
  have ab : (finRotate (m + 1))^[r + 1] (Fin.last m) = ⟨r, aa⟩ := by
   ext
   rw [aiS, Fin.val_last]
   rw [show m + (r + 1) = r + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt aa]
  rw [ab]
  simp only [Cj, dite_eq_left aa]
theorem bsE (y:Fin (m+1)→ZMod 2):iE^[m+1] y=y:=by
 have ab: ∀j:Fin (m+1),(finRotate (m+1))^[m+1] j=j:=by
  intro j
  ext
  rw [aiS,Nat.add_mod_right,Nat.mod_eq_of_lt j.2]
 have ag: ∀n (z:Fin (m+1)→ZMod 2),iE^[n] z∘(finRotate (m+1))^[n]=z:=by
  intro n
  induction n with
  |zero=>intro z;rfl
  |succ n af=>
   intro z
   rw [Function.iterate_succ_apply',Function.iterate_succ',←Function.comp_assoc]
   have:iE (iE^[n] z)∘finRotate (m+1)=iE^[n] z:=by
    funext j;simp [iE]
   rw [this,af]
 have:=ag (m+1) y
 funext j
 have aa:=congrFun this j
 rwa [Function.comp_apply,ab] at aa
theorem V7 (h:(Fin (m+1)→ZMod 2)→ℤ) (u:Fin (m+1)→ZMod 2):
 Ck^[m+1] h u= ∑x,h x*sgn (u⬝ᵥ x):=by
 rw [bsB h (m+1) le_rfl,Function.comp_apply,bsE,bsD]
end ReedMuller
end Gamgee
end
section
open Polynomial
namespace Gamgee
namespace ReedSolomon
variable {F:Type*} [Field F]
def xO (α:F) (δ n:ℕ):Set (Fin n→F):=
 {c|gen α δ∣toPoly c}
theorem bsL {n:ℕ} (c:Fin n→F) (x:F):
 (toPoly c).eval x= ∑i:Fin n,c i*x^(i:ℕ):=by
 simp [toPoly,eval_finsetSum]
theorem bsR {n:ℕ} (c aa:Fin n→F):toPoly (c-aa)=toPoly c-toPoly aa:=by
 simp [toPoly,sub_mul,Finset.sum_sub_distrib]
theorem bsN (α:F) (δ j:ℕ) (aa:1≤j) (ab:j≤2*δ):(gen α δ).eval (α^j)=0:=by
 rw [gen,eval_prod]
 refine Finset.prod_eq_zero (i:=j-1) (Finset.mem_range.2 (by omega)) ?_
 rw [Nat.sub_add_cancel aa]
 simp
theorem V9 (α:F) (δ:ℕ):(gen α δ).Monic:=
 monic_prod_of_monic _ _ fun _ _=>monic_X_sub_C _
theorem aiX (α:F) (δ:ℕ):(gen α δ).natDegree=2*δ:=by
 rw [gen,natDegree_prod_of_monic _ _ fun _ _=>monic_X_sub_C _]
 simp only [natDegree_X_sub_C,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
theorem bsO {α:F} {δ n:ℕ} {c aa:Fin n→F} (ab:c∈xO α δ n) (af:aa∈xO α δ n):
 c-aa∈xO α δ n:=by
 show gen α δ∣toPoly (c-aa)
 rw [bsR]
 exact dvd_sub ab af
theorem aiY {α:F} {δ n:ℕ} {c:Fin n→F} (aa:c∈xO α δ n) (j:ℕ) (af:1≤j)
 (ab:j≤2*δ): ∑i:Fin n,c i*(α^j)^(i:ℕ)=0:=by
 rw [←bsL]
 obtain ⟨q,hq⟩:=aa
 rw [hq,eval_mul,bsN α δ j af ab,zero_mul]
theorem eq_zero_of_hammingNorm_le [DecidableEq F] {α : F} {δ n : ℕ} (aA : α ≠ 0)
    (an : ∀ i j : ℕ, i < n → j < n → α ^ i = α ^ j → i = j)
    {c : Fin n → F} (ak : c ∈ xO α δ n) (ay : hammingNorm c ≤ 2 * δ) : c = 0 := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun i => c i ≠ 0 with ab
  have aF : S.card ≤ 2 * δ := ay
  funext k
  by_contra ag
  have ar : c k ≠ 0 := ag
  have ah : k ∈ S := by simp [ab, ar]
  set q : F[X] := X * ∏ i ∈ S.erase k, (X - C (α ^ (i : ℕ))) with hq
  have av : q.natDegree < 2 * δ + 1 := by
    have aj : (∏ i ∈ S.erase k, (X - C (α ^ (i : ℕ)))).natDegree = (S.erase k).card := by
      rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    have aB : q.natDegree ≤ 1 + (S.erase k).card := by
      rw [hq]
      refine (natDegree_mul_le).trans ?_
      rw [aj]
      exact Nat.add_le_add_right natDegree_X_le _
    have aD := Finset.card_erase_of_mem ah
    have aE := Finset.card_pos.2 ⟨k, ah⟩
    omega
  have ai : ∑ i : Fin n, c i * q.eval (α ^ (i : ℕ)) = 0 := by
    simp only [eval_eq_sum_range' av, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j ao => ?_
    rcases Nat.eq_zero_or_pos j with rfl | aq
    · simp [hq]
    · have au := aiY ak j aq (by simpa [Nat.lt_succ_iff] using Finset.mem_range.1 ao)
      calc ∑ i : Fin n, c i * (q.coeff j * (α ^ (i : ℕ)) ^ j)
          = q.coeff j * ∑ i : Fin n, c i * (α ^ j) ^ (i : ℕ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← pow_mul, ← pow_mul, mul_comm (i : ℕ) j]
            ring
        _ = 0 := by rw [au, mul_zero]
  have ax : ∑ i : Fin n, c i * q.eval (α ^ (i : ℕ)) = c k * q.eval (α ^ (k : ℕ)) := by
    refine Finset.sum_eq_single k (fun i _ aa => ?_) (by simp)
    by_cases af : i ∈ S
    · have : (∏ j ∈ S.erase k, (X - C (α ^ (j : ℕ)))).eval (α ^ (i : ℕ)) = 0 := by
        rw [eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨aa, af⟩) (by simp)
      rw [hq, eval_mul, this, mul_zero, mul_zero]
    · have : c i = 0 := by simpa [ab] using af
      rw [this, zero_mul]
  have aw : q.eval (α ^ (k : ℕ)) ≠ 0 := by
    rw [hq, eval_mul, eval_X, eval_prod]
    refine mul_ne_zero (pow_ne_zero _ aA) (Finset.prod_ne_zero_iff.2 fun i al => ?_)
    have aa := (Finset.mem_erase.1 al).1
    simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
    intro h
    exact aa (Fin.ext (an _ _ i.2 k.2 h.symm))
  rw [ax] at ai
  exact ag (by simpa [aw] using ai)
theorem eq_of_hammingDist_le [DecidableEq F] {α:F} {δ n:ℕ} (aj:α≠0)
 (ah: ∀i j:ℕ,i<n→j<n→α^i=α^j→i=j)
 {c aa:Fin n→F} (ab:c∈xO α δ n) (af:aa∈xO α δ n)
 (ag:hammingDist c aa≤2*δ):c=aa:=by
 have ai:=eq_zero_of_hammingNorm_le aj ah (bsO af ab)
  (by rw [←neg_add_eq_sub,←hammingDist_eq_hammingNorm];exact ag)
 exact (sub_eq_zero.1 ai).symm
section
variable [DecidableEq F] {Msg:Type*} [Fintype Msg] [Nonempty Msg] {n:ℕ}
end
theorem Ou {n:ℕ} (c:Fin n→F) (j:ℕ):
 (toPoly c).coeff j=if h:j<n then c ⟨j,h⟩ else 0:=by
 simp only [toPoly,finsetSum_coeff,coeff_C_mul_X_pow]
 split_ifs with h
 ·rw [Finset.sum_eq_single ⟨j,h⟩ (fun i _ ab=>ite_eq_right fun aa=>ab (Fin.ext aa.symm))
  (by simp)]
  simp
 ·exact Finset.sum_eq_zero fun i _=>ite_eq_right fun aa:j=(i:ℕ)=>h (aa▸i.2)
theorem bsM (α:F) (δ k:ℕ) (aa:Fin k→F):gen α δ∣sysPoly α δ k aa:=by
 refine ⟨shifted δ k aa/ₘ gen α δ,?_⟩
 rw [sysPoly,modByMonic_eq_sub_mul_div,sub_sub_cancel]
theorem aiV (α:F) (δ:ℕ) (p:F[X]) (j:ℕ) (aa:2*δ≤j):
 (p%ₘ gen α δ).coeff j=0:=by
 apply coeff_eq_zero_of_degree_lt
 refine lt_of_lt_of_le (degree_modByMonic_lt p (V9 α δ)) ?_
 rw [degree_eq_natDegree (V9 α δ).ne_zero,aiX]
 exact_mod_cast aa
theorem bsK (α:F) {δ k n:ℕ} (af:2*δ+k≤n) (aa:Fin k→F) (j:ℕ)
 (ab:n≤j):(sysPoly α δ k aa).coeff j=0:=by
 rw [sysPoly,coeff_sub,aiV α δ _ j (by omega),shifted,coeff_mul_X_pow',
  ite_eq_left (by omega),Ou,dite_eq_right (by omega),sub_zero]
theorem aiW (α:F) {δ k:ℕ} (aa:Fin k→F) (i:Fin k):
 (sysPoly α δ k aa).coeff (2*δ+i)=aa i:=by
 rw [sysPoly,coeff_sub,aiV α δ _ _ (by omega),shifted,coeff_mul_X_pow',
  ite_eq_left (by omega),Ou,Nat.add_sub_cancel_left,dite_eq_left i.2,sub_zero]
theorem bsS (α:F) {δ k n:ℕ} (ab:2*δ+k≤n) (aa:Fin k→F):
 toPoly (sysEnc α δ k n aa)=sysPoly α δ k aa:=by
 ext j
 rw [Ou]
 split_ifs with h
 ·rfl
 ·exact (bsK α ab aa j (not_lt.mp h)).symm
theorem bsP (α:F) {δ k n:ℕ} (ab:2*δ+k≤n) (aa:Fin k→F):
 sysEnc α δ k n aa∈xO α δ n:=by
 show gen α δ∣toPoly (sysEnc α δ k n aa)
 rw [bsS α ab]
 exact bsM α δ k aa
theorem bsQ (α:F) {δ k n:ℕ} (ab:2*δ+k≤n) (aa:Fin k→F) (i:Fin k):
 sysEnc α δ k n aa ⟨2*δ+i,by omega⟩=aa i:=
 aiW α aa i
end ReedSolomon
end Gamgee
end
section
namespace Gamgee
namespace RSDecode
section
variable {σ:Type*}
@[simp] theorem Ci (aa:ℕ) (f:ℕ→σ→σ) (s:σ):loopUp aa 0 f s=s:=rfl
theorem aiN (aa m:ℕ) (f:ℕ→σ→σ) (s:σ):
 loopUp aa (m+1) f s=loopUp (aa+1) m f (f aa s):=rfl
theorem dE (aa m:ℕ) (f:ℕ→σ→σ) (s:σ):
 loopUp aa (m+1) f s=f (aa+m) (loopUp aa m f s):=by
 induction m generalizing aa s with
 |zero=>rfl
 |succ m ab=>
  rw [aiN,ab,aiN]
  congr 1
  omega
theorem Jo (P : ℕ → σ → Prop) (aa m : ℕ) (f : ℕ → σ → σ) (s : σ)
 (ab : P 0 s) (hstep : ∀ t x, t < m → P t x → P (t + 1) (f (aa + t) x)) :
 P m (loopUp aa m f s) := by
 induction m with
 | zero => exact ab
 | succ m ag =>
  rw [dE]
  exact hstep m _ (by omega) (ag fun t x ht af => hstep t x (by omega) af)
@[simp] theorem bNb (aa:ℕ) (f:ℕ→σ→σ) (s:σ):loopDown aa 0 f s=s:=rfl
theorem V2 (aa m:ℕ) (f:ℕ→σ→σ) (s:σ):
 loopDown aa (m+1) f s=loopDown (aa-1) m f (f aa s):=rfl
theorem aiL (P : ℕ → σ → Prop) (aa m : ℕ) (f : ℕ → σ → σ) (s : σ)
 (ab : P 0 s) (hstep : ∀ t x, t < m → P t x → P (t + 1) (f (aa - t) x)) :
 P m (loopDown aa m f s) := by
 induction m generalizing aa s P with
 | zero => exact ab
 | succ m ag =>
  rw [V2]
  refine ag (fun t x => P (t + 1) x) (aa - 1) (f aa s) (hstep 0 s (by omega) ab) ?_
  intro t x ht af
  have := hstep (t + 1) x (by omega) af
  rwa [show aa - (t + 1) = aa - 1 - t by omega] at this
end
section
open Function
variable {α:Type*}
theorem aiO [AddCommMonoid α] (aa m i:ℕ) (g:ℕ→α) (S:ℕ→α):
 loopUp aa m (fun j S=>update S i (S i+g j)) S
  =update S i (S i+ ∑t∈Finset.range m,g (aa+t)):=by
 induction m with
 |zero=>simp
 |succ m ab=>
  rw [dE,ab,Finset.sum_range_succ,update_idem,update_self,add_assoc]
theorem V3 [AddCommMonoid α] (aa m:ℕ) (g:ℕ→α) (d:α):
 loopUp aa m (fun j d=>d+g j) d=d+ ∑t∈Finset.range m,g (aa+t):=by
 induction m with
 |zero=>simp
 |succ m ab=>rw [dE,ab,Finset.sum_range_succ,add_assoc]
theorem aiP (aa m:ℕ) (v:ℕ→α) (e:ℕ→α) (k:ℕ):
 loopUp aa m (fun i e=>update e i (v i)) e k=if aa≤k∧k<aa+m then v k else e k:=by
 induction m with
 |zero=>simp only [Ci];rw [if_neg (by omega)]
 |succ m ab=>
  rw [dE,update_apply,ab]
  split_ifs<;>first|rfl|(subst_vars;rfl)|omega
theorem bsh [AddCommMonoid α] (lo m:ℕ) (g:ℕ→α) (S:ℕ→α) (k:ℕ):
 loopUp lo m (fun i S=>update S i (S i+g i)) S k
  =if lo≤k∧k<lo+m then S k+g k else S k:=by
 induction m generalizing S with
 |zero=>simp only [Ci];rw [if_neg (by omega)]
 |succ m ih=>
  rw [dE,update_apply]
  split_ifs with h1 h2 h2
  ·subst h1;rw [ih,if_neg (by omega)]
  ·omega
  ·rw [ih,if_pos (by omega)]
  ·rw [ih,if_neg (by omega)]
end
end RSDecode
end Gamgee
end
section
open Polynomial Finset
namespace Gamgee
namespace RSDecode
variable {F:Type*} [Field F]
def conv (σ:F[X]) (s:ℕ→F) (j:ℕ):F:=
 ∑x∈antidiagonal j,σ.coeff x.1*s x.2
noncomputable def yD (s:ℕ→F) (M:ℕ):F[X]:=
 ∑j∈range M,C (s j)*X^j
theorem Ol (s:ℕ→F) (M j:ℕ):
 (yD s M).coeff j=if j<M then s j else 0:=by
 simp only [yD,finsetSum_coeff,coeff_C_mul_X_pow]
 split_ifs with h
 ·rw [Finset.sum_eq_single j (fun b _ aa=>if_neg (Ne.symm aa)) (fun ab=>absurd
  (Finset.mem_range.2 h) ab),if_pos rfl]
 ·refine Finset.sum_eq_zero fun b aa=>if_neg fun ab=>h ?_
  have:=Finset.mem_range.1 aa
  omega
theorem Jm (σ:F[X]) (s:ℕ→F) {M j:ℕ} (ab:j<M):
 (σ*yD s M).coeff j=conv σ s j:=by
 rw [coeff_mul,conv]
 refine Finset.sum_congr rfl fun x aa=>?_
 have:=Finset.HasAntidiagonal.mem_antidiagonal.1 aa
 rw [Ol,if_pos (by omega)]
theorem br5 (p q:F[X]) (s:ℕ→F) (j:ℕ):conv (p-q) s j=conv p s j-conv q s j:=by
 simp only [conv,coeff_sub,sub_mul,Finset.sum_sub_distrib]
theorem br3 (a:F) (p:F[X]) (s:ℕ→F) (j:ℕ):conv (C a*p) s j=a*conv p s j:=by
 simp only [conv,coeff_C_mul,Finset.mul_sum,mul_assoc]
theorem Om (p:F[X]) (s:ℕ→F) (j:ℕ):conv (X*p) s (j+1)=conv p s j:=by
 rw [conv,Finset.Nat.sum_antidiagonal_succ,coeff_X_mul_zero,zero_mul,zero_add,conv]
 simp only [coeff_X_mul]
theorem br4 (s:ℕ→F) (j:ℕ):conv 1 s j=s j:=by
 rw [conv,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ',
  Finset.sum_eq_zero fun i _=>by rw [coeff_one,if_neg (by omega),zero_mul]]
 simp
theorem bsn (σ τ:F[X]) (s:ℕ→F) (N:ℕ):
 ∑x∈antidiagonal N,τ.coeff x.1*conv σ s x.2
  = ∑x∈antidiagonal N,σ.coeff x.1*conv τ s x.2:=by
 have ab:(τ*(σ*yD s (N+1))).coeff N
  = ∑x∈antidiagonal N,τ.coeff x.1*conv σ s x.2:=by
  rw [coeff_mul]
  refine Finset.sum_congr rfl fun x aa=>?_
  rw [Jm _ _ (by have:=Finset.HasAntidiagonal.mem_antidiagonal.1 aa;omega)]
 have af:(σ*(τ*yD s (N+1))).coeff N
  = ∑x∈antidiagonal N,σ.coeff x.1*conv τ s x.2:=by
  rw [coeff_mul]
  refine Finset.sum_congr rfl fun x aa=>?_
  rw [Jm _ _ (by have:=Finset.HasAntidiagonal.mem_antidiagonal.1 aa;omega)]
 rw [←ab,←af,mul_left_comm]
def xM (s:ℕ→F) (N L:ℕ) (σ:F[X]):Prop:=
 σ.coeff 0=1∧σ.natDegree≤L∧ ∀j,L≤j→j<N→conv σ s j=0
theorem xM.brQ {s:ℕ→F} {N aa L:ℕ} {σ:F[X]} (h:xM s N L σ) (af:aa≤N):
 xM s aa L σ:=
 ⟨h.1,h.2.1,fun j ab ag=>h.2.2 j ab (by omega)⟩
theorem bsf (s:ℕ→F) (N:ℕ):xM s N N 1:=
 ⟨(by rw [coeff_one,if_pos rfl]),by simp,fun j ab aa=>absurd aa (by omega)⟩
theorem bsi {s : ℕ → F} {N L aa : ℕ} {σ τ : F[X]} (ai : xM s N L σ)
    (ak : conv σ s N ≠ 0) (ag : xM s (N + 1) aa τ) : N + 1 ≤ L + aa := by
  by_contra an
  push Not at an
  have av : L + aa ≤ N := by omega
  have ar := bsn σ τ s N
  have al : ∑ x ∈ antidiagonal N, τ.coeff x.1 * conv σ s x.2 = conv σ s N := by
    rw [Finset.sum_eq_single (0, N)]
    · rw [ag.1, one_mul]
    · intro x af aq
      have ah := Finset.HasAntidiagonal.mem_antidiagonal.1 af
      by_cases ab : aa < x.1
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ag.2.1 ab), zero_mul]
      · have au : x.1 ≠ 0 := by
          intro aj
          exact aq (Prod.ext aj (by simp at ah ⊢; omega))
        rw [ai.2.2 x.2 (by omega) (by omega), mul_zero]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h
  have ao : ∑ x ∈ antidiagonal N, σ.coeff x.1 * conv τ s x.2 = 0 := by
    refine Finset.sum_eq_zero fun x af => ?_
    have ah := Finset.HasAntidiagonal.mem_antidiagonal.1 af
    by_cases ab : L < x.1
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ai.2.1 ab), zero_mul]
    · rw [ag.2.2 x.2 (by omega) (by omega), mul_zero]
  exact ak (al ▸ ar.trans ao)
structure gh (F:Type*) [Field F] where
 σ:F[X]
 L:ℕ
 xB:F[X]
 LB:ℕ
 ρ:ℤ
 dρ:F
noncomputable def zF:gh F:=⟨1,0,X,0,-1,1⟩
def gh.iC (st:gh F) (N:ℕ):ℤ:=(N:ℤ)-st.ρ+st.LB
variable [DecidableEq F]
noncomputable def eh (s:ℕ→F) (N:ℕ) (st:gh F):gh F:=
 if conv st.σ s N≠0∧(st.L:ℤ)<st.iC N then
  {σ:=st.σ-C (conv st.σ s N*st.dρ⁻¹)*st.xB,L:=(st.iC N).toNat,xB:=X*st.σ,
   LB:=st.L,ρ:=N,dρ:=conv st.σ s N}
 else
  {σ:=st.σ-C (conv st.σ s N*st.dρ⁻¹)*st.xB,L:=st.L,xB:=X*st.xB,
   LB:=st.LB,ρ:=st.ρ,dρ:=st.dρ}
noncomputable def mq (s:ℕ→F) (M:ℕ):gh F:=
 loopUp 0 M (eh s) zF
theorem Oj (s:ℕ→F) (M:ℕ):mq s (M+1)=eh s M (mq s M):=by
 rw [mq,dE,zero_add]
 rfl
structure DZ (s : ℕ → F) (N : ℕ) (st : gh F) : Prop where
 gen : xM s N st.L st.σ
 minimal : ∀ aa τ, xM s N aa τ → st.L ≤ aa
 dρ_ne : st.dρ ≠ 0
 xB_coeff_zero : st.xB.coeff 0 = 0
 xB_natDegree : (st.xB.natDegree : ℤ) ≤ st.iC N
 xB_conv_zero : ∀ j : ℕ, st.iC N ≤ j → j < N → conv st.xB s j = 0
 xB_conv_N : st.iC N ≤ N → conv st.xB s N = st.dρ
 degX_eq : st.iC N = N + 1 - st.L
theorem DZ.aiA {s:ℕ→F} {N:ℕ} {st:gh F} (h:DZ s N st):st.L≤N:=
 h.minimal N 1 (bsf s N)
theorem brV (s:ℕ→F):DZ s 0 zF where
 gen:=⟨by simp [zF],by simp [zF],fun j _ aa=>absurd aa (by omega)⟩
 minimal:=fun ab _ _=>Nat.zero_le _
 dρ_ne:=one_ne_zero
 xB_coeff_zero:=coeff_X_zero
 xB_natDegree:=by simp [zF,gh.iC]
 xB_conv_zero:=fun j _ aa=>absurd aa (by omega)
 xB_conv_N:=fun h=>absurd h (by simp [zF,gh.iC])
 degX_eq:=by simp [zF,gh.iC]
theorem aiB {s : ℕ → F} {N : ℕ} {st : gh F} (h : DZ s N st) :
    DZ s (N + 1) (eh s N st) := by
  have aI := h.aiA
  have aE : (N : ℤ) - st.ρ + st.LB = N + 1 - st.L := h.degX_eq
  have aL : (st.xB.natDegree : ℤ) ≤ (N : ℤ) - st.ρ + st.LB := h.xB_natDegree
  have ao : ∀ j : ℕ, (N : ℤ) - st.ρ + st.LB ≤ j → j < N → conv st.xB s j = 0 := h.xB_conv_zero
  have aA : (N : ℤ) - st.ρ + st.LB ≤ N → conv st.xB s N = st.dρ := h.xB_conv_N
  have aF := h.gen.2.1
  have aq := h.gen.2.2
  unfold eh
  set d := conv st.σ s N with aD
  set c := d * st.dρ⁻¹ with av
  have aB : (st.σ - C c * st.xB).coeff 0 = 1 := by
    rw [coeff_sub, coeff_C_mul, h.xB_coeff_zero, mul_zero, sub_zero, h.gen.1]
  have ax : ∀ j, conv (st.σ - C c * st.xB) s j = conv st.σ s j - c * conv st.xB s j :=
    fun j => by rw [br5, br3]
  have aw : (N : ℤ) - st.ρ + st.LB ≤ N → d - c * conv st.xB s N = 0 := fun an => by
    rw [aA an, av, mul_assoc, inv_mul_cancel₀ h.dρ_ne, mul_one, sub_self]
  have aG := natDegree_C_mul_le c st.xB
  have aJ : (X : F[X]).natDegree ≤ 1 := natDegree_X_le
  by_cases ag : d ≠ 0 ∧ (st.L : ℤ) < st.iC N
  ·
    rw [if_pos ag]
    simp only [gh.iC] at ag
    obtain ⟨aa, aK⟩ := ag
    have aH : (((N : ℤ) - st.ρ + st.LB).toNat : ℤ) = N + 1 - st.L := by
      rw [Int.toNat_of_nonneg (by omega), aE]
    refine
      { gen := ⟨aB, ?_, ?_⟩
        minimal := ?_
        dρ_ne := aa
        xB_coeff_zero := coeff_X_mul_zero _
        xB_natDegree := ?_
        xB_conv_zero := ?_
        xB_conv_N := ?_
        degX_eq := ?_ } <;> simp only [gh.iC]
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;> omega
    · intro j ab ak
      rw [ax]
      rcases Nat.lt_or_ge j N with af | af
      · rw [aq j (by omega) af, ao j (by omega) af, mul_zero, sub_zero]
      · have al : j = N := by omega
        subst al
        exact aw (by omega)
    · intro au τ ar
      have := bsi h.gen aa ar
      omega
    · have := natDegree_mul_le (p := (X : F[X])) (q := st.σ)
      push_cast; omega
    · intro j ab ak
      obtain ⟨ah, rfl⟩ : ∃ ah, j = ah + 1 := ⟨j - 1, by push_cast at ab; omega⟩
      rw [Om]
      exact aq ah (by push_cast at ab; omega) (by omega)
    · intro _
      rw [Om]
    · push_cast; omega
  ·
    rw [if_neg ag]
    simp only [gh.iC] at ag
    have aj : d = 0 ∨ (N : ℤ) - st.ρ + st.LB ≤ st.L := by
      by_cases aa : d = 0
      · exact Or.inl aa
      · exact Or.inr (by push Not at ag; exact ag aa)
    have ai : d = 0 → c = 0 := fun aa => by rw [av, aa, zero_mul]
    refine
      { gen := ⟨aB, ?_, ?_⟩
        minimal := ?_
        dρ_ne := h.dρ_ne
        xB_coeff_zero := coeff_X_mul_zero _
        xB_natDegree := ?_
        xB_conv_zero := ?_
        xB_conv_N := ?_
        degX_eq := ?_ } <;> simp only [gh.iC]
    · refine (natDegree_sub_le _ _).trans (max_le aF ?_)
      rcases aj with aa | ay
      · rw [ai aa, C_0, zero_mul, natDegree_zero]; exact Nat.zero_le _
      · omega
    · intro j ab ak
      rw [ax]
      rcases Nat.lt_or_ge j N with af | af
      · rw [aq j ab af]
        rcases aj with aa | ay
        · rw [ai aa, zero_mul, sub_zero]
        · rw [ao j (by omega) af, mul_zero, sub_zero]
      · have al : j = N := by omega
        subst al
        rcases aj with aa | ay
        · rw [ai aa, zero_mul, sub_zero, ← aD, aa]
        · exact aw (by omega)
    · intro au τ ar
      exact h.minimal au τ (ar.brQ (by omega))
    · have := natDegree_mul_le (p := (X : F[X])) (q := st.xB)
      push_cast; omega
    · intro j ab ak
      push_cast at ab
      obtain ⟨ah, rfl⟩ : ∃ ah, j = ah + 1 := ⟨j - 1, by omega⟩
      rw [Om]
      exact ao ah (by push_cast at ab; omega) (by omega)
    · intro an
      rw [Om]
      exact aA (by push_cast at an; omega)
    · push_cast; omega
theorem VX (s:ℕ→F) (M:ℕ):DZ s M (mq s M):=by
 induction M with
 |zero=>exact brV s
 |succ M aa=>rw [Oj];exact aiB aa
theorem brZ (s:ℕ→F) (M:ℕ):
 xM s M (mq s M).L (mq s M).σ∧
  ∀aa τ,xM s M aa τ→(mq s M).L≤aa:=
 ⟨(VX s M).gen,(VX s M).minimal⟩
theorem brW (s:ℕ→F) (N:ℕ) (st:gh F):st.L≤(eh s N st).L:=by
 unfold eh
 split_ifs with hp
 ·simp only
  omega
 ·exact le_refl _
theorem brY (s:ℕ→F) {N M:ℕ} (h:N≤M):(mq s N).L≤(mq s M).L:=by
 induction M with
 |zero=>rw [Nat.le_zero.1 h]
 |succ M ab=>
  rcases Nat.lt_or_ge N (M+1) with aa|aa
  ·rw [Oj];exact (ab (by omega)).trans (brW s M _)
  ·rw [show N=M+1 by omega]
end RSDecode
end Gamgee
end
section
open Polynomial Finset Function
namespace Gamgee
namespace RSDecode
variable {F:Type*} [Field F] [DecidableEq F]
theorem V5 (α:F) (T K:ℕ) (aa:ℕ→F) (i:ℕ):
 syndromes α T K aa i
  =if i<2*T then∑j∈range (2*T+K),aa j*(α^(i+1))^j else 0:=by
 unfold syndromes
 refine Jo (fun t (S:ℕ→F)=> ∀k,S k=if k<t then
  ∑j∈range (2*T+K),aa j*(α^(k+1))^j else 0) 0 (2*T) _ _
  (fun k=>by simp) ?_ i
 intro t S ht af k
 simp only [aiO,update_idem,update_self,update_apply,zero_add]
 by_cases ab:k=t
 ·subst ab
  simp only [if_true]
  rw [af k,if_neg (lt_irrefl _),zero_add,if_pos (by omega)]
  obtain ⟨ah,ai⟩: ∃ah,2*T+K=ah+1:=⟨2*T+K-1,by omega⟩
  rw [ai,Finset.sum_range_succ',Nat.add_sub_cancel]
  simp only [zero_add,pow_zero,mul_one,alphaIJPow,Nat.add_sub_cancel_left]
  congr 1
  refine Finset.sum_congr rfl fun x _=>?_
  rw [pow_mul,add_comm 1 x]
 ·rw [if_neg ab,if_neg ab,af k]
  by_cases ag:k<t
  ·rw [if_pos ag,if_pos (by omega)]
  ·rw [if_neg ag,if_neg (by omega)]
theorem bso (α:F) (T K:ℕ) (aa:ℕ→F) {i:ℕ} (ab:i<2*T):
 syndromes α T K aa i= ∑j∈range (2*T+K),aa j*(α^(i+1))^j:=by
 rw [V5,if_pos ab]
theorem V4 {n:ℕ} (r:Fin n→F) (g:ℕ→F):
 ∑j∈range n,ofWord r j*g j= ∑l:Fin n,r l*g l:=by
 rw [←Fin.sum_univ_eq_sum_range (fun j=>ofWord r j*g j) n]
 refine Finset.sum_congr rfl fun l _=>?_
 simp [ofWord,l.2]
theorem V6 {α:F} {T K:ℕ} {c:Fin (2*T+K)→F}
 (aa:c∈ReedSolomon.xO α T (2*T+K)) (e:Fin (2*T+K)→F):
 syndromes α T K (ofWord (c+e))=syndromes α T K (ofWord e):=by
 funext i
 rw [V5,V5]
 split_ifs with hi
 ·rw [V4,V4]
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  rw [ReedSolomon.aiY aa (i+1) (by omega) (by omega),zero_add]
 ·rfl
def dS {n:ℕ} (e:Fin n→F):Finset (Fin n):=
 univ.filter fun l=>e l≠0
noncomputable def ez (α:F) {n:ℕ} (e:Fin n→F):F[X]:=
 ∏l∈dS e,(1-C (α^(l:ℕ))*X)
noncomputable def xN (α:F) {n:ℕ} (e:Fin n→F):F[X]:=
 ∑l∈dS e,C (e l*α^(l:ℕ))* ∏m∈(dS e).erase l,(1-C (α^(m:ℕ))*X)
theorem bsp (α:F) (T K:ℕ) (e:Fin (2*T+K)→F) {i:ℕ} (aa:i<2*T):
 syndromes α T K (ofWord e) i= ∑l∈dS e,e l*(α^(l:ℕ))^(i+1):=by
 rw [bso α T K _ aa,V4,dS,Finset.sum_filter]
 refine Finset.sum_congr rfl fun l _=>?_
 split_ifs with h
 ·rw [←pow_mul,←pow_mul,Nat.mul_comm (i+1)]
 ·rw [not_not.1 h,zero_mul]
theorem bsj (a:F):(1-C a*X).natDegree≤1:=
 (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
theorem aiQ {n : ℕ} (s : Finset (Fin n)) (a : Fin n → F) :
 (∏ m ∈ s, (1 - C (a m) * X)).natDegree ≤ s.card := by
 induction s using Finset.induction_on with
 | empty => simp
 | insert x s aa ab =>
  rw [Finset.prod_insert aa, Finset.card_insert_of_notMem aa]
  refine (natDegree_mul_le).trans ?_
  have := bsj (a x)
  omega
theorem On (α:F) {n:ℕ} (e:Fin n→F):(ez α e).coeff 0=1:=by
 rw [coeff_zero_eq_eval_zero,ez,eval_prod]
 simp
theorem Jn (α:F) {n:ℕ} (e:Fin n→F):
 (ez α e).natDegree≤(dS e).card:=
 aiQ _ _
theorem V0 (α:F) {n:ℕ} (e:Fin n→F) {j:ℕ} (ab:(dS e).card≤j):
 (xN α e).coeff j=0:=by
 rw [xN,finsetSum_coeff]
 refine Finset.sum_eq_zero fun l aa=>coeff_eq_zero_of_natDegree_lt ?_
 refine lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (aiQ _ _)) ?_
 rw [Finset.card_erase_of_mem aa]
 have:=Finset.card_pos.2 ⟨l,aa⟩
 omega
theorem bsl (α:F) (T K:ℕ) (e:Fin (2*T+K)→F):
    yD (syndromes α T K (ofWord e)) (2*T)
      = ∑l∈dS e,C (e l*α^(l:ℕ))* ∑i∈range (2*T),(C (α^(l:ℕ))*X)^i:=by
  rw [yD]
  calc∑i∈range (2*T),C (syndromes α T K (ofWord e) i)*X^i
      = ∑i∈range (2*T),∑l∈dS e,C (e l*α^(l:ℕ))*(C (α^(l:ℕ))*X)^i:=by
        refine Finset.sum_congr rfl fun i aa=>?_
        rw [bsp α T K e (Finset.mem_range.1 aa),map_sum,Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _=>?_
        simp only [map_mul,map_pow,mul_pow,pow_succ]
        ring
    _=_:=by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
theorem V1 (α:F) (T K:ℕ) (e:Fin (2*T+K)→F) {j:ℕ} (af:j<2*T):
 (ez α e*yD (syndromes α T K (ofWord e)) (2*T)).coeff j
  =(xN α e).coeff j:=by
 have ab: ∀l∈dS e,ez α e* ∑i∈range (2*T),(C (α^(l:ℕ))*X)^i
  = ∏m∈(dS e).erase l,(1-C (α^(m:ℕ))*X)
   -(∏m∈(dS e).erase l,(1-C (α^(m:ℕ))*X))*C ((α^(l:ℕ))^(2*T))*X^(2*T):=by
  intro l aa
  rw [ez,←Finset.mul_prod_erase _ _ aa]
  calc (1-C (α^(l:ℕ))*X)*(∏m∈(dS e).erase l,(1-C (α^(m:ℕ))*X))
   * ∑i∈range (2*T),(C (α^(l:ℕ))*X)^i
   =(∏m∈(dS e).erase l,(1-C (α^(m:ℕ))*X))
    *((1-C (α^(l:ℕ))*X)* ∑i∈range (2*T),(C (α^(l:ℕ))*X)^i):=by ring
   _=(∏m∈(dS e).erase l,(1-C (α^(m:ℕ))*X))
    *(1-(C (α^(l:ℕ))*X)^(2*T)):=by rw [mul_neg_geom_sum]
   _=_:=by rw [mul_pow,←C_pow];ring
 rw [bsl,Finset.mul_sum,finsetSum_coeff,xN,finsetSum_coeff]
 refine Finset.sum_congr rfl fun l aa=>?_
 rw [mul_left_comm,ab l aa,mul_sub,coeff_sub,←mul_assoc,←mul_assoc,coeff_mul_X_pow',
  if_neg (by omega),sub_zero]
theorem bsg (α:F) (T K:ℕ) (e:Fin (2*T+K)→F):
 xM (syndromes α T K (ofWord e)) (2*T) (dS e).card (ez α e):=
 ⟨On α e,Jn α e,fun j ab aa=>by
  rw [←Jm _ _ aa,V1 α T K e aa,V0 α e ab]⟩
theorem Oo {α:F} (ab:α≠0) {n:ℕ} (e:Fin n→F) {l:Fin n}
 (aa:l∈dS e):(ez α e).eval (α^(l:ℕ))⁻¹ =0:=by
 rw [ez,eval_prod]
 refine Finset.prod_eq_zero aa ?_
 simp [mul_inv_cancel₀ (pow_ne_zero _ ab)]
noncomputable def Cg (α:F) {n:ℕ} (e:Fin n→F) (l:Fin n):F:=
 ∏m∈(dS e).erase l,(1-α^(m:ℕ)*(α^(l:ℕ))⁻¹)
theorem aiJ {α:F} (ah:α≠0) {n:ℕ}
 (ab: ∀i j:ℕ,i<n→j<n→α^i=α^j→i=j) (e:Fin n→F) (l:Fin n):
 Cg α e l≠0:=by
 refine Finset.prod_ne_zero_iff.2 fun m af=>?_
 have ag:=(Finset.mem_erase.1 af).1
 intro h
 have aa:α^(m:ℕ)*(α^(l:ℕ))⁻¹ =1:=by linear_combination-h
 rw [mul_inv_eq_one₀ (pow_ne_zero _ ah)] at aa
 exact ag (Fin.ext (ab _ _ m.2 l.2 aa))
theorem aiG {α:F} (af:α≠0) {n:ℕ} (e:Fin n→F) {k l:Fin n}
 (aa:k∈dS e) (ab:l≠k):
 (∏m∈(dS e).erase l,(1-C (α^(m:ℕ))*X)).eval (α^(k:ℕ))⁻¹ =0:=by
 rw [eval_prod]
 refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm ab,aa⟩) ?_
 simp [mul_inv_cancel₀ (pow_ne_zero _ af)]
theorem aiH {α:F} {n:ℕ} (e:Fin n→F) (k:Fin n):
 (∏m∈(dS e).erase k,(1-C (α^(m:ℕ))*X)).eval (α^(k:ℕ))⁻¹ =Cg α e k:=by
 rw [eval_prod,Cg]
 simp
theorem aiI {α:F} (af:α≠0) {n:ℕ} (e:Fin n→F) {k:Fin n}
 (aa:k∈dS e):
 (xN α e).eval (α^(k:ℕ))⁻¹ =e k*α^(k:ℕ)*Cg α e k:=by
 rw [xN,eval_finsetSum,Finset.sum_eq_single k]
 ·rw [eval_mul,eval_C,aiH]
 ·intro l _ ab
  rw [eval_mul,aiG af e aa ab,mul_zero]
 ·exact fun h=>absurd aa h
theorem bsb {α:F} (aa:α≠0) {n:ℕ}
 (af: ∀i j:ℕ,i<n→j<n→α^i=α^j→i=j) (e:Fin n→F) {l:Fin n}
 (ab:l∈dS e):(xN α e).eval (α^(l:ℕ))⁻¹ ≠0:=by
 rw [aiI aa e ab]
 refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ aa)) (aiJ aa af e l)
 simpa [dS] using ab
theorem aiC (p:F[X]) {q aa:F[X]} {j:ℕ}
 (h: ∀b≤j,q.coeff b=aa.coeff b):(p*q).coeff j=(p*aa).coeff j:=by
 rw [coeff_mul,coeff_mul]
 refine Finset.sum_congr rfl fun x ab=>?_
 rw [h x.2 (by have:=Finset.HasAntidiagonal.mem_antidiagonal.1 ab;omega)]
theorem aiD {p q:F[X]} {A B j:ℕ} (ab: ∀a,A<a→p.coeff a=0)
 (hq: ∀b,B≤b→q.coeff b=0) (ag:A+B≤j):(p*q).coeff j=0:=by
 rw [coeff_mul]
 refine Finset.sum_eq_zero fun x af=>?_
 have:=Finset.HasAntidiagonal.mem_antidiagonal.1 af
 by_cases aa:A<x.1
 ·rw [ab _ aa,zero_mul]
 ·rw [hq _ (by omega),mul_zero]
theorem bse {α : F} (ab : α ≠ 0) {T K : ℕ}
    (aj : ∀ i j : ℕ, i < 2 * T + K → j < 2 * T + K → α ^ i = α ^ j → i = j)
    (e : Fin (2 * T + K) → F) (aK : (dS e).card ≤ T) {L : ℕ} {σ : F[X]}
    (af : xM (syndromes α T K (ofWord e)) (2 * T) L σ) (au : L ≤ (dS e).card) :
    σ = ez α e := by
  set S := syndromes α T K (ofWord e) with aJ
  set P := yD S (2 * T) with hP
  set ν := (dS e).card with aL
  set ω : F[X] := yD (fun i => (σ * P).coeff i) L with an
  have aI : ∀ i < 2 * T, ω.coeff i = (σ * P).coeff i := by
    intro i ai
    rw [an, Ol]
    split_ifs with h
    · rfl
    · rw [Jm _ _ ai, af.2.2 i (by omega) ai]
  have aH : ∀ i, L ≤ i → ω.coeff i = 0 := fun i ai => by
    rw [an, Ol, if_neg (by omega)]
  have aG : ∀ a, L < a → σ.coeff a = 0 := fun a ag =>
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt af.2.1 ag)
  have aE : ∀ a, ν < a → (ez α e).coeff a = 0 := fun a ag =>
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Jn α e) ag)
  have aF : ∀ b, ν ≤ b → (xN α e).coeff b = 0 := fun b ah => V0 α e ah
  have aA : σ * xN α e = ez α e * ω := by
    ext j
    rcases Nat.lt_or_ge j (2 * T) with ay | ay
    · have aq : (σ * xN α e).coeff j = (σ * (ez α e * P)).coeff j :=
        aiC σ fun b ah => (V1 α T K e (by omega)).symm
      have ar : (ez α e * ω).coeff j = (ez α e * (σ * P)).coeff j :=
        aiC _ fun b ah => aI b (by omega)
      rw [aq, ar, mul_left_comm]
    · rw [aiD aG aF (by omega), aiD aE aH (by omega)]
  have aB : ∀ k ∈ dS e, σ.eval (α ^ (k : ℕ))⁻¹ = 0 := by
    intro k aa
    have := congrArg (Polynomial.eval (α ^ (k : ℕ))⁻¹) aA
    rw [eval_mul, eval_mul, Oo ab e aa, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (bsb ab aj e aa)
  have ax : Set.InjOn (fun k : Fin (2 * T + K) => (α ^ (k : ℕ))⁻¹) (dS e) := by
    intro a _ b _ av
    exact Fin.ext (aj _ _ a.2 b.2 (inv_inj.1 av))
  set ao : Finset F := insert 0 ((dS e).image fun k : Fin (2 * T + K) => (α ^ (k : ℕ))⁻¹)
    with ak
  have aw : ao.card = ν + 1 := by
    rw [ak, Finset.card_insert_of_notMem, Finset.card_image_of_injOn ax]
    simp [pow_ne_zero _ ab]
  have aD : σ - ez α e = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ao ?_ ?_
    · intro x al
      rw [ak, Finset.mem_insert, Finset.mem_image] at al
      rcases al with rfl | ⟨k, aa, rfl⟩
      · rw [eval_sub, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, af.1,
          On, sub_self]
      · rw [eval_sub, aB k aa, Oo ab e aa, sub_self]
    · rw [aw]
      have := (natDegree_sub_le σ (ez α e)).trans
        (max_le (af.2.1.trans au) (Jn α e))
      omega
  exact sub_eq_zero.1 aD
theorem br0 {α:F} (ag:α≠0) {T K:ℕ}
 (af: ∀i j:ℕ,i<2*T+K→j<2*T+K→α^i=α^j→i=j)
 (e:Fin (2*T+K)→F) (ah:(dS e).card≤T):
 (mq (syndromes α T K (ofWord e)) (2*T)).σ=ez α e∧
  (mq (syndromes α T K (ofWord e)) (2*T)).L≤(dS e).card:=by
 have ab:=brZ (syndromes α T K (ofWord e)) (2*T)
 have aa:=ab.2 _ _ (bsg α T K e)
 exact ⟨bse ag af e ah ab.1 aa,aa⟩
end RSDecode
end Gamgee
end
section
open Polynomial Finset Function
namespace Gamgee
namespace RSDecode
variable {F:Type*} [Field F] [DecidableEq F]
structure VW (T:ℕ) (s:ℕ→F) (aa:ℕ) (m:BMState F) (p:gh F):Prop where
 sigma: ∀i,m.sigma i=p.σ.coeff i
 xSigmaRho: ∀i,i≤T→m.xSigmaRho i=p.xB.coeff i
 degSigma:m.degSigma=p.L
 degSigmaRho:m.degSigmaRho=p.LB
 rho:m.rho=p.ρ
 dRho:m.dRho=p.dρ
 dMu:aa<2*T→m.dMu=conv p.σ s aa
theorem aiM (T:ℕ) (b:Bool) (aa x:ℕ→F) (k:ℕ):
 loopDown T T (fun i y=>update y i (if b then aa (i-1) else y (i-1))) x k
  =if 1≤k∧k≤T then (if b then aa (k-1) else x (k-1)) else x k:=by
 have:=aiL (fun t (y:ℕ→F)=> ∀k,y k=if T-t<k∧k≤T∧1≤k then
  (if b then aa (k-1) else x (k-1)) else x k) T T
  (fun i y=>update y i (if b then aa (i-1) else y (i-1))) x
  (fun k=>by rw [if_neg (by omega)]) ?_ k
 ·rw [this]
  have h:(T-T<k∧k≤T∧1≤k)↔(1≤k∧k≤T):=by omega
  simp only [h]
 ·intro t y ht ag k
  simp only [update_apply]
  by_cases af:k=T-t
  ·subst af
   rw [if_pos rfl,if_pos (show T-(t+1)<T-t∧T-t≤T∧1≤T-t by omega),
    ag (T-t-1),
    if_neg (show¬(T-t<T-t-1∧T-t-1≤T∧1≤T-t-1) by omega)]
  ·rw [if_neg af,ag k]
   by_cases ab:T-t<k∧k≤T∧1≤k
   ·rw [if_pos ab,if_pos (show T-(t+1)<k∧k≤T∧1≤k by omega)]
   ·rw [if_neg ab,if_neg (show¬(T-(t+1)<k∧k≤T∧1≤k) by omega)]
theorem br8 (s:ℕ→F) (N:ℕ) (p:gh F) (aa:conv p.σ s N≠0):
 p.iC N≤(eh s N p).L:=by
 unfold eh
 by_cases hP:conv p.σ s N≠0∧(p.L:ℤ)<p.iC N
 ·rw [if_pos hP]
  simp only
  omega
 ·rw [if_neg hP]
  simp only
  push Not at hP
  exact hP aa
theorem brX (s:ℕ→F) (N:ℕ) (p:gh F):
 (eh s N p).σ=p.σ-C (conv p.σ s N*p.dρ⁻¹)*p.xB:=by
 unfold eh
 split_ifs<;>rfl
theorem aiE {T : ℕ} {s : ℕ → F} {aa : ℕ} {m : BMState F} {ab : gh F}
    (ag : aa + 1 < 2 * T) (ah : ∀ i, (bmStep T s aa m).sigma i = ab.σ.coeff i)
    (ai : ab.σ.coeff 0 = 1) (al : ab.σ.natDegree ≤ ab.L) (ak : ab.L ≤ aa + 1)
    (aj : ab.L ≤ T) : (bmStep T s aa m).dMu = conv ab.σ s (aa + 1) := by
  show (if aa + 1 < 2 * T then
      loopUp 1 (bmLim T aa) (fun i d => d + (bmStep T s aa m).sigma i * s (aa + 1 - i)) (s (aa + 1))
    else m.dMu) = _
  rw [if_pos ag, V3, conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ', ai, one_mul, Nat.sub_zero, add_comm]
  congr 1
  have af : bmLim T aa ≤ aa + 1 := by unfold bmLim; split_ifs <;> omega
  simp only
  rw [← Finset.sum_subset (Finset.range_subset_range.2 af)]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [ah, add_comm 1 t]
  · intro t _ ht
    rw [Finset.mem_range, not_lt] at ht
    rw [coeff_eq_zero_of_natDegree_lt (by unfold bmLim at ht; split_ifs at ht <;> omega), zero_mul]
theorem br2 [CharP F 2] {T : ℕ} {s : ℕ → F} {mu : ℕ} {m : BMState F} {p : gh F}
    (hmu : mu < 2 * T) (hsim : VW T s mu m p) (hinv : DZ s mu p)
    (hL' : (eh s mu p).L ≤ T) :
    VW T s (mu + 1) (bmStep T s mu m) (eh s mu p) := by
  have hinv' := aiB hinv
  have hLN' := hinv'.aiA
  set d := conv p.σ s mu with hd
  have hdm : m.dMu = d := hsim.dMu hmu
  set q := d * p.dρ⁻¹ with hq
  have hqm : m.dMu * m.dRho⁻¹ = q := by rw [hdm, hsim.dRho]
  have hsig : ∀ i, (bmStep T s mu m).sigma i = (eh s mu p).σ.coeff i := by
    intro i
    show sigmaUpdate m.sigma m.xSigmaRho (m.dMu * m.dRho⁻¹) (bmLim T mu) i = _
    rw [sigmaUpdate, bsh, brX, ← hd, ← hq, coeff_sub, coeff_C_mul,
      CharTwo.sub_eq_add, hqm, hsim.sigma i]
    by_cases hd0 : d = 0
    · have hq0 : q = 0 := by rw [hq, hd0, zero_mul]
      rw [hq0]; simp
    · have h1 := br8 s mu p hd0
      have h2 := hinv.xB_natDegree
      have h3 := hinv.degX_eq
      have hlim : bmLim T mu = min (mu + 1) T := by unfold bmLim; split_ifs <;> omega
      have hdeg : p.xB.natDegree ≤ bmLim T mu := by
        rw [hlim]; simp only [gh.iC] at h1 h2 h3; omega
      split_ifs with hi
      · rw [hsim.xSigmaRho i (by rw [hlim] at hi; omega)]
      · rcases Nat.eq_zero_or_pos i with rfl | hpos
        · rw [hinv.xB_coeff_zero, mul_zero, add_zero]
        · push Not at hi
          have := hi hpos
          rw [coeff_eq_zero_of_natDegree_lt (p := p.xB) (by omega), mul_zero, add_zero]
  have hσ'deg := hinv'.gen.2.1
  have hσ'0 := hinv'.gen.1
  have fx : (bmStep T s mu m).xSigmaRho = loopDown T T (fun i x => update x i
      (if decide (m.dMu ≠ 0 ∧ (m.degSigma : ℤ) < (mu : ℤ) - m.rho + m.degSigmaRho)
        then m.sigma (i - 1) else x (i - 1))) m.xSigmaRho := rfl
  have fL : (bmStep T s mu m).degSigma =
      if decide (m.dMu ≠ 0 ∧ (m.degSigma : ℤ) < (mu : ℤ) - m.rho + m.degSigmaRho)
        then ((mu : ℤ) - m.rho + m.degSigmaRho).toNat else m.degSigma := rfl
  have fLB : (bmStep T s mu m).degSigmaRho =
      if decide (m.dMu ≠ 0 ∧ (m.degSigma : ℤ) < (mu : ℤ) - m.rho + m.degSigmaRho)
        then m.degSigma else m.degSigmaRho := rfl
  have fρ : (bmStep T s mu m).rho =
      if decide (m.dMu ≠ 0 ∧ (m.degSigma : ℤ) < (mu : ℤ) - m.rho + m.degSigmaRho)
        then (mu : ℤ) else m.rho := rfl
  have fdρ : (bmStep T s mu m).dRho =
      if decide (m.dMu ≠ 0 ∧ (m.degSigma : ℤ) < (mu : ℤ) - m.rho + m.degSigmaRho)
        then m.dMu else m.dRho := rfl
  by_cases hP : d ≠ 0 ∧ (p.L : ℤ) < p.iC mu
  · have hprom : decide (m.dMu ≠ 0 ∧ (m.degSigma : ℤ) < (mu : ℤ) - m.rho + m.degSigmaRho) = true := by
      rw [hdm, hsim.degSigma, hsim.rho, hsim.degSigmaRho]; exact decide_eq_true hP
    rw [hprom] at fx fL fLB fρ fdρ
    rw [if_pos rfl] at fL fLB fρ fdρ
    have eL : (eh s mu p).L = (p.iC mu).toNat := by unfold eh; rw [if_pos hP]
    have exB : (eh s mu p).xB = X * p.σ := by unfold eh; rw [if_pos hP]
    have eLB : (eh s mu p).LB = p.L := by unfold eh; rw [if_pos hP]
    have eρ : (eh s mu p).ρ = mu := by unfold eh; rw [if_pos hP]
    have edρ : (eh s mu p).dρ = d := by unfold eh; rw [if_pos hP]
    refine
      { sigma := hsig
        xSigmaRho := fun k hk => ?_
        degSigma := ?_
        degSigmaRho := ?_
        rho := ?_
        dRho := ?_
        dMu := fun hmu' => aiE hmu' hsig hσ'0 hσ'deg hLN' hL' }
    · rw [fx, aiM, exB]
      rcases k with _ | k
      · rw [if_neg (show ¬(1 ≤ 0 ∧ 0 ≤ T) by omega), hsim.xSigmaRho 0 (Nat.zero_le _),
          hinv.xB_coeff_zero, coeff_X_mul_zero]
      · rw [if_pos (show 1 ≤ k + 1 ∧ k + 1 ≤ T by omega), if_pos rfl, coeff_X_mul,
          Nat.add_sub_cancel, hsim.sigma]
    · rw [fL, eL, hsim.rho, hsim.degSigmaRho]; rfl
    · rw [fLB, eLB, hsim.degSigma]
    · rw [fρ, eρ]
    · rw [fdρ, edρ, hdm]
  · have hprom : decide (m.dMu ≠ 0 ∧ (m.degSigma : ℤ) < (mu : ℤ) - m.rho + m.degSigmaRho) = false := by
      rw [hdm, hsim.degSigma, hsim.rho, hsim.degSigmaRho]; exact decide_eq_false hP
    rw [hprom] at fx fL fLB fρ fdρ
    rw [if_neg Bool.false_ne_true] at fL fLB fρ fdρ
    have eL : (eh s mu p).L = p.L := by unfold eh; rw [if_neg hP]
    have exB : (eh s mu p).xB = X * p.xB := by unfold eh; rw [if_neg hP]
    have eLB : (eh s mu p).LB = p.LB := by unfold eh; rw [if_neg hP]
    have eρ : (eh s mu p).ρ = p.ρ := by unfold eh; rw [if_neg hP]
    have edρ : (eh s mu p).dρ = p.dρ := by unfold eh; rw [if_neg hP]
    refine
      { sigma := hsig
        xSigmaRho := fun k hk => ?_
        degSigma := ?_
        degSigmaRho := ?_
        rho := ?_
        dRho := ?_
        dMu := fun hmu' => aiE hmu' hsig hσ'0 hσ'deg hLN' hL' }
    · rw [fx, aiM, exB]
      rcases k with _ | k
      · rw [if_neg (show ¬(1 ≤ 0 ∧ 0 ≤ T) by omega), hsim.xSigmaRho 0 (Nat.zero_le _),
          hinv.xB_coeff_zero, coeff_X_mul_zero]
      · rw [if_pos (show 1 ≤ k + 1 ∧ k + 1 ≤ T by omega), if_neg Bool.false_ne_true, coeff_X_mul,
          Nat.add_sub_cancel]
        exact hsim.xSigmaRho k (by omega)
    · rw [fL, eL, hsim.degSigma]
    · rw [fLB, eLB, hsim.degSigmaRho]
    · rw [fρ, eρ, hsim.rho]
    · rw [fdρ, edρ, hsim.dRho]
theorem br1 [CharP F 2] (T:ℕ) (s:ℕ→F) (ab:(mq s (2*T)).L≤T) {aa:ℕ}
 (af:aa≤2*T):
 VW T s aa (loopUp 0 aa (bmStep T s) (bmInit s)) (mq s aa):=by
 induction aa with
 |zero=>
  refine
   {sigma:=fun i=>?_
    xSigmaRho:=fun i _=>?_
    degSigma:=rfl
    degSigmaRho:=rfl
    rho:=rfl
    dRho:=rfl
    dMu:=fun _=>?_}
  ·simp only [Ci,bmInit,mq,zF,update_apply,coeff_one]
  ·simp only [Ci,bmInit,mq,zF,update_apply,coeff_X]
   split_ifs<;>first|rfl|omega
  ·simp only [Ci,bmInit,mq,zF,br4]
 |succ aa ag=>
  rw [dE,zero_add,Oj]
  refine br2 (by omega) (ag (by omega)) (VX s aa) ?_
  rw [←Oj]
  exact (brY s af).trans ab
theorem br9 [CharP F 2] (T:ℕ) (s:ℕ→F) (aa:(mq s (2*T)).L≤T)
 (i:ℕ):errorLocator T s i=(mq s (2*T)).σ.coeff i:=
 (br1 T s aa le_rfl).sigma i
theorem br_ [CharP F 2] {α:F} (ai:α≠0) {T K:ℕ}
 (ah: ∀i j:ℕ,i<2*T+K→j<2*T+K→α^i=α^j→i=j)
 {c:Fin (2*T+K)→F} (ag:c∈ReedSolomon.xO α T (2*T+K))
 (e:Fin (2*T+K)→F) (aa:(dS e).card≤T) (i:ℕ):
 errorLocator T (syndromes α T K (ofWord (c+e))) i=(ez α e).coeff i:=by
 rw [V6 ag]
 obtain ⟨ab,af⟩:=br0 ai ah e aa
 rw [br9 T _ (af.trans aa),ab]
end RSDecode
end Gamgee
end
section
open Polynomial Finset Function
namespace Gamgee
namespace RSDecode
variable {F:Type*} [Field F] [DecidableEq F]
noncomputable def Cf (a:ℕ→F) (T:ℕ):F[X]:=
 ∑j∈range (T+1),C (a j)*X^j
theorem VY (a:ℕ→F) (T j:ℕ):
 (Cf a T).coeff j=if j≤T then a j else 0:=by
 have:Cf a T=yD a (T+1):=rfl
 rw [this,Ol]
 simp only [Nat.lt_succ_iff]
theorem brR {a:ℕ→F} {T:ℕ} {p:F[X]} (h: ∀i,a i=p.coeff i)
 (aa:p.natDegree≤T):Cf a T=p:=by
 ext j
 rw [VY]
 split_ifs with hj
 ·exact h j
 ·exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
theorem VZ (T:ℕ) (a:ℕ→F) (β:F):
 evalPolyAtPowers T a (fun t=>β^(t+1))=(Cf a T).eval β:=by
 rw [evalPolyAtPowers,V3,Cf,eval_finsetSum,Finset.sum_range_succ']
 simp only [eval_mul,eval_C,eval_pow,eval_X,pow_zero,mul_one]
 rw [add_comm]
 congr 1
 refine Finset.sum_congr rfl fun t _=>?_
 rw [Nat.add_sub_cancel_left,add_comm 1 t]
theorem aiF (α:F) (T K i:ℕ):
 evalAlphaPow α (2*T+K) K i=fun t=>((α^(2*T+i))⁻¹)^(t+1):=by
 funext t
 rw [evalAlphaPow,Nat.add_sub_cancel]
theorem bsa (α:F) (T K:ℕ) (aa:ℕ→F) {i:ℕ} (ab:i<K):
 errorPositions α T K aa i=decide ((Cf aa T).eval (α^(2*T+i))⁻¹ =0):=by
 rw [errorPositions,aiP,if_pos (by omega),aiF,VZ]
theorem aiK {α:F} (af:α≠0) {n:ℕ}
 (ag: ∀i j:ℕ,i<n→j<n→α^i=α^j→i=j) (e:Fin n→F) (p:Fin n):
 (ez α e).eval (α^(p:ℕ))⁻¹ =0↔p∈dS e:=by
 refine ⟨fun h=>?_,fun h=>Oo af e h⟩
 rw [ez,eval_prod,Finset.prod_eq_zero_iff] at h
 obtain ⟨l,ah,ab⟩:=h
 simp only [eval_sub,eval_one,eval_mul,eval_C,eval_X] at ab
 have aa:α^(l:ℕ)*(α^(p:ℕ))⁻¹ =1:=by linear_combination-ab
 rw [mul_inv_eq_one₀ (pow_ne_zero _ af)] at aa
 rwa [←Fin.ext (ag _ _ l.2 p.2 aa)]
theorem brU (K:ℕ) (a:ℕ→F) {i:ℕ} (hi:i<K):
 batchInverse K a i=(if a i=0 then 1 else a i)⁻¹ :=by
 set safe:ℕ→F:=fun i=>if a i=0 then 1 else a i with hsafe
 have hsafe0: ∀j,safe j≠0:=fun j=>by
  simp only [hsafe];split_ifs with h
  ·exact one_ne_zero
  ·exact h
 set pre:(ℕ→F)×F:=
  loopUp 0 K (fun i st=>(update st.1 i st.2,st.2*safe i)) ((fun _=>0),1) with hpre
 have hpre_spec:pre.2= ∏j∈range K,safe j∧ ∀k<K,pre.1 k= ∏j∈range k,safe j:=by
  refine Jo (fun t (st:(ℕ→F)×F)=>st.2= ∏j∈range t,safe j∧
   ∀k<t,st.1 k= ∏j∈range k,safe j) 0 K _ _ ⟨by simp,fun k hk=>absurd hk (by omega)⟩ ?_
  intro t st _ ⟨h2,h1⟩
  refine ⟨by simp only [zero_add];rw [h2,Finset.prod_range_succ],fun k hk=>?_⟩
  simp only [zero_add,update_apply]
  split_ifs with hkt
  ·rw [hkt,h2]
  ·exact h1 k (by omega)
 set invAll:=pre.2⁻¹with hinvAll
 set post:(ℕ→F)×F:=
  loopDown (K-1) K (fun i st=>(update st.1 i (pre.1 i*st.2*invAll),st.2*safe i))
   ((fun _=>0),1) with hpost
 have hpost_spec: ∀k<K,post.1 k=pre.1 k*(∏j∈Ico (k+1) K,safe j)*invAll:=by
  have:=aiL (fun t (st:(ℕ→F)×F)=>st.2= ∏j∈Ico (K-t) K,safe j∧
   ∀k,K-t≤k→k<K→st.1 k=pre.1 k*(∏j∈Ico (k+1) K,safe j)*invAll)
   (K-1) K (fun i st=>(update st.1 i (pre.1 i*st.2*invAll),st.2*safe i))
   ((fun _=>0),1) ⟨by simp,fun k hk hk'=>absurd hk' (by omega)⟩ ?_
  ·exact fun k hk=>this.2 k (by omega) hk
  intro t st ht ⟨h2,h1⟩
  refine ⟨?_,fun k hk hk'=>?_⟩
  ·simp only
   rw [h2,show K-(t+1)=K-1-t by omega,
    Finset.prod_eq_prod_Ico_succ_bot (show K-1-t<K by omega),
    show K-1-t+1=K-t by omega,mul_comm]
  ·simp only [update_apply]
   split_ifs with hkt
   ·rw [hkt,h2,show K-1-t+1=K-t by omega]
   ·exact h1 k (by omega) hk'
 have hfinal:batchInverse K a i=post.1 i:=rfl
 rw [hfinal,hpost_spec i hi,hpre_spec.2 i hi,hinvAll,hpre_spec.1]
 rw [←Finset.prod_range_mul_prod_Ico safe (show i≤K by omega),
  Finset.prod_eq_prod_Ico_succ_bot hi]
 have h1: ∏j∈range i,safe j≠0:=Finset.prod_ne_zero_iff.2 fun j _=>hsafe0 j
 have h2: ∏j∈Ico (i+1) K,safe j≠0:=Finset.prod_ne_zero_iff.2 fun j _=>hsafe0 j
 have h3:=hsafe0 i
 show _=(safe i)⁻¹
 field_simp
theorem aiR (T:ℕ) (ab aa:ℕ→F) (k:ℕ):
 zPoly T ab aa k=if k=0 then 1 else if k≤T then
  ab (k-1)+ ∑j∈range (k-1),aa (j+1)*ab (k-1-1-j)+aa k else 0:=by
 unfold zPoly
 refine Jo (fun t (z:ℕ→F)=> ∀k,z k=if k=0 then 1 else if k≤t then
  ab (k-1)+ ∑j∈range (k-1),aa (j+1)*ab (k-1-1-j)+aa k else 0)
  0 T _ _ (fun k=>?_) ?_ k
 ·simp only [update_apply]
  split_ifs<;>first|rfl|omega
 ·intro t z ht ag k
  simp only [aiO,update_idem,update_self,update_apply,zero_add]
  by_cases af:k=t+1
  ·subst af
   simp only [if_true,Nat.add_sub_cancel]
   rw [if_neg (by omega),if_pos (by omega)]
  ·rw [if_neg af,if_neg af,ag k]
   split_ifs<;>first|rfl|omega
theorem bsr (T:ℕ) (ab aa:ℕ→F):zPoly T ab aa 0=1:=by
 rw [aiR,if_pos rfl]
theorem bsq (T:ℕ) (ab aa:ℕ→F) {i:ℕ} (af:i<T):
 zPoly T ab aa (i+1)
  =ab i+ ∑j∈range i,aa (j+1)*ab (i-1-j)+aa (i+1):=by
 rw [aiR,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]
theorem brT (α:F) (T K:ℕ) (e:Fin (2*T+K)→F) (af:(dS e).card≤T)
 {aa:ℕ→F} (ab: ∀i,aa i=(ez α e).coeff i):
 Cf (zPoly T (syndromes α T K (ofWord e)) aa) T=ez α e+X*xN α e:=by
 ext k
 rw [VY,coeff_add]
 rcases k with _|i
 ·rw [if_pos (Nat.zero_le _),bsr,coeff_X_mul_zero,add_zero,On]
 ·rw [coeff_X_mul]
  split_ifs with hk
  ·rw [bsq _ _ _ (by omega),←V1 α T K e (by omega),
   Jm _ _ (by omega),conv,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
   Finset.sum_range_succ',ab,On,one_mul,Nat.sub_zero]
   have: ∀j∈range i,aa (j+1)*syndromes α T K (ofWord e) (i-1-j)
    =(ez α e).coeff (j+1)*syndromes α T K (ofWord e) (i-(j+1)):=by
    intro j _
    rw [ab,show i-1-j=i-(j+1) by omega]
   rw [Finset.sum_congr rfl this]
   ring
  ·rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Jn α e) (by omega)),
   V0 α e (by omega),add_zero]
theorem bsm (T:ℕ) (sigma:ℕ→F) (k:ℕ):
 sigmaOdd T sigma k=if Odd k∧k≤T then sigma k else 0:=by
 unfold sigmaOdd
 have:=Jo (fun t (so:ℕ→F)=> ∀k,so k=if Odd k∧k<2*t then sigma k
  else 0) 0 ((T+1)/2)
  (fun c so=>update so (2*c+1) (sigma (2*c+1))) (fun _=>0) (fun k=>by simp) ?_ k
 ·rw [this]
  have h:(Odd k∧k<2*((T+1)/2))↔(Odd k∧k≤T):=by
   rw [Nat.odd_iff];omega
  simp only [h]
 ·intro t so _ hso k
  simp only [zero_add,update_apply]
  split_ifs with h1 h2 h2
  ·rw [h1]
  ·exact absurd ⟨⟨t,by omega⟩,by omega⟩ h2
  ·rw [hso k,if_pos (by rw [Nat.odd_iff] at h2⊢;omega)]
  ·rw [hso k,if_neg (by rw [Nat.odd_iff] at h2⊢;omega)]
theorem brS [CharP F 2] (T:ℕ) {af:ℕ→F} {p:F[X]}
 (ah: ∀i,af i=p.coeff i) (ai:p.natDegree≤T):
 Cf (sigmaOdd T af) T=X*derivative p:=by
 ext k
 rw [VY,bsm]
 rcases k with _|k
 ·rw [coeff_X_mul_zero]
  simp
 ·rw [coeff_X_mul,coeff_derivative]
  have ag:((k:F)+1)=((k+1:ℕ):F):=by push_cast;ring
  rw [ag,CharTwo.natCast_eq_ite]
  by_cases ab:k+1≤T
  ·rw [if_pos ab]
   by_cases aa:Odd (k+1)
   ·rw [if_pos ⟨aa,ab⟩,if_neg (Nat.not_even_iff_odd.2 aa),mul_one,ah]
   ·rw [if_neg (fun h=>aa h.1),if_pos (Nat.not_odd_iff_even.1 aa),mul_zero]
  ·rw [if_neg ab,coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
theorem bsd {α:F} (aa:α≠0) {n:ℕ} (e:Fin n→F) {l:Fin n} (ab:l∈dS e):
 (ez α e+X*xN α e).eval (α^(l:ℕ))⁻¹ =e l*Cg α e l:=by
 rw [eval_add,eval_mul,eval_X,Oo aa e ab,aiI aa e ab,zero_add]
 have h:=mul_inv_cancel₀ (pow_ne_zero (l:ℕ) aa)
 linear_combination (e l*Cg α e l)*h
theorem bsc [CharP F 2] {α:F} (ab:α≠0) {n:ℕ} (e:Fin n→F) {l:Fin n}
 (aa:l∈dS e):
 (X*derivative (ez α e)).eval (α^(l:ℕ))⁻¹ =Cg α e l:=by
 rw [eval_mul,eval_X,ez,derivative_prod_finset,eval_finsetSum,Finset.sum_eq_single l]
 ·rw [eval_mul,aiH]
  simp only [derivative_sub,derivative_one,derivative_C_mul_X,zero_sub,eval_neg,eval_C]
  have h:=inv_mul_cancel₀ (pow_ne_zero (l:ℕ) ab)
  rw [CharTwo.neg_eq]
  linear_combination (Cg α e l)*h
 ·intro m _ af
  rw [eval_mul,aiG ab e aa af,zero_mul]
 ·exact fun h=>absurd aa h
end RSDecode
end Gamgee
end
section
open Polynomial Finset Function
namespace Gamgee
namespace RSDecode
variable {F:Type*} [Field F] [DecidableEq F]
theorem bsk (α:F) (T K:ℕ) (z aa:ℕ→F) {i:ℕ} (ag:i<K):
 (numDen α T K z aa).1 i=evalPolyAtPowers T z (evalAlphaPow α (2*T+K) K i)∧
  (numDen α T K z aa).2 i=evalPolyAtPowers T aa (evalAlphaPow α (2*T+K) K i):=by
 unfold numDen
 refine Jo (fun t (st:(ℕ→F)×(ℕ→F))=> ∀k<t,
  st.1 k=evalPolyAtPowers T z (evalAlphaPow α (2*T+K) K k)∧
  st.2 k=evalPolyAtPowers T aa (evalAlphaPow α (2*T+K) K k)) 0 K _ _
  (fun k af=>absurd af (by omega)) ?_ i ag
 intro t st _ ah k af
 simp only [zero_add,update_apply]
 by_cases ab:k=t
 ·subst ab;simp
 ·rw [if_neg ab,if_neg ab];exact ah k (by omega)
theorem br6 (α:F) (T K:ℕ) (af ab aa:ℕ→F) (ag:ℕ→Bool) {i:ℕ}
 (ah:i<K):
 correctErrors α T K af ab aa ag i=af (i+2*T)+
  (if ag i=true∧(numDen α T K (zPoly T ab aa) (sigmaOdd T aa)).2 i≠0 then
   (numDen α T K (zPoly T ab aa) (sigmaOdd T aa)).1 i*
    batchInverse K (numDen α T K (zPoly T ab aa) (sigmaOdd T aa)).2 i
  else 0):=by
 unfold correctErrors
 rw [aiP,if_pos (by omega)]
theorem br7 [CharP F 2] {α:F} (ab:α≠0) {T K:ℕ}
 (af: ∀i j:ℕ,i<2*T+K→j<2*T+K→α^i=α^j→i=j)
 {c:Fin (2*T+K)→F} (ai:c∈ReedSolomon.xO α T (2*T+K))
 (e:Fin (2*T+K)→F) (aA:hammingNorm e≤T) (i:Fin K):
 decode α T K (ofWord (c+e)) i=c ⟨2*T+i,by omega⟩:=by
 have ak:(dS e).card≤T:=aA
 set aa:=errorLocator T (syndromes α T K (ofWord (c+e))) with aB
 have aj: ∀j,aa j=(ez α e).coeff j:=br_ ab af ai e ak
 have al:(ez α e).natDegree≤T:=(Jn α e).trans ak
 set p:Fin (2*T+K):=⟨2*T+i,by omega⟩ with av
 set β:F:=(α^(2*T+(i:ℕ)))⁻¹with ax
 have ay:β=(α^(p:ℕ))⁻¹ :=rfl
 have ag:=bsk α T K (zPoly T (syndromes α T K (ofWord (c+e))) aa)
  (sigmaOdd T aa) i.2
 rw [aiF,VZ,VZ,V6 ai,
  brT α T K e ak aj,brS T aj al] at ag
 have aw:errorPositions α T K aa i=decide ((ez α e).eval β=0):=by
  rw [bsa α T K aa i.2,brR aj al]
 show correctErrors α T K (ofWord (c+e)) (syndromes α T K (ofWord (c+e))) aa
  (errorPositions α T K aa) i=_
 rw [br6 α T K _ _ _ _ i.2,V6 ai,aw,ag.1,ag.2,brU K _ i.2,ag.2]
 have an:ofWord (c+e) ((i:ℕ)+2*T)=c p+e p:=by
  simp only [ofWord,av,show (i:ℕ)+2*T=2*T+i by omega,dif_pos (show 2*T+(i:ℕ)<2*T+K by omega),Pi.add_apply]
 rw [an,←ax,ay]
 by_cases hpe:p∈dS e
 ·have ao:=bsc ab e hpe
  have au:=bsd ab e hpe
  have ah:=aiJ ab af e p
  rw [(aiK ab af e p).2 hpe,ao,au,if_neg ah,
   if_pos ⟨decide_eq_true rfl,ah⟩,mul_assoc,mul_inv_cancel₀ ah,mul_one,add_assoc,
   CharTwo.add_self_eq_zero,add_zero]
 ·have aq:e p=0:=by simpa [dS] using hpe
  have ar:(ez α e).eval (α^(p:ℕ))⁻¹ ≠0:=
   fun h=>hpe ((aiK ab af e p).1 h)
  rw [aq,add_zero,if_neg (fun h=>ar (of_decide_eq_true h.1)),add_zero]
theorem Oq [CharP F 2] {α:F} (aj:α≠0) {T K:ℕ}
 (ag: ∀i j:ℕ,i<2*T+K→j<2*T+K→α^i=α^j→i=j)
 (aa:Fin K→F) (r:Fin (2*T+K)→F)
 (ah:hammingDist (ReedSolomon.sysEnc α T K (2*T+K) aa) r≤T):
 rsDecode α T K (2*T+K) r=aa:=by
 funext i
 set c:=ReedSolomon.sysEnc α T K (2*T+K) aa with af
 have ab:c∈ReedSolomon.xO α T (2*T+K):=ReedSolomon.bsP α le_rfl aa
 have ai:r=c+(r-c):=by funext j;simp
 have ak:hammingNorm (r-c)≤T:=by
  rw [←neg_add_eq_sub,←hammingDist_eq_hammingNorm];exact ah
 rw [rsDecode,ai,br7 aj ag ab (r-c) ak i,af]
 exact ReedSolomon.bsQ α le_rfl aa i
end RSDecode
end Gamgee
end
section
open Matrix
namespace Gamgee
namespace Concrete
open Gamgee.Decoding Gamgee.ReedMuller Gamgee.ReedSolomon
section
variable {P:Type*} [Fintype P] {S:Type*} [Field S] [Fintype S] [DecidableEq S]
omit [Fintype S] in
theorem as_ {C:Set (P→ZMod 2)} (e:S≃C) (α:S) (δ k n:ℕ)
 (aa:Fin k→S) (w:Fin n→C):
 (Ng (concatEnc e α δ k n) aa w).card
  =hammingDist (sysEnc α δ k n aa) fun i=>e.symm (w i):=by
 classical
 unfold Ng hammingDist concatEnc
 congr 1
 ext i
 simp only [Finset.mem_filter,Finset.mem_univ,true_and,ne_eq]
 rw [eq_comm (a:=sysEnc α δ k n aa i),Equiv.symm_apply_eq]
omit [Fintype S] in
theorem atb [CharP S 2] {C:Set (P→ZMod 2)} (e:S≃C) {α:S} {δ k n:ℕ}
 (ag:α≠0) (ab: ∀i j:ℕ,i<n→j<n→α^i=α^j→i=j)
 (af:n=2*δ+k):
 Uo δ (concatEnc e α δ k n) (concatOuterDec e α δ k n):=by
 subst af
 intro ah w aa
 rw [as_] at aa
 exact RSDecode.Oq ag ab ah _ aa
variable {m mult:ℕ}
theorem abg [CharP S 2] {ι ρ γ:Type*} [Fintype ι]
 (e:S≃ReedMuller.code m mult) {α:S} {δ k n:ℕ}
 (aj:α≠0) (ah: ∀i j:ℕ,i<n→j<n→α^i=α^j→i=j)
 (ai:n=2*δ+k)
 (M:Matrix ι ι (ZMod 2)) (X Y:ρ→ι→ZMod 2) (aa ab:γ→ι→ZMod 2)
 (L:Fin n×Pos m mult→ρ×γ) (af:Fin k→S)
 (ag:decode hadamardDecode (concatOuterDec e α δ k n)
  (fun b t=>decInputAt M X Y aa ab L
   (fun q=>(concatEnc e α δ k n af q.1:Pos m mult→ZMod 2) q.2) (b,t))≠af):
 δ<(badBlocks (ReedMuller.code m mult)
  (fun b t=>Eh X Y aa ab (L (b,t)).1 (L (b,t)).2)).card:=
 bwG bsz (atb e aj ah ai) M X Y aa ab L af
  ag
end
theorem RB:Fintype.card GF256=256:=by
 rw [←Nat.card_eq_fintype_card,GaloisField.card 2 8 (by norm_num)]
 norm_num
theorem Af {α:GF256} (ab:orderOf α=255):α≠0:=by
 intro h
 have aa:=pow_orderOf_eq_one α
 rw [ab,h] at aa
 norm_num at aa
theorem Ag {α:GF256} (aa:orderOf α=255) (n:ℕ) (ag:n≤255):
 ∀i j:ℕ,i<n→j<n→α^i=α^j→i=j:=by
 intro i j ab af h
 exact pow_injOn_Iio_orderOf (by rw [Set.mem_Iio,aa];omega)
  (by rw [Set.mem_Iio,aa];omega) h
theorem ata {ι ρ γ:Type*} [Fintype ι] (mult n1:ℕ)
 (ak:16≤n1) (ah:n1≤255) (aj:n1=2*((n1-16)/2)+16) (α:GF256)
 (ag:orderOf α=255)
 (e:GF256≃ReedMuller.code 7 mult) (M:Matrix ι ι (ZMod 2)) (X Y:ρ→ι→ZMod 2) (aa ab:γ→ι→ZMod 2)
 (L:Fin n1×Pos 7 mult→ρ×γ) (af:Fin 16→GF256)
 (ai:decode hadamardDecode (concatOuterDec e α ((n1-16)/2) 16 n1)
  (fun b t=>decInputAt M X Y aa ab L
   (fun q=>(concatEnc e α ((n1-16)/2) 16 n1 af q.1:Pos 7 mult→ZMod 2) q.2)
   (b,t))≠af):
 (n1-16)/2<(badBlocks (ReedMuller.code 7 mult)
  (fun b t=>Eh X Y aa ab (L (b,t)).1 (L (b,t)).2)).card:=
 abg e (Af ag)
  (Ag ag n1 ah) aj M X Y aa ab L af ai
end Concrete
end Gamgee
end
section
open Matrix Finset
open scoped ENNReal
namespace Gamgee.HQCRelation
section
set_option linter.unusedSectionVars false
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
theorem ahI:wt (0:ι→ZMod 2)=0:=by
 simp [wt]
theorem ahG (v:ι→ZMod 2):bitSum v=(wt v:ZMod 2):=by
 unfold bitSum wt
 rw [←Finset.sum_filter_ne_zero]
 have aa: ∀k∈univ.filter (fun k=>v k≠0),v k=1:=by
  intro k ab
  have af:v k≠0:=(Finset.mem_filter.mp ab).2
  generalize v k=b at af⊢
  revert b;decide
 rw [Finset.sum_congr rfl aa,Finset.sum_const,nsmul_eq_mul,mul_one]
theorem bp4 [Nonempty ι] (b:ZMod 2):
 2*(univ.filter fun s:ι→ZMod 2=>bitSum s=b).card=Fintype.card (ι→ZMod 2):=by
 obtain ⟨aj⟩:= ‹Nonempty ι›
 set e:ι→ZMod 2:=Pi.single aj 1
 have aa: ∀s:ι→ZMod 2,bitSum (s+e)=bitSum s+1:=by
  intro s
  simp [bitSum,Finset.sum_add_distrib,e]
 have ag: ∀s:ι→ZMod 2,(¬bitSum s=b)↔bitSum s=b+1:=by
  intro s
  generalize bitSum s=c
  revert b c;decide
 have ai:(univ.filter fun s:ι→ZMod 2=>bitSum s=b+1).card=
  (univ.filter fun s:ι→ZMod 2=>bitSum s=b).card:=by
  refine Finset.card_bij (fun s _=>s+e) ?_ ?_ ?_
  ·intro s ab
   simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ab⊢
   rw [aa,ab]
   generalize b=c
   revert c;decide
  ·intro s _ t _ ah
   simpa using ah
  ·intro t ht
   refine ⟨t+e,?_,?_⟩
   ·simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ht⊢
    rw [aa,ht]
   ·funext k
    simp only [Pi.add_apply]
    rw [add_assoc]
    have:e k+e k=0:=by
     generalize e k=c
     revert c;decide
    rw [this,add_zero]
 have af:=Finset.card_filter_add_card_filter_not
  (s:=(univ:Finset (ι→ZMod 2))) (fun s=>bitSum s=b)
 simp only [ag] at af
 rw [ai,Finset.card_univ] at af
 omega
theorem bp1 {a b : ℕ} (aa : a ≠ 0) (ag : b ≠ 0) {A B : ℝ≥0∞}
    (h : (a : ℝ≥0∞) * A = b * B) : (b : ℝ≥0∞)⁻¹ * A = (a : ℝ≥0∞)⁻¹ * B := by
  have ab : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast aa
  have ah : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast ag
  have af : (a : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top a
  have ai : (b : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top b
  calc (b : ℝ≥0∞)⁻¹ * A = (b : ℝ≥0∞)⁻¹ * (a : ℝ≥0∞)⁻¹ * (a * A) := by
        rw [mul_assoc, ← mul_assoc (a : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel ab af, one_mul]
    _ = (b : ℝ≥0∞)⁻¹ * (a : ℝ≥0∞)⁻¹ * (b * B) := by rw [h]
    _ = (a : ℝ≥0∞)⁻¹ * B := by
        rw [mul_comm (b : ℝ≥0∞)⁻¹, mul_assoc, ← mul_assoc (b : ℝ≥0∞)⁻¹,
          ENNReal.inv_mul_cancel ah ai, one_mul]
theorem unif_apply {T : Type*} [Fintype T] [Nonempty T] (t : T) :
    unif T t = (Fintype.card T : ℝ≥0∞)⁻¹ := rfl
theorem bpW [Nonempty ι] (b : ZMod 2) :
    (Fintype.card (ι → ZMod 2) : ℝ≥0∞)⁻¹ *
      ∑ s : ι → ZMod 2, (if bitSum s = b then 1 else 0) = 1 / 2 := by
  have aa := bp4 (ι := ι) b
  set N := (univ.filter fun s : ι → ZMod 2 => bitSum s = b).card
  have ah : ∑ s : ι → ZMod 2, (if bitSum s = b then (1 : ℝ≥0∞) else 0) = N := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [ah, ← aa]
  have af : N ≠ 0 := by
    intro ab; rw [ab] at aa; exact Fintype.card_ne_zero aa.symm
  have ag : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast af
  push_cast
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
    ENNReal.inv_mul_cancel ag (ENNReal.natCast_ne_top N), mul_one, one_div]
end
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {ρ:Type*} [Fintype ρ] [DecidableEq ρ]
noncomputable def I6 (w : ℕ) (M : Matrix ι ι (ZMod 2))
    (B : Matrix ι ι (ZMod 2) → (ι → ZMod 2) → PMF (Cand ι)) : ℝ≥0∞ :=
  (Fintype.card (Secret ι w) : ℝ≥0∞)⁻¹ * ∑ z : Secret ι w,
    (B M (z.1.1 + z.2.1 ᵥ* M)).toOuterMeasure {c | IsSolution w M (z.1.1 + z.2.1 ᵥ* M) c}
theorem bp2 (w : ℕ) [Nonempty (WVec ι w)] (M : Matrix ι ι (ZMod 2)) (aa : ρ)
    (A : Matrix ι ι (ZMod 2) → (ρ → ι → ZMod 2) → PMF (ρ → Cand ι)) :
    keyWin w M A ≤ I6 w M (plant w aa A) := by
  set R := {i // i ≠ aa} → Secret ι w
  let e := Equiv.piSplitAt aa (fun _ : ρ => Secret ι w)
  have ai : Fintype.card (ρ → Secret ι w) = Fintype.card (Secret ι w) * Fintype.card R := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have aj : ∀ ab : ρ → Secret ι w,
      plantedPk M aa (pk M ab aa) (fun j => ab j) = pk M ab := by
    intro ab
    funext i
    by_cases af : i = aa
    · subst af; simp [plantedPk]
    · simp [plantedPk, af, pk, Gamgee.S]
  have al : I6 w M (plant w aa A) =
      (Fintype.card (Secret ι w) : ℝ≥0∞)⁻¹ * ∑ z : Secret ι w,
        ((Fintype.card R : ℝ≥0∞)⁻¹ * ∑ ag : R,
          (A M (plantedPk M aa (z.1.1 + z.2.1 ᵥ* M) ag)).toOuterMeasure
            {c | IsSolution w M (z.1.1 + z.2.1 ᵥ* M) (c aa)}) := by
    unfold I6 plant
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ag _ => ?_
    rw [unif_apply, PMF.toOuterMeasure_map_apply]
    rfl
  rw [al, Finset.mul_sum]
  simp_rw [← mul_assoc, Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← e.sum_comp]
  unfold keyWin
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ab _ => ?_
  have an : (e ab).1.1.1 + (e ab).1.2.1 ᵥ* M = pk M ab aa := rfl
  rw [an]
  have ak : (e ab).2 = fun j : {j // j ≠ aa} => ab j := rfl
  rw [ak, aj, ← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
    (Or.inl (ENNReal.natCast_ne_top _)), ← Nat.cast_mul, ← ai]
  gcongr
  intro ah
  exact ah aa
variable {n:ℕ} [NeZero n]
theorem bp3 (x y h:ZMod n→ZMod 2):
 x+y ᵥ*HQC.circulant h=HQC.s x y h:=by
 have aa: ∀f:ZMod n→ZMod 2,HQC.rot (-0) f=f:=fun f=>funext fun l=>by
  simp [HQC.rot]
 have:=HQC.aov x y h
 simp only [Gamgee.S,HQC.Instance.X,HQC.Instance.Y,HQC.Instance.M,aa] at this
 exact this
theorem bp0 (w : ℕ)
    (B : Matrix (ZMod n) (ZMod n) (ZMod 2) → (ZMod n → ZMod 2) → PMF (Cand (ZMod n))) :
    hqcWin w (fun h t => B (HQC.circulant h) t) =
      (Fintype.card (ZMod n → ZMod 2) : ℝ≥0∞)⁻¹ * ∑ h : ZMod n → ZMod 2,
        I6 w (HQC.circulant h) B := by
  unfold hqcWin I6
  simp only [IsSolution, bp3]
theorem bM5 (w : ℕ) [Nonempty (WVec (ZMod n) w)] (aa : ρ)
    (A : Matrix (ZMod n) (ZMod n) (ZMod 2) → (ρ → ZMod n → ZMod 2) → PMF (ρ → Cand (ZMod n))) :
    (Fintype.card (ZMod n → ZMod 2) : ℝ≥0∞)⁻¹ * ∑ h : ZMod n → ZMod 2,
        keyWin w (HQC.circulant h) A ≤
      hqcWin w (fun h t => plant w aa A (HQC.circulant h) t) := by
  rw [bp0]
  gcongr with h
  exact bp2 w _ aa A
end
section
variable {n:ℕ} [NeZero n]
theorem bpX (f g:ZMod n→ZMod 2):
 bitSum (HQC.cmul f g)=bitSum f*bitSum g:=by
 unfold bitSum HQC.cmul
 rw [Finset.sum_comm,Finset.sum_mul]
 refine Finset.sum_congr rfl fun k _=>?_
 rw [←Finset.mul_sum]
 congr 1
 exact Equiv.sum_comp (Equiv.subRight k) g
theorem bpY (x y h:ZMod n→ZMod 2):
 bitSum (HQC.s x y h)=bitSum x+bitSum h*bitSum y:=by
 unfold HQC.s
 rw [←bpX]
 simp [bitSum,Finset.sum_add_distrib]
theorem bpZ {w:ℕ} (x y h:ZMod n→ZMod 2) (aa:wt x=w) (ab:wt y=w):
 bitSum (HQC.s x y h)=(w:ZMod 2)*(1+bitSum h):=by
 rw [bpY,ahG x,ahG y,aa,ab]
 ring
theorem bM3 (w : ℕ) (aa : w ≤ n) :
    cycReal (n := n) w (parityTest w) = 1 ∧ cycIdeal (n := n) (parityTest w) = 1 / 2 := by
  have : Nonempty (WVec (ZMod n) w) := wvec_nonempty (by simpa [ZMod.card] using aa)
  constructor
  · have : ∀ (h : ZMod n → ZMod 2) (z : Secret (ZMod n) w),
        parityTest w h (HQC.s z.1.1 z.2.1 h) = 1 := by
      intro h z
      simp [parityTest, bpZ _ _ h z.1.2 z.2.2]
    simp only [cycReal, this, avg_const]
  · unfold cycIdeal parityTest
    simp only [bpW, avg_const]
end
section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
theorem ahH (x y : ι → ZMod 2) (ai : y ≠ 0) (f : (ι → ZMod 2) → ℝ≥0∞) :
    (Fintype.card (Matrix ι ι (ZMod 2)) : ℝ≥0∞)⁻¹ *
        ∑ M : Matrix ι ι (ZMod 2), f (x + y ᵥ* M) =
      (Fintype.card (ι → ZMod 2) : ℝ≥0∞)⁻¹ * ∑ t : ι → ZMod 2, f t := by
  obtain ⟨k, af⟩ : ∃ k, y k ≠ 0 := by
    by_contra aa
    push Not at aa
    exact ai (funext aa)
  have ag : y k = 1 := by
    generalize y k = b at af ⊢
    revert b; decide
  let D : (ι → ZMod 2) → Matrix ι ι (ZMod 2) := fun d => Matrix.of fun i j => if i = k then d j else 0
  have ab : ∀ d, y ᵥ* D d = d := by
    intro d
    funext j
    simp [D, vecMul, dotProduct, ag]
  have ah : ∀ d, ∑ M : Matrix ι ι (ZMod 2), f (x + y ᵥ* M) =
      ∑ M : Matrix ι ι (ZMod 2), f (x + y ᵥ* M + d) := by
    intro d
    rw [← Equiv.sum_comp (Equiv.addRight (D d))]
    refine Finset.sum_congr rfl fun M _ => ?_
    simp [Matrix.vecMul_add, ab, add_assoc]
  have aj : (Fintype.card (ι → ZMod 2) : ℝ≥0∞) * ∑ M : Matrix ι ι (ZMod 2), f (x + y ᵥ* M) =
      (Fintype.card (Matrix ι ι (ZMod 2)) : ℝ≥0∞) * ∑ t : ι → ZMod 2, f t := by
    calc (Fintype.card (ι → ZMod 2) : ℝ≥0∞) * ∑ M : Matrix ι ι (ZMod 2), f (x + y ᵥ* M)
        = ∑ _d : ι → ZMod 2, ∑ M : Matrix ι ι (ZMod 2), f (x + y ᵥ* M) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ d : ι → ZMod 2, ∑ M : Matrix ι ι (ZMod 2), f (x + y ᵥ* M + d) :=
          Finset.sum_congr rfl fun d _ => ah d
      _ = ∑ M : Matrix ι ι (ZMod 2), ∑ d : ι → ZMod 2, f (x + y ᵥ* M + d) := Finset.sum_comm
      _ = ∑ _M : Matrix ι ι (ZMod 2), ∑ t : ι → ZMod 2, f t := by
          refine Finset.sum_congr rfl fun M _ => ?_
          exact Equiv.sum_comp (Equiv.addLeft (x + y ᵥ* M)) f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact bp1 Fintype.card_ne_zero Fintype.card_ne_zero aj
theorem bM4 (w : ℕ) (ah : 1 ≤ w) (ab : w ≤ Fintype.card ι)
    (T : (ι → ZMod 2) → ℝ≥0∞) :
    gamReal w T = gamIdeal T := by
  have : Nonempty (WVec ι w) := wvec_nonempty ab
  have step : gamReal w T = (Fintype.card (Secret ι w) : ℝ≥0∞)⁻¹ * ∑ z : Secret ι w,
      ((Fintype.card (Matrix ι ι (ZMod 2)) : ℝ≥0∞)⁻¹ *
        ∑ M : Matrix ι ι (ZMod 2), T (z.1.1 + z.2.1 ᵥ* M)) := by
    unfold gamReal
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun M _ => ?_
    ring
  have ag : ∀ z : Secret ι w,
      (Fintype.card (Matrix ι ι (ZMod 2)) : ℝ≥0∞)⁻¹ *
          ∑ M : Matrix ι ι (ZMod 2), T (z.1.1 + z.2.1 ᵥ* M) =
        (Fintype.card (ι → ZMod 2) : ℝ≥0∞)⁻¹ * ∑ t : ι → ZMod 2, T t := by
    intro z
    have af : z.2.1 ≠ 0 := by
      intro aa
      have := z.2.2
      rw [aa, ahI] at this
      omega
    exact ahH _ _ af T
  rw [step, Finset.sum_congr rfl fun z _ => ag z, avg_const]
  unfold gamIdeal
  rw [avg_const]
end
end Gamgee.HQCRelation
end
section
open Finset Matrix
namespace Gamgee.DFR
open Gamgee.Decoding Gamgee.ReedMuller
theorem prob_eq_card {α:Type*} [Fintype α] (E:α→Prop) [DecidablePred E]:
 prob E=(Finset.univ.filter E).card/Fintype.card α:=by
 unfold prob avg
 congr 1
 rw [Finset.natCast_card_filter]
 refine Finset.sum_congr rfl fun x _=>?_
 by_cases h:E x<;>simp [h]
variable (P:Params)
variable {P}
def BR (K:Fin P.a→RawRow P) (β:Blk P):Prop:=
 innerBad (code 7 P.mult) (noise K β)
theorem Uf {n:ℕ} (s t:Finset (Fin n)):ind s⬝ᵥ ind t=((s∩t).card:ZMod 2):=by
  classical
  calc ind s⬝ᵥ ind t= ∑x,if x∈s∩t then (1:ZMod 2) else 0:=by
        refine Finset.sum_congr rfl fun x _=>?_
        by_cases aa:x∈s<;>by_cases ht:x∈t<;>simp [ind,aa,ht]
    _=((s∩t).card:ZMod 2):=by
        rw [Finset.sum_ite_mem,Finset.univ_inter];simp
theorem zv {α:Type*} [Fintype α] {E F:α→Prop} (h: ∀x,E x→F x):
 prob E≤prob F:=by
 classical
 unfold prob avg
 apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
 refine Finset.sum_le_sum fun x _=>?_
 by_cases aa:E x
 ·simp [aa,h x aa]
 ·simp only [aa,ite_false];split_ifs<;>norm_num
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
variable (P:Params)
noncomputable def ux (d:Idx) (K:Key P):ℝ:=prob fun β:Blk P=>reach P d K.raw β
noncomputable def AA (K:Key P):ℝ:=prob fun β:Blk P=>BR K.raw β
variable {P}
variable (P)
variable {P}
variable (P)
def wG (d:Idx) {m:ℕ} (S:Fin m→Blk P):ℕ:=univ.sup fun x=>deg (cnt P d S x)
def IC (d:Idx) {m:ℕ} (S:Fin m→Blk P) (ab:ℤ) (T:ℕ) (aa:ℤ) (D:ℕ):Prop:=
 ab<Tmax P d S∧Tmax P d S≤T∧aa<wG P d S∧wG P d S≤D
def cQ (d:Idx) (m:ℕ):Finset (Fin P.c→ℕ):=
 Fintype.piFinset fun j=>if j∈active P d then range (m+1) else {0}
open Classical in
noncomputable def da (d:Idx) (m:ℕ) (q t:ℝ) (T D:ℕ) (c:Fin P.c→ℕ):ℝ:=
 ((cQ P d m).filter fun aa=>(∀j,aa j≤c j)∧deg aa≤D).fold max 1 (fpos P d q t T)
noncomputable def dA:ℝ:=P.wr/P.n
noncomputable def dd (d:Idx) (m:ℕ) (c:Fin P.c→ℕ):ℝ:=
 ∏j∈active P d,(m.choose (c j):ℝ)*dA P^c j*(1-dA P)^(m-c j)
noncomputable def ed (d:Idx) (m:ℕ) (j:Fin P.c) (c:Fin P.c→ℕ):ℝ:=
 dd P d m c*((m:ℝ)-c j)/(m*(1-dA P))
noncomputable def dK (d:Idx) (m:ℕ) (j:Fin P.c) (c:Fin P.c→ℕ):ℝ:=
 dd P d m c*(c j:ℝ)/(m*dA P)
open Classical in
noncomputable def xE (d:Idx) (m:ℕ) (q t:ℝ) (ab:ℤ) (T:ℕ) (aa:ℤ) (D:ℕ):ℝ:=
 let g:=da P d m q t T D
 let n:=P.n
 let wr:=P.wr
 if ab<0 then
  let Z:= ∑c∈cQ P d m,dd P d m c*g c
  Z^(2*n)*
   (if 0≤aa then
    2*n*(∑c∈cQ P d m,if aa<(deg c:ℤ) then dd P d m c*g c else 0)/Z
   else 1)
 else
  ∑j∈active P d,
   let C:= ∑c∈cQ P d m,ed P d m j c*g c
   let A:= ∑c∈cQ P d m,if deg c=1 then dK P d m j c*g c else 0
   let B:= ∑c∈cQ P d m,if 1<deg c then dK P d m j c*g c else 0
   let u:=max 1 (((ab:ℝ)+1)*A/((2*wr-ab-1:ℝ)*B))
   let Z:=A+B*u
   (m:ℝ)*(C^(2*n-2*wr)*Z^(2*wr)/u^(ab.toNat+1)*
    (if 0≤aa then
     (2*n-2*wr:ℝ)*
      (∑c∈cQ P d m,if aa<(deg c:ℤ) then ed P d m j c*g c else 0)/C+
      2*wr*u*
       (∑c∈cQ P d m,if aa<(deg c:ℤ) then dK P d m j c*g c else 0)/Z
    else 1))
def MY (s:ℕ):List ℕ:=([7,12,18,27].map (min s)++[s]).dedup
def M3 (s aa:ℕ):List ℕ:=
 if s=1 then [0] else ([22,42,72,132].map (min (2*aa))++[2*aa]).dedup
def BS (l:List ℕ):List (ℤ×ℕ):=List.zip ((-1:ℤ)::l.map (fun x=>(x:ℤ))) l
def uX (d:Idx) (m:ℕ):List ((ℤ×ℕ)×(ℤ×ℕ)):=
 List.product (BS (M3 (m*(active P d).card) P.wr))
  (BS (MY (m*(active P d).card)))
noncomputable def vx (d:Idx) (m:ℕ) (q t:ℝ) (ab:ℤ) (T:ℕ) (aa:ℤ) (D:ℕ):
 ℝ:=
 base (Wd P d) q P.wr t T^m*xE P d m q t ab T aa D
noncomputable def DH (d:Idx) (m:ℕ) (q:ℝ) (aa:ℕ→ℕ→ℝ):ℝ:=
 Hd P d q m*
  ((uX P d m).map fun σ=>vx P d m q (aa σ.1.2 σ.2.2) σ.1.1 σ.1.2 σ.2.1 σ.2.2).sum
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
variable (P:Params)
def atY:Prop:=
 ∀(K:Fin P.a→RawRow P) (β:Blk P),BR K β→ ∃d:Idx,reach P d K β
def MS (delta:ℕ):Prop:=
 prob (BAD (P:=P) delta)≤(P.n1.choose (delta+1):ℝ)*avg fun K:Key P=>AA P K^(delta+1)
def MQ (m:ℕ):Prop:=
 avg (fun K:Key P=>AA P K^m)≤(∑d:Idx,(avg fun K:Key P=>ux P d K^m)^((m:ℝ)⁻¹))^m
def TY (m:ℕ):Prop:=
 ∀d:Idx,avg (fun K:Key P=>ux P d K^m)=Ajoint P m d
def MR (q:ℝ) (m:ℕ):Prop:=
 ∀(d:Idx) (T D:ℕ) (t:ℝ),1<t→ ∀S:Fin m→Blk P,wG P d S≤D→
  base (Wd P d) q P.wr t T^m* ∏x:PosX P,fpos P d q t T (cnt P d S x)≤
   base (Wd P d) q P.wr t T^m* ∏x:PosX P,da P d m q t T D (cnt P d S x)
def Lc (q:ℝ):Prop:=
 ∀(d:Idx) (T:ℕ) (t:ℝ),1<t→0≤base (Wd P d) q P.wr t T
def FI (m:ℕ):Prop:=
 ∀(d:Idx) (S:Fin m→Blk P),∃σ∈uX P d m,IC P d S σ.1.1 σ.1.2 σ.2.1 σ.2.2
open Classical in
def Ix (q:ℝ) (m:ℕ):Prop:=
 ∀(d:Idx) (σ:(ℤ×ℕ)×(ℤ×ℕ)),σ∈uX P d m→ ∀t:ℝ,1<t→
  avg (fun S:Fin m→Blk P=>
   if IC P d S σ.1.1 σ.1.2 σ.2.1 σ.2.2 then
    ∏x:PosX P,da P d m q t σ.1.2 σ.2.2 (cnt P d S x)
   else 0)≤
   xE P d m q t σ.1.1 σ.1.2 σ.2.1 σ.2.2
def Iw (q:ℝ) (m:ℕ) (Rtot:ℝ):Prop:=
 ∃r:Idx→ℝ,∑d,r d≤Rtot∧ ∀d,0≤r d∧
  ∃aa:ℕ→ℕ→ℝ,(∀T D,1<aa T D)∧min 1 (DH P d m q aa)≤r d^m
noncomputable def ix {W:ℕ} (π:Fin W→ℝ) (k:ℕ):ℝ:=
 ∑e:Fin W→Bool,if (univ.filter fun i=>e i=true).card=k then
  ∏i,(if e i then π i else 1-π i) else 0
def bj2 (W:ℕ):Prop:=
 Even W→0<W→ ∀(π:Fin W→ℝ) (aa ab:ℝ) (F:Finset (Fin W)),0≤aa→aa≤1/4→
  0≤ab→ab≤1/4→(∀i,0≤π i∧π i≤1)→
  (∀i∈F,ab≤π i*(1-π i))→(∀i∉F,aa≤π i*(1-π i))→ ∀k,
   ix π k≤Mpk W aa^(1-(F.card:ℝ)/W)*Mpk W ab^((F.card:ℝ)/W)
section
variable {α:Type*} [Fintype α]
theorem avg_mono {f g:α→ℝ} (h: ∀x,f x≤g x):avg f≤avg g:=
 div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _=>h x) (Nat.cast_nonneg _)
theorem avg_nonneg {f:α→ℝ} (h: ∀x,0≤f x):0≤avg f:=
 div_nonneg (Finset.sum_nonneg fun x _=>h x) (Nat.cast_nonneg _)
theorem avg_const_mul (c:ℝ) (f:α→ℝ):avg (fun x=>c*f x)=c*avg f:=by
 unfold avg;rw [←Finset.mul_sum,mul_div_assoc]
theorem bkd {β:Type*} (l:List β) (F:β→α→ℝ):
 avg (fun x=>(l.map fun b=>F b x).sum)=(l.map fun b=>avg (F b)).sum:=by
 induction l with
 |nil=>simp [avg]
 |cons b l aa=>
  simp only [List.map_cons,List.sum_cons]
  rw [←aa];unfold avg;rw [Finset.sum_add_distrib,add_div]
theorem xF (E:α→Prop):0≤prob E:=by
 classical
 exact avg_nonneg fun x=>by split_ifs<;>norm_num
theorem ID (E:α→Prop):prob E≤1:=by
 classical
 unfold prob avg
 apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
 calc (∑x,if E x then (1:ℝ) else 0)≤ ∑_x:α,(1:ℝ):=
  Finset.sum_le_sum fun x _=>by split_ifs<;>norm_num
  _=Fintype.card α:=by simp
end
theorem aeM (d:Idx) (m:ℕ) (q t:ℝ) (T D:ℕ) (c:Fin P.c→ℕ):
 1≤da P d m q t T D c:=by
 unfold da
 exact Finset.le_fold_max _|>.mpr (Or.inl le_rfl)
theorem TW (n w u:ℕ) (q:ℝ):0≤H n w u q:=by
 unfold H
 exact Finset.le_fold_max _|>.mpr (Or.inl le_rfl)
theorem aep (d:Idx) (q:ℝ) (m:ℕ):0≤Hd P d q m:=
 Finset.prod_nonneg fun _ _=>pow_nonneg (TW _ _ _ _) _
theorem abh {q:ℝ} {m:ℕ}
 (ao:FI P m) (an:ConditionalTilt P q m) (ar:MR P q m)
 (ah:Lc P q) (au:Ix P q m) (d:Idx) (aa:ℕ→ℕ→ℝ)
 (ab: ∀T D,1<aa T D):
 AjointB P q m d≤
  ((uX P d m).map fun σ=>vx P d m q (aa σ.1.2 σ.2.2) σ.1.1 σ.1.2 σ.2.1 σ.2.2).sum:=by
 classical
 set F:(ℤ×ℕ)×(ℤ×ℕ)→(Fin m→Blk P)→ℝ:=fun σ S=>
  base (Wd P d) q P.wr (aa σ.1.2 σ.2.2) σ.1.2^m*
   (if IC P d S σ.1.1 σ.1.2 σ.2.1 σ.2.2 then
    ∏x:PosX P,da P d m q (aa σ.1.2 σ.2.2) σ.1.2 σ.2.2 (cnt P d S x) else 0) with ai
 have aq: ∀σ S,0≤F σ S:=fun σ S=>by
  refine mul_nonneg (pow_nonneg (ah _ _ _ (ab _ _)) _) ?_
  split_ifs
  ·exact Finset.prod_nonneg fun x _=>le_trans zero_le_one (aeM _ _ _ _ _ _ _ _)
  ·exact le_rfl
 have av: ∀S,condB P q d S≤((uX P d m).map fun σ=>F σ S).sum:=by
  intro S
  obtain ⟨σ,ag,af⟩:=ao d S
  have aj:=an d σ.1.2 (aa σ.1.2 σ.2.2) (ab _ _) S af.2.1
  have ak:=ar d σ.1.2 σ.2.2 (aa σ.1.2 σ.2.2) (ab _ _) S af.2.2.2
  have al:F σ S≤((uX P d m).map fun σ=>F σ S).sum:=
   List.single_le_sum (fun x aw=>by
    obtain ⟨ax,_,rfl⟩:=List.mem_map.mp aw;exact aq _ _) _
    (List.mem_map.mpr ⟨σ,ag,rfl⟩)
  calc condB P q d S≤_:=aj.trans ak
   _=F σ S:=by rw [ai];simp only [af,ite_true]
   _≤_:=al
 calc AjointB P q m d≤avg fun S=>((uX P d m).map fun σ=>F σ S).sum:=avg_mono av
  _=((uX P d m).map fun σ=>avg (F σ)).sum:=bkd _ _
  _≤_:=by
   apply List.sum_le_sum
   intro σ ag
   simp only [ai]
   rw [avg_const_mul]
   unfold vx
   exact mul_le_mul_of_nonneg_left (au d σ ag _ (ab _ _))
    (pow_nonneg (ah _ _ _ (ab _ _)) _)
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller Gamgee.Decoding
section
variable {α β:Type*} [Fintype α] [Fintype β]
theorem avg_prod (f:α×β→ℝ):avg f=avg fun a=>avg fun b=>f (a,b):=by
 unfold avg
 rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,Finset.sum_div,Finset.sum_div]
 refine Finset.sum_congr rfl fun a _=>?_
 rw [div_div,mul_comm]
theorem FL {N:ℕ} (g:Fin N→α→ℝ):
 avg (fun R:Fin N→α=> ∏i,g i (R i))= ∏i,avg (g i):=by
 classical
 unfold avg
 rw [Finset.prod_div_distrib,Fintype.card_pi,Nat.cast_prod]
 congr 1
 rw [Finset.prod_univ_sum]
 simp
theorem avg_finset_sum {γ:Type*} (s:Finset γ) (F:γ→α→ℝ):
 avg (fun x=> ∑c∈s,F c x)= ∑c∈s,avg (F c):=by
 unfold avg
 rw [Finset.sum_comm,Finset.sum_div]
theorem T_ [Nonempty α]:avg (fun _:α=>(1:ℝ))=1:=by
 unfold avg
 simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
 exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
end
section
variable {Q:Type*} [Fintype Q]
theorem aeI (e c:Q→ZMod 2):
 (hammingDist e c:ℤ)+2*((univ.filter fun t=>c t=1).filter fun t=>e t=1).card=
  hammingDist e 0+(univ.filter fun t=>c t=1).card:=by
 classical
 simp only [hammingDist,Finset.filter_filter,Finset.natCast_card_filter,Pi.zero_apply]
 rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun t _=>?_
 generalize e t=x
 generalize c t=y
 revert x y
 decide
end
variable (P:Params)
theorem bkf:atY P:=by
 classical
 intro K β aw
 obtain ⟨aG,⟨⟨u,b⟩,rfl⟩,aE,aB⟩:=aw
 set e:=noise K β with aL
 have ai:=aeI e (word (mult:=P.mult) u b)
 have aD:(hammingDist e (word (mult:=P.mult) u b):ℤ)≤hammingDist e 0:=by
  exact_mod_cast aB
 by_cases ak:u=0
 ·subst ak
  have ag:b=1:=by
   by_contra ag
   have av:b=0:=by revert ag;generalize b=x;revert x;decide
   apply aE
   funext t
   simp [word,av]
  subst ag
  have ao:(univ.filter fun t:Pos 7 P.mult=>word (mult:=P.mult) 0 1 t=1)=univ:=by
   ext t;simp [word]
  rw [ao] at ai
  set aa:Fin 7→ZMod 2:=Pi.single 0 1 with aF
  have al:aa≠0:=by
   intro h
   have:=congrFun h 0
   simp [aF] at this
  set p:Pos 7 P.mult→Prop:=fun t=>word (mult:=P.mult) aa 0 t=1 with aj
  have ay: ∀t:Pos 7 P.mult,word (mult:=P.mult) aa 1 t=1↔ ¬p t:=by
   intro t
   simp only [aj,word]
   generalize aa⬝ᵥ t.2=x
   revert x;decide
  have aq:(univ.filter fun t:Pos 7 P.mult=>word (mult:=P.mult) aa 1 t=1)=
   univ.filter fun t=> ¬p t:=by
   ext t;simp [ay t]
  have ax:=Finset.card_filter_add_card_filter_not (s:=(univ:Finset (Pos 7 P.mult))) p
  set E:=(univ:Finset (Pos 7 P.mult)).filter fun t=>e t=1 with af
  have ah:=Finset.card_filter_add_card_filter_not (s:=E) p
  have ar:E.filter p=(univ.filter p).filter fun t=>e t=1:=by
   ext t;simp [af,and_comm]
  have au:E.filter (fun t=> ¬p t)=(univ.filter fun t=> ¬p t).filter fun t=>e t=1:=by
   ext t;simp [af,and_comm]
  have aI:(univ.filter fun t:Pos 7 P.mult=>e t=1)=E:=rfl
  have aA:hammingDist e 0=E.card:=by
   simp only [hammingDist,Pi.zero_apply,af]
   congr 1;ext t;simp only [Finset.mem_filter,Finset.mem_univ,true_and]
   generalize e t=x;revert x;decide
  rw [aA] at aD ai
  by_cases ab:(univ.filter p).card≤2*((univ.filter p).filter fun t=>e t=1).card
  ·exact ⟨⟨(aa,0),al⟩,by unfold reach supp;simpa [aj] using ab⟩
  ·refine ⟨⟨(aa,1),al⟩,?_⟩
   unfold reach supp
   simp only
   rw [aq]
   rw [ar] at ah;rw [au] at ah
   have:((univ:Finset (Pos 7 P.mult)).card:ℤ)≤2*E.card:=by
    have:(Finset.univ:Finset (Pos 7 P.mult)).card=
     (Finset.univ.filter fun t:Pos 7 P.mult=>e t=1∨True).card:=by simp
    linarith
   push_neg at ab
   have aH:(2*((univ.filter p).filter fun t=>e t=1).card:ℤ)<
    (univ.filter p).card:=by exact_mod_cast ab
   have aJ:((univ.filter p).card:ℤ)+(univ.filter fun t=> ¬p t).card=
    (univ:Finset (Pos 7 P.mult)).card:=by exact_mod_cast ax
   have aK:(((univ.filter p).filter fun t=>e t=1).card:ℤ)+
    ((univ.filter fun t=> ¬p t).filter fun t=>e t=1).card=E.card:=by
    exact_mod_cast ah
   have an:((univ.filter fun t=> ¬p t).card:ℤ)≤
    2*((univ.filter fun t=> ¬p t).filter fun t=>e t=1).card:=by linarith
   exact_mod_cast an
 ·refine ⟨⟨(u,b),ak⟩,?_⟩
  unfold reach supp
  have:((univ.filter fun t=>word (mult:=P.mult) u b t=1).card:ℤ)≤
   2*((univ.filter fun t=>word (mult:=P.mult) u b t=1).filter fun t=>e t=1).card:=by
   linarith
  exact_mod_cast this
open Classical in
theorem bkM {n1 delta:ℕ} (bad:Fin n1→Prop):
 (if delta<(univ.filter bad).card then (1:ℝ) else 0)≤
  ∑T∈(univ:Finset (Fin n1)).powersetCard (delta+1),∏k∈T,if bad k then (1:ℝ) else 0:=by
 have aa: ∀T∈(univ:Finset (Fin n1)).powersetCard (delta+1),
  0≤ ∏k∈T,if bad k then (1:ℝ) else 0:=
  fun T _=>Finset.prod_nonneg fun k _=>by split_ifs<;>norm_num
 split_ifs with h
 ·obtain ⟨T,ab,af⟩:=Finset.exists_subset_card_eq (show delta+1≤(univ.filter bad).card by omega)
  have ah:T∈(univ:Finset (Fin n1)).powersetCard (delta+1):=
   Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,af⟩
  have ai: ∏k∈T,(if bad k then (1:ℝ) else 0)=1:=
   Finset.prod_eq_one fun k ag=>by
    have:=(Finset.mem_filter.mp (ab ag)).2
    simp [this]
  calc (1:ℝ)= ∏k∈T,(if bad k then (1:ℝ) else 0):=ai.symm
   _≤_:=Finset.single_le_sum aa ah
 ·exact Finset.sum_nonneg aa
theorem Na (ah:P.wr≤P.n) (delta:ℕ):MS P delta:=by
 classical
 have ai:Nonempty (Supp P.n P.wr):=by
  obtain ⟨s,ag⟩:=Finset.powersetCard_nonempty (s:=(univ:Finset (Fin P.n)))
   (n:=P.wr)|>.mpr (by simpa using ah)
  exact ⟨⟨s,(Finset.mem_powersetCard.mp ag).2⟩⟩
 have:Nonempty (Blk P):=⟨fun _=>(Classical.arbitrary _,Classical.arbitrary _)⟩
 unfold MS prob
 rw [avg_prod]
 rw [←avg_const_mul]
 refine avg_mono fun K=>?_
 have af: ∀R:Fin P.n1→Blk P,
  (if BAD (P:=P) delta (K,R) then (1:ℝ) else 0)≤
   ∑T∈(univ:Finset (Fin P.n1)).powersetCard (delta+1),
    ∏k:Fin P.n1,(if k∈T then (if BR K.raw (R k) then (1:ℝ) else 0) else 1):=by
  intro R
  have:=bkM (delta:=delta) fun k=>BR K.raw (R k)
  simp only [Finset.prod_ite_mem,Finset.univ_inter]
  convert this using 2
  unfold BAD badBlocks BR
  simp
 calc avg (fun R=>if BAD (P:=P) delta (K,R) then (1:ℝ) else 0)
  ≤avg (fun R:Fin P.n1→Blk P=> ∑T∈(univ:Finset (Fin P.n1)).powersetCard (delta+1),
   ∏k:Fin P.n1,(if k∈T then (if BR K.raw (R k) then (1:ℝ) else 0) else 1)):=
   avg_mono af
  _= ∑T∈(univ:Finset (Fin P.n1)).powersetCard (delta+1),AA P K^(delta+1):=by
   rw [avg_finset_sum]
   refine Finset.sum_congr rfl fun T aa=>?_
   rw [FL (fun k (β:Blk P)=>
    if k∈T then (if BR K.raw β then (1:ℝ) else 0) else 1)]
   have ab: ∀k:Fin P.n1,avg (fun β:Blk P=>
    if k∈T then (if BR K.raw β then (1:ℝ) else 0) else 1)=
    if k∈T then AA P K else 1:=by
    intro k
    split_ifs
    ·rfl
    ·exact T_
   simp only [ab,Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_const,
    (Finset.mem_powersetCard.mp aa).2]
  _=_:=by
   rw [Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
theorem M6 (m : ℕ) : TY P m := by
  classical
  intro d
  unfold Ajoint prob ux prob
  rw [avg_prod]
  refine congrArg avg (funext fun K => ?_)
  calc (avg fun β : Blk P => if reach P d K.raw β then (1 : ℝ) else 0) ^ m
      = ∏ _k : Fin m, avg (fun β : Blk P => if reach P d K.raw β then (1 : ℝ) else 0) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = avg (fun S : Fin m → Blk P => ∏ k, if reach P d K.raw (S k) then (1 : ℝ) else 0) :=
        (FL (fun _ (β : Blk P) => if reach P d K.raw β then (1 : ℝ) else 0)).symm
    _ = _ := by
        congr 1
        funext S
        split_ifs with h
        · exact Finset.prod_eq_one fun k _ => by simp [h k]
        · obtain ⟨k, aa⟩ := not_forall.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [aa])
theorem bkY (K:Key P):AA P K≤ ∑d:Idx,ux P d K:=by
 classical
 unfold AA ux prob
 rw [←avg_finset_sum]
 refine avg_mono fun β=>?_
 split_ifs with h
 ·obtain ⟨d,aa⟩:=bkf P K.raw β h
  calc (1:ℝ)=if reach P d K.raw β then 1 else 0:=by simp [aa]
   _≤_:=Finset.single_le_sum (f:=fun d=>if reach P d K.raw β then (1:ℝ) else 0)
    (fun d _=>by split_ifs<;>norm_num) (Finset.mem_univ d)
 ·exact Finset.sum_nonneg fun d _=>by split_ifs<;>norm_num
theorem bkU {α γ:Type*} [Fintype α] (s:Finset γ) (f:γ→α→ℝ)
 (aa: ∀c x,0≤f c x) {p:ℝ} (af:1≤p):
 (∑x,(∑c∈s,f c x)^p)^(1/p)≤ ∑c∈s,(∑x,f c x^p)^(1/p):=by
 classical
 induction s using Finset.induction_on with
 |empty=>
  simp only [Finset.sum_empty]
  rw [Real.zero_rpow (by linarith),Finset.sum_const_zero,Real.zero_rpow (by positivity)]
 |insert c s ab ag=>
  simp only [Finset.sum_insert ab]
  have h:=Real.Lp_add_le_of_nonneg (s:=univ) (f:=f c) (g:=fun x=> ∑c∈s,f c x) af
   (fun x _=>aa c x) (fun x _=>Finset.sum_nonneg fun c _=>aa c x)
  exact h.trans (by linarith)
theorem MX (m : ℕ) : MQ P m := by
  classical
  unfold MQ
  rcases Nat.eq_zero_or_pos m with ab | ab
  · subst ab
    simp only [pow_zero]
    calc avg (fun _ : Key P => (1 : ℝ)) = prob (fun _ : Key P => True) := by simp [prob]
      _ ≤ 1 := ID _
  have an : (1 : ℝ) ≤ m := by exact_mod_cast ab
  have hq : ∀ d K, 0 ≤ ux P d K := fun d K => xF _
  set c : ℝ := (Fintype.card (Key P) : ℝ) with af
  have ai : avg (fun K : Key P => AA P K ^ m) ≤ avg fun K => (∑ d : Idx, ux P d K) ^ m :=
    avg_mono fun K => pow_le_pow_left₀ (xF _) (bkY P K) m
  refine ai.trans ?_
  have ag := bkU (α := Key P) (univ : Finset Idx) (fun d K => ux P d K) hq an
  simp only [Real.rpow_natCast] at ag
  have aa : 0 ≤ c := Nat.cast_nonneg _
  rcases eq_or_lt_of_le aa with al | aq
  · have ah : avg (fun K : Key P => (∑ d : Idx, ux P d K) ^ m) = 0 := by
      unfold avg; rw [← af, ← al, div_zero]
    rw [ah]
    exact pow_nonneg (Finset.sum_nonneg fun d _ =>
      Real.rpow_nonneg (avg_nonneg fun K => pow_nonneg (hq d K) _) _) _
  have ao : (m : ℝ) ≠ 0 := by positivity
  have aj : avg (fun K : Key P => (∑ d : Idx, ux P d K) ^ m) =
      ((∑ K : Key P, (∑ d : Idx, ux P d K) ^ m) ^ (1 / (m : ℝ))) ^ m / c := by
    unfold avg
    rw [← af, one_div, Real.rpow_inv_natCast_pow
      (Finset.sum_nonneg fun K _ => pow_nonneg (Finset.sum_nonneg fun d _ => hq d K) _) ab.ne']
  have ak : ∀ d : Idx, (avg fun K : Key P => ux P d K ^ m) ^ ((m : ℝ)⁻¹) =
      (∑ K : Key P, ux P d K ^ m) ^ (1 / (m : ℝ)) / c ^ ((m : ℝ)⁻¹) := by
    intro d
    unfold avg
    rw [← af, Real.div_rpow (Finset.sum_nonneg fun K _ => pow_nonneg (hq d K) _) aa, one_div]
  simp only [ak]
  rw [aj, ← Finset.sum_div, div_pow, ← Real.rpow_natCast (c ^ ((m : ℝ)⁻¹)),
    ← Real.rpow_mul aa, inv_mul_cancel₀ ao, Real.rpow_one]
  apply div_le_div_of_nonneg_right _ aa
  exact pow_le_pow_left₀ (Real.rpow_nonneg (Finset.sum_nonneg fun K _ =>
    pow_nonneg (Finset.sum_nonneg fun d _ => hq d K) _) _) ag m
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
section
variable {n w:ℕ}
theorem aeJ (U B:Finset (Fin n)):
 (univ.filter fun X:Supp n w=>X.1∩U=B).card≤(n-U.card).choose (w-B.card):=by
 classical
 have aj:(Uᶜ).card=n-U.card:=by rw [Finset.card_compl,Fintype.card_fin]
 rw [←aj,←Finset.card_powersetCard]
 refine Finset.card_le_card_of_injOn (fun X=>X.1\U) ?_ ?_
 ·intro X aa
  have ab:=(Finset.mem_filter.mp aa).2
  refine Finset.mem_powersetCard.mpr ⟨?_,?_⟩
  ·intro x ag;simp only [Finset.mem_sdiff] at ag;simpa using ag.2
  ·show (X.1\U).card=w-B.card
   have:=Finset.card_sdiff_add_card_inter X.1 U
   rw [X.2,ab] at this
   omega
 ·intro X aa Y ah af
  have ab:=(Finset.mem_filter.mp aa).2
  have ai:=(Finset.mem_filter.mp ah).2
  apply Subtype.ext
  simp only at af
  rw [←Finset.sdiff_union_inter X.1 U,←Finset.sdiff_union_inter Y.1 U,ab,ai,af]
theorem bky (q : ℝ) (U B : Finset (Fin n)) (af : B ⊆ U) :
    ∑ Y : Finset (Fin n), (if Y ∩ U = B then q ^ Y.card * (1 - q) ^ (n - Y.card) else 0) =
      q ^ B.card * (1 - q) ^ (U.card - B.card) := by
  classical
  rw [← Finset.sum_filter]
  have al : (univ.filter fun Y : Finset (Fin n) => Y ∩ U = B) = (Uᶜ).powerset.image (B ∪ ·) := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powerset]
    constructor
    · intro h
      refine ⟨Y \ U, fun x ab => by simp only [Finset.mem_sdiff] at ab; simpa using ab.2, ?_⟩
      rw [← h, Finset.union_comm, Finset.sdiff_union_inter]
    · rintro ⟨Z, aa, rfl⟩
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr af]
      have : Z ∩ U = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro ab; simpa using aa ab
      rw [this, Finset.union_empty]
  have ag : ∀ Z ∈ (Uᶜ).powerset, Disjoint B Z := fun Z aa =>
    Finset.disjoint_left.mpr fun x an ao => by
      have := (Finset.mem_powerset.mp aa) ao
      simp only [Finset.mem_compl] at this
      exact this (af an)
  rw [al, Finset.sum_image]
  · have av : (Uᶜ).card = n - U.card := by rw [Finset.card_compl, Fintype.card_fin]
    have aq := Finset.card_le_card af
    have ar : U.card ≤ n := by simpa using Finset.card_le_univ U
    calc ∑ Z ∈ (Uᶜ).powerset, q ^ (B ∪ Z).card * (1 - q) ^ (n - (B ∪ Z).card)
        = ∑ Z ∈ (Uᶜ).powerset, q ^ B.card * (1 - q) ^ (U.card - B.card) *
            (q ^ Z.card * (1 - q) ^ ((Uᶜ).card - Z.card)) := by
          refine Finset.sum_congr rfl fun Z aa => ?_
          have au : Z.card ≤ (Uᶜ).card := Finset.card_le_card (Finset.mem_powerset.mp aa)
          rw [Finset.card_union_of_disjoint (ag Z aa), pow_add]
          have : n - (B.card + Z.card) = (U.card - B.card) + ((Uᶜ).card - Z.card) := by omega
          rw [this, pow_add]; ring
      _ = q ^ B.card * (1 - q) ^ (U.card - B.card) := by
          rw [← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]; simp
  · intro Z aa ah ai h
    simp only at h
    have aj := ag Z aa
    have ak := ag ah ai
    rw [← Finset.union_sdiff_cancel_left aj, ← Finset.union_sdiff_cancel_left ak, h]
theorem aeK {q : ℝ} (hq0 : 0 < q) (ak : q < 1) (U B : Finset (Fin n)) :
    (∑ X : Supp n w, if X.1 ∩ U = B then (1 : ℝ) else 0) / (Fintype.card (Supp n w) : ℝ) ≤
      H n w U.card q *
        ∑ Y : Finset (Fin n), (if Y ∩ U = B then q ^ Y.card * (1 - q) ^ (n - Y.card) else 0) := by
  classical
  have ai : 0 ≤ ∑ Y : Finset (Fin n),
      (if Y ∩ U = B then q ^ Y.card * (1 - q) ^ (n - Y.card) else 0) :=
    Finset.sum_nonneg fun Y _ => by
      split_ifs
      · exact mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg (by linarith) _)
      · exact le_rfl
  have ab : 0 ≤ H n w U.card q * ∑ Y : Finset (Fin n),
      (if Y ∩ U = B then q ^ Y.card * (1 - q) ^ (n - Y.card) else 0) :=
    mul_nonneg (TW _ _ _ _) ai
  rw [Finset.sum_boole]
  by_cases aa : B ⊆ U
  swap
  ·
    have : (univ.filter fun X : Supp n w => X.1 ∩ U = B) = ∅ := by
      ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro h; exact aa (h ▸ Finset.inter_subset_right)
    rw [this]; simpa using ab
  by_cases ag : B.card ≤ w ∧ w - B.card ≤ n - U.card
  swap
  · have : (univ.filter fun X : Supp n w => X.1 ∩ U = B).card = 0 := by
      rcases not_and_or.mp ag with h | h
      · rw [Finset.card_eq_zero]
        ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro aj
        have := Finset.card_le_card (show X.1 ∩ U ⊆ X.1 from Finset.inter_subset_left)
        rw [aj, X.2] at this; omega
      · exact Nat.le_zero.mp ((aeJ U B).trans
          (Nat.choose_eq_zero_of_lt (by omega)).le)
    rw [this]; simpa using ab
  rw [bky q U B aa, Fintype.card_finset_len, Fintype.card_fin]
  have af : 0 < q ^ B.card * (1 - q) ^ (U.card - B.card) :=
    mul_pos (pow_pos hq0 _) (pow_pos (by linarith) _)
  have ah : Hratio n w U.card q B.card ≤ H n w U.card q := by
    unfold H
    refine Finset.le_fold_max _ |>.mpr (Or.inr ⟨B.card, ?_, le_rfl⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card aa)), ag⟩
  calc ((univ.filter fun X : Supp n w => X.1 ∩ U = B).card : ℝ) / (n.choose w : ℝ)
      ≤ ((n - U.card).choose (w - B.card) : ℝ) / (n.choose w : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast aeJ U B) (Nat.cast_nonneg _)
    _ = Hratio n w U.card q B.card * (q ^ B.card * (1 - q) ^ (U.card - B.card)) := by
        unfold Hratio; rw [div_mul_cancel₀ _ af.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right ah af.le
end
variable (P:Params)
def iy (U V:Fin P.a→Finset (Fin P.n)) (K:Fin P.a→RawRow P):Fin P.a→RawRow P:=
 fun i=>((K i).1∩U i,(K i).2∩V i)
def FN (d:Idx) {m:ℕ} (S:Fin m→Blk P) (h:Fin 2) (i:Fin P.a):Finset (Fin P.n):=
 (univ.filter fun aa:Fin m×Fin P.c=>aa.2∈rowMask P d i).biUnion
  fun aa=>halfSet (S aa.1 aa.2) h
theorem ae0 (d : Idx) {m : ℕ} (S : Fin m → Blk P) (h : Fin 2) (i : Fin P.a) :
 (FN P d S h i).card ≤ min P.n (P.wr * m * (rowMask P d i).card) := by
 classical
 refine le_min (by simpa using Finset.card_le_univ (FN P d S h i)) ?_
 unfold FN
 refine (Finset.card_biUnion_le).trans ?_
 have ab : ∀ aa : Fin m × Fin P.c, (halfSet (S aa.1 aa.2) h).card = P.wr := by
  intro aa; unfold halfSet; split_ifs
  · exact (S aa.1 aa.2).1.2
  · exact (S aa.1 aa.2).2.2
 rw [Finset.sum_congr rfl fun aa _ => ab aa, Finset.sum_const, smul_eq_mul]
 have : (univ.filter fun aa : Fin m × Fin P.c => aa.2 ∈ rowMask P d i) =
  (univ : Finset (Fin m)) ×ˢ rowMask P d i := by ext aa; simp
 rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin]
 ring_nf; exact le_rfl
noncomputable def AB (d:Idx) {m:ℕ} (S:Fin m→Blk P) (h:Fin 2) (i:Fin P.a):
 Finset (Fin P.n):=
 Classical.choose (Finset.exists_subsuperset_card_eq (Finset.subset_univ (FN P d S h i))
  (ae0 P d S h i) (by simp))
theorem Ui (d:Idx) {m:ℕ} (S:Fin m→Blk P) (h:Fin 2) (i:Fin P.a):
 FN P d S h i⊆AB P d S h i∧
  (AB P d S h i).card=min P.n (P.wr*m*(rowMask P d i).card):=by
 have:=Classical.choose_spec (Finset.exists_subsuperset_card_eq
  (Finset.subset_univ (FN P d S h i)) (ae0 P d S h i) (by simp))
 exact ⟨this.1,this.2.2⟩
theorem bla (d:Idx) {m:ℕ} (S:Fin m→Blk P) (K:Fin P.a→RawRow P) (k:Fin m):
 reach P d K (S k)↔reach P d (iy P (AB P d S 0) (AB P d S 1) K) (S k):=by
 classical
 unfold reach
 suffices ah:((supp P d).filter fun t=>noise K (S k) t=1)=
  (supp P d).filter fun t=>noise (iy P (AB P d S 0) (AB P d S 1) K) (S k) t=1 by
  rw [ah]
 refine Finset.filter_congr fun t ht=>?_
 have ai:P.col t∈rowMask P d (P.row t):=
  Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,rfl⟩,rfl⟩
 have af: ∀h:Fin 2,halfSet (S k (P.col t)) h⊆AB P d S h (P.row t):=fun h=>
  (Finset.subset_biUnion_of_mem (fun ag:Fin m×Fin P.c=>halfSet (S ag.1 ag.2) h)
   (Finset.mem_filter.mpr ⟨Finset.mem_univ (k,P.col t),ai⟩)).trans (Ui P d S h _).1
 have aa:=af 0
 have ab:=af 1
 simp only [halfSet,ite_true,show (1:Fin 2)≠0 by decide,ite_false] at aa ab
 unfold noise cell iy
 simp only
 rw [Finset.inter_assoc,Finset.inter_eq_right.mpr aa,Finset.inter_assoc,
  Finset.inter_eq_right.mpr ab]
theorem bll {α:Type*} [Fintype α] {N:ℕ} (g:Fin N→α→ℝ):
 ∑R:Fin N→α,∏i,g i (R i)= ∏i,∑x,g i x:=by
 classical
 rw [Finset.prod_univ_sum];simp
theorem aeN {ι:Type*} [Fintype ι] (p:ι→Prop) [DecidablePred p]
 [Decidable (∀i,p i)]:(if∀i,p i then (1:ℝ) else 0)= ∏i,if p i then 1 else 0:=by
 split_ifs with h
 ·exact (Finset.prod_eq_one fun i _=>by simp [h i]).symm
 ·obtain ⟨i,aa⟩:=not_forall.mp h
  exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [aa])).symm
theorem Ua {α β:Type*} [Fintype α] [Fintype β] (f:α→ℝ) (g:β→ℝ):
 avg (fun z:α×β=>f z.1*g z.2)=avg f*avg g:=by
 rw [avg_prod]
 simp only [avg_const_mul]
 rw [show (fun a=>f a*avg g)=fun a=>avg g*f a from funext fun a=>mul_comm _ _,
  avg_const_mul,mul_comm]
theorem yo {α β:Type*} [Fintype α] [Fintype β] (f:α×β→ℝ):
 avg f=avg fun b=>avg fun a=>f (a,b):=by
 unfold avg
 rw [Fintype.sum_prod_type_right,Fintype.card_prod,Nat.cast_mul,←Finset.sum_div,div_div]
theorem bj3 (d : Idx) (q : ℝ) (m : ℕ) :
    Hd P d q m = ∏ i, H P.n P.w (min P.n (P.wr * m * (rowMask P d i).card)) q ^ 2 := by
  classical
  rw [Finset.prod_comp (fun τ : Finset (Fin P.c) => H P.n P.w (min P.n (P.wr * m * τ.card)) q ^ 2)
    (rowMask P d)]
  unfold Hd sig
  symm
  refine Finset.prod_subset (Finset.subset_univ _) (fun τ _ aa => ?_) |>.trans ?_
  · have : (univ.filter fun i => rowMask P d i = τ) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro h; exact aa (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
    rw [this]; simp
  · exact Finset.prod_congr rfl fun τ _ => by rw [← pow_mul]
theorem bkz {q:ℝ} (hq0:0<q) (ah:q<1) (U V:Fin P.a→Finset (Fin P.n))
 (B:Fin P.a→RawRow P):
 avg (fun K:Key P=>if iy P U V K.raw=B then (1:ℝ) else 0)≤
  (∏i,(H P.n P.w (U i).card q*H P.n P.w (V i).card q))*
   ∑K:Fin P.a→RawRow P,if iy P U V K=B then wB P q K else 0:=by
 classical
 have ai: ∀K:Fin P.a→RawRow P,(iy P U V K=B)↔
  ∀i,(K i).1∩U i=(B i).1∧(K i).2∩V i=(B i).2:=by
  intro K;simp only [iy,funext_iff,Prod.ext_iff]
 set g:Fin P.a→KRow P→ℝ:=fun i z=>
  (if z.1.1∩U i=(B i).1 then (1:ℝ) else 0)*(if z.2.1∩V i=(B i).2 then (1:ℝ) else 0)
  with al
 have aj:avg (fun K:Key P=>if iy P U V K.raw=B then (1:ℝ) else 0)=
  ∏i,((∑X:Supp P.n P.w,if X.1∩U i=(B i).1 then (1:ℝ) else 0)/
   (Fintype.card (Supp P.n P.w):ℝ)*
   ((∑X:Supp P.n P.w,if X.1∩V i=(B i).2 then (1:ℝ) else 0)/
    (Fintype.card (Supp P.n P.w):ℝ))):=by
  have:(fun K:Key P=>if iy P U V K.raw=B then (1:ℝ) else 0)=
   fun K=> ∏i,g i (K i):=by
   funext K
   rw [if_congr (ai K.raw) rfl rfl,aeN]
   refine Finset.prod_congr rfl fun i _=>?_
   simp only [al]
   rw [ite_zero_mul_ite_zero,one_mul];rfl
  rw [this,FL g]
  refine Finset.prod_congr rfl fun i _=>?_
  exact Ua (fun x:Supp P.n P.w=>if x.1∩U i=(B i).1 then (1:ℝ) else 0)
   (fun y:Supp P.n P.w=>if y.1∩V i=(B i).2 then (1:ℝ) else 0)
 set af:Fin P.a→RawRow P→ℝ:=fun i z=>
  (if z.1∩U i=(B i).1 then q^z.1.card*(1-q)^(P.n-z.1.card) else 0)*
  (if z.2∩V i=(B i).2 then q^z.2.card*(1-q)^(P.n-z.2.card) else 0) with ag
 have ak:(∑K:Fin P.a→RawRow P,if iy P U V K=B then wB P q K else 0)=
  ∏i,((∑Y:Finset (Fin P.n),
   if Y∩U i=(B i).1 then q^Y.card*(1-q)^(P.n-Y.card) else 0)*
   (∑Y:Finset (Fin P.n),
    if Y∩V i=(B i).2 then q^Y.card*(1-q)^(P.n-Y.card) else 0)):=by
  have:(fun K:Fin P.a→RawRow P=>if iy P U V K=B then wB P q K else 0)=
   fun K=> ∏i,af i (K i):=by
   funext K
   rw [show (if iy P U V K=B then wB P q K else 0)=
    wB P q K*(if iy P U V K=B then (1:ℝ) else 0) by split_ifs<;>simp,
    if_congr (ai K) rfl rfl,aeN,wB,←Finset.prod_mul_distrib]
   refine Finset.prod_congr rfl fun i _=>?_
   simp only [ag,bw]
   rcases em ((K i).1∩U i=(B i).1) with aa|aa<;>
    rcases em ((K i).2∩V i=(B i).2) with ab|ab<;>simp [aa,ab]
  rw [this,bll af]
  refine Finset.prod_congr rfl fun i _=>?_
  simp only [ag]
  rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
 rw [aj,ak,←Finset.prod_mul_distrib]
 refine Finset.prod_le_prod₀ (fun i _=>mul_nonneg
  (div_nonneg (Finset.sum_nonneg fun _ _=>by split_ifs<;>norm_num) (Nat.cast_nonneg _))
  (div_nonneg (Finset.sum_nonneg fun _ _=>by split_ifs<;>norm_num) (Nat.cast_nonneg _)))
  fun i _=>?_
 have aa:=aeK (w:=P.w) hq0 ah (U i) (B i).1
 have ab:=aeK (w:=P.w) hq0 ah (V i) (B i).2
 calc _≤_:=mul_le_mul aa ab (div_nonneg (Finset.sum_nonneg fun _ _=>by split_ifs<;>norm_num)
  (Nat.cast_nonneg _)) (mul_nonneg (TW _ _ _ _) (Finset.sum_nonneg fun _ _=>by
   split_ifs
   ·exact mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg (by linarith) _)
   ·exact le_rfl))
  _=_:=by ring
theorem M5 {q:ℝ} (hq0:0<q) (ak:q<1) (m:ℕ):MeasureChange P q m:=by
  classical
  intro d
  unfold Ajoint AjointB prob condB
  rw [yo,←avg_const_mul]
  refine avg_mono fun S=>?_
  set U:=AB P d S 0
  set V:=AB P d S 1
  set F:(Fin P.a→RawRow P)→ℝ:=fun B=>if∀k,reach P d B (S k) then 1 else 0 with aa
  have ab: ∀K,F K=F (iy P U V K):=fun K=>by
    simp only [aa]
    exact if_congr (forall_congr' fun k=>bla P d S K k) rfl rfl
  have af: ∀B,0≤F B:=fun B=>by simp only [aa];split_ifs<;>norm_num
  have ah:(avg fun K:Key P=>F K.raw)=
      ∑B:Fin P.a→RawRow P,
        F B*avg (fun K:Key P=>if iy P U V K.raw=B then (1:ℝ) else 0):=by
    calc (avg fun K:Key P=>F K.raw)
        =avg (fun K:Key P=> ∑B:Fin P.a→RawRow P,
            F B*(if iy P U V K.raw=B then (1:ℝ) else 0)):=by
          congr 1;funext K
          rw [ab K.raw]
          simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      _= ∑B:Fin P.a→RawRow P,
            avg (fun K:Key P=>F B*(if iy P U V K.raw=B then (1:ℝ) else 0)):=
          avg_finset_sum _ _
      _=_:=by simp only [avg_const_mul]
  have ai:(∑K:Fin P.a→RawRow P,wB P q K*F K)=
      ∑B:Fin P.a→RawRow P,
        F B* ∑K:Fin P.a→RawRow P,if iy P U V K=B then wB P q K else 0:=by
    calc (∑K:Fin P.a→RawRow P,wB P q K*F K)
        = ∑K:Fin P.a→RawRow P,∑B:Fin P.a→RawRow P,
            F B*(if iy P U V K=B then wB P q K else 0):=by
          refine Finset.sum_congr rfl fun K _=>?_
          rw [ab K]
          simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
          ring
      _=_:=by rw [Finset.sum_comm];simp only [Finset.mul_sum]
  have al:(avg fun K:Key P=>F K.raw)≤
      Hd P d q m* ∑K:Fin P.a→RawRow P,wB P q K*F K:=by
    rw [ah,ai,Finset.mul_sum]
    refine Finset.sum_le_sum fun B _=>?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (af B)
    have aj:=bkz P hq0 ak U V B
    have ag:Hd P d q m= ∏i,(H P.n P.w (U i).card q*H P.n P.w (V i).card q):=by
      rw [bj3]
      refine Finset.prod_congr rfl fun i _=>?_
      rw [(Ui P d S 0 i).2,(Ui P d S 1 i).2,sq]
    rw [ag];exact aj
  convert al using 3
  rename_i K
  by_cases h: ∀k,reach P d K.raw (S k)<;>simp [aa,h]
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
variable {N:ℕ}
theorem bki {γ:Type*} (s:Finset γ) (w F G:γ→ℝ) (ah: ∀i∈s,0≤w i)
 (aj: ∀i∈s,∀j∈s,0<w i→0<w j→(F i-F j)*(G i-G j)≤0):
 (∑i∈s,w i)*(∑i∈s,w i*F i*G i)≤(∑i∈s,w i*F i)*(∑i∈s,w i*G i):=by
 have al: ∑i∈s,∑j∈s,w i*w j*((F i-F j)*(G i-G j))≤0:=by
  refine Finset.sum_nonpos fun i af=>Finset.sum_nonpos fun j ag=>?_
  rcases (ah i af).eq_or_lt with h|h
  ·rw [←h];simp
  rcases (ah j ag).eq_or_lt with aa|aa
  ·rw [←aa];simp
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h.le aa.le) (aj i af j ag h aa)
 have ab:(∑i∈s,w i)*(∑i∈s,w i*F i*G i)-(∑i∈s,w i*F i)*(∑i∈s,w i*G i)
  = ∑i∈s,∑j∈s,(w j*(w i*F i*G i)-w i*F i*(w j*G j)):=by
  rw [Finset.sum_mul_sum,Finset.sum_mul_sum,Finset.sum_comm,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [←Finset.sum_sub_distrib]
 have ai:(∑i∈s,w i)*(∑i∈s,w i*F i*G i)-(∑i∈s,w i*F i)*(∑i∈s,w i*G i)
  = ∑i∈s,∑j∈s,(w i*(w j*F j*G j)-w j*F j*(w i*G i)):=by
  rw [ab,Finset.sum_comm]
 have ak:2*((∑i∈s,w i)*(∑i∈s,w i*F i*G i)-
  (∑i∈s,w i*F i)*(∑i∈s,w i*G i))=
  ∑i∈s,∑j∈s,w i*w j*((F i-F j)*(G i-G j)):=by
  rw [two_mul]
  nth_rewrite 1 [ab]
  rw [ai,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _=>?_
  ring
 linarith
noncomputable def vy (B:Finset (Fin N)) (f:Finset (Fin N)→ℝ) (j:ℕ):ℝ:=
 ∑S∈B.powersetCard j,f S
theorem blh (B:Finset (Fin N)) (f:Finset (Fin N)→ℝ)
 (aj: ∀s ab,s⊆ab→f s≤f ab) (j:ℕ):
 ((B.card-j:ℕ):ℝ)*vy B f j≤((j+1:ℕ):ℝ)*vy B f (j+1):=by
 classical
 unfold vy
 have af:((B.card-j:ℕ):ℝ)* ∑S∈B.powersetCard j,f S=
  ∑S∈B.powersetCard j,∑_x∈B\S,f S:=by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S ah=>?_
  have aa:=Finset.mem_powersetCard.mp ah
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset aa.1,aa.2]
 have ag:((j+1:ℕ):ℝ)* ∑T∈B.powersetCard (j+1),f T=
  ∑T∈B.powersetCard (j+1),∑_x∈T,f T:=by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T ai=>?_
  rw [Finset.sum_const,nsmul_eq_mul,(Finset.mem_powersetCard.mp ai).2]
 rw [af,ag]
 calc∑S∈B.powersetCard j,∑_x∈B\S,f S
  ≤ ∑S∈B.powersetCard j,∑x∈B\S,f (insert x S):=
   Finset.sum_le_sum fun S _=>Finset.sum_le_sum fun x _=>aj _ _ (Finset.subset_insert _ _)
  _= ∑T∈B.powersetCard (j+1),∑_x∈T,f T:=by
   rw [Finset.sum_sigma',Finset.sum_sigma']
   refine Finset.sum_nbij' (fun p=>⟨insert p.2 p.1,p.2⟩) (fun p=>⟨p.1.erase p.2,p.2⟩)
    ?_ ?_ ?_ ?_ ?_
   ·rintro ⟨S,x⟩ h
    simp only [Finset.mem_sigma,Finset.mem_powersetCard,Finset.mem_sdiff] at h⊢
    refine ⟨⟨Finset.insert_subset h.2.1 h.1.1,?_⟩,Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem (fun ak=>h.2.2 ak),h.1.2]
   ·rintro ⟨T,x⟩ h
    simp only [Finset.mem_sigma,Finset.mem_powersetCard,Finset.mem_sdiff] at h⊢
    refine ⟨⟨(Finset.erase_subset _ _).trans h.1.1,?_⟩,h.1.1 h.2,Finset.notMem_erase _ _⟩
    rw [Finset.card_erase_of_mem h.2,h.1.2];rfl
   ·rintro ⟨S,x⟩ h
    simp only [Finset.mem_sigma,Finset.mem_sdiff] at h
    simp [Finset.erase_insert h.2.2]
   ·rintro ⟨T,x⟩ h
    simp only [Finset.mem_sigma] at h
    simp [Finset.insert_erase h.2]
   ·rintro ⟨S,x⟩ _;rfl
noncomputable def Az (B:Finset (Fin N)) (f:Finset (Fin N)→ℝ) (j:ℕ):ℝ:=
 vy B f j/(B.card.choose j:ℝ)
theorem M9 (B:Finset (Fin N)) (f:Finset (Fin N)→ℝ) (j:ℕ):
 vy B f j=(B.card.choose j:ℝ)*Az B f j:=by
 unfold Az
 by_cases h:(B.card.choose j:ℝ)=0
 ·have aa:B.card.choose j=0:=by exact_mod_cast h
  have:B.powersetCard j= ∅ :=by
   rw [←Finset.card_eq_zero,Finset.card_powersetCard,aa]
  simp [vy,this]
 ·rw [mul_div_cancel₀ _ h]
theorem bj_ (B:Finset (Fin N)) (f:Finset (Fin N)→ℝ)
 (ah: ∀s aa,s⊆aa→f s≤f aa) (j:ℕ) (ai:j+1≤B.card):
 Az B f j≤Az B f (j+1):=by
 have hstep:=blh B f ah j
 have af:B.card.choose (j+1)*(j+1)=B.card.choose j*(B.card-j):=
  Nat.choose_succ_right_eq _ _
 have aj:0<B.card.choose j:=Nat.choose_pos (by omega)
 have ak:0<B.card.choose (j+1):=Nat.choose_pos ai
 unfold Az
 rw [div_le_div_iff₀ (by exact_mod_cast aj) (by exact_mod_cast ak)]
 have ag:(B.card.choose (j+1):ℝ)*((j+1:ℕ):ℝ)=
  (B.card.choose j:ℝ)*((B.card-j:ℕ):ℝ):=by exact_mod_cast af
 have ab:(0:ℝ)<((B.card-j:ℕ):ℝ):=by exact_mod_cast (show 0<B.card-j by omega)
 refine le_of_mul_le_mul_right ?_ ab
 calc vy B f j*(B.card.choose (j+1):ℝ)*((B.card-j:ℕ):ℝ)
  =(B.card.choose (j+1):ℝ)*(((B.card-j:ℕ):ℝ)*vy B f j):=by ring
  _≤(B.card.choose (j+1):ℝ)*(((j+1:ℕ):ℝ)*vy B f (j+1)):=
   mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
  _=vy B f (j+1)*((B.card.choose (j+1):ℝ)*((j+1:ℕ):ℝ)):=by ring
  _=vy B f (j+1)*(B.card.choose j:ℝ)*((B.card-j:ℕ):ℝ):=by rw [ag];ring
theorem MT (B:Finset (Fin N)) (f:Finset (Fin N)→ℝ)
 (af: ∀s ab,s⊆ab→f s≤f ab) {i j:ℕ} (aa:i≤j) (ag:j≤B.card):
 Az B f i≤Az B f j:=by
 induction j,aa using Nat.le_induction with
 |base=>exact le_rfl
 |succ j aa ah=>exact (ah (by omega)).trans (bj_ B f af j ag)
theorem IE (k:ℕ) (h:Finset (Fin N)→ℝ):
 ∑X:Supp N k,h X.1= ∑X∈(univ:Finset (Fin N)).powersetCard k,h X:=by
 rw [Finset.sum_subtype (univ.powersetCard k) (p:=fun s:Finset (Fin N)=>s.card=k)
  (by intro x;simp)]
theorem M_ (A:Finset (Fin N)) (k:ℕ) (h:Finset (Fin N)→Finset (Fin N)→ℝ):
 ∑X:Supp N k,h (X.1∩A) (X.1\A)=
  ∑j∈range (k+1),∑S∈A.powersetCard j,∑T∈Aᶜ.powersetCard (k-j),h S T:=by
 classical
 rw [IE k (fun X=>h (X∩A) (X\A))]
 simp_rw [←Finset.sum_product']
 rw [Finset.sum_sigma']
 refine Finset.sum_nbij' (fun X=>⟨(X∩A).card,(X∩A,X\A)⟩) (fun p=>p.2.1∪p.2.2)
  ?_ ?_ ?_ ?_ ?_
 ·intro X ag
  have ao:=(Finset.mem_powersetCard.mp ag).2
  simp only [Finset.mem_sigma,Finset.mem_range,Finset.mem_product,Finset.mem_powersetCard]
  have aq:=Finset.card_sdiff_add_card_inter X A
  refine ⟨by omega,⟨Finset.inter_subset_right,by simp⟩,?_,by omega⟩
  intro x ab;simp only [Finset.mem_sdiff] at ab;simpa using ab.2
 ·rintro ⟨j,S,T⟩ aa
  simp only [Finset.mem_sigma,Finset.mem_range,Finset.mem_product,
   Finset.mem_powersetCard] at aa
  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩
  have ak:Disjoint S T:=Finset.disjoint_left.mpr fun x al an=>by
   have:=aa.2.2.1 an;simp only [Finset.mem_compl] at this;exact this (aa.2.1.1 al)
  rw [Finset.card_union_of_disjoint ak,aa.2.1.2,aa.2.2.2];omega
 ·intro X ag
  simp only
  rw [Finset.union_comm,Finset.sdiff_union_inter]
 ·rintro ⟨j,S,T⟩ aa
  simp only [Finset.mem_sigma,Finset.mem_range,Finset.mem_product,
   Finset.mem_powersetCard] at aa
  have af:T∩A= ∅ :=by
   ext x;simp only [Finset.mem_inter,Finset.notMem_empty,iff_false,not_and]
   intro ab;simpa using aa.2.2.1 ab
  have aj:S∩A=S:=Finset.inter_eq_left.mpr aa.2.1.1
  have ah:(S∪T)∩A=S:=by rw [Finset.union_inter_distrib_right,aj,af,Finset.union_empty]
  have ai:(S∪T)\A=T:=by
   rw [Finset.union_sdiff_distrib,Finset.sdiff_eq_empty_iff_subset.mpr aa.2.1.1,
    Finset.empty_union]
   exact Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr af)
  simp only [ah,ai,aa.2.1.2]
 ·intro X _;rfl
theorem bkV (A : Finset (Fin N)) (k : ℕ) (f g : Finset (Fin N) → ℝ)
    (ao : ∀ s af, s ⊆ af → f s ≤ f af) (aq : ∀ s af, s ⊆ af → g s ≤ g af) :
    avg (fun X : Supp N k => f (X.1 ∩ A) * g (X.1 \ A)) ≤
      avg (fun X : Supp N k => f (X.1 ∩ A)) * avg (fun X : Supp N k => g (X.1 \ A)) := by
  classical
  set c : ℕ → ℝ := fun j => (A.card.choose j : ℝ)
  set aa : ℕ → ℝ := fun j => (Aᶜ.card.choose (k - j) : ℝ)
  set F : ℕ → ℝ := fun j => Az A f j
  set G : ℕ → ℝ := fun j => Az Aᶜ g (k - j)
  have aE : ∑ X : Supp N k, f (X.1 ∩ A) * g (X.1 \ A) =
      ∑ j ∈ range (k + 1), (c j * aa j) * F j * G j := by
    rw [M_ A k (fun S T => f S * g T)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul_sum]
    change vy A f j * vy Aᶜ g (k - j) = _
    rw [M9, M9]; ring
  have aD : ∑ X : Supp N k, f (X.1 ∩ A) = ∑ j ∈ range (k + 1), (c j * aa j) * F j := by
    rw [M_ A k (fun S _ => f S)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
    rw [← Finset.mul_sum]
    change _ * vy A f j = _
    rw [M9]; ring
  have aF : ∑ X : Supp N k, g (X.1 \ A) = ∑ j ∈ range (k + 1), (c j * aa j) * G j := by
    rw [M_ A k (fun _ T => g T)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
    change (A.card.choose j : ℝ) * vy Aᶜ g (k - j) = _
    rw [M9]; ring
  have aA : (Fintype.card (Supp N k) : ℝ) = ∑ j ∈ range (k + 1), c j * aa j := by
    have := M_ A k (fun _ _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Finset.card_powersetCard] at this
    rw [this]
  have aB := bki (range (k + 1)) (fun j => c j * aa j) F G
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by
      intro i aM j aN aK aL
      have ar : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a * b → 0 < a ∧ 0 < b := by
        intro a b ay ak ag
        refine ⟨lt_of_le_of_ne ay fun h => ?_, lt_of_le_of_ne ak fun h => ?_⟩
        · rw [← h, zero_mul] at ag; exact lt_irrefl _ ag
        · rw [← h, mul_zero] at ag; exact lt_irrefl _ ag
      have al := ar _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) aK
      have an := ar _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) aL
      have ai : ∀ a b : ℕ, (0 : ℝ) < (a.choose b : ℝ) → b ≤ a := by
        intro a b h
        by_contra ak
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero] at h
        exact lt_irrefl _ h
      have aG := ai _ _ al.1
      have aI := ai _ _ an.1
      have aH := ai _ _ al.2
      have aJ := ai _ _ an.2
      rcases le_total i j with aj | aj
      · have aw : F i ≤ F j := MT A f ao aj aI
        have ax : G j ≤ G i := MT Aᶜ g aq (by omega) aH
        nlinarith
      · have aw : F j ≤ F i := MT A f ao aj aG
        have ax : G i ≤ G j := MT Aᶜ g aq (by omega) aJ
        nlinarith)
  unfold avg
  rw [aE, aD, aF, aA]
  set ab := ∑ j ∈ range (k + 1), c j * aa j
  rcases (Finset.sum_nonneg (s := range (k + 1)) (f := fun j => c j * aa j)
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).eq_or_lt with au | ah
  · have av : ab = 0 := au.symm
    rw [av]; simp
  rw [div_mul_div_comm, div_le_div_iff₀ ah (mul_pos ah ah)]
  calc (∑ j ∈ range (k + 1), c j * aa j * F j * G j) * (ab * ab)
      = ab * ((∑ j ∈ range (k + 1), c j * aa j) * ∑ j ∈ range (k + 1), c j * aa j * F j * G j) := by
        ring
    _ ≤ ab * ((∑ j ∈ range (k + 1), c j * aa j * F j) * ∑ j ∈ range (k + 1), c j * aa j * G j) :=
        mul_le_mul_of_nonneg_left aB ah.le
    _ = _ := by ring
theorem bkX (N k : ℕ) : NegAssoc N k := by
  intro ι _ _ aa φ an al
  classical
  suffices H : ∀ s : Finset ι,
      avg (fun X : Supp N k => ∏ b ∈ s, φ b (X.1.filter fun x => aa x = b)) ≤
        ∏ b ∈ s, avg (fun X : Supp N k => φ b (X.1.filter fun x => aa x = b)) from H univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    calc avg (fun _ : Supp N k => (1 : ℝ)) = prob (fun _ : Supp N k => True) := by simp [prob]
      _ ≤ 1 := ID _
  | insert ab s aj au =>
    set A : Finset (Fin N) := univ.filter fun x => aa x = ab
    have ai : ∀ X : Finset (Fin N), X.filter (fun x => aa x = ab) = X ∩ A := by
      intro X; ext x; simp [A]
    have ao : ∀ X : Finset (Fin N), ∀ b ∈ s,
        X.filter (fun x => aa x = b) = (X \ A).filter fun x => aa x = b := by
      intro X b ag; ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff, A, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ah, rfl⟩; exact ⟨⟨ah, fun h => aj (h ▸ ag)⟩, rfl⟩
      · rintro ⟨⟨ah, _⟩, rfl⟩; exact ⟨ah, rfl⟩
    set g : Finset (Fin N) → ℝ := fun Y => ∏ b ∈ s, φ b (Y.filter fun x => aa x = b)
    have ar : ∀ Y af, Y ⊆ af → g Y ≤ g af := fun Y af aq =>
      Finset.prod_le_prod₀ (fun b _ => an _ _) fun b _ => al b _ _ (Finset.filter_subset_filter _ aq)
    have ak : ∀ X : Finset (Fin N), ∏ b ∈ s, φ b (X.filter fun x => aa x = b) = g (X \ A) := by
      intro X; exact Finset.prod_congr rfl fun b ag => by rw [ao X b ag]
    simp only [Finset.prod_insert aj]
    calc avg (fun X : Supp N k => φ ab (X.1.filter fun x => aa x = ab) *
          ∏ b ∈ s, φ b (X.1.filter fun x => aa x = b))
        = avg (fun X : Supp N k => φ ab (X.1 ∩ A) * g (X.1 \ A)) := by
          congr 1; funext X; rw [ai, ak]
      _ ≤ avg (fun X : Supp N k => φ ab (X.1 ∩ A)) * avg (fun X : Supp N k => g (X.1 \ A)) :=
          bkV A k _ g (al ab) ar
      _ ≤ avg (fun X : Supp N k => φ ab (X.1.filter fun x => aa x = ab)) *
            ∏ b ∈ s, avg (fun X : Supp N k => φ b (X.1.filter fun x => aa x = b)) := by
          simp only [← ai, ← ak]
          exact mul_le_mul_of_nonneg_left au (avg_nonneg fun X => an _ _)
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
noncomputable def qG:ℝ:=493*66/(500*24704)
noncomputable def ym:ℝ:=1940197264201666001923366677339878521500948/2^160
theorem bkT:(gamgee128.n1-16)/2+1=8:=rfl
theorem aeA:gamgee128.n1.choose 8=5852925:=by decide
set_option exponentiation.threshold 2000000 in
theorem bkC:
 5852925^1000*1940197264201666001923366677339878521500948^8000*2^133701≤
  2^1280000:=Nat.le_of_ble_eq_true rfl
theorem bkZ (N R B:ℝ):(N*(R/B)^8)^1000=N^1000*R^8000/B^8000:=by
 ring
theorem aeL:
 (5852925:ℝ)*ym^8≤(2:ℝ)^(-(133701:ℝ)/1000):=by
 have ag:0<(2:ℝ)^(-(133701:ℝ)/1000):=Real.rpow_pos_of_pos (by norm_num) _
 have af:0≤(5852925:ℝ)*ym^8:=by unfold ym;positivity
 rw [←pow_le_pow_iff_left₀ af ag.le (by norm_num:(1000:ℕ)≠0)]
 have ab:((2:ℝ)^(-(133701:ℝ)/1000))^(1000:ℕ)=1/2^(133701:ℕ):=by
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg,Real.rpow_natCast]
 rw [ab]
 have aa:((5852925:ℝ)*ym^8)^(1000:ℕ)=
  (5852925^1000*1940197264201666001923366677339878521500948^8000:ℕ)/
   (2^1280000:ℕ):=by
  unfold ym
  rw [bkZ,←pow_mul]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.reduceMul]
 rw [aa,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
 have:=bkC
 exact_mod_cast (by push_cast;exact_mod_cast this:
  ((5852925^1000*1940197264201666001923366677339878521500948^8000:ℕ):ℝ)*
   (2:ℝ)^(133701:ℕ)≤((2^1280000:ℕ):ℝ))
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
variable (P:Params)
theorem aeC (d : Idx) {m : ℕ} (S : Fin m → Blk P) (x : PosX P) (j : Fin P.c) :
 cnt P d S x j ≤ if j ∈ active P d then m else 0 := by
 unfold cnt
 split_ifs
 · exact (Finset.card_filter_le _ _).trans (by simp)
 · exact le_rfl
theorem bkt (d : Idx) {m : ℕ} (S : Fin m → Blk P) (x : PosX P) :
 deg (cnt P d S x) ≤ m * (active P d).card := by
 unfold deg
 calc ∑ j, cnt P d S x j ≤ ∑ j, (if j ∈ active P d then m else 0) :=
  Finset.sum_le_sum fun j _ => aeC P d S x j
  _ = m * (active P d).card := by
   rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
theorem TV (d : Idx) {m : ℕ} (S : Fin m → Blk P) : wG P d S ≤ m * (active P d).card :=
 Finset.sup_le fun x _ => bkt P d S x
theorem bkR (d:Idx) {m:ℕ} (S:Fin m→Blk P) (k:Fin m) (j:Fin P.c):
 lost P d S k j≤2*P.wr:=by
 classical
 unfold lost
 have aa:(univ.filter fun x:PosX P=>x.1∈halfSet (S k j) x.2∧2≤deg (cnt P d S x))⊆
  (S k j).1.1×ˢ{(0:Fin 2)}∪(S k j).2.1×ˢ{(1:Fin 2)}:=by
  intro x ab
  obtain ⟨af,_⟩:=(Finset.mem_filter.mp ab).2
  obtain ⟨y,h⟩:=x
  fin_cases h<;>simp_all [halfSet]
 calc _≤_:=Finset.card_le_card aa
  _≤_:=Finset.card_union_le _ _
  _=2*P.wr:=by simp [(S k j).1.2,(S k j).2.2];ring
theorem T8 (d:Idx) {m:ℕ} (S:Fin m→Blk P):Tmax P d S≤2*P.wr:=
 Finset.sup_le fun aa _=>by
  split_ifs
  ·exact bkR P d S aa.1 aa.2
  ·exact Nat.zero_le _
theorem bkq: ∀k:ℕ,k<4→ ∀x:ℕ,x<8*k+1→
 ∃p∈BS (MY (8*k)),p.1<(x:ℤ)∧x≤p.2:=by decide
theorem bkN: ∀k:ℕ,k<4→ ∀x:ℕ,x<133→
 ∃p∈BS (M3 (8*k) 66),p.1<(x:ℤ)∧x≤p.2:=by decide
theorem ae1:FI gamgee128 8:=by
 intro d S
 have hact:(active gamgee128 d).card<4:=by
  have:=Finset.card_le_univ (active gamgee128 d)
  simp only [Fintype.card_fin] at this
  exact Nat.lt_succ_of_le this
 obtain ⟨aj,ah,aa,ab⟩:=bkN _ hact (Tmax gamgee128 d S)
  (Nat.lt_succ_of_le (T8 gamgee128 d S))
 obtain ⟨ak,ai,af,ag⟩:=bkq _ hact (wG gamgee128 d S)
  (Nat.lt_succ_of_le (TV gamgee128 d S))
 exact ⟨(aj,ak),List.mem_product.mpr ⟨ah,ai⟩,aa,ab,af,ag⟩
section
variable {q t:ℝ} (hq0:0≤q) (hq:q≤1/2) (ht:1<t)
include hq0 hq
theorem uw (aa l:ℕ):0≤pl q aa l∧pl q aa l≤1/2:=by
 have ab:0≤1-2*q:=by linarith
 have af:1-2*q≤1:=by linarith
 have a0:=pow_nonneg ab (2*aa-l)
 have ag:=pow_le_one₀ ab af (n:=2*aa-l)
 unfold pl
 constructor<;>linarith
omit hq0 hq in
theorem gO (ht:1<t) {p:ℝ} (aa:0≤p):0<bt t p:=by
 unfold bt
 have:=mul_nonneg (sub_nonneg.mpr ht.le) aa
 linarith
omit hq0 hq in
theorem T9 (ht:1<t) {p:ℝ} (aa:0≤p) (af:p≤1):0≤Vt t p∧Vt t p≤1/4:=by
 have ab:=gO ht aa
 unfold Vt
 constructor
 ·exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) aa) (by linarith)) (sq_nonneg _)
 ·rw [div_le_iff₀ (by positivity)]
  unfold bt
  nlinarith [sq_nonneg (t*p-(1-p))]
omit hq0 hq in
theorem bj4 (W:ℕ) {v:ℝ} (aa:0≤v) (ab:v≤1/2):0≤Mpk W v:=by
 unfold Mpk
 refine Finset.sum_nonneg fun i _=>mul_nonneg (mul_nonneg (by positivity) ?_) ?_
 ·exact pow_nonneg aa _
 ·exact pow_nonneg (by linarith) _
theorem Nc (aa:ℕ) (T:ℕ) (ht:1<t):0≤v0 q aa t T∧v0 q aa t T≤1/4:=by
 have a:=uw hq0 hq aa T
 have b:=uw hq0 hq aa 0
 have ab:=T9 ht a.1 (by linarith)
 have af:=T9 ht b.1 (by linarith)
 unfold v0
 exact ⟨le_min ab.1 af.1,(min_le_left _ _).trans ab.2⟩
theorem Uc (W:ℕ) (aa:ℕ) (T:ℕ) (ht:1<t):0≤base W q aa t T:=by
 have ab:=uw hq0 hq aa 0
 have af:=Nc hq0 hq aa T ht
 unfold base
 refine mul_nonneg (div_nonneg (pow_nonneg (gO ht ab.1).le _) (pow_nonneg (by linarith) _)) ?_
 refine le_min zero_le_one ?_
 exact div_nonneg (mul_nonneg (bj4 W af.1 (by linarith)) (by linarith)) (by linarith)
theorem TX (aa:ℕ) (ht:1<t):0≤Lch q aa t:=by
 unfold Lch
 exact div_nonneg (gO ht (uw hq0 hq aa 1).1).le (gO ht (uw hq0 hq aa 0).1).le
theorem aet (W aa T:ℕ) (ht:1<t):0≤Rch W q aa t T:=by
 have a:=uw hq0 hq aa T
 unfold Rch
 refine div_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) ?_) (gO ht a.1).le
 exact (gO ht (by linarith)).le
end
theorem MW {q:ℝ} (hq0:0≤q) (hq:q≤1/2):Lc P q:=
 fun _ T _ ht=>Uc hq0 hq _ _ T ht
theorem bkH {q t:ℝ} (hq0:0≤q) (hq:q≤1/2) (ht:1<t) (d:Idx) (T:ℕ)
 (c:Fin P.c→ℕ):0≤fpos P d q t T c:=by
 unfold fpos
 refine Finset.prod_nonneg fun τ _=>?_
 split_ifs
 ·refine pow_nonneg (mul_nonneg (pow_nonneg (TX hq0 hq _ ht) _) ?_) _
  have:=pow_nonneg (aet hq0 hq (Wd P d) P.wr T ht) (hit τ c)
  nlinarith
 ·exact zero_le_one
theorem aeD (d:Idx) {m:ℕ} (S:Fin m→Blk P) (x:PosX P):
 cnt P d S x∈cQ P d m:=by
 unfold cQ
 rw [Fintype.mem_piFinset]
 intro j
 have:=aeC P d S x j
 split_ifs at this⊢with h
 ·exact Finset.mem_range.mpr (Nat.lt_succ_of_le this)
 ·exact Finset.mem_singleton.mpr (Nat.le_zero.mp this)
theorem bkG (d:Idx) (m:ℕ) (q t:ℝ) (T D:ℕ) (c:Fin P.c→ℕ)
 (ab:c∈cQ P d m) (aa:deg c≤D):fpos P d q t T c≤da P d m q t T D c:=by
 classical
 unfold da
 refine Finset.le_fold_max _|>.mpr (Or.inr ⟨c,?_,le_rfl⟩)
 exact Finset.mem_filter.mpr ⟨ab,fun _=>le_rfl,aa⟩
theorem M4 {q:ℝ} (hq0:0≤q) (hq:q≤1/2) (m:ℕ):
 MR P q m:=by
 intro d T D t ht S aa
 refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Uc hq0 hq _ _ T ht) _)
 refine Finset.prod_le_prod₀ (fun x _=>bkH P hq0 hq ht d T _) fun x _=>?_
 exact bkG P d m q t T D _ (aeD P d S x)
  ((Finset.le_sup (f:=fun x=>deg (cnt P d S x)) (Finset.mem_univ x)).trans aa)
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
section
def NAP (α:Type*) [Fintype α] (ι:Type*) [Fintype ι] (β:Type*) [Preorder β]
 (R:α→ι→β):Prop:=
 ∀φ:ι→β→ℝ,(∀b v,0≤φ b v)→(∀b,Monotone (φ b))→
  avg (fun a=> ∏b,φ b (R a b))≤ ∏b,avg (fun a=>φ b (R a b))
variable {α α' ι β β' γ:Type*} [Fintype α] [Fintype α'] [Fintype ι] [Preorder β] [Preorder β']
 [Preorder γ]
theorem avg_equiv (e:α'≃α) (f:α→ℝ):avg (fun a=>f (e a))=avg f:=by
 unfold avg
 rw [Fintype.card_congr e,Equiv.sum_comp e f]
theorem avg_const [Nonempty α] (c:ℝ):avg (fun _:α=>c)=c:=by
 have h:=avg_const_mul (α:=α) c fun _=>1
 simp only [mul_one] at h
 rw [h,T_,mul_one]
theorem avg_sub (f g:α→ℝ):avg (fun a=>f a-g a)=avg f-avg g:=by
 unfold avg;rw [Finset.sum_sub_distrib,sub_div]
theorem NAP.T3 {R:α→ι→β} (h:NAP α ι β R) (M:ι→β→γ) (hM: ∀b,Monotone (M b)):
 NAP α ι γ (fun a b=>M b (R a b)):=
 fun φ aa ab=>h (fun b v=>φ b (M b v)) (fun b _=>aa b _) fun b=>(ab b).comp (hM b)
theorem NAP.TZ {R aa:α→ι→β} (h:NAP α ι β R) (ab: ∀a b,R a b=aa a b):
 NAP α ι β aa:=by
 obtain rfl:R=aa:=funext fun a=>funext fun b=>ab a b
 exact h
theorem NAP.bj5 {R:α→ι→β} (h:NAP α ι β R) (e:α'≃α):
 NAP α' ι β (fun a b=>R (e a) b):=by
 intro φ aa ab
 calc avg (fun a=> ∏b,φ b (R (e a) b))=avg (fun a=> ∏b,φ b (R a b)):=
  avg_equiv e (fun a=> ∏b,φ b (R a b))
  _≤ ∏b,avg (fun a=>φ b (R a b)):=h φ aa ab
  _= ∏b,avg (fun a=>φ b (R (e a) b)):=
   Finset.prod_congr rfl fun b _=>(avg_equiv e (fun a=>φ b (R a b))).symm
theorem NAP.aeq {R:α→ι→β} {ab:α'→ι→β'} (h:NAP α ι β R) (ak:NAP α' ι β' ab):
 NAP (α×α') ι (β×β') (fun p b=>(R p.1 b,ab p.2 b)):=by
 intro φ ag ah
 have al: ∀b v,0≤avg (fun aa=>φ b (v,ab aa b)):=fun b v=>avg_nonneg fun aa=>ag b _
 have an: ∀b,Monotone (fun v=>avg (fun aa=>φ b (v,ab aa b))):=fun b v w af=>
  avg_mono fun aa=>ah b (Prod.mk_le_mk.mpr ⟨af,le_rfl⟩)
 have ao: ∀a,avg (fun aa=> ∏b,φ b (R a b,ab aa b))≤
  ∏b,avg (fun aa=>φ b (R a b,ab aa b)):=fun a=>
  ak (fun b ar=>φ b (R a b,ar)) (fun b _=>ag b _)
   (fun b _ _ af=>ah b (Prod.mk_le_mk.mpr ⟨le_rfl,af⟩))
 have aq:=h (fun b v=>avg (fun aa=>φ b (v,ab aa b))) al an
 have ai:=avg_prod (fun p:α×α'=> ∏b,φ b (R p.1 b,ab p.2 b))
 have aj: ∀b,avg (fun p:α×α'=>φ b (R p.1 b,ab p.2 b))=
  avg (fun a=>avg (fun aa=>φ b (R a b,ab aa b))):=fun b=>
  avg_prod (fun p:α×α'=>φ b (R p.1 b,ab p.2 b))
 rw [ai,Finset.prod_congr rfl fun b _=>aj b]
 exact (avg_mono ao).trans aq
def aeG (m:ℕ):(Fin (m+1)→α)≃α×(Fin m→α) where
 toFun A:=(A 0,Fin.tail A)
 invFun p:=Fin.cons p.1 p.2
 left_inv A:=Fin.cons_self_tail A
 right_inv p:=by simp
theorem NAP.T6 {R : α → ι → β} (h : NAP α ι β R) :
 ∀ m : ℕ, NAP (Fin m → α) ι (Fin m → β) (fun A b k => R (A k) b)
 | 0 => by
  intro φ _ _
  have ab : ∀ f : (Fin 0 → α) → ℝ, avg f = f default := fun f => by simp [avg]
  simp only [ab]
  exact le_rfl
 | m + 1 => by
  have af := (h.aeq (NAP.T6 h m)).T3
   (fun _ (v : β × (Fin m → β)) => (Fin.cons v.1 v.2 : Fin (m + 1) → β))
   (fun _ _ _ aa => Fin.cons_le_cons.mpr ⟨aa.1, aa.2⟩)
  refine (af.bj5 (aeG m)).TZ fun A b => ?_
  funext k
  refine Fin.cases ?_ (fun i => ?_) k <;> simp [aeG, Fin.tail]
theorem aeU (N k:ℕ) {ι:Type} [Fintype ι] [DecidableEq ι] (aa:Fin N→ι):
 NAP (Supp N k) ι (Finset (Fin N)) (fun X b=>X.1.filter fun x=>aa x=b):=
 fun φ ab af=>bkX N k aa φ ab fun b _ _ ag=>af b ag
end
theorem Iz {Ω A:Type*} [Fintype Ω] [Fintype A] [Nonempty A] (ab:Ω→A)
 (aa:Ω→A→Ω) (af: ∀S a,ab (aa S a)=a) (ag: ∀S a b,aa (aa S a) b=aa S b)
 (ah: ∀S,aa S (ab S)=S) (F:Ω→ℝ):
 avg F=avg fun a=>avg fun S=>F (aa S a):=by
 let e:Ω×A≃Ω×A:=
  {toFun:=fun p=>(aa p.1 p.2,ab p.1)
   invFun:=fun p=>(aa p.1 p.2,ab p.1)
   left_inv:=fun p=>by simp [af,ag,ah]
   right_inv:=fun p=>by simp [af,ag,ah]}
 have ai:avg (fun p:Ω×A=>F (aa p.1 p.2))=avg (fun p:Ω×A=>F p.1):=by
  unfold avg;congr 1;exact Fintype.sum_equiv e _ _ fun p=>rfl
 calc avg F=avg (fun p:Ω×A=>F p.1):=by rw [yo];simp only [avg_const]
  _=avg (fun p:Ω×A=>F (aa p.1 p.2)):=ai.symm
  _=avg fun a=>avg fun S=>F (aa S a):=yo _
variable {P:Params}
def d9 {m:ℕ} (S:Fin m→Blk P) (aa:Fin m) (ab:Fin P.c) (σ:Col P):Fin m→Blk P:=
 Function.update S aa (Function.update (S aa) ab σ)
theorem Nb {m:ℕ} (S:Fin m→Blk P) (ab:Fin m) (aa:Fin P.c) (σ:Col P):
 d9 S ab aa σ ab aa=σ:=by simp [d9]
theorem MV [Nonempty (Col P)] {m:ℕ} (ab:Fin m) (aa:Fin P.c)
 (F:(Fin m→Blk P)→ℝ):
 avg F=avg fun σ:Col P=>avg fun S=>F (d9 S ab aa σ):=
 Iz (fun S=>S ab aa) (fun S σ=>d9 S ab aa σ) (by intro S a;simp [d9])
  (by intro S a b;simp [d9]) (by intro S;simp [d9]) F
theorem aeP {m:ℕ} (S:Fin m→Blk P) (ab:Fin m) (aa:Fin P.c) (σ:Col P)
 (x:PosX P) (k:Fin m) (j:Fin P.c):
 (x.1∈halfSet (d9 S ab aa σ k j) x.2)=
  (if k=ab∧j=aa then x.1∈halfSet σ x.2 else x.1∈halfSet (S k j) x.2):=by
 by_cases ag:k=ab
 ·subst ag
  by_cases af:j=aa
  ·subst af;simp [d9]
  ·simp [d9,af]
 ·simp [d9,ag]
theorem aev {m : ℕ} (φ : Fin P.c → (Fin m → Col P) → ℝ) :
 avg (fun S : Fin m → Blk P => ∏ j, φ j (fun k => S k j)) = ∏ j, avg (φ j) :=
 (avg_equiv (Equiv.piComm fun (_ : Fin m) (_ : Fin P.c) => Col P)
  (fun U : Fin P.c → Fin m → Col P => ∏ j, φ j (U j))).trans (FL φ)
variable (P)
theorem bkW:NAP (Col P) (PosX P) Prop (fun s x=>x.1∈halfSet s x.2):=by
 have h:=(aeU P.n P.wr (fun y=>((y,0):PosX P))).aeq
  (aeU P.n P.wr (fun y=>((y,1):PosX P)))
 refine (h.T3
  (fun x (v:Finset (Fin P.n)×Finset (Fin P.n))=>x.1∈(if x.2=0 then v.1 else v.2))
  (fun x v w ab=>?_)).TZ fun s x=>?_
 ·intro aa
  split_ifs at aa⊢
  ·exact ab.1 aa
  ·exact ab.2 aa
 ·obtain ⟨y,h⟩:=x
  fin_cases h<;>simp [halfSet]
theorem aeT (m:ℕ):NAP (Fin m→Blk P) (PosX P) (Fin m→Fin P.c→Prop)
 (fun S x k j=>x.1∈halfSet (S k j) x.2):=
 ((bkW P).T6 P.c).T6 m
open Classical in
noncomputable def FM (d:Idx) {m:ℕ} (b:Fin m→Fin P.c→Prop):Fin P.c→ℕ:=fun j=>
 if j∈active P d then (univ.filter fun k=>b k j).card else 0
theorem bkl (d:Idx) (m:ℕ):Monotone (FM P d (m:=m)):=by
 intro b af ab j
 unfold FM
 split_ifs
 ·refine card_le_card fun k aa=>?_
  simp only [mem_filter,mem_univ,true_and] at aa⊢
  exact ab k j aa
 ·exact le_rfl
theorem aeB (d:Idx) {m:ℕ} (S:Fin m→Blk P) (x:PosX P):
 cnt P d S x=FM P d (fun k j=>x.1∈halfSet (S k j) x.2):=by
 funext j
 unfold cnt FM
 by_cases aa:j∈active P d<;>simp [aa]
theorem aeH:Monotone (@deg P):=fun _ _ h=>Finset.sum_le_sum fun j _=>h j
theorem bkI (d:Idx) (m:ℕ) (q t:ℝ) (T D:ℕ):Monotone (da P d m q t T D):=by
 intro c af ab
 unfold da
 refine (Finset.fold_max_le _).mpr ⟨Finset.le_fold_max _|>.mpr (Or.inl le_rfl),fun x aa=>?_⟩
 refine Finset.le_fold_max _|>.mpr (Or.inr ⟨x,?_,le_rfl⟩)
 simp only [mem_filter] at aa⊢
 exact ⟨aa.1,fun j=>(aa.2.1 j).trans (ab j),aa.2.2⟩
theorem aeR (d:Idx) {m:ℕ} (F:(Fin m→Blk P)→(Fin m→Blk P))
 (af:NAP (Fin m→Blk P) (PosX P) (Fin m→Fin P.c→Prop)
  (fun S x k j=>x.1∈halfSet (F S k j) x.2))
 (h:PosX P→(Fin P.c→ℕ)→ℝ) (aa: ∀x c,0≤h x c) (ab: ∀x,Monotone (h x)):
 avg (fun S=> ∏x,h x (cnt P d (F S) x))≤ ∏x,avg (fun S=>h x (cnt P d (F S) x)):=by
 simp only [aeB]
 exact af (fun x b=>h x (FM P d b)) (fun x b=>aa x _)
  fun x=>(ab x).comp (bkl P d m)
theorem aeQ (d:Idx) {m:ℕ} (h:PosX P→(Fin P.c→ℕ)→ℝ) (aa: ∀x c,0≤h x c)
 (ab: ∀x,Monotone (h x)):
 avg (fun S:Fin m→Blk P=> ∏x,h x (cnt P d S x))≤
  ∏x,avg (fun S:Fin m→Blk P=>h x (cnt P d S x)):=
 aeR P d id (aeT P m) h aa ab
theorem aeS (d:Idx) {m:ℕ} (ab:Fin m) (aa:Fin P.c) (σ:Col P)
 (h:PosX P→(Fin P.c→ℕ)→ℝ) (ag: ∀x c,0≤h x c) (ah: ∀x,Monotone (h x)):
 avg (fun S:Fin m→Blk P=> ∏x,h x (cnt P d (d9 S ab aa σ) x))≤
  ∏x,avg (fun S:Fin m→Blk P=>h x (cnt P d (d9 S ab aa σ) x)):=by
 refine aeR P d (fun S=>d9 S ab aa σ) ?_ h ag ah
 refine ((aeT P m).T3 (fun x b k j=>if k=ab∧j=aa then x.1∈halfSet σ x.2 else b k j)
  (fun x b aj ai k j=>?_)).TZ fun S x=>?_
 ·by_cases af:k=ab∧j=aa
  ·simp only [af,and_self,ite_true];exact le_rfl
  ·simp only [af,ite_false];exact ai k j
 ·funext k j
  rw [aeP]
section
variable {α:Type*} [Fintype α] (p:α→Prop) [DecidablePred p]
noncomputable def BT {m:ℕ} (K:Finset (Fin m)) (k:Fin m) (a:α):ℝ:=
 if k∈K then (if p a then 1 else 0) else (if p a then 0 else 1)
theorem bk6 {m : ℕ} (K : Finset (Fin m)) (T : Fin m → α) :
    ∏ k, BT p K k (T k) = if K = univ.filter (fun k => p (T k)) then 1 else 0 := by
  unfold BT
  split_ifs with hK
  · refine Finset.prod_eq_one fun k _ => ?_
    subst hK
    by_cases hk : p (T k) <;> simp [hk]
  · obtain ⟨k, hk⟩ : ∃ k, ¬ (k ∈ K ↔ p (T k)) := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hK (by ext k; simp [hc k])
    refine Finset.prod_eq_zero (mem_univ k) ?_
    by_cases h1 : k ∈ K <;> by_cases h2 : p (T k) <;> simp_all
theorem aew [Nonempty α] {v : ℝ} (af : avg (fun a => if p a then (1 : ℝ) else 0) = v)
    {m c : ℕ} (𝒦 : Finset (Finset (Fin m))) (ak : ∀ K ∈ 𝒦, K.card = c) :
    avg (fun T : Fin m → α => if (univ.filter fun k => p (T k)) ∈ 𝒦 then (1 : ℝ) else 0) =
      𝒦.card * (v ^ c * (1 - v) ^ (m - c)) := by
  have ai : ∀ (K : Finset (Fin m)) (k : Fin m), avg (BT p K k) = if k ∈ K then v else 1 - v := by
    intro K k
    unfold BT
    by_cases ab : k ∈ K
    · simp only [ab, ite_true]; exact af
    · simp only [ab, ite_false]
      calc avg (fun a => if p a then (0 : ℝ) else 1)
          = avg (fun a => (1 : ℝ) - (if p a then 1 else 0)) := by
            congr 1; funext a; by_cases h : p a <;> simp [h]
        _ = 1 - v := by rw [avg_sub, avg_const, af]
  have aj : ∀ K ∈ 𝒦, ∏ k, avg (BT p K k) = v ^ c * (1 - v) ^ (m - c) := by
    intro K ah
    simp only [ai]
    rw [Finset.prod_ite, prod_const, prod_const]
    have aa : (univ.filter fun k : Fin m => k ∈ K).card = K.card := by simp
    have ag : (univ.filter fun k : Fin m => ¬ k ∈ K).card = m - K.card := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
        (p := fun k => k ∈ K)
      rw [aa, card_univ, Fintype.card_fin] at this; omega
    rw [aa, ag, ak K ah]
  calc avg (fun T : Fin m → α => if (univ.filter fun k => p (T k)) ∈ 𝒦 then (1 : ℝ) else 0)
      = avg (fun T : Fin m → α => ∑ K ∈ 𝒦, ∏ k, BT p K k (T k)) := by
        congr 1; funext T
        simp only [bk6]
        rw [Finset.sum_ite_eq']
    _ = ∑ K ∈ 𝒦, ∏ k, avg (BT p K k) := by
        rw [avg_finset_sum]; exact Finset.sum_congr rfl fun K _ => FL (BT p K)
    _ = 𝒦.card * (v ^ c * (1 - v) ^ (m - c)) := by
        rw [Finset.sum_congr rfl aj, sum_const, nsmul_eq_mul]
theorem aey {N:ℕ} (y:Fin N) (c:ℕ):
 (((univ:Finset (Fin N)).powersetCard c).filter (fun K=>y∈K)).card*N=
  N.choose c*c:=by
 rcases c with _|c
 ·simp
 obtain ⟨ab,rfl⟩: ∃ab,N=ab+1:=⟨N-1,by have:=y.pos;omega⟩
 have af:(((univ:Finset (Fin (ab+1))).powersetCard (c+1)).filter
  (fun K=>y∈K)).card=((univ.erase y).powersetCard c).card:=by
  refine Finset.card_bij' (fun K _=>K.erase y) (fun K _=>insert y K) ?_ ?_ ?_ ?_
  ·intro K aa
   simp only [mem_filter,mem_powersetCard] at aa⊢
   refine ⟨Finset.erase_subset_erase _ aa.1.1,?_⟩
   rw [card_erase_of_mem aa.2,aa.1.2];rfl
  ·intro K aa
   simp only [mem_filter,mem_powersetCard] at aa⊢
   have ag:y∉K:=fun h=>by simpa using aa.1 h
   exact ⟨⟨subset_univ _,by rw [card_insert_of_notMem ag,aa.2]⟩,mem_insert_self _ _⟩
  ·intro K aa
   simp only [mem_filter] at aa
   exact insert_erase aa.2
  ·intro K aa
   simp only [mem_powersetCard] at aa
   exact erase_insert fun h=>by simpa using aa.1 h
 rw [af,card_powersetCard,card_erase_of_mem (mem_univ y),card_univ,Fintype.card_fin,
  Nat.add_sub_cancel,mul_comm,Nat.add_one_mul_choose_eq]
theorem bka [Nonempty α] {v:ℝ} (ab:avg (fun a=>if p a then (1:ℝ) else 0)=v)
 (m c:ℕ):
 avg (fun T:Fin m→α=>if (univ.filter fun k=>p (T k)).card=c then (1:ℝ) else 0)=
  m.choose c*v^c*(1-v)^(m-c):=by
 have h:=aew p ab ((univ:Finset (Fin m)).powersetCard c)
  (fun K aa=>(mem_powersetCard.mp aa).2)
 rw [card_powersetCard,card_univ,Fintype.card_fin,←mul_assoc] at h
 rw [←h]
 congr 1;funext T
 simp [mem_powersetCard]
theorem bkb [Nonempty α] {v:ℝ} (ai:avg (fun a=>if p a then (1:ℝ) else 0)=v)
 {m:ℕ} (aa:Fin m) (c:ℕ):
 avg (fun T:Fin m→α=>(if (univ.filter fun k=>p (T k)).card=c then (1:ℝ) else 0)*
  (if p (T aa) then 1 else 0))*m=
  m.choose c*v^c*(1-v)^(m-c)*c:=by
 have h:=aew p ai
  (((univ:Finset (Fin m)).powersetCard c).filter (fun K=>aa∈K))
  (fun K ag=>(mem_powersetCard.mp (mem_filter.mp ag).1).2)
 have ah:((((univ:Finset (Fin m)).powersetCard c).filter (fun K=>aa∈K)).card:ℝ)*
  m=m.choose c*c:=by exact_mod_cast aey aa c
 have e:avg (fun T:Fin m→α=>
  (if (univ.filter fun k=>p (T k)).card=c then (1:ℝ) else 0)*
  (if p (T aa) then 1 else 0))=
  avg (fun T:Fin m→α=>if (univ.filter fun k=>p (T k))∈
   ((univ:Finset (Fin m)).powersetCard c).filter (fun K=>aa∈K) then (1:ℝ) else 0):=by
  congr 1;funext T
  by_cases ab:(univ.filter fun k=>p (T k)).card=c<;>by_cases af:p (T aa)<;>
   simp [ab,af,mem_powersetCard]
 rw [e,h]
 linear_combination (v^c*(1-v)^(m-c))*ah
end
theorem BU {n w:ℕ} (h:w≤n):Nonempty (Supp n w):=by
 obtain ⟨t,ht⟩:=(Finset.powersetCard_nonempty (s:=(univ:Finset (Fin n))) (n:=w)).mpr
  (by simpa using h)
 exact ⟨⟨t,(mem_powersetCard.mp ht).2⟩⟩
theorem bke {n w:ℕ} (ah:w≤n) (y:Fin n):
 avg (fun X:Supp n w=>if y∈X.1 then (1:ℝ) else 0)=w/n:=by
 have af:(n:ℝ)≠0:=Nat.cast_ne_zero.mpr (by have:=y.pos;omega)
 have aa:(n.choose w:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.choose_pos ah).ne'
 have ab:(Fintype.card (Supp n w):ℝ)=n.choose w:=by
  have h:=IE (N:=n) w (fun _=>(1:ℝ))
  rw [sum_const,sum_const,card_univ,card_powersetCard,card_univ,Fintype.card_fin] at h
  simpa using h
 have ag:(∑X:Supp n w,if y∈X.1 then (1:ℝ) else 0)=
  (((univ:Finset (Fin n)).powersetCard w).filter (fun K=>y∈K)).card:=by
  rw [IE w (fun K=>if y∈K then (1:ℝ) else 0),Finset.natCast_card_filter]
 have ai:((((univ:Finset (Fin n)).powersetCard w).filter (fun K=>y∈K)).card:ℝ)*n=
  n.choose w*w:=by exact_mod_cast aey y w
 unfold avg
 rw [ag,ab,div_eq_div_iff aa af,ai,mul_comm]
theorem MU (aa:P.wr≤P.n) (x:PosX P):
 avg (fun s:Col P=>if x.1∈halfSet s x.2 then (1:ℝ) else 0)=dA P:=by
 haveI:=BU aa
 obtain ⟨y,h⟩:=x
 rw [avg_prod]
 fin_cases h<;>simp [halfSet,avg_const,bke aa,dA]
theorem bkp {d : Idx} {m : ℕ} {c : Fin P.c → ℕ} (aa : c ∈ cQ P d m) (j : Fin P.c) :
 c j ≤ m := by
 unfold cQ at aa
 have := Fintype.mem_piFinset.mp aa j
 split_ifs at this
 · exact Nat.lt_succ_iff.mp (mem_range.mp this)
 · rw [mem_singleton.mp this]; exact Nat.zero_le _
theorem aeu (af : P.wr ≤ P.n) (d : Idx) (m : ℕ) (x : PosX P) (c : Fin P.c → ℕ)
    (ab : c ∈ cQ P d m) (j : Fin P.c) :
    avg (fun T : Fin m → Col P =>
        if (if j ∈ active P d then (univ.filter fun k => x.1 ∈ halfSet (T k) x.2).card else 0)
          = c j then (1 : ℝ) else 0) =
      if j ∈ active P d then (m.choose (c j) : ℝ) * dA P ^ c j * (1 - dA P) ^ (m - c j)
      else 1 := by
  haveI := BU af
  by_cases aa : j ∈ active P d
  · simp only [aa, ite_true]
    exact bka (fun s : Col P => x.1 ∈ halfSet s x.2) (MU P af x) m (c j)
  · have ag : c j = 0 := by
      unfold cQ at ab
      have := Fintype.mem_piFinset.mp ab j
      rwa [if_neg aa, mem_singleton] at this
    simp [aa, ag, avg_const]
theorem bkK (d:Idx) {m:ℕ} (S:Fin m→Blk P) (x:PosX P) (c:Fin P.c→ℕ):
 (∏j,if cnt P d S x j=c j then (1:ℝ) else 0)=if cnt P d S x=c then 1 else 0:=by
 by_cases aa:cnt P d S x=c
 ·rw [if_pos aa];exact Finset.prod_eq_one fun j _=>by simp [aa]
 ·rw [if_neg aa]
  obtain ⟨j,ab⟩: ∃j,cnt P d S x j≠c j:=by
   by_contra h;simp only [ne_eq,not_exists,not_not] at h;exact aa (funext h)
  exact Finset.prod_eq_zero (mem_univ j) (by simp [ab])
theorem ae5 (d:Idx) {m:ℕ} (S:Fin m→Blk P) (x:PosX P)
 (h:(Fin P.c→ℕ)→ℝ):
 h (cnt P d S x)=
  ∑c∈cQ P d m,h c* ∏j,(if cnt P d S x j=c j then (1:ℝ) else 0):=by
 simp only [bkK,mul_ite,mul_one,mul_zero]
 rw [Finset.sum_ite_eq]
 simp [aeD]
theorem law (af : P.wr ≤ P.n) (d : Idx) (m : ℕ) (x : PosX P) (h : (Fin P.c → ℕ) → ℝ) :
    avg (fun S : Fin m → Blk P => h (cnt P d S x)) = ∑ c ∈ cQ P d m, dd P d m c * h c := by
  have ab : ∀ c ∈ cQ P d m, avg (fun S : Fin m → Blk P =>
      ∏ j, (if cnt P d S x j = c j then (1 : ℝ) else 0)) = dd P d m c := by
    intro c aa
    refine (aev (fun j (T : Fin m → Col P) =>
      if (if j ∈ active P d then (univ.filter fun k => x.1 ∈ halfSet (T k) x.2).card else 0)
        = c j then (1 : ℝ) else 0)).trans ?_
    rw [Finset.prod_congr rfl fun j _ => aeu P af d m x c aa j, Finset.prod_ite_mem,
      univ_inter]
    rfl
  calc avg (fun S : Fin m → Blk P => h (cnt P d S x))
      = avg (fun S : Fin m → Blk P => ∑ c ∈ cQ P d m,
          h c * ∏ j, (if cnt P d S x j = c j then (1 : ℝ) else 0)) := by
        congr 1; funext S; exact ae5 P d S x h
    _ = ∑ c ∈ cQ P d m, h c * avg (fun S : Fin m → Blk P =>
          ∏ j, (if cnt P d S x j = c j then (1 : ℝ) else 0)) := by
        rw [avg_finset_sum]; simp only [avg_const_mul]
    _ = ∑ c ∈ cQ P d m, dd P d m c * h c :=
        Finset.sum_congr rfl fun c aa => by rw [ab c aa, mul_comm]
theorem FQ (ag:0<P.wr) (af:P.wr<P.n):0<dA P∧dA P<1:=by
 unfold dA
 have aa:(0:ℝ)<P.n:=by exact_mod_cast (by omega:0<P.n)
 have ab:(0:ℝ)<P.wr:=by exact_mod_cast ag
 exact ⟨div_pos ab aa,(div_lt_one aa).mpr (by exact_mod_cast af)⟩
theorem Ug (an : 0 < P.wr) (af : P.wr < P.n) (d : Idx) (m : ℕ) (ak : 0 < m) (x : PosX P)
    (ab : Fin m) (aa : Fin P.c) (aj : aa ∈ active P d) (h : (Fin P.c → ℕ) → ℝ) :
    avg (fun S : Fin m → Blk P =>
        h (cnt P d S x) * (if x.1 ∈ halfSet (S ab aa) x.2 then (1 : ℝ) else 0)) =
      dA P * ∑ c ∈ cQ P d m, dK P d m aa c * h c := by
  haveI := BU af.le
  have aq : dA P ≠ 0 := (FQ P an af).1.ne'
  have al : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ak.ne'
  have ai : ∀ c ∈ cQ P d m, avg (fun S : Fin m → Blk P =>
      (∏ j, (if cnt P d S x j = c j then (1 : ℝ) else 0)) *
        (if x.1 ∈ halfSet (S ab aa) x.2 then (1 : ℝ) else 0)) = dA P * dK P d m aa c := by
    intro c ag
    have ao : ∀ j, avg (fun T : Fin m → Col P =>
        (if (if j ∈ active P d then (univ.filter fun k => x.1 ∈ halfSet (T k) x.2).card else 0)
          = c j then (1 : ℝ) else 0) *
        (if j = aa then (if x.1 ∈ halfSet (T ab) x.2 then 1 else 0) else 1)) =
        (if j ∈ active P d then (m.choose (c j) : ℝ) * dA P ^ c j * (1 - dA P) ^ (m - c j)
          else 1) * (if j = aa then (c aa : ℝ) / m else 1) := by
      intro j
      by_cases ah : j = aa
      · rw [ah]
        simp only [aj, eq_self_iff_true, ite_true]
        have := bkb (fun s : Col P => x.1 ∈ halfSet s x.2) (MU P af.le x) ab
          (c aa)
        rw [mul_div_assoc', eq_div_iff al]
        exact this
      · simp only [ah, ite_false, mul_one]
        exact aeu P af.le d m x c ag j
    calc avg (fun S : Fin m → Blk P =>
          (∏ j, (if cnt P d S x j = c j then (1 : ℝ) else 0)) *
            (if x.1 ∈ halfSet (S ab aa) x.2 then (1 : ℝ) else 0))
        = avg (fun S : Fin m → Blk P => ∏ j,
            ((if (if j ∈ active P d then (univ.filter fun k => x.1 ∈ halfSet (S k j) x.2).card
              else 0) = c j then (1 : ℝ) else 0) *
            (if j = aa then (if x.1 ∈ halfSet (S ab j) x.2 then 1 else 0) else 1))) := by
          congr 1; funext S
          rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (mem_univ aa)]
          try rfl
      _ = ∏ j, avg (fun T : Fin m → Col P =>
            (if (if j ∈ active P d then (univ.filter fun k => x.1 ∈ halfSet (T k) x.2).card
              else 0) = c j then (1 : ℝ) else 0) *
            (if j = aa then (if x.1 ∈ halfSet (T ab) x.2 then 1 else 0) else 1)) :=
          aev (fun j (T : Fin m → Col P) =>
            (if (if j ∈ active P d then (univ.filter fun k => x.1 ∈ halfSet (T k) x.2).card
              else 0) = c j then (1 : ℝ) else 0) *
            (if j = aa then (if x.1 ∈ halfSet (T ab) x.2 then 1 else 0) else 1))
      _ = ∏ j, ((if j ∈ active P d then
              (m.choose (c j) : ℝ) * dA P ^ c j * (1 - dA P) ^ (m - c j) else 1) *
            (if j = aa then (c aa : ℝ) / m else 1)) := Finset.prod_congr rfl fun j _ => ao j
      _ = dd P d m c * ((c aa : ℝ) / m) := by
          rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, univ_inter, Finset.prod_ite_eq',
            if_pos (mem_univ _)]
          rfl
      _ = dA P * dK P d m aa c := by
          unfold dK; field_simp
  calc avg (fun S : Fin m → Blk P =>
        h (cnt P d S x) * (if x.1 ∈ halfSet (S ab aa) x.2 then (1 : ℝ) else 0))
      = avg (fun S : Fin m → Blk P => ∑ c ∈ cQ P d m,
          h c * ((∏ j, (if cnt P d S x j = c j then (1 : ℝ) else 0)) *
            (if x.1 ∈ halfSet (S ab aa) x.2 then (1 : ℝ) else 0))) := by
        congr 1; funext S
        rw [ae5 P d S x h, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ c ∈ cQ P d m, h c * (dA P * dK P d m aa c) := by
        rw [avg_finset_sum]; simp only [avg_const_mul]
        exact Finset.sum_congr rfl fun c ag => by rw [ai c ag]
    _ = dA P * ∑ c ∈ cQ P d m, dK P d m aa c * h c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
theorem aex {α:Type*} [Fintype α] (f:α→ℝ) (c:ℝ):
 avg (fun a=>f a*c)=avg f*c:=by
 rw [show (fun a=>f a*c)=fun a=>c*f a from funext fun a=>mul_comm _ _,avg_const_mul,
  mul_comm]
theorem aes (d : Idx) (m : ℕ) (aa : 0 < m) (af : dA P ≠ 0) (ag : 1 - dA P ≠ 0)
 (j : Fin P.c) (c : Fin P.c → ℕ) :
 dd P d m c = dA P * dK P d m j c + (1 - dA P) * ed P d m j c := by
 have ab : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr aa.ne'
 unfold dK ed
 field_simp
 ring
theorem aeO (ak : 0 < P.wr) (ah : P.wr < P.n) (d : Idx) (m : ℕ) (aj : 0 < m)
    (x : PosX P) (ag : Fin m) (aa : Fin P.c) (al : aa ∈ active P d) (σ : Col P)
    (h : (Fin P.c → ℕ) → ℝ) :
    avg (fun S : Fin m → Blk P => h (cnt P d (d9 S ag aa σ) x)) =
      if x.1 ∈ halfSet σ x.2 then ∑ c ∈ cQ P d m, dK P d m aa c * h c
      else ∑ c ∈ cQ P d m, ed P d m aa c * h c := by
  haveI := BU ah.le
  obtain ⟨ao, aq⟩ := FQ P ak ah
  set G : Prop → ℝ := fun β => avg (fun S : Fin m → Blk P => h (FM P d
    (fun k j => if k = ag ∧ j = aa then β else x.1 ∈ halfSet (S k j) x.2))) with hG
  have ai : ∀ ab : Col P, avg (fun S : Fin m → Blk P => h (cnt P d (d9 S ag aa ab) x)) =
      G (x.1 ∈ halfSet ab x.2) := by
    intro ab
    simp only [hG, aeB, aeP]
  have an : avg (fun ab : Col P => if x.1 ∈ halfSet ab x.2 then (1 : ℝ) else 0) = dA P :=
    MU P ah.le x
  have ay : avg (fun ab : Col P => if x.1 ∈ halfSet ab x.2 then (0 : ℝ) else 1) = 1 - dA P := by
    calc avg (fun ab : Col P => if x.1 ∈ halfSet ab x.2 then (0 : ℝ) else 1)
        = avg (fun ab : Col P => (1 : ℝ) - if x.1 ∈ halfSet ab x.2 then 1 else 0) := by
          congr 1; funext ab; by_cases af : x.1 ∈ halfSet ab x.2 <;> simp [af]
      _ = 1 - dA P := by rw [avg_sub, avg_const, an]
  have ax : G True * dA P = dA P * ∑ c ∈ cQ P d m, dK P d m aa c * h c := by
    rw [← Ug P ak ah d m aj x ag aa al h, MV ag aa, ← an, ← avg_const_mul]
    congr 1; funext ab
    simp only [Nb, aex, ai]
    by_cases af : x.1 ∈ halfSet ab x.2 <;> simp [af]
  have aw : G False * (1 - dA P) = (1 - dA P) * ∑ c ∈ cQ P d m, ed P d m aa c * h c := by
    have ar : avg (fun S : Fin m → Blk P =>
        h (cnt P d S x) * (if x.1 ∈ halfSet (S ag aa) x.2 then (0 : ℝ) else 1)) =
        G False * (1 - dA P) := by
      rw [MV ag aa, ← ay, ← avg_const_mul]
      congr 1; funext ab
      simp only [Nb, aex, ai]
      by_cases af : x.1 ∈ halfSet ab x.2 <;> simp [af]
    have au : avg (fun S : Fin m → Blk P =>
        h (cnt P d S x) * (if x.1 ∈ halfSet (S ag aa) x.2 then (0 : ℝ) else 1)) =
        ∑ c ∈ cQ P d m, dd P d m c * h c - dA P * ∑ c ∈ cQ P d m, dK P d m aa c * h c := by
      rw [← law P ah.le d m x h, ← Ug P ak ah d m aj x ag aa al h, ← avg_sub]
      congr 1; funext S
      by_cases af : x.1 ∈ halfSet (S ag aa) x.2 <;> simp [af]
    have av : ∑ c ∈ cQ P d m, dd P d m c * h c =
        dA P * ∑ c ∈ cQ P d m, dK P d m aa c * h c +
          (1 - dA P) * ∑ c ∈ cQ P d m, ed P d m aa c * h c := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [aes P d m aj ao.ne' (sub_pos.mpr aq).ne' aa c]; ring
    rw [← ar, au, av]; ring
  rw [ai σ]
  by_cases af : x.1 ∈ halfSet σ x.2
  · rw [if_pos af, eq_true af]
    exact mul_right_cancel₀ ao.ne' (ax.trans (mul_comm _ _))
  · rw [if_neg af, eq_false af]
    exact mul_right_cancel₀ (sub_pos.mpr aq).ne' (aw.trans (mul_comm _ _))
theorem T7 (aa:0≤dA P∧dA P≤1) (d:Idx) (m:ℕ) (c:Fin P.c→ℕ):
 0≤dd P d m c:=
 Finset.prod_nonneg fun j _=>mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg aa.1 _))
  (pow_nonneg (by linarith [aa.2]) _)
theorem aer (aa:0≤dA P∧dA P≤1) (d:Idx) (m:ℕ) (j:Fin P.c)
 (c:Fin P.c→ℕ):0≤dK P d m j c:=
 div_nonneg (mul_nonneg (T7 P aa d m c) (Nat.cast_nonneg _))
  (mul_nonneg (Nat.cast_nonneg _) aa.1)
theorem bj6 (aa : 0 ≤ dA P ∧ dA P ≤ 1) (d : Idx) (m : ℕ) (j : Fin P.c)
 (c : Fin P.c → ℕ) (ab : c ∈ cQ P d m) : 0 ≤ ed P d m j c := by
 have af : (c j : ℝ) ≤ m := by exact_mod_cast bkp P ab j
 exact div_nonneg (mul_nonneg (T7 P aa d m c) (by linarith))
  (mul_nonneg (Nat.cast_nonneg _) (by linarith [aa.2]))
theorem bj7 {d:Idx} {m:ℕ} {j:Fin P.c} {c:Fin P.c→ℕ} (h:deg c=0):
 dK P d m j c=0:=by
 have:c j=0:=Finset.sum_eq_zero_iff.mp h j (mem_univ j)
 simp [dK,this]
theorem ae4 (aa:P.wr≤P.n) (d:Idx) (m:ℕ) (x:PosX P):
 ∑c∈cQ P d m,dd P d m c=1:=by
 haveI:=BU aa
 have h:=law P aa d m x (fun _=>1)
 simp only [mul_one,avg_const] at h
 exact h.symm
theorem ae3 (ag : 0 < P.wr) (af : P.wr < P.n) (d : Idx) (m : ℕ) (ab : 0 < m) (x : PosX P)
 (aa : Fin P.c) (ah : aa ∈ active P d) : ∑ c ∈ cQ P d m, dK P d m aa c = 1 := by
 haveI := BU af.le
 have aj : dA P ≠ 0 := (FQ P ag af).1.ne'
 have h := Ug P ag af d m ab x ⟨0, ab⟩ aa ah (fun _ => 1)
 have ai : avg (fun S : Fin m → Blk P =>
  (1 : ℝ) * (if x.1 ∈ halfSet (S ⟨0, ab⟩ aa) x.2 then 1 else 0)) = dA P := by
  rw [MV ⟨0, ab⟩ aa]
  simp only [Nb, one_mul, avg_const]
  exact MU P af.le x
 rw [ai] at h
 simp only [mul_one] at h
 exact mul_left_cancel₀ aj (h.symm.trans (mul_one _).symm)
theorem bli (ah : 0 < P.wr) (ab : P.wr < P.n) (d : Idx) (m : ℕ) (af : 0 < m) (x : PosX P)
 (aa : Fin P.c) (ak : aa ∈ active P d) : ∑ c ∈ cQ P d m, ed P d m aa c = 1 := by
 obtain ⟨al, ag⟩ := FQ P ah ab
 have ai := ae3 P ah ab d m af x aa ak
 have aj := ae4 P ab.le d m x
 have e : ∑ c ∈ cQ P d m, dd P d m c = dA P * ∑ c ∈ cQ P d m, dK P d m aa c +
  (1 - dA P) * ∑ c ∈ cQ P d m, ed P d m aa c := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => aes P d m af al.ne' (sub_pos.mpr ag).ne' aa c
 rw [ai, aj] at e
 have : (1 - dA P) * (∑ c ∈ cQ P d m, ed P d m aa c - 1) = 0 := by linarith
 rcases mul_eq_zero.mp this with h | h
 · exact absurd h (sub_pos.mpr ag).ne'
 · linarith
theorem Ue:Fintype.card (PosX P)=2*P.n:=by
 rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm]
theorem Ud (σ:Col P):
 (univ.filter fun x:PosX P=>x.1∈halfSet σ x.2).card=2*P.wr:=by
 have aa: ∀y:Fin P.n,(∑h:Fin 2,if y∈halfSet σ h then 1 else 0)=
  (if y∈σ.1.1 then 1 else 0)+(if y∈σ.2.1 then 1 else 0):=by
  intro y;simp [Fin.sum_univ_two,halfSet]
 rw [Finset.card_filter,Fintype.sum_prod_type]
 simp only [aa]
 rw [sum_add_distrib,Finset.sum_boole,Finset.sum_boole]
 simp [Finset.filter_mem_eq_inter,σ.1.2,σ.2.2]
 omega
theorem aez (σ:Col P):
 (univ.filter fun x:PosX P=> ¬x.1∈halfSet σ x.2).card=2*P.n-2*P.wr:=by
 have:=Finset.card_filter_add_card_filter_not (s:=(univ:Finset (PosX P)))
  (p:=fun x:PosX P=>x.1∈halfSet σ x.2)
 rw [Ud,card_univ,Ue] at this
 omega
theorem aeW (σ:Col P) (Z C:ℝ):
 ∏x:PosX P,(if x.1∈halfSet σ x.2 then Z else C)=
  C^(2*P.n-2*P.wr)*Z^(2*P.wr):=by
 rw [Finset.prod_ite,prod_const,prod_const,Ud,aez,mul_comm]
theorem blj (aa:P.wr≤P.n) (σ:Col P) (a b:ℝ):
 ∑x:PosX P,(if x.1∈halfSet σ x.2 then a else b)=
  2*P.wr*a+(2*P.n-2*P.wr:ℝ)*b:=by
 rw [Finset.sum_ite,sum_const,sum_const,Ud,aez,nsmul_eq_mul,nsmul_eq_mul,
  Nat.cast_sub (by omega:2*P.wr≤2*P.n)]
 push_cast;ring
theorem bkc {α:Type*} [Fintype α] [Nonempty α] {f:α→ℝ} {b:ℝ}
 (h: ∀a,f a≤b):avg f≤b:=
 (avg_mono h).trans (avg_const b).le
theorem Uh {β:Type*} [Preorder β] {f g:β→ℝ} (ab:Monotone f) (ag:Monotone g)
 (af: ∀x,0≤f x) (ah: ∀x,0≤g x):Monotone (fun x=>f x*g x):=
 fun _ b aa=>mul_le_mul (ab aa) (ag aa) (ah _) (af b)
theorem aeX {ι:Type*} [Fintype ι] [DecidableEq ι] (a e:ι→ℝ):
 (∏i,a i)* ∑aa,e aa= ∑aa,∏i,(a i*if i=aa then e i else 1):=by
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl fun aa _=>?_
 rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',if_pos (mem_univ _)]
theorem ae6 {ι:Type*} [Fintype ι] [DecidableEq ι] (f w:ι→ℝ)
 (af: ∀i,f i≠0):
 ∑aa,∏i,(if i=aa then w aa else f i)=(∏i,f i)* ∑aa,w aa/f aa:=by
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl fun aa _=>?_
 have ab: ∏i,(if i=aa then w aa else f i)=w aa* ∏i∈univ.erase aa,f i:=by
  rw [←Finset.mul_prod_erase univ (fun i=>if i=aa then w aa else f i) (mem_univ aa),
   if_pos rfl]
  congr 1
  exact Finset.prod_congr rfl fun i ag=>if_neg (Finset.ne_of_mem_erase ag)
 rw [ab,←Finset.mul_prod_erase univ f (mem_univ aa)]
 field_simp [af aa]
theorem bkL (aa:ℤ):
 Monotone (fun c:Fin P.c→ℕ=>if aa<(deg c:ℤ) then (1:ℝ) else 0):=by
 intro c af ab
 have:=aeH P ab
 dsimp only
 split_ifs with h1 h2<;>first|exact le_rfl|(exfalso;omega)|norm_num
noncomputable def e_ (aa:ℤ) (ab x:PosX P) (c:Fin P.c→ℕ):ℝ:=
 if x=ab then (if aa<(deg c:ℤ) then 1 else 0) else 1
theorem Nd (aa:ℤ) (ab x:PosX P) (c:Fin P.c→ℕ):0≤e_ P aa ab x c:=by
 unfold e_;split_ifs<;>norm_num
theorem ae7 (aa:ℤ) (af x:PosX P):Monotone (e_ P aa af x):=by
 unfold e_
 by_cases ab:x=af
 ·simp only [if_pos ab];exact bkL P aa
 ·simp only [if_neg ab];exact monotone_const
noncomputable def fR (g:(Fin P.c→ℕ)→ℝ) (u:ℝ) (σ:Col P) (x:PosX P)
 (c:Fin P.c→ℕ):ℝ:=
 g c*(if x.1∈halfSet σ x.2∧2≤deg c then u else 1)
theorem bkQ {g:(Fin P.c→ℕ)→ℝ} {u:ℝ} (hg0: ∀c,0≤g c) (hgm:Monotone g)
 (hu:1≤u) (σ:Col P) (x:PosX P):Monotone (fR P g u σ x):=by
 show Monotone (fun c=>g c*(if x.1∈halfSet σ x.2∧2≤deg c then u else 1))
 refine Uh hgm ?_ hg0 (fun c=>by split_ifs<;>linarith)
 intro c c' hc
 have:=aeH P hc
 dsimp only
 split_ifs with h1 h2
 ·exact le_rfl
 ·exact absurd ⟨h1.1,h1.2.trans this⟩ h2
 ·exact hu
 ·exact le_rfl
noncomputable def iw (d:Idx) {m:ℕ} (aa:ℤ) (S:Fin m→Blk P):ℝ:=
 if 0≤aa then∑ab,(if aa<(deg (cnt P d S ab):ℤ) then 1 else 0) else 1
theorem aeo (d:Idx) {m:ℕ} (aa:ℤ) (S:Fin m→Blk P):0≤ iw P d aa S:=by
 unfold iw
 split_ifs
 ·exact Finset.sum_nonneg fun x _=>by split_ifs<;>norm_num
 ·norm_num
theorem bkw (d:Idx) {m:ℕ} (S:Fin m→Blk P) {aa:ℤ} (af:0≤aa)
 (h:aa<(wG P d S:ℤ)): ∃x,aa<(deg (cnt P d S x):ℤ):=by
 have e:=Int.toNat_of_nonneg af
 have ab:aa.toNat<wG P d S:=by omega
 unfold wG at ab
 obtain ⟨x,-,ag⟩:=Finset.lt_sup_iff.mp ab
 exact ⟨x,by omega⟩
theorem aeV (d:Idx) {m:ℕ} (S:Fin m→Blk P) {dl:ℤ}
 (h:dl<(wG P d S:ℤ)):1≤ iw P d dl S:=by
 unfold iw
 split_ifs with hdl
 ·obtain ⟨x1,hx1⟩:=bkw P d S hdl h
  calc (1:ℝ)=if dl<(deg (cnt P d S x1):ℤ) then 1 else 0:=by rw [if_pos hx1]
   _≤ ∑x0,(if dl<(deg (cnt P d S x0):ℤ) then (1:ℝ) else 0):=
    Finset.single_le_sum (f:=fun x0=>if dl<(deg (cnt P d S x0):ℤ) then (1:ℝ) else 0)
     (fun x _=>by split_ifs<;>norm_num) (mem_univ x1)
 ·exact le_rfl
theorem bkx (d:Idx) {m:ℕ} (S:Fin m→Blk P) {tl:ℤ} (htl:0≤tl)
 (h:tl<(Tmax P d S:ℤ)): ∃j∈active P d,∃k,tl.toNat+1≤lost P d S k j:=by
 have e:=Int.toNat_of_nonneg htl
 have h':tl.toNat<Tmax P d S:=by omega
 unfold Tmax at h'
 obtain ⟨kj,-,hkj⟩:=Finset.lt_sup_iff.mp h'
 split_ifs at hkj with hj
 ·exact ⟨kj.2,hj,kj.1,hkj⟩
 ·omega
theorem bkS (d:Idx) {m:ℕ} (S:Fin m→Blk P) (k:Fin m) (j:Fin P.c) (u:ℝ):
 u^lost P d S k j=
  ∏x,(if x.1∈halfSet (S k j) x.2∧2≤deg (cnt P d S x) then u else 1):=by
 unfold lost
 rw [Finset.prod_ite,prod_const,prod_const_one,mul_one]
open Classical in
theorem bld (hw0 : 0 < P.wr) (hw : P.wr < P.n) (d : Idx) {m : ℕ}
    (g : (Fin P.c → ℕ) → ℝ) (hg1 : ∀ c, 1 ≤ g c) (hgm : Monotone g) (dl : ℤ)
    (Ev : (Fin m → Blk P) → Prop) (hEv : ∀ S, Ev S → dl < (wG P d S : ℤ)) :
    avg (fun S => if Ev S then ∏ x, g (cnt P d S x) else 0) ≤
      (∑ c ∈ cQ P d m, dd P d m c * g c) ^ (2 * P.n) *
        (if 0 ≤ dl then 2 * P.n * (∑ c ∈ cQ P d m,
            if dl < (deg c : ℤ) then dd P d m c * g c else 0) /
            (∑ c ∈ cQ P d m, dd P d m c * g c)
        else 1) := by
  haveI := BU hw.le
  obtain ⟨hv0, hv1⟩ := FQ P hw0 hw
  have x1 : PosX P := (⟨0, by omega⟩, 0)
  have hg0 : ∀ c, 0 ≤ g c := fun c => by linarith [hg1 c]
  have hZ1 : 1 ≤ ∑ c ∈ cQ P d m, dd P d m c * g c := by
    rw [← ae4 P hw.le d m x1]
    exact Finset.sum_le_sum fun c _ =>
      le_mul_of_one_le_right (T7 P ⟨hv0.le, hv1.le⟩ d m c) (hg1 c)
  have hZpos : 0 < ∑ c ∈ cQ P d m, dd P d m c * g c := by linarith
  have hG0 : ∀ S : Fin m → Blk P, 0 ≤ ∏ x, g (cnt P d S x) :=
    fun S => Finset.prod_nonneg fun x _ => hg0 _
  have hpt : ∀ S : Fin m → Blk P, (if Ev S then ∏ x, g (cnt P d S x) else 0) ≤
      (∏ x, g (cnt P d S x)) * iw P d dl S := by
    intro S
    split_ifs with hE
    · exact le_mul_of_one_le_right (hG0 S) (aeV P d S (hEv S hE))
    · exact mul_nonneg (hG0 S) (aeo P d dl S)
  refine (avg_mono hpt).trans ?_
  unfold iw
  by_cases hdl : 0 ≤ dl
  · simp only [hdl, ite_true]
    have hD0 : ∀ x0 x c, 0 ≤ g c * e_ P dl x0 x c :=
      fun x0 x c => mul_nonneg (hg0 c) (Nd P dl x0 x c)
    have hDm : ∀ x0 x, Monotone (fun c => g c * e_ P dl x0 x c) := fun x0 x =>
      Uh hgm (ae7 P dl x0 x) hg0 (Nd P dl x0 x)
    have hlaw : ∀ x0 x, avg (fun S : Fin m → Blk P =>
        g (cnt P d S x) * e_ P dl x0 x (cnt P d S x)) =
        if x = x0 then (∑ c ∈ cQ P d m, if dl < (deg c : ℤ) then dd P d m c * g c else 0)
        else ∑ c ∈ cQ P d m, dd P d m c * g c := by
      intro x0 x
      rw [law P hw.le d m x (fun c => g c * e_ P dl x0 x c)]
      by_cases hx : x = x0
      · rw [if_pos hx]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [e_, if_pos hx]
        split_ifs <;> ring
      · rw [if_neg hx]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [e_, if_neg hx, mul_one]
    calc avg (fun S : Fin m → Blk P => (∏ x, g (cnt P d S x)) *
          ∑ x0, (if dl < (deg (cnt P d S x0) : ℤ) then (1 : ℝ) else 0))
        = avg (fun S : Fin m → Blk P =>
            ∑ x0, ∏ x, (g (cnt P d S x) * e_ P dl x0 x (cnt P d S x))) := by
          congr 1; funext S; rw [aeX]; simp only [e_]
      _ = ∑ x0, avg (fun S : Fin m → Blk P =>
            ∏ x, (g (cnt P d S x) * e_ P dl x0 x (cnt P d S x))) := avg_finset_sum _ _
      _ ≤ ∑ x0, ∏ x, avg (fun S : Fin m → Blk P =>
            g (cnt P d S x) * e_ P dl x0 x (cnt P d S x)) :=
          Finset.sum_le_sum fun x0 _ =>
            aeQ P d (fun x c => g c * e_ P dl x0 x c) (hD0 x0) (hDm x0)
      _ = ∑ x0 : PosX P, ∏ x : PosX P, (if x = x0 then
            (∑ c ∈ cQ P d m, if dl < (deg c : ℤ) then dd P d m c * g c else 0)
            else ∑ c ∈ cQ P d m, dd P d m c * g c) :=
          Finset.sum_congr rfl fun x0 _ => Finset.prod_congr rfl fun x _ => hlaw x0 x
      _ = (∏ _x : PosX P, ∑ c ∈ cQ P d m, dd P d m c * g c) *
            ∑ _x0 : PosX P, (∑ c ∈ cQ P d m, if dl < (deg c : ℤ) then dd P d m c * g c else 0) /
              ∑ c ∈ cQ P d m, dd P d m c * g c :=
          ae6 (fun _ => ∑ c ∈ cQ P d m, dd P d m c * g c)
            (fun _ => ∑ c ∈ cQ P d m, if dl < (deg c : ℤ) then dd P d m c * g c else 0)
            fun _ => hZpos.ne'
      _ = _ := by
          rw [prod_const, sum_const, card_univ, Ue, nsmul_eq_mul]; push_cast; ring
  · simp only [hdl, ite_false, mul_one]
    calc avg (fun S : Fin m → Blk P => ∏ x, g (cnt P d S x))
        ≤ ∏ x, avg (fun S : Fin m → Blk P => g (cnt P d S x)) :=
          aeQ P d (fun _ c => g c) (fun _ c => hg0 c) (fun _ => hgm)
      _ = _ := by
          rw [Finset.prod_congr rfl fun x _ => law P hw.le d m x g, prod_const, card_univ,
            Ue]
noncomputable def vt (d:Idx) (m:ℕ) (j:Fin P.c) (g:(Fin P.c→ℕ)→ℝ):ℝ:=
 ∑c∈cQ P d m,ed P d m j c*g c
noncomputable def Aq (d:Idx) (m:ℕ) (j:Fin P.c) (g:(Fin P.c→ℕ)→ℝ):ℝ:=
 ∑c∈cQ P d m,if deg c=1 then dK P d m j c*g c else 0
noncomputable def uF (d:Idx) (m:ℕ) (j:Fin P.c) (g:(Fin P.c→ℕ)→ℝ):ℝ:=
 ∑c∈cQ P d m,if 1<deg c then dK P d m j c*g c else 0
noncomputable def FJ (d:Idx) (m:ℕ) (j:Fin P.c) (g:(Fin P.c→ℕ)→ℝ) (aa:ℤ):ℝ:=
 ∑c∈cQ P d m,if aa<(deg c:ℤ) then ed P d m j c*g c else 0
noncomputable def FK (d:Idx) (m:ℕ) (j:Fin P.c) (g:(Fin P.c→ℕ)→ℝ) (aa:ℤ):ℝ:=
 ∑c∈cQ P d m,if aa<(deg c:ℤ) then dK P d m j c*g c else 0
theorem blg (d:Idx) (m:ℕ) (aa:Fin P.c) (g:(Fin P.c→ℕ)→ℝ) (u:ℝ):
 ∑c∈cQ P d m,dK P d m aa c*(g c*(if 2≤deg c then u else 1))=
  Aq P d m aa g+uF P d m aa g*u:=by
 unfold Aq uF
 rw [Finset.sum_mul,←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun c _=>?_
 rcases Nat.lt_or_ge (deg c) 2 with h|h
 ·rcases Nat.lt_or_ge (deg c) 1 with ab|ab
  ·have af:deg c=0:=by omega
   rw [bj7 P af,if_neg (by omega: ¬deg c=1),if_neg (by omega: ¬1<deg c)]
   ring
  ·rw [if_neg (by omega: ¬2≤deg c),if_pos (by omega:deg c=1),
   if_neg (by omega: ¬1<deg c)]
   ring
 ·rw [if_pos h,if_neg (by omega: ¬deg c=1),if_pos (by omega:1<deg c)]
  ring
theorem bkm (aj : 0 < P.wr) (ai : P.wr < P.n) (d : Idx) {m : ℕ} (an : 0 < m)
    (g : (Fin P.c → ℕ) → ℝ) (au : ∀ c, 1 ≤ g c) (aL : Monotone g) (ag : ℤ)
    (aa : Fin P.c) (al : aa ∈ active P d) (af : Fin m) (u : ℝ) (aO : 1 ≤ u) :
    avg (fun S : Fin m → Blk P =>
        u ^ lost P d S af aa * (∏ x, g (cnt P d S x)) * iw P d ag S) ≤
      vt P d m aa g ^ (2 * P.n - 2 * P.wr) * (Aq P d m aa g + uF P d m aa g * u) ^ (2 * P.wr) *
        (if 0 ≤ ag then (2 * P.n - 2 * P.wr : ℝ) * FJ P d m aa g ag / vt P d m aa g +
            2 * P.wr * u * FK P d m aa g ag / (Aq P d m aa g + uF P d m aa g * u)
          else 1) := by
  haveI := BU ai.le
  obtain ⟨aP, aQ⟩ := FQ P aj ai
  have av : 0 ≤ dA P ∧ dA P ≤ 1 := ⟨aP.le, aQ.le⟩
  have aE : PosX P := (⟨0, by omega⟩, 0)
  have ar : ∀ c, 0 ≤ g c := fun c => by linarith [au c]
  have ay := blg P d m aa g u
  have aV : 1 ≤ Aq P d m aa g + uF P d m aa g * u := by
    refine le_trans (le_of_eq (ae3 P aj ai d m an aE aa al).symm) (le_trans ?_ ay.le)
    refine Finset.sum_le_sum fun c _ => ?_
    have : 1 ≤ g c * (if 2 ≤ deg c then u else 1) :=
      one_le_mul_of_one_le_of_one_le (au c) (by split_ifs <;> linarith)
    exact le_mul_of_one_le_right (aer P av d m aa c) this
  have aT : 1 ≤ vt P d m aa g := by
    unfold vt
    rw [← bli P aj ai d m an aE aa al]
    exact Finset.sum_le_sum fun c aK => le_mul_of_one_le_right (bj6 P av d m aa c aK) (au c)
  rw [MV af aa]
  refine bkc fun σ => ?_
  have aN : ∀ S : Fin m → Blk P, u ^ lost P d (d9 S af aa σ) af aa *
      (∏ x, g (cnt P d (d9 S af aa σ) x)) * iw P d ag (d9 S af aa σ) =
      (∏ x, fR P g u σ x (cnt P d (d9 S af aa σ) x)) *
        iw P d ag (d9 S af aa σ) := by
    intro S
    rw [bkS, Nb, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun x _ => by unfold fR; ring
  simp only [aN]
  have ao : ∀ x c, 0 ≤ fR P g u σ x c :=
    fun x c => mul_nonneg (ar c) (by split_ifs <;> linarith)
  have ax : ∀ x, Monotone (fR P g u σ x) := fun x => bkQ P ar aL aO σ x
  have aA : ∀ x, avg (fun S : Fin m → Blk P =>
      fR P g u σ x (cnt P d (d9 S af aa σ) x)) =
      if x.1 ∈ halfSet σ x.2 then Aq P d m aa g + uF P d m aa g * u else vt P d m aa g := by
    intro x
    rw [aeO P aj ai d m an x af aa al σ (fR P g u σ x)]
    by_cases ah : x.1 ∈ halfSet σ x.2
    · rw [if_pos ah, if_pos ah, ← ay]
      exact Finset.sum_congr rfl fun c _ => by simp only [fR, ah, true_and]
    · rw [if_neg ah, if_neg ah]
      unfold vt
      exact Finset.sum_congr rfl fun c _ => by simp [fR, ah]
  have aD : ∀ x : PosX P, 0 < (if x.1 ∈ halfSet σ x.2 then
      Aq P d m aa g + uF P d m aa g * u else vt P d m aa g) :=
    fun x => by split_ifs <;> linarith
  unfold iw
  by_cases aB : 0 ≤ ag
  · simp only [aB, ite_true]
    set f : PosX P → ℝ := fun x => if x.1 ∈ halfSet σ x.2 then
      Aq P d m aa g + uF P d m aa g * u else vt P d m aa g with aq
    set W : PosX P → ℝ := fun ab => avg (fun S : Fin m → Blk P =>
      fR P g u σ ab (cnt P d (d9 S af aa σ) ab) *
        e_ P ag ab ab (cnt P d (d9 S af aa σ) ab)) with aU
    have aH : ∀ ab x c, 0 ≤ fR P g u σ x c * e_ P ag ab x c :=
      fun ab x c => mul_nonneg (ao x c) (Nd P ag ab x c)
    have aI : ∀ ab x, Monotone (fun c => fR P g u σ x c * e_ P ag ab x c) :=
      fun ab x => Uh (ax x) (ae7 P ag ab x) (ao x) (Nd P ag ab x)
    have aM : ∀ ab x, avg (fun S : Fin m → Blk P =>
        fR P g u σ x (cnt P d (d9 S af aa σ) x) *
          e_ P ag ab x (cnt P d (d9 S af aa σ) x)) = if x = ab then W ab else f x := by
      intro ab x
      by_cases aw : x = ab
      · subst aw; rw [if_pos rfl]
      · rw [if_neg aw]
        simp only [e_, if_neg aw, mul_one]
        exact aA x
    have aJ : ∀ ab, W ab / f ab ≤ if ab.1 ∈ halfSet σ ab.2 then
        u * FK P d m aa g ag / (Aq P d m aa g + uF P d m aa g * u)
        else FJ P d m aa g ag / vt P d m aa g := by
      intro ab
      have ak := aeO P aj ai d m an ab af aa al σ
        (fun c => fR P g u σ ab c * e_ P ag ab ab c)
      by_cases ah : ab.1 ∈ halfSet σ ab.2
      · simp only [aq, ah, ite_true]
        rw [if_pos ah] at ak
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        show avg _ ≤ _
        rw [ak]
        unfold FK
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        simp only [fR, e_, ah, true_and, ite_true]
        have aF := aer P av d m aa c
        have aG := ar c
        have aR := mul_nonneg aF aG
        split_ifs <;> nlinarith
      · simp only [aq, ah, ite_false]
        rw [if_neg ah] at ak
        refine le_of_eq ?_
        congr 1
        show avg _ = _
        rw [ak]
        unfold FJ
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [fR, e_, ah, false_and, ite_false, ite_true, mul_one]
        split_ifs <;> ring
    calc avg (fun S : Fin m → Blk P =>
          (∏ x, fR P g u σ x (cnt P d (d9 S af aa σ) x)) *
            ∑ ab, (if ag < (deg (cnt P d (d9 S af aa σ) ab) : ℤ) then (1 : ℝ) else 0))
        = avg (fun S : Fin m → Blk P => ∑ ab, ∏ x,
            (fR P g u σ x (cnt P d (d9 S af aa σ) x) *
              e_ P ag ab x (cnt P d (d9 S af aa σ) x))) := by
          congr 1; funext S
          rw [aeX]
          simp only [e_]
      _ = ∑ ab, avg (fun S : Fin m → Blk P => ∏ x,
            (fR P g u σ x (cnt P d (d9 S af aa σ) x) *
              e_ P ag ab x (cnt P d (d9 S af aa σ) x))) := avg_finset_sum _ _
      _ ≤ ∑ ab, ∏ x, avg (fun S : Fin m → Blk P =>
            fR P g u σ x (cnt P d (d9 S af aa σ) x) *
              e_ P ag ab x (cnt P d (d9 S af aa σ) x)) :=
          Finset.sum_le_sum fun ab _ => aeS P d af aa σ
            (fun x c => fR P g u σ x c * e_ P ag ab x c) (aH ab) (aI ab)
      _ = ∑ ab, ∏ x, (if x = ab then W ab else f x) :=
          Finset.sum_congr rfl fun ab _ => Finset.prod_congr rfl fun x _ => aM ab x
      _ = (∏ x, f x) * ∑ ab, W ab / f ab := ae6 f W fun x => (aD x).ne'
      _ ≤ (∏ x, f x) * ∑ ab : PosX P, (if ab.1 ∈ halfSet σ ab.2 then
            u * FK P d m aa g ag / (Aq P d m aa g + uF P d m aa g * u)
            else FJ P d m aa g ag / vt P d m aa g) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ab _ => aJ ab)
            (Finset.prod_nonneg fun x _ => (aD x).le)
      _ = _ := by
          simp only [aq]
          rw [aeW P σ, blj P ai.le σ]
          ring
  · simp only [aB, ite_false, mul_one]
    calc avg (fun S : Fin m → Blk P => ∏ x, fR P g u σ x (cnt P d (d9 S af aa σ) x))
        ≤ ∏ x, avg (fun S : Fin m → Blk P =>
            fR P g u σ x (cnt P d (d9 S af aa σ) x)) :=
          aeS P d af aa σ (fR P g u σ) ao ax
      _ = ∏ x : PosX P, (if x.1 ∈ halfSet σ x.2 then
            Aq P d m aa g + uF P d m aa g * u else vt P d m aa g) :=
          Finset.prod_congr rfl fun x _ => aA x
      _ = _ := aeW P σ _ _
open Classical in
theorem blf (hw0 : 0 < P.wr) (hw : P.wr < P.n) (d : Idx) {m : ℕ} (hm : 0 < m)
    (g : (Fin P.c → ℕ) → ℝ) (hg1 : ∀ c, 1 ≤ g c) (hgm : Monotone g) (tl : ℤ) (htl : 0 ≤ tl)
    (dl : ℤ) (Ev : (Fin m → Blk P) → Prop)
    (hEv : ∀ S, Ev S → tl < (Tmax P d S : ℤ) ∧ dl < (wG P d S : ℤ))
    (u : Fin P.c → ℝ) (hu : ∀ j, 1 ≤ u j) :
    avg (fun S => if Ev S then ∏ x, g (cnt P d S x) else 0) ≤
      ∑ j ∈ active P d, (m : ℝ) *
        (vt P d m j g ^ (2 * P.n - 2 * P.wr) *
          (Aq P d m j g + uF P d m j g * u j) ^ (2 * P.wr) / u j ^ (tl.toNat + 1) *
          (if 0 ≤ dl then (2 * P.n - 2 * P.wr : ℝ) * FJ P d m j g dl / vt P d m j g +
              2 * P.wr * u j * FK P d m j g dl / (Aq P d m j g + uF P d m j g * u j)
            else 1)) := by
  have hg0 : ∀ c, 0 ≤ g c := fun c => by linarith [hg1 c]
  have hG0 : ∀ S : Fin m → Blk P, 0 ≤ ∏ x, g (cnt P d S x) :=
    fun S => Finset.prod_nonneg fun x _ => hg0 _
  have hupos : ∀ j, 0 < u j := fun j => by linarith [hu j]
  have hterm : ∀ (S : Fin m → Blk P) j k, 0 ≤ (1 / u j ^ (tl.toNat + 1)) *
      (u j ^ lost P d S k j * (∏ x, g (cnt P d S x)) * iw P d dl S) := by
    intro S j k
    have := hupos j
    exact mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (by positivity) (hG0 S)) (aeo P d dl S))
  have hpt : ∀ S : Fin m → Blk P, (if Ev S then ∏ x, g (cnt P d S x) else 0) ≤
      ∑ j ∈ active P d, ∑ k : Fin m, (1 / u j ^ (tl.toNat + 1)) *
        (u j ^ lost P d S k j * (∏ x, g (cnt P d S x)) * iw P d dl S) := by
    intro S
    split_ifs with hE
    · obtain ⟨j1, hj1, k1, hk1⟩ := bkx P d S htl (hEv S hE).1
      have hD := aeV P d S (hEv S hE).2
      have hpos : 0 < u j1 ^ (tl.toNat + 1) := pow_pos (hupos j1) _
      have hone : 1 ≤ (1 / u j1 ^ (tl.toNat + 1)) * u j1 ^ lost P d S k1 j1 := by
        rw [one_div_mul_eq_div, le_div_iff₀ hpos, one_mul]
        exact pow_le_pow_right₀ (hu j1) hk1
      calc ∏ x, g (cnt P d S x)
          = 1 * (∏ x, g (cnt P d S x)) * 1 := by ring
        _ ≤ ((1 / u j1 ^ (tl.toNat + 1)) * u j1 ^ lost P d S k1 j1) *
              (∏ x, g (cnt P d S x)) * iw P d dl S :=
            mul_le_mul (mul_le_mul_of_nonneg_right hone (hG0 S)) hD zero_le_one
              (mul_nonneg (le_trans zero_le_one hone) (hG0 S))
        _ = (1 / u j1 ^ (tl.toNat + 1)) *
              (u j1 ^ lost P d S k1 j1 * (∏ x, g (cnt P d S x)) * iw P d dl S) := by ring
        _ ≤ ∑ k : Fin m, (1 / u j1 ^ (tl.toNat + 1)) *
              (u j1 ^ lost P d S k j1 * (∏ x, g (cnt P d S x)) * iw P d dl S) :=
            Finset.single_le_sum (f := fun k => (1 / u j1 ^ (tl.toNat + 1)) *
              (u j1 ^ lost P d S k j1 * (∏ x, g (cnt P d S x)) * iw P d dl S))
              (fun k _ => hterm S j1 k) (mem_univ k1)
        _ ≤ _ := Finset.single_le_sum (f := fun j => ∑ k : Fin m, (1 / u j ^ (tl.toNat + 1)) *
              (u j ^ lost P d S k j * (∏ x, g (cnt P d S x)) * iw P d dl S))
              (fun j _ => Finset.sum_nonneg fun k _ => hterm S j k) hj1
    · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hterm S j k
  calc avg (fun S => if Ev S then ∏ x, g (cnt P d S x) else 0)
      ≤ avg (fun S : Fin m → Blk P => ∑ j ∈ active P d, ∑ k : Fin m,
          (1 / u j ^ (tl.toNat + 1)) *
            (u j ^ lost P d S k j * (∏ x, g (cnt P d S x)) * iw P d dl S)) := avg_mono hpt
    _ = ∑ j ∈ active P d, ∑ k : Fin m, (1 / u j ^ (tl.toNat + 1)) *
          avg (fun S : Fin m → Blk P =>
            u j ^ lost P d S k j * (∏ x, g (cnt P d S x)) * iw P d dl S) := by
        rw [avg_finset_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [avg_finset_sum]
        exact Finset.sum_congr rfl fun k _ => avg_const_mul _ _
    _ ≤ ∑ j ∈ active P d, ∑ _k : Fin m, (1 / u j ^ (tl.toNat + 1)) *
          (vt P d m j g ^ (2 * P.n - 2 * P.wr) * (Aq P d m j g + uF P d m j g * u j) ^ (2 * P.wr) *
            (if 0 ≤ dl then (2 * P.n - 2 * P.wr : ℝ) * FJ P d m j g dl / vt P d m j g +
                2 * P.wr * u j * FK P d m j g dl / (Aq P d m j g + uF P d m j g * u j)
              else 1)) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (bkm P hw0 hw d hm g hg1 hgm dl j hj k (u j) (hu j))
            (by have := hupos j; positivity)
    _ = _ := Finset.sum_congr rfl fun j _ => by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
theorem Un (q : ℝ) (m : ℕ) (ak : 0 < m) (aj : 0 < P.wr) (ai : P.wr < P.n) :
    Ix P q m := by
  rintro d ⟨⟨aa, T⟩, ⟨ab, D⟩⟩ - t -
  have af := aeM P d m q t T D
  have ag := bkI P d m q t T D
  unfold xE
  dsimp only
  by_cases ah : aa < 0
  · rw [if_pos ah]
    exact bld P aj ai d (da P d m q t T D) af ag ab _
      (fun S h => by unfold IC at h; exact h.2.2.1)
  · rw [if_neg ah]
    exact blf P aj ai d ak (da P d m q t T D) af ag aa (by omega) ab _
      (fun S h => by unfold IC at h; exact ⟨h.1, h.2.2.1⟩)
      (fun j => max 1 (((aa : ℝ) + 1) * Aq P d m j (da P d m q t T D) /
        ((2 * P.wr - aa - 1 : ℝ) * uF P d m j (da P d m q t T D))))
      (fun j => le_max_left _ _)
theorem ae2 (q:ℝ):Ix gamgee128 q 8:=
 Un gamgee128 q 8 (by norm_num) (by decide) (by decide)
end Gamgee.DFR
end
section
open scoped ENNReal
namespace Gamgee.CPA
open Gamgee.DFR (avg avg_equiv avg_const avg_prod yo Iz avg_mono avg_sub)
open Gamgee.HQCRelation (unif unif_apply)
theorem ye (g:PMF Bool):0≤pr g:=ENNReal.toReal_nonneg
theorem w4 (g:PMF Bool):pr g≤1:=by
 unfold pr
 have h:g true≤1:=PMF.coe_le_one g true
 exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)
theorem pr_pure (b:Bool):pr (PMF.pure b)=if b then 1 else 0:=by
 unfold pr
 cases b<;>simp [PMF.pure_apply]
theorem Ry (g:PMF Bool):(g false).toReal=1-pr g:=by
 unfold pr
 have h:g false+g true=1:=by
  have:=PMF.tsum_coe g
  rwa [tsum_fintype,Fintype.sum_bool,add_comm] at this
 have aa:(g false).toReal+(g true).toReal=1:=by
  rw [←ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),h];simp
 linarith
theorem pr_bind_unif {T:Type*} [Fintype T] [Nonempty T] (f:T→PMF Bool):
 pr ((unif T).bind f)=avg fun t=>pr (f t):=by
 unfold pr avg
 rw [PMF.bind_apply,tsum_fintype,
  ENNReal.toReal_sum fun t _=>ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
 simp only [ENNReal.toReal_mul,unif_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast]
 rw [←Finset.mul_sum,inv_mul_eq_div]
theorem Bu {T aa α : Type*} [Fintype T] [Nonempty T] [Fintype aa] [Nonempty aa]
    (e : T ≃ aa) (f : aa → PMF α) : (unif T).bind (fun t => f (e t)) = (unif aa).bind f := by
  ext x
  simp only [PMF.bind_apply, tsum_fintype, unif_apply]
  rw [Fintype.card_congr e]
  exact Equiv.sum_comp e (fun ab => (Fintype.card aa : ℝ≥0∞)⁻¹ * f ab x)
theorem as7 (f:Bool→PMF Bool):pr (coin.bind f)=(pr (f true)+pr (f false))/2:=by
 unfold coin
 rw [pr_bind_unif]
 unfold avg
 rw [Fintype.sum_bool]
 simp
theorem asT (aa : Bool) : coin.bind (fun b => PMF.pure (decide (aa = b))) = coin := by
  cases aa
  · have e : (fun b : Bool => PMF.pure (decide (false = b))) = fun b => PMF.pure (Equiv.boolNot b) := by
      funext b; cases b <;> rfl
    rw [e]
    unfold coin
    rw [Bu Equiv.boolNot PMF.pure, PMF.bind_pure]
  · have e : (fun b : Bool => PMF.pure (decide (true = b))) = PMF.pure := by
      funext b; cases b <;> rfl
    rw [e, PMF.bind_pure]
theorem as6:pr coin=1/2:=by
 unfold pr coin
 rw [unif_apply]
 simp
theorem as5 {α:Type*} (p:PMF α) (f:α→PMF Bool) {c:ℝ} (aa:0≤c)
    (h: ∀a,pr (f a)≤c):pr (p.bind f)≤c:=by
  unfold pr
  apply ENNReal.toReal_le_of_le_ofReal aa
  rw [PMF.bind_apply]
  calc∑' a,p a*f a true≤ ∑' a,p a*ENNReal.ofReal c:=by
        refine ENNReal.tsum_le_tsum fun a=>?_
        gcongr
        rw [←ENNReal.ofReal_toReal (PMF.apply_ne_top (f a) true)]
        exact ENNReal.ofReal_le_ofReal (h a)
    _=ENNReal.ofReal c:=by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
end Gamgee.CPA
end
section
open Matrix
open Gamgee.HQCRelation (WVec wt unif wvec_nonempty)
namespace Gamgee.CPA
section
variable (P:Params) (Pos Msg:Type)
variable {P Pos Msg}
end
section
variable {P:Params} {Pos Msg:Type}
noncomputable def CPA_L (C:Code Pos Msg P.a P.b) {σ:Type} (A:Adversary P Pos Msg σ):
 PMF Bool:=
 (kg P).bind fun aa=>(A.choose aa.1).bind fun t=>
  (encP C aa.1 t.1).bind fun c=>A.guess t.2.2 c
noncomputable def CPA_R (C:Code Pos Msg P.a P.b) {σ:Type} (A:Adversary P Pos Msg σ):
 PMF Bool:=
 (kg P).bind fun aa=>(A.choose aa.1).bind fun t=>
  (encP C aa.1 t.2.1).bind fun c=>A.guess t.2.2 c
variable (P Msg) in
abbrev CorrAdv:=PK P→SK P→PMF Msg
open Classical in
noncomputable def Corr (C:Code Pos Msg P.a P.b) (B:CorrAdv P Msg):PMF Bool:=
 (kg P).bind fun aa=>(B aa.1 aa.2).bind fun m=>
  (encP C aa.1 m).bind fun c=>PMF.pure (decide (dec C aa.2 c≠some m))
end
section
variable (P:Params) {Pos Msg:Type}
noncomputable def Ad (D:AdvK P):PMF Bool:=
 (unif (Mat P.n)).bind fun M=>(unif (KeyRows P)).bind fun X=>
  (unif (KeyRows P)).bind fun Y=>D M (Gamgee.S M (rowsV X) (rowsV Y))
noncomputable def y_ (D:AdvK P):PMF Bool:=
 (unif (Mat P.n)).bind fun M=>(unif (Fin P.a→Vec P.n)).bind fun S=>D M S
noncomputable def ES (D:AdvC P):PMF Bool:=
 (unif (Mat P.n)).bind fun M=>(unif (Fin P.a→Vec P.n)).bind fun S=>
  (unif (EncRows P)).bind fun ab=>(unif (EncRows P)).bind fun aa=>
   D M S (Gamgee.U M (rowsV ab) (rowsV aa)) (mask S (rowsV aa))
noncomputable def Ac (D:AdvC P):PMF Bool:=
 (unif (Mat P.n)).bind fun M=>(unif (Fin P.a→Vec P.n)).bind fun S=>
  (unif (Fin P.b→Vec P.n)).bind fun U=>(unif (Fin P.a→Fin P.b→ZMod 2)).bind fun G=>
   D M S U G
noncomputable def K0 (D:AdvK P):ℝ:= |pr (Ad P D)-pr (y_ P D)|
noncomputable def KZ (D:AdvC P):ℝ:= |pr (ES P D)-pr (Ac P D)|
variable {P}
noncomputable def ET (C:Code Pos Msg P.a P.b) {σ:Type} (A:Adversary P Pos Msg σ):
 PMF Bool:=
 (unif (Mat P.n)).bind fun M=>(unif (Fin P.a→Vec P.n)).bind fun S=>
  (unif (Fin P.b→Vec P.n)).bind fun U=>(A.choose (M,S)).bind fun t=>
   (unif (Fin P.a→Fin P.b→ZMod 2)).bind fun G=>
    (A.guess t.2.2 (U,wire C G t.1)).bind fun aa=>
     coin.bind fun ab=>PMF.pure (decide (aa=ab))
end
section
variable (P:Params)
variable {P}
def C3 (k:ℕ) (M:Mat P.n) (u:Fin P.a→Vec P.n) (X Y:KeyRows P):
 Fin P.a→Vec P.n:=
 fun j=>if j.val<k then u j else Gamgee.S M (rowsV X) (rowsV Y) j
variable (P) in
noncomputable def CZ (D:AdvK P) (k:ℕ):PMF Bool:=
 (unif (Mat P.n)).bind fun M=>(unif (Fin P.a→Vec P.n)).bind fun u=>
  (unif (KeyRows P)).bind fun X=>(unif (KeyRows P)).bind fun Y=>D M (C3 k M u X Y)
def C4 (k:ℕ) (M:Mat P.n) (af:Fin P.b→Vec P.n) (aa ab:EncRows P):Fin P.b→Vec P.n:=
 fun j=>if j.val<k then af j else Gamgee.U M (rowsV aa) (rowsV ab) j
def C2 (k:ℕ) (S:Fin P.a→Vec P.n) (aa:Fin P.b→Fin P.a→ZMod 2) (ab:EncRows P):
 Fin P.a→Fin P.b→ZMod 2:=
 fun i j=>if j.val<k then aa j i else mask S (rowsV ab) i j
variable (P) in
noncomputable def CY (D:AdvC P) (k:ℕ):PMF Bool:=
 (unif (Mat P.n)).bind fun M=>(unif (Fin P.a→Vec P.n)).bind fun S=>
  (unif (Fin P.b→Vec P.n)).bind fun ag=>(unif (Fin P.b→Fin P.a→ZMod 2)).bind fun ab=>
   (unif (EncRows P)).bind fun af=>(unif (EncRows P)).bind fun aa=>
    D M S (C4 k M ag af aa) (C2 k S ab aa)
end
section
variable {P:Params}
end
end Gamgee.CPA
end
section
open Finset Matrix
namespace Gamgee.DFR
open Gamgee.Decoding Gamgee.ReedMuller
variable {P:Params}
open Gamgee.Concrete in
theorem IB (ab:16≤P.n1) (af:P.n1≤255)
 (ag:P.n1=2*((P.n1-16)/2)+16) (α:GF256) (ah:orderOf α=255)
 (e:GF256≃code 7 P.mult)
 (M:Matrix (Fin P.n) (Fin P.n) (ZMod 2)) (aa:Fin 16→GF256) (ω:Ω P)
 (h:FAIL α e M aa ω):BAD ((P.n1-16)/2) ω:=by
 have:=ata P.mult P.n1 ab af ag α ah e M (Xv ω) (Yv ω) (R1v ω)
  (R2v ω) (layout P) aa h
 unfold BAD
 convert this using 4
 funext t
 show cell _ _=_
 simp only [cell,Eh,layout,Xv,Yv,R1v,R2v,Uf,Key.raw,Nat.cast_add]
theorem bk4 (ab : 16 ≤ P.n1) (af : P.n1 ≤ 255)
 (ag : P.n1 = 2 * ((P.n1 - 16) / 2) + 16)
 (α : Concrete.GF256) (ah : orderOf α = 255) (e : Concrete.GF256 ≃ code 7 P.mult) (M : Matrix (Fin P.n) (Fin P.n) (ZMod 2))
 (aa : Fin 16 → Concrete.GF256) :
 prob (FAIL α e M aa) ≤ prob (BAD (P := P) ((P.n1 - 16) / 2)) :=
 zv fun ω h => IB ab af ag α ah e M aa ω h
end Gamgee.DFR
end
section
open Gamgee.HQCRelation (WVec)
open Gamgee.DFR (avg prob FAIL BAD)
namespace Gamgee.CPA
section
variable (P:Params) {Pos Msg:Type} (C:Code Pos Msg P.a P.b)
def Hy:Prop:=
 ∀(σ:Type) (A:Adversary P Pos Msg σ),pr (CPA C A)=pr (Ad P (BK C A))
def Hz:Prop:=
 ∀(σ:Type) (A:Adversary P Pos Msg σ),pr (y_ P (BK C A))=pr (ES P (BC C A))
def Hx:Prop:=
 Function.Injective C.layout→
  ∀(σ:Type) (A:Adversary P Pos Msg σ),pr (Ac P (BC C A))=pr (ET C A)
def Hw:Prop:=
 ∀(σ:Type) (A:Adversary P Pos Msg σ),pr (ET C A)=1/2
def aa9:Prop:=
 ∀(σ:Type) (A:Adversary P Pos Msg σ),
  |pr (CPA_L C A)-pr (CPA_R C A)| =2* |pr (CPA C A)-1/2|
def KY:Prop:=
 ∀D:AdvK P,K0 P D≤ ∑i∈Finset.range P.a,advK1 P (BKH D i)
def KX:Prop:=
 ∀D:AdvC P,KZ P D≤ ∑j∈Finset.range P.b,advC1 P (BCH D j)
end
def asP:Prop:=Function.Injective layout128
section
variable {P:Params} {Pos Msg:Type} {C:Code Pos Msg P.a P.b}
theorem asY (af:Hy P C) (hM:Hz P C) (aa:Hx P C)
 (ab:Hw P C) (ag:Function.Injective C.layout) {σ:Type}
 (A:Adversary P Pos Msg σ):
 |pr (CPA C A)-1/2| ≤K0 P (BK C A)+KZ P (BC C A):=by
 unfold K0 KZ
 rw [af σ A,←ab σ A,←aa ag σ A,←hM σ A]
 have:=abs_add_le (pr (Ad P (BK C A))-pr (y_ P (BK C A)))
  (pr (y_ P (BK C A))-pr (Ac P (BC C A)))
 calc|pr (Ad P (BK C A))-pr (Ac P (BC C A))|
  = |(pr (Ad P (BK C A))-pr (y_ P (BK C A)))
   +(pr (y_ P (BK C A))-pr (Ac P (BC C A)))| :=by ring_nf
  _≤_:=this
theorem abe (ag:Hy P C) (hM:Hz P C) (ab:Hx P C)
 (af:Hw P C) (ah:KY P) (aa:KX P) (ai:Function.Injective C.layout)
 {σ:Type} (A:Adversary P Pos Msg σ):
 |pr (CPA C A)-1/2| ≤
  ∑i∈Finset.range P.a,advK1 P (BKH (BK C A) i)+
   ∑j∈Finset.range P.b,advC1 P (BCH (BC C A) j):=
 (asY ag hM ab af ai A).trans (add_le_add (ah _) (aa _))
theorem Rw (ai:Hy P C) (hM:Hz P C) (ag:Hx P C)
 (ah:Hw P C) (aj:KY P) (af:KX P) (ao:Function.Injective C.layout)
 {σ:Type} (A:Adversary P Pos Msg σ) (ab aa:ℝ)
 (al: ∀i<P.a,advK1 P (BKH (BK C A) i)≤ab)
 (ak: ∀j<P.b,advC1 P (BCH (BC C A) j)≤aa):
 |pr (CPA C A)-1/2| ≤P.a*ab+P.b*aa:=by
 refine (abe ai hM ag ah aj af ao A).trans (add_le_add ?_ ?_)
 ·calc∑i∈Finset.range P.a,advK1 P (BKH (BK C A) i)≤ ∑_i∈Finset.range P.a,ab:=
  Finset.sum_le_sum fun i an=>al i (Finset.mem_range.mp an)
  _=P.a*ab:=by simp
 ·calc∑j∈Finset.range P.b,advC1 P (BCH (BC C A) j)≤ ∑_j∈Finset.range P.b,aa:=
  Finset.sum_le_sum fun j aq=>ak j (Finset.mem_range.mp aq)
  _=P.b*aa:=by simp
theorem asX (ai:Hy P C) (hM:Hz P C) (ag:Hx P C)
 (ah:Hw P C) (ak:aa9 P C) (aj:KY P) (af:KX P)
 (ao:Function.Injective C.layout)
 {σ:Type} (A:Adversary P Pos Msg σ) (ab aa:ℝ)
 (an: ∀i<P.a,advK1 P (BKH (BK C A) i)≤ab)
 (al: ∀j<P.b,advC1 P (BCH (BC C A) j)≤aa):
 |pr (CPA_L C A)-pr (CPA_R C A)| ≤2*(P.a*ab+P.b*aa):=by
 rw [ak σ A]
 have:=Rw ai hM ag ah aj af ao A ab aa an al
 linarith
end
end Gamgee.CPA
end
section
open Finset
namespace Gamgee.DFR
namespace DG
variable {N:ℕ} [NeZero N]
noncomputable def wq (f:ZMod N→ℂ):ℂ:=(∑j,f j)/N
lemma Yl {ι:Type*} (s:Finset ι) (f:ι→ZMod N→ℂ):
 wq (fun j=> ∑i∈s,f i j)= ∑i∈s,wq (f i):=by
 unfold wq
 rw [sum_comm,sum_div]
lemma Yk (f:ZMod N→ℂ) (c:ℂ):
 wq (fun j=>f j*c)=wq f*c:=by
 unfold wq
 rw [←sum_mul]
 ring
noncomputable def z (j:ZMod N):ℂ:=ZMod.stdAddChar j
lemma Qc (j:ZMod N): ‖z j‖ =1:=Circle.norm_coe _
lemma aoU (a b : ℕ) (ab : a < N) (af : b < N) :
    wq (fun j : ZMod N => z j ^ a * z (-j) ^ b) = if a = b then 1 else 0 := by
  have h (j : ZMod N) : z j ^ a * z (-j) ^ b =
      ZMod.stdAddChar (((a : ZMod N) - (b : ZMod N)) * j) := by
    rw [z, z, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow,
      ← AddChar.map_add_eq_mul]
    congr 1
    simp only [nsmul_eq_mul]
    ring
  simp_rw [h]
  unfold wq
  by_cases aa : a = b
  · simp [aa, ZMod.card, NeZero.ne (N : ℂ)]
  · have ah : (a : ZMod N) - (b : ZMod N) ≠ 0 := by
      intro ag
      have := congrArg ZMod.val (sub_eq_zero.mp ag)
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt ab, Nat.mod_eq_of_lt af] at this
      exact aa this
    have ai : ∑ j : ZMod N, ZMod.stdAddChar (((a : ZMod N) - (b : ZMod N)) * j) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N ah)
    rw [ai]
    simp [aa]
noncomputable def A9 (v:ℝ) (j:ZMod N):ℝ:=
 1-2*v+2*v*(z j).re
lemma bFs (v:ℝ) (j:ZMod N):
 (A9 v j:ℂ)=(z j+z (-j))*(v:ℂ)+(1-2*v):=by
 have aa:z (-j)=(starRingEnd ℂ) (z j):=by
  change ((ZMod.toCircle (-j):Circle):ℂ)=_
  rw [AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
  rfl
 rw [aa,Complex.add_conj]
 unfold A9
 push_cast
 ring
lemma bFp (l:ℕ) (af:l<N):
 wq (fun j:ZMod N=>(z j+z (-j))^l)=
  if 2*(l/2)=l then (l.choose (l/2):ℂ) else 0:=by
 simp_rw [add_pow]
 rw [Yl]
 calc
  _= ∑i∈range (l+1),
   (if i=l-i then (1:ℂ) else 0)*l.choose i:=by
   apply sum_congr rfl
   intro i aa
   have ab:=mem_range.mp aa
   rw [Yk,aoU i (l-i) (by omega) (by omega)]
  _=_:=by
   rw [sum_eq_single (l/2)]
   ·by_cases h:2*(l/2)=l
    ·rw [ite_eq_left (show l/2=l-l/2 by omega),ite_eq_left h,one_mul]
    ·simp [h,show l/2≠l-l/2 by omega]
   ·intro i aa ag
    have:=mem_range.mp aa
    simp [show i≠l-i by omega]
   ·simp [mem_range,show l/2<l+1 by omega]
lemma bFq (s:ℕ) (ag:s<N) (v:ℝ):
 wq (fun j:ZMod N=>(A9 v j:ℂ)^s)=(Mpk (2*s) v:ℂ):=by
 simp_rw [bFs,add_pow,mul_pow]
 rw [Yl]
 let aa (i:ℕ):ℂ:=(v:ℂ)^i*(1-2*v)^(s-i)*s.choose i
 calc
  _= ∑i∈range (s+1),(if 2*(i/2)=i then (i.choose (i/2):ℂ) else 0)*aa i:=by
   apply sum_congr rfl
   intro i ab
   have af:=mem_range.mp ab
   rw [←bFp (N:=N) i (by omega),←Yk]
   congr 1
   funext j
   dsimp [aa]
   ring
  _= ∑i∈(range (s+1)).filter (fun i=>2*(i/2)=i),
   (i.choose (i/2):ℂ)*aa i:=by
   rw [sum_filter]
   apply sum_congr rfl
   intro i _
   split_ifs<;>simp_all
  _=_:=by
   unfold Mpk
   push_cast
   refine sum_nbij' (fun i=>i/2) (fun i=>2*i) ?_ ?_ ?_ ?_ ?_
   ·simp only [mem_filter,mem_range]
    omega
   ·simp only [mem_filter,mem_range]
    omega
   ·simp only [mem_filter,mem_range]
    omega
   ·intro i _
    omega
   ·intro i ab
    have h:=(mem_filter.mp ab).2
    simp only [Nat.mul_div_cancel_left _ (by decide:0<2),h,aa]
    ring
noncomputable def z4 (p:ℝ) (j:ZMod N):ℂ:=(1-p)+p*z j
lemma bFn {W:ℕ} (π:Fin W→ℝ) (j:ZMod N):
 ∏i,z4 (π i) j=
  ∑e:Fin W→Bool,
   z j^(univ.filter fun i=>e i=true).card*
    ((∏i,if e i then π i else 1-π i:ℝ):ℂ):=by
 classical
 let aa (i:Fin W) (b:Bool):ℂ:=
  (if b then z j else 1)*((if b then π i else 1-π i:ℝ):ℂ)
 have ab (i:Fin W):z4 (π i) j= ∑b,aa i b:=by
  simp [z4,aa,mul_comm,add_comm]
 simp_rw [ab]
 rw [prod_univ_sum]
 simp only [Fintype.piFinset_univ]
 apply sum_congr rfl
 intro e _
 simp only [aa,prod_mul_distrib,Complex.ofReal_prod]
 congr 1
 rw [←prod_filter]
 simp
lemma bFo {W:ℕ} (π:Fin W→ℝ) (k:ℕ) (ab:W<N) (aa:k<N):
 wq (fun j:ZMod N=>(∏i,z4 (π i) j)*z (-j)^k)=(ix π k:ℂ):=by
 classical
 simp_rw [bFn,sum_mul]
 rw [Yl]
 unfold ix
 push_cast
 apply sum_congr rfl
 intro e _
 let a:=(univ.filter fun i=>e i=true).card
 have af:a≤W:=(card_le_univ _).trans_eq (Fintype.card_fin W)
 simp_rw [mul_right_comm _ _ (z (-_)^k)]
 rw [Yk,aoU a k (by omega) aa]
 split_ifs<;>simp_all [a]
lemma bFr {W:ℕ} (π:Fin W→ℝ) (k:ℕ) (aa:W<N) (ab:k<N):
 ix π k≤avg (fun j:ZMod N=> ∏i,‖z4 (π i) j‖):=by
 calc
  ix π k≤ ‖(ix π k:ℂ)‖ :=by simpa using le_abs_self (ix π k)
  _= ‖wq (fun j:ZMod N=>(∏i,z4 (π i) j)*z (-j)^k)‖ :=by rw [bFo π k aa ab]
  _≤_:=by
   unfold wq avg
   rw [norm_div,ZMod.card]
   simp only [Complex.norm_natCast]
   apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
   refine (norm_sum_le _ _).trans_eq ?_
   simp [norm_prod,norm_pow,Qc]
lemma aoT {p v:ℝ} (af:v≤p*(1-p)) (j:ZMod N):
 ‖z4 p j‖ ≤ √(A9 v j):=by
 have ag:=Complex.sq_norm_sub_sq_re (z j)
 rw [Qc] at ag
 have aa:=Complex.re_le_norm (z j)
 rw [Qc] at aa
 have ab: ‖z4 p j‖ ^2=1-2*(p*(1-p))*(1-(z j).re):=by
  simp [z4,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  nlinarith [show p^2*((z j).re^2+(z j).im^2-1)=0 by
   rw [show (z j).re^2+(z j).im^2-1=0 by linarith];ring]
 apply Real.le_sqrt_of_sq_le
 rw [ab,A9]
 nlinarith [mul_nonneg (sub_nonneg.mpr af) (sub_nonneg.mpr aa)]
lemma bFt {v:ℝ} (ab:0≤v) (af:v≤1/4) (j:ZMod N):
 0≤A9 v j:=by
 have aa:=(abs_le.mp (Complex.abs_re_le_norm (z j))).1
 rw [Qc] at aa
 unfold A9
 nlinarith [mul_nonneg ab (show 0≤(z j).re+1 by linarith)]
lemma bFm {W:ℕ} (aa:Even W) (ag:W<N) {v:ℝ} (ab:0≤v)
 (af:v≤1/4):
 avg (fun j:ZMod N=>(√(A9 v j))^W)=Mpk W v:=by
 obtain ⟨s,rfl⟩:=aa
 have h:=bFq (N:=N) s (by omega) v
 rw [show 2*s=s+s by omega] at h
 apply Complex.ofReal_injective
 convert h using 1
 unfold avg wq
 rw [ZMod.card]
 push_cast
 congr 1
 apply sum_congr rfl
 intro j _
 rw [show s+s=2*s by omega,pow_mul]
 norm_cast
 rw [Real.sq_sqrt (bFt ab af j)]
end DG
open Gamgee.DFR.DG
namespace DG
lemma Iv (W:ℕ) {v:ℝ} (aa:0≤v) (ab:v≤1/4):0<Mpk W v:=by
 unfold Mpk
 have h:0<1-2*v:=by linarith
 apply sum_pos'
 ·intro i _
  positivity
 ·refine ⟨0,by simp,?_⟩
  simpa using pow_pos h (W/2)
lemma bFl {ι:Type*} [Fintype ι] (f g:ι→ℝ)
 (af: ∀j,0≤f j) (ag: ∀j,0≤g j) (aa:0<avg f) (hG:0<avg g)
 {a b:ℝ} (ah:0≤a) (aj:0≤b) (ab:a+b=1):
 avg (fun j=>f j^a*g j^b)≤avg f^a*avg g^b:=by
 let c:=avg f^a*avg g^b
 have ak j:
  f j^a*g j^b≤c*(a/avg f*f j+b/avg g*g j):=by
  have h:=Real.geom_mean_le_arith_mean2_weighted ah aj
   (div_nonneg (af j) aa.le) (div_nonneg (ag j) hG.le) ab
  rw [Real.div_rpow (af j) aa.le,Real.div_rpow (ag j) hG.le,div_mul_div_comm,
   div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos aa _) (Real.rpow_pos_of_pos hG _))] at h
  exact h.trans_eq (by dsimp [c];ring)
 refine (avg_mono ak).trans_eq ?_
 rw [avg_const_mul]
 have ai:avg (fun j=>a/avg f*f j+b/avg g*g j)=1:=by
  rw [show avg (fun j=>a/avg f*f j+b/avg g*g j)=
   avg (fun j=>a/avg f*f j)+avg (fun j=>b/avg g*g j) by
    simp only [avg,sum_add_distrib,add_div]]
  rw [avg_const_mul,avg_const_mul,div_mul_cancel₀ _ aa.ne',div_mul_cancel₀ _ hG.ne',ab]
 rw [ai,mul_one]
lemma aoV {x:ℝ} (aa:0≤x) {W i:ℕ} (ab:0<W):
 (x^W)^((i:ℝ)/W)=x^i:=by
 rw [←Real.rpow_natCast,←Real.rpow_mul aa,show (W:ℝ)*(i/(W:ℝ))=i by field_simp,
  Real.rpow_natCast]
end DG
theorem bkF (W:ℕ):bj2 W:=by
 classical
 intro he hw π v₀ v₁ F hv₀ hv₀' hv₁ hv₁' _ hin hout k
 let N:=W+k+1
 have:NeZero N:=⟨by dsimp [N];omega⟩
 have hwN:W<N:=by dsimp [N];omega
 have hkN:k<N:=by dsimp [N];omega
 let f (v:ℝ) (j:ZMod N):= √(A9 v j)
 have hfc (v:ℝ) (j:ZMod N):0≤f v j:=Real.sqrt_nonneg _
 have hcard:F.card≤W:=(card_le_univ _).trans_eq (Fintype.card_fin W)
 have hw':(W:ℝ)≠0:=Nat.cast_ne_zero.mpr hw.ne'
 have hab:((W-F.card:ℕ):ℝ)/W+(F.card:ℝ)/W=1:=by
  rw [Nat.cast_sub hcard,←add_div]
  field_simp
  ring
 have hprod (j:ZMod N): ∏i,‖z4 (π i) j‖ ≤
  (f v₀ j^W)^(((W-F.card:ℕ):ℝ)/W)*(f v₁ j^W)^((F.card:ℝ)/W):=by
  rw [aoV (hfc _ _) hw,aoV (hfc _ _) hw]
  calc
   _≤ ∏i,if i∈F then f v₁ j else f v₀ j:=by
    apply prod_le_prod₀ (fun _ _=>norm_nonneg _)
    intro i _
    split_ifs with hi
    ·exact aoT (hin i hi) j
    ·exact aoT (hout i hi) j
   _=_:=by
    rw [prod_ite]
    simp [←compl_eq_univ_sdiff,mul_comm,filter_not,card_compl]
 have hm (v:ℝ) (h:0≤v) (h':v≤1/4):
  avg (fun j=>f v j^W)=Mpk W v:=bFm he hwN h h'
 have h:=bFl (fun j=>f v₀ j^W) (fun j=>f v₁ j^W)
  (fun j=>pow_nonneg (hfc _ _) _) (fun j=>pow_nonneg (hfc _ _) _)
  ((hm _ hv₀ hv₀').symm▸Iv W hv₀ hv₀') ((hm _ hv₁ hv₁').symm▸Iv W hv₁ hv₁')
  (a:=((W-F.card:ℕ):ℝ)/W) (b:=(F.card:ℝ)/W) (by positivity) (by positivity) hab
 rw [hm _ hv₀ hv₀',hm _ hv₁ hv₁'] at h
 rw [←show ((W-F.card:ℕ):ℝ)/W=1-(F.card:ℝ)/W by linarith]
 exact (bFr π k hwN hkN).trans ((avg_mono hprod).trans h)
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.DFR
namespace Tilt
noncomputable def fB (p:ℝ) (b:Bool):ℝ:=if b then p else 1-p
def io {W:ℕ} (e:Fin W→Bool):=(univ.filter fun i=>e i=true).card
lemma bFi {W:ℕ} (p:Fin W→ℝ):
 ∑e:Fin W→Bool,(∏i,fB (p i) (e i))=1:=by
 classical
 rw [←Fintype.piFinset_univ (β:=fun _:Fin W=>Bool),←prod_univ_sum]
 simp [fB]
lemma aoO {W:ℕ} (p:Fin W→ℝ) (r:ℕ):
 ∑j∈range (W+1),ix p (r+j)=
  ∑e:Fin W→Bool,if r≤ io e then∏i,fB (p i) (e i) else 0:=by
 classical
 unfold ix
 rw [sum_comm]
 apply sum_congr rfl
 intro e _
 have ab:io e≤W:=(card_le_univ _).trans_eq (Fintype.card_fin W)
 change (∑j∈range (W+1),if io e=r+j then _ else _)=_
 by_cases aa:r≤ io e
 ·rw [sum_eq_single (io e-r)]
  ·rw [ite_eq_left (show io e=r+(io e-r) by omega),ite_eq_left aa]
   rfl
  ·intro j _ af
   rw [ite_eq_right (show io e≠r+j by omega)]
  ·simp [show io e-r<W+1 by omega]
 ·simp [aa,show∀j,io e≠r+j by intro j;omega]
noncomputable def gn (t p:ℝ):=t*p/bt t p
lemma Yj {t p:ℝ} (ht:1<t) (aa:0≤p):
 1-gn t p=(1-p)/bt t p:=by
 unfold gn
 field_simp [(gO ht aa).ne']
 unfold bt
 ring
lemma aoR {t p:ℝ} (ht:1<t) (aa:0≤p) (ab:p≤1):
 0≤gn t p∧gn t p≤1:=by
 constructor
 ·exact div_nonneg (mul_nonneg (by linarith) aa) (gO ht aa).le
 ·have h:=div_nonneg (sub_nonneg.mpr ab) (gO ht aa).le
  linarith [Yj ht aa]
lemma bFj {W : ℕ} {t : ℝ} (ht : 1 < t) (p : Fin W → ℝ)
    (hp : ∀ i, 0 ≤ p i) (k : ℕ) :
    ix p k * t^k =
      (∏ i, bt t (p i)) * ix (fun i => gn t (p i)) k := by
  classical
  unfold ix
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro e _
  split_ifs with he
  · have hpow : t^k = ∏ i, if e i = true then t else 1 := by
      rw [← prod_filter, prod_const, he]
    rw [hpow, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    cases h : e i
    · simp [Yj ht (hp i)]
      field_simp [(gO ht (hp i)).ne']
    · simp [gn]
      field_simp [(gO ht (hp i)).ne']
  · simp
lemma aoM {W:ℕ} {p:Fin W→ℝ} (aa: ∀i,0≤p i∧p i≤1) (k:ℕ):
 0≤ ix p k:=by
 unfold ix
 apply sum_nonneg
 intro e _
 split_ifs
 ·exact prod_nonneg fun i _=>by split_ifs<;>linarith [(aa i).1,(aa i).2]
 ·rfl
theorem bj8 {W:ℕ} (p:Fin W→ℝ) (r:ℕ) {t C:ℝ} (ht:1<t)
 (aa: ∀i,0≤p i∧p i≤1) (ag: ∀k,ix (fun i=>gn t (p i)) k≤C):
 (∑e:Fin W→Bool,if r≤ io e then∏i,fB (p i) (e i) else 0)≤
  (∏i,bt t (p i))/t^r*min 1 (C*t/(t-1)):=by
 classical
 let u i:=gn t (p i)
 have ab i:0≤u i∧u i≤1:=aoR ht (aa i).1 (aa i).2
 have af:0<t:=by linarith
 have aj:0≤C:=(aoM ab 0).trans (ag 0)
 rw [←aoO]
 have ai (j:ℕ):ix p (r+j)=
  ((∏i,bt t (p i))/t^r)*(ix u (r+j)*t⁻¹^j):=by
  have h:=bFj ht p (fun i=>(aa i).1) (r+j)
  rw [pow_add] at h
  dsimp [u]
  rw [inv_pow]
  field_simp [af.ne']
  linarith only [h]
 simp_rw [ai]
 rw [←mul_sum]
 apply mul_le_mul_of_nonneg_left _ (div_nonneg (prod_nonneg fun i _=>(gO ht (aa i).1).le)
  (pow_pos af _).le)
 have ah:t⁻¹ <1:=inv_lt_one_of_one_lt₀ ht
 apply le_min
 ·calc
  _≤ ∑j∈range (W+1),ix u (r+j):=
   sum_le_sum fun j _=>mul_le_of_le_one_right (aoM ab _) (pow_le_one₀ (by positivity) ah.le)
  _≤1:=by
   rw [aoO,←bFi u]
   apply sum_le_sum
   intro e _
   split_ifs
   ·rfl
   ·apply prod_nonneg
    intro i _
    unfold fB
    split_ifs<;>linarith [(ab i).1,(ab i).2]
 ·calc
  _≤ ∑j∈range (W+1),C*t⁻¹ ^j:=
   sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (ag _) (by positivity)
  _≤_:=by
   rw [←mul_sum,geom_sum_eq ah.ne,show C*t/(t-1)=C*(t/(t-1)) by ring]
   apply mul_le_mul_of_nonneg_left _ aj
   rw [div_le_iff_of_neg (by linarith)]
   have ak:t/(t-1)*(t⁻¹ -1)= -1:=by field_simp [af.ne',(sub_pos.mpr ht).ne'];ring
   rw [ak]
   linarith [show 0≤t⁻¹ ^(W+1) by positivity]
lemma aoP {t a b:ℝ} (ht:1<t) (aa:0≤a) (ab:a≤b):
 gn t a≤gn t b:=by
 unfold gn
 rw [div_le_div_iff₀ (gO ht aa) (gO ht (aa.trans ab))]
 unfold bt
 nlinarith [mul_nonneg (show 0≤t by linarith) (sub_nonneg.mpr ab)]
lemma aoQ {t p:ℝ} (ht:1<t) (aa:0≤p):
 gn t p*(1-gn t p)=Vt t p:=by
 rw [Yj ht aa]
 unfold gn Vt
 ring
lemma aoS {t a p b:ℝ} (ht:1<t) (aa:0≤a) (ab:a≤p) (af:p≤b):
 min (Vt t a) (Vt t b)≤gn t p*(1-gn t p):=by
 have ag:=aoP ht aa ab
 have ah:=aoP ht (aa.trans ab) af
 rw [←aoQ ht aa,←aoQ ht ((aa.trans ab).trans af)]
 by_cases h:gn t p≤1/2
 ·apply (min_le_left _ _).trans
  nlinarith [mul_nonneg (sub_nonneg.mpr ag) (show 0≤1-gn t a-gn t p by linarith)]
 ·apply (min_le_right _ _).trans
  nlinarith [mul_nonneg (sub_nonneg.mpr ah) (show 0≤gn t b+gn t p-1 by linarith)]
lemma Yg {q:ℝ} (af:0≤q) (ag:q≤1/2) (aa:ℕ) {i j:ℕ}
 (ab:i≤j):pl q aa j≤pl q aa i:=by
 unfold pl
 have h:=pow_le_pow_of_le_one (show 0≤1-2*q by linarith) (show 1-2*q≤1 by linarith)
  (show 2*aa-j≤2*aa-i by omega)
 linarith
lemma bFk {q t:ℝ} (hq:0≤q) (af:q≤1/2) (ht:1<t) (aa T:ℕ):
 0≤v1 q aa t T∧v1 q aa t T≤1/4:=by
 have ab (l:ℕ):=T9 ht (p:=1-pl q aa l) (by linarith [(uw hq af aa l).2])
  (by linarith [(uw hq af aa l).1])
 exact ⟨le_min (ab T).1 (ab 0).1,(min_le_left _ _).trans (ab T).2⟩
lemma bEW {W aa T:ℕ} (ao:Even W) (ar:0<W) {q t:ℝ} (hq:0≤q)
 (ab:q≤1/2) (ht:1<t) (l:Fin W→ℕ) (aq: ∀i,l i≤T)
 (F:Finset (Fin W)) (k:ℕ):
 ix (fun i=>gn t (if i∈F then 1-pl q aa (l i) else pl q aa (l i))) k≤
  Mpk W (v0 q aa t T)*Ech W q aa t T^F.card:=by
 let p (i:Fin W):=if i∈F then 1-pl q aa (l i) else pl q aa (l i)
 have an i:0≤p i∧p i≤1:=by
  have h:=uw hq ab aa (l i)
  dsimp [p];split_ifs<;>constructor<;>linarith
 have al i:=Yg hq ab aa (aq i)
 have ak i:=Yg hq ab aa (Nat.zero_le (l i))
 have ag:=Nc hq ab aa T ht
 have ah:=bFk hq ab ht aa T
 have h:=bkF W ao ar (fun i=>gn t (p i)) _ _ F ag.1 ag.2 ah.1 ah.2
  (fun i=>aoR ht (an i).1 (an i).2)
  (fun i aj=>by
   simp only [p,aj,ite_true,v1]
   rw [min_comm]
   apply aoS ht<;>linarith [(uw hq ab aa 0).2,al i,ak i])
  (fun i aj=>by
   simp only [p,aj,ite_false]
   exact aoS ht (uw hq ab aa T).1 (al i) (ak i)) k
 apply h.trans
 let A:=Mpk W (v0 q aa t T)
 let B:=Mpk W (v1 q aa t T)
 have af:0<A:=DG.Iv W ag.1 ag.2
 have ai:0<B:=DG.Iv W ah.1 ah.2
 change A^(1-(F.card:ℝ)/W)*B^((F.card:ℝ)/W)≤A*_
 calc
  _=A*(((B/A)^((1:ℝ)/W))^F.card):=by
   rw [←Real.rpow_natCast _ F.card,←Real.rpow_mul (div_pos ai af).le,
    show (1:ℝ)/W*(F.card:ℝ)=(F.card:ℝ)/W by ring,
    Real.div_rpow ai.le af.le,Real.rpow_sub af,Real.rpow_one]
   ring
  _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg (div_pos ai af).le _)
   (le_max_right _ _) _) af.le
lemma bEY {q t:ℝ} (hq:0≤q) (ab:q≤1/2) (ht:1<t)
 (aa l:ℕ) (ao:l≤2*aa):bt t (pl q aa l)≤bt t (pl q aa 0)*Lch q aa t^l:=by
 have ai i:=gO ht (uw hq ab aa i).1
 have ag:=TX hq ab aa ht
 induction l with
 |zero=>simp
 |succ i an=>
  have hstep:bt t (pl q aa (i+1))≤bt t (pl q aa i)*Lch q aa t:=by
   unfold Lch
   rw [←mul_div_assoc,le_div_iff₀ (ai 0)]
   let x:=1-2*q
   have al:0≤x:=by dsimp [x];linarith
   have af:x≤1:=by dsimp [x];linarith
   have ak:x^(2*aa-1)≤x^(2*aa-(i+1)):=
    pow_le_pow_of_le_one al af (by omega)
   unfold bt pl
   change (1+(t-1)*((1-x^(2*aa-(i+1)))/2))*(1+(t-1)*((1-x^(2*aa-0))/2))≤
    (1+(t-1)*((1-x^(2*aa-i))/2))*(1+(t-1)*((1-x^(2*aa-1))/2))
   have ah:x^(2*aa-i)=x^(2*aa-(i+1))*x:=by rw [←pow_succ];congr 1;omega
   have aj:x^(2*aa-0)=x^(2*aa-1)*x:=by rw [←pow_succ];congr 1;omega
   rw [ah,aj]
   nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) (show 0≤t+1 by linarith))
    (sub_nonneg.mpr af)) (sub_nonneg.mpr ak)]
  rw [pow_succ,←mul_assoc]
  exact hstep.trans (mul_le_mul_of_nonneg_right (an (by omega)) ag)
theorem bj9 {W aa T : ℕ} (aw : Even W) (aE : 0 < W) {q t : ℝ} (hq : 0 ≤ q)
    (ab : q ≤ 1/2) (ht : 1 < t) (l : Fin W → ℕ) (ak : ∀ i, l i ≤ T)
    (aA : ∀ i, l i ≤ 2*aa) (F : Finset (Fin W)) :
    (∑ e : Fin W → Bool, if W/2 ≤ io e then
      ∏ i, fB (if i ∈ F then 1-pl q aa (l i) else pl q aa (l i)) (e i) else 0) ≤
      base W q aa t T * ∏ i, (Lch q aa t ^ l i * if i ∈ F then Rch W q aa t T else 1) := by
  classical
  let p i := if i ∈ F then 1-pl q aa (l i) else pl q aa (l i)
  let E := Ech W q aa t T
  let A := Mpk W (v0 q aa t T)
  have ag i : 0 ≤ p i ∧ p i ≤ 1 := by
    have h := uw hq ab aa (l i)
    dsimp [p]; split_ifs <;> constructor <;> linarith
  have ai : 1 ≤ E := le_max_left _ _
  have aq := zero_le_one.trans ai
  have ao := (DG.Iv W (Nc hq ab aa T ht).1 (Nc hq ab aa T ht).2).le
  have ah : 0 < t := by linarith
  have ax : 0 ≤ min 1 (A*t/(t-1)) := le_min zero_le_one
    (div_nonneg (mul_nonneg ao ah.le) (sub_nonneg.mpr ht.le))
  have af j := gO ht (uw hq ab aa j).1
  have au j := gO ht (p := 1-pl q aa j) (by linarith [(uw hq ab aa j).2])
  have aD i : bt t (1-pl q aa (l i)) / bt t (pl q aa (l i)) ≤
      bt t (1-pl q aa T) / bt t (pl q aa T) := by
    have h := Yg hq ab aa (ak i)
    apply div_le_div₀ (au T).le _ (af T) _
    · unfold bt; nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr h)]
    · unfold bt; nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr h)]
  have av i : bt t (p i) * (if i ∈ F then E else 1) ≤
      bt t (pl q aa 0) * (Lch q aa t ^ l i * if i ∈ F then Rch W q aa t T else 1) := by
    have al := bEY hq ab ht aa (l i) (aA i)
    by_cases aj : i ∈ F
    · simp only [aj, ite_true, p]
      have ar : E * (bt t (1-pl q aa (l i)) / bt t (pl q aa (l i))) ≤ Rch W q aa t T := by
        unfold Rch
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (aD i) aq
      calc
        _ = bt t (pl q aa (l i)) * (E * (bt t (1-pl q aa (l i)) / bt t (pl q aa (l i)))) := by
          field_simp [(af (l i)).ne']
        _ ≤ bt t (pl q aa (l i)) * Rch W q aa t T := mul_le_mul_of_nonneg_left ar (af _).le
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right al (aet hq ab _ _ _ ht)
    · simpa [aj, p] using al
  have an := prod_le_prod₀ (s := univ) (fun i _ =>
    mul_nonneg (gO ht (ag i).1).le (show 0 ≤ (if i ∈ F then E else 1) by split_ifs <;> positivity))
      (fun i _ => av i)
  simp only [prod_mul_distrib, Fintype.prod_ite_mem, prod_const, card_univ, Fintype.card_fin] at an
  have aB := bj8 p (W/2) ht ag (bEW aw aE hq ab ht l ak F)
  apply aB.trans
  have ay : min 1 (A * E ^ F.card * t / (t-1)) ≤ min 1 (A*t/(t-1)) * E^F.card := by
    by_cases h : 1 ≤ A*t/(t-1)
    · rw [min_eq_left h, one_mul]
      exact (min_le_left _ _).trans (one_le_pow₀ ai)
    · rw [min_eq_right (le_of_not_ge h)]
      exact (min_le_right _ _).trans_eq (by ring)
  calc
    _ ≤ ((∏ i, bt t (p i)) / t^(W/2)) * (min 1 (A*t/(t-1)) * E^F.card) :=
      mul_le_mul_of_nonneg_left ay (div_nonneg (prod_nonneg fun i _ => (gO ht (ag i).1).le)
        (pow_pos ah _).le)
    _ = ((∏ i, bt t (p i)) * E^F.card) * (min 1 (A*t/(t-1)) / t^(W/2)) := by ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right an (div_nonneg ax (pow_pos ah _).le)).trans_eq
      unfold base
      dsimp [A]
      simp only [prod_mul_distrib, Fintype.prod_ite_mem, prod_const]
      ring
section
variable {X I:Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
noncomputable def fZ (q:ℝ) (b:X→Bool):ℝ:= ∏x,fB q (b x)
def bit (b:Bool):ZMod 2:=if b then 1 else 0
def yN (b:X→Bool):ZMod 2:= ∑x,bit (b x)
noncomputable def x7:AddChar (ZMod 2) ℝ where
 toFun x:=(ReedMuller.sgn x:ℝ)
 map_zero_eq_one':=by simp [ReedMuller.sgn]
 map_add_eq_mul' x y:=by exact_mod_cast ReedMuller.D0 x y
lemma bE8 (q:ℝ): ∑b:X→Bool,fZ q b=1:=by
 classical
 unfold fZ
 rw [←Fintype.piFinset_univ (β:=fun _:X=>Bool),←prod_univ_sum]
 simp [fB]
lemma bE9 (q:ℝ):
 ∑b:X→Bool,fZ q b*x7 (yN b)=(1-2*q)^Fintype.card X:=by
 classical
 have aa (s:Finset X) (b:X→Bool):x7 (∑x∈s,bit (b x))= ∏x∈s,x7 (bit (b x)):=by
  induction s using Finset.induction_on with
  |empty=>simp
  |insert x s ab af=>simp [ab,af,AddChar.map_add_eq_mul]
 simp only [yN,aa,fZ,←prod_mul_distrib]
 rw [←Fintype.piFinset_univ (β:=fun _:X=>Bool),←prod_univ_sum _
  (fun (_:X) (b:Bool)=>fB q b*x7 (bit b))]
 simp [fB,x7,ReedMuller.sgn,bit,sub_eq_add_neg,two_mul]
 ring
lemma bFh (q:ℝ) (aa:ZMod 2) (e:Bool):
 (∑b:X→Bool,if yN b+aa=bit e then fZ q b else 0)=
  fB (if aa=1 then 1-(1-(1-2*q)^Fintype.card X)/2
   else (1-(1-2*q)^Fintype.card X)/2) e:=by
 classical
 have h (x:ZMod 2):
  (if x+aa=bit e then (1:ℝ) else 0)=(1+x7 x*x7 aa*x7 (bit e))/2:=by
  have ag: ∀x f:ZMod 2,∀e:Bool,2*(if x+f=bit e then (1:ℤ) else 0)=
   1+ReedMuller.sgn x*ReedMuller.sgn f*ReedMuller.sgn (bit e):=by decide
  rw [eq_div_iff (by norm_num)]
  change _=1+(ReedMuller.sgn x:ℝ)*(ReedMuller.sgn aa:ℝ)*(ReedMuller.sgn (bit e):ℝ)
  have ab:=ag x aa e
  split_ifs at ab⊢ <;>norm_num at ab⊢ <;>exact_mod_cast ab
 have ht:=bE8 (X:=X) q
 have af:=bE9 (X:=X) q
 calc
  _= ∑b:X→Bool,(fZ q b+fZ q b*x7 (yN b)*(x7 aa*x7 (bit e)))/2:=by
   apply sum_congr rfl
   intro b _
   rw [show (if yN b+aa=bit e then fZ q b else 0)=
    fZ q b*(if yN b+aa=bit e then 1 else 0) by split_ifs<;>simp,h]
   ring
  _=_:=by
   rw [←sum_div,sum_add_distrib,←sum_mul,ht,af]
   rcases (show∀x:ZMod 2,x=0∨x=1 by decide) aa with rfl|rfl<;>
    cases e<;>norm_num [fB,bit,x7,ReedMuller.sgn]<;>ring
lemma bE_ {Y:I→Type*} [∀i,Fintype (Y i)] [∀i,DecidableEq (Y i)] (q:ℝ)
 (aa:I→ZMod 2) (g:(I→Bool)→ℝ):
 (∑b:(i:I)→Y i→Bool,(∏i,fZ q (b i))*
  g (fun i=>decide (yN (b i)+aa i=1)))=
 ∑e:I→Bool,(∏i,fB (if aa i=1 then 1-(1-(1-2*q)^Fintype.card (Y i))/2
  else (1-(1-2*q)^Fintype.card (Y i))/2) (e i))*g e:=by
 classical
 let af (b:(i:I)→Y i→Bool):=fun i=>decide (yN (b i)+aa i=1)
 have ab (x:ZMod 2) (e:Bool):x=bit e↔decide (x=1)=e:=by
  have ah: ∀(x:ZMod 2) (e:Bool),x=bit e↔decide (x=1)=e:=by decide
  exact ah x e
 simp_rw [←bFh (X:=Y _) q,prod_univ_sum,Fintype.piFinset_univ,sum_mul]
 rw [sum_comm]
 apply sum_congr rfl
 intro b _
 symm
 rw [sum_eq_single (af b)]
 ·congr 1
  apply prod_congr rfl
  intro i _
  rw [ite_eq_left ((ab _ _).mpr rfl)]
 ·intro e _ aj
  have ag: ∃i,e i≠af b i:=Function.ne_iff.mp aj
  obtain ⟨i,ai⟩:=ag
  rw [prod_eq_zero (mem_univ i) (ite_eq_right (show yN (b i)+aa i≠bit (e i) from
   fun h=>ai ((ab _ _).mp h).symm)),zero_mul]
 ·simp
end
section
variable {X I:Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
variable (owner:X→Option I)
abbrev Fiber (o:Option I):={x:X//owner x=o}
noncomputable def Yh:(X→Bool)≃
 (Fiber owner none→Bool)×((i:I)→Fiber owner (some i)→Bool):=
 (Equiv.piCongrFiberwise (f:=owner) (fun _=>Equiv.refl _)).trans Equiv.piOptionEquivProd
variable (useBit:I→X→Prop) [∀i,DecidablePred (useBit i)]
def A8 (b:X→Bool) (i:I):ZMod 2:=
 ∑x,if useBit i x then bit (b x) else 0
def Ez (s:Fiber owner none→Bool) (i:I):ZMod 2:=
 ∑x,if useBit i x.1 then bit (s x) else 0
omit [DecidableEq X] in
lemma bFd (ho: ∀x i,owner x=some i→ ∀j,useBit j x↔i=j)
 (b:X→Bool) (i:I):
 A8 useBit b i=yN ((Yh owner b).2 i)+Ez owner useBit ((Yh owner b).1) i:=by
 classical
 unfold A8
 rw [←Fintype.sum_fiberwise owner,Fintype.sum_option,add_comm]
 congr 1
 rw [sum_eq_single i]
 ·change (∑x:Fiber owner (some i),if useBit i x.1 then bit (b x.1) else 0)=
  ∑x:Fiber owner (some i),bit (b x.1)
  exact sum_congr rfl fun x _=>ite_eq_left ((ho _ _ x.2 _).mpr rfl)
 ·intro j _ hji
  apply sum_eq_zero
  intro x _
  exact ite_eq_right fun hu=>hji ((ho _ _ x.2 _).mp hu)
 ·simp
lemma bE1 (q:ℝ)
 (aa: ∀x i,owner x=some i→ ∀j,useBit j x↔i=j) (g:(I→Bool)→ℝ):
 (∑b:X→Bool,fZ q b*g (fun i=>decide (A8 useBit b i=1)))=
 ∑s:Fiber owner none→Bool,fZ q s* ∑e:I→Bool,
  (∏i,fB (if Ez owner useBit s i=1 then
   1-(1-(1-2*q)^Fintype.card (Fiber owner (some i)))/2
   else (1-(1-2*q)^Fintype.card (Fiber owner (some i)))/2) (e i))*g e:=by
 classical
 trans∑z:(Fiber owner none→Bool)×((i:I)→Fiber owner (some i)→Bool),
  (fZ q z.1* ∏i,fZ q (z.2 i))*
   g (fun i=>decide (yN (z.2 i)+Ez owner useBit z.1 i=1))
 ·apply Fintype.sum_equiv (Yh owner)
  intro b
  congr 1
  ·unfold fZ
   rw [←Fintype.prod_fiberwise owner,Fintype.prod_option]
   rfl
  ·congr 1
   funext i
   rw [bFd owner useBit aa]
 ·rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  simp_rw [mul_assoc]
  rw [←mul_sum,bE_]
end
section
variable {I X:Type*} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
variable (U:I→X→Prop) [∀i,DecidablePred (U i)]
def vf (x:X):=univ.filter (fun i=>U i x)
noncomputable def eQ (x:X):Option I:=
 if h:(vf U x).card=1 then some (card_eq_one.mp h).choose else none
omit [Fintype X] [DecidableEq I] [DecidableEq X] in
lemma Yi (x:X) (i:I) (h:eQ U x=some i) (j:I):
 U j x↔i=j:=by
 classical
 unfold eQ at h
 split at h
 next hc=>
  replace h:=Option.some.inj h
  have he:vf U x={i}:=(card_eq_one.mp hc).choose_spec.trans (congrArg singleton h)
  rw [←show j∈vf U x↔U j x by simp [vf],he,mem_singleton,eq_comm]
 next=>contradiction
omit [Fintype X] [DecidableEq I] [DecidableEq X] in
lemma aoN (x:X):eQ U x=none↔(vf U x).card≠1:=by
 unfold eQ
 split<;>simp_all
noncomputable def yO (i:I):=
 (univ.filter fun x:Fiber (eQ U) none=>U i x.1).card
omit [DecidableEq X] in
lemma bE2 (i:I):
 (univ.filter (U i)).card=Fintype.card (Fiber (eQ U) (some i))+yO U i:=by
 classical
 rw [yO,card_filter,card_filter,←Fintype.sum_fiberwise (eQ U),Fintype.sum_option,add_comm]
 congr 1
 rw [sum_eq_single i]
 ·have hall (x:Fiber (eQ U) (some i)):=(Yi U _ _ x.2 i).mpr rfl
  simp [hall]
 ·intro j _ hji
  apply sum_eq_zero
  intro x _
  simp [(Yi U _ _ x.2 _).not.mpr hji]
 ·simp
omit [DecidableEq X] in
lemma bE7 {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2) (b : X → Bool) : 0 ≤ fZ q b :=
 prod_nonneg fun x _ => by unfold fB; split_ifs <;> linarith
lemma bEV {q t:ℝ} (hq:0≤q) (ab:q≤1/2) (ht:1<t) (W aa T:ℕ):
 1≤Rch W q aa t T:=by
 unfold Rch
 have h:=uw hq ab aa T
 rw [le_div_iff₀ (gO ht h.1),one_mul]
 calc
  _≤bt t (1-pl q aa T):=by unfold bt;nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (show 0≤1-2*pl q aa T by linarith)]
  _≤_:=le_mul_of_one_le_left (gO ht (by linarith:0≤1-pl q aa T)).le (le_max_left _ _)
omit [DecidableEq I] [DecidableEq X] in
lemma bFf {L R : ℝ} (hL : 0 ≤ L) (hR : 1 ≤ R) (s : Fiber (eQ U) none → Bool) (i : I) :
    (L ^ yO U i * if Ez (eQ U) U s i = 1 then R else 1) ≤
      ∏ x : Fiber (eQ U) none, if U i x.1 then L * (if s x then R else 1) else 1 := by
  classical
  rw [← prod_filter, prod_mul_distrib, prod_const]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hL _)
  rw [← prod_filter, prod_const]
  let n := ((univ.filter fun x : Fiber (eQ U) none => U i x.1).filter (fun x => s x = true)).card
  change (if _ then R else 1) ≤ R^n
  split_ifs with hf
  · have hn : n ≠ 0 := by
      intro h0
      have hem := card_eq_zero.mp h0
      have hall : ∀ x : Fiber (eQ U) none, U i x.1 → s x = false := by
        intro x hx
        cases he : s x
        · rfl
        · have hh : x ∈ ((univ.filter fun x : Fiber (eQ U) none => U i x.1).filter (fun x => s x = true)) := by simp [hx, he]
          rw [hem] at hh
          exact (notMem_empty _ hh).elim
      have : Ez (eQ U) U s i = 0 := sum_eq_zero fun x _ => by
        by_cases hx : U i x.1 <;> simp [hx, hall x, bit]
      exact zero_ne_one (this.symm.trans hf)
    simpa using (pow_le_pow_right₀ hR (show 1 ≤ n by omega))
  · exact one_le_pow₀ hR
omit [DecidableEq I] in
lemma bFe (q L R:ℝ):
 (∑s:Fiber (eQ U) none→Bool,fZ q s*
  ∏i,∏x:Fiber (eQ U) none,if U i x.1 then L*(if s x then R else 1) else 1)=
 ∏x:X,if 2≤(vf U x).card then
  L^(vf U x).card*(1-q+q*R^(vf U x).card) else 1:=by
 classical
 let D (x:X):=(vf U x).card
 let G (x:X):=L^D x*(1-q+q*R^D x)
 have hg (x:X) (hx:D x=0):G x=1:=by simp [G,hx]
 trans∏x:Fiber (eQ U) none,G x.1
 ·simp_rw [prod_comm (s:=(univ:Finset I)) (t:=(univ:Finset (Fiber (eQ U) none))),
  ←prod_filter,prod_const]
  unfold fZ
  simp_rw [←prod_mul_distrib]
  change (∑s:Fiber (eQ U) none→Bool,∏x,fB q (s x)*(L*(if s x then R else 1))^D x.1)=_
  rw [←Fintype.piFinset_univ (β:=fun _:Fiber (eQ U) none=>Bool),
   ←prod_univ_sum _ (fun (x:Fiber (eQ U) none) (b:Bool)=>fB q b*(L*(if b then R else 1))^D x.1)]
  apply prod_congr rfl
  intro x _
  simp [G,fB,mul_pow]
  ring
 ·rw [←prod_subtype (univ.filter (fun x:X=>eQ U x=none)) (fun x=>by simp) G,prod_filter]
  apply prod_congr rfl
  intro x _
  change (if eQ U x=none then G x else 1)=if 2≤D x then G x else 1
  simp only [aoN]
  change (if D x≠1 then G x else 1)=_
  split_ifs<;>first|rfl|apply hg;omega|omega
end
section
def GY {W m:ℕ} (e:Fin m×Fin W→Bool):ℝ:=
 ∏k,if W/2≤ io (fun j=>e (k,j)) then 1 else 0
lemma bEX {W m:ℕ} (p:Fin m×Fin W→ℝ):
 (∑e:Fin m×Fin W→Bool,(∏i,fB (p i) (e i))*GY e)=
 ∏k,∑b:Fin W→Bool,if W/2≤ io b then∏j,fB (p (k,j)) (b j) else 0:=by
 classical
 rw [prod_univ_sum,Fintype.piFinset_univ]
 apply Fintype.sum_equiv (Equiv.curry _ _ _)
 intro e
 rw [Fintype.prod_prod_type,GY,←prod_mul_distrib]
 apply prod_congr rfl
 intro k _
 change _=if W/2≤ io (fun j=>e (k,j)) then _ else 0
 split_ifs<;>simp
def Qb (L R q:ℝ) (h:ℕ):=if 2≤h then L^h*(1-q+q*R^h) else 1
lemma bE6 {W aa T m:ℕ} {X:Type*} [Fintype X] [DecidableEq X]
 (U:Fin m×Fin W→X→Prop) [∀i,DecidablePred (U i)] {q t:ℝ}
 (hq:0≤q) (ab:q≤1/2) (ht:1<t) (aq:Even W) (ax:0<W)
 (ar: ∀i,(univ.filter (U i)).card=2*aa) (al: ∀i,yO U i≤T):
 (∑b:X→Bool,fZ q b*GY (fun i=>decide (A8 U b i=1)))≤
  base W q aa t T^m* ∏x:X,Qb (Lch q aa t) (Rch W q aa t T) q (vf U x).card:=by
 classical
 let L:=Lch q aa t
 let R:=Rch W q aa t T
 let B:=base W q aa t T
 let Y:=Fiber (eQ U) none
 have ak:1≤R:=bEV hq ab ht _ _ _
 have ag:0≤L:=TX hq ab aa ht
 have aj:0≤B:=Uc hq ab W aa T ht
 have ai i:=(bE2 U i).symm.trans (ar i)
 have aw i:Fintype.card (Fiber (eQ U) (some i))=2*aa-yO U i:=by have:=ai i;omega
 have ao i:yO U i≤2*aa:=by have:=ai i;omega
 let p (s:Y→Bool) i:=if Ez (eQ U) U s i=1 then 1-pl q aa (yO U i) else pl q aa (yO U i)
 let af (s:Y→Bool) (i:Fin m×Fin W) (x:Y):=
  if U i x.1 then L*(if s x then R else 1) else 1
 have ay s i x:0≤af s i x:=by dsimp [af];split_ifs<;>positivity
 have an (s:Y→Bool):
  (∑e:Fin m×Fin W→Bool,(∏i,fB (p s i) (e i))*GY e)≤
   B^m* ∏i,∏x,af s i x:=by
  rw [bEX,Fintype.prod_prod_type]
  have av (k:Fin m):
   (∑b:Fin W→Bool,if W/2≤ io b then∏j,fB (p s (k,j)) (b j) else 0)≤
   B* ∏j,∏x,af s (k,j) x:=by
   let F:=univ.filter fun j:Fin W=>Ez (eQ U) U s (k,j)=1
   have ah:=bj9 aq ax hq ab ht (fun j=>yO U (k,j))
    (fun j=>al _) (fun j=>ao _) F
   simp only [F,mem_filter,mem_univ,true_and] at ah
   exact ah.trans (mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun j _=>mul_nonneg (pow_nonneg ag _) (by split_ifs<;>positivity))
    (fun j _=>bFf U ag ak s (k,j))) aj)
  have au (k:Fin m):0≤ ∑b:Fin W→Bool,if W/2≤ io b then∏j,fB (p s (k,j)) (b j) else 0:=by
   apply sum_nonneg
   intro b _
   split_ifs
   ·apply prod_nonneg
    intro j _
    have h:=uw hq ab aa (yO U (k,j))
    unfold fB p
    split_ifs<;>linarith
   ·rfl
  simpa [prod_mul_distrib] using prod_le_prod₀ (s:=univ) (fun k _=>au k) (fun k _=>av k)
 rw [bE1 (eQ U) U q (Yi U)]
 simp_rw [aw]
 calc
  _≤ ∑s:Y→Bool,fZ q s*(B^m* ∏i,∏x,af s i x):=
   sum_le_sum fun s _=>mul_le_mul_of_nonneg_left (an s) (bE7 hq ab _)
  _=_:=by
   simp_rw [mul_left_comm (fZ q _) (B^m),←mul_sum]
   congr 1
   exact bFe U q L R
end
section
open ReedMuller
variable (P:Params) (d:Idx)
abbrev Qa:=Fin P.a×PosX P
noncomputable def zZ:Fin (Wd P d)≃ ↥(supp P d):=
 (Fintype.equivFinOfCardEq (by simp [Wd])).symm
def Kf (r:RawRow P) (h:Fin 2):=if h=0 then r.1 else r.2
def Ke:(Fin P.a→RawRow P)≃(Qa P→Bool) where
 toFun K x:=decide (x.2.1∈Kf P (K x.1) x.2.2)
 invFun b i:=(univ.filter (fun x=>b (i,x,0)=true),univ.filter (fun x=>b (i,x,1)=true))
 left_inv K:=by funext i;ext x<;>simp [Kf]
 right_inv b:=by
  funext ⟨i,x,h⟩
  fin_cases h<;>simp [Kf]
lemma bEZ (q:ℝ) (s:Finset (Fin P.n)):
 bw P q s= ∏x,fB q (decide (x∈s)):=by
 classical
 unfold bw fB
 simp only [decide_eq_true_eq]
 rw [prod_ite]
 simp [filter_not,←compl_eq_univ_sdiff,card_compl]
lemma bE5 (q:ℝ) (K:Fin P.a→RawRow P):wB P q K=fZ q (Ke P K):=by
 unfold wB fZ
 rw [Fintype.prod_prod_type]
 apply prod_congr rfl
 intro i _
 simp only [bEZ,Fintype.prod_prod_type,Fin.prod_univ_two,prod_mul_distrib]
 rfl
variable {m:ℕ} (S:Fin m→Blk P)
def wT (i:Fin m×Fin (Wd P d)) (x:Qa P):Prop:=
 x.1=P.row (zZ P d i.2)∧x.2.1∈halfSet (S i.1 (P.col (zZ P d i.2))) x.2.2
noncomputable instance (i:Fin m×Fin (Wd P d)):DecidablePred (wT P d S i):=
 fun _=>inferInstanceAs (Decidable (_∧_))
lemma bFc (K:Fin P.a→RawRow P) (i:Fin m×Fin (Wd P d)):
 A8 (wT P d S) (Ke P K) i=noise K (S i.1) (zZ P d i.2):=by
 classical
 let t:=(zZ P d i.2).1
 let j:=P.col t
 let r:=P.row t
 have aa (a b:Finset (Fin P.n)):
  (∑x:Fin P.n,if x∈b then bit (decide (x∈a)) else 0)=((a∩b).card:ZMod 2):=by
  trans∑x:Fin P.n,if x∈a∩b then (1:ZMod 2) else 0
  ·apply sum_congr rfl
   intro x _
   by_cases ab:x∈a<;>by_cases af:x∈b<;>simp [ab,af,bit]
  ·rw [sum_ite_mem,univ_inter];simp
 unfold A8
 rw [Fintype.sum_prod_type]
 change (∑u:Fin P.a,∑x:PosX P,
  if u=r∧x.1∈halfSet (S i.1 j) x.2 then bit (decide (x.1∈Kf P (K u) x.2)) else 0)=_
 rw [sum_eq_single r]
 ·simp only [true_and]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,halfSet,Kf,ite_true,Fin.isValue,one_ne_zero,ite_false,sum_add_distrib]
  rw [aa,aa,←Nat.cast_add]
  rfl
 ·intro u _ ag
  simp [ag]
 ·simp
lemma bE4 (i:Fin m×Fin (Wd P d)):
 (univ.filter (wT P d S i)).card=2*P.wr:=by
 classical
 let t:=(zZ P d i.2).1
 let j:=P.col t
 let r:=P.row t
 rw [card_filter,Fintype.sum_prod_type]
 change (∑u:Fin P.a,∑x:PosX P,if u=r∧x.1∈halfSet (S i.1 j) x.2 then 1 else 0)=_
 rw [sum_eq_single r]
 ·simp only [true_and]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two,halfSet,sum_add_distrib,(S i.1 j).1.2,(S i.1 j).2.2]
  omega
 ·intro u _ aa
  simp [aa]
 ·simp
lemma bFb (ab:Even (Wd P d)) (K:Fin P.a→RawRow P) (k:Fin m):
 Wd P d/2≤ io (fun j=>decide (A8 (wT P d S) (Ke P K) (k,j)=1))↔
  reach P d K (S k):=by
 classical
 have aa:io (fun j=>decide (A8 (wT P d S) (Ke P K) (k,j)=1))=
  ((supp P d).filter fun t=>noise K (S k) t=1).card:=by
  simp only [io,card_filter,decide_eq_true_eq,bFc]
  exact (Fintype.sum_equiv (zZ P d) _ (fun t=>if noise K (S k) t.1=1 then 1 else 0)
   (fun _=>rfl)).trans (sum_coe_sort (supp P d) (fun t=>if noise K (S k) t=1 then 1 else 0))
 rw [aa]
 change Wd P d/2≤_↔Wd P d≤_
 obtain ⟨a,af⟩:=ab
 omega
lemma bE0 (q:ℝ) (aa:Even (Wd P d)):
 condB P q d S= ∑b:Qa P→Bool,fZ q b*GY
  (fun i=>decide (A8 (wT P d S) b i=1)):=by
 classical
 unfold condB
 apply Fintype.sum_equiv (Ke P)
 intro K
 rw [bE5]
 congr 1
 unfold GY
 rw [Fintype.prod_boole]
 simp only [bFb P d S aa]
lemma aoK
 (ai:Set.InjOn (fun t=>(P.row t,P.col t)) (supp P d:Set (Pos 7 P.mult)))
 (r:Fin P.a) (x:PosX P):
 (vf (wT P d S) (r,x)).card=hit (rowMask P d r) (cnt P d S x):=by
 classical
 let aa (k:Fin m) (j:Fin P.c):=x.1∈halfSet (S k j) x.2
 have ak k:(∑i:Fin (Wd P d),if wT P d S (k,i) (r,x) then 1 else 0)=
  ∑j∈rowMask P d r,if aa k j then 1 else 0:=by
  unfold rowMask
  rw [sum_image]
  ·rw [sum_filter]
   let f (t:Pos 7 P.mult):ℕ:=if P.row t=r then (if aa k (P.col t) then 1 else 0) else 0
   apply (Fintype.sum_equiv (zZ P d) _ (fun t=>f t.1) ?_).trans (sum_coe_sort (supp P d) f)
   intro i
   by_cases h:P.row (zZ P d i)=r<;>simp [wT,f,aa,h,Ne.symm,eq_comm]
  ·intro t ht u al ah
   have ab:=mem_filter.mp ht
   have af:=mem_filter.mp al
   exact ai ab.1 af.1 (Prod.ext (ab.2.trans af.2.symm) ah)
 unfold vf hit
 rw [card_filter,Fintype.sum_prod_type]
 simp_rw [ak]
 rw [sum_comm]
 apply sum_congr rfl
 intro j aj
 have ag:j∈active P d:=by
  obtain ⟨t,ht,rfl⟩:=mem_image.mp aj
  exact mem_image_of_mem _ (mem_filter.mp ht).1
 simp only [cnt,ag,ite_true,card_filter]
 rfl
lemma bFg
 (aj:Set.InjOn (fun t=>(P.row t,P.col t)) (supp P d:Set (Pos 7 P.mult)))
 (i:Fin m×Fin (Wd P d)):
 yO (wT P d S) i≤Tmax P d S:=by
 classical
 let U:=wT P d S
 let t:=(zZ P d i.2).1
 let j:=P.col t
 let r:=P.row t
 have ak:j∈active P d:=mem_image_of_mem _ (zZ P d i.2).2
 calc
  _≤lost P d S i.1 j:=by
   apply card_le_card_of_injOn (fun y:Fiber (eQ U) none=>y.1.2)
   ·intro y ab
    have aa:=(mem_filter.mp ab).2
    change U i y.1 at aa
    have ah:i∈vf U y.1:=mem_filter.mpr ⟨mem_univ _,aa⟩
    have ar:=card_pos.mpr ⟨i,ah⟩
    have aq:=(aoN U y.1).mp y.2
    have ag:2≤(vf U y.1).card:=by omega
    rw [show (vf U y.1).card=hit (rowMask P d y.1.1) (cnt P d S y.1.2) from
     aoK P d S aj _ _] at ag
    exact mem_filter.mpr ⟨mem_univ _,aa.2,ag.trans
     (sum_le_univ_sum_of_nonneg fun _=>Nat.zero_le _)⟩
   ·intro y ab z an ai
    apply Subtype.ext
    have al:=(mem_filter.mp ab).2
    have ao:=(mem_filter.mp an).2
    exact Prod.ext (al.1.trans ao.1.symm) ai
  _≤Tmax P d S:=by
   have h:=le_sup (f:=fun af:Fin m×Fin P.c=>if af.2∈active P d then
    lost P d S af.1 af.2 else 0) (s:=univ) (b:=(i.1,j)) (mem_univ _)
   simpa [ak,Tmax] using h
lemma bFa
 (aa:Set.InjOn (fun t=>(P.row t,P.col t)) (supp P d:Set (Pos 7 P.mult)))
 (q t:ℝ) (T:ℕ):
 (∏x:Qa P,Qb (Lch q P.wr t) (Rch (Wd P d) q P.wr t T) q
  (vf (wT P d S) x).card)= ∏x,fpos P d q t T (cnt P d S x):=by
 classical
 rw [Fintype.prod_prod_type,prod_comm]
 apply prod_congr rfl
 intro x _
 simp_rw [aoK P d S aa]
 let f (τ:Finset (Fin P.c)):=Qb (Lch q P.wr t) (Rch (Wd P d) q P.wr t T) q (hit τ (cnt P d S x))
 change (∏r,f (rowMask P d r))=_
 rw [←Finset.prod_fiberwise' univ (rowMask P d) f]
 apply prod_congr rfl
 intro τ _
 rw [prod_const]
 dsimp [f,Qb,sig,fpos]
 split_ifs<;>simp
lemma aoJ
 (ab:Set.InjOn (fun t=>(P.row t,P.col t)) (supp P d:Set (Pos 7 P.mult)))
 (aa:Even (Wd P d)) (ah:0<Wd P d) {q t:ℝ} (hq:0≤q) (ag:q≤1/2)
 (ht:1<t) {T:ℕ} (af:Tmax P d S≤T):
 condB P q d S≤base (Wd P d) q P.wr t T^m* ∏x,fpos P d q t T (cnt P d S x):=by
 rw [bE0 P d S q aa,←bFa P d S ab]
 exact bE6 (wT P d S) hq ag ht aa ah (bE4 P d S)
  (fun i=>(bFg P d S ab i).trans af)
end
open ReedMuller
lemma Iy (n:ℕ):
 Function.Injective (ReedMuller.index (m:=n)):=by
 induction n with
 |zero=>intro u v _;exact Subsingleton.elim _ _
 |succ n af=>
  have hstep (u:Fin (n+1)→ZMod 2):
   index u=(u 0).val+2*index (fun i:Fin n=>u i.succ):=by
   simp only [index,Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,
    mul_sum]
   congr 1
   apply sum_congr rfl
   intro i _
   ring
  intro u v h
  rw [hstep,hstep] at h
  have ag:=ZMod.val_lt (u 0)
  have ah:=ZMod.val_lt (v 0)
  have aa:u 0=v 0:=ZMod.val_injective _ (by omega)
  have ab:=af (show index (fun i:Fin n=>u i.succ)=index (fun i:Fin n=>v i.succ) by omega)
  funext i
  exact Fin.cases aa (congrFun ab) i
lemma bE3:
 Function.Injective (fun t:Pos 7 gamgee128.mult=>(gamgee128.row t,gamgee128.col t)):=by
 rintro ⟨r,x⟩ ⟨s,y⟩ h
 have ab:=congrArg (fun v:Fin 86×Fin 3=>v.1.val) h
 have aa:=congrArg (fun v:Fin 86×Fin 3=>v.2.val) h
 change bitIdx (r,x)%86=bitIdx (s,y)%86 at ab
 change bitIdx (r,x)/86=bitIdx (s,y)/86 at aa
 have hidx:bitIdx (r,x)=bitIdx (s,y):=by omega
 change r.val*128+index x=s.val*128+index y at hidx
 have af:=index_lt x
 have ag:=index_lt y
 apply Prod.ext
 ·apply Fin.ext
  change r.val=s.val
  omega
 ·apply Iy 7
  change index x=index y
  omega
lemma aoL (d:Idx):Even (Wd gamgee128 d)∧0<Wd gamgee128 d:=by
 classical
 let f (x:Fin 7→ZMod 2):=word (mult:=2) d.1.1 d.1.2 (0,x)
 let s:Finset (Fin 7→ZMod 2):=univ.filter fun x=>f x=1
 have ag:supp gamgee128 d=(univ:Finset (Fin 2))×ˢs:=by
  change (univ:Finset (Pos 7 2)).filter (fun t=>word d.1.1 d.1.2 t=1)=_
  apply Finset.ext
  rintro ⟨r,x⟩
  change Fin 2 at r
  change (r,x)∈(univ:Finset (Pos 7 2)).filter (fun t=>word d.1.1 d.1.2 t=1)↔
   (r,x)∈(univ:Finset (Fin 2))×ˢs
  rw [mem_filter,mem_product]
  change (_∧f x=1)↔(_∧x∈univ.filter (fun y=>f y=1))
  rw [mem_filter]
  simp
 have ab:Wd gamgee128 d=2*s.card:=by
  rw [Wd,ag]
  change ((univ:Finset (Fin 2))×ˢs).card=2*s.card
  rw [card_product,card_univ,Fintype.card_fin]
 refine ⟨ab▸even_two_mul _,?_⟩
 rw [ab]
 have aa:s.Nonempty:=by
  by_contra h
  have ai:(word d.1.1 d.1.2:Pos 7 2→ZMod 2)=word 0 0:=by
   funext ⟨r,x⟩
   have aa:word (mult:=2) d.1.1 d.1.2 (r,x)≠1:=fun ah=>h ⟨x,mem_filter.mpr ⟨mem_univ _,ah⟩⟩
   have af:=(show∀z:ZMod 2,z=0∨z=1 by decide) (word (mult:=2) d.1.1 d.1.2 (r,x))
   simpa [word] using af.resolve_right aa
  exact d.2 (congrArg Prod.fst (word_injective (m:=7) (mult:=2) (by decide)
   (a₁:=d.1) (a₂:=(0,0)) ai))
 exact Nat.mul_pos (by decide) (card_pos.mpr aa)
end Tilt
theorem aeF (P:Params) {q:ℝ} (hq:0≤q) (ag:q≤1/2) (m:ℕ)
 (af:Function.Injective fun t:ReedMuller.Pos 7 P.mult=>(P.row t,P.col t))
 (aa: ∀d:Idx,Even (Wd P d)∧0<Wd P d):ConditionalTilt P q m:=by
 intro d T t ht S ab
 exact Tilt.aoJ P d S af.injOn (aa d).1 (aa d).2 hq ag ht ab
theorem aeE:ConditionalTilt gamgee128 qG 8:=by
 intro d T t ht S aa
 exact Tilt.aoJ gamgee128 d S Tilt.bE3.injOn
  (Tilt.aoL d).1 (Tilt.aoL d).2 (by norm_num [qG]) (by norm_num [qG]) ht aa
end Gamgee.DFR
end
section
namespace Gamgee.DFR.cB
def cq:Nat:=2^512
def Sb:Nat:=cq-1
theorem yh:0<cq:=Nat.two_pow_pos 512
theorem az7:Sb=cq-1:=rfl
attribute [irreducible] cq Sb
def cy (a b:Nat):Nat:=(a*b+Sb)/cq
def uI (a b:Nat):Nat:=a*b/cq
def uH (a b:Nat):Nat:=(a*cq+(b-1))/b
def EW (a b:Nat):Nat:=a*cq/b
def ql (n d:Nat):Nat:=(n*cq+(d-1))/d
def BB (n d:Nat):Nat:=n*cq/d
def E4 : Nat → Nat → Nat → Nat
 | 0, _, _ => cq
 | f + 1, a, n =>
  bif n == 0 then cq
  else bif n % 2 == 1 then cy a (E4 f (cy a a) (n / 2)) else E4 f (cy a a) (n / 2)
def Am : Nat → Nat → Nat → Nat
 | 0, _, _ => cq
 | f + 1, a, n =>
  bif n == 0 then cq
  else bif n % 2 == 1 then uI a (Am f (uI a a) (n / 2)) else Am f (uI a a) (n / 2)
def d6 (a n:Nat):Nat:=E4 20 a n
def ic (a n:Nat):Nat:=Am 20 a n
def Lk (n : Nat) : Nat → Nat
 | 0 => 1
 | k + 1 => (n - k) * Lk n k
def Ll : Nat → Nat
 | 0 => 1
 | k + 1 => (k + 1) * Ll k
def vR (n k:Nat):Nat:=Lk n k/Ll k
def fC:Nat:=32538
def dM:Nat:=12352000
def zc:Nat:=24704
def xe:Nat:=66
def w2:Nat:=132
def Lt:Nat:=49408
def HL:Nat:=49276
def uK (l:Nat):Nat:=BB (dM^(w2-l)-(dM-2*fC)^(w2-l)) (2*dM^(w2-l))
def uJ (l:Nat):Nat:=ql (dM^(w2-l)-(dM-2*fC)^(w2-l)) (2*dM^(w2-l))
def C7 (t p:Nat):Nat:=cq+(t-100)*p/100
def Aj (t p:Nat):Nat:=cq+((t-100)*p+99)/100
def Fb (t aa ab:Nat):Nat:=uH (cy ((t*ab+99)/100) (cq-aa)) (uI (C7 t aa) (C7 t aa))
def Fc (t ab aa:Nat):Nat:=EW (uI (t*ab/100) (cq-aa)) (cy (Aj t aa) (Aj t aa))
def Lx (ab aa:Nat):Nat:=
 ((List.range 33).map fun i=>
  (vR 64 (2*i)*vR (2*i) i)*cy (d6 aa (2*i)) (d6 (cq-2*ab) (64-2*i))).sum
def Sc (ab aa:Nat):Nat:=
 ((List.range 33).map fun i=>
  (vR 64 (2*i)*vR (2*i) i)*uI (ic ab (2*i)) (ic (cq-2*aa) (64-2*i))).sum
structure C6 where
 base:Nat
 L:Nat
 R:Nat
 hf:List Nat
 ok:Bool
def LI (T t:Nat):Nat:=min (Fc t (uK T) (uJ T)) (Fc t (uK 0) (uJ 0))
def HR (T t:Nat):Nat:=min (Fb t (uK T) (uJ T)) (Fb t (uK 0) (uJ 0))
def Sp (T t:Nat):Nat:=
 min (Fc t (cq-uJ T) (cq-uK T)) (Fc t (cq-uJ 0) (cq-uK 0))
def LJ (T t:Nat):Nat:=
 min (Fb t (cq-uJ T) (cq-uK T)) (Fb t (cq-uJ 0) (cq-uK 0))
def R9 (T t:Nat):Nat:=Sc (LI T t) (HR T t)
def Lq (T t:Nat):Nat:=Lx (LI T t) (HR T t)
def abT (T t:Nat):Nat:=Lx (Sp T t) (LJ T t)
def HI (T t e:Nat):Nat:=uH (cy (max cq e) (Aj t (cq-uK T))) (C7 t (uK T))
def HB (t:Nat):Nat:=uH (Aj t (uJ 1)) (C7 t (uK 0))
def RV (T t:Nat):Nat:=
 cy (uH (d6 (Aj t (uJ 0)) 128) (BB (t^64) (100^64)))
  (min cq ((Lq T t*t+(t-101))/(t-100)))
def R4 (T t e:Nat):List Nat:=(List.range 25).map fun h=>
 bif h<2 then cq else cy (d6 (HB t) h) (ql (dM-fC) dM+cy (ql fC dM) (d6 (HI T t e) h))
def Lu (T t e : Nat) : Bool :=
 (uH (abT T t) (R9 T t) ≤ ic e 128) && (uJ 0 ≤ cq) && (uJ T ≤ cq) &&
  (2 * HR T t ≤ cq) && (2 * LJ T t ≤ cq) && (0 < R9 T t) && (100 < t)
def ip (T t e:Nat):C6:=⟨RV T t,HB t,HI T t e,R4 T t e,Lu T t e⟩
def Ai (u:Nat):Nat:=
 ((List.range (min u xe+1)).map fun h=>
  bif xe-h≤zc-u then
   ql (vR (zc-u) (xe-h)*dM^u) (vR zc xe*fC^h*(dM-fC)^(u-h))
  else 0).foldl max 0
def zd:List (Nat×Nat×Nat):=
 (List.range 9).flatMap fun a=>(List.range 9).flatMap fun b=>(List.range 9).map fun c=>(a,b,c)
def Da:List Nat:=zd.map fun p=>p.1+p.2.1+p.2.2
def et (m h:Nat):Nat:=vR m h*66^h*24638^(m-h)
def uG (j:Nat) (p:Nat×Nat×Nat):Nat:=bif j==0 then p.1 else bif j==1 then p.2.1 else p.2.2
def zg:List Nat:=zd.map fun p=>ql (et 8 p.1*et 8 p.2.1*et 8 p.2.2) (24704^24)
def w_ (j:Nat):List Nat:=zd.map fun p=>
 ql (et 8 p.1*et 8 p.2.1*et 8 p.2.2*(8-uG j p)*24704) (24704^24*8*24638)
def xd (j:Nat):List Nat:=zd.map fun p=>
 ql (et 8 p.1*et 8 p.2.1*et 8 p.2.2*uG j p*24704) (24704^24*8*66)
def qj (τ:Nat) (p:Nat×Nat×Nat):Nat:=
 (bif τ%2==1 then p.1 else 0)+(bif τ/2%2==1 then p.2.1 else 0)+
  (bif τ/4%2==1 then p.2.2 else 0)
def w6 (aa:List Nat) (ag:List Nat) (D:Nat):List Nat:=
 let ai:=(List.range 8).filter fun τ=>τ !=0&&aa.getD τ 0 !=0
 let ah:=ai.map fun τ=>(τ,(List.range 25).map fun h=>
  bif h<2 then cq else d6 (ag.getD h 0) (aa.getD τ 0))
 zd.map fun p=>
  bif p.1+p.2.1+p.2.2≤D then
   max cq (ah.foldl (fun af ab=>cy af (ab.2.getD (qj ab.1 p) 0)) cq)
  else cq
def RY {α : Type} : List α → List (List α)
 | a0 :: aa :: ab :: af :: ag :: ah :: ai :: aj :: ak :: al =>
  [a0, aa, ab, af, ag, ah, ai, aj, ak] :: RY al
 | _ => []
def ab6 : List Nat → List Nat
 | [] => []
 | a :: l => a :: (ab6 l).map (max a)
def ab8 : List (List Nat) → List (List Nat)
 | [] => []
 | r :: aa => r :: (ab8 aa).map (List.zipWith max r)
def ab7 : List (List (List Nat)) → List (List (List Nat))
 | [] => []
 | r :: aa => r :: (ab7 aa).map (List.zipWith (List.zipWith max) r)
def HN (F:List Nat):List Nat:=
 ((ab7 ((RY ((RY F).map ab6)).map ab8)).map List.flatten).flatten
def HJ (F G:List Nat):Bool:=
 (List.zipWith (fun f g=>f≤g&&cq≤g) F G).all id&&
 ((List.range 729).zip (List.zip G (G.drop 1))).all (fun x=>(x.1+1)%9==0||x.2.1≤x.2.2)&&
 ((List.range 729).zip (List.zip G (G.drop 9))).all (fun x=>(x.1+9)/9%9==0||x.2.1≤x.2.2)&&
 (List.zip G (G.drop 81)).all (fun x=>x.1≤x.2)&&
 G.length==729
structure By where
 pm:List Nat
 p0:Nat→List Nat
 p1:Nat→List Nat
def zf (P:Nat→Bool) (aa:List Nat):Nat:=
 ((List.zip Da aa).map fun x=>bif P x.1 then x.2 else 0).sum
def LL (dl1 Z s:Nat):Nat:=
 bif dl1==0 then d6 Z Lt else cy (d6 Z (Lt-1)) (Lt*s)
def Lh (aa dl1 C A B af ag:Nat):Nat:=
 let ah:=max cq (uH (aa*A) ((w2-aa)*B))
 let ab:=max cq (EW (aa*A) ((w2-aa)*B))
 let Z:=A+cy B ah
 bif dl1==0 then
  8*uH (cy (d6 C HL) (d6 Z w2)) (ic ab aa)
 else
  8*(uH (cy (HL*af) (cy (d6 C (HL-1)) (d6 Z w2))) (ic ab aa)+
   uH (cy (w2*ag) (cy (d6 C HL) (d6 Z (w2-1)))) (ic ab (aa-1)))
def E1 (W:By) (G:List Nat) (ab dl1:Nat):Nat:=
 bif ab==0 then
  let aa:=List.zipWith cy W.pm G
  LL dl1 aa.sum (zf (fun g=>dl1≤g) aa)
 else
  ((List.range 3).map fun j=>
   let p0:=List.zipWith cy (W.p0 j) G
   let p1:=List.zipWith cy (W.p1 j) G
   Lh ab dl1 p0.sum (zf (fun g=>g==1) p1) (zf (fun g=>1<g) p1)
    (zf (fun g=>dl1≤g) p0) (zf (fun g=>dl1≤g) p1)).sum
structure SR where
 val:Nat
 ok:Bool
def acb (W:By) (ab:List Nat) (af T dl1 D t e:Nat):SR:=
 let aa:=ip T t e
 let F:=w6 ab aa.hf D
 let G:=HN F
 {val:=cy (d6 aa.base 8) (E1 W G af dl1),ok:=aa.ok&&HJ F G}
def cj (W:By) (aa:List Nat) (ab T dl1 D t e v:Nat):Bool:=
 match acb W aa ab T dl1 D t e with
 |⟨x,b⟩=>x==v&&b
def abS:List (Nat×Nat):=[(0,22),(23,42),(43,72),(73,132)]
def abF:List (Nat×Nat):=[(0,7),(8,12),(13,18),(19,24)]
def cD (ag:List Nat) (aa ab af:Nat):Nat:=
 ((List.range 8).map fun τ=>
  let k:=τ%2+τ/2%2+τ/4%2
  bif k==0 then cq else d6 (bif k==1 then aa else bif k==2 then ab else af) (2*ag.getD τ 0)).foldl cy cq
end Gamgee.DFR.cB
end
section
namespace Gamgee.DFR.cB
@[irreducible] noncomputable def cu (a:ℕ):ℝ:=(a:ℝ)/(cq:ℝ)
theorem iN:(0:ℝ)<(cq:ℝ):=by exact_mod_cast yh
theorem gH (a:ℕ):0≤cu a:=by unfold cu;exact div_nonneg (Nat.cast_nonneg _) iN.le
theorem fi:cu cq=1:=by unfold cu;exact div_self iN.ne'
theorem Sl:cu 0=0:=by simp [cu]
theorem w8 {a b:ℕ} (h:a≤b):cu a≤cu b:=by
 unfold cu;exact div_le_div_of_nonneg_right (by exact_mod_cast h) iN.le
theorem ab5 {a b:ℕ}:cu a≤cu b↔a≤b:=by
 unfold cu;rw [div_le_div_iff_of_pos_right iN];exact Nat.cast_le
theorem aAl {a b:ℕ}:cu a<cu b↔a<b:=by
 unfold cu;rw [div_lt_div_iff_of_pos_right iN];exact Nat.cast_lt
theorem Sk {a:ℕ} (h:0<a):0<cu a:=by unfold cu;exact div_pos (by exact_mod_cast h) iN
theorem Df (a b:ℕ):cu (a+b)=cu a+cu b:=by unfold cu;push_cast;ring
theorem w9 (k a:ℕ):cu (k*a)=k*cu a:=by unfold cu;push_cast;ring
theorem BD {a b:ℕ} (h:b≤a):cu (a-b)=cu a-cu b:=by
 unfold cu;rw [Nat.cast_sub h];ring
theorem LC (a b:ℕ):cu (max a b)=max (cu a) (cu b):=by
 rcases le_total a b with h|h
 ·rw [max_eq_right h,max_eq_right (w8 h)]
 ·rw [max_eq_left h,max_eq_left (w8 h)]
theorem HQ (a b:ℕ):cu (min a b)=min (cu a) (cu b):=by
 rcases le_total a b with h|h
 ·rw [min_eq_left h,min_eq_left (w8 h)]
 ·rw [min_eq_right h,min_eq_right (w8 h)]
theorem HP (l:List ℕ):cu l.sum=(l.map cu).sum:=by
 induction l with
 |nil=>simp [Sl]
 |cons a l aa=>simp [Df,aa]
theorem aui (x d:ℕ) (aa:0<d):x≤(x+(d-1))/d*d:=by
 have:=Nat.lt_div_mul_add (a:=x+(d-1)) aa
 omega
theorem azR (x d:ℕ):x/d*d≤x:=Nat.div_mul_le_self x d
theorem Lf (x d:ℕ) (aa:0<d):(x:ℝ)/d≤(((x+(d-1))/d:ℕ):ℝ):=by
 rw [div_le_iff₀ (by exact_mod_cast aa)]
 exact_mod_cast aui x d aa
theorem Lm (x d:ℕ) (aa:0<d):(((x/d:ℕ)):ℝ)≤(x:ℝ)/d:=by
 rw [le_div_iff₀ (by exact_mod_cast aa)]
 exact_mod_cast azR x d
theorem Ls (a b:ℕ):cu a*cu b≤cu (cy a b):=by
 have h:=Lf (a*b) cq yh
 unfold cy cu;rw [az7]
 rw [div_mul_div_comm,←div_div];push_cast at h⊢
 exact div_le_div_of_nonneg_right h iN.le
theorem az6 (a b:ℕ):cu (uI a b)≤cu a*cu b:=by
 have h:=Lm (a*b) cq yh
 unfold uI cu
 rw [div_mul_div_comm,←div_div];push_cast at h⊢
 exact div_le_div_of_nonneg_right h iN.le
theorem abI (a b:ℕ) (aa:0<b):cu a/cu b≤cu (uH a b):=by
 have h:=Lf (a*cq) b aa
 unfold uH cu
 have e:(a:ℝ)/cq/(b/cq)=((a*cq:ℕ):ℝ)/(b:ℕ)/cq:=by
  have:=iN.ne';push_cast;field_simp
 rw [e]
 exact div_le_div_of_nonneg_right h iN.le
theorem abH (a b:ℕ) (aa:0<b):cu (EW a b)≤cu a/cu b:=by
 have h:=Lm (a*cq) b aa
 unfold EW cu
 have e:(a:ℝ)/cq/(b/cq)=((a*cq:ℕ):ℝ)/(b:ℕ)/cq:=by
  have:=iN.ne';push_cast;field_simp
 rw [e]
 exact div_le_div_of_nonneg_right h iN.le
theorem Dd (n d:ℕ) (aa:0<d):(n:ℝ)/d≤cu (ql n d):=by
 have h:=Lf (n*cq) d aa
 unfold ql cu
 have e:(n:ℝ)/d=((n*cq:ℕ):ℝ)/(d:ℕ)/cq:=by
  have:=iN.ne';push_cast;field_simp
 rw [e]
 exact div_le_div_of_nonneg_right h iN.le
theorem ab3 (n d:ℕ) (aa:0<d):cu (BB n d)≤(n:ℝ)/d:=by
 have h:=Lm (n*cq) d aa
 unfold BB cu
 have e:(n:ℝ)/d=((n*cq:ℕ):ℝ)/(d:ℕ)/cq:=by
  have:=iN.ne';push_cast;field_simp
 rw [e]
 exact div_le_div_of_nonneg_right h iN.le
theorem qk {x y:ℝ} {a b:ℕ} (ag:0≤x) (af:0≤y) (aa:x≤cu a) (ab:y≤cu b):
 x*y≤cu (cy a b):=
 (mul_le_mul aa ab af (gH _)).trans (Ls a b)
theorem HK {x y:ℝ} {a b:ℕ} (aa:cu a≤x) (ab:cu b≤y):
 cu (uI a b)≤x*y:=
 (az6 a b).trans (mul_le_mul aa ab (gH _) ((gH _).trans aa))
theorem Db {x y:ℝ} {a b:ℕ} (ah:0≤x) (af:x≤cu a) (ag:cu b≤y) (aa:0<b):
 x/y≤cu (uH a b):=by
 have ab:0<cu b:=Sk aa
 calc x/y≤cu a/cu b:=div_le_div₀ (gH _) af ab ag
  _≤_:=abI a b aa
theorem aw9 {x y:ℝ} {a b:ℕ} (aa:cu a≤x) (ag:0<y) (af:y≤cu b) (ab:0<b):
 cu (EW a b)≤x/y:=
 (abH a b ab).trans (div_le_div₀ ((gH _).trans aa) aa ag af)
theorem abZ : ∀ (f a n : ℕ) (x : ℝ), 0 ≤ x → x ≤ cu a → n < 2 ^ f → x ^ n ≤ cu (E4 f a n)
  | 0, a, n, x, _, _, ab => by
    have : n = 0 := by simpa using ab
    subst this; simp [E4, fi]
  | f + 1, a, n, x, aa, ag, ab => by
    unfold E4
    by_cases ah : n = 0
    · subst ah; simp [fi]
    have al : x * x ≤ cu (cy a a) := qk aa aa ag ag
    have ak : n / 2 < 2 ^ f := by rw [pow_succ] at ab; omega
    have aj := abZ f (cy a a) (n / 2) (x * x) (mul_nonneg aa aa) al ak
    have ai : x ^ n = x ^ (n % 2) * (x * x) ^ (n / 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
    rw [show (n == 0) = false by simpa using ah, Bool.cond_false]
    by_cases af : n % 2 = 1
    · rw [show (n % 2 == 1) = true by simpa using af, Bool.cond_true]
      rw [ai, af, pow_one]
      exact qk aa (pow_nonneg (mul_nonneg aa aa) _) ag aj
    · have : n % 2 = 0 := by omega
      rw [show (n % 2 == 1) = false by simpa using af, Bool.cond_false]
      rw [ai, this, pow_zero, one_mul]
      exact aj
theorem abX : ∀ (f a n : ℕ) (x : ℝ), cu a ≤ x → n < 2 ^ f → cu (Am f a n) ≤ x ^ n
  | 0, a, n, x, _, ab => by
    have : n = 0 := by simpa using ab
    subst this; simp [Am, fi]
  | f + 1, a, n, x, aa, ab => by
    unfold Am
    by_cases ag : n = 0
    · subst ag; simp [fi]
    have al : 0 ≤ x := (gH _).trans aa
    have ak : cu (uI a a) ≤ x * x := HK aa aa
    have aj : n / 2 < 2 ^ f := by rw [pow_succ] at ab; omega
    have ai := abX f (uI a a) (n / 2) (x * x) ak aj
    have ah : x ^ n = x ^ (n % 2) * (x * x) ^ (n / 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
    rw [show (n == 0) = false by simpa using ag, Bool.cond_false]
    by_cases af : n % 2 = 1
    · rw [show (n % 2 == 1) = true by simpa using af, Bool.cond_true]
      rw [ah, af, pow_one]
      exact HK aa ai
    · have : n % 2 = 0 := by omega
      rw [show (n % 2 == 1) = false by simpa using af, Bool.cond_false]
      rw [ah, this, pow_zero, one_mul]
      exact ai
theorem vS {x:ℝ} {a:ℕ} (n:ℕ) (af:0≤x) (ab:x≤cu a) (aa:n<2^20):
 x^n≤cu (d6 a n):=abZ 20 a n x af ab aa
theorem Lz {x:ℝ} {a:ℕ} (n:ℕ) (ab:cu a≤x) (aa:n<2^20):
 cu (ic a n)≤x^n:=abX 20 a n x ab aa
theorem Lr {a b : ℕ} (aa : cq ≤ a) (ab : cq ≤ b) : cq ≤ uI a b := by
 unfold uI
 rw [Nat.le_div_iff_mul_le yh]
 exact Nat.mul_le_mul aa ab
theorem abY : ∀ (f a n : ℕ), cq ≤ a → cq ≤ Am f a n
  | 0, a, n, _ => by unfold Am; exact Nat.le_refl _
  | f + 1, a, n, aa => by
    unfold Am
    have ab := abY f (uI a a) (n / 2) (Lr aa aa)
    cases n == 0
    · cases n % 2 == 1
      · rw [Bool.cond_false, Bool.cond_false]; exact ab
      · rw [Bool.cond_false, Bool.cond_true]; exact Lr aa ab
    · rw [Bool.cond_true]
theorem Se {a:ℕ} (n:ℕ) (aa:cq≤a):0< ic a n:=
 lt_of_lt_of_le yh (abY 20 a n aa)
end Gamgee.DFR.cB
end
section
namespace Gamgee.DFR.cB
open Gamgee.DFR Finset
attribute [local irreducible] Mpk v0 v1 Vt bt pl Ech Rch Lch base
noncomputable def cL:ℝ:=(fC:ℝ)/dM
theorem Bx:fC=32538:=rfl
theorem yg:dM=12352000:=rfl
theorem Sh:0<cL:=by unfold cL;rw [Bx,yg];norm_num
theorem Sf:cL<1/2:=by unfold cL;rw [Bx,yg];norm_num
theorem EZ (f:ℕ→ℝ) (n:ℕ):
 ((List.range n).map f).sum= ∑i∈Finset.range n,f i:=by
 induction n with
 |zero=>simp
 |succ n aa=>rw [List.range_succ,List.map_append,List.sum_append,aa,Finset.sum_range_succ];simp
theorem aw8 (n k:ℕ):Lk n k=n.descFactorial k:=by
 induction k with
 |zero=>rfl
 |succ k aa=>simp [Lk,Nat.descFactorial_succ,aa]
theorem axd (k:ℕ):Ll k=k.factorial:=by
 induction k with
 |zero=>rfl
 |succ k aa=>simp [Ll,Nat.factorial_succ,aa]
theorem C8 (n k:ℕ):vR n k=n.choose k:=by
 rw [vR,aw8,axd,Nat.choose_eq_descFactorial_div_factorial]
theorem Sj (k a d:ℕ) (aa:0<d):
 (k:ℝ)/d*cu a≤cu ((k*a+(d-1))/d):=by
 have h:=Lf (k*a) d aa
 unfold cu
 have e:(k:ℝ)/d*((a:ℝ)/cq)=((k*a:ℕ):ℝ)/d/cq:=by push_cast;ring
 rw [e]
 exact div_le_div_of_nonneg_right h iN.le
theorem ab4 (k a d:ℕ) (aa:0<d):
 cu ((k*a)/d)≤(k:ℝ)/d*cu a:=by
 have h:=Lm (k*a) d aa
 unfold cu
 have e:(k:ℝ)/d*((a:ℝ)/cq)=((k*a:ℕ):ℝ)/d/cq:=by push_cast;ring
 rw [e]
 exact div_le_div_of_nonneg_right h iN.le
theorem R7 {a:ℕ} {x:ℝ} (aa:cu a≤x) (ab:x≤1):a≤cq:=by
 rw [←ab5,fi];exact aa.trans ab
theorem aAd (l:ℕ) (ai:l≤132):
 pl cL 66 l=((dM^(w2-l)-(dM-2*fC)^(w2-l):ℕ):ℝ)/((2*dM^(w2-l):ℕ):ℝ):=by
 have af:2*66-l=w2-l:=rfl
 have ag:(dM-2*fC)^(w2-l)≤dM^(w2-l):=Nat.pow_le_pow_left (Nat.sub_le _ _) _
 have ab:2*fC≤dM:=by rw [Bx,yg];norm_num
 have ah:(0:ℝ)<dM:=by rw [yg];norm_num
 have aa:1-2*((fC:ℝ)/dM)=((dM:ℝ)-2*fC)/dM:=by field_simp
 unfold pl cL
 rw [af,Nat.cast_sub ag,aa,div_pow]
 push_cast [Nat.cast_sub ab]
 field_simp
theorem Lw (l:ℕ) (ab:l≤132):cu (uK l)≤pl cL 66 l∧pl cL 66 l≤cu (uJ l):=by
 have aa:0<2*dM^(w2-l):=by rw [yg];positivity
 rw [aAd l ab]
 exact ⟨ab3 _ _ aa,Dd _ _ aa⟩
theorem HM (l:ℕ) (aa:l≤132):0≤pl cL 66 l:=
 (gH _).trans (Lw l aa).1
theorem Ly (l:ℕ):pl cL 66 l≤1/2:=by
 unfold pl
 have:0≤(1-2*cL)^(2*66-l):=pow_nonneg (by linarith [Sf]) _
 linarith
theorem LH {t:ℕ} (ht:100<t):1<(t:ℝ)/100:=by
 rw [lt_div_iff₀ (by norm_num)];exact_mod_cast (by omega:100<t)
theorem acq {t:ℕ} (ht:100<t):(t:ℝ)/100-1=((t-100:ℕ):ℝ)/100:=by
 rw [Nat.cast_sub ht.le];ring
theorem RU {t aa:ℕ} {p ab:ℝ} (af:ab=(t:ℝ)/100) (ht:100<t) (ah:cu aa≤p):
 cu (C7 t aa)≤bt ab p:=by
 subst af
 unfold C7 bt
 rw [Df,fi,acq ht]
 have:=ab4 (t-100) aa 100 (by norm_num)
 have ag:(0:ℝ)≤((t-100:ℕ):ℝ)/100:=by positivity
 push_cast at this⊢
 nlinarith
theorem Ld {t aa:ℕ} {p ab:ℝ} (af:ab=(t:ℝ)/100) (ht:100<t) (ah:p≤cu aa):
 bt ab p≤cu (Aj t aa):=by
 subst af
 unfold Aj bt
 rw [Df,fi,acq ht]
 have:=Sj (t-100) aa 100 (by norm_num)
 have ag:(0:ℝ)≤((t-100:ℕ):ℝ)/100:=by positivity
 push_cast at this⊢
 nlinarith
theorem Lv (t aa:ℕ):cq≤C7 t aa:=Nat.le_add_right _ _
theorem abV (t aa:ℕ):cq≤Aj t aa:=Nat.le_add_right _ _
theorem RX {t:ℕ} {p aa:ℝ} (ab:aa=(t:ℝ)/100) (ht:100<t) (af:0≤p):
 1≤bt aa p:=by
 subst ab
 unfold bt;have:=LH ht;nlinarith
theorem az8 {a b : ℕ} (aa : cq ≤ a) (ab : cq ≤ b) : cq ≤ cy a b := by
 have af := Lr aa ab
 have ag : uI a b ≤ cy a b := by
  unfold uI cy; exact Nat.div_le_div_right (Nat.le_add_right _ _)
 omega
theorem LK {t ab aa:ℕ} {p ag:ℝ} (ax:ag=(t:ℝ)/100) (ht:100<t)
 (af:cu ab≤p) (aq:p≤cu aa) (ao:p≤1) (ar:aa≤cq):
 cu (Fc t ab aa)≤Vt ag p∧Vt ag p≤cu (Fb t ab aa):=by
 subst ax
 have an:0≤p:=(gH _).trans af
 have au:ab≤cq:=R7 af ao
 have ay:=RX rfl ht an
 have ai:=RU rfl ht af
 have ah:=Ld rfl ht aq
 have hq0:0≤1-p:=by linarith
 have al:cu (cq-aa)≤1-p:=by rw [BD ar,fi];linarith
 have ak:1-p≤cu (cq-ab):=by rw [BD au,fi];linarith
 have aw:cu (t*ab/100)≤(t:ℝ)/100*p:=by
  have:=ab4 t ab 100 (by norm_num)
  have aj:(0:ℝ)≤(t:ℝ)/100:=by positivity
  push_cast at this;nlinarith
 have av:(t:ℝ)/100*p≤cu ((t*aa+99)/100):=by
  have:=Sj t aa 100 (by norm_num)
  have aj:(0:ℝ)≤(t:ℝ)/100:=by positivity
  push_cast at this;nlinarith
 have e:Vt ((t:ℝ)/100) p=((t:ℝ)/100*p)*(1-p)/(bt ((t:ℝ)/100) p*bt ((t:ℝ)/100) p):=by
  unfold Vt;ring
 rw [e]
 constructor
 ·unfold Fc
  refine aw9 (HK aw al) (by positivity) (qk (by linarith) (by linarith) ah ah) ?_
  exact lt_of_lt_of_le yh (az8 (abV _ _) (abV _ _))
 ·unfold Fb
  refine Db (mul_nonneg (by positivity) hq0)
   (qk (by positivity) hq0 av ak) (HK ai ai) ?_
  exact lt_of_lt_of_le yh (Lr (Lv _ _) (Lv _ _))
theorem abA {t:ℕ} {p aa:ℝ} (af:aa=(t:ℝ)/100) (ht:100<t) (ab:0≤p)
 (ag:p≤1):0≤Vt aa p:=by
 subst af
 unfold Vt
 have:=LH ht
 apply div_nonneg _ (sq_nonneg _)
 exact mul_nonneg (mul_nonneg (by linarith) ab) (by linarith)
theorem abx (v:ℝ):Mpk 128 v= ∑i∈Finset.range 33,
 ((vR 64 (2*i)*vR (2*i) i:ℕ):ℝ)*(v^(2*i)*(1-2*v)^(64-2*i)):=by
 unfold Mpk
 norm_num only
 refine Finset.sum_congr rfl fun i _=>?_
 rw [C8,C8];push_cast;ring
theorem abW {ab aa:ℕ} {v:ℝ} (ag:cu ab≤v) (al:v≤cu aa) (ah:2*aa≤cq):
 cu (Sc ab aa)≤Mpk 128 v∧Mpk 128 v≤cu (Lx ab aa):=by
 have ak:0≤v:=(gH _).trans ag
 have ar:ab≤aa:=by rw [←ab5];exact ag.trans al
 have an:2*ab≤cq:=le_trans (by omega) ah
 have ai:cu (cq-2*aa)≤1-2*v:=by
  rw [BD ah,fi,w9];push_cast;linarith
 have aq:1-2*v≤cu (cq-2*ab):=by
  rw [BD an,fi,w9];push_cast;linarith
 have aj:0≤1-2*v:=(gH _).trans ai
 rw [abx]
 constructor
 ·unfold Sc
  rw [HP,List.map_map,EZ]
  refine Finset.sum_le_sum fun i af=>?_
  have ao:i<33:=Finset.mem_range.mp af
  simp only [Function.comp,w9]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact HK (Lz _ ag (by omega)) (Lz _ ai (by omega))
 ·unfold Lx
  rw [HP,List.map_map,EZ]
  refine Finset.sum_le_sum fun i af=>?_
  have ao:i<33:=Finset.mem_range.mp af
  simp only [Function.comp,w9]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact qk (pow_nonneg ak _) (pow_nonneg aj _)
   (vS _ ak al (by omega)) (vS _ aj aq (by omega))
theorem aby {v:ℝ} (aa:0≤v) (ab:v≤1/2):0≤Mpk 128 v:=by
 rw [abx]
 exact Finset.sum_nonneg fun i _=>
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg aa _) (pow_nonneg (by linarith) _))
theorem ze {a b:ℝ} (h:a<b):a≤b:=le_of_lt h
theorem aAh {a b c:ℝ} (aa:a<b) (ab:b≤c):a<c:=lt_of_lt_of_le aa ab
theorem aAg {n d:ℕ} (aa:0<d) (h:d≤n):cq≤BB n d:=by
 unfold BB;rw [Nat.le_div_iff_mul_le aa,mul_comm];exact Nat.mul_le_mul_right _ h
theorem aAk {x y:ℝ} (aa:0≤x) (ab:0≤y) (h:x≤y^128):
 x^((1:ℝ)/((128:ℕ):ℝ))≤y:=by
 calc x^((1:ℝ)/((128:ℕ):ℝ))≤(y^128)^((1:ℝ)/((128:ℕ):ℝ)):=
  Real.rpow_le_rpow aa h (by positivity)
  _=y:=by rw [one_div];exact Real.pow_rpow_inv_natCast ab (by norm_num)
theorem abL           (T t e : ℕ) (aa : ℝ) (ab  : aa = (t : ℝ) / 100) (aA : T ≤ 132)
 (aD  : (ip      T t e).ok = true) :
 base 128 cL 66 aa T ≤ cu (ip      T t e).base ∧
 0 ≤ Lch cL 66 aa ∧ Lch cL 66 aa ≤ cu (ip      T t e).L ∧
 0 ≤ Rch 128 cL 66 aa T ∧ Rch 128 cL 66 aa T ≤ cu (ip      T t e).R ∧
 ∀ h, 2 ≤ h → h < 25 →
  Lch cL 66 aa ^ h * (1 - cL + cL * Rch 128 cL 66 aa T ^ h) ≤
   cu ((ip      T t e).hf.getD h 0) := by
 simp only [     ip,  Lu, Bool.and_eq_true, decide_eq_true_eq] at aD 
 obtain ⟨⟨⟨⟨⟨⟨    bL,   aF⟩,   aI⟩,   aM⟩,   aP⟩,   aB⟩, ht⟩ := aD 
 have aL   : 1 < aa := ab  ▸ LH    ht
 obtain ⟨  aj,   aq⟩ := Lw       0 (by norm_num)
 obtain ⟨  ak,   aJ⟩ := Lw       T aA
 obtain ⟨-,   bE⟩ := Lw       1 (by norm_num)
 have ag   := HM        0 (by norm_num)
 have aH   := HM        T aA
 have aG   := HM        1 (by norm_num)
 have aE   : pl cL 66 0 ≤ 1 := (Ly         0).trans (by norm_num)
 have ah   : pl cL 66 T ≤ 1 := (Ly         T).trans (by norm_num)
 have bF    : uK  T ≤ cq  := R7           ak   ah  
 have bD    : uK  0 ≤ cq  := R7           aj   aE  
 have bH   : cu (cq  - uJ  0) ≤ 1 - pl cL 66 0 := by rw [BD       aF,     fi]; linarith only [  aq]
 have bI   : 1 - pl cL 66 0 ≤ cu (cq  - uK  0) := by rw [BD        bD,     fi]; linarith only [  aj]
 have bJ   : cu (cq  - uJ  T) ≤ 1 - pl cL 66 T := by rw [BD       aI,     fi]; linarith only [  aJ]
 have aK   : 1 - pl cL 66 T ≤ cu (cq  - uK  T) := by rw [BD        bF,     fi]; linarith only [  ak]
 obtain ⟨  bb,   bc⟩ := LK        ab  ht ak   aJ   ah   aI  
 obtain ⟨  a_,   ba⟩ := LK        ab  ht aj   aq   aE   aF  
 obtain ⟨  bh,   bj⟩ := LK        ab  ht bJ   aK   (by linarith only [  aH]) (Nat.sub_le _ _)
 obtain ⟨  bd,   bf⟩ := LK        ab  ht bH   bI   (by linarith only [  ag]) (Nat.sub_le _ _)
 have aN   : cu (LI   T t) ≤ v0 cL 66 aa T := by
  unfold LI   v0; rw [    HQ]; exact min_le_min bb   a_  
 have aO   : v0 cL 66 aa T ≤ cu (HR   T t) := by
  unfold HR   v0; rw [    HQ]; exact min_le_min bc   ba  
 have aQ   : cu (Sp   T t) ≤ v1 cL 66 aa T := by
  unfold Sp   v1; rw [    HQ]; exact min_le_min bh   bd  
 have aR   : v1 cL 66 aa T ≤ cu (LJ   T t) := by
  unfold LJ   v1; rw [    HQ]; exact min_le_min bj   bf  
 obtain ⟨  ao,   av⟩ := abW         aN   aO   aM  
 obtain ⟨-,   ax⟩ := abW         aQ   aR   aP  
 change cu (R9   T t) ≤ _ at ao  
 change _ ≤ cu (Lq   T t) at av  
 change _ ≤ cu (abT  T t) at ax  
 have bR   : 0 ≤ v0 cL 66 aa T := (gH        _).trans aN  
 have bO   : 0 ≤ v1 cL 66 aa T := (gH        _).trans aQ  
 have bS      : v0 cL 66 aa T ≤ 1 / 2 := by
  have := w8      aM; rw [        w9,     fi] at this; push_cast at this; linarith only [this,   aO]
 have bP      : v1 cL 66 aa T ≤ 1 / 2 := by
  have := w8      aP; rw [        w9,     fi] at this; push_cast at this; linarith only [this,   aR]
 have aY     : 0 < Mpk 128 (v0 cL 66 aa T) := by
  have := Sk     aB  
  linarith only [this,   ao]
 have aw   : 0 ≤ Mpk 128 (v1 cL 66 aa T) := aby        bO   bP     
 have au   : 0 ≤ Mpk 128 (v0 cL 66 aa T) := by linarith only [    aY]
 have aW : Ech 128 cL 66 aa T ≤ cu (max cq  e) := by
  unfold Ech
  rw [    LC,     fi]
  refine max_le_max le_rfl (aAk          (div_nonneg aw     au) (gH        _) ?_)
  calc Mpk 128 (v1 cL 66 aa T) / Mpk 128 (v0 cL 66 aa T) ≤ cu (uH   _ _) :=
   Db         aw   ax   ao   aB  
   _ ≤ cu (ic   e 128) := w8    bL    
   _ ≤ cu e ^ 128 := Lz         128 le_rfl (by norm_num)
 have al  : 0 ≤ Ech 128 cL 66 aa T := by unfold Ech; exact le_trans zero_le_one (le_max_left _ _)
 have af  : ∀ p : ℝ, 0 ≤ p → 0 < bt aa p := fun p bC => aAh             zero_lt_one (RX        ab  ht bC)
 have ay   : Rch 128 cL 66 aa T ≤ cu (HI T t e) := by
  unfold Rch HI
  refine Db         (mul_nonneg al  (ze        (af  _ (by linarith only [  ah]))))
   (qk         al  (ze        (af  _ (by linarith only [  ah]))) aW (Ld     ab  ht   aK)) (RU     ab  ht   ak)
   (lt_of_lt_of_le yh      (Lv         _ _))
 have ai  : 0 ≤ Rch 128 cL 66 aa T := by
  unfold Rch; exact div_nonneg (mul_nonneg al  (ze        (af  _ (by linarith only [  ah])))) (ze        (af  _   aH))
 have ar   : Lch cL 66 aa ≤ cu (HB t) := by
  unfold Lch HB
  exact Db         (ze        (af  _   aG)) (Ld     ab  ht   bE) (RU     ab  ht   aj)
   (lt_of_lt_of_le yh      (Lv         _ _))
 have an  : 0 ≤ Lch cL 66 aa := by unfold Lch; exact div_nonneg (ze        (af  _   aG)) (ze        (af  _   ag))
 refine ⟨?_,  an,   ar,  ai,   ay, ?_⟩
 ·
  show _ ≤ cu (RV    T t)
  unfold base RV   
  have bg  : (128 : ℕ) / 2 = 64 := rfl
  rw [ bg]
  have bk   : cu (BB   (t ^ 64) (100 ^ 64)) ≤ aa ^ 64 := by
   have := ab3     (t ^ 64) (100 ^ 64) (by positivity)
   rw [ ab, div_pow]; simp only [Nat.cast_pow, Nat.cast_ofNat] at this; exact this
  have bl      : 0 < BB   (t ^ 64) (100 ^ 64) :=
   lt_of_lt_of_le yh      (aAg         (by positivity) (Nat.pow_le_pow_left ht.le 64))
  have bu   : bt aa (pl cL 66 0) ^ 128 ≤ cu (d6   (Aj  t (uJ  0)) 128) :=
   vS         128 (ze        (af  _   ag)) (Ld     ab  ht   aq) (by norm_num)
  have bq   : min 1 (Mpk 128 (v0 cL 66 aa T) * aa / (aa - 1)) ≤
   cu (min cq  ((Lq   T t * t + (t - 101)) / (t - 100))) := by
   rw [    HQ,     fi]
   refine min_le_min le_rfl ?_
   have bo := Sj              t (Lq   T t) (t - 100) (by omega)
   have aT : t - 101 = t - 100 - 1 := by omega
   rw [aT, mul_comm _ t]
   refine le_trans ?_ bo
   have aU : Mpk 128 (v0 cL 66 aa T) * aa / (aa - 1) =
    (t : ℝ) / ((t - 100 : ℕ) : ℝ) * Mpk 128 (v0 cL 66 aa T) := by
    generalize Mpk 128 (v0 cL 66 aa T) = M
    rw [ ab, Nat.cast_sub ht.le, show (t : ℝ) / 100 - 1 = ((t : ℝ) - 100) / 100 by ring,
     mul_div_assoc, div_div_div_cancel_right₀ (by norm_num : (100 : ℝ) ≠ 0), mul_comm]
    norm_num
   rw [aU]
   exact mul_le_mul_of_nonneg_left av   (by positivity)
  have bs    : 0 ≤ min 1 (Mpk 128 (v0 cL 66 aa T) * aa / (aa - 1)) :=
   le_min zero_le_one (div_nonneg (mul_nonneg au   (by linarith only [  aL])) (by linarith only [  aL]))
  exact qk         (div_nonneg (pow_nonneg (ze        (af  _   ag)) _) (by positivity)) bs   
   (Db         (pow_nonneg (ze        (af  _   ag)) _) bu   bk        bl) bq  
 ·
  intro h bQ aV 
  have bn   : (ip      T t e).hf.getD h 0 =
   cy   (d6   (HB t) h) (ql   (dM - fC) dM + cy   (ql   fC dM) (d6   (HI T t e) h)) := by
   show (R4  T t e).getD h 0 = _
   unfold R4 
   rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range  aV]
   simp only [Option.map_some, Option.getD_some]
   rw [show decide (h < 2) = false by simp; omega, Bool.cond_false]
  rw [  bn]
  have hQ : 0 < dM := by rw [    yg]; norm_num
  have bx  : 1 - cL ≤ cu (ql   (dM - fC) dM) := by
   refine le_trans (le_of_eq ?_) (Dd      _ _ hQ)
   have : fC ≤ dM := by rw [    Bx,     yg]; norm_num
   unfold cL; rw [Nat.cast_sub this]; field_simp
  have bK  : cL ≤ cu (ql   fC dM) := Dd      _ _ hQ
  have aZ  := vS         h ai  ay   (by omega)
  have aX  := vS         h an  ar   (by omega)
  refine qk         (pow_nonneg an  _) (by have := pow_nonneg ai  h; nlinarith only [   Sf,     Sh, this]) aX  ?_
  rw [    Df]
  exact add_le_add bx  (qk         Sh.le     (pow_nonneg ai  _) bK   aZ)
end Gamgee.DFR.cB
end
section
namespace Gamgee.DFR.cB
def dec (i:ℕ):ℕ×ℕ×ℕ:=(i/81,i/9%9,i%9)
def enc (a b c:ℕ):ℕ:=81*a+9*b+c
theorem ab2:zd=(List.range 729).map dec:=by decide+kernel
theorem w7:zd.length=729:=by rw [ab2];simp
theorem HO (i:ℕ) (h:i<zd.length):zd[i]=dec i:=by
 simp only [ab2,List.getElem_map,List.getElem_range]
theorem aw6 {a b c:ℕ} (aa:a<9) (ab:b<9) (af:c<9):dec (enc a b c)=(a,b,c):=by
 unfold dec enc;ext<;>simp<;>omega
theorem axa {a b c:ℕ} (aa:a<9) (ab:b<9) (af:c<9):enc a b c<729:=by
 unfold enc;omega
theorem C_ {i:ℕ} (aa:i<729):(dec i).1<9∧(dec i).2.1<9∧(dec i).2.2<9:=by
 unfold dec;simp;omega
theorem RZ {i:ℕ} (aa:i<729):enc (dec i).1 (dec i).2.1 (dec i).2.2=i:=by
 unfold dec enc;simp;omega
theorem qi {l:List ℕ} {i:ℕ} (h:i<l.length):l.getD i 0=l[i]:=by
 rw [List.getD_eq_getElem]
structure abv (F G : List ℕ) : Prop where
 len : G.length = 729
 geF : ∀ i, i < 729 → i < F.length → F.getD i 0 ≤ G.getD i 0
 geOne : ∀ i, i < 729 → i < F.length → cq ≤ G.getD i 0
 step1 : ∀ i, i + 1 < 729 → (i + 1) % 9 ≠ 0 → G.getD i 0 ≤ G.getD (i + 1) 0
 step9 : ∀ i, i + 9 < 729 → (i + 9) / 9 % 9 ≠ 0 → G.getD i 0 ≤ G.getD (i + 9) 0
 step81 : ∀ i, i + 81 < 729 → G.getD i 0 ≤ G.getD (i + 81) 0
theorem abO {F G:List ℕ} (h:HJ F G=true):abv F G:=by
 unfold HJ at h
 simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
 obtain ⟨⟨⟨⟨ag,ai⟩,ak⟩,aj⟩,al⟩:=h
 refine ⟨al,?_,?_,?_,?_,?_⟩
 ·intro i ab ah
  have hG:i<G.length:=by omega
  have aa:i<(List.zipWith (fun f g=>decide (f≤g)&&decide (cq≤g)) F G).length:=by
   simp;omega
  have:=ag _ (List.getElem_mem aa)
  simp only [List.getElem_zipWith,id,Bool.and_eq_true,decide_eq_true_eq] at this
  rw [qi ah,qi hG];exact this.1
 ·intro i ab ah
  have hG:i<G.length:=by omega
  have aa:i<(List.zipWith (fun f g=>decide (f≤g)&&decide (cq≤g)) F G).length:=by
   simp;omega
  have:=ag _ (List.getElem_mem aa)
  simp only [List.getElem_zipWith,id,Bool.and_eq_true,decide_eq_true_eq] at this
  rw [qi hG];exact this.2
 ·intro i ab af
  have aa:i<((List.range 729).zip (G.zip (G.drop 1))).length:=by simp;omega
  have:=ai _ (List.getElem_mem aa)
  simp only [List.getElem_zip,List.getElem_range,List.getElem_drop,Bool.or_eq_true,
   beq_iff_eq,decide_eq_true_eq] at this
  rw [qi (by omega:i<G.length),qi (by omega:i+1<G.length)]
  rcases this with h|h
  ·exact absurd h af
  ·simpa [Nat.add_comm] using h
 ·intro i ab af
  have aa:i<((List.range 729).zip (G.zip (G.drop 9))).length:=by simp;omega
  have:=ak _ (List.getElem_mem aa)
  simp only [List.getElem_zip,List.getElem_range,List.getElem_drop,Bool.or_eq_true,
   beq_iff_eq,decide_eq_true_eq] at this
  rw [qi (by omega:i<G.length),qi (by omega:i+9<G.length)]
  rcases this with h|h
  ·exact absurd h af
  ·simpa [Nat.add_comm] using h
 ·intro i ab
  have aa:i<(G.zip (G.drop 81)).length:=by simp;omega
  have:=aj _ (List.getElem_mem aa)
  simp only [List.getElem_zip,List.getElem_drop,decide_eq_true_eq] at this
  rw [qi (by omega:i<G.length),qi (by omega:i+81<G.length)]
  simpa [Nat.add_comm] using this
theorem azY {F G:List ℕ} (h:abv F G) {a b c aa af ah:ℕ}
    (al:a<9) (ak:b<9) (aj:c<9) (au:aa≤a) (av:af≤b) (aw:ah≤c):
    G.getD (enc aa af ah) 0≤G.getD (enc a b c) 0:=by
  have ar: ∀a b,a<9→b<9→ ∀k,∀ag,ag+k<9→
      G.getD (enc a b ag) 0≤G.getD (enc a b (ag+k)) 0:=by
    intro a b al ak k
    induction k with
    |zero=>intro ag _;simp
    |succ k ai=>
      intro ag an
      refine (ai ag (by omega)).trans ?_
      have:=h.step1 (enc a b (ag+k)) (by unfold enc;omega) (by unfold enc;omega)
      simpa [enc,Nat.add_assoc] using this
  have aq: ∀a c,a<9→c<9→ ∀k,∀ab,ab+k<9→
      G.getD (enc a ab c) 0≤G.getD (enc a (ab+k) c) 0:=by
    intro a c al aj k
    induction k with
    |zero=>intro ab _;simp
    |succ k ai=>
      intro ab an
      refine (ai ab (by omega)).trans ?_
      have:=h.step9 (enc a (ab+k) c) (by unfold enc;omega) (by unfold enc;omega)
      have e:enc a (ab+k) c+9=enc a (ab+(k+1)) c:=by unfold enc;ring
      rwa [e] at this
  have ao: ∀b c,b<9→c<9→ ∀k,∀a0,a0+k<9→
      G.getD (enc a0 b c) 0≤G.getD (enc (a0+k) b c) 0:=by
    intro b c ak aj k
    induction k with
    |zero=>intro a0 _;simp
    |succ k ai=>
      intro a0 an
      refine (ai a0 (by omega)).trans ?_
      have:=h.step81 (enc (a0+k) b c) (by unfold enc;omega)
      have e:enc (a0+k) b c+81=enc (a0+(k+1)) b c:=by unfold enc;ring
      rwa [e] at this
  calc G.getD (enc aa af ah) 0≤G.getD (enc aa af c) 0:=by
        have:=ar aa af (by omega) (by omega) (c-ah) ah (by omega)
        rwa [Nat.add_sub_cancel' aw] at this
    _≤G.getD (enc aa b c) 0:=by
        have:=aq aa c (by omega) aj (b-af) af (by omega)
        rwa [Nat.add_sub_cancel' av] at this
    _≤G.getD (enc a b c) 0:=by
        have:=ao b c ak aj (a-aa) aa (by omega)
        rwa [Nat.add_sub_cancel' au] at this
end Gamgee.DFR.cB
end
section
namespace Gamgee.DFR.cB
open Gamgee.DFR Finset
attribute [local irreducible] Mpk v0 v1 Vt bt pl Ech Rch Lch base
def col (k:ℕ) (h:k<3):Fin gamgee128.c:=⟨k,h⟩
def cY (p:ℕ×ℕ×ℕ):Fin gamgee128.c→ℕ:=fun j=>
 if j.val=0 then p.1 else if j.val=1 then p.2.1 else p.2.2
theorem E9 (p:ℕ×ℕ×ℕ):cY p (col 0 (by norm_num))=p.1:=by simp [cY,col]
theorem E_ (p:ℕ×ℕ×ℕ):cY p (col 1 (by norm_num))=p.2.1:=by simp [cY,col]
theorem Fa (p:ℕ×ℕ×ℕ):cY p (col 2 (by norm_num))=p.2.2:=by simp [cY,col]
theorem R3 (j:Fin gamgee128.c):
 j=col 0 (by norm_num)∨j=col 1 (by norm_num)∨j=col 2 (by norm_num):=by
 obtain ⟨k,aa⟩:=j
 have:k<3:=aa
 unfold col
 interval_cases k<;>simp
theorem acr:(univ:Finset (Fin gamgee128.c))=
 {col 0 (by norm_num),col 1 (by norm_num),col 2 (by norm_num)}:=by
 ext j;simp only [mem_univ,mem_insert,mem_singleton,true_iff];exact R3 j
theorem abB:col 0 (by norm_num)≠col 1 (by norm_num)∧col 0 (by norm_num)≠col 2 (by norm_num)∧
 col 1 (by norm_num)≠col 2 (by norm_num):=by
 simp [col,Fin.ext_iff]
theorem Sn {M:Type*} [AddCommMonoid M] (f:Fin gamgee128.c→M):
 ∑j,f j=f (col 0 (by norm_num))+f (col 1 (by norm_num))+f (col 2 (by norm_num)):=by
 obtain ⟨aa,ab,af⟩:=abB
 rw [acr,sum_insert (by simp [aa,ab]),sum_insert (by simp [af]),sum_singleton,add_assoc]
theorem aAe {M:Type*} [CommMonoid M] (f:Fin gamgee128.c→M):
 ∏j,f j=f (col 0 (by norm_num))*f (col 1 (by norm_num))*f (col 2 (by norm_num)):=by
 obtain ⟨aa,ab,af⟩:=abB
 rw [acr,prod_insert (by simp [aa,ab]),prod_insert (by simp [af]),prod_singleton,mul_assoc]
theorem bfz (c:Fin gamgee128.c→ℕ):
 cY (c (col 0 (by norm_num)),c (col 1 (by norm_num)),c (col 2 (by norm_num)))=c:=by
 funext j
 rcases R3 j with rfl|rfl|rfl<;>simp [cY,col]
theorem R_ {d:Idx} (hact:active gamgee128 d=univ) (c:Fin gamgee128.c→ℕ):
 c∈cQ gamgee128 d 8↔ ∀j,c j<9:=by
 unfold cQ;rw [hact];simp [Fintype.mem_piFinset,Finset.mem_range]
theorem bfy {d:Idx} (hact:active gamgee128 d=univ) {i:ℕ} (aa:i<729):
 cY (dec i)∈cQ gamgee128 d 8:=by
 rw [R_ hact]
 intro j
 obtain ⟨ab,af,ag⟩:=C_ aa
 rcases R3 j with rfl|rfl|rfl<;>simp [cY,col]<;>assumption
def EX (c:Fin gamgee128.c→ℕ):ℕ:=enc (c (col 0 (by norm_num))) (c (col 1 (by norm_num))) (c (col 2 (by norm_num)))
theorem Sq {d:Idx} (hact:active gamgee128 d=univ) {c:Fin gamgee128.c→ℕ}
 (aa:c∈cQ gamgee128 d 8):cY (dec (EX c))=c:=by
 rw [R_ hact] at aa
 unfold EX
 rw [aw6 (aa _) (aa _) (aa _),bfz]
theorem abJ {d:Idx} (hact:active gamgee128 d=univ) {c:Fin gamgee128.c→ℕ}
 (aa:c∈cQ gamgee128 d 8):EX c<729:=by
 rw [R_ hact] at aa
 exact axa (aa _) (aa _) (aa _)
theorem aw_ {i:ℕ} (aa:i<729):EX (cY (dec i))=i:=by
 unfold EX;rw [E9,E_,Fa];exact RZ aa
theorem C9 {d:Idx} (hact:active gamgee128 d=univ) (F:(Fin gamgee128.c→ℕ)→ℝ):
 ∑c∈cQ gamgee128 d 8,F c= ∑i∈range 729,F (cY (dec i)):=by
 refine Finset.sum_nbij' EX (fun i=>cY (dec i)) ?_ ?_ ?_ ?_ ?_
 ·intro c aa;exact mem_range.mpr (abJ hact aa)
 ·intro i ab;exact bfy hact (mem_range.mp ab)
 ·intro c aa;exact Sq hact aa
 ·intro i ab;exact aw_ (mem_range.mp ab)
 ·intro c aa;rw [Sq hact aa]
theorem Lj (p:ℕ×ℕ×ℕ):deg (cY p)=p.1+p.2.1+p.2.2:=by
 unfold deg;rw [Sn,E9,E_,Fa]
theorem aw7 (i:ℕ) (h:i<Da.length):
 Da[i]=deg (cY (dec i)):=by
 have aa:i<zd.length:=by simpa [Da] using h
 simp only [Da,List.getElem_map,HO i aa,Lj]
theorem abG:Da.length=729:=by simp [Da,w7]
end Gamgee.DFR.cB
end
section
namespace Gamgee.DFR.cB
open Gamgee.DFR Finset
theorem Sr:dA gamgee128=66/24704:=by simp [dA,gamgee128]
theorem RW {h:ℕ} (af:h≤8):
 (Nat.choose 8 h:ℝ)*(66/24704:ℝ)^h*(1-66/24704:ℝ)^(8-h)=
  (et 8 h:ℝ)/24704^8:=by
 unfold et
 rw [C8]
 have aa:(1-66/24704:ℝ)=24638/24704:=by norm_num
 rw [aa,div_pow,div_pow]
 have ab:(24704:ℝ)^8=24704^h*24704^(8-h):=by
  rw [←pow_add,Nat.add_sub_cancel' af]
 rw [ab]
 push_cast
 field_simp
theorem Ak {h:ℕ} (aa:h≤8):0<et 8 h:=by
 unfold et;rw [C8]
 have:=Nat.choose_pos aa
 positivity
theorem abC (k:ℕ) (aa:k<3) (p:ℕ×ℕ×ℕ):uG k p=cY p (col k aa):=by
 unfold uG cY col
 interval_cases k<;>simp
theorem HG {d:Idx} (hact:active gamgee128 d=univ) {i:ℕ} (aa:i<729):
 dd gamgee128 d 8 (cY (dec i))=
  ((et 8 (dec i).1*et 8 (dec i).2.1*et 8 (dec i).2.2:ℕ):ℝ)/((24704^24:ℕ):ℝ):=by
 obtain ⟨ab,af,ag⟩:=C_ aa
 unfold dd
 rw [hact,aAe,E9,E_,Fa,Sr]
 have ah:((8:ℕ):ℝ)=8:=by norm_num
 rw [RW (by omega),RW (by omega),RW (by omega)]
 push_cast
 field_simp
 ring
theorem aub {d:Idx} (hact:active gamgee128 d=univ) {i:ℕ} (aa:i<729):
 0≤dd gamgee128 d 8 (cY (dec i)):=by
 rw [HG hact aa];positivity
theorem auc {d:Idx} (hact:active gamgee128 d=univ) {i:ℕ} (aa:i<729):
 0<dd gamgee128 d 8 (cY (dec i)):=by
 obtain ⟨ab,af,ag⟩:=C_ aa
 rw [HG hact aa]
 have:=Ak (h:=(dec i).1) (by omega)
 have:=Ak (h:=(dec i).2.1) (by omega)
 have:=Ak (h:=(dec i).2.2) (by omega)
 positivity
theorem bfE {i:ℕ} (aa:i<729):
 zg.getD i 0=ql (et 8 (dec i).1*et 8 (dec i).2.1*et 8 (dec i).2.2) (24704^24):=by
 have ab:i<zg.length:=by simp [zg,w7,aa]
 rw [qi ab]
 simp only [zg,List.getElem_map,HO i (by rw [w7];exact aa)]
theorem aua {d:Idx} (hact:active gamgee128 d=univ) {i:ℕ} (aa:i<729):
 dd gamgee128 d 8 (cY (dec i))≤cu (zg.getD i 0):=by
 rw [HG hact aa,bfE aa]
 exact Dd _ _ (by positivity)
theorem RR {d:Idx} (hact:active gamgee128 d=univ) {i:ℕ} (aa:i<729) (k:ℕ) (ab:k<3):
 ed gamgee128 d 8 (col k ab) (cY (dec i))=
  ((et 8 (dec i).1*et 8 (dec i).2.1*et 8 (dec i).2.2*(8-uG k (dec i))*24704:ℕ):ℝ)/
   ((24704^24*8*24638:ℕ):ℝ):=by
 obtain ⟨ag,ah,ai⟩:=C_ aa
 have af:uG k (dec i)≤8:=by
  unfold uG;interval_cases k<;>simp<;>omega
 unfold ed
 rw [HG hact aa,Sr,←abC k ab]
 push_cast [Nat.cast_sub af]
 field_simp
 ring
theorem RS {d:Idx} (hact:active gamgee128 d=univ) {i:ℕ} (ab:i<729) (k:ℕ) (aa:k<3):
 dK gamgee128 d 8 (col k aa) (cY (dec i))=
  ((et 8 (dec i).1*et 8 (dec i).2.1*et 8 (dec i).2.2*uG k (dec i)*24704:ℕ):ℝ)/
   ((24704^24*8*66:ℕ):ℝ):=by
 unfold dK
 rw [HG hact ab,Sr,←abC k aa]
 push_cast
 field_simp
 ring
theorem bfA {i:ℕ} (aa:i<729) (k:ℕ):
 (w_ k).getD i 0=ql (et 8 (dec i).1*et 8 (dec i).2.1*et 8 (dec i).2.2*
  (8-uG k (dec i))*24704) (24704^24*8*24638):=by
 have ab:i<(w_ k).length:=by simp [w_,w7,aa]
 rw [qi ab]
 simp only [w_,List.getElem_map,HO i (by rw [w7];exact aa)]
theorem bfC {i:ℕ} (aa:i<729) (k:ℕ):
 (xd k).getD i 0=ql (et 8 (dec i).1*et 8 (dec i).2.1*et 8 (dec i).2.2*
  uG k (dec i)*24704) (24704^24*8*66):=by
 have ab:i<(xd k).length:=by simp [xd,w7,aa]
 rw [qi ab]
 simp only [xd,List.getElem_map,HO i (by rw [w7];exact aa)]
theorem at6 {d:Idx} (hact:active gamgee128 d=univ) {i:ℕ} (aa:i<729) (k:ℕ) (ab:k<3):
 ed gamgee128 d 8 (col k ab) (cY (dec i))≤cu ((w_ k).getD i 0):=by
 rw [RR hact aa k ab,bfA aa]
 exact Dd _ _ (by positivity)
theorem at9 {d:Idx} (hact:active gamgee128 d=univ) {i:ℕ} (aa:i<729) (k:ℕ) (ab:k<3):
 dK gamgee128 d 8 (col k ab) (cY (dec i))≤cu ((xd k).getD i 0):=by
 rw [RS hact aa k ab,bfC aa]
 exact Dd _ _ (by positivity)
theorem at7 {d:Idx} (hact:active gamgee128 d=univ) {i:ℕ} (ab:i<729) (k:ℕ) (aa:k<3):
 0≤ed gamgee128 d 8 (col k aa) (cY (dec i)):=by
 rw [RR hact ab k aa];positivity
theorem at_ {d:Idx} (hact:active gamgee128 d=univ) {i:ℕ} (ab:i<729) (k:ℕ) (aa:k<3):
 0≤dK gamgee128 d 8 (col k aa) (cY (dec i)):=by
 rw [RS hact ab k aa];positivity
theorem at8 {d:Idx} (hact:active gamgee128 d=univ) {i:ℕ} (aa:i<729) (k:ℕ) (ab:k<3)
 (ai:uG k (dec i)<8):0<ed gamgee128 d 8 (col k ab) (cY (dec i)):=by
 obtain ⟨af,ag,ah⟩:=C_ aa
 rw [RR hact aa k ab]
 have:=Ak (h:=(dec i).1) (by omega)
 have:=Ak (h:=(dec i).2.1) (by omega)
 have:=Ak (h:=(dec i).2.2) (by omega)
 have:0<8-uG k (dec i):=by omega
 positivity
theorem abz {d:Idx} (hact:active gamgee128 d=univ) {i:ℕ} (aa:i<729) (k:ℕ) (ab:k<3)
 (ai:0<uG k (dec i)):0<dK gamgee128 d 8 (col k ab) (cY (dec i)):=by
 obtain ⟨af,ag,ah⟩:=C_ aa
 rw [RS hact aa k ab]
 have:=Ak (h:=(dec i).1) (by omega)
 have:=Ak (h:=(dec i).2.1) (by omega)
 have:=Ak (h:=(dec i).2.2) (by omega)
 positivity
end Gamgee.DFR.cB
end
section
namespace Gamgee.DFR.cB
open Gamgee.DFR Finset
attribute [local irreducible] Mpk v0 v1 Vt bt pl Ech Rch Lch base
def iO (k:ℕ):Finset (Fin gamgee128.c):=univ.filter fun j=>k.testBit j.val
def Lg (τ:Finset (Fin gamgee128.c)):ℕ:= ∑j∈τ,2^j.val
theorem ab9: ∀τ:Finset (Fin gamgee128.c),iO (Lg τ)=τ:=by decide+kernel
theorem awZ: ∀τ:Finset (Fin gamgee128.c),Lg τ<8:=by decide+kernel
theorem aw0: ∀k:Fin 8,Lg (iO k.val)=k.val:=by decide+kernel
theorem ab1 {M:Type*} [CommMonoid M] (φ:Finset (Fin gamgee128.c)→M):
 ∏τ,φ τ= ∏k∈range 8,φ (iO k):=by
 refine Finset.prod_nbij' Lg iO ?_ ?_ ?_ ?_ ?_
 ·intro τ _;exact mem_range.mpr (awZ τ)
 ·intro k _;exact mem_univ _
 ·intro τ _;exact ab9 τ
 ·intro k aa;exact aw0 ⟨k,mem_range.mp aa⟩
 ·intro τ _;rw [ab9]
theorem az2 {k:ℕ} (aa:k<8) (p:ℕ×ℕ×ℕ):hit (iO k) (cY p)=qj k p:=by
 unfold hit iO
 rw [sum_filter,Sn,E9,E_,Fa]
 simp only [col]
 interval_cases k<;>simp (config:={decide:=true}) [qj]
theorem az0 {k:ℕ} (aa:k<8) (p:ℕ×ℕ×ℕ):qj k p≤p.1+p.2.1+p.2.2:=by
 unfold qj
 interval_cases k<;>simp<;>omega
theorem az1 (p:ℕ×ℕ×ℕ):qj 0 p=0:=by simp [qj]
noncomputable def Lo (aa:ℝ) (T h:ℕ):ℝ:=
 Lch cL 66 aa^h*(1-cL+cL*Rch 128 cL 66 aa T^h)
def E5 (ab aa:List ℕ) (τ:ℕ):List ℕ:=
 (List.range 25).map fun h=>bif h<2 then cq else d6 (aa.getD h 0) (ab.getD τ 0)
theorem bfv (ab aa:List ℕ) (τ h:ℕ) (af:h<25):
 (E5 ab aa τ).getD h 0=bif h<2 then cq else d6 (aa.getD h 0) (ab.getD τ 0):=by
 unfold E5
 rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range af]
 rfl
noncomputable def Al (aa:List ℕ) (ab:ℝ) (T:ℕ) (p:ℕ×ℕ×ℕ) (k:ℕ):ℝ:=
 if 2≤qj k p then Lo ab T (qj k p)^aa.getD k 0 else 1
theorem abM (ab ag : List ℕ) (af : ℝ) (T : ℕ) (p : ℕ × ℕ × ℕ) :
 ∀ (l : List ℕ) (aa : ℕ) (x : ℝ), 0 ≤ x → x ≤ cu aa →
  (∀ k ∈ l, 0 ≤ Al ab af T p k ∧ Al ab af T p k ≤ cu ((E5 ab ag k).getD (qj k p) 0)) →
  x * (l.map (Al ab af T p)).prod ≤
   cu ((l.map fun τ => (τ, E5 ab ag τ)).foldl
    (fun aa al => cy aa (al.2.getD (qj al.1 p) 0)) aa)
 | [], aa, x, _, ah, _ => by simpa using ah
 | k :: l, aa, x, ak, ah, aj => by
  simp only [List.map_cons, List.prod_cons, List.foldl_cons]
  obtain ⟨ai, an⟩ := aj k List.mem_cons_self
  rw [← mul_assoc]
  exact abM ab ag af T p l _ _ (mul_nonneg ak ai) (qk ak ai ah an)
   (fun aq ao => aj aq (List.mem_cons_of_mem _ ao))
theorem ab0 {M : Type*} [CommMonoid M] (f : ℕ → M) (P : ℕ → Bool) :
    ∀ l : List ℕ, (∀ k ∈ l, P k = false → f k = 1) → (l.map f).prod = ((l.filter P).map f).prod
  | [], _ => rfl
  | k :: l, h => by
    have ab := ab0 f P l (fun ag af => h ag (List.mem_cons_of_mem _ af))
    by_cases aa : P k = true
    · simp [aa, ab]
    · have : P k = false := by simpa using aa
      simp [this, ab, h k List.mem_cons_self this]
structure EU (aa:ℝ) (T:ℕ) (ab:C6):Prop where
 L0:0≤Lch cL 66 aa
 R0:0≤Rch 128 cL 66 aa T
 hf: ∀h,2≤h→h<25→Lo aa T h≤cu (ab.hf.getD h 0)
theorem axc (T t e:ℕ) (aa:ℝ) (aj:aa=(t:ℝ)/100) (ag:T≤132)
 (ai:(ip T t e).ok=true):EU aa T (ip T t e):=by
 obtain ⟨-,ab,-,af,-,ah⟩:=abL T t e aa aj ag ai
 exact ⟨ab,af,ah⟩
theorem abP {aa:ℝ} {T:ℕ} {af:C6} (ab:EU aa T af) (h:ℕ):0≤Lo aa T h:=by
 unfold Lo
 have ag:=pow_nonneg ab.R0 h
 have ah:0≤1-cL+cL*Rch 128 cL 66 aa T^h:=by
  nlinarith only [Sf,Sh,ag]
 exact mul_nonneg (pow_nonneg ab.L0 _) ah
theorem aAc {ag:List ℕ} {aa:ℝ} {T:ℕ} {ab:C6} (af:EU aa T ab)
 (p:ℕ×ℕ×ℕ) (k:ℕ):0≤Al ag aa T p k:=by
 unfold Al;split_ifs
 ·exact pow_nonneg (abP af _) _
 ·exact zero_le_one
theorem aAb {ab:List ℕ} {ai:ℝ} {T:ℕ} {af:C6} (ag:EU ai T af)
 (p:ℕ×ℕ×ℕ) (k:ℕ) (ah:qj k p<25) (aj:ab.getD k 0<2^20):
 Al ab ai T p k≤cu ((E5 ab af.hf k).getD (qj k p) 0):=by
 rw [bfv _ _ _ _ ah]
 unfold Al
 by_cases aa:2≤qj k p
 ·rw [if_pos aa,show decide (qj k p<2)=false by simp;omega,Bool.cond_false]
  exact vS _ (abP ag _) (ag.hf _ aa ah) aj
 ·rw [if_neg aa,show decide (qj k p<2)=true by simp;omega,Bool.cond_true,fi]
theorem abR (f:ℕ→ℝ) (n:ℕ):
 ((List.range n).map f).prod= ∏i∈Finset.range n,f i:=by
 induction n with
 |zero=>simp
 |succ n aa=>rw [List.range_succ,List.map_append,List.prod_append,aa,Finset.prod_range_succ];simp
theorem Ss:gamgee128.wr=66:=rfl
theorem abK (ab aa:List ℕ) (D:ℕ):(w6 ab aa D).length=729:=by
 simp [w6,w7]
theorem axb (aa ab:List ℕ) (D:ℕ) {i:ℕ} (af:i<729):
 (w6 aa ab D).getD i 0=
  bif (dec i).1+(dec i).2.1+(dec i).2.2≤D then
   max cq ((((List.range 8).filter fun τ=>τ !=0&&aa.getD τ 0 !=0).map
    fun τ=>(τ,E5 aa ab τ)).foldl
     (fun ah ag=>cy ah (ag.2.getD (qj ag.1 (dec i)) 0)) cq)
  else cq:=by
 rw [qi (by rw [abK];exact af)]
 simp only [w6,List.getElem_map,HO i (by rw [w7];exact af)]
 rfl
theorem azS {d:Idx} {aa:List ℕ} (al:Wd gamgee128 d=128)
 (ar: ∀k<8,sig gamgee128 d (iO k)=aa.getD k 0) (au: ∀k<8,aa.getD k 0<2^20)
 {af:ℝ} {T:ℕ} {ag:C6} (aj:EU af T ag) {D:ℕ} (av:D≤24) {i:ℕ} (ao:i<729)
 (ak:deg (cY (dec i))≤D):
 fpos gamgee128 d cL af T (cY (dec i))≤cu ((w6 aa ag.hf D).getD i 0):=by
 set p:=dec i with aq
 rw [Lj] at ak
 have an:fpos gamgee128 d cL af T (cY p)=((List.range 8).map (Al aa af T p)).prod:=by
  unfold fpos
  rw [ab1,abR]
  refine Finset.prod_congr rfl fun k ai=>?_
  have ab:=mem_range.mp ai
  rw [az2 ab,ar k ab,al,Ss]
  rfl
 rw [an,ab0 _ (fun τ=>τ !=0&&aa.getD τ 0 !=0) _ ?_,axb _ _ _ ao]
 ·rw [←aq,show decide (p.1+p.2.1+p.2.2≤D)=true by simpa using ak,Bool.cond_true,
  LC,fi]
  refine le_trans ?_ (le_max_right _ _)
  have:=abM aa ag.hf af T p
   ((List.range 8).filter fun τ=>τ !=0&&aa.getD τ 0 !=0) cq 1 zero_le_one (by rw [fi])
   (fun k ai=>by
    have ab:k<8:=List.mem_range.mp (List.mem_of_mem_filter ai)
    exact ⟨aAc aj p k,aAb aj p k (by have:=az0 ab p;omega) (au k ab)⟩)
  rwa [one_mul] at this
 ·intro k _ hP
  simp only [Bool.and_eq_false_iff,bne_eq_false_iff_eq] at hP
  unfold Al
  rcases hP with ah|ah
  ·subst ah;rw [az1];simp
  ·rw [ah,pow_zero];simp
theorem azX {d:Idx} {ab:List ℕ} (hact:active gamgee128 d=univ) (aE:Wd gamgee128 d=128)
 (aF: ∀k<8,sig gamgee128 d (iO k)=ab.getD k 0) (aG: ∀k<8,ab.getD k 0<2^20)
 {au:ℝ} {T:ℕ} {af:C6} (aD:EU au T af) {D:ℕ} (aB:D≤24) {G:List ℕ}
 (hG:HJ (w6 ab af.hf D) G=true) {i:ℕ} (ah:i<729):
 da gamgee128 d 8 cL au T D (cY (dec i))≤cu (G.getD i 0):=by
 have ag:=abO hG
 have aH:=abK ab af.hf D
 unfold da
 rw [Finset.fold_max_le]
 constructor
 ·rw [←fi];exact w8 (ag.geOne i ah (by omega))
 intro c ak
 simp only [mem_filter] at ak
 obtain ⟨al,aj,an⟩:=ak
 have ai:=abJ hact al
 have aa:=Sq hact al
 rw [←aa] at an⊢
 refine (azS aE aF aG aD aB ai an).trans (le_trans (w8 (ag.geF _ ai (by omega))) ?_)
 apply w8
 have av:=RZ ai
 have aw:=RZ ah
 rw [←av,←aw]
 obtain ⟨ax,ay,aA⟩:=C_ ah
 have ao:=aj (col 0 (by norm_num))
 have aq:=aj (col 1 (by norm_num))
 have ar:=aj (col 2 (by norm_num))
 rw [←aa,E9,E9] at ao
 rw [←aa,E_,E_] at aq
 rw [←aa,Fa,Fa] at ar
 exact azY ag ax ay aA ao aq ar
end Gamgee.DFR.cB
end
section
namespace Gamgee.DFR.cB
noncomputable def gG (κ:ℝ) (P Q:ℕ) (A B:ℝ):ℝ:=
 (A+B*max 1 (κ*A/B))^P/(max 1 (κ*A/B))^Q
theorem BA {κ:ℝ} {P Q:ℕ} {A B:ℝ} (aa:0<B) (h:κ*A≤B):
 gG κ P Q A B=(A+B)^P:=by
 have:κ*A/B≤1:=(div_le_one aa).mpr h
 unfold gG;rw [max_eq_left this];simp
theorem Bz {κ:ℝ} (ak:0<κ) {P Q:ℕ} (aj:Q≤P) {A B:ℝ} (ah:0<A) (aa:0<B)
 (h:B≤κ*A):
 gG κ P Q A B=(1+κ)^P/κ^Q*A^(P-Q)*B^Q:=by
 have ag:1≤κ*A/B:=(one_le_div aa).mpr h
 unfold gG;rw [max_eq_right ag]
 have ai:B≠0:=aa.ne'
 have ab:A+B*(κ*A/B)=A*(1+κ):=by field_simp
 rw [ab,div_pow,mul_pow]
 have af:A^P=A^(P-Q)*A^Q:=by rw [←pow_add,Nat.sub_add_cancel aj]
 rw [af]
 have al:A^Q≠0:=pow_ne_zero _ ah.ne'
 have ao:κ^Q≠0:=pow_ne_zero _ ak.ne'
 have an:B^Q≠0:=pow_ne_zero _ ai
 field_simp
 ring
theorem azU {κ:ℝ} (ag:0<κ) {P Q:ℕ} (ai:Q≤P) {A ab B:ℝ} (ak:0<A)
 (aa:0<B) (ao:A≤ab):gG κ P Q A B≤gG κ P Q ab B:=by
 have an:0<ab:=lt_of_lt_of_le ak ao
 have ar:0≤(1+κ)^P/κ^Q:=by positivity
 rcases le_total (κ*ab) B with ah|ah
 ·
  have av:κ*A≤B:=le_trans (by nlinarith) ah
  rw [BA aa av,BA aa ah]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _
 rcases le_total B (κ*A) with aj|aj
 ·
  rw [Bz ag ai ak aa aj,Bz ag ai an aa ah]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
   (pow_le_pow_left₀ ak.le ao _) ar) (pow_nonneg aa.le _)
 ·
  set af:=B/κ with al
  have aq:0<af:=div_pos aa ag
  have au:κ*af=B:=by rw [al];field_simp
  have ax:A≤af:=by rw [al,le_div_iff₀ ag];linarith
  have aw:af≤ab:=by rw [al,div_le_iff₀ ag];linarith
  calc gG κ P Q A B=(A+B)^P:=BA aa aj
   _≤(af+B)^P:=pow_le_pow_left₀ (by linarith) (by linarith) _
   _=gG κ P Q af B:=(BA aa au.le).symm
   _=(1+κ)^P/κ^Q*af^(P-Q)*B^Q:=Bz ag ai aq aa au.ge
   _≤(1+κ)^P/κ^Q*ab^(P-Q)*B^Q:=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
     (pow_le_pow_left₀ aq.le aw _) ar) (pow_nonneg aa.le _)
   _=gG κ P Q ab B:=(Bz ag ai an aa ah).symm
theorem azV {κ:ℝ} (ah:0<κ) {P Q:ℕ} (ai:Q≤P) {A B aa:ℝ} (ag:0<A)
 (af:0<B) (al:B≤aa):gG κ P Q A B≤gG κ P Q A aa:=by
 have ak:0<aa:=lt_of_lt_of_le af al
 have ao:0≤(1+κ)^P/κ^Q*A^(P-Q):=by positivity
 rcases le_total (κ*A) B with ab|ab
 ·
  rw [BA af ab,BA ak (le_trans ab al)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _
 rcases le_total aa (κ*A) with aj|aj
 ·
  rw [Bz ah ai ag af ab,Bz ah ai ag ak aj]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ af.le al _) ao
 ·
  have an:0<κ*A:=mul_pos ah ag
  calc gG κ P Q A B=(1+κ)^P/κ^Q*A^(P-Q)*B^Q:=Bz ah ai ag af ab
   _≤(1+κ)^P/κ^Q*A^(P-Q)*(κ*A)^Q:=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ af.le ab _) ao
   _=gG κ P Q A (κ*A):=(Bz ah ai ag an le_rfl).symm
   _=(A+κ*A)^P:=BA an le_rfl
   _≤(A+aa)^P:=pow_le_pow_left₀ (by linarith) (by linarith) _
   _=gG κ P Q A aa:=(BA ak aj).symm
theorem azT {κ:ℝ} (aj:0<κ) {P Q:ℕ} (ai:Q≤P) {A aa B ab:ℝ} (af:0<A)
 (ah:0<B) (ag:A≤aa) (ak:B≤ab):gG κ P Q A B≤gG κ P Q aa ab:=
 (azU aj ai af ah ag).trans (azV aj ai (lt_of_lt_of_le af ag) ah ak)
end Gamgee.DFR.cB
end
section
namespace Gamgee.DFR.cB
theorem azW {κ : ℝ} (aD : 0 < κ) {P Q : ℕ} (av : Q ≤ P) {A B aa ab : ℝ} (ag : 0 < A)
 (ai : 0 < B) (ah : A ≤ aa) (ak : B ≤ ab) {aq y af : ℝ} (aB : 0 < y)
 (an : max 1 (κ * aa / ab) ≤ aq) (ao : y ≤ (max 1 (κ * aa / ab)) ^ Q)
 (aF : aa + ab * aq ≤ af) : gG κ P Q A B ≤ af ^ P / y := by
 have aE : 0 < aa := ag.trans_le ah
 have aj : 0 < ab := ai.trans_le ak
 refine (azT aD av ag ai ah ak).trans ?_
 unfold gG
 have ay : (1 : ℝ) ≤ max 1 (κ * aa / ab) := le_max_left _ _
 generalize max 1 (κ * aa / ab) = u at an ao ay ⊢
 have al : 0 < u := by linarith
 have aA : 0 < u ^ Q := pow_pos al _
 have ax : 0 < aa + ab * u := by have := mul_pos aj al; linarith
 have ar : aa + ab * u ≤ af := by
  have := mul_le_mul_of_nonneg_left an aj.le; linarith
 have au : (aa + ab * u) ^ P ≤ af ^ P := pow_le_pow_left₀ ax.le ar _
 have aw : 0 ≤ af ^ P := pow_nonneg (by linarith) _
 calc (aa + ab * u) ^ P / u ^ Q ≤ af ^ P / u ^ Q := div_le_div_of_nonneg_right au aA.le
  _ ≤ af ^ P / y := div_le_div_of_nonneg_left aw aB ao
theorem aAp {C Z u aa ab:ℝ} {N P Q:ℕ} (ag:1≤N) (hP:1≤P) (hQ:1≤Q) (af:C≠0)
 (ah:Z≠0) (ai:u≠0) (a b:ℝ):
 C^N*Z^P/u^Q*(a*aa/C+b*u*ab/Z)=
  a*aa*C^(N-1)*(Z^P/u^Q)+b*ab*C^N*(Z^(P-1)/u^(Q-1)):=by
 obtain ⟨N,rfl⟩: ∃k,N=k+1:=⟨N-1,by omega⟩
 obtain ⟨P,rfl⟩: ∃k,P=k+1:=⟨P-1,by omega⟩
 obtain ⟨Q,rfl⟩: ∃k,Q=k+1:=⟨Q-1,by omega⟩
 simp only [Nat.add_sub_cancel,pow_succ]
 field_simp
theorem acp {K:ℕ} {S C af:ℝ} {s c z aa:ℕ} {N P Q:ℕ} (ao:0≤S) (an:S≤cu s)
 (ai:0≤C) (aj:C≤cu c) (al:N<2^20) (hP:P<2^20) (hQ:Q<2^20)
 (av:cq≤aa) (aq:af≤cu z^P/cu (ic aa Q)):
 K*S*C^N*af≤cu (uH (cy (K*s) (cy (d6 c N) (d6 z P))) (ic aa Q)):=by
 have aw:=Se Q av
 have ag:0≤(K:ℝ)*S:=mul_nonneg (Nat.cast_nonneg _) ao
 have ak:(K:ℝ)*S≤cu (K*s):=by
  rw [w9];exact mul_le_mul_of_nonneg_left an (Nat.cast_nonneg _)
 have ab:0≤C^N:=pow_nonneg ai _
 have ah:0≤cu z^P:=pow_nonneg (gH _) _
 have ar:C^N*cu z^P≤cu (cy (d6 c N) (d6 z P)):=
  qk ab ah (vS N ai aj al) (vS P (gH _) le_rfl hP)
 have au:(K:ℝ)*S*(C^N*cu z^P)≤cu (cy (K*s) (cy (d6 c N) (d6 z P))):=
  qk ag (mul_nonneg ab ah) ak ar
 calc (K:ℝ)*S*C^N*af≤K*S*C^N*(cu z^P/cu (ic aa Q)):=
  mul_le_mul_of_nonneg_left aq (mul_nonneg ag ab)
  _=K*S*(C^N*cu z^P)/cu (ic aa Q):=by ring
  _≤_:=Db (mul_nonneg ag (mul_nonneg ab ah)) au le_rfl aw
theorem bfw {C ab:ℝ} {c z aa:ℕ} {N P Q:ℕ} (ag:0≤C) (ai:C≤cu c) (aj:N<2^20)
 (hP:P<2^20) (an:cq≤aa) (ak:ab≤cu z^P/cu (ic aa Q)):
 C^N*ab≤cu (uH (cy (d6 c N) (d6 z P)) (ic aa Q)):=by
 have ao:=Se Q an
 have af:0≤C^N:=pow_nonneg ag _
 have ah:0≤cu z^P:=pow_nonneg (gH _) _
 have al:C^N*cu z^P≤cu (cy (d6 c N) (d6 z P)):=
  qk af ah (vS N ag ai aj) (vS P (gH _) le_rfl hP)
 calc C^N*ab≤C^N*(cu z^P/cu (ic aa Q)):=mul_le_mul_of_nonneg_left ak af
  _=C^N*cu z^P/cu (ic aa Q):=by ring
  _≤_:=Db (mul_nonneg af ah) al le_rfl ao
theorem aw2 {aa dl1 : ℕ} (aq : 1 ≤ aa) (aE : aa ≤ 73) {C A B aj ak : ℝ} {c a b aA aB : ℕ}
    (ag : 0 < C) (ar : 0 < A) (au : 0 < B) (aG : 0 ≤ aj) (aH : 0 ≤ ak)
    (al : C ≤ cu c) (aK : A ≤ cu a) (aL : B ≤ cu b) (aN : aj ≤ cu aA) (aO : ak ≤ cu aB) :
    8 * (C ^ 49276 * (A + B * max 1 ((aa : ℝ) * A / ((132 - aa : ℝ) * B))) ^ 132 /
        (max 1 ((aa : ℝ) * A / ((132 - aa : ℝ) * B))) ^ aa *
      (if dl1 = 0 then 1 else
        49276 * aj / C + 132 * max 1 ((aa : ℝ) * A / ((132 - aa : ℝ) * B)) * ak /
          (A + B * max 1 ((aa : ℝ) * A / ((132 - aa : ℝ) * B))))) ≤
      cu (Lh aa dl1 c a b aA aB) := by
  set κ : ℝ := (aa : ℝ) / (132 - aa) with aY
  have aD : (0 : ℝ) < 132 - aa := by
    have : (aa : ℝ) ≤ 73 := by exact_mod_cast aE
    linarith
  have aX : 0 < κ := div_pos (by exact_mod_cast aq) aD
  have ao : ∀ X Y : ℝ, (aa : ℝ) * X / ((132 - aa : ℝ) * Y) = κ * X / Y := by
    intro X Y; rw [aY, div_mul_eq_mul_div, div_div]
  simp only [ao]
  have aM : 0 < b := aAl.mp (by rw [Sl]; linarith)
  have av : 0 < (w2 - aa) * b := Nat.mul_pos (by unfold w2; omega) aM
  have aU : (((w2 - aa : ℕ)) : ℝ) = 132 - aa := by
    rw [Nat.cast_sub (by unfold w2; omega)]; norm_num [w2]
  have aw : cu (aa * a) / cu ((w2 - aa) * b) = κ * cu a / cu b := by
    rw [w9, w9, aU, ← ao]
  set af := max cq (uH (aa * a) ((w2 - aa) * b)) with ay
  set ab := max cq (EW (aa * a) ((w2 - aa) * b)) with ax
  have aT : max 1 (κ * cu a / cu b) ≤ cu af := by
    rw [ay, LC, fi, ← aw]
    exact max_le_max le_rfl (abI _ _ av)
  have ai : cq ≤ ab := le_max_left _ _
  have aQ : cu ab ≤ max 1 (κ * cu a / cu b) := by
    rw [ax, LC, fi, ← aw]
    exact max_le_max le_rfl (abH _ _ av)
  have aR : 0 ≤ cu ab := gH _
  have aI : cu a + cu b * cu af ≤ cu (a + cy b af) := by
    rw [Df]; have := Ls b af; linarith
  have aV : ∀ Q, Q ≤ 132 → cu (ic ab Q) ≤ (max 1 (κ * cu a / cu b)) ^ Q := fun Q hQ =>
    (Lz Q le_rfl (by omega)).trans (pow_le_pow_left₀ aR aQ _)
  have aW : ∀ Q, 0 < cu (ic ab Q) := fun Q => Sk (Se Q ai)
  have an : ∀ P Q, Q ≤ P → Q ≤ 132 → gG κ P Q A B ≤ cu (a + cy b af) ^ P / cu (ic ab Q) :=
    fun P Q aF hQ => azW aX aF ar au aK aL (aW Q) aT (aV Q hQ) aI
  have aP : max 1 (κ * A / B) ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  have aJ : A + B * max 1 (κ * A / B) ≠ 0 :=
    (add_pos ar (mul_pos au (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).ne'
  unfold Lh
  simp only []
  rw [← ay, ← ax]
  unfold HL w2
  by_cases ah : dl1 = 0
  · rw [if_pos ah, show (dl1 == 0) = true by simp [ah], Bool.cond_true, w9, mul_one]
    simp only [Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [mul_div_assoc]
    exact bfw ag.le al (by norm_num) (by norm_num) ai (an 132 aa (by omega) (by omega))
  · rw [if_neg ah, show (dl1 == 0) = false by simp [ah], Bool.cond_false, w9, Df]
    simp only [Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [aAp (by norm_num) (by norm_num) aq ag.ne' aJ aP]
    refine add_le_add ?_ ?_
    · have := acp (K := 49276) aG aN ag.le al (N := 49276 - 1) (by norm_num) (by norm_num)
        (by omega) ai (an 132 aa (by omega) (by omega))
      simpa only [gG, Nat.cast_ofNat] using this
    · have := acp (K := 132) aH aO ag.le al (N := 49276) (by norm_num) (by norm_num)
        (by omega) ai (an (132 - 1) (aa - 1) (by omega) (by omega))
      simpa only [gG, Nat.cast_ofNat] using this
theorem bfL {dl1:ℕ} {Z S:ℝ} {z s:ℕ} (ab:0<Z) (ah:0≤S) (af:Z≤cu z) (ag:S≤cu s):
 Z^49408*(if dl1=0 then 1 else 49408*S/Z)≤cu (LL dl1 z s):=by
 unfold LL Lt
 by_cases aa:dl1=0
 ·rw [if_pos aa,show (dl1==0)=true by simp [aa],Bool.cond_true,mul_one]
  exact vS _ ab.le af (by norm_num)
 ·rw [if_neg aa,show (dl1==0)=false by simp [aa],Bool.cond_false]
  have e:Z^49408*(49408*S/Z)=Z^(49408-1)*(49408*S):=by
   rw [show (49408:ℕ)=(49408-1)+1 from rfl,pow_succ]
   field_simp
  rw [e]
  refine qk (pow_nonneg ab.le _) (by positivity) (vS _ ab.le af (by norm_num)) ?_
  rw [w9];simp only [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left ag (by norm_num)
end Gamgee.DFR.cB
end
section
namespace Gamgee.DFR.cB
open Gamgee.DFR Finset
attribute [local irreducible] Mpk v0 v1 Vt bt pl Ech Rch Lch base
theorem acs {W G:List ℕ} {n:ℕ} (ab:W.length=n) (hG:G.length=n):
 List.zipWith cy W G=(List.range n).map fun i=>cy (W.getD i 0) (G.getD i 0):=by
 apply List.ext_getElem
 ·simp [ab,hG]
 ·intro i af aa
  simp only [List.getElem_zipWith,List.getElem_map,List.getElem_range]
  have:i<n:=by simpa using aa
  rw [qi (by omega),qi (by omega)]
theorem ace {W G:List ℕ} (ah:W.length=729) (hG:G.length=729) (x y:ℕ→ℝ)
 (h: ∀i<729,0≤x i∧x i≤cu (W.getD i 0)∧0≤y i∧y i≤cu (G.getD i 0)):
 ∑i∈range 729,x i*y i≤cu (List.zipWith cy W G).sum:=by
 rw [acs ah hG,HP,List.map_map,EZ]
 refine Finset.sum_le_sum fun i ai=>?_
 obtain ⟨aa,ab,af,ag⟩:=h i (mem_range.mp ai)
 exact qk aa af ab ag
theorem bfh {aa:List ℕ} (ag:aa.length=729) (P:ℕ→Bool):
 zf P aa=((List.range 729).map fun i=>
  bif P (deg (cY (dec i))) then aa.getD i 0 else 0).sum:=by
 unfold zf
 refine congrArg List.sum ?_
 apply List.ext_getElem
 ·simp [ag,abG]
 ·intro i ah ab
  have af:i<729:=by simpa using ab
  simp only [List.getElem_map,List.getElem_zip,List.getElem_range]
  rw [aw7 i (by rw [abG];exact af),qi (by omega)]
theorem acd {W G:List ℕ} (aa:W.length=729) (hG:G.length=729) (x y:ℕ→ℝ)
 (h: ∀i<729,0≤x i∧x i≤cu (W.getD i 0)∧0≤y i∧y i≤cu (G.getD i 0))
 (P:ℕ→Bool):
 ∑i∈range 729,(if P (deg (cY (dec i)))=true then x i*y i else 0)≤
  cu (zf P (List.zipWith cy W G)):=by
 have ak:(List.zipWith cy W G).length=729:=by simp [aa,hG]
 rw [bfh ak,HP,List.map_map,EZ]
 refine Finset.sum_le_sum fun i aj=>?_
 have ab:=mem_range.mp aj
 obtain ⟨af,ag,ah,ai⟩:=h i ab
 simp only [Function.comp]
 rw [acs aa hG]
 rw [qi (by simp;exact ab),List.getElem_map,List.getElem_range]
 cases P (deg (cY (dec i)))
 ·simp [Sl]
 ·simpa using qk af ah ag ai
theorem bfi {x y:ℕ→ℝ} (h: ∀i<729,0≤x i∧0≤y i) (P:ℕ→Prop)
 [DecidablePred P]:0≤ ∑i∈range 729,(if P i then x i*y i else 0):=
 Finset.sum_nonneg fun i aa=>by
  split_ifs
  ·exact mul_nonneg (h i (mem_range.mp aa)).1 (h i (mem_range.mp aa)).2
  ·exact le_rfl
theorem az3 {aa:ℤ} {dl1:ℕ} (ab:(dl1:ℤ)=aa+1) (k:ℕ) (x:ℝ):
 (if aa<(k:ℤ) then x else 0)=(if (fun g=>decide (dl1≤g)) k=true then x else 0):=by
 by_cases h:dl1≤k
 ·rw [if_pos (by omega),if_pos (by simpa using h)]
 ·rw [if_neg (by omega),if_neg (by simpa using h)]
theorem Ln {d:Idx} {aa:ℝ} {T D:ℕ} (c:Fin gamgee128.c→ℕ):
 1≤da gamgee128 d 8 cL aa T D c:=by
 unfold da;rw [Finset.le_fold_max];exact Or.inl le_rfl
structure RT (W:By):Prop where
 pm:W.pm=zg
 p0: ∀k<3,W.p0 k=w_ k
 p1: ∀k<3,W.p1 k=xd k
theorem bfF:zg.length=729:=by simp [zg,w7]
theorem bfB (k:ℕ):(w_ k).length=729:=by simp [w_,w7]
theorem bfD (k:ℕ):(xd k).length=729:=by simp [xd,w7]
theorem Sa:gamgee128.n=24704:=rfl
theorem bfK:gamgee128.wr=66:=rfl
theorem R8 {n:ℕ} {f:ℕ→ℝ} (h: ∀i<n,0≤f i) {k:ℕ} (ab:k<n):
 f k≤ ∑i∈range n,f i:=
 Finset.single_le_sum (fun i aa=>h i (mem_range.mp aa)) (mem_range.mpr ab)
theorem az_ {d:Idx} (hact:active gamgee128 d=univ) {aa:ℝ} {T D:ℕ} {G:List ℕ}
 (ah:G.length=729) (av: ∀i<729,da gamgee128 d 8 cL aa T D (cY (dec i))≤cu (G.getD i 0))
 {W:By} (ai:RT W) {ag:ℤ} {dl1:ℕ} (au:(dl1:ℤ)=ag+1):
 (∑c∈cQ gamgee128 d 8,dd gamgee128 d 8 c*da gamgee128 d 8 cL aa T D c)^(2*gamgee128.n)*
  (if 0≤ag then 2*(gamgee128.n:ℝ)*
   (∑c∈cQ gamgee128 d 8,if ag<(deg c:ℤ) then
    dd gamgee128 d 8 c*da gamgee128 d 8 cL aa T D c else 0)/
   (∑c∈cQ gamgee128 d 8,dd gamgee128 d 8 c*da gamgee128 d 8 cL aa T D c) else 1)≤
  cu (LL dl1 (List.zipWith cy W.pm G).sum (zf (fun g=>dl1≤g) (List.zipWith cy W.pm G))):=by
 have af: ∀i<729,0≤dd gamgee128 d 8 (cY (dec i))∧dd gamgee128 d 8 (cY (dec i))≤cu (W.pm.getD i 0)∧
  0≤da gamgee128 d 8 cL aa T D (cY (dec i))∧
  da gamgee128 d 8 cL aa T D (cY (dec i))≤cu (G.getD i 0):=fun i ab=>
  ⟨aub hact ab,by rw [ai.pm];exact aua hact ab,
   zero_le_one.trans (Ln _),av i ab⟩
 have hWl:W.pm.length=729:=by rw [ai.pm,bfF]
 rw [C9 hact,C9 hact]
 have aj:=ace hWl ah _ _ af
 have ao:=acd hWl ah _ _ af (fun g=>decide (dl1≤g))
 have aw:0<dd gamgee128 d 8 (cY (dec 0))*da gamgee128 d 8 cL aa T D (cY (dec 0)):=
  mul_pos (auc hact (by norm_num)) (lt_of_lt_of_le zero_lt_one (Ln _))
 have al:=R8 (n:=729)
  (f:=fun i=>dd gamgee128 d 8 (cY (dec i))*da gamgee128 d 8 cL aa T D (cY (dec i)))
  (fun i ab=>mul_nonneg (af i ab).1 (af i ab).2.2.1) (k:=0) (by norm_num)
 simp only [az3 au]
 have aq:=bfi (x:=fun i=>dd gamgee128 d 8 (cY (dec i)))
  (y:=fun i=>da gamgee128 d 8 cL aa T D (cY (dec i)))
  (fun i ab=>⟨(af i ab).1,(af i ab).2.2.1⟩) (fun i=>(fun g=>decide (dl1≤g)) (deg (cY (dec i)))=true)
 rw [Sa]
 have an:(2:ℝ)*((24704:ℕ):ℝ)=49408:=by norm_num
 rw [an,show 2*24704=49408 from rfl]
 generalize∑i∈range 729,dd gamgee128 d 8 (cY (dec i))*da gamgee128 d 8 cL aa T D (cY (dec i))=Z
  at aj al⊢
 have ar:0<Z:=lt_of_lt_of_le aw al
 have:=bfL (dl1:=dl1) ar aq aj ao
 by_cases ak:dl1=0
 ·rw [if_neg (by omega)];rw [if_pos ak] at this;exact this
 ·rw [if_pos (by omega)];rw [if_neg ak] at this;exact this
section
variable {d:Idx} (hact:active gamgee128 d=univ) {x y:(Fin gamgee128.c→ℕ)→ℝ}
 {Wl G:List ℕ} (hWl:Wl.length=729) (hG:G.length=729)
 (h: ∀i<729,0≤x (cY (dec i))∧x (cY (dec i))≤cu (Wl.getD i 0)∧
  0≤y (cY (dec i))∧y (cY (dec i))≤cu (G.getD i 0))
include hact
include hWl hG h in
theorem aw4: ∑c∈cQ gamgee128 d 8,x c*y c≤cu (List.zipWith cy Wl G).sum:=by
 rw [C9 hact]
 exact ace hWl hG (fun i=>x (cY (dec i))) (fun i=>y (cY (dec i))) h
include hWl hG h in
theorem Li (Q:ℕ→Prop) {af:DecidablePred Q} (P:ℕ→Bool) (aa: ∀k,Q k↔P k=true):
 ∑c∈cQ gamgee128 d 8,(if Q (deg c) then x c*y c else 0)≤
  cu (zf P (List.zipWith cy Wl G)):=by
 rw [C9 hact]
 refine le_trans (le_of_eq ?_) (acd hWl hG (fun i=>x (cY (dec i))) (fun i=>y (cY (dec i))) h P)
 refine Finset.sum_congr rfl fun i _=>?_
 by_cases hq:Q (deg (cY (dec i)))
 ·rw [if_pos hq,if_pos ((aa _).mp hq)]
 ·rw [if_neg hq,if_neg (fun ab=>hq ((aa _).mpr ab))]
include h in
theorem aw5 {aa:ℕ} (af:aa<729):
 x (cY (dec aa))*y (cY (dec aa))≤ ∑c∈cQ gamgee128 d 8,x c*y c:=by
 rw [C9 hact]
 exact R8 (f:=fun i=>x (cY (dec i))*y (cY (dec i)))
  (fun i ab=>mul_nonneg (h i ab).1 (h i ab).2.2.1) af
include h in
theorem abE (Q:ℕ→Prop) {ag:DecidablePred Q} {aa:ℕ} (af:aa<729)
 (hq:Q (deg (cY (dec aa)))):
 x (cY (dec aa))*y (cY (dec aa))≤
  ∑c∈cQ gamgee128 d 8,(if Q (deg c) then x c*y c else 0):=by
 rw [C9 hact]
 have:=R8 (f:=fun i=>if Q (deg (cY (dec i))) then x (cY (dec i))*y (cY (dec i)) else 0)
  (fun i ab=>by
   split_ifs
   ·exact mul_nonneg (h i ab).1 (h i ab).2.2.1
   ·exact le_rfl) af
 simpa only [if_pos hq] using this
include h in
theorem abD (Q:ℕ→Prop) {af:DecidablePred Q}:
 0≤ ∑c∈cQ gamgee128 d 8,(if Q (deg c) then x c*y c else 0):=by
 rw [C9 hact]
 refine Finset.sum_nonneg fun i ab=>?_
 have aa:=mem_range.mp ab
 split_ifs
 ·exact mul_nonneg (h i aa).1 (h i aa).2.2.1
 ·exact le_rfl
end
theorem aw1 {aa:ℤ} {ab:ℕ} (aO:(ab:ℤ)=aa+1) (ax:1≤ab) (ay:ab≤73)
 {ah:ℤ} {dl1:ℕ} (aP:(dl1:ℤ)=ah+1)
 {C A B af ag al aj ak:ℝ} {c a b an ao:ℕ}
 (aL:0<al) (aJ:0<aj) (aK:0<ak) (aD:al≤C) (aA:aj≤A) (aB:ak≤B)
 (aE:0≤af) (aF:0≤ag)
 (aI:C≤cu c) (aG:A≤cu a) (aH:B≤cu b) (aM:af≤cu an) (aN:ag≤cu ao):
 ((8:ℕ):ℝ)*(C^(2*gamgee128.n-2*gamgee128.wr)*
  (A+B*max 1 (((aa:ℝ)+1)*A/((2*(gamgee128.wr:ℝ)-aa-1)*B)))^(2*gamgee128.wr)/
  (max 1 (((aa:ℝ)+1)*A/((2*(gamgee128.wr:ℝ)-aa-1)*B)))^(aa.toNat+1)*
  (if 0≤ah then
   (2*(gamgee128.n:ℝ)-2*gamgee128.wr)*af/C+
    2*(gamgee128.wr:ℝ)*max 1 (((aa:ℝ)+1)*A/((2*(gamgee128.wr:ℝ)-aa-1)*B))*ag/
     (A+B*max 1 (((aa:ℝ)+1)*A/((2*(gamgee128.wr:ℝ)-aa-1)*B)))
  else 1))≤cu (Lh ab dl1 c a b an ao):=by
 have aq:(aa:ℝ)+1=ab:=by
  have:=congrArg (fun z:ℤ=>(z:ℝ)) aO;push_cast at this;linarith
 have ar:(2*((66:ℕ):ℝ)-aa-1)=132-ab:=by push_cast;linarith
 have au:aa.toNat+1=ab:=by omega
 rw [Sa,bfK,ar,aq,au]
 have av:(2*((24704:ℕ):ℝ)-2*((66:ℕ):ℝ))=49276:=by norm_num
 have aw:(2*((66:ℕ):ℝ))=132:=by norm_num
 rw [av,aw,show 2*24704-2*66=49276 from rfl,show 2*66=132 from rfl,Nat.cast_ofNat]
 have:=aw2 (dl1:=dl1) ax ay (aL.trans_le aD) (aJ.trans_le aA) (aK.trans_le aB) aE aF
  aI aG aH aM aN
 by_cases ai:dl1=0
 ·rw [if_neg (by omega)];rw [if_pos ai] at this;exact this
 ·rw [if_pos (by omega)];rw [if_neg ai] at this;exact this
def R5 (k:ℕ):ℕ:=bif k==0 then 81 else bif k==1 then 9 else 1
def R6 (k:ℕ):ℕ:=bif k==0 then 162 else bif k==1 then 18 else 2
theorem az4 (k:ℕ) (aa:k<3):
 R5 k<729∧uG k (dec (R5 k))=1∧deg (cY (dec (R5 k)))=1∧
 R6 k<729∧uG k (dec (R6 k))=2∧deg (cY (dec (R6 k)))=2∧uG k (dec 0)=0:=by
 rw [Lj,Lj]
 interval_cases k<;>decide
theorem aAa {d:Idx} (hact:active gamgee128 d=univ) {af:ℝ} {T D:ℕ} {G:List ℕ}
 (ah:G.length=729) (ao: ∀i<729,da gamgee128 d 8 cL af T D (cY (dec i))≤cu (G.getD i 0))
 {W:By} (ak:RT W) {ay:ℤ} {aj:ℕ} (aD:(aj:ℤ)=ay+1) (aB:aj≤73)
 {ag:ℤ} {dl1:ℕ} (ar:(dl1:ℤ)=ag+1):
 xE gamgee128 d 8 cL af ay T ag D≤cu (E1 W G aj dl1):=by
 have au: ∀i<729,0≤da gamgee128 d 8 cL af T D (cY (dec i)):=fun i _=>
  zero_le_one.trans (Ln _)
 unfold xE E1
 simp only []
 by_cases ht:aj=0
 ·rw [if_pos (by omega),show (aj==0)=true by simp [ht],Bool.cond_true]
  exact az_ hact ah ao ak ar
 rw [if_neg (by omega),show (aj==0)=false by simp [ht],Bool.cond_false,hact,Sn,
  show List.range 3=[0,1,2] from rfl]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Df]
 have col: ∀k (aa:k<3),_:=fun k aa=>by
  obtain ⟨aw,c1,aA,ax,c2,aF,aE⟩:=az4 k aa
  have al: ∀i<729,0≤ed gamgee128 d 8 (col k aa) (cY (dec i))∧
   ed gamgee128 d 8 (col k aa) (cY (dec i))≤cu ((W.p0 k).getD i 0)∧
   0≤da gamgee128 d 8 cL af T D (cY (dec i))∧
   da gamgee128 d 8 cL af T D (cY (dec i))≤cu (G.getD i 0):=fun i ab=>
   ⟨at7 hact ab k aa,by rw [ak.p0 k aa];exact at6 hact ab k aa,au i ab,ao i ab⟩
  have ai: ∀i<729,0≤dK gamgee128 d 8 (col k aa) (cY (dec i))∧
   dK gamgee128 d 8 (col k aa) (cY (dec i))≤cu ((W.p1 k).getD i 0)∧
   0≤da gamgee128 d 8 cL af T D (cY (dec i))∧
   da gamgee128 d 8 cL af T D (cY (dec i))≤cu (G.getD i 0):=fun i ab=>
   ⟨at_ hact ab k aa,by rw [ak.p1 k aa];exact at9 hact ab k aa,au i ab,ao i ab⟩
  have av:(W.p0 k).length=729:=by rw [ak.p0 k aa,bfB]
  have aq:(W.p1 k).length=729:=by rw [ak.p1 k aa,bfD]
  have an: ∀i,0<da gamgee128 d 8 cL af T D (cY (dec i)):=fun i=>
   lt_of_lt_of_le zero_lt_one (Ln _)
  exact aw1 aD (by omega) aB ar
   (mul_pos (at8 hact (by norm_num) k aa (by omega)) (an 0))
   (mul_pos (abz hact aw k aa (by omega)) (an _))
   (mul_pos (abz hact ax k aa (by omega)) (an _))
   (aw5 hact al (by norm_num))
   (abE hact ai (fun n=>n=1) aw aA)
   (abE hact ai (fun n=>1<n) ax (by omega))
   (abD hact al (fun n=>ag<(n:ℤ)))
   (abD hact ai (fun n=>ag<(n:ℤ)))
   (aw4 hact av ah al)
   (Li hact aq ah ai (fun n=>n=1) (fun g=>g==1) (fun n=>by simp))
   (Li hact aq ah ai (fun n=>1<n) (fun g=>decide (1<g)) (fun n=>by simp))
   (Li hact av ah al (fun n=>ag<(n:ℤ)) (fun g=>decide (dl1≤g))
    (fun n=>by simp;omega))
   (Li hact aq ah ai (fun n=>ag<(n:ℤ)) (fun g=>decide (dl1≤g))
    (fun n=>by simp;omega))
 refine le_trans (le_of_eq (add_assoc _ _ _)) (add_le_add ?_ (add_le_add ?_ ?_))
 ·exact col 0 (by norm_num)
 ·exact col 1 (by norm_num)
 ·exact col 2 (by norm_num)
end Gamgee.DFR.cB
end
section
namespace Gamgee.DFR.cB
open Gamgee.DFR Finset
theorem abQ : ∀ (l : List ℕ) (a x : ℕ), x ∈ l → x ≤ l.foldl max a
 | [], _, _, h => absurd h List.not_mem_nil
 | y :: l, a, x, h => by
  rw [List.foldl_cons]
  rcases List.mem_cons.mp h with rfl | h
  · exact le_trans (le_max_right a x) (foldl_max_ge l _)
  · exact abQ l _ x h
where
 foldl_max_ge : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a
  | [], _ => le_rfl
  | y :: l, a => le_trans (le_max_left a y) (foldl_max_ge l _)
theorem az9:1-cL=((dM-fC:ℕ):ℝ)/dM:=by
 unfold cL;rw [Bx,yg];norm_num
theorem at5 {u h:ℕ} (af:h≤u):
 Hratio 24704 66 u cL h≤
  cu (ql (vR (zc-u) (xe-h)*dM^u) (vR zc xe*fC^h*(dM-fC)^(u-h))):=by
 have hQ:0<dM-fC:=by rw [Bx,yg];norm_num
 have ab:0<fC:=by rw [Bx];norm_num
 have ag:0<vR zc xe:=by rw [C8];exact Nat.choose_pos (by unfold zc xe;norm_num)
 refine le_trans (le_of_eq ?_) (Dd _ _ (by positivity))
 unfold Hratio
 rw [az9,C8,C8]
 unfold cL zc xe
 have aa:(dM:ℝ)^u=dM^h*dM^(u-h):=by rw [←pow_add,Nat.add_sub_cancel' af]
 have aj:(0:ℝ)<dM:=by rw [yg];norm_num
 have ai:(0:ℝ)<((dM-fC:ℕ):ℝ):=by exact_mod_cast hQ
 have ak:(0:ℝ)<fC:=by exact_mod_cast ab
 have ah:(0:ℝ)<((Nat.choose 24704 66:ℕ):ℝ):=by
  exact_mod_cast Nat.choose_pos (by norm_num)
 push_cast
 rw [aa,div_pow,div_pow]
 field_simp
theorem at2 (u:ℕ):H 24704 66 u cL≤cu (Ai u):=by
 unfold H
 rw [Finset.fold_max_le]
 refine ⟨gH _,fun h aa=>?_⟩
 simp only [mem_filter,mem_range] at aa
 obtain ⟨af,ag,ab⟩:=aa
 refine (at5 (by omega)).trans (w8 (abQ _ _ _ ?_))
 refine List.mem_map.mpr ⟨h,List.mem_range.mpr (by unfold xe;omega),?_⟩
 rw [show decide (xe-h≤zc-u)=true by unfold xe zc;simpa using ab,Bool.cond_true]
theorem abw (u:ℕ):0≤H 24704 66 u cL:=by
 unfold H
 rw [Finset.le_fold_max]
 exact Or.inl le_rfl
theorem at3:H 24704 66 0 cL≤1:=by
 unfold H
 rw [Finset.fold_max_le]
 refine ⟨zero_le_one,fun h ab=>?_⟩
 simp only [mem_filter,mem_range] at ab
 have aa:h=0:=by omega
 subst aa
 unfold Hratio
 have:((Nat.choose 24704 66:ℕ):ℝ)≠0:=by exact_mod_cast (Nat.choose_pos (by norm_num)).ne'
 simp only [Nat.sub_zero,pow_zero,mul_one,div_one]
 rw [div_self this]
theorem abN (ψ : ℕ → ℝ) (φ : ℕ → ℕ) :
 ∀ (l : List ℕ) (aa : ℕ) (x : ℝ), 0 ≤ x → x ≤ cu aa →
  (∀ k ∈ l, 0 ≤ ψ k ∧ ψ k ≤ cu (φ k)) →
  x * (l.map ψ).prod ≤ cu ((l.map φ).foldl cy aa)
 | [], aa, x, _, ab, _ => by simpa using ab
 | k :: l, aa, x, ah, ab, ag => by
  simp only [List.map_cons, List.prod_cons, List.foldl_cons]
  obtain ⟨af, ai⟩ := ag k List.mem_cons_self
  rw [← mul_assoc]
  exact abN ψ φ l _ _ (mul_nonneg ah af) (qk ah af ab ai)
   (fun ak aj => ag ak (List.mem_cons_of_mem _ aj))
theorem auh: ∀k:Fin 8,(iO k.val).card=k.val%2+k.val/2%2+k.val/4%2:=by
 decide+kernel
theorem bfG:gamgee128.w=66:=rfl
theorem azZ {c:ℕ} (ah:c≤3) {s aa:ℕ} (ai:s<2^19) (af:c=0∨Ai (528*c)≤aa):
 H 24704 66 (min 24704 (66*8*c)) cL^(2*s)≤cu (bif c==0 then cq else d6 aa (2*s)):=by
 have ag:min 24704 (66*8*c)=528*c:=Nat.min_eq_right (by omega)
 rw [ag]
 by_cases ab:c=0
 ·subst ab
  rw [show ((0:ℕ)==0)=true from rfl,Bool.cond_true,Nat.mul_zero,fi]
  exact pow_le_one₀ (abw 0) at3
 ·rw [show (c==0)=false by simpa using ab,Bool.cond_false]
  have aa:Ai (528*c)≤aa:=af.resolve_left ab
  exact vS _ (abw _) ((at2 _).trans (w8 aa)) (by omega)
theorem at4 {d:Idx} {aa:List ℕ} (aq: ∀k<8,sig gamgee128 d (iO k)=aa.getD k 0)
 (ar: ∀k<8,aa.getD k 0<2^19) {ab af ag:ℕ} (ak:Ai 528≤ab) (al:Ai 1056≤af)
 (an:Ai 1584≤ag):Hd gamgee128 d cL 8≤cu (cD aa ab af ag):=by
 unfold Hd cD
 rw [ab1,←abR]
 have:=abN
  (fun k=>H gamgee128.n gamgee128.w (min gamgee128.n (gamgee128.wr*8*(iO k).card)) cL^
   (2*sig gamgee128 d (iO k)))
  (fun τ=>bif τ%2+τ/2%2+τ/4%2==0 then cq else
   d6 (bif τ%2+τ/2%2+τ/4%2==1 then ab else
    bif τ%2+τ/2%2+τ/4%2==2 then af else ag) (2*aa.getD τ 0))
  (List.range 8) cq 1 zero_le_one (by rw [fi]) ?_
 ·rw [one_mul] at this;exact this
 intro k ao
 have ah:=List.mem_range.mp ao
 have ai:=auh ⟨k,ah⟩
 simp only at ai
 rw [ai,aq k ah,Sa,bfG,Ss]
 refine ⟨Even.pow_nonneg (even_two_mul _) _,?_⟩
 have aj:k%2+k/2%2+k/4%2≤3:=by omega
 generalize k%2+k/2%2+k/4%2=c at aj⊢
 refine azZ aj (ar k ah) ?_
 interval_cases c
 ·exact Or.inl rfl
 ·exact Or.inr ak
 ·exact Or.inr al
 ·exact Or.inr an
end Gamgee.DFR.cB
end
section
namespace Gamgee.DFR.cB
def cE:Nat:=13761050152641182782081730342886093324112968168776240938408345966865602575267032808564770727259168647587715735936420265227493569664335326700711822790901854
def cF:Nat:=13913218813910969744234209817610573086934093766445697694798905767086355331422198864125875105627882810154865202649732147261631885309794404649929853185141763
def cG:Nat:=14057035857760778005861492050494980991919924465548660472685300989229902469046125411692002305213773363439271374019921145570148416921033147896223349222532710
theorem atZ:Ai 528≤cE:=by decide+kernel
theorem at0:Ai 1056≤cF:=by decide+kernel
theorem at1:Ai 1584≤cG:=by decide+kernel
end Gamgee.DFR.cB
end
section
open Finset
namespace Gamgee.DFR.cB
open Gamgee.DFR ReedMuller
lemma EY (n:ℕ):
 Function.Injective (ReedMuller.index (m:=n)):=by
 induction n with
 |zero=>intro u v _;exact Subsingleton.elim _ _
 |succ n af=>
  have hstep (u:Fin (n+1)→ZMod 2):
   index u=(u 0).val+2*index (fun i:Fin n=>u i.succ):=by
   simp only [index,Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,
    mul_sum]
   congr 1
   apply sum_congr rfl
   intro i _
   ring
  intro u v h
  rw [hstep,hstep] at h
  have ag:=ZMod.val_lt (u 0)
  have ah:=ZMod.val_lt (v 0)
  have aa:u 0=v 0:=ZMod.val_injective _ (by omega)
  have ab:=af (show index (fun i:Fin n=>u i.succ)=index (fun i:Fin n=>v i.succ) by omega)
  funext i
  exact Fin.cases aa (congrFun ab) i
lemma aoy (d : Idx) : 0 < index d.1.1 := by
 by_contra! h
 apply d.2
 apply EY 7
 simp only [index, Pi.zero_apply, ZMod.val_zero, zero_mul, sum_const_zero] at h ⊢
 omega
def vo (d:Idx):Fin 254:=
 ⟨index d.1.1-1+127*d.1.2.val,by
  have:=index_lt d.1.1
  have:=ZMod.val_lt d.1.2
  omega⟩
theorem bfI:Function.Injective vo:=by
 intro d e h
 have aa:=congrArg Fin.val h
 change index d.1.1-1+127*d.1.2.val=index e.1.1-1+127*e.1.2.val at aa
 have:=index_lt d.1.1
 have:=index_lt e.1.1
 have:=aoy d
 have:=aoy e
 apply Subtype.ext
 apply Prod.ext
 ·apply EY 7
  omega
 ·apply ZMod.val_injective
  omega
theorem bfH (d:Idx):Wd gamgee128 d=128:=by
 classical
 have aa:=Ot d.1.1
 simp [d.2] at aa
 have ab: ∑t:Pos 7 2,sgn (word d.1.1 d.1.2 t)=0:=by
  simp only [Fintype.sum_prod_type,word,D0,←sum_mul,aa,zero_mul,sum_const_zero]
 have af: ∀a:ZMod 2,sgn a=1-2*(if a=1 then 1 else 0):=by decide
 simp only [af,Finset.sum_sub_distrib,←mul_sum,sum_boole,sum_const,card_univ,
  nsmul_eq_mul,mul_one] at ab
 have ag:Fintype.card (Pos 7 2)=256:=by simp [Pos,ZMod.card]
 change (univ.filter fun t:Pos 7 2=>word d.1.1 d.1.2 t=1).card=128
 rw [ag] at ab
 omega
def w5 : (n : ℕ) → ℕ → (Fin n → ZMod 2)
 | 0, _ => Fin.elim0
 | n+1, x => Fin.cases (x%2 : ℕ) (w5 n (x/2))
theorem Yd {n x:ℕ} (h:x<2^n):index (w5 n x)=x:=by
 induction n generalizing x with
 |zero=>simp at h;simp [index,h]
 |succ n af=>
  have ab:x/2<2^n:=(Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using h)
  have aa:((↑(x%2):ZMod 2)).val=x%2:=by simp [ZMod.val_natCast]
  have ht:index (w5 (n+1) x)=(x%2)+2*index (w5 n (x/2)):=by
   simp only [index,Fin.sum_univ_succ,w5,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,
    pow_zero,mul_one,Fin.val_succ,pow_succ,mul_sum,aa]
   congr 1
   apply sum_congr rfl
   intro i _
   ring
  rw [ht,af ab]
  omega
def Kb : ℕ → ℕ → ℕ → ℕ
 | 0, _, _ => 0
 | n+1, x, y => x%2 * (y%2) + Kb n (x/2) (y/2)
lemma bEH (n x y:ℕ):w5 n x⬝ᵥ w5 n y=(Kb n x y:ℕ):=by
 induction n generalizing x y with
 |zero=>simp [dotProduct,Kb]
 |succ n aa=>
  simp only [dotProduct,Fin.sum_univ_succ,w5,Fin.cases_zero,Fin.cases_succ,Kb,
   Nat.cast_add,Nat.cast_mul]
  exact congrArg (_+ ·) (aa _ _)
lemma aoA (d : Idx) :
 (vo d).val % 127 + 1 = index d.1.1 ∧ (vo d).val / 127 = d.1.2.val := by
 have ab : 0 < index d.1.1 := by
  by_contra! h
  apply d.2
  apply EY 7
  simp [index] at h ⊢
  omega
 have af := index_lt d.1.1
 have aa := ZMod.val_lt d.1.2
 change (_ - 1 + 127 * _) % 127 + 1 = _ ∧ (_ - 1 + 127 * _) / 127 = _
 omega
def Sm (w:Fin 254) (k:ℕ):Bool:=
 (Kb 7 (w.val%127+1) (k%128)+w.val/127)%2==1
lemma aoz (d:Idx) (t:Pos 7 2):
 Sm (vo d) (bitIdx t)=true↔word d.1.1 d.1.2 t=1:=by
 have ai:=index_lt t.2
 have af:bitIdx t%128=index t.2:=by unfold bitIdx;omega
 have ag:w5 7 (index d.1.1)=d.1.1:=EY 7 (Yd (index_lt _))
 have ah:w5 7 (index t.2)=t.2:=EY 7 (Yd (index_lt _))
 have aa:=bEH 7 (index d.1.1) (index t.2)
 rw [ag,ah] at aa
 simp only [Sm,beq_iff_eq,word,aa,af,(aoA d).1,(aoA d).2]
 have ab (k:ℕ):k%2=1↔(k:ZMod 2)=1:=by
  rw [←(ZMod.val_injective 2).eq_iff]
  rw [ZMod.val_natCast]
  rfl
 rw [ab,Nat.cast_add,ZMod.natCast_zmod_val]
def EV (w:Fin 254) (i j:ℕ):Bool:=i+86*j<256&&Sm w (i+86*j)
lemma aox (d:Idx) (i:Fin gamgee128.a) (j:Fin gamgee128.c):
 j∈rowMask gamgee128 d i↔EV (vo d) i j=true:=by
 simp only [EV,Bool.and_eq_true,decide_eq_true_eq]
 constructor
 ·intro h
  obtain ⟨t,ht,ab⟩:=mem_image.mp h
  obtain ⟨ak,ai⟩:=(mem_filter (p:=fun t:Pos 7 gamgee128.mult=>gamgee128.row t=i)).mp ht
  have aj:=((mem_filter (p:=fun t:Pos 7 gamgee128.mult=>word d.1.1 d.1.2 t=1)).mp ak).2
  have aa:=bitIdx_lt t
  have ah:=congrArg Fin.val ai
  have af:=congrArg Fin.val ab
  change bitIdx t%86=i.val at ah
  change bitIdx t/86=j.val at af
  have ag:i.val+86*j.val=bitIdx t:=by omega
  exact ag▸⟨aa,(aoz d t).mpr aj⟩
 ·rintro ⟨an,hsel⟩
  have al:i.val<86:=i.isLt
  let k:=i.val+86*j.val
  let t:Pos 7 2:=(⟨k/128,by dsimp [k];omega⟩,w5 7 (k%128))
  have hidx:bitIdx t=k:=by
   change k/128*128+index (w5 7 (k%128))=k
   rw [Yd (by exact Nat.mod_lt _ (by decide))]
   omega
  apply mem_image.mpr
  refine ⟨t,(mem_filter (p:=fun t:Pos 7 gamgee128.mult=>gamgee128.row t=i)).mpr ⟨(mem_filter (p:=fun t:Pos 7 gamgee128.mult=>word d.1.1 d.1.2 t=1)).mpr ⟨mem_univ _,(aoz d t).mp (hidx▸hsel)⟩,Fin.ext ?_⟩,Fin.ext ?_⟩
  ·change bitIdx t%86=i.val
   rw [hidx];dsimp [k];omega
  ·change bitIdx t/86=j.val
   rw [hidx];dsimp [k];omega
theorem bEG: ∀w:Fin 254,∀j:Fin 3,
 ((List.range 86).any (fun i=>EV w i j))=true:=by decide+kernel
theorem aue (d:Idx):active gamgee128 d=univ:=by
 apply eq_univ_of_forall
 intro j
 obtain ⟨i,aa,af⟩:=List.any_eq_true.mp (bEG (vo d) j)
 obtain ⟨t,ht,ab⟩:=mem_image.mp ((aox d ⟨i,List.mem_range.mp aa⟩ j).mpr af)
 exact mem_image.mpr ⟨t,((mem_filter (p:=fun t:Pos 7 gamgee128.mult=>gamgee128.row t=⟨i,List.mem_range.mp aa⟩)).mp ht).1,ab⟩
def E0 (τ:Finset (Fin gamgee128.c)):ℕ:=
 (if (⟨0,by decide⟩:Fin gamgee128.c)∈τ then 1 else 0)+
 (if (⟨1,by decide⟩:Fin gamgee128.c)∈τ then 2 else 0)+
 (if (⟨2,by decide⟩:Fin gamgee128.c)∈τ then 4 else 0)
lemma bEJ:Function.Injective E0:=by decide+kernel
lemma bNv: ∀τ,E0 τ<8:=by decide+kernel
def Si (w:Fin 254) (i:ℕ):ℕ:=
 (if EV w i 0 then 1 else 0)+(if EV w i 1 then 2 else 0)+(if EV w i 2 then 4 else 0)
lemma bEI (d:Idx) (i:Fin gamgee128.a):
 E0 (rowMask gamgee128 d i)=Si (vo d) i:=by
 unfold E0 Si
 simp only [aox]
def LA (w:Fin 254) (k:ℕ):ℕ:=
 (univ.filter fun i:Fin 86=>Si w i=k).card
lemma bEK (d:Idx) (τ:Finset (Fin gamgee128.c)):
 sig gamgee128 d τ=LA (vo d) (E0 τ):=by
 unfold sig LA
 congr 1
 apply filter_congr
 intro i _
 exact bEJ.eq_iff.symm.trans (by rw [bEI])
theorem az5: ∀k:Fin 8,E0 (iO k.val)=k.val:=by decide+kernel
theorem aAn (d:Idx) (k:ℕ) (aa:k<8):
 sig gamgee128 d (iO k)=LA (vo d) k:=by
 rw [bEK,az5 ⟨k,aa⟩]
end Gamgee.DFR.cB
end
section
open Gamgee.HQCRelation (WVec unif)
namespace Gamgee.CPA
theorem K1 {α β γ δ:Type*} (p:PMF α) (q:PMF β) (r:β→PMF γ)
 (f:α→β→γ→PMF δ):
 (p.bind fun a=>q.bind fun b=>(r b).bind fun c=>f a b c)=
  q.bind fun b=>(r b).bind fun c=>p.bind fun a=>f a b c:=by
 rw [PMF.bind_comm]
 congr 1
 funext b
 rw [PMF.bind_comm]
variable {P:Params} {Pos Msg:Type} (C:Code Pos Msg P.a P.b)
theorem asW {σ:Type} (A:Adversary P Pos Msg σ):CPA C A=Ad P (BK C A):=by
 simp only [CPA,Ad,BK,kg,encP,kgOut,PMF.bind_bind,PMF.pure_bind]
theorem K5:Hy P C:=fun σ A=>by rw [asW]
theorem as0 {σ:Type} (A:Adversary P Pos Msg σ):
 y_ P (BK C A)=ES P (BC C A):=by
 simp only [y_,ES,BK,BC,randd,PMF.bind_bind,PMF.pure_bind]
 congr 1;funext M;congr 1;funext S
 rw [←K1 (A.choose (M,S)) (unif (EncRows P)) (fun _=>unif (EncRows P))]
 congr 1;funext t
 rw [K1 coin (unif (EncRows P)) (fun _=>unif (EncRows P))]
 rfl
theorem K6:Hz P C:=fun σ A=>by rw [as0]
open Classical in
noncomputable def shift (m aa:Msg):Fin P.a→Fin P.b→ZMod 2:=
 fun i j=>if h: ∃p,C.layout p=(i,j) then C.encode m h.choose+C.encode aa h.choose else 0
theorem as8 (af:Function.Injective C.layout) (m ab:Msg) (p:Pos):
 shift C m ab (C.layout p).1 (C.layout p).2=C.encode m p+C.encode ab p:=by
 have aa: ∃q,C.layout q=((C.layout p).1,(C.layout p).2):=⟨p,rfl⟩
 unfold shift
 rw [dif_pos aa]
 have hq:aa.choose=p:=af (aa.choose_spec.trans rfl)
 rw [hq]
theorem as9 (ab:Function.Injective C.layout) (G:Fin P.a→Fin P.b→ZMod 2)
 (m aa:Msg):wire C (G+shift C m aa) aa=wire C G m:=by
 funext p
 simp only [wire,Pi.add_apply,as8 C ab]
 generalize C.encode m p=x
 generalize C.encode aa p=y
 generalize G (C.layout p).1 (C.layout p).2=z
 revert x y z;decide
theorem asS (af:Function.Injective C.layout) {σ:Type}
 (A:Adversary P Pos Msg σ):Ac P (BC C A)=ET C A:=by
 simp only [Ac,ET,BC]
 congr 1;funext M;congr 1;funext S;congr 1;funext U
 rw [K1 (unif (Fin P.a→Fin P.b→ZMod 2)) (A.choose (M,S)) (fun _=>coin)]
 congr 1;funext t
 have hG: ∀aa:Bool,
  ((unif (Fin P.a→Fin P.b→ZMod 2)).bind fun G=>
   (A.guess t.2.2 (U,wire C G (if aa then t.2.1 else t.1))).bind fun ab=>
    PMF.pure (decide (ab=aa)))=
  (unif (Fin P.a→Fin P.b→ZMod 2)).bind fun G=>
   (A.guess t.2.2 (U,wire C G t.1)).bind fun ab=>PMF.pure (decide (ab=aa)):=by
  intro aa
  conv_rhs=>rw [←Bu (Equiv.addRight (shift C (if aa then t.2.1 else t.1) t.1))]
  congr 1;funext G
  simp only [Equiv.coe_addRight,as9 C af]
 simp only [hG]
 exact K1 coin (unif (Fin P.a→Fin P.b→ZMod 2)) (fun G=>A.guess t.2.2 (U,wire C G t.1))
  (fun aa _ ab=>PMF.pure (decide (ab=aa)))
theorem K4:Hx P C:=fun aa σ A=>by rw [asS C aa]
theorem asZ {σ:Type} (A:Adversary P Pos Msg σ):ET C A=coin:=by
 simp only [ET,asT,PMF.bind_const]
theorem K3:Hw P C:=fun σ A=>by rw [asZ,as6]
theorem asV {σ:Type} (A:Adversary P Pos Msg σ):
 CPA C A=coin.bind fun aa=>
  (if aa then CPA_R C A else CPA_L C A).bind fun ab=>PMF.pure (decide (ab=aa)):=by
 unfold CPA
 have ag: ∀af:PK P×SK P,
  ((A.choose af.1).bind fun t=>coin.bind fun aa=>
   (encP C af.1 (if aa then t.2.1 else t.1)).bind fun c=>
    (A.guess t.2.2 c).bind fun ab=>PMF.pure (decide (ab=aa)))=
  coin.bind fun aa=>(A.choose af.1).bind fun t=>
   (encP C af.1 (if aa then t.2.1 else t.1)).bind fun c=>
    (A.guess t.2.2 c).bind fun ab=>PMF.pure (decide (ab=aa)):=
  fun af=>PMF.bind_comm _ _ _
 simp only [ag]
 rw [PMF.bind_comm]
 congr 1;funext aa
 cases aa<;>simp [CPA_L,CPA_R,PMF.bind_bind]
theorem as4 (p:PMF Bool):pr (p.bind fun aa=>PMF.pure (decide (aa=true)))=pr p:=by
 have:(fun aa:Bool=>PMF.pure (decide (aa=true)))=PMF.pure:=by
  funext aa;cases aa<;>rfl
 rw [this,PMF.bind_pure]
theorem as3 (p:PMF Bool):
 pr (p.bind fun aa=>PMF.pure (decide (aa=false)))=1-pr p:=by
 rw [←Ry]
 unfold pr
 rw [PMF.bind_apply,tsum_fintype,Fintype.sum_bool]
 simp [PMF.pure_apply]
theorem asU:aa9 P C:=fun σ A=>by
 rw [asV,as7]
 simp only [ite_true,Bool.false_eq_true,ite_false,as4,as3]
 rw [show (pr (CPA_R C A)+(1-pr (CPA_L C A)))/2-1/2=
  -((pr (CPA_L C A)-pr (CPA_R C A))/2) by ring,abs_neg,abs_div]
 norm_num
 ring
end Gamgee.CPA
end
section
open Gamgee.HQCRelation (WVec unif)
open Gamgee.DFR (avg avg_equiv avg_const avg_prod yo Iz)
open Function (update)
namespace Gamgee.CPA
theorem vn {α β:Type*} [Fintype α] [Fintype β] (f:α→β→ℝ):
 avg (fun a=>avg fun b=>f a b)=avg fun b=>avg fun a=>f a b:=by
 have aa:=avg_prod (fun p:α×β=>f p.1 p.2)
 have ab:=yo (fun p:α×β=>f p.1 p.2)
 exact aa.symm.trans ab
theorem asR {ι T:Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [Nonempty T] (i:ι)
 (F:(ι→T)→ℝ):avg F=avg fun t=>avg fun X=>F (update X i t):=
 Iz (fun X=>X i) (fun X t=>update X i t) (fun _ _=>Function.update_self _ _ _)
  (fun _ _ _=>Function.update_idem _ _ _) (fun _=>Function.update_eq_self _ _) F
theorem aba {ι T aa:Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [Nonempty T]
 [Fintype aa] [Nonempty aa] (i:ι) (F:(ι→T)→(ι→aa)→ℝ):
 avg (fun X=>avg fun Y=>F X Y)=
  avg fun x=>avg fun y=>avg fun X=>avg fun Y=>F (update X i x) (update Y i y):=by
 have af:avg (fun X=>avg fun Y=>F X Y)=avg (fun p:(ι→T)×(ι→aa)=>F p.1 p.2):=
  (avg_prod (fun p:(ι→T)×(ι→aa)=>F p.1 p.2)).symm
 have ag:=Iz (Ω:=(ι→T)×(ι→aa)) (A:=T×aa) (fun Z=>(Z.1 i,Z.2 i))
  (fun Z t=>(update Z.1 i t.1,update Z.2 i t.2)) (fun _ _=>by simp) (fun _ _ _=>by simp)
  (fun _=>by simp) (fun p=>F p.1 p.2)
 have ab:(avg fun t:T×aa=>avg fun Z:(ι→T)×(ι→aa)=>
  F (update Z.1 i t.1) (update Z.2 i t.2))=
  avg fun x=>avg fun y=>avg fun X=>avg fun Y=>F (update X i x) (update Y i y):=by
  rw [avg_prod]
  refine congrArg avg (funext fun x=>congrArg avg (funext fun y=>?_))
  exact avg_prod (fun Z:(ι→T)×(ι→aa)=>F (update Z.1 i x) (update Z.2 i y))
 exact af.trans (ag.trans ab)
theorem aa_ {U ι T:Type*} [Fintype U] [Fintype ι] [DecidableEq ι] [Fintype T] [Nonempty T]
 (i:ι) (G:U→(ι→T)→(ι→T)→ℝ):
 avg (fun x:T=>avg fun y:T=>avg fun u:U=>avg fun X=>avg fun Y=>
  G u (update X i x) (update Y i y))=
  avg fun u=>avg fun X=>avg fun Y=>G u X Y:=by
 have aa: ∀x:T,(avg fun y:T=>avg fun u:U=>avg fun X=>avg fun Y=>
  G u (update X i x) (update Y i y))=
  avg fun u:U=>avg fun y:T=>avg fun X=>avg fun Y=>
   G u (update X i x) (update Y i y):=
  fun x=>vn (fun (y:T) (u:U)=>avg fun X=>avg fun Y=>
   G u (update X i x) (update Y i y))
 rw [congrArg avg (funext aa)]
 rw [vn (fun (x:T) (u:U)=>avg fun y:T=>avg fun X=>avg fun Y=>
  G u (update X i x) (update Y i y))]
 exact congrArg avg (funext fun u=>(aba i (G u)).symm)
theorem asQ {U1 U2 ι T:Type*} [Fintype U1] [Fintype U2] [Fintype ι] [DecidableEq ι]
 [Fintype T] [Nonempty T] (i:ι) (G:U1→U2→(ι→T)→(ι→T)→ℝ):
 avg (fun x:T=>avg fun y:T=>avg fun aa:U1=>avg fun ab:U2=>avg fun X=>
  avg fun Y=>G aa ab (update X i x) (update Y i y))=
  avg fun aa=>avg fun ab=>avg fun X=>avg fun Y=>G aa ab X Y:=by
 have h:=aa_ (U:=U1×U2) i (fun u X Y=>G u.1 u.2 X Y)
 have af: ∀x y:T,(avg fun aa:U1=>avg fun ab:U2=>avg fun X=>avg fun Y=>
  G aa ab (update X i x) (update Y i y))=
  avg (fun u:U1×U2=>avg fun X=>avg fun Y=>G u.1 u.2 (update X i x) (update Y i y)):=
  fun x y=>(avg_prod (fun u:U1×U2=>avg fun X=>avg fun Y=>
   G u.1 u.2 (update X i x) (update Y i y))).symm
 have ag:(avg fun aa:U1=>avg fun ab:U2=>avg fun X=>avg fun Y=>G aa ab X Y)=
  avg (fun u:U1×U2=>avg fun X=>avg fun Y=>G u.1 u.2 X Y):=
  (avg_prod (fun u:U1×U2=>avg fun X=>avg fun Y=>G u.1 u.2 X Y)).symm
 rw [ag,←h]
 exact congrArg avg (funext fun x=>congrArg avg (funext fun y=>af x y))
theorem abf (f:ℕ→ℝ) (k:ℕ):
 |f 0-f k| ≤ ∑i∈Finset.range k,|f i-f (i+1)| :=by
 induction k with
 |zero=>simp
 |succ k aa=>
  rw [Finset.sum_range_succ]
  have:=abs_sub_le (f 0) (f k) (f (k+1))
  linarith
theorem Rz {k : ℕ} {β : Type*} (i : ℕ) (aa : i < k) (u r : Fin k → β) (s : β)
    (g : Fin k → β) (ag : ∀ j : Fin k, j ≠ ⟨i, aa⟩ → g j = r j) (ah : g ⟨i, aa⟩ = s) :
    (fun j : Fin k => if j.val < i then u j else g j) =
      fun j => if j.val < i then u j else if j.val = i then s else r j := by
  funext j
  by_cases af : j.val < i
  · simp [af]
  · by_cases ab : j.val = i
    · have : j = ⟨i, aa⟩ := Fin.ext ab
      subst this
      simp [ah]
    · have ai : j ≠ ⟨i, aa⟩ := fun h => ab (by rw [h])
      simp [af, ab, ag j ai]
theorem RA {k : ℕ} {β : Type*} (i : ℕ) (ab : i < k) (u r : Fin k → β) (s : β) :
    (fun j : Fin k => if j.val < i + 1 then update u ⟨i, ab⟩ s j else r j) =
      fun j => if j.val < i then u j else if j.val = i then s else r j := by
  funext j
  by_cases aa : j.val < i
  · have ag : j ≠ ⟨i, ab⟩ := fun h => by rw [h] at aa; exact lt_irrefl _ aa
    simp [aa, Nat.lt_succ_of_lt aa, Function.update_of_ne ag]
  · by_cases af : j.val = i
    · have : j = ⟨i, ab⟩ := Fin.ext af
      subst this
      simp
    · have : ¬ j.val < i + 1 := by omega
      simp [aa, af, this]
variable {P:Params}
section
variable (D:AdvK P)
theorem K_ (k:ℕ):pr (CZ P D k)=
 avg fun M=>avg fun u=>avg fun X=>avg fun Y=>pr (D M (C3 k M u X Y)):=by
 simp only [CZ,pr_bind_unif]
theorem asL:pr (Ad P D)=pr (CZ P D 0):=by
 rw [K_]
 simp only [Ad,pr_bind_unif]
 unfold C3
 simp only [Nat.not_lt_zero,ite_false,avg_const]
theorem asM:pr (CZ P D P.a)=pr (y_ P D):=by
 rw [K_]
 simp only [y_,pr_bind_unif]
 unfold C3
 simp only [Fin.is_lt,ite_true,avg_const]
theorem asO (i:ℕ) (aa:i<P.a):pr (CZ P D i)=pr (K1_real P (BKH D i)):=by
 rw [K_]
 simp only [K1_real,BKH,pr_bind_unif]
 refine congrArg avg (funext fun M=>?_)
 refine (aa_ (U:=Fin P.a→Vec P.n) (⟨i,aa⟩:Fin P.a)
  (fun u X Y=>pr (D M (C3 i M u X Y)))).symm.trans ?_
 refine congrArg avg (funext fun x=>congrArg avg (funext fun y=>congrArg avg (funext fun u=>
  congrArg avg (funext fun X=>congrArg avg (funext fun Y=>?_)))))
 congr 2
 unfold C3
 refine Rz i aa u _ _ _ (fun j ab=>?_) ?_
 ·simp [Gamgee.S,rowsV,Function.update_of_ne ab]
 ·simp [Gamgee.S,rowsV]
theorem asN (i:ℕ) (aa:i<P.a):pr (CZ P D (i+1))=pr (K1_ideal P (BKH D i)):=by
 rw [K_]
 simp only [K1_ideal,BKH,pr_bind_unif]
 refine congrArg avg (funext fun M=>?_)
 refine (asR (⟨i,aa⟩:Fin P.a) _).trans ?_
 refine congrArg avg (funext fun s=>congrArg avg (funext fun u=>
  congrArg avg (funext fun X=>congrArg avg (funext fun Y=>?_))))
 congr 2
 unfold C3
 exact RA i aa u _ s
end
theorem K7:KY P:=fun D=>by
 unfold K0 advK1
 rw [asL,←asM]
 refine (abf (fun k=>pr (CZ P D k)) P.a).trans (le_of_eq ?_)
 refine Finset.sum_congr rfl fun i ab=>?_
 have aa:=Finset.mem_range.mp ab
 rw [asO D i aa,asN D i aa]
section
variable (D:AdvC P)
theorem K9 (k:ℕ):pr (CY P D k)=
 avg fun M=>avg fun S=>avg fun ag=>avg fun ab=>avg fun af=>avg fun aa=>
  pr (D M S (C4 k M ag af aa) (C2 k S ab aa)):=by
 simp only [CY,pr_bind_unif]
theorem asH:pr (ES P D)=pr (CY P D 0):=by
 rw [K9]
 simp only [ES,pr_bind_unif]
 unfold C4 C2
 simp only [Nat.not_lt_zero,ite_false,avg_const]
theorem asI:pr (CY P D P.b)=pr (Ac P D):=by
 rw [K9]
 simp only [Ac,pr_bind_unif]
 unfold C4 C2
 simp only [Fin.is_lt,ite_true,avg_const]
 refine congrArg avg (funext fun M=>congrArg avg (funext fun S=>
  congrArg avg (funext fun aa=>?_)))
 exact avg_equiv (Equiv.piComm fun (_:Fin P.b) (_:Fin P.a)=>ZMod 2)
  (fun G=>pr (D M S aa G))
theorem asK (i:ℕ) (ab:i<P.b):pr (CY P D i)=pr (C1_real P (BCH D i)):=by
 rw [K9]
 simp only [C1_real,BCH,pr_bind_unif]
 refine congrArg avg (funext fun M=>congrArg avg (funext fun S=>?_))
 refine (asQ (U1:=Fin P.b→Vec P.n) (U2:=Fin P.b→Fin P.a→ZMod 2)
  (⟨i,ab⟩:Fin P.b) (fun ah ag aj aa=>pr (D M S (C4 i M ah aj aa) (C2 i S ag aa)))).symm.trans ?_
 refine congrArg avg (funext fun al=>congrArg avg (funext fun ak=>congrArg avg (funext fun ah=>
  congrArg avg (funext fun ag=>congrArg avg (funext fun aj=>congrArg avg (funext fun aa=>
   ?_))))))
 congr 2
 ·unfold C4
  refine Rz i ab ah _ _ _ (fun j ai=>?_) ?_
  ·simp [Gamgee.U,rowsV,Function.update_of_ne ai]
  ·simp [Gamgee.U,rowsV]
 ·funext af
  have h:=Rz i ab (fun j=>ag j af) (fun j=>mask S (rowsV aa) af j)
   (S af⬝ᵥ ak.1) (fun j=>mask S (rowsV (update aa ⟨i,ab⟩ ak)) af j)
   (fun j ai=>by simp [mask,rowsV,Function.update_of_ne ai]) (by simp [mask,rowsV])
  unfold C2
  exact h
theorem asJ (i : ℕ) (aa : i < P.b) : pr (CY P D (i + 1)) = pr (C1_ideal P (BCH D i)) := by
  rw [K9]
  simp only [C1_ideal, BCH, pr_bind_unif]
  refine congrArg avg (funext fun M => congrArg avg (funext fun S => ?_))
  refine (aba (⟨i, aa⟩ : Fin P.b) _).trans ?_
  refine congrArg avg (funext fun u => congrArg avg (funext fun g => congrArg avg (funext fun aj =>
    congrArg avg (funext fun ah => congrArg avg (funext fun ak => congrArg avg (funext fun ai =>
      ?_))))))
  congr 2
  · unfold C4
    exact RA i aa aj _ u
  · funext ab
    have h := RA i aa (fun j => ah j ab) (fun j => mask S (rowsV ai) ab j) (g ab)
    unfold C2
    rw [← h]
    funext j
    by_cases af : j.val < i + 1
    · simp only [af, ite_true]
      by_cases ag : j = ⟨i, aa⟩
      · subst ag; simp
      · simp [Function.update_of_ne ag]
    · simp [af]
end
theorem K2:KX P:=fun D=>by
 unfold KZ advC1
 rw [asH,←asI]
 refine (abf (fun k=>pr (CY P D k)) P.b).trans (le_of_eq ?_)
 refine Finset.sum_congr rfl fun i ab=>?_
 have aa:=Finset.mem_range.mp ab
 rw [asK D i aa,asJ D i aa]
end Gamgee.CPA
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
theorem M1:Function.Injective fun t:Pos 7 3=>(row3 t,col3 t):=by
 rintro ⟨r,x⟩ ⟨s,y⟩ h
 have ab:=congrArg (fun v:Fin 128×Fin 3=>v.1.val) h
 have aa:=congrArg (fun v:Fin 128×Fin 3=>v.2.val) h
 change bitIdx3 (r,x)%128=bitIdx3 (s,y)%128 at ab
 change bitIdx3 (r,x)/128=bitIdx3 (s,y)/128 at aa
 have hidx:bitIdx3 (r,x)=bitIdx3 (s,y):=by omega
 change r.val*128+index x=s.val*128+index y at hidx
 have af:=index_lt x
 have ag:=index_lt y
 apply Prod.ext
 ·apply Fin.ext
  change r.val=s.val
  omega
 ·apply Tilt.Iy 7
  change index x=index y
  omega
end Gamgee.DFR
end
section
open Finset
namespace Gamgee.S2D
theorem ai_ {T:Type*} [Fintype T] (α:T→ℝ) (a:ℝ) (ai:0≤a)
 (af: ∀t,α t≤1/2) (aj:a*Fintype.card T≤ ∑t,α t):
 a*Fintype.card T≤((univ.filter fun t=>a/2≤α t).card:ℝ):=by
 set G:=univ.filter fun t=>a/2≤α t
 set aa:=univ.filter fun t=> ¬a/2≤α t
 have al:=Finset.sum_filter_add_sum_filter_not (s:=(univ:Finset T))
  (p:=fun t=>a/2≤α t) (f:=α)
 have hG: ∑t∈G,α t≤G.card*(1/2):=by
  rw [←nsmul_eq_mul,←sum_const]
  exact Finset.sum_le_sum fun t _=>af t
 have ag: ∑t∈aa,α t≤aa.card*(a/2):=by
  rw [←nsmul_eq_mul,←sum_const]
  exact Finset.sum_le_sum fun t ht=>le_of_lt (not_le.1 (mem_filter.1 ht).2)
 have ab:=Finset.card_filter_add_card_filter_not (s:=(univ:Finset T))
  (fun t=>a/2≤α t)
 have ak:(G.card:ℝ)+aa.card=Fintype.card T:=by
  exact_mod_cast (by rw [ab,card_univ])
 have ah:(aa.card:ℝ)*(a/2)≤Fintype.card T*(a/2):=by
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  have:(0:ℝ)≤G.card:=by positivity
  linarith
 nlinarith
end Gamgee.S2D
end
section
open Finset
set_option linter.unusedSectionVars false
namespace Gamgee.S2D.GL
theorem xP (a:ZMod 2):a=0∨a=1:=by revert a;decide
theorem D1 (a:ZMod 2):a+a=0:=by revert a;decide
theorem Gc (p : Prop) [Decidable p] : 0 ≤ ind p := by
 unfold ind; split <;> norm_num
theorem bsW (p:Prop) [Decidable p]:ind p≤1:=by
 unfold ind;split<;>norm_num
theorem bsX (p:Prop) [Decidable p]:ind p*ind p=ind p:=by
 unfold ind;split<;>norm_num
theorem bsY {κ:Type*} (s:Finset κ) (v:κ→ZMod 2) (b:ZMod 2)
 (h:s.card<2*(s.filter fun J=>v J=b).card):majority s v=b:=by
 have ab:=Finset.card_filter_add_card_filter_not (s:=s) (fun J=>v J=1)
 have aa:s.filter (fun J=> ¬v J=1)=s.filter (fun J=>v J=0):=by
  refine Finset.filter_congr fun J _=>?_
  rcases xP (v J) with h|h<;>simp [h]
 rw [aa] at ab
 unfold majority
 rcases xP b with rfl|rfl
 ·rw [ite_eq_right];omega
 ·rw [ite_eq_left h]
@[simp] theorem V_ {l:ℕ} (J:Finset (Fin l)):
 J∈nonemptySubsets l↔J.Nonempty:=by
 simp [nonemptySubsets,Finset.ne_empty_iff_nonempty]
theorem bsT (l:ℕ):(nonemptySubsets l).card=2^l-1:=by
 simp [nonemptySubsets,Fintype.card_finset]
variable {Q:Type*} [AddCommGroup Q]
variable {I:Type*}
theorem ai7 {l:ℕ} (P:Q→ZMod 2) (χ:Q→+ZMod 2) (aa:I→Q)
 (s:Fin l→Q) (i:I) (J:Finset (Fin l)):
 vote P aa s (fun j=>χ (s j)) i J=χ (aa i)↔
  P (aa i+ ∑j∈J,s j)=χ (aa i+ ∑j∈J,s j):=by
 rw [map_add,map_sum]
 unfold vote
 generalize P (aa i+ ∑j∈J,s j)=a
 generalize∑j∈J,χ (s j)=b
 generalize χ (aa i)=c
 revert a b c;decide
noncomputable def mr [Fintype Q] [DecidableEq Q] (P:Q→ZMod 2) (χ:Q→+ZMod 2):
 ℝ:=
 (∑q,ind (P q=χ q))/Fintype.card Q
section
variable {G H:Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
 [DecidableEq H]
theorem ai4 (f:G→+H) (ah:Function.Surjective f) (h:H):
 (univ.filter fun g=>f g=h).card=(univ.filter fun g=>f g=0).card:=by
 obtain ⟨aa,rfl⟩:=ah h
 refine Finset.card_bij (fun g _=>g-aa) ?_ ?_ ?_
 ·intro g af
  simp only [mem_filter,mem_univ,true_and] at af⊢
  rw [map_sub,af,sub_self]
 ·intro a _ b _ ag
  simpa using ag
 ·intro b ab
  refine ⟨b+aa,?_,?_⟩
  ·simp only [mem_filter,mem_univ,true_and] at ab⊢
   rw [map_add,ab,zero_add]
  ·simp
theorem ai6 (f:G→+H) (aa:Function.Surjective f) (F:H→ℝ):
 (Fintype.card H:ℝ)* ∑g,F (f g)=Fintype.card G* ∑h,F h:=by
 set c:=(univ.filter fun g=>f g=0).card
 have ab: ∑g,F (f g)= ∑h,(c:ℝ)*F h:=by
  rw [←Finset.sum_fiberwise univ f (fun g=>F (f g))]
  refine Finset.sum_congr rfl fun h _=>?_
  rw [Finset.sum_congr rfl (g:=fun _=>F h) (fun g ag=>by rw [(mem_filter.1 ag).2])]
  rw [sum_const,nsmul_eq_mul,ai4 f aa h]
 have af:Fintype.card G=Fintype.card H*c:=by
  rw [←Finset.card_univ (α:=G),
   Finset.card_eq_sum_card_fiberwise (f:=f) (t:=univ) (fun _ _=>mem_univ _)]
  simp only [ai4 f aa,sum_const,card_univ,smul_eq_mul]
  rfl
 rw [ab,←Finset.mul_sum,af]
 push_cast
 ring
end
def zG {l:ℕ} (J:Finset (Fin l)):(Fin l→Q)→+Q where
 toFun s:= ∑j∈J,s j
 map_zero':=by simp
 map_add' a b:=by simp [Finset.sum_add_distrib]
theorem bsZ {l:ℕ} (J:Finset (Fin l)) (aa:J.Nonempty):
 Function.Surjective (zG (Q:=Q) J):=by
 obtain ⟨a,ab⟩:=aa
 intro v
 refine ⟨Pi.single a v,?_⟩
 simp [zG,Finset.sum_pi_single',ab]
theorem ai5 {l:ℕ} (J K:Finset (Fin l)) {a:Fin l}
 (ab:a∈J) (af:a∉K) (aa:K.Nonempty):
 Function.Surjective ((zG (Q:=Q) J).prod (zG K)):=by
 obtain ⟨b,ag⟩:=aa
 rintro ⟨v,w⟩
 refine ⟨Pi.single a (v-if b∈J then w else 0)+Pi.single b w,?_⟩
 ext<;>simp [zG,Finset.sum_add_distrib,Finset.sum_pi_single',ab,af,ag]
theorem bs0 {l : ℕ} (J K : Finset (Fin l)) (ah : J.Nonempty) (aj : K.Nonempty)
    (ai : J ≠ K) : Function.Surjective ((zG (Q := Q) J).prod (zG K)) := by
  by_cases ag : J ⊆ K
  · have ak : ∃ a ∈ K, a ∉ J := by
      by_contra h
      apply ai
      apply Finset.Subset.antisymm ag
      intro x al
      by_contra an
      exact h ⟨x, al, an⟩
    obtain ⟨a, ab, aa⟩ := ak
    intro p
    obtain ⟨s, af⟩ := ai5 (Q := Q) K J ab aa ah (p.2, p.1)
    refine ⟨s, Prod.ext ?_ ?_⟩
    · exact congrArg Prod.snd af
    · exact congrArg Prod.fst af
  · obtain ⟨a, aa, ab⟩ := Finset.not_subset.mp ag
    exact ai5 J K aa ab aj
section
variable [Fintype Q] [DecidableEq Q]
theorem bs1 {l:ℕ} (J:Finset (Fin l)) (aa:J.Nonempty) (p:Q) (F:Q→ℝ):
 (Fintype.card Q:ℝ)* ∑s:Fin l→Q,F (p+ ∑j∈J,s j)=
  Fintype.card (Fin l→Q)* ∑q,F q:=by
 have:=ai6 (zG (Q:=Q) J) (bsZ J aa) (fun q=>F (p+q))
 rw [show (∑q,F (p+q))= ∑q,F q from Equiv.sum_comp (Equiv.addLeft p) F] at this
 exact this
theorem bs2 {l:ℕ} (J K:Finset (Fin l)) (aa:J.Nonempty) (af:K.Nonempty)
 (ab:J≠K) (p:Q) (F G:Q→ℝ):
 ((Fintype.card Q:ℝ)*Fintype.card Q)*
  ∑s:Fin l→Q,F (p+ ∑j∈J,s j)*G (p+ ∑j∈K,s j)=
  Fintype.card (Fin l→Q)*((∑q,F q)* ∑q,G q):=by
 have:=ai6 ((zG (Q:=Q) J).prod (zG K)) (bs0 J K aa af ab)
  (fun x=>F (p+x.1)*G (p+x.2))
 rw [Fintype.card_prod,Fintype.sum_prod_type] at this
 simp only [AddMonoidHom.prod_apply] at this
 rw [←Finset.sum_mul_sum] at this
 rw [show (∑q,F (p+q))= ∑q,F q from Equiv.sum_comp (Equiv.addLeft p) F,
  show (∑q,G (p+q))= ∑q,G q from Equiv.sum_comp (Equiv.addLeft p) G] at this
 push_cast at this
 exact this
theorem bsU {l : ℕ} (P : Q → ZMod 2) (χ : Q →+ ZMod 2) (aa : I → Q) (i : I)
    (η : ℝ) (aN : 0 < η) (ay : 1 ≤ l) (h : 1 / 2 + η ≤ mr P χ) :
    4 * η ^ 2 * ((2 ^ l - 1 : ℕ) : ℝ) *
        ((univ.filter fun s : Fin l → Q =>
          ¬ (nonemptySubsets l).card < 2 * ((nonemptySubsets l).filter fun J =>
            vote P aa s (fun j => χ (s j)) i J = χ (aa i)).card).card : ℝ) ≤
      (Fintype.card (Fin l → Q) : ℝ) := by
  set S := nonemptySubsets l
  set N : ℝ := ((Fintype.card (Fin l → Q) : ℕ) : ℝ)
  set m : ℝ := ((Fintype.card Q : ℕ) : ℝ)
  set μ := mr P χ
  set F : Q → ℝ := fun q => ind (P q = χ q)
  set Z : Finset (Fin l) → (Fin l → Q) → ℝ := fun J s => F (aa i + ∑ j ∈ J, s j)
  have ai : 0 < m := by simp only [m]; exact_mod_cast Fintype.card_pos
  have aJ : 0 < N := by simp only [N]; exact_mod_cast Fintype.card_pos
  have al : S.card = 2 ^ l - 1 := bsT l
  have ar : (0 : ℝ) < S.card := by
    rw [al]
    have : 2 ≤ 2 ^ l := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) ay
    exact_mod_cast (by omega : 0 < 2 ^ l - 1)
  have an : ∑ q, F q = m * μ := by
    simp only [μ, mr, m, F]; field_simp
  have aj : ∀ J ∈ S, ∑ s, Z J s = N * μ := by
    intro J ab
    have := bs1 J ((V_ J).1 ab) (aa i) F
    rw [an] at this
    have : m * ∑ s, Z J s = m * (N * μ) := by rw [this]; ring
    exact mul_left_cancel₀ ai.ne' this
  have aA : ∀ J ∈ S, ∀ K ∈ S, J ≠ K → ∑ s, Z J s * Z K s = N * μ ^ 2 := by
    intro J ab K af ah
    have := bs2 J K ((V_ J).1 ab)
      ((V_ K).1 af) ah (aa i) F F
    rw [an] at this
    have : (m * m) * ∑ s, Z J s * Z K s = (m * m) * (N * μ ^ 2) := by rw [this]; ring
    exact mul_left_cancel₀ (mul_pos ai ai).ne' this
  have aF : ∀ J s, Z J s * Z J s = Z J s := fun J s => bsX _
  have aG : ∑ s, (∑ J ∈ S, (Z J s - μ)) ^ 2 = S.card * N * (μ - μ ^ 2) := by
    have aw : ∀ s, (∑ J ∈ S, (Z J s - μ)) ^ 2 =
        ∑ J ∈ S, ∑ K ∈ S, (Z J s - μ) * (Z K s - μ) := by
      intro s; rw [sq, Finset.sum_mul_sum]
    simp_rw [aw]
    rw [Finset.sum_comm]
    have ax : ∀ J ∈ S, ∑ s, ∑ K ∈ S, (Z J s - μ) * (Z K s - μ) = N * (μ - μ ^ 2) := by
      intro J ab
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase S _ ab]
      have aH : ∀ K ∈ S.erase J, ∑ s, (Z J s - μ) * (Z K s - μ) = 0 := by
        intro K af
        have ak := Finset.mem_of_mem_erase af
        have ah : J ≠ K := (Finset.ne_of_mem_erase af).symm
        have e : ∀ s, (Z J s - μ) * (Z K s - μ) = Z J s * Z K s - μ * Z J s - μ * Z K s + μ ^ 2 :=
          fun s => by ring
        simp_rw [e]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, aA J ab K ak ah, aj J ab, aj K ak]
        simp only [sum_const, card_univ, nsmul_eq_mul]
        simp only [N]; ring
      rw [Finset.sum_eq_zero aH, add_zero]
      have e : ∀ s, (Z J s - μ) * (Z J s - μ) = Z J s - 2 * μ * Z J s + μ ^ 2 := by
        intro s; have := aF J s; nlinarith
      simp_rw [e]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, aj J ab]
      simp only [sum_const, card_univ, nsmul_eq_mul]
      simp only [N]; ring
    rw [Finset.sum_congr rfl ax, sum_const, nsmul_eq_mul]
    ring
  set B := univ.filter fun s : Fin l → Q =>
    ¬ S.card < 2 * (S.filter fun J => vote P aa s (fun j => χ (s j)) i J = χ (aa i)).card
  have au : ∀ s ∈ B, (S.card * η) ^ 2 ≤ (∑ J ∈ S, (Z J s - μ)) ^ 2 := by
    intro s aD
    have aE := (mem_filter.1 aD).2
    have av : ∑ J ∈ S, Z J s =
        ((S.filter fun J => vote P aa s (fun j => χ (s j)) i J = χ (aa i)).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun J _ => ?_
      simp only [Z, F, ind]
      by_cases ag : vote P aa s (fun j => χ (s j)) i J = χ (aa i)
      · rw [ite_eq_left ag, ite_eq_left ((ai7 P χ aa s i J).1 ag)]
      · rw [ite_eq_right ag, ite_eq_right (fun ao => ag ((ai7 P χ aa s i J).2 ao))]
    have aL : 2 * (∑ J ∈ S, Z J s) ≤ S.card := by
      rw [av]; exact_mod_cast (not_lt.1 aE)
    have aK : ∑ J ∈ S, (Z J s - μ) ≤ - (S.card * η) := by
      rw [Finset.sum_sub_distrib, sum_const, nsmul_eq_mul]
      nlinarith
    have aI : 0 ≤ S.card * η := by positivity
    nlinarith
  have aM : (B.card : ℝ) * (S.card * η) ^ 2 ≤ S.card * N * (μ - μ ^ 2) := by
    rw [← aG]
    calc (B.card : ℝ) * (S.card * η) ^ 2 = ∑ s ∈ B, (S.card * η) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ B, (∑ J ∈ S, (Z J s - μ)) ^ 2 := Finset.sum_le_sum au
      _ ≤ ∑ s, (∑ J ∈ S, (Z J s - μ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have aB : μ - μ ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (μ - 1 / 2)]
  have aO : (B.card : ℝ) * (S.card * η) ^ 2 ≤ S.card * N * (1 / 4) := by
    have := mul_le_mul_of_nonneg_left aB (by positivity : (0 : ℝ) ≤ S.card * N)
    linarith
  have aq : ((2 ^ l - 1 : ℕ) : ℝ) = S.card := by rw [al]
  rw [aq]
  have : S.card * (4 * η ^ 2 * S.card * B.card) ≤ S.card * N := by nlinarith
  have := le_of_mul_le_mul_left this ar
  linarith
end
section
variable [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
theorem bsV {l:ℕ} (P:Q→ZMod 2) (χ:Q→+ZMod 2) (aa:I→Q) (η:ℝ)
 (aq:0<η) (ag:1≤l) (h:1/2+η≤ mr P χ):
 ((univ.filter fun s:Fin l→Q=>
  candidate P aa s (fun j=>χ (s j))≠fun i=>χ (aa i)).card:ℝ)/
  Fintype.card (Fin l→Q)≤
  Fintype.card I/(4*η^2*((2^l-1:ℕ):ℝ)):=by
 set S:=nonemptySubsets l
 set ab:I→Finset (Fin l→Q):=fun i=>univ.filter fun s:Fin l→Q=>
  ¬S.card<2*(S.filter fun J=>vote P aa s (fun j=>χ (s j)) i J=χ (aa i)).card
 have ao:(univ.filter fun s:Fin l→Q=>
  candidate P aa s (fun j=>χ (s j))≠fun i=>χ (aa i))⊆univ.biUnion ab:=by
  intro s al
  have an:=(mem_filter.1 al).2
  rw [mem_biUnion]
  by_contra ah
  push Not at ah
  apply an
  funext i
  have af:=ah i (mem_univ _)
  simp only [ab,mem_filter,mem_univ,true_and,not_not] at af
  exact bsY _ _ _ af
 have aj:=(Finset.card_le_card ao).trans (Finset.card_biUnion_le (s:=univ) (t:=ab))
 have ak:(0:ℝ)<4*η^2*((2^l-1:ℕ):ℝ):=by
  have:2≤2^l:=by
   calc 2=2^1:=by norm_num
    _≤2^l:=Nat.pow_le_pow_right (by norm_num) ag
  have:(0:ℝ)<((2^l-1:ℕ):ℝ):=by exact_mod_cast (by omega:0<2^l-1)
  positivity
 have ai:(0:ℝ)<Fintype.card (Fin l→Q):=by exact_mod_cast Fintype.card_pos
 rw [div_le_div_iff₀ ai ak]
 have au:(4*η^2*((2^l-1:ℕ):ℝ))* ∑i,((ab i).card:ℝ)≤
  Fintype.card I*Fintype.card (Fin l→Q):=by
  rw [Finset.mul_sum]
  calc∑i,(4*η^2*((2^l-1:ℕ):ℝ))*((ab i).card:ℝ)
   ≤ ∑_i:I,(Fintype.card (Fin l→Q):ℝ):=
    Finset.sum_le_sum fun i _=>bsU P χ aa i η aq ag h
   _=_:=by rw [sum_const,card_univ,nsmul_eq_mul]
 have ar:((univ.filter fun s:Fin l→Q=>
  candidate P aa s (fun j=>χ (s j))≠fun i=>χ (aa i)).card:ℝ)≤
  ∑i,((ab i).card:ℝ):=by exact_mod_cast aj
 nlinarith
end
section
variable {n:ℕ}
end
end Gamgee.S2D.GL
end
section
open Matrix Finset
open Gamgee.HQCRelation (wt WVec Secret)
open Gamgee.S2D.GL (ind xP D1)
set_option linter.unusedSectionVars false
namespace Gamgee.S2D
variable {n:ℕ}
def bitK {w:ℕ} (z:Secret (Fin n) w) (ρ σ:Vec n):ZMod 2:=z.1.1⬝ᵥ ρ+z.2.1⬝ᵥ σ
noncomputable def cX (b:Bool):ℝ:=if b then 1 else 0
noncomputable def wd (w:ℕ) (D:Mat n→Vec n→Bool):ℝ:=
 (∑M:Mat n,∑z:Secret (Fin n) w,cX (D M (pubRow z M)))/
  (Fintype.card (Mat n)*Fintype.card (Secret (Fin n) w))
noncomputable def wa (D:Mat n→Vec n→Bool):ℝ:=
 (∑M:Mat n,∑v:Vec n,cX (D M v))/(Fintype.card (Mat n)*Fintype.card (Vec n))
noncomputable def wc (w:ℕ) (D:Mat n→Vec n→Bool):ℝ:=
 (∑M:Mat n,∑z:Secret (Fin n) w,∑ρ:Vec n,∑σ:Vec n,∑t:Vec n,
  ind (predBit D M (pubRow z M) ρ σ t=bitK z ρ σ))/
  (Fintype.card (Mat n)*Fintype.card (Secret (Fin n) w)*Fintype.card (Vec n)^3)
theorem ajk:(1:ZMod 2)≠0:=by decide
theorem Wg {a:ZMod 2} (h:a≠0):a=1:=by
 rcases xP a with aa|ab
 ·exact absurd aa h
 ·exact ab
theorem btt (x b:ZMod 2): ¬x=b↔x=b+1:=by revert x b;decide
theorem ajj (v:Vec n):v+v=0:=by
 funext k;simp [D1]
theorem Wa:Fintype.card (Vec n)=2^n:=by simp
theorem aji (v:Vec n) (al:v≠0) (b:ZMod 2):
 2*(univ.filter fun r:Vec n=>v⬝ᵥ r=b).card=Fintype.card (Vec n):=by
 obtain ⟨j,ah⟩: ∃j,v j≠0:=by
  by_contra h
  push Not at h
  exact al (funext h)
 have ai:v j=1:=Wg ah
 set e:Vec n:=Pi.single j 1 with ag
 have ab: ∀r,v⬝ᵥ (r+e)=v⬝ᵥ r+1:=by
  intro r;simp [dotProduct_add,ag,ai]
 have ak:(univ.filter fun r:Vec n=>v⬝ᵥ r=b+1).card=
  (univ.filter fun r:Vec n=>v⬝ᵥ r=b).card:=by
  refine Finset.card_bij (fun r _=>r+e) ?_ ?_ ?_
  ·intro r aa
   simp only [mem_filter,mem_univ,true_and] at aa⊢
   rw [ab,aa,add_assoc,D1,add_zero]
  ·intro an _ ao _ h
   simpa using h
  ·intro r aa
   refine ⟨r+e,?_,?_⟩
   ·simp only [mem_filter,mem_univ,true_and] at aa⊢
    rw [ab,aa]
   ·rw [add_assoc,ajj,add_zero]
 have aj: ∀r:Vec n,(¬v⬝ᵥ r=b)↔v⬝ᵥ r=b+1:=fun r=>btt _ _
 have af:=Finset.card_filter_add_card_filter_not (s:=(univ:Finset (Vec n)))
  (fun r=>v⬝ᵥ r=b)
 simp only [aj] at af
 rw [ak,Finset.card_univ] at af
 omega
theorem aja {w:ℕ} (aa:1≤w) (y:WVec (Fin n) w):y.1≠0:=by
 intro h
 have:=y.2
 rw [h,Gamgee.HQCRelation.ahI] at this
 omega
theorem btq (a u ρ:Vec n):vecMulVec a u*ᵥ ρ=(u⬝ᵥ ρ)•a:=by
 funext k
 simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
 exact Finset.sum_congr rfl fun l _=>by ring
theorem bts (y a u:Vec n):y ᵥ*vecMulVec a u=(y⬝ᵥ a)•u:=by
 funext k
 simp only [vecMul,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
 exact Finset.sum_congr rfl fun l _=>by ring
theorem ajg (ρ σ u:Vec n) (M:Mat n) (h:u⬝ᵥ ρ=0):tM ρ σ u (tM ρ σ u M)=M:=by
 unfold tM
 rw [add_mulVec,btq,h,zero_smul,add_zero,add_assoc]
 ext i j
 simp [D1]
theorem ajh (ρ σ u:Vec n) (M:Mat n) (x y:Vec n):
 ts ρ u (x+y ᵥ*M)=x+y ᵥ*tM ρ σ u M+(x⬝ᵥ ρ+y⬝ᵥ σ)•u:=by
 unfold ts tM
 rw [vecMul_add,bts,add_dotProduct,dotProduct_add,dotProduct_mulVec]
 funext k
 simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
 generalize x⬝ᵥ ρ=a
 generalize y⬝ᵥ σ=b
 generalize (y ᵥ*M)⬝ᵥ ρ=c
 generalize x k=p
 generalize (y ᵥ*M) k=q
 generalize u k=r
 revert a b c p q r;decide
theorem Wf (ρ:Vec n):(supp ρ).Nonempty↔ρ≠0:=by
 constructor
 ·rintro ⟨j,aa⟩ h
  simp [supp,h] at aa
 ·intro h
  by_contra ab
  apply h
  funext j
  by_contra aa
  exact ab ⟨j,by simpa [supp] using aa⟩
theorem ajc (ρ t : Vec n) : perpU ρ t ⬝ᵥ ρ = 0 := by
  unfold perpU
  split_ifs with h
  · have aa : ρ ((supp ρ).min' h) = 1 :=
      Wg (mem_filter.1 ((supp ρ).min'_mem h)).2
    simp [add_dotProduct, aa, D1]
  · have : ρ = 0 := by
      by_contra ab; exact h ((Wf ρ).2 ab)
    subst this
    simp
theorem btl (ρ:Vec n) (aa:(supp ρ).Nonempty) (g:Vec n→ℝ):
 ∑t,g (perpU ρ t)=2* ∑v,(if v⬝ᵥ ρ=0 then g v else 0):=by
 set e:Vec n:=Pi.single ((supp ρ).min' aa) 1 with ab
 have ag:ρ ((supp ρ).min' aa)=1:=Wg (mem_filter.1 ((supp ρ).min'_mem aa)).2
 have af:e⬝ᵥ ρ=1:=by simp [ab,ag]
 have ah: ∀t,perpU ρ t=t+(t⬝ᵥ ρ)•e:=fun t=>by
  simp only [perpU,dite_eq_left aa,ab]
 have aj: ∀t,g (perpU ρ t)=
  (if t⬝ᵥ ρ=0 then g t else 0)+(if t⬝ᵥ ρ=0 then 0 else g (t+e)):=by
  intro t
  rw [ah]
  rcases xP (t⬝ᵥ ρ) with h|h<;>simp [h]
 rw [Finset.sum_congr rfl (fun t _=>aj t),Finset.sum_add_distrib]
 have ai: ∑t:Vec n,(if t⬝ᵥ ρ=0 then (0:ℝ) else g (t+e))=
  ∑t:Vec n,(if t⬝ᵥ ρ=0 then g t else 0):=by
  rw [←Equiv.sum_comp (Equiv.addRight e)]
  refine Finset.sum_congr rfl fun t _=>?_
  simp only [Equiv.coe_addRight,add_dotProduct,af,add_assoc,ajj,add_zero]
  rcases xP (t⬝ᵥ ρ) with h|h<;>simp [h,D1]
 rw [ai]
 ring
theorem aje (g : Vec n → ℝ) :
    ∑ ρ : Vec n, ∑ t : Vec n, g (perpU ρ t) =
      ((Fintype.card (Vec n) : ℝ) - 1) * ∑ v, g v + Fintype.card (Vec n) * g 0 := by
  set N : ℝ := ((Fintype.card (Vec n) : ℕ) : ℝ) with af
  have al : ∀ ρ : Vec n, ∑ t, g (perpU ρ t) =
      2 * ∑ v, (if v ⬝ᵥ ρ = 0 then g v else 0) - (if ρ = 0 then ∑ v, g v else 0) := by
    intro ρ
    by_cases aa : (supp ρ).Nonempty
    · rw [btl ρ aa g, ite_eq_right ((Wf ρ).1 aa), sub_zero]
    · have ag : ρ = 0 := by
        by_contra ak; exact aa ((Wf ρ).2 ak)
      subst ag
      simp only [perpU, dite_eq_right aa, dotProduct_zero, ite_true]
      ring
  rw [Finset.sum_congr rfl (fun ρ _ => al ρ), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have aj : ∀ v : Vec n, ∑ ρ : Vec n, (if v ⬝ᵥ ρ = 0 then g v else 0) =
      g v * ((univ.filter fun ρ : Vec n => v ⬝ᵥ ρ = 0).card : ℝ) := by
    intro v
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have ai : ∀ v : Vec n, 2 * ((univ.filter fun ρ : Vec n => v ⬝ᵥ ρ = 0).card : ℝ) =
      N + (if v = 0 then N else 0) := by
    intro v
    by_cases ab : v = 0
    · subst ab
      simp only [zero_dotProduct, filter_true, card_univ, ite_true, af]
      ring
    · rw [ite_eq_right ab, add_zero, af]
      exact_mod_cast aji v ab 0
  rw [Finset.sum_congr rfl (fun v _ => aj v), Finset.mul_sum]
  have ah : ∀ v : Vec n, 2 * (g v * ((univ.filter fun ρ : Vec n => v ⬝ᵥ ρ = 0).card : ℝ)) =
      N * g v + (if v = 0 then N * g v else 0) := by
    intro v
    rw [show 2 * (g v * ((univ.filter fun ρ : Vec n => v ⬝ᵥ ρ = 0).card : ℝ)) =
      g v * (2 * ((univ.filter fun ρ : Vec n => v ⬝ᵥ ρ = 0).card : ℝ)) by ring, ai v]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun v _ => ah v), Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring
section
variable {w:ℕ} (D:Mat n→Vec n→Bool)
theorem btj (z:Secret (Fin n) w) (ρ σ t:Vec n):
 ∑M:Mat n,ind (predBit D M (pubRow z M) ρ σ t=bitK z ρ σ)=
  if bitK z ρ σ=0 then∑M:Mat n,cX (D M (pubRow z M))
  else∑M:Mat n,(1-cX (D M (pubRow z M+perpU ρ t))):=by
 set u:=perpU ρ t with ah
 have ag:u⬝ᵥ ρ=0:=ajc ρ t
 set H:Mat n→ℝ:=fun af=>
  ind ((if D af (pubRow z af+bitK z ρ σ•u) then (0:ZMod 2) else 1)=bitK z ρ σ)
  with ab
 have hG: ∀M,ind (predBit D M (pubRow z M) ρ σ t=bitK z ρ σ)=H (tM ρ σ u M):=by
  intro M
  simp only [ab,predBit,←ah]
  rw [show ts ρ u (pubRow z M)=pubRow z (tM ρ σ u M)+bitK z ρ σ•u from
   ajh ρ σ u M z.1.1 z.2.1]
 rw [Finset.sum_congr rfl (fun M _=>hG M)]
 let e:Equiv.Perm (Mat n):=
  Function.Involutive.toPerm (tM ρ σ u) (fun M=>ajg ρ σ u M ag)
 rw [show (∑M,H (tM ρ σ u M))= ∑M,H M from Equiv.sum_comp e H]
 rcases xP (bitK z ρ σ) with aa|aa
 ·rw [ite_eq_left aa]
  refine Finset.sum_congr rfl fun M _=>?_
  simp only [ab,aa,zero_smul,add_zero]
  cases D M (pubRow z M)<;>simp [ind,cX]
 ·rw [ite_eq_right (by rw [aa];exact ajk)]
  refine Finset.sum_congr rfl fun M _=>?_
  simp only [ab,aa,one_smul]
  cases D M (pubRow z M+u)<;>simp [ind,cX]
theorem ajf (z:Secret (Fin n) w) (ah:z.2.1≠0) (ρ:Vec n) (A B:ℝ):
 ∑σ:Vec n,(if bitK z ρ σ=0 then A else B)=Fintype.card (Vec n)/2*(A+B):=by
 have ai:(2:ℝ)*((univ.filter fun σ:Vec n=>bitK z ρ σ=0).card:ℝ)=
  Fintype.card (Vec n):=by
  have:=aji z.2.1 ah (z.1.1⬝ᵥ ρ)
  have af:(univ.filter fun σ:Vec n=>bitK z ρ σ=0)=
   univ.filter fun σ:Vec n=>z.2.1⬝ᵥ σ=z.1.1⬝ᵥ ρ:=by
   refine Finset.filter_congr fun σ _=>?_
   unfold bitK
   generalize z.1.1⬝ᵥ ρ=p
   generalize z.2.1⬝ᵥ σ=q
   revert p q;decide
  rw [af];exact_mod_cast this
 have ag:=Finset.card_filter_add_card_filter_not (s:=(univ:Finset (Vec n)))
  (fun σ=>bitK z ρ σ=0)
 have aj:((univ.filter fun σ:Vec n=>bitK z ρ σ=0).card:ℝ)+
  ((univ.filter fun σ:Vec n=> ¬bitK z ρ σ=0).card:ℝ)=Fintype.card (Vec n):=by
  exact_mod_cast (by rw [ag,card_univ])
 rw [Finset.sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
 have aa:((univ.filter fun σ:Vec n=>bitK z ρ σ=0).card:ℝ)=
  Fintype.card (Vec n)/2:=by linarith
 have ab:((univ.filter fun σ:Vec n=> ¬bitK z ρ σ=0).card:ℝ)=
  Fintype.card (Vec n)/2:=by linarith
 rw [aa,ab]
 ring
theorem btk (z:Secret (Fin n) w):
 ∑v:Vec n,∑M:Mat n,cX (D M (pubRow z M+v))=
  ∑M:Mat n,∑v:Vec n,cX (D M v):=by
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun M _=>?_
 exact Equiv.sum_comp (Equiv.addLeft (pubRow z M)) (fun v=>cX (D M v))
theorem We (aA:1≤w) (aB:w≤n):
 wc w D-1/2=(1-p0 n)/2*(wd w D-wa D):=by
 have:Nonempty (WVec (Fin n) w):=Gamgee.HQCRelation.wvec_nonempty (by simpa using aB)
 set N:ℝ:=((Fintype.card (Vec n):ℕ):ℝ) with ab
 set aa:ℝ:=((Fintype.card (Mat n):ℕ):ℝ) with aj
 set af:ℝ:=((Fintype.card (Secret (Fin n) w):ℕ):ℝ) with ag
 set B:Secret (Fin n) w→Vec n→ℝ:=fun z v=> ∑M:Mat n,cX (D M (pubRow z M+v))
  with ai
 set A:Secret (Fin n) w→ℝ:=fun z=> ∑M:Mat n,cX (D M (pubRow z M)) with ah
 set ak:= ∑M:Mat n,∑z:Secret (Fin n) w,cX (D M (pubRow z M)) with al
 set an:= ∑M:Mat n,∑v:Vec n,cX (D M v) with aq
 have aD:0<N:=by simp only [ab];exact_mod_cast Fintype.card_pos
 have aE:0<aa:=by simp only [aj];exact_mod_cast Fintype.card_pos
 have aF:0<af:=by simp only [ag];exact_mod_cast Fintype.card_pos
 have ar: ∀(z:Secret (Fin n) w) (ρ t:Vec n),
  ∑σ:Vec n,∑M:Mat n,ind (predBit D M (pubRow z M) ρ σ t=bitK z ρ σ)=
   N/2*(A z+aa-B z (perpU ρ t)):=by
  intro z ρ t
  rw [Finset.sum_congr rfl (fun σ _=>btj D z ρ σ t),
   ajf z (aja aA z.2) ρ]
  simp only [ah,ai,Finset.sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,aj]
  ring
 have ax:(∑M:Mat n,∑z:Secret (Fin n) w,∑ρ:Vec n,∑σ:Vec n,∑t:Vec n,
  ind (predBit D M (pubRow z M) ρ σ t=bitK z ρ σ))=
  ∑z:Secret (Fin n) w,∑ρ:Vec n,∑t:Vec n,∑σ:Vec n,∑M:Mat n,
   ind (predBit D M (pubRow z M) ρ σ t=bitK z ρ σ):=by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _=>?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _=>?_
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun σ _=>Finset.sum_comm)]
  rw [Finset.sum_comm]
 have au: ∀z:Secret (Fin n) w,∑ρ:Vec n,∑t:Vec n,B z (perpU ρ t)=
  (N-1)* ∑v,B z v+N*A z:=by
  intro z
  rw [aje (B z)]
  simp only [ai,ah,add_zero,ab]
 have ao: ∑z:Secret (Fin n) w,∑v:Vec n,B z v=af*an:=by
  simp only [ai]
  rw [Finset.sum_congr rfl (fun z _=>btk D z),sum_const,card_univ,
   nsmul_eq_mul,ag]
 have aw: ∑z:Secret (Fin n) w,A z=ak:=by
  simp only [ah,al];rw [Finset.sum_comm]
 have ay:(∑M:Mat n,∑z:Secret (Fin n) w,∑ρ:Vec n,∑σ:Vec n,∑t:Vec n,
  ind (predBit D M (pubRow z M) ρ σ t=bitK z ρ σ))=
  N/2*(N^2*ak+N^2*af*aa-(N-1)*(af*an)-N*ak):=by
  rw [ax]
  simp_rw [ar]
  have: ∀z:Secret (Fin n) w,∑ρ:Vec n,∑t:Vec n,N/2*(A z+aa-B z (perpU ρ t))=
   N/2*(N^2*(A z+aa)-((N-1)* ∑v,B z v+N*A z)):=by
   intro z
   rw [←au z]
   simp only [←Finset.mul_sum,Finset.sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,ab]
   ring
  rw [Finset.sum_congr rfl (fun z _=>this z),←Finset.mul_sum]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,mul_add,
   sum_const,card_univ,nsmul_eq_mul]
  rw [ao,aw,←ag]
  ring
 have av:p0 n=1/N:=by
  simp only [p0,ab,Wa];push_cast;ring
 unfold wc wd wa
 rw [ay,av]
 simp only [←ab,←aj,←ag,←al,←aq]
 field_simp
 ring
end
end Gamgee.S2D
end
section
open Matrix Finset
open Gamgee.HQCRelation (wt WVec Secret Cand IsSolution)
open Gamgee.S2D.GL (ind)
set_option linter.unusedSectionVars false
namespace Gamgee.S2D
variable {n c:ℕ}
noncomputable def realPc (w:ℕ) (D:Dist n c):ℝ:=
 (∑ω:Coin c,wd w (D ω))/Fintype.card (Coin c)
noncomputable def idealPc (D:Dist n c):ℝ:=
 (∑ω:Coin c,wa (D ω))/Fintype.card (Coin c)
def wM {w:ℕ} (z:Secret (Fin n) w):Query n c→+ZMod 2 where
 toFun q:=z.1.1⬝ᵥ q.1+z.2.1⬝ᵥ q.2.1
 map_zero':=by simp
 map_add' a b:=by
  simp only [Prod.fst_add,Prod.snd_add,dotProduct_add]
  ring
theorem bs8 {w:ℕ} (z:Secret (Fin n) w) (q:Query n c):
 wM z q=z.1.1⬝ᵥ q.1+z.2.1⬝ᵥ q.2.1:=rfl
def ai8:Prop:=
 ∀(n w:ℕ),1≤w→w≤n→ ∀D:Mat n→Vec n→Bool,
  wc w D-1/2=(1-p0 n)/2*(wd w D-wa D)
def ai9:Prop:=
 ∀(Q I:Type) [AddCommGroup Q] [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
  (l:ℕ) (P:Q→ZMod 2) (χ:Q→+ZMod 2) (aa:I→Q) (η:ℝ),
  0<η→1≤l→1/2+η≤GL.mr P χ→
  ((univ.filter fun s:Fin l→Q=>
   GL.candidate P aa s (fun j=>χ (s j))≠fun i=>χ (aa i)).card:ℝ)/
   Fintype.card (Fin l→Q)≤
   Fintype.card I/(4*η^2*((2^l-1:ℕ):ℝ))
def aiZ:Prop:=
 ∀(n w c:ℕ) (D:Dist n c),
  (∑M:Mat n,∑z:Secret (Fin n) w,GL.mr (predQ D M (pubRow z M)) (wM z))/
   (Fintype.card (Mat n)*Fintype.card (Secret (Fin n) w))=
   (∑ω:Coin c,wc w (D ω))/Fintype.card (Coin c)
def ai0:Prop:=
 ∀(T:Type) [Fintype T] (α:T→ℝ) (a:ℝ),0≤a→(∀t,α t≤1/2)→
  a*Fintype.card T≤ ∑t,α t→
  a*Fintype.card T≤((univ.filter fun t=>a/2≤α t).card:ℝ)
def ai1:Prop:=
 ∀(n w c:ℕ) (z:Secret (Fin n) w),
  toCand (fun i=>wM (c:=c) z (probeK i))=(z.1.1,z.2.1)
def ai2:Prop:=
 ∀(n w c l:ℕ) (D:Dist n c) (M:Mat n) (z:Secret (Fin n) w) (s:Fin l→Query n c),
  (∃g,toCand (GL.candidate (predQ D M (pubRow z M)) probeK s g)=(z.1.1,z.2.1))→
  IsSolution w M (pubRow z M) (Dec D w l M (pubRow z M) s)
def ai3:Prop:=
 ∀(Q:Type) [AddCommGroup Q] [Fintype Q] [DecidableEq Q] (P:Q→ZMod 2) (χ:Q→+ZMod 2),
  GL.mr P χ≤1
def Ov (n w c l:ℕ) (D:Dist n c):Prop:=
 (1-p0 n)/2*(realPc w D-idealPc D)*
  (1-(2*n:ℝ)/(((1-p0 n)/2*(realPc w D-idealPc D))^2*
   ((2^l-1:ℕ):ℝ)))≤decWin w D l
theorem bs9 {w l:ℕ} (D D':Dist n c) (M:Mat n) (S:Vec n) (s:Fin l→Query n c)
 (h: ∀k:CallIdx n l,
  D (callInput M S s k).1 (callInput M S s k).2.1 (callInput M S s k).2.2=
   D' (callInput M S s k).1 (callInput M S s k).2.1 (callInput M S s k).2.2):
 Dec D w l M S s=Dec D' w l M S s:=by
 unfold Dec
 congr 1
 funext g
 congr 1
 funext i
 unfold GL.candidate GL.majority
 have ab: ∀J∈GL.nonemptySubsets l,
  GL.vote (predQ D M S) probeK s g i J=GL.vote (predQ D' M S) probeK s g i J:=by
  intro J aa
  have:=h (i,⟨J,aa⟩)
  simp only [GL.vote,predQ,predBit,callInput] at this⊢
  rw [this]
 rw [Finset.filter_congr (fun J aa=>by rw [ab J aa])]
theorem btc (av:ai8) (ax:ai9)
 (ay:aiZ) (aA:ai0) (aB:ai1)
 (aD:ai2) (aE:ai3)
 (n w c l:ℕ) (ar:1≤w) (ai:w≤n) (aP:1≤l) (D:Dist n c)
 (bc:0<realPc w D-idealPc D):Ov n w c l D:=by
 have:Nonempty (WVec (Fin n) w):=
  Gamgee.HQCRelation.wvec_nonempty (by simpa using ai)
 unfold Ov
 set au:=realPc w D-idealPc D with aN
 set a:=(1-p0 n)/2*au with aI
 have bf:1≤n:=le_trans ar ai
 have bg:p0 n<1:=by
  unfold p0
  rw [div_lt_one (by positivity)]
  exact one_lt_pow₀ (by norm_num) (by omega)
 have aq:0<a:=by
  have:0<(1-p0 n)/2:=by linarith
  positivity
 have bb:(0:ℝ)<Fintype.card (Coin c):=by exact_mod_cast Fintype.card_pos
 have aw: ∀ω,wc w (D ω)=1/2+(1-p0 n)/2*(wd w (D ω)-wa (D ω)):=
  fun ω=>by have:=av n w ar ai (D ω);linarith
 have aT:(∑ω:Coin c,wc w (D ω))/Fintype.card (Coin c)=1/2+a:=by
  rw [Finset.sum_congr rfl (fun ω _=>aw ω),Finset.sum_add_distrib,Finset.sum_const,
   Finset.card_univ,←Finset.mul_sum,Finset.sum_sub_distrib]
  simp only [aI,aN,realPc,idealPc,nsmul_eq_mul]
  field_simp
 set α:Mat n×Secret (Fin n) w→ℝ:=
  fun I=>GL.mr (predQ D I.1 (pubRow I.2 I.1)) (wM I.2)-1/2 with aj
 have aX: ∀I,α I≤1/2:=fun I=>by
  have:=aE (Query n c) (predQ D I.1 (pubRow I.2 I.1)) (wM I.2)
  simp only [aj];linarith
 have a_:(0:ℝ)<Fintype.card (Mat n):=by exact_mod_cast Fintype.card_pos
 have ba:(0:ℝ)<Fintype.card (Secret (Fin n) w):=by exact_mod_cast Fintype.card_pos
 have aV: ∑I,α I=Fintype.card (Mat n×Secret (Fin n) w)*a:=by
  have ab:=ay n w c D
  rw [aT,div_eq_iff (by positivity)] at ab
  simp only [aj]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
   Fintype.sum_prod_type,Fintype.card_prod]
  rw [ab]
  push_cast
  ring
 have aO:=aA _ α a aq.le aX (by rw [aV,mul_comm])
 set F:=(2*n:ℝ)/(a^2*((2^l-1:ℕ):ℝ)) with aF
 set N:ℝ:=((Fintype.card (Fin l→Query n c):ℕ):ℝ) with an
 have aG:0<N:=by simp only [an];exact_mod_cast Fintype.card_pos
 set W:Mat n×Secret (Fin n) w→ℝ:=fun I=> ∑s:Fin l→Query n c,
  ind (IsSolution w I.1 (pubRow I.2 I.1) (Dec D w l I.1 (pubRow I.2 I.1) s)) with aH
 have ao: ∀I,0≤W I:=fun I=>Finset.sum_nonneg fun s _=>GL.Gc _
 have aR: ∀I:Mat n×Secret (Fin n) w,a/2≤α I→(1-F)*N≤W I:=by
  intro I ah
  obtain ⟨M,z⟩:=I
  have aJ:1/2+a/2≤GL.mr (predQ D M (pubRow z M)) (wM z):=by
   simp only [aj] at ah;linarith
  have ag:=ax (Query n c) (Fin n⊕Fin n) l (predQ D M (pubRow z M)) (wM z) probeK
   (a/2) (by positivity) aP aJ
  have aM:(Fintype.card (Fin n⊕Fin n):ℝ)=2*n:=by
   simp [Fintype.card_sum];ring
  rw [aM,show 4*(a/2)^2=a^2 by ring,←aF] at ag
  set aa:(Fin l→Query n c)→Prop:=fun s=>
   GL.candidate (predQ D M (pubRow z M)) probeK s (fun j=>wM z (s j))≠
    fun i=>wM z (probeK i) with aK
  have aZ:((univ.filter aa).card:ℝ)≤F*N:=by
   rw [div_le_iff₀ aG] at ag;exact ag
  have aW: ∀s,¬aa s→
   ind (IsSolution w M (pubRow z M) (Dec D w l M (pubRow z M) s))=1:=by
   intro s af
   simp only [aK,not_not] at af
   have:=aD n w c l D M z s ⟨fun j=>wM z (s j),by rw [af];exact aB n w c z⟩
   simp [ind,this]
  have aU:=Finset.card_filter_add_card_filter_not
   (s:=(univ:Finset (Fin l→Query n c))) aa
  have bd:((univ.filter fun s=> ¬aa s).card:ℝ)≤W (M,z):=by
   simp only [aH]
   rw [Finset.card_filter]
   push_cast
   refine Finset.sum_le_sum fun s _=>?_
   by_cases af:aa s
   ·rw [ite_eq_right (not_not.2 af)];exact GL.Gc _
   ·rw [ite_eq_left af,aW s af]
  have:((univ.filter aa).card:ℝ)+((univ.filter fun s=> ¬aa s).card:ℝ)=N:=by
   simp only [an];exact_mod_cast (by rw [aU,card_univ])
  nlinarith
 have aQ: ∑M:Mat n,∑z:Secret (Fin n) w,∑s:Fin l→Query n c,
  ind (IsSolution w M (pubRow z M) (Dec D w l M (pubRow z M) s))= ∑I,W I:=by
  rw [Fintype.sum_prod_type]
 have aL:(Fintype.card (Mat n×Secret (Fin n) w):ℝ)=
  Fintype.card (Mat n)*Fintype.card (Secret (Fin n) w):=by
  rw [Fintype.card_prod];push_cast;ring
 unfold decWin
 rw [aQ]
 rw [le_div_iff₀ (by positivity)]
 by_cases al:1-F<0
 ·have ab:a*(1-F)<0:=mul_neg_of_pos_of_neg aq al
  have ak:0≤ ∑I,W I:=Finset.sum_nonneg fun I _=>ao I
  have aY:a*(1-F)*(Fintype.card (Mat n)*Fintype.card (Secret (Fin n) w)*N)≤0:=
   mul_nonpos_of_nonpos_of_nonneg ab.le (by positivity)
  linarith
 ·push Not at al
  set G:=univ.filter fun I:Mat n×Secret (Fin n) w=>a/2≤α I
  have ab: ∑I∈G,(1-F)*N≤ ∑I,W I:=
   (Finset.sum_le_sum fun I ah=>aR I (mem_filter.1 ah).2).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun I _ _=>ao I))
  rw [Finset.sum_const,nsmul_eq_mul] at ab
  have ak:a*Fintype.card (Mat n×Secret (Fin n) w)*((1-F)*N)≤
   (G.card:ℝ)*((1-F)*N):=
   mul_le_mul_of_nonneg_right aO (by positivity)
  rw [aL] at ak
  nlinarith
theorem btg:ai8:=
 fun _ _ aa ab D=>We D aa ab
theorem ajb:ai9:=by
 intro Q I _ _ _ _ _ l P χ af η ab aa h
 exact GL.bsV P χ af η ab aa h
theorem c2:ai0:=by
 intro T _ α a aa af ab
 exact ai_ α a aa af ab
theorem bs4:ai1:=by
 intro n w c z
 ext i<;>simp [toCand,bs8,probeK]
theorem c4:ai2:=by
 intro n w c l D M z s ⟨g,ab⟩
 have af:IsSolution w M (pubRow z M)
  (toCand (GL.candidate (predQ D M (pubRow z M)) probeK s g)):=by
  rw [ab];exact ⟨z.1.2,z.2.2,rfl⟩
 have aa: ∃g,IsSolution w M (pubRow z M)
  (toCand (GL.candidate (predQ D M (pubRow z M)) probeK s g)):=⟨g,af⟩
 unfold Dec pickSolution
 rw [dite_eq_left aa]
 exact aa.choose_spec
theorem c5:ai3:=by
 intro Q _ _ _ P χ
 unfold GL.mr
 rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
 calc∑q,ind (P q=χ q)≤ ∑_q:Q,(1:ℝ):=Finset.sum_le_sum fun q _=>GL.bsW _
  _=Fintype.card Q:=by simp
theorem c1 : aiZ := by
  intro n w c D
  set N : ℝ := ((Fintype.card (Vec n) : ℕ) : ℝ) with ah
  set aa : ℝ := ((Fintype.card (Coin c) : ℕ) : ℝ) with ai
  set ag : ℝ := ((Fintype.card (Mat n) : ℕ) : ℝ) with ak
  set ab : ℝ := ((Fintype.card (Secret (Fin n) w) : ℕ) : ℝ) with aj
  set f : Coin c → Mat n → Secret (Fin n) w → Vec n → Vec n → Vec n → ℝ :=
    fun ω M z ρ σ t => ind (predBit (D ω) M (pubRow z M) ρ σ t = bitK z ρ σ) with ar
  have hq : ∀ (M : Mat n) (z : Secret (Fin n) w),
      ∑ q : Query n c, ind (predQ D M (pubRow z M) q = wM z q) =
        ∑ ω : Coin c, ∑ ρ : Vec n, ∑ σ : Vec n, ∑ t : Vec n, f ω M z ρ σ t := by
    intro M z
    simp only [Fintype.sum_prod_type]
    calc (∑ ρ : Vec n, ∑ σ : Vec n, ∑ t : Vec n, ∑ ω : Coin c,
            ind (predQ D M (pubRow z M) (ρ, σ, t, ω) = wM z (ρ, σ, t, ω)))
        = ∑ ρ : Vec n, ∑ σ : Vec n, ∑ ω : Coin c, ∑ t : Vec n, f ω M z ρ σ t := by
          refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
          exact Finset.sum_comm
      _ = ∑ ρ : Vec n, ∑ ω : Coin c, ∑ σ : Vec n, ∑ t : Vec n, f ω M z ρ σ t := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  have al : ((Fintype.card (Query n c) : ℕ) : ℝ) = N * N * N * aa := by
    simp only [Fintype.card_prod, ah, ai]; push_cast; ring
  have an : ∑ M : Mat n, ∑ z : Secret (Fin n) w,
      GL.mr (predQ D M (pubRow z M)) (wM z) =
      (∑ ω : Coin c, ∑ M : Mat n, ∑ z : Secret (Fin n) w, ∑ ρ : Vec n, ∑ σ : Vec n,
        ∑ t : Vec n, f ω M z ρ σ t) / (N * N * N * aa) := by
    unfold GL.mr
    simp only [hq, al, ← Finset.sum_div]
    congr 1
    calc (∑ M : Mat n, ∑ z : Secret (Fin n) w, ∑ ω : Coin c, ∑ ρ : Vec n, ∑ σ : Vec n,
            ∑ t : Vec n, f ω M z ρ σ t)
        = ∑ M : Mat n, ∑ ω : Coin c, ∑ z : Secret (Fin n) w, ∑ ρ : Vec n, ∑ σ : Vec n,
            ∑ t : Vec n, f ω M z ρ σ t :=
          Finset.sum_congr rfl fun M _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have ao : ∑ ω : Coin c, wc w (D ω) =
      (∑ ω : Coin c, ∑ M : Mat n, ∑ z : Secret (Fin n) w, ∑ ρ : Vec n, ∑ σ : Vec n,
        ∑ t : Vec n, f ω M z ρ σ t) / (ag * ab * N ^ 3) := by
    unfold wc
    rw [Finset.sum_div]
  rw [an, ao]
  have : 0 < N := by simp only [ah]; exact_mod_cast Fintype.card_pos
  have : 0 < aa := by simp only [ai]; exact_mod_cast Fintype.card_pos
  have : 0 < ag := by simp only [ak]; exact_mod_cast Fintype.card_pos
  by_cases af : ab = 0
  · have aq : IsEmpty (Secret (Fin n) w) :=
      Fintype.card_eq_zero_iff.1 (by simp only [aj] at af; exact_mod_cast af)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, zero_div]
  have : 0 < ab := lt_of_le_of_ne (by simp only [aj]; positivity) (Ne.symm af)
  field_simp
theorem bta (n w c l:ℕ) (af:1≤w) (ag:w≤n) (ab:1≤l) (D:Dist n c)
 (aa:0<realPc w D-idealPc D):Ov n w c l D:=
 btc btg ajb c1 c2 bs4 c4 c5 n w c l af ag ab D aa
theorem btd (n w c l : ℕ) (aa : 1 ≤ w) (ab : w ≤ n) (ah : 1 ≤ l)
    (D : Dist n c) (ag : 0 < realPc w D - idealPc D)
    (ao : (4 * n : ℝ) ≤ ((1 - p0 n) / 2 * (realPc w D - idealPc D)) ^ 2 *
      ((2 ^ l - 1 : ℕ) : ℝ)) :
    (1 - p0 n) * (realPc w D - idealPc D) / 4 ≤ decWin w D l := by
  have h := bta n w c l aa ab ah D ag
  unfold Ov at h
  set a := (1 - p0 n) / 2 * (realPc w D - idealPc D) with af
  set m : ℝ := ((2 ^ l - 1 : ℕ) : ℝ)
  have ai : 1 ≤ n := le_trans aa ab
  have an : p0 n < 1 := by
    unfold p0
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by omega)
  have al : 0 < a := by
    have : 0 < (1 - p0 n) / 2 := by linarith
    positivity
  have aj : 0 < a ^ 2 * m := by
    have : (0 : ℝ) < 4 * n := by have : (1 : ℝ) ≤ n := by exact_mod_cast ai
                                 linarith
    linarith
  have ak : (2 * n : ℝ) / (a ^ 2 * m) ≤ 1 / 2 := by
    rw [div_le_iff₀ aj]; linarith
  have : a / 2 ≤ a * (1 - (2 * n : ℝ) / (a ^ 2 * m)) := by nlinarith
  have e : (1 - p0 n) * (realPc w D - idealPc D) / 4 = a / 2 := by rw [af]; ring
  linarith
end Gamgee.S2D
end
section
open Matrix Finset
open Gamgee.HQCRelation (wt WVec Secret)
open Gamgee.S2D.GL (ind xP D1)
set_option linter.unusedSectionVars false
namespace Gamgee.S2D
variable {n a:ℕ}
noncomputable def u7 (w : ℕ) (D : Mat n → MatS n a → Vec n → Col a → Bool) : ℝ :=
 (∑ M : Mat n, ∑ S : MatS n a, ∑ z : Secret (Fin n) w, cX (D M S (pubU z M) (pubG z S))) /
  (Fintype.card (Mat n) * Fintype.card (MatS n a) * Fintype.card (Secret (Fin n) w))
noncomputable def wN (w : ℕ) (D : Mat n → MatS n a → Vec n → Col a → Bool) : ℝ :=
 (∑ M : Mat n, ∑ S : MatS n a, ∑ z : Secret (Fin n) w, ∑ g : Col a, cX (D M S (pubU z M) g)) /
  (Fintype.card (Mat n) * Fintype.card (MatS n a) * Fintype.card (Secret (Fin n) w) *
   Fintype.card (Col a))
noncomputable def mv (D : Mat n → MatS n a → Vec n → Col a → Bool) : ℝ :=
 (∑ M : Mat n, ∑ S : MatS n a, ∑ v : Vec n, ∑ g : Col a, cX (D M S v g)) /
  (Fintype.card (Mat n) * Fintype.card (MatS n a) * Fintype.card (Vec n) *
   Fintype.card (Col a))
noncomputable def wO (w : ℕ) (D : Mat n → MatS n a → Vec n → Col a → Bool) : ℝ :=
 (∑ M : Mat n, ∑ S : MatS n a, ∑ z : Secret (Fin n) w, ∑ ρ : Vec n, ∑ σ : Vec n, ∑ t : Vec n,
  ∑ aa : Col a, ind (predC D M S (pubU z M) (pubG z S) ρ σ t aa = bitK z ρ σ)) /
  (Fintype.card (Mat n) * Fintype.card (MatS n a) * Fintype.card (Secret (Fin n) w) *
   Fintype.card (Vec n) ^ 3 * Fintype.card (Col a))
theorem bto (ρ σ u:Vec n) (M:Mat n) (h:u⬝ᵥ ρ=0):
 tMC ρ σ u (tMC ρ σ u M)=M:=by
 unfold tMC
 rw [transpose_transpose,ajg ρ σ u _ h,transpose_transpose]
theorem btp {w : ℕ} (ρ σ u : Vec n) (M : Mat n) (z : Secret (Fin n) w) :
 ts ρ u (pubU z M) = pubU z (tMC ρ σ u M) + bitK z ρ σ • u := by
 unfold pubU tMC
 rw [transpose_transpose]
 exact ajh ρ σ u Mᵀ z.1.1 z.2.1
theorem btr (aa:Col a) (c r:Vec n):
 vecMulVec aa c*ᵥ r=(c⬝ᵥ r)•aa:=by
 funext k
 simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
 exact Finset.sum_congr rfl fun l _=>by ring
theorem btn {w:ℕ} (ρ σ:Vec n) (aa:Col a) (M:Mat n) (S:MatS n a)
 (z:Secret (Fin n) w):
 tG ρ aa (pubU z M) (pubG z S)=pubG z (tS ρ σ aa M S)+bitK z ρ σ•aa:=by
 have ab:(z.2.1 ᵥ*Mᵀ)⬝ᵥ ρ=(ρ ᵥ*M)⬝ᵥ z.2.1:=by
  rw [←dotProduct_mulVec,mulVec_transpose,dotProduct_comm]
 unfold tG pubU pubG tS bitK
 rw [add_mulVec,btr,add_dotProduct,add_dotProduct,ab,
  dotProduct_comm σ z.2.1]
 funext k
 simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
 generalize z.1.1⬝ᵥ ρ=p
 generalize z.2.1⬝ᵥ σ=q
 generalize (ρ ᵥ*M)⬝ᵥ z.2.1=s
 generalize (S*ᵥ z.2.1) k=g
 generalize aa k=v
 revert p q s g v;decide
section
variable {w : ℕ} (D : Mat n → MatS n a → Vec n → Col a → Bool)
theorem bti (z:Secret (Fin n) w) (ρ σ t:Vec n) (ab:Col a):
 ∑M:Mat n,∑S:MatS n a,
  ind (predC D M S (pubU z M) (pubG z S) ρ σ t ab=bitK z ρ σ)=
  ∑M:Mat n,∑S:MatS n a,
   ind ((if D M S (pubU z M+bitK z ρ σ•perpU ρ t) (pubG z S+bitK z ρ σ•ab)
    then (0:ZMod 2) else 1)=bitK z ρ σ):=by
 set aa:=perpU ρ t with aj
 have ai:aa⬝ᵥ ρ=0:=ajc ρ t
 set H:Mat n→MatS n a→ℝ:=fun M S=>
  ind ((if D M S (pubU z M+bitK z ρ σ•aa) (pubG z S+bitK z ρ σ•ab)
   then (0:ZMod 2) else 1)=bitK z ρ σ) with ag
 have hG: ∀M S,ind (predC D M S (pubU z M) (pubG z S) ρ σ t ab=bitK z ρ σ)=
  H (tMC ρ σ aa M) (tS ρ σ ab M S):=by
  intro M S
  simp only [ag,predC,←aj]
  rw [btp ρ σ aa M z,btn ρ σ ab M S z]
 rw [Finset.sum_congr rfl (fun M _=>Finset.sum_congr rfl (fun S _=>hG M S))]
 have ah: ∀M:Mat n,∑S:MatS n a,H (tMC ρ σ aa M) (tS ρ σ ab M S)=
  ∑S:MatS n a,H (tMC ρ σ aa M) S:=fun M=>
  Equiv.sum_comp (Equiv.addRight (vecMulVec ab (σ+ρ ᵥ*M))) (H (tMC ρ σ aa M))
 rw [Finset.sum_congr rfl (fun M _=>ah M)]
 let e:Equiv.Perm (Mat n):=
  Function.Involutive.toPerm (tMC ρ σ aa) (fun M=>bto ρ σ aa M ai)
 exact Equiv.sum_comp e (fun af=> ∑S:MatS n a,H af S)
theorem btm (z:Secret (Fin n) w) (ρ σ t:Vec n):
 ∑aa:Col a,∑M:Mat n,∑S:MatS n a,
  ind (predC D M S (pubU z M) (pubG z S) ρ σ t aa=bitK z ρ σ)=
  if bitK z ρ σ=0 then
   (Fintype.card (Col a):ℝ)* ∑M:Mat n,∑S:MatS n a,cX (D M S (pubU z M) (pubG z S))
  else (Fintype.card (Col a):ℝ)*Fintype.card (Mat n)*Fintype.card (MatS n a)-
   ∑M:Mat n,∑S:MatS n a,∑g:Col a,cX (D M S (pubU z M+perpU ρ t) g):=by
 rw [Finset.sum_congr rfl (fun aa _=>bti D z ρ σ t aa)]
 rcases xP (bitK z ρ σ) with ab|ab
 ·rw [ite_eq_left ab]
  have: ∀(aa:Col a) (M:Mat n) (S:MatS n a),
   ind ((if D M S (pubU z M+bitK z ρ σ•perpU ρ t) (pubG z S+bitK z ρ σ•aa)
    then (0:ZMod 2) else 1)=bitK z ρ σ)=cX (D M S (pubU z M) (pubG z S)):=by
   intro aa M S
   simp only [ab,zero_smul,add_zero]
   cases D M S (pubU z M) (pubG z S)<;>simp [ind,cX]
  simp only [this,sum_const,card_univ,nsmul_eq_mul]
 ·rw [ite_eq_right (by rw [ab];exact ajk)]
  have: ∀(aa:Col a) (M:Mat n) (S:MatS n a),
   ind ((if D M S (pubU z M+bitK z ρ σ•perpU ρ t) (pubG z S+bitK z ρ σ•aa)
    then (0:ZMod 2) else 1)=bitK z ρ σ)=
    1-cX (D M S (pubU z M+perpU ρ t) (pubG z S+aa)):=by
   intro aa M S
   simp only [ab,one_smul]
   cases D M S (pubU z M+perpU ρ t) (pubG z S+aa)<;>simp [ind,cX]
  simp only [this,Finset.sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have af: ∑aa:Col a,∑M:Mat n,∑S:MatS n a,
   cX (D M S (pubU z M+perpU ρ t) (pubG z S+aa))=
   ∑M:Mat n,∑S:MatS n a,∑g:Col a,cX (D M S (pubU z M+perpU ρ t) g):=by
   rw [Finset.sum_comm]
   refine Finset.sum_congr rfl fun M _=>?_
   rw [Finset.sum_comm]
   refine Finset.sum_congr rfl fun S _=>?_
   exact Equiv.sum_comp (Equiv.addLeft (pubG z S))
    (fun g=>cX (D M S (pubU z M+perpU ρ t) g))
  rw [af]
  ring
theorem ajd (z:Secret (Fin n) w):
 ∑v:Vec n,∑M:Mat n,∑S:MatS n a,∑g:Col a,cX (D M S (pubU z M+v) g)=
  ∑M:Mat n,∑S:MatS n a,∑v:Vec n,∑g:Col a,cX (D M S v g):=by
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun M _=>?_
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun S _=>?_
 exact Equiv.sum_comp (Equiv.addLeft (pubU z M)) (fun v=> ∑g:Col a,cX (D M S v g))
theorem Wc (aJ:1≤w) (aK:w≤n):
 wO w D-1/2=(u7 w D-(p0 n*wN w D+(1-p0 n)*mv D))/2:=by
 have:Nonempty (WVec (Fin n) w):=Gamgee.HQCRelation.wvec_nonempty (by simpa using aK)
 set N:ℝ:=((Fintype.card (Vec n):ℕ):ℝ) with ah
 set af:ℝ:=((Fintype.card (Mat n):ℕ):ℝ) with an
 set ag:ℝ:=((Fintype.card (MatS n a):ℕ):ℝ) with ao
 set ai:ℝ:=((Fintype.card (Secret (Fin n) w):ℕ):ℝ) with aj
 set aa:ℝ:=((Fintype.card (Col a):ℕ):ℝ) with al
 set A:Secret (Fin n) w→ℝ:=fun z=>
  ∑M:Mat n,∑S:MatS n a,cX (D M S (pubU z M) (pubG z S)) with aq
 set B:Secret (Fin n) w→Vec n→ℝ:=fun z v=>
  ∑M:Mat n,∑S:MatS n a,∑g:Col a,cX (D M S (pubU z M+v) g) with ak
 set ax:= ∑M:Mat n,∑S:MatS n a,∑z:Secret (Fin n) w,
  cX (D M S (pubU z M) (pubG z S)) with au
 set aw:= ∑M:Mat n,∑S:MatS n a,∑z:Secret (Fin n) w,∑g:Col a,
  cX (D M S (pubU z M) g) with ar
 set av:= ∑M:Mat n,∑S:MatS n a,∑v:Vec n,∑g:Col a,cX (D M S v g)
  with aA
 have aL:0<N:=by simp only [ah];exact_mod_cast Fintype.card_pos
 have aN:0<af:=by simp only [an];exact_mod_cast Fintype.card_pos
 have aP:0<ag:=by simp only [ao];exact_mod_cast Fintype.card_pos
 have aO:0<ai:=by simp only [aj];exact_mod_cast Fintype.card_pos
 have aM:0<aa:=by simp only [al];exact_mod_cast Fintype.card_pos
 have aB: ∀(z:Secret (Fin n) w) (ρ t:Vec n),
  ∑σ:Vec n,∑ab:Col a,∑M:Mat n,∑S:MatS n a,
   ind (predC D M S (pubU z M) (pubG z S) ρ σ t ab=bitK z ρ σ)=
   N/2*(aa*A z+aa*af*ag-B z (perpU ρ t)):=by
  intro z ρ t
  rw [Finset.sum_congr rfl (fun σ _=>btm D z ρ σ t),
   ajf z (aja aJ z.2) ρ]
  simp only [aq,ak,ah,al,an,ao]
  ring
 have aH:(∑M:Mat n,∑S:MatS n a,∑z:Secret (Fin n) w,∑ρ:Vec n,
  ∑σ:Vec n,∑t:Vec n,∑ab:Col a,
   ind (predC D M S (pubU z M) (pubG z S) ρ σ t ab=bitK z ρ σ))=
  ∑z:Secret (Fin n) w,∑ρ:Vec n,∑t:Vec n,∑σ:Vec n,∑ab:Col a,
   ∑M:Mat n,∑S:MatS n a,
    ind (predC D M S (pubU z M) (pubG z S) ρ σ t ab=bitK z ρ σ):=by
  conv_lhs=>enter [2,M];rw [Finset.sum_comm]
  conv_lhs=>enter [2,M,2,z];rw [Finset.sum_comm]
  conv_lhs=>enter [2,M,2,z,2,ρ];rw [Finset.sum_comm]
  conv_lhs=>enter [2,M,2,z,2,ρ,2,σ];rw [Finset.sum_comm]
  conv_lhs=>enter [2,M,2,z,2,ρ,2,σ,2,t];rw [Finset.sum_comm]
  conv_lhs=>rw [Finset.sum_comm]
  conv_lhs=>enter [2,z];rw [Finset.sum_comm]
  conv_lhs=>enter [2,z,2,ρ];rw [Finset.sum_comm]
  conv_lhs=>enter [2,z,2,ρ,2,σ];rw [Finset.sum_comm]
  conv_lhs=>enter [2,z,2,ρ,2,σ,2,t];rw [Finset.sum_comm]
  conv_lhs=>enter [2,z,2,ρ];rw [Finset.sum_comm]
 have aD: ∀z:Secret (Fin n) w,∑ρ:Vec n,∑t:Vec n,B z (perpU ρ t)=
  (N-1)* ∑v,B z v+N*B z 0:=by
  intro z
  rw [aje (B z)]
 have ay: ∑z:Secret (Fin n) w,∑v:Vec n,B z v=ai*av:=by
  simp only [ak]
  rw [Finset.sum_congr rfl (fun z _=>ajd D z),sum_const,card_univ,
   nsmul_eq_mul,aj]
 have aE: ∑z:Secret (Fin n) w,B z 0=aw:=by
  simp only [ak,ar,add_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _=>?_
  rw [Finset.sum_comm]
 have aG: ∑z:Secret (Fin n) w,A z=ax:=by
  simp only [aq,au]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _=>?_
  rw [Finset.sum_comm]
 have aI:(∑M:Mat n,∑S:MatS n a,∑z:Secret (Fin n) w,∑ρ:Vec n,
  ∑σ:Vec n,∑t:Vec n,∑ab:Col a,
   ind (predC D M S (pubU z M) (pubG z S) ρ σ t ab=bitK z ρ σ))=
  N/2*(N^2*aa*ax+N^2*ai*aa*af*ag-(N-1)*(ai*av)-
   N*aw):=by
  rw [aH]
  simp_rw [aB]
  have: ∀z:Secret (Fin n) w,∑ρ:Vec n,∑t:Vec n,
   N/2*(aa*A z+aa*af*ag-B z (perpU ρ t))=
   N/2*(N^2*(aa*A z+aa*af*ag)-((N-1)* ∑v,B z v+N*B z 0)):=by
   intro z
   rw [←aD z]
   simp only [←Finset.mul_sum,Finset.sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ah]
   ring
  rw [Finset.sum_congr rfl (fun z _=>this z),←Finset.mul_sum]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,mul_add,
   sum_const,card_univ,nsmul_eq_mul]
  rw [ay,aG,aE,←aj]
  ring
 have aF:p0 n=1/N:=by
  simp only [p0,ah,Wa];push_cast;ring
 unfold wO u7 wN mv
 rw [aI,aF]
 simp only [←ah,←an,←ao,←aj,←al,←au,←ar,←aA]
 field_simp
 ring
theorem btf (an : w ≤ n) : p0 n * wN w D ≤ mv D := by
 have : Nonempty (WVec (Fin n) w) := Gamgee.HQCRelation.wvec_nonempty (by simpa using an)
 set N : ℝ := ((Fintype.card (Vec n) : ℕ) : ℝ) with aa
 set af : ℝ := ((Fintype.card (Secret (Fin n) w) : ℕ) : ℝ) with ab
 set B : Secret (Fin n) w → Vec n → ℝ := fun z v =>
  ∑ M : Mat n, ∑ S : MatS n a, ∑ g : Col a, cX (D M S (pubU z M + v) g) with ag
 have ai : ∀ z v, 0 ≤ B z v := fun z v =>
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
   unfold cX; split <;> norm_num
 have ah : ∑ z : Secret (Fin n) w, B z 0 ≤ ∑ z : Secret (Fin n) w, ∑ v : Vec n, B z v :=
  Finset.sum_le_sum fun z _ => Finset.single_le_sum (fun v _ => ai z v) (mem_univ _)
 have aj : ∑ z : Secret (Fin n) w, ∑ v : Vec n, B z v =
  af * ∑ M : Mat n, ∑ S : MatS n a, ∑ v : Vec n, ∑ g : Col a, cX (D M S v g) := by
  simp only [ag]
  rw [Finset.sum_congr rfl (fun z _ => ajd D z), sum_const, card_univ,
   nsmul_eq_mul, ab]
 have ak : ∑ z : Secret (Fin n) w, B z 0 =
  ∑ M : Mat n, ∑ S : MatS n a, ∑ z : Secret (Fin n) w, ∑ g : Col a,
   cX (D M S (pubU z M) g) := by
  simp only [ag, add_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [Finset.sum_comm]
 rw [aj, ak] at ah
 have au : 0 < N := by simp only [aa]; exact_mod_cast Fintype.card_pos
 have av : 0 < af := by simp only [ab]; exact_mod_cast Fintype.card_pos
 have al : p0 n = 1 / N := by
  simp only [p0, aa, Wa]; push_cast; ring
 unfold wN mv
 rw [al]
 simp only [← aa, ← ab]
 have ao : (0 : ℝ) < Fintype.card (Mat n) := by exact_mod_cast Fintype.card_pos
 have aq : (0 : ℝ) < Fintype.card (MatS n a) := by exact_mod_cast Fintype.card_pos
 have ar : (0 : ℝ) < Fintype.card (Col a) := by exact_mod_cast Fintype.card_pos
 rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
 nlinarith [mul_le_mul_of_nonneg_right ah (by positivity :
  (0 : ℝ) ≤ Fintype.card (Mat n) * Fintype.card (MatS n a) * N * Fintype.card (Col a))]
theorem bte (ab:w≤n):wN w D≤1:=by
 have:Nonempty (WVec (Fin n) w):=Gamgee.HQCRelation.wvec_nonempty (by simpa using ab)
 unfold wN
 rw [div_le_one (by positivity)]
 have aa: ∀x:Bool,cX x≤1:=fun x=>by unfold cX;split<;>norm_num
 calc (∑M:Mat n,∑S:MatS n a,∑z:Secret (Fin n) w,∑g:Col a,
  cX (D M S (pubU z M) g))
  ≤ ∑_M:Mat n,∑_S:MatS n a,∑_z:Secret (Fin n) w,∑_g:Col a,(1:ℝ):=
   Finset.sum_le_sum fun _ _=>Finset.sum_le_sum fun _ _=>Finset.sum_le_sum fun _ _=>
    Finset.sum_le_sum fun _ _=>aa _
  _=_:=by simp only [sum_const,card_univ,nsmul_eq_mul,mul_one];ring
theorem bth (ah:1≤w) (aa:w≤n):
 1/2+((u7 w D-mv D)-(p0 n-p0 n*p0 n))/2≤wO w D:=by
 have h:=Wc D ah aa
 have af:=btf D aa
 have ag:=bte D aa
 have ab:0≤p0 n:=by unfold p0;positivity
 have ai:p0 n≤1:=by
  unfold p0;rw [div_le_one (by positivity)];exact one_le_pow₀ (by norm_num)
 have:p0 n*(1-p0 n)*wN w D≤p0 n*(1-p0 n):=
  mul_le_of_le_one_right (mul_nonneg ab (by linarith)) ag
 have:=mul_le_mul_of_nonneg_left af ab
 nlinarith
end
end Gamgee.S2D
end
section
open Matrix Finset
open Gamgee.HQCRelation (wt WVec Secret Cand)
open Gamgee.S2D.GL (ind)
set_option linter.unusedSectionVars false
namespace Gamgee.S2D
variable {n a c:ℕ}
instance instDecidableEqQueryC:DecidableEq (QueryC n a c):=
 @instDecidableEqProd _ _ (inferInstance:DecidableEq (Vec n))
  (@instDecidableEqProd _ _ (inferInstance:DecidableEq (Vec n))
   (@instDecidableEqProd _ _ (inferInstance:DecidableEq (Vec n))
    (@instDecidableEqProd _ _ (inferInstance:DecidableEq (Col a))
     (inferInstance:DecidableEq (Coin c)))))
noncomputable def realPCc (w:ℕ) (D:DistC n a c):ℝ:=
 (∑ω:Coin c,u7 w (D ω))/Fintype.card (Coin c)
noncomputable def idealPCc (D:DistC n a c):ℝ:=
 (∑ω:Coin c,mv (D ω))/Fintype.card (Coin c)
def wL {w:ℕ} (z:Secret (Fin n) w):QueryC n a c→+ZMod 2 where
 toFun q:=z.1.1⬝ᵥ q.1+z.2.1⬝ᵥ q.2.1
 map_zero':=by simp
 map_add' x y:=by
  simp only [Prod.fst_add,Prod.snd_add,dotProduct_add]
  ring
theorem bs7 {w:ℕ} (z:Secret (Fin n) w) (q:QueryC n a c):
 wL z q=z.1.1⬝ᵥ q.1+z.2.1⬝ᵥ q.2.1:=rfl
theorem bs_ {w l:ℕ} (D D':DistC n a c) (M:Mat n) (S:MatS n a) (U:Vec n)
 (G:Col a) (s:Fin l→QueryC n a c)
 (h: ∀k:CallIdx n l,
  D (callInputC M S U G s k).1 (callInputC M S U G s k).2.1 (callInputC M S U G s k).2.2.1
   (callInputC M S U G s k).2.2.2.1 (callInputC M S U G s k).2.2.2.2=
   D' (callInputC M S U G s k).1 (callInputC M S U G s k).2.1
    (callInputC M S U G s k).2.2.1 (callInputC M S U G s k).2.2.2.1
    (callInputC M S U G s k).2.2.2.2):
 DecC D w l M S U G s=DecC D' w l M S U G s:=by
 unfold DecC
 congr 1
 funext g
 congr 1
 funext i
 unfold GL.candidate GL.majority
 have ab: ∀J∈GL.nonemptySubsets l,
  GL.vote (predQC D M S U G) probeC s g i J=GL.vote (predQC D' M S U G) probeC s g i J:=by
  intro J aa
  have:=h (i,⟨J,aa⟩)
  simp only [GL.vote,predQC,predC,callInputC] at this⊢
  rw [this]
 rw [Finset.filter_congr (fun J aa=>by rw [ab J aa])]
theorem bs5 {w:ℕ} (z:Secret (Fin n) w):
 toCand (fun i=>wL (a:=a) (c:=c) z (probeC i))=(z.1.1,z.2.1):=by
 ext i<;>simp [toCand,bs7,probeC]
theorem bs6 {w l:ℕ} (D:DistC n a c) (M:Mat n) (S:MatS n a) (z:Secret (Fin n) w)
 (s:Fin l→QueryC n a c)
 (h: ∃g,toCand (GL.candidate (predQC D M S (pubU z M) (pubG z S)) probeC s g)=
  (z.1.1,z.2.1)):
 IsSolutionC w M S (pubU z M) (pubG z S) (DecC D w l M S (pubU z M) (pubG z S) s):=by
 obtain ⟨g,ab⟩:=h
 have af:IsSolutionC w M S (pubU z M) (pubG z S)
  (toCand (GL.candidate (predQC D M S (pubU z M) (pubG z S)) probeC s g)):=by
  rw [ab];exact ⟨z.1.2,z.2.2,rfl,rfl⟩
 have aa: ∃g,IsSolutionC w M S (pubU z M) (pubG z S)
  (toCand (GL.candidate (predQC D M S (pubU z M) (pubG z S)) probeC s g)):=⟨g,af⟩
 unfold DecC pickSolutionC
 rw [dite_eq_left aa]
 exact aa.choose_spec
theorem bs3 (w : ℕ) (D : DistC n a c) :
    (∑ M : Mat n, ∑ S : MatS n a, ∑ z : Secret (Fin n) w,
        GL.mr (predQC D M S (pubU z M) (pubG z S)) (wL z)) /
        (Fintype.card (Mat n) * Fintype.card (MatS n a) * Fintype.card (Secret (Fin n) w)) =
      (∑ ω : Coin c, wO w (D ω)) / Fintype.card (Coin c) := by
  set N : ℝ := ((Fintype.card (Vec n) : ℕ) : ℝ) with ak
  set af : ℝ := ((Fintype.card (Coin c) : ℕ) : ℝ) with an
  set ab : ℝ := ((Fintype.card (Col a) : ℕ) : ℝ) with al
  set ai : ℝ := ((Fintype.card (Mat n) : ℕ) : ℝ) with aq
  set aj : ℝ := ((Fintype.card (MatS n a) : ℕ) : ℝ) with ar
  set ag : ℝ := ((Fintype.card (Secret (Fin n) w) : ℕ) : ℝ) with ao
  set f : Coin c → Mat n → MatS n a → Secret (Fin n) w → Vec n → Vec n → Vec n → Col a → ℝ :=
    fun ω M S z ρ σ t aa =>
      ind (predC (D ω) M S (pubU z M) (pubG z S) ρ σ t aa = bitK z ρ σ) with ay
  have hq : ∀ (M : Mat n) (S : MatS n a) (z : Secret (Fin n) w),
      ∑ q : QueryC n a c, ind (predQC D M S (pubU z M) (pubG z S) q = wL z q) =
        ∑ ω : Coin c, ∑ ρ : Vec n, ∑ σ : Vec n, ∑ t : Vec n, ∑ aa : Col a,
          f ω M S z ρ σ t aa := by
    intro M S z
    simp only [Fintype.sum_prod_type]
    conv_lhs => enter [2, ρ, 2, σ, 2, t]; rw [Finset.sum_comm]
    conv_lhs => enter [2, ρ, 2, σ]; rw [Finset.sum_comm]
    conv_lhs => enter [2, ρ]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    rfl
  have au : ((Fintype.card (QueryC n a c) : ℕ) : ℝ) = N * N * N * ab * af := by
    simp only [Fintype.card_prod, ak, al, an]; push_cast; ring
  have av : ∑ M : Mat n, ∑ S : MatS n a, ∑ z : Secret (Fin n) w,
      GL.mr (predQC D M S (pubU z M) (pubG z S)) (wL z) =
      (∑ ω : Coin c, ∑ M : Mat n, ∑ S : MatS n a, ∑ z : Secret (Fin n) w, ∑ ρ : Vec n,
        ∑ σ : Vec n, ∑ t : Vec n, ∑ aa : Col a, f ω M S z ρ σ t aa) / (N * N * N * ab * af) := by
    unfold GL.mr
    simp only [hq, au, ← Finset.sum_div]
    congr 1
    conv_lhs => enter [2, M, 2, S]; rw [Finset.sum_comm]
    conv_lhs => enter [2, M]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
  have aw : ∑ ω : Coin c, wO w (D ω) =
      (∑ ω : Coin c, ∑ M : Mat n, ∑ S : MatS n a, ∑ z : Secret (Fin n) w, ∑ ρ : Vec n,
        ∑ σ : Vec n, ∑ t : Vec n, ∑ aa : Col a, f ω M S z ρ σ t aa) /
        (ai * aj * ag * N ^ 3 * ab) := by
    unfold wO
    rw [Finset.sum_div]
  rw [av, aw]
  have : 0 < N := by simp only [ak]; exact_mod_cast Fintype.card_pos
  have : 0 < af := by simp only [an]; exact_mod_cast Fintype.card_pos
  have : 0 < ab := by simp only [al]; exact_mod_cast Fintype.card_pos
  have : 0 < ai := by simp only [aq]; exact_mod_cast Fintype.card_pos
  have : 0 < aj := by simp only [ar]; exact_mod_cast Fintype.card_pos
  by_cases ah : ag = 0
  · have ax : IsEmpty (Secret (Fin n) w) :=
      Fintype.card_eq_zero_iff.1 (by simp only [ao] at ah; exact_mod_cast ah)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, zero_div]
  have : 0 < ag := lt_of_le_of_ne (by simp only [ao]; positivity) (Ne.symm ah)
  field_simp
theorem btb (n a c w l:ℕ) (aQ:1≤w) (aA:w≤n) (aK:1≤l)
 (D:DistC n a c) (a_:p0 n-p0 n*p0 n<realPCc w D-idealPCc D):
 ((realPCc w D-idealPCc D)-(p0 n-p0 n*p0 n))/2*
  (1-(2*n:ℝ)/((((realPCc w D-idealPCc D)-(p0 n-p0 n*p0 n))/2)^2*
   ((2^l-1:ℕ):ℝ)))≤decWinC w D l:=by
 have:Nonempty (WVec (Fin n) w):=
  Gamgee.HQCRelation.wvec_nonempty (by simpa using aA)
 set δ:=p0 n-p0 n*p0 n with aU
 set aa:=((realPCc w D-idealPCc D)-δ)/2 with ax
 have aw:0<aa:=by rw [ax];linarith
 have ai:(0:ℝ)<Fintype.card (Coin c):=by exact_mod_cast Fintype.card_pos
 have aN:1/2+aa≤(∑ω:Coin c,wO w (D ω))/Fintype.card (Coin c):=by
  have af:=Finset.sum_le_sum (s:=(univ:Finset (Coin c)))
   (fun ω _=>bth (D ω) aQ aA)
  have ag: ∑ω:Coin c,(1/2+((u7 w (D ω)-mv (D ω))-
   (p0 n-p0 n*p0 n))/2)=
   (Fintype.card (Coin c):ℝ)*(1/2+aa):=by
   have aB: ∀ω:Coin c,(1/2+((u7 w (D ω)-mv (D ω))-
    (p0 n-p0 n*p0 n))/2)=
    (1/2-(p0 n-p0 n*p0 n)/2)+u7 w (D ω)/2-mv (D ω)/2:=
    fun ω=>by ring
   rw [Finset.sum_congr rfl (fun ω _=>aB ω),Finset.sum_sub_distrib,
    Finset.sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←Finset.sum_div,
    ←Finset.sum_div]
   simp only [ax,aU,realPCc,idealPCc]
   field_simp
   ring
  rw [le_div_iff₀ ai]
  linarith
 set α:Mat n×MatS n a×Secret (Fin n) w→ℝ:=
  fun I=>GL.mr (predQC D I.1 I.2.1 (pubU I.2.2 I.1) (pubG I.2.2 I.2.1)) (wL I.2.2)-
   1/2 with al
 have aT: ∀I,α I≤1/2:=fun I=>by
  have:=c5 (QueryC n a c) (predQC D I.1 I.2.1 (pubU I.2.2 I.1) (pubG I.2.2 I.2.1))
   (wL I.2.2)
  simp only [al];linarith
 have aX:(0:ℝ)<Fintype.card (Mat n):=by exact_mod_cast Fintype.card_pos
 have aZ:(0:ℝ)<Fintype.card (MatS n a):=by exact_mod_cast Fintype.card_pos
 have aY:(0:ℝ)<Fintype.card (Secret (Fin n) w):=by exact_mod_cast Fintype.card_pos
 have ay:(Fintype.card (Mat n×MatS n a×Secret (Fin n) w):ℝ)=
  Fintype.card (Mat n)*Fintype.card (MatS n a)*Fintype.card (Secret (Fin n) w):=by
  simp only [Fintype.card_prod];push_cast;ring
 have aP:aa*Fintype.card (Mat n×MatS n a×Secret (Fin n) w)≤ ∑I,α I:=by
  have af:=bs3 w D
  rw [div_eq_div_iff (by positivity) ai.ne'] at af
  simp only [al]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
   Fintype.sum_prod_type,ay]
  rw [Finset.sum_congr rfl (fun M _=>Fintype.sum_prod_type _)]
  have ag:=aN
  rw [le_div_iff₀ ai] at ag
  set X:= ∑M:Mat n,∑S:MatS n a,∑z:Secret (Fin n) w,
   GL.mr (predQC D M S (pubU z M) (pubG z S)) (wL z)
  set K:ℝ:=(Fintype.card (Mat n):ℝ)*Fintype.card (MatS n a)*
   Fintype.card (Secret (Fin n) w)
  have aE:0<K:=by positivity
  have ao:(1/2+aa)*K*Fintype.card (Coin c)≤X*Fintype.card (Coin c):=by
   nlinarith [mul_le_mul_of_nonneg_left ag aE.le]
  have aV:=le_of_mul_le_mul_right ao ai
  change aa*K≤X-K*(1/2)
  linarith
 have aJ:=ai_ α aa aw.le aT aP
 set F:=(2*n:ℝ)/(aa^2*((2^l-1:ℕ):ℝ)) with aD
 set N:ℝ:=((Fintype.card (Fin l→QueryC n a c):ℕ):ℝ) with ar
 have aF:0<N:=by simp only [ar];exact_mod_cast Fintype.card_pos
 set W:Mat n×MatS n a×Secret (Fin n) w→ℝ:=fun I=> ∑s:Fin l→QueryC n a c,
  ind (IsSolutionC w I.1 I.2.1 (pubU I.2.2 I.1) (pubG I.2.2 I.2.1)
   (DecC D w l I.1 I.2.1 (pubU I.2.2 I.1) (pubG I.2.2 I.2.1) s)) with au
 have av: ∀I,0≤W I:=fun I=>Finset.sum_nonneg fun s _=>GL.Gc _
 have aM: ∀I,aa/2≤α I→(1-F)*N≤W I:=by
  intro I ak
  obtain ⟨M,S,z⟩:=I
  have aG:1/2+aa/2≤
   GL.mr (predQC D M S (pubU z M) (pubG z S)) (wL z):=by
   simp only [al] at ak;linarith
  have aj:=ajb (QueryC n a c) (Fin n⊕Fin n) l (predQC D M S (pubU z M) (pubG z S))
   (wL z) probeC (aa/2) (by positivity) aK aG
  have aI:(Fintype.card (Fin n⊕Fin n):ℝ)=2*n:=by
   simp [Fintype.card_sum];ring
  rw [aI,show 4*(aa/2)^2=aa^2 by ring,←aD] at aj
  set ab:(Fin l→QueryC n a c)→Prop:=fun s=>
   GL.candidate (predQC D M S (pubU z M) (pubG z S)) probeC s (fun j=>wL z (s j))≠
    fun i=>wL z (probeC i) with aH
  have aW:((univ.filter ab).card:ℝ)≤F*N:=by
   rw [div_le_iff₀ aF] at aj;exact aj
  have aR: ∀s,¬ab s→ind (IsSolutionC w M S (pubU z M) (pubG z S)
   (DecC D w l M S (pubU z M) (pubG z S) s))=1:=by
   intro s ah
   simp only [aH,not_not] at ah
   have:=bs6 D M S z s ⟨fun j=>wL z (s j),by rw [ah];exact bs5 z⟩
   simp [ind,this]
  have aO:=Finset.card_filter_add_card_filter_not
   (s:=(univ:Finset (Fin l→QueryC n a c))) ab
  have ba:((univ.filter fun s=> ¬ab s).card:ℝ)≤W (M,S,z):=by
   simp only [au]
   rw [Finset.card_filter]
   push_cast
   refine Finset.sum_le_sum fun s _=>?_
   by_cases ah:ab s
   ·rw [ite_eq_right (not_not.2 ah)];exact GL.Gc _
   ·rw [ite_eq_left ah,aR s ah]
  have:((univ.filter ab).card:ℝ)+((univ.filter fun s=> ¬ab s).card:ℝ)=N:=by
   simp only [ar];exact_mod_cast (by rw [aO,card_univ])
  nlinarith
 have aL: ∑M:Mat n,∑S:MatS n a,∑z:Secret (Fin n) w,∑s:Fin l→QueryC n a c,
  ind (IsSolutionC w M S (pubU z M) (pubG z S) (DecC D w l M S (pubU z M) (pubG z S) s))=
  ∑I,W I:=by
  simp only [au]
  rw [Fintype.sum_prod_type,Finset.sum_congr rfl (fun M _=>Fintype.sum_prod_type _)]
 unfold decWinC
 rw [aL,le_div_iff₀ (by positivity)]
 by_cases aq:1-F<0
 ·have af:aa*(1-F)<0:=mul_neg_of_pos_of_neg aw aq
  have ag:0≤ ∑I,W I:=Finset.sum_nonneg fun I _=>av I
  have ao:aa*(1-F)*(Fintype.card (Mat n)*Fintype.card (MatS n a)*
   Fintype.card (Secret (Fin n) w)*N)≤0:=
   mul_nonpos_of_nonpos_of_nonneg af.le (by positivity)
  linarith
 ·push Not at aq
  set an:=univ.filter fun I:Mat n×MatS n a×Secret (Fin n) w=>aa/2≤α I
  have af: ∑I∈an,(1-F)*N≤ ∑I,W I:=
   (Finset.sum_le_sum fun I ak=>aM I (mem_filter.1 ak).2).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun I _ _=>av I))
  rw [Finset.sum_const,nsmul_eq_mul] at af
  have ag:aa*Fintype.card (Mat n×MatS n a×Secret (Fin n) w)*((1-F)*N)≤
   (an.card:ℝ)*((1-F)*N):=
   mul_le_mul_of_nonneg_right aJ (by positivity)
  rw [ay] at ag
  nlinarith
end Gamgee.S2D
end
section
open Finset
namespace Gamgee.Sampler
theorem W8 (b:ℕ) (s:Fin 0→ℕ):fix b 0 s= ∅ :=rfl
theorem bwB {b x:ℕ} {T A:Finset ℕ} (hT: ∀t∈T,b<t) (h:step b x T=A):
 x∈A∧T=A.erase (if b∈A then b else x):=by
 have hb:b∉T:=fun hm=>lt_irrefl b (hT b hm)
 unfold step at h
 split_ifs at h with hx
 ·subst h
  refine ⟨mem_insert_of_mem hx,?_⟩
  simp [erase_insert hb]
 ·subst h
  refine ⟨mem_insert_self x T,?_⟩
  split_ifs with hbA
  ·rcases mem_insert.1 hbA with hbx|hbT
   ·subst hbx;rw [erase_insert hx]
   ·exact absurd hbT hb
  ·rw [erase_insert hx]
theorem W9 {β:Type*} {c:Prop} [Decidable c] (h:c) (a b:β):
 (if c then a else b)=a:=by simp [h]
theorem bwC {r:ℕ} {α:Fin (r+1)→Type*} [∀j,Fintype (α j)] (f:(∀j,α j)→ℕ):
 ∑g,f g= ∑a:α 0,∑v:(∀j:Fin r,α j.succ),f (Fin.cons a v):=by
 rw [←(Fin.consEquiv α).sum_comp,Fintype.sum_prod_type]
 rfl
theorem bwj {α:Type*} [Fintype α] (φ:α→ℕ) (c:ℕ)
 (ab: ∀y,(univ.filter fun a=>φ a=y).card≤c) (A:Finset ℕ):
 (univ.filter fun a=>φ a∈A).card≤c*A.card:=by
 refine card_le_mul_card_image_of_maps_to (fun a aa=>(mem_filter.1 aa).2) c ?_
 intro y _
 refine le_trans (card_le_card ?_) (ab y)
 intro a aa
 simp only [mem_filter,mem_univ,true_and] at aa⊢
 exact aa.2
theorem W7 : ∀ (r b : ℕ) {α : Fin r → Type} [∀ j, Fintype (α j)]
    (φ : (j : Fin r) → α j → ℕ) (c : Fin r → ℕ),
    (∀ j a, b + j ≤ φ j a) → (∀ j y, (univ.filter fun a => φ j a = y).card ≤ c j) →
    ∀ A : Finset ℕ,
      (univ.filter fun g : (∀ j, α j) => fix b r (fun j => φ j (g j)) = A).card ≤
        r.factorial * ∏ j, c j
  | 0, b, α, _, φ, c, _, _, A => by
      simp only [Nat.factorial_zero, univ_eq_empty, prod_empty, mul_one]
      exact le_trans (card_le_univ _) (by simp)
  | r + 1, b, α, _, φ, c, aj, ah, A => by
      classical
      by_cases ag : A.card = r + 1
      swap
      ·
        refine le_trans (le_of_eq ?_) (Nat.zero_le _)
        rw [card_eq_zero, filter_eq_empty_iff]
        intro g _ ao
        exact ag (ao ▸ fix_card (r + 1) b _ (fun j => aj j (g j)))
      set aa : (j : Fin r) → α j.succ → ℕ := fun j => φ j.succ
      have ak : ∀ (j : Fin r) a, (b + 1) + (j : ℕ) ≤ aa j a := fun j a => by
        have := aj j.succ a; simp only [Fin.val_succ] at this; simp only [aa]; omega
      set B := r.factorial * ∏ j : Fin r, c j.succ
      have av : ∀ ab : Finset ℕ,
          (univ.filter fun v : (∀ j : Fin r, α j.succ) => fix (b + 1) r (fun j => aa j (v j)) = ab).card
            ≤ B := fun ab =>
        W7 r (b + 1) aa (fun j => c j.succ) ak (fun j y => ah j.succ y) ab
      rw [card_filter, bwC]
      have au : ∀ (a : α 0) (v : ∀ j : Fin r, α j.succ),
          fix b (r + 1) (fun j => φ j (Fin.cons a v j)) =
            step b (φ 0 a) (fix (b + 1) r (fun j => aa j (v j))) := by
        intro a v
        rw [fix_succ]
        rfl
      simp only [au]
      have ar : ∀ a : α 0,
          (∑ v : (∀ j : Fin r, α j.succ),
              if step b (φ 0 a) (fix (b + 1) r (fun j => aa j (v j))) = A then 1 else 0) ≤
            if φ 0 a ∈ A then B else 0 := by
        intro a
        set y := if b ∈ A then b else φ 0 a
        have aq : ∀ v : (∀ j : Fin r, α j.succ),
            (if step b (φ 0 a) (fix (b + 1) r (fun j => aa j (v j))) = A then 1 else 0) ≤
              if φ 0 a ∈ A then (if fix (b + 1) r (fun j => aa j (v j)) = A.erase y then 1 else 0)
                else 0 := by
          intro v
          by_cases af : step b (φ 0 a) (fix (b + 1) r (fun j => aa j (v j))) = A
          · have al : ∀ t ∈ fix (b + 1) r (fun j => aa j (v j)), b < t := fun t ht =>
              fix_ge r (b + 1) _ (fun j => ak j (v j)) t ht
            obtain ⟨hx, an⟩ := bwB al af
            rw [W9 af, W9 hx, W9 an]
          · simp [af]
        refine le_trans (sum_le_sum fun v _ => aq v) ?_
        split_ifs with hx
        · rw [← card_filter]; exact av _
        · simp
      refine le_trans (sum_le_sum fun a _ => ar a) ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      have ai := bwj (φ 0) (c 0) (ah 0) A
      rw [ag] at ai
      calc (univ.filter fun a => φ 0 a ∈ A).card * B ≤ (c 0 * (r + 1)) * B :=
            Nat.mul_le_mul_right _ ai
        _ = (r + 1).factorial * ∏ j, c j := by
            rw [Fin.prod_univ_succ, Nat.factorial_succ]; simp only [B]; ring
end Gamgee.Sampler
end
section
open Finset
namespace Gamgee.Sampler
open Gamgee.DFR (Supp prob)
def Dominated {X Y:Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (S:X→Y) (L:ℝ):Prop:=
 ∀y,((univ.filter fun x=>S x=y).card:ℝ)*Fintype.card Y≤L*Fintype.card X
def bwc (n w k:ℕ) (aa:w≤n):Prop:=Dominated (sample (n:=n) k aa) (U n w k)
end Gamgee.Sampler
end
section
open Finset
namespace Gamgee.Sampler
open Gamgee.DFR (prob prob_eq_card)
variable {X Y:Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
theorem bwh (S:X→Y) (E:Y→Prop) [DecidablePred E]:
 (univ.filter fun x=>E (S x)).card=
  ∑y∈univ.filter E,(univ.filter fun x=>S x=y).card:=by
 rw [card_eq_sum_card_fiberwise (f:=S) (t:=univ.filter E) (fun x aa=>by simpa using aa)]
 refine sum_congr rfl fun y ab=>?_
 congr 1
 ext x
 simp only [mem_filter,mem_univ,true_and]
 constructor
 ·exact fun h=>h.2
 ·intro h;exact ⟨h▸(mem_filter.1 ab).2,h⟩
theorem Xa (E:X→Prop):0≤prob E:=by
 classical
 rw [prob_eq_card];positivity
theorem bww (E:X→Prop):prob E≤1:=by
 classical
 rw [prob_eq_card]
 exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (by positivity)
theorem W_ [IsEmpty X] (E:X→Prop):prob E=0:=by
 classical
 rw [prob_eq_card];simp
theorem akQ [Nonempty X]:prob (fun _:X=>True)=1:=by
 classical
 rw [prob_eq_card]
 have aa:(univ.filter fun _:X=>True)=univ:=by ext;simp
 rw [aa,card_univ]
 exact div_self (by exact_mod_cast Fintype.card_ne_zero)
theorem Pc [Nonempty X] (E:X→Prop):prob (fun x=> ¬E x)=1-prob E:=by
 classical
 rw [prob_eq_card,prob_eq_card]
 have h:=card_filter_add_card_filter_not (s:=(univ:Finset X)) (fun x=>E x)
 have aa:(0:ℝ)<Fintype.card X:=by exact_mod_cast Fintype.card_pos
 rw [card_univ] at h
 rw [eq_sub_iff_add_eq,←add_div,div_eq_one_iff_eq aa.ne']
 exact_mod_cast (add_comm _ _).trans h
theorem Dominated.Eg {S:X→Y} {L:ℝ} (h:Dominated S L) (ab:0≤L) (E:Y→Prop):
 prob (fun x=>E (S x))≤L*prob E:=by
 classical
 rcases isEmpty_or_nonempty X with aa|aa
 ·rw [W_]
  exact mul_nonneg ab (Xa E)
 have ai:Nonempty Y:=aa.map S
 have af:(0:ℝ)<Fintype.card X:=by exact_mod_cast Fintype.card_pos
 have ag:(0:ℝ)<Fintype.card Y:=by exact_mod_cast Fintype.card_pos
 rw [prob_eq_card,prob_eq_card,div_le_iff₀ af,bwh S E,Nat.cast_sum]
 have ah: ∀y,((univ.filter fun x=>S x=y).card:ℝ)≤L*Fintype.card X/Fintype.card Y:=
  fun y=>(le_div_iff₀ ag).2 (h y)
 calc∑y∈univ.filter E,((univ.filter fun x=>S x=y).card:ℝ)
  ≤ ∑_y∈univ.filter E,L*Fintype.card X/Fintype.card Y:=sum_le_sum fun y _=>ah y
  _=L*((univ.filter E).card/Fintype.card Y)*Fintype.card X:=by
   rw [sum_const,nsmul_eq_mul];ring
theorem Dominated.W4 [Nonempty X] {S:X→Y} {L:ℝ} (h:Dominated S L) (aa:0≤L):
 1≤L:=by
 have ab:Nonempty Y:=(inferInstance:Nonempty X).map S
 have:=h.Eg aa (fun _=>True)
 rwa [akQ,akQ,mul_one] at this
theorem Dominated.akM [Nonempty X] {S:X→Y} {L:ℝ} (h:Dominated S L) (aa:0≤L)
 (E:Y→Prop): |prob (fun x=>E (S x))-prob E| ≤L-1:=by
 have ah:Nonempty Y:=(inferInstance:Nonempty X).map S
 have af:=h.Eg aa E
 have ab:=h.Eg aa (fun y=> ¬E y)
 rw [Pc (fun x=>E (S x)),Pc E] at ab
 have ag:=h.W4 aa
 have hq0:=Xa E
 have ai:=bww E
 rw [abs_sub_le_iff]
 constructor<;>nlinarith
theorem Dominated.JH {ι:Type*} [Fintype ι] [DecidableEq ι] {S:X→Y} {L:ℝ}
 (h:Dominated S L):
 Dominated (fun (u:ι→X) i=>S (u i)) (L^Fintype.card ι):=by
 intro f
 have aa:(univ.filter fun u:ι→X=>(fun i=>S (u i))=f)=
  Fintype.piFinset fun i=>univ.filter fun x=>S x=f i:=by
  ext u;simp [Fintype.mem_piFinset,funext_iff]
 rw [aa,Fintype.card_piFinset,Fintype.card_fun,Fintype.card_fun]
 push_cast
 rw [←card_univ (α:=ι),←prod_const,←mul_pow,←prod_const,←prod_mul_distrib]
 exact prod_le_prod₀ (fun i _=>by positivity) (fun i _=>h (f i))
theorem Dominated.JI {ab af:Type*} [Fintype ab] [Fintype af] [DecidableEq af]
 {S:X→Y} {aa:ab→af} {L ah:ℝ} (h:Dominated S L) (ai:Dominated aa ah)
 (ak:0≤L):Dominated (Prod.map S aa) (L*ah):=by
 rintro ⟨y,ag⟩
 have aj:(univ.filter fun x:X×ab=>Prod.map S aa x=(y,ag))=
  (univ.filter fun x=>S x=y)×ˢ(univ.filter fun x=>aa x=ag):=by
  ext ⟨a,b⟩;simp [Prod.ext_iff]
 rw [aj,card_product,Fintype.card_prod,Fintype.card_prod]
 push_cast
 calc ((univ.filter fun x=>S x=y).card:ℝ)*(univ.filter fun x=>aa x=ag).card*
  (Fintype.card Y*Fintype.card af)
  =((univ.filter fun x=>S x=y).card*Fintype.card Y)*
   ((univ.filter fun x=>aa x=ag).card*Fintype.card af):=by ring
  _≤(L*Fintype.card X)*(ah*Fintype.card ab):=
   mul_le_mul (h y) (ai ag) (by positivity) (by positivity)
  _=L*ah*(Fintype.card X*Fintype.card ab):=by ring
theorem Dominated.W3 {aa:Type*} [Fintype aa] [DecidableEq aa] {S:X→Y} {L:ℝ}
 (h:Dominated S L) (e:Y≃aa):Dominated (fun x=>e (S x)) L:=by
 intro ab
 have af:(univ.filter fun x=>e (S x)=ab)=univ.filter fun x=>S x=e.symm ab:=by
  ext x;simp [←Equiv.eq_symm_apply]
 rw [af,←Fintype.card_congr e]
 exact h _
theorem akN:Dominated (fun y:Y=>y) 1:=by
 intro y
 have:(univ.filter fun x:Y=>x=y)={y}:=by ext;simp
 rw [this,card_singleton];simp
theorem Dominated.bwb [Nonempty X] {S:X→Y} (h:Dominated S 1) (E:Y→Prop):
 prob (fun x=>E (S x))=prob E:=by
 have af:Nonempty Y:=(inferInstance:Nonempty X).map S
 have ab:=h.Eg zero_le_one E
 have aa:=h.Eg zero_le_one (fun y=> ¬E y)
 rw [Pc (fun x=>E (S x)),Pc E] at aa
 linarith
end Gamgee.Sampler
end
section
open Finset
namespace Gamgee.Sampler
open Gamgee.DFR (Supp prob)
theorem bwi (N m y : ℕ) (ai : 0 < m) :
 (univ.filter fun u : Fin N => (u : ℕ) * m / N = y).card ≤ (N + m - 1) / m := by
 set S := univ.filter fun u : Fin N => (u : ℕ) * m / N = y with ar
 rcases S.eq_empty_or_nonempty with aa | aa
 · rw [aa, card_empty]; exact Nat.zero_le _
 have ag : 0 < N := by obtain ⟨an, _⟩ := aa; exact an.pos
 set a := S.min' aa
 have ah : a ∈ S := min'_mem S aa
 have aw : y * N ≤ (a : ℕ) * m := by
  have h := (mem_filter.1 ah).2
  rw [← h]; exact Nat.div_mul_le_self _ _
 have al : ∀ u ∈ S, (a : ℕ) ≤ u ∧ (u : ℕ) < a + (N + m - 1) / m := by
  intro u ab
  have af : (a : ℕ) ≤ u := Fin.le_iff_val_le_val.1 (min'_le S u ab)
  have aj := (mem_filter.1 ab).2
  have av : (u : ℕ) * m < y * N + N := by
   rw [← aj]; exact Nat.lt_div_mul_add ag
  have au : (a : ℕ) * m ≤ (u : ℕ) * m := Nat.mul_le_mul_right _ af
  have ao : ((u : ℕ) - a) * m < N := by
   rw [Nat.sub_mul]
   generalize (u : ℕ) * m = P at *
   generalize (a : ℕ) * m = Q at *
   generalize y * N = R at *
   omega
  have aq : (u : ℕ) - a + 1 ≤ (N + m - 1) / m := by
   rw [Nat.le_div_iff_mul_le ai, add_mul, one_mul]
   generalize ((u : ℕ) - a) * m = P at *
   omega
  exact ⟨af, by omega⟩
 calc S.card = (S.map Fin.valEmbedding).card := (card_map _).symm
  _ ≤ (Ico (a : ℕ) (a + (N + m - 1) / m)).card := by
   refine card_le_card fun x ak => ?_
   obtain ⟨u, ab, rfl⟩ := mem_map.1 ak
   exact mem_Ico.2 (al u ab)
  _ = (N + m - 1) / m := by simp
theorem bwk {n k j:ℕ} (ab:j<n) (y:ℕ):
 (univ.filter fun u:Fin (2^k)=>draw n k j u=y).card≤cmax n k j:=by
 refine le_trans (card_le_card ?_) (bwi (2^k) (n-j) (y-j) (by omega))
 intro u aa
 simp only [mem_filter,mem_univ,true_and] at aa⊢
 unfold draw at aa
 rw [←aa,Nat.add_sub_cancel_left]
theorem bwz {n w:ℕ} (k:ℕ) (aa:w≤n) (A:Supp n w):
 (univ.filter fun u:Fin w→Fin (2^k)=>sample k aa u=A).card≤
  w.factorial* ∏j:Fin w,cmax n k j:=by
 have af:(univ.filter fun u:Fin w→Fin (2^k)=>sample k aa u=A)⊆
  univ.filter fun u:Fin w→Fin (2^k)=>
   fix 0 w (fun j=>draw n k j (u j))=A.1.map Fin.valEmbedding:=by
  intro u ab
  simp only [mem_filter,mem_univ,true_and] at ab⊢
  rw [←ab]
  exact (toFin_map (fix_lt n w 0 _ (fun j=>by simp [rawW,draw]) (rawW_lt aa u))).symm
 refine (card_le_card af).trans ?_
 exact W7 w 0 (α:=fun _=>Fin (2^k)) (fun j u=>draw n k j u) (fun j=>cmax n k j)
  (fun j u=>by simp [draw]) (fun j y=>bwk (by omega) y) _
theorem bwr {n w:ℕ} (A:Supp n w):
 (univ.filter fun d:((j:Fin w)→Fin (n-j))=>idealSample d=A).card≤
  w.factorial:=by
 have ag:(univ.filter fun d:((j:Fin w)→Fin (n-j))=>idealSample d=A)⊆
  univ.filter fun d:((j:Fin w)→Fin (n-j))=>
   fix 0 w (fun j=>(j:ℕ)+d j)=A.1.map Fin.valEmbedding:=by
  intro d aa
  simp only [mem_filter,mem_univ,true_and] at aa⊢
  rw [←aa]
  exact (toFin_map (fix_lt n w 0 _ (fun j=>by simp [rawI]) (rawI_lt d))).symm
 refine (card_le_card ag).trans ?_
 have h:=W7 w 0 (α:=fun j=>Fin (n-j)) (fun j d=>(j:ℕ)+d) (fun _=>1)
  (fun j d=>by simp) (fun j y=>by
   refine card_le_one.2 fun a ab b af=>?_
   simp only [mem_filter,mem_univ,true_and] at ab af
   exact Fin.ext (by omega)) (A.1.map Fin.valEmbedding)
 simpa using h
theorem Pa (n w:ℕ):Fintype.card (Supp n w)=n.choose w:=by
 rw [Fintype.card_finset_len,Fintype.card_fin]
theorem Xb (n w:ℕ):
 ∏j:Fin w,(n-(j:ℕ))=n.descFactorial w:=by
 rw [Fin.prod_univ_eq_prod_range (fun i=>n-i) w,Nat.descFactorial_eq_prod_range]
theorem akP {n w:ℕ} (A:Supp n w):
 (univ.filter fun d:((j:Fin w)→Fin (n-j))=>idealSample d=A).card=
  w.factorial:=by
 have aa: ∑B:Supp n w,
  (univ.filter fun d:((j:Fin w)→Fin (n-j))=>idealSample d=B).card=
   ∑_B:Supp n w,w.factorial:=by
  rw [←card_eq_sum_card_fiberwise (f:=idealSample) (s:=univ) (t:=univ) (by simp),
   card_univ,Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Xb,sum_const,card_univ,Pa,smul_eq_mul,
   Nat.descFactorial_eq_factorial_mul_choose,mul_comm]
 exact (sum_eq_sum_iff_of_le (fun B _=>bwr B)).1 aa A (mem_univ A)
theorem bwg (n w k:ℕ):
 U n w k*((2:ℝ)^k)^w=(n.descFactorial w:ℝ)* ∏j:Fin w,(cmax n k j:ℝ):=by
 have aa:((2:ℝ)^k)^w= ∏_j:Fin w,(2:ℝ)^k:=by
  rw [prod_const,card_univ,Fintype.card_fin]
 rw [aa,U,←prod_mul_distrib,←Xb,Nat.cast_prod,←prod_mul_distrib]
 refine prod_congr rfl fun j _=>?_
 have:(2:ℝ)^k≠0:=by positivity
 field_simp
theorem U_nonneg (n w k:ℕ):0≤U n w k:=
 prod_nonneg fun j _=>by positivity
end Gamgee.Sampler
end
section
open Finset
namespace Gamgee.Sampler
open Gamgee.DFR (Supp prob)
theorem bwq (n w:ℕ):Dominated (idealSample (n:=n) (w:=w)) 1:=by
 intro A
 rw [akP,Pa,Fintype.card_pi]
 simp only [Fintype.card_fin]
 rw [Xb,Nat.descFactorial_eq_factorial_mul_choose]
 push_cast
 exact le_of_eq (by ring)
theorem bNj (n w:ℕ):UniformOfIdeal n w:=by
 refine ⟨akP,fun E=>?_⟩
 by_cases aa:w≤n
 ·have:Nonempty ((j:Fin w)→Fin (n-j)):=⟨fun j=>⟨0,by have:=j.2;omega⟩⟩
  exact (bwq n w).bwb E
 ·have:IsEmpty (Supp n w):=⟨fun A=>by
  have h:=A.1.card_le_univ
  rw [A.2,Fintype.card_fin] at h
  exact aa h⟩
  have:IsEmpty ((j:Fin w)→Fin (n-j)):=⟨fun d=>isEmptyElim (idealSample d)⟩
  rw [W_,W_]
theorem likelihood_le {n w:ℕ} (k:ℕ) (aa:w≤n):bwc n w k aa:=by
 intro A
 rw [Pa,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
 push_cast
 rw [bwg,Nat.descFactorial_eq_factorial_mul_choose]
 have h:((univ.filter fun u:Fin w→Fin (2^k)=>sample k aa u=A).card:ℝ)≤
  (w.factorial:ℝ)* ∏j:Fin w,(cmax n k j:ℝ):=by
  exact_mod_cast bwz k aa A
 push_cast
 calc ((univ.filter fun u:Fin w→Fin (2^k)=>sample k aa u=A).card:ℝ)*(n.choose w)
  ≤((w.factorial:ℝ)* ∏j:Fin w,(cmax n k j:ℝ))*(n.choose w):=
   mul_le_mul_of_nonneg_right h (by positivity)
  _=_:=by ring
theorem bwA {n w:ℕ} (k:ℕ) (aa:w≤n) (r:ℕ):
 Dominated (samples (n:=n) k aa (r:=r)) (U n w k^r):=by
 have h:=(likelihood_le k aa).JH (ι:=Fin r)
 rwa [Fintype.card_fin] at h
theorem bNi {n w:ℕ} (k:ℕ) (aa:w≤n):TvLe n w k aa:=fun r E=>
 (bwA k aa r).akM (pow_nonneg (U_nonneg n w k) r) E
theorem one_le_U {n w:ℕ} (k:ℕ) (aa:w≤n):1≤U n w k:=
 (likelihood_le k aa).W4 (U_nonneg n w k)
end Gamgee.Sampler
end
section
open Finset
namespace Gamgee.Sampler
theorem bwo (n k j:ℕ):
 ((n-j:ℕ):ℝ)*(cmax n k j:ℝ)/2^k≤1+(n:ℝ)/2^k:=by
 have aa:(0:ℝ)<2^k:=by positivity
 have ab:(n-j)*cmax n k j≤2^k+n:=by
  have ah:=Nat.mul_div_le (2^k+(n-j)-1) (n-j)
  show (n-j)*((2^k+(n-j)-1)/(n-j))≤2^k+n
  have ag:0<2^k:=Nat.two_pow_pos k
  generalize (n-j)*((2^k+(n-j)-1)/(n-j))=P at*
  generalize 2^k=N at*
  omega
 have af:((n-j:ℕ):ℝ)*(cmax n k j:ℝ)≤2^k+n:=by exact_mod_cast ab
 rw [div_le_iff₀ aa,add_mul,one_mul,div_mul_cancel₀ _ aa.ne']
 exact af
theorem bwe (n w k:ℕ):U n w k≤(1+(n:ℝ)/2^k)^w:=by
 unfold U
 calc∏j:Fin w,((n-j:ℕ):ℝ)*(cmax n k j:ℝ)/2^k
  ≤ ∏_j:Fin w,(1+(n:ℝ)/2^k):=
   prod_le_prod₀ (fun j _=>by positivity) (fun j _=>bwo n k j)
  _=(1+(n:ℝ)/2^k)^w:=by rw [prod_const,card_univ,Fintype.card_fin]
theorem bwt (t : ℝ) (m : ℕ) (ht : 0 ≤ t) (ai : (m : ℝ) * t ≤ 1 / 2) :
 (1 + t) ^ m - 1 ≤ 2 * m * t := by
 rcases Nat.eq_zero_or_pos m with aa | aa
 · subst aa; simp
 have ah : (1 : ℝ) ≤ m := by exact_mod_cast aa
 have an : t ≤ 1 / 2 := le_trans (le_mul_of_one_le_left ht ah) ai
 have ag : 1 - m * t ≤ (1 - t) ^ m := by
  have := one_add_mul_le_pow (a := -t) (by linarith) m
  simpa [sub_eq_add_neg] using this
 have aj : (1 + t) ^ m * (1 - t) ^ m ≤ 1 := by
  rw [← mul_pow]
  exact pow_le_one₀ (by nlinarith) (by nlinarith)
 set X := (1 + t) ^ m
 set s := (m : ℝ) * t
 have ab : 0 ≤ X := by positivity
 have al : X * (1 - s) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left ag ab) aj
 have af : X ≤ 2 := by nlinarith
 have ak : 0 ≤ s := by positivity
 have : X - 1 ≤ X * s := by nlinarith
 calc X - 1 ≤ X * s := this
  _ ≤ 2 * s := mul_le_mul_of_nonneg_right af ak
  _ = 2 * m * t := by simp only [s]; ring
theorem O_ (n w k r:ℕ) (h:2*w*r*n≤2^k):
 U n w k^r-1≤(2*w*r*n:ℝ)/2^k:=by
 have aa:(0:ℝ)<2^k:=by positivity
 have af:U n w k^r≤(1+(n:ℝ)/2^k)^(w*r):=by
  rw [pow_mul];exact pow_le_pow_left₀ (U_nonneg n w k) (bwe n w k) r
 have ag:(2*w*r*n:ℝ)≤2^k:=by exact_mod_cast h
 have ab:((w*r:ℕ):ℝ)*((n:ℝ)/2^k)≤1/2:=by
  rw [mul_div_assoc',div_le_iff₀ aa];push_cast;linarith
 have:=bwt ((n:ℝ)/2^k) (w*r) (by positivity) ab
 calc U n w k^r-1≤(1+(n:ℝ)/2^k)^(w*r)-1:=by linarith
  _≤2*((w*r:ℕ):ℝ)*((n:ℝ)/2^k):=this
  _=(2*w*r*n:ℝ)/2^k:=by push_cast;ring
theorem Pb:U 24704 66 128^180-1≤1/2^98:=by
 refine (O_ 24704 66 128 180 (by norm_num)).trans ?_
 rw [div_le_div_iff₀ (by positivity) (by positivity)]
 norm_num
theorem bNh:U 24704 66 128^48≤1+1/2^100:=by
 have h:=O_ 24704 66 128 48 (by norm_num)
 have aa:((2*66*48*24704:ℕ):ℝ)/2^128≤1/2^100:=by
  rw [div_le_div_iff₀ (by positivity) (by positivity)];norm_num
 push_cast at h aa
 linarith
end Gamgee.Sampler
end
section
open Finset Matrix
namespace Gamgee.DFR.Asym
open Gamgee.Decoding Gamgee.ReedMuller Gamgee.DFR
variable (P:GParams)
theorem Ah {S:Type*} [Field S] [Fintype S] [DecidableEq S] [CharP S 2] {α:S}
 (ag:α≠0) (ab: ∀i j:ℕ,i<P.n1→j<P.n1→α^i=α^j→i=j) (ah:P.k≤P.n1)
 (af:P.n1=2*((P.n1-P.k)/2)+P.k) (e:S≃code P.m P.mult) (M:Matrix (Fin P.n) (Fin P.n) (ZMod 2)) (aa:Fin P.k→S)
 (ω:Ω P.toSpace) (h:GFAIL P α e M aa ω):GBAD P ((P.n1-P.k)/2) ω:=by
 have:=Concrete.abg e ag ab af M (Xv ω) (Yv ω)
  (R1v ω) (R2v ω) (glayout P) aa h
 unfold GBAD
 convert this using 4
 funext t
 show cell _ _=_
 simp only [cell,Eh,glayout,Xv,Yv,R1v,R2v,Key.raw,Nat.cast_add]
 erw [Uf,Uf]
theorem abq {S:Type*} [Field S] [Fintype S] [DecidableEq S] [CharP S 2]
 {α:S} (al:α≠0) (ah: ∀i j:ℕ,i<P.n1→j<P.n1→α^i=α^j→i=j)
 (ai:P.k≤P.n1) (aj:P.n1=2*((P.n1-P.k)/2)+P.k) (aa:Ω P.toSpace→PMF (GChoice P S)):
 avg (fun ω=>((aa ω).toOuterMeasure {x|GFAIL P α x.1 x.2.1 x.2.2 ω}).toReal)≤
  prob (GBAD P ((P.n1-P.k)/2)):=by
 classical
 unfold prob
 refine avg_mono fun ω=>?_
 by_cases ab:GBAD P ((P.n1-P.k)/2) ω
 ·simp only [ab,↓reduceIte]
  have ag:(aa ω).toOuterMeasure {x|GFAIL P α x.1 x.2.1 x.2.2 ω}≤1:=
   (MeasureTheory.measure_mono (Set.subset_univ _)).trans
    (le_of_eq (((aa ω).toOuterMeasure_apply_eq_one_iff _).mpr (Set.subset_univ _)))
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top ag
 ·simp only [ab,↓reduceIte]
  have af:(aa ω).toOuterMeasure {x|GFAIL P α x.1 x.2.1 x.2.2 ω}=0:=
   ((aa ω).toOuterMeasure_apply_eq_zero_iff _).mpr
    (Set.disjoint_left.mpr fun x _ ak=>ab (Ah P al ah ai aj _ _ _ ω ak))
  rw [af,ENNReal.toReal_zero]
theorem abo {S:Type*} [Field S] [Fintype S] [DecidableEq S] [CharP S 2]
 {α:S} (ai:α≠0) (ab: ∀i j:ℕ,i<P.n1→j<P.n1→α^i=α^j→i=j)
 (af:P.k≤P.n1) (ag:P.n1=2*((P.n1-P.k)/2)+P.k)
 (e:Key P.toSpace→S≃code P.m P.mult)
 (M:Key P.toSpace→Matrix (Fin P.n) (Fin P.n) (ZMod 2)):
 avg (fun K:Key P.toSpace=>Finset.univ.sup' Finset.univ_nonempty fun aa:Fin P.k→S=>
  prob fun β:Fin P.n1→Blk P.toSpace=>GFAIL P α (e K) (M K) aa (K,β))≤
  prob (GBAD P ((P.n1-P.k)/2)):=by
 have ah:prob (GBAD P ((P.n1-P.k)/2))=avg fun K:Key P.toSpace=>
  prob fun β:Fin P.n1→Blk P.toSpace=>GBAD P ((P.n1-P.k)/2) (K,β):=by
  unfold prob
  exact avg_prod _
 rw [ah]
 exact avg_mono fun K=>Finset.sup'_le _ _ fun aa _=>
  zv fun β h=>Ah P ai ab af ag _ _ _ (K,β) h
theorem RN:famParams 1=toG gamgee128:=by
 rw [famParams,Nat.clog_one_right]
 rfl
theorem atE (delta:ℕ) (ω:Ω gamgee128):GBAD (toG gamgee128) delta ω↔BAD delta ω:=
 Iff.rfl
theorem atG (α : Concrete.GF256) (e : Concrete.GF256 ≃ code 7 gamgee128.mult)
 (M : Matrix (Fin gamgee128.n) (Fin gamgee128.n) (ZMod 2)) (aa : Fin 16 → Concrete.GF256)
 (ω : Ω gamgee128) : GFAIL (toG gamgee128) α e M aa ω ↔ FAIL α e M aa ω :=
 Iff.rfl
end Gamgee.DFR.Asym
end
section
open Finset Matrix
namespace Gamgee.DFR.Asym
open Gamgee.Decoding Gamgee.ReedMuller Gamgee.DFR
variable (P:GParams)
noncomputable def ib (s:Col P.toSpace):ℝ:=
 prob fun z:KRow P.toSpace=>cell ((z.1.1,z.2.1):RawRow P.toSpace) s=1
noncomputable def uE (R:Supp P.n P.wr):ℝ:=
 prob fun x:Supp P.n P.w=>Odd (x.1∩R.1).card
def za (K:Key P.toSpace) (β:Blk P.toSpace) (d:Pos P.m P.mult→ZMod 2):Prop:=
 hammingDist (gnoise P K.raw β) d≤hammingDist (gnoise P K.raw β) 0
noncomputable def mO:ℝ:=51/200
def abi:Prop:=
 ∀(s:Col P.toSpace) (I:Finset (Fin P.a)) (y:ℝ),
  avg (fun K:Key P.toSpace=>y^(I.filter fun i=>cell (K.raw i) s=1).card)=
   (1-ib P s+ib P s*y)^I.card
def RE:Prop:=
 ∀s:Col P.toSpace,
  ib P s=uE P s.1*(1-uE P s.2)+uE P s.2*(1-uE P s.1)
def RG (aa:ℝ):Prop:=
 ∀R:Supp P.n P.wr,uE P R≤aa
def RH:Prop:=
 ∀aa:ℝ,aa≤1/2→(∀s:Col P.toSpace,ib P s≤aa)→
  ∀(β:Blk P.toSpace) (d:Pos P.m P.mult→ZMod 2),d∈code P.m P.mult→d≠0→
   prob (fun K:Key P.toSpace=>za P K β d)≤
    (4*aa*(1-aa))^((hammingDist d 0:ℝ)/6)
def RD:Prop:=
 ∀(g:ℕ→ℝ) (β:Blk P.toSpace),
  (∀d:Pos P.m P.mult→ZMod 2,d∈code P.m P.mult→d≠0→
   prob (fun K:Key P.toSpace=>za P K β d)≤g (hammingDist d 0))→
  prob (fun K:Key P.toSpace=>innerBad (code P.m P.mult) (gnoise P K.raw β))≤
   ((2:ℝ)^(P.m+1)-2)*g (2^P.m)+g (2^(P.m+1))
def abk:Prop:=
 ∀(delta:ℕ) (aa:ℝ) (β:Fin P.n1→Blk P.toSpace),
  (∀k,prob (fun K:Key P.toSpace=>innerBad (code P.m P.mult) (gnoise P K.raw (β k)))≤aa)→
  prob (fun K:Key P.toSpace=>GBAD P delta (K,β))≤P.n1*aa/(delta+1)
def abj (r:ℕ):Prop:=
 2≤r→
  ((famParams r).n1:ℝ)*
   (((2:ℝ)^((famParams r).m+1)-2)*
    (4*mO*(1-mO))^(((2^(famParams r).m:ℕ):ℝ)/6)+
    (4*mO*(1-mO))^(((2^((famParams r).m+1):ℕ):ℝ)/6))/
   ((((famParams r).n1-(famParams r).k)/2:ℕ)+1:ℝ)≤famBound r
theorem RJ {α:Type*} [Fintype α] {f:α→ℝ} {c:ℝ} (ab:0≤c)
 (h: ∀x,f x≤c):avg f≤c:=by
 unfold avg
 rcases Nat.eq_zero_or_pos (Fintype.card α) with aa|af
 ·rw [aa,Nat.cast_zero,div_zero];exact ab
 ·rw [div_le_iff₀ (by exact_mod_cast af)]
  calc∑x,f x≤ ∑_x:α,c:=Finset.sum_le_sum fun x _=>h x
   _=c*Fintype.card α:=by rw [Finset.sum_const,nsmul_eq_mul,mul_comm,Finset.card_univ]
theorem famBound_nonneg (r:ℕ):0≤famBound r:=by
 unfold famBound;split_ifs<;>positivity
theorem atl (ag:RE P) (aa:RG P (3/20)) (s:Col P.toSpace):
 ib P s≤ mO:=by
 have ab:=aa s.1
 have af:=aa s.2
 have n1:0≤uE P s.1:=xF _
 have ah:0≤uE P s.2:=xF _
 rw [ag s,mO]
 nlinarith [mul_nonneg (sub_nonneg.mpr ab) (show (0:ℝ)≤1-2*uE P s.2 by linarith),
  mul_nonneg (sub_nonneg.mpr af) (show (0:ℝ)≤1-2*(3/20) by norm_num)]
theorem atq (r : ℕ) (aA : 2 ≤ r)
    (aq : RE (famParams r)) (ak : RG (famParams r) (3 / 20))
    (al : RH (famParams r)) (ao : RD (famParams r))
    (an : abk (famParams r)) (aj : abj r) :
    FamilyTarget r := by
  set P := famParams r with hP
  have ag : P.k ≤ P.n1 := show 16 * r ≤ 30 * r by omega
  have ah : P.n1 = 2 * ((P.n1 - P.k) / 2) + P.k :=
    show 30 * r = 2 * ((30 * r - 16 * r) / 2) + 16 * r by omega
  have ar : ∀ β : Blk P.toSpace,
      prob (fun K : Key P.toSpace => innerBad (code P.m P.mult) (gnoise P K.raw β)) ≤
        ((2 : ℝ) ^ (P.m + 1) - 2) * (4 * mO * (1 - mO)) ^ (((2 ^ P.m : ℕ) : ℝ) / 6) +
          (4 * mO * (1 - mO)) ^ (((2 ^ (P.m + 1) : ℕ) : ℝ) / 6) :=
    fun β => ao (fun h => (4 * mO * (1 - mO)) ^ ((h : ℝ) / 6)) β fun d au aw =>
      al mO (by norm_num [mO]) (atl P aq ak) β d au aw
  have aa : ∀ β : Fin P.n1 → Blk P.toSpace,
      prob (fun K : Key P.toSpace => GBAD P ((P.n1 - P.k) / 2) (K, β)) ≤ famBound r := by
    intro β
    refine (an _ _ β fun k => ar (β k)).trans ?_
    exact aj aA
  intro S _ _ _ _ α ai af
  refine ⟨aa, fun e M β => ?_, fun e M => ?_⟩
  · refine le_trans (zv fun K h => ?_) (aa β)
    obtain ⟨ab, av⟩ := h
    exact Ah P ai af ag ah (e K) (M K) ab (K, β) av
  · have ax : prob (GBAD P ((P.n1 - P.k) / 2)) =
        avg fun K : Key P.toSpace => prob fun β : Fin P.n1 → Blk P.toSpace =>
          GBAD P ((P.n1 - P.k) / 2) (K, β) := by
      unfold prob; exact avg_prod _
    have ay : prob (GBAD P ((P.n1 - P.k) / 2)) =
        avg fun β : Fin P.n1 → Blk P.toSpace => prob fun K : Key P.toSpace =>
          GBAD P ((P.n1 - P.k) / 2) (K, β) := by
      unfold prob; exact yo _
    calc _ ≤ avg fun K : Key P.toSpace => prob fun β : Fin P.n1 → Blk P.toSpace =>
            GBAD P ((P.n1 - P.k) / 2) (K, β) :=
          avg_mono fun K => Finset.sup'_le _ _ fun ab _ =>
            zv fun β h => Ah P ai af ag ah (e K) (M K) ab (K, β) h
      _ = _ := ax.symm
      _ = _ := ay
      _ ≤ famBound r := RJ (famBound_nonneg r) aa
theorem atw {r:ℕ} (ab:1≤r):famBound r<1:=by
 have aa:(0:ℝ)<(famParams r).w:=by
  show (0:ℝ)<((66*r:ℕ):ℝ)
  exact_mod_cast (show 0<66*r by omega)
 unfold famBound
 split_ifs
 ·refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
  rw [neg_div]
  exact neg_neg_of_pos (div_pos aa (by norm_num))
 ·refine Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ?_
  rw [neg_div]
  exact neg_neg_of_pos (div_pos aa (by norm_num))
theorem atu (r:ℕ):
 famBound r=if 8≤r then (2:ℝ)^(-(6*r:ℝ)) else (2:ℝ)^(-(2*r:ℝ)):=by
 unfold famBound
 have aa:((famParams r).w:ℝ)=66*r:=by
  show ((66*r:ℕ):ℝ)=_;push_cast;ring
 rw [aa]
 split_ifs<;>congr 1<;>ring
theorem bMn:(famParams 2).m=8∧(famParams 2).a=171∧(famParams 2).n1=60∧
 (famParams 2).k=32∧(famParams 2).w=132∧(famParams 2).n=98816:=by
 have:Nat.clog 2 2=1:=by simpa using Nat.clog_pow 2 1 (by norm_num)
 simp only [famParams,famParamsAt,this]
 norm_num
theorem bMm:famParams 1=toG gamgee128∧
 (∀delta (ω:Ω gamgee128),GBAD (toG gamgee128) delta ω↔BAD delta ω)∧
 (∀α (e:Concrete.GF256≃code 7 gamgee128.mult) M aa (ω:Ω gamgee128),
  GFAIL (toG gamgee128) α e M aa ω↔FAIL α e M aa ω):=
 ⟨RN,atE,atG⟩
end Gamgee.DFR.Asym
end
section
open Finset
namespace Gamgee.DFR.Asym
open Gamgee.Decoding Gamgee.ReedMuller Gamgee.DFR
theorem atN (P:GParams):abk P:=by
 intro delta aa β ag
 classical
 set N:Key P.toSpace→ℕ:=fun K=>
  (badBlocks (code P.m P.mult) fun k=>gnoise P K.raw (β k)).card with af
 have ah:(0:ℝ)<delta+1:=by positivity
 have ai: ∀K,(if GBAD P delta (K,β) then (1:ℝ) else 0)≤(N K:ℝ)/(delta+1):=by
  intro K
  split_ifs with h
  ·rw [le_div_iff₀ ah,one_mul]
   have:delta+1≤N K:=h
   exact_mod_cast this
  ·positivity
 have ab: ∀K,(N K:ℝ)/(delta+1)=((delta:ℝ)+1)⁻¹ *
  ∑k,if innerBad (code P.m P.mult) (gnoise P K.raw (β k)) then (1:ℝ) else 0:=by
  intro K
  rw [div_eq_inv_mul,af]
  simp only [badBlocks]
  rw [Finset.natCast_card_filter]
 calc prob (fun K:Key P.toSpace=>GBAD P delta (K,β))
  =avg fun K:Key P.toSpace=>if GBAD P delta (K,β) then (1:ℝ) else 0:=rfl
  _≤avg fun K:Key P.toSpace=>(N K:ℝ)/(delta+1):=avg_mono ai
  _=((delta:ℝ)+1)⁻¹ * ∑k,prob fun K:Key P.toSpace=>
   innerBad (code P.m P.mult) (gnoise P K.raw (β k)):=by
   simp only [ab]
   rw [avg_const_mul,avg_finset_sum]
   rfl
  _≤((delta:ℝ)+1)⁻¹ * ∑_k:Fin P.n1,aa:=by
   gcongr with k
   exact ag k
  _=P.n1*aa/(delta+1):=by
   rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_inv_mul]
theorem ats (j:ℕ) (aa:3≤j):11+j≤2*2^j:=by
 induction j,aa using Nat.le_induction with
 |base=>norm_num
 |succ j _ ab=>rw [pow_succ];omega
theorem atr (j:ℕ) (aa:1≤j):11+j≤6*2^j:=by
 induction j,aa using Nat.le_induction with
 |base=>norm_num
 |succ j _ ab=>rw [pow_succ];omega
theorem atD:4*mO*(1-mO)=7599/10000:=by
 norm_num [mO]
theorem abt (x:ℝ) (ab:0≤x):(7599/10000:ℝ)^x≤(2:ℝ)^(-(3*x/8)):=by
 have aa:(2:ℝ)^(-3:ℝ)=1/8:=by
  rw [Real.rpow_neg (by norm_num),show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  norm_num
 calc (7599/10000:ℝ)^x≤(19/25:ℝ)^x:=
  Real.rpow_le_rpow (by norm_num) (by norm_num) ab
  _=((19/25:ℝ)^(8:ℕ))^(x/8):=by
   rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]
   congr 1
   push_cast
   ring
  _≤((2:ℝ)^(-3:ℝ))^(x/8):=
   Real.rpow_le_rpow (by positivity) (by rw [aa];norm_num) (by positivity)
  _=(2:ℝ)^(-(3*x/8)):=by
   rw [←Real.rpow_mul (by norm_num)]
   congr 1
   ring
theorem atB (r : ℕ) : abj r := by
  intro aH
  set j := Nat.clog 2 r with aG
  have af : r ≤ 2 ^ j := Nat.le_pow_clog (by norm_num) r
  have aw : (famParams r).m = 7 + j := rfl
  have aA : (famParams r).n1 = 30 * r := rfl
  have av : (famParams r).k = 16 * r := rfl
  have ao : (30 * r - 16 * r) / 2 = 7 * r := by omega
  rw [aw, aA, av, atD, ao]
  set U : ℝ := (2 : ℝ) ^ j with aa
  have aF : (1 : ℝ) ≤ U := one_le_pow₀ (by norm_num)
  have aI : (r : ℝ) ≤ U := by rw [aa]; exact_mod_cast af
  have c1 : (((2 ^ (7 + j) : ℕ) : ℝ) / 6) = 64 * U / 3 := by
    push_cast; rw [pow_add]; ring
  have c2 : (((2 ^ (7 + j + 1) : ℕ) : ℝ) / 6) = 128 * U / 3 := by
    push_cast; rw [pow_succ, pow_add]; ring
  have ag : (2 : ℝ) ^ (7 + j + 1) = 256 * U := by
    rw [pow_succ, pow_add]; ring
  rw [c1, c2, ag]
  set E : ℝ := (2 : ℝ) ^ (-(8 * U)) with ab
  have ak : 0 ≤ E := by positivity
  have ah : (7599 / 10000 : ℝ) ^ (64 * U / 3) ≤ E :=
    (abt _ (by positivity)).trans_eq (by rw [ab]; congr 1; ring)
  have aE : (7599 / 10000 : ℝ) ^ (128 * U / 3) ≤ E :=
    (abt _ (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have aj : (256 * U - 2) * (7599 / 10000 : ℝ) ^ (64 * U / 3) +
      (7599 / 10000 : ℝ) ^ (128 * U / 3) ≤ 256 * U * E := by
    have := mul_le_mul_of_nonneg_left ah (show (0 : ℝ) ≤ 256 * U - 2 by linarith)
    nlinarith
  have aD : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have aq : (0 : ℝ) < ((7 * r : ℕ) : ℝ) + 1 := by positivity
  have al : 0 ≤ U * E := mul_nonneg (by linarith) ak
  have ax : ((30 * r : ℕ) : ℝ) * ((256 * U - 2) * (7599 / 10000 : ℝ) ^ (64 * U / 3) +
      (7599 / 10000 : ℝ) ^ (128 * U / 3)) / (((7 * r : ℕ) : ℝ) + 1) ≤ 2048 * U * E := by
    rw [div_le_iff₀ aq]
    have ai := mul_le_mul_of_nonneg_left aj (show (0 : ℝ) ≤ ((30 * r : ℕ) : ℝ) by positivity)
    push_cast at ai ⊢
    nlinarith [mul_nonneg al aD]
  refine ax.trans ?_
  have aB : 2048 * U * E = (2 : ℝ) ^ ((((11 + j : ℕ) : ℝ)) + -(8 * U)) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, ab, aa, pow_add]
    norm_num
  rw [aB, atu]
  split_ifs with h8
  · have au : 3 ≤ j := by
      by_contra an
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show j ≤ 2 by omega)
      omega
    have ay : ((11 + j : ℕ) : ℝ) ≤ 2 * U := by
      rw [aa]; exact_mod_cast ats j au
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have ar : 1 ≤ j := by
      by_contra an
      have : j = 0 := by omega
      rw [this] at af
      omega
    have ay : ((11 + j : ℕ) : ℝ) ≤ 6 * U := by
      rw [aa]; exact_mod_cast atr j ar
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
end Gamgee.DFR.Asym
end
section
open Finset
namespace Gamgee.DFR.Asym
open Gamgee.ReedMuller Gamgee.DFR
theorem atz (r:ℕ) (aa:1≤r):(famParams r).n1<2^((famParams r).m+1)-1:=by
 have h:=Nat.le_pow_clog (b:=2) (by norm_num) r
 show 30*r<2^(7+Nat.clog 2 r+1)-1
 rw [show 7+Nat.clog 2 r+1=8+Nat.clog 2 r by ring,pow_add]
 norm_num
 omega
theorem Lb (r : ℕ) (ah : 1 ≤ r) :
    ∃ (S : Type) (_ : Field S) (_ : Fintype S) (_ : DecidableEq S) (α : S),
      Fintype.card S = 2 ^ ((famParams r).m + 1) ∧ α ≠ 0 ∧
      (∀ i j : ℕ, i < (famParams r).n1 → j < (famParams r).n1 → α ^ i = α ^ j → i = j) ∧
      Nonempty (S ≃ code (famParams r).m 2) := by
  have ak := atz r ah
  set m := (famParams r).m
  let : Fintype (GaloisField 2 (m + 1)) := Fintype.ofFinite _
  let : DecidableEq (GaloisField 2 (m + 1)) := Classical.decEq _
  have aa : Fintype.card (GaloisField 2 (m + 1)) = 2 ^ (m + 1) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (m + 1) (by omega)]
  obtain ⟨g, ag⟩ := IsCyclic.exists_generator (α := (GaloisField 2 (m + 1))ˣ)
  have ab : orderOf (g : GaloisField 2 (m + 1)) = 2 ^ (m + 1) - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers ag, Nat.card_eq_fintype_card,
      Fintype.card_units, aa]
  refine ⟨GaloisField 2 (m + 1), inferInstance, inferInstance, inferInstance, g, aa,
    Units.ne_zero g, fun i j ai aj h => ?_, ?_⟩
  · exact pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, ab]; omega)
      (by rw [Set.mem_Iio, ab]; omega) h
  · have af : GaloisField 2 (m + 1) ≃ (Fin m → ZMod 2) × ZMod 2 :=
      Fintype.equivOfCardEq (by
        rw [aa, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_succ])
    exact ⟨af.trans (Equiv.ofInjective _ (word_injective (m := m) (mult := 2) (by norm_num)))⟩
theorem atA (r:ℕ):(famParams r).wr≤(famParams r).n:=famParams_w_le r
theorem RQ {n w:ℕ} (h:w≤n):Nonempty (Supp n w):=by
 obtain ⟨t,ht⟩:=(Finset.powersetCard_nonempty (n:=w) (s:=(Finset.univ:Finset (Fin n)))).mpr
  (by rw [Finset.card_univ,Fintype.card_fin];exact h)
 exact ⟨⟨t,(Finset.mem_powersetCard.mp ht).2⟩⟩
theorem aty (r:ℕ):Nonempty (Key (famParams r).toSpace):=by
 have:=RQ (n:=(famParams r).toSpace.n) (w:=(famParams r).toSpace.w) (famParams_w_le r)
 exact ⟨fun _=>(Classical.arbitrary _,Classical.arbitrary _)⟩
theorem att (r:ℕ):Nonempty (Blk (famParams r).toSpace):=by
 have:=RQ (n:=(famParams r).toSpace.n) (w:=(famParams r).toSpace.wr) (atA r)
 exact ⟨fun _=>(Classical.arbitrary _,Classical.arbitrary _)⟩
theorem abm {S:Type*} [Field S] [Fintype S] {m:ℕ}
 (h:Fintype.card S=2^(m+1)):CharP S 2:=by
 obtain ⟨p,af⟩:=CharP.exists S
 obtain ⟨n,aa,ah⟩:=FiniteField.card S p
 have ag:p∣2^(m+1):=by
  rw [←h,ah]
  exact dvd_pow_self p n.ne_zero
 have ab:p=2:=(Nat.prime_dvd_prime_iff_eq aa Nat.prime_two).1 (aa.dvd_of_dvd_pow ag)
 subst ab
 exact af
theorem atC (r:ℕ) (af:1≤r) (h:FamilyTarget r)
 (β:Fin (famParams r).n1→Blk (famParams r).toSpace):
 prob (fun K:Key (famParams r).toSpace=>
  GBAD (famParams r) (((famParams r).n1-(famParams r).k)/2) (K,β))≤famBound r:=by
 obtain ⟨S,_,_,_,α,aa,ag,ab,-⟩:=Lb r af
 haveI:=abm aa
 exact (h S α ag ab).1 β
end Gamgee.DFR.Asym
end
section
open Finset Filter Topology
namespace Gamgee.DFR.Asym
open Gamgee.Decoding Gamgee.ReedMuller Gamgee.DFR
section
variable {α:Type*} [Fintype α]
theorem atc [Nonempty α] (E:α→Prop) [DecidablePred E] (y:ℝ):
 avg (fun x=>if E x then y else 1)=1-prob E+prob E*y:=by
 rw [prob_eq_card]
 unfold avg
 have af:(Fintype.card α:ℝ)≠0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero
 rw [Finset.sum_ite,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
 have aa:=Finset.card_filter_add_card_filter_not (s:=(univ:Finset α)) E
 rw [Finset.card_univ] at aa
 have ab:((univ.filter fun x=> ¬E x).card:ℝ)=
  Fintype.card α-(univ.filter E).card:=by
  rw [←aa];push_cast;ring
 rw [ab]
 field_simp
 ring
theorem atd {ι:Type*} (s:Finset ι) (w:ℝ) (al:0≤w)
 (ag: ∑_i∈s,w=1) (f:ι→α→ℝ) (af: ∀i∈s,∀x,0≤f i x)
 (ab: ∀i∈s,0<avg (f i)):
 avg (fun x=> ∏i∈s,f i x^w)≤ ∏i∈s,avg (f i)^w:=by
 have aj: ∀x,∏i∈s,f i x^w≤
  (∏i∈s,avg (f i)^w)* ∑i∈s,w*(f i x/avg (f i)):=by
  intro x
  have ah:=Real.geom_mean_le_arith_mean_weighted s (fun _=>w)
   (fun i=>f i x/avg (f i)) (fun _ _=>al) ag
   (fun i aa=>div_nonneg (af i aa x) (ab i aa).le)
  have ai: ∏i∈s,f i x^w=
   (∏i∈s,avg (f i)^w)* ∏i∈s,(f i x/avg (f i))^w:=by
   rw [←Finset.prod_mul_distrib]
   refine Finset.prod_congr rfl fun i aa=>?_
   rw [Real.div_rpow (af i aa x) (ab i aa).le,mul_div_cancel₀]
   exact (Real.rpow_pos_of_pos (ab i aa) w).ne'
  rw [ai]
  exact mul_le_mul_of_nonneg_left ah
   (Finset.prod_nonneg fun i aa=>Real.rpow_nonneg (ab i aa).le w)
 have ak: ∑i∈s,w*(avg (f i)/avg (f i))=1:=by
  rw [←ag]
  exact Finset.sum_congr rfl fun i aa=>by rw [div_self (ab i aa).ne',mul_one]
 calc avg (fun x=> ∏i∈s,f i x^w)
  ≤avg (fun x=>(∏i∈s,avg (f i)^w)* ∑i∈s,w*(f i x/avg (f i))):=
   avg_mono aj
  _=(∏i∈s,avg (f i)^w)* ∑i∈s,w*(avg (f i)/avg (f i)):=by
   rw [avg_const_mul,avg_finset_sum]
   congr 1
   refine Finset.sum_congr rfl fun i _=>?_
   rw [show (fun x=>w*(f i x/avg (f i)))=fun x=>(w/avg (f i))*f i x from
    funext fun x=>by ring,avg_const_mul]
   ring
  _= ∏i∈s,avg (f i)^w:=by rw [ak,mul_one]
end
noncomputable def C5 (P:GParams) (s:Col P.toSpace) (I:Finset (Fin P.a)) (y:ℝ)
 (i:Fin P.a) (z:KRow P.toSpace):ℝ:=
 if i∈I then (if cell ((z.1.1,z.2.1):RawRow P.toSpace) s=1 then y else 1) else 1
theorem ato (P : GParams) (af : Nonempty (KRow P.toSpace)) : abi P := by
  intro s I y
  calc avg (fun K : Key P.toSpace => y ^ (I.filter fun i => cell (K.raw i) s = 1).card)
      = avg (fun K : Key P.toSpace => ∏ i, C5 P s I y i (K i)) := by
        congr 1; funext K
        simp only [C5]
        rw [Finset.prod_ite_mem, Finset.univ_inter, ← Finset.prod_filter, Finset.prod_const]
        rfl
    _ = ∏ i, avg (C5 P s I y i) := FL _
    _ = ∏ i, if i ∈ I then (1 - ib P s + ib P s * y) else 1 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases aa : i ∈ I
        · have ab : C5 P s I y i = fun z : KRow P.toSpace =>
              if cell ((z.1.1, z.2.1) : RawRow P.toSpace) s = 1 then y else 1 := by
            funext z; simp only [C5, aa, ↓reduceIte]
          rw [ab]; simp only [aa, ↓reduceIte]
          exact atc _ y
        · have ab : C5 P s I y i = fun _ : KRow P.toSpace => (1 : ℝ) := by
            funext z; simp only [C5, aa, ↓reduceIte]
          rw [ab]; simp only [aa, ↓reduceIte]
          exact T_
    _ = _ := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
def Bv (P:GParams):Prop:=
 ∀t aa:Pos P.m P.mult,P.col t=P.col aa→P.row t=P.row aa→t=aa
section
variable (P:GParams)
def fh (d:Pos P.m P.mult→ZMod 2):Finset (Pos P.m P.mult):=univ.filter fun t=>d t=1
def yf (d:Pos P.m P.mult→ZMod 2) (l:Fin P.c):Finset (Pos P.m P.mult):=
 (fh P d).filter fun t=>P.col t=l
def HA (d:Pos P.m P.mult→ZMod 2) (l:Fin P.c):Finset (Fin P.a):=
 (yf P d l).image P.row
def Bw (R:Fin P.a→RawRow P.toSpace) (β:Blk P.toSpace) (d:Pos P.m P.mult→ZMod 2)
 (l:Fin P.c):ℕ:=
 ((HA P d l).filter fun i=>cell (R i) (β l)=1).card
variable {P}
theorem atJ (d:Pos P.m P.mult→ZMod 2):
 hammingDist d 0=(fh P d).card:=by
 unfold hammingDist fh
 congr 1
 ext t
 simp only [Finset.mem_filter,Finset.mem_univ,true_and,Pi.zero_apply]
 generalize d t=x
 revert x
 decide
theorem atp (K:Key P.toSpace) (β:Blk P.toSpace) (d:Pos P.m P.mult→ZMod 2):
 za P K β d↔
  (fh P d).card≤2*((fh P d).filter fun t=>gnoise P K.raw β t=1).card:=by
 have h:=aeI (gnoise P K.raw β) d
 unfold za fh
 constructor<;>intro aa<;>omega
theorem atR (d:Pos P.m P.mult→ZMod 2):
 ∑l,(yf P d l).card=(fh P d).card:=
 (Finset.card_eq_sum_card_fiberwise (f:=P.col) (t:=univ)
  (fun _ _=>Finset.mem_coe.mpr (Finset.mem_univ _))).symm
theorem abr (ah:Bv P) (d:Pos P.m P.mult→ZMod 2) (l:Fin P.c)
 (S:Finset (Pos P.m P.mult)) (aa:S⊆yf P d l):Set.InjOn P.row S:=by
 intro t ht aj ai ag
 have ab:=(Finset.mem_filter.mp (aa ht)).2
 have af:=(Finset.mem_filter.mp (aa ai)).2
 exact ah t aj (ab.trans af.symm) ag
theorem atg (aa:Bv P) (d:Pos P.m P.mult→ZMod 2) (l:Fin P.c):
 (HA P d l).card=(yf P d l).card:=
 Finset.card_image_of_injOn (abr aa d l _ subset_rfl)
theorem ati (af:Bv P) (R:Fin P.a→RawRow P.toSpace)
 (β:Blk P.toSpace) (d:Pos P.m P.mult→ZMod 2):
 ((fh P d).filter fun t=>gnoise P R β t=1).card= ∑l,Bw P R β d l:=by
 rw [Finset.card_eq_sum_card_fiberwise (f:=P.col) (t:=univ)
  (fun _ _=>Finset.mem_coe.mpr (Finset.mem_univ _))]
 refine Finset.sum_congr rfl fun l _=>?_
 have ab:((HA P d l).filter fun i=>cell (R i) (β l)=1)=
  ((yf P d l).filter fun t=>cell (R (P.row t)) (β l)=1).image P.row:=by
  ext i
  simp only [HA,Finset.mem_filter,Finset.mem_image]
  constructor
  ·rintro ⟨⟨t,ht,rfl⟩,h⟩;exact ⟨t,⟨ht,h⟩,rfl⟩
  ·rintro ⟨t,⟨ht,h⟩,rfl⟩;exact ⟨⟨t,ht,rfl⟩,h⟩
 unfold Bw
 rw [ab,Finset.card_image_of_injOn (abr af d l _ (Finset.filter_subset _ _))]
 congr 1
 rw [Finset.filter_filter,yf,Finset.filter_filter]
 refine Finset.filter_congr fun t _=>?_
 constructor
 ·rintro ⟨aa,rfl⟩;exact ⟨rfl,aa⟩
 ·rintro ⟨rfl,aa⟩;exact ⟨aa,rfl⟩
theorem atM (av:abi P) (ar:0<P.c) (ai:Bv P) (aa:ℝ)
 (ax:0≤aa) (au: ∀s,ib P s≤aa) (β:Blk P.toSpace)
 (d:Pos P.m P.mult→ZMod 2) (y:ℝ) (ag:1≤y):
 prob (fun K:Key P.toSpace=>za P K β d)≤
  y^(-((fh P d).card:ℝ)/(2*P.c))*
   ((1-aa+aa*y)^(fh P d).card)^((1:ℝ)/P.c):=by
 have ab:0<y:=by linarith
 have aE:(0:ℝ)<P.c:=by exact_mod_cast ar
 set w:ℝ:=1/P.c with aj
 have ak:0≤w:=by positivity
 have aA: ∑_l:Fin P.c,w=1:=by
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,aj]
  field_simp
 have aw: ∀s,0≤ ib P s:=fun s=>xF _
 have af: ∀l:Fin P.c,1≤1-ib P (β l)+ib P (β l)*y:=fun l=>by
  nlinarith [mul_nonneg (aw (β l)) (sub_nonneg.mpr ag)]
 have aD:1≤1-aa+aa*y:=by nlinarith [mul_nonneg ax (sub_nonneg.mpr ag)]
 have ah: ∀l,avg (fun K:Key P.toSpace=>y^Bw P K.raw β d l)=
  (1-ib P (β l)+ib P (β l)*y)^(yf P d l).card:=by
  intro l
  rw [←atg ai]
  exact av (β l) (HA P d l) y
 have al:prob (fun K:Key P.toSpace=>za P K β d)≤
  avg (fun K:Key P.toSpace=>y^(-((fh P d).card:ℝ)/(2*P.c))*
   ∏l,(y^Bw P K.raw β d l)^w):=by
  unfold prob
  refine avg_mono fun K=>?_
  have ay: ∏l,(y^Bw P K.raw β d l)^w=
   y^(((∑l,Bw P K.raw β d l:ℕ):ℝ)*w):=by
   rw [Nat.cast_sum,Finset.sum_mul,Real.rpow_sum_of_pos ab]
   refine Finset.prod_congr rfl fun l _=>?_
   rw [←Real.rpow_natCast,←Real.rpow_mul ab.le]
  rw [ay,←Real.rpow_add ab,←ati ai K.raw β d]
  split_ifs with hcomp
  ·apply Real.one_le_rpow ag
   replace hcomp:=(atp K β d).mp hcomp
   have aB:((fh P d).card:ℝ)≤
    2*(((fh P d).filter fun t=>gnoise P K.raw β t=1).card:ℝ):=by
    exact_mod_cast hcomp
   rw [show-((fh P d).card:ℝ)/(2*P.c)+
    (((fh P d).filter fun t=>gnoise P K.raw β t=1).card:ℝ)*w=
    (2*(((fh P d).filter fun t=>gnoise P K.raw β t=1).card:ℝ)-
     (fh P d).card)/(2*P.c) by rw [aj];field_simp;ring]
   exact div_nonneg (by linarith) (by positivity)
  ·exact (Real.rpow_pos_of_pos ab _).le
 have an:avg (fun K:Key P.toSpace=>y^(-((fh P d).card:ℝ)/(2*P.c))*
  ∏l,(y^Bw P K.raw β d l)^w)≤
  y^(-((fh P d).card:ℝ)/(2*P.c))*
   ∏l,((1-ib P (β l)+ib P (β l)*y)^(yf P d l).card)^w:=by
  rw [avg_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos ab _).le
  refine le_trans (atd (α:=Key P.toSpace) (ι:=Fin P.c) univ w ak aA
   (fun l K=>y^Bw P K.raw β d l)
   (fun l _ K=>pow_nonneg ab.le _)
   (fun l _=>by rw [ah l];exact pow_pos (by linarith [af l]) _)) (le_of_eq ?_)
  exact Finset.prod_congr rfl fun l _=>by rw [ah l]
 have ao: ∏l,((1-ib P (β l)+ib P (β l)*y)^(yf P d l).card)^w≤
  ∏l,((1-aa+aa*y)^(yf P d l).card)^w:=by
  refine Finset.prod_le_prod₀
   (fun l _=>Real.rpow_nonneg (pow_nonneg (by linarith [af l]) _) _) fun l _=>?_
  refine Real.rpow_le_rpow (pow_nonneg (by linarith [af l]) _) ?_ ak
  exact pow_le_pow_left₀ (by linarith [af l])
   (by nlinarith [mul_nonneg (sub_nonneg.mpr (au (β l))) (sub_nonneg.mpr ag)]) _
 have aq: ∏l,((1-aa+aa*y)^(yf P d l).card)^w=
  ((1-aa+aa*y)^(fh P d).card)^w:=by
  rw [Real.finsetProd_rpow _ _ (fun l _=>pow_nonneg (by linarith) _),
   Finset.prod_pow_eq_pow_sum,atR]
 exact al.trans (an.trans (mul_le_mul_of_nonneg_left (ao.trans_eq aq)
  (Real.rpow_pos_of_pos ab _).le))
theorem atn (aa:ℝ) (ah:0<aa) (ag:aa<1) (h:ℕ):
 ((1-aa)/aa)^(-(h:ℝ)/6)*
  ((1-aa+aa*((1-aa)/aa))^h)^((1:ℝ)/3)=
  (4*aa*(1-aa))^((h:ℝ)/6):=by
 have hq:0<1-aa:=by linarith
 have af:1-aa+aa*((1-aa)/aa)=2*(1-aa):=by field_simp;ring
 rw [af,←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
 have ab:(2*(1-aa))^((h:ℝ)*(1/3))=((2*(1-aa))^2)^((h:ℝ)/6):=by
  rw [←Real.rpow_natCast (2*(1-aa)) 2,←Real.rpow_mul (by positivity)]
  congr 1
  push_cast
  ring
 rw [ab,neg_div,Real.rpow_neg (by positivity),←div_eq_inv_mul,
  ←Real.div_rpow (by positivity) (by positivity)]
 congr 1
 field_simp
 ring
theorem atL (ar:Nonempty (KRow P.toSpace)) (au:P.c=3) (ay:Bv P):
 RH P:=by
 intro aa aA ai β d _ aw
 have av:=ato P ar
 have ag:0<P.c:=by omega
 have aj:0≤aa:=(xF _).trans (ai (β ⟨0,ag⟩))
 have ah:(P.c:ℝ)=3:=by exact_mod_cast au
 have af:=atM av ag ay aa aj ai β d
 rw [atJ]
 have ao:1≤(fh P d).card:=by
  obtain ⟨t,ht⟩:=Function.ne_iff.mp aw
  have an: ∀x:ZMod 2,x≠0→x=1:=by decide
  exact Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,an _ ht⟩⟩
 have aB:(0:ℝ)<(fh P d).card:=by exact_mod_cast ao
 rcases aj.eq_or_lt with al|ak
 ·
  subst al
  rw [show (4:ℝ)*0*(1-0)=0 by ring,Real.zero_rpow (by positivity)]
  have ax: ∀ᶠy in atTop,prob (fun K:Key P.toSpace=>za P K β d)≤
   y^(-(((fh P d).card:ℝ)/6)):=by
   filter_upwards [eventually_ge_atTop (1:ℝ)] with y ab
   have:=af y ab
   rw [ah,show (1:ℝ)-0+0*y=1 by ring,one_pow,Real.one_rpow,mul_one,
    show-((fh P d).card:ℝ)/(2*3)= -(((fh P d).card:ℝ)/6) by ring] at this
   exact this
  exact ge_of_tendsto (tendsto_rpow_neg_atTop (by positivity)) ax
 rcases aA.eq_or_lt with aq|aD
 ·rw [aq,show (4:ℝ)*(1/2)*(1-1/2)=1 by norm_num,Real.one_rpow]
  exact ID _
 ·have ab:1≤(1-aa)/aa:=by rw [le_div_iff₀ ak];linarith
  have:=af _ ab
  rw [ah,show-((fh P d).card:ℝ)/(2*3)= -((fh P d).card:ℝ)/6 by ring,
   atn aa ak (by linarith)] at this
  exact this
end
theorem abp : ∀ {m : ℕ}, Function.Injective (index (m := m))
 | 0 => fun u v _ => Subsingleton.elim u v
 | n + 1 => by
  have hstep (u : Fin (n + 1) → ZMod 2) :
   index u = (u 0).val + 2 * index (fun i : Fin n => u i.succ) := by
   simp only [index, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ, Finset.mul_sum]
   congr 1
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro u v h
  rw [hstep, hstep] at h
  have af := ZMod.val_lt (u 0)
  have ag := ZMod.val_lt (v 0)
  have aa : u 0 = v 0 := ZMod.val_injective _ (by omega)
  have ab := abp
   (show index (fun i : Fin n => u i.succ) = index (fun i : Fin n => v i.succ) by omega)
  funext i
  exact Fin.cases aa (congrFun ab) i
theorem atF {m:ℕ}:Function.Injective (gbitIdx (m:=m)):=by
 rintro ⟨a,x⟩ ⟨b,y⟩ h
 unfold gbitIdx at h
 dsimp only at h
 have ah:=gindex_lt x
 have ai:=gindex_lt y
 have af:0<2^m:=Nat.two_pow_pos m
 have ab: ∀(c:Fin 2) (z:Fin m→ZMod 2),(c.val*2^m+index z)/2^m=c.val:=by
  intro c z
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ af,Nat.div_eq_of_lt (gindex_lt z),zero_add]
 have aa:a.val=b.val:=by
  have:=ab a x
  rw [h,ab b y] at this
  exact this.symm
 have ag:index x=index y:=by rw [aa] at h;omega
 exact Prod.ext (Fin.ext aa) (abp ag)
theorem RM (r:ℕ):Bv (famParams r):=by
 intro t aa ag ah
 have ab:=congrArg Fin.val ag
 have af:=congrArg Fin.val ah
 change gbitIdx t/((2^(7+Nat.clog 2 r+1)+2)/3)=
  gbitIdx aa/((2^(7+Nat.clog 2 r+1)+2)/3) at ab
 change gbitIdx t%((2^(7+Nat.clog 2 r+1)+2)/3)=
  gbitIdx aa%((2^(7+Nat.clog 2 r+1)+2)/3) at af
 apply atF
 rw [←Nat.div_add_mod (gbitIdx t) ((2^(7+Nat.clog 2 r+1)+2)/3),
  ←Nat.div_add_mod (gbitIdx aa) ((2^(7+Nat.clog 2 r+1)+2)/3),ab,af]
theorem atx (r:ℕ):Nonempty (KRow (famParams r).toSpace):=by
 have:=RQ (n:=(famParams r).toSpace.n) (w:=(famParams r).toSpace.w)
  (famParams_w_le r)
 exact ⟨(Classical.arbitrary _,Classical.arbitrary _)⟩
theorem atK (r:ℕ):RH (famParams r):=
 atL (atx r) rfl (RM r)
end Gamgee.DFR.Asym
end
section
open Finset
namespace Gamgee.DFR.Asym
open Gamgee.DFR
theorem abl {α:Type*} [Fintype α] (f g:α→ℝ):
 avg (fun a=>f a+g a)=avg f+avg g:=by
 unfold avg;rw [Finset.sum_add_distrib,add_div]
open Classical in
noncomputable def gr {n:ℕ} (R x:Finset (Fin n)):ℝ:=
 if Odd (x∩R).card then 1 else 0
theorem RO (P:GParams) (R:Supp P.n P.wr):
 uE P R=avg (fun x:Supp P.n P.w=>gr R.1 x.1):=by
 unfold uE prob gr
 congr 1;funext x
 by_cases h:Odd (x.1∩R.1).card<;>simp [h]
theorem atm (P : GParams) : RE P := by
  intro s
  rcases isEmpty_or_nonempty (Supp P.n P.w) with af | ao
  · have aa : ∀ R : Supp P.n P.wr, uE P R = 0 := fun R => by
      unfold uE prob avg; simp
    haveI : IsEmpty (KRow P.toSpace) := ⟨fun z => af.false z.1⟩
    have ab : ib P s = 0 := by unfold ib prob avg; simp
    rw [ab, aa s.1, aa s.2]; ring
  · have ai : ib P s =
        prob (fun z : Supp P.n P.w × Supp P.n P.w => cell ((z.1.1, z.2.1) : RawRow P.toSpace) s = 1) :=
      rfl
    have al : avg (fun z : Supp P.n P.w × Supp P.n P.w =>
          gr (n := P.n) s.1.1 z.1.1 * (1 - gr (n := P.n) s.2.1 z.2.1) +
            (1 - gr (n := P.n) s.1.1 z.1.1) * gr (n := P.n) s.2.1 z.2.1) =
        avg (fun x : Supp P.n P.w => gr (n := P.n) s.1.1 x.1) *
            (1 - avg (fun y : Supp P.n P.w => gr (n := P.n) s.2.1 y.1)) +
          (1 - avg (fun x : Supp P.n P.w => gr (n := P.n) s.1.1 x.1)) *
            avg (fun y : Supp P.n P.w => gr (n := P.n) s.2.1 y.1) := by
      rw [abl, Ua (fun x : Supp P.n P.w => gr (n := P.n) s.1.1 x.1)
        (fun y : Supp P.n P.w => 1 - gr (n := P.n) s.2.1 y.1),
        Ua (fun x : Supp P.n P.w => 1 - gr (n := P.n) s.1.1 x.1)
        (fun y : Supp P.n P.w => gr (n := P.n) s.2.1 y.1), avg_sub, avg_sub, avg_const]
    have aj : uE P s.1 = avg (fun x : Supp P.n P.w => gr (n := P.n) s.1.1 x.1) := RO P s.1
    have ak : uE P s.2 = avg (fun y : Supp P.n P.w => gr (n := P.n) s.2.1 y.1) := RO P s.2
    rw [ai, aj, ak]
    calc _ = avg (fun z : Supp P.n P.w × Supp P.n P.w =>
          gr (n := P.n) s.1.1 z.1.1 * (1 - gr (n := P.n) s.2.1 z.2.1) +
            (1 - gr (n := P.n) s.1.1 z.1.1) * gr (n := P.n) s.2.1 z.2.1) := by
          unfold prob
          congr 1; funext z
          have an : cell ((z.1.1, z.2.1) : RawRow P.toSpace) s = 1 ↔
              (Odd (z.1.1 ∩ s.1.1).card ↔ ¬ Odd (z.2.1 ∩ s.2.1).card) := by
            show (((z.1.1 ∩ s.1.1).card + (z.2.1 ∩ s.2.1).card : ℕ) : ZMod 2) = 1 ↔ _
            rw [ZMod.natCast_eq_one_iff_odd, Nat.odd_add, Nat.not_odd_iff_even]
          by_cases ag : Odd (z.1.1 ∩ s.1.1).card <;> by_cases ah : Odd (z.2.1 ∩ s.2.1).card <;>
            simp [an, ag, ah, gr]
      _ = _ := by rw [al]; ring
theorem atj {n:ℕ} (T:Finset (Fin n)) (w:ℕ) (aj:T.card≤w):
 (((univ:Finset (Fin n)).powersetCard w).filter (fun X=>T⊆X)).card=
  (n-T.card).choose (w-T.card):=by
 classical
 have ai:((univ\T).powersetCard (w-T.card)).card=(n-T.card).choose (w-T.card):=by
  rw [card_powersetCard,card_sdiff_of_subset (subset_univ T),card_univ,Fintype.card_fin]
 rw [←ai]
 refine card_nbij' (fun X=>X\T) (fun Y=>Y∪T) ?_ ?_ ?_ ?_
 ·intro X aa
  rw [mem_coe,mem_filter,mem_powersetCard] at aa
  rw [mem_coe,mem_powersetCard]
  exact ⟨sdiff_subset_sdiff (subset_univ X) le_rfl,
   by rw [card_sdiff_of_subset aa.2,aa.1.2]⟩
 ·intro Y ab
  rw [mem_coe,mem_powersetCard] at ab
  have ah:Disjoint Y T:=by
   rw [Finset.disjoint_left];intro a af ag
   exact (mem_sdiff.mp (ab.1 af)).2 ag
  rw [mem_coe,mem_filter,mem_powersetCard]
  refine ⟨⟨subset_univ _,?_⟩,subset_union_right⟩
  rw [card_union_of_disjoint ah,ab.2]
  omega
 ·intro X aa
  rw [mem_coe,mem_filter] at aa
  exact sdiff_union_of_subset aa.2
 ·intro Y ab
  rw [mem_coe,mem_powersetCard] at ab
  have ah:Disjoint Y T:=by
   rw [Finset.disjoint_left];intro a af ag
   exact (mem_sdiff.mp (ab.1 af)).2 ag
  exact union_sdiff_cancel_right ah
theorem atS {n:ℕ} (R:Finset (Fin n)) (w k:ℕ) (ah:k≤w):
 ∑X∈(univ:Finset (Fin n)).powersetCard w,(X∩R).card.choose k=
  R.card.choose k*(n-k).choose (w-k):=by
 classical
 have aa: ∀X:Finset (Fin n),
  (X∩R).card.choose k= ∑T∈R.powersetCard k,if T⊆X then 1 else 0:=by
  intro X
  rw [←card_powersetCard,←card_filter]
  congr 1
  ext T
  simp only [mem_powersetCard,mem_filter,subset_inter_iff]
  tauto
 simp_rw [aa]
 rw [sum_comm]
 have ab: ∀T∈R.powersetCard k,
  (∑X∈(univ:Finset (Fin n)).powersetCard w,if T⊆X then 1 else 0)=
   (n-k).choose (w-k):=by
  intro T af
  have ag:=(mem_powersetCard.mp af).2
  rw [←card_filter,atj T w (by omega),ag]
 rw [sum_congr rfl ab,sum_const,card_powersetCard,smul_eq_mul]
theorem atk (n w:ℕ):(Fintype.card (Supp n w):ℝ)=n.choose w:=by
 have h:=IE (N:=n) w (fun _=>(1:ℝ))
 rw [sum_const,sum_const,card_univ,card_powersetCard,card_univ,Fintype.card_fin] at h
 simpa using h
theorem RI {n w:ℕ} (R:Finset (Fin n)) (k:ℕ) (aa:k≤w) (ab:w≤n):
 avg (fun X:Supp n w=>(((X.1∩R).card.choose k:ℕ):ℝ))=
  (R.card.choose k:ℝ)*(w.choose k)/n.choose k:=by
 have af:(n.choose w:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.choose_pos ab).ne'
 have ag:(n.choose k:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.choose_pos (aa.trans ab)).ne'
 have ah:(n.choose w:ℝ)*w.choose k=n.choose k*(n-k).choose (w-k):=by
  exact_mod_cast Nat.choose_mul (n:=n) aa
 unfold avg
 rw [IE w (fun K=>(((K∩R).card.choose k:ℕ):ℝ)),←Nat.cast_sum,
  atS R w k aa,atk,div_eq_div_iff af ag]
 push_cast
 linear_combination (-(R.card.choose k:ℝ))*ah
theorem La (j:ℕ):(j.choose 2:ℝ)=j*(j-1)/2:=by
 induction j with
 |zero=>simp
 |succ j aa=>
  rw [Nat.choose_succ_succ,Nat.cast_add,aa,Nat.choose_one_right]
  push_cast;ring
theorem RK (j:ℕ):(j.choose 3:ℝ)=j*(j-1)*(j-2)/6:=by
 induction j with
 |zero=>simp
 |succ j aa=>
  rw [Nat.choose_succ_succ,Nat.cast_add,aa,La]
  push_cast;ring
theorem atP (j:ℕ):
 (if Odd j then (1:ℝ) else 0)≤j-2*(j.choose 2:ℝ)+4*(j.choose 3:ℝ):=by
 rw [La,RK]
 rcases j with _|_|_|_|j
 ·norm_num
 ·norm_num
 ·norm_num [Nat.odd_iff]
 ·norm_num [Nat.odd_iff]
 ·have ht:(0:ℝ)≤j:=Nat.cast_nonneg j
  have aa:(if Odd (j+1+1+1+1) then (1:ℝ) else 0)≤1:=by split_ifs<;>norm_num
  refine aa.trans ?_
  push_cast
  nlinarith [mul_nonneg (mul_nonneg ht ht) ht,mul_nonneg ht ht]
theorem atI (P:GParams) (ah:P.wr=P.w) (ab:3≤P.w) (aa:P.w≤P.n)
 (R:Supp P.n P.wr):
 uE P R≤(P.w.choose 1*P.w.choose 1/P.n.choose 1:ℝ)
  -2*(P.w.choose 2*P.w.choose 2/P.n.choose 2:ℝ)
  +4*(P.w.choose 3*P.w.choose 3/P.n.choose 3:ℝ):=by
 have af:R.1.card=P.w:=R.2.trans ah
 rw [RO]
 have ag:avg (fun x:Supp P.n P.w=>gr R.1 x.1)≤
  avg (fun x:Supp P.n P.w=>((((x.1∩R.1).card.choose 1:ℕ):ℝ)
   -2*(((x.1∩R.1).card.choose 2:ℕ):ℝ))
   +4*(((x.1∩R.1).card.choose 3:ℕ):ℝ)):=
  avg_mono fun x=>by
   rw [Nat.choose_one_right]
   exact atP _
 refine ag.trans (le_of_eq ?_)
 rw [abl,avg_sub,avg_const_mul,avg_const_mul,
  RI R.1 1 (by omega) aa,RI R.1 2 (by omega) aa,
  RI R.1 3 ab aa,af]
theorem atO (w n:ℕ) (ao:66≤w) (aw:w≤n):
    (w.choose 1*w.choose 1/n.choose 1:ℝ)-2*(w.choose 2*w.choose 2/n.choose 2:ℝ)
      +4*(w.choose 3*w.choose 3/n.choose 3:ℝ)≤
      (w:ℝ)*w/n-((w:ℝ)*w/n)^2*(65/66)^2+2/3*((w:ℝ)*w/n)^3:=by
  rw [Nat.choose_one_right,Nat.choose_one_right,La,La,
    RK,RK]
  have aE:(66:ℝ)≤w:=by exact_mod_cast ao
  have aF:(w:ℝ)≤n:=by exact_mod_cast aw
  have aa:(0:ℝ)<n:=by linarith
  have ab:(0:ℝ)<n-1:=by linarith
  have ah:(0:ℝ)<n-2:=by linarith
  have aA:(n:ℝ)≠0:=aa.ne'
  have aB:(n:ℝ)-1≠0:=ab.ne'
  have aD:(n:ℝ)-2≠0:=ah.ne'
  have af:(0:ℝ)≤w:=by linarith
  have aj:2*((w:ℝ)*(w-1)/2*((w:ℝ)*(w-1)/2)/((n:ℝ)*(n-1)/2))=
      ((w:ℝ)*(w-1))^2/((n:ℝ)*(n-1)):=by
    field_simp
  have al:4*((w:ℝ)*(w-1)*(w-2)/6*((w:ℝ)*(w-1)*(w-2)/6)/
      ((n:ℝ)*(n-1)*(n-2)/6))=
      2/3*(((w:ℝ)*(w-1)*(w-2))^2/((n:ℝ)*(n-1)*(n-2))):=by
    field_simp;ring
  rw [aj,al]
  have aI:((w:ℝ)*w/n)^2*(65/66)^2≤((w:ℝ)*(w-1))^2/((n:ℝ)*(n-1)):=by
    have aG:(0:ℝ)≤w*(65/66*w):=by positivity
    have aH:(w:ℝ)*(65/66*w)≤w*(w-1):=
      mul_le_mul_of_nonneg_left (by linarith) af
    calc ((w:ℝ)*w/n)^2*(65/66)^2=((w:ℝ)*(65/66*w))^2/((n:ℝ)*n):=by
          field_simp
      _≤((w:ℝ)*(w-1))^2/((n:ℝ)*n):=
          div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      _≤((w:ℝ)*(w-1))^2/((n:ℝ)*(n-1)):=
          div_le_div_of_nonneg_left (by positivity) (mul_pos aa ab)
            (mul_le_mul_of_nonneg_left (by linarith) aa.le)
  have aJ:((w:ℝ)*(w-1)*(w-2))^2/((n:ℝ)*(n-1)*(n-2))≤
      ((w:ℝ)*w/n)^3:=by
    have ag:(0:ℝ)<n*(n-1)*(n-2):=mul_pos (mul_pos aa ab) ah
    have aq:(0:ℝ)≤w*(w-1)*(w-2):=
      mul_nonneg (mul_nonneg af (by linarith)) (by linarith)
    have au:(w:ℝ)*(w-1)*(w-2)≤w^3:=by
      have an:(w:ℝ)*(w-1)≤w*w:=mul_le_mul_of_nonneg_left (by linarith) af
      calc (w:ℝ)*(w-1)*(w-2)≤(w*w)*w:=
            mul_le_mul an (by linarith) (by linarith) (by positivity)
        _=w^3:=by ring
    have ai:((w:ℝ)-1)*n≤w*(n-1):=by nlinarith
    have ak:((w:ℝ)-2)*n≤w*(n-2):=by nlinarith
    have ar:(w:ℝ)*(w-1)*(w-2)*n^3≤w^3*(n*(n-1)*(n-2)):=by
      have ax:((w:ℝ)*n)*((w-1)*n)≤(w*n)*(w*(n-1)):=
        mul_le_mul_of_nonneg_left ai (by positivity)
      have ay:((w:ℝ)*n)*((w-1)*n)*((w-2)*n)≤
          (w*n)*(w*(n-1))*(w*(n-2)):=
        mul_le_mul ax ak (mul_nonneg (by linarith) aa.le)
          (mul_nonneg (by positivity) (mul_nonneg af ab.le))
      calc (w:ℝ)*(w-1)*(w-2)*n^3=((w:ℝ)*n)*((w-1)*n)*((w-2)*n):=by
            ring
        _≤(w*n)*(w*(n-1))*(w*(n-2)):=ay
        _=w^3*(n*(n-1)*(n-2)):=by ring
    have av:((w:ℝ)*w/n)^3=(w:ℝ)^6/n^3:=by rw [div_pow];ring
    rw [av,div_le_div_iff₀ ag (by positivity)]
    calc ((w:ℝ)*(w-1)*(w-2))^2*n^3=
          ((w:ℝ)*(w-1)*(w-2))*((w:ℝ)*(w-1)*(w-2)*n^3):=by ring
      _≤((w:ℝ)*(w-1)*(w-2))*(w^3*(n*(n-1)*(n-2))):=
          mul_le_mul_of_nonneg_left ar aq
      _≤(w:ℝ)^3*(w^3*(n*(n-1)*(n-2))):=
          mul_le_mul_of_nonneg_right au (mul_nonneg (by positivity) ag.le)
      _=(w:ℝ)^6*(n*(n-1)*(n-2)):=by ring
  linarith
theorem atH (r:ℕ):RG (famParams r) (3/20):=by
 intro R
 rcases Nat.eq_zero_or_pos r with rfl|ao
 ·have ai:(famParams 0).wr=0:=rfl
  unfold uE
  refine le_trans (zv (F:=fun _=>False) fun x ah=>?_) ?_
  ·have ab:(x.1∩R.1).card≤R.1.card:=card_le_card inter_subset_right
   have al:R.1.card=0:=R.2.trans ai
   rw [al] at ab
   rw [Nat.le_zero.mp ab] at ah
   exact absurd ah (by decide)
  ·unfold prob avg;norm_num
 ·have aa:(famParams r).w=66*r:=rfl
  have aq:(famParams r).wr=(famParams r).w:=rfl
  have af:(famParams r).n=24704*r^2:=rfl
  have ak:66≤(famParams r).w:=by rw [aa];omega
  have ag:(famParams r).w≤(famParams r).n:=by rw [aa,af];nlinarith
  have ar:=atI (famParams r) aq (by omega) ag R
  have aj:=atO (famParams r).w (famParams r).n ak ag
  have an:((famParams r).w:ℝ)*(famParams r).w/(famParams r).n=4356/24704:=by
   rw [aa,af]
   have av:(r:ℝ)≠0:=Nat.cast_ne_zero.mpr ao.ne'
   push_cast
   field_simp
   ring
  rw [an] at aj
  have au:(4356/24704:ℝ)-(4356/24704)^2*(65/66)^2+
   2/3*(4356/24704)^3≤3/20:=by norm_num
  linarith
end Gamgee.DFR.Asym
end
section
open Finset Matrix
namespace Gamgee.DFR.Asym
open Gamgee.Decoding Gamgee.ReedMuller Gamgee.DFR
theorem atQ {α ι:Type*} [Fintype α] (s:Finset ι) (E:ι→α→Prop):
 prob (fun x=> ∃i∈s,E i x)≤ ∑i∈s,prob (E i):=by
 classical
 unfold prob avg
 rw [←Finset.sum_div]
 refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
 refine le_trans (Finset.sum_le_sum fun x _=>?_) Finset.sum_comm.le
 dsimp only
 split_ifs with h
 ·obtain ⟨i,ab,aa⟩:=h
  have:=Finset.single_le_sum (f:=fun j=>if E j x then (1:ℝ) else 0)
   (fun j _=>by split_ifs<;>norm_num) ab
  simpa [aa] using this
 ·exact Finset.sum_nonneg fun j _=>by split_ifs<;>norm_num
theorem atW: ∀z:ZMod 2,z≠0→z=1:=by decide
theorem atV: ∀y b:ZMod 2,y+b≠0↔y=b+1:=by decide
theorem atX: ∀y b:ZMod 2,¬y=b↔y=b+1:=by decide
theorem ath {m:ℕ} {u:Fin m→ZMod 2} (ah:u≠0) (c:ZMod 2):
 (univ.filter fun x:Fin m→ZMod 2=>u⬝ᵥ x=c).card=
  (univ.filter fun x:Fin m→ZMod 2=>u⬝ᵥ x=c+1).card:=by
 obtain ⟨i,af⟩: ∃i,u i≠0:=by
  by_contra h
  exact ah (funext fun i=>by_contra fun aa=>h ⟨i,aa⟩)
 have ag:u i=1:=atW _ af
 have ab: ∀x:Fin m→ZMod 2,u⬝ᵥ (x+Pi.single i 1)=u⬝ᵥ x+1:=by
  intro x
  rw [dotProduct_add,dotProduct_single,ag,mul_one]
 refine Finset.card_equiv (Equiv.addRight (Pi.single i 1)) fun x=>?_
 simp only [mem_filter,mem_univ,true_and,Equiv.coe_addRight,ab,add_left_inj]
theorem atU {m mult:ℕ} {u:Fin m→ZMod 2} (ah:u≠0) (b:ZMod 2):
 2*hammingDist (word u b:Pos m mult→ZMod 2) 0=mult*2^m:=by
 classical
 have af:hammingDist (word u b:Pos m mult→ZMod 2) 0=
  mult*(univ.filter fun x:Fin m→ZMod 2=>u⬝ᵥ x=b+1).card:=by
  unfold hammingDist
  have:(univ.filter fun p:Pos m mult=>
   (word u b:Pos m mult→ZMod 2) p≠(0:Pos m mult→ZMod 2) p)=
   (univ:Finset (Fin mult))×ˢ(univ.filter fun x:Fin m→ZMod 2=>u⬝ᵥ x=b+1):=by
   ext p
   simp only [mem_filter,mem_univ,true_and,mem_product,word,Pi.zero_apply,
    atV]
  rw [this,card_product,card_univ,Fintype.card_fin]
 have ag:(univ.filter fun x:Fin m→ZMod 2=>u⬝ᵥ x=b).card+
  (univ.filter fun x:Fin m→ZMod 2=>u⬝ᵥ x=b+1).card=2^m:=by
  have aa:=Finset.card_filter_add_card_filter_not (s:=(univ:Finset (Fin m→ZMod 2)))
   (fun x=>u⬝ᵥ x=b)
  have ab:(univ.filter fun x:Fin m→ZMod 2=> ¬u⬝ᵥ x=b)=
   univ.filter fun x:Fin m→ZMod 2=>u⬝ᵥ x=b+1:=by
   ext x
   simp only [mem_filter,mem_univ,true_and,atX]
  rw [ab,card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin] at aa
  exact aa
 rw [af,←ag,ath ah b]
 ring
theorem atT {m mult:ℕ}:hammingDist (word 0 1:Pos m mult→ZMod 2) 0=mult*2^m:=by
 classical
 unfold hammingDist
 have:(univ.filter fun p:Pos m mult=>
  (word 0 1:Pos m mult→ZMod 2) p≠(0:Pos m mult→ZMod 2) p)=univ:=by
  ext p
  simp [word]
 rw [this,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,ZMod.card,
  Fintype.card_fin]
theorem abu {m mult:ℕ}:(word 0 0:Pos m mult→ZMod 2)=0:=by
 funext p
 simp [word]
theorem ate (P:GParams) (ab:P.mult=2):RD P:=by
 classical
 intro g β al
 have aq:0<P.mult:=by rw [ab];norm_num
 set s:=univ.filter fun aa:(Fin P.m→ZMod 2)×ZMod 2=>aa≠0 with af
 have av: ∀K:Key P.toSpace,innerBad (code P.m P.mult) (gnoise P K.raw β)→
  ∃aa∈s,za P K β (word aa.1 aa.2):=by
  rintro K ⟨_,⟨aa,rfl⟩,ao,an⟩
  refine ⟨aa,?_,an⟩
  simp only [af,mem_filter,mem_univ,true_and]
  rintro rfl
  exact ao abu
 have ak: ∀aa∈s,prob (fun K:Key P.toSpace=>za P K β (word aa.1 aa.2))≤
  g (hammingDist (word aa.1 aa.2:Pos P.m P.mult→ZMod 2) 0):=by
  intro aa ai
  refine al _ (word_mem _ _) fun aj=>?_
  simp only [af,mem_filter,mem_univ,true_and] at ai
  exact ai (word_injective (m:=P.m) aq (aj.trans abu.symm))
 refine (zv av).trans ((atQ s
  (fun aa K=>za P K β (word aa.1 aa.2))).trans ((Finset.sum_le_sum ak).trans ?_))
 have aw: ∀f:ZMod 2→ℝ,∑b,f b=f 0+f 1:=fun f=>Fin.sum_univ_two f
 have ar: ∀u:Fin P.m→ZMod 2,
  (∑b:ZMod 2,if ((u,b):(Fin P.m→ZMod 2)×ZMod 2)≠0 then
   g (hammingDist (word u b:Pos P.m P.mult→ZMod 2) 0) else 0)=
   if u=0 then g (2^(P.m+1)) else 2*g (2^P.m):=by
  intro u
  rw [aw]
  by_cases ag:u=0
  ·subst ag
   have ah:hammingDist (word 0 1:Pos P.m P.mult→ZMod 2) 0=2^(P.m+1):=
    atT.trans (by rw [ab,pow_succ,mul_comm])
   simp [ah]
  ·have ah: ∀b:ZMod 2,hammingDist (word u b:Pos P.m P.mult→ZMod 2) 0=2^P.m:=
   fun b=>Nat.eq_of_mul_eq_mul_left (by norm_num:0<2)
    ((atU ag b).trans (by rw [ab]))
   simp only [ne_eq,Prod.mk_eq_zero,ag,false_and,not_false_eq_true,↓reduceIte,ah]
   ring
 refine le_of_eq ?_
 rw [af,Finset.sum_filter,Fintype.sum_prod_type]
 simp only [ar]
 have au: ∀u:Fin P.m→ZMod 2,(if u=0 then g (2^(P.m+1)) else 2*g (2^P.m))=
  2*g (2^P.m)+if u=0 then g (2^(P.m+1))-2*g (2^P.m) else 0:=by
  intro u
  split_ifs<;>ring
 simp only [au,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_ite_eq',
  mem_univ,↓reduceIte,card_univ,Fintype.card_fun,ZMod.card,
  Fintype.card_fin,nsmul_eq_mul]
 push_cast
 ring
theorem atf (r:ℕ):RD (famParams r):=
 ate (famParams r) rfl
end Gamgee.DFR.Asym
end
section
namespace Gamgee.DFR.Asym
open Gamgee.DFR
theorem abn (r:ℕ) (aa:2≤r):FamilyTarget r:=
 atq r aa (atm _) (atH r) (atK r) (atf r)
  (atN _) (atB r)
theorem RL (r:ℕ) (aa:2≤r)
 (β:Fin (famParams r).n1→Blk (famParams r).toSpace):
 prob (fun K:Key (famParams r).toSpace=>
  GBAD (famParams r) (((famParams r).n1-(famParams r).k)/2) (K,β))≤famBound r:=
 atC r (by omega) (abn r aa) β
theorem atv (r:ℕ):famBound r≤(2:ℝ)^(-((famParams r).w:ℝ)/33):=by
 unfold famBound
 split_ifs
 ·apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have:(0:ℝ)≤(famParams r).w:=Nat.cast_nonneg _
  rw [neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left this (by norm_num) (by norm_num)
 ·exact le_rfl
theorem bMk (r:ℕ) (aa:2≤r)
 (β:Fin (famParams r).n1→Blk (famParams r).toSpace):
 prob (fun K:Key (famParams r).toSpace=>
  GBAD (famParams r) (((famParams r).n1-(famParams r).k)/2) (K,β))≤
  (2:ℝ)^(-((famParams r).w:ℝ)/33):=
 (RL r aa β).trans (atv r)
theorem bMl (r:ℕ) (aa:1≤r):
 (∃(S:Type) (_:Field S) (_:Fintype S) (_:DecidableEq S) (α:S),
  Fintype.card S=2^((famParams r).m+1)∧α≠0∧
  (∀i j:ℕ,i<(famParams r).n1→j<(famParams r).n1→α^i=α^j→i=j)∧
  Nonempty (S≃ReedMuller.code (famParams r).m 2))∧
 Nonempty (Key (famParams r).toSpace)∧Nonempty (Blk (famParams r).toSpace):=
 ⟨Lb r aa,aty r,att r⟩
theorem bMj (r:ℕ) (ah:2≤r):
 ∃(S:Type) (_:Field S) (_:Fintype S) (_:DecidableEq S) (α:S)
  (e:S≃ReedMuller.code (famParams r).m (famParams r).mult),
  Fintype.card S=2^((famParams r).m+1)∧α≠0∧
  (∀i j:ℕ,i<(famParams r).n1→j<(famParams r).n1→α^i=α^j→i=j)∧
  (∀(M:Key (famParams r).toSpace→Matrix (Fin (famParams r).n) (Fin (famParams r).n) (ZMod 2))
   (β:Fin (famParams r).n1→Blk (famParams r).toSpace),
   prob (fun K:Key (famParams r).toSpace=>
    ∃aa:Fin (famParams r).k→S,GFAIL (famParams r) α e (M K) aa (K,β))≤famBound r)∧
  (∀M:Key (famParams r).toSpace→Matrix (Fin (famParams r).n) (Fin (famParams r).n) (ZMod 2),
   avg (fun K:Key (famParams r).toSpace=>Finset.univ.sup' Finset.univ_nonempty
    fun aa:Fin (famParams r).k→S=>
     prob fun β:Fin (famParams r).n1→Blk (famParams r).toSpace=>
      GFAIL (famParams r) α e (M K) aa (K,β))≤famBound r):=by
 obtain ⟨S,aj,ak,ai,α,ab,ag,af,⟨e⟩⟩:=Lb r (by omega)
 haveI:=abm ab
 have h:=abn r ah S α ag af
 exact ⟨S,aj,ak,ai,α,e,ab,ag,af,fun M β=>h.2.1 (fun _=>e) M β,
  fun M=>h.2.2 (fun _=>e) M⟩
end Gamgee.DFR.Asym
end
section
open Finset
open Gamgee.HQCRelation (WVec wt unif)
open Gamgee.CPA (Params KeyRows pr)
namespace Gamgee.Fam
def B2 (P:Params) (st:KeySt):Option (KeyRows P):=
 if h:st.1.length=P.a∧ ∀(i:ℕ) (aa:i<st.1.length),wt (supVec P.n st.1[i])=P.w then
  some fun i=>⟨supVec P.n (st.1[(i:ℕ)]'(by omega)),h.2 _ (by omega)⟩
 else none
def keySampYL (P:Params) (cb L:ℕ) (s:Fin L→KeyCand cb):Option (KeyRows P):=
 B2 P (keyRun P cb P.a (List.ofFn s))
def v3 (P:Params) (cb:ℕ):ℕ:=
 (2^(8*cb)-keyThr P.n cb)+keyThr P.n cb/P.n*(P.w-1)
noncomputable def U5 (P:Params) (cb:ℕ):ℝ:=(v3 P cb:ℝ)/2^(8*cb)
section
variable (P:Params) (cb rows:ℕ)
theorem F1 {c:ℕ} (h:c<keyThr P.n cb):c%P.n<P.n:=by
 rcases Nat.eq_zero_or_pos P.n with aa|aa
 ·simp [keyThr,aa] at h
 ·exact Nat.mod_lt _ aa
theorem boM:keyThr P.n cb≤2^(8*cb):=Nat.div_mul_le_self _ _
def DJ (st:KeySt):Prop:=
 st.2.length<P.w∧st.2.Nodup∧(∀p∈st.2,p<P.n)∧st.1.length≤rows∧
  ∀l∈st.1,l.Nodup∧l.length=P.w∧ ∀p∈l,p<P.n
theorem NQ (aa:0<P.w):DJ P rows ([],[]):=by
 refine ⟨by simpa using aa,List.nodup_nil,by simp,by simp,by simp⟩
theorem U6 {st:KeySt} {c:KeyCand cb}
 (h: ¬(st.1.length<rows∧(c:ℕ)<keyThr P.n cb∧(c:ℕ)%P.n∉st.2)):
 keyStep P cb rows st c=st:=by
 unfold keyStep;rw [if_neg h]
theorem U4 {st:KeySt} (h:DJ P rows st) (c:KeyCand cb):
 DJ P rows (keyStep P cb rows st c):=by
 obtain ⟨h1,h2,h3,h4,h5⟩:=h
 unfold keyStep
 split_ifs with hc hw
 ·obtain ⟨hl,hthr,hnot⟩:=hc
  refine ⟨by simp;omega,List.nodup_nil,by simp,by simp;omega,?_⟩
  intro l hl'
  simp only [List.mem_append,List.mem_singleton] at hl'
  rcases hl' with hl'|rfl
  ·exact h5 l hl'
  ·refine ⟨?_,by simp;omega,?_⟩
   ·rw [List.nodup_append]
    refine ⟨h2,List.nodup_singleton _,?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    rintro rfl;exact hnot (hb▸ha)
   ·intro p hp
    simp only [List.mem_append,List.mem_singleton] at hp
    rcases hp with hp|rfl
    ·exact h3 p hp
    ·exact F1 P cb hthr
 ·obtain ⟨hl,hthr,hnot⟩:=hc
  refine ⟨by simp;omega,?_,?_,h4,h5⟩
  ·rw [List.nodup_append]
   refine ⟨h2,List.nodup_singleton _,?_⟩
   intro a ha b hb
   simp only [List.mem_singleton] at hb
   rintro rfl;exact hnot (hb▸ha)
  ·intro p hp
   simp only [List.mem_append,List.mem_singleton] at hp
   rcases hp with hp|rfl
   ·exact h3 p hp
   ·exact F1 P cb hthr
 ·exact ⟨h1,h2,h3,h4,h5⟩
theorem agQ {st:KeySt} (h:DJ P rows st) (aa:List (KeyCand cb)):
 DJ P rows (aa.foldl (keyStep P cb rows) st):=by
 induction aa generalizing st with
 |nil=>exact h
 |cons c aa ab=>exact ab (U4 P cb rows h c)
theorem agR (st:KeySt) (c:KeyCand cb):
 st.1.length≤(keyStep P cb rows st c).1.length:=by
 unfold keyStep
 split_ifs<;>simp
theorem boB (st:KeySt) (aa:List (KeyCand cb)):
 st.1.length≤(aa.foldl (keyStep P cb rows) st).1.length:=by
 induction aa generalizing st with
 |nil=>exact le_rfl
 |cons c aa ab=>exact (agR P cb rows st c).trans (ab _)
def xG (st:KeySt) (c:KeyCand cb):Prop:=
 st.1.length<rows∧ ¬((c:ℕ)<keyThr P.n cb∧(c:ℕ)%P.n∉st.2)
instance bOx (st:KeySt) (c:KeyCand cb):Decidable (xG P cb rows st c):=by
 unfold xG;infer_instance
def AI : KeySt → List (KeyCand cb) → ℕ
 | _, [] => 0
 | st, c :: aa =>
  (if xG P cb rows st c then 1 else 0) + AI (keyStep P cb rows st c) aa
def AH (st:KeySt):ℕ:=P.w*st.1.length+st.2.length
theorem boG {st:KeySt} (h:DJ P rows st) (aa:List (KeyCand cb))
 (ag:(aa.foldl (keyStep P cb rows) st).1.length<rows):
 AH P (aa.foldl (keyStep P cb rows) st)+AI P cb rows st aa=
  AH P st+aa.length:=by
 induction aa generalizing st with
 |nil=>simp [AI]
 |cons c aa aj=>
  simp only [List.foldl_cons] at ag⊢
  have ah:st.1.length<rows:=
   lt_of_le_of_lt ((agR P cb rows st c).trans (boB P cb rows _ aa))
    ag
  have ak:=aj (U4 P cb rows h c) ag
  simp only [AI,List.length_cons]
  by_cases ab:xG P cb rows st c
  ·have ai:keyStep P cb rows st c=st:=
   U6 P cb rows fun af=>ab.2 ⟨af.2.1,af.2.2⟩
   rw [if_pos ab]
   rw [ai] at ak⊢
   omega
  ·rw [if_neg ab]
   have af:st.1.length<rows∧(c:ℕ)<keyThr P.n cb∧(c:ℕ)%P.n∉st.2:=by
    unfold xG at ab;push_neg at ab
    exact ⟨ah,ab ah⟩
   have al:AH P (keyStep P cb rows st c)=AH P st+1:=by
    unfold keyStep AH
    rw [if_pos af]
    split_ifs with hw
    ·simp only [List.length_append,List.length_singleton,List.length_nil,Nat.mul_succ,
     Nat.add_zero]
     omega
    ·simp only [List.length_append,List.length_singleton]
     omega
   omega
theorem bpV {l:List ℕ} (ag:l.Nodup) (af: ∀p∈l,p<P.n):
 wt (supVec P.n l)=l.length:=by
 unfold wt supVec
 rw [←List.toFinset_card_of_nodup ag]
 rw [←Finset.card_map Fin.valEmbedding]
 congr 1
 ext x
 simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Fin.valEmbedding_apply,
  List.mem_toFinset,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not]
 constructor
 ·rintro ⟨j,ab,rfl⟩;exact ab
 ·intro aa;exact ⟨⟨x,af x aa⟩,aa,rfl⟩
theorem boJ (al:0<P.w) (aa:List (KeyCand cb))
 (h:keyOut P (keyRun P cb (2*P.a) aa)=none):
 (keyRun P cb (2*P.a) aa).1.length<2*P.a:=by
 have ag:=agQ P cb (2*P.a) (NQ P (2*P.a) al) aa
 obtain ⟨-,-,-,ao,af⟩:=ag
 unfold keyRun at h⊢
 by_contra aq
 have ah:(aa.foldl (keyStep P cb (2*P.a)) ([],[])).1.length=2*P.a:=by omega
 have an: ∀(i:ℕ) (ab:i<(aa.foldl (keyStep P cb (2*P.a)) ([],[])).1.length),
  wt (supVec P.n (aa.foldl (keyStep P cb (2*P.a)) ([],[])).1[i])=P.w:=by
  intro i ab
  obtain ⟨ak,ai,aj⟩:=af _ (List.getElem_mem ab)
  rw [bpV P ak aj,ai]
 unfold keyOut at h
 rw [dif_pos ⟨ah,an⟩] at h
 simp at h
theorem boH (af:0<P.w) (R:ℕ) (aa:List (KeyCand cb))
 (ak:aa.length=2*P.a*P.w+R) (h:keyOut P (keyRun P cb (2*P.a) aa)=none):
 R+1≤AI P cb (2*P.a) ([],[]) aa:=by
 have ab:=boJ P cb af aa h
 have ag:=agQ P cb (2*P.a) (NQ P (2*P.a) af) aa
 have ah:=boG P cb (2*P.a) (NQ P (2*P.a) af) aa ab
 unfold keyRun at ab
 obtain ⟨aj,-,-,-,-⟩:=ag
 have ai:AH P (aa.foldl (keyStep P cb (2*P.a)) ([],[]))<2*P.a*P.w:=by
  unfold AH
  have:P.w*((aa.foldl (keyStep P cb (2*P.a)) ([],[])).1.length+1)≤P.w*(2*P.a):=
   Nat.mul_le_mul_left _ ab
  rw [Nat.mul_add,Nat.mul_one] at this
  nlinarith
 simp only [AH,List.length_nil,Nat.mul_zero,Nat.add_zero] at ah
 unfold AH at ai
 omega
theorem bnJ {st : KeySt} (al : st.2.length < P.w) :
    (Finset.univ.filter fun c : KeyCand cb => xG P cb rows st c).card ≤ v3 P cb := by
  have ah : (Finset.univ.filter fun c : KeyCand cb => xG P cb rows st c) ⊆
      (Finset.univ.filter fun c : KeyCand cb => keyThr P.n cb ≤ (c : ℕ) ∨
        ((c : ℕ) < keyThr P.n cb ∧ (c : ℕ) % P.n ∈ st.2)) := by
    refine Finset.monotone_filter_right _ fun c _ aa => ?_
    by_cases h : (c : ℕ) < keyThr P.n cb
    · right; refine ⟨h, ?_⟩; by_contra ai; exact aa.2 ⟨h, ai⟩
    · left; omega
  rw [Finset.filter_or] at ah
  refine (Finset.card_le_card ah).trans ((Finset.card_union_le _ _).trans ?_)
  unfold v3
  gcongr
  ·
    have : (Finset.univ.filter fun c : KeyCand cb => keyThr P.n cb ≤ (c : ℕ)).map Fin.valEmbedding =
        Finset.Ico (keyThr P.n cb) (2 ^ (8 * cb)) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_Ico]
      constructor
      · rintro ⟨c, aa, rfl⟩; exact ⟨aa, c.isLt⟩
      · rintro ⟨aj, ak⟩; exact ⟨⟨x, ak⟩, aj, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]
  ·
    calc (Finset.univ.filter fun c : KeyCand cb =>
            (c : ℕ) < keyThr P.n cb ∧ (c : ℕ) % P.n ∈ st.2).card
        ≤ (Finset.range (keyThr P.n cb / P.n) ×ˢ st.2.toFinset).card := by
          refine Finset.card_le_card_of_injOn (fun c => ((c : ℕ) / P.n, (c : ℕ) % P.n)) ?_ ?_
          · intro c aa
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at aa
            simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio,
              List.coe_toFinset, Set.mem_ofPred_eq]
            refine ⟨?_, aa.2⟩
            have ag : 0 < P.n := by
              rcases Nat.eq_zero_or_pos P.n with ab | ab
              · have := aa.1; simp [keyThr, ab] at this
              · exact ab
            unfold keyThr at aa ⊢
            rw [Nat.mul_div_cancel _ ag]
            exact (Nat.div_lt_iff_lt_mul ag).2 aa.1
          · intro c _ d _ af
            simp only [Prod.mk.injEq] at af
            apply Fin.ext
            rw [← Nat.div_add_mod (c : ℕ) P.n, ← Nat.div_add_mod (d : ℕ) P.n, af.1, af.2]
      _ = keyThr P.n cb / P.n * st.2.toFinset.card := by rw [Finset.card_product, Finset.card_range]
      _ ≤ keyThr P.n cb / P.n * (P.w - 1) := by
          gcongr
          exact (List.toFinset_card_le _).trans (by omega)
theorem bpQ {α:Type*} [Fintype α] {L:ℕ} (f:(Fin (L+1)→α)→ℝ):
 ∑s,f s= ∑c,∑s:Fin L→α,f (Fin.cons c s):=by
 rw [←(Fin.consEquiv fun _=>α).sum_comp,Fintype.sum_prod_type]
 rfl
theorem boQ {α:Type*} {L:ℕ} (c:α) (s:Fin L→α):
 List.ofFn (Fin.cons c s:Fin (L+1)→α)=c::List.ofFn s:=by
 rw [List.ofFn_succ];simp
theorem bpS (L : ℕ) : ∀ (st : KeySt), DJ P rows st → ∀ k : ℕ,
    (∑ s : Fin L → KeyCand cb, if k ≤ AI P cb rows st (List.ofFn s) then (1 : ℝ) else 0) ≤
      (L.choose k : ℝ) * (v3 P cb : ℝ) ^ k * ((2 : ℝ) ^ (8 * cb)) ^ L /
        ((2 : ℝ) ^ (8 * cb)) ^ k := by
  have ak : (0 : ℝ) < (2 : ℝ) ^ (8 * cb) := by positivity
  induction L with
  | zero =>
    intro st _ k
    rcases Nat.eq_zero_or_pos k with rfl | ah
    · simp
    · simp only [List.ofFn_zero, AI]
      have : ¬ k ≤ 0 := by omega
      simp only [this, ite_false, Finset.sum_const_zero]
      positivity
  | succ L af =>
    intro st ab k
    rcases Nat.eq_zero_or_pos k with rfl | ah
    · simp only [zero_le, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.choose_zero_right, Nat.cast_one, pow_zero,
        div_one, one_mul]
      push_cast; rfl
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [bpQ]
    simp only [boQ, AI]
    have hstep : ∀ c : KeyCand cb,
        (∑ s : Fin L → KeyCand cb, if j + 1 ≤ (if xG P cb rows st c then 1 else 0) +
            AI P cb rows (keyStep P cb rows st c) (List.ofFn s) then (1 : ℝ) else 0) ≤
          if xG P cb rows st c then
            (L.choose j : ℝ) * (v3 P cb : ℝ) ^ j * ((2 : ℝ) ^ (8 * cb)) ^ L /
              ((2 : ℝ) ^ (8 * cb)) ^ j
          else (L.choose (j + 1) : ℝ) * (v3 P cb : ℝ) ^ (j + 1) *
              ((2 : ℝ) ^ (8 * cb)) ^ L / ((2 : ℝ) ^ (8 * cb)) ^ (j + 1) := by
      intro c
      have aa := U4 P cb rows ab c
      split_ifs with hr
      · refine le_trans (le_of_eq ?_) (af _ aa j)
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1; apply propext; omega
      · simpa using af _ aa (j + 1)
    refine (Finset.sum_le_sum fun c _ => hstep c).trans ?_
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have ag := bnJ P cb rows ab.1 (st := st)
    have an : ((Finset.univ.filter fun c : KeyCand cb => ¬ xG P cb rows st c).card : ℝ)
        ≤ (2 : ℝ) ^ (8 * cb) := by
      have := Finset.card_filter_le (Finset.univ : Finset (KeyCand cb))
        (fun c => ¬ xG P cb rows st c)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have al : ((Finset.univ.filter fun c : KeyCand cb => xG P cb rows st c).card : ℝ)
        ≤ v3 P cb := by exact_mod_cast ag
    have ai : 0 ≤ (L.choose j : ℝ) * (v3 P cb : ℝ) ^ j * ((2 : ℝ) ^ (8 * cb)) ^ L /
        ((2 : ℝ) ^ (8 * cb)) ^ j := by positivity
    have aj : 0 ≤ (L.choose (j + 1) : ℝ) * (v3 P cb : ℝ) ^ (j + 1) *
        ((2 : ℝ) ^ (8 * cb)) ^ L / ((2 : ℝ) ^ (8 * cb)) ^ (j + 1) := by positivity
    calc _ ≤ (v3 P cb : ℝ) * ((L.choose j : ℝ) * (v3 P cb : ℝ) ^ j *
              ((2 : ℝ) ^ (8 * cb)) ^ L / ((2 : ℝ) ^ (8 * cb)) ^ j) +
            (2 : ℝ) ^ (8 * cb) * ((L.choose (j + 1) : ℝ) * (v3 P cb : ℝ) ^ (j + 1) *
              ((2 : ℝ) ^ (8 * cb)) ^ L / ((2 : ℝ) ^ (8 * cb)) ^ (j + 1)) := by
          gcongr
      _ = ((L + 1).choose (j + 1) : ℝ) * (v3 P cb : ℝ) ^ (j + 1) *
            ((2 : ℝ) ^ (8 * cb)) ^ (L + 1) / ((2 : ℝ) ^ (8 * cb)) ^ (j + 1) := by
          rw [Nat.choose_succ_succ, Nat.cast_add]
          field_simp
          ring
theorem agP (L:ℕ):
 keyFail P cb L=(∑s:Fin L→KeyCand cb,
  if (keySampL P cb L s).isNone then (1:ℝ) else 0)/((2:ℝ)^(8*cb))^L:=by
 unfold keyFail
 rw [Gamgee.CPA.pr_bind_unif]
 unfold Gamgee.DFR.avg
 simp only [Gamgee.CPA.pr_pure,Fintype.card_fun,Fintype.card_fin]
 push_cast;rfl
theorem boA (P:Params) (cb R:ℕ) (ab:0<P.w):
 keyFail P cb (2*P.a*P.w+R)≤
  ((2*P.a*P.w+R).choose (R+1):ℝ)*U5 P cb^(R+1):=by
 rw [agP]
 have af:(0:ℝ)<((2:ℝ)^(8*cb))^(2*P.a*P.w+R):=by positivity
 rw [div_le_iff₀ af]
 have ag:=bpS P cb (2*P.a) (2*P.a*P.w+R) ([],[]) (NQ P _ ab) (R+1)
 refine le_trans (Finset.sum_le_sum fun s _=>?_) (ag.trans (le_of_eq ?_))
 ·by_cases aa:(keySampL P cb (2*P.a*P.w+R) s).isNone
  ·rw [if_pos aa,if_pos]
   exact boH P cb ab R _ (by simp) (Option.isNone_iff_eq_none.1 aa)
  ·rw [if_neg aa];split_ifs<;>norm_num
 ·unfold U5
  have ah:(0:ℝ)<(2:ℝ)^(8*cb):=by positivity
  rw [div_pow]
  field_simp
end
section
variable (P:Params) (cb rows:ℕ)
def uz (σ:Equiv.Perm (Fin P.n)) (p:ℕ):ℕ:=
 if h:p<P.n then (σ ⟨p,h⟩:ℕ) else p
theorem agX (σ:Equiv.Perm (Fin P.n)) (x:Fin P.n):uz P σ x=σ x:=by
 unfold uz;rw [dif_pos x.isLt]
theorem NR (σ:Equiv.Perm (Fin P.n)) {p:ℕ} (h:p<P.n):uz P σ p<P.n:=by
 unfold uz;rw [dif_pos h];exact (σ _).isLt
theorem agZ (σ : Equiv.Perm (Fin P.n)) (p : ℕ) : uz P σ⁻¹ (uz P σ p) = p := by
  by_cases h : p < P.n
  · have := agX P σ⁻¹ (σ ⟨p, h⟩)
    unfold uz at this ⊢
    rw [dif_pos h]
    rw [this]; simp
  · unfold uz; rw [dif_neg h, dif_neg h]
theorem agY (σ:Equiv.Perm (Fin P.n)):Function.Injective (uz P σ):=
 Function.LeftInverse.injective (agZ P σ)
theorem agl {c:ℕ} (af:c<keyThr P.n cb) {j:ℕ} (ag:j<P.n):
 c/P.n*P.n+j<keyThr P.n cb:=by
 unfold keyThr at*
 have aa:c/P.n<2^(8*cb)/P.n:=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm];exact af)
 have ab:(c/P.n+1)*P.n≤2^(8*cb)/P.n*P.n:=Nat.mul_le_mul_right _ aa
 rw [Nat.add_mul,Nat.one_mul] at ab
 omega
def wI (σ:Equiv.Perm (Fin P.n)) (c:KeyCand cb):KeyCand cb:=
 if h:(c:ℕ)<keyThr P.n cb then
  ⟨(c:ℕ)/P.n*P.n+uz P σ ((c:ℕ)%P.n),
   lt_of_lt_of_le (agl P cb h (NR P σ (F1 P cb h)))
    (boM P cb)⟩
 else c
theorem NM (σ:Equiv.Perm (Fin P.n)) {c:KeyCand cb} (h:(c:ℕ)<keyThr P.n cb):
 (wI P cb σ c:ℕ)=(c:ℕ)/P.n*P.n+uz P σ ((c:ℕ)%P.n):=by
 unfold wI;rw [dif_pos h]
theorem UY (σ:Equiv.Perm (Fin P.n)) {c:KeyCand cb}
 (h: ¬(c:ℕ)<keyThr P.n cb):wI P cb σ c=c:=by
 unfold wI;rw [dif_neg h]
theorem UX (σ:Equiv.Perm (Fin P.n)) (c:KeyCand cb):
 (wI P cb σ c:ℕ)<keyThr P.n cb↔(c:ℕ)<keyThr P.n cb:=by
 by_cases h:(c:ℕ)<keyThr P.n cb
 ·rw [NM P cb σ h]
  exact ⟨fun _=>h,fun _=>agl P cb h (NR P σ (F1 P cb h))⟩
 ·rw [UY P cb σ h]
theorem NL (σ:Equiv.Perm (Fin P.n)) {c:KeyCand cb} (h:(c:ℕ)<keyThr P.n cb):
 (wI P cb σ c:ℕ)%P.n=uz P σ ((c:ℕ)%P.n):=by
 rw [NM P cb σ h,Nat.add_comm,Nat.add_mul_mod_self_right,
  Nat.mod_eq_of_lt (NR P σ (F1 P cb h))]
theorem bnH (σ:Equiv.Perm (Fin P.n)) {c:KeyCand cb} (h:(c:ℕ)<keyThr P.n cb):
 (wI P cb σ c:ℕ)/P.n=(c:ℕ)/P.n:=by
 have ab:0<P.n:=by
  rcases Nat.eq_zero_or_pos P.n with aa|aa
  ·simp [keyThr,aa] at h
  ·exact aa
 rw [NM P cb σ h,Nat.add_comm,Nat.add_mul_div_right _ _ ab,
  Nat.div_eq_of_lt (NR P σ (F1 P cb h)),Nat.zero_add]
theorem bnI (σ : Equiv.Perm (Fin P.n)) (c : KeyCand cb) :
    wI P cb σ⁻¹ (wI P cb σ c) = c := by
  by_cases h : (c : ℕ) < keyThr P.n cb
  · have aa := (UX P cb σ c).2 h
    apply Fin.ext
    rw [NM P cb σ⁻¹ aa, NL P cb σ h, bnH P cb σ h, agZ,
      Nat.div_add_mod']
  · rw [UY P cb σ h, UY P cb σ⁻¹ h]
def gg (π:ℕ→Equiv.Perm (Fin P.n)) (st:KeySt):KeySt:=
 (st.1.mapIdx fun i l=>l.map (uz P (π i)),st.2.map (uz P (π st.1.length)))
@[simp] theorem Vw (π:ℕ→Equiv.Perm (Fin P.n)) (st:KeySt):
 (gg P π st).1.length=st.1.length:=by
 simp [gg]
theorem agS (π : ℕ → Equiv.Perm (Fin P.n)) (st : KeySt) (c : KeyCand cb) :
    keyStep P cb rows (gg P π st) (wI P cb (π st.1.length) c) =
      gg P π (keyStep P cb rows st c) := by
  by_cases aa : (c : ℕ) < keyThr P.n cb
  · have ag : (wI P cb (π st.1.length) c : ℕ) % P.n ∈ (gg P π st).2 ↔
        (c : ℕ) % P.n ∈ st.2 := by
      rw [NL P cb _ aa]; exact List.mem_map_of_injective (agY P _)
    have af : (gg P π st).2.length = st.2.length := by simp [gg]
    have ab := (UX P cb (π st.1.length) c).2 aa
    unfold keyStep
    simp only [ag, af, ab, aa, Vw, true_and]
    split_ifs with h1 h2
    · simp [gg, List.mapIdx_append_one, NL P cb _ aa]
    · simp [gg, NL P cb _ aa]
    · rfl
  · have ab : ¬(wI P cb (π st.1.length) c : ℕ) < keyThr P.n cb :=
      fun h => aa ((UX P cb _ c).1 h)
    rw [U6 P cb rows (fun h => ab h.2.1), U6 P cb rows (fun h => aa h.2.1)]
def yB (π : ℕ → Equiv.Perm (Fin P.n)) : KeySt → List (KeyCand cb) → List (KeyCand cb)
 | _, [] => []
 | st, c :: aa => wI P cb (π st.1.length) c :: yB π (keyStep P cb rows st c) aa
theorem agW (π:ℕ→Equiv.Perm (Fin P.n)) (st:KeySt) (aa:List (KeyCand cb)):
 (yB P cb rows π st aa).length=aa.length:=by
 induction aa generalizing st with
 |nil=>rfl
 |cons c aa ab=>simp [yB,ab]
theorem bn7 (π:ℕ→Equiv.Perm (Fin P.n)) (st:KeySt) (aa:List (KeyCand cb)):
 (yB P cb rows π st aa).foldl (keyStep P cb rows) (gg P π st)=
  gg P π (aa.foldl (keyStep P cb rows) st):=by
 induction aa generalizing st with
 |nil=>rfl
 |cons c aa ab=>simp only [yB,List.foldl,agS,ab]
theorem agT (π:ℕ→Equiv.Perm (Fin P.n)) (st:KeySt) (aa:List (KeyCand cb)):
 yB P cb rows (fun i=>(π i)⁻¹) (gg P π st) (yB P cb rows π st aa)=aa:=by
 induction aa generalizing st with
 |nil=>rfl
 |cons c aa ab=>
  simp only [yB,Vw,bnI,agS,ab]
def IX (L:ℕ) (π:ℕ→Equiv.Perm (Fin P.n)) (s:Fin L→KeyCand cb):Fin L→KeyCand cb:=
 fun i=>(yB P cb (2*P.a) π ([],[]) (List.ofFn s))[(i:ℕ)]'(by
  rw [agW,List.length_ofFn];exact i.isLt)
theorem U7 (L:ℕ) (π:ℕ→Equiv.Perm (Fin P.n)) (s:Fin L→KeyCand cb):
 List.ofFn (IX P cb L π s)=yB P cb (2*P.a) π ([],[]) (List.ofFn s):=by
 apply List.ext_getElem
 ·rw [agW,List.length_ofFn,List.length_ofFn]
 ·intro i aa ab;simp [IX]
theorem boN (L:ℕ) (π:ℕ→Equiv.Perm (Fin P.n)):
 Function.Injective (IX P cb L π):=by
 intro s af h
 have aa:=congrArg List.ofFn h
 rw [U7,U7] at aa
 have ab:=congrArg (yB P cb (2*P.a) (fun i=>(π i)⁻¹) (gg P π ([],[]))) aa
 rw [agT,agT] at ab
 exact List.ofFn_injective ab
theorem boI (L:ℕ) (π:ℕ→Equiv.Perm (Fin P.n)) (s:Fin L→KeyCand cb):
 keyRun P cb (2*P.a) (List.ofFn (IX P cb L π s))=
  gg P π (keyRun P cb (2*P.a) (List.ofFn s)):=by
 unfold keyRun
 rw [U7]
 have e:gg P π ([],[])=([],[]):=by simp [gg]
 have h:=bn7 P cb (2*P.a) π ([],[]) (List.ofFn s)
 rw [e] at h
 exact h
theorem bpT (σ : Equiv.Perm (Fin P.n)) (l : List ℕ) :
 supVec P.n (l.map (uz P σ)) = fun j => supVec P.n l (σ⁻¹ j) := by
 funext j
 have aa : (j : ℕ) = uz P σ (σ⁻¹ j : Fin P.n) := by rw [agX]; simp
 have ab : (j : ℕ) ∈ l.map (uz P σ) ↔ ((σ⁻¹ j : Fin P.n) : ℕ) ∈ l := by
  rw [aa, List.mem_map_of_injective (agY P σ)]
 unfold supVec
 simp only [ab]
theorem Vy (σ : Equiv.Perm (Fin P.n)) (v : Fin P.n → ZMod 2) :
 wt (fun j => v (σ⁻¹ j)) = wt v := by
 unfold wt
 rw [Finset.card_filter, Finset.card_filter]
 exact Equiv.sum_comp σ⁻¹ (fun k => if v k ≠ 0 then 1 else 0)
def NU (σ : Equiv.Perm (Fin P.n)) (v : WVec (Fin P.n) P.w) : WVec (Fin P.n) P.w :=
 ⟨fun j => v.1 (σ⁻¹ j), (Vy P σ v.1).trans v.2⟩
def DP (π:ℕ→Equiv.Perm (Fin P.n)) (k:KeyRows P×KeyRows P):KeyRows P×KeyRows P:=
 (fun i=>NU P (π i) (k.1 i),fun i=>NU P (π (P.a+i)) (k.2 i))
theorem Vx (π : ℕ → Equiv.Perm (Fin P.n)) (st : KeySt) (i : ℕ)
 (aa : i < (gg P π st).1.length) :
 supVec P.n ((gg P π st).1[i]) =
  fun j => supVec P.n (st.1[i]'(by simpa using aa)) ((π i)⁻¹ j) := by
 simp only [gg, List.getElem_mapIdx]
 exact bpT P (π i) _
theorem boF (π:ℕ→Equiv.Perm (Fin P.n)) (st:KeySt):
 keyOut P (gg P π st)=(keyOut P st).map (DP P π):=by
 have ab:((gg P π st).1.length=2*P.a∧ ∀(i:ℕ) (aa:i<(gg P π st).1.length),
  wt (supVec P.n (gg P π st).1[i])=P.w)↔
  (st.1.length=2*P.a∧ ∀(i:ℕ) (aa:i<st.1.length),wt (supVec P.n st.1[i])=P.w):=by
  simp only [Vw]
  refine and_congr_right fun _=>forall_congr' fun i=>?_
  exact ⟨fun h aa=>by rw [←h (by simpa using aa),Vx,Vy],
   fun h aa=>by rw [Vx,Vy];exact h _⟩
 unfold keyOut
 by_cases h:st.1.length=2*P.a∧ ∀(i:ℕ) (aa:i<st.1.length),
  wt (supVec P.n st.1[i])=P.w
 ·rw [dif_pos (ab.2 h),dif_pos h]
  simp only [Option.map_some,Option.some.injEq,DP,Prod.mk.injEq]
  constructor<;>funext i<;>apply Subtype.ext<;>simp only [NU]<;>rw [Vx]
 ·rw [dif_neg (fun af=>h (ab.1 af)),dif_neg h];rfl
theorem boL (L:ℕ) (π:ℕ→Equiv.Perm (Fin P.n)) (s:Fin L→KeyCand cb):
 keySampL P cb L (IX P cb L π s)=(keySampL P cb L s).map (DP P π):=by
 unfold keySampL
 rw [boI,boF]
theorem agE (v ab : WVec (Fin P.n) P.w) : ∃ σ : Equiv.Perm (Fin P.n), NU P σ v = ab := by
  have ah : Fintype.card {j // v.1 j ≠ 0} = Fintype.card {j // ab.1 j ≠ 0} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact v.2.trans ab.2.symm
  let e := Fintype.equivOfCardEq ah
  have af : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  refine ⟨e.extendSubtype, Subtype.ext (funext fun j => ?_)⟩
  show v.1 (e.extendSubtype⁻¹ j) = ab.1 j
  obtain ⟨x, rfl⟩ := e.extendSubtype.surjective j
  have ai : e.extendSubtype⁻¹ (e.extendSubtype x) = x := by simp
  rw [ai]
  by_cases aa : v.1 x ≠ 0
  · exact (af _ aa).trans (af _ (e.extendSubtype_mem x aa)).symm
  · have ag := e.extendSubtype_not_mem x aa
    rw [not_not] at aa ag
    rw [aa, ag]
theorem agD (k aa:KeyRows P×KeyRows P): ∃π,DP P π k=aa:=by
 choose ai ag using fun i=>agE P (k.1 i) (aa.1 i)
 choose ah af using fun i=>agE P (k.2 i) (aa.2 i)
 refine ⟨fun i=>if h:i<P.a then ai ⟨i,h⟩
  else if ab:i-P.a<P.a then ah ⟨i-P.a,ab⟩ else 1,?_⟩
 obtain ⟨aj,al⟩:=k
 obtain ⟨ak,an⟩:=aa
 simp only [DP,Prod.mk.injEq]
 constructor
 ·funext i
  rw [dif_pos i.isLt]
  exact ag i
 ·funext i
  rw [dif_neg (by omega),dif_pos (by omega)]
  convert af i using 3
  ext;simp
noncomputable def zB (L:ℕ) (k:KeyRows P×KeyRows P):ℝ:=
 ∑s:Fin L→KeyCand cb,if keySampL P cb L s=some k then (1:ℝ) else 0
theorem agO (L:ℕ) (π:ℕ→Equiv.Perm (Fin P.n)) (k:KeyRows P×KeyRows P):
 zB P cb L k≤zB P cb L (DP P π k):=by
 unfold zB
 rw [←(Finite.injective_iff_bijective.1 (boN P cb L π)).sum_comp
  (fun s=>if keySampL P cb L s=some (DP P π k) then (1:ℝ) else 0)]
 refine Finset.sum_le_sum fun s _=>?_
 rw [boL]
 by_cases h:keySampL P cb L s=some k
 ·rw [if_pos h,if_pos (by rw [h];rfl)]
 ·rw [if_neg h];split_ifs<;>norm_num
theorem boy (L:ℕ) (k aa:KeyRows P×KeyRows P):
 zB P cb L k=zB P cb L aa:=by
 obtain ⟨π,ab⟩:=agD P k aa
 obtain ⟨ag,af⟩:=agD P aa k
 refine le_antisymm ?_ ?_
 ·have:=agO P cb L π k;rwa [ab] at this
 ·have:=agO P cb L ag aa;rwa [af] at this
theorem bpR (L:ℕ):
 ∑k,zB P cb L k=((2:ℝ)^(8*cb))^L-
  ∑s:Fin L→KeyCand cb,if (keySampL P cb L s).isNone then (1:ℝ) else 0:=by
 unfold zB
 rw [Finset.sum_comm]
 have aa: ∑_s:Fin L→KeyCand cb,(1:ℝ)=((2:ℝ)^(8*cb))^L:=by
  simp [Finset.card_univ,Fintype.card_fin]
 rw [←aa,←Finset.sum_sub_distrib]
 refine Finset.sum_congr rfl fun s _=>?_
 cases keySampL P cb L s with
 |none=>simp
 |some ab=>simp
theorem boK (P:Params) (cb L:ℕ):KeySampExact P cb L:=by
 intro k
 have ai:(0:ℝ)<(Fintype.card (KeyRows P):ℝ):=by
  exact_mod_cast Fintype.card_pos_iff.2 ⟨k.1⟩
 have ah:(0:ℝ)<((2:ℝ)^(8*cb))^L:=by positivity
 have aa:=bpR P cb L
 rw [Finset.sum_congr rfl (fun ag _=>boy P cb L ag k),Finset.sum_const,
  Finset.card_univ,Fintype.card_prod,nsmul_eq_mul] at aa
 have af:pr ((unif (Fin L→KeyCand cb)).bind fun s=>
  PMF.pure (decide (keySampL P cb L s=some k)))=
  zB P cb L k/((2:ℝ)^(8*cb))^L:=by
  rw [Gamgee.CPA.pr_bind_unif]
  unfold Gamgee.DFR.avg zB
  simp only [Gamgee.CPA.pr_pure,Fintype.card_fun,Fintype.card_fin,decide_eq_true_eq]
  push_cast;rfl
 rw [af,agP]
 have ab:zB P cb L k=(((2:ℝ)^(8*cb))^L-
  ∑s:Fin L→KeyCand cb,if (keySampL P cb L s).isNone then (1:ℝ) else 0)/
  (Fintype.card (KeyRows P):ℝ)^2:=by
  rw [eq_div_iff (by positivity),←aa];push_cast;ring
 rw [ab]
 field_simp
end
end Gamgee.Fam
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
noncomputable def vu:ℝ:=493*98/(500*49152)
noncomputable def zt:ℝ:=20535150294209459030516833242282275063548/2^160
theorem bkj:Nat.choose 40 9=273438880:=by decide
set_option exponentiation.threshold 2000000 in
theorem bkD:
 273438880^1000*20535150294209459030516833242282275063548^9000*2^206736≤
  2^1440000:=Nat.le_of_ble_eq_true rfl
theorem bk0 (N R B:ℝ):(N*(R/B)^9)^1000=N^1000*R^9000/B^9000:=by
 ring
theorem bkA:
 (Nat.choose 40 9:ℝ)*zt^9≤(2:ℝ)^(-(206736:ℝ)/1000):=by
 rw [bkj]
 push_cast
 have ag:0<(2:ℝ)^(-(206736:ℝ)/1000):=Real.rpow_pos_of_pos (by norm_num) _
 have af:0≤(273438880:ℝ)*zt^9:=by unfold zt;positivity
 rw [←pow_le_pow_iff_left₀ af ag.le (by norm_num:(1000:ℕ)≠0)]
 have ab:((2:ℝ)^(-(206736:ℝ)/1000))^(1000:ℕ)=1/2^(206736:ℕ):=by
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg,Real.rpow_natCast]
 rw [ab]
 have aa:((273438880:ℝ)*zt^9)^(1000:ℕ)=
  (273438880^1000*20535150294209459030516833242282275063548^9000:ℕ)/
   (2^1440000:ℕ):=by
  unfold zt
  rw [bk0,←pow_mul]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.reduceMul]
 rw [aa,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
 have:=bkD
 exact_mod_cast (by push_cast;exact_mod_cast this:
  ((273438880^1000*20535150294209459030516833242282275063548^9000:ℕ):ℝ)*
   (2:ℝ)^(206736:ℕ)≤((2^1440000:ℕ):ℝ))
end Gamgee.DFR
end
section
namespace Gamgee.DFR.dI
def cI:Nat:=2^512
def SW:Nat:=cI-1
theorem yj:0<cI:=Nat.two_pow_pos 512
theorem bgF:SW=cI-1:=rfl
attribute [irreducible] cI SW
def dv (a b:Nat):Nat:=(a*b+SW)/cI
def uO (a b:Nat):Nat:=a*b/cI
def uN (a b:Nat):Nat:=(a*cI+(b-1))/b
def Ff (a b:Nat):Nat:=a*cI/b
def um (n d:Nat):Nat:=(n*cI+(d-1))/d
def BI (n d:Nat):Nat:=n*cI/d
def Fl : Nat → Nat → Nat → Nat
 | 0, _, _ => cI
 | f + 1, a, n =>
  bif n == 0 then cI
  else bif n % 2 == 1 then dv a (Fl f (dv a a) (n / 2)) else Fl f (dv a a) (n / 2)
def At : Nat → Nat → Nat → Nat
 | 0, _, _ => cI
 | f + 1, a, n =>
  bif n == 0 then cI
  else bif n % 2 == 1 then uO a (At f (uO a a) (n / 2)) else At f (uO a a) (n / 2)
def d7 (a n:Nat):Nat:=Fl 20 a n
def ie (a n:Nat):Nat:=At 20 a n
def LW (n : Nat) : Nat → Nat
 | 0 => 1
 | k + 1 => (n - k) * LW n k
def LX : Nat → Nat
 | 0 => 1
 | k + 1 => (k + 1) * LX k
def vT (n k:Nat):Nat:=LW n k/LX k
def fE:Nat:=48314
def dN:Nat:=24576000
def zh:Nat:=49152
def xo:Nat:=98
def w2:Nat:=196
def L5:Nat:=98304
def H4:Nat:=98108
def uQ (l:Nat):Nat:=BI (dN^(w2-l)-(dN-2*fE)^(w2-l)) (2*dN^(w2-l))
def uP (l:Nat):Nat:=um (dN^(w2-l)-(dN-2*fE)^(w2-l)) (2*dN^(w2-l))
def Di (t p:Nat):Nat:=cI+(t-100)*p/100
def Ao (t p:Nat):Nat:=cI+((t-100)*p+99)/100
def Fr (t aa ab:Nat):Nat:=uN (dv ((t*ab+99)/100) (cI-aa)) (uO (Di t aa) (Di t aa))
def Fs (t ab aa:Nat):Nat:=Ff (uO (t*ab/100) (cI-aa)) (dv (Ao t aa) (Ao t aa))
def L9 (ab aa:Nat):Nat:=
 ((List.range 49).map fun i=>
  (vT 96 (2*i)*vT (2*i) i)*dv (d7 aa (2*i)) (d7 (cI-2*ab) (96-2*i))).sum
def SX (ab aa:Nat):Nat:=
 ((List.range 49).map fun i=>
  (vT 96 (2*i)*vT (2*i) i)*uO (ie ab (2*i)) (ie (cI-2*aa) (96-2*i))).sum
structure Dh where
 base:Nat
 L:Nat
 R:Nat
 hf:List Nat
 ok:Bool
def Mf (T t:Nat):Nat:=min (Fs t (uQ T) (uP T)) (Fs t (uQ 0) (uP 0))
def Ia (T t:Nat):Nat:=min (Fr t (uQ T) (uP T)) (Fr t (uQ 0) (uP 0))
def S_ (T t:Nat):Nat:=
 min (Fs t (cI-uP T) (cI-uQ T)) (Fs t (cI-uP 0) (cI-uQ 0))
def Mg (T t:Nat):Nat:=
 min (Fr t (cI-uP T) (cI-uQ T)) (Fr t (cI-uP 0) (cI-uQ 0))
def SS (T t:Nat):Nat:=SX (Mf T t) (Ia T t)
def L2 (T t:Nat):Nat:=L9 (Mf T t) (Ia T t)
def acT (T t:Nat):Nat:=L9 (S_ T t) (Mg T t)
def HW (T t e:Nat):Nat:=uN (dv (max cI e) (Ao t (cI-uQ T))) (Di t (uQ T))
def HU (t:Nat):Nat:=uN (Ao t (uP 1)) (Di t (uQ 0))
def SA (T t:Nat):Nat:=
 dv (uN (d7 (Ao t (uP 0)) 192) (BI (t^96) (100^96)))
  (min cI ((L2 T t*t+(t-101))/(t-100)))
def SL (T t e:Nat):List Nat:=(List.range 28).map fun h=>
 bif h<2 then cI else dv (d7 (HU t) h) (um (dN-fE) dN+dv (um fE dN) (d7 (HW T t e) h))
def L6 (T t e : Nat) : Bool :=
 (uN (acT T t) (SS T t) ≤ ie e 192) && (uP 0 ≤ cI) && (uP T ≤ cI) &&
  (2 * Ia T t ≤ cI) && (2 * Mg T t ≤ cI) && (0 < SS T t) && (100 < t)
def iq (T t e:Nat):Dh:=⟨SA T t,HU t,HW T t e,SL T t e,L6 T t e⟩
def An (u:Nat):Nat:=
 ((List.range (min u xo+1)).map fun h=>
  bif xo-h≤zh-u then
   um (vT (zh-u) (xo-h)*dN^u) (vT zh xo*fE^h*(dN-fE)^(u-h))
  else 0).foldl max 0
def zi:List (Nat×Nat×Nat):=
 (List.range 10).flatMap fun a=>(List.range 10).flatMap fun b=>(List.range 10).map fun c=>(a,b,c)
def Dm:List Nat:=zi.map fun p=>p.1+p.2.1+p.2.2
def ew (m h:Nat):Nat:=vT m h*98^h*49054^(m-h)
def uM (j:Nat) (p:Nat×Nat×Nat):Nat:=bif j==0 then p.1 else bif j==1 then p.2.1 else p.2.2
def zl:List Nat:=zi.map fun p=>um (ew 9 p.1*ew 9 p.2.1*ew 9 p.2.2) (49152^27)
def xk (j:Nat):List Nat:=zi.map fun p=>
 um (ew 9 p.1*ew 9 p.2.1*ew 9 p.2.2*(9-uM j p)*49152) (49152^27*9*49054)
def xl (j:Nat):List Nat:=zi.map fun p=>
 um (ew 9 p.1*ew 9 p.2.1*ew 9 p.2.2*uM j p*49152) (49152^27*9*98)
def uj (τ:Nat) (p:Nat×Nat×Nat):Nat:=
 (bif τ%2==1 then p.1 else 0)+(bif τ/2%2==1 then p.2.1 else 0)+
  (bif τ/4%2==1 then p.2.2 else 0)
def xg (aa:List Nat) (ag:List Nat) (D:Nat):List Nat:=
 let ai:=(List.range 8).filter fun τ=>τ !=0&&aa.getD τ 0 !=0
 let ah:=ai.map fun τ=>(τ,(List.range 28).map fun h=>
  bif h<2 then cI else d7 (ag.getD h 0) (aa.getD τ 0))
 zi.map fun p=>
  bif p.1+p.2.1+p.2.2≤D then
   max cI (ah.foldl (fun af ab=>dv af (ab.2.getD (uj ab.1 p) 0)) cI)
  else cI
def SE {α : Type} : List α → List (List α)
 | a0 :: aa :: ab :: af :: ag :: ah :: ai :: aj :: ak :: al :: an =>
  [a0, aa, ab, af, ag, ah, ai, aj, ak, al] :: SE an
 | _ => []
def ac6 : List Nat → List Nat
 | [] => []
 | a :: l => a :: (ac6 l).map (max a)
def ac8 : List (List Nat) → List (List Nat)
 | [] => []
 | r :: aa => r :: (ac8 aa).map (List.zipWith max r)
def ac7 : List (List (List Nat)) → List (List (List Nat))
 | [] => []
 | r :: aa => r :: (ac7 aa).map (List.zipWith (List.zipWith max) r)
def H6 (F:List Nat):List Nat:=
 ((ac7 ((SE ((SE F).map ac6)).map ac8)).map List.flatten).flatten
def HX (F G:List Nat):Bool:=
 (List.zipWith (fun f g=>f≤g&&cI≤g) F G).all id&&
 ((List.range 1000).zip (List.zip G (G.drop 1))).all (fun x=>(x.1+1)%10==0||x.2.1≤x.2.2)&&
 ((List.range 1000).zip (List.zip G (G.drop 10))).all (fun x=>(x.1+10)/10%10==0||x.2.1≤x.2.2)&&
 (List.zip G (G.drop 100)).all (fun x=>x.1≤x.2)&&
 G.length==1000
structure BF where
 pm:List Nat
 p0:Nat→List Nat
 p1:Nat→List Nat
def zk (P:Nat→Bool) (aa:List Nat):Nat:=
 ((List.zip Dm aa).map fun x=>bif P x.1 then x.2 else 0).sum
def Mi (dl1 Z s:Nat):Nat:=
 bif dl1==0 then d7 Z L5 else dv (d7 Z (L5-1)) (L5*s)
def LS (aa dl1 C A B af ag:Nat):Nat:=
 let ah:=max cI (uN (aa*A) ((w2-aa)*B))
 let ab:=max cI (Ff (aa*A) ((w2-aa)*B))
 let Z:=A+dv B ah
 bif dl1==0 then
  9*uN (dv (d7 C H4) (d7 Z w2)) (ie ab aa)
 else
  9*(uN (dv (H4*af) (dv (d7 C (H4-1)) (d7 Z w2))) (ie ab aa)+
   uN (dv (w2*ag) (dv (d7 C H4) (d7 Z (w2-1)))) (ie ab (aa-1)))
def Fj (W:BF) (G:List Nat) (ab dl1:Nat):Nat:=
 bif ab==0 then
  let aa:=List.zipWith dv W.pm G
  Mi dl1 aa.sum (zk (fun g=>dl1≤g) aa)
 else
  ((List.range 3).map fun j=>
   let p0:=List.zipWith dv (W.p0 j) G
   let p1:=List.zipWith dv (W.p1 j) G
   LS ab dl1 p0.sum (zk (fun g=>g==1) p1) (zk (fun g=>1<g) p1)
    (zk (fun g=>dl1≤g) p0) (zk (fun g=>dl1≤g) p1)).sum
structure SR where
 val:Nat
 ok:Bool
def ada (W:BF) (ab:List Nat) (af T dl1 D t e:Nat):SR:=
 let aa:=iq T t e
 let F:=xg ab aa.hf D
 let G:=H6 F
 {val:=dv (d7 aa.base 9) (Fj W G af dl1),ok:=aa.ok&&HX F G}
def fQ (W:BF) (aa:List Nat) (ab T dl1 D t e v:Nat):Bool:=
 match ada W aa ab T dl1 D t e with
 |⟨x,b⟩=>x==v&&b
def acS:List (Nat×Nat):=[(0,22),(23,42),(43,72),(73,132),(133,196)]
def acF:List (Nat×Nat):=[(0,7),(8,12),(13,18),(19,27)]
def HT (ag:List Nat) (aa ab af:Nat):Nat:=
 ((List.range 8).map fun τ=>
  let k:=τ%2+τ/2%2+τ/4%2
  bif k==0 then cI else d7 (bif k==1 then aa else bif k==2 then ab else af) (2*ag.getD τ 0)).foldl dv cI
end Gamgee.DFR.dI
end
section
namespace Gamgee.DFR.dI
@[irreducible] noncomputable def cv (a:ℕ):ℝ:=(a:ℝ)/(cI:ℝ)
theorem mh:(0:ℝ)<(cI:ℝ):=by exact_mod_cast yj
theorem gK (a:ℕ):0≤cv a:=by unfold cv;exact div_nonneg (Nat.cast_nonneg _) mh.le
theorem fj:cv cI=1:=by unfold cv;exact div_self mh.ne'
theorem S6:cv 0=0:=by simp [cv]
theorem xi {a b:ℕ} (h:a≤b):cv a≤cv b:=by
 unfold cv;exact div_le_div_of_nonneg_right (by exact_mod_cast h) mh.le
theorem ac5 {a b:ℕ}:cv a≤cv b↔a≤b:=by
 unfold cv;rw [div_le_div_iff_of_pos_right mh];exact Nat.cast_le
theorem bgU {a b:ℕ}:cv a<cv b↔a<b:=by
 unfold cv;rw [div_lt_div_iff_of_pos_right mh];exact Nat.cast_lt
theorem S5 {a:ℕ} (h:0<a):0<cv a:=by unfold cv;exact div_pos (by exact_mod_cast h) mh
theorem Dq (a b:ℕ):cv (a+b)=cv a+cv b:=by unfold cv;push_cast;ring
theorem xj (k a:ℕ):cv (k*a)=k*cv a:=by unfold cv;push_cast;ring
theorem BJ {a b:ℕ} (h:b≤a):cv (a-b)=cv a-cv b:=by
 unfold cv;rw [Nat.cast_sub h];ring
theorem Mc (a b:ℕ):cv (max a b)=max (cv a) (cv b):=by
 rcases le_total a b with h|h
 ·rw [max_eq_right h,max_eq_right (xi h)]
 ·rw [max_eq_left h,max_eq_left (xi h)]
theorem H_ (a b:ℕ):cv (min a b)=min (cv a) (cv b):=by
 rcases le_total a b with h|h
 ·rw [min_eq_left h,min_eq_left (xi h)]
 ·rw [min_eq_right h,min_eq_right (xi h)]
theorem H9 (l:List ℕ):cv l.sum=(l.map cv).sum:=by
 induction l with
 |nil=>simp [S6]
 |cons a l aa=>simp [Dq,aa]
theorem bf5 (x d:ℕ) (aa:0<d):x≤(x+(d-1))/d*d:=by
 have:=Nat.lt_div_mul_add (a:=x+(d-1)) aa
 omega
theorem bgp (x d:ℕ):x/d*d≤x:=Nat.div_mul_le_self x d
theorem LQ (x d:ℕ) (aa:0<d):(x:ℝ)/d≤(((x+(d-1))/d:ℕ):ℝ):=by
 rw [div_le_iff₀ (by exact_mod_cast aa)]
 exact_mod_cast bf5 x d aa
theorem LY (x d:ℕ) (aa:0<d):(((x/d:ℕ)):ℝ)≤(x:ℝ)/d:=by
 rw [le_div_iff₀ (by exact_mod_cast aa)]
 exact_mod_cast bgp x d
theorem L4 (a b:ℕ):cv a*cv b≤cv (dv a b):=by
 have h:=LQ (a*b) cI yj
 unfold dv cv;rw [bgF]
 rw [div_mul_div_comm,←div_div];push_cast at h⊢
 exact div_le_div_of_nonneg_right h mh.le
theorem bgE (a b:ℕ):cv (uO a b)≤cv a*cv b:=by
 have h:=LY (a*b) cI yj
 unfold uO cv
 rw [div_mul_div_comm,←div_div];push_cast at h⊢
 exact div_le_div_of_nonneg_right h mh.le
theorem acI (a b:ℕ) (aa:0<b):cv a/cv b≤cv (uN a b):=by
 have h:=LQ (a*cI) b aa
 unfold uN cv
 have e:(a:ℝ)/cI/(b/cI)=((a*cI:ℕ):ℝ)/(b:ℕ)/cI:=by
  have:=mh.ne';push_cast;field_simp
 rw [e]
 exact div_le_div_of_nonneg_right h mh.le
theorem acH (a b:ℕ) (aa:0<b):cv (Ff a b)≤cv a/cv b:=by
 have h:=LY (a*cI) b aa
 unfold Ff cv
 have e:(a:ℝ)/cI/(b/cI)=((a*cI:ℕ):ℝ)/(b:ℕ)/cI:=by
  have:=mh.ne';push_cast;field_simp
 rw [e]
 exact div_le_div_of_nonneg_right h mh.le
theorem Do (n d:ℕ) (aa:0<d):(n:ℝ)/d≤cv (um n d):=by
 have h:=LQ (n*cI) d aa
 unfold um cv
 have e:(n:ℝ)/d=((n*cI:ℕ):ℝ)/(d:ℕ)/cI:=by
  have:=mh.ne';push_cast;field_simp
 rw [e]
 exact div_le_div_of_nonneg_right h mh.le
theorem ac3 (n d:ℕ) (aa:0<d):cv (BI n d)≤(n:ℝ)/d:=by
 have h:=LY (n*cI) d aa
 unfold BI cv
 have e:(n:ℝ)/d=((n*cI:ℕ):ℝ)/(d:ℕ)/cI:=by
  have:=mh.ne';push_cast;field_simp
 rw [e]
 exact div_le_div_of_nonneg_right h mh.le
theorem uk {x y:ℝ} {a b:ℕ} (ag:0≤x) (af:0≤y) (aa:x≤cv a) (ab:y≤cv b):
 x*y≤cv (dv a b):=
 (mul_le_mul aa ab af (gK _)).trans (L4 a b)
theorem HZ {x y:ℝ} {a b:ℕ} (aa:cv a≤x) (ab:cv b≤y):
 cv (uO a b)≤x*y:=
 (bgE a b).trans (mul_le_mul aa ab (gK _) ((gK _).trans aa))
theorem Dn {x y:ℝ} {a b:ℕ} (ah:0≤x) (af:x≤cv a) (ag:cv b≤y) (aa:0<b):
 x/y≤cv (uN a b):=by
 have ab:0<cv b:=S5 aa
 calc x/y≤cv a/cv b:=div_le_div₀ (gK _) af ab ag
  _≤_:=acI a b aa
theorem bgh {x y:ℝ} {a b:ℕ} (aa:cv a≤x) (ag:0<y) (af:y≤cv b) (ab:0<b):
 cv (Ff a b)≤x/y:=
 (acH a b ab).trans (div_le_div₀ ((gK _).trans aa) aa ag af)
theorem acZ : ∀ (f a n : ℕ) (x : ℝ), 0 ≤ x → x ≤ cv a → n < 2 ^ f → x ^ n ≤ cv (Fl f a n)
  | 0, a, n, x, _, _, ab => by
    have : n = 0 := by simpa using ab
    subst this; simp [Fl, fj]
  | f + 1, a, n, x, aa, ag, ab => by
    unfold Fl
    by_cases ah : n = 0
    · subst ah; simp [fj]
    have al : x * x ≤ cv (dv a a) := uk aa aa ag ag
    have ak : n / 2 < 2 ^ f := by rw [pow_succ] at ab; omega
    have aj := acZ f (dv a a) (n / 2) (x * x) (mul_nonneg aa aa) al ak
    have ai : x ^ n = x ^ (n % 2) * (x * x) ^ (n / 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
    rw [show (n == 0) = false by simpa using ah, Bool.cond_false]
    by_cases af : n % 2 = 1
    · rw [show (n % 2 == 1) = true by simpa using af, Bool.cond_true]
      rw [ai, af, pow_one]
      exact uk aa (pow_nonneg (mul_nonneg aa aa) _) ag aj
    · have : n % 2 = 0 := by omega
      rw [show (n % 2 == 1) = false by simpa using af, Bool.cond_false]
      rw [ai, this, pow_zero, one_mul]
      exact aj
theorem acX : ∀ (f a n : ℕ) (x : ℝ), cv a ≤ x → n < 2 ^ f → cv (At f a n) ≤ x ^ n
  | 0, a, n, x, _, ab => by
    have : n = 0 := by simpa using ab
    subst this; simp [At, fj]
  | f + 1, a, n, x, aa, ab => by
    unfold At
    by_cases ag : n = 0
    · subst ag; simp [fj]
    have al : 0 ≤ x := (gK _).trans aa
    have ak : cv (uO a a) ≤ x * x := HZ aa aa
    have aj : n / 2 < 2 ^ f := by rw [pow_succ] at ab; omega
    have ai := acX f (uO a a) (n / 2) (x * x) ak aj
    have ah : x ^ n = x ^ (n % 2) * (x * x) ^ (n / 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
    rw [show (n == 0) = false by simpa using ag, Bool.cond_false]
    by_cases af : n % 2 = 1
    · rw [show (n % 2 == 1) = true by simpa using af, Bool.cond_true]
      rw [ah, af, pow_one]
      exact HZ aa ai
    · have : n % 2 = 0 := by omega
      rw [show (n % 2 == 1) = false by simpa using af, Bool.cond_false]
      rw [ah, this, pow_zero, one_mul]
      exact ai
theorem vU {x:ℝ} {a:ℕ} (n:ℕ) (af:0≤x) (ab:x≤cv a) (aa:n<2^20):
 x^n≤cv (d7 a n):=acZ 20 a n x af ab aa
theorem Ma {x:ℝ} {a:ℕ} (n:ℕ) (ab:cv a≤x) (aa:n<2^20):
 cv (ie a n)≤x^n:=acX 20 a n x ab aa
theorem L3 {a b : ℕ} (aa : cI ≤ a) (ab : cI ≤ b) : cI ≤ uO a b := by
 unfold uO
 rw [Nat.le_div_iff_mul_le yj]
 exact Nat.mul_le_mul aa ab
theorem acY : ∀ (f a n : ℕ), cI ≤ a → cI ≤ At f a n
  | 0, a, n, _ => by unfold At; exact Nat.le_refl _
  | f + 1, a, n, aa => by
    unfold At
    have ab := acY f (uO a a) (n / 2) (L3 aa aa)
    cases n == 0
    · cases n % 2 == 1
      · rw [Bool.cond_false, Bool.cond_false]; exact ab
      · rw [Bool.cond_false, Bool.cond_true]; exact L3 aa ab
    · rw [Bool.cond_true]
theorem SY {a:ℕ} (n:ℕ) (aa:cI≤a):0< ie a n:=
 lt_of_lt_of_le yj (acY 20 a n aa)
end Gamgee.DFR.dI
end
section
namespace Gamgee.DFR.dI
open Gamgee.DFR Finset
attribute [local irreducible] Mpk v0 v1 Vt bt pl Ech Rch Lch base
noncomputable def cN:ℝ:=(fE:ℝ)/dN
theorem BE:fE=48314:=rfl
theorem yi:dN=24576000:=rfl
theorem S2:0<cN:=by unfold cN;rw [BE,yi];norm_num
theorem SZ:cN<1/2:=by unfold cN;rw [BE,yi];norm_num
theorem Fh (f:ℕ→ℝ) (n:ℕ):
 ((List.range n).map f).sum= ∑i∈Finset.range n,f i:=by
 induction n with
 |zero=>simp
 |succ n aa=>rw [List.range_succ,List.map_append,List.sum_append,aa,Finset.sum_range_succ];simp
theorem bgg (n k:ℕ):LW n k=n.descFactorial k:=by
 induction k with
 |zero=>rfl
 |succ k aa=>simp [LW,Nat.descFactorial_succ,aa]
theorem bgm (k:ℕ):LX k=k.factorial:=by
 induction k with
 |zero=>rfl
 |succ k aa=>simp [LX,Nat.factorial_succ,aa]
theorem Dj (n k:ℕ):vT n k=n.choose k:=by
 rw [vT,bgg,bgm,Nat.choose_eq_descFactorial_div_factorial]
theorem S4 (k a d:ℕ) (aa:0<d):
 (k:ℝ)/d*cv a≤cv ((k*a+(d-1))/d):=by
 have h:=LQ (k*a) d aa
 unfold cv
 have e:(k:ℝ)/d*((a:ℝ)/cI)=((k*a:ℕ):ℝ)/d/cI:=by push_cast;ring
 rw [e]
 exact div_le_div_of_nonneg_right h mh.le
theorem ac4 (k a d:ℕ) (aa:0<d):
 cv ((k*a)/d)≤(k:ℝ)/d*cv a:=by
 have h:=LY (k*a) d aa
 unfold cv
 have e:(k:ℝ)/d*((a:ℝ)/cI)=((k*a:ℕ):ℝ)/d/cI:=by push_cast;ring
 rw [e]
 exact div_le_div_of_nonneg_right h mh.le
theorem SO {a:ℕ} {x:ℝ} (aa:cv a≤x) (ab:x≤1):a≤cI:=by
 rw [←ac5,fj];exact aa.trans ab
theorem bgM (l:ℕ) (ai:l≤196):
 pl cN 98 l=((dN^(w2-l)-(dN-2*fE)^(w2-l):ℕ):ℝ)/((2*dN^(w2-l):ℕ):ℝ):=by
 have af:2*98-l=w2-l:=rfl
 have ag:(dN-2*fE)^(w2-l)≤dN^(w2-l):=Nat.pow_le_pow_left (Nat.sub_le _ _) _
 have ab:2*fE≤dN:=by rw [BE,yi];norm_num
 have ah:(0:ℝ)<dN:=by rw [yi];norm_num
 have aa:1-2*((fE:ℝ)/dN)=((dN:ℝ)-2*fE)/dN:=by field_simp
 unfold pl cN
 rw [af,Nat.cast_sub ag,aa,div_pow]
 push_cast [Nat.cast_sub ab]
 field_simp
theorem L8 (l:ℕ) (ab:l≤196):cv (uQ l)≤pl cN 98 l∧pl cN 98 l≤cv (uP l):=by
 have aa:0<2*dN^(w2-l):=by rw [yi];positivity
 rw [bgM l ab]
 exact ⟨ac3 _ _ aa,Do _ _ aa⟩
theorem H5 (l:ℕ) (aa:l≤196):0≤pl cN 98 l:=
 (gK _).trans (L8 l aa).1
theorem L_ (l:ℕ):pl cN 98 l≤1/2:=by
 unfold pl
 have:0≤(1-2*cN)^(2*98-l):=pow_nonneg (by linarith [SZ]) _
 linarith
theorem Me {t:ℕ} (ht:100<t):1<(t:ℝ)/100:=by
 rw [lt_div_iff₀ (by norm_num)];exact_mod_cast (by omega:100<t)
theorem ado {t:ℕ} (ht:100<t):(t:ℝ)/100-1=((t-100:ℕ):ℝ)/100:=by
 rw [Nat.cast_sub ht.le];ring
theorem Sz {t aa:ℕ} {p ab:ℝ} (af:ab=(t:ℝ)/100) (ht:100<t) (ah:cv aa≤p):
 cv (Di t aa)≤bt ab p:=by
 subst af
 unfold Di bt
 rw [Dq,fj,ado ht]
 have:=ac4 (t-100) aa 100 (by norm_num)
 have ag:(0:ℝ)≤((t-100:ℕ):ℝ)/100:=by positivity
 push_cast at this⊢
 nlinarith
theorem LP {t aa:ℕ} {p ab:ℝ} (af:ab=(t:ℝ)/100) (ht:100<t) (ah:p≤cv aa):
 bt ab p≤cv (Ao t aa):=by
 subst af
 unfold Ao bt
 rw [Dq,fj,ado ht]
 have:=S4 (t-100) aa 100 (by norm_num)
 have ag:(0:ℝ)≤((t-100:ℕ):ℝ)/100:=by positivity
 push_cast at this⊢
 nlinarith
theorem L7 (t aa:ℕ):cI≤Di t aa:=Nat.le_add_right _ _
theorem acV (t aa:ℕ):cI≤Ao t aa:=Nat.le_add_right _ _
theorem SD {t:ℕ} {p aa:ℝ} (ab:aa=(t:ℝ)/100) (ht:100<t) (af:0≤p):
 1≤bt aa p:=by
 subst ab
 unfold bt;have:=Me ht;nlinarith
theorem bgG {a b : ℕ} (aa : cI ≤ a) (ab : cI ≤ b) : cI ≤ dv a b := by
 have af := L3 aa ab
 have ag : uO a b ≤ dv a b := by
  unfold uO dv; exact Nat.div_le_div_right (Nat.le_add_right _ _)
 omega
theorem Mh {t ab aa:ℕ} {p ag:ℝ} (ax:ag=(t:ℝ)/100) (ht:100<t)
 (af:cv ab≤p) (aq:p≤cv aa) (ao:p≤1) (ar:aa≤cI):
 cv (Fs t ab aa)≤Vt ag p∧Vt ag p≤cv (Fr t ab aa):=by
 subst ax
 have an:0≤p:=(gK _).trans af
 have au:ab≤cI:=SO af ao
 have ay:=SD rfl ht an
 have ai:=Sz rfl ht af
 have ah:=LP rfl ht aq
 have hq0:0≤1-p:=by linarith
 have al:cv (cI-aa)≤1-p:=by rw [BJ ar,fj];linarith
 have ak:1-p≤cv (cI-ab):=by rw [BJ au,fj];linarith
 have aw:cv (t*ab/100)≤(t:ℝ)/100*p:=by
  have:=ac4 t ab 100 (by norm_num)
  have aj:(0:ℝ)≤(t:ℝ)/100:=by positivity
  push_cast at this;nlinarith
 have av:(t:ℝ)/100*p≤cv ((t*aa+99)/100):=by
  have:=S4 t aa 100 (by norm_num)
  have aj:(0:ℝ)≤(t:ℝ)/100:=by positivity
  push_cast at this;nlinarith
 have e:Vt ((t:ℝ)/100) p=((t:ℝ)/100*p)*(1-p)/(bt ((t:ℝ)/100) p*bt ((t:ℝ)/100) p):=by
  unfold Vt;ring
 rw [e]
 constructor
 ·unfold Fs
  refine bgh (HZ aw al) (by positivity) (uk (by linarith) (by linarith) ah ah) ?_
  exact lt_of_lt_of_le yj (bgG (acV _ _) (acV _ _))
 ·unfold Fr
  refine Dn (mul_nonneg (by positivity) hq0)
   (uk (by positivity) hq0 av ak) (HZ ai ai) ?_
  exact lt_of_lt_of_le yj (L3 (L7 _ _) (L7 _ _))
theorem acz {t:ℕ} {p aa:ℝ} (af:aa=(t:ℝ)/100) (ht:100<t) (ab:0≤p)
 (ag:p≤1):0≤Vt aa p:=by
 subst af
 unfold Vt
 have:=Me ht
 apply div_nonneg _ (sq_nonneg _)
 exact mul_nonneg (mul_nonneg (by linarith) ab) (by linarith)
theorem acw (v:ℝ):Mpk 192 v= ∑i∈Finset.range 49,
 ((vT 96 (2*i)*vT (2*i) i:ℕ):ℝ)*(v^(2*i)*(1-2*v)^(96-2*i)):=by
 unfold Mpk
 norm_num only
 refine Finset.sum_congr rfl fun i _=>?_
 rw [Dj,Dj];push_cast;ring
theorem acW {ab aa:ℕ} {v:ℝ} (ag:cv ab≤v) (al:v≤cv aa) (ah:2*aa≤cI):
 cv (SX ab aa)≤Mpk 192 v∧Mpk 192 v≤cv (L9 ab aa):=by
 have ak:0≤v:=(gK _).trans ag
 have ar:ab≤aa:=by rw [←ac5];exact ag.trans al
 have an:2*ab≤cI:=le_trans (by omega) ah
 have ai:cv (cI-2*aa)≤1-2*v:=by
  rw [BJ ah,fj,xj];push_cast;linarith
 have aq:1-2*v≤cv (cI-2*ab):=by
  rw [BJ an,fj,xj];push_cast;linarith
 have aj:0≤1-2*v:=(gK _).trans ai
 rw [acw]
 constructor
 ·unfold SX
  rw [H9,List.map_map,Fh]
  refine Finset.sum_le_sum fun i af=>?_
  have ao:i<49:=Finset.mem_range.mp af
  simp only [Function.comp,xj]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact HZ (Ma _ ag (by omega)) (Ma _ ai (by omega))
 ·unfold L9
  rw [H9,List.map_map,Fh]
  refine Finset.sum_le_sum fun i af=>?_
  have ao:i<49:=Finset.mem_range.mp af
  simp only [Function.comp,xj]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact uk (pow_nonneg ak _) (pow_nonneg aj _)
   (vU _ ak al (by omega)) (vU _ aj aq (by omega))
theorem acx {v:ℝ} (aa:0≤v) (ab:v≤1/2):0≤Mpk 192 v:=by
 rw [acw]
 exact Finset.sum_nonneg fun i _=>
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg aa _) (pow_nonneg (by linarith) _))
theorem zj {a b:ℝ} (h:a<b):a≤b:=le_of_lt h
theorem bgQ {a b c:ℝ} (aa:a<b) (ab:b≤c):a<c:=lt_of_lt_of_le aa ab
theorem bgP {n d:ℕ} (aa:0<d) (h:d≤n):cI≤BI n d:=by
 unfold BI;rw [Nat.le_div_iff_mul_le aa,mul_comm];exact Nat.mul_le_mul_right _ h
theorem bgT {x y:ℝ} (aa:0≤x) (ab:0≤y) (h:x≤y^192):
 x^((1:ℝ)/((192:ℕ):ℝ))≤y:=by
 calc x^((1:ℝ)/((192:ℕ):ℝ))≤(y^192)^((1:ℝ)/((192:ℕ):ℝ)):=
  Real.rpow_le_rpow aa h (by positivity)
  _=y:=by rw [one_div];exact Real.pow_rpow_inv_natCast ab (by norm_num)
theorem acL           (T t e : ℕ) (aa : ℝ) (ab  : aa = (t : ℝ) / 100) (aA : T ≤ 196)
 (aD  : (iq      T t e).ok = true) :
 base 192 cN 98 aa T ≤ cv (iq      T t e).base ∧
 0 ≤ Lch cN 98 aa ∧ Lch cN 98 aa ≤ cv (iq      T t e).L ∧
 0 ≤ Rch 192 cN 98 aa T ∧ Rch 192 cN 98 aa T ≤ cv (iq      T t e).R ∧
 ∀ h, 2 ≤ h → h < 28 →
  Lch cN 98 aa ^ h * (1 - cN + cN * Rch 192 cN 98 aa T ^ h) ≤
   cv ((iq      T t e).hf.getD h 0) := by
 simp only [     iq,  L6, Bool.and_eq_true, decide_eq_true_eq] at aD 
 obtain ⟨⟨⟨⟨⟨⟨    bL,   aF⟩,   aI⟩,   aM⟩,   aP⟩,   aB⟩, ht⟩ := aD 
 have aL   : 1 < aa := ab  ▸ Me    ht
 obtain ⟨  aj,   aq⟩ := L8       0 (by norm_num)
 obtain ⟨  ak,   aJ⟩ := L8       T aA
 obtain ⟨-,   bE⟩ := L8       1 (by norm_num)
 have ag   := H5        0 (by norm_num)
 have aH   := H5        T aA
 have aG   := H5        1 (by norm_num)
 have aE   : pl cN 98 0 ≤ 1 := (L_         0).trans (by norm_num)
 have ah   : pl cN 98 T ≤ 1 := (L_         T).trans (by norm_num)
 have bF    : uQ  T ≤ cI  := SO           ak   ah  
 have bD    : uQ  0 ≤ cI  := SO           aj   aE  
 have bH   : cv (cI  - uP  0) ≤ 1 - pl cN 98 0 := by rw [BJ       aF,     fj]; linarith only [  aq]
 have bI   : 1 - pl cN 98 0 ≤ cv (cI  - uQ  0) := by rw [BJ        bD,     fj]; linarith only [  aj]
 have bJ   : cv (cI  - uP  T) ≤ 1 - pl cN 98 T := by rw [BJ       aI,     fj]; linarith only [  aJ]
 have aK   : 1 - pl cN 98 T ≤ cv (cI  - uQ  T) := by rw [BJ        bF,     fj]; linarith only [  ak]
 obtain ⟨  bb,   bc⟩ := Mh        ab  ht ak   aJ   ah   aI  
 obtain ⟨  a_,   ba⟩ := Mh        ab  ht aj   aq   aE   aF  
 obtain ⟨  bh,   bj⟩ := Mh        ab  ht bJ   aK   (by linarith only [  aH]) (Nat.sub_le _ _)
 obtain ⟨  bd,   bf⟩ := Mh        ab  ht bH   bI   (by linarith only [  ag]) (Nat.sub_le _ _)
 have aN   : cv (Mf   T t) ≤ v0 cN 98 aa T := by
  unfold Mf   v0; rw [    H_]; exact min_le_min bb   a_  
 have aO   : v0 cN 98 aa T ≤ cv (Ia   T t) := by
  unfold Ia   v0; rw [    H_]; exact min_le_min bc   ba  
 have aQ   : cv (S_   T t) ≤ v1 cN 98 aa T := by
  unfold S_   v1; rw [    H_]; exact min_le_min bh   bd  
 have aR   : v1 cN 98 aa T ≤ cv (Mg   T t) := by
  unfold Mg   v1; rw [    H_]; exact min_le_min bj   bf  
 obtain ⟨  ao,   av⟩ := acW         aN   aO   aM  
 obtain ⟨-,   ax⟩ := acW         aQ   aR   aP  
 change cv (SS   T t) ≤ _ at ao  
 change _ ≤ cv (L2   T t) at av  
 change _ ≤ cv (acT  T t) at ax  
 have bR   : 0 ≤ v0 cN 98 aa T := (gK        _).trans aN  
 have bO   : 0 ≤ v1 cN 98 aa T := (gK        _).trans aQ  
 have bS      : v0 cN 98 aa T ≤ 1 / 2 := by
  have := xi      aM; rw [        xj,     fj] at this; push_cast at this; linarith only [this,   aO]
 have bP      : v1 cN 98 aa T ≤ 1 / 2 := by
  have := xi      aP; rw [        xj,     fj] at this; push_cast at this; linarith only [this,   aR]
 have aY     : 0 < Mpk 192 (v0 cN 98 aa T) := by
  have := S5     aB  
  linarith only [this,   ao]
 have aw   : 0 ≤ Mpk 192 (v1 cN 98 aa T) := acx        bO   bP     
 have au   : 0 ≤ Mpk 192 (v0 cN 98 aa T) := by linarith only [    aY]
 have aW : Ech 192 cN 98 aa T ≤ cv (max cI  e) := by
  unfold Ech
  rw [    Mc,     fj]
  refine max_le_max le_rfl (bgT          (div_nonneg aw     au) (gK        _) ?_)
  calc Mpk 192 (v1 cN 98 aa T) / Mpk 192 (v0 cN 98 aa T) ≤ cv (uN   _ _) :=
   Dn         aw   ax   ao   aB  
   _ ≤ cv (ie   e 192) := xi    bL    
   _ ≤ cv e ^ 192 := Ma         192 le_rfl (by norm_num)
 have al  : 0 ≤ Ech 192 cN 98 aa T := by unfold Ech; exact le_trans zero_le_one (le_max_left _ _)
 have af  : ∀ p : ℝ, 0 ≤ p → 0 < bt aa p := fun p bC => bgQ             zero_lt_one (SD        ab  ht bC)
 have ay   : Rch 192 cN 98 aa T ≤ cv (HW T t e) := by
  unfold Rch HW
  refine Dn         (mul_nonneg al  (zj        (af  _ (by linarith only [  ah]))))
   (uk         al  (zj        (af  _ (by linarith only [  ah]))) aW (LP     ab  ht   aK)) (Sz     ab  ht   ak)
   (lt_of_lt_of_le yj      (L7         _ _))
 have ai  : 0 ≤ Rch 192 cN 98 aa T := by
  unfold Rch; exact div_nonneg (mul_nonneg al  (zj        (af  _ (by linarith only [  ah])))) (zj        (af  _   aH))
 have ar   : Lch cN 98 aa ≤ cv (HU t) := by
  unfold Lch HU
  exact Dn         (zj        (af  _   aG)) (LP     ab  ht   bE) (Sz     ab  ht   aj)
   (lt_of_lt_of_le yj      (L7         _ _))
 have an  : 0 ≤ Lch cN 98 aa := by unfold Lch; exact div_nonneg (zj        (af  _   aG)) (zj        (af  _   ag))
 refine ⟨?_,  an,   ar,  ai,   ay, ?_⟩
 ·
  show _ ≤ cv (SA    T t)
  unfold base SA   
  have bg  : (192 : ℕ) / 2 = 96 := rfl
  rw [ bg]
  have bk   : cv (BI   (t ^ 96) (100 ^ 96)) ≤ aa ^ 96 := by
   have := ac3     (t ^ 96) (100 ^ 96) (by positivity)
   rw [ ab, div_pow]; simp only [Nat.cast_pow, Nat.cast_ofNat] at this; exact this
  have bl      : 0 < BI   (t ^ 96) (100 ^ 96) :=
   lt_of_lt_of_le yj      (bgP         (by positivity) (Nat.pow_le_pow_left ht.le 96))
  have bu   : bt aa (pl cN 98 0) ^ 192 ≤ cv (d7   (Ao  t (uP  0)) 192) :=
   vU         192 (zj        (af  _   ag)) (LP     ab  ht   aq) (by norm_num)
  have bq   : min 1 (Mpk 192 (v0 cN 98 aa T) * aa / (aa - 1)) ≤
   cv (min cI  ((L2   T t * t + (t - 101)) / (t - 100))) := by
   rw [    H_,     fj]
   refine min_le_min le_rfl ?_
   have bo := S4              t (L2   T t) (t - 100) (by omega)
   have aT : t - 101 = t - 100 - 1 := by omega
   rw [aT, mul_comm _ t]
   refine le_trans ?_ bo
   have aU : Mpk 192 (v0 cN 98 aa T) * aa / (aa - 1) =
    (t : ℝ) / ((t - 100 : ℕ) : ℝ) * Mpk 192 (v0 cN 98 aa T) := by
    generalize Mpk 192 (v0 cN 98 aa T) = M
    rw [ ab, Nat.cast_sub ht.le, show (t : ℝ) / 100 - 1 = ((t : ℝ) - 100) / 100 by ring,
     mul_div_assoc, div_div_div_cancel_right₀ (by norm_num : (100 : ℝ) ≠ 0), mul_comm]
    norm_num
   rw [aU]
   exact mul_le_mul_of_nonneg_left av   (by positivity)
  have bs    : 0 ≤ min 1 (Mpk 192 (v0 cN 98 aa T) * aa / (aa - 1)) :=
   le_min zero_le_one (div_nonneg (mul_nonneg au   (by linarith only [  aL])) (by linarith only [  aL]))
  exact uk         (div_nonneg (pow_nonneg (zj        (af  _   ag)) _) (by positivity)) bs   
   (Dn         (pow_nonneg (zj        (af  _   ag)) _) bu   bk        bl) bq  
 ·
  intro h bQ aV 
  have bn   : (iq      T t e).hf.getD h 0 =
   dv   (d7   (HU t) h) (um   (dN - fE) dN + dv   (um   fE dN) (d7   (HW T t e) h)) := by
   show (SL  T t e).getD h 0 = _
   unfold SL 
   rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range  aV]
   simp only [Option.map_some, Option.getD_some]
   rw [show decide (h < 2) = false by simp; omega, Bool.cond_false]
  rw [  bn]
  have hQ : 0 < dN := by rw [    yi]; norm_num
  have bx  : 1 - cN ≤ cv (um   (dN - fE) dN) := by
   refine le_trans (le_of_eq ?_) (Do      _ _ hQ)
   have : fE ≤ dN := by rw [    BE,     yi]; norm_num
   unfold cN; rw [Nat.cast_sub this]; field_simp
  have bK  : cN ≤ cv (um   fE dN) := Do      _ _ hQ
  have aZ  := vU         h ai  ay   (by omega)
  have aX  := vU         h an  ar   (by omega)
  refine uk         (pow_nonneg an  _) (by have := pow_nonneg ai  h; nlinarith only [   SZ,     S2, this]) aX  ?_
  rw [    Dq]
  exact add_le_add bx  (uk         S2.le     (pow_nonneg ai  _) bK   aZ)
end Gamgee.DFR.dI
end
section
namespace Gamgee.DFR.dI
def dec (i:ℕ):ℕ×ℕ×ℕ:=(i/100,i/10%10,i%10)
def enc (a b c:ℕ):ℕ:=100*a+10*b+c
theorem ac2:zi=(List.range 1000).map dec:=by decide+kernel
theorem xh:zi.length=1000:=by rw [ac2];simp
theorem H7 (i:ℕ) (h:i<zi.length):zi[i]=dec i:=by
 simp only [ac2,List.getElem_map,List.getElem_range]
theorem bge {a b c:ℕ} (aa:a<10) (ab:b<10) (af:c<10):dec (enc a b c)=(a,b,c):=by
 unfold dec enc;ext<;>simp<;>omega
theorem bgj {a b c:ℕ} (aa:a<10) (ab:b<10) (af:c<10):enc a b c<1000:=by
 unfold enc;omega
theorem Dl {i:ℕ} (aa:i<1000):(dec i).1<10∧(dec i).2.1<10∧(dec i).2.2<10:=by
 unfold dec;simp;omega
theorem SF {i:ℕ} (aa:i<1000):enc (dec i).1 (dec i).2.1 (dec i).2.2=i:=by
 unfold dec enc;simp;omega
theorem ui {l:List ℕ} {i:ℕ} (h:i<l.length):l.getD i 0=l[i]:=by
 rw [List.getD_eq_getElem]
structure acu (F G : List ℕ) : Prop where
 len : G.length = 1000
 geF : ∀ i, i < 1000 → i < F.length → F.getD i 0 ≤ G.getD i 0
 geOne : ∀ i, i < 1000 → i < F.length → cI ≤ G.getD i 0
 step1 : ∀ i, i + 1 < 1000 → (i + 1) % 10 ≠ 0 → G.getD i 0 ≤ G.getD (i + 1) 0
 step10 : ∀ i, i + 10 < 1000 → (i + 10) / 10 % 10 ≠ 0 → G.getD i 0 ≤ G.getD (i + 10) 0
 step100 : ∀ i, i + 100 < 1000 → G.getD i 0 ≤ G.getD (i + 100) 0
theorem acO {F G:List ℕ} (h:HX F G=true):acu F G:=by
 unfold HX at h
 simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
 obtain ⟨⟨⟨⟨ag,ai⟩,ak⟩,aj⟩,al⟩:=h
 refine ⟨al,?_,?_,?_,?_,?_⟩
 ·intro i ab ah
  have hG:i<G.length:=by omega
  have aa:i<(List.zipWith (fun f g=>decide (f≤g)&&decide (cI≤g)) F G).length:=by
   simp;omega
  have:=ag _ (List.getElem_mem aa)
  simp only [List.getElem_zipWith,id,Bool.and_eq_true,decide_eq_true_eq] at this
  rw [ui ah,ui hG];exact this.1
 ·intro i ab ah
  have hG:i<G.length:=by omega
  have aa:i<(List.zipWith (fun f g=>decide (f≤g)&&decide (cI≤g)) F G).length:=by
   simp;omega
  have:=ag _ (List.getElem_mem aa)
  simp only [List.getElem_zipWith,id,Bool.and_eq_true,decide_eq_true_eq] at this
  rw [ui hG];exact this.2
 ·intro i ab af
  have aa:i<((List.range 1000).zip (G.zip (G.drop 1))).length:=by simp;omega
  have:=ai _ (List.getElem_mem aa)
  simp only [List.getElem_zip,List.getElem_range,List.getElem_drop,Bool.or_eq_true,
   beq_iff_eq,decide_eq_true_eq] at this
  rw [ui (by omega:i<G.length),ui (by omega:i+1<G.length)]
  rcases this with h|h
  ·exact absurd h af
  ·simpa [Nat.add_comm] using h
 ·intro i ab af
  have aa:i<((List.range 1000).zip (G.zip (G.drop 10))).length:=by simp;omega
  have:=ak _ (List.getElem_mem aa)
  simp only [List.getElem_zip,List.getElem_range,List.getElem_drop,Bool.or_eq_true,
   beq_iff_eq,decide_eq_true_eq] at this
  rw [ui (by omega:i<G.length),ui (by omega:i+10<G.length)]
  rcases this with h|h
  ·exact absurd h af
  ·simpa [Nat.add_comm] using h
 ·intro i ab
  have aa:i<(G.zip (G.drop 100)).length:=by simp;omega
  have:=aj _ (List.getElem_mem aa)
  simp only [List.getElem_zip,List.getElem_drop,decide_eq_true_eq] at this
  rw [ui (by omega:i<G.length),ui (by omega:i+100<G.length)]
  simpa [Nat.add_comm] using this
theorem bgw {F G:List ℕ} (h:acu F G) {a b c aa af ah:ℕ}
    (al:a<10) (ak:b<10) (aj:c<10) (au:aa≤a) (av:af≤b) (aw:ah≤c):
    G.getD (enc aa af ah) 0≤G.getD (enc a b c) 0:=by
  have ar: ∀a b,a<10→b<10→ ∀k,∀ag,ag+k<10→
      G.getD (enc a b ag) 0≤G.getD (enc a b (ag+k)) 0:=by
    intro a b al ak k
    induction k with
    |zero=>intro ag _;simp
    |succ k ai=>
      intro ag an
      refine (ai ag (by omega)).trans ?_
      have:=h.step1 (enc a b (ag+k)) (by unfold enc;omega) (by unfold enc;omega)
      simpa [enc,Nat.add_assoc] using this
  have aq: ∀a c,a<10→c<10→ ∀k,∀ab,ab+k<10→
      G.getD (enc a ab c) 0≤G.getD (enc a (ab+k) c) 0:=by
    intro a c al aj k
    induction k with
    |zero=>intro ab _;simp
    |succ k ai=>
      intro ab an
      refine (ai ab (by omega)).trans ?_
      have:=h.step10 (enc a (ab+k) c) (by unfold enc;omega) (by unfold enc;omega)
      have e:enc a (ab+k) c+10=enc a (ab+(k+1)) c:=by unfold enc;ring
      rwa [e] at this
  have ao: ∀b c,b<10→c<10→ ∀k,∀a0,a0+k<10→
      G.getD (enc a0 b c) 0≤G.getD (enc (a0+k) b c) 0:=by
    intro b c ak aj k
    induction k with
    |zero=>intro a0 _;simp
    |succ k ai=>
      intro a0 an
      refine (ai a0 (by omega)).trans ?_
      have:=h.step100 (enc (a0+k) b c) (by unfold enc;omega)
      have e:enc (a0+k) b c+100=enc (a0+(k+1)) b c:=by unfold enc;ring
      rwa [e] at this
  calc G.getD (enc aa af ah) 0≤G.getD (enc aa af c) 0:=by
        have:=ar aa af (by omega) (by omega) (c-ah) ah (by omega)
        rwa [Nat.add_sub_cancel' aw] at this
    _≤G.getD (enc aa b c) 0:=by
        have:=aq aa c (by omega) aj (b-af) af (by omega)
        rwa [Nat.add_sub_cancel' av] at this
    _≤G.getD (enc a b c) 0:=by
        have:=ao b c ak aj (a-aa) aa (by omega)
        rwa [Nat.add_sub_cancel' au] at this
end Gamgee.DFR.dI
end
section
namespace Gamgee.DFR.dI
open Gamgee.DFR Finset
attribute [local irreducible] Mpk v0 v1 Vt bt pl Ech Rch Lch base
def col (k:ℕ) (h:k<3):Fin gamgee192.c:=⟨k,h⟩
def cZ (p:ℕ×ℕ×ℕ):Fin gamgee192.c→ℕ:=fun j=>
 if j.val=0 then p.1 else if j.val=1 then p.2.1 else p.2.2
theorem Fo (p:ℕ×ℕ×ℕ):cZ p (col 0 (by norm_num))=p.1:=by simp [cZ,col]
theorem Fp (p:ℕ×ℕ×ℕ):cZ p (col 1 (by norm_num))=p.2.1:=by simp [cZ,col]
theorem Fq (p:ℕ×ℕ×ℕ):cZ p (col 2 (by norm_num))=p.2.2:=by simp [cZ,col]
theorem SI (j:Fin gamgee192.c):
 j=col 0 (by norm_num)∨j=col 1 (by norm_num)∨j=col 2 (by norm_num):=by
 obtain ⟨k,aa⟩:=j
 have:k<3:=aa
 unfold col
 interval_cases k<;>simp
theorem adp:(univ:Finset (Fin gamgee192.c))=
 {col 0 (by norm_num),col 1 (by norm_num),col 2 (by norm_num)}:=by
 ext j;simp only [mem_univ,mem_insert,mem_singleton,true_iff];exact SI j
theorem acB:col 0 (by norm_num)≠col 1 (by norm_num)∧col 0 (by norm_num)≠col 2 (by norm_num)∧
 col 1 (by norm_num)≠col 2 (by norm_num):=by
 simp [col,Fin.ext_iff]
theorem S8 {M:Type*} [AddCommMonoid M] (f:Fin gamgee192.c→M):
 ∑j,f j=f (col 0 (by norm_num))+f (col 1 (by norm_num))+f (col 2 (by norm_num)):=by
 obtain ⟨aa,ab,af⟩:=acB
 rw [adp,sum_insert (by simp [aa,ab]),sum_insert (by simp [af]),sum_singleton,add_assoc]
theorem bgN {M:Type*} [CommMonoid M] (f:Fin gamgee192.c→M):
 ∏j,f j=f (col 0 (by norm_num))*f (col 1 (by norm_num))*f (col 2 (by norm_num)):=by
 obtain ⟨aa,ab,af⟩:=acB
 rw [adp,prod_insert (by simp [aa,ab]),prod_insert (by simp [af]),prod_singleton,mul_assoc]
theorem bhD (c:Fin gamgee192.c→ℕ):
 cZ (c (col 0 (by norm_num)),c (col 1 (by norm_num)),c (col 2 (by norm_num)))=c:=by
 funext j
 rcases SI j with rfl|rfl|rfl<;>simp [cZ,col]
theorem SU {d:Idx} (hact:active gamgee192 d=univ) (c:Fin gamgee192.c→ℕ):
 c∈cQ gamgee192 d 9↔ ∀j,c j<10:=by
 unfold cQ;rw [hact];simp [Fintype.mem_piFinset,Finset.mem_range]
theorem bhC {d:Idx} (hact:active gamgee192 d=univ) {i:ℕ} (aa:i<1000):
 cZ (dec i)∈cQ gamgee192 d 9:=by
 rw [SU hact]
 intro j
 obtain ⟨ab,af,ag⟩:=Dl aa
 rcases SI j with rfl|rfl|rfl<;>simp [cZ,col]<;>assumption
def Fg (c:Fin gamgee192.c→ℕ):ℕ:=enc (c (col 0 (by norm_num))) (c (col 1 (by norm_num))) (c (col 2 (by norm_num)))
theorem Ta {d:Idx} (hact:active gamgee192 d=univ) {c:Fin gamgee192.c→ℕ}
 (aa:c∈cQ gamgee192 d 9):cZ (dec (Fg c))=c:=by
 rw [SU hact] at aa
 unfold Fg
 rw [bge (aa _) (aa _) (aa _),bhD]
theorem acJ {d:Idx} (hact:active gamgee192 d=univ) {c:Fin gamgee192.c→ℕ}
 (aa:c∈cQ gamgee192 d 9):Fg c<1000:=by
 rw [SU hact] at aa
 exact bgj (aa _) (aa _) (aa _)
theorem bgi {i:ℕ} (aa:i<1000):Fg (cZ (dec i))=i:=by
 unfold Fg;rw [Fo,Fp,Fq];exact SF aa
theorem Dk {d:Idx} (hact:active gamgee192 d=univ) (F:(Fin gamgee192.c→ℕ)→ℝ):
 ∑c∈cQ gamgee192 d 9,F c= ∑i∈range 1000,F (cZ (dec i)):=by
 refine Finset.sum_nbij' Fg (fun i=>cZ (dec i)) ?_ ?_ ?_ ?_ ?_
 ·intro c aa;exact mem_range.mpr (acJ hact aa)
 ·intro i ab;exact bhC hact (mem_range.mp ab)
 ·intro c aa;exact Ta hact aa
 ·intro i ab;exact bgi (mem_range.mp ab)
 ·intro c aa;rw [Ta hact aa]
theorem LV (p:ℕ×ℕ×ℕ):deg (cZ p)=p.1+p.2.1+p.2.2:=by
 unfold deg;rw [S8,Fo,Fp,Fq]
theorem bgf (i:ℕ) (h:i<Dm.length):
 Dm[i]=deg (cZ (dec i)):=by
 have aa:i<zi.length:=by simpa [Dm] using h
 simp only [Dm,List.getElem_map,H7 i aa,LV]
theorem acG:Dm.length=1000:=by simp [Dm,xh]
end Gamgee.DFR.dI
end
section
namespace Gamgee.DFR.dI
open Gamgee.DFR Finset
theorem Td:dA gamgee192=98/49152:=by simp [dA,gamgee192]
theorem SB {h:ℕ} (af:h≤9):
 (Nat.choose 9 h:ℝ)*(98/49152:ℝ)^h*(1-98/49152:ℝ)^(9-h)=
  (ew 9 h:ℝ)/49152^9:=by
 unfold ew
 rw [Dj]
 have aa:(1-98/49152:ℝ)=49054/49152:=by norm_num
 rw [aa,div_pow,div_pow]
 have ab:(49152:ℝ)^9=49152^h*49152^(9-h):=by
  rw [←pow_add,Nat.add_sub_cancel' af]
 rw [ab]
 push_cast
 field_simp
theorem Ap {h:ℕ} (aa:h≤9):0<ew 9 h:=by
 unfold ew;rw [Dj]
 have:=Nat.choose_pos aa
 positivity
theorem acC (k:ℕ) (aa:k<3) (p:ℕ×ℕ×ℕ):uM k p=cZ p (col k aa):=by
 unfold uM cZ col
 interval_cases k<;>simp
theorem HV {d:Idx} (hact:active gamgee192 d=univ) {i:ℕ} (aa:i<1000):
 dd gamgee192 d 9 (cZ (dec i))=
  ((ew 9 (dec i).1*ew 9 (dec i).2.1*ew 9 (dec i).2.2:ℕ):ℝ)/((49152^27:ℕ):ℝ):=by
 obtain ⟨ab,af,ag⟩:=Dl aa
 unfold dd
 rw [hact,bgN,Fo,Fp,Fq,Td]
 have ah:((9:ℕ):ℝ)=9:=by norm_num
 rw [SB (by omega),SB (by omega),SB (by omega)]
 push_cast
 field_simp
 ring
theorem bfZ {d:Idx} (hact:active gamgee192 d=univ) {i:ℕ} (aa:i<1000):
 0≤dd gamgee192 d 9 (cZ (dec i)):=by
 rw [HV hact aa];positivity
theorem bf0 {d:Idx} (hact:active gamgee192 d=univ) {i:ℕ} (aa:i<1000):
 0<dd gamgee192 d 9 (cZ (dec i)):=by
 obtain ⟨ab,af,ag⟩:=Dl aa
 rw [HV hact aa]
 have:=Ap (h:=(dec i).1) (by omega)
 have:=Ap (h:=(dec i).2.1) (by omega)
 have:=Ap (h:=(dec i).2.2) (by omega)
 positivity
theorem bhI {i:ℕ} (aa:i<1000):
 zl.getD i 0=um (ew 9 (dec i).1*ew 9 (dec i).2.1*ew 9 (dec i).2.2) (49152^27):=by
 have ab:i<zl.length:=by simp [zl,xh,aa]
 rw [ui ab]
 simp only [zl,List.getElem_map,H7 i (by rw [xh];exact aa)]
theorem bfY {d:Idx} (hact:active gamgee192 d=univ) {i:ℕ} (aa:i<1000):
 dd gamgee192 d 9 (cZ (dec i))≤cv (zl.getD i 0):=by
 rw [HV hact aa,bhI aa]
 exact Do _ _ (by positivity)
theorem Su {d:Idx} (hact:active gamgee192 d=univ) {i:ℕ} (aa:i<1000) (k:ℕ) (ab:k<3):
 ed gamgee192 d 9 (col k ab) (cZ (dec i))=
  ((ew 9 (dec i).1*ew 9 (dec i).2.1*ew 9 (dec i).2.2*(9-uM k (dec i))*49152:ℕ):ℝ)/
   ((49152^27*9*49054:ℕ):ℝ):=by
 obtain ⟨ag,ah,ai⟩:=Dl aa
 have af:uM k (dec i)≤9:=by
  unfold uM;interval_cases k<;>simp<;>omega
 unfold ed
 rw [HV hact aa,Td,←acC k ab]
 push_cast [Nat.cast_sub af]
 field_simp
 ring
theorem Sv {d:Idx} (hact:active gamgee192 d=univ) {i:ℕ} (ab:i<1000) (k:ℕ) (aa:k<3):
 dK gamgee192 d 9 (col k aa) (cZ (dec i))=
  ((ew 9 (dec i).1*ew 9 (dec i).2.1*ew 9 (dec i).2.2*uM k (dec i)*49152:ℕ):ℝ)/
   ((49152^27*9*98:ℕ):ℝ):=by
 unfold dK
 rw [HV hact ab,Td,←acC k aa]
 push_cast
 field_simp
 ring
theorem bhE {i:ℕ} (aa:i<1000) (k:ℕ):
 (xk k).getD i 0=um (ew 9 (dec i).1*ew 9 (dec i).2.1*ew 9 (dec i).2.2*
  (9-uM k (dec i))*49152) (49152^27*9*49054):=by
 have ab:i<(xk k).length:=by simp [xk,xh,aa]
 rw [ui ab]
 simp only [xk,List.getElem_map,H7 i (by rw [xh];exact aa)]
theorem bhG {i:ℕ} (aa:i<1000) (k:ℕ):
 (xl k).getD i 0=um (ew 9 (dec i).1*ew 9 (dec i).2.1*ew 9 (dec i).2.2*
  uM k (dec i)*49152) (49152^27*9*98):=by
 have ab:i<(xl k).length:=by simp [xl,xh,aa]
 rw [ui ab]
 simp only [xl,List.getElem_map,H7 i (by rw [xh];exact aa)]
theorem bfT {d:Idx} (hact:active gamgee192 d=univ) {i:ℕ} (aa:i<1000) (k:ℕ) (ab:k<3):
 ed gamgee192 d 9 (col k ab) (cZ (dec i))≤cv ((xk k).getD i 0):=by
 rw [Su hact aa k ab,bhE aa]
 exact Do _ _ (by positivity)
theorem bfW {d:Idx} (hact:active gamgee192 d=univ) {i:ℕ} (aa:i<1000) (k:ℕ) (ab:k<3):
 dK gamgee192 d 9 (col k ab) (cZ (dec i))≤cv ((xl k).getD i 0):=by
 rw [Sv hact aa k ab,bhG aa]
 exact Do _ _ (by positivity)
theorem bfU {d:Idx} (hact:active gamgee192 d=univ) {i:ℕ} (ab:i<1000) (k:ℕ) (aa:k<3):
 0≤ed gamgee192 d 9 (col k aa) (cZ (dec i)):=by
 rw [Su hact ab k aa];positivity
theorem bfX {d:Idx} (hact:active gamgee192 d=univ) {i:ℕ} (ab:i<1000) (k:ℕ) (aa:k<3):
 0≤dK gamgee192 d 9 (col k aa) (cZ (dec i)):=by
 rw [Sv hact ab k aa];positivity
theorem bfV {d:Idx} (hact:active gamgee192 d=univ) {i:ℕ} (aa:i<1000) (k:ℕ) (ab:k<3)
 (ai:uM k (dec i)<9):0<ed gamgee192 d 9 (col k ab) (cZ (dec i)):=by
 obtain ⟨af,ag,ah⟩:=Dl aa
 rw [Su hact aa k ab]
 have:=Ap (h:=(dec i).1) (by omega)
 have:=Ap (h:=(dec i).2.1) (by omega)
 have:=Ap (h:=(dec i).2.2) (by omega)
 have:0<9-uM k (dec i):=by omega
 positivity
theorem acy {d:Idx} (hact:active gamgee192 d=univ) {i:ℕ} (aa:i<1000) (k:ℕ) (ab:k<3)
 (ai:0<uM k (dec i)):0<dK gamgee192 d 9 (col k ab) (cZ (dec i)):=by
 obtain ⟨af,ag,ah⟩:=Dl aa
 rw [Sv hact aa k ab]
 have:=Ap (h:=(dec i).1) (by omega)
 have:=Ap (h:=(dec i).2.1) (by omega)
 have:=Ap (h:=(dec i).2.2) (by omega)
 positivity
end Gamgee.DFR.dI
end
section
namespace Gamgee.DFR.dI
open Gamgee.DFR Finset
attribute [local irreducible] Mpk v0 v1 Vt bt pl Ech Rch Lch base
def mi (k:ℕ):Finset (Fin gamgee192.c):=univ.filter fun j=>k.testBit j.val
def LR (τ:Finset (Fin gamgee192.c)):ℕ:= ∑j∈τ,2^j.val
theorem ac9: ∀τ:Finset (Fin gamgee192.c),mi (LR τ)=τ:=by decide+kernel
theorem bf8: ∀τ:Finset (Fin gamgee192.c),LR τ<8:=by decide+kernel
theorem bf9: ∀k:Fin 8,LR (mi k.val)=k.val:=by decide+kernel
theorem ac1 {M:Type*} [CommMonoid M] (φ:Finset (Fin gamgee192.c)→M):
 ∏τ,φ τ= ∏k∈range 8,φ (mi k):=by
 refine Finset.prod_nbij' LR mi ?_ ?_ ?_ ?_ ?_
 ·intro τ _;exact mem_range.mpr (bf8 τ)
 ·intro k _;exact mem_univ _
 ·intro τ _;exact ac9 τ
 ·intro k aa;exact bf9 ⟨k,mem_range.mp aa⟩
 ·intro τ _;rw [ac9]
theorem bgA {k:ℕ} (aa:k<8) (p:ℕ×ℕ×ℕ):hit (mi k) (cZ p)=uj k p:=by
 unfold hit mi
 rw [sum_filter,S8,Fo,Fp,Fq]
 simp only [col]
 interval_cases k<;>simp (config:={decide:=true}) [uj]
theorem bgy {k:ℕ} (aa:k<8) (p:ℕ×ℕ×ℕ):uj k p≤p.1+p.2.1+p.2.2:=by
 unfold uj
 interval_cases k<;>simp<;>omega
theorem bgz (p:ℕ×ℕ×ℕ):uj 0 p=0:=by simp [uj]
noncomputable def L1 (aa:ℝ) (T h:ℕ):ℝ:=
 Lch cN 98 aa^h*(1-cN+cN*Rch 192 cN 98 aa T^h)
def Fm (ab aa:List ℕ) (τ:ℕ):List ℕ:=
 (List.range 28).map fun h=>bif h<2 then cI else d7 (aa.getD h 0) (ab.getD τ 0)
theorem bhz (ab aa:List ℕ) (τ h:ℕ) (af:h<28):
 (Fm ab aa τ).getD h 0=bif h<2 then cI else d7 (aa.getD h 0) (ab.getD τ 0):=by
 unfold Fm
 rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range af]
 rfl
noncomputable def Ar (aa:List ℕ) (ab:ℝ) (T:ℕ) (p:ℕ×ℕ×ℕ) (k:ℕ):ℝ:=
 if 2≤uj k p then L1 ab T (uj k p)^aa.getD k 0 else 1
theorem acM (ab ag : List ℕ) (af : ℝ) (T : ℕ) (p : ℕ × ℕ × ℕ) :
 ∀ (l : List ℕ) (aa : ℕ) (x : ℝ), 0 ≤ x → x ≤ cv aa →
  (∀ k ∈ l, 0 ≤ Ar ab af T p k ∧ Ar ab af T p k ≤ cv ((Fm ab ag k).getD (uj k p) 0)) →
  x * (l.map (Ar ab af T p)).prod ≤
   cv ((l.map fun τ => (τ, Fm ab ag τ)).foldl
    (fun aa al => dv aa (al.2.getD (uj al.1 p) 0)) aa)
 | [], aa, x, _, ah, _ => by simpa using ah
 | k :: l, aa, x, ak, ah, aj => by
  simp only [List.map_cons, List.prod_cons, List.foldl_cons]
  obtain ⟨ai, an⟩ := aj k List.mem_cons_self
  rw [← mul_assoc]
  exact acM ab ag af T p l _ _ (mul_nonneg ak ai) (uk ak ai ah an)
   (fun aq ao => aj aq (List.mem_cons_of_mem _ ao))
theorem ac0 {M : Type*} [CommMonoid M] (f : ℕ → M) (P : ℕ → Bool) :
    ∀ l : List ℕ, (∀ k ∈ l, P k = false → f k = 1) → (l.map f).prod = ((l.filter P).map f).prod
  | [], _ => rfl
  | k :: l, h => by
    have ab := ac0 f P l (fun ag af => h ag (List.mem_cons_of_mem _ af))
    by_cases aa : P k = true
    · simp [aa, ab]
    · have : P k = false := by simpa using aa
      simp [this, ab, h k List.mem_cons_self this]
structure Fd (aa:ℝ) (T:ℕ) (ab:Dh):Prop where
 L0:0≤Lch cN 98 aa
 R0:0≤Rch 192 cN 98 aa T
 hf: ∀h,2≤h→h<28→L1 aa T h≤cv (ab.hf.getD h 0)
theorem bgl (T t e:ℕ) (aa:ℝ) (aj:aa=(t:ℝ)/100) (ag:T≤196)
 (ai:(iq T t e).ok=true):Fd aa T (iq T t e):=by
 obtain ⟨-,ab,-,af,-,ah⟩:=acL T t e aa aj ag ai
 exact ⟨ab,af,ah⟩
theorem acP {aa:ℝ} {T:ℕ} {af:Dh} (ab:Fd aa T af) (h:ℕ):0≤L1 aa T h:=by
 unfold L1
 have ag:=pow_nonneg ab.R0 h
 have ah:0≤1-cN+cN*Rch 192 cN 98 aa T^h:=by
  nlinarith only [SZ,S2,ag]
 exact mul_nonneg (pow_nonneg ab.L0 _) ah
theorem bgL {ag:List ℕ} {aa:ℝ} {T:ℕ} {ab:Dh} (af:Fd aa T ab)
 (p:ℕ×ℕ×ℕ) (k:ℕ):0≤Ar ag aa T p k:=by
 unfold Ar;split_ifs
 ·exact pow_nonneg (acP af _) _
 ·exact zero_le_one
theorem bgK {ab:List ℕ} {ai:ℝ} {T:ℕ} {af:Dh} (ag:Fd ai T af)
 (p:ℕ×ℕ×ℕ) (k:ℕ) (ah:uj k p<28) (aj:ab.getD k 0<2^20):
 Ar ab ai T p k≤cv ((Fm ab af.hf k).getD (uj k p) 0):=by
 rw [bhz _ _ _ _ ah]
 unfold Ar
 by_cases aa:2≤uj k p
 ·rw [if_pos aa,show decide (uj k p<2)=false by simp;omega,Bool.cond_false]
  exact vU _ (acP ag _) (ag.hf _ aa ah) aj
 ·rw [if_neg aa,show decide (uj k p<2)=true by simp;omega,Bool.cond_true,fj]
theorem acR (f:ℕ→ℝ) (n:ℕ):
 ((List.range n).map f).prod= ∏i∈Finset.range n,f i:=by
 induction n with
 |zero=>simp
 |succ n aa=>rw [List.range_succ,List.map_append,List.prod_append,aa,Finset.prod_range_succ];simp
theorem Tf:gamgee192.wr=98:=rfl
theorem acK (ab aa:List ℕ) (D:ℕ):(xg ab aa D).length=1000:=by
 simp [xg,xh]
theorem bgk (aa ab:List ℕ) (D:ℕ) {i:ℕ} (af:i<1000):
 (xg aa ab D).getD i 0=
  bif (dec i).1+(dec i).2.1+(dec i).2.2≤D then
   max cI ((((List.range 8).filter fun τ=>τ !=0&&aa.getD τ 0 !=0).map
    fun τ=>(τ,Fm aa ab τ)).foldl
     (fun ah ag=>dv ah (ag.2.getD (uj ag.1 (dec i)) 0)) cI)
  else cI:=by
 rw [ui (by rw [acK];exact af)]
 simp only [xg,List.getElem_map,H7 i (by rw [xh];exact af)]
 rfl
theorem bgq {d:Idx} {aa:List ℕ} (al:Wd gamgee192 d=192)
 (ar: ∀k<8,sig gamgee192 d (mi k)=aa.getD k 0) (au: ∀k<8,aa.getD k 0<2^20)
 {af:ℝ} {T:ℕ} {ag:Dh} (aj:Fd af T ag) {D:ℕ} (av:D≤27) {i:ℕ} (ao:i<1000)
 (ak:deg (cZ (dec i))≤D):
 fpos gamgee192 d cN af T (cZ (dec i))≤cv ((xg aa ag.hf D).getD i 0):=by
 set p:=dec i with aq
 rw [LV] at ak
 have an:fpos gamgee192 d cN af T (cZ p)=((List.range 8).map (Ar aa af T p)).prod:=by
  unfold fpos
  rw [ac1,acR]
  refine Finset.prod_congr rfl fun k ai=>?_
  have ab:=mem_range.mp ai
  rw [bgA ab,ar k ab,al,Tf]
  rfl
 rw [an,ac0 _ (fun τ=>τ !=0&&aa.getD τ 0 !=0) _ ?_,bgk _ _ _ ao]
 ·rw [←aq,show decide (p.1+p.2.1+p.2.2≤D)=true by simpa using ak,Bool.cond_true,
  Mc,fj]
  refine le_trans ?_ (le_max_right _ _)
  have:=acM aa ag.hf af T p
   ((List.range 8).filter fun τ=>τ !=0&&aa.getD τ 0 !=0) cI 1 zero_le_one (by rw [fj])
   (fun k ai=>by
    have ab:k<8:=List.mem_range.mp (List.mem_of_mem_filter ai)
    exact ⟨bgL aj p k,bgK aj p k (by have:=bgy ab p;omega) (au k ab)⟩)
  rwa [one_mul] at this
 ·intro k _ hP
  simp only [Bool.and_eq_false_iff,bne_eq_false_iff_eq] at hP
  unfold Ar
  rcases hP with ah|ah
  ·subst ah;rw [bgz];simp
  ·rw [ah,pow_zero];simp
theorem bgv {d:Idx} {ab:List ℕ} (hact:active gamgee192 d=univ) (aE:Wd gamgee192 d=192)
 (aF: ∀k<8,sig gamgee192 d (mi k)=ab.getD k 0) (aG: ∀k<8,ab.getD k 0<2^20)
 {au:ℝ} {T:ℕ} {af:Dh} (aD:Fd au T af) {D:ℕ} (aB:D≤27) {G:List ℕ}
 (hG:HX (xg ab af.hf D) G=true) {i:ℕ} (ah:i<1000):
 da gamgee192 d 9 cN au T D (cZ (dec i))≤cv (G.getD i 0):=by
 have ag:=acO hG
 have aH:=acK ab af.hf D
 unfold da
 rw [Finset.fold_max_le]
 constructor
 ·rw [←fj];exact xi (ag.geOne i ah (by omega))
 intro c ak
 simp only [mem_filter] at ak
 obtain ⟨al,aj,an⟩:=ak
 have ai:=acJ hact al
 have aa:=Ta hact al
 rw [←aa] at an⊢
 refine (bgq aE aF aG aD aB ai an).trans (le_trans (xi (ag.geF _ ai (by omega))) ?_)
 apply xi
 have av:=SF ai
 have aw:=SF ah
 rw [←av,←aw]
 obtain ⟨ax,ay,aA⟩:=Dl ah
 have ao:=aj (col 0 (by norm_num))
 have aq:=aj (col 1 (by norm_num))
 have ar:=aj (col 2 (by norm_num))
 rw [←aa,Fo,Fo] at ao
 rw [←aa,Fp,Fp] at aq
 rw [←aa,Fq,Fq] at ar
 exact bgw ag ax ay aA ao aq ar
end Gamgee.DFR.dI
end
section
namespace Gamgee.DFR.dI
noncomputable def gJ (κ:ℝ) (P Q:ℕ) (A B:ℝ):ℝ:=
 (A+B*max 1 (κ*A/B))^P/(max 1 (κ*A/B))^Q
theorem BH {κ:ℝ} {P Q:ℕ} {A B:ℝ} (aa:0<B) (h:κ*A≤B):
 gJ κ P Q A B=(A+B)^P:=by
 have:κ*A/B≤1:=(div_le_one aa).mpr h
 unfold gJ;rw [max_eq_left this];simp
theorem BG {κ:ℝ} (ak:0<κ) {P Q:ℕ} (aj:Q≤P) {A B:ℝ} (ah:0<A) (aa:0<B)
 (h:B≤κ*A):
 gJ κ P Q A B=(1+κ)^P/κ^Q*A^(P-Q)*B^Q:=by
 have ag:1≤κ*A/B:=(one_le_div aa).mpr h
 unfold gJ;rw [max_eq_right ag]
 have ai:B≠0:=aa.ne'
 have ab:A+B*(κ*A/B)=A*(1+κ):=by field_simp
 rw [ab,div_pow,mul_pow]
 have af:A^P=A^(P-Q)*A^Q:=by rw [←pow_add,Nat.sub_add_cancel aj]
 rw [af]
 have al:A^Q≠0:=pow_ne_zero _ ah.ne'
 have ao:κ^Q≠0:=pow_ne_zero _ ak.ne'
 have an:B^Q≠0:=pow_ne_zero _ ai
 field_simp
 ring
theorem bgs {κ:ℝ} (ag:0<κ) {P Q:ℕ} (ai:Q≤P) {A ab B:ℝ} (ak:0<A)
 (aa:0<B) (ao:A≤ab):gJ κ P Q A B≤gJ κ P Q ab B:=by
 have an:0<ab:=lt_of_lt_of_le ak ao
 have ar:0≤(1+κ)^P/κ^Q:=by positivity
 rcases le_total (κ*ab) B with ah|ah
 ·
  have av:κ*A≤B:=le_trans (by nlinarith) ah
  rw [BH aa av,BH aa ah]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _
 rcases le_total B (κ*A) with aj|aj
 ·
  rw [BG ag ai ak aa aj,BG ag ai an aa ah]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
   (pow_le_pow_left₀ ak.le ao _) ar) (pow_nonneg aa.le _)
 ·
  set af:=B/κ with al
  have aq:0<af:=div_pos aa ag
  have au:κ*af=B:=by rw [al];field_simp
  have ax:A≤af:=by rw [al,le_div_iff₀ ag];linarith
  have aw:af≤ab:=by rw [al,div_le_iff₀ ag];linarith
  calc gJ κ P Q A B=(A+B)^P:=BH aa aj
   _≤(af+B)^P:=pow_le_pow_left₀ (by linarith) (by linarith) _
   _=gJ κ P Q af B:=(BH aa au.le).symm
   _=(1+κ)^P/κ^Q*af^(P-Q)*B^Q:=BG ag ai aq aa au.ge
   _≤(1+κ)^P/κ^Q*ab^(P-Q)*B^Q:=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
     (pow_le_pow_left₀ aq.le aw _) ar) (pow_nonneg aa.le _)
   _=gJ κ P Q ab B:=(BG ag ai an aa ah).symm
theorem bgt {κ:ℝ} (ah:0<κ) {P Q:ℕ} (ai:Q≤P) {A B aa:ℝ} (ag:0<A)
 (af:0<B) (al:B≤aa):gJ κ P Q A B≤gJ κ P Q A aa:=by
 have ak:0<aa:=lt_of_lt_of_le af al
 have ao:0≤(1+κ)^P/κ^Q*A^(P-Q):=by positivity
 rcases le_total (κ*A) B with ab|ab
 ·
  rw [BH af ab,BH ak (le_trans ab al)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _
 rcases le_total aa (κ*A) with aj|aj
 ·
  rw [BG ah ai ag af ab,BG ah ai ag ak aj]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ af.le al _) ao
 ·
  have an:0<κ*A:=mul_pos ah ag
  calc gJ κ P Q A B=(1+κ)^P/κ^Q*A^(P-Q)*B^Q:=BG ah ai ag af ab
   _≤(1+κ)^P/κ^Q*A^(P-Q)*(κ*A)^Q:=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ af.le ab _) ao
   _=gJ κ P Q A (κ*A):=(BG ah ai ag an le_rfl).symm
   _=(A+κ*A)^P:=BH an le_rfl
   _≤(A+aa)^P:=pow_le_pow_left₀ (by linarith) (by linarith) _
   _=gJ κ P Q A aa:=(BH ak aj).symm
theorem bgr {κ:ℝ} (aj:0<κ) {P Q:ℕ} (ai:Q≤P) {A aa B ab:ℝ} (af:0<A)
 (ah:0<B) (ag:A≤aa) (ak:B≤ab):gJ κ P Q A B≤gJ κ P Q aa ab:=
 (bgs aj ai af ah ag).trans (bgt aj ai (lt_of_lt_of_le af ag) ah ak)
end Gamgee.DFR.dI
end
section
namespace Gamgee.DFR.dI
theorem bgu {κ : ℝ} (aD : 0 < κ) {P Q : ℕ} (av : Q ≤ P) {A B aa ab : ℝ} (ag : 0 < A)
 (ai : 0 < B) (ah : A ≤ aa) (ak : B ≤ ab) {aq y af : ℝ} (aB : 0 < y)
 (an : max 1 (κ * aa / ab) ≤ aq) (ao : y ≤ (max 1 (κ * aa / ab)) ^ Q)
 (aF : aa + ab * aq ≤ af) : gJ κ P Q A B ≤ af ^ P / y := by
 have aE : 0 < aa := ag.trans_le ah
 have aj : 0 < ab := ai.trans_le ak
 refine (bgr aD av ag ai ah ak).trans ?_
 unfold gJ
 have ay : (1 : ℝ) ≤ max 1 (κ * aa / ab) := le_max_left _ _
 generalize max 1 (κ * aa / ab) = u at an ao ay ⊢
 have al : 0 < u := by linarith
 have aA : 0 < u ^ Q := pow_pos al _
 have ax : 0 < aa + ab * u := by have := mul_pos aj al; linarith
 have ar : aa + ab * u ≤ af := by
  have := mul_le_mul_of_nonneg_left an aj.le; linarith
 have au : (aa + ab * u) ^ P ≤ af ^ P := pow_le_pow_left₀ ax.le ar _
 have aw : 0 ≤ af ^ P := pow_nonneg (by linarith) _
 calc (aa + ab * u) ^ P / u ^ Q ≤ af ^ P / u ^ Q := div_le_div_of_nonneg_right au aA.le
  _ ≤ af ^ P / y := div_le_div_of_nonneg_left aw aB ao
theorem bgZ {C Z u aa ab:ℝ} {N P Q:ℕ} (ag:1≤N) (hP:1≤P) (hQ:1≤Q) (af:C≠0)
 (ah:Z≠0) (ai:u≠0) (a b:ℝ):
 C^N*Z^P/u^Q*(a*aa/C+b*u*ab/Z)=
  a*aa*C^(N-1)*(Z^P/u^Q)+b*ab*C^N*(Z^(P-1)/u^(Q-1)):=by
 obtain ⟨N,rfl⟩: ∃k,N=k+1:=⟨N-1,by omega⟩
 obtain ⟨P,rfl⟩: ∃k,P=k+1:=⟨P-1,by omega⟩
 obtain ⟨Q,rfl⟩: ∃k,Q=k+1:=⟨Q-1,by omega⟩
 simp only [Nat.add_sub_cancel,pow_succ]
 field_simp
theorem adn {K:ℕ} {S C af:ℝ} {s c z aa:ℕ} {N P Q:ℕ} (ao:0≤S) (an:S≤cv s)
 (ai:0≤C) (aj:C≤cv c) (al:N<2^20) (hP:P<2^20) (hQ:Q<2^20)
 (av:cI≤aa) (aq:af≤cv z^P/cv (ie aa Q)):
 K*S*C^N*af≤cv (uN (dv (K*s) (dv (d7 c N) (d7 z P))) (ie aa Q)):=by
 have aw:=SY Q av
 have ag:0≤(K:ℝ)*S:=mul_nonneg (Nat.cast_nonneg _) ao
 have ak:(K:ℝ)*S≤cv (K*s):=by
  rw [xj];exact mul_le_mul_of_nonneg_left an (Nat.cast_nonneg _)
 have ab:0≤C^N:=pow_nonneg ai _
 have ah:0≤cv z^P:=pow_nonneg (gK _) _
 have ar:C^N*cv z^P≤cv (dv (d7 c N) (d7 z P)):=
  uk ab ah (vU N ai aj al) (vU P (gK _) le_rfl hP)
 have au:(K:ℝ)*S*(C^N*cv z^P)≤cv (dv (K*s) (dv (d7 c N) (d7 z P))):=
  uk ag (mul_nonneg ab ah) ak ar
 calc (K:ℝ)*S*C^N*af≤K*S*C^N*(cv z^P/cv (ie aa Q)):=
  mul_le_mul_of_nonneg_left aq (mul_nonneg ag ab)
  _=K*S*(C^N*cv z^P)/cv (ie aa Q):=by ring
  _≤_:=Dn (mul_nonneg ag (mul_nonneg ab ah)) au le_rfl aw
theorem bhA {C ab:ℝ} {c z aa:ℕ} {N P Q:ℕ} (ag:0≤C) (ai:C≤cv c) (aj:N<2^20)
 (hP:P<2^20) (an:cI≤aa) (ak:ab≤cv z^P/cv (ie aa Q)):
 C^N*ab≤cv (uN (dv (d7 c N) (d7 z P)) (ie aa Q)):=by
 have ao:=SY Q an
 have af:0≤C^N:=pow_nonneg ag _
 have ah:0≤cv z^P:=pow_nonneg (gK _) _
 have al:C^N*cv z^P≤cv (dv (d7 c N) (d7 z P)):=
  uk af ah (vU N ag ai aj) (vU P (gK _) le_rfl hP)
 calc C^N*ab≤C^N*(cv z^P/cv (ie aa Q)):=mul_le_mul_of_nonneg_left ak af
  _=C^N*cv z^P/cv (ie aa Q):=by ring
  _≤_:=Dn (mul_nonneg af ah) al le_rfl ao
theorem bga {aa dl1 : ℕ} (aq : 1 ≤ aa) (aE : aa ≤ 133) {C A B aj ak : ℝ} {c a b aA aB : ℕ}
    (ag : 0 < C) (ar : 0 < A) (au : 0 < B) (aG : 0 ≤ aj) (aH : 0 ≤ ak)
    (al : C ≤ cv c) (aK : A ≤ cv a) (aL : B ≤ cv b) (aN : aj ≤ cv aA) (aO : ak ≤ cv aB) :
    9 * (C ^ 98108 * (A + B * max 1 ((aa : ℝ) * A / ((196 - aa : ℝ) * B))) ^ 196 /
        (max 1 ((aa : ℝ) * A / ((196 - aa : ℝ) * B))) ^ aa *
      (if dl1 = 0 then 1 else
        98108 * aj / C + 196 * max 1 ((aa : ℝ) * A / ((196 - aa : ℝ) * B)) * ak /
          (A + B * max 1 ((aa : ℝ) * A / ((196 - aa : ℝ) * B))))) ≤
      cv (LS aa dl1 c a b aA aB) := by
  set κ : ℝ := (aa : ℝ) / (196 - aa) with aY
  have aD : (0 : ℝ) < 196 - aa := by
    have : (aa : ℝ) ≤ 133 := by exact_mod_cast aE
    linarith
  have aX : 0 < κ := div_pos (by exact_mod_cast aq) aD
  have ao : ∀ X Y : ℝ, (aa : ℝ) * X / ((196 - aa : ℝ) * Y) = κ * X / Y := by
    intro X Y; rw [aY, div_mul_eq_mul_div, div_div]
  simp only [ao]
  have aM : 0 < b := bgU.mp (by rw [S6]; linarith)
  have av : 0 < (w2 - aa) * b := Nat.mul_pos (by unfold w2; omega) aM
  have aU : (((w2 - aa : ℕ)) : ℝ) = 196 - aa := by
    rw [Nat.cast_sub (by unfold w2; omega)]; norm_num [w2]
  have aw : cv (aa * a) / cv ((w2 - aa) * b) = κ * cv a / cv b := by
    rw [xj, xj, aU, ← ao]
  set af := max cI (uN (aa * a) ((w2 - aa) * b)) with ay
  set ab := max cI (Ff (aa * a) ((w2 - aa) * b)) with ax
  have aT : max 1 (κ * cv a / cv b) ≤ cv af := by
    rw [ay, Mc, fj, ← aw]
    exact max_le_max le_rfl (acI _ _ av)
  have ai : cI ≤ ab := le_max_left _ _
  have aQ : cv ab ≤ max 1 (κ * cv a / cv b) := by
    rw [ax, Mc, fj, ← aw]
    exact max_le_max le_rfl (acH _ _ av)
  have aR : 0 ≤ cv ab := gK _
  have aI : cv a + cv b * cv af ≤ cv (a + dv b af) := by
    rw [Dq]; have := L4 b af; linarith
  have aV : ∀ Q, Q ≤ 196 → cv (ie ab Q) ≤ (max 1 (κ * cv a / cv b)) ^ Q := fun Q hQ =>
    (Ma Q le_rfl (by omega)).trans (pow_le_pow_left₀ aR aQ _)
  have aW : ∀ Q, 0 < cv (ie ab Q) := fun Q => S5 (SY Q ai)
  have an : ∀ P Q, Q ≤ P → Q ≤ 196 → gJ κ P Q A B ≤ cv (a + dv b af) ^ P / cv (ie ab Q) :=
    fun P Q aF hQ => bgu aX aF ar au aK aL (aW Q) aT (aV Q hQ) aI
  have aP : max 1 (κ * A / B) ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  have aJ : A + B * max 1 (κ * A / B) ≠ 0 :=
    (add_pos ar (mul_pos au (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).ne'
  unfold LS
  simp only []
  rw [← ay, ← ax]
  unfold H4 w2
  by_cases ah : dl1 = 0
  · rw [if_pos ah, show (dl1 == 0) = true by simp [ah], Bool.cond_true, xj, mul_one]
    simp only [Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [mul_div_assoc]
    exact bhA ag.le al (by norm_num) (by norm_num) ai (an 196 aa (by omega) (by omega))
  · rw [if_neg ah, show (dl1 == 0) = false by simp [ah], Bool.cond_false, xj, Dq]
    simp only [Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [bgZ (by norm_num) (by norm_num) aq ag.ne' aJ aP]
    refine add_le_add ?_ ?_
    · have := adn (K := 98108) aG aN ag.le al (N := 98108 - 1) (by norm_num) (by norm_num)
        (by omega) ai (an 196 aa (by omega) (by omega))
      simpa only [gJ, Nat.cast_ofNat] using this
    · have := adn (K := 196) aH aO ag.le al (N := 98108) (by norm_num) (by norm_num)
        (by omega) ai (an (196 - 1) (aa - 1) (by omega) (by omega))
      simpa only [gJ, Nat.cast_ofNat] using this
theorem bhO {dl1:ℕ} {Z S:ℝ} {z s:ℕ} (ab:0<Z) (ah:0≤S) (af:Z≤cv z) (ag:S≤cv s):
 Z^98304*(if dl1=0 then 1 else 98304*S/Z)≤cv (Mi dl1 z s):=by
 unfold Mi L5
 by_cases aa:dl1=0
 ·rw [if_pos aa,show (dl1==0)=true by simp [aa],Bool.cond_true,mul_one]
  exact vU _ ab.le af (by norm_num)
 ·rw [if_neg aa,show (dl1==0)=false by simp [aa],Bool.cond_false]
  have e:Z^98304*(98304*S/Z)=Z^(98304-1)*(98304*S):=by
   rw [show (98304:ℕ)=(98304-1)+1 from rfl,pow_succ]
   field_simp
  rw [e]
  refine uk (pow_nonneg ab.le _) (by positivity) (vU _ ab.le af (by norm_num)) ?_
  rw [xj];simp only [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left ag (by norm_num)
end Gamgee.DFR.dI
end
section
namespace Gamgee.DFR.dI
open Gamgee.DFR Finset
attribute [local irreducible] Mpk v0 v1 Vt bt pl Ech Rch Lch base
theorem adq {W G:List ℕ} {n:ℕ} (ab:W.length=n) (hG:G.length=n):
 List.zipWith dv W G=(List.range n).map fun i=>dv (W.getD i 0) (G.getD i 0):=by
 apply List.ext_getElem
 ·simp [ab,hG]
 ·intro i af aa
  simp only [List.getElem_zipWith,List.getElem_map,List.getElem_range]
  have:i<n:=by simpa using aa
  rw [ui (by omega),ui (by omega)]
theorem ade {W G:List ℕ} (ah:W.length=1000) (hG:G.length=1000) (x y:ℕ→ℝ)
 (h: ∀i<1000,0≤x i∧x i≤cv (W.getD i 0)∧0≤y i∧y i≤cv (G.getD i 0)):
 ∑i∈range 1000,x i*y i≤cv (List.zipWith dv W G).sum:=by
 rw [adq ah hG,H9,List.map_map,Fh]
 refine Finset.sum_le_sum fun i ai=>?_
 obtain ⟨aa,ab,af,ag⟩:=h i (mem_range.mp ai)
 exact uk aa af ab ag
theorem bhm {aa:List ℕ} (ag:aa.length=1000) (P:ℕ→Bool):
 zk P aa=((List.range 1000).map fun i=>
  bif P (deg (cZ (dec i))) then aa.getD i 0 else 0).sum:=by
 unfold zk
 refine congrArg List.sum ?_
 apply List.ext_getElem
 ·simp [ag,acG]
 ·intro i ah ab
  have af:i<1000:=by simpa using ab
  simp only [List.getElem_map,List.getElem_zip,List.getElem_range]
  rw [bgf i (by rw [acG];exact af),ui (by omega)]
theorem adb {W G:List ℕ} (aa:W.length=1000) (hG:G.length=1000) (x y:ℕ→ℝ)
 (h: ∀i<1000,0≤x i∧x i≤cv (W.getD i 0)∧0≤y i∧y i≤cv (G.getD i 0))
 (P:ℕ→Bool):
 ∑i∈range 1000,(if P (deg (cZ (dec i)))=true then x i*y i else 0)≤
  cv (zk P (List.zipWith dv W G)):=by
 have ak:(List.zipWith dv W G).length=1000:=by simp [aa,hG]
 rw [bhm ak,H9,List.map_map,Fh]
 refine Finset.sum_le_sum fun i aj=>?_
 have ab:=mem_range.mp aj
 obtain ⟨af,ag,ah,ai⟩:=h i ab
 simp only [Function.comp]
 rw [adq aa hG]
 rw [ui (by simp;exact ab),List.getElem_map,List.getElem_range]
 cases P (deg (cZ (dec i)))
 ·simp [S6]
 ·simpa using uk af ah ag ai
theorem bhn {x y:ℕ→ℝ} (h: ∀i<1000,0≤x i∧0≤y i) (P:ℕ→Prop)
 [DecidablePred P]:0≤ ∑i∈range 1000,(if P i then x i*y i else 0):=
 Finset.sum_nonneg fun i aa=>by
  split_ifs
  ·exact mul_nonneg (h i (mem_range.mp aa)).1 (h i (mem_range.mp aa)).2
  ·exact le_rfl
theorem bgB {aa:ℤ} {dl1:ℕ} (ab:(dl1:ℤ)=aa+1) (k:ℕ) (x:ℝ):
 (if aa<(k:ℤ) then x else 0)=(if (fun g=>decide (dl1≤g)) k=true then x else 0):=by
 by_cases h:dl1≤k
 ·rw [if_pos (by omega),if_pos (by simpa using h)]
 ·rw [if_neg (by omega),if_neg (by simpa using h)]
theorem LZ {d:Idx} {aa:ℝ} {T D:ℕ} (c:Fin gamgee192.c→ℕ):
 1≤da gamgee192 d 9 cN aa T D c:=by
 unfold da;rw [Finset.le_fold_max];exact Or.inl le_rfl
structure Sy (W:BF):Prop where
 pm:W.pm=zl
 p0: ∀k<3,W.p0 k=xk k
 p1: ∀k<3,W.p1 k=xl k
theorem bhJ:zl.length=1000:=by simp [zl,xh]
theorem bhF (k:ℕ):(xk k).length=1000:=by simp [xk,xh]
theorem bhH (k:ℕ):(xl k).length=1000:=by simp [xl,xh]
theorem SV:gamgee192.n=49152:=rfl
theorem bhN:gamgee192.wr=98:=rfl
theorem SQ {n:ℕ} {f:ℕ→ℝ} (h: ∀i<n,0≤f i) {k:ℕ} (ab:k<n):
 f k≤ ∑i∈range n,f i:=
 Finset.single_le_sum (fun i aa=>h i (mem_range.mp aa)) (mem_range.mpr ab)
theorem bgI {d:Idx} (hact:active gamgee192 d=univ) {aa:ℝ} {T D:ℕ} {G:List ℕ}
 (ah:G.length=1000) (av: ∀i<1000,da gamgee192 d 9 cN aa T D (cZ (dec i))≤cv (G.getD i 0))
 {W:BF} (ai:Sy W) {ag:ℤ} {dl1:ℕ} (au:(dl1:ℤ)=ag+1):
 (∑c∈cQ gamgee192 d 9,dd gamgee192 d 9 c*da gamgee192 d 9 cN aa T D c)^(2*gamgee192.n)*
  (if 0≤ag then 2*(gamgee192.n:ℝ)*
   (∑c∈cQ gamgee192 d 9,if ag<(deg c:ℤ) then
    dd gamgee192 d 9 c*da gamgee192 d 9 cN aa T D c else 0)/
   (∑c∈cQ gamgee192 d 9,dd gamgee192 d 9 c*da gamgee192 d 9 cN aa T D c) else 1)≤
  cv (Mi dl1 (List.zipWith dv W.pm G).sum (zk (fun g=>dl1≤g) (List.zipWith dv W.pm G))):=by
 have af: ∀i<1000,0≤dd gamgee192 d 9 (cZ (dec i))∧dd gamgee192 d 9 (cZ (dec i))≤cv (W.pm.getD i 0)∧
  0≤da gamgee192 d 9 cN aa T D (cZ (dec i))∧
  da gamgee192 d 9 cN aa T D (cZ (dec i))≤cv (G.getD i 0):=fun i ab=>
  ⟨bfZ hact ab,by rw [ai.pm];exact bfY hact ab,
   zero_le_one.trans (LZ _),av i ab⟩
 have hWl:W.pm.length=1000:=by rw [ai.pm,bhJ]
 rw [Dk hact,Dk hact]
 have aj:=ade hWl ah _ _ af
 have ao:=adb hWl ah _ _ af (fun g=>decide (dl1≤g))
 have aw:0<dd gamgee192 d 9 (cZ (dec 0))*da gamgee192 d 9 cN aa T D (cZ (dec 0)):=
  mul_pos (bf0 hact (by norm_num)) (lt_of_lt_of_le zero_lt_one (LZ _))
 have al:=SQ (n:=1000)
  (f:=fun i=>dd gamgee192 d 9 (cZ (dec i))*da gamgee192 d 9 cN aa T D (cZ (dec i)))
  (fun i ab=>mul_nonneg (af i ab).1 (af i ab).2.2.1) (k:=0) (by norm_num)
 simp only [bgB au]
 have aq:=bhn (x:=fun i=>dd gamgee192 d 9 (cZ (dec i)))
  (y:=fun i=>da gamgee192 d 9 cN aa T D (cZ (dec i)))
  (fun i ab=>⟨(af i ab).1,(af i ab).2.2.1⟩) (fun i=>(fun g=>decide (dl1≤g)) (deg (cZ (dec i)))=true)
 rw [SV]
 have an:(2:ℝ)*((49152:ℕ):ℝ)=98304:=by norm_num
 rw [an,show 2*49152=98304 from rfl]
 generalize∑i∈range 1000,dd gamgee192 d 9 (cZ (dec i))*da gamgee192 d 9 cN aa T D (cZ (dec i))=Z
  at aj al⊢
 have ar:0<Z:=lt_of_lt_of_le aw al
 have:=bhO (dl1:=dl1) ar aq aj ao
 by_cases ak:dl1=0
 ·rw [if_neg (by omega)];rw [if_pos ak] at this;exact this
 ·rw [if_pos (by omega)];rw [if_neg ak] at this;exact this
section
variable {d:Idx} (hact:active gamgee192 d=univ) {x y:(Fin gamgee192.c→ℕ)→ℝ}
 {Wl G:List ℕ} (hWl:Wl.length=1000) (hG:G.length=1000)
 (h: ∀i<1000,0≤x (cZ (dec i))∧x (cZ (dec i))≤cv (Wl.getD i 0)∧
  0≤y (cZ (dec i))∧y (cZ (dec i))≤cv (G.getD i 0))
include hact
include hWl hG h in
theorem bgc: ∑c∈cQ gamgee192 d 9,x c*y c≤cv (List.zipWith dv Wl G).sum:=by
 rw [Dk hact]
 exact ade hWl hG (fun i=>x (cZ (dec i))) (fun i=>y (cZ (dec i))) h
include hWl hG h in
theorem LU (Q:ℕ→Prop) {af:DecidablePred Q} (P:ℕ→Bool) (aa: ∀k,Q k↔P k=true):
 ∑c∈cQ gamgee192 d 9,(if Q (deg c) then x c*y c else 0)≤
  cv (zk P (List.zipWith dv Wl G)):=by
 rw [Dk hact]
 refine le_trans (le_of_eq ?_) (adb hWl hG (fun i=>x (cZ (dec i))) (fun i=>y (cZ (dec i))) h P)
 refine Finset.sum_congr rfl fun i _=>?_
 by_cases hq:Q (deg (cZ (dec i)))
 ·rw [if_pos hq,if_pos ((aa _).mp hq)]
 ·rw [if_neg hq,if_neg (fun ab=>hq ((aa _).mpr ab))]
include h in
theorem bgd {aa:ℕ} (af:aa<1000):
 x (cZ (dec aa))*y (cZ (dec aa))≤ ∑c∈cQ gamgee192 d 9,x c*y c:=by
 rw [Dk hact]
 exact SQ (f:=fun i=>x (cZ (dec i))*y (cZ (dec i)))
  (fun i ab=>mul_nonneg (h i ab).1 (h i ab).2.2.1) af
include h in
theorem acE (Q:ℕ→Prop) {ag:DecidablePred Q} {aa:ℕ} (af:aa<1000)
 (hq:Q (deg (cZ (dec aa)))):
 x (cZ (dec aa))*y (cZ (dec aa))≤
  ∑c∈cQ gamgee192 d 9,(if Q (deg c) then x c*y c else 0):=by
 rw [Dk hact]
 have:=SQ (f:=fun i=>if Q (deg (cZ (dec i))) then x (cZ (dec i))*y (cZ (dec i)) else 0)
  (fun i ab=>by
   split_ifs
   ·exact mul_nonneg (h i ab).1 (h i ab).2.2.1
   ·exact le_rfl) af
 simpa only [if_pos hq] using this
include h in
theorem acD (Q:ℕ→Prop) {af:DecidablePred Q}:
 0≤ ∑c∈cQ gamgee192 d 9,(if Q (deg c) then x c*y c else 0):=by
 rw [Dk hact]
 refine Finset.sum_nonneg fun i ab=>?_
 have aa:=mem_range.mp ab
 split_ifs
 ·exact mul_nonneg (h i aa).1 (h i aa).2.2.1
 ·exact le_rfl
end
theorem bf_ {aa:ℤ} {ab:ℕ} (aO:(ab:ℤ)=aa+1) (ax:1≤ab) (ay:ab≤133)
 {ah:ℤ} {dl1:ℕ} (aP:(dl1:ℤ)=ah+1)
 {C A B af ag al aj ak:ℝ} {c a b an ao:ℕ}
 (aL:0<al) (aJ:0<aj) (aK:0<ak) (aD:al≤C) (aA:aj≤A) (aB:ak≤B)
 (aE:0≤af) (aF:0≤ag)
 (aI:C≤cv c) (aG:A≤cv a) (aH:B≤cv b) (aM:af≤cv an) (aN:ag≤cv ao):
 ((9:ℕ):ℝ)*(C^(2*gamgee192.n-2*gamgee192.wr)*
  (A+B*max 1 (((aa:ℝ)+1)*A/((2*(gamgee192.wr:ℝ)-aa-1)*B)))^(2*gamgee192.wr)/
  (max 1 (((aa:ℝ)+1)*A/((2*(gamgee192.wr:ℝ)-aa-1)*B)))^(aa.toNat+1)*
  (if 0≤ah then
   (2*(gamgee192.n:ℝ)-2*gamgee192.wr)*af/C+
    2*(gamgee192.wr:ℝ)*max 1 (((aa:ℝ)+1)*A/((2*(gamgee192.wr:ℝ)-aa-1)*B))*ag/
     (A+B*max 1 (((aa:ℝ)+1)*A/((2*(gamgee192.wr:ℝ)-aa-1)*B)))
  else 1))≤cv (LS ab dl1 c a b an ao):=by
 have aq:(aa:ℝ)+1=ab:=by
  have:=congrArg (fun z:ℤ=>(z:ℝ)) aO;push_cast at this;linarith
 have ar:(2*((98:ℕ):ℝ)-aa-1)=196-ab:=by push_cast;linarith
 have au:aa.toNat+1=ab:=by omega
 rw [SV,bhN,ar,aq,au]
 have av:(2*((49152:ℕ):ℝ)-2*((98:ℕ):ℝ))=98108:=by norm_num
 have aw:(2*((98:ℕ):ℝ))=196:=by norm_num
 rw [av,aw,show 2*49152-2*98=98108 from rfl,show 2*98=196 from rfl,Nat.cast_ofNat]
 have:=bga (dl1:=dl1) ax ay (aL.trans_le aD) (aJ.trans_le aA) (aK.trans_le aB) aE aF
  aI aG aH aM aN
 by_cases ai:dl1=0
 ·rw [if_neg (by omega)];rw [if_pos ai] at this;exact this
 ·rw [if_pos (by omega)];rw [if_neg ai] at this;exact this
def SM (k:ℕ):ℕ:=bif k==0 then 100 else bif k==1 then 10 else 1
def SN (k:ℕ):ℕ:=bif k==0 then 200 else bif k==1 then 20 else 2
theorem bgC (k:ℕ) (aa:k<3):
 SM k<1000∧uM k (dec (SM k))=1∧deg (cZ (dec (SM k)))=1∧
 SN k<1000∧uM k (dec (SN k))=2∧deg (cZ (dec (SN k)))=2∧uM k (dec 0)=0:=by
 rw [LV,LV]
 interval_cases k<;>decide
theorem bgJ {d:Idx} (hact:active gamgee192 d=univ) {af:ℝ} {T D:ℕ} {G:List ℕ}
 (ah:G.length=1000) (ao: ∀i<1000,da gamgee192 d 9 cN af T D (cZ (dec i))≤cv (G.getD i 0))
 {W:BF} (ak:Sy W) {ay:ℤ} {aj:ℕ} (aD:(aj:ℤ)=ay+1) (aB:aj≤133)
 {ag:ℤ} {dl1:ℕ} (ar:(dl1:ℤ)=ag+1):
 xE gamgee192 d 9 cN af ay T ag D≤cv (Fj W G aj dl1):=by
 have au: ∀i<1000,0≤da gamgee192 d 9 cN af T D (cZ (dec i)):=fun i _=>
  zero_le_one.trans (LZ _)
 unfold xE Fj
 simp only []
 by_cases ht:aj=0
 ·rw [if_pos (by omega),show (aj==0)=true by simp [ht],Bool.cond_true]
  exact bgI hact ah ao ak ar
 rw [if_neg (by omega),show (aj==0)=false by simp [ht],Bool.cond_false,hact,S8,
  show List.range 3=[0,1,2] from rfl]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Dq]
 have col: ∀k (aa:k<3),_:=fun k aa=>by
  obtain ⟨aw,c1,aA,ax,c2,aF,aE⟩:=bgC k aa
  have al: ∀i<1000,0≤ed gamgee192 d 9 (col k aa) (cZ (dec i))∧
   ed gamgee192 d 9 (col k aa) (cZ (dec i))≤cv ((W.p0 k).getD i 0)∧
   0≤da gamgee192 d 9 cN af T D (cZ (dec i))∧
   da gamgee192 d 9 cN af T D (cZ (dec i))≤cv (G.getD i 0):=fun i ab=>
   ⟨bfU hact ab k aa,by rw [ak.p0 k aa];exact bfT hact ab k aa,au i ab,ao i ab⟩
  have ai: ∀i<1000,0≤dK gamgee192 d 9 (col k aa) (cZ (dec i))∧
   dK gamgee192 d 9 (col k aa) (cZ (dec i))≤cv ((W.p1 k).getD i 0)∧
   0≤da gamgee192 d 9 cN af T D (cZ (dec i))∧
   da gamgee192 d 9 cN af T D (cZ (dec i))≤cv (G.getD i 0):=fun i ab=>
   ⟨bfX hact ab k aa,by rw [ak.p1 k aa];exact bfW hact ab k aa,au i ab,ao i ab⟩
  have av:(W.p0 k).length=1000:=by rw [ak.p0 k aa,bhF]
  have aq:(W.p1 k).length=1000:=by rw [ak.p1 k aa,bhH]
  have an: ∀i,0<da gamgee192 d 9 cN af T D (cZ (dec i)):=fun i=>
   lt_of_lt_of_le zero_lt_one (LZ _)
  exact bf_ aD (by omega) aB ar
   (mul_pos (bfV hact (by norm_num) k aa (by omega)) (an 0))
   (mul_pos (acy hact aw k aa (by omega)) (an _))
   (mul_pos (acy hact ax k aa (by omega)) (an _))
   (bgd hact al (by norm_num))
   (acE hact ai (fun n=>n=1) aw aA)
   (acE hact ai (fun n=>1<n) ax (by omega))
   (acD hact al (fun n=>ag<(n:ℤ)))
   (acD hact ai (fun n=>ag<(n:ℤ)))
   (bgc hact av ah al)
   (LU hact aq ah ai (fun n=>n=1) (fun g=>g==1) (fun n=>by simp))
   (LU hact aq ah ai (fun n=>1<n) (fun g=>decide (1<g)) (fun n=>by simp))
   (LU hact av ah al (fun n=>ag<(n:ℤ)) (fun g=>decide (dl1≤g))
    (fun n=>by simp;omega))
   (LU hact aq ah ai (fun n=>ag<(n:ℤ)) (fun g=>decide (dl1≤g))
    (fun n=>by simp;omega))
 refine le_trans (le_of_eq (add_assoc _ _ _)) (add_le_add ?_ (add_le_add ?_ ?_))
 ·exact col 0 (by norm_num)
 ·exact col 1 (by norm_num)
 ·exact col 2 (by norm_num)
end Gamgee.DFR.dI
end
section
namespace Gamgee.DFR.dI
open Gamgee.DFR Finset
theorem acQ : ∀ (l : List ℕ) (a x : ℕ), x ∈ l → x ≤ l.foldl max a
 | [], _, _, h => absurd h List.not_mem_nil
 | y :: l, a, x, h => by
  rw [List.foldl_cons]
  rcases List.mem_cons.mp h with rfl | h
  · exact le_trans (le_max_right a x) (foldl_max_ge l _)
  · exact acQ l _ x h
where
 foldl_max_ge : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a
  | [], _ => le_rfl
  | y :: l, a => le_trans (le_max_left a y) (foldl_max_ge l _)
theorem bgH:1-cN=((dN-fE:ℕ):ℝ)/dN:=by
 unfold cN;rw [BE,yi];norm_num
theorem bfS {u h:ℕ} (af:h≤u):
 Hratio 49152 98 u cN h≤
  cv (um (vT (zh-u) (xo-h)*dN^u) (vT zh xo*fE^h*(dN-fE)^(u-h))):=by
 have hQ:0<dN-fE:=by rw [BE,yi];norm_num
 have ab:0<fE:=by rw [BE];norm_num
 have ag:0<vT zh xo:=by rw [Dj];exact Nat.choose_pos (by unfold zh xo;norm_num)
 refine le_trans (le_of_eq ?_) (Do _ _ (by positivity))
 unfold Hratio
 rw [bgH,Dj,Dj]
 unfold cN zh xo
 have aa:(dN:ℝ)^u=dN^h*dN^(u-h):=by rw [←pow_add,Nat.add_sub_cancel' af]
 have aj:(0:ℝ)<dN:=by rw [yi];norm_num
 have ai:(0:ℝ)<((dN-fE:ℕ):ℝ):=by exact_mod_cast hQ
 have ak:(0:ℝ)<fE:=by exact_mod_cast ab
 have ah:(0:ℝ)<((Nat.choose 49152 98:ℕ):ℝ):=by
  exact_mod_cast Nat.choose_pos (by norm_num)
 push_cast
 rw [aa,div_pow,div_pow]
 field_simp
theorem bfP (u:ℕ):H 49152 98 u cN≤cv (An u):=by
 unfold H
 rw [Finset.fold_max_le]
 refine ⟨gK _,fun h aa=>?_⟩
 simp only [mem_filter,mem_range] at aa
 obtain ⟨af,ag,ab⟩:=aa
 refine (bfS (by omega)).trans (xi (acQ _ _ _ ?_))
 refine List.mem_map.mpr ⟨h,List.mem_range.mpr (by unfold xo;omega),?_⟩
 rw [show decide (xo-h≤zh-u)=true by unfold xo zh;simpa using ab,Bool.cond_true]
theorem acv (u:ℕ):0≤H 49152 98 u cN:=by
 unfold H
 rw [Finset.le_fold_max]
 exact Or.inl le_rfl
theorem bfQ:H 49152 98 0 cN≤1:=by
 unfold H
 rw [Finset.fold_max_le]
 refine ⟨zero_le_one,fun h ab=>?_⟩
 simp only [mem_filter,mem_range] at ab
 have aa:h=0:=by omega
 subst aa
 unfold Hratio
 have:((Nat.choose 49152 98:ℕ):ℝ)≠0:=by exact_mod_cast (Nat.choose_pos (by norm_num)).ne'
 simp only [Nat.sub_zero,pow_zero,mul_one,div_one]
 rw [div_self this]
theorem acN (ψ : ℕ → ℝ) (φ : ℕ → ℕ) :
 ∀ (l : List ℕ) (aa : ℕ) (x : ℝ), 0 ≤ x → x ≤ cv aa →
  (∀ k ∈ l, 0 ≤ ψ k ∧ ψ k ≤ cv (φ k)) →
  x * (l.map ψ).prod ≤ cv ((l.map φ).foldl dv aa)
 | [], aa, x, _, ab, _ => by simpa using ab
 | k :: l, aa, x, ah, ab, ag => by
  simp only [List.map_cons, List.prod_cons, List.foldl_cons]
  obtain ⟨af, ai⟩ := ag k List.mem_cons_self
  rw [← mul_assoc]
  exact acN ψ φ l _ _ (mul_nonneg ah af) (uk ah af ab ai)
   (fun ak aj => ag ak (List.mem_cons_of_mem _ aj))
theorem bf4: ∀k:Fin 8,(mi k.val).card=k.val%2+k.val/2%2+k.val/4%2:=by
 decide+kernel
theorem bhK:gamgee192.w=98:=rfl
theorem bgx {c:ℕ} (ah:c≤3) {s aa:ℕ} (ai:s<2^19) (af:c=0∨An (882*c)≤aa):
 H 49152 98 (min 49152 (98*9*c)) cN^(2*s)≤cv (bif c==0 then cI else d7 aa (2*s)):=by
 have ag:min 49152 (98*9*c)=882*c:=Nat.min_eq_right (by omega)
 rw [ag]
 by_cases ab:c=0
 ·subst ab
  rw [show ((0:ℕ)==0)=true from rfl,Bool.cond_true,Nat.mul_zero,fj]
  exact pow_le_one₀ (acv 0) bfQ
 ·rw [show (c==0)=false by simpa using ab,Bool.cond_false]
  have aa:An (882*c)≤aa:=af.resolve_left ab
  exact vU _ (acv _) ((bfP _).trans (xi aa)) (by omega)
theorem bfR {d:Idx} {aa:List ℕ} (aq: ∀k<8,sig gamgee192 d (mi k)=aa.getD k 0)
 (ar: ∀k<8,aa.getD k 0<2^19) {ab af ag:ℕ} (ak:An 882≤ab) (al:An 1764≤af)
 (an:An 2646≤ag):Hd gamgee192 d cN 9≤cv (HT aa ab af ag):=by
 unfold Hd HT
 rw [ac1,←acR]
 have:=acN
  (fun k=>H gamgee192.n gamgee192.w (min gamgee192.n (gamgee192.wr*9*(mi k).card)) cN^
   (2*sig gamgee192 d (mi k)))
  (fun τ=>bif τ%2+τ/2%2+τ/4%2==0 then cI else
   d7 (bif τ%2+τ/2%2+τ/4%2==1 then ab else
    bif τ%2+τ/2%2+τ/4%2==2 then af else ag) (2*aa.getD τ 0))
  (List.range 8) cI 1 zero_le_one (by rw [fj]) ?_
 ·rw [one_mul] at this;exact this
 intro k ao
 have ah:=List.mem_range.mp ao
 have ai:=bf4 ⟨k,ah⟩
 simp only at ai
 rw [ai,aq k ah,SV,bhK,Tf]
 refine ⟨Even.pow_nonneg (even_two_mul _) _,?_⟩
 have aj:k%2+k/2%2+k/4%2≤3:=by omega
 generalize k%2+k/2%2+k/4%2=c at aj⊢
 refine bgx aj (ar k ah) ?_
 interval_cases c
 ·exact Or.inl rfl
 ·exact Or.inr ak
 ·exact Or.inr al
 ·exact Or.inr an
end Gamgee.DFR.dI
end
section
namespace Gamgee.DFR.dI
def LM:Nat:=13764521870364929124693473608776535210901295062696174803197563541927679665721186588352262373519929763075048452479197090129558689944509866536934756749321329
def LN:Nat:=13895090664546801913246292635884846412199991752531641059893491186755406111098638493540282786393673135077889260954118285484065078210477542290263198653380555
def LO:Nat:=14034575631334616235514559717661576636620329193726317644082871321289563058432499717825984140345086452799718507986653998863021380542417141513168302311378544
theorem bfM:An 882≤LM:=by decide+kernel
theorem bfN:An 1764≤LN:=by decide+kernel
theorem bfO:An 2646≤LO:=by decide+kernel
end Gamgee.DFR.dI
end
section
open Finset
namespace Gamgee.DFR.dI
open Gamgee.DFR ReedMuller
lemma HY (n:ℕ):
 Function.Injective (ReedMuller.index (m:=n)):=by
 induction n with
 |zero=>intro u v _;exact Subsingleton.elim _ _
 |succ n af=>
  have hstep (u:Fin (n+1)→ZMod 2):
   index u=(u 0).val+2*index (fun i:Fin n=>u i.succ):=by
   simp only [index,Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,
    mul_sum]
   congr 1
   apply sum_congr rfl
   intro i _
   ring
  intro u v h
  rw [hstep,hstep] at h
  have ag:=ZMod.val_lt (u 0)
  have ah:=ZMod.val_lt (v 0)
  have aa:u 0=v 0:=ZMod.val_injective _ (by omega)
  have ab:=af (show index (fun i:Fin n=>u i.succ)=index (fun i:Fin n=>v i.succ) by omega)
  funext i
  exact Fin.cases aa (congrFun ab) i
lemma aoC (d : Idx) : 0 < index d.1.1 := by
 by_contra! h
 apply d.2
 apply HY 7
 simp only [index, Pi.zero_apply, ZMod.val_zero, zero_mul, sum_const_zero] at h ⊢
 omega
def vq (d:Idx):Fin 254:=
 ⟨index d.1.1-1+127*d.1.2.val,by
  have:=index_lt d.1.1
  have:=ZMod.val_lt d.1.2
  omega⟩
theorem bhL:Function.Injective vq:=by
 intro d e h
 have aa:=congrArg Fin.val h
 change index d.1.1-1+127*d.1.2.val=index e.1.1-1+127*e.1.2.val at aa
 have:=index_lt d.1.1
 have:=index_lt e.1.1
 have:=aoC d
 have:=aoC e
 apply Subtype.ext
 apply Prod.ext
 ·apply HY 7
  omega
 ·apply ZMod.val_injective
  omega
theorem Te (d:Idx):Wd gamgee192 d=192:=by
 classical
 have aa:=Ot d.1.1
 simp [d.2] at aa
 have ab: ∑t:Pos 7 3,sgn (word d.1.1 d.1.2 t)=0:=by
  simp only [Fintype.sum_prod_type,word,D0,←sum_mul,aa,zero_mul,sum_const_zero]
 have af: ∀a:ZMod 2,sgn a=1-2*(if a=1 then 1 else 0):=by decide
 simp only [af,Finset.sum_sub_distrib,←mul_sum,sum_boole,sum_const,card_univ,
  nsmul_eq_mul,mul_one] at ab
 have ag:Fintype.card (Pos 7 3)=384:=by simp [Pos,ZMod.card]
 change (univ.filter fun t:Pos 7 3=>word d.1.1 d.1.2 t=1).card=192
 rw [ag] at ab
 omega
def xf : (n : ℕ) → ℕ → (Fin n → ZMod 2)
 | 0, _ => Fin.elim0
 | n+1, x => Fin.cases (x%2 : ℕ) (xf n (x/2))
theorem Ye {n x:ℕ} (h:x<2^n):index (xf n x)=x:=by
 induction n generalizing x with
 |zero=>simp at h;simp [index,h]
 |succ n af=>
  have ab:x/2<2^n:=(Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using h)
  have aa:((↑(x%2):ZMod 2)).val=x%2:=by simp [ZMod.val_natCast]
  have ht:index (xf (n+1) x)=(x%2)+2*index (xf n (x/2)):=by
   simp only [index,Fin.sum_univ_succ,xf,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,
    pow_zero,mul_one,Fin.val_succ,pow_succ,mul_sum,aa]
   congr 1
   apply sum_congr rfl
   intro i _
   ring
  rw [ht,af ab]
  omega
def Kc : ℕ → ℕ → ℕ → ℕ
 | 0, _, _ => 0
 | n+1, x, y => x%2 * (y%2) + Kc n (x/2) (y/2)
lemma bEM (n x y:ℕ):xf n x⬝ᵥ xf n y=(Kc n x y:ℕ):=by
 induction n generalizing x y with
 |zero=>simp [dotProduct,Kc]
 |succ n aa=>
  simp only [dotProduct,Fin.sum_univ_succ,xf,Fin.cases_zero,Fin.cases_succ,Kc,
   Nat.cast_add,Nat.cast_mul]
  exact congrArg (_+ ·) (aa _ _)
lemma aoE (d : Idx) :
 (vq d).val % 127 + 1 = index d.1.1 ∧ (vq d).val / 127 = d.1.2.val := by
 have ab : 0 < index d.1.1 := by
  by_contra! h
  apply d.2
  apply HY 7
  simp [index] at h ⊢
  omega
 have af := index_lt d.1.1
 have aa := ZMod.val_lt d.1.2
 change (_ - 1 + 127 * _) % 127 + 1 = _ ∧ (_ - 1 + 127 * _) / 127 = _
 omega
def S7 (w:Fin 254) (k:ℕ):Bool:=
 (Kc 7 (w.val%127+1) (k%128)+w.val/127)%2==1
lemma aoD (d:Idx) (t:Pos 7 3):
 S7 (vq d) (bitIdx3 t)=true↔word d.1.1 d.1.2 t=1:=by
 have ai:=index_lt t.2
 have af:bitIdx3 t%128=index t.2:=by unfold bitIdx3;omega
 have ag:xf 7 (index d.1.1)=d.1.1:=HY 7 (Ye (index_lt _))
 have ah:xf 7 (index t.2)=t.2:=HY 7 (Ye (index_lt _))
 have aa:=bEM 7 (index d.1.1) (index t.2)
 rw [ag,ah] at aa
 simp only [S7,beq_iff_eq,word,aa,af,(aoE d).1,(aoE d).2]
 have ab (k:ℕ):k%2=1↔(k:ZMod 2)=1:=by
  rw [←(ZMod.val_injective 2).eq_iff]
  rw [ZMod.val_natCast]
  rfl
 rw [ab,Nat.cast_add,ZMod.natCast_zmod_val]
def Fe (w:Fin 254) (i j:ℕ):Bool:=i+128*j<384&&S7 w (i+128*j)
lemma aoB (d:Idx) (i:Fin gamgee192.a) (j:Fin gamgee192.c):
 j∈rowMask gamgee192 d i↔Fe (vq d) i j=true:=by
 simp only [Fe,Bool.and_eq_true,decide_eq_true_eq]
 constructor
 ·intro h
  obtain ⟨t,ht,ab⟩:=mem_image.mp h
  obtain ⟨ak,ai⟩:=(mem_filter (p:=fun t:Pos 7 gamgee192.mult=>gamgee192.row t=i)).mp ht
  have aj:=((mem_filter (p:=fun t:Pos 7 gamgee192.mult=>word d.1.1 d.1.2 t=1)).mp ak).2
  have aa:=bitIdx3_lt t
  have ah:=congrArg Fin.val ai
  have af:=congrArg Fin.val ab
  change bitIdx3 t%128=i.val at ah
  change bitIdx3 t/128=j.val at af
  have ag:i.val+128*j.val=bitIdx3 t:=by omega
  exact ag▸⟨aa,(aoD d t).mpr aj⟩
 ·rintro ⟨an,hsel⟩
  have al:i.val<128:=i.isLt
  let k:=i.val+128*j.val
  let t:Pos 7 3:=(⟨k/128,by dsimp [k];omega⟩,xf 7 (k%128))
  have hidx:bitIdx3 t=k:=by
   change k/128*128+index (xf 7 (k%128))=k
   rw [Ye (by exact Nat.mod_lt _ (by decide))]
   omega
  apply mem_image.mpr
  refine ⟨t,(mem_filter (p:=fun t:Pos 7 gamgee192.mult=>gamgee192.row t=i)).mpr ⟨(mem_filter (p:=fun t:Pos 7 gamgee192.mult=>word d.1.1 d.1.2 t=1)).mpr ⟨mem_univ _,(aoD d t).mp (hidx▸hsel)⟩,Fin.ext ?_⟩,Fin.ext ?_⟩
  ·change bitIdx3 t%128=i.val
   rw [hidx];dsimp [k];omega
  ·change bitIdx3 t/128=j.val
   rw [hidx];dsimp [k];omega
theorem bEL: ∀w:Fin 254,∀j:Fin 3,
 ((List.range 128).any (fun i=>Fe w i j))=true:=by decide+kernel
theorem acA (d:Idx):active gamgee192 d=univ:=by
 apply eq_univ_of_forall
 intro j
 obtain ⟨i,aa,af⟩:=List.any_eq_true.mp (bEL (vq d) j)
 obtain ⟨t,ht,ab⟩:=mem_image.mp ((aoB d ⟨i,List.mem_range.mp aa⟩ j).mpr af)
 exact mem_image.mpr ⟨t,((mem_filter (p:=fun t:Pos 7 gamgee192.mult=>gamgee192.row t=⟨i,List.mem_range.mp aa⟩)).mp ht).1,ab⟩
def Fi (τ:Finset (Fin gamgee192.c)):ℕ:=
 (if (⟨0,by decide⟩:Fin gamgee192.c)∈τ then 1 else 0)+
 (if (⟨1,by decide⟩:Fin gamgee192.c)∈τ then 2 else 0)+
 (if (⟨2,by decide⟩:Fin gamgee192.c)∈τ then 4 else 0)
lemma bEO:Function.Injective Fi:=by decide+kernel
lemma bNw: ∀τ,Fi τ<8:=by decide+kernel
def S3 (w:Fin 254) (i:ℕ):ℕ:=
 (if Fe w i 0 then 1 else 0)+(if Fe w i 1 then 2 else 0)+(if Fe w i 2 then 4 else 0)
lemma bEN (d:Idx) (i:Fin gamgee192.a):
 Fi (rowMask gamgee192 d i)=S3 (vq d) i:=by
 unfold Fi S3
 simp only [aoB]
def Mb (w:Fin 254) (k:ℕ):ℕ:=
 (univ.filter fun i:Fin 128=>S3 w i=k).card
lemma bEP (d:Idx) (τ:Finset (Fin gamgee192.c)):
 sig gamgee192 d τ=Mb (vq d) (Fi τ):=by
 unfold sig Mb
 congr 1
 apply filter_congr
 intro i _
 exact bEO.eq_iff.symm.trans (by rw [bEN])
theorem bgD: ∀k:Fin 8,Fi (mi k.val)=k.val:=by decide+kernel
theorem bgX (d:Idx) (k:ℕ) (aa:k<8):
 sig gamgee192 d (mi k)=Mb (vq d) k:=by
 rw [bEP,bgD ⟨k,aa⟩]
end Gamgee.DFR.dI
end
section
open Finset
namespace Gamgee.DFR
open Gamgee.ReedMuller
noncomputable def vw:ℝ:=493*130/(500*82944)
noncomputable def zu:ℝ:=118701193495580256844287172732190630374466/2^160
theorem bkk:Nat.choose 56 13=1889912732400:=by decide
set_option exponentiation.threshold 3000000 in
theorem bkE:
 1889912732400^1000*118701193495580256844287172732190630374466^13000*2^265415≤
  2^2080000:=Nat.le_of_ble_eq_true rfl
theorem bk1 (N R B:ℝ):(N*(R/B)^13)^1000=N^1000*R^13000/B^13000:=by
 ring
theorem bkB:
 (Nat.choose 56 13:ℝ)*zu^13≤(2:ℝ)^(-(265415:ℝ)/1000):=by
 rw [bkk]
 push_cast
 have ag:0<(2:ℝ)^(-(265415:ℝ)/1000):=Real.rpow_pos_of_pos (by norm_num) _
 have af:0≤(1889912732400:ℝ)*zu^13:=by unfold zu;positivity
 rw [←pow_le_pow_iff_left₀ af ag.le (by norm_num:(1000:ℕ)≠0)]
 have ab:((2:ℝ)^(-(265415:ℝ)/1000))^(1000:ℕ)=1/2^(265415:ℕ):=by
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg,Real.rpow_natCast]
 rw [ab]
 have aa:((1889912732400:ℝ)*zu^13)^(1000:ℕ)=
  (1889912732400^1000*118701193495580256844287172732190630374466^13000:ℕ)/
   (2^2080000:ℕ):=by
  unfold zu
  rw [bk1,←pow_mul]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.reduceMul]
 rw [aa,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
 have:=bkE
 exact_mod_cast (by push_cast;exact_mod_cast this:
  ((1889912732400^1000*118701193495580256844287172732190630374466^13000:ℕ):ℝ)*
   (2:ℝ)^(265415:ℕ)≤((2^2080000:ℕ):ℝ))
end Gamgee.DFR
end
section
namespace Gamgee.DFR.dz
def cJ:Nat:=2^512
def TC:Nat:=cJ-1
theorem yl:0<cJ:=Nat.two_pow_pos 512
theorem biN:TC=cJ-1:=rfl
attribute [irreducible] cJ TC
def dy (a b:Nat):Nat:=(a*b+TC)/cJ
def uT (a b:Nat):Nat:=a*b/cJ
def uS (a b:Nat):Nat:=(a*cJ+(b-1))/b
def Fv (a b:Nat):Nat:=a*cJ/b
def uu (n d:Nat):Nat:=(n*cJ+(d-1))/d
def BP (n d:Nat):Nat:=n*cJ/d
def FA : Nat → Nat → Nat → Nat
 | 0, _, _ => cJ
 | f + 1, a, n =>
  bif n == 0 then cJ
  else bif n % 2 == 1 then dy a (FA f (dy a a) (n / 2)) else FA f (dy a a) (n / 2)
def Ay : Nat → Nat → Nat → Nat
 | 0, _, _ => cJ
 | f + 1, a, n =>
  bif n == 0 then cJ
  else bif n % 2 == 1 then uT a (Ay f (uT a a) (n / 2)) else Ay f (uT a a) (n / 2)
def d8 (a n:Nat):Nat:=FA 20 a n
def ig (a n:Nat):Nat:=Ay 20 a n
def Ms (n : Nat) : Nat → Nat
 | 0 => 1
 | k + 1 => (n - k) * Ms n k
def Mt : Nat → Nat
 | 0 => 1
 | k + 1 => (k + 1) * Mt k
def vV (n k:Nat):Nat:=Ms n k/Mt k
def fH:Nat:=64090
def dO:Nat:=41472000
def zm:Nat:=82944
def xC:Nat:=130
def w2:Nat:=260
def MA:Nat:=165888
def Ik:Nat:=165628
def uW (l:Nat):Nat:=BP (dO^(w2-l)-(dO-2*fH)^(w2-l)) (2*dO^(w2-l))
def uV (l:Nat):Nat:=uu (dO^(w2-l)-(dO-2*fH)^(w2-l)) (2*dO^(w2-l))
def Dt (t p:Nat):Nat:=cJ+(t-100)*p/100
def Av (t p:Nat):Nat:=cJ+((t-100)*p+99)/100
def FF (t aa ab:Nat):Nat:=uS (dy ((t*ab+99)/100) (cJ-aa)) (uT (Dt t aa) (Dt t aa))
def FH (t ab aa:Nat):Nat:=Fv (uT (t*ab/100) (cJ-aa)) (dy (Av t aa) (Av t aa))
def ME (ab aa:Nat):Nat:=
 ((List.range 49).map fun i=>
  (vV 96 (2*i)*vV (2*i) i)*dy (d8 aa (2*i)) (d8 (cJ-2*ab) (96-2*i))).sum
def TD (ab aa:Nat):Nat:=
 ((List.range 49).map fun i=>
  (vV 96 (2*i)*vV (2*i) i)*uT (ig ab (2*i)) (ig (cJ-2*aa) (96-2*i))).sum
structure Ds where
 base:Nat
 L:Nat
 R:Nat
 hf:List Nat
 ok:Bool
def MM (T t:Nat):Nat:=min (FH t (uW T) (uV T)) (FH t (uW 0) (uV 0))
def It (T t:Nat):Nat:=min (FF t (uW T) (uV T)) (FF t (uW 0) (uV 0))
def TP (T t:Nat):Nat:=
 min (FH t (cJ-uV T) (cJ-uW T)) (FH t (cJ-uV 0) (cJ-uW 0))
def MN (T t:Nat):Nat:=
 min (FF t (cJ-uV T) (cJ-uW T)) (FF t (cJ-uV 0) (cJ-uW 0))
def Tz (T t:Nat):Nat:=TD (MM T t) (It T t)
def Mx (T t:Nat):Nat:=ME (MM T t) (It T t)
def adT (T t:Nat):Nat:=ME (TP T t) (MN T t)
def Ig (T t e:Nat):Nat:=uS (dy (max cJ e) (Av t (cJ-uW T))) (Dt t (uW T))
def Ie (t:Nat):Nat:=uS (Av t (uV 1)) (Dt t (uW 0))
def Tm (T t:Nat):Nat:=
 dy (uS (d8 (Av t (uV 0)) 192) (BP (t^96) (100^96)))
  (min cJ ((Mx T t*t+(t-101))/(t-100)))
def Tt (T t e:Nat):List Nat:=(List.range 40).map fun h=>
 bif h<2 then cJ else dy (d8 (Ie t) h) (uu (dO-fH) dO+dy (uu fH dO) (d8 (Ig T t e) h))
def MB (T t e : Nat) : Bool :=
 (uS (adT T t) (Tz T t) ≤ ig e 192) && (uV 0 ≤ cJ) && (uV T ≤ cJ) &&
  (2 * It T t ≤ cJ) && (2 * MN T t ≤ cJ) && (0 < Tz T t) && (100 < t)
def ir (T t e:Nat):Ds:=⟨Tm T t,Ie t,Ig T t e,Tt T t e,MB T t e⟩
def Au (u:Nat):Nat:=
 ((List.range (min u xC+1)).map fun h=>
  bif xC-h≤zm-u then
   uu (vV (zm-u) (xC-h)*dO^u) (vV zm xC*fH^h*(dO-fH)^(u-h))
  else 0).foldl max 0
def zn:List (Nat×Nat×Nat):=
 (List.range 14).flatMap fun a=>(List.range 14).flatMap fun b=>(List.range 14).map fun c=>(a,b,c)
def Dy:List Nat:=zn.map fun p=>p.1+p.2.1+p.2.2
def ey (m h:Nat):Nat:=vV m h*130^h*82814^(m-h)
def uR (j:Nat) (p:Nat×Nat×Nat):Nat:=bif j==0 then p.1 else bif j==1 then p.2.1 else p.2.2
def zr:List Nat:=zn.map fun p=>uu (ey 13 p.1*ey 13 p.2.1*ey 13 p.2.2) (82944^39)
def xy (j:Nat):List Nat:=zn.map fun p=>
 uu (ey 13 p.1*ey 13 p.2.1*ey 13 p.2.2*(13-uR j p)*82944) (82944^39*13*82814)
def xA (j:Nat):List Nat:=zn.map fun p=>
 uu (ey 13 p.1*ey 13 p.2.1*ey 13 p.2.2*uR j p*82944) (82944^39*13*130)
def uq (τ:Nat) (p:Nat×Nat×Nat):Nat:=
 (bif τ%2==1 then p.1 else 0)+(bif τ/2%2==1 then p.2.1 else 0)+
  (bif τ/4%2==1 then p.2.2 else 0)
def xt (aa:List Nat) (ag:List Nat) (D:Nat):List Nat:=
 let ai:=(List.range 8).filter fun τ=>τ !=0&&aa.getD τ 0 !=0
 let ah:=ai.map fun τ=>(τ,(List.range 40).map fun h=>
  bif h<2 then cJ else d8 (ag.getD h 0) (aa.getD τ 0))
 zn.map fun p=>
  bif p.1+p.2.1+p.2.2≤D then
   max cJ (ah.foldl (fun af ab=>dy af (ab.2.getD (uq ab.1 p) 0)) cJ)
  else cJ
def Tp {α : Type} : List α → List (List α)
 | a0 :: aa :: ai :: aj :: ak :: al :: an :: ao :: aq :: ar :: ab :: af :: ag :: ah :: au =>
  [a0, aa, ai, aj, ak, al, an, ao, aq, ar, ab, af, ag, ah] :: Tp au
 | _ => []
def ad6 : List Nat → List Nat
 | [] => []
 | a :: l => a :: (ad6 l).map (max a)
def ad8 : List (List Nat) → List (List Nat)
 | [] => []
 | r :: aa => r :: (ad8 aa).map (List.zipWith max r)
def ad7 : List (List (List Nat)) → List (List (List Nat))
 | [] => []
 | r :: aa => r :: (ad7 aa).map (List.zipWith (List.zipWith max) r)
def Im (F:List Nat):List Nat:=
 ((ad7 ((Tp ((Tp F).map ad6)).map ad8)).map List.flatten).flatten
def Ih (F G:List Nat):Bool:=
 (List.zipWith (fun f g=>f≤g&&cJ≤g) F G).all id&&
 ((List.range 2744).zip (List.zip G (G.drop 1))).all (fun x=>(x.1+1)%14==0||x.2.1≤x.2.2)&&
 ((List.range 2744).zip (List.zip G (G.drop 14))).all (fun x=>(x.1+14)/14%14==0||x.2.1≤x.2.2)&&
 (List.zip G (G.drop 196)).all (fun x=>x.1≤x.2)&&
 G.length==2744
structure BM where
 pm:List Nat
 p0:Nat→List Nat
 p1:Nat→List Nat
def zq (P:Nat→Bool) (aa:List Nat):Nat:=
 ((List.zip Dy aa).map fun x=>bif P x.1 then x.2 else 0).sum
def MP (dl1 Z s:Nat):Nat:=
 bif dl1==0 then d8 Z MA else dy (d8 Z (MA-1)) (MA*s)
def Mp (aa dl1 C A B af ag:Nat):Nat:=
 let ah:=max cJ (uS (aa*A) ((w2-aa)*B))
 let ab:=max cJ (Fv (aa*A) ((w2-aa)*B))
 let Z:=A+dy B ah
 bif dl1==0 then
  13*uS (dy (d8 C Ik) (d8 Z w2)) (ig ab aa)
 else
  13*(uS (dy (Ik*af) (dy (d8 C (Ik-1)) (d8 Z w2))) (ig ab aa)+
   uS (dy (w2*ag) (dy (d8 C Ik) (d8 Z (w2-1)))) (ig ab (aa-1)))
def Fz (W:BM) (G:List Nat) (ab dl1:Nat):Nat:=
 bif ab==0 then
  let aa:=List.zipWith dy W.pm G
  MP dl1 aa.sum (zq (fun g=>dl1≤g) aa)
 else
  ((List.range 3).map fun j=>
   let p0:=List.zipWith dy (W.p0 j) G
   let p1:=List.zipWith dy (W.p1 j) G
   Mp ab dl1 p0.sum (zq (fun g=>g==1) p1) (zq (fun g=>1<g) p1)
    (zq (fun g=>dl1≤g) p0) (zq (fun g=>dl1≤g) p1)).sum
structure SR where
 val:Nat
 ok:Bool
def aea (W:BM) (ab:List Nat) (af T dl1 D t e:Nat):SR:=
 let aa:=ir T t e
 let F:=xt ab aa.hf D
 let G:=Im F
 {val:=dy (d8 aa.base 13) (Fz W G af dl1),ok:=aa.ok&&Ih F G}
def eU (W:BM) (aa:List Nat) (ab T dl1 D t e v:Nat):Bool:=
 match aea W aa ab T dl1 D t e with
 |⟨x,b⟩=>x==v&&b
def adS:List (Nat×Nat):=[(0,22),(23,42),(43,72),(73,132),(133,260)]
def adD:List (Nat×Nat):=[(0,7),(8,12),(13,18),(19,27),(28,39)]
def Ic (ag:List Nat) (aa ab af:Nat):Nat:=
 ((List.range 8).map fun τ=>
  let k:=τ%2+τ/2%2+τ/4%2
  bif k==0 then cJ else d8 (bif k==1 then aa else bif k==2 then ab else af) (2*ag.getD τ 0)).foldl dy cJ
end Gamgee.DFR.dz
end
section
namespace Gamgee.DFR.dz
@[irreducible] noncomputable def cx (a:ℕ):ℝ:=(a:ℝ)/(cJ:ℝ)
theorem mj:(0:ℝ)<(cJ:ℝ):=by exact_mod_cast yl
theorem gN (a:ℕ):0≤cx a:=by unfold cx;exact div_nonneg (Nat.cast_nonneg _) mj.le
theorem fm:cx cJ=1:=by unfold cx;exact div_self mj.ne'
theorem TK:cx 0=0:=by simp [cx]
theorem xv {a b:ℕ} (h:a≤b):cx a≤cx b:=by
 unfold cx;exact div_le_div_of_nonneg_right (by exact_mod_cast h) mj.le
theorem ad5 {a b:ℕ}:cx a≤cx b↔a≤b:=by
 unfold cx;rw [div_le_div_iff_of_pos_right mj];exact Nat.cast_le
theorem bi2 {a b:ℕ}:cx a<cx b↔a<b:=by
 unfold cx;rw [div_lt_div_iff_of_pos_right mj];exact Nat.cast_lt
theorem TJ {a:ℕ} (h:0<a):0<cx a:=by unfold cx;exact div_pos (by exact_mod_cast h) mj
theorem DD (a b:ℕ):cx (a+b)=cx a+cx b:=by unfold cx;push_cast;ring
theorem xw (k a:ℕ):cx (k*a)=k*cx a:=by unfold cx;push_cast;ring
theorem BQ {a b:ℕ} (h:b≤a):cx (a-b)=cx a-cx b:=by
 unfold cx;rw [Nat.cast_sub h];ring
theorem MJ (a b:ℕ):cx (max a b)=max (cx a) (cx b):=by
 rcases le_total a b with h|h
 ·rw [max_eq_right h,max_eq_right (xv h)]
 ·rw [max_eq_left h,max_eq_left (xv h)]
theorem Ir (a b:ℕ):cx (min a b)=min (cx a) (cx b):=by
 rcases le_total a b with h|h
 ·rw [min_eq_left h,min_eq_left (xv h)]
 ·rw [min_eq_right h,min_eq_right (xv h)]
theorem Iq (l:List ℕ):cx l.sum=(l.map cx).sum:=by
 induction l with
 |nil=>simp [TK]
 |cons a l aa=>simp [DD,aa]
theorem bh8 (x d:ℕ) (aa:0<d):x≤(x+(d-1))/d*d:=by
 have:=Nat.lt_div_mul_add (a:=x+(d-1)) aa
 omega
theorem bix (x d:ℕ):x/d*d≤x:=Nat.div_mul_le_self x d
theorem Mn (x d:ℕ) (aa:0<d):(x:ℝ)/d≤(((x+(d-1))/d:ℕ):ℝ):=by
 rw [div_le_iff₀ (by exact_mod_cast aa)]
 exact_mod_cast bh8 x d aa
theorem Mu (x d:ℕ) (aa:0<d):(((x/d:ℕ)):ℝ)≤(x:ℝ)/d:=by
 rw [le_div_iff₀ (by exact_mod_cast aa)]
 exact_mod_cast bix x d
theorem Mz (a b:ℕ):cx a*cx b≤cx (dy a b):=by
 have h:=Mn (a*b) cJ yl
 unfold dy cx;rw [biN]
 rw [div_mul_div_comm,←div_div];push_cast at h⊢
 exact div_le_div_of_nonneg_right h mj.le
theorem biM (a b:ℕ):cx (uT a b)≤cx a*cx b:=by
 have h:=Mu (a*b) cJ yl
 unfold uT cx
 rw [div_mul_div_comm,←div_div];push_cast at h⊢
 exact div_le_div_of_nonneg_right h mj.le
theorem adI (a b:ℕ) (aa:0<b):cx a/cx b≤cx (uS a b):=by
 have h:=Mn (a*cJ) b aa
 unfold uS cx
 have e:(a:ℝ)/cJ/(b/cJ)=((a*cJ:ℕ):ℝ)/(b:ℕ)/cJ:=by
  have:=mj.ne';push_cast;field_simp
 rw [e]
 exact div_le_div_of_nonneg_right h mj.le
theorem adH (a b:ℕ) (aa:0<b):cx (Fv a b)≤cx a/cx b:=by
 have h:=Mu (a*cJ) b aa
 unfold Fv cx
 have e:(a:ℝ)/cJ/(b/cJ)=((a*cJ:ℕ):ℝ)/(b:ℕ)/cJ:=by
  have:=mj.ne';push_cast;field_simp
 rw [e]
 exact div_le_div_of_nonneg_right h mj.le
theorem DA (n d:ℕ) (aa:0<d):(n:ℝ)/d≤cx (uu n d):=by
 have h:=Mn (n*cJ) d aa
 unfold uu cx
 have e:(n:ℝ)/d=((n*cJ:ℕ):ℝ)/(d:ℕ)/cJ:=by
  have:=mj.ne';push_cast;field_simp
 rw [e]
 exact div_le_div_of_nonneg_right h mj.le
theorem ad3 (n d:ℕ) (aa:0<d):cx (BP n d)≤(n:ℝ)/d:=by
 have h:=Mu (n*cJ) d aa
 unfold BP cx
 have e:(n:ℝ)/d=((n*cJ:ℕ):ℝ)/(d:ℕ)/cJ:=by
  have:=mj.ne';push_cast;field_simp
 rw [e]
 exact div_le_div_of_nonneg_right h mj.le
theorem ur {x y:ℝ} {a b:ℕ} (ag:0≤x) (af:0≤y) (aa:x≤cx a) (ab:y≤cx b):
 x*y≤cx (dy a b):=
 (mul_le_mul aa ab af (gN _)).trans (Mz a b)
theorem Ij {x y:ℝ} {a b:ℕ} (aa:cx a≤x) (ab:cx b≤y):
 cx (uT a b)≤x*y:=
 (biM a b).trans (mul_le_mul aa ab (gN _) ((gN _).trans aa))
theorem Dz {x y:ℝ} {a b:ℕ} (ah:0≤x) (af:x≤cx a) (ag:cx b≤y) (aa:0<b):
 x/y≤cx (uS a b):=by
 have ab:0<cx b:=TJ aa
 calc x/y≤cx a/cx b:=div_le_div₀ (gN _) af ab ag
  _≤_:=adI a b aa
theorem bio {x y:ℝ} {a b:ℕ} (aa:cx a≤x) (ag:0<y) (af:y≤cx b) (ab:0<b):
 cx (Fv a b)≤x/y:=
 (adH a b ab).trans (div_le_div₀ ((gN _).trans aa) aa ag af)
theorem adZ : ∀ (f a n : ℕ) (x : ℝ), 0 ≤ x → x ≤ cx a → n < 2 ^ f → x ^ n ≤ cx (FA f a n)
  | 0, a, n, x, _, _, ab => by
    have : n = 0 := by simpa using ab
    subst this; simp [FA, fm]
  | f + 1, a, n, x, aa, ag, ab => by
    unfold FA
    by_cases ah : n = 0
    · subst ah; simp [fm]
    have al : x * x ≤ cx (dy a a) := ur aa aa ag ag
    have ak : n / 2 < 2 ^ f := by rw [pow_succ] at ab; omega
    have aj := adZ f (dy a a) (n / 2) (x * x) (mul_nonneg aa aa) al ak
    have ai : x ^ n = x ^ (n % 2) * (x * x) ^ (n / 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
    rw [show (n == 0) = false by simpa using ah, Bool.cond_false]
    by_cases af : n % 2 = 1
    · rw [show (n % 2 == 1) = true by simpa using af, Bool.cond_true]
      rw [ai, af, pow_one]
      exact ur aa (pow_nonneg (mul_nonneg aa aa) _) ag aj
    · have : n % 2 = 0 := by omega
      rw [show (n % 2 == 1) = false by simpa using af, Bool.cond_false]
      rw [ai, this, pow_zero, one_mul]
      exact aj
theorem adX : ∀ (f a n : ℕ) (x : ℝ), cx a ≤ x → n < 2 ^ f → cx (Ay f a n) ≤ x ^ n
  | 0, a, n, x, _, ab => by
    have : n = 0 := by simpa using ab
    subst this; simp [Ay, fm]
  | f + 1, a, n, x, aa, ab => by
    unfold Ay
    by_cases ag : n = 0
    · subst ag; simp [fm]
    have al : 0 ≤ x := (gN _).trans aa
    have ak : cx (uT a a) ≤ x * x := Ij aa aa
    have aj : n / 2 < 2 ^ f := by rw [pow_succ] at ab; omega
    have ai := adX f (uT a a) (n / 2) (x * x) ak aj
    have ah : x ^ n = x ^ (n % 2) * (x * x) ^ (n / 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
    rw [show (n == 0) = false by simpa using ag, Bool.cond_false]
    by_cases af : n % 2 = 1
    · rw [show (n % 2 == 1) = true by simpa using af, Bool.cond_true]
      rw [ah, af, pow_one]
      exact Ij aa ai
    · have : n % 2 = 0 := by omega
      rw [show (n % 2 == 1) = false by simpa using af, Bool.cond_false]
      rw [ah, this, pow_zero, one_mul]
      exact ai
theorem vW {x:ℝ} {a:ℕ} (n:ℕ) (af:0≤x) (ab:x≤cx a) (aa:n<2^20):
 x^n≤cx (d8 a n):=adZ 20 a n x af ab aa
theorem MG {x:ℝ} {a:ℕ} (n:ℕ) (ab:cx a≤x) (aa:n<2^20):
 cx (ig a n)≤x^n:=adX 20 a n x ab aa
theorem My {a b : ℕ} (aa : cJ ≤ a) (ab : cJ ≤ b) : cJ ≤ uT a b := by
 unfold uT
 rw [Nat.le_div_iff_mul_le yl]
 exact Nat.mul_le_mul aa ab
theorem adY : ∀ (f a n : ℕ), cJ ≤ a → cJ ≤ Ay f a n
  | 0, a, n, _ => by unfold Ay; exact Nat.le_refl _
  | f + 1, a, n, aa => by
    unfold Ay
    have ab := adY f (uT a a) (n / 2) (My aa aa)
    cases n == 0
    · cases n % 2 == 1
      · rw [Bool.cond_false, Bool.cond_false]; exact ab
      · rw [Bool.cond_false, Bool.cond_true]; exact My aa ab
    · rw [Bool.cond_true]
theorem TE {a:ℕ} (n:ℕ) (aa:cJ≤a):0< ig a n:=
 lt_of_lt_of_le yl (adY 20 a n aa)
end Gamgee.DFR.dz
end
section
namespace Gamgee.DFR.dz
open Gamgee.DFR Finset
attribute [local irreducible] Mpk v0 v1 Vt bt pl Ech Rch Lch base
noncomputable def cP:ℝ:=(fH:ℝ)/dO
theorem BL:fH=64090:=rfl
theorem yk:dO=41472000:=rfl
theorem TG:0<cP:=by unfold cP;rw [BL,yk];norm_num
theorem TF:cP<1/2:=by unfold cP;rw [BL,yk];norm_num
theorem Fx (f:ℕ→ℝ) (n:ℕ):
 ((List.range n).map f).sum= ∑i∈Finset.range n,f i:=by
 induction n with
 |zero=>simp
 |succ n aa=>rw [List.range_succ,List.map_append,List.sum_append,aa,Finset.sum_range_succ];simp
theorem bim (n k:ℕ):Ms n k=n.descFactorial k:=by
 induction k with
 |zero=>rfl
 |succ k aa=>simp [Ms,Nat.descFactorial_succ,aa]
theorem biu (k:ℕ):Mt k=k.factorial:=by
 induction k with
 |zero=>rfl
 |succ k aa=>simp [Mt,Nat.factorial_succ,aa]
theorem Du (n k:ℕ):vV n k=n.choose k:=by
 rw [vV,bim,biu,Nat.choose_eq_descFactorial_div_factorial]
theorem TI (k a d:ℕ) (aa:0<d):
 (k:ℝ)/d*cx a≤cx ((k*a+(d-1))/d):=by
 have h:=Mn (k*a) d aa
 unfold cx
 have e:(k:ℝ)/d*((a:ℝ)/cJ)=((k*a:ℕ):ℝ)/d/cJ:=by push_cast;ring
 rw [e]
 exact div_le_div_of_nonneg_right h mj.le
theorem ad4 (k a d:ℕ) (aa:0<d):
 cx ((k*a)/d)≤(k:ℝ)/d*cx a:=by
 have h:=Mu (k*a) d aa
 unfold cx
 have e:(k:ℝ)/d*((a:ℝ)/cJ)=((k*a:ℕ):ℝ)/d/cJ:=by push_cast;ring
 rw [e]
 exact div_le_div_of_nonneg_right h mj.le
theorem Tx {a:ℕ} {x:ℝ} (aa:cx a≤x) (ab:x≤1):a≤cJ:=by
 rw [←ad5,fm];exact aa.trans ab
theorem biU (l:ℕ) (ai:l≤260):
 pl cP 130 l=((dO^(w2-l)-(dO-2*fH)^(w2-l):ℕ):ℝ)/((2*dO^(w2-l):ℕ):ℝ):=by
 have af:2*130-l=w2-l:=rfl
 have ag:(dO-2*fH)^(w2-l)≤dO^(w2-l):=Nat.pow_le_pow_left (Nat.sub_le _ _) _
 have ab:2*fH≤dO:=by rw [BL,yk];norm_num
 have ah:(0:ℝ)<dO:=by rw [yk];norm_num
 have aa:1-2*((fH:ℝ)/dO)=((dO:ℝ)-2*fH)/dO:=by field_simp
 unfold pl cP
 rw [af,Nat.cast_sub ag,aa,div_pow]
 push_cast [Nat.cast_sub ab]
 field_simp
theorem MD (l:ℕ) (ab:l≤260):cx (uW l)≤pl cP 130 l∧pl cP 130 l≤cx (uV l):=by
 have aa:0<2*dO^(w2-l):=by rw [yk];positivity
 rw [biU l ab]
 exact ⟨ad3 _ _ aa,DA _ _ aa⟩
theorem Il (l:ℕ) (aa:l≤260):0≤pl cP 130 l:=
 (gN _).trans (MD l aa).1
theorem MF (l:ℕ):pl cP 130 l≤1/2:=by
 unfold pl
 have:0≤(1-2*cP)^(2*130-l):=pow_nonneg (by linarith [TF]) _
 linarith
theorem ML {t:ℕ} (ht:100<t):1<(t:ℝ)/100:=by
 rw [lt_div_iff₀ (by norm_num)];exact_mod_cast (by omega:100<t)
theorem ael {t:ℕ} (ht:100<t):(t:ℝ)/100-1=((t-100:ℕ):ℝ)/100:=by
 rw [Nat.cast_sub ht.le];ring
theorem Tl {t aa:ℕ} {p ab:ℝ} (af:ab=(t:ℝ)/100) (ht:100<t) (ah:cx aa≤p):
 cx (Dt t aa)≤bt ab p:=by
 subst af
 unfold Dt bt
 rw [DD,fm,ael ht]
 have:=ad4 (t-100) aa 100 (by norm_num)
 have ag:(0:ℝ)≤((t-100:ℕ):ℝ)/100:=by positivity
 push_cast at this⊢
 nlinarith
theorem Mm {t aa:ℕ} {p ab:ℝ} (af:ab=(t:ℝ)/100) (ht:100<t) (ah:p≤cx aa):
 bt ab p≤cx (Av t aa):=by
 subst af
 unfold Av bt
 rw [DD,fm,ael ht]
 have:=TI (t-100) aa 100 (by norm_num)
 have ag:(0:ℝ)≤((t-100:ℕ):ℝ)/100:=by positivity
 push_cast at this⊢
 nlinarith
theorem MC (t aa:ℕ):cJ≤Dt t aa:=Nat.le_add_right _ _
theorem adV (t aa:ℕ):cJ≤Av t aa:=Nat.le_add_right _ _
theorem To {t:ℕ} {p aa:ℝ} (ab:aa=(t:ℝ)/100) (ht:100<t) (af:0≤p):
 1≤bt aa p:=by
 subst ab
 unfold bt;have:=ML ht;nlinarith
theorem biO {a b : ℕ} (aa : cJ ≤ a) (ab : cJ ≤ b) : cJ ≤ dy a b := by
 have af := My aa ab
 have ag : uT a b ≤ dy a b := by
  unfold uT dy; exact Nat.div_le_div_right (Nat.le_add_right _ _)
 omega
theorem MO {t ab aa:ℕ} {p ag:ℝ} (ax:ag=(t:ℝ)/100) (ht:100<t)
 (af:cx ab≤p) (aq:p≤cx aa) (ao:p≤1) (ar:aa≤cJ):
 cx (FH t ab aa)≤Vt ag p∧Vt ag p≤cx (FF t ab aa):=by
 subst ax
 have an:0≤p:=(gN _).trans af
 have au:ab≤cJ:=Tx af ao
 have ay:=To rfl ht an
 have ai:=Tl rfl ht af
 have ah:=Mm rfl ht aq
 have hq0:0≤1-p:=by linarith
 have al:cx (cJ-aa)≤1-p:=by rw [BQ ar,fm];linarith
 have ak:1-p≤cx (cJ-ab):=by rw [BQ au,fm];linarith
 have aw:cx (t*ab/100)≤(t:ℝ)/100*p:=by
  have:=ad4 t ab 100 (by norm_num)
  have aj:(0:ℝ)≤(t:ℝ)/100:=by positivity
  push_cast at this;nlinarith
 have av:(t:ℝ)/100*p≤cx ((t*aa+99)/100):=by
  have:=TI t aa 100 (by norm_num)
  have aj:(0:ℝ)≤(t:ℝ)/100:=by positivity
  push_cast at this;nlinarith
 have e:Vt ((t:ℝ)/100) p=((t:ℝ)/100*p)*(1-p)/(bt ((t:ℝ)/100) p*bt ((t:ℝ)/100) p):=by
  unfold Vt;ring
 rw [e]
 constructor
 ·unfold FH
  refine bio (Ij aw al) (by positivity) (ur (by linarith) (by linarith) ah ah) ?_
  exact lt_of_lt_of_le yl (biO (adV _ _) (adV _ _))
 ·unfold FF
  refine Dz (mul_nonneg (by positivity) hq0)
   (ur (by positivity) hq0 av ak) (Ij ai ai) ?_
  exact lt_of_lt_of_le yl (My (MC _ _) (MC _ _))
theorem adx {t:ℕ} {p aa:ℝ} (af:aa=(t:ℝ)/100) (ht:100<t) (ab:0≤p)
 (ag:p≤1):0≤Vt aa p:=by
 subst af
 unfold Vt
 have:=ML ht
 apply div_nonneg _ (sq_nonneg _)
 exact mul_nonneg (mul_nonneg (by linarith) ab) (by linarith)
theorem adt (v:ℝ):Mpk 192 v= ∑i∈Finset.range 49,
 ((vV 96 (2*i)*vV (2*i) i:ℕ):ℝ)*(v^(2*i)*(1-2*v)^(96-2*i)):=by
 unfold Mpk
 norm_num only
 refine Finset.sum_congr rfl fun i _=>?_
 rw [Du,Du];push_cast;ring
theorem adW {ab aa:ℕ} {v:ℝ} (ag:cx ab≤v) (al:v≤cx aa) (ah:2*aa≤cJ):
 cx (TD ab aa)≤Mpk 192 v∧Mpk 192 v≤cx (ME ab aa):=by
 have ak:0≤v:=(gN _).trans ag
 have ar:ab≤aa:=by rw [←ad5];exact ag.trans al
 have an:2*ab≤cJ:=le_trans (by omega) ah
 have ai:cx (cJ-2*aa)≤1-2*v:=by
  rw [BQ ah,fm,xw];push_cast;linarith
 have aq:1-2*v≤cx (cJ-2*ab):=by
  rw [BQ an,fm,xw];push_cast;linarith
 have aj:0≤1-2*v:=(gN _).trans ai
 rw [adt]
 constructor
 ·unfold TD
  rw [Iq,List.map_map,Fx]
  refine Finset.sum_le_sum fun i af=>?_
  have ao:i<49:=Finset.mem_range.mp af
  simp only [Function.comp,xw]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact Ij (MG _ ag (by omega)) (MG _ ai (by omega))
 ·unfold ME
  rw [Iq,List.map_map,Fx]
  refine Finset.sum_le_sum fun i af=>?_
  have ao:i<49:=Finset.mem_range.mp af
  simp only [Function.comp,xw]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact ur (pow_nonneg ak _) (pow_nonneg aj _)
   (vW _ ak al (by omega)) (vW _ aj aq (by omega))
theorem adu {v:ℝ} (aa:0≤v) (ab:v≤1/2):0≤Mpk 192 v:=by
 rw [adt]
 exact Finset.sum_nonneg fun i _=>
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg aa _) (pow_nonneg (by linarith) _))
theorem zo {a b:ℝ} (h:a<b):a≤b:=le_of_lt h
theorem biY {a b c:ℝ} (aa:a<b) (ab:b≤c):a<c:=lt_of_lt_of_le aa ab
theorem biX {n d:ℕ} (aa:0<d) (h:d≤n):cJ≤BP n d:=by
 unfold BP;rw [Nat.le_div_iff_mul_le aa,mul_comm];exact Nat.mul_le_mul_right _ h
theorem bi1 {x y:ℝ} (aa:0≤x) (ab:0≤y) (h:x≤y^192):
 x^((1:ℝ)/((192:ℕ):ℝ))≤y:=by
 calc x^((1:ℝ)/((192:ℕ):ℝ))≤(y^192)^((1:ℝ)/((192:ℕ):ℝ)):=
  Real.rpow_le_rpow aa h (by positivity)
  _=y:=by rw [one_div];exact Real.pow_rpow_inv_natCast ab (by norm_num)
theorem adL           (T t e : ℕ) (aa : ℝ) (ab  : aa = (t : ℝ) / 100) (aA : T ≤ 260)
 (aD  : (ir      T t e).ok = true) :
 base 192 cP 130 aa T ≤ cx (ir      T t e).base ∧
 0 ≤ Lch cP 130 aa ∧ Lch cP 130 aa ≤ cx (ir      T t e).L ∧
 0 ≤ Rch 192 cP 130 aa T ∧ Rch 192 cP 130 aa T ≤ cx (ir      T t e).R ∧
 ∀ h, 2 ≤ h → h < 40 →
  Lch cP 130 aa ^ h * (1 - cP + cP * Rch 192 cP 130 aa T ^ h) ≤
   cx ((ir      T t e).hf.getD h 0) := by
 simp only [     ir,  MB, Bool.and_eq_true, decide_eq_true_eq] at aD 
 obtain ⟨⟨⟨⟨⟨⟨    bL,   aF⟩,   aI⟩,   aM⟩,   aP⟩,   aB⟩, ht⟩ := aD 
 have aL   : 1 < aa := ab  ▸ ML    ht
 obtain ⟨  aj,   aq⟩ := MD       0 (by norm_num)
 obtain ⟨  ak,   aJ⟩ := MD       T aA
 obtain ⟨-,   bE⟩ := MD       1 (by norm_num)
 have ag   := Il        0 (by norm_num)
 have aH   := Il        T aA
 have aG   := Il        1 (by norm_num)
 have aE   : pl cP 130 0 ≤ 1 := (MF         0).trans (by norm_num)
 have ah   : pl cP 130 T ≤ 1 := (MF         T).trans (by norm_num)
 have bF    : uW  T ≤ cJ  := Tx           ak   ah  
 have bD    : uW  0 ≤ cJ  := Tx           aj   aE  
 have bH   : cx (cJ  - uV  0) ≤ 1 - pl cP 130 0 := by rw [BQ       aF,     fm]; linarith only [  aq]
 have bI   : 1 - pl cP 130 0 ≤ cx (cJ  - uW  0) := by rw [BQ        bD,     fm]; linarith only [  aj]
 have bJ   : cx (cJ  - uV  T) ≤ 1 - pl cP 130 T := by rw [BQ       aI,     fm]; linarith only [  aJ]
 have aK   : 1 - pl cP 130 T ≤ cx (cJ  - uW  T) := by rw [BQ        bF,     fm]; linarith only [  ak]
 obtain ⟨  bb,   bc⟩ := MO        ab  ht ak   aJ   ah   aI  
 obtain ⟨  a_,   ba⟩ := MO        ab  ht aj   aq   aE   aF  
 obtain ⟨  bh,   bj⟩ := MO        ab  ht bJ   aK   (by linarith only [  aH]) (Nat.sub_le _ _)
 obtain ⟨  bd,   bf⟩ := MO        ab  ht bH   bI   (by linarith only [  ag]) (Nat.sub_le _ _)
 have aN   : cx (MM   T t) ≤ v0 cP 130 aa T := by
  unfold MM   v0; rw [    Ir]; exact min_le_min bb   a_  
 have aO   : v0 cP 130 aa T ≤ cx (It   T t) := by
  unfold It   v0; rw [    Ir]; exact min_le_min bc   ba  
 have aQ   : cx (TP   T t) ≤ v1 cP 130 aa T := by
  unfold TP   v1; rw [    Ir]; exact min_le_min bh   bd  
 have aR   : v1 cP 130 aa T ≤ cx (MN   T t) := by
  unfold MN   v1; rw [    Ir]; exact min_le_min bj   bf  
 obtain ⟨  ao,   av⟩ := adW         aN   aO   aM  
 obtain ⟨-,   ax⟩ := adW         aQ   aR   aP  
 change cx (Tz   T t) ≤ _ at ao  
 change _ ≤ cx (Mx   T t) at av  
 change _ ≤ cx (adT  T t) at ax  
 have bR   : 0 ≤ v0 cP 130 aa T := (gN        _).trans aN  
 have bO   : 0 ≤ v1 cP 130 aa T := (gN        _).trans aQ  
 have bS      : v0 cP 130 aa T ≤ 1 / 2 := by
  have := xv      aM; rw [        xw,     fm] at this; push_cast at this; linarith only [this,   aO]
 have bP      : v1 cP 130 aa T ≤ 1 / 2 := by
  have := xv      aP; rw [        xw,     fm] at this; push_cast at this; linarith only [this,   aR]
 have aY     : 0 < Mpk 192 (v0 cP 130 aa T) := by
  have := TJ     aB  
  linarith only [this,   ao]
 have aw   : 0 ≤ Mpk 192 (v1 cP 130 aa T) := adu        bO   bP     
 have au   : 0 ≤ Mpk 192 (v0 cP 130 aa T) := by linarith only [    aY]
 have aW : Ech 192 cP 130 aa T ≤ cx (max cJ  e) := by
  unfold Ech
  rw [    MJ,     fm]
  refine max_le_max le_rfl (bi1          (div_nonneg aw     au) (gN        _) ?_)
  calc Mpk 192 (v1 cP 130 aa T) / Mpk 192 (v0 cP 130 aa T) ≤ cx (uS   _ _) :=
   Dz         aw   ax   ao   aB  
   _ ≤ cx (ig   e 192) := xv    bL    
   _ ≤ cx e ^ 192 := MG         192 le_rfl (by norm_num)
 have al  : 0 ≤ Ech 192 cP 130 aa T := by unfold Ech; exact le_trans zero_le_one (le_max_left _ _)
 have af  : ∀ p : ℝ, 0 ≤ p → 0 < bt aa p := fun p bC => biY             zero_lt_one (To        ab  ht bC)
 have ay   : Rch 192 cP 130 aa T ≤ cx (Ig T t e) := by
  unfold Rch Ig
  refine Dz         (mul_nonneg al  (zo        (af  _ (by linarith only [  ah]))))
   (ur         al  (zo        (af  _ (by linarith only [  ah]))) aW (Mm     ab  ht   aK)) (Tl     ab  ht   ak)
   (lt_of_lt_of_le yl      (MC         _ _))
 have ai  : 0 ≤ Rch 192 cP 130 aa T := by
  unfold Rch; exact div_nonneg (mul_nonneg al  (zo        (af  _ (by linarith only [  ah])))) (zo        (af  _   aH))
 have ar   : Lch cP 130 aa ≤ cx (Ie t) := by
  unfold Lch Ie
  exact Dz         (zo        (af  _   aG)) (Mm     ab  ht   bE) (Tl     ab  ht   aj)
   (lt_of_lt_of_le yl      (MC         _ _))
 have an  : 0 ≤ Lch cP 130 aa := by unfold Lch; exact div_nonneg (zo        (af  _   aG)) (zo        (af  _   ag))
 refine ⟨?_,  an,   ar,  ai,   ay, ?_⟩
 ·
  show _ ≤ cx (Tm    T t)
  unfold base Tm   
  have bg  : (192 : ℕ) / 2 = 96 := rfl
  rw [ bg]
  have bk   : cx (BP   (t ^ 96) (100 ^ 96)) ≤ aa ^ 96 := by
   have := ad3     (t ^ 96) (100 ^ 96) (by positivity)
   rw [ ab, div_pow]; simp only [Nat.cast_pow, Nat.cast_ofNat] at this; exact this
  have bl      : 0 < BP   (t ^ 96) (100 ^ 96) :=
   lt_of_lt_of_le yl      (biX         (by positivity) (Nat.pow_le_pow_left ht.le 96))
  have bu   : bt aa (pl cP 130 0) ^ 192 ≤ cx (d8   (Av  t (uV  0)) 192) :=
   vW         192 (zo        (af  _   ag)) (Mm     ab  ht   aq) (by norm_num)
  have bq   : min 1 (Mpk 192 (v0 cP 130 aa T) * aa / (aa - 1)) ≤
   cx (min cJ  ((Mx   T t * t + (t - 101)) / (t - 100))) := by
   rw [    Ir,     fm]
   refine min_le_min le_rfl ?_
   have bo := TI              t (Mx   T t) (t - 100) (by omega)
   have aT : t - 101 = t - 100 - 1 := by omega
   rw [aT, mul_comm _ t]
   refine le_trans ?_ bo
   have aU : Mpk 192 (v0 cP 130 aa T) * aa / (aa - 1) =
    (t : ℝ) / ((t - 100 : ℕ) : ℝ) * Mpk 192 (v0 cP 130 aa T) := by
    generalize Mpk 192 (v0 cP 130 aa T) = M
    rw [ ab, Nat.cast_sub ht.le, show (t : ℝ) / 100 - 1 = ((t : ℝ) - 100) / 100 by ring,
     mul_div_assoc, div_div_div_cancel_right₀ (by norm_num : (100 : ℝ) ≠ 0), mul_comm]
    norm_num
   rw [aU]
   exact mul_le_mul_of_nonneg_left av   (by positivity)
  have bs    : 0 ≤ min 1 (Mpk 192 (v0 cP 130 aa T) * aa / (aa - 1)) :=
   le_min zero_le_one (div_nonneg (mul_nonneg au   (by linarith only [  aL])) (by linarith only [  aL]))
  exact ur         (div_nonneg (pow_nonneg (zo        (af  _   ag)) _) (by positivity)) bs   
   (Dz         (pow_nonneg (zo        (af  _   ag)) _) bu   bk        bl) bq  
 ·
  intro h bQ aV 
  have bn   : (ir      T t e).hf.getD h 0 =
   dy   (d8   (Ie t) h) (uu   (dO - fH) dO + dy   (uu   fH dO) (d8   (Ig T t e) h)) := by
   show (Tt  T t e).getD h 0 = _
   unfold Tt 
   rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range  aV]
   simp only [Option.map_some, Option.getD_some]
   rw [show decide (h < 2) = false by simp; omega, Bool.cond_false]
  rw [  bn]
  have hQ : 0 < dO := by rw [    yk]; norm_num
  have bx  : 1 - cP ≤ cx (uu   (dO - fH) dO) := by
   refine le_trans (le_of_eq ?_) (DA      _ _ hQ)
   have : fH ≤ dO := by rw [    BL,     yk]; norm_num
   unfold cP; rw [Nat.cast_sub this]; field_simp
  have bK  : cP ≤ cx (uu   fH dO) := DA      _ _ hQ
  have aZ  := vW         h ai  ay   (by omega)
  have aX  := vW         h an  ar   (by omega)
  refine ur         (pow_nonneg an  _) (by have := pow_nonneg ai  h; nlinarith only [   TF,     TG, this]) aX  ?_
  rw [    DD]
  exact add_le_add bx  (ur         TG.le     (pow_nonneg ai  _) bK   aZ)
end Gamgee.DFR.dz
end
section
namespace Gamgee.DFR.dz
def dec (i:ℕ):ℕ×ℕ×ℕ:=(i/196,i/14%14,i%14)
def enc (a b c:ℕ):ℕ:=196*a+14*b+c
theorem ad2:zn=(List.range 2744).map dec:=by decide+kernel
theorem xu:zn.length=2744:=by rw [ad2];simp
theorem Io (i:ℕ) (h:i<zn.length):zn[i]=dec i:=by
 simp only [ad2,List.getElem_map,List.getElem_range]
theorem bik {a b c:ℕ} (aa:a<14) (ab:b<14) (af:c<14):dec (enc a b c)=(a,b,c):=by
 unfold dec enc;ext<;>simp<;>omega
theorem biq {a b c:ℕ} (aa:a<14) (ab:b<14) (af:c<14):enc a b c<2744:=by
 unfold enc;omega
theorem Dx {i:ℕ} (aa:i<2744):(dec i).1<14∧(dec i).2.1<14∧(dec i).2.2<14:=by
 unfold dec;simp;omega
theorem Tq {i:ℕ} (aa:i<2744):enc (dec i).1 (dec i).2.1 (dec i).2.2=i:=by
 unfold dec enc;simp;omega
theorem uo {l:List ℕ} {i:ℕ} (h:i<l.length):l.getD i 0=l[i]:=by
 rw [List.getD_eq_getElem]
structure adr (F G : List ℕ) : Prop where
 len : G.length = 2744
 geF : ∀ i, i < 2744 → i < F.length → F.getD i 0 ≤ G.getD i 0
 geOne : ∀ i, i < 2744 → i < F.length → cJ ≤ G.getD i 0
 step1 : ∀ i, i + 1 < 2744 → (i + 1) % 14 ≠ 0 → G.getD i 0 ≤ G.getD (i + 1) 0
 step14 : ∀ i, i + 14 < 2744 → (i + 14) / 14 % 14 ≠ 0 → G.getD i 0 ≤ G.getD (i + 14) 0
 step196 : ∀ i, i + 196 < 2744 → G.getD i 0 ≤ G.getD (i + 196) 0
theorem adO {F G:List ℕ} (h:Ih F G=true):adr F G:=by
 unfold Ih at h
 simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
 obtain ⟨⟨⟨⟨ag,ai⟩,ak⟩,aj⟩,al⟩:=h
 refine ⟨al,?_,?_,?_,?_,?_⟩
 ·intro i ab ah
  have hG:i<G.length:=by omega
  have aa:i<(List.zipWith (fun f g=>decide (f≤g)&&decide (cJ≤g)) F G).length:=by
   simp;omega
  have:=ag _ (List.getElem_mem aa)
  simp only [List.getElem_zipWith,id,Bool.and_eq_true,decide_eq_true_eq] at this
  rw [uo ah,uo hG];exact this.1
 ·intro i ab ah
  have hG:i<G.length:=by omega
  have aa:i<(List.zipWith (fun f g=>decide (f≤g)&&decide (cJ≤g)) F G).length:=by
   simp;omega
  have:=ag _ (List.getElem_mem aa)
  simp only [List.getElem_zipWith,id,Bool.and_eq_true,decide_eq_true_eq] at this
  rw [uo hG];exact this.2
 ·intro i ab af
  have aa:i<((List.range 2744).zip (G.zip (G.drop 1))).length:=by simp;omega
  have:=ai _ (List.getElem_mem aa)
  simp only [List.getElem_zip,List.getElem_range,List.getElem_drop,Bool.or_eq_true,
   beq_iff_eq,decide_eq_true_eq] at this
  rw [uo (by omega:i<G.length),uo (by omega:i+1<G.length)]
  rcases this with h|h
  ·exact absurd h af
  ·simpa [Nat.add_comm] using h
 ·intro i ab af
  have aa:i<((List.range 2744).zip (G.zip (G.drop 14))).length:=by simp;omega
  have:=ak _ (List.getElem_mem aa)
  simp only [List.getElem_zip,List.getElem_range,List.getElem_drop,Bool.or_eq_true,
   beq_iff_eq,decide_eq_true_eq] at this
  rw [uo (by omega:i<G.length),uo (by omega:i+14<G.length)]
  rcases this with h|h
  ·exact absurd h af
  ·simpa [Nat.add_comm] using h
 ·intro i ab
  have aa:i<(G.zip (G.drop 196)).length:=by simp;omega
  have:=aj _ (List.getElem_mem aa)
  simp only [List.getElem_zip,List.getElem_drop,decide_eq_true_eq] at this
  rw [uo (by omega:i<G.length),uo (by omega:i+196<G.length)]
  simpa [Nat.add_comm] using this
theorem biE {F G:List ℕ} (h:adr F G) {a b c aa af ah:ℕ}
    (al:a<14) (ak:b<14) (aj:c<14) (au:aa≤a) (av:af≤b) (aw:ah≤c):
    G.getD (enc aa af ah) 0≤G.getD (enc a b c) 0:=by
  have ar: ∀a b,a<14→b<14→ ∀k,∀ag,ag+k<14→
      G.getD (enc a b ag) 0≤G.getD (enc a b (ag+k)) 0:=by
    intro a b al ak k
    induction k with
    |zero=>intro ag _;simp
    |succ k ai=>
      intro ag an
      refine (ai ag (by omega)).trans ?_
      have:=h.step1 (enc a b (ag+k)) (by unfold enc;omega) (by unfold enc;omega)
      simpa [enc,Nat.add_assoc] using this
  have aq: ∀a c,a<14→c<14→ ∀k,∀ab,ab+k<14→
      G.getD (enc a ab c) 0≤G.getD (enc a (ab+k) c) 0:=by
    intro a c al aj k
    induction k with
    |zero=>intro ab _;simp
    |succ k ai=>
      intro ab an
      refine (ai ab (by omega)).trans ?_
      have:=h.step14 (enc a (ab+k) c) (by unfold enc;omega) (by unfold enc;omega)
      have e:enc a (ab+k) c+14=enc a (ab+(k+1)) c:=by unfold enc;ring
      rwa [e] at this
  have ao: ∀b c,b<14→c<14→ ∀k,∀a0,a0+k<14→
      G.getD (enc a0 b c) 0≤G.getD (enc (a0+k) b c) 0:=by
    intro b c ak aj k
    induction k with
    |zero=>intro a0 _;simp
    |succ k ai=>
      intro a0 an
      refine (ai a0 (by omega)).trans ?_
      have:=h.step196 (enc (a0+k) b c) (by unfold enc;omega)
      have e:enc (a0+k) b c+196=enc (a0+(k+1)) b c:=by unfold enc;ring
      rwa [e] at this
  calc G.getD (enc aa af ah) 0≤G.getD (enc aa af c) 0:=by
        have:=ar aa af (by omega) (by omega) (c-ah) ah (by omega)
        rwa [Nat.add_sub_cancel' aw] at this
    _≤G.getD (enc aa b c) 0:=by
        have:=aq aa c (by omega) aj (b-af) af (by omega)
        rwa [Nat.add_sub_cancel' av] at this
    _≤G.getD (enc a b c) 0:=by
        have:=ao b c ak aj (a-aa) aa (by omega)
        rwa [Nat.add_sub_cancel' au] at this
end Gamgee.DFR.dz
end
section
namespace Gamgee.DFR.dz
open Gamgee.DFR Finset
attribute [local irreducible] Mpk v0 v1 Vt bt pl Ech Rch Lch base
def col (k:ℕ) (h:k<3):Fin gamgee256.c:=⟨k,h⟩
def c9 (p:ℕ×ℕ×ℕ):Fin gamgee256.c→ℕ:=fun j=>
 if j.val=0 then p.1 else if j.val=1 then p.2.1 else p.2.2
theorem FC (p:ℕ×ℕ×ℕ):c9 p (col 0 (by norm_num))=p.1:=by simp [c9,col]
theorem FD (p:ℕ×ℕ×ℕ):c9 p (col 1 (by norm_num))=p.2.1:=by simp [c9,col]
theorem FE (p:ℕ×ℕ×ℕ):c9 p (col 2 (by norm_num))=p.2.2:=by simp [c9,col]
theorem Ts (j:Fin gamgee256.c):
 j=col 0 (by norm_num)∨j=col 1 (by norm_num)∨j=col 2 (by norm_num):=by
 obtain ⟨k,aa⟩:=j
 have:k<3:=aa
 unfold col
 interval_cases k<;>simp
theorem aem:(univ:Finset (Fin gamgee256.c))=
 {col 0 (by norm_num),col 1 (by norm_num),col 2 (by norm_num)}:=by
 ext j;simp only [mem_univ,mem_insert,mem_singleton,true_iff];exact Ts j
theorem adz:col 0 (by norm_num)≠col 1 (by norm_num)∧col 0 (by norm_num)≠col 2 (by norm_num)∧
 col 1 (by norm_num)≠col 2 (by norm_num):=by
 simp [col,Fin.ext_iff]
theorem TN {M:Type*} [AddCommMonoid M] (f:Fin gamgee256.c→M):
 ∑j,f j=f (col 0 (by norm_num))+f (col 1 (by norm_num))+f (col 2 (by norm_num)):=by
 obtain ⟨aa,ab,af⟩:=adz
 rw [aem,sum_insert (by simp [aa,ab]),sum_insert (by simp [af]),sum_singleton,add_assoc]
theorem biV {M:Type*} [CommMonoid M] (f:Fin gamgee256.c→M):
 ∏j,f j=f (col 0 (by norm_num))*f (col 1 (by norm_num))*f (col 2 (by norm_num)):=by
 obtain ⟨aa,ab,af⟩:=adz
 rw [aem,prod_insert (by simp [aa,ab]),prod_insert (by simp [af]),prod_singleton,mul_assoc]
theorem bjQ (c:Fin gamgee256.c→ℕ):
 c9 (c (col 0 (by norm_num)),c (col 1 (by norm_num)),c (col 2 (by norm_num)))=c:=by
 funext j
 rcases Ts j with rfl|rfl|rfl<;>simp [c9,col]
theorem TA {d:Idx} (hact:active gamgee256 d=univ) (c:Fin gamgee256.c→ℕ):
 c∈cQ gamgee256 d 13↔ ∀j,c j<14:=by
 unfold cQ;rw [hact];simp [Fintype.mem_piFinset,Finset.mem_range]
theorem bjP {d:Idx} (hact:active gamgee256 d=univ) {i:ℕ} (aa:i<2744):
 c9 (dec i)∈cQ gamgee256 d 13:=by
 rw [TA hact]
 intro j
 obtain ⟨ab,af,ag⟩:=Dx aa
 rcases Ts j with rfl|rfl|rfl<;>simp [c9,col]<;>assumption
def Fw (c:Fin gamgee256.c→ℕ):ℕ:=enc (c (col 0 (by norm_num))) (c (col 1 (by norm_num))) (c (col 2 (by norm_num)))
theorem TQ {d:Idx} (hact:active gamgee256 d=univ) {c:Fin gamgee256.c→ℕ}
 (aa:c∈cQ gamgee256 d 13):c9 (dec (Fw c))=c:=by
 rw [TA hact] at aa
 unfold Fw
 rw [bik (aa _) (aa _) (aa _),bjQ]
theorem adJ {d:Idx} (hact:active gamgee256 d=univ) {c:Fin gamgee256.c→ℕ}
 (aa:c∈cQ gamgee256 d 13):Fw c<2744:=by
 rw [TA hact] at aa
 exact biq (aa _) (aa _) (aa _)
theorem bip {i:ℕ} (aa:i<2744):Fw (c9 (dec i))=i:=by
 unfold Fw;rw [FC,FD,FE];exact Tq aa
theorem Dw {d:Idx} (hact:active gamgee256 d=univ) (F:(Fin gamgee256.c→ℕ)→ℝ):
 ∑c∈cQ gamgee256 d 13,F c= ∑i∈range 2744,F (c9 (dec i)):=by
 refine Finset.sum_nbij' Fw (fun i=>c9 (dec i)) ?_ ?_ ?_ ?_ ?_
 ·intro c aa;exact mem_range.mpr (adJ hact aa)
 ·intro i ab;exact bjP hact (mem_range.mp ab)
 ·intro c aa;exact TQ hact aa
 ·intro i ab;exact bip (mem_range.mp ab)
 ·intro c aa;rw [TQ hact aa]
theorem Mr (p:ℕ×ℕ×ℕ):deg (c9 p)=p.1+p.2.1+p.2.2:=by
 unfold deg;rw [TN,FC,FD,FE]
theorem bil (i:ℕ) (h:i<Dy.length):
 Dy[i]=deg (c9 (dec i)):=by
 have aa:i<zn.length:=by simpa [Dy] using h
 simp only [Dy,List.getElem_map,Io i aa,Mr]
theorem adG:Dy.length=2744:=by simp [Dy,xu]
end Gamgee.DFR.dz
end
section
namespace Gamgee.DFR.dz
open Gamgee.DFR Finset
theorem TS:dA gamgee256=130/82944:=by simp [dA,gamgee256]
theorem Tn {h:ℕ} (af:h≤13):
 (Nat.choose 13 h:ℝ)*(130/82944:ℝ)^h*(1-130/82944:ℝ)^(13-h)=
  (ey 13 h:ℝ)/82944^13:=by
 unfold ey
 rw [Du]
 have aa:(1-130/82944:ℝ)=82814/82944:=by norm_num
 rw [aa,div_pow,div_pow]
 have ab:(82944:ℝ)^13=82944^h*82944^(13-h):=by
  rw [←pow_add,Nat.add_sub_cancel' af]
 rw [ab]
 push_cast
 field_simp
theorem Aw {h:ℕ} (aa:h≤13):0<ey 13 h:=by
 unfold ey;rw [Du]
 have:=Nat.choose_pos aa
 positivity
theorem adA (k:ℕ) (aa:k<3) (p:ℕ×ℕ×ℕ):uR k p=c9 p (col k aa):=by
 unfold uR c9 col
 interval_cases k<;>simp
theorem If {d:Idx} (hact:active gamgee256 d=univ) {i:ℕ} (aa:i<2744):
 dd gamgee256 d 13 (c9 (dec i))=
  ((ey 13 (dec i).1*ey 13 (dec i).2.1*ey 13 (dec i).2.2:ℕ):ℝ)/((82944^39:ℕ):ℝ):=by
 obtain ⟨ab,af,ag⟩:=Dx aa
 unfold dd
 rw [hact,biV,FC,FD,FE,TS]
 have ah:((13:ℕ):ℝ)=13:=by norm_num
 rw [Tn (by omega),Tn (by omega),Tn (by omega)]
 push_cast
 field_simp
 ring
theorem bh2 {d:Idx} (hact:active gamgee256 d=univ) {i:ℕ} (aa:i<2744):
 0≤dd gamgee256 d 13 (c9 (dec i)):=by
 rw [If hact aa];positivity
theorem bh3 {d:Idx} (hact:active gamgee256 d=univ) {i:ℕ} (aa:i<2744):
 0<dd gamgee256 d 13 (c9 (dec i)):=by
 obtain ⟨ab,af,ag⟩:=Dx aa
 rw [If hact aa]
 have:=Aw (h:=(dec i).1) (by omega)
 have:=Aw (h:=(dec i).2.1) (by omega)
 have:=Aw (h:=(dec i).2.2) (by omega)
 positivity
theorem bjV {i:ℕ} (aa:i<2744):
 zr.getD i 0=uu (ey 13 (dec i).1*ey 13 (dec i).2.1*ey 13 (dec i).2.2) (82944^39):=by
 have ab:i<zr.length:=by simp [zr,xu,aa]
 rw [uo ab]
 simp only [zr,List.getElem_map,Io i (by rw [xu];exact aa)]
theorem bh1 {d:Idx} (hact:active gamgee256 d=univ) {i:ℕ} (aa:i<2744):
 dd gamgee256 d 13 (c9 (dec i))≤cx (zr.getD i 0):=by
 rw [If hact aa,bjV aa]
 exact DA _ _ (by positivity)
theorem Ti {d:Idx} (hact:active gamgee256 d=univ) {i:ℕ} (aa:i<2744) (k:ℕ) (ab:k<3):
 ed gamgee256 d 13 (col k ab) (c9 (dec i))=
  ((ey 13 (dec i).1*ey 13 (dec i).2.1*ey 13 (dec i).2.2*(13-uR k (dec i))*82944:ℕ):ℝ)/
   ((82944^39*13*82814:ℕ):ℝ):=by
 obtain ⟨ag,ah,ai⟩:=Dx aa
 have af:uR k (dec i)≤13:=by
  unfold uR;interval_cases k<;>simp<;>omega
 unfold ed
 rw [If hact aa,TS,←adA k ab]
 push_cast [Nat.cast_sub af]
 field_simp
 ring
theorem Tj {d:Idx} (hact:active gamgee256 d=univ) {i:ℕ} (ab:i<2744) (k:ℕ) (aa:k<3):
 dK gamgee256 d 13 (col k aa) (c9 (dec i))=
  ((ey 13 (dec i).1*ey 13 (dec i).2.1*ey 13 (dec i).2.2*uR k (dec i)*82944:ℕ):ℝ)/
   ((82944^39*13*130:ℕ):ℝ):=by
 unfold dK
 rw [If hact ab,TS,←adA k aa]
 push_cast
 field_simp
 ring
theorem bjR {i:ℕ} (aa:i<2744) (k:ℕ):
 (xy k).getD i 0=uu (ey 13 (dec i).1*ey 13 (dec i).2.1*ey 13 (dec i).2.2*
  (13-uR k (dec i))*82944) (82944^39*13*82814):=by
 have ab:i<(xy k).length:=by simp [xy,xu,aa]
 rw [uo ab]
 simp only [xy,List.getElem_map,Io i (by rw [xu];exact aa)]
theorem bjT {i:ℕ} (aa:i<2744) (k:ℕ):
 (xA k).getD i 0=uu (ey 13 (dec i).1*ey 13 (dec i).2.1*ey 13 (dec i).2.2*
  uR k (dec i)*82944) (82944^39*13*130):=by
 have ab:i<(xA k).length:=by simp [xA,xu,aa]
 rw [uo ab]
 simp only [xA,List.getElem_map,Io i (by rw [xu];exact aa)]
theorem bhW {d:Idx} (hact:active gamgee256 d=univ) {i:ℕ} (aa:i<2744) (k:ℕ) (ab:k<3):
 ed gamgee256 d 13 (col k ab) (c9 (dec i))≤cx ((xy k).getD i 0):=by
 rw [Ti hact aa k ab,bjR aa]
 exact DA _ _ (by positivity)
theorem bhZ {d:Idx} (hact:active gamgee256 d=univ) {i:ℕ} (aa:i<2744) (k:ℕ) (ab:k<3):
 dK gamgee256 d 13 (col k ab) (c9 (dec i))≤cx ((xA k).getD i 0):=by
 rw [Tj hact aa k ab,bjT aa]
 exact DA _ _ (by positivity)
theorem bhX {d:Idx} (hact:active gamgee256 d=univ) {i:ℕ} (ab:i<2744) (k:ℕ) (aa:k<3):
 0≤ed gamgee256 d 13 (col k aa) (c9 (dec i)):=by
 rw [Ti hact ab k aa];positivity
theorem bh0 {d:Idx} (hact:active gamgee256 d=univ) {i:ℕ} (ab:i<2744) (k:ℕ) (aa:k<3):
 0≤dK gamgee256 d 13 (col k aa) (c9 (dec i)):=by
 rw [Tj hact ab k aa];positivity
theorem bhY {d:Idx} (hact:active gamgee256 d=univ) {i:ℕ} (aa:i<2744) (k:ℕ) (ab:k<3)
 (ai:uR k (dec i)<13):0<ed gamgee256 d 13 (col k ab) (c9 (dec i)):=by
 obtain ⟨af,ag,ah⟩:=Dx aa
 rw [Ti hact aa k ab]
 have:=Aw (h:=(dec i).1) (by omega)
 have:=Aw (h:=(dec i).2.1) (by omega)
 have:=Aw (h:=(dec i).2.2) (by omega)
 have:0<13-uR k (dec i):=by omega
 positivity
theorem adw {d:Idx} (hact:active gamgee256 d=univ) {i:ℕ} (aa:i<2744) (k:ℕ) (ab:k<3)
 (ai:0<uR k (dec i)):0<dK gamgee256 d 13 (col k ab) (c9 (dec i)):=by
 obtain ⟨af,ag,ah⟩:=Dx aa
 rw [Tj hact aa k ab]
 have:=Aw (h:=(dec i).1) (by omega)
 have:=Aw (h:=(dec i).2.1) (by omega)
 have:=Aw (h:=(dec i).2.2) (by omega)
 positivity
end Gamgee.DFR.dz
end
section
namespace Gamgee.DFR.dz
open Gamgee.DFR Finset
attribute [local irreducible] Mpk v0 v1 Vt bt pl Ech Rch Lch base
def ml (k:ℕ):Finset (Fin gamgee256.c):=univ.filter fun j=>k.testBit j.val
def Mo (τ:Finset (Fin gamgee256.c)):ℕ:= ∑j∈τ,2^j.val
theorem ad9: ∀τ:Finset (Fin gamgee256.c),ml (Mo τ)=τ:=by decide+kernel
theorem bia: ∀τ:Finset (Fin gamgee256.c),Mo τ<8:=by decide+kernel
theorem bib: ∀k:Fin 8,Mo (ml k.val)=k.val:=by decide+kernel
theorem ad1 {M:Type*} [CommMonoid M] (φ:Finset (Fin gamgee256.c)→M):
 ∏τ,φ τ= ∏k∈range 8,φ (ml k):=by
 refine Finset.prod_nbij' Mo ml ?_ ?_ ?_ ?_ ?_
 ·intro τ _;exact mem_range.mpr (bia τ)
 ·intro k _;exact mem_univ _
 ·intro τ _;exact ad9 τ
 ·intro k aa;exact bib ⟨k,mem_range.mp aa⟩
 ·intro τ _;rw [ad9]
theorem biI {k:ℕ} (aa:k<8) (p:ℕ×ℕ×ℕ):hit (ml k) (c9 p)=uq k p:=by
 unfold hit ml
 rw [sum_filter,TN,FC,FD,FE]
 simp only [col]
 interval_cases k<;>simp (config:={decide:=true}) [uq]
theorem biG {k:ℕ} (aa:k<8) (p:ℕ×ℕ×ℕ):uq k p≤p.1+p.2.1+p.2.2:=by
 unfold uq
 interval_cases k<;>simp<;>omega
theorem biH (p:ℕ×ℕ×ℕ):uq 0 p=0:=by simp [uq]
noncomputable def Mw (aa:ℝ) (T h:ℕ):ℝ:=
 Lch cP 130 aa^h*(1-cP+cP*Rch 192 cP 130 aa T^h)
def FB (ab aa:List ℕ) (τ:ℕ):List ℕ:=
 (List.range 40).map fun h=>bif h<2 then cJ else d8 (aa.getD h 0) (ab.getD τ 0)
theorem bjM (ab aa:List ℕ) (τ h:ℕ) (af:h<40):
 (FB ab aa τ).getD h 0=bif h<2 then cJ else d8 (aa.getD h 0) (ab.getD τ 0):=by
 unfold FB
 rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range af]
 rfl
noncomputable def Ax (aa:List ℕ) (ab:ℝ) (T:ℕ) (p:ℕ×ℕ×ℕ) (k:ℕ):ℝ:=
 if 2≤uq k p then Mw ab T (uq k p)^aa.getD k 0 else 1
theorem adM (ab ag : List ℕ) (af : ℝ) (T : ℕ) (p : ℕ × ℕ × ℕ) :
 ∀ (l : List ℕ) (aa : ℕ) (x : ℝ), 0 ≤ x → x ≤ cx aa →
  (∀ k ∈ l, 0 ≤ Ax ab af T p k ∧ Ax ab af T p k ≤ cx ((FB ab ag k).getD (uq k p) 0)) →
  x * (l.map (Ax ab af T p)).prod ≤
   cx ((l.map fun τ => (τ, FB ab ag τ)).foldl
    (fun aa al => dy aa (al.2.getD (uq al.1 p) 0)) aa)
 | [], aa, x, _, ah, _ => by simpa using ah
 | k :: l, aa, x, ak, ah, aj => by
  simp only [List.map_cons, List.prod_cons, List.foldl_cons]
  obtain ⟨ai, an⟩ := aj k List.mem_cons_self
  rw [← mul_assoc]
  exact adM ab ag af T p l _ _ (mul_nonneg ak ai) (ur ak ai ah an)
   (fun aq ao => aj aq (List.mem_cons_of_mem _ ao))
theorem ad0 {M : Type*} [CommMonoid M] (f : ℕ → M) (P : ℕ → Bool) :
    ∀ l : List ℕ, (∀ k ∈ l, P k = false → f k = 1) → (l.map f).prod = ((l.filter P).map f).prod
  | [], _ => rfl
  | k :: l, h => by
    have ab := ad0 f P l (fun ag af => h ag (List.mem_cons_of_mem _ af))
    by_cases aa : P k = true
    · simp [aa, ab]
    · have : P k = false := by simpa using aa
      simp [this, ab, h k List.mem_cons_self this]
structure Ft (aa:ℝ) (T:ℕ) (ab:Ds):Prop where
 L0:0≤Lch cP 130 aa
 R0:0≤Rch 192 cP 130 aa T
 hf: ∀h,2≤h→h<40→Mw aa T h≤cx (ab.hf.getD h 0)
theorem bis (T t e:ℕ) (aa:ℝ) (aj:aa=(t:ℝ)/100) (ag:T≤260)
 (ai:(ir T t e).ok=true):Ft aa T (ir T t e):=by
 obtain ⟨-,ab,-,af,-,ah⟩:=adL T t e aa aj ag ai
 exact ⟨ab,af,ah⟩
theorem adP {aa:ℝ} {T:ℕ} {af:Ds} (ab:Ft aa T af) (h:ℕ):0≤Mw aa T h:=by
 unfold Mw
 have ag:=pow_nonneg ab.R0 h
 have ah:0≤1-cP+cP*Rch 192 cP 130 aa T^h:=by
  nlinarith only [TF,TG,ag]
 exact mul_nonneg (pow_nonneg ab.L0 _) ah
theorem biT {ag:List ℕ} {aa:ℝ} {T:ℕ} {ab:Ds} (af:Ft aa T ab)
 (p:ℕ×ℕ×ℕ) (k:ℕ):0≤Ax ag aa T p k:=by
 unfold Ax;split_ifs
 ·exact pow_nonneg (adP af _) _
 ·exact zero_le_one
theorem biS {ab:List ℕ} {ai:ℝ} {T:ℕ} {af:Ds} (ag:Ft ai T af)
 (p:ℕ×ℕ×ℕ) (k:ℕ) (ah:uq k p<40) (aj:ab.getD k 0<2^20):
 Ax ab ai T p k≤cx ((FB ab af.hf k).getD (uq k p) 0):=by
 rw [bjM _ _ _ _ ah]
 unfold Ax
 by_cases aa:2≤uq k p
 ·rw [if_pos aa,show decide (uq k p<2)=false by simp;omega,Bool.cond_false]
  exact vW _ (adP ag _) (ag.hf _ aa ah) aj
 ·rw [if_neg aa,show decide (uq k p<2)=true by simp;omega,Bool.cond_true,fm]
theorem adR (f:ℕ→ℝ) (n:ℕ):
 ((List.range n).map f).prod= ∏i∈Finset.range n,f i:=by
 induction n with
 |zero=>simp
 |succ n aa=>rw [List.range_succ,List.map_append,List.prod_append,aa,Finset.prod_range_succ];simp
theorem TU:gamgee256.wr=130:=rfl
theorem adK (ab aa:List ℕ) (D:ℕ):(xt ab aa D).length=2744:=by
 simp [xt,xu]
theorem bir (aa ab:List ℕ) (D:ℕ) {i:ℕ} (af:i<2744):
 (xt aa ab D).getD i 0=
  bif (dec i).1+(dec i).2.1+(dec i).2.2≤D then
   max cJ ((((List.range 8).filter fun τ=>τ !=0&&aa.getD τ 0 !=0).map
    fun τ=>(τ,FB aa ab τ)).foldl
     (fun ah ag=>dy ah (ag.2.getD (uq ag.1 (dec i)) 0)) cJ)
  else cJ:=by
 rw [uo (by rw [adK];exact af)]
 simp only [xt,List.getElem_map,Io i (by rw [xu];exact af)]
 rfl
theorem biy {d:Idx} {aa:List ℕ} (al:Wd gamgee256 d=192)
 (ar: ∀k<8,sig gamgee256 d (ml k)=aa.getD k 0) (au: ∀k<8,aa.getD k 0<2^20)
 {af:ℝ} {T:ℕ} {ag:Ds} (aj:Ft af T ag) {D:ℕ} (av:D≤39) {i:ℕ} (ao:i<2744)
 (ak:deg (c9 (dec i))≤D):
 fpos gamgee256 d cP af T (c9 (dec i))≤cx ((xt aa ag.hf D).getD i 0):=by
 set p:=dec i with aq
 rw [Mr] at ak
 have an:fpos gamgee256 d cP af T (c9 p)=((List.range 8).map (Ax aa af T p)).prod:=by
  unfold fpos
  rw [ad1,adR]
  refine Finset.prod_congr rfl fun k ai=>?_
  have ab:=mem_range.mp ai
  rw [biI ab,ar k ab,al,TU]
  rfl
 rw [an,ad0 _ (fun τ=>τ !=0&&aa.getD τ 0 !=0) _ ?_,bir _ _ _ ao]
 ·rw [←aq,show decide (p.1+p.2.1+p.2.2≤D)=true by simpa using ak,Bool.cond_true,
  MJ,fm]
  refine le_trans ?_ (le_max_right _ _)
  have:=adM aa ag.hf af T p
   ((List.range 8).filter fun τ=>τ !=0&&aa.getD τ 0 !=0) cJ 1 zero_le_one (by rw [fm])
   (fun k ai=>by
    have ab:k<8:=List.mem_range.mp (List.mem_of_mem_filter ai)
    exact ⟨biT aj p k,biS aj p k (by have:=biG ab p;omega) (au k ab)⟩)
  rwa [one_mul] at this
 ·intro k _ hP
  simp only [Bool.and_eq_false_iff,bne_eq_false_iff_eq] at hP
  unfold Ax
  rcases hP with ah|ah
  ·subst ah;rw [biH];simp
  ·rw [ah,pow_zero];simp
theorem biD {d:Idx} {ab:List ℕ} (hact:active gamgee256 d=univ) (aE:Wd gamgee256 d=192)
 (aF: ∀k<8,sig gamgee256 d (ml k)=ab.getD k 0) (aG: ∀k<8,ab.getD k 0<2^20)
 {au:ℝ} {T:ℕ} {af:Ds} (aD:Ft au T af) {D:ℕ} (aB:D≤39) {G:List ℕ}
 (hG:Ih (xt ab af.hf D) G=true) {i:ℕ} (ah:i<2744):
 da gamgee256 d 13 cP au T D (c9 (dec i))≤cx (G.getD i 0):=by
 have ag:=adO hG
 have aH:=adK ab af.hf D
 unfold da
 rw [Finset.fold_max_le]
 constructor
 ·rw [←fm];exact xv (ag.geOne i ah (by omega))
 intro c ak
 simp only [mem_filter] at ak
 obtain ⟨al,aj,an⟩:=ak
 have ai:=adJ hact al
 have aa:=TQ hact al
 rw [←aa] at an⊢
 refine (biy aE aF aG aD aB ai an).trans (le_trans (xv (ag.geF _ ai (by omega))) ?_)
 apply xv
 have av:=Tq ai
 have aw:=Tq ah
 rw [←av,←aw]
 obtain ⟨ax,ay,aA⟩:=Dx ah
 have ao:=aj (col 0 (by norm_num))
 have aq:=aj (col 1 (by norm_num))
 have ar:=aj (col 2 (by norm_num))
 rw [←aa,FC,FC] at ao
 rw [←aa,FD,FD] at aq
 rw [←aa,FE,FE] at ar
 exact biE ag ax ay aA ao aq ar
end Gamgee.DFR.dz
end
section
namespace Gamgee.DFR.dz
noncomputable def gM (κ:ℝ) (P Q:ℕ) (A B:ℝ):ℝ:=
 (A+B*max 1 (κ*A/B))^P/(max 1 (κ*A/B))^Q
theorem BO {κ:ℝ} {P Q:ℕ} {A B:ℝ} (aa:0<B) (h:κ*A≤B):
 gM κ P Q A B=(A+B)^P:=by
 have:κ*A/B≤1:=(div_le_one aa).mpr h
 unfold gM;rw [max_eq_left this];simp
theorem BN {κ:ℝ} (ak:0<κ) {P Q:ℕ} (aj:Q≤P) {A B:ℝ} (ah:0<A) (aa:0<B)
 (h:B≤κ*A):
 gM κ P Q A B=(1+κ)^P/κ^Q*A^(P-Q)*B^Q:=by
 have ag:1≤κ*A/B:=(one_le_div aa).mpr h
 unfold gM;rw [max_eq_right ag]
 have ai:B≠0:=aa.ne'
 have ab:A+B*(κ*A/B)=A*(1+κ):=by field_simp
 rw [ab,div_pow,mul_pow]
 have af:A^P=A^(P-Q)*A^Q:=by rw [←pow_add,Nat.sub_add_cancel aj]
 rw [af]
 have al:A^Q≠0:=pow_ne_zero _ ah.ne'
 have ao:κ^Q≠0:=pow_ne_zero _ ak.ne'
 have an:B^Q≠0:=pow_ne_zero _ ai
 field_simp
 ring
theorem biA {κ:ℝ} (ag:0<κ) {P Q:ℕ} (ai:Q≤P) {A ab B:ℝ} (ak:0<A)
 (aa:0<B) (ao:A≤ab):gM κ P Q A B≤gM κ P Q ab B:=by
 have an:0<ab:=lt_of_lt_of_le ak ao
 have ar:0≤(1+κ)^P/κ^Q:=by positivity
 rcases le_total (κ*ab) B with ah|ah
 ·
  have av:κ*A≤B:=le_trans (by nlinarith) ah
  rw [BO aa av,BO aa ah]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _
 rcases le_total B (κ*A) with aj|aj
 ·
  rw [BN ag ai ak aa aj,BN ag ai an aa ah]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
   (pow_le_pow_left₀ ak.le ao _) ar) (pow_nonneg aa.le _)
 ·
  set af:=B/κ with al
  have aq:0<af:=div_pos aa ag
  have au:κ*af=B:=by rw [al];field_simp
  have ax:A≤af:=by rw [al,le_div_iff₀ ag];linarith
  have aw:af≤ab:=by rw [al,div_le_iff₀ ag];linarith
  calc gM κ P Q A B=(A+B)^P:=BO aa aj
   _≤(af+B)^P:=pow_le_pow_left₀ (by linarith) (by linarith) _
   _=gM κ P Q af B:=(BO aa au.le).symm
   _=(1+κ)^P/κ^Q*af^(P-Q)*B^Q:=BN ag ai aq aa au.ge
   _≤(1+κ)^P/κ^Q*ab^(P-Q)*B^Q:=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
     (pow_le_pow_left₀ aq.le aw _) ar) (pow_nonneg aa.le _)
   _=gM κ P Q ab B:=(BN ag ai an aa ah).symm
theorem biB {κ:ℝ} (ah:0<κ) {P Q:ℕ} (ai:Q≤P) {A B aa:ℝ} (ag:0<A)
 (af:0<B) (al:B≤aa):gM κ P Q A B≤gM κ P Q A aa:=by
 have ak:0<aa:=lt_of_lt_of_le af al
 have ao:0≤(1+κ)^P/κ^Q*A^(P-Q):=by positivity
 rcases le_total (κ*A) B with ab|ab
 ·
  rw [BO af ab,BO ak (le_trans ab al)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _
 rcases le_total aa (κ*A) with aj|aj
 ·
  rw [BN ah ai ag af ab,BN ah ai ag ak aj]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ af.le al _) ao
 ·
  have an:0<κ*A:=mul_pos ah ag
  calc gM κ P Q A B=(1+κ)^P/κ^Q*A^(P-Q)*B^Q:=BN ah ai ag af ab
   _≤(1+κ)^P/κ^Q*A^(P-Q)*(κ*A)^Q:=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ af.le ab _) ao
   _=gM κ P Q A (κ*A):=(BN ah ai ag an le_rfl).symm
   _=(A+κ*A)^P:=BO an le_rfl
   _≤(A+aa)^P:=pow_le_pow_left₀ (by linarith) (by linarith) _
   _=gM κ P Q A aa:=(BO ak aj).symm
theorem biz {κ:ℝ} (aj:0<κ) {P Q:ℕ} (ai:Q≤P) {A aa B ab:ℝ} (af:0<A)
 (ah:0<B) (ag:A≤aa) (ak:B≤ab):gM κ P Q A B≤gM κ P Q aa ab:=
 (biA aj ai af ah ag).trans (biB aj ai (lt_of_lt_of_le af ag) ah ak)
end Gamgee.DFR.dz
end
section
namespace Gamgee.DFR.dz
theorem biC {κ : ℝ} (aD : 0 < κ) {P Q : ℕ} (av : Q ≤ P) {A B aa ab : ℝ} (ag : 0 < A)
 (ai : 0 < B) (ah : A ≤ aa) (ak : B ≤ ab) {aq y af : ℝ} (aB : 0 < y)
 (an : max 1 (κ * aa / ab) ≤ aq) (ao : y ≤ (max 1 (κ * aa / ab)) ^ Q)
 (aF : aa + ab * aq ≤ af) : gM κ P Q A B ≤ af ^ P / y := by
 have aE : 0 < aa := ag.trans_le ah
 have aj : 0 < ab := ai.trans_le ak
 refine (biz aD av ag ai ah ak).trans ?_
 unfold gM
 have ay : (1 : ℝ) ≤ max 1 (κ * aa / ab) := le_max_left _ _
 generalize max 1 (κ * aa / ab) = u at an ao ay ⊢
 have al : 0 < u := by linarith
 have aA : 0 < u ^ Q := pow_pos al _
 have ax : 0 < aa + ab * u := by have := mul_pos aj al; linarith
 have ar : aa + ab * u ≤ af := by
  have := mul_le_mul_of_nonneg_left an aj.le; linarith
 have au : (aa + ab * u) ^ P ≤ af ^ P := pow_le_pow_left₀ ax.le ar _
 have aw : 0 ≤ af ^ P := pow_nonneg (by linarith) _
 calc (aa + ab * u) ^ P / u ^ Q ≤ af ^ P / u ^ Q := div_le_div_of_nonneg_right au aA.le
  _ ≤ af ^ P / y := div_le_div_of_nonneg_left aw aB ao
theorem bi7 {C Z u aa ab:ℝ} {N P Q:ℕ} (ag:1≤N) (hP:1≤P) (hQ:1≤Q) (af:C≠0)
 (ah:Z≠0) (ai:u≠0) (a b:ℝ):
 C^N*Z^P/u^Q*(a*aa/C+b*u*ab/Z)=
  a*aa*C^(N-1)*(Z^P/u^Q)+b*ab*C^N*(Z^(P-1)/u^(Q-1)):=by
 obtain ⟨N,rfl⟩: ∃k,N=k+1:=⟨N-1,by omega⟩
 obtain ⟨P,rfl⟩: ∃k,P=k+1:=⟨P-1,by omega⟩
 obtain ⟨Q,rfl⟩: ∃k,Q=k+1:=⟨Q-1,by omega⟩
 simp only [Nat.add_sub_cancel,pow_succ]
 field_simp
theorem aek {K:ℕ} {S C af:ℝ} {s c z aa:ℕ} {N P Q:ℕ} (ao:0≤S) (an:S≤cx s)
 (ai:0≤C) (aj:C≤cx c) (al:N<2^20) (hP:P<2^20) (hQ:Q<2^20)
 (av:cJ≤aa) (aq:af≤cx z^P/cx (ig aa Q)):
 K*S*C^N*af≤cx (uS (dy (K*s) (dy (d8 c N) (d8 z P))) (ig aa Q)):=by
 have aw:=TE Q av
 have ag:0≤(K:ℝ)*S:=mul_nonneg (Nat.cast_nonneg _) ao
 have ak:(K:ℝ)*S≤cx (K*s):=by
  rw [xw];exact mul_le_mul_of_nonneg_left an (Nat.cast_nonneg _)
 have ab:0≤C^N:=pow_nonneg ai _
 have ah:0≤cx z^P:=pow_nonneg (gN _) _
 have ar:C^N*cx z^P≤cx (dy (d8 c N) (d8 z P)):=
  ur ab ah (vW N ai aj al) (vW P (gN _) le_rfl hP)
 have au:(K:ℝ)*S*(C^N*cx z^P)≤cx (dy (K*s) (dy (d8 c N) (d8 z P))):=
  ur ag (mul_nonneg ab ah) ak ar
 calc (K:ℝ)*S*C^N*af≤K*S*C^N*(cx z^P/cx (ig aa Q)):=
  mul_le_mul_of_nonneg_left aq (mul_nonneg ag ab)
  _=K*S*(C^N*cx z^P)/cx (ig aa Q):=by ring
  _≤_:=Dz (mul_nonneg ag (mul_nonneg ab ah)) au le_rfl aw
theorem bjN {C ab:ℝ} {c z aa:ℕ} {N P Q:ℕ} (ag:0≤C) (ai:C≤cx c) (aj:N<2^20)
 (hP:P<2^20) (an:cJ≤aa) (ak:ab≤cx z^P/cx (ig aa Q)):
 C^N*ab≤cx (uS (dy (d8 c N) (d8 z P)) (ig aa Q)):=by
 have ao:=TE Q an
 have af:0≤C^N:=pow_nonneg ag _
 have ah:0≤cx z^P:=pow_nonneg (gN _) _
 have al:C^N*cx z^P≤cx (dy (d8 c N) (d8 z P)):=
  ur af ah (vW N ag ai aj) (vW P (gN _) le_rfl hP)
 calc C^N*ab≤C^N*(cx z^P/cx (ig aa Q)):=mul_le_mul_of_nonneg_left ak af
  _=C^N*cx z^P/cx (ig aa Q):=by ring
  _≤_:=Dz (mul_nonneg af ah) al le_rfl ao
theorem bid {aa dl1 : ℕ} (aq : 1 ≤ aa) (aE : aa ≤ 133) {C A B aj ak : ℝ} {c a b aA aB : ℕ}
    (ag : 0 < C) (ar : 0 < A) (au : 0 < B) (aG : 0 ≤ aj) (aH : 0 ≤ ak)
    (al : C ≤ cx c) (aK : A ≤ cx a) (aL : B ≤ cx b) (aN : aj ≤ cx aA) (aO : ak ≤ cx aB) :
    13 * (C ^ 165628 * (A + B * max 1 ((aa : ℝ) * A / ((260 - aa : ℝ) * B))) ^ 260 /
        (max 1 ((aa : ℝ) * A / ((260 - aa : ℝ) * B))) ^ aa *
      (if dl1 = 0 then 1 else
        165628 * aj / C + 260 * max 1 ((aa : ℝ) * A / ((260 - aa : ℝ) * B)) * ak /
          (A + B * max 1 ((aa : ℝ) * A / ((260 - aa : ℝ) * B))))) ≤
      cx (Mp aa dl1 c a b aA aB) := by
  set κ : ℝ := (aa : ℝ) / (260 - aa) with aY
  have aD : (0 : ℝ) < 260 - aa := by
    have : (aa : ℝ) ≤ 133 := by exact_mod_cast aE
    linarith
  have aX : 0 < κ := div_pos (by exact_mod_cast aq) aD
  have ao : ∀ X Y : ℝ, (aa : ℝ) * X / ((260 - aa : ℝ) * Y) = κ * X / Y := by
    intro X Y; rw [aY, div_mul_eq_mul_div, div_div]
  simp only [ao]
  have aM : 0 < b := bi2.mp (by rw [TK]; linarith)
  have av : 0 < (w2 - aa) * b := Nat.mul_pos (by unfold w2; omega) aM
  have aU : (((w2 - aa : ℕ)) : ℝ) = 260 - aa := by
    rw [Nat.cast_sub (by unfold w2; omega)]; norm_num [w2]
  have aw : cx (aa * a) / cx ((w2 - aa) * b) = κ * cx a / cx b := by
    rw [xw, xw, aU, ← ao]
  set af := max cJ (uS (aa * a) ((w2 - aa) * b)) with ay
  set ab := max cJ (Fv (aa * a) ((w2 - aa) * b)) with ax
  have aT : max 1 (κ * cx a / cx b) ≤ cx af := by
    rw [ay, MJ, fm, ← aw]
    exact max_le_max le_rfl (adI _ _ av)
  have ai : cJ ≤ ab := le_max_left _ _
  have aQ : cx ab ≤ max 1 (κ * cx a / cx b) := by
    rw [ax, MJ, fm, ← aw]
    exact max_le_max le_rfl (adH _ _ av)
  have aR : 0 ≤ cx ab := gN _
  have aI : cx a + cx b * cx af ≤ cx (a + dy b af) := by
    rw [DD]; have := Mz b af; linarith
  have aV : ∀ Q, Q ≤ 260 → cx (ig ab Q) ≤ (max 1 (κ * cx a / cx b)) ^ Q := fun Q hQ =>
    (MG Q le_rfl (by omega)).trans (pow_le_pow_left₀ aR aQ _)
  have aW : ∀ Q, 0 < cx (ig ab Q) := fun Q => TJ (TE Q ai)
  have an : ∀ P Q, Q ≤ P → Q ≤ 260 → gM κ P Q A B ≤ cx (a + dy b af) ^ P / cx (ig ab Q) :=
    fun P Q aF hQ => biC aX aF ar au aK aL (aW Q) aT (aV Q hQ) aI
  have aP : max 1 (κ * A / B) ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  have aJ : A + B * max 1 (κ * A / B) ≠ 0 :=
    (add_pos ar (mul_pos au (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).ne'
  unfold Mp
  simp only []
  rw [← ay, ← ax]
  unfold Ik w2
  by_cases ah : dl1 = 0
  · rw [if_pos ah, show (dl1 == 0) = true by simp [ah], Bool.cond_true, xw, mul_one]
    simp only [Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [mul_div_assoc]
    exact bjN ag.le al (by norm_num) (by norm_num) ai (an 260 aa (by omega) (by omega))
  · rw [if_neg ah, show (dl1 == 0) = false by simp [ah], Bool.cond_false, xw, DD]
    simp only [Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [bi7 (by norm_num) (by norm_num) aq ag.ne' aJ aP]
    refine add_le_add ?_ ?_
    · have := aek (K := 165628) aG aN ag.le al (N := 165628 - 1) (by norm_num) (by norm_num)
        (by omega) ai (an 260 aa (by omega) (by omega))
      simpa only [gM, Nat.cast_ofNat] using this
    · have := aek (K := 260) aH aO ag.le al (N := 165628) (by norm_num) (by norm_num)
        (by omega) ai (an (260 - 1) (aa - 1) (by omega) (by omega))
      simpa only [gM, Nat.cast_ofNat] using this
theorem bj1 {dl1:ℕ} {Z S:ℝ} {z s:ℕ} (ab:0<Z) (ah:0≤S) (af:Z≤cx z) (ag:S≤cx s):
 Z^165888*(if dl1=0 then 1 else 165888*S/Z)≤cx (MP dl1 z s):=by
 unfold MP MA
 by_cases aa:dl1=0
 ·rw [if_pos aa,show (dl1==0)=true by simp [aa],Bool.cond_true,mul_one]
  exact vW _ ab.le af (by norm_num)
 ·rw [if_neg aa,show (dl1==0)=false by simp [aa],Bool.cond_false]
  have e:Z^165888*(165888*S/Z)=Z^(165888-1)*(165888*S):=by
   rw [show (165888:ℕ)=(165888-1)+1 from rfl,pow_succ]
   field_simp
  rw [e]
  refine ur (pow_nonneg ab.le _) (by positivity) (vW _ ab.le af (by norm_num)) ?_
  rw [xw];simp only [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left ag (by norm_num)
end Gamgee.DFR.dz
end
section
namespace Gamgee.DFR.dz
open Gamgee.DFR Finset
attribute [local irreducible] Mpk v0 v1 Vt bt pl Ech Rch Lch base
theorem aen {W G:List ℕ} {n:ℕ} (ab:W.length=n) (hG:G.length=n):
 List.zipWith dy W G=(List.range n).map fun i=>dy (W.getD i 0) (G.getD i 0):=by
 apply List.ext_getElem
 ·simp [ab,hG]
 ·intro i af aa
  simp only [List.getElem_zipWith,List.getElem_map,List.getElem_range]
  have:i<n:=by simpa using aa
  rw [uo (by omega),uo (by omega)]
theorem aec {W G:List ℕ} (ah:W.length=2744) (hG:G.length=2744) (x y:ℕ→ℝ)
 (h: ∀i<2744,0≤x i∧x i≤cx (W.getD i 0)∧0≤y i∧y i≤cx (G.getD i 0)):
 ∑i∈range 2744,x i*y i≤cx (List.zipWith dy W G).sum:=by
 rw [aen ah hG,Iq,List.map_map,Fx]
 refine Finset.sum_le_sum fun i ai=>?_
 obtain ⟨aa,ab,af,ag⟩:=h i (mem_range.mp ai)
 exact ur aa af ab ag
theorem bjz {aa:List ℕ} (ag:aa.length=2744) (P:ℕ→Bool):
 zq P aa=((List.range 2744).map fun i=>
  bif P (deg (c9 (dec i))) then aa.getD i 0 else 0).sum:=by
 unfold zq
 refine congrArg List.sum ?_
 apply List.ext_getElem
 ·simp [ag,adG]
 ·intro i ah ab
  have af:i<2744:=by simpa using ab
  simp only [List.getElem_map,List.getElem_zip,List.getElem_range]
  rw [bil i (by rw [adG];exact af),uo (by omega)]
theorem aeb {W G:List ℕ} (aa:W.length=2744) (hG:G.length=2744) (x y:ℕ→ℝ)
 (h: ∀i<2744,0≤x i∧x i≤cx (W.getD i 0)∧0≤y i∧y i≤cx (G.getD i 0))
 (P:ℕ→Bool):
 ∑i∈range 2744,(if P (deg (c9 (dec i)))=true then x i*y i else 0)≤
  cx (zq P (List.zipWith dy W G)):=by
 have ak:(List.zipWith dy W G).length=2744:=by simp [aa,hG]
 rw [bjz ak,Iq,List.map_map,Fx]
 refine Finset.sum_le_sum fun i aj=>?_
 have ab:=mem_range.mp aj
 obtain ⟨af,ag,ah,ai⟩:=h i ab
 simp only [Function.comp]
 rw [aen aa hG]
 rw [uo (by simp;exact ab),List.getElem_map,List.getElem_range]
 cases P (deg (c9 (dec i)))
 ·simp [TK]
 ·simpa using ur af ah ag ai
theorem bjA {x y:ℕ→ℝ} (h: ∀i<2744,0≤x i∧0≤y i) (P:ℕ→Prop)
 [DecidablePred P]:0≤ ∑i∈range 2744,(if P i then x i*y i else 0):=
 Finset.sum_nonneg fun i aa=>by
  split_ifs
  ·exact mul_nonneg (h i (mem_range.mp aa)).1 (h i (mem_range.mp aa)).2
  ·exact le_rfl
theorem biJ {aa:ℤ} {dl1:ℕ} (ab:(dl1:ℤ)=aa+1) (k:ℕ) (x:ℝ):
 (if aa<(k:ℤ) then x else 0)=(if (fun g=>decide (dl1≤g)) k=true then x else 0):=by
 by_cases h:dl1≤k
 ·rw [if_pos (by omega),if_pos (by simpa using h)]
 ·rw [if_neg (by omega),if_neg (by simpa using h)]
theorem Mv {d:Idx} {aa:ℝ} {T D:ℕ} (c:Fin gamgee256.c→ℕ):
 1≤da gamgee256 d 13 cP aa T D c:=by
 unfold da;rw [Finset.le_fold_max];exact Or.inl le_rfl
structure Tk (W:BM):Prop where
 pm:W.pm=zr
 p0: ∀k<3,W.p0 k=xy k
 p1: ∀k<3,W.p1 k=xA k
theorem bjW:zr.length=2744:=by simp [zr,xu]
theorem bjS (k:ℕ):(xy k).length=2744:=by simp [xy,xu]
theorem bjU (k:ℕ):(xA k).length=2744:=by simp [xA,xu]
theorem TB:gamgee256.n=82944:=rfl
theorem bj0:gamgee256.wr=130:=rfl
theorem Ty {n:ℕ} {f:ℕ→ℝ} (h: ∀i<n,0≤f i) {k:ℕ} (ab:k<n):
 f k≤ ∑i∈range n,f i:=
 Finset.single_le_sum (fun i aa=>h i (mem_range.mp aa)) (mem_range.mpr ab)
theorem biQ {d:Idx} (hact:active gamgee256 d=univ) {aa:ℝ} {T D:ℕ} {G:List ℕ}
 (ah:G.length=2744) (av: ∀i<2744,da gamgee256 d 13 cP aa T D (c9 (dec i))≤cx (G.getD i 0))
 {W:BM} (ai:Tk W) {ag:ℤ} {dl1:ℕ} (au:(dl1:ℤ)=ag+1):
 (∑c∈cQ gamgee256 d 13,dd gamgee256 d 13 c*da gamgee256 d 13 cP aa T D c)^(2*gamgee256.n)*
  (if 0≤ag then 2*(gamgee256.n:ℝ)*
   (∑c∈cQ gamgee256 d 13,if ag<(deg c:ℤ) then
    dd gamgee256 d 13 c*da gamgee256 d 13 cP aa T D c else 0)/
   (∑c∈cQ gamgee256 d 13,dd gamgee256 d 13 c*da gamgee256 d 13 cP aa T D c) else 1)≤
  cx (MP dl1 (List.zipWith dy W.pm G).sum (zq (fun g=>dl1≤g) (List.zipWith dy W.pm G))):=by
 have af: ∀i<2744,0≤dd gamgee256 d 13 (c9 (dec i))∧dd gamgee256 d 13 (c9 (dec i))≤cx (W.pm.getD i 0)∧
  0≤da gamgee256 d 13 cP aa T D (c9 (dec i))∧
  da gamgee256 d 13 cP aa T D (c9 (dec i))≤cx (G.getD i 0):=fun i ab=>
  ⟨bh2 hact ab,by rw [ai.pm];exact bh1 hact ab,
   zero_le_one.trans (Mv _),av i ab⟩
 have hWl:W.pm.length=2744:=by rw [ai.pm,bjW]
 rw [Dw hact,Dw hact]
 have aj:=aec hWl ah _ _ af
 have ao:=aeb hWl ah _ _ af (fun g=>decide (dl1≤g))
 have aw:0<dd gamgee256 d 13 (c9 (dec 0))*da gamgee256 d 13 cP aa T D (c9 (dec 0)):=
  mul_pos (bh3 hact (by norm_num)) (lt_of_lt_of_le zero_lt_one (Mv _))
 have al:=Ty (n:=2744)
  (f:=fun i=>dd gamgee256 d 13 (c9 (dec i))*da gamgee256 d 13 cP aa T D (c9 (dec i)))
  (fun i ab=>mul_nonneg (af i ab).1 (af i ab).2.2.1) (k:=0) (by norm_num)
 simp only [biJ au]
 have aq:=bjA (x:=fun i=>dd gamgee256 d 13 (c9 (dec i)))
  (y:=fun i=>da gamgee256 d 13 cP aa T D (c9 (dec i)))
  (fun i ab=>⟨(af i ab).1,(af i ab).2.2.1⟩) (fun i=>(fun g=>decide (dl1≤g)) (deg (c9 (dec i)))=true)
 rw [TB]
 have an:(2:ℝ)*((82944:ℕ):ℝ)=165888:=by norm_num
 rw [an,show 2*82944=165888 from rfl]
 generalize∑i∈range 2744,dd gamgee256 d 13 (c9 (dec i))*da gamgee256 d 13 cP aa T D (c9 (dec i))=Z
  at aj al⊢
 have ar:0<Z:=lt_of_lt_of_le aw al
 have:=bj1 (dl1:=dl1) ar aq aj ao
 by_cases ak:dl1=0
 ·rw [if_neg (by omega)];rw [if_pos ak] at this;exact this
 ·rw [if_pos (by omega)];rw [if_neg ak] at this;exact this
section
variable {d:Idx} (hact:active gamgee256 d=univ) {x y:(Fin gamgee256.c→ℕ)→ℝ}
 {Wl G:List ℕ} (hWl:Wl.length=2744) (hG:G.length=2744)
 (h: ∀i<2744,0≤x (c9 (dec i))∧x (c9 (dec i))≤cx (Wl.getD i 0)∧
  0≤y (c9 (dec i))∧y (c9 (dec i))≤cx (G.getD i 0))
include hact
include hWl hG h in
theorem bih: ∑c∈cQ gamgee256 d 13,x c*y c≤cx (List.zipWith dy Wl G).sum:=by
 rw [Dw hact]
 exact aec hWl hG (fun i=>x (c9 (dec i))) (fun i=>y (c9 (dec i))) h
include hWl hG h in
theorem Mq (Q:ℕ→Prop) {af:DecidablePred Q} (P:ℕ→Bool) (aa: ∀k,Q k↔P k=true):
 ∑c∈cQ gamgee256 d 13,(if Q (deg c) then x c*y c else 0)≤
  cx (zq P (List.zipWith dy Wl G)):=by
 rw [Dw hact]
 refine le_trans (le_of_eq ?_) (aeb hWl hG (fun i=>x (c9 (dec i))) (fun i=>y (c9 (dec i))) h P)
 refine Finset.sum_congr rfl fun i _=>?_
 by_cases hq:Q (deg (c9 (dec i)))
 ·rw [if_pos hq,if_pos ((aa _).mp hq)]
 ·rw [if_neg hq,if_neg (fun ab=>hq ((aa _).mpr ab))]
include h in
theorem bii {aa:ℕ} (af:aa<2744):
 x (c9 (dec aa))*y (c9 (dec aa))≤ ∑c∈cQ gamgee256 d 13,x c*y c:=by
 rw [Dw hact]
 exact Ty (f:=fun i=>x (c9 (dec i))*y (c9 (dec i)))
  (fun i ab=>mul_nonneg (h i ab).1 (h i ab).2.2.1) af
include h in
theorem adC (Q:ℕ→Prop) {ag:DecidablePred Q} {aa:ℕ} (af:aa<2744)
 (hq:Q (deg (c9 (dec aa)))):
 x (c9 (dec aa))*y (c9 (dec aa))≤
  ∑c∈cQ gamgee256 d 13,(if Q (deg c) then x c*y c else 0):=by
 rw [Dw hact]
 have:=Ty (f:=fun i=>if Q (deg (c9 (dec i))) then x (c9 (dec i))*y (c9 (dec i)) else 0)
  (fun i ab=>by
   split_ifs
   ·exact mul_nonneg (h i ab).1 (h i ab).2.2.1
   ·exact le_rfl) af
 simpa only [if_pos hq] using this
include h in
theorem adB (Q:ℕ→Prop) {af:DecidablePred Q}:
 0≤ ∑c∈cQ gamgee256 d 13,(if Q (deg c) then x c*y c else 0):=by
 rw [Dw hact]
 refine Finset.sum_nonneg fun i ab=>?_
 have aa:=mem_range.mp ab
 split_ifs
 ·exact mul_nonneg (h i aa).1 (h i aa).2.2.1
 ·exact le_rfl
end
theorem bic {aa:ℤ} {ab:ℕ} (aO:(ab:ℤ)=aa+1) (ax:1≤ab) (ay:ab≤133)
 {ah:ℤ} {dl1:ℕ} (aP:(dl1:ℤ)=ah+1)
 {C A B af ag al aj ak:ℝ} {c a b an ao:ℕ}
 (aL:0<al) (aJ:0<aj) (aK:0<ak) (aD:al≤C) (aA:aj≤A) (aB:ak≤B)
 (aE:0≤af) (aF:0≤ag)
 (aI:C≤cx c) (aG:A≤cx a) (aH:B≤cx b) (aM:af≤cx an) (aN:ag≤cx ao):
 ((13:ℕ):ℝ)*(C^(2*gamgee256.n-2*gamgee256.wr)*
  (A+B*max 1 (((aa:ℝ)+1)*A/((2*(gamgee256.wr:ℝ)-aa-1)*B)))^(2*gamgee256.wr)/
  (max 1 (((aa:ℝ)+1)*A/((2*(gamgee256.wr:ℝ)-aa-1)*B)))^(aa.toNat+1)*
  (if 0≤ah then
   (2*(gamgee256.n:ℝ)-2*gamgee256.wr)*af/C+
    2*(gamgee256.wr:ℝ)*max 1 (((aa:ℝ)+1)*A/((2*(gamgee256.wr:ℝ)-aa-1)*B))*ag/
     (A+B*max 1 (((aa:ℝ)+1)*A/((2*(gamgee256.wr:ℝ)-aa-1)*B)))
  else 1))≤cx (Mp ab dl1 c a b an ao):=by
 have aq:(aa:ℝ)+1=ab:=by
  have:=congrArg (fun z:ℤ=>(z:ℝ)) aO;push_cast at this;linarith
 have ar:(2*((130:ℕ):ℝ)-aa-1)=260-ab:=by push_cast;linarith
 have au:aa.toNat+1=ab:=by omega
 rw [TB,bj0,ar,aq,au]
 have av:(2*((82944:ℕ):ℝ)-2*((130:ℕ):ℝ))=165628:=by norm_num
 have aw:(2*((130:ℕ):ℝ))=260:=by norm_num
 rw [av,aw,show 2*82944-2*130=165628 from rfl,show 2*130=260 from rfl,Nat.cast_ofNat]
 have:=bid (dl1:=dl1) ax ay (aL.trans_le aD) (aJ.trans_le aA) (aK.trans_le aB) aE aF
  aI aG aH aM aN
 by_cases ai:dl1=0
 ·rw [if_neg (by omega)];rw [if_pos ai] at this;exact this
 ·rw [if_pos (by omega)];rw [if_neg ai] at this;exact this
def Tu (k:ℕ):ℕ:=bif k==0 then 196 else bif k==1 then 14 else 1
def Tw (k:ℕ):ℕ:=bif k==0 then 392 else bif k==1 then 28 else 2
theorem biK (k:ℕ) (aa:k<3):
 Tu k<2744∧uR k (dec (Tu k))=1∧deg (c9 (dec (Tu k)))=1∧
 Tw k<2744∧uR k (dec (Tw k))=2∧deg (c9 (dec (Tw k)))=2∧uR k (dec 0)=0:=by
 rw [Mr,Mr]
 interval_cases k<;>decide
theorem biR {d:Idx} (hact:active gamgee256 d=univ) {af:ℝ} {T D:ℕ} {G:List ℕ}
 (ah:G.length=2744) (ao: ∀i<2744,da gamgee256 d 13 cP af T D (c9 (dec i))≤cx (G.getD i 0))
 {W:BM} (ak:Tk W) {ay:ℤ} {aj:ℕ} (aD:(aj:ℤ)=ay+1) (aB:aj≤133)
 {ag:ℤ} {dl1:ℕ} (ar:(dl1:ℤ)=ag+1):
 xE gamgee256 d 13 cP af ay T ag D≤cx (Fz W G aj dl1):=by
 have au: ∀i<2744,0≤da gamgee256 d 13 cP af T D (c9 (dec i)):=fun i _=>
  zero_le_one.trans (Mv _)
 unfold xE Fz
 simp only []
 by_cases ht:aj=0
 ·rw [if_pos (by omega),show (aj==0)=true by simp [ht],Bool.cond_true]
  exact biQ hact ah ao ak ar
 rw [if_neg (by omega),show (aj==0)=false by simp [ht],Bool.cond_false,hact,TN,
  show List.range 3=[0,1,2] from rfl]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,DD]
 have col: ∀k (aa:k<3),_:=fun k aa=>by
  obtain ⟨aw,c1,aA,ax,c2,aF,aE⟩:=biK k aa
  have al: ∀i<2744,0≤ed gamgee256 d 13 (col k aa) (c9 (dec i))∧
   ed gamgee256 d 13 (col k aa) (c9 (dec i))≤cx ((W.p0 k).getD i 0)∧
   0≤da gamgee256 d 13 cP af T D (c9 (dec i))∧
   da gamgee256 d 13 cP af T D (c9 (dec i))≤cx (G.getD i 0):=fun i ab=>
   ⟨bhX hact ab k aa,by rw [ak.p0 k aa];exact bhW hact ab k aa,au i ab,ao i ab⟩
  have ai: ∀i<2744,0≤dK gamgee256 d 13 (col k aa) (c9 (dec i))∧
   dK gamgee256 d 13 (col k aa) (c9 (dec i))≤cx ((W.p1 k).getD i 0)∧
   0≤da gamgee256 d 13 cP af T D (c9 (dec i))∧
   da gamgee256 d 13 cP af T D (c9 (dec i))≤cx (G.getD i 0):=fun i ab=>
   ⟨bh0 hact ab k aa,by rw [ak.p1 k aa];exact bhZ hact ab k aa,au i ab,ao i ab⟩
  have av:(W.p0 k).length=2744:=by rw [ak.p0 k aa,bjS]
  have aq:(W.p1 k).length=2744:=by rw [ak.p1 k aa,bjU]
  have an: ∀i,0<da gamgee256 d 13 cP af T D (c9 (dec i)):=fun i=>
   lt_of_lt_of_le zero_lt_one (Mv _)
  exact bic aD (by omega) aB ar
   (mul_pos (bhY hact (by norm_num) k aa (by omega)) (an 0))
   (mul_pos (adw hact aw k aa (by omega)) (an _))
   (mul_pos (adw hact ax k aa (by omega)) (an _))
   (bii hact al (by norm_num))
   (adC hact ai (fun n=>n=1) aw aA)
   (adC hact ai (fun n=>1<n) ax (by omega))
   (adB hact al (fun n=>ag<(n:ℤ)))
   (adB hact ai (fun n=>ag<(n:ℤ)))
   (bih hact av ah al)
   (Mq hact aq ah ai (fun n=>n=1) (fun g=>g==1) (fun n=>by simp))
   (Mq hact aq ah ai (fun n=>1<n) (fun g=>decide (1<g)) (fun n=>by simp))
   (Mq hact av ah al (fun n=>ag<(n:ℤ)) (fun g=>decide (dl1≤g))
    (fun n=>by simp;omega))
   (Mq hact aq ah ai (fun n=>ag<(n:ℤ)) (fun g=>decide (dl1≤g))
    (fun n=>by simp;omega))
 refine le_trans (le_of_eq (add_assoc _ _ _)) (add_le_add ?_ (add_le_add ?_ ?_))
 ·exact col 0 (by norm_num)
 ·exact col 1 (by norm_num)
 ·exact col 2 (by norm_num)
end Gamgee.DFR.dz
end
section
namespace Gamgee.DFR.dz
open Gamgee.DFR Finset
theorem adQ : ∀ (l : List ℕ) (a x : ℕ), x ∈ l → x ≤ l.foldl max a
 | [], _, _, h => absurd h List.not_mem_nil
 | y :: l, a, x, h => by
  rw [List.foldl_cons]
  rcases List.mem_cons.mp h with rfl | h
  · exact le_trans (le_max_right a x) (foldl_max_ge l _)
  · exact adQ l _ x h
where
 foldl_max_ge : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a
  | [], _ => le_rfl
  | y :: l, a => le_trans (le_max_left a y) (foldl_max_ge l _)
theorem biP:1-cP=((dO-fH:ℕ):ℝ)/dO:=by
 unfold cP;rw [BL,yk];norm_num
theorem bhV {u h:ℕ} (af:h≤u):
 Hratio 82944 130 u cP h≤
  cx (uu (vV (zm-u) (xC-h)*dO^u) (vV zm xC*fH^h*(dO-fH)^(u-h))):=by
 have hQ:0<dO-fH:=by rw [BL,yk];norm_num
 have ab:0<fH:=by rw [BL];norm_num
 have ag:0<vV zm xC:=by rw [Du];exact Nat.choose_pos (by unfold zm xC;norm_num)
 refine le_trans (le_of_eq ?_) (DA _ _ (by positivity))
 unfold Hratio
 rw [biP,Du,Du]
 unfold cP zm xC
 have aa:(dO:ℝ)^u=dO^h*dO^(u-h):=by rw [←pow_add,Nat.add_sub_cancel' af]
 have aj:(0:ℝ)<dO:=by rw [yk];norm_num
 have ai:(0:ℝ)<((dO-fH:ℕ):ℝ):=by exact_mod_cast hQ
 have ak:(0:ℝ)<fH:=by exact_mod_cast ab
 have ah:(0:ℝ)<((Nat.choose 82944 130:ℕ):ℝ):=by
  exact_mod_cast Nat.choose_pos (by norm_num)
 push_cast
 rw [aa,div_pow,div_pow]
 field_simp
theorem bhS (u:ℕ):H 82944 130 u cP≤cx (Au u):=by
 unfold H
 rw [Finset.fold_max_le]
 refine ⟨gN _,fun h aa=>?_⟩
 simp only [mem_filter,mem_range] at aa
 obtain ⟨af,ag,ab⟩:=aa
 refine (bhV (by omega)).trans (xv (adQ _ _ _ ?_))
 refine List.mem_map.mpr ⟨h,List.mem_range.mpr (by unfold xC;omega),?_⟩
 rw [show decide (xC-h≤zm-u)=true by unfold xC zm;simpa using ab,Bool.cond_true]
theorem ads (u:ℕ):0≤H 82944 130 u cP:=by
 unfold H
 rw [Finset.le_fold_max]
 exact Or.inl le_rfl
theorem bhT:H 82944 130 0 cP≤1:=by
 unfold H
 rw [Finset.fold_max_le]
 refine ⟨zero_le_one,fun h ab=>?_⟩
 simp only [mem_filter,mem_range] at ab
 have aa:h=0:=by omega
 subst aa
 unfold Hratio
 have:((Nat.choose 82944 130:ℕ):ℝ)≠0:=by exact_mod_cast (Nat.choose_pos (by norm_num)).ne'
 simp only [Nat.sub_zero,pow_zero,mul_one,div_one]
 rw [div_self this]
theorem adN (ψ : ℕ → ℝ) (φ : ℕ → ℕ) :
 ∀ (l : List ℕ) (aa : ℕ) (x : ℝ), 0 ≤ x → x ≤ cx aa →
  (∀ k ∈ l, 0 ≤ ψ k ∧ ψ k ≤ cx (φ k)) →
  x * (l.map ψ).prod ≤ cx ((l.map φ).foldl dy aa)
 | [], aa, x, _, ab, _ => by simpa using ab
 | k :: l, aa, x, ah, ab, ag => by
  simp only [List.map_cons, List.prod_cons, List.foldl_cons]
  obtain ⟨af, ai⟩ := ag k List.mem_cons_self
  rw [← mul_assoc]
  exact adN ψ φ l _ _ (mul_nonneg ah af) (ur ah af ab ai)
   (fun ak aj => ag ak (List.mem_cons_of_mem _ aj))
theorem bh7: ∀k:Fin 8,(ml k.val).card=k.val%2+k.val/2%2+k.val/4%2:=by
 decide+kernel
theorem bjX:gamgee256.w=130:=rfl
theorem biF {c:ℕ} (ah:c≤3) {s aa:ℕ} (ai:s<2^19) (af:c=0∨Au (1690*c)≤aa):
 H 82944 130 (min 82944 (130*13*c)) cP^(2*s)≤cx (bif c==0 then cJ else d8 aa (2*s)):=by
 have ag:min 82944 (130*13*c)=1690*c:=Nat.min_eq_right (by omega)
 rw [ag]
 by_cases ab:c=0
 ·subst ab
  rw [show ((0:ℕ)==0)=true from rfl,Bool.cond_true,Nat.mul_zero,fm]
  exact pow_le_one₀ (ads 0) bhT
 ·rw [show (c==0)=false by simpa using ab,Bool.cond_false]
  have aa:Au (1690*c)≤aa:=af.resolve_left ab
  exact vW _ (ads _) ((bhS _).trans (xv aa)) (by omega)
theorem bhU {d:Idx} {aa:List ℕ} (aq: ∀k<8,sig gamgee256 d (ml k)=aa.getD k 0)
 (ar: ∀k<8,aa.getD k 0<2^19) {ab af ag:ℕ} (ak:Au 1690≤ab) (al:Au 3380≤af)
 (an:Au 5070≤ag):Hd gamgee256 d cP 13≤cx (Ic aa ab af ag):=by
 unfold Hd Ic
 rw [ad1,←adR]
 have:=adN
  (fun k=>H gamgee256.n gamgee256.w (min gamgee256.n (gamgee256.wr*13*(ml k).card)) cP^
   (2*sig gamgee256 d (ml k)))
  (fun τ=>bif τ%2+τ/2%2+τ/4%2==0 then cJ else
   d8 (bif τ%2+τ/2%2+τ/4%2==1 then ab else
    bif τ%2+τ/2%2+τ/4%2==2 then af else ag) (2*aa.getD τ 0))
  (List.range 8) cJ 1 zero_le_one (by rw [fm]) ?_
 ·rw [one_mul] at this;exact this
 intro k ao
 have ah:=List.mem_range.mp ao
 have ai:=bh7 ⟨k,ah⟩
 simp only at ai
 rw [ai,aq k ah,TB,bjX,TU]
 refine ⟨Even.pow_nonneg (even_two_mul _) _,?_⟩
 have aj:k%2+k/2%2+k/4%2≤3:=by omega
 generalize k%2+k/2%2+k/4%2=c at aj⊢
 refine biF aj (ar k ah) ?_
 interval_cases c
 ·exact Or.inl rfl
 ·exact Or.inr ak
 ·exact Or.inr al
 ·exact Or.inr an
end Gamgee.DFR.dz
end
section
namespace Gamgee.DFR.dz
def Mj:Nat:=13832178159066670566264709381563987297486127104300078142586044665199425437973007219180722859481795020250112274071111129218817681282000129042847465642934882
def Mk:Nat:=13966733349116996763485486111782766587160743033602110457460688695914640163436987188811231280136562030389120588944865057011504289266645277860426158407723361
def Ml:Nat:=14128253422592227655290233360777136893181479850654633865202541579306023061407488517165528447635228308692141350970399745897950205301522048948997937268564828
theorem bhP:Au 1690≤Mj:=by decide+kernel
theorem bhQ:Au 3380≤Mk:=by decide+kernel
theorem bhR:Au 5070≤Ml:=by decide+kernel
end Gamgee.DFR.dz
end
section
open Finset
namespace Gamgee.DFR.dz
open Gamgee.DFR ReedMuller
lemma Ii (n:ℕ):
 Function.Injective (ReedMuller.index (m:=n)):=by
 induction n with
 |zero=>intro u v _;exact Subsingleton.elim _ _
 |succ n af=>
  have hstep (u:Fin (n+1)→ZMod 2):
   index u=(u 0).val+2*index (fun i:Fin n=>u i.succ):=by
   simp only [index,Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,
    mul_sum]
   congr 1
   apply sum_congr rfl
   intro i _
   ring
  intro u v h
  rw [hstep,hstep] at h
  have ag:=ZMod.val_lt (u 0)
  have ah:=ZMod.val_lt (v 0)
  have aa:u 0=v 0:=ZMod.val_injective _ (by omega)
  have ab:=af (show index (fun i:Fin n=>u i.succ)=index (fun i:Fin n=>v i.succ) by omega)
  funext i
  exact Fin.cases aa (congrFun ab) i
lemma aoG (d : Idx) : 0 < index d.1.1 := by
 by_contra! h
 apply d.2
 apply Ii 7
 simp only [index, Pi.zero_apply, ZMod.val_zero, zero_mul, sum_const_zero] at h ⊢
 omega
def vr (d:Idx):Fin 254:=
 ⟨index d.1.1-1+127*d.1.2.val,by
  have:=index_lt d.1.1
  have:=ZMod.val_lt d.1.2
  omega⟩
theorem bjY:Function.Injective vr:=by
 intro d e h
 have aa:=congrArg Fin.val h
 change index d.1.1-1+127*d.1.2.val=index e.1.1-1+127*e.1.2.val at aa
 have:=index_lt d.1.1
 have:=index_lt e.1.1
 have:=aoG d
 have:=aoG e
 apply Subtype.ext
 apply Prod.ext
 ·apply Ii 7
  omega
 ·apply ZMod.val_injective
  omega
theorem TT (d:Idx):Wd gamgee256 d=192:=by
 classical
 have aa:=Ot d.1.1
 simp [d.2] at aa
 have ab: ∑t:Pos 7 3,sgn (word d.1.1 d.1.2 t)=0:=by
  simp only [Fintype.sum_prod_type,word,D0,←sum_mul,aa,zero_mul,sum_const_zero]
 have af: ∀a:ZMod 2,sgn a=1-2*(if a=1 then 1 else 0):=by decide
 simp only [af,Finset.sum_sub_distrib,←mul_sum,sum_boole,sum_const,card_univ,
  nsmul_eq_mul,mul_one] at ab
 have ag:Fintype.card (Pos 7 3)=384:=by simp [Pos,ZMod.card]
 change (univ.filter fun t:Pos 7 3=>word d.1.1 d.1.2 t=1).card=192
 rw [ag] at ab
 omega
def xq : (n : ℕ) → ℕ → (Fin n → ZMod 2)
 | 0, _ => Fin.elim0
 | n+1, x => Fin.cases (x%2 : ℕ) (xq n (x/2))
theorem Yf {n x:ℕ} (h:x<2^n):index (xq n x)=x:=by
 induction n generalizing x with
 |zero=>simp at h;simp [index,h]
 |succ n af=>
  have ab:x/2<2^n:=(Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using h)
  have aa:((↑(x%2):ZMod 2)).val=x%2:=by simp [ZMod.val_natCast]
  have ht:index (xq (n+1) x)=(x%2)+2*index (xq n (x/2)):=by
   simp only [index,Fin.sum_univ_succ,xq,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,
    pow_zero,mul_one,Fin.val_succ,pow_succ,mul_sum,aa]
   congr 1
   apply sum_congr rfl
   intro i _
   ring
  rw [ht,af ab]
  omega
def Kd : ℕ → ℕ → ℕ → ℕ
 | 0, _, _ => 0
 | n+1, x, y => x%2 * (y%2) + Kd n (x/2) (y/2)
lemma bER (n x y:ℕ):xq n x⬝ᵥ xq n y=(Kd n x y:ℕ):=by
 induction n generalizing x y with
 |zero=>simp [dotProduct,Kd]
 |succ n aa=>
  simp only [dotProduct,Fin.sum_univ_succ,xq,Fin.cases_zero,Fin.cases_succ,Kd,
   Nat.cast_add,Nat.cast_mul]
  exact congrArg (_+ ·) (aa _ _)
lemma aoI (d : Idx) :
 (vr d).val % 127 + 1 = index d.1.1 ∧ (vr d).val / 127 = d.1.2.val := by
 have ab : 0 < index d.1.1 := by
  by_contra! h
  apply d.2
  apply Ii 7
  simp [index] at h ⊢
  omega
 have af := index_lt d.1.1
 have aa := ZMod.val_lt d.1.2
 change (_ - 1 + 127 * _) % 127 + 1 = _ ∧ (_ - 1 + 127 * _) / 127 = _
 omega
def TM (w:Fin 254) (k:ℕ):Bool:=
 (Kd 7 (w.val%127+1) (k%128)+w.val/127)%2==1
lemma aoH (d:Idx) (t:Pos 7 3):
 TM (vr d) (bitIdx3 t)=true↔word d.1.1 d.1.2 t=1:=by
 have ai:=index_lt t.2
 have af:bitIdx3 t%128=index t.2:=by unfold bitIdx3;omega
 have ag:xq 7 (index d.1.1)=d.1.1:=Ii 7 (Yf (index_lt _))
 have ah:xq 7 (index t.2)=t.2:=Ii 7 (Yf (index_lt _))
 have aa:=bER 7 (index d.1.1) (index t.2)
 rw [ag,ah] at aa
 simp only [TM,beq_iff_eq,word,aa,af,(aoI d).1,(aoI d).2]
 have ab (k:ℕ):k%2=1↔(k:ZMod 2)=1:=by
  rw [←(ZMod.val_injective 2).eq_iff]
  rw [ZMod.val_natCast]
  rfl
 rw [ab,Nat.cast_add,ZMod.natCast_zmod_val]
def Fu (w:Fin 254) (i j:ℕ):Bool:=i+128*j<384&&TM w (i+128*j)
lemma aoF (d:Idx) (i:Fin gamgee256.a) (j:Fin gamgee256.c):
 j∈rowMask gamgee256 d i↔Fu (vr d) i j=true:=by
 simp only [Fu,Bool.and_eq_true,decide_eq_true_eq]
 constructor
 ·intro h
  obtain ⟨t,ht,ab⟩:=mem_image.mp h
  obtain ⟨ak,ai⟩:=(mem_filter (p:=fun t:Pos 7 gamgee256.mult=>gamgee256.row t=i)).mp ht
  have aj:=((mem_filter (p:=fun t:Pos 7 gamgee256.mult=>word d.1.1 d.1.2 t=1)).mp ak).2
  have aa:=bitIdx3_lt t
  have ah:=congrArg Fin.val ai
  have af:=congrArg Fin.val ab
  change bitIdx3 t%128=i.val at ah
  change bitIdx3 t/128=j.val at af
  have ag:i.val+128*j.val=bitIdx3 t:=by omega
  exact ag▸⟨aa,(aoH d t).mpr aj⟩
 ·rintro ⟨an,hsel⟩
  have al:i.val<128:=i.isLt
  let k:=i.val+128*j.val
  let t:Pos 7 3:=(⟨k/128,by dsimp [k];omega⟩,xq 7 (k%128))
  have hidx:bitIdx3 t=k:=by
   change k/128*128+index (xq 7 (k%128))=k
   rw [Yf (by exact Nat.mod_lt _ (by decide))]
   omega
  apply mem_image.mpr
  refine ⟨t,(mem_filter (p:=fun t:Pos 7 gamgee256.mult=>gamgee256.row t=i)).mpr ⟨(mem_filter (p:=fun t:Pos 7 gamgee256.mult=>word d.1.1 d.1.2 t=1)).mpr ⟨mem_univ _,(aoH d t).mp (hidx▸hsel)⟩,Fin.ext ?_⟩,Fin.ext ?_⟩
  ·change bitIdx3 t%128=i.val
   rw [hidx];dsimp [k];omega
  ·change bitIdx3 t/128=j.val
   rw [hidx];dsimp [k];omega
theorem bEQ: ∀w:Fin 254,∀j:Fin 3,
 ((List.range 128).any (fun i=>Fu w i j))=true:=by decide+kernel
theorem ady (d:Idx):active gamgee256 d=univ:=by
 apply eq_univ_of_forall
 intro j
 obtain ⟨i,aa,af⟩:=List.any_eq_true.mp (bEQ (vr d) j)
 obtain ⟨t,ht,ab⟩:=mem_image.mp ((aoF d ⟨i,List.mem_range.mp aa⟩ j).mpr af)
 exact mem_image.mpr ⟨t,((mem_filter (p:=fun t:Pos 7 gamgee256.mult=>gamgee256.row t=⟨i,List.mem_range.mp aa⟩)).mp ht).1,ab⟩
def Fy (τ:Finset (Fin gamgee256.c)):ℕ:=
 (if (⟨0,by decide⟩:Fin gamgee256.c)∈τ then 1 else 0)+
 (if (⟨1,by decide⟩:Fin gamgee256.c)∈τ then 2 else 0)+
 (if (⟨2,by decide⟩:Fin gamgee256.c)∈τ then 4 else 0)
lemma bET:Function.Injective Fy:=by decide+kernel
lemma bNx: ∀τ,Fy τ<8:=by decide+kernel
def TH (w:Fin 254) (i:ℕ):ℕ:=
 (if Fu w i 0 then 1 else 0)+(if Fu w i 1 then 2 else 0)+(if Fu w i 2 then 4 else 0)
lemma bES (d:Idx) (i:Fin gamgee256.a):
 Fy (rowMask gamgee256 d i)=TH (vr d) i:=by
 unfold Fy TH
 simp only [aoF]
def MI (w:Fin 254) (k:ℕ):ℕ:=
 (univ.filter fun i:Fin 128=>TH w i=k).card
lemma bEU (d:Idx) (τ:Finset (Fin gamgee256.c)):
 sig gamgee256 d τ=MI (vr d) (Fy τ):=by
 unfold sig MI
 congr 1
 apply filter_congr
 intro i _
 exact bET.eq_iff.symm.trans (by rw [bES])
theorem biL: ∀k:Fin 8,Fy (ml k.val)=k.val:=by decide+kernel
theorem bi5 (d:Idx) (k:ℕ) (aa:k<8):
 sig gamgee256 d (ml k)=MI (vr d) k:=by
 rw [bEU,biL ⟨k,aa⟩]
end Gamgee.DFR.dz
end
