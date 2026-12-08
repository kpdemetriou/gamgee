import Aeneas
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import GamgeeRustProof.SpecM
import GamgeeProof.Spec
section
namespace GfMirror
/-- Carry-less product of two naturals below `2^8`, by schoolbook XOR of shifts. -/
def clmul (a b : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => if b.testBit i then acc ^^^ (a <<< i) else acc) 0
/-- Remainder of carry-less division by `0x11B` for inputs below `2^15`. -/
def pmod (x : Nat) : Nat :=
  [14, 13, 12, 11, 10, 9, 8].foldl
    (fun acc k => if acc.testBit k then acc ^^^ (0x11B <<< (k - 8)) else acc) x
def mulRef (a b : Nat) : Nat := pmod (clmul a b)
end GfMirror
end
section
namespace GfMirror
theorem dchunk0 : ∀ a, 0 ≤ a → a < 16 → ∀ b < 256,
    mulRef a b < 256 ∧ (mulRef a b = 0 → a = 0 ∨ b = 0) := by
  decide +kernel
theorem dchunk1 : ∀ a, 16 ≤ a → a < 32 → ∀ b < 256,
    mulRef a b < 256 ∧ (mulRef a b = 0 → a = 0 ∨ b = 0) := by
  decide +kernel
theorem dchunk2 : ∀ a, 32 ≤ a → a < 48 → ∀ b < 256,
    mulRef a b < 256 ∧ (mulRef a b = 0 → a = 0 ∨ b = 0) := by
  decide +kernel
theorem dchunk3 : ∀ a, 48 ≤ a → a < 64 → ∀ b < 256,
    mulRef a b < 256 ∧ (mulRef a b = 0 → a = 0 ∨ b = 0) := by
  decide +kernel
theorem dchunk4 : ∀ a, 64 ≤ a → a < 80 → ∀ b < 256,
    mulRef a b < 256 ∧ (mulRef a b = 0 → a = 0 ∨ b = 0) := by
  decide +kernel
theorem dchunk5 : ∀ a, 80 ≤ a → a < 96 → ∀ b < 256,
    mulRef a b < 256 ∧ (mulRef a b = 0 → a = 0 ∨ b = 0) := by
  decide +kernel
theorem dchunk6 : ∀ a, 96 ≤ a → a < 112 → ∀ b < 256,
    mulRef a b < 256 ∧ (mulRef a b = 0 → a = 0 ∨ b = 0) := by
  decide +kernel
theorem dchunk7 : ∀ a, 112 ≤ a → a < 128 → ∀ b < 256,
    mulRef a b < 256 ∧ (mulRef a b = 0 → a = 0 ∨ b = 0) := by
  decide +kernel
theorem dchunk8 : ∀ a, 128 ≤ a → a < 144 → ∀ b < 256,
    mulRef a b < 256 ∧ (mulRef a b = 0 → a = 0 ∨ b = 0) := by
  decide +kernel
theorem dchunk9 : ∀ a, 144 ≤ a → a < 160 → ∀ b < 256,
    mulRef a b < 256 ∧ (mulRef a b = 0 → a = 0 ∨ b = 0) := by
  decide +kernel
theorem dchunk10 : ∀ a, 160 ≤ a → a < 176 → ∀ b < 256,
    mulRef a b < 256 ∧ (mulRef a b = 0 → a = 0 ∨ b = 0) := by
  decide +kernel
theorem dchunk11 : ∀ a, 176 ≤ a → a < 192 → ∀ b < 256,
    mulRef a b < 256 ∧ (mulRef a b = 0 → a = 0 ∨ b = 0) := by
  decide +kernel
theorem dchunk12 : ∀ a, 192 ≤ a → a < 208 → ∀ b < 256,
    mulRef a b < 256 ∧ (mulRef a b = 0 → a = 0 ∨ b = 0) := by
  decide +kernel
theorem dchunk13 : ∀ a, 208 ≤ a → a < 224 → ∀ b < 256,
    mulRef a b < 256 ∧ (mulRef a b = 0 → a = 0 ∨ b = 0) := by
  decide +kernel
theorem dchunk14 : ∀ a, 224 ≤ a → a < 240 → ∀ b < 256,
    mulRef a b < 256 ∧ (mulRef a b = 0 → a = 0 ∨ b = 0) := by
  decide +kernel
theorem dchunk15 : ∀ a, 240 ≤ a → a < 256 → ∀ b < 256,
    mulRef a b < 256 ∧ (mulRef a b = 0 → a = 0 ∨ b = 0) := by
  decide +kernel
/-- Multiplication modulo `0x11B` maps bytes to bytes and has no zero divisors, checked for all
65,536 byte pairs by kernel evaluation (in 16 parts). -/
theorem mulRef_byte_domain : ∀ a < 256, ∀ b < 256,
    mulRef a b < 256 ∧ (mulRef a b = 0 → a = 0 ∨ b = 0) := by
  intro a ha
  have : a / 16 < 16 := by omega
  have hl : 16 * (a / 16) ≤ a := Nat.mul_div_le a 16
  have hu : a < 16 * (a / 16) + 16 := by omega
  generalize hq : a / 16 = q at this hl hu
  interval_cases q
  · exact dchunk0 a hl hu
  · exact dchunk1 a hl hu
  · exact dchunk2 a hl hu
  · exact dchunk3 a hl hu
  · exact dchunk4 a hl hu
  · exact dchunk5 a hl hu
  · exact dchunk6 a hl hu
  · exact dchunk7 a hl hu
  · exact dchunk8 a hl hu
  · exact dchunk9 a hl hu
  · exact dchunk10 a hl hu
  · exact dchunk11 a hl hu
  · exact dchunk12 a hl hu
  · exact dchunk13 a hl hu
  · exact dchunk14 a hl hu
  · exact dchunk15 a hl hu
end GfMirror
end
section
open Polynomial
namespace GfField
/-- The polynomial over `ZMod 2` whose coefficients are the bits of `n`. -/
noncomputable def toPoly (n : Nat) : (ZMod 2)[X] :=
  if n = 0 then 0 else C ((n % 2 : Nat) : ZMod 2) + X * toPoly (n / 2)
decreasing_by omega
theorem toPoly_zero : toPoly 0 = 0 := by rw [toPoly]; simp
theorem toPoly_eq (n : Nat) : toPoly n = C ((n % 2 : Nat) : ZMod 2) + X * toPoly (n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [toPoly_zero]
  · rw [toPoly]; simp [Nat.pos_iff_ne_zero.mp h]
theorem toPoly_xor : ∀ a b : Nat, toPoly (a ^^^ b) = toPoly a + toPoly b := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [toPoly_zero]
    rw [toPoly_eq (a ^^^ b), toPoly_eq a, toPoly_eq b, Nat.xor_div_two, ih (a / 2) (by omega)]
    have hm : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
      have h1 := Nat.mod_two_eq_zero_or_one a
      have h2 := Nat.mod_two_eq_zero_or_one b
      have h3 := Nat.mod_two_eq_zero_or_one (a ^^^ b)
      have hx := Nat.testBit_xor a b 0
      simp only [Nat.testBit_zero] at hx
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
        simp [h1, h2, h3] at hx ⊢
    rw [hm]
    have : (((a % 2 + b % 2) % 2 : Nat) : ZMod 2) = ((a % 2 : Nat) : ZMod 2) + ((b % 2 : Nat) : ZMod 2) := by
      rw [← Nat.cast_add, ZMod.natCast_mod]
    rw [this, C_add]; ring
theorem toPoly_shiftLeft (a k : Nat) : toPoly (a <<< k) = X ^ k * toPoly a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.shiftLeft_succ, toPoly_eq]
    have h1 : 2 * (a <<< k) % 2 = 0 := by omega
    have h2 : 2 * (a <<< k) / 2 = a <<< k := by omega
    rw [h1, h2, ih]; simp; ring
theorem toPoly_bits : ∀ k b, b < 2 ^ k →
    toPoly b = ∑ i ∈ Finset.range k, if b.testBit i then (X : (ZMod 2)[X]) ^ i else 0 := by
  intro k
  induction k with
  | zero => intro b hb; simp at hb; subst hb; simp [toPoly_zero]
  | succ k ih =>
    intro b hb
    rw [toPoly_eq, ih (b / 2) (by rw [pow_succ] at hb; omega), Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.testBit_succ, pow_zero, Nat.testBit_zero]
    rw [add_comm]
    congr 1
    · apply Finset.sum_congr rfl; intro i _
      split_ifs <;> ring
    · rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h]
theorem toPoly_clmul_aux (a b : Nat) : ∀ k, toPoly ((List.range k).foldl
    (fun acc i => if b.testBit i then acc ^^^ (a <<< i) else acc) 0) =
    ∑ i ∈ Finset.range k, if b.testBit i then (X : (ZMod 2)[X]) ^ i * toPoly a else 0 := by
  intro k
  induction k with
  | zero => simp [toPoly_zero]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ← ih]
    simp only [List.foldl_cons, List.foldl_nil]
    split_ifs <;> simp [toPoly_xor, toPoly_shiftLeft]
theorem toPoly_clmul (a b : Nat) (hb : b < 256) :
    toPoly (GfMirror.clmul a b) = toPoly a * toPoly b := by
  rw [GfMirror.clmul, toPoly_clmul_aux, toPoly_bits 8 b hb, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  split_ifs <;> ring
/-- The reduction polynomial `x^8 + x^4 + x^3 + x + 1`. -/
noncomputable def P : (ZMod 2)[X] := X ^ 8 + X ^ 4 + X ^ 3 + X + 1
theorem toPoly_odd (n : Nat) : toPoly (2 * n + 1) = 1 + X * toPoly n := by
  rw [toPoly_eq]; simp [show (2 * n + 1) / 2 = n by omega]
theorem toPoly_even (n : Nat) : toPoly (2 * n) = X * toPoly n := by
  rw [toPoly_eq]; simp [show 2 * n / 2 = n by omega]
theorem toPoly_283 : toPoly 0x11B = P := by
  have e283 : toPoly 283 = 1 + X * toPoly 141 := toPoly_odd 141
  have e141 : toPoly 141 = 1 + X * toPoly 70 := toPoly_odd 70
  have e70 : toPoly 70 = X * toPoly 35 := toPoly_even 35
  have e35 : toPoly 35 = 1 + X * toPoly 17 := toPoly_odd 17
  have e17 : toPoly 17 = 1 + X * toPoly 8 := toPoly_odd 8
  have e8 : toPoly 8 = X * toPoly 4 := toPoly_even 4
  have e4 : toPoly 4 = X * toPoly 2 := toPoly_even 2
  have e2 : toPoly 2 = X * toPoly 1 := toPoly_even 1
  have e1 : toPoly 1 = 1 + X * toPoly 0 := toPoly_odd 0
  show toPoly 283 = P
  rw [e283, e141, e70, e35, e17, e8, e4, e2, e1, toPoly_zero, P]
  ring
/-- The byte map into `AdjoinRoot P`. -/
noncomputable def toR (n : Nat) : AdjoinRoot P := AdjoinRoot.mk P (toPoly n)
theorem toR_pmod_aux : ∀ (L : List Nat) (x : Nat), toR (L.foldl
    (fun acc k => if acc.testBit k then acc ^^^ (0x11B <<< (k - 8)) else acc) x) = toR x := by
  intro L
  induction L with
  | nil => intro x; rfl
  | cons k L ih =>
    intro x
    rw [List.foldl_cons, ih]
    split_ifs
    · simp only [toR, toPoly_xor, toPoly_shiftLeft, toPoly_283, map_add, map_mul,
        AdjoinRoot.mk_self, mul_zero, add_zero]
    · rfl
theorem toR_xor (a b : Nat) : toR (a ^^^ b) = toR a + toR b := by
  simp [toR, toPoly_xor]
theorem toR_mulRef (a b : Nat) (hb : b < 256) : toR (GfMirror.mulRef a b) = toR a * toR b := by
  rw [GfMirror.mulRef, GfMirror.pmod, toR_pmod_aux, toR, toPoly_clmul a b hb, map_mul]; rfl
theorem toPoly_eq_zero : ∀ n, toPoly n = 0 → n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    rw [toPoly_eq] at h
    have h0 := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
    simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero, coeff_zero] at h0
    have hq : X * toPoly (n / 2) = 0 := by
      rw [h0, C_0, zero_add] at h; exact h
    have hq' : toPoly (n / 2) = 0 := by
      rcases mul_eq_zero.mp hq with h1 | h1
      · exact absurd h1 X_ne_zero
      · exact h1
    have := ih (n / 2) (by omega) hq'
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · omega
    · rw [h2] at h0; simp at h0
theorem degree_toPoly (c : Nat) (hc : c < 256) : (toPoly c).degree < 8 := by
  rw [toPoly_bits 8 c hc, show (8 : WithBot ℕ) = ((8 : ℕ) : WithBot ℕ) from rfl,
    Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  simp only [Finset.mem_range] at hi
  split_ifs
  · rw [Polynomial.coeff_X_pow, if_neg (by omega)]
  · simp
theorem degree_P : P.degree = 8 := by
  unfold P; compute_degree!
theorem P_ne_zero : P ≠ 0 := by
  intro h; have := degree_P; rw [h] at this; simp at this
theorem toR_zero : toR 0 = 0 := by simp [toR, toPoly_zero]
theorem toR_eq_zero (c : Nat) (hc : c < 256) (h : toR c = 0) : c = 0 := by
  apply toPoly_eq_zero
  rw [toR, AdjoinRoot.mk_eq_zero] at h
  exact Polynomial.eq_zero_of_dvd_of_degree_lt h (by rw [degree_P]; exact degree_toPoly c hc)
theorem toR_inj (a b : Nat) (ha : a < 256) (hb : b < 256) (h : toR a = toR b) : a = b := by
  have hx : toR (a ^^^ b) = 0 := by
    rw [toR_xor, h, ← toR_xor, Nat.xor_self, toR_zero]
  have hlt : a ^^^ b < 256 := Nat.xor_lt_two_pow (n := 8) ha hb
  have := toR_eq_zero _ hlt hx
  apply Nat.eq_of_testBit_eq
  intro i
  have h2 := congrArg (fun n => n.testBit i) this
  simp only [Nat.testBit_xor, Nat.zero_testBit] at h2
  revert h2; cases a.testBit i <;> cases b.testBit i <;> simp
/-- `AdjoinRoot P` as an 8-dimensional space over `ZMod 2`. -/
noncomputable def basisR : Module.Basis (Fin 8) (ZMod 2) (AdjoinRoot P) :=
  ((AdjoinRoot.powerBasis P_ne_zero).basis).reindex (finCongr (by
    rw [AdjoinRoot.powerBasis_dim, Polynomial.natDegree_eq_of_degree_eq_some degree_P]))
theorem natCard_R : Nat.card (AdjoinRoot P) = 256 := by
  rw [Nat.card_congr basisR.equivFun.toEquiv]
  simp [Nat.card_eq_fintype_card, ZMod.card]
instance : Finite (AdjoinRoot P) := Finite.of_equiv _ basisR.equivFun.toEquiv.symm
theorem toR_bij : Function.Bijective (fun a : Fin 256 => toR a.val) := by
  apply Function.Injective.bijective_of_nat_card_le
  · intro a b h; exact Fin.ext (toR_inj a.val b.val a.isLt b.isLt h)
  · rw [natCard_R]; simp
theorem toR_surj (x : AdjoinRoot P) : ∃ a < 256, toR a = x := by
  obtain ⟨a, ha⟩ := toR_bij.2 x
  exact ⟨a.val, a.isLt, ha⟩
instance : NoZeroDivisors (AdjoinRoot P) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    obtain ⟨a, ha, rfl⟩ := toR_surj x
    obtain ⟨b, hb, rfl⟩ := toR_surj y
    rw [← toR_mulRef a b hb] at h
    obtain ⟨hlt, hz⟩ := GfMirror.mulRef_byte_domain a ha b hb
    rcases hz (toR_eq_zero _ hlt h) with rfl | rfl
    · exact Or.inl toR_zero
    · exact Or.inr toR_zero
theorem toR_one : toR 1 = 1 := by
  have e1 : toPoly 1 = 1 + X * toPoly 0 := toPoly_odd 0
  simp [toR, e1, toPoly_zero]
instance : Nontrivial (AdjoinRoot P) := by
  refine nontrivial_of_ne (1 : AdjoinRoot P) 0 ?_
  intro h
  rw [← toR_one, ← toR_zero] at h
  exact absurd (toR_inj 1 0 (by norm_num) (by norm_num) h) (by norm_num)
theorem P_irreducible : Irreducible P := by
  have : IsDomain (AdjoinRoot P) := NoZeroDivisors.to_isDomain _
  have hprime : (Ideal.span {P}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp this
  exact ((Ideal.span_singleton_prime P_ne_zero).mp hprime).irreducible
instance : Fact (Irreducible P) := ⟨P_irreducible⟩
/-- `AdjoinRoot P` is a field with 256 elements, so it is `GaloisField 2 8` up to isomorphism. -/
noncomputable def toGF : AdjoinRoot P ≃ₐ[ZMod 2] GaloisField 2 8 :=
  GaloisField.algEquivGaloisField 2 8 (by rw [natCard_R]; norm_num)
/-- **The byte-to-field map**: bit `i` of the byte is the coefficient of `x^i`, read in
`GF(2)[x] / (x^8 + x^4 + x^3 + x + 1)`, then carried to `GaloisField 2 8`. -/
noncomputable def byteToGF (n : Nat) : GaloisField 2 8 := toGF (toR n)
theorem byteToGF_bij : Function.Bijective (fun a : Fin 256 => byteToGF a.val) := by
  have e : (fun a : Fin 256 => byteToGF a.val) = (⇑toGF) ∘ (fun a : Fin 256 => toR a.val) := by
    funext a; simp only [Function.comp_apply, byteToGF]
  rw [e]
  exact toGF.bijective.comp toR_bij
end GfField
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
namespace gamgee
open Gamgee.ReedMuller in
theorem index_cons {m : Nat} (t : ZMod 2) (z : Fin m → ZMod 2) :
    index (Fin.cons t z : Fin (m + 1) → ZMod 2) = t.val + 2 * index z := by
  simp only [index, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro i _; ring
open Gamgee.ReedMuller in
theorem index_lt {m : Nat} (z : Fin m → ZMod 2) : index z < 2 ^ m := by
  induction m with
  | zero => simp [index]
  | succ m ih =>
    have e : z = Fin.cons (z 0) (Fin.tail z) := (Fin.cons_self_tail z).symm
    rw [e, index_cons]
    have := ih (Fin.tail z)
    have : (z 0).val < 2 := (z 0).isLt
    rw [pow_succ]; omega
end gamgee
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee
/-- Bit `q` of `n`. -/
def bitN (n q : Nat) : Nat := (n >>> q) % 2
theorem bitN_lt (n q : Nat) : bitN n q < 2 := Nat.mod_lt _ (by norm_num)
end gamgee
namespace gamgee.gamgee128.reed_muller
open Gamgee.ReedMuller
/-- Bit `g` of a codeword vector, words little-endian. -/
def cdwBit (cdw : Array U64 120#usize) (g : Nat) : Nat := bitN (cdw.val[g / 64]!).val (g % 64)
/-- The received word of block `blk`: copy `c`, point `x` is bit `128 (2 blk + c) + (index x xor 7)`
of the codeword vector. -/
def yOf (cdw : Array U64 120#usize) (blk : Nat) : Pos 7 2 → ZMod 2 :=
  fun p => (cdwBit cdw (128 * (2 * blk + p.1.val) + (index p.2 ^^^ 7)) : ZMod 2)
end gamgee.gamgee128.reed_muller
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee128.reed_muller
open Gamgee.ReedMuller
end gamgee.gamgee128.reed_muller
namespace gamgee
open Gamgee.ReedMuller
theorem bitN_index : ∀ {m : Nat} (x : Fin m → ZMod 2) (i : Fin m), bitN (index x) i = (x i).val := by
  intro m
  induction m with
  | zero => intro x i; exact i.elim0
  | succ m ih =>
    intro x i
    have e : index x = (x 0).val + 2 * index (Fin.tail x) := by
      conv_lhs => rw [← Fin.cons_self_tail x]
      exact index_cons _ _
    have h0 := ZMod.val_lt (x 0)
    rw [e]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [bitN, Fin.val_zero, Nat.shiftRight_zero]; omega
    · simp only [Fin.val_succ, bitN]
      rw [Nat.shiftRight_succ_inside, show ((x 0).val + 2 * index (Fin.tail x)) / 2 = index (Fin.tail x)
        by omega]
      exact ih (Fin.tail x) i
/-- The message bits as the code's linear part (bits 0 to 6) and constant (bit 7). -/
def uOf (m : Nat) : Fin 7 → ZMod 2 := fun i => (bitN m i : ZMod 2)
def bOf (m : Nat) : ZMod 2 := (bitN m 7 : ZMod 2)
end gamgee
namespace gamgee.gamgee128.reed_muller
open Gamgee.ReedMuller
end gamgee.gamgee128.reed_muller
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee192.reed_muller
open Gamgee.ReedMuller
/-- Bit `g` of a codeword vector, words little-endian. -/
def cdwBit (cdw : Array U64 240#usize) (g : Nat) : Nat := bitN (cdw.val[g / 64]!).val (g % 64)
/-- The received word of block `blk`: copy `c`, point `x` is bit `128 (3 blk + c) + (index x xor 7)`
of the codeword vector. -/
def yOf (cdw : Array U64 240#usize) (blk : Nat) : Pos 7 3 → ZMod 2 :=
  fun p => (cdwBit cdw (128 * (3 * blk + p.1.val) + (index p.2 ^^^ 7)) : ZMod 2)
end gamgee.gamgee192.reed_muller
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee256.reed_muller
open Gamgee.ReedMuller
/-- Bit `g` of a codeword vector, words little-endian. -/
def cdwBit (cdw : Array U64 336#usize) (g : Nat) : Nat := bitN (cdw.val[g / 64]!).val (g % 64)
/-- The received word of block `blk`: copy `c`, point `x` is bit `128 (3 blk + c) + (index x xor 7)`
of the codeword vector. -/
def yOf (cdw : Array U64 336#usize) (blk : Nat) : Pos 7 3 → ZMod 2 :=
  fun p => (cdwBit cdw (128 * (3 * blk + p.1.val) + (index p.2 ^^^ 7)) : ZMod 2)
end gamgee.gamgee256.reed_muller
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
namespace gamgee
open Gamgee.ReedMuller GfField
/-- A byte's RM(1, 7) message: bits 0 to 6 and bit 7. -/
def msgOf (m : Nat) : (Fin 7 → ZMod 2) × ZMod 2 := (uOf m, bOf m)
/-- The byte of an RM(1, 7) message. -/
def byteOf (p : (Fin 7 → ZMod 2) × ZMod 2) : Nat := index p.1 + 128 * p.2.val
theorem byteOf_lt (p : (Fin 7 → ZMod 2) × ZMod 2) : byteOf p < 256 := by
  have h1 : index p.1 < 128 := by have := index_lt p.1; simpa using this
  have h2 := ZMod.val_lt p.2
  unfold byteOf; omega
theorem bitN_byteOf (u : Fin 7 → ZMod 2) (c : ZMod 2) (i : Fin 7) :
    bitN (index u + 128 * c.val) i = (u i).val := by
  have h1 : index u < 128 := by have := index_lt u; simpa using this
  have h2 := ZMod.val_lt c
  rw [← bitN_index u i]
  simp only [bitN, Nat.shiftRight_eq_div_pow]
  fin_cases i <;> simp <;> omega
theorem bitN_byteOf_seven (u : Fin 7 → ZMod 2) (c : ZMod 2) :
    bitN (index u + 128 * c.val) 7 = c.val := by
  have h1 : index u < 128 := by have := index_lt u; simpa using this
  have h2 := ZMod.val_lt c
  simp only [bitN, Nat.shiftRight_eq_div_pow]
  norm_num
  omega
theorem msgOf_byteOf (p : (Fin 7 → ZMod 2) × ZMod 2) : msgOf (byteOf p) = p := by
  obtain ⟨u, c⟩ := p
  simp only [msgOf, byteOf, uOf, bOf, Prod.mk.injEq]
  refine ⟨funext fun i => ?_, ?_⟩
  · show (bitN (index u + 128 * c.val) i : ZMod 2) = u i
    rw [bitN_byteOf, ZMod.natCast_zmod_val]
  · rw [bitN_byteOf_seven, ZMod.natCast_zmod_val]
theorem byteOf_msgOf (m : Nat) (hm : m < 256) : byteOf (msgOf m) = m := by
  have hv : ∀ q, ((bitN m q : ZMod 2)).val = bitN m q := fun q =>
    ZMod.val_natCast_of_lt (bitN_lt m q)
  have hi : index (uOf m) = bitN m 0 + bitN m 1 * 2 + bitN m 2 * 4 + bitN m 3 * 8 +
      bitN m 4 * 16 + bitN m 5 * 32 + bitN m 6 * 64 := by
    rw [index, Fin.sum_univ_seven]
    simp only [uOf, hv, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num [Fin.val_ofNat]
  show index (uOf m) + 128 * (bOf m).val = m
  rw [hi, bOf, hv]
  simp only [bitN, Nat.shiftRight_eq_div_pow]
  omega
/-- Bytes and RM(1, 7) messages. -/
def msgEquiv : Fin 256 ≃ (Fin 7 → ZMod 2) × ZMod 2 where
  toFun m := msgOf m
  invFun p := ⟨byteOf p, byteOf_lt p⟩
  left_inv m := Fin.ext (byteOf_msgOf m m.2)
  right_inv p := msgOf_byteOf p
/-- Bytes and field elements (`byteToGF`). -/
noncomputable def byteEquiv : Fin 256 ≃ GaloisField 2 8 := Equiv.ofBijective _ byteToGF_bij
/-- **The concrete inner code**: symbol `byteToGF m` is encoded as `word (bits 0..6 of m) (bit 7
of m)`. -/
noncomputable def rmEquiv (mult : Nat) (h : 0 < mult) : GaloisField 2 8 ≃ code 7 mult :=
  (byteEquiv.symm.trans msgEquiv).trans
    (Equiv.ofInjective (fun ub : (Fin 7 → ZMod 2) × ZMod 2 => (word ub.1 ub.2 : Pos 7 mult → ZMod 2))
      (word_injective h))
end gamgee
namespace gamgee.gamgee128.reed_muller
open Gamgee.ReedMuller GfField
end gamgee.gamgee128.reed_muller
namespace gamgee.gamgee192.reed_muller
open Gamgee.ReedMuller GfField
end gamgee.gamgee192.reed_muller
namespace gamgee.gamgee256.reed_muller
open Gamgee.ReedMuller GfField
end gamgee.gamgee256.reed_muller
end
section
namespace GamgeeRust.Mirror
open Gamgee.Fam (KeyCand keyThr KeySt keyStep keyRun keyOut keySampL)
open Gamgee.CPA (Params KeyRows)
/-- State of `generate_random_support1`: the support array, the number `i` of accepted positions,
and the number `k` of candidates read from the stream so far. -/
structure RowSt where
  sup : ℕ → ℕ
  i : ℕ
  k : ℕ
/-- One pass of the loop body on candidate `cs k`. -/
def rowBody (n thr : ℕ) (cs : ℕ → ℕ) (st : RowSt) : RowSt :=
  { sup := Function.update st.sup st.i (cs st.k % n)
    i := if decide (cs st.k < thr) && !((List.range st.i).any fun j => st.sup j == cs st.k % n)
      then st.i + 1 else st.i
    k := st.k + 1 }
/-- `while i < w { body }`, reading candidates below index `L` only. -/
def rowLoop (n thr w L : ℕ) (cs : ℕ → ℕ) (st : RowSt) : Option RowSt :=
  if st.i < w then
    if st.k < L then rowLoop n thr w L cs (rowBody n thr cs st) else none
  else some st
termination_by L - st.k
decreasing_by simp only [rowBody]; omega
/-- The finished row: `support[0..w)`. -/
def rowOf (w : ℕ) (st : RowSt) : List ℕ := (List.range w).map st.sup
/-- `rows` calls of `generate_random_support1` on one stream, from candidate `k`. -/
def keyRowsLoop (n thr w L : ℕ) (cs : ℕ → ℕ) : ℕ → ℕ → Option (List (List ℕ) × ℕ)
  | 0, k => some ([], k)
  | r + 1, k =>
    match rowLoop n thr w L cs ⟨fun _ => 0, 0, k⟩ with
    | none => none
    | some st => (keyRowsLoop n thr w L cs r st.k).map fun x => (rowOf w st :: x.1, x.2)
/-- `sample_key_secrets`: the `a` rows of `Y`, then, when `withX`, the `a` rows of `X`, from one
stream. -/
def sampleKeySecrets (n thr w a L : ℕ) (cs : ℕ → ℕ) (withX : Bool) :
    Option (List (List ℕ) × List (List ℕ)) :=
  (keyRowsLoop n thr w L cs a 0).bind fun ys =>
    if withX then (keyRowsLoop n thr w L cs a ys.2).map fun xs => (ys.1, xs.1)
    else some (ys.1, [])
/-- Candidate `k` of a budget of `L` candidates (0 past the budget, never read). -/
def candAt {cb L : ℕ} (s : Fin L → KeyCand cb) (k : ℕ) : ℕ :=
  if h : k < L then (s ⟨k, h⟩ : ℕ) else 0
/-- Key generation's key rows `(Y, X)` from the mirror. -/
def keySampMirror (P : Params) (cb L : ℕ) (s : Fin L → KeyCand cb) :
    Option (KeyRows P × KeyRows P) :=
  (sampleKeySecrets P.n (keyThr P.n cb) P.w P.a L (candAt s) true).bind fun p =>
    keyOut P (p.1 ++ p.2, [])
section Fold
variable (P : Params) (cb R : ℕ) (l : List (KeyCand cb))
end Fold
end GamgeeRust.Mirror
end
section
namespace GamgeeRust.Mirror
open Gamgee.Fam (KeyCand keySampL leW)
open Gamgee.CPA (Params KeyRows Mat)
/-- A byte. -/
abbrev Byte := Fin 256
/-- `k` bytes. -/
abbrev Bytes (k : ℕ) := Fin k → Byte
/-- The hash functions behind the Rust `Hasher` trait. -/
structure Hasher where
  /-- SHAKE256: byte `j` of the output stream on an input. -/
  shake256 : List Byte → ℕ → Byte
  /-- SHA3-256. -/
  sha3_256 : List Byte → Bytes 32
  /-- SHA3-512. -/
  sha3_512 : List Byte → Bytes 64
variable (H : Hasher)
/-- Bytes `off .. off + k` of a stream. -/
def window (s : ℕ → Byte) (off k : ℕ) : Bytes k := fun i => s (off + i)
/-- `xof_init_dom_sep(seed, d)`: SHAKE256 of `seed ‖ d`. -/
def xofDom (seed : List Byte) (d : Byte) : ℕ → Byte := H.shake256 (seed ++ [d])
/-- `xof_init(seed)`: SHAKE256 of `seed`. -/
def xof (seed : List Byte) : ℕ → Byte := H.shake256 seed
/-- `(seed_pke, sigma)`: the first `32 + k` bytes of `XOF_dom(seed_kem, k)`, read as the Rust
`decaps` reads them (32 bytes, then `k` bytes). -/
def h1 (k : Byte) (seedKem : Bytes 32) : Bytes 32 × Bytes k :=
  (window (xofDom H (List.ofFn seedKem) k) 0 32, window (xofDom H (List.ofFn seedKem) k) 32 k)
/-- `hash_i`: `(seed_dk, seed_ek)`, the first and second halves of `SHA3-512(seed_pke ‖ 0x02)`. -/
def hI (seedPke : Bytes 32) : Bytes 32 × Bytes 32 :=
  (fun i => H.sha3_512 (List.ofFn seedPke ++ [2]) ⟨i, by omega⟩,
   fun i => H.sha3_512 (List.ofFn seedPke ++ [2]) ⟨32 + i, by omega⟩)
/-- Candidate `k` of a stream: bytes `3k, 3k+1, 3k+2` as a little-endian word. -/
def keyCandAt (s : ℕ → Byte) (k : ℕ) : KeyCand 3 := leW 3 fun l => s (3 * k + l)
/-- The first `L` key-sampler candidates of `XOF(seed_dk)`. -/
def h3 (L : ℕ) (seedDk : Bytes 32) : Fin L → KeyCand 3 :=
  fun i => keyCandAt (xof H (List.ofFn seedDk)) i
/-- `i` as 4 little-endian bytes (`(i as u32).to_le_bytes()`). -/
def le32 (i : ℕ) : List Byte :=
  [⟨i % 256, Nat.mod_lt _ (by norm_num)⟩, ⟨i / 256 % 256, Nat.mod_lt _ (by norm_num)⟩,
   ⟨i / 65536 % 256, Nat.mod_lt _ (by norm_num)⟩, ⟨i / 16777216 % 256, Nat.mod_lt _ (by norm_num)⟩]
/-- `expand_row`: row `i` of `M`, the first `n` bits of `SHAKE256(seed_ek ‖ LE32(i) ‖ 0x04)`. -/
def expandRow (n : ℕ) (seedEk : Bytes 32) (i : ℕ) : Fin n → ZMod 2 :=
  fun j => if Nat.testBit (H.shake256 (List.ofFn seedEk ++ le32 i ++ [4]) ((j : ℕ) / 8) : ℕ)
    ((j : ℕ) % 8) then 1 else 0
/-- The matrix `M` whose row `i` is `expand_row(seed_ek, i)`. -/
def expandMat (n : ℕ) (seedEk : Bytes 32) : Mat n := fun i j => expandRow H n seedEk i j
/-- KEM key generation down to the key secrets: `seed_pke` from the KEM stream,
`(seed_dk, seed_ek) = I(seed_pke)`, then `Y` and `X` by `sample_key_secrets` from the first `L`
candidates of `XOF(seed_dk)`. Returns `(seed_ek, (X, Y))`, or `none` when the candidates run
out. -/
def keyGenSecrets (P : Params) (k : Byte) (L : ℕ) (seedKem : Bytes 32) :
    Option (Bytes 32 × (KeyRows P × KeyRows P)) :=
  (keySampMirror P 3 L (h3 H L (hI H (window (xofDom H (List.ofFn seedKem) k) 0 32)).1)).map
    fun yx => ((hI H (window (xofDom H (List.ofFn seedKem) k) 0 32)).2, (yx.2, yx.1))
end GamgeeRust.Mirror
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedVariables false
namespace GamgeeRust.EndToEnd
open gamgee Matrix
open GamgeeRust.Mirror (Bytes h1 hI h3 expandRow expandMat)
open Gamgee.CPA (P128 Pos128 Msg128 code128 KeyRows Vec Mat rowsV layout128)
open Gamgee.Fam (KeyCands keySampL)
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM)
/-- A Rust byte as a byte (`u.val < 256`, so the `% 256` changes nothing). -/
def byteOfU8 (u : U8) : Mirror.Byte := ⟨u.val % 256, Nat.mod_lt _ (by norm_num)⟩
/-- The first `n` bytes of a Rust byte array. -/
def bytesOfArr {k : Usize} (n : ℕ) (a : Std.Array U8 k) : Bytes n := fun i => byteOfU8 (a.val[i.val]!)
/-- The concatenation of a list of Rust byte strings (the input of a `Hasher` call). -/
def flat (inp : Slice (Slice U8)) : List Mirror.Byte := inp.val.flatMap fun s => s.val.map byteOfU8
/-- A byte from its 8 bits, bit `t` being `f t` (`% 256` changes nothing). -/
noncomputable def bitsToByte (f : ℕ → ZMod 2) : Mirror.Byte :=
  ⟨(∑ t ∈ Finset.range 8, (f t).val * 2 ^ t) % 256, Nat.mod_lt _ (by norm_num)⟩
/-- `k` bytes as a `8k`-bit word of the Lean scheme (`Sd`, `Salt`): bit `j` is bit `j mod 8` of
byte `j / 8`. -/
def wordOf {k : ℕ} (b : Bytes k) : Gamgee.FO.Word (8 * k) :=
  fun j => Nat.testBit (b ⟨j.val / 8, by have := j.2; omega⟩).val (j.val % 8)
/-- The inverse of `wordOf`. -/
noncomputable def bytesOfWord {k : ℕ} (w : Gamgee.FO.Word (8 * k)) : Bytes k :=
  fun i => bitsToByte fun t => if h : 8 * i.val + t < 8 * k then (if w ⟨_, h⟩ then 1 else 0) else 0
/-- Bit `pos` of a byte string (`0` past its end). -/
def bitAt {L : ℕ} (b : Bytes L) (pos : ℕ) : ZMod 2 :=
  if h : pos / 8 < L then (if Nat.testBit (b ⟨pos / 8, h⟩).val (pos % 8) then 1 else 0) else 0
/-- The `n` bits starting at byte `off` of a byte string. -/
def vecOfBytesAt {L : ℕ} (b : Bytes L) (off n : ℕ) : Vec n := fun j => bitAt b (8 * off + j.val)
/-- Byte `i` of the encoding of an `n`-bit row. -/
noncomputable def vecByte {n : ℕ} (v : Vec n) (i : ℕ) : Mirror.Byte :=
  bitsToByte fun t => if h : 8 * i + t < n then v ⟨8 * i + t, h⟩ else 0
/-- Messages: byte `i` is the symbol `byteToGF m[i]` (the map the Reed-Solomon proofs use). -/
noncomputable def msgOf (m : Bytes 16) : Gamgee.CCA.Msg := fun i => GfField.byteToGF (m i).val
/-- The inverse of `msgOf`. -/
noncomputable def msgBytes (m : Gamgee.CCA.Msg) : Bytes 16 := fun i => byteEquiv.symm (m i)
/-- **Codeword positions in the Rust bit order**: position `(k, (c, x))` of `Pos128` (block `k`,
copy `c`, point `x` of RM(1, 7)) is bit `256 k + 128 c + index x` of the codeword vector, the bit
the Rust layout `cell` places at the Lean layout's grid cell. -/
def posIdx (q : Pos128) : ℕ := 256 * q.1.val + Gamgee.DFR.bitIdx q.2
/-- Bit `p` of the transmitted part `V`, read off the Lean `V : Pos128 → ZMod 2` (exactly one
position has index `p` when `p < 7680`). -/
noncomputable def vBit (V : Pos128 → ZMod 2) (p : ℕ) : ZMod 2 :=
  ∑ q : Pos128, if posIdx q = p then V q else 0
/-- **The KEM ciphertext bytes** (278,896): `U_0 ‖ ... ‖ U_89` (3,088 bytes each), `V` (960
bytes, bit `p` at position `p`), the salt (16 bytes). -/
noncomputable def ctBytes (c : Ciphertext Gamgee.CCA.CT Gamgee.CCA.Salt) : Bytes 278896 := fun i =>
  if h1 : i.val < 277920 then
    vecByte (c.pke.1 ⟨i.val / 3088, by show i.val / 3088 < 90; omega⟩) (i.val % 3088)
  else if h2 : i.val < 278880 then
    bitsToByte fun t => vBit c.pke.2 (8 * (i.val - 277920) + t)
  else bytesOfWord (k := 16) c.salt ⟨i.val - 278880, by have := i.2; omega⟩
/-- **Parsing 278,896 bytes as a KEM ciphertext.** Every byte string of this length parses; no
padding bits exist. -/
def ctOf (b : Bytes 278896) : Ciphertext Gamgee.CCA.CT Gamgee.CCA.Salt :=
  ⟨(fun j => vecOfBytesAt b (3088 * j.val) P128.n, fun q => bitAt b (8 * 277920 + posIdx q)),
    wordOf (k := 16) fun i => b ⟨278880 + i.val, by have := i.2; omega⟩⟩
/-- **The encapsulation-key bytes** (265,600) of the specified public key `(seed_ek, S)`:
`seed_ek ‖ S_0 ‖ ... ‖ S_85`, 3,088 bytes per row. -/
noncomputable def ekBytes (pk : Gamgee.CCA.PKs) : Bytes 265600 := fun i =>
  if h : i.val < 32 then bytesOfWord (k := 32) pk.1 ⟨i.val, h⟩
  else vecByte (pk.2 ⟨(i.val - 32) / 3088, by show (i.val - 32) / 3088 < 86; have := i.2; omega⟩)
    ((i.val - 32) % 3088)
/-- **The hash boundary**: the trusted behaviour of the untranslated sponge `hh`. `stream x` and
`pos x` are the model of a SHAKE256 reader handle `x`: the stream it reads and how many bytes it
has handed out. -/
structure HashBoundary {Hs X : Type} (hh : hash.Hasher Hs X) (H : GamgeeRust.Mirror.Hasher) where
  /-- The output stream a reader handle reads from. -/
  stream : X → ℕ → Mirror.Byte
  /-- The number of bytes a reader handle has handed out. -/
  pos : X → ℕ
  /-- **SHAKE256 start.** Hashing a list of byte strings returns a handle on the SHAKE256 stream
  of their concatenation, positioned at its first byte. Never fails. -/
  shake256_spec : ∀ inp : Slice (Slice U8),
    hh.shake256 inp ⦃ x => pos x = 0 ∧ stream x = H.shake256 (flat inp) ⦄
  /-- **SHAKE256 read.** Reading `s.length` bytes returns the next `s.length` bytes of the
  handle's stream and advances it by that many; the stream itself does not change. Never fails. -/
  read_spec : ∀ (x : X) (s : Slice U8), hh.read x s ⦃ x' s' =>
    stream x' = stream x ∧ pos x' = pos x + s.length ∧ s'.length = s.length ∧
      ∀ t < s.length, byteOfU8 (s'.val[t]!) = stream x (pos x + t) ⦄
  /-- **SHA3-256.** Returns the SHA3-256 digest of the concatenation. Never fails. -/
  sha3_256_spec : ∀ inp : Slice (Slice U8),
    hh.sha3_256 inp ⦃ d => ∀ i : Fin 32, byteOfU8 (d.val[i.val]!) = H.sha3_256 (flat inp) i ⦄
  /-- **SHA3-512.** Returns the SHA3-512 digest of the concatenation. Never fails. -/
  sha3_512_spec : ∀ inp : Slice (Slice U8),
    hh.sha3_512 inp ⦃ d => ∀ i : Fin 64, byteOfU8 (d.val[i.val]!) = H.sha3_512 (flat inp) i ⦄
variable (H : GamgeeRust.Mirror.Hasher)
/-- `h1`: `(seed_pke, sigma)`, bytes `0..32` and `32..48` of `SHAKE256(seed_kem ‖ 0x10)`. -/
noncomputable def h1S (s : Gamgee.CCA.Sd) : Gamgee.CCA.Sd × Gamgee.CCA.Salt :=
  (wordOf (h1 H 16 (bytesOfWord (k := 32) s)).1, wordOf (k := 16) (h1 H 16 (bytesOfWord (k := 32) s)).2)
/-- `I`: `(seed_dk, seed_ek)`, the halves of `SHA3-512(seed_pke ‖ 0x02)`. -/
noncomputable def hIS (s : Gamgee.CCA.Sd) : Gamgee.CCA.Sd × Gamgee.CCA.Sd :=
  (wordOf (hI H (bytesOfWord (k := 32) s)).1, wordOf (hI H (bytesOfWord (k := 32) s)).2)
/-- The first `L` key-sampler candidates of `SHAKE256(seed_dk)`, 3-byte little-endian words. -/
noncomputable def h3S (L : ℕ) (s : Gamgee.CCA.Sd) : KeyCands 3 L := h3 H L (bytesOfWord (k := 32) s)
/-- `RowXOF`: the matrix `M` whose row `i` is the first `n` bits of
`SHAKE256(seed_ek ‖ LE32(i) ‖ 0x04)`. -/
noncomputable def rowXof (s : Gamgee.CCA.Sd) : Mat 24704 := expandMat H 24704 (bytesOfWord (k := 32) s)
/-- `H(ek) = SHA3-256(ek ‖ 0x01)` on the encoding of the specified public key. -/
noncomputable def hekS (pk : Gamgee.CCA.PKs) : Gamgee.CCA.Sd :=
  wordOf (k := 32) (H.sha3_256 (List.ofFn (ekBytes pk) ++ [1]))
/-- **The theta stream with the `gamgee128` label**: the first 190,080 bytes of
`SHAKE256(theta ‖ 0x06)`. -/
noncomputable def xofBytesS (θ : Gamgee.CCA.Sd) : Gamgee.CCA.EncBytes :=
  fun i => H.shake256 (List.ofFn (bytesOfWord (k := 32) θ) ++ [6]) i.val
/-- `G(h_ek, m, salt) = SHA3-512(h_ek ‖ m ‖ salt ‖ 0x00)`, split as `K ‖ theta`. -/
noncomputable def GS (q : JointInput Gamgee.CCA.Sd Gamgee.CCA.Msg Gamgee.CCA.Salt) :
    JointReply Gamgee.CCA.Sd Gamgee.CCA.Sd :=
  let d := H.sha3_512 (List.ofFn (bytesOfWord (k := 32) q.keyPrefix) ++ List.ofFn (msgBytes q.message)
    ++ List.ofFn (bytesOfWord (k := 16) q.salt) ++ [0])
  ⟨wordOf (k := 32) fun i => d ⟨i.val, by omega⟩, wordOf (k := 32) fun i => d ⟨32 + i.val, by omega⟩⟩
/-- `J(h_ek, sigma, c) = SHA3-256(h_ek ‖ sigma ‖ c ‖ 0x03)`, `c` the full KEM ciphertext bytes. -/
noncomputable def JS (q : RejectionInput Gamgee.CCA.Sd Gamgee.CCA.Salt Gamgee.CCA.CT Gamgee.CCA.Salt) :
    Gamgee.CCA.Sd :=
  wordOf (k := 32) (H.sha3_256 (List.ofFn (bytesOfWord (k := 32) q.keyPrefix)
    ++ List.ofFn (bytesOfWord (k := 16) q.secret) ++ List.ofFn (ctBytes q.ciphertext) ++ [3]))
/-- The published-matrix public key `(seed_ek, M, S)` read from encapsulation-key bytes, with
`M = RowXOF(seed_ek)`. Every byte string of length 265,600 is a valid key. -/
noncomputable def pkOfEk (ek : Bytes 265600) : Gamgee.CCA.PK :=
  (wordOf (k := 32) (fun i => ek ⟨i.val, by omega⟩), rowXof H (wordOf (k := 32) (fun i => ek ⟨i.val, by omega⟩)),
    fun r => vecOfBytesAt ek (32 + 3088 * r.val) P128.n)
/-- **The key-chain event**: on the seed `seed_kem`, the first `L` candidates of
`SHAKE256(seed_dk)` suffice for the `2a = 172` key rows, i.e. the sampler of the Lean chain
`realXofS` does not fall back to `keyFallback`. The Rust has no budget: it reads candidates until
the rows are full. On this event it reads only the first `L`. -/
def KeyBudget (L : ℕ) (seed : Bytes 32) : Prop :=
  (keySampL P128 3 L (Gamgee.Fam.keyChain 3 L (h1S H) (hIS H) (h3S H L) (wordOf seed)).2.2).isSome
/-- The key material `((seed_ek, (X, Y)), sigma)` of the Lean key chain on `seed_kem`. -/
noncomputable def keyMat (L : ℕ) (seed : Bytes 32) : Gamgee.CCA.KeyMat :=
  Gamgee.CCA.realXofS 3 L (h1S H) (hIS H) (h3S H L) (wordOf seed)
/-- The key pair `((seed_ek, M, S), Y)` of key material, `M = RowXOF(seed_ek)`, `S = X + Y M`. -/
noncomputable def keyPair (x : Gamgee.CCA.KeyMat) : Gamgee.CCA.PK × Gamgee.CCA.SK :=
  Gamgee.FO.kgsMS ((x.1.1, x.1.2), rowXof H x.1.1)
/-- The specified public key `(seed_ek, S)` of key material. -/
noncomputable def pkSpec (x : Gamgee.CCA.KeyMat) : Gamgee.CCA.PKs :=
  ((keyPair H x).1.1, (keyPair H x).1.2.2)
/-- The point relabelling of the Rust inner code: index bits 0 to 2 flipped. -/
def flip7 : Fin 7 → ZMod 2 := fun i => if i.val < 3 then 1 else 0
/-- **The concrete inner code of the end-to-end statement.** The Rust writes the RM(1, 7) codeword
of byte `m`, point `x` of copy `c`, at bit `128 c + (index x xor 7)` of its block (`yOf`), while the
Lean layout puts position `(c, x)` at grid cell `bitIdx (c, x) = 128 c + index x`. Read in the Lean
layout, the Rust inner code is therefore `rmEquiv` composed with the point relabelling
`x ↦ x + flip7`: `e s (c, x) = rmEquiv s (c, x + flip7)`. Lean proves that such an `e`
exists. -/
def E128Spec (e : Gamgee.Concrete.GF256 ≃ Gamgee.ReedMuller.code 7 Gamgee.DFR.gamgee128.mult) : Prop :=
  ∀ (s : Gamgee.Concrete.GF256) (q : Gamgee.ReedMuller.Pos 7 2),
    (e s).1 q = (rmEquiv 2 (by norm_num) s).1 (q.1, q.2 + flip7)
/-- The Reed-Solomon generator of the Rust tables: `alpha = 0x03`. -/
noncomputable def α128 : Gamgee.Concrete.GF256 := GfField.byteToGF 3
/-- **The Lean KEM at the hash functions**: `gamgeeKEM` with `alpha = 0x03`, inner code `e`, the
labelled theta stream and `H(ek)`. -/
noncomputable def kem128 (e : Gamgee.Concrete.GF256 ≃ Gamgee.ReedMuller.code 7 Gamgee.DFR.gamgee128.mult) :=
  Gamgee.CCA.gamgeeKEM α128 e (xofBytesS H) (hekS H)
/-- **The deterministic core of the salted KEM's encapsulation**: with the coins `m` and `salt`
fixed, `(K, theta) = G(prefix, m, salt)` and the ciphertext `(Enc(pk, m; theta), salt)`. -/
def encapsCore {PK SK M R CT JP Salt RP Sigma K : Type} (S : JointKEM PK SK M R CT JP Salt RP Sigma K)
    (G : JointInput JP M Salt → JointReply K R) (pk : PK) (m : M) (salt : Salt) :
    Ciphertext CT Salt × K :=
  let reply := G (S.toScheme.jointInput pk m salt)
  (⟨S.toScheme.pke.encDet pk m reply.coins, salt⟩, reply.key)
variable {H}
/-- **Key generation.** On the key-chain event, `keygen(seed_kem)` returns `ek`, the encoding of
the public key `(seed_ek, X + Y M)` of the Lean key chain `realXofS` on `seed_kem`, and
`dk = seed_kem`. -/
def keygen_stmt : Prop :=
  ∀ {Hs X : Type} (hh : hash.Hasher Hs X) (H : GamgeeRust.Mirror.Hasher) (hb : HashBoundary hh H)
    (L : ℕ) (seed : Std.Array U8 32#usize),
    KeyBudget H L (bytesOfArr 32 seed) →
    gamgee128.kem.keygen hh seed ⦃ r =>
      bytesOfArr 265600 r.1 = ekBytes (pkSpec H (keyMat H L (bytesOfArr 32 seed))) ∧ r.2 = seed ⦄
/-- **Encapsulation.** `encaps_derand(ek, m, salt)` returns the shared key and the ciphertext
bytes of the Lean KEM's encapsulation with coins `m`, `salt`, at the public key read from `ek`,
with `G` the hash `G` and the theta stream `SHAKE256(theta ‖ 0x06)`. -/
def encaps_stmt : Prop :=
  ∀ {Hs X : Type} (hh : hash.Hasher Hs X) (H : GamgeeRust.Mirror.Hasher) (hb : HashBoundary hh H)
    (e : Gamgee.Concrete.GF256 ≃ Gamgee.ReedMuller.code 7 Gamgee.DFR.gamgee128.mult), E128Spec e →
    ∀ (ek : Std.Array U8 265600#usize) (m salt : Std.Array U8 16#usize),
    gamgee128.kem.encaps_derand hh ek m salt ⦃ r =>
      bytesOfArr 32 r.1 = bytesOfWord (k := 32)
        (encapsCore (kem128 H e) (GS H) (pkOfEk H (bytesOfArr 265600 ek)) (msgOf (bytesOfArr 16 m))
          (wordOf (k := 16) (bytesOfArr 16 salt))).2 ∧
      bytesOfArr 278896 r.2 = ctBytes
        (encapsCore (kem128 H e) (GS H) (pkOfEk H (bytesOfArr 265600 ek)) (msgOf (bytesOfArr 16 m))
          (wordOf (k := 16) (bytesOfArr 16 salt))).1 ⦄
/-- **Decapsulation.** On the key-chain event for `dk = seed_kem`, `decaps(dk, c)` returns the
Lean KEM's implicit-rejection decapsulation of the parsed ciphertext, with the key pair and
`sigma` of the Lean key chain on `seed_kem`, `G` and `J` the hashes. Every 278,896-byte string is
a ciphertext; when the re-encryption differs, the result is `J(H(ek), sigma, c)`. -/
def decaps_stmt : Prop :=
  ∀ {Hs X : Type} (hh : hash.Hasher Hs X) (H : GamgeeRust.Mirror.Hasher) (hb : HashBoundary hh H)
    (e : Gamgee.Concrete.GF256 ≃ Gamgee.ReedMuller.code 7 Gamgee.DFR.gamgee128.mult), E128Spec e →
    ∀ (L : ℕ) (dk : Std.Array U8 32#usize) (c : Std.Array U8 278896#usize),
    KeyBudget H L (bytesOfArr 32 dk) →
    gamgee128.kem.decaps hh dk c ⦃ k =>
      bytesOfArr 32 k = bytesOfWord (k := 32)
        ((kem128 H e).decaps (GS H) (JS H) (keyPair H (keyMat H L (bytesOfArr 32 dk))).1
          (keyPair H (keyMat H L (bytesOfArr 32 dk))).2 (keyMat H L (bytesOfArr 32 dk)).2
          (ctOf (bytesOfArr 278896 c))) ⦄
section Budget
open Gamgee.Fam (keyChain keyFail prgAdv KeyMatOf)
open Gamgee.CPA (Params pr)
open Gamgee.HQCRelation (unif)
/-- The fixed test against `h3`: the first `L` candidates do not fill the rows. -/
noncomputable def missD3 (P : Params) (cb L : ℕ) : KeyCands cb L → PMF Bool :=
  fun c => PMF.pure (keySampL P cb L c).isNone
/-- The same test against `hI`: the candidates `h3 seed_dk` do not fill the rows. -/
noncomputable def missDI (P : Params) (cb L : ℕ) {Sd : Type} (h3 : Sd → KeyCands cb L) :
    Sd × Sd → PMF Bool :=
  fun q => missD3 P cb L (h3 q.1)
/-- The same test against `h1`: the candidates `h3 (hI seed_pke).1` do not fill the rows. -/
noncomputable def missD1 (P : Params) (cb L : ℕ) {Sd Salt : Type} (hI : Sd → Sd × Sd)
    (h3 : Sd → KeyCands cb L) : Sd × Salt → PMF Bool :=
  fun p => missDI P cb L h3 (hI p.1)
/-- **The budget-miss term**: the PRG advantages of `h1`, `hI` and `h3` against the fixed test
"the first `L` candidates do not fill the rows", plus `keyFail`. -/
noncomputable def budgetMissTerm (P : Params) (cb L : ℕ) {Sd Salt : Type} [Fintype Sd] [Nonempty Sd]
    [Fintype Salt] [Nonempty Salt] (h1 : Sd → Sd × Salt) (hI : Sd → Sd × Sd) (h3 : Sd → KeyCands cb L) :
    ℝ :=
  prgAdv h1 (missD1 P cb L hI h3) + prgAdv hI (missDI P cb L h3) + prgAdv h3 (missD3 P cb L)
    + keyFail P cb L
/-- **The budget-miss probability**: a uniform seed misses the key-chain event under the real
hashes with probability at most `budgetMissTerm`. -/
def budgetMissProb_stmt : Prop :=
  ∀ (P : Params) (cb L : ℕ) (Sd Salt : Type) [Fintype Sd] [Nonempty Sd] [Fintype Salt] [Nonempty Salt]
    (h1 : Sd → Sd × Salt) (hI : Sd → Sd × Sd) (h3 : Sd → KeyCands cb L),
    pr ((unif Sd).bind fun s => PMF.pure (keySampL P cb L (keyChain cb L h1 hI h3 s).2.2).isNone) ≤
      budgetMissTerm P cb L h1 hI h3
end Budget
end GamgeeRust.EndToEnd
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedVariables false
namespace GamgeeRust.EndToEnd.G192
open gamgee Matrix
open GamgeeRust.Mirror (Bytes h1 hI h3 expandRow expandMat)
open Gamgee.CPA (KeyRows Vec Mat rowsV)
open Gamgee.Fam (spec192 KeyCands keySampL)
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM)
/-- Messages (`24` bytes): byte `i` is the symbol `byteToGF m[i]`. -/
noncomputable def msgOf (m : Bytes 24) : spec192.Msg := fun i => GfField.byteToGF (m i).val
/-- The inverse of `msgOf`. -/
noncomputable def msgBytes (m : spec192.Msg) : Bytes 24 := fun i => byteEquiv.symm (m i)
/-- **Codeword positions in the Rust bit order**: position `(k, (c, x))` of `spec192.Pos` (block
`k`, copy `c`, point `x` of RM(1, 7)) is bit `384 k + 128 c + index x` of the codeword vector
(`bitIdx3`), the bit the Rust layout `cell` places at the Lean layout's
grid cell. -/
def posIdx (q : spec192.Pos) : ℕ := 384 * q.1.val + Gamgee.DFR.bitIdx3 q.2
/-- Bit `p` of the transmitted part `V`, read off the Lean `V : spec192.Pos → ZMod 2` (exactly one
position has index `p` when `p < 15360`). -/
noncomputable def vBit (V : spec192.Pos → ZMod 2) (p : ℕ) : ZMod 2 :=
  ∑ q : spec192.Pos, if posIdx q = p then V q else 0
/-- **The KEM ciphertext bytes** (739224): `U_0 ‖ ... ‖ U_119` (6144 bytes each), `V` (1920
bytes, bit `p` at position `p`), the salt (24 bytes). -/
noncomputable def ctBytes (c : Ciphertext spec192.CT spec192.Salt) : Bytes 739224 := fun i =>
  if h1 : i.val < 737280 then
    vecByte (c.pke.1 ⟨i.val / 6144, by show i.val / 6144 < 120; omega⟩) (i.val % 6144)
  else if h2 : i.val < 739200 then
    bitsToByte fun t => vBit c.pke.2 (8 * (i.val - 737280) + t)
  else bytesOfWord (k := 24) c.salt ⟨i.val - 739200, by have := i.2; omega⟩
/-- **Parsing 739224 bytes as a KEM ciphertext.** Every byte string of this length parses; no
padding bits exist. -/
noncomputable def ctOf (b : Bytes 739224) : Ciphertext spec192.CT spec192.Salt :=
  ⟨(fun j => vecOfBytesAt b (6144 * j.val) spec192.P.n, fun q => bitAt b (8 * 737280 + posIdx q)),
    wordOf (k := 24) fun i => b ⟨739200 + i.val, by have := i.2; omega⟩⟩
/-- **The encapsulation-key bytes** (786464) of the specified public key `(seed_ek, S)`:
`seed_ek ‖ S_0 ‖ ... ‖ S_127`, 6144 bytes per row. -/
noncomputable def ekBytes (pk : spec192.PKs) : Bytes 786464 := fun i =>
  if h : i.val < 32 then bytesOfWord (k := 32) pk.1 ⟨i.val, h⟩
  else vecByte (pk.2 ⟨(i.val - 32) / 6144, by show (i.val - 32) / 6144 < 128; have := i.2; omega⟩)
    ((i.val - 32) % 6144)
variable (H : GamgeeRust.Mirror.Hasher)
/-- `h1`: `(seed_pke, sigma)`, bytes `0..32` and `32..56` of `SHAKE256(seed_kem ‖ 0x18)` (the domain
byte is `k = 24`). -/
noncomputable def h1S (s : spec192.Sd) : spec192.Sd × spec192.Salt :=
  (wordOf (h1 H 24 (bytesOfWord (k := 32) s)).1, wordOf (k := 24) (h1 H 24 (bytesOfWord (k := 32) s)).2)
/-- `I`: `(seed_dk, seed_ek)`, the halves of `SHA3-512(seed_pke ‖ 0x02)`. -/
noncomputable def hIS (s : spec192.Sd) : spec192.Sd × spec192.Sd :=
  (wordOf (hI H (bytesOfWord (k := 32) s)).1, wordOf (hI H (bytesOfWord (k := 32) s)).2)
/-- The first `L` key-sampler candidates of `SHAKE256(seed_dk)`, 3-byte little-endian words. -/
noncomputable def h3S (L : ℕ) (s : spec192.Sd) : KeyCands 3 L := h3 H L (bytesOfWord (k := 32) s)
/-- `RowXOF`: the matrix `M` whose row `i` is the first `n` bits of
`SHAKE256(seed_ek ‖ LE32(i) ‖ 0x04)`. -/
noncomputable def rowXof (s : spec192.Sd) : Mat 49152 := expandMat H 49152 (bytesOfWord (k := 32) s)
/-- `H(ek) = SHA3-256(ek ‖ 0x01)` on the encoding of the specified public key. -/
noncomputable def hekS (pk : spec192.PKs) : spec192.Sd :=
  wordOf (k := 32) (H.sha3_256 (List.ofFn (ekBytes pk) ++ [1]))
/-- **The theta stream** of a 64-byte `theta`: the first 658,560 bytes of `SHAKE256(theta)`, with no
domain byte (`sample_encrypt_secrets` calls `xof_init` since `THETA_BYTES = 64` differs from
`SEED_BYTES = 32`). -/
noncomputable def xofBytesS (θ : spec192.Th) : spec192.EncBytes :=
  fun i => H.shake256 (List.ofFn (bytesOfWord (k := 64) θ)) i.val
/-- `G(h_ek, m, salt)`, split as `K ‖ theta`: `K` is bytes `0..32` of
`SHA3-512(h_ek ‖ m ‖ salt ‖ 0x00)`; `theta` (64 bytes) is bytes `32..64` of that digest followed
by bytes `0..32` of `SHA3-512(h_ek ‖ m ‖ salt ‖ 0x05)`. -/
noncomputable def GS (q : JointInput spec192.Sd spec192.Msg spec192.Salt) :
    JointReply spec192.Sd spec192.Th :=
  let d := H.sha3_512 (List.ofFn (bytesOfWord (k := 32) q.keyPrefix) ++ List.ofFn (msgBytes q.message)
    ++ List.ofFn (bytesOfWord (k := 24) q.salt) ++ [0])
  let d' := H.sha3_512 (List.ofFn (bytesOfWord (k := 32) q.keyPrefix) ++ List.ofFn (msgBytes q.message)
    ++ List.ofFn (bytesOfWord (k := 24) q.salt) ++ [5])
  ⟨wordOf (k := 32) fun i => d ⟨i.val, by omega⟩,
    wordOf (k := 64) fun i => if h : i.val < 32 then d ⟨32 + i.val, by omega⟩ else d' ⟨i.val - 32, by omega⟩⟩
/-- `J(h_ek, sigma, c) = SHA3-256(h_ek ‖ sigma ‖ c ‖ 0x03)`, `sigma` of `k = 24` bytes, `c` the full
KEM ciphertext bytes. -/
noncomputable def JS (q : RejectionInput spec192.Sd spec192.Salt spec192.CT spec192.Salt) : spec192.Sd :=
  wordOf (k := 32) (H.sha3_256 (List.ofFn (bytesOfWord (k := 32) q.keyPrefix)
    ++ List.ofFn (bytesOfWord (k := 24) q.secret) ++ List.ofFn (ctBytes q.ciphertext) ++ [3]))
/-- The published-matrix public key `(seed_ek, M, S)` read from encapsulation-key bytes, with
`M = RowXOF(seed_ek)`. Every byte string of length 786464 is a valid key. -/
noncomputable def pkOfEk (ek : Bytes 786464) : spec192.PK :=
  (wordOf (k := 32) (fun i => ek ⟨i.val, by omega⟩), rowXof H (wordOf (k := 32) (fun i => ek ⟨i.val, by omega⟩)),
    fun r => vecOfBytesAt ek (32 + 6144 * r.val) spec192.P.n)
/-- **The key-chain event**: on the seed `seed_kem`, the first `L` candidates of
`SHAKE256(seed_dk)` suffice for the `2a = 256` key rows, i.e. the sampler of the Lean chain
`spec192.realXofS` does not fall back to `keyFallback`. The Rust reads candidates until the rows
are full; on this event it reads only the first `L`. -/
def KeyBudget (L : ℕ) (seed : Bytes 32) : Prop :=
  (keySampL spec192.P 3 L (Gamgee.Fam.keyChain 3 L (h1S H) (hIS H) (h3S H L) (wordOf seed)).2.2).isSome
/-- The key material `((seed_ek, (X, Y)), sigma)` of the Lean key chain on `seed_kem`. -/
noncomputable def keyMat (L : ℕ) (seed : Bytes 32) : spec192.KeyMat :=
  spec192.realXofS 3 L (h1S H) (hIS H) (h3S H L) (wordOf seed)
/-- The key pair `((seed_ek, M, S), Y)` of key material, `M = RowXOF(seed_ek)`, `S = X + Y M`. -/
noncomputable def keyPair (x : spec192.KeyMat) : spec192.PK × spec192.SK :=
  Gamgee.FO.kgsMS ((x.1.1, x.1.2), rowXof H x.1.1)
/-- The specified public key `(seed_ek, S)` of key material. -/
noncomputable def pkSpec (x : spec192.KeyMat) : spec192.PKs :=
  ((keyPair H x).1.1, (keyPair H x).1.2.2)
/-- **The concrete inner code of the end-to-end statement** (multiplicity 3). The Rust writes the
RM(1, 7) codeword of byte `m`, point `x` of copy `c`, at bit `128 c + (index x xor 7)` of its block
(`yOf`), while the Lean layout puts position `(c, x)` at `bitIdx3 (c, x) = 128 c + index x`. Read in
the Lean layout, the Rust inner code is `rmEquiv 3` composed with the point relabelling
`x ↦ x + flip7`. Lean proves that such an `e` exists. -/
def E192Spec (e : Gamgee.Concrete.GF256 ≃ Gamgee.ReedMuller.code 7 3) : Prop :=
  ∀ (s : Gamgee.Concrete.GF256) (q : Gamgee.ReedMuller.Pos 7 3),
    (e s).1 q = (rmEquiv 3 (by norm_num) s).1 (q.1, q.2 + flip7)
/-- The Reed-Solomon generator of the Rust tables: `alpha = 0x03`. -/
noncomputable def α192 : Gamgee.Concrete.GF256 := GfField.byteToGF 3
/-- **The Lean KEM at the hash functions**: the family KEM `spec192.kem` with `alpha = 0x03`,
inner code `e`, the theta stream `SHAKE256(theta)` and `H(ek)`. -/
noncomputable def kem192 (e : Gamgee.Concrete.GF256 ≃ Gamgee.ReedMuller.code 7 3) :=
  spec192.kem α192 e (xofBytesS H) (hekS H)
variable {H}
/-- **Key generation.** On the key-chain event, `keygen(seed_kem)` returns `ek`, the encoding of
the public key `(seed_ek, X + Y M)` of the Lean key chain `spec192.realXofS` on `seed_kem`, and
`dk = seed_kem`. -/
def keygen_stmt : Prop :=
  ∀ {Hs X : Type} (hh : hash.Hasher Hs X) (H : GamgeeRust.Mirror.Hasher) (hb : HashBoundary hh H)
    (L : ℕ) (seed : Std.Array U8 32#usize),
    KeyBudget H L (bytesOfArr 32 seed) →
    gamgee192.kem.keygen hh seed ⦃ r =>
      bytesOfArr 786464 r.1 = ekBytes (pkSpec H (keyMat H L (bytesOfArr 32 seed))) ∧ r.2 = seed ⦄
/-- **Encapsulation.** `encaps_derand(ek, m, salt)` returns the shared key and the ciphertext
bytes of the Lean KEM's encapsulation with coins `m`, `salt`, at the public key read from `ek`,
with `G` the two-call hash `G` and the theta stream `SHAKE256(theta)`. -/
def encaps_stmt : Prop :=
  ∀ {Hs X : Type} (hh : hash.Hasher Hs X) (H : GamgeeRust.Mirror.Hasher) (hb : HashBoundary hh H)
    (e : Gamgee.Concrete.GF256 ≃ Gamgee.ReedMuller.code 7 3), E192Spec e →
    ∀ (ek : Std.Array U8 786464#usize) (m salt : Std.Array U8 24#usize),
    gamgee192.kem.encaps_derand hh ek m salt ⦃ r =>
      bytesOfArr 32 r.1 = bytesOfWord (k := 32)
        (encapsCore (kem192 H e) (GS H) (pkOfEk H (bytesOfArr 786464 ek)) (msgOf (bytesOfArr 24 m))
          (wordOf (k := 24) (bytesOfArr 24 salt))).2 ∧
      bytesOfArr 739224 r.2 = ctBytes
        (encapsCore (kem192 H e) (GS H) (pkOfEk H (bytesOfArr 786464 ek)) (msgOf (bytesOfArr 24 m))
          (wordOf (k := 24) (bytesOfArr 24 salt))).1 ⦄
/-- **Decapsulation.** On the key-chain event for `dk = seed_kem`, `decaps(dk, c)` returns the
Lean KEM's implicit-rejection decapsulation of the parsed ciphertext, with the key pair and
`sigma` of the Lean key chain on `seed_kem`, `G` and `J` the hashes. Every 739224-byte string is
a ciphertext; when the re-encryption differs, the result is `J(H(ek), sigma, c)`. -/
def decaps_stmt : Prop :=
  ∀ {Hs X : Type} (hh : hash.Hasher Hs X) (H : GamgeeRust.Mirror.Hasher) (hb : HashBoundary hh H)
    (e : Gamgee.Concrete.GF256 ≃ Gamgee.ReedMuller.code 7 3), E192Spec e →
    ∀ (L : ℕ) (dk : Std.Array U8 32#usize) (c : Std.Array U8 739224#usize),
    KeyBudget H L (bytesOfArr 32 dk) →
    gamgee192.kem.decaps hh dk c ⦃ k =>
      bytesOfArr 32 k = bytesOfWord (k := 32)
        ((kem192 H e).decaps (GS H) (JS H) (keyPair H (keyMat H L (bytesOfArr 32 dk))).1
          (keyPair H (keyMat H L (bytesOfArr 32 dk))).2 (keyMat H L (bytesOfArr 32 dk)).2
          (ctOf (bytesOfArr 739224 c))) ⦄
section Budget
open Gamgee.CPA (pr)
open Gamgee.HQCRelation (unif)
end Budget
end GamgeeRust.EndToEnd.G192
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedVariables false
namespace GamgeeRust.EndToEnd.G256
open gamgee Matrix
open GamgeeRust.Mirror (Bytes h1 hI h3 expandRow expandMat)
open Gamgee.CPA (KeyRows Vec Mat rowsV)
open Gamgee.Fam (spec256 KeyCands keySampL)
open Cslib.Crypto.Protocols.FujisakiOkamoto.Salted
open Gamgee.SaltedFO (JointKEM)
/-- Messages (`32` bytes): byte `i` is the symbol `byteToGF m[i]`. -/
noncomputable def msgOf (m : Bytes 32) : spec256.Msg := fun i => GfField.byteToGF (m i).val
/-- The inverse of `msgOf`. -/
noncomputable def msgBytes (m : spec256.Msg) : Bytes 32 := fun i => byteEquiv.symm (m i)
/-- **Codeword positions in the Rust bit order**: position `(k, (c, x))` of `spec256.Pos` (block
`k`, copy `c`, point `x` of RM(1, 7)) is bit `384 k + 128 c + index x` of the codeword vector
(`bitIdx3`), the bit the Rust layout `cell` places at the Lean layout's
grid cell. -/
def posIdx (q : spec256.Pos) : ℕ := 384 * q.1.val + Gamgee.DFR.bitIdx3 q.2
/-- Bit `p` of the transmitted part `V`, read off the Lean `V : spec256.Pos → ZMod 2` (exactly one
position has index `p` when `p < 21504`). -/
noncomputable def vBit (V : spec256.Pos → ZMod 2) (p : ℕ) : ZMod 2 :=
  ∑ q : spec256.Pos, if posIdx q = p then V q else 0
/-- **The KEM ciphertext bytes** (1744544): `U_0 ‖ ... ‖ U_167` (10368 bytes each), `V` (2688
bytes, bit `p` at position `p`), the salt (32 bytes). -/
noncomputable def ctBytes (c : Ciphertext spec256.CT spec256.Salt) : Bytes 1744544 := fun i =>
  if h1 : i.val < 1741824 then
    vecByte (c.pke.1 ⟨i.val / 10368, by show i.val / 10368 < 168; omega⟩) (i.val % 10368)
  else if h2 : i.val < 1744512 then
    bitsToByte fun t => vBit c.pke.2 (8 * (i.val - 1741824) + t)
  else bytesOfWord (k := 32) c.salt ⟨i.val - 1744512, by have := i.2; omega⟩
/-- **Parsing 1744544 bytes as a KEM ciphertext.** Every byte string of this length parses; no
padding bits exist. -/
noncomputable def ctOf (b : Bytes 1744544) : Ciphertext spec256.CT spec256.Salt :=
  ⟨(fun j => vecOfBytesAt b (10368 * j.val) spec256.P.n, fun q => bitAt b (8 * 1741824 + posIdx q)),
    wordOf (k := 32) fun i => b ⟨1744512 + i.val, by have := i.2; omega⟩⟩
/-- **The encapsulation-key bytes** (1327136) of the specified public key `(seed_ek, S)`:
`seed_ek ‖ S_0 ‖ ... ‖ S_127`, 10368 bytes per row. -/
noncomputable def ekBytes (pk : spec256.PKs) : Bytes 1327136 := fun i =>
  if h : i.val < 32 then bytesOfWord (k := 32) pk.1 ⟨i.val, h⟩
  else vecByte (pk.2 ⟨(i.val - 32) / 10368, by show (i.val - 32) / 10368 < 128; have := i.2; omega⟩)
    ((i.val - 32) % 10368)
variable (H : GamgeeRust.Mirror.Hasher)
/-- `h1`: `(seed_pke, sigma)`, bytes `0..32` and `32..64` of `SHAKE256(seed_kem ‖ 0x20)` (the domain
byte is `k = 32`). -/
noncomputable def h1S (s : spec256.Sd) : spec256.Sd × spec256.Salt :=
  (wordOf (h1 H 32 (bytesOfWord (k := 32) s)).1, wordOf (k := 32) (h1 H 32 (bytesOfWord (k := 32) s)).2)
/-- `I`: `(seed_dk, seed_ek)`, the halves of `SHA3-512(seed_pke ‖ 0x02)`. -/
noncomputable def hIS (s : spec256.Sd) : spec256.Sd × spec256.Sd :=
  (wordOf (hI H (bytesOfWord (k := 32) s)).1, wordOf (hI H (bytesOfWord (k := 32) s)).2)
/-- The first `L` key-sampler candidates of `SHAKE256(seed_dk)`, 3-byte little-endian words. -/
noncomputable def h3S (L : ℕ) (s : spec256.Sd) : KeyCands 3 L := h3 H L (bytesOfWord (k := 32) s)
/-- `RowXOF`: the matrix `M` whose row `i` is the first `n` bits of
`SHAKE256(seed_ek ‖ LE32(i) ‖ 0x04)`. -/
noncomputable def rowXof (s : spec256.Sd) : Mat 82944 := expandMat H 82944 (bytesOfWord (k := 32) s)
/-- `H(ek) = SHA3-256(ek ‖ 0x01)` on the encoding of the specified public key. -/
noncomputable def hekS (pk : spec256.PKs) : spec256.Sd :=
  wordOf (k := 32) (H.sha3_256 (List.ofFn (ekBytes pk) ++ [1]))
/-- **The theta stream** of a 64-byte `theta`: the first 1,572,480 bytes of `SHAKE256(theta)`, with no
domain byte (`sample_encrypt_secrets` calls `xof_init` since `THETA_BYTES = 64` differs from
`SEED_BYTES = 32`). -/
noncomputable def xofBytesS (θ : spec256.Th) : spec256.EncBytes :=
  fun i => H.shake256 (List.ofFn (bytesOfWord (k := 64) θ)) i.val
/-- `G(h_ek, m, salt)`, split as `K ‖ theta`: `K` is bytes `0..32` of
`SHA3-512(h_ek ‖ m ‖ salt ‖ 0x00)`; `theta` (64 bytes) is bytes `32..64` of that digest followed
by bytes `0..32` of `SHA3-512(h_ek ‖ m ‖ salt ‖ 0x05)`. -/
noncomputable def GS (q : JointInput spec256.Sd spec256.Msg spec256.Salt) :
    JointReply spec256.Sd spec256.Th :=
  let d := H.sha3_512 (List.ofFn (bytesOfWord (k := 32) q.keyPrefix) ++ List.ofFn (msgBytes q.message)
    ++ List.ofFn (bytesOfWord (k := 32) q.salt) ++ [0])
  let d' := H.sha3_512 (List.ofFn (bytesOfWord (k := 32) q.keyPrefix) ++ List.ofFn (msgBytes q.message)
    ++ List.ofFn (bytesOfWord (k := 32) q.salt) ++ [5])
  ⟨wordOf (k := 32) fun i => d ⟨i.val, by omega⟩,
    wordOf (k := 64) fun i => if h : i.val < 32 then d ⟨32 + i.val, by omega⟩ else d' ⟨i.val - 32, by omega⟩⟩
/-- `J(h_ek, sigma, c) = SHA3-256(h_ek ‖ sigma ‖ c ‖ 0x03)`, `sigma` of `k = 32` bytes, `c` the full
KEM ciphertext bytes. -/
noncomputable def JS (q : RejectionInput spec256.Sd spec256.Salt spec256.CT spec256.Salt) : spec256.Sd :=
  wordOf (k := 32) (H.sha3_256 (List.ofFn (bytesOfWord (k := 32) q.keyPrefix)
    ++ List.ofFn (bytesOfWord (k := 32) q.secret) ++ List.ofFn (ctBytes q.ciphertext) ++ [3]))
/-- The published-matrix public key `(seed_ek, M, S)` read from encapsulation-key bytes, with
`M = RowXOF(seed_ek)`. Every byte string of length 1327136 is a valid key. -/
noncomputable def pkOfEk (ek : Bytes 1327136) : spec256.PK :=
  (wordOf (k := 32) (fun i => ek ⟨i.val, by omega⟩), rowXof H (wordOf (k := 32) (fun i => ek ⟨i.val, by omega⟩)),
    fun r => vecOfBytesAt ek (32 + 10368 * r.val) spec256.P.n)
/-- **The key-chain event**: on the seed `seed_kem`, the first `L` candidates of
`SHAKE256(seed_dk)` suffice for the `2a = 256` key rows, i.e. the sampler of the Lean chain
`spec256.realXofS` does not fall back to `keyFallback`. The Rust reads candidates until the rows
are full; on this event it reads only the first `L`. -/
def KeyBudget (L : ℕ) (seed : Bytes 32) : Prop :=
  (keySampL spec256.P 3 L (Gamgee.Fam.keyChain 3 L (h1S H) (hIS H) (h3S H L) (wordOf seed)).2.2).isSome
/-- The key material `((seed_ek, (X, Y)), sigma)` of the Lean key chain on `seed_kem`. -/
noncomputable def keyMat (L : ℕ) (seed : Bytes 32) : spec256.KeyMat :=
  spec256.realXofS 3 L (h1S H) (hIS H) (h3S H L) (wordOf seed)
/-- The key pair `((seed_ek, M, S), Y)` of key material, `M = RowXOF(seed_ek)`, `S = X + Y M`. -/
noncomputable def keyPair (x : spec256.KeyMat) : spec256.PK × spec256.SK :=
  Gamgee.FO.kgsMS ((x.1.1, x.1.2), rowXof H x.1.1)
/-- The specified public key `(seed_ek, S)` of key material. -/
noncomputable def pkSpec (x : spec256.KeyMat) : spec256.PKs :=
  ((keyPair H x).1.1, (keyPair H x).1.2.2)
/-- **The concrete inner code of the end-to-end statement** (multiplicity 3). The Rust writes the
RM(1, 7) codeword of byte `m`, point `x` of copy `c`, at bit `128 c + (index x xor 7)` of its block
(`yOf`), while the Lean layout puts position `(c, x)` at `bitIdx3 (c, x) = 128 c + index x`. Read in
the Lean layout, the Rust inner code is `rmEquiv 3` composed with the point relabelling
`x ↦ x + flip7`. Lean proves that such an `e` exists. -/
def E256Spec (e : Gamgee.Concrete.GF256 ≃ Gamgee.ReedMuller.code 7 3) : Prop :=
  ∀ (s : Gamgee.Concrete.GF256) (q : Gamgee.ReedMuller.Pos 7 3),
    (e s).1 q = (rmEquiv 3 (by norm_num) s).1 (q.1, q.2 + flip7)
/-- The Reed-Solomon generator of the Rust tables: `alpha = 0x03`. -/
noncomputable def α256 : Gamgee.Concrete.GF256 := GfField.byteToGF 3
/-- **The Lean KEM at the hash functions**: the family KEM `spec256.kem` with `alpha = 0x03`,
inner code `e`, the theta stream `SHAKE256(theta)` and `H(ek)`. -/
noncomputable def kem256 (e : Gamgee.Concrete.GF256 ≃ Gamgee.ReedMuller.code 7 3) :=
  spec256.kem α256 e (xofBytesS H) (hekS H)
variable {H}
/-- **Key generation.** On the key-chain event, `keygen(seed_kem)` returns `ek`, the encoding of
the public key `(seed_ek, X + Y M)` of the Lean key chain `spec256.realXofS` on `seed_kem`, and
`dk = seed_kem`. -/
def keygen_stmt : Prop :=
  ∀ {Hs X : Type} (hh : hash.Hasher Hs X) (H : GamgeeRust.Mirror.Hasher) (hb : HashBoundary hh H)
    (L : ℕ) (seed : Std.Array U8 32#usize),
    KeyBudget H L (bytesOfArr 32 seed) →
    gamgee256.kem.keygen hh seed ⦃ r =>
      bytesOfArr 1327136 r.1 = ekBytes (pkSpec H (keyMat H L (bytesOfArr 32 seed))) ∧ r.2 = seed ⦄
/-- **Encapsulation.** `encaps_derand(ek, m, salt)` returns the shared key and the ciphertext
bytes of the Lean KEM's encapsulation with coins `m`, `salt`, at the public key read from `ek`,
with `G` the two-call hash `G` and the theta stream `SHAKE256(theta)`. -/
def encaps_stmt : Prop :=
  ∀ {Hs X : Type} (hh : hash.Hasher Hs X) (H : GamgeeRust.Mirror.Hasher) (hb : HashBoundary hh H)
    (e : Gamgee.Concrete.GF256 ≃ Gamgee.ReedMuller.code 7 3), E256Spec e →
    ∀ (ek : Std.Array U8 1327136#usize) (m salt : Std.Array U8 32#usize),
    gamgee256.kem.encaps_derand hh ek m salt ⦃ r =>
      bytesOfArr 32 r.1 = bytesOfWord (k := 32)
        (encapsCore (kem256 H e) (GS H) (pkOfEk H (bytesOfArr 1327136 ek)) (msgOf (bytesOfArr 32 m))
          (wordOf (k := 32) (bytesOfArr 32 salt))).2 ∧
      bytesOfArr 1744544 r.2 = ctBytes
        (encapsCore (kem256 H e) (GS H) (pkOfEk H (bytesOfArr 1327136 ek)) (msgOf (bytesOfArr 32 m))
          (wordOf (k := 32) (bytesOfArr 32 salt))).1 ⦄
/-- **Decapsulation.** On the key-chain event for `dk = seed_kem`, `decaps(dk, c)` returns the
Lean KEM's implicit-rejection decapsulation of the parsed ciphertext, with the key pair and
`sigma` of the Lean key chain on `seed_kem`, `G` and `J` the hashes. Every 1744544-byte string is
a ciphertext; when the re-encryption differs, the result is `J(H(ek), sigma, c)`. -/
def decaps_stmt : Prop :=
  ∀ {Hs X : Type} (hh : hash.Hasher Hs X) (H : GamgeeRust.Mirror.Hasher) (hb : HashBoundary hh H)
    (e : Gamgee.Concrete.GF256 ≃ Gamgee.ReedMuller.code 7 3), E256Spec e →
    ∀ (L : ℕ) (dk : Std.Array U8 32#usize) (c : Std.Array U8 1744544#usize),
    KeyBudget H L (bytesOfArr 32 dk) →
    gamgee256.kem.decaps hh dk c ⦃ k =>
      bytesOfArr 32 k = bytesOfWord (k := 32)
        ((kem256 H e).decaps (GS H) (JS H) (keyPair H (keyMat H L (bytesOfArr 32 dk))).1
          (keyPair H (keyMat H L (bytesOfArr 32 dk))).2 (keyMat H L (bytesOfArr 32 dk)).2
          (ctOf (bytesOfArr 1744544 c))) ⦄
section Budget
open Gamgee.CPA (pr)
open Gamgee.HQCRelation (unif)
end Budget
end GamgeeRust.EndToEnd.G256
end
section
open Aeneas Aeneas.Std Result
namespace gamgee
/-- The little-endian value of a byte list. -/
def leVal (l : List U8) : Nat := Nat.ofDigits 256 (l.map (·.val))
theorem leVal_lt (l : List U8) : leVal l < 2 ^ (8 * l.length) := by
  rw [leVal, pow_mul]
  have := Nat.ofDigits_lt_base_pow_length (b := 256) (l := l.map (·.val)) (by norm_num) (by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    have := a.hBounds; simpa using this)
  simpa using this
end gamgee
end
section
namespace GamgeeRust.Mirror
open Gamgee.Fam (supVec)
/-- The `n`-bit vector held in `W` little-endian 64-bit words. -/
def bitsOfWords (n W : ℕ) (v : Fin W → ℕ) : Fin n → ZMod 2 :=
  fun j => if h : (j : ℕ) / 64 < W then (if Nat.testBit (v ⟨(j : ℕ) / 64, h⟩) ((j : ℕ) % 64) then 1
    else 0) else 0
end GamgeeRust.Mirror
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee128.vector
open GamgeeRust.Mirror ( bitsOfWords)
/-- The support entries `0 .. w` as numbers. -/
def supL (s : Std.Array U32 66#usize) (w : Nat) : List Nat := (s.val.take w).map (·.val)
end gamgee.gamgee128.vector
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee128.vector
/-- Bytes `16 j` to `16 j + 16 - 1` of `bytes`, the `j`-th word. -/
def word (bytes : List U8) (j : Nat) : List U8 := (bytes.drop (16 * j)).take 16
/-- The values of entries `a, ..., b - 1`. -/
def img (s : Std.Array U32 66#usize) (a b : Nat) : Finset Nat :=
  (Finset.Ico a b).image fun j => (s.val[j]!).val
theorem word_lt (bytes : List U8) (j : Nat) : leVal (word bytes j) < 2 ^ 128 :=
  lt_of_lt_of_le (leVal_lt _) (Nat.pow_le_pow_right (by norm_num) (by rw [word]; simp; omega))
/-- The `j`-th 128-bit word of the byte string, as `Gamgee.Sampler.sample` takes it. -/
def words (bytes : Slice U8) (w : Nat) : Fin w → Fin (2 ^ 128) := fun j =>
  ⟨leVal (word bytes.val j), word_lt _ _⟩
end gamgee.gamgee128.vector
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee128.vector
open GamgeeRust.Mirror (RowSt rowBody rowLoop)
/-- Reading from the XOF hands out the bytes of `str` in order; `pos x` counts the bytes read. -/
def StreamRead {H X : Type} (hh : hash.Hasher H X) (pos : X → Nat) (str : Nat → U8) : Prop :=
  ∀ (x : X) (s : Slice U8), hh.read x s ⦃ x' s' =>
    pos x' = pos x + s.length ∧ s'.length = s.length ∧ ∀ t < s.length, s'.val[t]! = str (pos x + t) ⦄
/-- Candidate `k` of the stream from position `p0`: three bytes, little-endian. -/
def cand (str : Nat → U8) (p0 k : Nat) : Nat :=
  (str (p0 + 3 * k)).val + 256 * (str (p0 + 3 * k + 1)).val + 65536 * (str (p0 + 3 * k + 2)).val
end gamgee.gamgee128.vector
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
namespace gamgee.rs
open GfField
abbrev GF := GaloisField 2 8
noncomputable instance : DecidableEq GF := Classical.decEq _
end gamgee.rs
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace gamgee.gamgee128.reed_solomon
open GfField Gamgee.RSDecode gamgee.rs
/-- The generator `α = 0x03`. -/
noncomputable abbrev α : GF := byteToGF 3
end gamgee.gamgee128.reed_solomon
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace gamgee.gamgee192.reed_solomon
open GfField Gamgee.RSDecode gamgee.rs
/-- The generator `α = 0x03`. -/
noncomputable abbrev α : GF := byteToGF 3
end gamgee.gamgee192.reed_solomon
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee192.vector
open GamgeeRust.Mirror ( bitsOfWords)
/-- The support entries `0 .. w` as numbers. -/
def supL (s : Std.Array U32 98#usize) (w : Nat) : List Nat := (s.val.take w).map (·.val)
end gamgee.gamgee192.vector
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee192.vector
/-- Bytes `28 j` to `28 j + 28 - 1` of `bytes`, the `j`-th word. -/
def word (bytes : List U8) (j : Nat) : List U8 := (bytes.drop (28 * j)).take 28
/-- The values of entries `a, ..., b - 1`. -/
def img (s : Std.Array U32 98#usize) (a b : Nat) : Finset Nat :=
  (Finset.Ico a b).image fun j => (s.val[j]!).val
theorem word_lt (bytes : List U8) (j : Nat) : leVal (word bytes j) < 2 ^ 224 :=
  lt_of_lt_of_le (leVal_lt _) (Nat.pow_le_pow_right (by norm_num) (by rw [word]; simp; omega))
/-- The `j`-th 224-bit word of the byte string, as `Gamgee.Sampler.sample` takes it. -/
def words (bytes : Slice U8) (w : Nat) : Fin w → Fin (2 ^ 224) := fun j =>
  ⟨leVal (word bytes.val j), word_lt _ _⟩
end gamgee.gamgee192.vector
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee192.vector
open GamgeeRust.Mirror (RowSt rowBody rowLoop)
/-- Reading from the XOF hands out the bytes of `str` in order; `pos x` counts the bytes read. -/
def StreamRead {H X : Type} (hh : hash.Hasher H X) (pos : X → Nat) (str : Nat → U8) : Prop :=
  ∀ (x : X) (s : Slice U8), hh.read x s ⦃ x' s' =>
    pos x' = pos x + s.length ∧ s'.length = s.length ∧ ∀ t < s.length, s'.val[t]! = str (pos x + t) ⦄
/-- Candidate `k` of the stream from position `p0`: three bytes, little-endian. -/
def cand (str : Nat → U8) (p0 k : Nat) : Nat :=
  (str (p0 + 3 * k)).val + 256 * (str (p0 + 3 * k + 1)).val + 65536 * (str (p0 + 3 * k + 2)).val
end gamgee.gamgee192.vector
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace gamgee.gamgee256.reed_solomon
open GfField Gamgee.RSDecode gamgee.rs
/-- The generator `α = 0x03`. -/
noncomputable abbrev α : GF := byteToGF 3
end gamgee.gamgee256.reed_solomon
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee256.vector
open GamgeeRust.Mirror ( bitsOfWords)
/-- The support entries `0 .. w` as numbers. -/
def supL (s : Std.Array U32 130#usize) (w : Nat) : List Nat := (s.val.take w).map (·.val)
end gamgee.gamgee256.vector
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee256.vector
/-- Bytes `36 j` to `36 j + 36 - 1` of `bytes`, the `j`-th word. -/
def word (bytes : List U8) (j : Nat) : List U8 := (bytes.drop (36 * j)).take 36
/-- The values of entries `a, ..., b - 1`. -/
def img (s : Std.Array U32 130#usize) (a b : Nat) : Finset Nat :=
  (Finset.Ico a b).image fun j => (s.val[j]!).val
theorem word_lt (bytes : List U8) (j : Nat) : leVal (word bytes j) < 2 ^ 288 :=
  lt_of_lt_of_le (leVal_lt _) (Nat.pow_le_pow_right (by norm_num) (by rw [word]; simp; omega))
/-- The `j`-th 288-bit word of the byte string, as `Gamgee.Sampler.sample` takes it. -/
def words (bytes : Slice U8) (w : Nat) : Fin w → Fin (2 ^ 288) := fun j =>
  ⟨leVal (word bytes.val j), word_lt _ _⟩
end gamgee.gamgee256.vector
end
section
open Aeneas Aeneas.Std Result
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace gamgee.gamgee256.vector
open GamgeeRust.Mirror (RowSt rowBody rowLoop)
/-- Reading from the XOF hands out the bytes of `str` in order; `pos x` counts the bytes read. -/
def StreamRead {H X : Type} (hh : hash.Hasher H X) (pos : X → Nat) (str : Nat → U8) : Prop :=
  ∀ (x : X) (s : Slice U8), hh.read x s ⦃ x' s' =>
    pos x' = pos x + s.length ∧ s'.length = s.length ∧ ∀ t < s.length, s'.val[t]! = str (pos x + t) ⦄
/-- Candidate `k` of the stream from position `p0`: three bytes, little-endian. -/
def cand (str : Nat → U8) (p0 k : Nat) : Nat :=
  (str (p0 + 3 * k)).val + 256 * (str (p0 + 3 * k + 1)).val + 65536 * (str (p0 + 3 * k + 2)).val
end gamgee.gamgee256.vector
end
