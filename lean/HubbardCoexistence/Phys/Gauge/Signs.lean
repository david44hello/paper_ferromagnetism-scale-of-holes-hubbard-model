-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Kinetic
import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Signs of hopping amplitudes

Elementary identities for `hopTo` and `hopAmp`: reversal of a hop, products of signs along a hop, the
amplitude on the complementary set, and the gauge attached to a symmetric sign on pairs of orbitals. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-! ### Reversal of a hop -/

theorem hopTo_erase {a b : ι} {S : Finset ι} (ha : a ∉ S) : (hopTo a b S).erase a = S.erase b := by
  unfold hopTo
  exact Finset.erase_insert fun h => ha (Finset.mem_of_mem_erase h)

theorem hopTo_hopTo {a b : ι} {S : Finset ι} (hb : b ∈ S) (ha : a ∉ S) :
    hopTo b a (hopTo a b S) = S := by
  conv_lhs => unfold hopTo
  rw [show insert a (S.erase b) = hopTo a b S from rfl, hopTo_erase ha, Finset.insert_erase hb]

theorem mem_hopTo_self (a b : ι) (S : Finset ι) : a ∈ hopTo a b S := Finset.mem_insert_self _ _

theorem notMem_hopTo {a b : ι} (hab : a ≠ b) (S : Finset ι) : b ∉ hopTo a b S := by
  simp [hopTo, hab.symm]

/-- A hop from `S` to `S'` read backwards. -/
theorem hop_reverse_iff {a b : ι} (hab : a ≠ b) (S S' : Finset ι) :
    (b ∈ S ∧ a ∉ S ∧ S' = hopTo a b S) ↔ (a ∈ S' ∧ b ∉ S' ∧ S = hopTo b a S') := by
  constructor
  · rintro ⟨hb, ha, rfl⟩
    exact ⟨mem_hopTo_self _ _ _, notMem_hopTo hab _, (hopTo_hopTo hb ha).symm⟩
  · rintro ⟨ha, hb, rfl⟩
    exact ⟨mem_hopTo_self _ _ _, notMem_hopTo hab.symm _, (hopTo_hopTo ha hb).symm⟩

/-- The reversed hop has the same amplitude. -/
theorem hopAmp_reverse (s : SignRule ι) {a b : ι} {S : Finset ι} (ha : a ∉ S) :
    hopAmp s b a (hopTo a b S) = hopAmp s a b S := by
  unfold hopAmp
  rw [hopTo_erase ha]
  exact Finset.prod_congr rfl fun k _ => mul_comm _ _

/-! ### Products of signs -/

theorem prod_mul_self_eq_one {α : Type*} (T : Finset α) (f : α → ℝ) (hf : ∀ k, f k * f k = 1) :
    (∏ k ∈ T, f k) * ∏ k ∈ T, f k = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ => hf k

theorem hopAmp_mul_self (s : SignRule ι) (a b : ι) (S : Finset ι) :
    hopAmp s a b S * hopAmp s a b S = 1 :=
  prod_mul_self_eq_one _ _ fun k => by
    linear_combination (s.sgn k b * s.sgn k b) * s.sq_one k a + s.sq_one k b

/-- A diagonal product of signs changes along a hop by the two factors of its ends. -/
theorem prod_hopTo_mul (w : ι → ℝ) (hw : ∀ k, w k * w k = 1) {a b : ι} {S : Finset ι}
    (hb : b ∈ S) (ha : a ∉ S) : (∏ k ∈ hopTo a b S, w k) * ∏ k ∈ S, w k = w a * w b := by
  have h1 : a ∉ S.erase b := fun h => ha (Finset.mem_of_mem_erase h)
  have h2 := prod_mul_self_eq_one (S.erase b) w hw
  unfold hopTo
  rw [Finset.prod_insert h1, ← Finset.mul_prod_erase S w hb]
  linear_combination (w a * w b) * h2

variable [Fintype ι]

/-- The product of all signs against one orbital. -/
def colSign (s : SignRule ι) (a : ι) : ℝ := ∏ k ∈ Finset.univ.erase a, s.sgn k a

theorem colSign_mul_self (s : SignRule ι) (a : ι) : colSign s a * colSign s a = 1 :=
  prod_mul_self_eq_one _ _ fun k => s.sq_one k a

/-- The hop amplitude on the complementary set. -/
theorem hopAmp_compl (s : SignRule ι) {a b : ι} {S : Finset ι} (hb : b ∈ S) (ha : a ∉ S) :
    hopAmp s b a Sᶜ * hopAmp s a b S = -(colSign s a * colSign s b) := by
  have hab : a ≠ b := fun h => ha (h ▸ hb)
  have hdisj : Disjoint (Sᶜ.erase a) (S.erase b) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact (Finset.mem_compl.mp (Finset.mem_of_mem_erase hk)) (Finset.mem_of_mem_erase hk')
  have hun : Sᶜ.erase a ∪ S.erase b = (Finset.univ.erase a).erase b := by
    ext k
    by_cases hka : k = a
    · subst hka; simp [ha]
    · by_cases hkb : k = b
      · subst hkb; simp [hb]
      · simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ, ne_eq, hka,
          hkb, not_false_eq_true, true_and, and_true]
        exact ⟨fun _ => trivial, fun _ => (em (k ∈ S)).symm⟩
  have h1 : hopAmp s b a Sᶜ * hopAmp s a b S =
      ∏ k ∈ (Finset.univ.erase a).erase b, s.sgn k a * s.sgn k b := by
    rw [← hun, Finset.prod_union hdisj]
    unfold hopAmp
    congr 1
    exact Finset.prod_congr rfl fun k _ => mul_comm _ _
  have h2 : colSign s a = s.sgn b a * ∏ k ∈ (Finset.univ.erase a).erase b, s.sgn k a :=
    (Finset.mul_prod_erase _ _ (by simp [hab.symm])).symm
  have h3 : colSign s b = s.sgn a b * ∏ k ∈ (Finset.univ.erase a).erase b, s.sgn k b := by
    rw [Finset.erase_right_comm]
    exact (Finset.mul_prod_erase _ _ (by simp [hab])).symm
  rw [h1, h2, h3, Finset.prod_mul_distrib, s.anti a b hab]
  linear_combination (-(∏ k ∈ (Finset.univ.erase a).erase b, s.sgn k a) *
    ∏ k ∈ (Finset.univ.erase a).erase b, s.sgn k b) * s.sq_one a b

omit [Fintype ι] in
/-- Two commuting hops of a spin exchange: exchanging the two annihilated orbitals changes the sign. -/
theorem hopAmp_exchange (s : SignRule ι) {a b c d : ι} {S : Finset ι} (hb : b ∈ S) (hd : d ∈ S)
    (ha : a ∉ S) (hc : c ∉ S) (hac : a ≠ c) (hbd : b ≠ d) :
    hopAmp s a b (hopTo c d S) * hopAmp s c d S =
      -(hopAmp s c b (hopTo a d S) * hopAmp s a d S) := by
  have hab : a ≠ b := fun h => ha (h ▸ hb)
  have had : a ≠ d := fun h => ha (h ▸ hd)
  have hcb : c ≠ b := fun h => hc (h ▸ hb)
  have hcd : c ≠ d := fun h => hc (h ▸ hd)
  set R := (S.erase d).erase b with hR
  have hbSd : b ∈ S.erase d := Finset.mem_erase.mpr ⟨hbd, hb⟩
  have haR : a ∉ R := fun h => ha (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hcR : c ∉ R := fun h => hc (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have e1 : ∀ x, x ≠ b → (hopTo x d S).erase b = insert x R := fun x hx => by
    unfold hopTo; rw [Finset.erase_insert_of_ne hx]
  have e2 : S.erase d = insert b R := (Finset.insert_erase hbSd).symm
  have hbR : b ∉ R := Finset.notMem_erase _ _
  unfold hopAmp
  rw [e1 c hcb, e1 a hab, e2, Finset.prod_insert hcR, Finset.prod_insert haR, Finset.prod_insert hbR,
    Finset.prod_insert hbR]
  have h1 := s.anti a c hac
  have hprod : (∏ k ∈ R, s.sgn k a * s.sgn k b) * (∏ k ∈ R, s.sgn k c * s.sgn k d) =
      (∏ k ∈ R, s.sgn k c * s.sgn k b) * (∏ k ∈ R, s.sgn k a * s.sgn k d) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by ring
  have hc' := s.anti b c hcb.symm
  have ha' := s.anti b a hab.symm
  rw [h1, hc', ha']
  linear_combination (s.sgn a c * s.sgn b c * s.sgn b c * s.sgn b d) * hprod -
    (s.sgn a c * s.sgn b d * (∏ k ∈ R, s.sgn k c * s.sgn k b) *
      (∏ k ∈ R, s.sgn k a * s.sgn k d)) * (s.sq_one b a - s.sq_one b c)

/-! ### The gauge of a symmetric pair sign -/

omit [Fintype ι] in
/-- A symmetric sign on pairs of orbitals gives a gauge whose value changes by the product of the
signs against a newly occupied orbital. -/
theorem exists_pairGauge (f : ι → ι → ℝ) (hsymm : ∀ a b, a ≠ b → f a b = f b a)
    (hsq : ∀ a b, f a b * f a b = 1) :
    ∃ g : Finset ι → ℝ, (∀ S, g S * g S = 1) ∧
      ∀ a S, a ∉ S → g (insert a S) = g S * ∏ k ∈ S, f k a := by
  let F : Sym2 ι → ℝ := Sym2.lift ⟨fun a b => if a = b then 1 else f a b, fun a b => by
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h, hsymm a b h]⟩
  have hFmk : ∀ a b, F s(a, b) = if a = b then 1 else f a b := fun a b => rfl
  have hF : ∀ p, F p * F p = 1 := by
    intro p
    induction p with
    | _ a b =>
      rw [hFmk]
      by_cases h : a = b
      · simp [h]
      · simpa [h] using hsq a b
  refine ⟨fun S => ∏ p ∈ S.sym2, F p, fun S => prod_mul_self_eq_one _ _ hF, ?_⟩
  intro a S ha
  have hdisj : Disjoint ((insert a S).image fun b => s(a, b)) S.sym2 := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hp
    exact ha (Finset.mk_mem_sym2_iff.mp hp').1
  have hinj : Set.InjOn (fun b => s(a, b)) (insert a S : Finset ι) := by
    intro b _ c _ hbc
    exact Sym2.congr_right.mp hbc
  change ∏ p ∈ (insert a S).sym2, F p = (∏ p ∈ S.sym2, F p) * ∏ k ∈ S, f k a
  rw [Finset.sym2_insert, Finset.prod_union hdisj, Finset.prod_image hinj, Finset.prod_insert ha,
    mul_comm, hFmk, ite_eq_left rfl, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  have hka : a ≠ k := fun h => ha (h ▸ hk)
  rw [hFmk, ite_eq_right hka, hsymm a k hka]

omit [Fintype ι] in
/-- Any two sign rules differ by a diagonal gauge transformation. -/
theorem exists_hopGauge (s s' : SignRule ι) :
    ∃ g : Finset ι → ℝ, (∀ S, g S * g S = 1) ∧
      ∀ a b S, b ∈ S → a ∉ S → hopAmp s' a b S = g (hopTo a b S) * g S * hopAmp s a b S := by
  obtain ⟨g, hg, hins⟩ := exists_pairGauge (fun k l => s.sgn k l * s'.sgn k l)
    (fun a b hab => by rw [s.anti a b hab, s'.anti a b hab]; ring)
    (fun a b => by linear_combination (s'.sgn a b * s'.sgn a b) * s.sq_one a b + s'.sq_one a b)
  refine ⟨g, hg, fun a b S hb ha => ?_⟩
  have h1 : g (hopTo a b S) = g (S.erase b) * ∏ k ∈ S.erase b, s.sgn k a * s'.sgn k a :=
    hins a _ fun h => ha (Finset.mem_of_mem_erase h)
  have h2 : g S = g (S.erase b) * ∏ k ∈ S.erase b, s.sgn k b * s'.sgn k b := by
    rw [← hins b _ (Finset.notMem_erase _ _), Finset.insert_erase hb]
  have h3 : (∏ k ∈ S.erase b, s.sgn k a * s'.sgn k a) * (∏ k ∈ S.erase b, s.sgn k b * s'.sgn k b) *
      hopAmp s a b S = hopAmp s' a b S := by
    unfold hopAmp
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    linear_combination (s'.sgn k a * s'.sgn k b * (s.sgn k b * s.sgn k b)) * s.sq_one k a +
      (s'.sgn k a * s'.sgn k b) * s.sq_one k b
  rw [h1, h2]
  linear_combination (-hopAmp s' a b S) * hg (S.erase b) -
    (g (S.erase b) * g (S.erase b)) * h3

end HubbardCoexistence.Phys
