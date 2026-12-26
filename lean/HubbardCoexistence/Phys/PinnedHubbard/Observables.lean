-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Pinned
public import HubbardCoexistence.Phys.Bridge
public import HubbardCoexistence.Phys.Droplet
public import HubbardCoexistence.Phys.PinnedHubbard.State
import Mathlib

/-!
# Expectations of the pinned vector in the occupation basis
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace HubbardCoexistence.Phys.Pin

open scoped BigOperators InnerProductSpace
open Compare Tensor

section Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma expect_eq (A : Module.End ℂ (Fock ι)) (ψ : Fock ι) : expect A ψ = ∑ S, ⟪ψ S, A ψ S⟫_ℝ := by
  unfold expect
  rw [PiLp.inner_apply, Complex.re_sum]
  rfl

lemma inner_real_mul (z : ℂ) (a : ℝ) : ⟪z, (a : ℂ) * z⟫_ℝ = a * ‖z‖ ^ 2 := by
  have : (a : ℂ) * z = a • z := by rw [Complex.real_smul]
  rw [this, real_inner_smul_right, real_inner_self_eq_norm_sq]

lemma expect_diag {A : Module.End ℂ (Fock ι)} {ψ : Fock ι} {w : Finset ι → ℝ}
    (h : ∀ S, A ψ S = (w S : ℂ) * ψ S) : expect A ψ = ∑ S, w S * ‖ψ S‖ ^ 2 := by
  rw [expect_eq]
  exact Finset.sum_congr rfl fun S _ => by rw [h, inner_real_mul]

lemma nsq_fock (ψ : Fock ι) : nsq (fun S => ψ S) = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

end Fock

section Lattice

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma siteOcc_eq_occ (S : Conf V) (x : V) : siteOcc S x = (occ x S : ℂ) := by
  unfold siteOcc occ
  push_cast
  exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp

lemma vacancyOp_apply (x : V) (ψ : Fock (V × Fin 2)) (S : Conf V) :
    vacancyOp x ψ S = (((if Vac x S then 1 else 0 : ℝ)) : ℂ) * ψ S := by
  unfold vacancyOp
  have h : ∀ (σ : Fin 2) (χ : Fock (V × Fin 2)),
      ((1 - create (x, σ) * annihilate (x, σ) : Module.End ℂ (Fock (V × Fin 2))) χ) S =
        if (x, σ) ∈ S then 0 else χ S := by
    intro σ χ
    rw [LinearMap.sub_apply, PiLp.sub_apply, create_annihilate_self_apply, Module.End.one_apply]
    split_ifs <;> simp
  rw [Module.End.mul_apply, h, h]
  unfold Vac
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;> simp [h0, h1]

lemma deficitOp_apply (D : Finset V) (ψ : Fock (V × Fin 2)) (S : Conf V) :
    deficitOp D ψ S = ((∑ x ∈ D, (1 - occ x S) : ℝ) : ℂ) * ψ S := by
  unfold deficitOp
  rw [end_sum_apply]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [LinearMap.sub_apply, PiLp.sub_apply, siteNumber_apply, siteOcc_eq_occ, Module.End.one_apply]
  ring

lemma expect_vacancy (x : V) (ψ : Fock (V × Fin 2)) :
    expect (vacancyOp x) ψ = ∑ S, (if Vac x S then 1 else 0) * ‖ψ S‖ ^ 2 :=
  expect_diag (vacancyOp_apply x ψ)

lemma expect_deficit (D : Finset V) (ψ : Fock (V × Fin 2)) :
    expect (deficitOp D) ψ = ∑ S, (∑ x ∈ D, (1 - occ x S)) * ‖ψ S‖ ^ 2 :=
  expect_diag (deficitOp_apply D ψ)

/-- The pinned Hubbard operator on amplitudes. -/
lemma pinned_apply (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (c : ℝ) (D : Finset V)
    (ψ : Fock (V × Fin 2)) (S' : Conf V) :
    (hubbardOp G U + (c : ℂ) • deficitOp D) ψ S' =
      ∑ S, ((hubMat (stdSign (V × Fin 2)) G U S' S +
        if S' = S then c * ∑ x ∈ D, (1 - occ x S) else 0 : ℝ) : ℂ) * ψ S := by
  rw [LinearMap.add_apply, PiLp.add_apply, hubbardOp_apply, LinearMap.smul_apply, PiLp.smul_apply,
    deficitOp_apply, smul_eq_mul]
  simp_rw [Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single S']
  · rw [ite_eq_left rfl]; push_cast; ring
  · intro S _ hS; rw [ite_eq_right hS.symm]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma qf_pinned {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (s : SignRule (V × Fin 2))
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (P : Conf V → ℝ) (φ : Conf V → H) :
    qf (fun S' S => hubMat s G U S' S + if S' = S then P S else 0) φ = enF s G U P φ := by
  unfold enF
  rw [qf_add_mat]
  congr 1
  unfold qf
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_eq_single S]
  · beta_reduce
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
  · intro T _ hT
    beta_reduce
    rw [ite_eq_right hT.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma expect_pinned (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (c : ℝ) (D : Finset V)
    (ψ : Fock (V × Fin 2)) : expect (hubbardOp G U + (c : ℂ) • deficitOp D) ψ =
      enF (stdSign (V × Fin 2)) G U (fun S => c * ∑ x ∈ D, (1 - occ x S)) fun S => ψ S := by
  rw [expect_eq, ← qf_pinned]
  unfold qf
  refine Finset.sum_congr rfl fun S' _ => ?_
  rw [pinned_apply, inner_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Complex.real_smul, real_inner_smul_right]

/-- The pinned ground energy is a variational bottom. -/
lemma groundEnergy_pinned (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (c : ℝ) (D : Finset V)
    (n : ℕ) : groundEnergy (hubbardOp G U + (c : ℂ) • deficitOp D) (electronSector (V × Fin 2) n) =
      bot (fun S' S => hubMat (stdSign (V × Fin 2)) G U S' S +
        if S' = S then c * ∑ x ∈ D, (1 - occ x S) else 0) (fun S => S.card = n) := by
  refine groundEnergy_eq_bot id Function.injective_id (fun _ => 1) (fun _ => one_mul 1)
    (fun ψ => ?_) fun ψ _ S' _ => ?_
  · constructor
    · intro h S hS
      exact h S fun hn => hS S hn rfl
    · intro h S hS
      refine h S ?_
      rintro T hT rfl
      exact hS hT
  · simp only [id, one_mul]
    exact pinned_apply G U c D ψ S'

/-- Change of the sign rule. -/
lemma enF_gauge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s s' : SignRule (V × Fin 2)} {γ : Conf V → ℝ} (hγ : ∀ S, γ S * γ S = 1)
    (hhop : ∀ a b S, b ∈ S → a ∉ S → hopAmp s' a b S = γ (hopTo a b S) * γ S * hopAmp s a b S)
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (P : Conf V → ℝ) (χ : Conf V → H) :
    enF s' G U P (fun S => γ S • χ S) = enF s G U P χ := by
  unfold enF
  congr 1
  · unfold qf
    refine Finset.sum_congr rfl fun S' _ => Finset.sum_congr rfl fun S _ => ?_
    rw [hubMat_gauge hγ hhop, real_inner_smul_left, real_inner_smul_right]
    linear_combination (hubMat s G U S' S * ⟪χ S', χ S⟫_ℝ * (γ S * γ S)) * hγ S' +
      (hubMat s G U S' S * ⟪χ S', χ S⟫_ℝ) * hγ S
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq (γ S), hγ, one_mul]

lemma norm_gauge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a : ℝ} (ha : a * a = 1)
    (x : H) : ‖a • x‖ = ‖x‖ := by
  have : |a| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow, sq, ha]
  rw [norm_smul, Real.norm_eq_abs, this, one_mul]

/-! ### Close vectors have close densities -/

lemma abs_sq_sub_le {H : Type*} [NormedAddCommGroup H] {τ : ℝ} (hτ : 0 < τ) (a b : H) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 1 / τ * ‖a - b‖ ^ 2 + τ * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b) (by positivity)
  refine h1.trans ?_
  have h2 := amgm (κ := 1 / τ) (K := τ / 4) (by positivity) (by field_simp; exact le_rfl) ‖a - b‖
    (‖a‖ + ‖b‖)
  refine h2.trans (add_le_add le_rfl ?_)
  have h3 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have h4 : 0 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by positivity
  nlinarith

/-- Diagonal observables bounded by the number of defects, for a vector and a close one that has at most one
defect in the region. -/
lemma density_close {ι : Type*} (I : Finset ι) {p : V → Prop} [DecidablePred p] (w : ι → Conf V → ℝ)
    (hw : ∀ S, ∑ i ∈ I, |w i S| ≤ dp p S) {φ φ' : Conf V → ℂ} (h1 : nsq φ = 1) (h1' : nsq φ' = 1)
    (h0 : ∀ S, 2 ≤ dp p S → φ' S = 0) {τ : ℝ} (hτ : 0 < τ)
    (hd : nsq (fun S => φ S - φ' S) ≤ τ ^ 2) :
    ∑ i ∈ I, |∑ S, w i S * ‖φ S‖ ^ 2 - ∑ S, w i S * ‖φ' S‖ ^ 2| ≤ qMass p φ + 3 * τ := by
  have s1 : ∑ i ∈ I, |∑ S, w i S * ‖φ S‖ ^ 2 - ∑ S, w i S * ‖φ' S‖ ^ 2| ≤
      ∑ S, (dp p S : ℝ) * |‖φ S‖ ^ 2 - ‖φ' S‖ ^ 2| := by
    have : ∀ i ∈ I, |∑ S, w i S * ‖φ S‖ ^ 2 - ∑ S, w i S * ‖φ' S‖ ^ 2| ≤
        ∑ S, |w i S| * |‖φ S‖ ^ 2 - ‖φ' S‖ ^ 2| := fun i _ => by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
      rw [← mul_sub, abs_mul]
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hw S) (abs_nonneg _)
  refine s1.trans ?_
  have s2 : ∑ S, (dp p S : ℝ) * |‖φ S‖ ^ 2 - ‖φ' S‖ ^ 2| ≤
      ∑ S, ((if 2 ≤ dp p S then (dp p S : ℝ) else 0) * ‖φ S‖ ^ 2 +
        (1 / τ * ‖φ S - φ' S‖ ^ 2 + τ * (‖φ S‖ ^ 2 + ‖φ' S‖ ^ 2))) := by
    refine Finset.sum_le_sum fun S _ => ?_
    have h2 := abs_sq_sub_le hτ (φ S) (φ' S)
    by_cases h : 2 ≤ dp p S
    · rw [ite_eq_left h, h0 S h]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, add_zero]
      rw [abs_of_nonneg (by positivity)]
      have : 0 ≤ 1 / τ * ‖φ S‖ ^ 2 + τ * ‖φ S‖ ^ 2 := by positivity
      linarith
    · rw [ite_eq_right h, zero_mul, zero_add]
      have h3 : (dp p S : ℝ) ≤ 1 := by exact_mod_cast (by omega : dp p S ≤ 1)
      exact (mul_le_of_le_one_left (abs_nonneg _) h3).trans h2
  refine s2.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  unfold nsq at h1 h1' hd
  rw [h1, h1']
  have h4 : 1 / τ * ∑ S, ‖φ S - φ' S‖ ^ 2 ≤ τ := by
    calc 1 / τ * ∑ S, ‖φ S - φ' S‖ ^ 2 ≤ 1 / τ * τ ^ 2 := by gcongr
      _ = τ := by field_simp
  change qMass p φ + _ ≤ _
  linarith

end Lattice

end HubbardCoexistence.Phys.Pin
