-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedHubbard.Observables
import Mathlib

/-!
# The squared total spin of the pinned region

The squared total spin is a sum of squares of self-adjoint operators of norm at most a multiple of the volume,
so close vectors have close expectations. For a lifted one-vacancy ensemble the expectation is a sum of
singlet probabilities.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace HubbardCoexistence.Phys.Pin

open scoped BigOperators InnerProductSpace ComplexConjugate
open Compare Tensor

/-! ### Bounds -/

section Bounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma norm_annihilate_le (i : ι) (ψ : Fock ι) : ‖annihilate i ψ‖ ≤ ‖ψ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h1 : ∀ S, ‖annihilate i ψ S‖ ^ 2 = if i ∉ S then ‖ψ (insert i S)‖ ^ 2 else 0 := by
    intro S
    rw [annihilate_apply]
    by_cases h : i ∈ S
    · simp [h]
    · rw [ite_eq_right h, ite_eq_left h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq,
        jwSign_mul_self, one_mul]
  simp_rw [h1]
  rw [← Finset.sum_filter, ← Finset.sum_image (s := Finset.univ.filter fun S : Finset ι => i ∉ S)
    (g := fun S => insert i S) (f := fun S => ‖ψ S‖ ^ 2)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  · intro S hS T hT h
    have hS' : i ∉ S := by simpa using hS
    have hT' : i ∉ T := by simpa using hT
    have := congrArg (fun R => R.erase i) h
    simpa [Finset.erase_insert hS', Finset.erase_insert hT'] using this

lemma norm_create_le (i : ι) (ψ : Fock ι) : ‖create i ψ‖ ≤ ‖ψ‖ := by
  rcases eq_or_ne (create i ψ) 0 with h | h
  · rw [h, norm_zero]; exact norm_nonneg _
  · have h1 : ‖create i ψ‖ ^ 2 ≤ ‖ψ‖ * ‖create i ψ‖ := by
      have h2 : ⟪create i ψ, create i ψ⟫_ℂ = ⟪ψ, annihilate i (create i ψ)⟫_ℂ := by
        nth_rewrite 1 [create]
        rw [LinearMap.adjoint_inner_left]
      have h3 : ‖create i ψ‖ ^ 2 = ‖⟪ψ, annihilate i (create i ψ)⟫_ℂ‖ := by
        rw [← h2, inner_self_eq_norm_sq_to_K]; simp
      rw [h3]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_annihilate_le _ _) (norm_nonneg _))
    have h4 : 0 < ‖create i ψ‖ := norm_pos_iff.mpr h
    rw [sq] at h1
    exact le_of_mul_le_mul_right h1 h4

lemma adjoint_hop (a b : ι) : LinearMap.adjoint (create a * annihilate b) = create b * annihilate a := by
  rw [Module.End.mul_eq_comp, LinearMap.adjoint_comp, create, LinearMap.adjoint_adjoint]
  rfl

end Bounds

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma pauli_conj (a : Fin 3) (σ τ : Fin 2) : conj (pauli a τ σ / 2) = pauli a σ τ / 2 := by
  have h2 : conj (2 : ℂ) = 2 := by
    have := Complex.conj_ofReal 2
    simpa using this
  fin_cases a <;> fin_cases σ <;> fin_cases τ <;> simp [pauli, h2]

lemma pauli_norm (a : Fin 3) (σ τ : Fin 2) : ‖pauli a σ τ / 2‖ ≤ 1 / 2 := by
  fin_cases a <;> fin_cases σ <;> fin_cases τ <;> simp [pauli]

lemma adjoint_spinOp (a : Fin 3) (x : V) : LinearMap.adjoint (spinOp a x) = spinOp a x := by
  unfold spinOp
  simp_rw [map_sum, map_smulₛₗ, adjoint_hop]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [pauli_conj]

lemma norm_spinOp_le (a : Fin 3) (x : V) (ψ : Fock (V × Fin 2)) : ‖spinOp a x ψ‖ ≤ 2 * ‖ψ‖ := by
  unfold spinOp
  rw [LinearMap.sum_apply]
  have h1 : ∀ σ τ : Fin 2, ‖((pauli a σ τ / 2) • (create (x, σ) * annihilate (x, τ))) ψ‖ ≤ 1 / 2 * ‖ψ‖ := by
    intro σ τ
    rw [LinearMap.smul_apply, norm_smul]
    refine mul_le_mul (pauli_norm a σ τ) ?_ (norm_nonneg _) (by norm_num)
    rw [Module.End.mul_apply]
    exact (norm_create_le _ _).trans (norm_annihilate_le _ _)
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∀ σ : Fin 2, ‖(∑ τ : Fin 2, (pauli a σ τ / 2) • (create (x, σ) * annihilate (x, τ))) ψ‖ ≤ ‖ψ‖ := by
    intro σ
    rw [LinearMap.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    linarith [h1 σ 0, h1 σ 1]
  rw [Fin.sum_univ_two]
  linarith [h2 0, h2 1]

/-- One component of the total spin. -/
def totS (D : Finset V) (a : Fin 3) : Module.End ℂ (Fock (V × Fin 2)) := ∑ x ∈ D, spinOp a x

lemma norm_totS_le (D : Finset V) (a : Fin 3) (ψ : Fock (V × Fin 2)) :
    ‖totS D a ψ‖ ≤ 2 * D.card * ‖ψ‖ := by
  unfold totS
  rw [LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun x _ => norm_spinOp_le a x ψ).trans ?_)
  rw [nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma expect_totalSpinSq (D : Finset V) (ψ : Fock (V × Fin 2)) :
    expect (totalSpinSq D) ψ = ∑ a, ‖totS D a ψ‖ ^ 2 := by
  have hadj : ∀ a, LinearMap.adjoint (totS D a) = totS D a := by
    intro a
    unfold totS
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => adjoint_spinOp a x
  unfold expect totalSpinSq
  rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (⟪ψ, (totS D a ^ 2) ψ⟫_ℂ).re = _
  rw [sq, Module.End.mul_apply, ← LinearMap.adjoint_inner_left, hadj, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Close vectors have close squared total spins. -/
lemma spin_close (D : Finset V) {ψ ψ' : Fock (V × Fin 2)} (h : ‖ψ‖ = 1) (h' : ‖ψ'‖ = 1) {τ : ℝ}
    (hd : ‖ψ - ψ'‖ ≤ τ) :
    |expect (totalSpinSq D) ψ - expect (totalSpinSq D) ψ'| ≤ 24 * (D.card : ℝ) ^ 2 * τ := by
  rw [expect_totalSpinSq, expect_totalSpinSq, ← Finset.sum_sub_distrib]
  have h1 : ∀ a, |‖totS D a ψ‖ ^ 2 - ‖totS D a ψ'‖ ^ 2| ≤ 8 * (D.card : ℝ) ^ 2 * τ := by
    intro a
    have b1 := norm_totS_le D a ψ
    have b2 := norm_totS_le D a ψ'
    have b3 := norm_totS_le D a (ψ - ψ')
    rw [h, mul_one] at b1
    rw [h', mul_one] at b2
    rw [map_sub] at b3
    have hc : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖totS D a ψ‖ + ‖totS D a ψ'‖)]
    have b4 := (abs_norm_sub_norm_le (totS D a ψ) (totS D a ψ')).trans b3
    have b5 : 2 * (D.card : ℝ) * ‖ψ - ψ'‖ ≤ 2 * D.card * τ := mul_le_mul_of_nonneg_left hd (by positivity)
    calc (‖totS D a ψ‖ + ‖totS D a ψ'‖) * |‖totS D a ψ‖ - ‖totS D a ψ'‖|
        ≤ (4 * D.card) * (2 * D.card * τ) :=
          mul_le_mul (by linarith) (b4.trans b5) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ => h1 a).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by push_cast; ring)

/-! ### Squares and products of local spins -/

/-- Indicator of single occupation. -/
def sg (x : V) (S : Conf V) : ℝ := if IsDefect S x then 0 else 1

lemma singleOp_eq (x : V) (ψ : Fock (V × Fin 2)) (S : Conf V) :
    singleOp x ψ S = (sg x S : ℂ) * ψ S := by
  rw [singleOp_apply]
  congr 1
  unfold siteOcc sg IsDefect
  rw [Fin.sum_univ_two]
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;> simp [h0, h1] <;> norm_num

lemma flip_flip {x : V} {σ τ : Fin 2} (h : σ ≠ τ) (ψ : Fock (V × Fin 2)) (S : Conf V) :
    ((create (x, σ) * annihilate (x, τ)) * (create (x, τ) * annihilate (x, σ))) ψ S =
      if (x, σ) ∈ S ∧ (x, τ) ∉ S then ψ S else 0 := by
  have h1 : ((x, σ) : V × Fin 2) ≠ (x, τ) := fun e => h (Prod.ext_iff.mp e).2
  rw [Module.End.mul_apply, create_annihilate_apply h1]
  by_cases hc : (x, σ) ∈ S ∧ (x, τ) ∉ S
  · rw [ite_eq_left hc, ite_eq_left hc, create_annihilate_apply h1.symm]
    have h2 : (x, τ) ∈ hopTo (x, τ) (x, σ) S ∧ (x, σ) ∉ hopTo (x, τ) (x, σ) S := by
      simp [hopTo, h1]
    rw [ite_eq_left h2, hopTo_hopTo hc.1 hc.2, ← mul_assoc, ← Complex.ofReal_mul,
      hopAmp_reverse _ hc.2, hopAmp_mul_self, Complex.ofReal_one, one_mul]
  · rw [ite_eq_right hc, ite_eq_right hc]

/-- `S_x · S_x = 3/4` on a singly occupied site. -/
lemma spin_self (x : V) (ψ : Fock (V × Fin 2)) (S : Conf V) :
    (∑ a : Fin 3, spinOp a x * spinOp a x) ψ S = ((3 / 4 * sg x S : ℝ) : ℂ) * ψ S := by
  have hdiag : ∀ σ : Fin 2, ((create (x, σ) * annihilate (x, σ)) * (create (x, σ) * annihilate (x, σ))) ψ S =
      if (x, σ) ∈ S then ψ S else 0 := by
    intro σ
    rw [Module.End.mul_apply, create_annihilate_self_apply, create_annihilate_self_apply]
    split_ifs <;> rfl
  rw [spin_dot, LinearMap.sub_apply, PiLp.sub_apply, LinearMap.smul_apply, PiLp.smul_apply,
    LinearMap.smul_apply, PiLp.smul_apply, end_sum_apply, smul_eq_mul, smul_eq_mul]
  simp only [Fin.sum_univ_two, LinearMap.add_apply, PiLp.add_apply, hdiag,
    flip_flip (show (0 : Fin 2) ≠ 1 by decide), flip_flip (show (1 : Fin 2) ≠ 0 by decide)]
  rw [Module.End.mul_apply, siteNumber_apply, siteNumber_apply]
  unfold siteOcc sg IsDefect
  rw [Fin.sum_univ_two]
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;> simp [h0, h1] <;> ring

/-- The part of the squared total spin that depends only on the occupied sites. -/
def spinDiag (D : Finset V) (S : Conf V) : ℝ :=
  ∑ x ∈ D, ∑ y ∈ D, if x = y then 3 / 4 * sg x S else 1 / 4 * (sg x S * sg y S)

lemma expect_add_family {ι α : Type*} [Fintype ι] [DecidableEq ι] (T : Finset α)
    (A : α → Module.End ℂ (Fock ι)) (ψ : Fock ι) : expect (∑ i ∈ T, A i) ψ = ∑ i ∈ T, expect (A i) ψ := by
  unfold expect
  rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]

lemma expect_totalSpinSq_eq (D : Finset V) (ψ : Fock (V × Fin 2)) :
    expect (totalSpinSq D) ψ = ∑ S, spinDiag D S * ‖ψ S‖ ^ 2 -
      ∑ x ∈ D, ∑ y ∈ D, if x = y then 0 else expect (singletOp x y) ψ := by
  have h1 : totalSpinSq D = ∑ x ∈ D, ∑ y ∈ D, ∑ a : Fin 3, spinOp a x * spinOp a y := by
    unfold totalSpinSq
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have h2 : ∀ x y, expect (∑ a : Fin 3, spinOp a x * spinOp a y) ψ =
      ∑ S, (if x = y then 3 / 4 * sg x S else 1 / 4 * (sg x S * sg y S)) * ‖ψ S‖ ^ 2 -
        if x = y then 0 else expect (singletOp x y) ψ := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true, sub_zero]
      exact expect_diag (spin_self x ψ)
    · simp only [hxy, ite_false]
      have h3 : ∑ a : Fin 3, spinOp a x * spinOp a y =
          (1 / 4 : ℂ) • (singleOp x * singleOp y) - singletOp x y := by
        unfold singletOp; abel
      have h4 : expect ((1 / 4 : ℂ) • (singleOp x * singleOp y)) ψ =
          ∑ S, 1 / 4 * (sg x S * sg y S) * ‖ψ S‖ ^ 2 := by
        refine expect_diag fun S => ?_
        rw [LinearMap.smul_apply, PiLp.smul_apply, Module.End.mul_apply, singleOp_eq, singleOp_eq,
          smul_eq_mul]
        push_cast; ring
      rw [h3, ← h4]
      unfold expect
      rw [LinearMap.sub_apply, inner_sub_right, Complex.sub_re]
  rw [h1, expect_add_family, Finset.sum_congr rfl fun x _ => expect_add_family D _ ψ]
  simp_rw [h2, Finset.sum_sub_distrib]
  congr 1
  unfold spinDiag
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Conf V)))]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- With at most one defect in the set the diagonal part is a quarter of the squared volume. -/
lemma spinDiag_close (D : Finset V) (hD : 1 ≤ D.card) {S : Conf V}
    (h : (D.filter fun x => IsDefect S x).card ≤ 1) :
    |spinDiag D S / (D.card : ℝ) ^ 2 - 1 / 4| ≤ 1 / (D.card : ℝ) := by
  set n : ℝ := (D.card : ℝ) with hn
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr hD
  set m : ℝ := ∑ x ∈ D, sg x S with hm
  have hsq : ∀ x, sg x S * sg x S = sg x S := fun x => by unfold sg; split_ifs <;> norm_num
  have h1 : spinDiag D S = 1 / 4 * m ^ 2 + 1 / 2 * m := by
    unfold spinDiag
    have : ∀ x ∈ D, ∑ y ∈ D, (if x = y then 3 / 4 * sg x S else 1 / 4 * (sg x S * sg y S)) =
        1 / 4 * (sg x S * m) + 1 / 2 * sg x S := by
      intro x hx
      have e : ∀ y ∈ D, (if x = y then 3 / 4 * sg x S else 1 / 4 * (sg x S * sg y S)) =
          1 / 4 * (sg x S * sg y S) + if x = y then 1 / 2 * sg x S else 0 := by
        intro y _
        split_ifs with hxy
        · subst hxy; rw [hsq]; ring
        · rw [add_zero]
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hx,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, sq]
  have h2 : m = n - (D.filter fun x => IsDefect S x).card := by
    rw [hm, hn, Finset.card_filter, Nat.cast_sum, eq_sub_iff_add_eq, ← Finset.sum_add_distrib,
      Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold sg
    split_ifs <;> norm_num
  have h3 : ((D.filter fun x => IsDefect S x).card : ℝ) ≤ 1 := by exact_mod_cast h
  have h4 : (0 : ℝ) ≤ (D.filter fun x => IsDefect S x).card := Nat.cast_nonneg _
  have hn0 : 0 < n := by linarith
  have h5 : spinDiag D S / n ^ 2 - 1 / 4 = (1 / 4 * m ^ 2 + 1 / 2 * m - 1 / 4 * n ^ 2) / n ^ 2 := by
    rw [h1]; field_simp
  rw [h5, abs_div, abs_of_pos (by positivity : 0 < n ^ 2), div_le_div_iff₀ (by positivity) hn0]
  have h6 : |1 / 4 * m ^ 2 + 1 / 2 * m - 1 / 4 * n ^ 2| ≤ n := by
    rw [abs_le]; constructor <;> nlinarith
  nlinarith

end HubbardCoexistence.Phys.Pin
