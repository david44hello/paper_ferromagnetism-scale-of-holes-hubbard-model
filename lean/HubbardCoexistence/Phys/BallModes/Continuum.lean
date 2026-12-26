-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.FreeDomain
import Mathlib

/-! # Two orthonormal test functions with nearly optimal energies -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators ContDiff Topology
open MeasureTheory Filter

namespace Modes

variable {d : ℕ}

theorem exists_near_space (hd : 1 ≤ d) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (W : Submodule ℝ (Space d → ℝ)) (μ : ℝ), Module.finrank ℝ W = k ∧
      (∀ u ∈ W, IsTest (Metric.ball 0 r) u) ∧ (∀ u ∈ W, dirichletEnergy u ≤ μ * l2Mass u) ∧
      μ < dirichletEig k (Metric.ball (0 : Space d) r) + δ := by
  have hpos : 0 < dirichletEig k (Metric.ball (0 : Space d) r) := by
    rw [ball_scaling d hd k hk r hr]
    exact div_pos (ball_eig_pos d hd k hk) (by positivity)
  have hne : {μ : ℝ | ∃ W : Submodule ℝ (Space d → ℝ), Module.finrank ℝ W = k ∧
      (∀ u ∈ W, IsTest (Metric.ball (0 : Space d) r) u) ∧
        ∀ u ∈ W, dirichletEnergy u ≤ μ * l2Mass u}.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [dirichletEig, h, Real.sInf_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨μ, ⟨W, h1, h2, h3⟩, h4⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right (dirichletEig k (Metric.ball (0 : Space d) r)) hδ)
  exact ⟨W, μ, h1, h2, h3, h4⟩

theorem test_mul_integrable {Ω : Set (Space d)} {u w : Space d → ℝ} (hu : IsTest Ω u)
    (hw : IsTest Ω w) : Integrable fun y => u y * w y :=
  (hu.1.continuous.mul hw.1.continuous).integrable_of_hasCompactSupport hu.2.1.mul_right

theorem l2Mass_pos {Ω : Set (Space d)} {u : Space d → ℝ} (hu : IsTest Ω u) (h : u ≠ 0) :
    0 < l2Mass u := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h
  have hc : HasCompactSupport fun y => u y ^ 2 := by
    have h := hu.2.1.mul_right (f' := u)
    have he : (fun y => u y ^ 2) = u * u := funext fun y => pow_two (u y)
    rw [he]; exact h
  exact (hu.1.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero hc
    (fun y => sq_nonneg _) (pow_ne_zero 2 hy)

/-- Normalize a nonzero function in a test space. -/
theorem exists_unit {Ω : Set (Space d)} {W : Submodule ℝ (Space d → ℝ)} {μ : ℝ}
    (h2 : ∀ u ∈ W, IsTest Ω u) (h3 : ∀ u ∈ W, dirichletEnergy u ≤ μ * l2Mass u)
    {u : Space d → ℝ} (hu : u ∈ W) (h0 : u ≠ 0) :
    ∃ c : ℝ, IsTest Ω (c • u) ∧ (∫ y, (c • u) y * (c • u) y) = 1 ∧ dirichletEnergy (c • u) ≤ μ := by
  have hp := l2Mass_pos (h2 u hu) h0
  have h1 : l2Mass ((√(l2Mass u))⁻¹ • u) = 1 := by
    have : l2Mass ((√(l2Mass u))⁻¹ • u) = (√(l2Mass u))⁻¹ ^ 2 * l2Mass u := by
      unfold l2Mass
      rw [← integral_const_mul]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [this, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  refine ⟨(√(l2Mass u))⁻¹, h2 _ (W.smul_mem _ hu), ?_, ?_⟩
  · rw [← h1]; unfold l2Mass; simp only [pow_two]
  · simpa [h1] using h3 _ (W.smul_mem (√(l2Mass u))⁻¹ hu)

theorem exists_orthogonal {Ω : Set (Space d)} {W : Submodule ℝ (Space d → ℝ)}
    (hW : Module.finrank ℝ W = 2) (h2 : ∀ u ∈ W, IsTest Ω u) {u : Space d → ℝ} (hu : IsTest Ω u) :
    ∃ w ∈ W, w ≠ 0 ∧ ∫ y, u y * w y = 0 := by
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
  let φ : W →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∫ y, u y * w.1 y
      map_add' := fun w w' => by
        rw [← integral_add (test_mul_integrable hu (h2 _ w.2)) (test_mul_integrable hu (h2 _ w'.2))]
        simp [mul_add]
      map_smul' := fun c w => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        simp [mul_left_comm] }
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := φ) (by rw [hW]; simp)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨w.1, w.2, fun h => hw0 (Subtype.ext h), hw⟩

/-- Orthonormal test functions with energies close to the first two eigenvalues. -/
theorem exists_modes (hd : 1 ≤ d) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ u₁ u₂ : Space d → ℝ, IsTest (Metric.ball 0 r) u₁ ∧ IsTest (Metric.ball 0 r) u₂ ∧
      (∫ y, u₁ y * u₁ y) = 1 ∧ (∫ y, u₂ y * u₂ y) = 1 ∧ (∫ y, u₁ y * u₂ y) = 0 ∧
      dirichletEnergy u₁ < dirichletEig 1 (Metric.ball (0 : Space d) r) + δ ∧
      dirichletEnergy u₂ < dirichletEig 2 (Metric.ball (0 : Space d) r) + δ := by
  obtain ⟨W₁, μ₁, hW₁, ht₁, he₁, hμ₁⟩ := exists_near_space hd hr hδ (le_refl 1)
  obtain ⟨W₂, μ₂, hW₂, ht₂, he₂, hμ₂⟩ := exists_near_space hd hr hδ one_le_two
  have hne : W₁ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hW₁
    exact zero_ne_one hW₁
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_unit ht₁ he₁ hu hu0
  obtain ⟨w, hw, hw0, horth⟩ := exists_orthogonal hW₂ ht₂ hc1
  obtain ⟨c', hc1', hc2', hc3'⟩ := exists_unit ht₂ he₂ hw hw0
  refine ⟨c • u, c' • w, hc1, hc1', hc2, hc2', ?_, hc3.trans_lt hμ₁, hc3'.trans_lt hμ₂⟩
  have : ∀ y, (c • u) y * (c' • w) y = c' * ((c • u) y * w y) := fun y => by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [this]
  rw [integral_const_mul, horth, mul_zero]

end Modes

end HubbardCoexistence.Phys
