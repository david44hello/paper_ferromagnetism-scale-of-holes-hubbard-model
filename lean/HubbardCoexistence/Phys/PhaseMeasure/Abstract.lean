-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Measurement.Reading
import Mathlib

/-! # Averages over the outcomes of a joint measurement -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.PhaseMeasure

open scoped BigOperators InnerProductSpace ComplexConjugate
open Measurement

variable {N : ℕ} [NeZero N] {I : Type*} [Fintype I] [DecidableEq I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Expectation on a sum of eigenvectors with distinct real eigenvalues. -/
lemma re_inner_sum_eigen [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) (s : Finset ℝ)
    (y : ℝ → E) (hy : ∀ μ ∈ s, T (y μ) = (μ : ℂ) • y μ) :
    (⟪∑ μ ∈ s, y μ, T (∑ μ ∈ s, y μ)⟫_ℂ).re = ∑ μ ∈ s, μ * ‖y μ‖ ^ 2 := by
  have horth : ∀ μ ∈ s, ∀ ν ∈ s, ν ≠ μ → ⟪y μ, T (y ν)⟫_ℂ = 0 := by
    intro μ hμ ν hν hne
    have h1 : ⟪T (y μ), y ν⟫_ℂ = ⟪y μ, T (y ν)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hT.star_eq]
    rw [hy μ hμ, hy ν hν, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
    have h2 : ((ν : ℂ) - μ) * ⟪y μ, y ν⟫_ℂ = 0 := by linear_combination -h1
    rw [hy ν hν, inner_smul_right]
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (by exact_mod_cast sub_eq_zero.mp h) hne
    · rw [h, mul_zero]
  rw [map_sum, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem μ hμ fun ν hν hne => horth μ hμ ν hν hne, hy μ hμ,
    inner_smul_right, inner_self_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- On average over the outcomes, the expectation of the measured operator is close to the reading. -/
theorem sum_expect_err [FiniteDimensional ℂ E] {A : I → E →L[ℂ] E} (hN : 2 ≤ N)
    (hA : ∀ i, IsSelfAdjoint (A i)) (hc : ∀ i j, Commute (A i) (A j)) (i : I)
    (hpos : ∀ φ, 0 ≤ (⟪φ, A i φ⟫_ℂ).re) (hle : ∀ φ, (⟪φ, A i φ⟫_ℂ).re ≤ ‖φ‖ ^ 2) (ψ : E) :
    ∑ ω : I → ZMod N, |(⟪meas A ω ψ, A i (meas A ω ψ)⟫_ℂ).re - readAngle (ω i) * ‖meas A ω ψ‖ ^ 2| ≤
      13 / N * ‖ψ‖ ^ 2 := by
  obtain ⟨s, y, hy, hsum⟩ := exists_eigen_split
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hA i)) ψ
  have hn : ‖ψ‖ ^ 2 = ∑ μ ∈ s, ‖y μ‖ ^ 2 := by
    rw [← hsum]; exact norm_sum_eigen (hA i) s y fun μ _ => hy μ
  have hey : ∀ (ω : I → ZMod N) (μ : ℝ), A i (meas A ω (y μ)) = (μ : ℂ) • meas A ω (y μ) := by
    intro ω μ
    rw [commute_meas (fun j => hc i j), hy, meas_smul]
  have h1 : ∀ ω : I → ZMod N,
      |(⟪meas A ω ψ, A i (meas A ω ψ)⟫_ℂ).re - readAngle (ω i) * ‖meas A ω ψ‖ ^ 2| ≤
        ∑ μ ∈ s, |readAngle (ω i) - μ| * ‖meas A ω (y μ)‖ ^ 2 := by
    intro ω
    have e1 : meas A ω ψ = ∑ μ ∈ s, meas A ω (y μ) := by rw [← hsum, meas_sum]
    rw [e1, re_inner_sum_eigen (hA i) s _ fun μ _ => hey ω μ,
      norm_sum_eigen (hA i) s _ fun μ _ => hey ω μ, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (by positivity : 0 ≤ ‖meas A ω (y μ)‖ ^ 2)]
  refine (Finset.sum_le_sum fun ω _ => h1 ω).trans ?_
  rw [Finset.sum_comm, hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun μ _ => ?_
  by_cases h0 : y μ = 0
  · have hz : ∀ ω : I → ZMod N, ‖meas A ω (y μ)‖ ^ 2 = 0 := by
      have := sum_norm_meas (N := N) hN hA (y μ)
      rw [h0, norm_zero, zero_pow two_ne_zero, ← h0] at this
      intro ω
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp this ω (Finset.mem_univ ω)
    simp_rw [hz]; simp [h0]
  · have hpos' : 0 < ‖y μ‖ ^ 2 := by positivity
    have hval : (⟪y μ, A i (y μ)⟫_ℂ).re = μ * ‖y μ‖ ^ 2 := by
      rw [hy, inner_smul_right, inner_self_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    have b0 := hpos (y μ)
    have b1 := hle (y μ)
    rw [hval] at b0 b1
    have m0 : 0 ≤ μ := nonneg_of_mul_nonneg_left b0 hpos'
    have m1 : μ ≤ 1 := by
      by_contra h; push Not at h; nlinarith
    exact sum_read_err hN hA hc (hy μ) m0 m1

/-- Bilinear averages over the outcomes are averages over the group elements. -/
lemma sum_inner_meas [CompleteSpace E] {A : I → E →L[ℂ] E} (S : E →L[ℂ] E) (φ : E) :
    ∑ ω : I → ZMod N, ⟪S (meas A ω φ), meas A ω φ⟫_ℂ =
      ∑ a : I → ZMod N, ((wt a ^ 2 : ℝ) : ℂ) * ⟪S (expI (gen A a) φ), expI (gen A a) φ⟫_ℂ := by
  unfold meas
  simp_rw [map_four]
  rw [sum_inner_four]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  push_cast; ring

lemma inner_expI [CompleteSpace E] {X : E →L[ℂ] E} (hX : IsSelfAdjoint X) (φ χ : E) :
    ⟪expI X φ, expI X χ⟫_ℂ = ⟪φ, χ⟫_ℂ := by
  have h := (Unitary.mem_iff.mp (expI_mem_unitary hX)).1
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply]
  change ⟪φ, (star (expI X) * expI X) χ⟫_ℂ = _
  rw [h]; rfl

/-- An operator that commutes with everything measured keeps its average. -/
theorem sum_inner_meas_comm [CompleteSpace E] {A : I → E →L[ℂ] E} (hN : 2 ≤ N)
    (hA : ∀ i, IsSelfAdjoint (A i)) {S : E →L[ℂ] E} (hS : ∀ i, Commute S (A i)) (φ : E) :
    ∑ ω : I → ZMod N, ⟪S (meas A ω φ), meas A ω φ⟫_ℂ = ⟪S φ, φ⟫_ℂ := by
  rw [sum_inner_meas]
  have h1 : ∀ a : I → ZMod N, ⟪S (expI (gen A a) φ), expI (gen A a) φ⟫_ℂ = ⟪S φ, φ⟫_ℂ := by
    intro a
    have := congrArg (fun T : E →L[ℂ] E => T φ) (commute_expI (commute_gen hS a)).eq
    change S (expI (gen A a) φ) = expI (gen A a) (S φ) at this
    rw [this, inner_expI (gen_selfAdjoint hA a)]
  simp_rw [h1]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_wt_sq hN, Complex.ofReal_one, one_mul]

/-- A contraction that commutes with a nearby generator has nearly the same expectation after the
evolution. -/
lemma norm_inner_expI_sub_le [CompleteSpace E] {X X₀ S : E →L[ℂ] E} (hX : IsSelfAdjoint X)
    (hX₀ : IsSelfAdjoint X₀) (hS : ‖S‖ ≤ 1) (hc : Commute S X₀) {ε : ℝ} (hε : ‖X - X₀‖ ≤ ε) (φ : E) :
    ‖⟪S (expI X φ), expI X φ⟫_ℂ - ⟪S φ, φ⟫_ℂ‖ ≤ 2 * ε * ‖φ‖ ^ 2 := by
  have h0 : ⟪S (expI X₀ φ), expI X₀ φ⟫_ℂ = ⟪S φ, φ⟫_ℂ := by
    have := congrArg (fun T : E →L[ℂ] E => T φ) (commute_expI hc).eq
    change S (expI X₀ φ) = expI X₀ (S φ) at this
    rw [this, inner_expI hX₀]
  have hd : ‖expI X φ - expI X₀ φ‖ ≤ ε * ‖φ‖ := by
    have h1 := ContinuousLinearMap.le_opNorm (expI X - expI X₀) φ
    exact h1.trans (mul_le_mul_of_nonneg_right ((norm_expI_sub_le hX hX₀).trans hε) (norm_nonneg _))
  have hS' : ∀ χ, ‖S χ‖ ≤ ‖χ‖ := fun χ =>
    (ContinuousLinearMap.le_opNorm S χ).trans (mul_le_of_le_one_left (norm_nonneg _) hS)
  have e : ⟪S (expI X φ), expI X φ⟫_ℂ - ⟪S φ, φ⟫_ℂ =
      ⟪S (expI X φ - expI X₀ φ), expI X φ⟫_ℂ + ⟪S (expI X₀ φ), expI X φ - expI X₀ φ⟫_ℂ := by
    rw [← h0, map_sub, inner_sub_left, inner_sub_right]; ring
  rw [e]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (S (expI X φ - expI X₀ φ)) (expI X φ)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (S (expI X₀ φ)) (expI X φ - expI X₀ φ)
  have h3 := (hS' (expI X φ - expI X₀ φ)).trans hd
  have h4 := hS' (expI X₀ φ)
  rw [norm_expI_apply hX] at h1
  rw [norm_expI_apply hX₀] at h4
  have hφ := norm_nonneg φ
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ε * ‖φ‖ * ‖φ‖ + ‖φ‖ * (ε * ‖φ‖) := by
        refine add_le_add (h1.trans (mul_le_mul_of_nonneg_right h3 hφ)) (h2.trans ?_)
        exact mul_le_mul h4 hd (norm_nonneg _) hφ
    _ = _ := by ring

/-- The averaged expectation of a contraction moves by at most twice the size of the part of the
generators that does not commute with it. -/
theorem norm_sum_inner_meas_sub_le [CompleteSpace E] {A : I → E →L[ℂ] E} (hN : 2 ≤ N)
    (hA : ∀ i, IsSelfAdjoint (A i)) {S : E →L[ℂ] E} (hS : ‖S‖ ≤ 1) {ε : ℝ}
    (hX : ∀ a : I → ZMod N, ∃ X₀ : E →L[ℂ] E, IsSelfAdjoint X₀ ∧ Commute S X₀ ∧ ‖gen A a - X₀‖ ≤ ε)
    (φ : E) :
    ‖∑ ω : I → ZMod N, ⟪S (meas A ω φ), meas A ω φ⟫_ℂ - ⟪S φ, φ⟫_ℂ‖ ≤ 2 * ε * ‖φ‖ ^ 2 := by
  have h1 : ⟪S φ, φ⟫_ℂ = ∑ a : I → ZMod N, ((wt a ^ 2 : ℝ) : ℂ) * ⟪S φ, φ⟫_ℂ := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_wt_sq hN, Complex.ofReal_one, one_mul]
  rw [sum_inner_meas, h1, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ a : I → ZMod N, wt a ^ 2 * (2 * ε * ‖φ‖ ^ 2) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        obtain ⟨X₀, h2, h3, h4⟩ := hX a
        exact mul_le_mul_of_nonneg_left
          (norm_inner_expI_sub_le (gen_selfAdjoint hA a) h2 hS h3 h4 φ) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, sum_wt_sq hN, one_mul]

end HubbardCoexistence.Phys.PhaseMeasure
