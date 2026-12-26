-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib

/-! # The unitary group of a bounded self-adjoint operator -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Measurement

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `exp (i X)`. -/
def expI (X : E →L[ℂ] E) : E →L[ℂ] E := NormedSpace.exp (Complex.I • X)

lemma expI_mem_unitary {X : E →L[ℂ] E} (hX : IsSelfAdjoint X) : expI X ∈ unitary (E →L[ℂ] E) := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (hX.smul_mem_skewAdjoint Complex.conj_I)

lemma norm_expI_apply {X : E →L[ℂ] E} (hX : IsSelfAdjoint X) (ξ : E) : ‖expI X ξ‖ = ‖ξ‖ := by
  have h := (Unitary.mem_iff.mp (expI_mem_unitary hX)).1
  have h2 : ⟪expI X ξ, expI X ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply]
    change ⟪ξ, (star (expI X) * expI X) ξ⟫_ℂ = _
    rw [h]; rfl
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
  have h3 : ‖expI X ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by exact_mod_cast h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h3

lemma norm_expI_le {X : E →L[ℂ] E} (hX : IsSelfAdjoint X) : ‖expI X‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by rw [norm_expI_apply hX, one_mul]

lemma expI_add {X Y : E →L[ℂ] E} (h : Commute X Y) : expI (X + Y) = expI X * expI Y := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold expI
  rw [smul_add, NormedSpace.exp_add_of_commute ((h.smul_left _).smul_right _)]

lemma commute_expI {Z X : E →L[ℂ] E} (h : Commute Z X) : Commute Z (expI X) :=
  (h.smul_right _).exp_right

lemma expI_conj {S S' : E →L[ℂ] E} (h1 : S * S' = 1) (h2 : S' * S = 1) (X : E →L[ℂ] E) :
    expI (S * X * S') = S * expI X * S' := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  have := NormedSpace.exp_units_conj (⟨S, S', h1, h2⟩ : (E →L[ℂ] E)ˣ) (Complex.I • X)
  unfold expI
  refine Eq.trans ?_ this
  congr 1
  change _ = S * (Complex.I • X) * S'
  rw [mul_smul_comm, smul_mul_assoc]

/-- On an eigenvector the exponential acts as a phase. -/
lemma expI_apply_eigen {X : E →L[ℂ] E} {φ : E} {μ : ℝ} (h : X φ = (μ : ℂ) • φ) :
    expI X φ = Complex.exp (μ * Complex.I) • φ := by
  have h1 : ∀ n : ℕ, ((Complex.I • X) ^ n) φ = (μ * Complex.I) ^ n • φ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, smul_apply, h,
        smul_smul, smul_smul]
      congr 1; ring
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Complex.I • X)).mapL
    (ContinuousLinearMap.apply ℂ E φ)
  have h3 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((μ : ℂ) * Complex.I)).smul_const φ
  have h4 : (fun n : ℕ => (ContinuousLinearMap.apply ℂ E φ) ((n.factorial : ℂ)⁻¹ • (Complex.I • X) ^ n)) =
      fun n : ℕ => ((n.factorial : ℂ)⁻¹ • ((μ : ℂ) * Complex.I) ^ n) • φ := by
    funext n
    simp only [map_smul, ContinuousLinearMap.apply_apply, h1, smul_smul, smul_eq_mul]
  rw [h4] at h2
  rw [Complex.exp_eq_exp_ℂ]
  exact h2.unique h3

/-- The exponentials of two self-adjoint operators differ by at most the difference of the operators. -/
lemma norm_expI_sub_le {X Y : E →L[ℂ] E} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    ‖expI X - expI Y‖ ≤ ‖X - Y‖ := by
  let f : ℝ → (E →L[ℂ] E) := fun t =>
    NormedSpace.exp (t • (Complex.I • X)) * NormedSpace.exp ((1 - t) • (Complex.I • Y))
  let f' : ℝ → (E →L[ℂ] E) := fun t =>
    NormedSpace.exp (t • (Complex.I • X)) * (Complex.I • (X - Y)) *
      NormedSpace.exp ((1 - t) • (Complex.I • Y))
  have hd : ∀ t, HasDerivAt f (f' t) t := by
    intro t
    have a1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • X) t
    have a2 : HasDerivAt (fun u : ℝ => NormedSpace.exp ((1 - u) • (Complex.I • Y)))
        (-((Complex.I • Y) * NormedSpace.exp ((1 - t) • (Complex.I • Y)))) t := by
      have := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • Y) (1 - t)).scomp t
        ((hasDerivAt_id t).const_sub 1)
      refine HasDerivAt.congr_deriv (f := fun u : ℝ => NormedSpace.exp ((1 - u) • (Complex.I • Y))) this ?_
      simp
    refine (a1.mul a2).congr_deriv ?_
    simp only [f']
    rw [smul_sub]
    noncomm_ring
  have hu : ∀ (Z : E →L[ℂ] E) (t : ℝ), IsSelfAdjoint Z → ‖NormedSpace.exp (t • (Complex.I • Z))‖ ≤ 1 := by
    intro Z t hZ
    have hsa : IsSelfAdjoint (t • Z) := IsSelfAdjoint.smul (IsSelfAdjoint.all t) hZ
    have := norm_expI_le hsa
    unfold expI at this
    rwa [smul_comm] at this
  have hb : ∀ t, ‖f' t‖ ≤ ‖X - Y‖ := by
    intro t
    calc ‖f' t‖ ≤ ‖NormedSpace.exp (t • (Complex.I • X))‖ * ‖Complex.I • (X - Y)‖ *
          ‖NormedSpace.exp ((1 - t) • (Complex.I • Y))‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖Complex.I • (X - Y)‖ * 1 := by
          gcongr
          · exact hu X t hX
          · exact hu Y _ hY
      _ = ‖X - Y‖ := by rw [norm_smul]; simp
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := f) (f' := f') (C := ‖X - Y‖)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t)
  simpa [f, expI] using this

end HubbardCoexistence.Phys.Measurement
