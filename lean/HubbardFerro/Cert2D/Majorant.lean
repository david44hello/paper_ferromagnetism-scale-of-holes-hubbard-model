-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.Angle

/-! # The integral of the majorant over a column

The majorant is `c₀ + c₁ A + c₂ B + c₃ A B + g W²`. The mean value of `B` over the angle is `A + k`, that of `W²` is `2 A k`. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open MeasureTheory Set
open scoped ENNReal

/-- The majorant. -/
def majF (c₀ c₁ c₂ c₃ g k A B : ℝ) : ℝ := c₀ + c₁ * A + c₂ * B + c₃ * (A * B) + g * w2 A B k

/-- An antiderivative of the mean value over the angle. -/
def majP (c₀ c₁ c₂ c₃ g k A : ℝ) : ℝ :=
  c₀ * A + c₁ * (A ^ 2 / 2) + c₂ * (A ^ 2 / 2 + k * A) + c₃ * (A ^ 3 / 3 + k * (A ^ 2 / 2)) + g * (k * A ^ 2)

theorem le_of_deriv {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hd : ∀ x, HasDerivAt F (f x) x)
    (h0 : ∀ x ∈ Ioo a b, 0 ≤ f x) : F a ≤ F b := by
  have hc : ContinuousOn F (Icc a b) := fun x _ => (hd x).continuousAt.continuousWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hc (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  intro x hx
  rw [interior_Icc] at hx
  rw [(hd x).deriv]; exact h0 x hx

/-- The pairs of squared radii belong to the domain `W² ≥ 0`. -/
theorem w2_nonneg (K p : Mom 2) : 0 ≤ w2 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
  have h1 := norm_add_sq_real p K
  have h2 := abs_real_inner_le_norm p K
  have h3 : inner ℝ p K ^ 2 ≤ (‖p‖ * ‖K‖) ^ 2 := by
    rw [← sq_abs (inner ℝ p K)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have e : w2 (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) = 4 * ((‖p‖ * ‖K‖) ^ 2 - inner ℝ p K ^ 2) := by
    unfold w2; rw [h1]; ring
  rw [e]; linarith

theorem measurable_w2 (k : ℝ) : Measurable fun z : ℝ × ℝ => w2 z.1 z.2 k := by unfold w2; fun_prop

theorem measurable_majF (c₀ c₁ c₂ c₃ g k : ℝ) : Measurable fun z : ℝ × ℝ => majF c₀ c₁ c₂ c₃ g k z.1 z.2 := by
  unfold majF w2; fun_prop

theorem lint_majorant (K : Mom 2) {a₀ a₁ c₀ c₁ c₂ c₃ g : ℝ} (ha : 0 ≤ a₀) (hab : a₀ < a₁)
    (h0 : ∀ A ∈ Ioo a₀ a₁, ∀ B, 0 ≤ w2 A B (‖K‖ ^ 2) → 0 ≤ majF c₀ c₁ c₂ c₃ g (‖K‖ ^ 2) A B) :
    ∫⁻ p in colS a₀ a₁, ENNReal.ofReal (majF c₀ c₁ c₂ c₃ g (‖K‖ ^ 2) (‖p‖ ^ 2) (‖p + K‖ ^ 2)) =
      ENNReal.ofReal (Real.pi * (majP c₀ c₁ c₂ c₃ g (‖K‖ ^ 2) a₁ - majP c₀ c₁ c₂ c₃ g (‖K‖ ^ 2) a₀)) := by
  have hpi := Real.pi_pos
  obtain ⟨k, hk⟩ : ∃ k, k = ‖K‖ ^ 2 := ⟨_, rfl⟩
  -- the integrand is not negative for every angle
  have hn : ∀ A ∈ Ioo a₀ a₁, ∀ ψ : ℝ, 0 ≤ majF c₀ c₁ c₂ c₃ g k A (bAng ‖K‖ A ψ) := by
    intro A hA ψ
    rw [hk]
    refine h0 A hA _ ?_
    rw [w2_bAng (ha.trans hA.1.le)]
    positivity
  have h1 := lint_col K (a₁ := a₁) ha (measurable_majF c₀ c₁ c₂ c₃ g k).ennreal_ofReal
  rw [← hk]
  rw [h1]
  have h2 : ∀ A ∈ Ioo a₀ a₁, ∫⁻ ψ in Ioo 0 Real.pi, ENNReal.ofReal (majF c₀ c₁ c₂ c₃ g k A (bAng ‖K‖ A ψ)) =
      ENNReal.ofReal (Real.pi * (c₀ + c₁ * A + c₂ * (A + k) + c₃ * (A * (A + k)) + g * (2 * k * A))) ∧
      0 ≤ Real.pi * (c₀ + c₁ * A + c₂ * (A + k) + c₃ * (A * (A + k)) + g * (2 * k * A)) := by
    intro A hA
    have hA0 : 0 < A := lt_of_le_of_lt ha hA.1
    have hs : √A ^ 2 = A := Real.sq_sqrt hA0.le
    obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun ψ => (c₀ + c₁ * A + c₂ * (A + k) + c₃ * (A * (A + k))) * ψ
      + (c₂ + c₃ * A) * (2 * (√A * ‖K‖)) * Real.sin ψ + g * (2 * k * A) * (ψ - Real.sin ψ * Real.cos ψ) := ⟨_, rfl⟩
    have hd : ∀ ψ, HasDerivAt F (majF c₀ c₁ c₂ c₃ g k A (bAng ‖K‖ A ψ)) ψ := by
      intro ψ
      have d1 := (hasDerivAt_id ψ).const_mul (c₀ + c₁ * A + c₂ * (A + k) + c₃ * (A * (A + k)))
      have d2 := (Real.hasDerivAt_sin ψ).const_mul ((c₂ + c₃ * A) * (2 * (√A * ‖K‖)))
      have d3 := ((hasDerivAt_id ψ).sub ((Real.hasDerivAt_sin ψ).mul (Real.hasDerivAt_cos ψ))).const_mul (g * (2 * k * A))
      have d := (d1.add d2).add d3
      rw [hF]
      refine HasDerivAt.congr_deriv d ?_
      unfold majF
      rw [hk, w2_bAng hA0.le]
      have h3 := Real.sin_sq_add_cos_sq ψ
      unfold bAng
      have e : (2 * (√A * ‖K‖) * Real.sin ψ) ^ 2 = 4 * A * ‖K‖ ^ 2 * Real.sin ψ ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, hs]; ring
      rw [e]
      linear_combination (-(g * (2 * ‖K‖ ^ 2 * A))) * h3
    have hle := le_of_deriv hpi.le hd (fun ψ _ => hn A hA ψ)
    have hc : ContinuousOn F (Icc 0 Real.pi) := fun x _ => (hd x).continuousAt.continuousWithinAt
    have hv : F Real.pi - F 0 = Real.pi * (c₀ + c₁ * A + c₂ * (A + k) + c₃ * (A * (A + k)) + g * (2 * k * A)) := by
      rw [hF]; simp only [Real.sin_pi, Real.sin_zero]; ring
    rw [lint_ftc hpi.le hc (fun x _ => hd x) (fun ψ _ => hn A hA ψ), hv]
    exact ⟨rfl, by rw [← hv]; linarith⟩
  rw [setLIntegral_congr_fun measurableSet_Ioo (fun A hA => (h2 A hA).1)]
  have hd : ∀ A, HasDerivAt (fun A => Real.pi * majP c₀ c₁ c₂ c₃ g k A)
      (Real.pi * (c₀ + c₁ * A + c₂ * (A + k) + c₃ * (A * (A + k)) + g * (2 * k * A))) A := by
    intro A
    unfold majP
    have p1 := hasDerivAt_id A
    have p2 := hasDerivAt_pow 2 A
    have p3 := hasDerivAt_pow 3 A
    have d := ((((p1.const_mul c₀).add ((p2.div_const 2).const_mul c₁)).add
      (((p2.div_const 2).add (p1.const_mul k)).const_mul c₂)).add
      (((p3.div_const 3).add ((p2.div_const 2).const_mul k)).const_mul c₃)).add ((p2.const_mul k).const_mul g)
    refine HasDerivAt.congr_deriv (d.const_mul Real.pi) ?_
    norm_num; ring
  rw [lint_ftc hab.le (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x) (fun A hA => (h2 A hA).2)]
  congr 1; ring

end HubbardFerro.Cert2D
