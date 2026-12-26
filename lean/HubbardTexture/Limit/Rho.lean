-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Pair.Certificate
public import HubbardTexture.Texture.Defs

/-! # The correction `ρ(p) = Φ₀(p) - √θ p`

It is bounded, and at most `√θ |p|⁻³` for `|p| ≥ 1`. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory

/-- `ρ(p) = Φ₀(p) - √θ p`. -/
def rho (p : Mom 3) : Mom 3 := Phi0 p - Real.sqrt theta0 • p

theorem measurable_rho : Measurable rho := by
  have hxi : Measurable xi := by
    unfold xi
    apply Measurable.ite
    · exact measurableSet_Ici
    · fun_prop
    · fun_prop
  have hlin : Measurable (fun p : Mom 3 => Real.sqrt theta0 • p) := by
    exact (continuous_id.const_smul (Real.sqrt theta0)).measurable
  change Measurable (fun p : Mom 3 =>
    (xi ‖p‖ / ‖p‖) • p - Real.sqrt theta0 • p)
  exact (((hxi.comp measurable_norm).div measurable_norm).smul measurable_id).sub hlin

private theorem rho_norm_radial (p : Mom 3) :
    ‖rho p‖ = |xi ‖p‖ - Real.sqrt theta0 * ‖p‖| := by
  by_cases hp : p = 0
  · subst p
    norm_num [rho, Phi0, xi]
  · have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
    calc
      ‖rho p‖ =
          |xi ‖p‖ / ‖p‖ - Real.sqrt theta0| * ‖p‖ := by
        rw [rho, Phi0, ← sub_smul, norm_smul, Real.norm_eq_abs]
      _ = |(xi ‖p‖ / ‖p‖ - Real.sqrt theta0) * ‖p‖| := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg p)]
      _ = |xi ‖p‖ - Real.sqrt theta0 * ‖p‖| := by
        congr 1
        field_simp [hn] <;> ring

private theorem rho_xi_inside (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |xi r - Real.sqrt theta0 * r| ≤ (Real.sqrt theta0 + 0.195) * r := by
  have hxi : xi r = -0.195 * r * Real.sqrt (1 - r ^ 2) := by
    unfold xi
    split_ifs with h
    · have heq : r = 1 := le_antisymm hr1 h
      subst r
      norm_num
    · rfl
  have hs1 : Real.sqrt (1 - r ^ 2) ≤ 1 := by
    have hh : 1 - r ^ 2 ≤ (1 : ℝ) := by
      nlinarith only [sq_nonneg r]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hh
  have hn :
      -0.195 * r * Real.sqrt (1 - r ^ 2) - Real.sqrt theta0 * r ≤ 0 := by
    have hprod : 0 ≤ r * Real.sqrt (1 - r ^ 2) :=
      mul_nonneg hr0 (Real.sqrt_nonneg _)
    have htheta : 0 ≤ Real.sqrt theta0 * r :=
      mul_nonneg (Real.sqrt_nonneg _) hr0
    nlinarith only [hprod, htheta]
  rw [hxi, abs_of_nonpos hn]
  have hprodle := mul_le_mul_of_nonneg_left hs1 hr0
  nlinarith only [hprodle]

/-- Inside of the ball `|ρ(p)| = (√θ + 0.195 (1 - |p|²)^{1/2}) |p|`. -/
theorem norm_rho_inside (p : Mom 3) (hp : ‖p‖ ≤ 1) :
    ‖rho p‖ ≤ (Real.sqrt theta0 + 0.195) * ‖p‖ := by
  rw [rho_norm_radial p]
  exact rho_xi_inside ‖p‖ (norm_nonneg p) hp

private theorem rho_polynomial_bounds (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ 1 + v / 2 - 0.5355 * v ^ 2 ∧
      (1 - v) * (1 + v / 2 - 0.5355 * v ^ 2) ^ 2 ≤ 1 ∧
      (1 - v ^ 2) ^ 2 ≤
        (1 - v) * (1 + v / 2 - 0.5355 * v ^ 2) ^ 2 := by
  have hv2le : v ^ 2 ≤ v := by
    nlinarith only [mul_nonneg hv0 (sub_nonneg.mpr hv1)]
  have hv2one : v ^ 2 ≤ 1 := hv2le.trans hv1
  have hv32 : v ^ 3 ≤ v ^ 2 := by
    nlinarith only [mul_nonneg (pow_nonneg hv0 2) (sub_nonneg.mpr hv1)]
  have hv42 : v ^ 4 ≤ v ^ 2 := by
    nlinarith only [hv32,
      mul_nonneg (pow_nonneg hv0 3) (sub_nonneg.mpr hv1)]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [hv0, hv2one]
  · nlinarith only [hv32, hv42, sq_nonneg v, pow_nonneg hv0 5]
  · have hbase :
        (1 - v) * (1 + v) ^ 2 ≤
          (1 + v / 2 - 0.5355 * v ^ 2) ^ 2 := by
      nlinarith only [sq_nonneg v, pow_nonneg hv0 3, pow_nonneg hv0 4]
    have hm := mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hv1)
    nlinarith only [hm]

private theorem rho_xi_outside (r : ℝ) (hr : 1 ≤ r) :
    |xi r - Real.sqrt theta0 * r| ≤ Real.sqrt theta0 / r ^ 3 := by
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hrne : r ≠ 0 := ne_of_gt hrpos
  have hr2ge : (1 : ℝ) ≤ r ^ 2 := by
    nlinarith only [hr, sq_nonneg (r - 1)]
  let v : ℝ := 1 / r ^ 2
  let g : ℝ := 1 + v / 2 - 0.5355 * v ^ 2
  have hv0 : 0 ≤ v := by
    dsimp [v]
    positivity
  have hv1 : v ≤ 1 := by
    dsimp [v]
    apply (div_le_iff₀ (pow_pos hrpos 2)).2
    nlinarith only [hr2ge]
  have hpoly := rho_polynomial_bounds v hv0 hv1
  have hg : 0 ≤ g := hpoly.1
  have hsqr :
      Real.sqrt ((1 - v) * g ^ 2) = Real.sqrt (1 - v) * g := by
    rw [Real.sqrt_mul (sub_nonneg.mpr hv1), Real.sqrt_sq hg]
  have hu : Real.sqrt (1 - v) * g ≤ 1 := by
    calc
      Real.sqrt (1 - v) * g = Real.sqrt ((1 - v) * g ^ 2) := hsqr.symm
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hpoly.2.1
      _ = 1 := Real.sqrt_one
  have hv2 : v ^ 2 ≤ 1 := by
    nlinarith only [hv1, mul_nonneg hv0 (sub_nonneg.mpr hv1)]
  have hl : 1 - v ^ 2 ≤ Real.sqrt (1 - v) * g := by
    calc
      1 - v ^ 2 = Real.sqrt ((1 - v ^ 2) ^ 2) :=
        (Real.sqrt_sq (sub_nonneg.mpr hv2)).symm
      _ ≤ Real.sqrt ((1 - v) * g ^ 2) := Real.sqrt_le_sqrt hpoly.2.2
      _ = Real.sqrt (1 - v) * g := hsqr
  have hg_eq : 1 + 1 / (2 * r ^ 2) - 0.5355 / r ^ 4 = g := by
    dsimp [g, v]
    field_simp [hrne] <;> ring
  have hr_sq : r ^ 2 - 1 = r ^ 2 * (1 - v) := by
    dsimp [v]
    field_simp [hrne] <;> ring
  have htheta : 0 ≤ theta0 := by
    norm_num [theta0]
  have hroot :
      Real.sqrt (theta0 * (r ^ 2 - 1)) =
        Real.sqrt theta0 * r * Real.sqrt (1 - v) := by
    rw [hr_sq, Real.sqrt_mul htheta, Real.sqrt_mul (sq_nonneg r),
      Real.sqrt_sq (le_of_lt hrpos)]
    ring
  have hxi :
      xi r = (Real.sqrt theta0 * r) * (Real.sqrt (1 - v) * g) := by
    rw [xi, ite_eq_left hr, hg_eq, hroot]
    ring
  have hA : 0 ≤ Real.sqrt theta0 * r :=
    mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hrpos)
  have hnonpos :
      (Real.sqrt theta0 * r) * (Real.sqrt (1 - v) * g) -
        Real.sqrt theta0 * r ≤ 0 := by
    apply sub_nonpos.mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hA
  calc
    |xi r - Real.sqrt theta0 * r| =
        (Real.sqrt theta0 * r) * (1 - Real.sqrt (1 - v) * g) := by
      rw [hxi, abs_of_nonpos hnonpos]
      ring
    _ ≤ (Real.sqrt theta0 * r) * v ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [hl]) hA
    _ = Real.sqrt theta0 / r ^ 3 := by
      dsimp [v]
      field_simp [hrne] <;> ring

/-- Outside of the ball `|ρ(p)| ≤ √θ |p|⁻³`. -/
theorem norm_rho_outside (p : Mom 3) (hp : 1 ≤ ‖p‖) :
    ‖rho p‖ ≤ Real.sqrt theta0 / ‖p‖ ^ 3 := by
  rw [rho_norm_radial p]
  exact rho_xi_outside ‖p‖ hp

theorem norm_rho_le_one (p : Mom 3) : ‖rho p‖ ≤ 1 := by
  have hs : Real.sqrt theta0 ≤ (0.6 : ℝ) := by
    calc
      Real.sqrt theta0 ≤ Real.sqrt ((0.6 : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by norm_num [theta0])
      _ = 0.6 := Real.sqrt_sq (by norm_num)
  by_cases hp : ‖p‖ ≤ 1
  · calc
      ‖rho p‖ ≤ (Real.sqrt theta0 + 0.195) * ‖p‖ :=
        norm_rho_inside p hp
      _ ≤ (Real.sqrt theta0 + 0.195) * 1 :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ 1 := by linarith only [hs]
  · have hp' : 1 ≤ ‖p‖ := le_of_lt (lt_of_not_ge hp)
    have h2 : (1 : ℝ) ≤ ‖p‖ ^ 2 := by
      nlinarith only [hp', sq_nonneg (‖p‖ - 1)]
    have h3 : (1 : ℝ) ≤ ‖p‖ ^ 3 := by
      calc
        1 = (1 : ℝ) * 1 := by norm_num
        _ ≤ ‖p‖ ^ 2 * ‖p‖ :=
          mul_le_mul h2 hp' (by norm_num) (sq_nonneg _)
        _ = ‖p‖ ^ 3 := by ring
    have hd : 0 < ‖p‖ ^ 3 := lt_of_lt_of_le zero_lt_one h3
    have hdiv : Real.sqrt theta0 / ‖p‖ ^ 3 ≤ Real.sqrt theta0 := by
      apply (div_le_iff₀ hd).2
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg theta0)
    calc
      ‖rho p‖ ≤ Real.sqrt theta0 / ‖p‖ ^ 3 := norm_rho_outside p hp'
      _ ≤ Real.sqrt theta0 := hdiv
      _ ≤ 1 := by linarith only [hs]

end HubbardTexture
