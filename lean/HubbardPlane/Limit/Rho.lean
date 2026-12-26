-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Pair.Defs

/-! # The correction `ρ`

`Φ₀(p) = (θ / 2)^{1/2} (p - ρ(p))` with `ρ(p) = p` in the unit disk and `ρ(p) = p |p|⁻⁴` outside. So `|ρ| ≤ 1`, and
`|ρ(p)| = |p|⁻³` outside of the disk. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open MeasureTheory

open Classical in
/-- `ρ(p) = p` for `|p| < 1` and `ρ(p) = p |p|⁻⁴` for `|p| ≥ 1`. -/
def rho (p : Mom 2) : Mom 2 := if 1 ≤ ‖p‖ then (1 / ‖p‖ ^ 4) • p else p

theorem rho_out {p : Mom 2} (h : 1 ≤ ‖p‖) : rho p = (1 / ‖p‖ ^ 4) • p := by simp [rho, h]

theorem rho_in {p : Mom 2} (h : ¬ 1 ≤ ‖p‖) : rho p = p := by simp [rho, h]

theorem Phi0_rho (θ : ℝ) (p : Mom 2) : Phi0 θ p = Real.sqrt (θ / 2) • (p - rho p) := by
  by_cases h : 1 ≤ ‖p‖
  · rw [rho_out h, Phi0, ite_eq_left h]; module
  · rw [rho_in h, Phi0, ite_eq_right h, sub_self, smul_zero]

/-- Outside of the disk `|ρ(p)| = |p|⁻³`. -/
theorem norm_rho_out {p : Mom 2} (h : 1 ≤ ‖p‖) : ‖rho p‖ = 1 / ‖p‖ ^ 3 := by
  have h0 : 0 < ‖p‖ := by linarith
  rw [rho_out h, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem norm_rho_le_one (p : Mom 2) : ‖rho p‖ ≤ 1 := by
  by_cases h : 1 ≤ ‖p‖
  · rw [norm_rho_out h, div_le_one (by positivity)]
    exact one_le_pow₀ h
  · rw [rho_in h]; linarith

theorem measurable_rho : Measurable rho := by
  classical
  have h : Measurable fun p : Mom 2 => (1 / ‖p‖ ^ 4) • p :=
    (measurable_const.div (measurable_norm.pow_const 4)).smul measurable_id
  have e : rho = fun p => if 1 ≤ ‖p‖ then (1 / ‖p‖ ^ 4) • p else p := by
    funext p
    by_cases hp : 1 ≤ ‖p‖
    · rw [rho_out hp, ite_eq_left hp]
    · rw [rho_in hp, ite_eq_right hp]
  rw [e]
  exact Measurable.ite (measurableSet_le measurable_const measurable_norm) h measurable_id

/-- `ρ` is small far from the origin. -/
theorem norm_rho_small {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {p : Mom 2} (hp : 1 / ε ≤ ‖p‖) : ‖rho p‖ ≤ ε := by
  have h1 : 1 ≤ ‖p‖ := le_trans (by rw [le_div_iff₀ hε]; linarith) hp
  have h2 : ‖p‖ ≤ ‖p‖ ^ 3 := by nlinarith [mul_le_mul h1 h1 (by norm_num) (by linarith)]
  have h3 : 1 ≤ ε * ‖p‖ := by rw [div_le_iff₀ hε] at hp; linarith
  rw [norm_rho_out h1, div_le_iff₀ (by positivity)]
  nlinarith

end HubbardPlane
