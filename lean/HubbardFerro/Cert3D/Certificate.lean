-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.Reduce
public import HubbardFerro.Cert3D.TwoRadii
public import HubbardFerro.Cert3D.Exact
public import HubbardFerro.Cert3D.Middle

/-! # Proposition 5.5 -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory

private lemma gInt_eq (κ : ℝ) : gInt κ = ∫⁻ z in dSet κ, ENNReal.ofReal (phi z.1 z.2 (κ ^ 2)) := rfl

attribute [local irreducible] phi pPart gInt pInt

private lemma cert_bound {F : Mom 3 → ℝ} (hF : Measurable F) (h0 : ∀ p, 0 ≤ F p) {B : ℝ} (hB : 0 ≤ B)
    (hl : ∫⁻ p, ENNReal.ofReal (F p) ≤ ENNReal.ofReal B) : Integrable F ∧ ∫ p, F p ≤ B := by
  constructor
  · refine ⟨hF.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)]
    exact hl.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hF.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hB hl

private lemma cert_measurable (K : Mom 3) : Measurable fun p : Mom 3 => phi (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) := by
  have m1 : Measurable fun p : Mom 3 => ‖p‖ ^ 2 := measurable_norm.pow_const 2
  have m2 : Measurable fun p : Mom 3 => ‖p + K‖ ^ 2 := (measurable_id.add_const K).norm.pow_const 2
  exact (measurable_phi (‖K‖ ^ 2)).comp (m1.prodMk m2)

/-- The integral of `phi` over the momenta. -/
private lemma cert_phi (K : Mom 3) (hK : K ≠ 0) (r : ℝ) (hr : 0 ≤ r) (hg : gInt ‖K‖ ≤ ENNReal.ofReal r) :
    Integrable (fun p : Mom 3 => phi (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2)) ∧
    ∫ p : Mom 3, phi (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) ≤ Real.pi / (2 * ‖K‖) * r := by
  have hq : 0 ≤ Real.pi / (2 * ‖K‖) := by positivity
  refine cert_bound (cert_measurable K) (phi_nonneg K) (mul_nonneg hq hr) ?_
  have h := two_radii (fun z => ENNReal.ofReal (phi z.1 z.2 (‖K‖ ^ 2))) (measurable_phi (‖K‖ ^ 2)).ennreal_ofReal K hK
  refine (le_of_eq h).trans ?_
  rw [ENNReal.ofReal_mul hq]
  refine mul_le_mul' le_rfl (le_trans (le_of_eq ?_) hg)
  exact (gInt_eq _).symm

/-- The integral of `β₀`, without the factor of the measure. -/
private lemma cert_beta (K : Mom 3) (hK : K ≠ 0) (r : ℝ) (hr : 0 ≤ r) (hg : gInt ‖K‖ ≤ ENNReal.ofReal r) :
    Integrable (beta0 K) ∧ Real.pi / (2 * ‖K‖) * (pInt ‖K‖ - r) ≤ ∫ p, beta0 K p := by
  obtain ⟨i1, e1⟩ := integral_pPart K hK
  obtain ⟨i2, e2⟩ := cert_phi K hK r hr hg
  have e : beta0 K = fun p => pPart (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) - phi (‖p‖ ^ 2) (‖p + K‖ ^ 2) (‖K‖ ^ 2) :=
    funext fun p => beta0_eq K p
  rw [e]
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, e1, mul_sub]
  exact sub_le_sub_left e2 _

private lemma cert_integral : ∃ c : ℝ, 0 < c ∧ ∀ K : Mom 3, K ≠ 0 → Integrable (beta0 K) ∧
    Real.pi / (2 * ‖K‖) * (c * ‖K‖ ^ 3 * min 1 (‖K‖⁻¹ ^ 2)) ≤ ∫ p, beta0 K p := by
  obtain ⟨c₀, hc₀, H⟩ := gInt_all
  refine ⟨min c₀ (1 / 3), by positivity, ?_⟩
  intro K hK
  have hn : 0 < ‖K‖ := norm_pos_iff.mpr hK
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ‖K‖ ^ 3 * min 1 (‖K‖⁻¹ ^ 2) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hr : 0 ≤ pInt ‖K‖ - min c₀ (1 / 3) * m := by
    have h1 := pInt_lower ‖K‖ hn
    have h2 : min c₀ (1 / 3) * m ≤ 1 / 3 * m := mul_le_mul_of_nonneg_right (min_le_right _ _) hm0.le
    rw [mul_assoc, ← hm] at h1
    linarith
  have hg : gInt ‖K‖ ≤ ENNReal.ofReal (pInt ‖K‖ - min c₀ (1 / 3) * m) := by
    refine (H ‖K‖ hn).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : min c₀ (1 / 3) * m ≤ c₀ * m := mul_le_mul_of_nonneg_right (min_le_left _ _) hm0.le
    rw [mul_assoc, ← hm]
    linarith
  obtain ⟨h1, h2⟩ := cert_beta K hK _ hr hg
  refine ⟨h1, ?_⟩
  rw [sub_sub_cancel, hm] at h2
  rw [mul_assoc (min c₀ (1 / 3))]
  exact h2

/-- **Proposition 5.5.** There is `h₀ > 0` such that `Ξ̄(K) ≥ h₀ min(1, |K|⁻²)` for all `K ≠ 0`, and the integral
that defines `Ξ̄(K)` converges. -/
theorem prop_5_5 : ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ K : Mom 3, K ≠ 0 →
    Integrable (beta0 K) (momMeasure 3) ∧ h₀ * min 1 (‖K‖⁻¹ ^ 2) ≤ Hfun K := by
  obtain ⟨c, hc, H⟩ := cert_integral
  have hp : 0 < Real.pi := Real.pi_pos
  refine ⟨3 * c / 8, by positivity, ?_⟩
  intro K hK
  obtain ⟨h1, h2⟩ := H K hK
  have hn : 0 < ‖K‖ := norm_pos_iff.mpr hK
  have h8 : 0 ≤ ((2 * Real.pi) ^ 3)⁻¹ := by positivity
  refine ⟨h1.smul_measure ENNReal.ofReal_ne_top, ?_⟩
  have hint : ∫ p, beta0 K p ∂momMeasure 3 = ((2 * Real.pi) ^ 3)⁻¹ * ∫ p, beta0 K p := by
    unfold momMeasure
    rw [integral_smul_measure, ENNReal.toReal_ofReal h8, smul_eq_mul]
  unfold Hfun J0
  rw [hint, le_div_iff₀ (by positivity)]
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / 2 * ((2 * Real.pi) ^ 3)⁻¹ by positivity)
  refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq (by ring)))
  field_simp
  ring

end HubbardFerro.Cert3D
