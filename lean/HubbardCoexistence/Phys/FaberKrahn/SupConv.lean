-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.FaberKrahn.BrunnMinkowski
import HubbardCoexistence.Phys.FreeDomain.Eig
import Mathlib

/-! # Sup-convolution and rearrangement -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.FaberKrahn

open MeasureTheory
open scoped NNReal ContDiff

variable {d : ℕ}

/-- Sup-convolution with a quadratic cost. -/
def supConv (ε : ℝ) (g : Space d → ℝ) (x : Space d) : ℝ := ⨆ y, (g y - ‖x - y‖ ^ 2 / (2 * ε))

/-! ### Balls about the origin -/

private theorem radius_le_of_volume_ball_le (hd : 1 ≤ d) {a b : ℝ} (hb : 0 ≤ b)
    (h : volume (Metric.ball (0 : Space d) a) ≤ volume (Metric.ball (0 : Space d) b)) : a ≤ b := by
  by_contra hab
  rw [not_le] at hab
  have hκ := FreeDomain.volume_unit_ball_pos (d := d)
  have h1 := ENNReal.toReal_mono measure_ball_lt_top.ne h
  rw [FreeDomain.volume_ball_toReal hd (hb.trans hab.le), FreeDomain.volume_ball_toReal hd hb] at h1
  have h2 : b ^ d < a ^ d := pow_lt_pow_left₀ hab hb (by omega)
  exact absurd h1 (not_le.2 (mul_lt_mul_of_pos_right h2 hκ))

private theorem exists_radius (hd : 1 ≤ d) {v : ENNReal} (hv : v ≠ ⊤) :
    ∃ r : ℝ, 0 ≤ r ∧ volume (Metric.ball (0 : Space d) r) = v := by
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  by_cases h0 : v = 0
  · exact ⟨0, le_rfl, by simp [h0]⟩
  have hκ := FreeDomain.volume_unit_ball_pos (d := d)
  set κ := (volume (Metric.ball (0 : Space d) 1)).toReal with hκdef
  have hV : 0 < v.toReal := ENNReal.toReal_pos h0 hv
  have hr : 0 < (v.toReal / κ) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨_, hr.le, ?_⟩
  rw [← ENNReal.toReal_eq_toReal_iff' measure_ball_lt_top.ne hv, FreeDomain.volume_ball_toReal hd hr.le,
    Real.rpow_inv_natCast_pow (by positivity) (by omega), ← hκdef]
  field_simp

/-- If the ball through each point of `S` has volume at most `v`, then `S` has volume at most `v`. -/
private theorem volume_le_of_balls (hd : 1 ≤ d) {S : Set (Space d)} {v : ENNReal}
    (h : ∀ x ∈ S, volume (Metric.ball (0 : Space d) ‖x‖) ≤ v) : volume S ≤ v := by
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  by_cases hv : v = ⊤
  · simp [hv]
  obtain ⟨r, hr, rfl⟩ := exists_radius hd hv
  have hS : S ⊆ Metric.closedBall 0 r := fun x hx => by
    rw [mem_closedBall_zero_iff]
    exact radius_le_of_volume_ball_le hd hr (h x hx)
  exact (measure_mono hS).trans (Measure.addHaar_closedBall_eq_addHaar_ball _ _ _).le

/-! ### Elementary properties of the sup-convolution -/

private theorem exists_bound {g : Space d → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∃ B, ∀ x, g x ≤ B := by
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hg
  exact ⟨B, fun x => (le_abs_self _).trans (hB x)⟩

private theorem supConv_bddAbove {g : Space d → ℝ} {B : ℝ} (hB : ∀ x, g x ≤ B) {ε : ℝ} (hε : 0 < ε)
    (x : Space d) : BddAbove (Set.range fun y => g y - ‖x - y‖ ^ 2 / (2 * ε)) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨y, rfl⟩
  have : 0 ≤ ‖x - y‖ ^ 2 / (2 * ε) := by positivity
  have := hB y
  change g y - ‖x - y‖ ^ 2 / (2 * ε) ≤ B
  linarith

private theorem le_supConv {g : Space d → ℝ} {B : ℝ} (hB : ∀ x, g x ≤ B) {ε : ℝ} (hε : 0 < ε) (x : Space d) :
    g x ≤ supConv ε g x := by
  have h := le_ciSup (supConv_bddAbove hB hε x) x
  simpa [supConv] using h

private theorem measurable_supConv {g : Space d → ℝ} {B : ℝ} (hB : ∀ x, g x ≤ B) {ε : ℝ} (hε : 0 < ε) :
    Measurable (supConv ε g) := by
  refine LowerSemicontinuous.measurable (lowerSemicontinuous_ciSup (supConv_bddAbove hB hε) fun y => ?_)
  refine Continuous.lowerSemicontinuous ?_
  fun_prop

/-! ### Superlevel sets -/

/-- The superlevel sets of the sup-convolution of the radially decreasing function are not larger. -/
private theorem volume_supConv_lt_le (hd : 1 ≤ d) {f g H : Space d → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgr : ∀ x y : Space d, ‖x‖ ≤ ‖y‖ → g y ≤ g x)
    (hV : ∀ t, 0 ≤ t → volume {x | t < g x} = volume {x | t < f x}) {ε : ℝ} (hε : 0 < ε)
    (hHf : ∀ x y, f y - ‖x - y‖ ^ 2 / (2 * ε) ≤ H x) {t : ℝ} (ht : 0 ≤ t) :
    volume {x | t < supConv ε g x} ≤ volume {x | t < H x} := by
  refine volume_le_of_balls hd fun x hx => ?_
  have hx' : t < ⨆ y, (g y - ‖x - y‖ ^ 2 / (2 * ε)) := hx
  obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup hx'
  have hball : ∀ (τ : ℝ) (z : Space d), τ < g z → Metric.ball (0 : Space d) ‖z‖ ⊆ {w | τ < g w} :=
    fun τ z hz w hw => hz.trans_le (hgr w z (mem_ball_zero_iff.1 hw).le)
  by_cases hxy : x = y
  · subst hxy
    refine (measure_mono (hball t x (by simpa using hy))).trans ?_
    rw [hV t ht]
    refine measure_mono fun w hw => ?_
    have := hHf w w
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero] at this
    exact lt_of_lt_of_le hw this
  have hs : 0 < ‖x - y‖ := norm_sub_pos_iff.2 hxy
  set s := ‖x - y‖ with hsdef
  set τ := t + s ^ 2 / (2 * ε) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hgy : τ < g y := by linarith
  have hfin : volume {w | τ < g w} ≠ ⊤ := by
    refine ((measure_mono fun w hw => ?_).trans_lt hgc.measure_lt_top).ne
    exact subset_tsupport g (Function.mem_support.2 (hτ0.trans_lt hw).ne')
  have hpos : volume {w | τ < g w} ≠ 0 :=
    ((isOpen_lt continuous_const hg).measure_pos volume ⟨y, hgy⟩).ne'
  obtain ⟨ρ, hρ, hρV⟩ := FreeDomain.exists_ball_volume hd hpos hfin
  have hyρ : ‖y‖ ≤ ρ :=
    radius_le_of_volume_ball_le hd hρ.le ((measure_mono (hball τ y hgy)).trans hρV.ge)
  have hxρ : ‖x‖ ≤ ρ + s := by
    have := norm_add_le (x - y) y
    rw [sub_add_cancel] at this
    linarith
  refine (measure_mono (Metric.ball_subset_ball hxρ)).trans ?_
  refine ball_enlargement hd (A := {w | τ < f w}) (isOpen_lt continuous_const hf) hρ hs
    ((hV τ hτ0).symm.trans hρV.symm) fun a ha w hw => ?_
  have h1 := hHf w a
  have h2 : ‖w - a‖ ^ 2 / (2 * ε) ≤ s ^ 2 / (2 * ε) := by
    rw [dist_eq_norm] at hw
    gcongr
  have h3 : τ < f a := ha
  change t < H w
  linarith

/-! ### Layer cake -/

private theorem lintegral_mono_of_superlevel {F G : Space d → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hF : AEMeasurable F) (hG : AEMeasurable G)
    (h : ∀ t, 0 < t → volume {x | t < F x} ≤ volume {x | t < G x}) :
    ∫⁻ x, ENNReal.ofReal (F x) ≤ ∫⁻ x, ENNReal.ofReal (G x) := by
  rw [lintegral_eq_lintegral_meas_lt volume (.of_forall hF0) hF,
    lintegral_eq_lintegral_meas_lt volume (.of_forall hG0) hG]
  exact setLIntegral_mono' measurableSet_Ioi fun t ht => h t ht

private theorem integral_eq_of_superlevel {F G : Space d → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hF : Continuous F) (hG : Continuous G)
    (h : ∀ t, 0 < t → volume {x | t < F x} = volume {x | t < G x}) : ∫ x, F x = ∫ x, G x := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hF0) hF.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hG0) hG.aestronglyMeasurable]
  congr 1
  exact le_antisymm
    (lintegral_mono_of_superlevel hF0 hG0 hF.aemeasurable hG.aemeasurable fun t ht => (h t ht).le)
    (lintegral_mono_of_superlevel hG0 hF0 hG.aemeasurable hF.aemeasurable fun t ht => (h t ht).ge)

/-! ### Main statements -/

/-- Among functions with the same distribution, the radially decreasing one has the smallest integral of the
sup-convolution. Here `H` is any integrable majorant of the sup-convolution of `f`. -/
theorem supConv_rearrangement (hd : 1 ≤ d) {f g : Space d → ℝ} {K : ℝ≥0} (hf0 : ∀ x, 0 ≤ f x)
    (hfL : LipschitzWith K f) (hfc : HasCompactSupport f) (hg0 : ∀ x, 0 ≤ g x) (hgL : LipschitzWith K g)
    (hgc : HasCompactSupport g) (hgr : ∀ x y : Space d, ‖x‖ ≤ ‖y‖ → g y ≤ g x)
    (hV : ∀ t, 0 ≤ t → volume {x | t < g x} = volume {x | t < f x}) {ε : ℝ} (hε : 0 < ε) {H : Space d → ℝ}
    (hH : Integrable H) (hHf : ∀ x y, f y - ‖x - y‖ ^ 2 / (2 * ε) ≤ H x) :
    Integrable (supConv ε g) ∧ ∫ x, supConv ε g x ≤ ∫ x, H x := by
  obtain ⟨B, hB⟩ := exists_bound hgL.continuous hgc
  have hQ0 : ∀ x, 0 ≤ supConv ε g x := fun x => (hg0 x).trans (le_supConv hB hε x)
  have hH0 : ∀ x, 0 ≤ H x := fun x => (hf0 x).trans (by simpa using hHf x x)
  have hQm := measurable_supConv hB hε
  have hle : ∫⁻ x, ENNReal.ofReal (supConv ε g x) ≤ ∫⁻ x, ENNReal.ofReal (H x) :=
    lintegral_mono_of_superlevel hQ0 hH0 hQm.aemeasurable hH.aemeasurable fun t ht =>
      volume_supConv_lt_le hd hfL.continuous hgL.continuous hgc hgr hV hε hHf ht.le
  have hHfin : ∫⁻ x, ENNReal.ofReal (H x) < ⊤ := hH.lintegral_lt_top
  refine ⟨⟨hQm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall hQ0)]
    exact hle.trans_lt hHfin
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hQ0) hQm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (.of_forall hH0) hH.aestronglyMeasurable]
    exact ENNReal.toReal_mono hHfin.ne hle

/-- Functions with the same distribution have the same integral and the same integral of the square. -/
theorem integral_eq_of_distribution {f g : Space d → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Continuous f)
    (hfc : HasCompactSupport f) (hg0 : ∀ x, 0 ≤ g x) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hV : ∀ t, 0 ≤ t → volume {x | t < g x} = volume {x | t < f x}) :
    ∫ x, g x = ∫ x, f x ∧ ∫ x, g x ^ 2 = ∫ x, f x ^ 2 := by
  refine ⟨integral_eq_of_superlevel hg0 hf0 hg hf fun t ht => hV t ht.le,
    integral_eq_of_superlevel (fun x => sq_nonneg _) (fun x => sq_nonneg _) (hg.pow 2) (hf.pow 2) fun t ht => ?_⟩
  simp only [← Real.sqrt_lt ht.le (hg0 _), ← Real.sqrt_lt ht.le (hf0 _)]
  exact hV _ (Real.sqrt_nonneg t)

end HubbardCoexistence.Phys.FaberKrahn
