-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Continuum
import HubbardCoexistence.Phys.FaberKrahn.Rearrange
import HubbardCoexistence.Phys.FaberKrahn.Energy
import HubbardCoexistence.Phys.FaberKrahn.LipEig
import HubbardCoexistence.Phys.FreeDomain.Eig
import Mathlib

/-! # The Faber--Krahn inequality -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.FaberKrahn

open MeasureTheory
open scoped NNReal ContDiff

variable {d : ℕ}

/-- A lower bound for all Rayleigh quotients is a lower bound for the first eigenvalue of a nonempty open set. The set
contains a small bump, so the infimum is over a nonempty set. -/
private theorem le_dirichletEig_one {Ω : Set (Space d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) {c : ℝ}
    (hc : ∀ u, IsTest Ω u → c * l2Mass u ≤ dirichletEnergy u) : c ≤ dirichletEig 1 Ω := by
  refine le_csInf ?_ (FreeDomain.eigSet_lower le_rfl hc)
  obtain ⟨z, hz⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hΩ z hz
  let φ : ContDiffBump z := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hT : IsTest Ω φ := by
    refine ⟨φ.contDiff, φ.hasCompactSupport, ?_⟩
    rw [φ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show δ / 2 < δ by linarith)).trans hball
  have h1 : φ z = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have h0 : (φ : Space d → ℝ) ≠ 0 := fun h => by
    have := congrFun h z
    rw [h1] at this; simp at this
  have hm := FreeDomain.l2Mass_pos hT h0
  refine ⟨dirichletEnergy φ / l2Mass φ, Submodule.span ℝ {(φ : Space d → ℝ)},
    finrank_span_singleton h0, FreeDomain.isTest_span (by simpa using hT), fun w hw => ?_⟩
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hw
  rw [FreeDomain.dirichletEnergy_smul b (FreeDomain.test_diff hT.1), FreeDomain.l2Mass_smul]
  refine le_of_eq ?_
  field_simp

/-- A radially decreasing continuous function whose positivity set has at most the volume of a ball vanishes outside
the ball. -/
private theorem vanish_of_volume_le (hd : 1 ≤ d) {g : Space d → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg : Continuous g)
    (hgr : ∀ x y : Space d, ‖x‖ ≤ ‖y‖ → g y ≤ g x) {r : ℝ} (hr : 0 < r)
    (hV : volume {x | 0 < g x} ≤ volume (Metric.ball (0 : Space d) r)) : ∀ x, r ≤ ‖x‖ → g x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < g x := lt_of_le_of_ne (hg0 x) (Ne.symm hne)
  have hx0 : 0 < ‖x‖ := hr.trans_le hx
  have hcont : Filter.Tendsto (fun a : ℝ => g (a • x)) (nhdsWithin 1 (Set.Ioi 1)) (nhds (g ((1 : ℝ) • x))) :=
    ((by fun_prop : Continuous fun a : ℝ => g (a • x)).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_smul] at hcont
  obtain ⟨a, ha, ha1⟩ := ((hcont.eventually (lt_mem_nhds hpos)).and self_mem_nhdsWithin).exists
  have ha1 : 1 < a := ha1
  have ha0 : 0 < a := by linarith
  have hn : ‖a • x‖ = a * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha0]
  have hR : r < a * ‖x‖ := hx.trans_lt (lt_mul_of_one_lt_left hx0 ha1)
  have hsub : Metric.ball (0 : Space d) (a * ‖x‖) ⊆ {x | 0 < g x} := fun y hy => by
    rw [mem_ball_zero_iff, ← hn] at hy
    exact ha.trans_le (hgr y (a • x) hy.le)
  have h1 := (measure_mono hsub).trans hV
  have h2 := ENNReal.toReal_mono measure_ball_lt_top.ne h1
  rw [FreeDomain.volume_ball_toReal hd (by positivity), FreeDomain.volume_ball_toReal hd hr.le] at h2
  have h3 := le_of_mul_le_mul_right h2 FreeDomain.volume_unit_ball_pos
  exact absurd h3 (not_le.2 (pow_lt_pow_left₀ hR hr.le (by omega)))

/-- The absolute value of a test function is Lipschitz. -/
private theorem exists_lipschitz_abs {u : Space d → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∃ K : ℝ≥0, LipschitzWith K fun x => |u x| := by
  obtain ⟨K, hK⟩ := hu.lipschitzWith_of_hasCompactSupport hc (by simp)
  exact ⟨1 * K, lipschitzWith_one_norm.comp hK⟩

/-- The bound for one test function. -/
private theorem ball_eig_mul_le (hd : 1 ≤ d) {Ω : Set (Space d)} {r : ℝ} (hr : 0 < r)
    (hV : volume (Metric.ball (0 : Space d) r) = volume Ω) {u : Space d → ℝ} (hu : IsTest Ω u) :
    dirichletEig 1 (Metric.ball (0 : Space d) r) * l2Mass u ≤ dirichletEnergy u := by
  obtain ⟨hu1, hu2, hu3⟩ := hu
  obtain ⟨K, hK⟩ := exists_lipschitz_abs hu1 hu2
  have hfc : HasCompactSupport fun x => |u x| := hu2.comp_left (g := fun t : ℝ => |t|) (by simp)
  have hf0 : ∀ x, 0 ≤ |u x| := fun x => abs_nonneg _
  obtain ⟨g, hg0, hgL, hgc, hgr, hgV⟩ := exists_rearrangement hd hf0 hK hfc
  obtain ⟨hI1, hI2⟩ := integral_eq_of_distribution hf0 hK.continuous hfc hg0 hgL.continuous hgc hgV
  obtain ⟨M, hM, hmaj⟩ := abs_test_majorant hu1 hu2
  have hEi := FreeDomain.integrable_energy hu1 hu2
  have hfi : Integrable fun x => |u x| := hK.continuous.integrable_of_hasCompactSupport hfc
  have hE : ∫ x, ‖fderiv ℝ g x‖ ^ 2 ≤ dirichletEnergy u := by
    refine energy_le_of_supConv hgL hgc hM fun ε hε hεM => ?_
    obtain ⟨h1, h2⟩ := supConv_rearrangement hd hf0 hK hfc hg0 hgL hgc hgr hgV hε
      (hfi.add (hEi.const_mul (ε / (2 * (1 - ε * M))))) (fun x y => hmaj ε hε hεM x y)
    refine ⟨h1, h2.trans (le_of_eq ?_)⟩
    rw [hI1, dirichletEnergy, ← integral_const_mul, ← integral_add hfi (hEi.const_mul _)]
    rfl
  have hsupp : volume {x | 0 < g x} ≤ volume (Metric.ball (0 : Space d) r) := by
    rw [hgV 0 le_rfl, hV]
    exact measure_mono fun x hx => hu3 (subset_tsupport u (abs_pos.1 hx))
  have hvan := vanish_of_volume_le hd hg0 hgL.continuous hgr hr hsupp
  have h3 := eig_ball_lipschitz hd hgL hr hvan
  rw [hI2] at h3
  simp only [sq_abs] at h3
  exact h3.trans hE

/-- **The Faber--Krahn inequality.** Among bounded open sets of given volume the ball has the smallest first
Dirichlet eigenvalue. -/
theorem faber_krahn (hd : 1 ≤ d) : FaberKrahn d := by
  intro Ω r hΩ _ hr hV
  have hne : Ω.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    rw [measure_empty] at hV
    exact (Metric.measure_ball_pos volume (0 : Space d) hr).ne' hV
  exact le_dirichletEig_one hΩ hne fun u hu => ball_eig_mul_le hd hr hV hu

end HubbardCoexistence.Phys.FaberKrahn
