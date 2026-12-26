-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.OneHoleBox
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Extrema

/-! # The optimal radius of a droplet exists and is unique (Section 1.4) -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open MeasureTheory

/-- Exactly one radius attains `C_1 = min_{r > 0} (λ_1(B_r) + a |B_r|)`. -/
theorem optimal_radius (d : ℕ) (hd : 1 ≤ d) :
    ∃! r : ℝ, 0 < r ∧ dropletEnergy d r = oneHoleConst d := by
  have ha : 0 < exchangeDensity d := (exchange_density_tendsto d hd).2
  obtain ⟨-, r, hr, hmin⟩ := ballConst_attained d hd _ ha
  set l := dirichletEig 1 (Metric.ball (0 : Space d) 1) with hl
  set b := exchangeDensity d * (volume (Metric.ball (0 : Space d) 1)).toReal with hb
  have hl0 : 0 < l := ball_eig_pos d hd 1 le_rfl
  have hb0 : 0 < b := mul_pos ha FreeDomain.volume_unit_ball_pos
  have hform : ∀ t : ℝ, 0 < t → dropletEnergy d t = l * t ^ (-2 : ℤ) + b * t ^ d := by
    intro t ht
    rw [dropletEnergy, ball_scaling d hd 1 le_rfl t ht, FreeDomain.volume_ball_toReal hd ht.le,
      zpow_neg, div_eq_mul_inv, hb]
    norm_cast
    ring
  have hlow : ∀ t : ℝ, 0 < t → oneHoleConst d ≤ dropletEnergy d t := fun t ht =>
    csInf_le ⟨0, by
      rintro _ ⟨u, hu, rfl⟩
      rw [hform u hu]
      have hu0 : (0 : ℝ) < u := hu
      positivity⟩ ⟨t, ht, rfl⟩
  have hconv : StrictConvexOn ℝ (Set.Ioi 0) (dropletEnergy d) := by
    have h1 : StrictConvexOn ℝ (Set.Ioi 0) fun t : ℝ => l * t ^ (-2 : ℤ) := by
      have h0 : StrictConvexOn ℝ (Set.Ioi 0) fun t : ℝ => t ^ (-2 : ℤ) :=
        strictConvexOn_zpow (by norm_num) (by norm_num)
      refine ⟨h0.1, fun x hx y hy hxy u v hu hv huv => ?_⟩
      have h := mul_lt_mul_of_pos_left (h0.2 hx hy hxy hu hv huv) hl0
      simp only [smul_eq_mul] at h ⊢
      linarith [mul_left_comm l u (x ^ (-2 : ℤ)), mul_left_comm l v (y ^ (-2 : ℤ))]
    have h2 : ConvexOn ℝ (Set.Ioi 0) fun t : ℝ => b * t ^ d := by
      simpa [smul_eq_mul] using ((convexOn_pow d).subset Set.Ioi_subset_Ici_self
        (convex_Ioi 0)).smul hb0.le
    exact (h1.add_convexOn h2).congr fun t ht => (hform t ht).symm
  have hrmin : dropletEnergy d r = oneHoleConst d := hmin
  refine ⟨r, ⟨hr, hrmin⟩, fun s hs => ?_⟩
  exact hconv.eq_of_isMinOn (fun t ht => by simpa [hs.2] using hlow t ht)
    (fun t ht => by simpa [hrmin] using hlow t ht) hs.1 hr

end HubbardCoexistence.Phys
