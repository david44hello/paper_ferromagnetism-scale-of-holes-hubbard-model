-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Boxes
import Mathlib

/-! # Riemann sums over the scaled lattice -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators ContDiff Topology
open MeasureTheory Filter

namespace Modes

variable {d : ℕ}

/-- The lattice point `⌊R y⌋`. -/
def latFloor (R : ℝ) (y : Space d) : Fin d → ℤ := fun j => ⌊R * y j⌋

/-- The scaled lattice point `x / R`. -/
def latPt (R : ℝ) (x : Fin d → ℤ) : Space d := WithLp.toLp 2 fun j => (x j : ℝ) / R

@[simp] theorem latPt_apply (R : ℝ) (x : Fin d → ℤ) (j : Fin d) : latPt R x j = (x j : ℝ) / R := rfl

theorem measurable_latFloor (R : ℝ) : Measurable (latFloor (d := d) R) := by
  refine Measurable.of_eval fun j => Int.measurable_floor.comp ?_
  have h : Continuous fun y : Space d => R * y j := by fun_prop
  exact h.measurable

theorem measurableSet_cell (R : ℝ) (x : Fin d → ℤ) :
    MeasurableSet {y : Space d | latFloor R y = x} :=
  measurable_latFloor R (measurableSet_singleton x)

theorem cell_eq {R : ℝ} (hR : 0 < R) (x : Fin d → ℤ) :
    {y : Space d | latFloor R y = x} =
      WithLp.ofLp ⁻¹' (Set.univ.pi fun j => Set.Ico ((x j : ℝ) / R) (((x j : ℝ) + 1) / R)) := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico, latFloor, funext_iff,
    Int.floor_eq_iff, div_le_iff₀ hR, lt_div_iff₀ hR, mul_comm R]

theorem volume_cell {R : ℝ} (hR : 0 < R) (x : Fin d → ℤ) :
    volume.real {y : Space d | latFloor R y = x} = (R ^ d)⁻¹ := by
  rw [cell_eq hR, measureReal_def, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun j => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  have h : ∀ j : Fin d, ((x j : ℝ) + 1) / R - (x j : ℝ) / R = R⁻¹ := fun j => by ring
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (inv_nonneg.2 hR.le), inv_pow]

/-- The integral of a lattice step function. -/
theorem integral_step {R : ℝ} (hR : 0 < R) (g : (Fin d → ℤ) → ℝ) (S : Finset (Fin d → ℤ))
    (hS : ∀ x, g x ≠ 0 → x ∈ S) :
    ∫ y : Space d, g (latFloor R y) = (∑' x, g x) / R ^ d := by
  have hfin : ∀ x, volume {y : Space d | latFloor R y = x} ≠ ⊤ := by
    intro x h
    have := volume_cell hR x
    rw [measureReal_def, h] at this
    simp only [ENNReal.toReal_top] at this
    exact (inv_pos.2 (pow_pos hR d)).ne this
  have h1 : (fun y : Space d => g (latFloor R y)) =
      fun y => ∑ x ∈ S, {y : Space d | latFloor R y = x}.indicator (fun _ => g x) y := by
    funext y
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra h2
      exact h (hS _ h2)
  rw [h1, integral_finsetSum]
  · simp only [integral_indicator_const _ (measurableSet_cell R _), volume_cell hR, smul_eq_mul]
    rw [tsum_eq_sum (s := S) (fun x hx => by_contra fun h => hx (hS x h)), ← Finset.mul_sum]
    field_simp
  · intro x _
    exact (integrable_indicator_iff (measurableSet_cell R x)).2 (integrableOn_const (hfin x))

theorem abs_div_le_of_floor {R t M : ℝ} (hR : 1 ≤ R) (h : |((⌊R * t⌋ : ℤ) : ℝ)| ≤ R * M) :
    |t| ≤ M + 1 := by
  have h1 := Int.floor_le (R * t)
  have h2 := Int.lt_floor_add_one (R * t)
  rw [abs_le] at h ⊢
  constructor <;> by_contra! h3 <;> nlinarith

/-- Riemann sums: bounded lattice functions with supports in a fixed bounded set (on the scale `R`), which
converge pointwise after rescaling. -/
theorem tendsto_lattice_sum {G : ℝ → (Fin d → ℤ) → ℝ} {g : Space d → ℝ} {M K : ℝ}
    (hM : ∀ᶠ R in atTop, ∀ x, G R x ≠ 0 → ∀ j, |(x j : ℝ)| ≤ R * M)
    (hK : ∀ᶠ R in atTop, ∀ x, |G R x| ≤ K)
    (hlim : ∀ᵐ y : Space d, Tendsto (fun R => G R (latFloor R y)) atTop (𝓝 (g y))) :
    Tendsto (fun R : ℝ => (∑' x, G R x) / R ^ d) atTop (𝓝 (∫ y, g y)) := by
  have key : Tendsto (fun R : ℝ => ∫ y : Space d, G R (latFloor R y)) atTop (𝓝 (∫ y, g y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      ((Metric.closedBall (0 : Space d) (√(d * (M + 1) ^ 2))).indicator fun _ => K) ?_ ?_ ?_ hlim
    · refine Eventually.of_forall fun R => ?_
      exact ((measurable_of_countable (G R)).comp (measurable_latFloor R)).aestronglyMeasurable
    · classical
      filter_upwards [hM, hK, eventually_ge_atTop 1] with R h1 h2 hR
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, Set.indicator_apply]
      split_ifs with hy
      · exact h2 _
      · by_contra! h3
        apply hy
        have h4 : ∀ j, |y j| ≤ M + 1 := fun j =>
          abs_div_le_of_floor hR (h1 _ (abs_pos.1 h3) j)
        rw [mem_closedBall_zero_iff]
        apply Real.le_sqrt_of_sq_le
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ j, ‖y j‖ ^ 2 ≤ ∑ _j : Fin d, (M + 1) ^ 2 :=
              Finset.sum_le_sum fun j _ => by
                rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h4 j) 2
          _ = d * (M + 1) ^ 2 := by simp
    · exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
        (integrableOn_const (measure_closedBall_lt_top).ne)
  refine key.congr' ?_
  filter_upwards [hM, eventually_gt_atTop 0] with R h1 hR
  refine integral_step hR _ (Fintype.piFinset fun _ => Finset.Icc (-⌈R * M⌉) ⌈R * M⌉) fun x hx => ?_
  rw [Fintype.mem_piFinset]
  intro j
  have h2 := abs_le.1 (h1 x hx j)
  have h3 := Int.le_ceil (R * M)
  rw [Finset.mem_Icc]
  constructor
  · have : ((-⌈R * M⌉ : ℤ) : ℝ) ≤ (x j : ℝ) := by push_cast; linarith [h2.1]
    exact_mod_cast this
  · have : ((x j : ℤ) : ℝ) ≤ (⌈R * M⌉ : ℤ) := by linarith [h2.2]
    exact_mod_cast this

theorem tendsto_latPt_floor (y : Space d) :
    Tendsto (fun R : ℝ => latPt R (latFloor R y)) atTop (𝓝 y) := by
  have h : ∀ j, Tendsto (fun R : ℝ => latPt R (latFloor R y) j) atTop (𝓝 (y j)) := by
    intro j
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨2 / ε, fun R hR => ?_⟩
    have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
    have h1 := Int.floor_le (R * y j)
    have h2 := Int.lt_floor_add_one (R * y j)
    rw [ge_iff_le, div_le_iff₀ hε] at hR
    have h3 : latPt R (latFloor R y) j - y j = ((⌊R * y j⌋ : ℤ) - R * y j) / R := by
      simp only [latPt_apply, latFloor]; field_simp
    rw [Real.dist_eq, h3, abs_div, abs_of_pos hR0, div_lt_iff₀ hR0, abs_lt]
    constructor <;> nlinarith
  have h5 := ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto (WithLp.ofLp y)).comp
    (tendsto_pi_nhds.2 h)
  exact h5

end Modes

end HubbardCoexistence.Phys
