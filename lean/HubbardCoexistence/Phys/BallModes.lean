-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.FreeDomain
public import HubbardCoexistence.Phys.BallModes.Riemann
public import HubbardCoexistence.Phys.BallModes.Sample
public import HubbardCoexistence.Phys.BallModes.Continuum
import Mathlib

/-! # Sampling Dirichlet modes on the lattice (Section 6.3) -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators Topology
open MeasureTheory Filter

/-- Lattice sites `x` with `x / R` in the open ball of radius `r`, for `r ≥ 0` and `R > 0`. -/
def ballSites (d : ℕ) (R r : ℝ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-⌈R * r⌉) ⌈R * r⌉).filter fun x =>
    ∑ j, (x j : ℝ) ^ 2 < (R * r) ^ 2

namespace Modes

variable {d : ℕ}

theorem mem_ballSites {R r : ℝ} (h : 0 ≤ R * r) (x : Fin d → ℤ) :
    x ∈ ballSites d R r ↔ ∑ j, (x j : ℝ) ^ 2 < (R * r) ^ 2 := by
  rw [ballSites, Finset.mem_filter, and_iff_right_iff_imp, Fintype.mem_piFinset]
  intro hx j
  have h1 : (x j : ℝ) ^ 2 < (R * r) ^ 2 :=
    (Finset.single_le_sum (f := fun j => (x j : ℝ) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)).trans_lt hx
  have h2 := abs_lt.1 (abs_lt_of_sq_lt_sq h1 h)
  have h3 := Int.le_ceil (R * r)
  rw [Finset.mem_Icc]
  constructor
  · have : ((-⌈R * r⌉ : ℤ) : ℝ) ≤ (x j : ℝ) := by push_cast; linarith [h2.1]
    exact_mod_cast this
  · have : ((x j : ℤ) : ℝ) ≤ (⌈R * r⌉ : ℤ) := by linarith [h2.2]
    exact_mod_cast this

theorem mem_ballSites_iff_norm {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (x : Fin d → ℤ) :
    x ∈ ballSites d R r ↔ ‖latPt R x‖ < r := by
  have h : ‖latPt R x‖ ^ 2 = (∑ j, (x j : ℝ) ^ 2) / R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [latPt_apply, Real.norm_eq_abs, sq_abs, div_pow]
  rw [mem_ballSites (by positivity), ← sq_lt_sq₀ (norm_nonneg _) hr.le, h, div_lt_iff₀ (by positivity),
    mul_pow, mul_comm]

/-- Samples of `u` at the points `x / R` of the ball. -/
def sample (R r : ℝ) (u : Space d → ℝ) : (Fin d → ℤ) →₀ ℝ :=
  Finsupp.onFinset (ballSites d R r) (fun x => if x ∈ ballSites d R r then u (latPt R x) else 0)
    fun x hx => by by_contra h; simp [h] at hx

theorem sample_support (R r : ℝ) (u : Space d → ℝ) : (sample R r u).support ⊆ ballSites d R r :=
  Finsupp.support_onFinset_subset

theorem sample_apply {R r : ℝ} (hR : 0 < R) (hr : 0 < r) {u : Space d → ℝ}
    (hu : IsTest (Metric.ball 0 r) u) (x : Fin d → ℤ) : sample R r u x = u (latPt R x) := by
  rw [sample, Finsupp.onFinset_apply]
  split_ifs with h
  · rfl
  · by_contra h1
    exact h ((mem_ballSites_iff_norm hR hr x).2 (test_ne_zero hu (Ne.symm h1)))

theorem sample_inner {R r : ℝ} (hR : 0 < R) (hr : 0 < r) {u w : Space d → ℝ}
    (hu : IsTest (Metric.ball 0 r) u) (hw : IsTest (Metric.ball 0 r) w) :
    ∑ x ∈ ballSites d R r, sample R r u x * sample R r w x =
      ∑' x : Fin d → ℤ, u (latPt R x) * w (latPt R x) := by
  rw [tsum_eq_sum (s := ballSites d R r)]
  · exact Finset.sum_congr rfl fun x _ => by rw [sample_apply hR hr hu, sample_apply hR hr hw]
  · intro x hx
    rw [← sample_apply hR hr hu, Finsupp.notMem_support_iff.1 fun h => hx (sample_support R r u h),
      zero_mul]

theorem sample_energy {R r : ℝ} (hR : 0 < R) (hr : 0 < r) {u : Space d → ℝ}
    (hu : IsTest (Metric.ball 0 r) u) :
    R ^ 2 * latEnergy (sample R r u) = ∑' x : Fin d → ℤ, ∑ j : Fin d,
      (R * (u (latPt R (x + Pi.single j 1)) - u (latPt R x))) ^ 2 := by
  unfold latEnergy
  rw [← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [sample_apply hR hr hu, sample_apply hR hr hu, mul_pow]

/-! ### Boundary sites -/

theorem line_unique {p q σ : ℤ} {s T : ℝ} (hσ : σ = 1 ∨ σ = -1) (h1 : (p : ℝ) ^ 2 + s < T)
    (h2 : T ≤ ((p + σ : ℤ) : ℝ) ^ 2 + s) (h3 : (q : ℝ) ^ 2 + s < T)
    (h4 : T ≤ ((q + σ : ℤ) : ℝ) ^ 2 + s) : p = q := by
  have e1 : (p : ℝ) ^ 2 < ((p + σ : ℤ) : ℝ) ^ 2 := by linarith
  have e2 : (q : ℝ) ^ 2 < ((q + σ : ℤ) : ℝ) ^ 2 := by linarith
  have e3 : (p : ℝ) ^ 2 < ((q + σ : ℤ) : ℝ) ^ 2 := by linarith
  have e4 : (q : ℝ) ^ 2 < ((p + σ : ℤ) : ℝ) ^ 2 := by linarith
  norm_cast at e1 e2 e3 e4
  rcases hσ with rfl | rfl
  · have p0 : 0 ≤ p := by nlinarith
    have q0 : 0 ≤ q := by nlinarith
    have := lt_of_pow_lt_pow_left₀ 2 (by omega) e3
    have := lt_of_pow_lt_pow_left₀ 2 (by omega) e4
    omega
  · have p0 : p ≤ 0 := by nlinarith
    have q0 : q ≤ 0 := by nlinarith
    have := lt_of_pow_lt_pow_left₀ (a := -p) (b := -(q + -1)) 2 (by omega) (by linarith)
    have := lt_of_pow_lt_pow_left₀ (a := -q) (b := -(p + -1)) 2 (by omega) (by linarith)
    omega

theorem sum_split (x : Fin d → ℤ) (j : Fin d) (σ : ℤ) :
    ∑ i, ((x + Pi.single j σ : Fin d → ℤ) i : ℝ) ^ 2 =
      ((x j + σ : ℤ) : ℝ) ^ 2 + ∑ i ∈ Finset.univ.erase j, (x i : ℝ) ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [Finset.ne_of_mem_erase hi]

/-- Along every coordinate line the ball has at most one boundary bond in each direction. -/
theorem boundary_dir {R r : ℝ} (h : 0 ≤ R * r) (j : Fin d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    (((ballSites d R r).filter fun x => x + Pi.single j σ ∉ ballSites d R r).card : ℝ) ≤
      (2 * (R * r) + 3) ^ (d - 1) := by
  set n : ℤ := ⌈R * r⌉ with hn
  have hn0 : 0 ≤ n := Int.ceil_nonneg h
  have h1 : ((ballSites d R r).filter fun x => x + Pi.single j σ ∉ ballSites d R r).card ≤
      (Fintype.piFinset fun i : Fin d => if i = j then ({0} : Finset ℤ) else Finset.Icc (-n) n).card := by
    refine Finset.card_le_card_of_injOn (fun x => Function.update x j 0) ?_ ?_
    · intro x hx
      have hx1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
      rw [Fintype.mem_piFinset] at hx1
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
      by_cases hi : i = j
      · subst hi; simp
      · simpa [hi] using hx1 i
    · intro x hx y hy hxy
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
      have hne : ∀ i, i ≠ j → x i = y i := fun i hi => by
        simpa [hi] using congrFun hxy i
      have hsum : ∑ i ∈ Finset.univ.erase j, (x i : ℝ) ^ 2 = ∑ i ∈ Finset.univ.erase j, (y i : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun i hi => by rw [hne i (Finset.ne_of_mem_erase hi)]
      rw [mem_ballSites h, not_lt, sum_split] at hx2 hy2
      rw [mem_ballSites h] at hx1 hy1
      have hx3 := sum_split x j 0
      have hy3 := sum_split y j 0
      simp only [Pi.single_zero, add_zero] at hx3 hy3
      rw [hx3] at hx1
      rw [hy3] at hy1
      rw [← hsum] at hy1 hy2
      funext i
      by_cases hi : i = j
      · subst hi; exact line_unique hσ hx1 hx2 hy1 hy2
      · exact hne i hi
  have h2 : (Fintype.piFinset fun i : Fin d => if i = j then ({0} : Finset ℤ) else Finset.Icc (-n) n).card
      = (2 * n + 1).toNat ^ (d - 1) := by
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl,
      Finset.card_singleton, one_mul, Finset.prod_congr rfl fun i hi => by
        rw [ite_eq_right (Finset.ne_of_mem_erase hi)], Finset.prod_const, Finset.card_erase_of_mem
        (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 2; ring
  have h3 : (((2 * n + 1).toNat : ℕ) : ℝ) ≤ 2 * (R * r) + 3 := by
    have h4 : (((2 * n + 1).toNat : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by
      have : (((2 * n + 1).toNat : ℕ) : ℤ) = 2 * n + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have := Int.ceil_lt_add_one (R * r)
    rw [h4]; linarith
  calc _ ≤ (((2 * n + 1).toNat ^ (d - 1) : ℕ) : ℝ) := by rw [← h2]; exact_mod_cast h1
    _ ≤ _ := by push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h3 _

theorem boundary_le {R r : ℝ} (h : 0 ≤ R * r) :
    (latBoundary (ballSites d R r) : ℝ) ≤ d * (2 * (2 * (R * r) + 3) ^ (d - 1)) := by
  have h1 : (latBoundary (ballSites d R r) : ℝ) = ∑ j : Fin d,
      ((((ballSites d R r).filter fun x => x + Pi.single j 1 ∉ ballSites d R r).card : ℝ) +
        (((ballSites d R r).filter fun x => x + Pi.single j (-1) ∉ ballSites d R r).card : ℝ)) := by
    have h2 : latBoundary (ballSites d R r) = ∑ j : Fin d,
      (((ballSites d R r).filter fun x => x + Pi.single j 1 ∉ ballSites d R r).card +
        ((ballSites d R r).filter fun x => x + Pi.single j (-1) ∉ ballSites d R r).card) := by
      unfold latBoundary
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
      simp only [Pi.single_neg, sub_eq_add_neg]
    rw [h2]; push_cast; rfl
  rw [h1]
  calc _ ≤ ∑ _j : Fin d, 2 * (2 * (R * r) + 3) ^ (d - 1) :=
        Finset.sum_le_sum fun j _ => by
          linarith [boundary_dir h j (Or.inl rfl), boundary_dir h j (σ := -1) (Or.inr rfl)]
    _ = _ := by simp

/-- Volume of the dilated ball, as a limit. -/
theorem tendsto_card {r : ℝ} (hr : 0 < r) :
    Tendsto (fun R : ℝ => ((ballSites d R r).card : ℝ) / R ^ d) atTop
      (𝓝 (volume (Metric.ball (0 : Space d) r)).toReal) := by
  classical
  have h := tendsto_lattice_sum (d := d) (M := r) (K := 1)
    (G := fun R x => if x ∈ ballSites d R r then 1 else 0)
    (g := (Metric.ball (0 : Space d) r).indicator fun _ => 1) ?_ ?_ ?_
  · rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_one,
      measureReal_def] at h
    refine h.congr fun R => ?_
    rw [tsum_eq_sum (s := ballSites d R r) fun x hx => ite_eq_right hx, Finset.sum_congr rfl fun x hx =>
      ite_eq_left hx]
    simp
  · filter_upwards [eventually_gt_atTop 0] with R hR x hx j
    refine coord_le hR ((mem_ballSites_iff_norm hR hr x).1 ?_) j
    by_contra h
    exact hx (ite_eq_right h)
  · refine Eventually.of_forall fun R x => ?_
    split_ifs <;> simp
  · have hs : ∀ᵐ y : Space d, y ∉ Metric.sphere (0 : Space d) r :=
      measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere_of_ne_zero volume 0 hr.ne')
    filter_upwards [hs] with y hy
    rw [mem_sphere_zero_iff_norm] at hy
    have hn := (tendsto_latPt_floor y).norm
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · rw [Set.indicator_of_mem (mem_ball_zero_iff.2 hlt)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0, hn.eventually_lt_const hlt] with R hR h1
      rw [ite_eq_left ((mem_ballSites_iff_norm hR hr _).2 h1)]
    · rw [Set.indicator_of_notMem fun h => absurd (mem_ball_zero_iff.1 h) (not_lt.2 hgt.le)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0, hn.eventually_const_lt hgt] with R hR h1
      rw [ite_eq_right fun h => absurd ((mem_ballSites_iff_norm hR hr _).1 h) (not_lt.2 h1.le)]

/-- The limits that control Gram--Schmidt on the samples. -/
theorem eventually_quotients {α β γ e₁ e₂ : ℝ → ℝ} {E₁ E₂ c₁ c₂ : ℝ}
    (hα : Tendsto α atTop (𝓝 1)) (hβ : Tendsto β atTop (𝓝 1)) (hγ : Tendsto γ atTop (𝓝 0))
    (h₁ : Tendsto e₁ atTop (𝓝 E₁)) (h₂ : Tendsto e₂ atTop (𝓝 E₂)) (hc₁ : E₁ < c₁) (hc₂ : E₂ < c₂) :
    ∀ᶠ R in atTop, 0 < α R ∧ 0 < β R - γ R ^ 2 / α R ∧ e₁ R / α R < c₁ ∧
      ((1 + |γ R / α R|) * e₂ R + (|γ R / α R| + (γ R / α R) ^ 2) * e₁ R) /
        (β R - γ R ^ 2 / α R) < c₂ := by
  have hτ : Tendsto (fun R => γ R / α R) atTop (𝓝 (0 / 1)) := hγ.div hα one_ne_zero
  have hD : Tendsto (fun R => β R - γ R ^ 2 / α R) atTop (𝓝 (1 - 0 ^ 2 / 1)) :=
    hβ.sub ((hγ.pow 2).div hα one_ne_zero)
  have hQ₁ : Tendsto (fun R => e₁ R / α R) atTop (𝓝 (E₁ / 1)) := h₁.div hα one_ne_zero
  have hQ₂ : Tendsto (fun R => ((1 + |γ R / α R|) * e₂ R + (|γ R / α R| + (γ R / α R) ^ 2) * e₁ R) /
      (β R - γ R ^ 2 / α R)) atTop
      (𝓝 (((1 + |(0 : ℝ) / 1|) * E₂ + (|(0 : ℝ) / 1| + (0 / 1) ^ 2) * E₁) / (1 - 0 ^ 2 / 1))) :=
    (((hτ.abs.const_add 1).mul h₂).add ((hτ.abs.add (hτ.pow 2)).mul h₁)).div hD (by norm_num)
  have l₁ : E₁ / 1 < c₁ := by rwa [div_one]
  have l₂ : ((1 + |(0 : ℝ) / 1|) * E₂ + (|(0 : ℝ) / 1| + (0 / 1) ^ 2) * E₁) / (1 - 0 ^ 2 / 1) < c₂ := by
    norm_num; exact hc₂
  exact (hα.eventually_const_lt one_pos).and ((hD.eventually_const_lt (by norm_num)).and
    ((hQ₁.eventually_lt_const l₁).and (hQ₂.eventually_lt_const l₂)))

end Modes

open Modes

/-- One and two orthonormal lattice functions in the dilated ball with energies close to the first
eigenvalue, respectively the sum of the first two. -/
theorem ball_modes (d : ℕ) (hd : 1 ≤ d) (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∃ v₁ v₂ : (Fin d → ℤ) →₀ ℝ, v₁.support ⊆ ballSites d R r ∧ v₂.support ⊆ ballSites d R r ∧
        (∑ x ∈ ballSites d R r, v₁ x ^ 2) = 1 ∧ (∑ x ∈ ballSites d R r, v₂ x ^ 2) = 1 ∧
        (∑ x ∈ ballSites d R r, v₁ x * v₂ x) = 0 ∧
        R ^ 2 * latEnergy v₁ ≤ dirichletEig 1 (Metric.ball (0 : Space d) r) + ε ∧
        R ^ 2 * (latEnergy v₁ + latEnergy v₂) ≤
          dirichletEig 1 (Metric.ball (0 : Space d) r) +
            dirichletEig 2 (Metric.ball (0 : Space d) r) + ε := by
  obtain ⟨u₁, u₂, ht₁, ht₂, hn₁, hn₂, ho, he₁, he₂⟩ := exists_modes hd hr (half_pos hε)
  have hα := tendsto_sample_inner ht₁ ht₁
  have hβ := tendsto_sample_inner ht₂ ht₂
  have hγ := tendsto_sample_inner ht₁ ht₂
  have hE₁ := tendsto_sample_energy ht₁
  have hE₂ := tendsto_sample_energy ht₂
  rw [hn₁] at hα
  rw [hn₂] at hβ
  rw [ho] at hγ
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (eventually_quotients hα hβ hγ hE₁ hE₂ he₁ he₂)
  refine ⟨max R₀ 1, by positivity, fun R hR => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hR₀ R ((le_max_left _ _).trans hR)
  have hR0 : 0 < R := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hR)
  have hN : 0 < R ^ d := pow_pos hR0 d
  rw [← sample_energy hR0 hr ht₁, ← sample_inner hR0 hr ht₁ ht₁] at h3
  rw [← sample_energy hR0 hr ht₁, ← sample_energy hR0 hr ht₂, ← sample_inner hR0 hr ht₁ ht₁,
    ← sample_inner hR0 hr ht₂ ht₂, ← sample_inner hR0 hr ht₁ ht₂] at h4
  rw [← sample_inner hR0 hr ht₁ ht₁] at h1
  rw [← sample_inner hR0 hr ht₁ ht₁, ← sample_inner hR0 hr ht₂ ht₂, ← sample_inner hR0 hr ht₁ ht₂] at h2
  have hgs := gram_schmidt (ballSites d R r) (sample R r u₁) (sample R r u₂)
    (sample_support _ _ _) (sample_support _ _ _) rfl rfl rfl
  revert h1 h2 h3 h4 hgs
  generalize ∑ x ∈ ballSites d R r, sample R r u₁ x * sample R r u₁ x = A
  generalize ∑ x ∈ ballSites d R r, sample R r u₂ x * sample R r u₂ x = B
  generalize ∑ x ∈ ballSites d R r, sample R r u₁ x * sample R r u₂ x = C
  intro h1 h2 h3 h4 hgs
  have hA : 0 < A := (div_pos_iff_of_pos_right hN).1 h1
  have eD : B / R ^ d - (C / R ^ d) ^ 2 / (A / R ^ d) = (B - C ^ 2 / A) / R ^ d := by
    field_simp
  rw [eD] at h2 h4
  have hD : 0 < B - C ^ 2 / A := (div_pos_iff_of_pos_right hN).1 h2
  obtain ⟨v₁, v₂, hs₁, hs₂, hv₁, hv₂, hv, hq₁, hq₂⟩ := hgs hA hD
  rw [div_div_div_cancel_right₀ hN.ne'] at h3 h4
  have k₁ : R ^ 2 * latEnergy v₁ < dirichletEig 1 (Metric.ball (0 : Space d) r) + ε / 2 := by
    rw [hq₁, ← mul_div_assoc]; exact h3
  have k₂ : R ^ 2 * latEnergy v₂ < dirichletEig 2 (Metric.ball (0 : Space d) r) + ε / 2 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hq₂ (sq_nonneg R)) (lt_of_eq_of_lt ?_ h4)
    generalize B - C ^ 2 / A = D at hD
    field_simp
  exact ⟨v₁, v₂, hs₁, hs₂, hv₁, hv₂, hv, by linarith, by rw [mul_add]; linarith⟩

/-- Volume and surface of the dilated ball. -/
theorem ball_count (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 0 < r) :
    (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      |((ballSites d R r).card : ℝ) / R ^ d - (volume (Metric.ball (0 : Space d) r)).toReal| ≤ ε) ∧
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      (latBoundary (ballSites d R r) : ℝ) ≤ C * R ^ (d - 1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · intro ε hε
    obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.1 (tendsto_card hr) ε hε
    refine ⟨max R₀ 1, by positivity, fun R hR => ?_⟩
    have := hR₀ R ((le_max_left _ _).trans hR)
    rw [Real.dist_eq] at this
    exact this.le
  · refine ⟨d * (2 * (2 * r + 3) ^ (d - 1)), 1, by positivity, one_pos, fun R hR => ?_⟩
    have hR0 : 0 < R := by linarith
    refine (boundary_le (by positivity)).trans ?_
    have h1 : (2 * (R * r) + 3) ^ (d - 1) ≤ ((2 * r + 3) * R) ^ (d - 1) :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) _
    rw [mul_pow] at h1
    calc _ ≤ d * (2 * ((2 * r + 3) ^ (d - 1) * R ^ (d - 1))) := by gcongr
      _ = _ := by ring

end HubbardCoexistence.Phys
