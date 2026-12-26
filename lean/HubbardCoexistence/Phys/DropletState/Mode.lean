-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Pinned
import Mathlib

/-!
# A positive comparison function

On a slightly smaller ball it is the ground mode, far away it is constant, and it is bounded below
everywhere.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Droplet

open scoped BigOperators ContDiff Laplacian Topology
open MeasureTheory Filter

/-! ### Second differences on the line -/

lemma second_diff_le {k k' k'' : ℝ → ℝ} (h1 : ∀ t, HasDerivAt k (k' t) t)
    (h2 : ∀ t, HasDerivAt k' (k'' t) t) {h c τ : ℝ} (hh : 0 ≤ h)
    (hb : ∀ t, |t| ≤ h → |k'' t - c| ≤ τ) :
    |k h + k (-h) - 2 * k 0 - c * h ^ 2| ≤ τ * h ^ 2 := by
  have hneg : ∀ {f f' : ℝ → ℝ}, (∀ t, HasDerivAt f (f' t) t) → ∀ t, HasDerivAt (fun s => f (-s)) (-f' (-t)) t := by
    intro f f' hf t
    simpa [Function.comp_def] using HasDerivAt.comp t (hf (-t)) (hasDerivAt_neg t)
  let m : ℝ → ℝ := fun t => k t + k (-t) - 2 * k 0 - c * t ^ 2
  let m' : ℝ → ℝ := fun t => k' t - k' (-t) - 2 * c * t
  let m'' : ℝ → ℝ := fun t => k'' t + k'' (-t) - 2 * c
  have d1 : ∀ t, HasDerivAt m (m' t) t := by
    intro t
    have := (((h1 t).add (hneg h1 t)).sub_const (2 * k 0)).sub ((hasDerivAt_pow 2 t).const_mul c)
    refine this.congr_deriv ?_
    simp only [m']; push_cast; ring
  have d2 : ∀ t, HasDerivAt m' (m'' t) t := by
    intro t
    have := ((h2 t).sub (hneg h2 t)).sub ((hasDerivAt_id t).const_mul (2 * c))
    refine this.congr_deriv ?_
    simp only [m'']; ring
  have b2 : ∀ t ∈ Set.Icc 0 h, ‖m' t‖ ≤ 2 * τ * t := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (B := fun t => 2 * τ * t)
      (B' := fun _ => 2 * τ) (f' := m'')
      (fun t _ => (d2 t).continuousAt.continuousWithinAt) (fun t _ => (d2 t).hasDerivWithinAt)
      (by simp [m']) (fun t => by simpa using (hasDerivAt_id t).const_mul (2 * τ)) fun t ht => ?_
    have e1 := abs_le.mp (hb t (by rw [abs_of_nonneg ht.1]; exact ht.2.le))
    have e2 := abs_le.mp (hb (-t) (by rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2.le))
    rw [Real.norm_eq_abs, abs_le]
    simp only [m'']
    constructor <;> linarith
  have b1 : ∀ t ∈ Set.Icc 0 h, ‖m t‖ ≤ τ * t ^ 2 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (B := fun t => τ * t ^ 2)
      (B' := fun t => 2 * τ * t) (f' := m')
      (fun t _ => (d1 t).continuousAt.continuousWithinAt) (fun t _ => (d1 t).hasDerivWithinAt)
      (by simp only [m]; norm_num [two_mul]) (fun t => ?_) fun t ht => b2 t ⟨ht.1, ht.2.le⟩
    refine ((hasDerivAt_pow 2 t).const_mul τ).congr_deriv ?_
    push_cast; ring
  exact b1 h ⟨hh, le_rfl⟩

/-! ### Second differences of functions with compact support -/

variable {d : ℕ}

/-- Unit vector. -/
abbrev unitV (j : Fin d) : Space d := EuclideanSpace.single j 1

/-- Pure second derivative in the direction `j`. -/
def pureD (B : Space d → ℝ) (j : Fin d) (u : Space d) : ℝ :=
  fderiv ℝ (fderiv ℝ B) u (unitV j) (unitV j)

lemma continuous_pureD {B : Space d → ℝ} (hB : ContDiff ℝ 2 B) (j : Fin d) :
    Continuous (pureD B j) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ B) := hB.fderiv_right (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ B)) := h1.continuous_fderiv (by norm_num)
  unfold pureD
  fun_prop

lemma compact_pureD {B : Space d → ℝ} (hc : HasCompactSupport B) (j : Fin d) :
    HasCompactSupport (pureD B j) := by
  refine ((hc.fderiv ℝ).fderiv ℝ).mono' ?_
  intro u hu
  apply subset_tsupport
  intro h
  exact hu (by simp [pureD, h])

lemma line_hasDeriv {B : Space d → ℝ} (hB : ContDiff ℝ 2 B) (u e : Space d) :
    (∀ t : ℝ, HasDerivAt (fun t : ℝ => B (u + t • e)) (fderiv ℝ B (u + t • e) e) t) ∧
      ∀ t : ℝ, HasDerivAt (fun t : ℝ => fderiv ℝ B (u + t • e) e)
        (fderiv ℝ (fderiv ℝ B) (u + t • e) e e) t := by
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => u + t • e) e t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const e).const_add u
  have h1 : ContDiff ℝ 1 (fderiv ℝ B) := hB.fderiv_right (by norm_num)
  constructor
  · intro t
    exact ((hB.differentiable (by norm_num)) (u + t • e)).hasFDerivAt.comp_hasDerivAt t (hl t)
  · intro t
    have := ((h1.differentiable (by norm_num)) (u + t • e)).hasFDerivAt.comp_hasDerivAt t (hl t)
    exact this.clm_apply (hasDerivAt_const t e) |>.congr_deriv (by simp)

/-- Uniform second-difference approximation. -/
lemma second_diff_uniform {B : Space d → ℝ} (hB : ContDiff ℝ 2 B) (hc : HasCompactSupport B) {τ : ℝ}
    (hτ : 0 < τ) : ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ (j : Fin d) (u : Space d),
      |B (u + h • unitV j) + B (u - h • unitV j) - 2 * B u - pureD B j u * h ^ 2| ≤ τ * h ^ 2 := by
  have h1 : ∀ j : Fin d, ∃ ρ : ℝ, 0 < ρ ∧ ∀ u v : Space d, dist u v < ρ →
      dist (pureD B j u) (pureD B j v) < τ := fun j => by
    have := (continuous_pureD hB j).uniformContinuous_of_tendsto_cocompact (x := 0) (by
      exact (compact_pureD hc j).is_zero_at_infty)
    exact fun_uniform this
  choose ρ hρ hρ' using h1
  obtain ⟨h₀, hh₀, hmin⟩ : ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ j, h₀ < ρ j := by
    rcases isEmpty_or_nonempty (Fin d) with he | he
    · exact ⟨1, one_pos, fun j => (he.false j).elim⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min ρ
      exact ⟨ρ j₀ / 2, half_pos (hρ j₀), fun j => (half_lt_self (hρ j₀)).trans_le (hj₀ j)⟩
  refine ⟨h₀, hh₀, fun h hh hle j u => ?_⟩
  obtain ⟨d1, d2⟩ := line_hasDeriv hB u (unitV j)
  have := second_diff_le d1 d2 hh.le (c := pureD B j u) (τ := τ) fun t ht => by
    have h3 : dist (u + t • unitV j) u < ρ j := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_eq_abs]
      exact (ht.trans hle).trans_lt (hmin j)
    exact (Real.dist_eq _ _ ▸ hρ' j _ _ h3).le
  simpa [sub_eq_add_neg] using this
where
  fun_uniform {f : Space d → ℝ} (hf : UniformContinuous f) {τ : ℝ} (hτ : 0 < τ := by assumption) :
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ u v : Space d, dist u v < ρ → dist (f u) (f v) < τ := by
    obtain ⟨ρ, h1, h2⟩ := Metric.uniformContinuous_iff.mp hf τ hτ
    exact ⟨ρ, h1, fun u v h => h2 h⟩

lemma laplacian_eq_sum (B : Space d → ℝ) (u : Space d) : (Δ B) u = ∑ j, pureD B j u := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis B (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp [pureD, unitV]

/-! ### The comparison function -/

/-- Sum of the negative second differences at mesh `h`. -/
def negDiff (G : Space d → ℝ) (h : ℝ) (u : Space d) : ℝ :=
  ∑ j, (2 * G u - G (u + h • unitV j) - G (u - h • unitV j))

theorem exists_comparison {r : ℝ} (hr : 0 < r) {φ : Space d → ℝ} (hφ : IsGroundMode r φ) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ (G : Space d → ℝ) (c C : ℝ), 0 < c ∧ 0 ≤ C ∧ (∀ u, c ≤ G u) ∧
      (∀ u ∈ Metric.closedBall (0 : Space d) (θ * r), G u = φ u) ∧
      ∀ τ : ℝ, 0 < τ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ u : Space d,
        (u ∈ Metric.closedBall (0 : Space d) (θ * r) →
          (dirichletEig 1 (Metric.ball (0 : Space d) r) * G u - τ) * h ^ 2 ≤ negDiff G h u) ∧
        -(C + τ) * h ^ 2 ≤ negDiff G h u := by
  obtain ⟨hcont, hpos, hzero, hsmooth, hlap, -⟩ := hφ
  set lam := dirichletEig 1 (Metric.ball (0 : Space d) r) with hlam
  -- a smooth cutoff
  let χ : ContDiffBump (0 : Space d) :=
    ⟨(2 * θ + 1) / 3 * r, (θ + 2) / 3 * r, by positivity, by nlinarith⟩
  have hχr : (θ + 2) / 3 * r < r := by nlinarith
  let B : Space d → ℝ := fun u => χ u * (φ u - 1)
  have hts : tsupport χ ⊆ Metric.ball (0 : Space d) r := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball hχr
  have hBc : HasCompactSupport B := χ.hasCompactSupport.mul_right
  have hB : ContDiff ℝ 2 B := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ Metric.ball (0 : Space d) r
    · exact χ.contDiff.contDiffAt.mul
        ((hsmooth.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).sub contDiffAt_const)
    · have hz : χ =ᶠ[𝓝 u] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hu (hts h)
      have : B =ᶠ[𝓝 u] fun _ => 0 := hz.mono fun v hv => by simp [B, hv]
      exact contDiffAt_const.congr_of_eventuallyEq this
  let G : Space d → ℝ := fun u => 1 + B u
  have hG1 : ∀ u ∉ Metric.ball (0 : Space d) r, G u = 1 := by
    intro u hu
    have : χ u = 0 := by
      by_contra h
      exact hu (hts (subset_tsupport _ h))
    simp [G, B, this]
  have hGpos : ∀ u, 0 < G u := by
    intro u
    by_cases hu : u ∈ Metric.ball (0 : Space d) r
    · have h2 := hpos u hu
      have h3 := χ.nonneg (x := u)
      have h4 := χ.le_one (x := u)
      have : G u = (1 - χ u) + χ u * φ u := by simp only [G, B]; ring
      rw [this]
      rcases h4.lt_or_eq with h5 | h5
      · have := mul_nonneg h3 h2.le; linarith
      · rw [h5]; linarith
    · rw [hG1 u hu]; exact one_pos
  have hGcont : Continuous G := continuous_const.add hB.continuous
  obtain ⟨u₀, -, hu₀⟩ := (isCompact_closedBall (0 : Space d) r).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hr.le⟩ hGcont.continuousOn
  have hφG : ∀ u ∈ Metric.closedBall (0 : Space d) (θ * r), G =ᶠ[𝓝 u] φ := by
    intro u hu
    have h2 : u ∈ Metric.ball (0 : Space d) ((2 * θ + 1) / 3 * r) :=
      Metric.closedBall_subset_ball (by nlinarith) hu
    filter_upwards [Metric.isOpen_ball.mem_nhds h2] with v hv
    have : χ v = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hv)
    simp [G, B, this]
  -- bounds of the second derivatives
  have hbd : ∀ j : Fin d, ∃ K, ∀ u, ‖pureD B j u‖ ≤ K := fun j =>
    (compact_pureD hBc j).exists_bound_of_continuous (continuous_pureD hB j)
  choose K hK using hbd
  have hK0 : ∀ j, 0 ≤ K j := fun j => (norm_nonneg _).trans (hK j 0)
  have hlapB : ∀ u ∈ Metric.closedBall (0 : Space d) (θ * r), ∑ j, pureD B j u = -lam * G u := by
    intro u hu
    have hur : u ∈ Metric.ball (0 : Space d) r := Metric.closedBall_subset_ball (by nlinarith) hu
    have e1 : B =ᶠ[𝓝 u] fun v => φ v + -1 := (hφG u hu).mono fun v hv => by
      have : 1 + B v = φ v := hv
      linarith
    have e2 : (Δ fun v => φ v + -1) u = (Δ φ) u := by
      have := (hsmooth.contDiffAt (Metric.isOpen_ball.mem_nhds hur)).laplacian_add
        (contDiffAt_const (c := (-1 : ℝ)))
      rw [InnerProductSpace.laplacian_const, Pi.zero_apply, add_zero] at this
      exact this
    rw [← laplacian_eq_sum, (InnerProductSpace.laplacian_congr_nhds e1).eq_of_nhds, e2, hlap u hur,
      (hφG u hu).eq_of_nhds]
  refine ⟨G, min 1 (G u₀), ∑ j, K j, lt_min one_pos (hGpos u₀), Finset.sum_nonneg fun j _ => hK0 j,
    fun u => ?_, fun u hu => (hφG u hu).eq_of_nhds, fun τ hτ => ?_⟩
  · by_cases hu : u ∈ Metric.ball (0 : Space d) r
    · exact (min_le_right _ _).trans (hu₀ (Metric.ball_subset_closedBall hu))
    · rw [hG1 u hu]; exact min_le_left _ _
  obtain ⟨h₀, hh₀, happ⟩ := second_diff_uniform hB hBc (τ := τ / (d + 1)) (by positivity)
  refine ⟨h₀, hh₀, fun h hh hle u => ?_⟩
  have hd : (d : ℝ) * (τ / (d + 1)) ≤ τ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have key : (-(∑ j, pureD B j u) - τ) * h ^ 2 ≤ negDiff G h u := by
    have h5 : ∀ j ∈ (Finset.univ : Finset (Fin d)), (-pureD B j u - τ / (d + 1)) * h ^ 2 ≤
        2 * G u - G (u + h • unitV j) - G (u - h • unitV j) := by
      intro j _
      have := (abs_le.mp (happ h hh hle j u)).2
      simp only [G]
      linarith
    have h6 := Finset.sum_le_sum h5
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    refine le_trans ?_ h6
    have : 0 ≤ h ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) this
  constructor
  · intro hu
    rw [hlapB u hu] at key
    simpa using key
  · refine le_trans ?_ key
    have : ∑ j, pureD B j u ≤ ∑ j, K j := Finset.sum_le_sum fun j _ => (le_abs_self _).trans (hK j u)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end HubbardCoexistence.Phys.Droplet
