-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.BindingGap.Radial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib

/-! # Bounds for the first two Dirichlet eigenvalues of the unit ball -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.BindingGap

open scoped BigOperators ContDiff
open MeasureTheory

variable {d : ℕ}

/-! ### Min-max sets -/

lemma energy_nonneg (u : Space d → ℝ) : 0 ≤ dirichletEnergy u :=
  integral_nonneg fun _ => sq_nonneg _

lemma mass_pos {Ω : Set (Space d)} {u : Space d → ℝ} (hu : IsTest Ω u) (h0 : u ≠ 0) :
    0 < l2Mass u := by
  obtain ⟨hs, hc, -⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have h3 : HasCompactSupport fun x => u x ^ 2 :=
    HasCompactSupport.intro hc fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_pow two_ne_zero]
  exact (hs.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero h3
    (fun x => sq_nonneg _) (x := x) (pow_ne_zero 2 hx)

lemma exists_ne_zero_of_finrank {k : ℕ} (hk : 1 ≤ k) {W : Submodule ℝ (Space d → ℝ)}
    (hW : Module.finrank ℝ W = k) : ∃ u ∈ W, u ≠ 0 := by
  by_contra hne
  push Not at hne
  have : W = ⊥ := (Submodule.eq_bot_iff W).2 hne
  rw [this, finrank_bot] at hW
  omega

/-- A trial space bounds the eigenvalue from above. -/
lemma eig_le_of_trial {Ω : Set (Space d)} {k : ℕ} (hk : 1 ≤ k) {ν : ℝ}
    (W : Submodule ℝ (Space d → ℝ)) (hW : Module.finrank ℝ W = k) (ht : ∀ u ∈ W, IsTest Ω u)
    (hE : ∀ u ∈ W, dirichletEnergy u ≤ ν * l2Mass u) : dirichletEig k Ω ≤ ν := by
  refine csInf_le ⟨0, ?_⟩ ⟨W, hW, ht, hE⟩
  rintro μ ⟨W', hW', ht', hE'⟩
  obtain ⟨u, hu, hu0⟩ := exists_ne_zero_of_finrank hk hW'
  have h1 := mass_pos (ht' u hu) hu0
  by_contra hμ
  push Not at hμ
  nlinarith [hE' u hu, energy_nonneg u]

/-- A lower bound for all test functions bounds the first eigenvalue from below. -/
lemma le_eig_one {Ω : Set (Space d)} {μ : ℝ} (hpos : 0 < dirichletEig 1 Ω)
    (h : ∀ u, IsTest Ω u → μ * l2Mass u ≤ dirichletEnergy u) : μ ≤ dirichletEig 1 Ω := by
  refine le_csInf ?_ ?_
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [dirichletEig, hne, Real.sInf_empty] at hpos
    exact lt_irrefl _ hpos
  · rintro ν ⟨W, hW, ht, hE⟩
    obtain ⟨u, hu, hu0⟩ := exists_ne_zero_of_finrank le_rfl hW
    exact le_of_mul_le_mul_right ((h u (ht u hu)).trans (hE u hu)) (mass_pos (ht u hu) hu0)

/-! ### Integration of functions supported in the ball -/

lemma integrable_of_support {f : Space d → ℝ} (hf : Continuous f) {ρ : ℝ}
    (h0 : ∀ x : Space d, ρ < ‖x‖ ^ 2 → f x = 0) : Integrable f := by
  have hK : IsCompact {x : Space d | ‖x‖ ^ 2 ≤ ρ} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Space d)) (r := ρ + 1)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    have : ‖x‖ ^ 2 ≤ ρ := hx
    nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  exact hf.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK fun x hx => h0 x (not_le.1 hx))

/-- Polar coordinates for a radial function supported in the unit ball. -/
lemma integral_radial [NeZero d] (f : ℝ → ℝ) (hf : ∀ y, 1 < y → f y = 0) :
    ∫ x : Space d, f ‖x‖ = d * volume.real (Metric.ball (0 : Space d) 1) *
      ∫ y in (0 : ℝ)..1, y ^ (d - 1) * f y := by
  have : Nonempty (Fin d) := ⟨0⟩
  rw [integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin,
    intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0)]
  · simp only [nsmul_eq_mul, smul_eq_mul]; ring
  · rintro y ⟨hy, hy'⟩
    have : 1 < y := by
      by_contra h
      exact hy' ⟨hy, not_lt.1 h⟩
    rw [hf y this, mul_zero]

lemma integral_radial_nonneg [NeZero d] (f : ℝ → ℝ) (hf : ∀ y, 1 < y → f y = 0)
    (h : 0 ≤ ∫ y in (0 : ℝ)..1, y ^ (d - 1) * f y) : 0 ≤ ∫ x : Space d, f ‖x‖ := by
  rw [integral_radial f hf]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) h

/-- An odd function has integral zero. -/
lemma integral_odd {f : Space d → ℝ} (hf : ∀ x, f (-x) = -f x) : ∫ x, f x = 0 := by
  have h := integral_neg_eq_self f (volume : Measure (Space d))
  simp_rw [hf, integral_neg] at h
  linarith

/-! ### Radial trial functions -/

/-- `(α + β x_i) Q(|x|^2)`. -/
def trialFun (Q : ℝ → ℝ) (i : Fin d) (α β : ℝ) (x : Space d) : ℝ := (α + β * x i) * Q (‖x‖ ^ 2)

lemma trialFun_isTest {Q : ℝ → ℝ} (hQ : ContDiff ℝ ∞ Q) {ρ : ℝ} (hρ : ρ < 1)
    (hz : ∀ s, ρ < s → Q s = 0) (i : Fin d) (α β : ℝ) :
    IsTest (Metric.ball 0 1) (trialFun Q i α β) := by
  have hcl : IsClosed {x : Space d | ‖x‖ ^ 2 ≤ ρ} := isClosed_le (by fun_prop) continuous_const
  have hsub : {x : Space d | ‖x‖ ^ 2 ≤ ρ} ⊆ Metric.ball 0 1 := fun x hx => by
    rw [mem_ball_zero_iff]
    have : ‖x‖ ^ 2 ≤ ρ := hx
    nlinarith [norm_nonneg x]
  have h0 : ∀ x : Space d, x ∉ {x : Space d | ‖x‖ ^ 2 ≤ ρ} → trialFun Q i α β x = 0 := fun x hx => by
    rw [trialFun, hz _ (not_le.1 hx), mul_zero]
  refine ⟨(contDiff_const.add (contDiff_const.mul (contDiff_coord i))).mul (contDiff_radial hQ),
    HasCompactSupport.intro (Metric.isCompact_of_isClosed_isBounded hcl
      (Metric.isBounded_ball.subset hsub)) h0, ?_⟩
  refine (closure_minimal (fun x hx => ?_) hcl).trans hsub
  by_contra h
  exact hx (h0 x h)

lemma trialFun_grad {Q Q1 : ℝ → ℝ} (h1 : ∀ s, HasDerivAt Q (Q1 s) s) (i : Fin d) (α β : ℝ)
    (x : Space d) :
    ‖fderiv ℝ (trialFun Q i α β) x‖ ^ 2 =
      β ^ 2 * Q (‖x‖ ^ 2) ^ 2 + 4 * β * x i * (α + β * x i) * Q (‖x‖ ^ 2) * Q1 (‖x‖ ^ 2) +
        4 * (α + β * x i) ^ 2 * ‖x‖ ^ 2 * Q1 (‖x‖ ^ 2) ^ 2 := by
  have hd1 := (((hasFDerivAt_coord i x).const_mul β).const_add α).mul
    (hasFDerivAt_radial x (h1 (‖x‖ ^ 2)))
  have hd2 : ∀ j, fderiv ℝ (trialFun Q i α β) x (ev j) =
      2 * (α + β * x i) * Q1 (‖x‖ ^ 2) * x j + if j = i then β * Q (‖x‖ ^ 2) else 0 := by
    intro j
    have h := hd1.fderiv
    rw [show trialFun Q i α β = (fun x : Space d => α + β * x i) * fun x => Q (‖x‖ ^ 2) from rfl, h]
    simp only [add_apply, smul_apply, innerSL_apply_apply, inner_ev, smul_eq_mul, nsmul_eq_mul]
    by_cases hj : j = i
    · subst hj; simp; ring
    · have : (EuclideanSpace.proj i : Space d →L[ℝ] ℝ) (ev j) = 0 := by
        simp [Ne.symm hj]
      rw [this, ite_eq_right hj]; push_cast; ring
  rw [norm_sq_clm]
  simp_rw [hd2, add_sq, Finset.sum_add_distrib]
  have e1 : ∑ j, (2 * (α + β * x i) * Q1 (‖x‖ ^ 2) * x j) ^ 2 =
      (2 * (α + β * x i) * Q1 (‖x‖ ^ 2)) ^ 2 * ‖x‖ ^ 2 := by
    rw [← sum_coord_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1]
  simp only [mul_ite, mul_zero, ite_pow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp
  ring

/-- The two-dimensional trial space. -/
def trialMap (Q : ℝ → ℝ) (i : Fin d) : (Fin 2 → ℝ) →ₗ[ℝ] (Space d → ℝ) where
  toFun p := trialFun Q i (p 0) (p 1)
  map_add' p q := by ext x; simp [trialFun]; ring
  map_smul' c p := by ext x; simp [trialFun]; ring

lemma trialMap_injective {Q : ℝ → ℝ} (i : Fin d) {t : ℝ} (ht : 0 < t) (hQ : Q (t ^ 2) ≠ 0) :
    Function.Injective (trialMap Q i) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have e1 : ‖t • ev i‖ ^ 2 = t ^ 2 := by rw [norm_smul]; simp
  have h1 := congrFun hp (t • ev i)
  have h2 := congrFun hp (-(t • ev i))
  simp only [trialMap, LinearMap.coe_mk, AddHom.coe_mk, trialFun, norm_neg, e1] at h1 h2
  simp at h1 h2
  have h1' := h1.resolve_right (by simpa using hQ)
  have h2' := h2.resolve_right (by simpa using hQ)
  have h3 : p 0 = 0 := by linarith
  have h4 : p 1 = 0 := by
    have : p 1 * t = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right ht.ne'
  ext j; fin_cases j <;> simp [h3, h4]

/-- A radial profile with two one-dimensional inequalities bounds the second eigenvalue. -/
theorem eig_two_le [NeZero d] {Q Q1 : ℝ → ℝ} (hQ : ContDiff ℝ ∞ Q) (hQ1 : Continuous Q1)
    (h1 : ∀ s, HasDerivAt Q (Q1 s) s) {ρ : ℝ} (hρ : ρ < 1) (hz : ∀ s, ρ < s → Q s = 0)
    {t : ℝ} (ht : 0 < t) (hQt : Q (t ^ 2) ≠ 0) {ν : ℝ}
    (hA : 0 ≤ ∫ y in (0 : ℝ)..1, y ^ (d - 1) *
      (ν * Q (y ^ 2) ^ 2 - 4 * y ^ 2 * Q1 (y ^ 2) ^ 2))
    (hB : 0 ≤ ∫ y in (0 : ℝ)..1, y ^ (d - 1) *
      (ν * y ^ 2 * Q (y ^ 2) ^ 2 - d * Q (y ^ 2) ^ 2 - 4 * y ^ 2 * Q (y ^ 2) * Q1 (y ^ 2) -
        4 * (y ^ 2) ^ 2 * Q1 (y ^ 2) ^ 2)) :
    dirichletEig 2 (Metric.ball (0 : Space d) 1) ≤ ν := by
  have hz1 : ∀ s, ρ < s → Q1 s = 0 := fun s hs => by
    have h : Q =ᶠ[nhds s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hs] with r hr using hz r hr
    exact ((h1 s).congr_of_eventuallyEq h.symm).unique (hasDerivAt_const s (0 : ℝ))
  have hQc : Continuous Q := hQ.continuous
  have hρ1 : ∀ y : ℝ, 1 < y → ρ < y ^ 2 := fun y hy => by nlinarith
  set A : Space d → ℝ := fun x => ν * Q (‖x‖ ^ 2) ^ 2 - 4 * ‖x‖ ^ 2 * Q1 (‖x‖ ^ 2) ^ 2 with hAdef
  set B : Fin d → Space d → ℝ := fun i x => ν * x i ^ 2 * Q (‖x‖ ^ 2) ^ 2 - Q (‖x‖ ^ 2) ^ 2 -
    4 * x i ^ 2 * Q (‖x‖ ^ 2) * Q1 (‖x‖ ^ 2) - 4 * x i ^ 2 * ‖x‖ ^ 2 * Q1 (‖x‖ ^ 2) ^ 2 with hBdef
  set C : Fin d → Space d → ℝ := fun i x => x i * (2 * ν * Q (‖x‖ ^ 2) ^ 2 -
    4 * Q (‖x‖ ^ 2) * Q1 (‖x‖ ^ 2) - 8 * ‖x‖ ^ 2 * Q1 (‖x‖ ^ 2) ^ 2) with hCdef
  have iA : Integrable A := integrable_of_support (ρ := ρ) (by fun_prop) fun x hx => by
    simp [hAdef, hz _ hx, hz1 _ hx]
  have iB : ∀ i, Integrable (B i) := fun i =>
    integrable_of_support (ρ := ρ) (by fun_prop) fun x hx => by
      simp [hBdef, hz _ hx, hz1 _ hx]
  have iC : ∀ i, Integrable (C i) := fun i =>
    integrable_of_support (ρ := ρ) (by fun_prop) fun x hx => by
      simp [hCdef, hz _ hx, hz1 _ hx]
  have pA : 0 ≤ ∫ x, A x := integral_radial_nonneg
    (fun y => ν * Q (y ^ 2) ^ 2 - 4 * y ^ 2 * Q1 (y ^ 2) ^ 2)
    (fun y hy => by simp [hz _ (hρ1 y hy), hz1 _ (hρ1 y hy)]) hA
  have pB : 0 ≤ ∑ i, ∫ x, B i x := by
    have h := integral_radial_nonneg (d := d)
      (fun y => ν * y ^ 2 * Q (y ^ 2) ^ 2 - d * Q (y ^ 2) ^ 2 - 4 * y ^ 2 * Q (y ^ 2) * Q1 (y ^ 2) -
        4 * (y ^ 2) ^ 2 * Q1 (y ^ 2) ^ 2)
      (fun y hy => by simp [hz _ (hρ1 y hy), hz1 _ (hρ1 y hy)]) hB
    rw [← integral_finsetSum _ fun i _ => iB i]
    refine h.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    simp only [hBdef]
    have hsum : ∀ i, ν * x i ^ 2 * Q (‖x‖ ^ 2) ^ 2 - Q (‖x‖ ^ 2) ^ 2 -
        4 * x i ^ 2 * Q (‖x‖ ^ 2) * Q1 (‖x‖ ^ 2) - 4 * x i ^ 2 * ‖x‖ ^ 2 * Q1 (‖x‖ ^ 2) ^ 2 =
        x i ^ 2 * (ν * Q (‖x‖ ^ 2) ^ 2 - 4 * Q (‖x‖ ^ 2) * Q1 (‖x‖ ^ 2) -
          4 * ‖x‖ ^ 2 * Q1 (‖x‖ ^ 2) ^ 2) - Q (‖x‖ ^ 2) ^ 2 := fun i => by ring
    simp_rw [hsum]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_coord_sq]
    simp
    ring
  have pC : ∀ i, ∫ x, C i x = 0 := fun i => integral_odd fun x => by
    simp [hCdef]
  obtain ⟨i, hi⟩ : ∃ i, 0 ≤ ∫ x, B i x := by
    by_contra hne
    push Not at hne
    have : Nonempty (Fin d) := ⟨0⟩
    exact absurd pB (not_le.2 (Finset.sum_neg (fun i _ => hne i) Finset.univ_nonempty))
  refine eig_le_of_trial one_le_two (LinearMap.range (trialMap Q i)) ?_ ?_ ?_
  · rw [LinearMap.finrank_range_of_inj (trialMap_injective i ht hQt), Module.finrank_fin_fun]
  · rintro _ ⟨p, rfl⟩
    exact trialFun_isTest hQ hρ hz i _ _
  · rintro _ ⟨p, rfl⟩
    have ht' : IsTest (Metric.ball 0 1) (trialFun Q i (p 0) (p 1)) := trialFun_isTest hQ hρ hz i _ _
    change dirichletEnergy (trialFun Q i (p 0) (p 1)) ≤ ν * l2Mass (trialFun Q i (p 0) (p 1))
    have key : ν * l2Mass (trialFun Q i (p 0) (p 1)) - dirichletEnergy (trialFun Q i (p 0) (p 1)) =
        p 0 ^ 2 * (∫ x, A x) + p 1 ^ 2 * (∫ x, B i x) + p 0 * p 1 * ∫ x, C i x := by
      have iAB : Integrable fun x => p 0 ^ 2 * A x + p 1 ^ 2 * B i x :=
        (iA.const_mul _).add ((iB i).const_mul _)
      rw [l2Mass, dirichletEnergy, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_const_mul, ← integral_sub ((integrable_mass ht'.1 ht'.2.1).const_mul ν)
          (integrable_energy ht'.1 ht'.2.1),
        ← integral_add (iA.const_mul _) ((iB i).const_mul _),
        ← integral_add iAB ((iC i).const_mul _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [trialFun_grad h1, trialFun, hAdef, hBdef, hCdef]
      ring
    rw [pC i, mul_zero, add_zero] at key
    nlinarith [mul_nonneg (sq_nonneg (p 0)) pA, mul_nonneg (sq_nonneg (p 1)) hi]

end HubbardCoexistence.Phys.BindingGap
