-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.Continuum
import Mathlib

/-! # Test functions and Dirichlet eigenvalues: scaling, positivity, the ball constant -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.FreeDomain

open scoped BigOperators ContDiff Pointwise
open MeasureTheory

variable {d : ℕ}

/-! ### Test functions -/

theorem isTest_zero (Ω : Set (Space d)) : IsTest Ω (0 : Space d → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩

theorem isTest_add {Ω : Set (Space d)} {u v : Space d → ℝ} (hu : IsTest Ω u) (hv : IsTest Ω v) :
    IsTest Ω (u + v) :=
  ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, (tsupport_add u v).trans (Set.union_subset hu.2.2 hv.2.2)⟩

theorem isTest_smul {Ω : Set (Space d)} {u : Space d → ℝ} (c : ℝ) (hu : IsTest Ω u) :
    IsTest Ω (c • u) := by
  refine ⟨hu.1.const_smul c, hu.2.1.smul_left (f := fun _ => c), ?_⟩
  exact (closure_mono (Function.support_const_smul_subset c u)).trans hu.2.2

theorem isTest_span {Ω : Set (Space d)} {s : Set (Space d → ℝ)} (hs : ∀ u ∈ s, IsTest Ω u) :
    ∀ u ∈ Submodule.span ℝ s, IsTest Ω u := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => exact isTest_zero Ω
  | add x y _ _ hx hy => exact isTest_add hx hy
  | smul c x _ hx => exact isTest_smul c hx

theorem test_diff {u : Space d → ℝ} (h1 : ContDiff ℝ ∞ u) : Differentiable ℝ u :=
  h1.differentiable (by simp)

theorem test_fderiv_cont {u : Space d → ℝ} (h1 : ContDiff ℝ ∞ u) : Continuous (fderiv ℝ u) :=
  h1.continuous_fderiv (by simp)

theorem integrable_sq {u : Space d → ℝ} (h1 : ContDiff ℝ ∞ u) (h2 : HasCompactSupport u) :
    Integrable fun x => u x ^ 2 := by
  have hc : HasCompactSupport fun x => u x ^ 2 :=
    h2.mono fun x hx => by
      simp only [Function.mem_support] at hx ⊢
      intro h; exact hx (by simp [h])
  exact Continuous.integrable_of_hasCompactSupport (h1.continuous.pow 2) hc

theorem integrable_energy {u : Space d → ℝ} (h1 : ContDiff ℝ ∞ u) (h2 : HasCompactSupport u) :
    Integrable fun x => ‖fderiv ℝ u x‖ ^ 2 := by
  have hc : HasCompactSupport fun x => ‖fderiv ℝ u x‖ ^ 2 :=
    (h2.fderiv ℝ).mono fun x hx => by
      simp only [Function.mem_support] at hx ⊢
      intro h; exact hx (by simp [h])
  exact Continuous.integrable_of_hasCompactSupport ((test_fderiv_cont h1).norm.pow 2) hc

theorem dirichletEnergy_nonneg (u : Space d → ℝ) : 0 ≤ dirichletEnergy u :=
  integral_nonneg fun _ => by positivity

theorem l2Mass_nonneg (u : Space d → ℝ) : 0 ≤ l2Mass u :=
  integral_nonneg fun _ => by positivity

theorem l2Mass_pos {Ω : Set (Space d)} {u : Space d → ℝ} (hu : IsTest Ω u) (h0 : u ≠ 0) :
    0 < l2Mass u := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact (hu.1.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hu.2.1.comp_left (g := fun t : ℝ => t ^ 2) (by simp)) (fun y => sq_nonneg _)
    (x := x) (pow_ne_zero 2 hx)

/-! ### The min-max set -/

/-- The set of admissible bounds in the min-max principle. -/
def eigSet (k : ℕ) (Ω : Set (Space d)) : Set ℝ :=
  {μ : ℝ | ∃ W : Submodule ℝ (Space d → ℝ), Module.finrank ℝ W = k ∧
    (∀ u ∈ W, IsTest Ω u) ∧ ∀ u ∈ W, dirichletEnergy u ≤ μ * l2Mass u}

theorem dirichletEig_eq (k : ℕ) (Ω : Set (Space d)) : dirichletEig k Ω = sInf (eigSet k Ω) := rfl

theorem exists_ne_zero_of_finrank {k : ℕ} (hk : 1 ≤ k) {W : Submodule ℝ (Space d → ℝ)}
    (hW : Module.finrank ℝ W = k) : ∃ u ∈ W, u ≠ 0 := by
  have : 0 < Module.finrank ℝ W := by omega
  have := Module.finite_of_finrank_pos this
  have := Module.finrank_pos_iff_exists_ne_zero.1 ‹0 < Module.finrank ℝ W›
  obtain ⟨⟨u, hu⟩, h0⟩ := this
  exact ⟨u, hu, fun h => h0 (Subtype.ext h)⟩

/-- A Poincaré-type inequality on `Ω` bounds the min-max set below. -/
theorem eigSet_lower {k : ℕ} (hk : 1 ≤ k) {Ω : Set (Space d)} {c : ℝ}
    (hc : ∀ u, IsTest Ω u → c * l2Mass u ≤ dirichletEnergy u) : ∀ μ ∈ eigSet k Ω, c ≤ μ := by
  rintro μ ⟨W, hW, hT, hE⟩
  obtain ⟨u, hu, h0⟩ := exists_ne_zero_of_finrank hk hW
  exact le_of_mul_le_mul_right ((hc u (hT u hu)).trans (hE u hu)) (l2Mass_pos (hT u hu) h0)

theorem eigSet_bddBelow {k : ℕ} (hk : 1 ≤ k) (Ω : Set (Space d)) : BddBelow (eigSet k Ω) :=
  ⟨0, fun μ hμ => eigSet_lower hk (fun u _ => by simpa using dirichletEnergy_nonneg u) μ hμ⟩

theorem dirichletEig_nonneg {k : ℕ} (hk : 1 ≤ k) (Ω : Set (Space d)) : 0 ≤ dirichletEig k Ω :=
  Real.sInf_nonneg fun μ hμ =>
    eigSet_lower hk (fun u _ => by simpa using dirichletEnergy_nonneg u) μ hμ

theorem dirichletEnergy_smul (c : ℝ) {u : Space d → ℝ} (hu : Differentiable ℝ u) :
    dirichletEnergy (c • u) = c ^ 2 * dirichletEnergy u := by
  unfold dirichletEnergy
  rw [← integral_const_mul]
  congr 1; ext x
  rw [fderiv_const_smul (hu x), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem l2Mass_smul (c : ℝ) (u : Space d → ℝ) : l2Mass (c • u) = c ^ 2 * l2Mass u := by
  unfold l2Mass
  rw [← integral_const_mul]
  congr 1; ext x
  simp [mul_pow]

/-- The first eigenvalue is a lower bound for the Rayleigh quotient of every test function. -/
theorem eig_one_mul_le {Ω : Set (Space d)} {u : Space d → ℝ} (hu : IsTest Ω u) :
    dirichletEig 1 Ω * l2Mass u ≤ dirichletEnergy u := by
  by_cases h0 : u = 0
  · subst h0
    simpa [l2Mass] using dirichletEnergy_nonneg (0 : Space d → ℝ)
  have hm := l2Mass_pos hu h0
  rw [← le_div_iff₀ hm]
  refine csInf_le (eigSet_bddBelow le_rfl Ω) ⟨Submodule.span ℝ {u}, finrank_span_singleton h0, ?_, ?_⟩
  · exact isTest_span (by simpa using hu)
  · intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [dirichletEnergy_smul c (test_diff hu.1), l2Mass_smul]
    refine le_of_eq ?_
    field_simp

/-! ### Scaling -/

theorem l2Mass_scale {c : ℝ} (hc : 0 < c) (u : Space d → ℝ) :
    l2Mass (fun x => u (c • x)) = (c ^ d)⁻¹ * l2Mass u := by
  unfold l2Mass
  have := Measure.integral_comp_smul (volume : Measure (Space d)) (fun x => u x ^ 2) c
  rw [this, finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul]

theorem dirichletEnergy_scale {c : ℝ} (hc : 0 < c) (u : Space d → ℝ) :
    dirichletEnergy (fun x => u (c • x)) = c ^ 2 * ((c ^ d)⁻¹ * dirichletEnergy u) := by
  unfold dirichletEnergy
  have := Measure.integral_comp_smul (volume : Measure (Space d)) (fun x => ‖fderiv ℝ u x‖ ^ 2) c
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity : (0:ℝ) < (c ^ d)⁻¹), smul_eq_mul] at this
  rw [← this, ← integral_const_mul]
  congr 1; ext x
  rw [fderiv_comp_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem isTest_scale {c r : ℝ} (hc : 0 < c) {u : Space d → ℝ} (hu : IsTest (Metric.ball 0 r) u) :
    IsTest (Metric.ball 0 (r / c)) fun x => u (c • x) := by
  refine ⟨hu.1.comp (contDiff_const_smul c), hu.2.1.comp_smul hc.ne', ?_⟩
  intro x hx
  have h1 : c • x ∈ tsupport u :=
    tsupport_comp_subset_preimage u (continuous_const_smul c) hx
  have h2 := hu.2.2 h1
  rw [mem_ball_zero_iff] at h2 ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc] at h2
  rw [lt_div_iff₀ hc]; linarith

theorem eigSet_scale {k : ℕ} {c r μ : ℝ} (hc : 0 < c)
    (hμ : μ ∈ eigSet k (Metric.ball (0 : Space d) r)) :
    c ^ 2 * μ ∈ eigSet k (Metric.ball (0 : Space d) (r / c)) := by
  obtain ⟨W, hW, hT, hE⟩ := hμ
  let e : (Space d → ℝ) ≃ₗ[ℝ] (Space d → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (Homeomorph.smulOfNeZero (α := Space d) c hc.ne').toEquiv
  have he : ∀ u x, e u x = u (c • x) := fun u x => rfl
  refine ⟨W.map (e : (Space d → ℝ) →ₗ[ℝ] _), by rw [LinearEquiv.finrank_map_eq, hW], ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact isTest_scale hc (hT u hu)
  · rintro _ ⟨u, hu, rfl⟩
    change dirichletEnergy (fun x => u (c • x)) ≤ _ * l2Mass (fun x => u (c • x))
    rw [dirichletEnergy_scale hc, l2Mass_scale hc]
    have := hE u hu
    have h2 : 0 ≤ c ^ 2 * (c ^ d)⁻¹ := by positivity
    calc _ = c ^ 2 * (c ^ d)⁻¹ * dirichletEnergy u := by ring
      _ ≤ c ^ 2 * (c ^ d)⁻¹ * (μ * l2Mass u) := by gcongr
      _ = _ := by ring

theorem eig_ball_scaling (k : ℕ) (r : ℝ) (hr : 0 < r) :
    dirichletEig k (Metric.ball (0 : Space d) r) =
      dirichletEig k (Metric.ball (0 : Space d) 1) / r ^ 2 := by
  have hset : eigSet k (Metric.ball (0 : Space d) r) =
      (r⁻¹ ^ 2) • eigSet k (Metric.ball (0 : Space d) 1) := by
    ext μ
    constructor
    · intro hμ
      have := eigSet_scale hr hμ
      rw [div_self hr.ne'] at this
      exact ⟨_, this, by simp only [smul_eq_mul]; field_simp⟩
    · rintro ⟨ν, hν, rfl⟩
      have := eigSet_scale (inv_pos.2 hr) hν
      simpa using this
  rw [dirichletEig_eq, dirichletEig_eq, hset, Real.sInf_smul_of_nonneg (by positivity), smul_eq_mul]
  rw [inv_pow, div_eq_mul_inv, mul_comm]

/-! ### Positivity -/

/-- Poincaré inequality on the unit ball. -/
theorem poincare_unit_ball (hd : 1 ≤ d) {u : Space d → ℝ}
    (hu : IsTest (Metric.ball (0 : Space d) 1) u) : 1 / 4 * l2Mass u ≤ dirichletEnergy u := by
  obtain ⟨h1, h2, h3⟩ := hu
  let i₀ : Fin d := ⟨0, hd⟩
  let e : Space d := EuclideanSpace.single i₀ 1
  have he : ‖e‖ = 1 := by simp [e]
  let g : Space d →L[ℝ] ℝ := EuclideanSpace.proj i₀
  have hge : g e = 1 := by simp [g, e]
  have hgn : ∀ x, |g x| ≤ ‖x‖ := fun x => by
    simpa [g] using PiLp.norm_apply_le x i₀
  have hud := test_diff h1
  have hfd : ∀ x, fderiv ℝ (fun y => u y ^ 2) x e = 2 * u x * fderiv ℝ u x e := fun x => by
    rw [fderiv_fun_pow 2 (hud x)]; simp
  have hc2 : HasCompactSupport fun x => u x ^ 2 := h2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hcont : Continuous fun x => fderiv ℝ u x e := (test_fderiv_cont h1).clm_apply continuous_const
  have hI1 : Integrable fun x => (2 * u x * fderiv ℝ u x e) * g x := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((continuous_const.mul h1.continuous).mul hcont).mul g.continuous
    · refine h2.mono fun x hx => ?_
      simp only [Function.mem_support] at hx ⊢
      intro h; exact hx (by simp [h])
  have hI2 : Integrable fun x => u x ^ 2 * fderiv ℝ g x e := by
    simp only [ContinuousLinearMap.fderiv, hge, mul_one]
    exact integrable_sq h1 h2
  have hI3 : Integrable fun x => u x ^ 2 * g x := by
    refine Continuous.integrable_of_hasCompactSupport ((h1.continuous.pow 2).mul g.continuous) ?_
    exact hc2.mul_right
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Space d)))
    (f := fun y => u y ^ 2) (g := g) (v := e) (by simpa only [hfd] using hI1) hI2 hI3
    (fun x _ => (hud x).pow 2) (fun x _ => g.differentiableAt)
  simp only [ContinuousLinearMap.fderiv, hge, mul_one, hfd] at hparts
  have hbound : -∫ x, (2 * u x * fderiv ℝ u x e) * g x ≤
      ∫ x, (1 / 2 * u x ^ 2 + 2 * ‖fderiv ℝ u x‖ ^ 2) := by
    rw [← integral_neg]
    refine integral_mono hI1.neg
      (((integrable_sq h1 h2).const_mul _).add ((integrable_energy h1 h2).const_mul _)) fun x => ?_
    dsimp only
    by_cases hx : x ∈ tsupport u
    · have hx1 : |g x| ≤ 1 := (hgn x).trans (mem_ball_zero_iff.1 (h3 hx)).le
      have hx2 : |fderiv ℝ u x e| ≤ ‖fderiv ℝ u x‖ := by
        simpa [he] using (fderiv ℝ u x).le_opNorm e
      have hx3 : |fderiv ℝ u x e * g x| ≤ ‖fderiv ℝ u x‖ := by
        rw [abs_mul]
        calc _ ≤ ‖fderiv ℝ u x‖ * 1 := by gcongr
          _ = _ := mul_one _
      have hx4 : (fderiv ℝ u x e * g x) ^ 2 ≤ ‖fderiv ℝ u x‖ ^ 2 := by
        rw [← sq_abs]; gcongr
      nlinarith [sq_nonneg (u x + 2 * (fderiv ℝ u x e * g x))]
    · have : u x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [this]; simp
  rw [integral_add ((integrable_sq h1 h2).const_mul _) ((integrable_energy h1 h2).const_mul _),
    integral_const_mul, integral_const_mul] at hbound
  unfold l2Mass dirichletEnergy
  linarith

/-- Squares of sums with at most one nonzero term. -/
theorem norm_sum_sq_of_disjoint {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] (f : ι → E)
    (hf : ∀ i j, i ≠ j → f i = 0 ∨ f j = 0) : ‖∑ i, f i‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  classical
  by_cases h : ∃ i, f i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have h0 : ∀ j, j ≠ i → f j = 0 := fun j hj => (hf j i hj).resolve_right hi
    rw [Finset.sum_eq_single i (fun j _ hj => h0 j hj) (by simp),
      Finset.sum_eq_single i (fun j _ hj => by simp [h0 j hj]) (by simp)]
  · push Not at h
    simp [h]

/-- Finitely many translates of one bump with disjoint supports in the unit ball. -/
theorem eigSet_unit_nonempty (hd : 1 ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    (eigSet k (Metric.ball (0 : Space d) 1)).Nonempty := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  let i₀ : Fin d := ⟨0, hd⟩
  let e : Space d := EuclideanSpace.single i₀ 1
  have he : ‖e‖ = 1 := by simp [e]
  let φ : ContDiffBump (0 : Space d) := ⟨1 / (16 * k), 1 / (8 * k), by positivity, by gcongr; norm_num⟩
  have hφd : ContDiff ℝ ∞ φ := φ.contDiff
  have hφc : HasCompactSupport φ := φ.hasCompactSupport
  have hφ0 : φ 0 = 1 := φ.one_of_mem_closedBall (by simp; positivity)
  let c : Fin k → Space d := fun i => ((i : ℝ) / (2 * k)) • e
  let u : Fin k → Space d → ℝ := fun i x => φ (x - c i)
  have hcn : ∀ i, ‖c i‖ ≤ 1 / 2 := fun i => by
    simp only [c, norm_smul, he, mul_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (i : ℝ) ≤ k := by exact_mod_cast i.2.le
    linarith
  have hsep : ∀ i j, i ≠ j → 1 / (2 * k) ≤ ‖c i - c j‖ := fun i j hij => by
    simp only [c, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs, ← sub_div]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * k)]
    gcongr
    have h1 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := by
      apply Int.one_le_abs
      have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      omega
    exact_mod_cast h1
  have hts : ∀ i x, x ∈ tsupport (u i) → ‖x - c i‖ ≤ 1 / (8 * k) := fun i x hx => by
    have h1 : x - c i ∈ tsupport φ :=
      tsupport_comp_subset_preimage φ (by fun_prop : Continuous fun x : Space d => x - c i) hx
    rw [φ.tsupport_eq, mem_closedBall_zero_iff] at h1
    exact h1
  have hdisj : ∀ x i j, i ≠ j → x ∉ tsupport (u i) ∨ x ∉ tsupport (u j) := fun x i j hij => by
    by_contra h
    push Not at h
    have h1 := hts i x h.1
    have h2 := hts j x h.2
    have h3 := hsep i j hij
    have h4 : ‖c i - c j‖ ≤ ‖x - c i‖ + ‖x - c j‖ := by
      have : c i - c j = (x - c j) - (x - c i) := by abel
      rw [this]; linarith [norm_sub_le (x - c j) (x - c i)]
    have h5 : 1 / (8 * (k : ℝ)) = 1 / 4 * (1 / (2 * k)) := by field_simp; norm_num
    have h6 : 0 < 1 / (2 * (k : ℝ)) := by positivity
    rw [h5] at h1 h2
    linarith
  have hu : ∀ i, IsTest (Metric.ball (0 : Space d) 1) (u i) := fun i => by
    refine ⟨hφd.comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
    · exact hφc.comp_homeomorph (Homeomorph.subRight (c i))
    · intro x hx
      have h1 := hts i x hx
      rw [mem_ball_zero_iff]
      have h2 : ‖x‖ ≤ ‖x - c i‖ + ‖c i‖ := by simpa using norm_add_le (x - c i) (c i)
      have h3 : 1 / (8 * (k : ℝ)) ≤ 1 / 8 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        gcongr; linarith
      linarith [hcn i]
  have hE : ∀ i, dirichletEnergy (u i) = dirichletEnergy φ := fun i => by
    unfold dirichletEnergy
    have : ∀ x, fderiv ℝ (u i) x = fderiv ℝ φ (x - c i) := fun x => fderiv_comp_sub (c i)
    simp only [this]
    exact integral_sub_right_eq_self (fun x => ‖fderiv ℝ φ x‖ ^ 2) (c i)
  have hM : ∀ i, l2Mass (u i) = l2Mass φ := fun i =>
    integral_sub_right_eq_self (fun x => φ x ^ 2) (c i)
  have hφT : IsTest Set.univ (φ : Space d → ℝ) := ⟨hφd, hφc, Set.subset_univ _⟩
  have hMpos : 0 < l2Mass φ := l2Mass_pos hφT fun h => by
    have := congrFun h 0
    rw [hφ0] at this; simp at this
  have hcomb : ∀ a : Fin k → ℝ, dirichletEnergy (∑ i, a i • u i) = (∑ i, a i ^ 2) * dirichletEnergy φ ∧
      l2Mass (∑ i, a i • u i) = (∑ i, a i ^ 2) * l2Mass φ := fun a => by
    constructor
    · have hpt : ∀ x, ‖fderiv ℝ (∑ i, a i • u i) x‖ ^ 2 = ∑ i, a i ^ 2 * ‖fderiv ℝ (u i) x‖ ^ 2 := by
        intro x
        rw [fderiv_sum fun i _ => ((test_diff (hu i).1) x).const_smul (a i)]
        rw [norm_sum_sq_of_disjoint]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [fderiv_const_smul (test_diff (hu i).1 x), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        · intro i j hij
          have hz : ∀ i, x ∉ tsupport (u i) → fderiv ℝ (a i • u i) x = 0 := fun i hi => by
            rw [fderiv_const_smul (test_diff (hu i).1 x)]
            rw [show fderiv ℝ (u i) x = 0 from by
              by_contra h
              exact hi (support_fderiv_subset ℝ h)]
            simp
          exact (hdisj x i j hij).imp (hz i) (hz j)
      unfold dirichletEnergy at hE ⊢
      simp only [hpt]
      rw [integral_finsetSum _ fun i _ => (integrable_energy (hu i).1 (hu i).2.1).const_mul _,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, hE i]
    · have hpt : ∀ x, (∑ i, a i • u i) x ^ 2 = ∑ i, a i ^ 2 * u i x ^ 2 := by
        intro x
        have := norm_sum_sq_of_disjoint (fun i => a i * u i x) fun i j hij => by
          have hz : ∀ i, x ∉ tsupport (u i) → a i * u i x = 0 := fun i hi => by
            rw [image_eq_zero_of_notMem_tsupport hi, mul_zero]
          exact (hdisj x i j hij).imp (hz i) (hz j)
        simpa [Real.norm_eq_abs, sq_abs, mul_pow, Finset.sum_apply] using this
      unfold l2Mass at hM ⊢
      simp only [hpt]
      rw [integral_finsetSum _ fun i _ => (integrable_sq (hu i).1 (hu i).2.1).const_mul _,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, hM i]
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h1 := (hcomb a).2
    rw [ha] at h1
    have h2 : l2Mass (0 : Space d → ℝ) = 0 := by simp [l2Mass]
    rw [h2] at h1
    have h3 : ∑ i, a i ^ 2 = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact h
      · exact absurd h hMpos.ne'
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (a i)).1 h3 i (Finset.mem_univ i)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h4
  refine ⟨dirichletEnergy φ / l2Mass φ, Submodule.span ℝ (Set.range u), ?_, ?_, ?_⟩
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
  · exact isTest_span (by rintro _ ⟨i, rfl⟩; exact hu i)
  · intro w hw
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hw
    rw [(hcomb a).1, (hcomb a).2]
    refine le_of_eq ?_
    field_simp

theorem eig_unit_ball_pos (hd : 1 ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    0 < dirichletEig k (Metric.ball (0 : Space d) 1) := by
  have h : 1 / 4 ≤ dirichletEig k (Metric.ball (0 : Space d) 1) :=
    le_csInf (eigSet_unit_nonempty hd k hk)
      (eigSet_lower hk fun u hu => poincare_unit_ball hd hu)
  linarith

/-! ### Volumes and the scalar minimum -/

theorem volume_ball_toReal (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : Space d) r)).toReal =
      r ^ d * (volume (Metric.ball (0 : Space d) 1)).toReal := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Measure.addHaar_ball _ _ hr, ENNReal.toReal_mul, finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (by positivity)]

theorem volume_unit_ball_pos : 0 < (volume (Metric.ball (0 : Space d) 1)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

theorem scalar_min {l b : ℝ} (hl : 0 < l) (hb : 0 < b) (hd : 1 ≤ d) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → l / r ^ 2 + b * r ^ d ≤ l / s ^ 2 + b * s ^ d := by
  set M := l + b with hM
  have hMpos : 0 < M := by positivity
  set r₁ := min 1 (l / M) with hr₁
  set r₂ := max 1 (M / b) with hr₂
  have h1 : 0 < r₁ := lt_min one_pos (by positivity)
  have hr₁1 : r₁ ≤ 1 := min_le_left _ _
  have hr₂1 : 1 ≤ r₂ := le_max_left _ _
  have hcont : ContinuousOn (fun r : ℝ => l / r ^ 2 + b * r ^ d) (Set.Icc r₁ r₂) := by
    refine ContinuousOn.add (continuousOn_const.div (continuousOn_id.pow 2) fun x hx => ?_)
      (continuousOn_const.mul (continuousOn_id.pow d))
    have : 0 < x := h1.trans_le hx.1
    simpa using this.ne'
  obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, hr₁1, hr₂1⟩ hcont
  have hr0 : 0 < r := h1.trans_le hr.1
  refine ⟨r, hr0, fun s hs => ?_⟩
  have hone : l / r ^ 2 + b * r ^ d ≤ M := by
    have := hmin (show (1 : ℝ) ∈ Set.Icc r₁ r₂ from ⟨hr₁1, hr₂1⟩)
    simpa using this
  by_cases h2 : s < r₁
  · refine hone.trans ?_
    have hs1 : s < 1 := h2.trans_le hr₁1
    have hs2 : s < l / M := h2.trans_le (min_le_right _ _)
    have : M ≤ l / s ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      rw [lt_div_iff₀ hMpos] at hs2
      nlinarith [mul_pos hMpos hs]
    have h3 : 0 ≤ b * s ^ d := by positivity
    linarith
  by_cases h3 : r₂ < s
  · refine hone.trans ?_
    have hs1 : 1 < s := hr₂1.trans_lt h3
    have hs2 : M / b < s := (le_max_right _ _).trans_lt h3
    have h4 : s ≤ s ^ d := le_self_pow₀ hs1.le (by omega)
    have : M ≤ b * s ^ d := by
      rw [div_lt_iff₀ hb] at hs2
      nlinarith
    have h5 : 0 ≤ l / s ^ 2 := by positivity
    linarith
  · exact hmin (show s ∈ Set.Icc r₁ r₂ from ⟨not_lt.1 h2, not_lt.1 h3⟩)

/-- Any bounded open set with positive volume has the volume of a ball. -/
theorem exists_ball_volume (hd : 1 ≤ d) {Ω : Set (Space d)} (h0 : volume Ω ≠ 0) (h1 : volume Ω ≠ ⊤) :
    ∃ r : ℝ, 0 < r ∧ volume (Metric.ball (0 : Space d) r) = volume Ω := by
  have hκ := volume_unit_ball_pos (d := d)
  set κ := (volume (Metric.ball (0 : Space d) 1)).toReal
  have hV : 0 < (volume Ω).toReal := ENNReal.toReal_pos h0 h1
  set V := (volume Ω).toReal
  have hr : 0 < (V / κ) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨_, hr, ?_⟩
  rw [← ENNReal.toReal_eq_toReal_iff' measure_ball_lt_top.ne h1, volume_ball_toReal hd hr.le,
    Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  change V / κ * κ = V
  field_simp

end HubbardCoexistence.Phys.FreeDomain
