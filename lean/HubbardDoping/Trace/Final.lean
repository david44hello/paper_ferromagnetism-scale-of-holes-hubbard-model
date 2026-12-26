-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Defs
public import HubbardDoping.Trace.Slice
public import HubbardDoping.Trace.Finite
public import HubbardDoping.Trace.Cap

/-! # The trace inequality on `ℤ^d` and on finite sets -/

@[expose] public section

noncomputable section

namespace HubbardDoping

open scoped InnerProductSpace ENNReal

namespace Trace

/-! ### Finitely supported vectors -/

private lemma latDelta_apply {d : ℕ} (x y : Fin d → ℤ) : latDelta x y = if y = x then (1 : ℂ) else 0 := by
  unfold latDelta
  rw [lp.single_apply, Pi.single_apply]

private lemma inner_latDelta {d : ℕ} (x : Fin d → ℤ) (g : LatSpace d) : ⟪latDelta x, g⟫_ℂ = g x := by
  unfold latDelta
  rw [lp.inner_single_left]
  simp

/-- The extension by zero of a function on `Ω`. -/
private def boxExt {d : ℕ} (Ω : Finset (Fin d → ℤ)) (u : Ω → ℂ) : LatSpace d := ∑ x : Ω, u x • latDelta x.1

private lemma boxExt_apply {d : ℕ} (Ω : Finset (Fin d → ℤ)) (u : Ω → ℂ) (y : Fin d → ℤ) :
    boxExt Ω u y = if h : y ∈ Ω then u ⟨y, h⟩ else 0 := by
  unfold boxExt
  rw [lp.coeFn_sum, Finset.sum_apply]
  have h1 : ∀ x : Ω, (u x • latDelta x.1 : LatSpace d) y = if y = x.1 then u x else 0 := by
    intro x
    rw [lp.coeFn_smul, Pi.smul_apply, latDelta_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x _ => h1 x]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨y, h⟩ : Ω)]
    · simp
    · intro x _ hx
      refine ite_eq_right fun h2 => hx ?_
      exact Subtype.ext h2.symm
    · intro h2
      exact absurd (Finset.mem_univ _) h2
  · refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h2 => h ?_
    rw [h2]
    exact x.2

private lemma boxExt_coe {d : ℕ} (Ω : Finset (Fin d → ℤ)) (u : Ω → ℂ) (x : Ω) : boxExt Ω u x.1 = u x := by
  rw [boxExt_apply, dite_eq_left x.2]

private lemma inner_boxExt {d : ℕ} (Ω : Finset (Fin d → ℤ)) (u : Ω → ℂ) (g : LatSpace d) :
    ⟪boxExt Ω u, g⟫_ℂ = ∑ x : Ω, star (u x) * g x.1 := by
  unfold boxExt
  rw [sum_inner]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [inner_smul_left, inner_latDelta]
  rfl

private lemma inner_boxExt_boxExt {d : ℕ} (Ω : Finset (Fin d → ℤ)) (u v : Ω → ℂ) :
    ⟪boxExt Ω u, boxExt Ω v⟫_ℂ = star u ⬝ᵥ v := by
  rw [inner_boxExt]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [boxExt_coe]
  rfl

private lemma star_mul_self_c (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h : star z * z = (‖z‖ : ℂ) ^ 2 := Complex.conj_mul' z
  rw [h, Complex.ofReal_pow]

private lemma norm_boxExt_sq {d : ℕ} (Ω : Finset (Fin d → ℤ)) (u : Ω → ℂ) :
    ‖boxExt Ω u‖ ^ 2 = ∑ x, ‖u x‖ ^ 2 := by
  have h1 : (⟪boxExt Ω u, boxExt Ω u⟫_ℂ).re = ‖boxExt Ω u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← h1, inner_boxExt_boxExt]
  have h2 : star u ⬝ᵥ u = ((∑ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun x _ => star_mul_self_c (u x)
  rw [h2, Complex.ofReal_re]

private lemma norm_lat_sq {d : ℕ} (g : LatSpace d) : ‖g‖ ^ 2 = ∑' x, ‖g x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) g
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using h

private lemma boxMatrix_form {d : ℕ} (Λ₀ : ℝ) (π : Fin d → (Fin d → ℤ) → Circle) (Ω : Finset (Fin d → ℤ))
    (V : Ω → ℝ) (u : Ω → ℂ) :
    star u ⬝ᵥ (boxMatrix Λ₀ π Ω V).mulVec u =
      ⟪boxExt Ω u, cappedKinetic Λ₀ π (boxExt Ω u)⟫_ℂ - ((∑ x, V x * ‖u x‖ ^ 2 : ℝ) : ℂ) := by
  unfold boxMatrix
  rw [Matrix.sub_mulVec, dotProduct_sub]
  congr 1
  · rw [inner_boxExt]
    refine Finset.sum_congr rfl fun x _ => ?_
    change star (u x) * _ = _
    congr 1
    rw [← inner_latDelta]
    conv_rhs => rw [boxExt, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]
    rfl
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mulVec_diagonal]
    change star (u x) * _ = _
    rw [mul_left_comm, star_mul_self_c, ← Complex.ofReal_mul]

/-! ### Operators -/

private lemma covLap_isPositive {d : ℕ} (π : Fin d → (Fin d → ℤ) → Circle) (a : Fin d) : (covLap π a).IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self _

private lemma cappedKinetic_isPositive {d : ℕ} (Λ₀ : ℝ) (hΛ : 0 < Λ₀) (π : Fin d → (Fin d → ℤ) → Circle) :
    (cappedKinetic Λ₀ π).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ fun a _ => capOp_isPositive _ (covLap_isPositive π a) Λ₀ hΛ

private lemma capOp_isSelfAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Λ₀ : ℝ) (T : H →L[ℂ] H) : IsSelfAdjoint (capOp Λ₀ T) :=
  cfc_predicate (capFun Λ₀) T

private lemma cappedKinetic_isSelfAdjoint {d : ℕ} (Λ₀ : ℝ) (π : Fin d → (Fin d → ℤ) → Circle) :
    IsSelfAdjoint (cappedKinetic Λ₀ π) :=
  isSelfAdjoint_sum _ fun a _ => capOp_isSelfAdjoint Λ₀ (covLap π a)

private lemma potential_isSymmetric {d : ℕ} (V : (Fin d → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B) :
    (potential V hV).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪potential V hV f, g⟫_ℂ = ⟪f, potential V hV g⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x => ?_
  rw [potential_apply, potential_apply, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]

open scoped ComplexOrder in
private lemma potential_isPositive {d : ℕ} (V : (Fin d → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B) (h0 : ∀ x, 0 ≤ V x) :
    (potential V hV).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff _).mpr ⟨potential_isSymmetric V hV, fun f => ?_⟩
  rw [lp.inner_eq_tsum]
  refine tsum_nonneg fun x => ?_
  have h1 : ⟪potential V hV f x, f x⟫_ℂ = ((V x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [potential_apply, ← smul_eq_mul, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    simp
  rw [h1]
  exact Complex.zero_le_real.mpr (mul_nonneg (h0 x) (sq_nonneg _))

private lemma potential_range {d : ℕ} (V : (Fin d → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B) (s : Finset (Fin d → ℤ))
    (hs : ∀ x, x ∉ s → V x = 0) : FiniteDimensional ℂ (LinearMap.range (potential V hV).toLinearMap) := by
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (latDelta '' (s : Set (Fin d → ℤ)))) :=
    FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image _)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (latDelta '' (s : Set (Fin d → ℤ)))) ?_
  rintro _ ⟨g, rfl⟩
  have h1 : potential V hV g = ∑ x ∈ s, ((V x : ℂ) * g x) • latDelta x := by
    ext y
    rw [potential_apply, lp.coeFn_sum, Finset.sum_apply]
    have h2 : ∀ x ∈ s, (((V x : ℂ) * g x) • latDelta x : LatSpace d) y = if y = x then (V y : ℂ) * g y else 0 := by
      intro x _
      rw [lp.coeFn_smul, Pi.smul_apply, latDelta_apply]
      split_ifs with h3
      · rw [h3, smul_eq_mul, mul_one]
      · rw [smul_zero]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq]
    split_ifs with h3
    · rfl
    · rw [hs y h3, Complex.ofReal_zero, zero_mul]
  change potential V hV g ∈ _
  rw [h1]
  exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)

/-! ### Numbers -/

private lemma level_le (a σ : ℝ) (hσ : 0 < σ) :
    max 0 a ≤ 2 / (3 * Real.sqrt 3) * σ ^ (-(1 / 2) : ℝ) * (max 0 (a + σ)) ^ (3 / 2 : ℝ) := by
  rcases le_or_gt a 0 with ha | ha
  · rw [max_eq_left ha]
    positivity
  have hs : 0 < a + σ := by linarith
  rw [max_eq_right ha.le, max_eq_right hs.le]
  have hR : 0 ≤ 2 / (3 * Real.sqrt 3) * σ ^ (-(1 / 2) : ℝ) * (a + σ) ^ (3 / 2 : ℝ) := by positivity
  refine (sq_le_sq₀ ha.le hR).mp ?_
  have e1 : (σ ^ (-(1 / 2) : ℝ)) ^ 2 = σ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hσ.le, ← Real.rpow_neg_one]
    norm_num
  have e2 : ((a + σ) ^ (3 / 2 : ℝ)) ^ 2 = (a + σ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_natCast]
    norm_num
  have e3 : (2 / (3 * Real.sqrt 3)) ^ 2 = 4 / 27 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [mul_pow, mul_pow, e1, e2, e3]
  have e4 : 4 / 27 * σ⁻¹ * (a + σ) ^ 3 = 4 * (a + σ) ^ 3 / (27 * σ) := by
    field_simp
  rw [e4, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (a - 2 * σ)) (by linarith : (0 : ℝ) ≤ 4 * a + σ)]

private lemma ltConst_pos (γ : ℝ) (hγ : 0 < γ) (d : ℕ) : 0 < ltConst γ d := by
  unfold ltConst
  have h1 : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (γ + 1 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma ltConst_ratio (d : ℕ) : ltConst (3 / 2) d / ltConst 1 d =
    Real.Gamma (5 / 2) * Real.Gamma (2 + (d : ℝ) / 2) / Real.Gamma (5 / 2 + (d : ℝ) / 2) := by
  unfold ltConst
  have e1 : (3 / 2 + 1 : ℝ) = 5 / 2 := by norm_num
  have e2 : (1 + 1 : ℝ) = 2 := by norm_num
  rw [e1, e2, Real.Gamma_two]
  have h1 : 0 < Real.Gamma (5 / 2 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma (2 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < (4 * Real.pi) ^ ((d : ℝ) / 2) := by positivity
  field_simp

private lemma gamma_five_half : Real.Gamma (5 / 2) = 3 / 4 * Real.sqrt Real.pi := by
  have e1 : (5 / 2 : ℝ) = 3 / 2 + 1 := by norm_num
  have e2 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  rw [e1, Real.Gamma_add_one (by norm_num), e2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

private lemma gamma_seven_half : Real.Gamma (7 / 2) = 5 / 2 * Real.Gamma (5 / 2) := by
  have e1 : (7 / 2 : ℝ) = 5 / 2 + 1 := by norm_num
  rw [e1, Real.Gamma_add_one (by norm_num)]

private lemma sqrt_five_thirds : Real.sqrt (5 / 3) = Real.sqrt 5 / Real.sqrt 3 :=
  Real.sqrt_div (by norm_num) 3

/-- From orthonormal families to the trace. -/
theorem latTrace_le_of_traceBound (d : ℕ) (h : TraceBound d) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (δ Λ₀ q : ℝ) (π : Fin d → (Fin d → ℤ) → Circle) (V : (Fin d → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B),
      0 < δ → δ < 1 / 8 → 0 < Λ₀ → 0 < q → q ≤ c * δ ^ 2 → q ≤ c * δ ^ 2 * Λ₀ → (∀ x, V x ≤ q) →
      ∀ hs : {x | 0 < V x}.Finite,
      latTrace (negPow (3 / 2) (cappedKinetic Λ₀ π - potential V hV)) ≤
        ENNReal.ofReal ((1 + C * δ) * ltConst (3 / 2) d * ∑ x ∈ hs.toFinset, V x ^ (((3 : ℝ) + d) / 2)) := by
  obtain ⟨C, c, hC, hc, H⟩ := h
  refine ⟨C, c, hC, hc, ?_⟩
  intro δ Λ₀ q π V hV hδ hδ8 hΛ hq hq1 hq2 hVq hs
  have hB : ∃ B, ∀ x, |max 0 (V x)| ≤ B := by
    obtain ⟨B, hB⟩ := id hV
    refine ⟨B, fun x => ?_⟩
    have h1 := hB x
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le ((abs_nonneg _).trans h1) ((le_abs_self _).trans h1)
  have hB' : ∃ B, ∀ x, |max 0 (V x) - V x| ≤ B := by
    obtain ⟨B, hB⟩ := hB
    obtain ⟨B', hB'⟩ := id hV
    exact ⟨B + B', fun x => (abs_sub _ _).trans (add_le_add (hB x) (hB' x))⟩
  have hA : IsSelfAdjoint (cappedKinetic Λ₀ π - potential V hV) :=
    (cappedKinetic_isSelfAdjoint Λ₀ π).sub (potential_isSymmetric V hV).isSelfAdjoint
  have hK0 : (potential (fun x => max 0 (V x)) hB).IsPositive :=
    potential_isPositive _ _ fun x => le_max_left _ _
  have hAK : (cappedKinetic Λ₀ π - potential V hV + potential (fun x => max 0 (V x)) hB).IsPositive := by
    have e1 : cappedKinetic Λ₀ π - potential V hV + potential (fun x => max 0 (V x)) hB =
        cappedKinetic Λ₀ π + potential (fun x => max 0 (V x) - V x) hB' := by
      rw [sub_add_eq_add_sub, add_sub_assoc]
      congr 1
      ext g x
      change potential (fun x => max 0 (V x)) hB g x - potential V hV g x =
        potential (fun x => max 0 (V x) - V x) hB' g x
      rw [potential_apply, potential_apply, potential_apply, Complex.ofReal_sub, sub_mul]
    rw [e1]
    exact (cappedKinetic_isPositive Λ₀ hΛ π).add
      (potential_isPositive _ _ fun x => sub_nonneg.mpr (le_max_right _ _))
  obtain ⟨r, f, lam, hf, hlam, hAf, hneg⟩ := negative_part_finite _ _ hA
    (potential_range (fun x => max 0 (V x)) hB hs.toFinset fun x hx => max_eq_left (by
      rw [Set.Finite.mem_toFinset] at hx
      exact not_lt.mp hx)) hK0.isSelfAdjoint hAK
  rw [latTrace_finite _ f (fun k => lam k ^ (3 / 2 : ℝ)) (fun k => Real.rpow_nonneg (hlam k).le _) hf
    (hneg (3 / 2) (by norm_num))]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_trans (le_of_eq ?_) (H δ Λ₀ q π V hV hδ hδ8 hΛ hq hq1 hq2 hVq hs r f hf)
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ⟪f k, (cappedKinetic Λ₀ π - potential V hV) (f k)⟫_ℂ = ((-lam k : ℝ) : ℂ) := by
    rw [hAf k, inner_smul_right, inner_self_eq_norm_sq_to_K, hf.1 k]
    simp
  rw [h1, Complex.ofReal_re, neg_neg, max_eq_right (hlam k).le]

theorem boxMatrix_isHermitian {d : ℕ} (Λ₀ : ℝ) (π : Fin d → (Fin d → ℤ) → Circle) (Ω : Finset (Fin d → ℤ))
    (V : Ω → ℝ) : (boxMatrix Λ₀ π Ω V).IsHermitian := by
  unfold boxMatrix
  refine Matrix.IsHermitian.sub ?_ ?_
  · refine Matrix.IsHermitian.ext fun x y => ?_
    change star ⟪latDelta y.1, cappedKinetic Λ₀ π (latDelta x.1)⟫_ℂ =
      ⟪latDelta x.1, cappedKinetic Λ₀ π (latDelta y.1)⟫_ℂ
    have h1 : ⟪cappedKinetic Λ₀ π (latDelta x.1), latDelta y.1⟫_ℂ =
        ⟪latDelta x.1, cappedKinetic Λ₀ π (latDelta y.1)⟫_ℂ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (cappedKinetic_isSelfAdjoint Λ₀ π)) _ _
    rw [← h1]
    exact inner_conj_symm _ _
  · refine Matrix.isHermitian_diagonal_iff.mpr fun x => ?_
    exact Complex.conj_ofReal _

/-- Corollary 6.2 from the bound for orthonormal families. -/
theorem box_negMoment_le (d : ℕ) (h : TraceBound d) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (δ Λ₀ q σ : ℝ) (π : Fin d → (Fin d → ℤ) → Circle) (Ω : Finset (Fin d → ℤ)) (V : Ω → ℝ),
      0 < δ → δ < 1 / 8 → 0 < Λ₀ → 0 < q → q ≤ c * δ ^ 2 → q ≤ c * δ ^ 2 * Λ₀ → 0 < σ → (∀ x, V x + σ ≤ q) →
      negMoment 1 (boxMatrix_isHermitian Λ₀ π Ω V) ≤
        (1 + C * δ) * (2 / (3 * Real.sqrt 3)) * σ ^ (-(1 / 2) : ℝ) * ltConst (3 / 2) d *
          ∑ x, (max 0 (V x + σ)) ^ (((3 : ℝ) + d) / 2) := by
  obtain ⟨C, c, hC, hc, H⟩ := h
  refine ⟨C, c, hC, hc, ?_⟩
  intro δ Λ₀ q σ π Ω V hδ hδ8 hΛ hq hq1 hq2 hσ hVq
  set hM := boxMatrix_isHermitian Λ₀ π Ω V with hMdef
  set W : (Fin d → ℤ) → ℝ := fun y => if h : y ∈ Ω then V ⟨y, h⟩ + σ else 0 with hW
  have hWin : ∀ x : Ω, W x.1 = V x + σ := fun x => dite_eq_left x.2
  have hWout : ∀ y, y ∉ Ω → W y = 0 := fun y hy => dite_eq_right hy
  have hWB : ∃ B, ∀ x, |W x| ≤ B := by
    refine ⟨∑ x : Ω, |V x + σ|, fun y => ?_⟩
    by_cases hy : y ∈ Ω
    · have h1 : W y = V ⟨y, hy⟩ + σ := hWin ⟨y, hy⟩
      rw [h1]
      exact Finset.single_le_sum (f := fun x : Ω => |V x + σ|) (fun x _ => abs_nonneg _)
        (Finset.mem_univ (⟨y, hy⟩ : Ω))
    · rw [hWout y hy, abs_zero]
      exact Finset.sum_nonneg fun x _ => abs_nonneg _
  have hWq : ∀ x, W x ≤ q := by
    intro y
    by_cases hy : y ∈ Ω
    · have h1 : W y = V ⟨y, hy⟩ + σ := hWin ⟨y, hy⟩
      rw [h1]
      exact hVq _
    · rw [hWout y hy]
      exact hq.le
  have hsub : {x | 0 < W x} ⊆ (Ω : Set (Fin d → ℤ)) := by
    intro y hy
    by_contra h1
    have h2 : 0 < W y := hy
    rw [hWout y h1] at h2
    exact lt_irrefl _ h2
  have hs : {x | 0 < W x}.Finite := Ω.finite_toSet.subset hsub
  -- the right side
  have hexp : (((3 : ℝ) + d) / 2) ≠ 0 := by positivity
  have hsum : ∑ x ∈ hs.toFinset, W x ^ (((3 : ℝ) + d) / 2) = ∑ x, (max 0 (V x + σ)) ^ (((3 : ℝ) + d) / 2) := by
    calc ∑ x ∈ hs.toFinset, W x ^ (((3 : ℝ) + d) / 2)
        = ∑ x ∈ hs.toFinset, (max 0 (W x)) ^ (((3 : ℝ) + d) / 2) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Set.Finite.mem_toFinset] at hx
          have hx' : 0 < W x := hx
          rw [max_eq_right hx'.le]
      _ = ∑ x ∈ Ω, (max 0 (W x)) ^ (((3 : ℝ) + d) / 2) := by
          refine Finset.sum_subset (fun x hx => ?_) fun x _ hx => ?_
          · rw [Set.Finite.mem_toFinset] at hx
            exact hsub hx
          · rw [Set.Finite.mem_toFinset] at hx
            have hx' : W x ≤ 0 := not_lt.mp hx
            rw [max_eq_left hx', Real.zero_rpow hexp]
      _ = ∑ x : Ω, (max 0 (W x.1)) ^ (((3 : ℝ) + d) / 2) :=
          (Finset.sum_coe_sort Ω fun x => (max 0 (W x)) ^ (((3 : ℝ) + d) / 2)).symm
      _ = ∑ x, (max 0 (V x + σ)) ^ (((3 : ℝ) + d) / 2) :=
          Finset.sum_congr rfl fun x _ => by rw [hWin]
  -- the orthonormal family
  let e : Ω → Ω → ℂ := fun k => (hM.eigenvectorBasis k).ofLp
  have he : ∀ k l, star (e k) ⬝ᵥ e l = if k = l then 1 else 0 := by
    intro k l
    have h1 := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal k l
    rw [← h1]
    exact ((EuclideanSpace.inner_eq_star_dotProduct _ _).trans (dotProduct_comm _ _)).symm
  have hon : Orthonormal ℂ fun k => boxExt Ω (e k) := by
    refine orthonormal_iff_ite.mpr fun k l => ?_
    rw [inner_boxExt_boxExt, he]
  have hform : ∀ k, (⟪boxExt Ω (e k), (cappedKinetic Λ₀ π - potential W hWB) (boxExt Ω (e k))⟫_ℂ).re =
      hM.eigenvalues k - σ := by
    intro k
    have h1 : star (e k) ⬝ᵥ (boxMatrix Λ₀ π Ω V).mulVec (e k) = (hM.eigenvalues k : ℂ) := by
      have h2 : (boxMatrix Λ₀ π Ω V).mulVec (e k) = hM.eigenvalues k • e k := hM.mulVec_eigenvectorBasis k
      rw [h2, dotProduct_smul, he, ite_eq_left rfl, Complex.real_smul, mul_one]
    have h3 : ⟪boxExt Ω (e k), potential W hWB (boxExt Ω (e k))⟫_ℂ =
        ((∑ x, V x * ‖e k x‖ ^ 2 : ℝ) : ℂ) + (σ : ℂ) := by
      have h4 : (σ : ℂ) = ∑ x, (σ : ℂ) * (star (e k x) * e k x) := by
        have h5 : ∑ x, star (e k x) * e k x = 1 := (he k k).trans (ite_eq_left rfl)
        rw [← Finset.mul_sum, h5, mul_one]
      rw [h4, inner_boxExt, Complex.ofReal_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [potential_apply, boxExt_coe, hWin, Complex.ofReal_mul, ← star_mul_self_c, Complex.ofReal_add]
      ring
    have h6 := boxMatrix_form Λ₀ π Ω V (e k)
    rw [h1] at h6
    have h7 : ⟪boxExt Ω (e k), (cappedKinetic Λ₀ π - potential W hWB) (boxExt Ω (e k))⟫_ℂ =
        ((hM.eigenvalues k - σ : ℝ) : ℂ) := by
      rw [sub_apply, inner_sub_right, h3, Complex.ofReal_sub, h6]
      ring
    rw [h7, Complex.ofReal_re]
  let E := Fintype.equivFin Ω
  have hT := H δ Λ₀ q π W hWB hδ hδ8 hΛ hq hq1 hq2 hWq hs _ (fun i => boxExt Ω (e (E.symm i)))
    (hon.comp _ E.symm.injective)
  rw [hsum] at hT
  have hT' : ∑ k, (max 0 (-hM.eigenvalues k + σ)) ^ (3 / 2 : ℝ) ≤
      (1 + C * δ) * ltConst (3 / 2) d * ∑ x, (max 0 (V x + σ)) ^ (((3 : ℝ) + d) / 2) := by
    refine le_trans (le_of_eq ?_) hT
    rw [← Equiv.sum_comp E.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hform, neg_sub, sub_eq_neg_add]
  have hfac : 0 ≤ 2 / (3 * Real.sqrt 3) * σ ^ (-(1 / 2) : ℝ) := by positivity
  calc negMoment 1 hM = ∑ k, max 0 (-hM.eigenvalues k) := Finset.sum_congr rfl fun k _ => Real.rpow_one _
    _ ≤ ∑ k, 2 / (3 * Real.sqrt 3) * σ ^ (-(1 / 2) : ℝ) * (max 0 (-hM.eigenvalues k + σ)) ^ (3 / 2 : ℝ) :=
        Finset.sum_le_sum fun k _ => level_le _ σ hσ
    _ = 2 / (3 * Real.sqrt 3) * σ ^ (-(1 / 2) : ℝ) * ∑ k, (max 0 (-hM.eigenvalues k + σ)) ^ (3 / 2 : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 / (3 * Real.sqrt 3) * σ ^ (-(1 / 2) : ℝ) *
        ((1 + C * δ) * ltConst (3 / 2) d * ∑ x, (max 0 (V x + σ)) ^ (((3 : ℝ) + d) / 2)) :=
        mul_le_mul_of_nonneg_left hT' hfac
    _ = _ := by ring

/-- The quadratic form of the box matrix is bounded by any comparison functions: for `u` on `Ω`, extended by zero, and
for finitely supported `k_a` on `ℤ^d`. -/
theorem box_form_le {d : ℕ} (Λ₀ : ℝ) (hΛ : 0 < Λ₀) (π : Fin d → (Fin d → ℤ) → Circle) (Ω : Finset (Fin d → ℤ))
    (V : Ω → ℝ) (u : Ω → ℂ) (k : Fin d → (Fin d → ℤ) → ℂ) (hk : ∀ a, (Function.support (k a)) ⊆ Ω) :
    (star u ⬝ᵥ (boxMatrix Λ₀ π Ω V).mulVec u).re ≤
      ∑ a, ((∑' x, ‖k a (x + Pi.single a 1) - (π a x : ℂ) * k a x‖ ^ 2) + Λ₀ * ∑ x : Ω, ‖u x - k a x.1‖ ^ 2) -
        ∑ x, V x * ‖u x‖ ^ 2 := by
  have h1 : (⟪boxExt Ω u, cappedKinetic Λ₀ π (boxExt Ω u)⟫_ℂ).re =
      ∑ a, (⟪boxExt Ω u, capOp Λ₀ (covLap π a) (boxExt Ω u)⟫_ℂ).re := by
    unfold cappedKinetic
    rw [sum_apply, inner_sum, Complex.re_sum]
  rw [boxMatrix_form, Complex.sub_re, Complex.ofReal_re, h1]
  refine sub_le_sub_right (Finset.sum_le_sum fun a _ => ?_) _
  obtain ⟨-, -, -, hvar⟩ := cap_variational (covLap π a) (covLap_isPositive π a) Λ₀ hΛ
  have h2 := hvar (boxExt Ω u) (boxExt Ω fun x => k a x.1)
  have hka : ∀ x, boxExt Ω (fun x => k a x.1) x = k a x := by
    intro x
    rw [boxExt_apply]
    split_ifs with h
    · rfl
    · by_contra h3
      exact h (hk a (Function.mem_support.mpr (Ne.symm h3)))
  have h3 : (⟪boxExt Ω (fun x => k a x.1), covLap π a (boxExt Ω fun x => k a x.1)⟫_ℂ).re =
      ∑' x, ‖k a (x + Pi.single a 1) - (π a x : ℂ) * k a x‖ ^ 2 := by
    unfold covLap
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    refine (inner_self_eq_norm_sq (𝕜 := ℂ) _).trans ?_
    rw [norm_lat_sq]
    refine tsum_congr fun x => ?_
    rw [covDiff_apply, hka, hka]
  have h4 : ‖boxExt Ω u - boxExt Ω (fun x => k a x.1)‖ ^ 2 = ∑ x : Ω, ‖u x - k a x.1‖ ^ 2 := by
    rw [← norm_boxExt_sq Ω fun x => u x - k a x.1]
    congr 2
    unfold boxExt
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => (sub_smul _ _ _).symm
  rw [h3, h4] at h2
  exact h2

theorem constant_potential (d : ℕ) (hd : 1 ≤ d) (μ : ℝ) (hμ : 0 < μ) :
    2 / (3 * Real.sqrt 3) * (μ / (d + 2)) ^ (-(1 / 2) : ℝ) * ltConst (3 / 2) d *
        (μ + μ / (d + 2)) ^ (((3 : ℝ) + d) / 2) = ltRatio d * ltConst 1 d * μ ^ (1 + (d : ℝ) / 2) := by
  have hd2 : (0 : ℝ) < d + 2 := by positivity
  have hd3 : (0 : ℝ) < d + 3 := by positivity
  have hL : ltConst 1 d ≠ 0 := (ltConst_pos 1 one_pos d).ne'
  have e1 : (μ / (d + 2)) ^ (-(1 / 2) : ℝ) = μ ^ (-(1 / 2) : ℝ) * ((d : ℝ) + 2) ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow hμ.le hd2.le, Real.rpow_neg hd2.le, div_inv_eq_mul]
  have e2 : μ + μ / (d + 2) = μ * (((d : ℝ) + 3) / (d + 2)) := by
    field_simp
    ring
  have e3 : μ ^ (1 + (d : ℝ) / 2) = μ ^ (-(1 / 2) : ℝ) * μ ^ (((3 : ℝ) + d) / 2) := by
    rw [← Real.rpow_add hμ]
    congr 1
    ring
  have e4 : (((3 : ℝ) + d) / 2) = ((d : ℝ) + 3) / 2 := by ring
  rw [e1, e2, e3, Real.mul_rpow hμ.le (by positivity), e4]
  unfold ltRatio
  field_simp

theorem ltRatio_two : ltRatio 2 = 1 / 2 * (5 / 3 : ℝ) ^ (3 / 2 : ℝ) := by
  have e1 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e2 : (5 / 4 : ℝ) ^ (5 / 2 : ℝ) = 25 / 16 * (Real.sqrt 5 / 2) := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by norm_num), Real.sqrt_eq_rpow 4, e1, Real.rpow_ofNat]
    norm_num
  have e3 : (5 / 3 : ℝ) ^ (3 / 2 : ℝ) = 5 / 3 * (Real.sqrt 5 / Real.sqrt 3) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow,
      sqrt_five_thirds, Real.rpow_one]
  have e4 : ltConst (3 / 2) 2 / ltConst 1 2 = 4 / 5 := by
    have h1 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two, mul_one]
    have h2 : 0 < Real.Gamma (5 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    rw [ltConst_ratio, Nat.cast_ofNat, show (2 + 2 / 2 : ℝ) = 3 by norm_num,
      show (5 / 2 + 2 / 2 : ℝ) = 7 / 2 by norm_num, gamma_seven_half, h1]
    field_simp
    norm_num
  unfold ltRatio
  rw [e4, e3, Nat.cast_ofNat, show (2 + 2 : ℝ) = 4 by norm_num, show (2 + 3 : ℝ) = 5 by norm_num, e1, e2]
  have h3 : 0 < Real.sqrt 3 := by positivity
  field_simp
  norm_num

theorem ltRatio_three : ltRatio 3 = 27 * Real.pi / 100 * (5 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
  have e2 : (6 / 5 : ℝ) ^ (6 / 2 : ℝ) = 216 / 125 := by
    rw [show (6 / 2 : ℝ) = 3 by norm_num, Real.rpow_ofNat]
    norm_num
  have e4 : ltConst (3 / 2) 3 / ltConst 1 3 = 15 * Real.pi / 64 := by
    have h1 : Real.Gamma 4 = 6 := by
      rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), show (3 : ℝ) = 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_two]
      norm_num
    rw [ltConst_ratio, Nat.cast_ofNat, show (2 + 3 / 2 : ℝ) = 7 / 2 by norm_num,
      show (5 / 2 + 3 / 2 : ℝ) = 4 by norm_num, gamma_seven_half, h1, gamma_five_half]
    have h2 : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    linear_combination (15 / 64 : ℝ) * h2
  unfold ltRatio
  rw [e4, Nat.cast_ofNat, show (3 + 2 : ℝ) = 5 by norm_num, show (3 + 3 : ℝ) = 6 by norm_num, e2,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, sqrt_five_thirds]
  have h3 : 0 < Real.sqrt 3 := by positivity
  field_simp
  norm_num

end Trace

end HubbardDoping
