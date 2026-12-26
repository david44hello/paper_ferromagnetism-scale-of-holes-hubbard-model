-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Trace.Defs

/-! # The variational formula for `φ(T)` -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Trace

open scoped InnerProductSpace

private lemma cap_spec_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : T.IsPositive) {t : ℝ} (ht : t ∈ spectrum ℝ T) : 0 ≤ t :=
  spectrum_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT) ht

/-- The operator `R = Λ₀ / (Λ₀ + T)` and its two algebraic relations. -/
private lemma cap_key {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : T.IsPositive) (Λ₀ : ℝ) (hΛ : 0 < Λ₀) :
    ∃ R : H →L[ℂ] H, ‖R‖ ≤ 1 ∧ capOp Λ₀ T = (Λ₀ : ℂ) • (1 - R) ∧ T * R = (Λ₀ : ℂ) • (1 - R) := by
  have hsa : IsSelfAdjoint T := hT.isSelfAdjoint
  have hlt : ∀ t ∈ spectrum ℝ T, 0 < Λ₀ + t := fun t ht => by
    have h0 := cap_spec_pos T hT ht
    linarith
  have hne : ∀ t ∈ spectrum ℝ T, Λ₀ + t ≠ 0 := fun t ht => (hlt t ht).ne'
  have hden : ContinuousOn (fun t : ℝ => Λ₀ + t) (spectrum ℝ T) := by fun_prop
  have hnum : ContinuousOn (fun _ : ℝ => Λ₀) (spectrum ℝ T) := continuousOn_const
  have hc : ContinuousOn (fun t : ℝ => Λ₀ / (Λ₀ + t)) (spectrum ℝ T) := ContinuousOn.div₀ hnum hden hne
  have hone : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (spectrum ℝ T) := continuousOn_const
  have hid : ContinuousOn (fun t : ℝ => t) (spectrum ℝ T) := continuousOn_id
  have hc' : ContinuousOn (fun t : ℝ => 1 - Λ₀ / (Λ₀ + t)) (spectrum ℝ T) := ContinuousOn.sub hone hc
  have e1 : cfc (fun t : ℝ => Λ₀ * (1 - Λ₀ / (Λ₀ + t))) T
      = (Λ₀ : ℂ) • cfc (fun t : ℝ => 1 - Λ₀ / (Λ₀ + t)) T :=
    (cfc_const_mul Λ₀ (fun t : ℝ => 1 - Λ₀ / (Λ₀ + t)) T hc').trans (Complex.coe_smul Λ₀ _).symm
  have e2 : cfc (fun t : ℝ => 1 - Λ₀ / (Λ₀ + t)) T
      = cfc (fun _ : ℝ => (1 : ℝ)) T - cfc (fun t : ℝ => Λ₀ / (Λ₀ + t)) T :=
    cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => Λ₀ / (Λ₀ + t)) T hone hc
  have e3 : cfc (fun _ : ℝ => (1 : ℝ)) T = 1 := cfc_const_one ℝ T hsa
  have e4 : cfc (fun t : ℝ => t * (Λ₀ / (Λ₀ + t))) T
      = cfc (fun t : ℝ => t) T * cfc (fun t : ℝ => Λ₀ / (Λ₀ + t)) T :=
    cfc_mul (fun t : ℝ => t) (fun t : ℝ => Λ₀ / (Λ₀ + t)) T hid hc
  have e5 : cfc (fun t : ℝ => t) T = T := cfc_id' ℝ T hsa
  rw [e3] at e2
  rw [e2] at e1
  rw [e5] at e4
  refine ⟨cfc (fun t : ℝ => Λ₀ / (Λ₀ + t)) T, ?_, ?_, ?_⟩
  · refine norm_cfc_le zero_le_one (fun t ht => ?_)
    have h0 := cap_spec_pos T hT ht
    have h1 := hlt t ht
    have h2 : 0 ≤ Λ₀ / (Λ₀ + t) := div_nonneg hΛ.le h1.le
    have h3 : Λ₀ / (Λ₀ + t) ≤ 1 := (div_le_one h1).mpr (by linarith)
    calc ‖Λ₀ / (Λ₀ + t)‖ = Λ₀ / (Λ₀ + t) := Real.norm_of_nonneg h2
      _ ≤ 1 := h3
  · refine Eq.trans ?_ e1
    unfold capOp
    refine cfc_congr (fun t ht => ?_)
    have h1 := hne t ht
    have h2 : Λ₀ / (Λ₀ + t) * (Λ₀ + t) = Λ₀ := div_mul_cancel₀ Λ₀ h1
    change Λ₀ * t / (Λ₀ + t) = Λ₀ * (1 - Λ₀ / (Λ₀ + t))
    rw [div_eq_iff h1]
    linear_combination Λ₀ * h2
  · refine Eq.trans e4.symm (Eq.trans ?_ e1)
    refine cfc_congr (fun t ht => ?_)
    have h1 := hne t ht
    have h2 : Λ₀ / (Λ₀ + t) * (Λ₀ + t) = Λ₀ := div_mul_cancel₀ Λ₀ h1
    change t * (Λ₀ / (Λ₀ + t)) = Λ₀ * (1 - Λ₀ / (Λ₀ + t))
    linear_combination h2

private lemma cap_re_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℝ) (x y : H) : (⟪x, (c : ℂ) • y⟫_ℂ).re = c * (⟪x, y⟫_ℂ).re := by
  rw [inner_smul_right, Complex.re_ofReal_mul]

private lemma cap_re_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

private lemma cap_re_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re :=
  inner_re_symm (𝕜 := ℂ) x y

/-- The main identity, with `g = r + u`. -/
private lemma cap_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℝ) (r u : H) :
    (⟪r + u, (c : ℂ) • u⟫_ℂ).re = (⟪r, (c : ℂ) • u⟫_ℂ).re + c * ‖u‖ ^ 2 := by
  have h1 := cap_re_smul c (r + u) u
  have h2 := cap_re_smul c r u
  have h3 : (⟪r + u, u⟫_ℂ).re = (⟪r, u⟫_ℂ).re + ‖u‖ ^ 2 := by
    rw [inner_add_left, Complex.add_re, cap_re_self]
  rw [h1, h2, h3]
  ring

/-- Minimality, with `g = r + u` and `T r = c u`. -/
private lemma cap_minimal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (hT : T.IsPositive) (c : ℝ) (hc : 0 < c) (r u : H)
    (hr : T r = (c : ℂ) • u) (h : H) :
    (⟪r + u, (c : ℂ) • u⟫_ℂ).re ≤ (⟪h, T h⟫_ℂ).re + c * ‖(r + u) - h‖ ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, h = r + k := ⟨h - r, by abel⟩
  have hsub : (r + u) - (r + k) = u - k := by abel
  have hexp : (⟪r + k, T (r + k)⟫_ℂ).re
      = (⟪r, (c : ℂ) • u⟫_ℂ).re + (⟪r, T k⟫_ℂ).re + (⟪k, (c : ℂ) • u⟫_ℂ).re + (⟪k, T k⟫_ℂ).re := by
    rw [map_add, hr, inner_add_left, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re,
      Complex.add_re]
    ring
  have hcross : (⟪r, T k⟫_ℂ).re = c * (⟪k, u⟫_ℂ).re := by
    have h1 : ⟪T r, k⟫_ℂ = ⟪r, T k⟫_ℂ := hT.inner_left_eq_inner_right r k
    rw [← h1, hr, cap_re_symm, cap_re_smul]
  have hku : (⟪k, (c : ℂ) • u⟫_ℂ).re = c * (⟪k, u⟫_ℂ).re := cap_re_smul c k u
  have hnorm : ‖u - k‖ ^ 2 = ‖u‖ ^ 2 - 2 * (⟪k, u⟫_ℂ).re + ‖k‖ ^ 2 := by
    have h1 : ‖u - k‖ ^ 2 = ‖u‖ ^ 2 - 2 * (⟪u, k⟫_ℂ).re + ‖k‖ ^ 2 := norm_sub_sq (𝕜 := ℂ) u k
    rw [h1, cap_re_symm u k]
  have hpos : 0 ≤ (⟪k, T k⟫_ℂ).re := hT.re_inner_nonneg_right k
  have hk : 0 ≤ c * ‖k‖ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  have hid := cap_identity c r u
  rw [hsub, hexp, hid, hcross, hku, hnorm]
  have hring : c * (‖u‖ ^ 2 - 2 * (⟪k, u⟫_ℂ).re + ‖k‖ ^ 2)
      = c * ‖u‖ ^ 2 - 2 * (c * (⟪k, u⟫_ℂ).re) + c * ‖k‖ ^ 2 := by ring
  rw [hring]
  linarith

/-- `⟨g, φ(T) g⟩ = min_h (⟨h, T h⟩ + Λ₀ ‖g - h‖²)` for a bounded positive operator `T`, and the minimum is attained at
`R g` for a linear contraction `R`. -/
theorem cap_variational {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : T.IsPositive) (Λ₀ : ℝ) (hΛ : 0 < Λ₀) :
    ∃ R : H →L[ℂ] H, (∀ g, ‖R g‖ ≤ ‖g‖) ∧
      (∀ g, (⟪g, capOp Λ₀ T g⟫_ℂ).re = (⟪R g, T (R g)⟫_ℂ).re + Λ₀ * ‖g - R g‖ ^ 2) ∧
      ∀ g h, (⟪g, capOp Λ₀ T g⟫_ℂ).re ≤ (⟪h, T h⟫_ℂ).re + Λ₀ * ‖g - h‖ ^ 2 := by
  obtain ⟨R, hR, hA, hTR⟩ := cap_key T hT Λ₀ hΛ
  have hval : ∀ g : H, ((Λ₀ : ℂ) • (1 - R)) g = (Λ₀ : ℂ) • (g - R g) := fun g => by
    first
      | rfl
      | simp
      | simp [smul_sub]
  have hmul : ∀ g : H, (T * R) g = T (R g) := fun g => by
    first
      | rfl
      | simp
  have hAg : ∀ g : H, capOp Λ₀ T g = (Λ₀ : ℂ) • (g - R g) := fun g => by
    rw [hA]
    exact hval g
  have hTg : ∀ g : H, T (R g) = (Λ₀ : ℂ) • (g - R g) := fun g => by
    rw [← hmul g, hTR]
    exact hval g
  have hsum : ∀ g : H, R g + (g - R g) = g := fun g => by abel
  refine ⟨R, fun g => ?_, fun g => ?_, fun g h => ?_⟩
  · exact (R.le_opNorm g).trans (mul_le_of_le_one_left (norm_nonneg g) hR)
  · have hv := cap_identity Λ₀ (R g) (g - R g)
    rw [hsum g] at hv
    rw [hAg g, hTg g]
    exact hv
  · have hv := cap_minimal T hT Λ₀ hΛ (R g) (g - R g) (hTg g) h
    rw [hsum g] at hv
    rw [hAg g]
    exact hv

/-- `φ(T)` is a positive operator. -/
theorem capOp_isPositive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : T.IsPositive) (Λ₀ : ℝ) (hΛ : 0 < Λ₀) : (capOp Λ₀ T).IsPositive := by
  refine ContinuousLinearMap.nonneg_iff_isPositive.mp ?_
  unfold capOp
  refine cfc_nonneg (fun t ht => ?_)
  have h0 := cap_spec_pos T hT ht
  change 0 ≤ Λ₀ * t / (Λ₀ + t)
  exact div_nonneg (mul_nonneg hΛ.le h0) (add_nonneg hΛ.le h0)

end HubbardDoping.Trace
