-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.Split

/-! # Integrals over the plane in terms of `A = |p|²` and the angle, and in terms of `A` and `B = |p + K|²`

For fixed `A` we have `B = A + k + 2 √(A k) cos ψ` with `0 < ψ < π`, and `dψ = dB / W` with `W² = 4 A B - (A + B - k)²`. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-- `B` as a function of `A` and the angle, for `|K| = κ`. -/
def bAng (κ A ψ : ℝ) : ℝ := A + κ ^ 2 + 2 * (√A * κ) * Real.cos ψ

/-- `W²`. -/
def w2 (A B k : ℝ) : ℝ := 4 * A * B - (A + B - k) ^ 2

theorem w2_bAng {κ A : ℝ} (hA : 0 ≤ A) (ψ : ℝ) :
    w2 A (bAng κ A ψ) (κ ^ 2) = (2 * (√A * κ) * Real.sin ψ) ^ 2 := by
  have h1 : √A ^ 2 = A := Real.sq_sqrt hA
  have h2 := Real.sin_sq_add_cos_sq ψ
  unfold w2 bAng
  have e : 4 * A * (A + κ ^ 2 + 2 * (√A * κ) * Real.cos ψ) - (A + (A + κ ^ 2 + 2 * (√A * κ) * Real.cos ψ) - κ ^ 2) ^ 2
      = 4 * A * κ ^ 2 - 4 * (√A ^ 2 * κ ^ 2) * Real.cos ψ ^ 2 := by ring
  rw [e, h1, mul_pow, mul_pow, mul_pow, h1]
  linear_combination (-4 * A * κ ^ 2) * h2

private lemma lint_sq (h : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioi (0 : ℝ), h t) = 2 * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * h (r ^ 2) := by
  have himage : (fun r : ℝ => r ^ 2) '' Ioi 0 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      have : 0 < r := hr
      show 0 < r ^ 2
      positivity
    · intro ht
      have h0 : 0 < t := ht
      exact ⟨√t, Real.sqrt_pos.mpr h0, Real.sq_sqrt h0.le⟩
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * r) (Ioi 0) r := by
    intro r _
    have := (hasDerivAt_pow 2 r).hasDerivWithinAt (s := Ioi (0 : ℝ))
    simpa using this
  have hinj : InjOn (fun r : ℝ => r ^ 2) (Ioi 0) := by
    intro x hx y hy hxy
    have h1 : 0 < x := hx
    have h2 : 0 < y := hy
    exact (pow_left_inj₀ h1.le h2.le (by norm_num)).1 hxy
  have hch := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj h
  rw [himage] at hch
  rw [hch, ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have h0 : 0 < r := hr
  show ENNReal.ofReal |2 * r| * h (r ^ 2) = 2 * (ENNReal.ofReal r * h (r ^ 2))
  rw [abs_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num), mul_assoc]
  simp

private lemma lint_even (g : ℝ → ℝ≥0∞) :
    ∫⁻ φ in Ioo (-Real.pi) Real.pi, g (Real.cos φ) = 2 * ∫⁻ φ in Ioo 0 Real.pi, g (Real.cos φ) := by
  have hpi := Real.pi_pos
  have h1 : ∫⁻ φ in Ioo (-Real.pi) Real.pi, g (Real.cos φ) =
      (∫⁻ φ in Ioo (-Real.pi) 0, g (Real.cos φ)) + ∫⁻ φ in Ioo 0 Real.pi, g (Real.cos φ) := by
    rw [← Ioo_union_Ico_eq_Ioo (by linarith : -Real.pi < 0) hpi.le,
      lintegral_union measurableSet_Ico (by
        rw [Set.disjoint_left]; intro x hx hx'; exact absurd hx.2 (not_lt.mpr hx'.1))]
    congr 1
    exact setLIntegral_congr Ioo_ae_eq_Ico.symm
  have h2 : ∫⁻ φ in Ioo (-Real.pi) 0, g (Real.cos φ) = ∫⁻ φ in Ioo 0 Real.pi, g (Real.cos φ) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, ← lintegral_neg_eq_self]
    refine lintegral_congr fun x => ?_
    simp only [indicator_apply, mem_Ioo, Real.cos_neg]
    have : (-Real.pi < -x ∧ -x < 0) ↔ (0 < x ∧ x < Real.pi) := by constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    simp only [this]
  rw [h1, h2, two_mul]

/-- The integral over the plane in terms of `A` and the angle. -/
theorem lint_radii (K : Mom 2) {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p : Mom 2, F (‖p‖ ^ 2, ‖p + K‖ ^ 2) =
      ∫⁻ A in Ioi (0 : ℝ), ∫⁻ ψ in Ioo 0 Real.pi, F (A, bAng ‖K‖ A ψ) := by
  have h1 : ∀ p : Mom 2, F (‖p‖ ^ 2, ‖p + K‖ ^ 2) = (fun r s : ℝ => F (r ^ 2, r ^ 2 + ‖K‖ ^ 2 + 2 * s)) ‖p‖ ⟪p, K⟫ := by
    intro p
    have := norm_add_sq_real p K
    show F _ = F _
    rw [this]; congr 2; ring
  have hm : Measurable fun z : ℝ × ℝ => F (z.1 ^ 2, z.1 ^ 2 + ‖K‖ ^ 2 + 2 * z.2) := hF.comp (by fun_prop)
  rw [lintegral_congr h1, lint_plane K (f := fun r s : ℝ => F (r ^ 2, r ^ 2 + ‖K‖ ^ 2 + 2 * s)) hm, lint_sq]
  rw [lintegral_lintegral_swap]
  · rw [← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have h0 : 0 < r := hr
    show ∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * F (r ^ 2, r ^ 2 + ‖K‖ ^ 2 + 2 * (r * Real.cos φ * ‖K‖))
      = 2 * (ENNReal.ofReal r * ∫⁻ ψ in Ioo 0 Real.pi, F (r ^ 2, bAng ‖K‖ (r ^ 2) ψ))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lint_even (fun c => F (r ^ 2, r ^ 2 + ‖K‖ ^ 2 + 2 * (r * c * ‖K‖)))]
    have e : ∀ ψ, bAng ‖K‖ (r ^ 2) ψ = r ^ 2 + ‖K‖ ^ 2 + 2 * (r * Real.cos ψ * ‖K‖) := by
      intro ψ; unfold bAng; rw [Real.sqrt_sq h0.le]; ring
    simp only [e]
    ring
  · refine (Measurable.mul (by fun_prop) (hF.comp ?_)).aemeasurable
    fun_prop

/-- The interval in `B` at fixed `A`. -/
theorem lint_cell_line {κ A b₀ b₁ : ℝ} (hκ : 0 < κ) (hA : 0 < A) (hpos : ∀ B ∈ Icc b₀ b₁, 0 < w2 A B (κ ^ 2)) (g : ℝ → ℝ≥0∞) :
    ∫⁻ ψ in Ioo 0 Real.pi, (Ico b₀ b₁).indicator g (bAng κ A ψ) =
      ∫⁻ B in Ico b₀ b₁, g B * ENNReal.ofReal (1 / √(w2 A B (κ ^ 2))) := by
  have hr : 0 < √A * κ := mul_pos (Real.sqrt_pos.mpr hA) hκ
  have hr2 : (√A * κ) ^ 2 = A * κ ^ 2 := by rw [mul_pow, Real.sq_sqrt hA.le]
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {ψ | ψ ∈ Ioo 0 Real.pi ∧ bAng κ A ψ ∈ Ico b₀ b₁} := ⟨_, rfl⟩
  have hbm : Measurable (bAng κ A) := by unfold bAng; fun_prop
  have hSm : MeasurableSet S := by rw [hS]; exact measurableSet_Ioo.inter (hbm measurableSet_Ico)
  have himg : bAng κ A '' S = Ico b₀ b₁ := by
    ext B
    constructor
    · rintro ⟨ψ, hψ, rfl⟩; rw [hS] at hψ; exact hψ.2
    · intro hB
      have hw := hpos B ⟨hB.1, hB.2.le⟩
      have hc : (B - A - κ ^ 2) ^ 2 < (2 * (√A * κ)) ^ 2 := by
        have : w2 A B (κ ^ 2) = 4 * (A * κ ^ 2) - (B - A - κ ^ 2) ^ 2 := by unfold w2; ring
        rw [mul_pow, hr2]; linarith
      have hc2 := abs_lt_of_sq_lt_sq' hc (by positivity)
      have h1 : -1 < (B - A - κ ^ 2) / (2 * (√A * κ)) := by rw [lt_div_iff₀ (by positivity)]; linarith [hc2.1]
      have h2 : (B - A - κ ^ 2) / (2 * (√A * κ)) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith [hc2.2]
      refine ⟨Real.arccos ((B - A - κ ^ 2) / (2 * (√A * κ))), ?_, ?_⟩
      · rw [hS]
        have e : bAng κ A (Real.arccos ((B - A - κ ^ 2) / (2 * (√A * κ)))) = B := by
          unfold bAng; rw [Real.cos_arccos h1.le h2.le, mul_div_cancel₀ _ (by positivity)]; ring
        refine ⟨⟨Real.arccos_pos.mpr h2, ?_⟩, by rw [e]; exact hB⟩
        rcases lt_or_eq_of_le (Real.arccos_le_pi ((B - A - κ ^ 2) / (2 * (√A * κ)))) with h | h
        · exact h
        · exact absurd (Real.arccos_eq_pi.mp h) (not_le.mpr h1)
      · unfold bAng; rw [Real.cos_arccos h1.le h2.le, mul_div_cancel₀ _ (by positivity)]; ring
  have hd : ∀ ψ ∈ S, HasDerivWithinAt (bAng κ A) (-(2 * (√A * κ) * Real.sin ψ)) S ψ := by
    intro ψ _
    have h := ((Real.hasDerivAt_cos ψ).const_mul (2 * (√A * κ))).const_add (A + κ ^ 2)
    have e : 2 * (√A * κ) * -Real.sin ψ = -(2 * (√A * κ) * Real.sin ψ) := by ring
    rw [e] at h
    exact h.hasDerivWithinAt
  have hinj : InjOn (bAng κ A) S := by
    intro x hx y hy hxy
    rw [hS] at hx hy
    have h1 : Real.cos x = Real.cos y := by
      unfold bAng at hxy
      have : 2 * (√A * κ) * Real.cos x = 2 * (√A * κ) * Real.cos y := by linarith
      exact mul_left_cancel₀ (by positivity) this
    exact Real.injOn_cos ⟨hx.1.1.le, hx.1.2.le⟩ ⟨hy.1.1.le, hy.1.2.le⟩ h1
  have hch := lintegral_image_eq_lintegral_abs_deriv_mul hSm hd hinj
    (fun B => g B * ENNReal.ofReal (1 / √(w2 A B (κ ^ 2))))
  rw [himg] at hch
  rw [hch]
  have hsub : S ⊆ Ioo 0 Real.pi := by rw [hS]; exact fun x hx => hx.1
  have e1 : ∫⁻ ψ in Ioo 0 Real.pi, (Ico b₀ b₁).indicator g (bAng κ A ψ) = ∫⁻ ψ in S, g (bAng κ A ψ) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator hSm]
    refine lintegral_congr fun ψ => ?_
    simp only [indicator_apply, hS, mem_ofPred_eq]
    by_cases h1 : ψ ∈ Ioo 0 Real.pi <;> by_cases h2 : bAng κ A ψ ∈ Ico b₀ b₁ <;> simp [h1, h2]
  rw [e1]
  refine setLIntegral_congr_fun hSm fun ψ hψ => ?_
  have hψ1 := hsub hψ
  have hs : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ1.1 hψ1.2
  have hq : 0 < 2 * (√A * κ) * Real.sin ψ := by positivity
  show g (bAng κ A ψ) = ENNReal.ofReal |-(2 * (√A * κ) * Real.sin ψ)| *
    (g (bAng κ A ψ) * ENNReal.ofReal (1 / √(w2 A (bAng κ A ψ) (κ ^ 2))))
  rw [w2_bAng hA.le, Real.sqrt_sq hq.le, abs_neg, abs_of_pos hq, mul_left_comm, ← ENNReal.ofReal_mul hq.le,
    mul_one_div_cancel hq.ne', ENNReal.ofReal_one, mul_one]

/-- A cell of the plane: `a₀ ≤ |p|² < a₁` and `b₀ ≤ |p + K|² < b₁`. -/
def cellS (K : Mom 2) (a₀ a₁ b₀ b₁ : ℝ) : Set (Mom 2) := {p | p ∈ colS a₀ a₁ ∧ b₀ ≤ ‖p + K‖ ^ 2 ∧ ‖p + K‖ ^ 2 < b₁}

theorem measurableSet_cellS (K : Mom 2) (a₀ a₁ b₀ b₁ : ℝ) : MeasurableSet (cellS K a₀ a₁ b₀ b₁) :=
  (measurableSet_colS a₀ a₁).inter ((measurableSet_le measurable_const (measurable_sq K)).inter
    (measurableSet_lt (measurable_sq K) measurable_const))

/-- The integral over a cell in the interior of the domain. -/
theorem lint_cell {K : Mom 2} (hK : 0 < ‖K‖) {a₀ a₁ b₀ b₁ : ℝ} (ha : 0 ≤ a₀)
    (hpos : ∀ A ∈ Icc a₀ a₁, ∀ B ∈ Icc b₀ b₁, 0 < w2 A B (‖K‖ ^ 2)) {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p in cellS K a₀ a₁ b₀ b₁, F (‖p‖ ^ 2, ‖p + K‖ ^ 2) =
      ∫⁻ A in Ioo a₀ a₁, ∫⁻ B in Ico b₀ b₁, F (A, B) * ENNReal.ofReal (1 / √(w2 A B (‖K‖ ^ 2))) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ℝ≥0∞, G = (Ico a₀ a₁ ×ˢ Ico b₀ b₁).indicator F := ⟨_, rfl⟩
  have hGm : Measurable G := by rw [hG]; exact hF.indicator (measurableSet_Ico.prod measurableSet_Ico)
  have h1 : ∫⁻ p in cellS K a₀ a₁ b₀ b₁, F (‖p‖ ^ 2, ‖p + K‖ ^ 2) = ∫⁻ p : Mom 2, G (‖p‖ ^ 2, ‖p + K‖ ^ 2) := by
    rw [← lintegral_indicator (measurableSet_cellS K a₀ a₁ b₀ b₁)]
    refine lintegral_congr fun p => ?_
    rw [hG]; simp only [indicator_apply, cellS, colS, mem_ofPred_eq, mem_prod, mem_Ico]
  rw [h1, lint_radii K hGm, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  have hne : ∀ᵐ A : ℝ, A ≠ a₀ := by simp [ae_iff, measure_singleton]
  refine lintegral_congr_ae ?_
  filter_upwards [hne] with A hA0
  simp only [indicator_apply, mem_Ioi, mem_Ioo]
  by_cases h : a₀ < A ∧ A < a₁
  · have hA : 0 < A := lt_of_le_of_lt ha h.1
    rw [ite_eq_left hA, ite_eq_left h, ← lint_cell_line hK hA (hpos A ⟨h.1.le, h.2.le⟩) (fun B => F (A, B))]
    refine lintegral_congr fun ψ => ?_
    rw [hG]; simp only [indicator_apply, mem_prod, mem_Ico]
    simp [h.1.le, h.2]
  · rw [ite_eq_right h]
    split_ifs
    · have : ∀ ψ, G (A, bAng ‖K‖ A ψ) = 0 := by
        intro ψ; rw [hG, indicator_of_notMem]
        rintro ⟨h2, -⟩
        exact h ⟨lt_of_le_of_ne h2.1 (Ne.symm hA0), h2.2⟩
      simp [this]
    · rfl

/-- The integral over a column. -/
theorem lint_col (K : Mom 2) {a₀ a₁ : ℝ} (ha : 0 ≤ a₀) {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p in colS a₀ a₁, F (‖p‖ ^ 2, ‖p + K‖ ^ 2) = ∫⁻ A in Ioo a₀ a₁, ∫⁻ ψ in Ioo 0 Real.pi, F (A, bAng ‖K‖ A ψ) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ℝ≥0∞, G = (Ico a₀ a₁ ×ˢ univ).indicator F := ⟨_, rfl⟩
  have hGm : Measurable G := by rw [hG]; exact hF.indicator (measurableSet_Ico.prod MeasurableSet.univ)
  have h1 : ∫⁻ p in colS a₀ a₁, F (‖p‖ ^ 2, ‖p + K‖ ^ 2) = ∫⁻ p : Mom 2, G (‖p‖ ^ 2, ‖p + K‖ ^ 2) := by
    rw [← lintegral_indicator (measurableSet_colS a₀ a₁)]
    refine lintegral_congr fun p => ?_
    rw [hG]; simp only [indicator_apply, colS, mem_ofPred_eq, mem_prod, mem_Ico, mem_univ, and_true]
  rw [h1, lint_radii K hGm, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  have hne : ∀ᵐ A : ℝ, A ≠ a₀ := by simp [ae_iff, measure_singleton]
  refine lintegral_congr_ae ?_
  filter_upwards [hne] with A hA0
  simp only [indicator_apply, mem_Ioi, mem_Ioo]
  by_cases h : a₀ < A ∧ A < a₁
  · have hA : 0 < A := lt_of_le_of_lt ha h.1
    rw [ite_eq_left hA, ite_eq_left h]
    refine lintegral_congr fun ψ => ?_
    rw [hG]; simp only [indicator_apply, mem_prod, mem_Ico, mem_univ, and_true]
    simp [h.1.le, h.2]
  · rw [ite_eq_right h]
    split_ifs
    · have : ∀ ψ, G (A, bAng ‖K‖ A ψ) = 0 := by
        intro ψ; rw [hG, indicator_of_notMem]
        rintro ⟨h2, -⟩
        exact h ⟨lt_of_le_of_ne h2.1 (Ne.symm hA0), h2.2⟩
      simp [this]
    · rfl

end HubbardFerro.Cert2D
