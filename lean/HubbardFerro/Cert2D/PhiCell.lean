-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.Weigh

/-! # The pair term on a cell, by its values at the corners

The numerator and the denominator of `phi = T² / (8 D)` are bilinear in `(A, B)` and affine in `k` up to an error of second
order. The function `T² / D` is jointly convex. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open Set

/-- Linear interpolation. -/
def ln (x y s : ℝ) : ℝ := (1 - s) * x + s * y

/-- The three functions of one variable and their linear interpolations on `[a₀, a₁]`. -/
structure SideI (a₀ a₁ e : ℝ) : Prop where
  ha : a₀ < a₁
  he : 0 ≤ e
  hu : ∀ A ∈ Icc a₀ a₁, |hh A - ln (hh a₀) (hh a₁) ((A - a₀) / (a₁ - a₀))| ≤ 3 * e
  hv : ∀ A ∈ Icc a₀ a₁, |A * hh A - ln (a₀ * hh a₀) (a₁ * hh a₁) ((A - a₀) / (a₁ - a₀))| ≤ e
  hw : ∀ A ∈ Icc a₀ a₁, |wF A - ln (wF a₀) (wF a₁) ((A - a₀) / (a₁ - a₀))| ≤ 4 * e

theorem hh_le_one' {A : ℝ} (h : A ≤ 1) : hh A = 0 := by
  rcases lt_or_eq_of_le h with h | h
  · exact hh_lt_one h
  · rw [h]; unfold hh; norm_num

theorem hh_out {A : ℝ} (h : 1 ≤ A) : hh A = 1 - 1 / A ^ 2 := by
  unfold hh; rw [ite_eq_left h]

theorem sideI_in {a₀ a₁ : ℝ} (ha : a₀ < a₁) (h : a₁ ≤ 1) : SideI a₀ a₁ 0 := by
  have h1 : ∀ A ∈ Icc a₀ a₁, hh A = 0 := fun A hA => hh_le_one' (hA.2.trans h)
  have e0 := h1 a₀ (left_mem_Icc.mpr ha.le)
  have e1 := h1 a₁ (right_mem_Icc.mpr ha.le)
  refine ⟨ha, le_rfl, ?_, ?_, ?_⟩ <;> intro A hA <;> unfold ln <;> try unfold wF
  all_goals rw [h1 A hA, e0, e1]; simp

theorem sideI_out {a₀ a₁ e : ℝ} (ha : a₀ < a₁) (h : 1 ≤ a₀) (he : (a₁ - a₀) ^ 2 / (4 * a₀ ^ 3) ≤ e) : SideI a₀ a₁ e := by
  have h0 : 0 < a₀ := by linarith
  have h10 : 0 < a₁ := by linarith
  have hX : 0 < a₁ - a₀ := by linarith
  have he0 : 0 ≤ (a₁ - a₀) ^ 2 / (4 * a₀ ^ 3) := by positivity
  -- the product `(A - a₀) (a₁ - A)` divided by `a₀ a₁ A`
  have key : ∀ A ∈ Icc a₀ a₁, 0 ≤ (A - a₀) * (a₁ - A) / (a₀ * a₁ * A) ∧ (A - a₀) * (a₁ - A) / (a₀ * a₁ * A) ≤ e := by
    intro A hA
    have hA0 : 0 < A := by linarith [hA.1]
    have h1 : 0 ≤ (A - a₀) * (a₁ - A) := mul_nonneg (by linarith [hA.1]) (by linarith [hA.2])
    refine ⟨by positivity, le_trans ?_ he⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (A - a₀) * (a₁ - A) * 4 ≤ (a₁ - a₀) ^ 2 := by nlinarith [sq_nonneg (A - a₀ - (a₁ - A))]
    have h3 : a₀ ^ 3 ≤ a₀ * a₁ * A := by
      have : a₀ * a₀ ≤ a₁ * A := mul_le_mul ha.le hA.1 h0.le h10.le
      nlinarith
    calc (A - a₀) * (a₁ - A) * (4 * a₀ ^ 3) = (A - a₀) * (a₁ - A) * 4 * a₀ ^ 3 := by ring
      _ ≤ (a₁ - a₀) ^ 2 * (a₀ * a₁ * A) := mul_le_mul h2 h3 (by positivity) (sq_nonneg _)
  have inv : ∀ x : ℝ, 1 ≤ x → 0 < 1 / x ∧ 1 / x ≤ 1 := fun x hx =>
    ⟨by positivity, by rw [div_le_one (by linarith)]; exact hx⟩
  refine ⟨ha, he0.trans he, ?_, ?_, ?_⟩ <;> intro A hA
  · obtain ⟨k0, k1⟩ := key A hA
    have hA1 : 1 ≤ A := h.trans hA.1
    have hA0 : 0 < A := by linarith
    obtain ⟨i0, i1⟩ := inv a₀ h
    obtain ⟨j0, j1⟩ := inv a₁ (h.trans ha.le)
    obtain ⟨q0, q1⟩ := inv A hA1
    rw [hh_out h, hh_out (h.trans ha.le), hh_out hA1]
    have e1 : 1 - 1 / A ^ 2 - ln (1 - 1 / a₀ ^ 2) (1 - 1 / a₁ ^ 2) ((A - a₀) / (a₁ - a₀)) =
        (A - a₀) * (a₁ - A) / (a₀ * a₁ * A) * (1 / a₀ + 1 / a₁ + 1 / A) := by
      unfold ln; have := hX.ne'; field_simp; ring
    rw [e1, abs_of_nonneg (by positivity)]
    have h3 : 1 / a₀ + 1 / a₁ + 1 / A ≤ 3 := by linarith
    calc _ ≤ e * 3 := mul_le_mul k1 h3 (by positivity) (he0.trans he)
      _ = 3 * e := by ring
  · obtain ⟨k0, k1⟩ := key A hA
    have hA1 : 1 ≤ A := h.trans hA.1
    have hA0 : 0 < A := by linarith
    rw [hh_out h, hh_out (h.trans ha.le), hh_out hA1]
    have e1 : A * (1 - 1 / A ^ 2) - ln (a₀ * (1 - 1 / a₀ ^ 2)) (a₁ * (1 - 1 / a₁ ^ 2)) ((A - a₀) / (a₁ - a₀)) =
        (A - a₀) * (a₁ - A) / (a₀ * a₁ * A) := by
      unfold ln; have := hX.ne'; field_simp; ring
    rw [e1, abs_of_nonneg k0]; exact k1
  · obtain ⟨k0, k1⟩ := key A hA
    have hA1 : 1 ≤ A := h.trans hA.1
    have hA0 : 0 < A := by linarith
    obtain ⟨i0, i1⟩ := inv a₀ h
    obtain ⟨j0, j1⟩ := inv a₁ (h.trans ha.le)
    obtain ⟨q0, q1⟩ := inv A hA1
    unfold wF
    rw [hh_out h, hh_out (h.trans ha.le), hh_out hA1]
    have e1 : A * (1 - 1 / A ^ 2) ^ 2 - ln (a₀ * (1 - 1 / a₀ ^ 2) ^ 2) (a₁ * (1 - 1 / a₁ ^ 2) ^ 2) ((A - a₀) / (a₁ - a₀)) =
        (A - a₀) * (a₁ - A) / (a₀ * a₁ * A) * (2 - ((1 / a₀) ^ 2 + (1 / a₁) ^ 2 + (1 / A) ^ 2 + 1 / a₀ * (1 / a₁)
          + 1 / a₀ * (1 / A) + 1 / a₁ * (1 / A))) := by
      unfold ln; have := hX.ne'; field_simp; ring
    rw [e1, abs_mul, abs_of_nonneg k0]
    have h3 : |2 - ((1 / a₀) ^ 2 + (1 / a₁) ^ 2 + (1 / A) ^ 2 + 1 / a₀ * (1 / a₁) + 1 / a₀ * (1 / A) + 1 / a₁ * (1 / A))| ≤ 4 := by
      generalize 1 / a₀ = x at *
      generalize 1 / a₁ = y at *
      generalize 1 / A = z at *
      rw [abs_le]
      constructor <;> nlinarith [mul_le_one₀ i1 j0.le j1, mul_le_one₀ i1 q0.le q1, mul_le_one₀ j1 q0.le q1, mul_pos i0 j0,
        mul_pos i0 q0, mul_pos j0 q0]
    calc _ ≤ e * 4 := mul_le_mul k1 h3 (abs_nonneg _) (he0.trans he)
      _ = 4 * e := by ring

theorem ln_abs_le {x y s M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (h0 : 0 ≤ s) (h1 : s ≤ 1) : |ln x y s| ≤ M := by
  unfold ln; rw [abs_le] at *
  constructor <;> nlinarith

/-- The error of the bilinear interpolation of `nn`, for the exact values at the corners. -/
theorem nn_interp {a₀ a₁ b₀ b₁ eA eB Ma Mb k A B : ℝ} (hA : SideI a₀ a₁ eA) (hB : SideI b₀ b₁ eB) (hAm : A ∈ Icc a₀ a₁)
    (hBm : B ∈ Icc b₀ b₁) (ha0 : |a₀ - k| ≤ Ma) (ha1 : |a₁ - k| ≤ Ma) (hBk : |B - k| ≤ Mb) :
    |nn A B k - bl (nn a₀ b₀ k) (nn a₀ b₁ k) (nn a₁ b₀ k) (nn a₁ b₁ k) ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀))|
      ≤ 5 * (eA + eB) + 3 * (eA * Mb + eB * Ma) := by
  have hX : 0 < a₁ - a₀ := by linarith [hA.ha]
  have hY : 0 < b₁ - b₀ := by linarith [hB.ha]
  have s0 : 0 ≤ (A - a₀) / (a₁ - a₀) := div_nonneg (by linarith [hAm.1]) hX.le
  have s1 : (A - a₀) / (a₁ - a₀) ≤ 1 := by rw [div_le_one hX]; linarith [hAm.2]
  have t0 : 0 ≤ (B - b₀) / (b₁ - b₀) := div_nonneg (by linarith [hBm.1]) hY.le
  have t1 : (B - b₀) / (b₁ - b₀) ≤ 1 := by rw [div_le_one hY]; linarith [hBm.2]
  have u1 := hA.hu A hAm
  have u2 := hA.hv A hAm
  have u3 := hA.hw A hAm
  have v1 := hB.hu B hBm
  have v2 := hB.hv B hBm
  have v3 := hB.hw B hBm
  have eA0 := hA.he
  have eB0 := hB.he
  generalize (A - a₀) / (a₁ - a₀) = s at *
  generalize (B - b₀) / (b₁ - b₀) = t at *
  have hMa : 0 ≤ Ma := (abs_nonneg _).trans ha0
  have hMb : 0 ≤ Mb := (abs_nonneg _).trans hBk
  have habs : ∀ x : ℝ, |hh x| ≤ 1 := fun x => by rw [abs_of_nonneg (hh_nonneg x)]; exact hh_le_one x
  have key : nn A B k - bl (nn a₀ b₀ k) (nn a₀ b₁ k) (nn a₁ b₀ k) (nn a₁ b₁ k) s t =
      (wF A - ln (wF a₀) (wF a₁) s) + (wF B - ln (wF b₀) (wF b₁) t)
      - ((A * hh A - ln (a₀ * hh a₀) (a₁ * hh a₁) s) * hh B + (hh A - ln (hh a₀) (hh a₁) s) * (hh B * (B - k)))
      - (ln (hh a₀ * (a₀ - k)) (hh a₁ * (a₁ - k)) s * (hh B - ln (hh b₀) (hh b₁) t)
        + ln (hh a₀) (hh a₁) s * (B * hh B - ln (b₀ * hh b₀) (b₁ * hh b₁) t)) := by
    unfold nn bl ln; ring
  rw [key]
  have p1 : |(A * hh A - ln (a₀ * hh a₀) (a₁ * hh a₁) s) * hh B| ≤ eA := by
    rw [abs_mul]; calc _ ≤ eA * 1 := mul_le_mul u2 (habs B) (abs_nonneg _) eA0
      _ = eA := mul_one _
  have p2 : |(hh A - ln (hh a₀) (hh a₁) s) * (hh B * (B - k))| ≤ 3 * eA * Mb := by
    rw [abs_mul, abs_mul]
    refine mul_le_mul u1 ?_ (by positivity) (by positivity)
    calc |hh B| * |B - k| ≤ 1 * Mb := mul_le_mul (habs B) hBk (abs_nonneg _) (by norm_num)
      _ = Mb := one_mul _
  have q : ∀ x, |x - k| ≤ Ma → |hh x * (x - k)| ≤ Ma := fun x hx => by
    rw [abs_mul]
    calc |hh x| * |x - k| ≤ 1 * Ma := mul_le_mul (habs x) hx (abs_nonneg _) (by norm_num)
      _ = Ma := one_mul _
  have p3 : |ln (hh a₀ * (a₀ - k)) (hh a₁ * (a₁ - k)) s * (hh B - ln (hh b₀) (hh b₁) t)| ≤ Ma * (3 * eB) := by
    rw [abs_mul]
    exact mul_le_mul (ln_abs_le (q a₀ ha0) (q a₁ ha1) s0 s1) v1 (abs_nonneg _) hMa
  have p4 : |ln (hh a₀) (hh a₁) s * (B * hh B - ln (b₀ * hh b₀) (b₁ * hh b₁) t)| ≤ eB := by
    rw [abs_mul]
    calc _ ≤ 1 * eB := mul_le_mul (ln_abs_le (habs a₀) (habs a₁) s0 s1) v2 (abs_nonneg _) (by norm_num)
      _ = eB := one_mul _
  rw [abs_le] at *
  constructor <;> nlinarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, u3.1, u3.2, v3.1, v3.2]

/-- If `p` is inside of the disk, only the values of `B` matter. -/
theorem nn_interp_in {a₀ a₁ b₀ b₁ eB k A B : ℝ} (ha : a₁ ≤ 1) (hab : a₀ < a₁) (hB : SideI b₀ b₁ eB) (hAm : A ∈ Icc a₀ a₁)
    (hBm : B ∈ Icc b₀ b₁) :
    |nn A B k - bl (nn a₀ b₀ k) (nn a₀ b₁ k) (nn a₁ b₀ k) (nn a₁ b₁ k) ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀))|
      ≤ 4 * eB := by
  have v3 := hB.hw B hBm
  have h : ∀ x ∈ Icc a₀ a₁, ∀ y, nn x y k = wF y := by
    intro x hx y
    have : hh x = 0 := hh_le_one' (hx.2.trans ha)
    unfold nn wF; rw [this]; ring
  rw [h A hAm, h a₀ (left_mem_Icc.mpr hab.le), h a₀ (left_mem_Icc.mpr hab.le), h a₁ (right_mem_Icc.mpr hab.le),
    h a₁ (right_mem_Icc.mpr hab.le)]
  have e : bl (wF b₀) (wF b₁) (wF b₀) (wF b₁) ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀)) =
      ln (wF b₀) (wF b₁) ((B - b₀) / (b₁ - b₀)) := by unfold bl ln; ring
  rw [e]; exact v3

/-! ### Convexity -/

theorem sq_div_mix {t₀ t₁ d₀ d₁ s : ℝ} (h0 : 0 < d₀) (h1 : 0 < d₁) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ((1 - s) * t₀ + s * t₁) ^ 2 / ((1 - s) * d₀ + s * d₁) ≤ (1 - s) * (t₀ ^ 2 / d₀) + s * (t₁ ^ 2 / d₁) := by
  have hp := mix_pos h0 h1 hs hs1
  rw [div_le_iff₀ hp]
  have e : ((1 - s) * (t₀ ^ 2 / d₀) + s * (t₁ ^ 2 / d₁)) * ((1 - s) * d₀ + s * d₁) =
      ((1 - s) * t₀ + s * t₁) ^ 2 + s * (1 - s) * ((t₀ * d₁ - t₁ * d₀) ^ 2 / (d₀ * d₁)) := by
    field_simp; ring
  rw [e]
  have : 0 ≤ s * (1 - s) * ((t₀ * d₁ - t₁ * d₀) ^ 2 / (d₀ * d₁)) :=
    mul_nonneg (mul_nonneg hs (by linarith)) (div_nonneg (sq_nonneg _) (by positivity))
  linarith

theorem sq_div_bl {t₀₀ t₀₁ t₁₀ t₁₁ d₀₀ d₀₁ d₁₀ d₁₁ s t : ℝ} (h₀₀ : 0 < d₀₀) (h₀₁ : 0 < d₀₁) (h₁₀ : 0 < d₁₀) (h₁₁ : 0 < d₁₁)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    bl t₀₀ t₀₁ t₁₀ t₁₁ s t ^ 2 / bl d₀₀ d₀₁ d₁₀ d₁₁ s t ≤
      bl (t₀₀ ^ 2 / d₀₀) (t₀₁ ^ 2 / d₀₁) (t₁₀ ^ 2 / d₁₀) (t₁₁ ^ 2 / d₁₁) s t := by
  unfold bl
  refine (sq_div_mix (mix_pos h₀₀ h₀₁ ht ht1) (mix_pos h₁₀ h₁₁ ht ht1) hs hs1).trans ?_
  have h1 := sq_div_mix (t₀ := t₀₀) (t₁ := t₀₁) h₀₀ h₀₁ ht ht1
  have h2 := sq_div_mix (t₀ := t₁₀) (t₁ := t₁₁) h₁₀ h₁₁ ht ht1
  have h3 : 0 ≤ 1 - s := by linarith
  gcongr

/-- Eight values, for the corners and the two ends of the interval of `k`. -/
def tri (x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ s t l : ℝ) : ℝ := (1 - l) * bl x₀₀ x₀₁ x₁₀ x₁₁ s t + l * bl y₀₀ y₀₁ y₁₀ y₁₁ s t

theorem tri_mono {x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ x'₀₀ x'₀₁ x'₁₀ x'₁₁ y'₀₀ y'₀₁ y'₁₀ y'₁₁ s t l : ℝ}
    (h₀₀ : x₀₀ ≤ x'₀₀) (h₀₁ : x₀₁ ≤ x'₀₁) (h₁₀ : x₁₀ ≤ x'₁₀) (h₁₁ : x₁₁ ≤ x'₁₁)
    (g₀₀ : y₀₀ ≤ y'₀₀) (g₀₁ : y₀₁ ≤ y'₀₁) (g₁₀ : y₁₀ ≤ y'₁₀) (g₁₁ : y₁₁ ≤ y'₁₁)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    tri x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ s t l ≤ tri x'₀₀ x'₀₁ x'₁₀ x'₁₁ y'₀₀ y'₀₁ y'₁₀ y'₁₁ s t l := by
  have h1 := bl_mono h₀₀ h₀₁ h₁₀ h₁₁ hs hs1 ht ht1
  have h2 := bl_mono g₀₀ g₀₁ g₁₀ g₁₁ hs hs1 ht ht1
  have h3 : 0 ≤ 1 - l := by linarith
  unfold tri; gcongr

theorem sq_div_tri {t₀₀ t₀₁ t₁₀ t₁₁ d₀₀ d₀₁ d₁₀ d₁₁ t'₀₀ t'₀₁ t'₁₀ t'₁₁ d'₀₀ d'₀₁ d'₁₀ d'₁₁ s t l T D : ℝ}
    (h₀₀ : 0 < d₀₀) (h₀₁ : 0 < d₀₁) (h₁₀ : 0 < d₁₀) (h₁₁ : 0 < d₁₁)
    (g₀₀ : 0 < d'₀₀) (g₀₁ : 0 < d'₀₁) (g₁₀ : 0 < d'₁₀) (g₁₁ : 0 < d'₁₁)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) (l0 : 0 ≤ l) (l1 : l ≤ 1)
    (hT : |T| ≤ tri t₀₀ t₀₁ t₁₀ t₁₁ t'₀₀ t'₀₁ t'₁₀ t'₁₁ s t l) (hD : tri d₀₀ d₀₁ d₁₀ d₁₁ d'₀₀ d'₀₁ d'₁₀ d'₁₁ s t l ≤ D) :
    T ^ 2 / (8 * D) ≤ tri (t₀₀ ^ 2 / (8 * d₀₀)) (t₀₁ ^ 2 / (8 * d₀₁)) (t₁₀ ^ 2 / (8 * d₁₀)) (t₁₁ ^ 2 / (8 * d₁₁))
      (t'₀₀ ^ 2 / (8 * d'₀₀)) (t'₀₁ ^ 2 / (8 * d'₀₁)) (t'₁₀ ^ 2 / (8 * d'₁₀)) (t'₁₁ ^ 2 / (8 * d'₁₁)) s t l := by
  have p1 := bl_pos h₀₀ h₀₁ h₁₀ h₁₁ hs hs1 ht ht1
  have p2 := bl_pos g₀₀ g₀₁ g₁₀ g₁₁ hs hs1 ht ht1
  have p3 := mix_pos p1 p2 l0 l1
  have h3 : 0 ≤ 1 - l := by linarith
  have q1 := sq_div_bl (t₀₀ := t₀₀) (t₀₁ := t₀₁) (t₁₀ := t₁₀) (t₁₁ := t₁₁) h₀₀ h₀₁ h₁₀ h₁₁ hs hs1 ht ht1
  have q2 := sq_div_bl (t₀₀ := t'₀₀) (t₀₁ := t'₀₁) (t₁₀ := t'₁₀) (t₁₁ := t'₁₁) g₀₀ g₀₁ g₁₀ g₁₁ hs hs1 ht ht1
  have q3 := sq_div_mix (t₀ := bl t₀₀ t₀₁ t₁₀ t₁₁ s t) (t₁ := bl t'₀₀ t'₀₁ t'₁₀ t'₁₁ s t) p1 p2 l0 l1
  have hT2 : T ^ 2 ≤ tri t₀₀ t₀₁ t₁₀ t₁₁ t'₀₀ t'₀₁ t'₁₀ t'₁₁ s t l ^ 2 := by
    rw [← sq_abs T]; exact pow_le_pow_left₀ (abs_nonneg _) hT 2
  have a1 : T ^ 2 / (8 * D) ≤ tri t₀₀ t₀₁ t₁₀ t₁₁ t'₀₀ t'₀₁ t'₁₀ t'₁₁ s t l ^ 2 / (8 * tri d₀₀ d₀₁ d₁₀ d₁₁ d'₀₀ d'₀₁ d'₁₀ d'₁₁ s t l) := by
    have : 0 < tri d₀₀ d₀₁ d₁₀ d₁₁ d'₀₀ d'₀₁ d'₁₀ d'₁₁ s t l := p3
    exact div_le_div₀ (sq_nonneg _) hT2 (by linarith) (by linarith)
  have a2 : tri t₀₀ t₀₁ t₁₀ t₁₁ t'₀₀ t'₀₁ t'₁₀ t'₁₁ s t l ^ 2 / (8 * tri d₀₀ d₀₁ d₁₀ d₁₁ d'₀₀ d'₀₁ d'₁₀ d'₁₁ s t l) =
      tri t₀₀ t₀₁ t₁₀ t₁₁ t'₀₀ t'₀₁ t'₁₀ t'₁₁ s t l ^ 2 / tri d₀₀ d₀₁ d₁₀ d₁₁ d'₀₀ d'₀₁ d'₁₀ d'₁₁ s t l / 8 := by
    rw [mul_comm 8, div_div]
  have a3 : tri t₀₀ t₀₁ t₁₀ t₁₁ t'₀₀ t'₀₁ t'₁₀ t'₁₁ s t l ^ 2 / tri d₀₀ d₀₁ d₁₀ d₁₁ d'₀₀ d'₀₁ d'₁₀ d'₁₁ s t l ≤
      tri (t₀₀ ^ 2 / d₀₀) (t₀₁ ^ 2 / d₀₁) (t₁₀ ^ 2 / d₁₀) (t₁₁ ^ 2 / d₁₁)
        (t'₀₀ ^ 2 / d'₀₀) (t'₀₁ ^ 2 / d'₀₁) (t'₁₀ ^ 2 / d'₁₀) (t'₁₁ ^ 2 / d'₁₁) s t l := by
    unfold tri
    refine q3.trans ?_
    gcongr
  have e : ∀ x y : ℝ, x ^ 2 / (8 * y) = x ^ 2 / y / 8 := fun x y => by rw [mul_comm 8, div_div]
  rw [a2] at a1
  simp only [e] at a1 ⊢
  refine a1.trans ?_
  have a4 : tri (t₀₀ ^ 2 / d₀₀ / 8) (t₀₁ ^ 2 / d₀₁ / 8) (t₁₀ ^ 2 / d₁₀ / 8) (t₁₁ ^ 2 / d₁₁ / 8)
      (t'₀₀ ^ 2 / d'₀₀ / 8) (t'₀₁ ^ 2 / d'₀₁ / 8) (t'₁₀ ^ 2 / d'₁₀ / 8) (t'₁₁ ^ 2 / d'₁₁ / 8) s t l =
      tri (t₀₀ ^ 2 / d₀₀) (t₀₁ ^ 2 / d₀₁) (t₁₀ ^ 2 / d₁₀) (t₁₁ ^ 2 / d₁₁)
        (t'₀₀ ^ 2 / d'₀₀) (t'₀₁ ^ 2 / d'₀₁) (t'₁₀ ^ 2 / d'₁₀) (t'₁₁ ^ 2 / d'₁₁) s t l / 8 := by
    unfold tri bl; ring
  rw [a4]
  exact div_le_div_of_nonneg_right a3 (by norm_num)

end HubbardFerro.Cert2D
