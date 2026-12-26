-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.Radial

/-! # The zones along the boundary of the domain -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal

/-- The triangle inequalities for `|p|`, `|p + K|` and `|K|`. -/
theorem dSet_sqrt {κ : ℝ} (hκ : 0 < κ) {z : ℝ × ℝ} (hz : z ∈ dSet κ) :
    0 < z.1 ∧ 0 < z.2 ∧ √z.2 < √z.1 + κ ∧ √z.1 < √z.2 + κ ∧ κ < √z.1 + √z.2 := by
  rcases hz with ⟨hA, hlt⟩
  set r := √z.1
  have hr : 0 < r := Real.sqrt_pos.mpr hA
  have hsq : r ^ 2 = z.1 := Real.sq_sqrt hA.le
  have hprod : 0 < (z.2 - (r - κ) ^ 2) * ((r + κ) ^ 2 - z.2) := by
    have heq : (z.2 - (r - κ) ^ 2) * ((r + κ) ^ 2 - z.2) =
        4 * κ ^ 2 * z.1 - (z.2 - z.1 - κ ^ 2) ^ 2 := by
      rw [← hsq]
      ring
    linarith
  have hsum : 0 < (z.2 - (r - κ) ^ 2) + ((r + κ) ^ 2 - z.2) := by
    have heq : (z.2 - (r - κ) ^ 2) + ((r + κ) ^ 2 - z.2) = 4 * κ * r := by ring
    rw [heq]
    positivity
  have hlo : (r - κ) ^ 2 < z.2 := by
    by_contra h
    have h1 : z.2 - (r - κ) ^ 2 ≤ 0 := by linarith
    have h2 : 0 < (r + κ) ^ 2 - z.2 := by linarith
    have h3 : (z.2 - (r - κ) ^ 2) * ((r + κ) ^ 2 - z.2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1 h2.le
    linarith
  have hhi : z.2 < (r + κ) ^ 2 := by
    by_contra h
    have h1 : (r + κ) ^ 2 - z.2 ≤ 0 := by linarith
    have h2 : 0 < z.2 - (r - κ) ^ 2 := by linarith
    have h3 : (z.2 - (r - κ) ^ 2) * ((r + κ) ^ 2 - z.2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h2.le h1
    linarith
  have hB : 0 < z.2 := lt_of_le_of_lt (sq_nonneg (r - κ)) hlo
  have hlt1 : √z.2 < r + κ := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hhi
  have habs : |r - κ| < √z.2 := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
    exact hlo
  rcases abs_lt.mp habs with ⟨habs1, habs2⟩
  exact ⟨hA, hB, hlt1, by linarith, by linarith⟩

theorem measurableSet_dSet (κ : ℝ) : MeasurableSet (dSet κ) := by
  have h1 : IsOpen {z : ℝ × ℝ | (0 : ℝ) < z.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {z : ℝ × ℝ | (z.2 - z.1 - κ ^ 2) ^ 2 < 4 * κ ^ 2 * z.1} :=
    isOpen_lt (((continuous_snd.sub continuous_fst).sub continuous_const).pow 2)
      (continuous_const.mul continuous_fst)
  exact (h1.inter h2).measurableSet

/-- The domain is symmetric. -/
theorem swap_mem_dSet {κ : ℝ} {z : ℝ × ℝ} (hz : z ∈ dSet κ) : z.swap ∈ dSet κ := by
  rcases hz with ⟨hA, hlt⟩
  have hlt' : (z.1 - z.2 - κ ^ 2) ^ 2 < 4 * κ ^ 2 * z.2 := by
    have heq : (z.1 - z.2 - κ ^ 2) ^ 2 - 4 * κ ^ 2 * z.2 =
        (z.2 - z.1 - κ ^ 2) ^ 2 - 4 * κ ^ 2 * z.1 := by ring
    linarith
  have hB : 0 < z.2 := by
    by_contra h
    have h1 : 4 * κ ^ 2 * z.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith [sq_nonneg (z.1 - z.2 - κ ^ 2)]
  exact ⟨hB, hlt'⟩

/-- The integral of a non-negative affine function over `[u, v)`. -/
private lemma lintegral_linear_Ico {u v α β : ℝ} (huv : u ≤ v)
    (hnn : ∀ x ∈ Icc u v, 0 ≤ α + β * x) :
    ∫⁻ x in Ico u v, ENNReal.ofReal (α + β * x) =
      ENNReal.ofReal ((v - u) * (α + β * ((u + v) / 2))) := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hcont : Continuous fun x : ℝ => α + β * x :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hint : IntegrableOn (fun x : ℝ => α + β * x) (Ioc u v) volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hae : 0 ≤ᵐ[volume.restrict (Ioc u v)] fun x : ℝ => α + β * x :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hnn x (Ioc_subset_Icc_self hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae, ← intervalIntegral.integral_of_le huv]
  have hderiv : ∀ x ∈ uIcc u v, HasDerivAt (fun t => α * t + β / 2 * t ^ 2) (α + β * x) x := by
    intro x _
    have h1 : HasDerivAt (fun t => α * t + β / 2 * t ^ 2)
        (α * 1 + β / 2 * ((2 : ℕ) * x ^ (2 - 1))) x :=
      ((hasDerivAt_id x).const_mul α).add ((hasDerivAt_pow 2 x).const_mul (β / 2))
    rwa [show α * 1 + β / 2 * ((2 : ℕ) * x ^ (2 - 1)) = α + β * x by norm_num; ring] at h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)]
  congr 1
  ring

/-- Volume bound on a strip `a² ≤ A < b²` whose vertical slices have length at most `(√A - a + δ) * C`. -/
private lemma volume_strip_le {a b C δ : ℝ} (ha : 0 ≤ a) (hab : a < b) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hsub : ∀ z ∈ S, a ^ 2 ≤ z.1 ∧ z.1 < b ^ 2)
    (hslice : ∀ A ∈ Ico (a ^ 2) (b ^ 2),
      volume (Prod.mk A ⁻¹' S) ≤ ENNReal.ofReal ((√A - a + δ) * C)) :
    volume S ≤
      ENNReal.ofReal ((b ^ 2 - a ^ 2) * C * ((b - a) * (3 * b + a) / (4 * (a + b)) + δ)) := by
  have hab_pos : 0 < a + b := by linarith
  set M := (a + b) / 2
  have hM : 0 < M := by positivity
  set α := (M / 2 - a + δ) * C
  set β := C / (2 * M)
  have hlin : ∀ A ∈ Icc (a ^ 2) (b ^ 2), 0 ≤ α + β * A := by
    intro A hA
    have heq : α + β * A = ((A - a ^ 2) / (2 * M) + (a - M) ^ 2 / (2 * M) + δ) * C := by
      simp only [α, β]
      field_simp
      ring
    rw [heq]
    have h1 : 0 ≤ (A - a ^ 2) / (2 * M) := div_nonneg (sub_nonneg.mpr hA.1) (by positivity)
    have h2 : 0 ≤ (a - M) ^ 2 / (2 * M) := by positivity
    exact mul_nonneg (by linarith) hC
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  calc
    ∫⁻ A, volume (Prod.mk A ⁻¹' S)
      ≤ ∫⁻ A, (Ico (a ^ 2) (b ^ 2)).indicator (fun A => ENNReal.ofReal (α + β * A)) A := by
        refine lintegral_mono fun A => ?_
        by_cases hA : A ∈ Ico (a ^ 2) (b ^ 2)
        · rw [indicator_of_mem hA]
          refine (hslice A hA).trans (ENNReal.ofReal_le_ofReal ?_)
          set r := √A
          have hA0 : 0 ≤ A := le_trans (sq_nonneg a) hA.1
          have hsq : r ^ 2 = A := Real.sq_sqrt hA0
          have hAM : r ≤ (A + M ^ 2) / (2 * M) := by
            have hd : (A + M ^ 2) / (2 * M) - r = (r - M) ^ 2 / (2 * M) := by
              rw [← hsq]
              field_simp
              ring
            have hnn : 0 ≤ (r - M) ^ 2 / (2 * M) := by positivity
            linarith
          have heq : α + β * A = ((A + M ^ 2) / (2 * M) - a + δ) * C := by
            simp only [α, β]
            field_simp
            ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right (by linarith) hC
        · have hemp : Prod.mk A ⁻¹' S = ∅ := by
            ext B
            simp only [mem_preimage, mem_empty_iff_false, iff_false]
            intro hB
            exact hA (hsub (A, B) hB)
          rw [hemp, measure_empty]
          exact zero_le
    _ = ∫⁻ A in Ico (a ^ 2) (b ^ 2), ENNReal.ofReal (α + β * A) :=
        lintegral_indicator measurableSet_Ico _
    _ = ENNReal.ofReal ((b ^ 2 - a ^ 2) * (α + β * ((a ^ 2 + b ^ 2) / 2))) :=
        lintegral_linear_Ico (by nlinarith) hlin
    _ = ENNReal.ofReal ((b ^ 2 - a ^ 2) * C * ((b - a) * (3 * b + a) / (4 * (a + b)) + δ)) := by
        congr 1
        have h2M : 2 * M = a + b := by simp only [M]; ring
        simp only [α, β, h2M]
        simp only [M]
        field_simp
        ring

/-- The zone along `|p + K| = |p| + |K|`. -/
theorem volume_upper {a b κ₁ κ₂ κ : ℝ} (ha : 0 ≤ a) (hab : a < b) (h₀ : 0 < κ₁) (h₁ : κ₁ ≤ κ) (h₂ : κ ≤ κ₂) :
    volume (dSet κ ∩ {z | a ^ 2 ≤ z.1 ∧ z.1 < b ^ 2 ∧ (a + κ₁) ^ 2 ≤ z.2})
      ≤ ENNReal.ofReal ((b ^ 2 - a ^ 2) * (a + b + (κ₁ + κ₂)) * ((b - a) * (3 * b + a) / (4 * (a + b)) + (κ - κ₁))) := by
  set S : Set (ℝ × ℝ) := dSet κ ∩ {z | a ^ 2 ≤ z.1 ∧ z.1 < b ^ 2 ∧ (a + κ₁) ^ 2 ≤ z.2}
  have hS : MeasurableSet S := by
    refine (measurableSet_dSet κ).inter ?_
    have h1 : MeasurableSet {z : ℝ × ℝ | a ^ 2 ≤ z.1} :=
      measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet {z : ℝ × ℝ | z.1 < b ^ 2} :=
      measurableSet_lt measurable_fst measurable_const
    have h3 : MeasurableSet {z : ℝ × ℝ | (a + κ₁) ^ 2 ≤ z.2} :=
      measurableSet_le measurable_const measurable_snd
    exact h1.inter (h2.inter h3)
  refine volume_strip_le ha hab (by linarith) (by linarith) hS (fun z hz => ⟨hz.2.1, hz.2.2.1⟩) ?_
  intro A hA
  set r := √A
  have har : a ≤ r := by
    rw [← Real.sqrt_sq ha]
    exact Real.sqrt_le_sqrt hA.1
  have hrb : r < b := by
    show √A < b
    rw [Real.sqrt_lt' (by linarith)]
    exact hA.2
  have hsub : Prod.mk A ⁻¹' S ⊆ Ico ((a + κ₁) ^ 2) ((r + κ) ^ 2) := by
    intro B hB
    have hsqrt := dSet_sqrt (lt_of_lt_of_le h₀ h₁) hB.1
    have hBhi : B < (r + κ) ^ 2 := by
      rw [← Real.sqrt_lt' (by linarith : 0 < r + κ)]
      exact hsqrt.2.2.1
    exact ⟨hB.2.2.2, hBhi⟩
  calc
    volume (Prod.mk A ⁻¹' S) ≤ volume (Ico ((a + κ₁) ^ 2) ((r + κ) ^ 2)) := measure_mono hsub
    _ = ENNReal.ofReal ((r + κ) ^ 2 - (a + κ₁) ^ 2) := Real.volume_Ico
    _ ≤ ENNReal.ofReal ((r - a + (κ - κ₁)) * (a + b + (κ₁ + κ₂))) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : (r + κ) ^ 2 - (a + κ₁) ^ 2 = (r - a + (κ - κ₁)) * (r + κ + a + κ₁) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- The zone along `|p| + |p + K| = |K|`. -/
theorem volume_lower {a b κ₂ κ : ℝ} (ha : 0 ≤ a) (hab : a < b) (h₀ : 0 < κ) (h₂ : κ ≤ κ₂) (haκ : a ≤ κ₂) :
    volume (dSet κ ∩ {z | a ^ 2 ≤ z.1 ∧ z.1 < b ^ 2 ∧ z.2 < (κ₂ - a) ^ 2})
      ≤ ENNReal.ofReal ((b ^ 2 - a ^ 2) * (2 * (κ₂ - a)) * ((b - a) * (3 * b + a) / (4 * (a + b)) + (κ₂ - κ))) := by
  set S : Set (ℝ × ℝ) := dSet κ ∩ {z | a ^ 2 ≤ z.1 ∧ z.1 < b ^ 2 ∧ z.2 < (κ₂ - a) ^ 2}
  have hS : MeasurableSet S := by
    refine (measurableSet_dSet κ).inter ?_
    have h1 : MeasurableSet {z : ℝ × ℝ | a ^ 2 ≤ z.1} :=
      measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet {z : ℝ × ℝ | z.1 < b ^ 2} :=
      measurableSet_lt measurable_fst measurable_const
    have h3 : MeasurableSet {z : ℝ × ℝ | z.2 < (κ₂ - a) ^ 2} :=
      measurableSet_lt measurable_snd measurable_const
    exact h1.inter (h2.inter h3)
  refine volume_strip_le ha hab (by linarith) (by linarith) hS (fun z hz => ⟨hz.2.1, hz.2.2.1⟩) ?_
  intro A hA
  set r := √A
  have har : a ≤ r := by
    rw [← Real.sqrt_sq ha]
    exact Real.sqrt_le_sqrt hA.1
  set q := κ₂ - a with hq_def
  have hq : 0 ≤ q := by linarith
  by_cases hrκ : r ≤ κ
  · have hsub : Prod.mk A ⁻¹' S ⊆ Ioo ((κ - r) ^ 2) (q ^ 2) := by
      intro B hB
      have hsqrt := dSet_sqrt h₀ hB.1
      have htri : κ < r + √B := hsqrt.2.2.2.2
      have hBlo : (κ - r) ^ 2 < B := by
        rw [← Real.lt_sqrt (by linarith : 0 ≤ κ - r)]
        linarith
      exact ⟨hBlo, hB.2.2.2⟩
    calc
      volume (Prod.mk A ⁻¹' S) ≤ volume (Ioo ((κ - r) ^ 2) (q ^ 2)) := measure_mono hsub
      _ = ENNReal.ofReal (q ^ 2 - (κ - r) ^ 2) := Real.volume_Ioo
      _ ≤ ENNReal.ofReal ((r - a + (κ₂ - κ)) * (2 * q)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have heq : q ^ 2 - (κ - r) ^ 2 = (r - a + (κ₂ - κ)) * (q + (κ - r)) := by
          simp only [q]
          ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · have hsub : Prod.mk A ⁻¹' S ⊆ Ioo 0 (q ^ 2) := by
      intro B hB
      exact ⟨(dSet_sqrt h₀ hB.1).2.1, hB.2.2.2⟩
    calc
      volume (Prod.mk A ⁻¹' S) ≤ volume (Ioo 0 (q ^ 2)) := measure_mono hsub
      _ = ENNReal.ofReal (q ^ 2 - 0) := Real.volume_Ioo
      _ ≤ ENNReal.ofReal ((r - a + (κ₂ - κ)) * (2 * q)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc
          q ^ 2 - 0 = q * q := by ring
          _ ≤ (r - a + (κ₂ - κ)) * (2 * q) :=
              mul_le_mul (by linarith) (by linarith) hq (by linarith)

/-- The part of the domain with `|p| < x`. -/
theorem volume_origin {x κ : ℝ} (hx : 0 < x) (hκ : 0 < κ) :
    volume (dSet κ ∩ {z | z.1 < x ^ 2}) ≤ ENNReal.ofReal (4 * κ * x ^ 3) := by
  set S : Set (ℝ × ℝ) := dSet κ ∩ {z | z.1 < x ^ 2}
  have hS : MeasurableSet S :=
    (measurableSet_dSet κ).inter (measurableSet_lt measurable_fst measurable_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  calc
    ∫⁻ A, volume (Prod.mk A ⁻¹' S)
      ≤ ∫⁻ A, (Ioo 0 (x ^ 2)).indicator (fun _ => ENNReal.ofReal (4 * κ * x)) A := by
        refine lintegral_mono fun A => ?_
        by_cases hA : A ∈ Ioo 0 (x ^ 2)
        · rw [indicator_of_mem hA]
          set r := √A
          have hrx : r < x := by
            show √A < x
            rw [Real.sqrt_lt' hx]
            exact hA.2
          have hsub : Prod.mk A ⁻¹' S ⊆ Ioo ((κ - r) ^ 2) ((κ + r) ^ 2) := by
            intro B hB
            have hsqrt := dSet_sqrt hκ hB.1
            have hlt1 : √B < r + κ := hsqrt.2.2.1
            have hlt2 : r < √B + κ := hsqrt.2.2.2.1
            have hlt3 : κ < r + √B := hsqrt.2.2.2.2
            have hBlo : (κ - r) ^ 2 < B := by
              have habs : |κ - r| < √B := abs_lt.mpr ⟨by linarith, by linarith⟩
              have hlt := (Real.lt_sqrt (abs_nonneg _)).mp habs
              rwa [sq_abs] at hlt
            have hBhi : B < (κ + r) ^ 2 := by
              rw [← Real.sqrt_lt' (by positivity : 0 < κ + r)]
              linarith
            exact ⟨hBlo, hBhi⟩
          calc
            volume (Prod.mk A ⁻¹' S) ≤ volume (Ioo ((κ - r) ^ 2) ((κ + r) ^ 2)) :=
              measure_mono hsub
            _ = ENNReal.ofReal ((κ + r) ^ 2 - (κ - r) ^ 2) := Real.volume_Ioo
            _ ≤ ENNReal.ofReal (4 * κ * x) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have heq : (κ + r) ^ 2 - (κ - r) ^ 2 = 4 * κ * r := by ring
              nlinarith
        · have hemp : Prod.mk A ⁻¹' S = ∅ := by
            ext B
            simp only [mem_preimage, mem_empty_iff_false, iff_false]
            intro hB
            exact hA ⟨hB.1.1, hB.2⟩
          rw [hemp, measure_empty]
          exact zero_le
    _ = ∫⁻ _ in Ioo 0 (x ^ 2), ENNReal.ofReal (4 * κ * x) :=
        lintegral_indicator measurableSet_Ioo _
    _ = ENNReal.ofReal (4 * κ * x) * volume (Ioo 0 (x ^ 2)) := setLIntegral_const _ _
    _ = ENNReal.ofReal (4 * κ * x) * ENNReal.ofReal (x ^ 2 - 0) := by rw [Real.volume_Ioo]
    _ = ENNReal.ofReal (4 * κ * x ^ 3) := by
        rw [sub_zero, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end HubbardFerro.Cert3D
