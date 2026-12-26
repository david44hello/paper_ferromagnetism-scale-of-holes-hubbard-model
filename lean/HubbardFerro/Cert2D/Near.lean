-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.Weigh

/-! # Next to the points with `|p| = |p + K| = 1`

There the denominator of the pair term vanishes, and `phi ≤ V² / (8 q (|A - 1| + |B - 1|))`. -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open MeasureTheory Set
open scoped ENNReal

/-- `1 / (|A - 1| + |B - 1|)`. -/
def recip (A B : ℝ) : ℝ := 1 / (|A - 1| + |B - 1|)

private lemma measurable_recip : Measurable fun z : ℝ × ℝ => recip z.1 z.2 := by
  unfold recip
  exact measurable_const.div
    (((measurable_fst.sub measurable_const).abs).add ((measurable_snd.sub measurable_const).abs))

private lemma measurable_recip_right (A : ℝ) : Measurable fun B : ℝ => recip A B := by
  unfold recip
  exact measurable_const.div (measurable_const.add ((measurable_id.sub measurable_const).abs))

/-! ### Cartesian coordinates -/

private theorem norm_two (q : Mom 2) : ‖q‖ = √((q 0) ^ 2 + (q 1) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private theorem norm_sq_two (q : Mom 2) : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
  rw [norm_two, Real.sq_sqrt (by positivity)]

private def coordEquiv : Mom 2 ≃ᵐ ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv.trans MeasurableEquiv.finTwoArrow

private theorem measurePreserving_coord :
    MeasurePreserving coordEquiv volume (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem exists_rot (K : Mom 2) :
    ∃ R : Mom 2 ≃ₗᵢ[ℝ] Mom 2, (R K) 0 = ‖K‖ ∧ (R K) 1 = 0 := by
  by_cases hK : K = 0
  · refine ⟨LinearIsometryEquiv.refl ℝ (Mom 2), ?_, ?_⟩ <;> simp [hK]
  · set c : ℝ := ‖K‖
    have hc : 0 < c := norm_pos_iff.mpr hK
    have hKsq : (K 0) ^ 2 + (K 1) ^ 2 = c ^ 2 := (norm_sq_two K).symm
    set a : ℝ := K 0 / c
    set b : ℝ := K 1 / c
    have hab : a ^ 2 + b ^ 2 = 1 := by
      simp only [a, b]
      have hc0 : c ≠ 0 := ne_of_gt hc
      field_simp
      linarith [hKsq]
    let e := (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv
    have he : ∀ (f : Fin 2 → ℝ) (i : Fin 2), (e.symm f) i = f i := fun f i =>
      congr_fun (e.apply_symm_apply f) i
    have he0 : ∀ q : Mom 2, e q 0 = q 0 := fun _ => rfl
    have he1 : ∀ q : Mom 2, e q 1 = q 1 := fun _ => rfl
    let L : Mom 2 ≃ₗ[ℝ] Mom 2 :=
      { toFun := fun q => e.symm ![a * q 0 + b * q 1, -b * q 0 + a * q 1]
        invFun := fun q => e.symm ![a * q 0 - b * q 1, b * q 0 + a * q 1]
        map_add' := fun p q => by
          apply e.injective
          rw [map_add, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
          ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r q => by
          apply e.injective
          rw [map_smul, e.apply_symm_apply, e.apply_symm_apply]
          ext i; fin_cases i <;> simp <;> ring
        left_inv := fun q => by
          apply e.injective
          rw [e.apply_symm_apply]
          ext i; fin_cases i
          · simp [he, he0]; linear_combination (q 0) * hab
          · simp [he, he1]; linear_combination (q 1) * hab
        right_inv := fun q => by
          apply e.injective
          rw [e.apply_symm_apply]
          ext i; fin_cases i
          · simp [he, he0]; linear_combination (q 0) * hab
          · simp [he, he1]; linear_combination (q 1) * hab }
    let R : Mom 2 ≃ₗᵢ[ℝ] Mom 2 :=
      { toLinearEquiv := L
        norm_map' := fun q => by
          rw [norm_two, norm_two]
          congr 1
          change ((e.symm ![a * q 0 + b * q 1, -b * q 0 + a * q 1]) 0) ^ 2 +
              ((e.symm ![a * q 0 + b * q 1, -b * q 0 + a * q 1]) 1) ^ 2 = (q 0) ^ 2 + (q 1) ^ 2
          simp only [he, Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination ((q 0) ^ 2 + (q 1) ^ 2) * hab }
    refine ⟨R, ?_, ?_⟩
    · change (e.symm ![a * K 0 + b * K 1, -b * K 0 + a * K 1]) 0 = c
      simp only [he, Matrix.cons_val_zero, a, b]
      have hc0 : c ≠ 0 := ne_of_gt hc
      field_simp
      linear_combination hKsq
    · change (e.symm ![a * K 0 + b * K 1, -b * K 0 + a * K 1]) 1 = 0
      simp only [he, Matrix.cons_val_zero, Matrix.cons_val_one, a, b]
      ring

private theorem lint_cart (K : Mom 2) {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p : Mom 2, F (‖p‖ ^ 2, ‖p + K‖ ^ 2) =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, F ((x - ‖K‖ / 2) ^ 2 + y ^ 2, (x + ‖K‖ / 2) ^ 2 + y ^ 2) := by
  obtain ⟨R, hRK0, hRK1⟩ := exists_rot K
  have h1 : ∫⁻ p : Mom 2, F (‖p‖ ^ 2, ‖p + K‖ ^ 2) =
      ∫⁻ q : Mom 2, F (‖q - (1 / 2 : ℝ) • K‖ ^ 2, ‖q + (1 / 2 : ℝ) • K‖ ^ 2) := by
    rw [← lintegral_sub_right_eq_self (fun p : Mom 2 => F (‖p‖ ^ 2, ‖p + K‖ ^ 2)) ((1 / 2 : ℝ) • K)]
    congr 1; ext q
    have hq : q - (1 / 2 : ℝ) • K + K = q + (1 / 2 : ℝ) • K := by
      calc q - (1 / 2 : ℝ) • K + K
          = q + ((1 : ℝ) • K - (1 / 2 : ℝ) • K) := by rw [one_smul]; abel
        _ = q + ((1 - 1 / 2 : ℝ) • K) := by rw [sub_smul]
        _ = q + (1 / 2 : ℝ) • K := by norm_num
    rw [hq]
  have h2 : ∫⁻ q : Mom 2, F (‖q - (1 / 2 : ℝ) • K‖ ^ 2, ‖q + (1 / 2 : ℝ) • K‖ ^ 2) =
      ∫⁻ q : Mom 2, F (‖q - (1 / 2 : ℝ) • R K‖ ^ 2, ‖q + (1 / 2 : ℝ) • R K‖ ^ 2) := by
    symm
    rw [← R.measurePreserving.lintegral_comp_emb R.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
    congr 1; ext q
    have ha : ‖R q - (1 / 2 : ℝ) • R K‖ = ‖q - (1 / 2 : ℝ) • K‖ := by
      rw [← map_smul, ← map_sub, R.norm_map]
    have hb : ‖R q + (1 / 2 : ℝ) • R K‖ = ‖q + (1 / 2 : ℝ) • K‖ := by
      rw [← map_smul, ← map_add, R.norm_map]
    rw [ha, hb]
  let g : ℝ × ℝ → ℝ≥0∞ := fun z => F ((z.1 - ‖K‖ / 2) ^ 2 + z.2 ^ 2, (z.1 + ‖K‖ / 2) ^ 2 + z.2 ^ 2)
  have hcont : Continuous fun z : ℝ × ℝ => ((z.1 - ‖K‖ / 2) ^ 2 + z.2 ^ 2, (z.1 + ‖K‖ / 2) ^ 2 + z.2 ^ 2) :=
    (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.pow 2)).prodMk
      (((continuous_fst.add continuous_const).pow 2).add (continuous_snd.pow 2))
  have hg : Measurable g := hF.comp hcont.measurable
  have h3 : ∫⁻ q : Mom 2, F (‖q - (1 / 2 : ℝ) • R K‖ ^ 2, ‖q + (1 / 2 : ℝ) • R K‖ ^ 2) =
      ∫⁻ z : ℝ × ℝ, g z := by
    have hcomp : ∀ q : Mom 2,
        F (‖q - (1 / 2 : ℝ) • R K‖ ^ 2, ‖q + (1 / 2 : ℝ) • R K‖ ^ 2) = g (coordEquiv q) := by
      intro q
      have hc0 : (coordEquiv q).1 = q 0 := rfl
      have hc1 : (coordEquiv q).2 = q 1 := rfl
      simp only [g, hc0, hc1, norm_sq_two]
      congr 1; congr 1
      · simp [hRK0, hRK1]; ring
      · simp [hRK0, hRK1]; ring
    simp_rw [hcomp]
    exact measurePreserving_coord.lintegral_comp_emb coordEquiv.measurableEmbedding g
  rw [h1, h2, h3]
  exact lintegral_prod g hg.aemeasurable

private theorem lint_cart_cell (K : Mom 2) (a₀ a₁ b₀ b₁ : ℝ) :
    ∫⁻ p in cellS K a₀ a₁ b₀ b₁, ENNReal.ofReal (recip (‖p‖ ^ 2) (‖p + K‖ ^ 2)) =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ,
        (Ico a₀ a₁ ×ˢ Ico b₀ b₁).indicator (fun z => ENNReal.ofReal (recip z.1 z.2))
          ((x - ‖K‖ / 2) ^ 2 + y ^ 2, (x + ‖K‖ / 2) ^ 2 + y ^ 2) := by
  rw [← lintegral_indicator (measurableSet_cellS K a₀ a₁ b₀ b₁)]
  have hind : ∀ p : Mom 2,
      (cellS K a₀ a₁ b₀ b₁).indicator (fun p => ENNReal.ofReal (recip (‖p‖ ^ 2) (‖p + K‖ ^ 2))) p =
      (Ico a₀ a₁ ×ˢ Ico b₀ b₁).indicator (fun z => ENNReal.ofReal (recip z.1 z.2)) (‖p‖ ^ 2, ‖p + K‖ ^ 2) := by
    intro p
    by_cases hp : p ∈ cellS K a₀ a₁ b₀ b₁
    · have hp' : (‖p‖ ^ 2, ‖p + K‖ ^ 2) ∈ Ico a₀ a₁ ×ˢ Ico b₀ b₁ := ⟨hp.1, hp.2⟩
      simp [hp, hp']
    · have hp' : (‖p‖ ^ 2, ‖p + K‖ ^ 2) ∉ Ico a₀ a₁ ×ˢ Ico b₀ b₁ := fun h => hp ⟨h.1, h.2⟩
      simp [hp, hp']
  simp_rw [hind]
  exact lint_cart K ((ENNReal.measurable_ofReal.comp measurable_recip).indicator
    (measurableSet_Ico.prod measurableSet_Ico))

/-! ### Change-of-variable and one-dimensional integral helpers -/

private lemma lint_Ioo_shift (c X : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo c (c + X), f x = ∫⁻ s in Ioo 0 X, f (c + s) := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  rw [← lintegral_add_left_eq_self (fun x => (Ioo c (c + X)).indicator f x) c]
  congr 1; ext s
  by_cases hs : s ∈ Ioo 0 X
  · have hcs : c + s ∈ Ioo c (c + X) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp [hs, hcs]
  · have hcs : c + s ∉ Ioo c (c + X) := fun h => hs ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [hs, hcs]

private lemma lint_Ioo_sub (c X : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo (c - X) c, f x = ∫⁻ s in Ioo 0 X, f (c - s) := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  rw [← lintegral_neg_eq_self (fun x => (Ioo (c - X) c).indicator f x)]
  rw [← lintegral_add_left_eq_self (fun x => (Ioo (c - X) c).indicator f (-x)) (-c)]
  congr 1; ext s
  have hneg : -(-c + s) = c - s := by ring
  rw [hneg]
  by_cases hs : s ∈ Ioo 0 X
  · have hcs : c - s ∈ Ioo (c - X) c := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simp [hs, hcs]
  · have hcs : c - s ∉ Ioo (c - X) c := fun h => hs ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [hs, hcs]

private lemma lint_Ioi_shift (c : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioi c, f y = ∫⁻ u in Ioi 0, f (c + u) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  rw [← lintegral_add_left_eq_self (fun y => (Ioi c).indicator f y) c]
  congr 1; ext u
  by_cases hu : u ∈ Ioi (0 : ℝ)
  · have hcu : c + u ∈ Ioi c := by simp only [mem_Ioi] at hu ⊢; linarith
    simp [hu, hcu]
  · have hcu : c + u ∉ Ioi c := fun h => hu (by simp only [mem_Ioi] at h ⊢; linarith)
    simp [hu, hcu]

private lemma lint_Iio_sub (c : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y in Iio c, f y = ∫⁻ u in Ioi 0, f (c - u) := by
  rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi]
  rw [← lintegral_neg_eq_self (fun y => (Iio c).indicator f y)]
  rw [← lintegral_add_left_eq_self (fun y => (Iio c).indicator f (-y)) (-c)]
  congr 1; ext u
  have hneg : -(-c + u) = c - u := by ring
  rw [hneg]
  by_cases hu : u ∈ Ioi (0 : ℝ)
  · have hcu : c - u ∈ Iio c := by simp only [mem_Ioi, mem_Iio] at hu ⊢; linarith
    simp [hu, hcu]
  · have hcu : c - u ∉ Iio c := fun h => hu (by simp only [mem_Ioi, mem_Iio] at h ⊢; linarith)
    simp [hu, hcu]

private lemma lint_Ioo_abs (a₀ a₁ : ℝ) (ha : a₀ = 1 ∨ a₁ = 1) (f : ℝ → ℝ≥0∞) :
    ∫⁻ A in Ioo a₀ a₁, f |A - 1| = ∫⁻ s in Ioo 0 (a₁ - a₀), f s := by
  rcases ha with rfl | rfl
  · have h1 : a₁ = 1 + (a₁ - 1) := by ring
    conv_lhs => rw [h1]
    rw [lint_Ioo_shift 1 (a₁ - 1)]
    exact setLIntegral_congr_fun measurableSet_Ioo fun s hs => by
      rw [show 1 + s - 1 = s by ring, abs_of_pos hs.1]
  · have h1 : a₀ = 1 - (1 - a₀) := by ring
    conv_lhs => rw [h1]
    rw [lint_Ioo_sub 1 (1 - a₀)]
    exact setLIntegral_congr_fun measurableSet_Ioo fun s hs => by
      rw [show 1 - s - 1 = -s by ring, abs_neg, abs_of_pos hs.1]

private lemma ae_ne_zero : ∀ᵐ x : ℝ, x ≠ 0 := by
  rw [ae_iff]
  have h : {x : ℝ | ¬x ≠ 0} = {0} := by ext x; simp
  rw [h, measure_singleton]

private lemma sqrt_sub_le_sqrt_sub {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    √v - √u ≤ √(v - u) := by
  have h1 : 0 ≤ √u := Real.sqrt_nonneg u
  have h2 : √u ≤ √v := Real.sqrt_le_sqrt huv
  have h3 : (√v - √u) ^ 2 ≤ (√(v - u)) ^ 2 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr huv)]
    have hsqv : √v ^ 2 = v := Real.sq_sqrt (le_trans hu huv)
    have hsqu : √u ^ 2 = u := Real.sq_sqrt hu
    nlinarith [mul_nonneg h1 (sub_nonneg.mpr h2)]
  by_contra h
  push_neg at h
  have h4 : 0 ≤ √(v - u) := Real.sqrt_nonneg _
  nlinarith

private lemma lint_inv_quad {a : ℝ} (ha : 0 < a) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (1 / (2 * (u ^ 2 + a))) ≤ ENNReal.ofReal (Real.pi / (4 * √a)) := by
  let g : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (1 / (2 * (u ^ 2 + a)))
  have hg : Measurable g :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.div (measurable_const.mul ((measurable_id.pow_const 2).add measurable_const)))
  let f : ℕ → ℝ → ℝ≥0∞ := fun n => (Ioo (0 : ℝ) (n : ℝ)).indicator g
  have hf : ∀ n, Measurable (f n) := fun n => hg.indicator measurableSet_Ioo
  have hmono : Monotone f := by
    intro m n hmn u
    by_cases hu : u ∈ Ioo (0 : ℝ) (m : ℝ)
    · have hu' : u ∈ Ioo (0 : ℝ) (n : ℝ) := ⟨hu.1, lt_of_lt_of_le hu.2 (Nat.cast_le.mpr hmn)⟩
      simp [f, hu, hu']
    · simp [f, hu]
  have hsup : ∀ u, (Ioi (0 : ℝ)).indicator g u = ⨆ n : ℕ, f n u := by
    intro u
    by_cases hu : 0 < u
    · have hmem : u ∈ Ioi (0 : ℝ) := hu
      rw [indicator_of_mem hmem]
      apply le_antisymm
      · obtain ⟨n, hn⟩ := exists_nat_gt u
        exact le_iSup_of_le n (by simp [f, hu, hn])
      · exact iSup_le fun n => by
          by_cases h : u ∈ Ioo (0 : ℝ) (n : ℝ) <;> simp [f, h]
    · have hmem : u ∉ Ioi (0 : ℝ) := hu
      simp only [hmem, not_false_eq_true, indicator_of_notMem]
      refine (le_antisymm (iSup_le fun n => ?_) zero_le).symm
      have h : u ∉ Ioo (0 : ℝ) (n : ℝ) := fun hx => hu hx.1
      simp [f, h]
  change ∫⁻ u in Ioi (0 : ℝ), g u ≤ _
  rw [← lintegral_indicator measurableSet_Ioi]
  simp_rw [hsup]
  rw [lintegral_iSup hf hmono]
  refine iSup_le fun n => ?_
  rw [lintegral_indicator measurableSet_Ioo]
  set r : ℝ := √a
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have hr0 : r ≠ 0 := ne_of_gt hr
  have ha_eq : a = r ^ 2 := (Real.sq_sqrt (le_of_lt ha)).symm
  let F : ℝ → ℝ := fun u => (1 / (2 * r)) * Real.arctan (u / r)
  have hftc : ∫⁻ u in Ioo (0 : ℝ) (n : ℝ), g u = ENNReal.ofReal (F n - F 0) := by
    refine lint_ftc (Nat.cast_nonneg n)
      (continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const r))).continuousOn
      (fun u _ => ?_) (fun u _ => by positivity)
    have hd1 : HasDerivAt (fun x => x / r) (1 / r) u := (hasDerivAt_id u).div_const r
    have hd2 := (Real.hasDerivAt_arctan (u / r)).comp u hd1
    have h1 : 1 + (u / r) ^ 2 = (r ^ 2 + u ^ 2) / r ^ 2 := by
      rw [div_pow, one_add_div (pow_ne_zero 2 hr0)]
    have hp : r ^ 2 + u ^ 2 ≠ 0 := by positivity
    have h2 : 1 / (2 * r) * (1 / (1 + (u / r) ^ 2) * (1 / r)) = 1 / (2 * (u ^ 2 + a)) := by
      rw [show u ^ 2 + a = r ^ 2 + u ^ 2 by linarith [ha_eq], h1]
      first
        | (field_simp; done)
        | (field_simp; ring)
    exact (hd2.const_mul (1 / (2 * r))).congr_deriv h2
  rw [hftc]
  apply ENNReal.ofReal_le_ofReal
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero]
  have hlt : Real.arctan ((n : ℝ) / r) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have h1 : (1 / (2 * r)) * Real.arctan ((n : ℝ) / r) ≤ (1 / (2 * r)) * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_left (le_of_lt hlt) (by positivity)
  linarith [show (1 / (2 * r)) * (Real.pi / 2) = Real.pi / (4 * r) by ring]

private lemma lint_x_pi {c S J : ℝ} (hc : 0 < c) (hS : 0 < S) (hJ0 : 0 ≤ J) (hJ : 20 * S ≤ J ^ 2 * c ^ 2) :
    ∫⁻ x in Ioo (-(S / (2 * c))) (S / (2 * c)), ENNReal.ofReal (Real.pi / (2 * √(c * |x|))) ≤ ENNReal.ofReal J := by
  set τ : ℝ := S / (2 * c)
  have hτ : 0 < τ := by positivity
  have hsub : Ioo (-τ) τ ⊆ Ioo (-τ) 0 ∪ Ioo 0 τ ∪ {(0 : ℝ)} := by
    intro x hx
    rcases lt_trichotomy x 0 with h | rfl | h
    · exact Or.inl (Or.inl ⟨hx.1, h⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inr ⟨h, hx.2⟩)
  have hsplit : ∫⁻ x in Ioo (-τ) τ, ENNReal.ofReal (Real.pi / (2 * √(c * |x|))) ≤
      (∫⁻ x in Ioo (-τ) 0, ENNReal.ofReal (Real.pi / (2 * √(c * |x|)))) +
      (∫⁻ x in Ioo 0 τ, ENNReal.ofReal (Real.pi / (2 * √(c * |x|)))) := by
    calc ∫⁻ x in Ioo (-τ) τ, ENNReal.ofReal (Real.pi / (2 * √(c * |x|)))
        ≤ ∫⁻ x in Ioo (-τ) 0 ∪ Ioo 0 τ ∪ {(0 : ℝ)}, ENNReal.ofReal (Real.pi / (2 * √(c * |x|))) :=
          lintegral_mono_set hsub
      _ ≤ (∫⁻ x in Ioo (-τ) 0 ∪ Ioo 0 τ, ENNReal.ofReal (Real.pi / (2 * √(c * |x|)))) +
          (∫⁻ x in {(0 : ℝ)}, ENNReal.ofReal (Real.pi / (2 * √(c * |x|)))) :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ x in Ioo (-τ) 0, ENNReal.ofReal (Real.pi / (2 * √(c * |x|)))) +
          (∫⁻ x in Ioo 0 τ, ENNReal.ofReal (Real.pi / (2 * √(c * |x|)))) + 0 := by
          rw [Measure.restrict_eq_zero.mpr (measure_singleton (0 : ℝ)), lintegral_zero_measure]
          gcongr
          exact lintegral_union_le _ _ _
      _ = _ := by rw [add_zero]
  have hleft : ∫⁻ x in Ioo (-τ) 0, ENNReal.ofReal (Real.pi / (2 * √(c * |x|))) =
      ∫⁻ x in Ioo 0 τ, ENNReal.ofReal (Real.pi / (2 * √(c * x))) := by
    rw [show -τ = 0 - τ by ring, lint_Ioo_sub 0 τ]
    exact setLIntegral_congr_fun measurableSet_Ioo fun x hx => by
      rw [show 0 - x = -x by ring, abs_neg, abs_of_pos hx.1]
  have hright : ∫⁻ x in Ioo 0 τ, ENNReal.ofReal (Real.pi / (2 * √(c * |x|))) =
      ∫⁻ x in Ioo 0 τ, ENNReal.ofReal (Real.pi / (2 * √(c * x))) :=
    setLIntegral_congr_fun measurableSet_Ioo fun x hx => by rw [abs_of_pos hx.1]
  have hpos_int : ∫⁻ x in Ioo 0 τ, ENNReal.ofReal (Real.pi / (2 * √(c * x))) =
      ENNReal.ofReal ((Real.pi / √c) * √τ) := by
    have h := lint_ftc (le_of_lt hτ) (F := fun x => (Real.pi / √c) * √x)
      (f := fun x => Real.pi / (2 * √(c * x)))
      (continuous_const.mul Real.continuous_sqrt).continuousOn
      (fun x hx => by
        convert (Real.hasDerivAt_sqrt (ne_of_gt hx.1)).const_mul (Real.pi / √c) using 1
        rw [Real.sqrt_mul (le_of_lt hc)]
        ring)
      (fun x hx => by positivity)
    simpa using h
  refine le_trans hsplit ?_
  rw [hleft, hright, hpos_int, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  set M : ℝ := (Real.pi / √c) * √τ + (Real.pi / √c) * √τ
  have hM2 : M ^ 2 = 2 * Real.pi ^ 2 * S / c ^ 2 := by
    have hMeq : M = 2 * (Real.pi / √c) * √τ := by ring
    rw [hMeq, mul_pow, mul_pow, div_pow, Real.sq_sqrt (le_of_lt hc), Real.sq_sqrt (le_of_lt hτ)]
    simp only [τ]
    have hc0 : c ≠ 0 := ne_of_gt hc
    field_simp
  have hpi : 2 * Real.pi ^ 2 ≤ 20 := by
    have h1 : Real.pi < 3.15 := Real.pi_lt_d2
    have h2 : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hMJ2 : M ^ 2 ≤ J ^ 2 := by
    rw [hM2, div_le_iff₀ (sq_pos_of_pos hc)]
    nlinarith
  by_contra hlt
  push_neg at hlt
  nlinarith

private lemma corner_integral {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    ∫⁻ s in Ioo 0 X, ∫⁻ t in Ioo 0 Y, ENNReal.ofReal (1 / (s + t)) ≤ ENNReal.ofReal (X + Y) := by
  have hinner : ∀ s ∈ Ioo 0 X,
      ∫⁻ t in Ioo 0 Y, ENNReal.ofReal (1 / (s + t)) = ENNReal.ofReal (Real.log (s + Y) - Real.log s) := by
    intro s hs
    have h := lint_ftc (le_of_lt hY) (F := fun t => Real.log (s + t)) (f := fun t => 1 / (s + t))
      (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun t ht => by linarith [hs.1, ht.1])
      (fun t ht => ((hasDerivAt_id t).const_add s).log (by dsimp; linarith [hs.1, ht.1]))
      (fun t ht => div_nonneg zero_le_one (by linarith [hs.1, ht.1]))
    simpa [add_zero] using h
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
  let G : ℝ → ℝ := fun s => (s + Y) * Real.log (s + Y) - s * Real.log s
  have hGcont : Continuous G :=
    (Real.continuous_mul_log.comp (continuous_id.add continuous_const)).sub Real.continuous_mul_log
  have houter : ∫⁻ s in Ioo 0 X, ENNReal.ofReal (Real.log (s + Y) - Real.log s) = ENNReal.ofReal (G X - G 0) := by
    refine lint_ftc (le_of_lt hX) hGcont.continuousOn (fun s hs => ?_) (fun s hs => ?_)
    · have h1 : HasDerivAt (fun x => x + Y) 1 s := (hasDerivAt_id s).add_const Y
      have h2 : HasDerivAt (fun x => Real.log (x + Y)) (1 / (s + Y)) s := h1.log (by linarith [hs.1])
      have h3 : HasDerivAt (fun x => (x + Y) * Real.log (x + Y))
          (1 * Real.log (s + Y) + (s + Y) * (1 / (s + Y))) s := h1.mul h2
      have h4 : HasDerivAt (fun x => x * Real.log x) (1 * Real.log s + s * (1 / s)) s :=
        (hasDerivAt_id s).mul ((hasDerivAt_id s).log (by dsimp; linarith [hs.1]))
      have hsub : HasDerivAt G
          ((1 * Real.log (s + Y) + (s + Y) * (1 / (s + Y))) - (1 * Real.log s + s * (1 / s))) s :=
        h3.sub h4
      have hs0 : s ≠ 0 := ne_of_gt hs.1
      have hsY : s + Y ≠ 0 := by linarith [hs.1]
      have heq : (1 * Real.log (s + Y) + (s + Y) * (1 / (s + Y))) - (1 * Real.log s + s * (1 / s)) =
          Real.log (s + Y) - Real.log s := by
        rw [one_mul, one_mul, mul_one_div_cancel hsY, mul_one_div_cancel hs0]
        ring
      rwa [heq] at hsub
    · exact sub_nonneg.mpr (Real.log_le_log hs.1 (by linarith))
  rw [houter]
  apply ENNReal.ofReal_le_ofReal
  have hG0 : G 0 = Y * Real.log Y := by simp [G]
  rw [hG0]
  have hX0 : X ≠ 0 := ne_of_gt hX
  have hY0 : Y ≠ 0 := ne_of_gt hY
  have hXY0 : X + Y ≠ 0 := by positivity
  have h1 : Real.log ((X + Y) / X) ≤ (X + Y) / X - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log ((X + Y) / Y) ≤ (X + Y) / Y - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hXY0 hX0] at h1
  rw [Real.log_div hXY0 hY0] at h2
  have h1' : X * (Real.log (X + Y) - Real.log X) ≤ Y := by
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hX)
    have heq : X * ((X + Y) / X - 1) = Y := by field_simp; ring
    linarith
  have h2' : Y * (Real.log (X + Y) - Real.log Y) ≤ X := by
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt hY)
    have heq : Y * ((X + Y) / Y - 1) = X := by field_simp; ring
    linarith
  simp only [G]
  linarith

/-! ### Main theorems -/

/-- One point inside, the other one outside. -/
theorem near_mixed {K : Mom 2} (hK : 0 < ‖K‖) {X Y J : ℝ} (hX : 0 < X) (hY : 0 < Y) (hJ0 : 0 ≤ J)
    (hJ : 4 * (X + Y) ≤ J ^ 2 * ‖K‖ ^ 2) :
    ∫⁻ p in cellS K (1 - X) 1 1 (1 + Y), ENNReal.ofReal (recip (‖p‖ ^ 2) (‖p + K‖ ^ 2)) ≤ ENNReal.ofReal J := by
  rw [lint_cart_cell]
  set c : ℝ := ‖K‖
  set S : ℝ := X + Y
  set τ : ℝ := S / (2 * c)
  have hS : 0 < S := add_pos hX hY
  have hτ : 0 < τ := by positivity
  let cell := Ico (1 - X) 1 ×ˢ Ico 1 (1 + Y)
  let h : ℝ → ℝ≥0∞ := fun x =>
    ∫⁻ y : ℝ, cell.indicator (fun z => ENNReal.ofReal (recip z.1 z.2))
      ((x - c / 2) ^ 2 + y ^ 2, (x + c / 2) ^ 2 + y ^ 2)
  change ∫⁻ x : ℝ, h x ≤ ENNReal.ofReal J
  have hzero : ∀ x, x ∉ Ioo 0 τ → h x = 0 := by
    intro x hx
    have hpt : ∀ y : ℝ,
        cell.indicator (fun z => ENNReal.ofReal (recip z.1 z.2))
          ((x - c / 2) ^ 2 + y ^ 2, (x + c / 2) ^ 2 + y ^ 2) = 0 := by
      intro y
      have hnot : ((x - c / 2) ^ 2 + y ^ 2, (x + c / 2) ^ 2 + y ^ 2) ∉ cell := by
        intro hm
        have hdiff : ((x + c / 2) ^ 2 + y ^ 2) - ((x - c / 2) ^ 2 + y ^ 2) = 2 * c * x := by ring
        have h1 : 0 < 2 * c * x := by linarith [hm.1.2, hm.2.1]
        have h2 : 2 * c * x < S := by linarith [hm.1.1, hm.2.2]
        have hx1 : 0 < x := by nlinarith
        have hx2 : x < τ := by rw [lt_div_iff₀ (by positivity)]; linarith
        exact hx ⟨hx1, hx2⟩
      simp [hnot]
    simp only [h, hpt, lintegral_zero]
  have hrestrict : ∫⁻ x : ℝ, h x = ∫⁻ x in Ioo 0 τ, h x := by
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; ext x
    by_cases hx : x ∈ Ioo 0 τ
    · simp [hx]
    · simp [hx, hzero x hx]
  rw [hrestrict]
  have hinner : ∀ x ∈ Ioo 0 τ, h x ≤ ENNReal.ofReal (√(2 / c) / √x) := by
    intro x hx
    have hxpos : 0 < x := hx.1
    set u : ℝ := max 0 (1 - (x + c / 2) ^ 2)
    set v : ℝ := max 0 (1 - (x - c / 2) ^ 2)
    have hu0 : 0 ≤ u := le_max_left _ _
    have huv : u ≤ v := max_le_max_left 0 (by nlinarith [hxpos, hK])
    have hvu : v - u ≤ 2 * c * x := by
      have hd : (1 - (x - c / 2) ^ 2) - (1 - (x + c / 2) ^ 2) = 2 * c * x := by ring
      have h2cx : 0 ≤ 2 * c * x := by positivity
      have hv_le : v ≤ u + 2 * c * x :=
        max_le (by linarith [le_max_left (0 : ℝ) (1 - (x + c / 2) ^ 2)])
               (by linarith [le_max_right (0 : ℝ) (1 - (x + c / 2) ^ 2)])
      linarith
    let E : Set ℝ := Icc (√u) (√v) ∪ Icc (-√v) (-√u)
    have hle : ∀ y : ℝ,
        cell.indicator (fun z => ENNReal.ofReal (recip z.1 z.2))
          ((x - c / 2) ^ 2 + y ^ 2, (x + c / 2) ^ 2 + y ^ 2) ≤
        E.indicator (fun _ => ENNReal.ofReal (1 / (2 * c * x))) y := by
      intro y
      by_cases hm : ((x - c / 2) ^ 2 + y ^ 2, (x + c / 2) ^ 2 + y ^ 2) ∈ cell
      · set A := (x - c / 2) ^ 2 + y ^ 2 with hA_def
        set B := (x + c / 2) ^ 2 + y ^ 2 with hB_def
        have hu_le : u ≤ y ^ 2 := max_le (sq_nonneg y) (by linarith [hm.2.1, hB_def])
        have hv_ge : y ^ 2 ≤ v := le_trans (le_of_lt (by linarith [hm.1.2, hA_def])) (le_max_right _ _)
        have hy_lo : √u ≤ |y| := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hu_le
        have hy_hi : |y| ≤ √v := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hv_ge
        have hyE : y ∈ E := by
          rcases le_total 0 y with hy0 | hy0
          · rw [abs_of_nonneg hy0] at hy_lo hy_hi
            exact Or.inl ⟨hy_lo, hy_hi⟩
          · rw [abs_of_nonpos hy0] at hy_lo hy_hi
            exact Or.inr ⟨by linarith, by linarith⟩
        have hrec : recip A B = 1 / (2 * c * x) := by
          unfold recip
          rw [abs_of_neg (by linarith [hm.1.2]), abs_of_nonneg (by linarith [hm.2.1])]
          congr 1; simp only [A, B]; ring
        simp [hm, hyE, hrec]
      · simp [hm]
    have hvol : volume E ≤ ENNReal.ofReal (2 * √(2 * c * x)) := by
      calc volume E
          ≤ volume (Icc (√u) (√v)) + volume (Icc (-√v) (-√u)) := measure_union_le _ _
        _ = ENNReal.ofReal (√v - √u) + ENNReal.ofReal (√v - √u) := by
            rw [Real.volume_Icc, Real.volume_Icc]
            congr 2; ring
        _ = ENNReal.ofReal (2 * (√v - √u)) := by
            rw [← ENNReal.ofReal_add (sub_nonneg.mpr (Real.sqrt_le_sqrt huv))
              (sub_nonneg.mpr (Real.sqrt_le_sqrt huv))]
            congr 1; ring
        _ ≤ ENNReal.ofReal (2 * √(2 * c * x)) := by
            apply ENNReal.ofReal_le_ofReal
            have h1 : √v - √u ≤ √(v - u) := sqrt_sub_le_sqrt_sub hu0 huv
            have h2 : √(v - u) ≤ √(2 * c * x) := Real.sqrt_le_sqrt hvu
            linarith
    have hprod : 1 / (2 * c * x) * (2 * √(2 * c * x)) = √(2 / c) / √x := by
      have hsq_c : √c * √c = c := Real.mul_self_sqrt (le_of_lt hK)
      have hsq_x : √x * √x = x := Real.mul_self_sqrt (le_of_lt hxpos)
      have hrc : √c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hK)
      have hrx : √x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hxpos)
      calc 1 / (2 * c * x) * (2 * √(2 * c * x))
          = 1 / (2 * (√c * √c) * (√x * √x)) * (2 * (√2 * √c * √x)) := by
            rw [hsq_c, hsq_x, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
        _ = √(2 / c) / √x := by
            rw [Real.sqrt_div (by norm_num)]
            field_simp
    calc h x
        ≤ ∫⁻ y : ℝ, E.indicator (fun _ => ENNReal.ofReal (1 / (2 * c * x))) y := lintegral_mono hle
      _ = ENNReal.ofReal (1 / (2 * c * x)) * volume E :=
          lintegral_indicator_const (measurableSet_Icc.union measurableSet_Icc) _
      _ ≤ ENNReal.ofReal (1 / (2 * c * x)) * ENNReal.ofReal (2 * √(2 * c * x)) := by gcongr
      _ = ENNReal.ofReal (1 / (2 * c * x) * (2 * √(2 * c * x))) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (√(2 / c) / √x) := by rw [hprod]
  have houter : ∫⁻ x in Ioo 0 τ, ENNReal.ofReal (√(2 / c) / √x) = ENNReal.ofReal (2 * √(2 / c) * √τ) := by
    have hftc := lint_ftc (le_of_lt hτ) (F := fun x => 2 * √(2 / c) * √x)
      (f := fun x => √(2 / c) / √x)
      (continuous_const.mul Real.continuous_sqrt).continuousOn
      (fun x hx => by
        convert (Real.hasDerivAt_sqrt (ne_of_gt hx.1)).const_mul (2 * √(2 / c)) using 1
        ring)
      (fun x hx => by positivity)
    simpa using hftc
  calc ∫⁻ x in Ioo 0 τ, h x
      ≤ ∫⁻ x in Ioo 0 τ, ENNReal.ofReal (√(2 / c) / √x) :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hinner)
    _ = ENNReal.ofReal (2 * √(2 / c) * √τ) := houter
    _ ≤ ENNReal.ofReal J := by
        apply ENNReal.ofReal_le_ofReal
        set M : ℝ := 2 * √(2 / c) * √τ
        have hM2 : M ^ 2 = 4 * S / c ^ 2 := by
          simp only [M, τ]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          have hc0 : c ≠ 0 := ne_of_gt hK
          field_simp
          ring
        have hMJ2 : M ^ 2 ≤ J ^ 2 := by
          rw [hM2, div_le_iff₀ (sq_pos_of_pos hK)]
          linarith
        by_contra hlt
        push_neg at hlt
        nlinarith

/-- Both points outside. -/
theorem near_out {K : Mom 2} (hK : 0 < ‖K‖) {X Y J : ℝ} (hX : 0 < X) (hY : 0 < Y) (hJ0 : 0 ≤ J)
    (hJ : 20 * (X + Y) ≤ J ^ 2 * ‖K‖ ^ 2) :
    ∫⁻ p in cellS K 1 (1 + X) 1 (1 + Y), ENNReal.ofReal (recip (‖p‖ ^ 2) (‖p + K‖ ^ 2)) ≤ ENNReal.ofReal J := by
  rw [lint_cart_cell]
  set c : ℝ := ‖K‖
  set S : ℝ := X + Y
  set τ : ℝ := S / (2 * c)
  have hS : 0 < S := add_pos hX hY
  have hτ : 0 < τ := by positivity
  let cell := Ico 1 (1 + X) ×ˢ Ico 1 (1 + Y)
  let h : ℝ → ℝ≥0∞ := fun x =>
    ∫⁻ y : ℝ, cell.indicator (fun z => ENNReal.ofReal (recip z.1 z.2))
      ((x - c / 2) ^ 2 + y ^ 2, (x + c / 2) ^ 2 + y ^ 2)
  change ∫⁻ x : ℝ, h x ≤ ENNReal.ofReal J
  have hzero : ∀ x, x ∉ Ioo (-τ) τ → h x = 0 := by
    intro x hx
    have hpt : ∀ y : ℝ,
        cell.indicator (fun z => ENNReal.ofReal (recip z.1 z.2))
          ((x - c / 2) ^ 2 + y ^ 2, (x + c / 2) ^ 2 + y ^ 2) = 0 := by
      intro y
      have hnot : ((x - c / 2) ^ 2 + y ^ 2, (x + c / 2) ^ 2 + y ^ 2) ∉ cell := by
        intro hm
        have hdiff : ((x + c / 2) ^ 2 + y ^ 2) - ((x - c / 2) ^ 2 + y ^ 2) = 2 * c * x := by ring
        have h1 : -S < 2 * c * x := by linarith [hm.1.2, hm.2.1]
        have h2 : 2 * c * x < S := by linarith [hm.1.1, hm.2.2]
        have hx1 : -τ < x := by
          rw [show -τ = (-S) / (2 * c) by simp only [τ]; ring, div_lt_iff₀ (by positivity)]
          linarith [show x * (2 * c) = 2 * c * x by ring]
        have hx2 : x < τ := by
          rw [lt_div_iff₀ (by positivity)]
          linarith [show x * (2 * c) = 2 * c * x by ring]
        exact hx ⟨hx1, hx2⟩
      simp [hnot]
    simp only [h, hpt, lintegral_zero]
  have hrestrict : ∫⁻ x : ℝ, h x = ∫⁻ x in Ioo (-τ) τ, h x := by
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; ext x
    by_cases hx : x ∈ Ioo (-τ) τ
    · simp [hx]
    · simp [hx, hzero x hx]
  rw [hrestrict]
  have hinner : ∀ x : ℝ, x ≠ 0 → h x ≤ ENNReal.ofReal (Real.pi / (2 * √(c * |x|))) := by
    intro x hx0
    set a : ℝ := c * |x|
    have ha : 0 < a := mul_pos hK (abs_pos.mpr hx0)
    set y₀ : ℝ := √(max 0 (1 - (|x| - c / 2) ^ 2))
    have hy0_nonneg : 0 ≤ y₀ := Real.sqrt_nonneg _
    have hy0_sq : y₀ ^ 2 = max 0 (1 - (|x| - c / 2) ^ 2) := Real.sq_sqrt (le_max_left _ _)
    let E : Set ℝ := Ici y₀ ∪ Iic (-y₀)
    have hle : ∀ y : ℝ,
        cell.indicator (fun z => ENNReal.ofReal (recip z.1 z.2))
          ((x - c / 2) ^ 2 + y ^ 2, (x + c / 2) ^ 2 + y ^ 2) ≤
        E.indicator (fun y => ENNReal.ofReal (1 / (2 * ((|y| - y₀) ^ 2 + a)))) y := by
      intro y
      by_cases hm : ((x - c / 2) ^ 2 + y ^ 2, (x + c / 2) ^ 2 + y ^ 2) ∈ cell
      · set A := (x - c / 2) ^ 2 + y ^ 2
        set B := (x + c / 2) ^ 2 + y ^ 2
        have hmin : min A B = (|x| - c / 2) ^ 2 + y ^ 2 := by
          rcases le_total 0 x with hx | hx
          · rw [abs_of_nonneg hx, min_eq_left]
            simp only [A, B]; nlinarith
          · rw [abs_of_nonpos hx, min_eq_right]
            · simp only [B]; ring
            · simp only [A, B]; nlinarith
        have hmin1 : 1 ≤ min A B := le_min hm.1.1 hm.2.1
        have hsum : |A - 1| + |B - 1| = 2 * (min A B - 1) + 2 * a := by
          rw [abs_of_nonneg (by linarith [hm.1.1]), abs_of_nonneg (by linarith [hm.2.1]), hmin]
          rcases le_total 0 x with hx | hx
          · rw [abs_of_nonneg hx]; simp only [A, B, a, abs_of_nonneg hx]; ring
          · rw [abs_of_nonpos hx]; simp only [A, B, a, abs_of_nonpos hx]; ring
        have hy_sq : y₀ ^ 2 ≤ y ^ 2 := by
          rw [hy0_sq]
          exact max_le (sq_nonneg y) (by linarith [hmin, hmin1])
        have hy_abs : y₀ ≤ |y| := by
          rw [← Real.sqrt_sq hy0_nonneg, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hy_sq
        have hyE : y ∈ E := by
          rcases le_total 0 y with hy | hy
          · rw [abs_of_nonneg hy] at hy_abs
            exact Or.inl (mem_Ici.mpr hy_abs)
          · rw [abs_of_nonpos hy] at hy_abs
            exact Or.inr (mem_Iic.mpr (by linarith))
        have hdiff_sq : (|y| - y₀) ^ 2 ≤ min A B - 1 := by
          have h1 : 1 - (|x| - c / 2) ^ 2 ≤ y₀ ^ 2 := by rw [hy0_sq]; exact le_max_right _ _
          have h2 : |y| ^ 2 = y ^ 2 := sq_abs y
          nlinarith [hmin]
        have hrec : recip A B ≤ 1 / (2 * ((|y| - y₀) ^ 2 + a)) := by
          unfold recip
          rw [hsum]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        simp only [hm, hyE, indicator_of_mem]
        exact ENNReal.ofReal_le_ofReal hrec
      · simp [hm]
    calc h x
        ≤ ∫⁻ y : ℝ, E.indicator (fun y => ENNReal.ofReal (1 / (2 * ((|y| - y₀) ^ 2 + a)))) y :=
          lintegral_mono hle
      _ = ∫⁻ y in Ici y₀ ∪ Iic (-y₀), ENNReal.ofReal (1 / (2 * ((|y| - y₀) ^ 2 + a))) :=
          lintegral_indicator (measurableSet_Ici.union measurableSet_Iic) _
      _ ≤ (∫⁻ y in Ici y₀, ENNReal.ofReal (1 / (2 * ((|y| - y₀) ^ 2 + a)))) +
          (∫⁻ y in Iic (-y₀), ENNReal.ofReal (1 / (2 * ((|y| - y₀) ^ 2 + a)))) :=
          lintegral_union_le _ _ _
      _ = (∫⁻ y in Ioi y₀, ENNReal.ofReal (1 / (2 * ((|y| - y₀) ^ 2 + a)))) +
          (∫⁻ y in Iio (-y₀), ENNReal.ofReal (1 / (2 * ((|y| - y₀) ^ 2 + a)))) := by
          rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
      _ = (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (1 / (2 * (u ^ 2 + a)))) +
          (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (1 / (2 * (u ^ 2 + a)))) := by
          congr 1
          · rw [lint_Ioi_shift y₀]
            exact setLIntegral_congr_fun measurableSet_Ioi fun u hu => by
              rw [abs_of_pos (by linarith [hy0_nonneg, hu.out]), show y₀ + u - y₀ = u by ring]
          · rw [lint_Iio_sub (-y₀)]
            exact setLIntegral_congr_fun measurableSet_Ioi fun u hu => by
              rw [abs_of_neg (by linarith [hy0_nonneg, hu.out]), show -(-y₀ - u) - y₀ = u by ring]
      _ ≤ ENNReal.ofReal (Real.pi / (4 * √a)) + ENNReal.ofReal (Real.pi / (4 * √a)) :=
          add_le_add (lint_inv_quad ha) (lint_inv_quad ha)
      _ = ENNReal.ofReal (Real.pi / (2 * √a)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  calc ∫⁻ x in Ioo (-τ) τ, h x
      ≤ ∫⁻ x in Ioo (-τ) τ, ENNReal.ofReal (Real.pi / (2 * √(c * |x|))) :=
        lintegral_mono_ae ((ae_restrict_of_ae ae_ne_zero).mono hinner)
    _ ≤ ENNReal.ofReal J := lint_x_pi hK hS hJ0 hJ

/-- Both points inside. -/
theorem near_in {K : Mom 2} (hK : 0 < ‖K‖) {X Y J : ℝ} (hX : 0 < X) (hY : 0 < Y) (hJ0 : 0 ≤ J)
    (hJ : 20 * (X + Y) ≤ J ^ 2 * ‖K‖ ^ 2) :
    ∫⁻ p in cellS K (1 - X) 1 (1 - Y) 1, ENNReal.ofReal (recip (‖p‖ ^ 2) (‖p + K‖ ^ 2)) ≤ ENNReal.ofReal J := by
  rw [lint_cart_cell]
  set c : ℝ := ‖K‖
  set S : ℝ := X + Y
  set τ : ℝ := S / (2 * c)
  have hS : 0 < S := add_pos hX hY
  have hτ : 0 < τ := by positivity
  let cell := Ico (1 - X) 1 ×ˢ Ico (1 - Y) 1
  let h : ℝ → ℝ≥0∞ := fun x =>
    ∫⁻ y : ℝ, cell.indicator (fun z => ENNReal.ofReal (recip z.1 z.2))
      ((x - c / 2) ^ 2 + y ^ 2, (x + c / 2) ^ 2 + y ^ 2)
  change ∫⁻ x : ℝ, h x ≤ ENNReal.ofReal J
  have hzero : ∀ x, x ∉ Ioo (-τ) τ → h x = 0 := by
    intro x hx
    have hpt : ∀ y : ℝ,
        cell.indicator (fun z => ENNReal.ofReal (recip z.1 z.2))
          ((x - c / 2) ^ 2 + y ^ 2, (x + c / 2) ^ 2 + y ^ 2) = 0 := by
      intro y
      have hnot : ((x - c / 2) ^ 2 + y ^ 2, (x + c / 2) ^ 2 + y ^ 2) ∉ cell := by
        intro hm
        have hdiff : ((x + c / 2) ^ 2 + y ^ 2) - ((x - c / 2) ^ 2 + y ^ 2) = 2 * c * x := by ring
        have h1 : -S < 2 * c * x := by linarith [hm.1.2, hm.2.1]
        have h2 : 2 * c * x < S := by linarith [hm.1.1, hm.2.2]
        have hx1 : -τ < x := by
          rw [show -τ = (-S) / (2 * c) by simp only [τ]; ring, div_lt_iff₀ (by positivity)]
          linarith [show x * (2 * c) = 2 * c * x by ring]
        have hx2 : x < τ := by
          rw [lt_div_iff₀ (by positivity)]
          linarith [show x * (2 * c) = 2 * c * x by ring]
        exact hx ⟨hx1, hx2⟩
      simp [hnot]
    simp only [h, hpt, lintegral_zero]
  have hrestrict : ∫⁻ x : ℝ, h x = ∫⁻ x in Ioo (-τ) τ, h x := by
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; ext x
    by_cases hx : x ∈ Ioo (-τ) τ
    · simp [hx]
    · simp [hx, hzero x hx]
  rw [hrestrict]
  have hinner : ∀ x : ℝ, x ≠ 0 → h x ≤ ENNReal.ofReal (Real.pi / (2 * √(c * |x|))) := by
    intro x hx0
    set a : ℝ := c * |x|
    have ha : 0 < a := mul_pos hK (abs_pos.mpr hx0)
    by_cases hr : 0 < 1 - (|x| + c / 2) ^ 2
    · set y₁ : ℝ := √(1 - (|x| + c / 2) ^ 2)
      have hy1_pos : 0 < y₁ := Real.sqrt_pos.mpr hr
      have hy1_sq : y₁ ^ 2 = 1 - (|x| + c / 2) ^ 2 := Real.sq_sqrt (le_of_lt hr)
      have hle : ∀ y : ℝ,
          cell.indicator (fun z => ENNReal.ofReal (recip z.1 z.2))
            ((x - c / 2) ^ 2 + y ^ 2, (x + c / 2) ^ 2 + y ^ 2) ≤
          (Ioo (-y₁) y₁).indicator (fun y => ENNReal.ofReal (1 / (2 * ((y₁ - |y|) ^ 2 + a)))) y := by
        intro y
        by_cases hm : ((x - c / 2) ^ 2 + y ^ 2, (x + c / 2) ^ 2 + y ^ 2) ∈ cell
        · set A := (x - c / 2) ^ 2 + y ^ 2
          set B := (x + c / 2) ^ 2 + y ^ 2
          have hmax : max A B = (|x| + c / 2) ^ 2 + y ^ 2 := by
            rcases le_total 0 x with hx | hx
            · rw [abs_of_nonneg hx, max_eq_right]
              simp only [A, B]; nlinarith
            · rw [abs_of_nonpos hx, max_eq_left]
              · simp only [A]; ring
              · simp only [A, B]; nlinarith
          have hmax1 : max A B < 1 := max_lt hm.1.2 hm.2.2
          have hsum : |A - 1| + |B - 1| = 2 * (1 - max A B) + 2 * a := by
            rw [abs_of_neg (by linarith [hm.1.2]), abs_of_neg (by linarith [hm.2.2]), hmax]
            rcases le_total 0 x with hx | hx
            · rw [abs_of_nonneg hx]; simp only [A, B, a, abs_of_nonneg hx]; ring
            · rw [abs_of_nonpos hx]; simp only [A, B, a, abs_of_nonpos hx]; ring
          have hy_sq : y ^ 2 < y₁ ^ 2 := by linarith [hmax, hmax1, hy1_sq]
          have hy_abs : |y| < y₁ := by
            have : |y| ^ 2 < y₁ ^ 2 := by rwa [sq_abs]
            by_contra hge; push_neg at hge; nlinarith [abs_nonneg y, hy1_pos]
          have hyE : y ∈ Ioo (-y₁) y₁ := abs_lt.mp hy_abs
          have hdiff_sq : (y₁ - |y|) ^ 2 ≤ 1 - max A B := by
            have h2 : |y| ^ 2 = y ^ 2 := sq_abs y
            nlinarith [hmax, hy1_sq, abs_nonneg y, hy_abs]
          have hrec : recip A B ≤ 1 / (2 * ((y₁ - |y|) ^ 2 + a)) := by
            unfold recip
            rw [hsum]
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          simp only [hm, hyE, indicator_of_mem]
          exact ENNReal.ofReal_le_ofReal hrec
        · simp [hm]
      have hsub : Ioo (-y₁) y₁ ⊆ Ioo (-y₁) 0 ∪ Ioo 0 y₁ ∪ {(0 : ℝ)} := by
        intro y hy
        rcases lt_trichotomy y 0 with h | rfl | h
        · exact Or.inl (Or.inl ⟨hy.1, h⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨h, hy.2⟩)
      calc h x
          ≤ ∫⁻ y : ℝ, (Ioo (-y₁) y₁).indicator (fun y => ENNReal.ofReal (1 / (2 * ((y₁ - |y|) ^ 2 + a)))) y :=
            lintegral_mono hle
        _ = ∫⁻ y in Ioo (-y₁) y₁, ENNReal.ofReal (1 / (2 * ((y₁ - |y|) ^ 2 + a))) :=
            lintegral_indicator measurableSet_Ioo _
        _ ≤ ∫⁻ y in Ioo (-y₁) 0 ∪ Ioo 0 y₁ ∪ {(0 : ℝ)}, ENNReal.ofReal (1 / (2 * ((y₁ - |y|) ^ 2 + a))) :=
            lintegral_mono_set hsub
        _ ≤ (∫⁻ y in Ioo (-y₁) 0 ∪ Ioo 0 y₁, ENNReal.ofReal (1 / (2 * ((y₁ - |y|) ^ 2 + a)))) +
            (∫⁻ y in {(0 : ℝ)}, ENNReal.ofReal (1 / (2 * ((y₁ - |y|) ^ 2 + a)))) :=
            lintegral_union_le _ _ _
        _ ≤ (∫⁻ y in Ioo (-y₁) 0, ENNReal.ofReal (1 / (2 * ((y₁ - |y|) ^ 2 + a)))) +
            (∫⁻ y in Ioo 0 y₁, ENNReal.ofReal (1 / (2 * ((y₁ - |y|) ^ 2 + a)))) + 0 := by
            rw [Measure.restrict_eq_zero.mpr (measure_singleton (0 : ℝ)), lintegral_zero_measure]
            gcongr
            exact lintegral_union_le _ _ _
        _ = (∫⁻ u in Ioo 0 y₁, ENNReal.ofReal (1 / (2 * (u ^ 2 + a)))) +
            (∫⁻ u in Ioo 0 y₁, ENNReal.ofReal (1 / (2 * (u ^ 2 + a)))) := by
            rw [add_zero]
            congr 1
            · conv_lhs => rw [show (0 : ℝ) = -y₁ + y₁ by ring]
              rw [lint_Ioo_shift (-y₁) y₁]
              exact setLIntegral_congr_fun measurableSet_Ioo fun u hu => by
                rw [abs_of_neg (by linarith [hu.2]), show y₁ - -(-y₁ + u) = u by ring]
            · conv_lhs => rw [show (0 : ℝ) = y₁ - y₁ by ring]
              rw [lint_Ioo_sub y₁ y₁]
              exact setLIntegral_congr_fun measurableSet_Ioo fun u hu => by
                rw [abs_of_pos (by linarith [hu.2]), show y₁ - (y₁ - u) = u by ring]
        _ ≤ (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (1 / (2 * (u ^ 2 + a)))) +
            (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (1 / (2 * (u ^ 2 + a)))) :=
            add_le_add (lintegral_mono_set Ioo_subset_Ioi_self) (lintegral_mono_set Ioo_subset_Ioi_self)
        _ ≤ ENNReal.ofReal (Real.pi / (4 * √a)) + ENNReal.ofReal (Real.pi / (4 * √a)) :=
            add_le_add (lint_inv_quad ha) (lint_inv_quad ha)
        _ = ENNReal.ofReal (Real.pi / (2 * √a)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    · have hr' : 1 - (|x| + c / 2) ^ 2 ≤ 0 := not_lt.mp hr
      have hpt : ∀ y : ℝ,
          cell.indicator (fun z => ENNReal.ofReal (recip z.1 z.2))
            ((x - c / 2) ^ 2 + y ^ 2, (x + c / 2) ^ 2 + y ^ 2) = 0 := by
        intro y
        have hnot : ((x - c / 2) ^ 2 + y ^ 2, (x + c / 2) ^ 2 + y ^ 2) ∉ cell := by
          intro hm
          rcases le_total 0 x with hx | hx
          · rw [abs_of_nonneg hx] at hr'
            linarith [hm.2.2, sq_nonneg y, hr']
          · rw [abs_of_nonpos hx] at hr'
            have hsq : (-x + c / 2) ^ 2 = (x - c / 2) ^ 2 := by ring
            linarith [hm.1.2, sq_nonneg y, hr', hsq]
        simp [hnot]
      simp only [h, hpt, lintegral_zero, zero_le]
  calc ∫⁻ x in Ioo (-τ) τ, h x
      ≤ ∫⁻ x in Ioo (-τ) τ, ENNReal.ofReal (Real.pi / (2 * √(c * |x|))) :=
        lintegral_mono_ae ((ae_restrict_of_ae ae_ne_zero).mono hinner)
    _ ≤ ENNReal.ofReal J := lint_x_pi hK hS hJ0 hJ

/-- A cell in the interior of the domain with the corner `A = B = 1`. -/
theorem near_weight {K : Mom 2} (hK : 0 < ‖K‖) {a₀ a₁ b₀ b₁ k₁ k₂ l J : ℝ} (h : CellW a₀ a₁ b₀ b₁ k₁ k₂ l (‖K‖ ^ 2))
    (hW : PosW a₀ a₁ b₀ b₁ k₁ k₂) (ha : a₀ = 1 ∨ a₁ = 1) (hb : b₀ = 1 ∨ b₁ = 1) (hJ0 : 0 ≤ J)
    (hJ : ∀ a ∈ ({a₀, a₁} : Set ℝ), ∀ b ∈ ({b₀, b₁} : Set ℝ), ∀ k ∈ ({k₁, k₂} : Set ℝ),
      (a₁ - a₀ + (b₁ - b₀)) ^ 2 ≤ J ^ 2 * w2 a b k) :
    ∫⁻ p in cellS K a₀ a₁ b₀ b₁, ENNReal.ofReal (recip (‖p‖ ^ 2) (‖p + K‖ ^ 2)) ≤ ENNReal.ofReal J := by
  set X : ℝ := a₁ - a₀
  set Y : ℝ := b₁ - b₀
  set S : ℝ := X + Y
  have hX : 0 < X := sub_pos.mpr h.ha
  have hY : 0 < Y := sub_pos.mpr h.hb
  have hS : 0 < S := add_pos hX hY
  have hJpos : 0 < J := by
    by_contra hle
    push_neg at hle
    have hJeq : J = 0 := le_antisymm hle hJ0
    have h00 := hJ a₀ (by simp) b₀ (by simp) k₁ (by simp)
    rw [hJeq] at h00
    have hSpos : 0 < S ^ 2 := sq_pos_of_pos hS
    nlinarith [h00, hSpos]
  set c : ℝ := S ^ 2 / J ^ 2
  have hcorner : ∀ a ∈ ({a₀, a₁} : Set ℝ), ∀ b ∈ ({b₀, b₁} : Set ℝ),
      c ≤ (1 - l) * w2 a b k₁ + l * w2 a b k₂ := by
    intro a ha' b hb'
    have h1 : c ≤ w2 a b k₁ := by
      simp only [c]
      rw [div_le_iff₀ (sq_pos_of_pos hJpos), mul_comm]
      exact hJ a ha' b hb' k₁ (by simp)
    have h2 : c ≤ w2 a b k₂ := by
      simp only [c]
      rw [div_le_iff₀ (sq_pos_of_pos hJpos), mul_comm]
      exact hJ a ha' b hb' k₂ (by simp)
    nlinarith [h.l0, h.l1]
  have hw_inv : ∀ {A B : ℝ}, A ∈ Icc a₀ a₁ → B ∈ Icc b₀ b₁ →
      1 / √(w2 A B (‖K‖ ^ 2)) ≤ J / S := by
    intro A B hA hB
    obtain ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩, _, _⟩ := h.coord hA hB
    have hbl_c : bl c c c c ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀)) = c := by
      unfold bl; ring
    have hc_le : c ≤ w2 A B (‖K‖ ^ 2) := by
      calc c = bl c c c c ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀)) := hbl_c.symm
        _ ≤ bl ((1 - l) * w2 a₀ b₀ k₁ + l * w2 a₀ b₀ k₂) ((1 - l) * w2 a₀ b₁ k₁ + l * w2 a₀ b₁ k₂)
              ((1 - l) * w2 a₁ b₀ k₁ + l * w2 a₁ b₀ k₂) ((1 - l) * w2 a₁ b₁ k₁ + l * w2 a₁ b₁ k₂)
              ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀)) :=
            bl_mono (hcorner a₀ (by simp) b₀ (by simp)) (hcorner a₀ (by simp) b₁ (by simp))
              (hcorner a₁ (by simp) b₀ (by simp)) (hcorner a₁ (by simp) b₁ (by simp)) hs0 hs1 ht0 ht1
        _ ≤ w2 A B (‖K‖ ^ 2) := w2_ge h hA hB
    have hsqrt : S / J ≤ √(w2 A B (‖K‖ ^ 2)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ S / J), div_pow]
      exact Real.sqrt_le_sqrt hc_le
    calc 1 / √(w2 A B (‖K‖ ^ 2))
        ≤ 1 / (S / J) := one_div_le_one_div_of_le (by positivity) hsqrt
      _ = J / S := one_div_div S J
  have hF : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (recip z.1 z.2) :=
    ENNReal.measurable_ofReal.comp measurable_recip
  rw [lint_cell hK h.ha0 (fun A hA B hB => w2_pos h hW hA hB) hF]
  have hstep :
      ∫⁻ A in Ioo a₀ a₁, ∫⁻ B in Ico b₀ b₁,
        ENNReal.ofReal (recip A B) * ENNReal.ofReal (1 / √(w2 A B (‖K‖ ^ 2)))
      ≤ ∫⁻ A in Ioo a₀ a₁, ∫⁻ B in Ico b₀ b₁,
        ENNReal.ofReal (recip A B) * ENNReal.ofReal (J / S) := by
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun A hA => ?_)
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ico).mono fun B hB => ?_)
    have hle := ENNReal.ofReal_le_ofReal (hw_inv (Ioo_subset_Icc_self hA) (Ico_subset_Icc_self hB))
    gcongr
  have hpull_inner : ∀ A : ℝ,
      ∫⁻ B in Ico b₀ b₁, ENNReal.ofReal (recip A B) * ENNReal.ofReal (J / S) =
      (∫⁻ B in Ico b₀ b₁, ENNReal.ofReal (recip A B)) * ENNReal.ofReal (J / S) := fun A =>
    lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (measurable_recip_right A))
  have hmeas_outer : Measurable fun A : ℝ => ∫⁻ B in Ico b₀ b₁, ENNReal.ofReal (recip A B) :=
    hF.lintegral_prod_right'
  have hcorner_int : ∫⁻ A in Ioo a₀ a₁, ∫⁻ B in Ico b₀ b₁, ENNReal.ofReal (recip A B) ≤ ENNReal.ofReal S := by
    have hIco : (volume : Measure ℝ).restrict (Ico b₀ b₁) = volume.restrict (Ioo b₀ b₁) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ico.symm
    simp_rw [hIco]
    have hB : ∀ A : ℝ,
        ∫⁻ B in Ioo b₀ b₁, ENNReal.ofReal (recip A B) =
        ∫⁻ t in Ioo 0 Y, ENNReal.ofReal (1 / (|A - 1| + t)) := fun A =>
      lint_Ioo_abs b₀ b₁ hb (fun t => ENNReal.ofReal (1 / (|A - 1| + t)))
    simp_rw [hB]
    rw [lint_Ioo_abs a₀ a₁ ha (fun s => ∫⁻ t in Ioo 0 Y, ENNReal.ofReal (1 / (s + t)))]
    exact corner_integral hX hY
  calc ∫⁻ A in Ioo a₀ a₁, ∫⁻ B in Ico b₀ b₁,
        ENNReal.ofReal (recip A B) * ENNReal.ofReal (1 / √(w2 A B (‖K‖ ^ 2)))
      ≤ ∫⁻ A in Ioo a₀ a₁, ∫⁻ B in Ico b₀ b₁,
        ENNReal.ofReal (recip A B) * ENNReal.ofReal (J / S) := hstep
    _ = ∫⁻ A in Ioo a₀ a₁, (∫⁻ B in Ico b₀ b₁, ENNReal.ofReal (recip A B)) * ENNReal.ofReal (J / S) := by
        simp_rw [hpull_inner]
    _ = (∫⁻ A in Ioo a₀ a₁, ∫⁻ B in Ico b₀ b₁, ENNReal.ofReal (recip A B)) * ENNReal.ofReal (J / S) :=
        lintegral_mul_const _ hmeas_outer
    _ ≤ ENNReal.ofReal S * ENNReal.ofReal (J / S) := by gcongr
    _ = ENNReal.ofReal (S * (J / S)) := (ENNReal.ofReal_mul (le_of_lt hS)).symm
    _ = ENNReal.ofReal J := by rw [mul_div_cancel₀ J (ne_of_gt hS)]

/-! ### Algebraic bound for `phi_near` -/

private lemma wF_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ wF A :=
  mul_nonneg hA (sq_nonneg _)

private lemma wF_le {A : ℝ} : wF A ≤ 4 * |A - 1| ^ 2 := by
  by_cases hA : 1 ≤ A
  · have hApos : 0 < A := by linarith
    have hhh : hh A = (A - 1) * (A + 1) / A ^ 2 := by
      simp only [hh, hA, ↓reduceIte]
      field_simp
      ring
    have hwF : wF A = (A - 1) ^ 2 * ((A + 1) ^ 2 / A ^ 3) := by
      rw [wF, hhh]
      field_simp
    have hfrac : (A + 1) ^ 2 / A ^ 3 ≤ 4 := by
      rw [div_le_iff₀ (pow_pos hApos 3)]
      have h1 : 0 ≤ (A - 1) * (4 * A ^ 2 + 3 * A + 1) :=
        mul_nonneg (by linarith) (by positivity)
      linarith [show 4 * A ^ 3 - (A + 1) ^ 2 = (A - 1) * (4 * A ^ 2 + 3 * A + 1) by ring]
    rw [hwF, sq_abs]
    calc (A - 1) ^ 2 * ((A + 1) ^ 2 / A ^ 3)
        ≤ (A - 1) ^ 2 * 4 := mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)
      _ = 4 * (A - 1) ^ 2 := by ring
  · rw [wF_of_lt (not_le.mp hA)]
    positivity

private lemma nn_bounds {A B k : ℝ} (hw : 0 ≤ w2 A B k) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) :
    0 ≤ nn A B k ∧ nn A B k ≤ 2 * (wF A + wF B) := by
  have hwFA : 0 ≤ wF A := wF_nonneg hA0
  have hwFB : 0 ≤ wF B := wF_nonneg hB0
  have h1 : (A + B - k) ^ 2 ≤ 4 * A * B := by
    have := hw; unfold w2 at this; linarith
  have h2 : (hh A * hh B * (A + B - k)) ^ 2 ≤ 4 * wF A * wF B := by
    calc (hh A * hh B * (A + B - k)) ^ 2
        = (hh A * hh B) ^ 2 * (A + B - k) ^ 2 := by ring
      _ ≤ (hh A * hh B) ^ 2 * (4 * A * B) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = 4 * wF A * wF B := by simp only [wF]; ring
  have h3 : (hh A * hh B * (A + B - k)) ^ 2 ≤ (wF A + wF B) ^ 2 := by
    linarith [h2, show (wF A + wF B) ^ 2 - 4 * wF A * wF B = (wF A - wF B) ^ 2 by ring,
      sq_nonneg (wF A - wF B)]
  have hs0 : 0 ≤ wF A + wF B := add_nonneg hwFA hwFB
  have hlo : -(wF A + wF B) ≤ hh A * hh B * (A + B - k) := by
    by_contra h; push_neg at h
    have hlt : hh A * hh B * (A + B - k) - (wF A + wF B) < 0 := by linarith
    nlinarith
  have hhi : hh A * hh B * (A + B - k) ≤ wF A + wF B := by
    by_contra h; push_neg at h
    have hgt : 0 < hh A * hh B * (A + B - k) + (wF A + wF B) := by linarith
    nlinarith
  unfold nn
  exact ⟨by linarith, by linarith⟩

/-- The bound of the pair term next to `A = B = 1`. -/
theorem phi_near {A B X Y k : ℝ} (hw : 0 ≤ w2 A B k) (hk : 0 ≤ k) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : |A - 1| ≤ X) (hB : |B - 1| ≤ Y)
    (hq : 12 * theta1 * (X + Y) < 2) {V : ℝ}
    (hV : theta1 * k + 8 * theta1 * (X + Y) ^ 2 + (if A < 1 ∧ 1 ≤ B then 4 * X else 0) ≤ V) (hAB : 1 ≤ A → 1 ≤ B) :
    phi theta1 A B k ≤ V ^ 2 / (8 * (2 - 12 * theta1 * (X + Y))) * recip A B := by
  have hth : 0 ≤ theta1 := by norm_num [theta1]
  have hX0 : 0 ≤ X := le_trans (abs_nonneg _) hA
  have hY0 : 0 ≤ Y := le_trans (abs_nonneg _) hB
  set st : ℝ := |A - 1| + |B - 1| with hst_def
  set S : ℝ := X + Y with hS_def
  have hS0 : 0 ≤ S := add_nonneg hX0 hY0
  have hst0 : 0 ≤ st := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hstS : st ≤ S := add_le_add hA hB
  have hnn : 0 ≤ nn A B k ∧ nn A B k ≤ 2 * (wF A + wF B) := nn_bounds hw hA0 hB0
  have hwF_sum : wF A + wF B ≤ 4 * st ^ 2 := by
    have h1 : wF A ≤ 4 * |A - 1| ^ 2 := wF_le
    have h2 : wF B ≤ 4 * |B - 1| ^ 2 := wF_le
    have hcross : 0 ≤ |A - 1| * |B - 1| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hsq : st ^ 2 = |A - 1| ^ 2 + 2 * (|A - 1| * |B - 1|) + |B - 1| ^ 2 := by
      rw [hst_def]; ring
    linarith
  have hnn_sum : nn A B k + wF A + wF B ≤ 12 * S * st := by
    have hst2 : st ^ 2 ≤ S * st := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hstS hst0
    have h12 : 12 * st ^ 2 ≤ 12 * S * st := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hst2 (by norm_num)
    linarith [hnn.2, hwF_sum, h12]
  have hdd_ge : (2 - 12 * theta1 * S) * st ≤ dd theta1 A B k := by
    unfold dd
    have hmul : theta1 * (nn A B k + wF A + wF B) ≤ theta1 * (12 * S * st) :=
      mul_le_mul_of_nonneg_left hnn_sum hth
    rw [← hst_def]
    linarith
  have hnn_le_S : nn A B k ≤ 8 * S ^ 2 := by
    have hst2 : st ^ 2 ≤ S ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hstS hstS hst0 hS0
    linarith [hnn.2, hwF_sum, hst2]
  have htnn_le : theta1 * nn A B k ≤ 8 * theta1 * S ^ 2 := by
    calc theta1 * nn A B k ≤ theta1 * (8 * S ^ 2) := mul_le_mul_of_nonneg_left hnn_le_S hth
      _ = 8 * theta1 * S ^ 2 := by ring
  have htnn0 : 0 ≤ theta1 * nn A B k := mul_nonneg hth hnn.1
  have htk0 : 0 ≤ theta1 * k := mul_nonneg hth hk
  have hS2 : 0 ≤ 8 * theta1 * S ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hth) (sq_nonneg S)
  have htt_abs : -V ≤ tt theta1 A B k ∧ tt theta1 A B k ≤ V := by
    by_cases h1 : A < 1 ∧ B < 1
    · have h12 : ¬(A < 1 ∧ 1 ≤ B) := fun h => not_lt.mpr h.2 h1.2
      rw [tt, if_pos h1]
      rw [if_neg h12, add_zero] at hV
      exact ⟨by linarith, by linarith⟩
    · rw [tt, if_neg h1]
      by_cases hA1 : A < 1
      · have hB1 : 1 ≤ B := not_lt.mp fun hB1 => h1 ⟨hA1, hB1⟩
        have hA1B : A < 1 ∧ 1 ≤ B := ⟨hA1, hB1⟩
        rw [if_pos hA1B] at hV
        have hfF : fF A B = 1 - A := by
          unfold fF
          rw [max_eq_right (by linarith), max_eq_left (by linarith), add_zero]
        have h1A : 1 - A ≤ X := by
          have : |A - 1| = 1 - A := by rw [abs_of_neg (by linarith)]; ring
          linarith
        rw [hfF]
        exact ⟨by linarith, by linarith⟩
      · have hA1' : 1 ≤ A := not_lt.mp hA1
        have hB1' : 1 ≤ B := hAB hA1'
        have hA1B : ¬(A < 1 ∧ 1 ≤ B) := fun h => hA1 h.1
        rw [if_neg hA1B, add_zero] at hV
        have hfF : fF A B = 0 := by
          unfold fF
          rw [max_eq_left (by linarith), max_eq_left (by linarith), add_zero]
        rw [hfF]
        exact ⟨by linarith, by linarith⟩
  have htt_sq : tt theta1 A B k ^ 2 ≤ V ^ 2 := by
    have h1 : 0 ≤ (V - tt theta1 A B k) * (V + tt theta1 A B k) :=
      mul_nonneg (by linarith [htt_abs.2]) (by linarith [htt_abs.1])
    linarith [show V ^ 2 - tt theta1 A B k ^ 2 = (V - tt theta1 A B k) * (V + tt theta1 A B k) by ring]
  by_cases hst_eq : st = 0
  · have hAeq : A = 1 :=
      sub_eq_zero.mp (abs_eq_zero.mp (by linarith [hst_def, hst_eq, abs_nonneg (A - 1), abs_nonneg (B - 1)]))
    have hBeq : B = 1 :=
      sub_eq_zero.mp (abs_eq_zero.mp (by linarith [hst_def, hst_eq, abs_nonneg (A - 1), abs_nonneg (B - 1)]))
    subst hAeq; subst hBeq
    simp [phi, dd, nn, wF, hh, recip]
  · have hst_pos : 0 < st := lt_of_le_of_ne hst0 (Ne.symm hst_eq)
    set q : ℝ := 2 - 12 * theta1 * S with hq_def
    have hq0 : 0 < q := by linarith [hq_def, hq]
    have hqst : 0 < 8 * q * st := by positivity
    have hdd_pos : 0 < 8 * dd theta1 A B k :=
      mul_pos (by norm_num) (lt_of_lt_of_le (mul_pos hq0 hst_pos) hdd_ge)
    have h8 : 8 * q * st ≤ 8 * dd theta1 A B k := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hdd_ge (by norm_num)
    have htarget : V ^ 2 / (8 * q) * recip A B = V ^ 2 / (8 * q * st) := by
      rw [recip, ← hst_def, mul_one_div, div_div]
    rw [phi, htarget, div_le_iff₀ hdd_pos, div_mul_eq_mul_div, le_div_iff₀ hqst]
    calc tt theta1 A B k ^ 2 * (8 * q * st)
        ≤ V ^ 2 * (8 * q * st) := mul_le_mul_of_nonneg_right htt_sq (le_of_lt hqst)
      _ ≤ V ^ 2 * (8 * dd theta1 A B k) :=
          mul_le_mul_of_nonneg_left h8 (sq_nonneg V)

end HubbardFerro.Cert2D
