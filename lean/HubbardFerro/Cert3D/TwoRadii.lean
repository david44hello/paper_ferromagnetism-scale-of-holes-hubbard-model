-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert3D.Radial

/-! # Integrals over the momentum in terms of the two squared radii -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert3D
open HubbardTexture

open MeasureTheory Set
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false

/-- A rotation that takes `K` to the first axis. -/
theorem exists_rotation (K : Mom 3) :
    ∃ L : Mom 3 ≃ₗᵢ[ℝ] Mom 3, L K = EuclideanSpace.single 0 ‖K‖ := by
  by_cases h : K = EuclideanSpace.single 0 ‖K‖
  · exact ⟨LinearIsometryEquiv.refl ℝ (Mom 3), h⟩
  · refine ⟨Submodule.reflection (ℝ ∙ (K - EuclideanSpace.single 0 ‖K‖))ᗮ, ?_⟩
    apply Submodule.reflection_sub <;> simp_all

private lemma lintegral_square (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ t in Ioi (0 : ℝ), h t) =
      ENNReal.ofReal (2 : ℝ) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * h (r ^ 2) := by
  have himage : (fun r : ℝ => r ^ 2) '' Ioi 0 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      change 0 < r at hr
      change 0 < r ^ 2
      positivity
    · intro ht
      change 0 < t at ht
      exact ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩
  have hd : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * r) (Ioi 0) r := by
    intro r hr
    convert
      (((hasDerivAt_id r).pow 2).hasDerivWithinAt (s := Ioi (0 : ℝ))) using 1 <;>
      first | rfl | (funext x; rfl) | norm_num
  have hinj : InjOn (fun r : ℝ => r ^ 2) (Ioi 0) := by
    intro x hx y hy hxy
    change 0 < x at hx
    change 0 < y at hy
    have hm : (x - y) * (x + y) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hm with hm | hm <;> linarith
  have hchange :=
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj h
  calc
    (∫⁻ t in Ioi (0 : ℝ), h t) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |2 * r| * h (r ^ 2) := by
      simpa only [himage] using hchange
    _ = ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (2 : ℝ) * (ENNReal.ofReal r * h (r ^ 2)) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change 0 < r at hr
      dsimp only
      rw [abs_of_pos (mul_pos (by norm_num) hr),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
    _ = ENNReal.ofReal (2 : ℝ) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * h (r ^ 2) := by
      rw [lintegral_const_mul] <;> fun_prop

private lemma lintegral_plane_aux (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ w : ℝ × ℝ, h (w.1 ^ 2 + w.2 ^ 2) =
      ENNReal.ofReal Real.pi * ∫⁻ t in Ioi 0, h t := by
  have hangle :
      (volume : Measure ℝ) (Ioo (-Real.pi) Real.pi) =
        ENNReal.ofReal (2 * Real.pi) := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  calc
    (∫⁻ w : ℝ × ℝ, h (w.1 ^ 2 + w.2 ^ 2)) =
        ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 *
            h ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) := by
      simpa only [smul_eq_mul] using
        (lintegral_comp_polarCoord_symm
          (fun w : ℝ × ℝ => h (w.1 ^ 2 + w.2 ^ 2))).symm
    _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * h (p.1 ^ 2) := by
      apply setLIntegral_congr_fun (isOpen_Ioi.prod isOpen_Ioo).measurableSet
      rintro ⟨r, φ⟩ hp
      change ENNReal.ofReal r *
          h ((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2) =
        ENNReal.ofReal r * h (r ^ 2)
      have he : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
        calc
          (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 =
              r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [he]
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * h (r ^ 2) := by
      rw [Measure.volume_eq_prod]
      have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * h (p.1 ^ 2)) := by
        fun_prop
      exact setLIntegral_prod _ hm.aemeasurable
    _ = ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal r * h (r ^ 2)) := by
      apply lintegral_congr
      intro r
      simp only [lintegral_const, Measure.restrict_apply_univ, hangle, mul_comm]
    _ = ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * h (r ^ 2) := by
      rw [lintegral_const_mul] <;> fun_prop
    _ = ENNReal.ofReal Real.pi *
        (ENNReal.ofReal (2 : ℝ) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * h (r ^ 2)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le]
      rw [mul_comm Real.pi (2 : ℝ)]
    _ = ENNReal.ofReal Real.pi * ∫⁻ t in Ioi 0, h t := by
      rw [← lintegral_square h hh]

/-- In the plane `∫ h(x² + y²) = π ∫_0^∞ h(t) dt`. -/
theorem lintegral_plane (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ w : ℝ × ℝ, h (w.1 ^ 2 + w.2 ^ 2) = ENNReal.ofReal Real.pi * ∫⁻ t in Ioi 0, h t := by
  exact lintegral_plane_aux h hh

/-- Cylindrical coordinates around the first axis. -/
theorem lintegral_cylinder (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ p : Mom 3, g (p 0, p 1 ^ 2 + p 2 ^ 2)
      = ENNReal.ofReal Real.pi * ∫⁻ z : ℝ, ∫⁻ t in Ioi 0, g (z, t) := by
  have hcoord : MeasurePreserving
      (fun p : Mom 3 => (fun i : Fin 3 => p i)) volume volume := by
    exact EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hsplit : MeasurePreserving
      (fun p : Fin 3 → ℝ => (p 0, fun i : Fin 2 => p i.succ)) volume volume := by
    convert (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) using 1 <;>
      ext p <;> simp [Fin.tail]
  have htwo : MeasurePreserving
      (fun p : Fin 2 → ℝ => (p 0, p 1)) volume volume := by
    exact volume_preserving_finTwoArrow ℝ
  let F : (Fin 3 → ℝ) → ℝ≥0∞ :=
    fun p => g (p 0, p 1 ^ 2 + p 2 ^ 2)
  have hF : Measurable F := by
    apply hg.comp
    fun_prop
  let G : ℝ × (Fin 2 → ℝ) → ℝ≥0∞ :=
    fun q => g (q.1, q.2 0 ^ 2 + q.2 1 ^ 2)
  have hG : Measurable G := by
    apply hg.comp
    fun_prop
  calc
    (∫⁻ p : Mom 3, g (p 0, p 1 ^ 2 + p 2 ^ 2)) =
        ∫⁻ p : Fin 3 → ℝ, g (p 0, p 1 ^ 2 + p 2 ^ 2) := by
      change (∫⁻ p : Mom 3, F (fun i => p i)) = ∫⁻ p, F p
      rw [← lintegral_map hF hcoord.measurable, hcoord.map_eq]
    _ = ∫⁻ q : ℝ × (Fin 2 → ℝ), g (q.1, q.2 0 ^ 2 + q.2 1 ^ 2) := by
      change (∫⁻ p : Fin 3 → ℝ, G (p 0, fun i => p i.succ)) = ∫⁻ q, G q
      rw [← lintegral_map hG hsplit.measurable, hsplit.map_eq]
    _ = ∫⁻ z : ℝ, ∫⁻ p : Fin 2 → ℝ, g (z, p 0 ^ 2 + p 1 ^ 2) := by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod _ hG.aemeasurable
    _ = ∫⁻ z : ℝ, ∫⁻ w : ℝ × ℝ, g (z, w.1 ^ 2 + w.2 ^ 2) := by
      apply lintegral_congr
      intro z
      have hz : Measurable (fun w : ℝ × ℝ => g (z, w.1 ^ 2 + w.2 ^ 2)) := by
        apply hg.comp
        fun_prop
      rw [← lintegral_map hz htwo.measurable, htwo.map_eq]
    _ = ∫⁻ z : ℝ, ENNReal.ofReal Real.pi * ∫⁻ t in Ioi 0, g (z, t) := by
      apply lintegral_congr
      intro z
      apply lintegral_plane (fun t : ℝ => g (z, t))
      apply hg.comp
      fun_prop
    _ = ENNReal.ofReal Real.pi * ∫⁻ z : ℝ, ∫⁻ t in Ioi 0, g (z, t) := by
      rw [lintegral_const_mul] <;> measurability

private lemma lintegral_translate_Ioi (H : ℝ → ℝ≥0∞) (a : ℝ) :
    (∫⁻ t in Ioi (0 : ℝ), H (a + t)) = ∫⁻ A in Ioi a, H A := by
  have himage : (fun t : ℝ => a + t) '' Ioi 0 = Ioi a := by
    ext A
    constructor
    · rintro ⟨t, ht, rfl⟩
      change 0 < t at ht
      change a < a + t
      linarith
    · intro hA
      refine ⟨A - a, ?_, ?_⟩
      · change 0 < A - a
        exact sub_pos.mpr hA
      · dsimp
        ring
  have hd : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => a + x) 1 (Ioi 0) t := by
    intro t ht
    convert
      (((hasDerivAt_const t a).add (hasDerivAt_id t)).hasDerivWithinAt
        (s := Ioi (0 : ℝ))) using 1 <;>
      first | rfl | (funext x; rfl) | norm_num
  have hinj : InjOn (fun t : ℝ => a + t) (Ioi 0) := by
    intro x hx y hy hxy
    linarith
  have heq :=
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj H
  simpa only [himage, abs_one, ENNReal.ofReal_one, one_mul] using heq.symm

private lemma mem_dSet_shear (κ : ℝ) (hκ : 0 < κ) (A z : ℝ) :
    (A, A + 2 * κ * z + κ ^ 2) ∈ dSet κ ↔ z ^ 2 < A := by
  have hc : 0 < 4 * κ ^ 2 := by positivity
  change
    (0 < A ∧ (A + 2 * κ * z + κ ^ 2 - A - κ ^ 2) ^ 2 < 4 * κ ^ 2 * A) ↔
      z ^ 2 < A
  rw [show (A + 2 * κ * z + κ ^ 2 - A - κ ^ 2) ^ 2 =
    (4 * κ ^ 2) * z ^ 2 by ring]
  constructor
  · intro h
    by_contra hn
    have hle : A ≤ z ^ 2 := le_of_not_gt hn
    have hp := mul_le_mul_of_nonneg_left hle hc.le
    exact (not_lt_of_ge hp) h.2
  · intro h
    exact ⟨lt_of_le_of_lt (sq_nonneg z) h, mul_lt_mul_of_pos_left h hc⟩

private lemma lintegral_affine (H : ℝ → ℝ≥0∞) (a c : ℝ) (hc : 0 < c) :
    (∫⁻ z : ℝ, H (a + c * z)) =
      ENNReal.ofReal (1 / c) * ∫⁻ B : ℝ, H B := by
  have himage : (fun z : ℝ => a + c * z) '' univ = univ := by
    ext B
    constructor
    · intro hB
      exact mem_univ B
    · intro hB
      refine ⟨(B - a) / c, mem_univ _, ?_⟩
      dsimp only
      field_simp [hc.ne'] <;> ring
  have hd : ∀ z ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun x : ℝ => a + c * x) c univ z := by
    intro z hz
    convert
      (((hasDerivAt_const z a).add
        ((hasDerivAt_const z c).mul (hasDerivAt_id z))).hasDerivWithinAt
          (s := (univ : Set ℝ))) using 1 <;>
      first | rfl | (funext x; rfl) | norm_num
  have hinj : InjOn (fun z : ℝ => a + c * z) univ := by
    intro x hx y hy hxy
    have hm : c * (x - y) = 0 := by
      nlinarith
    have hsub : x - y = 0 := (mul_eq_zero.mp hm).resolve_left hc.ne'
    exact sub_eq_zero.mp hsub
  have hchange :=
    lintegral_image_eq_lintegral_abs_deriv_mul isOpen_univ.measurableSet hd hinj H
  have heq :
      (∫⁻ B : ℝ, H B) =
        ENNReal.ofReal c * ∫⁻ z : ℝ, H (a + c * z) := by
    calc
      (∫⁻ B : ℝ, H B) =
          ∫⁻ z in (univ : Set ℝ), ENNReal.ofReal |c| * H (a + c * z) := by
        simpa only [himage, setLIntegral_univ] using hchange
      _ = ENNReal.ofReal c * ∫⁻ z : ℝ, H (a + c * z) := by
        simp only [setLIntegral_univ, abs_of_pos hc]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hcancel :
      ENNReal.ofReal (1 / c) * ENNReal.ofReal c = (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / c)]
    have hreal : (1 : ℝ) / c * c = 1 := by
      field_simp [hc.ne']
    rw [hreal, ENNReal.ofReal_one]
  calc
    (∫⁻ z : ℝ, H (a + c * z)) =
        (ENNReal.ofReal (1 / c) * ENNReal.ofReal c) *
          ∫⁻ z : ℝ, H (a + c * z) := by
      rw [hcancel, one_mul]
    _ = ENNReal.ofReal (1 / c) * ∫⁻ B : ℝ, H B := by
      rw [mul_assoc, ← heq]

private lemma lintegral_shear_translated
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) (κ : ℝ) (hκ : 0 < κ) :
    (∫⁻ z : ℝ, ∫⁻ A in Ioi (z ^ 2), f (A, A + 2 * κ * z + κ ^ 2)) =
      ENNReal.ofReal (1 / (2 * κ)) * ∫⁻ w in dSet κ, f w := by
  have hd : MeasurableSet (dSet κ) := by
    change MeasurableSet
      ({w : ℝ × ℝ | 0 < w.1} ∩
        {w : ℝ × ℝ | (w.2 - w.1 - κ ^ 2) ^ 2 < 4 * κ ^ 2 * w.1})
    apply MeasurableSet.inter
    · exact (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
    · exact (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  let F : ℝ × ℝ → ℝ≥0∞ := (dSet κ).indicator f
  have hF : Measurable F := hf.indicator hd
  calc
    (∫⁻ z : ℝ, ∫⁻ A in Ioi (z ^ 2), f (A, A + 2 * κ * z + κ ^ 2)) =
        ∫⁻ z : ℝ, ∫⁻ A : ℝ, F (A, A + 2 * κ * z + κ ^ 2) := by
      apply lintegral_congr
      intro z
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro A
      by_cases hA : z ^ 2 < A
      · have hmem : (A, A + 2 * κ * z + κ ^ 2) ∈ dSet κ :=
          (mem_dSet_shear κ hκ A z).mpr hA
        simp [F, hA, hmem]
      · have hmem : (A, A + 2 * κ * z + κ ^ 2) ∉ dSet κ := by
          intro hm
          exact hA ((mem_dSet_shear κ hκ A z).mp hm)
        simp [F, hA, hmem]
    _ = ∫⁻ A : ℝ, ∫⁻ z : ℝ, F (A, A + 2 * κ * z + κ ^ 2) := by
      apply lintegral_lintegral_swap
      have hm : Measurable
          (fun q : ℝ × ℝ => F (q.2, q.2 + 2 * κ * q.1 + κ ^ 2)) := by
        apply hF.comp
        fun_prop
      exact hm.aemeasurable
    _ = ∫⁻ A : ℝ,
        ENNReal.ofReal (1 / (2 * κ)) * ∫⁻ B : ℝ, F (A, B) := by
      apply lintegral_congr
      intro A
      calc
        (∫⁻ z : ℝ, F (A, A + 2 * κ * z + κ ^ 2)) =
            ∫⁻ z : ℝ, F (A, (A + κ ^ 2) + (2 * κ) * z) := by
          apply lintegral_congr
          intro z
          rw [show A + 2 * κ * z + κ ^ 2 = (A + κ ^ 2) + (2 * κ) * z by ring]
        _ = ENNReal.ofReal (1 / (2 * κ)) * ∫⁻ B : ℝ, F (A, B) :=
          lintegral_affine (fun B : ℝ => F (A, B)) (A + κ ^ 2) (2 * κ) (by positivity)
    _ = ENNReal.ofReal (1 / (2 * κ)) * ∫⁻ A : ℝ, ∫⁻ B : ℝ, F (A, B) := by
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (1 / (2 * κ)) * ∫⁻ w in dSet κ, f w := by
      congr 1
      calc
        (∫⁻ A : ℝ, ∫⁻ B : ℝ, F (A, B)) = ∫⁻ w : ℝ × ℝ, F w := by
          rw [Measure.volume_eq_prod]
          exact (lintegral_prod _ hF.aemeasurable).symm
        _ = ∫⁻ w in dSet κ, f w := lintegral_indicator hd f

private lemma lintegral_shear_aux
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) (κ : ℝ) (hκ : 0 < κ) :
    ∫⁻ z : ℝ, ∫⁻ t in Ioi 0, f (z ^ 2 + t, (z + κ) ^ 2 + t)
      = ENNReal.ofReal (1 / (2 * κ)) * ∫⁻ w in dSet κ, f w := by
  calc
    (∫⁻ z : ℝ, ∫⁻ t in Ioi 0, f (z ^ 2 + t, (z + κ) ^ 2 + t)) =
        ∫⁻ z : ℝ, ∫⁻ t in Ioi 0,
          f (z ^ 2 + t, z ^ 2 + t + 2 * κ * z + κ ^ 2) := by
      apply lintegral_congr
      intro z
      apply lintegral_congr
      intro t
      rw [show (z + κ) ^ 2 + t = z ^ 2 + t + 2 * κ * z + κ ^ 2 by ring]
    _ = ∫⁻ z : ℝ, ∫⁻ A in Ioi (z ^ 2), f (A, A + 2 * κ * z + κ ^ 2) := by
      apply lintegral_congr
      intro z
      exact lintegral_translate_Ioi
        (fun A : ℝ => f (A, A + 2 * κ * z + κ ^ 2)) (z ^ 2)
    _ = ENNReal.ofReal (1 / (2 * κ)) * ∫⁻ w in dSet κ, f w :=
      lintegral_shear_translated f hf κ hκ

/-- The change of variables `A = z² + t`, `B = (z + κ)² + t`. -/
theorem lintegral_shear (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) (κ : ℝ) (hκ : 0 < κ) :
    ∫⁻ z : ℝ, ∫⁻ t in Ioi 0, f (z ^ 2 + t, (z + κ) ^ 2 + t)
      = ENNReal.ofReal (1 / (2 * κ)) * ∫⁻ w in dSet κ, f w := by
  exact lintegral_shear_aux f hf κ hκ

private lemma norm_sq_three (p : Mom 3) :
    ‖p‖ ^ 2 = p 0 ^ 2 + (p 1 ^ 2 + p 2 ^ 2) := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]

private lemma norm_sq_add_axis (p : Mom 3) (κ : ℝ) :
    ‖p + EuclideanSpace.single 0 κ‖ ^ 2
      = (p 0 + κ) ^ 2 + (p 1 ^ 2 + p 2 ^ 2) := by
  rw [norm_sq_three]
  simp

private lemma lintegral_comp_linearIsometryEquiv
    (L : Mom 3 ≃ₗᵢ[ℝ] Mom 3) (F : Mom 3 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p : Mom 3, F (L p)) = ∫⁻ p : Mom 3, F p := by
  have hmap : Measure.map L (volume : Measure (Mom 3)) = volume :=
    L.measurePreserving.map_eq
  rw [← lintegral_map hF L.continuous.measurable, hmap]

/-- For a function of `|p|²` and `|p + K|²`, `∫ f dp = π / (2 |K|) ∫∫ f(A, B) dA dB`. -/
theorem two_radii (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) (K : Mom 3) (hK : K ≠ 0) :
    ∫⁻ p : Mom 3, f (‖p‖ ^ 2, ‖p + K‖ ^ 2)
      = ENNReal.ofReal (Real.pi / (2 * ‖K‖)) * ∫⁻ z in dSet ‖K‖, f z := by
  obtain ⟨L, hL⟩ := exists_rotation K
  let g : ℝ × ℝ → ℝ≥0∞ :=
    fun z => f (z.1 ^ 2 + z.2, (z.1 + ‖K‖) ^ 2 + z.2)
  have hg : Measurable g := by
    apply hf.comp
    fun_prop
  have hmeas :
      Measurable (fun p : Mom 3 =>
        f (‖p‖ ^ 2, ‖p + EuclideanSpace.single 0 ‖K‖‖ ^ 2)) := by
    apply hf.comp
    fun_prop
  calc
    (∫⁻ p : Mom 3, f (‖p‖ ^ 2, ‖p + K‖ ^ 2)) =
        ∫⁻ p : Mom 3,
          f (‖L p‖ ^ 2, ‖L p + EuclideanSpace.single 0 ‖K‖‖ ^ 2) := by
      apply lintegral_congr
      intro p
      rw [← hL, ← L.map_add, L.norm_map, L.norm_map]
    _ = ∫⁻ p : Mom 3,
          f (‖p‖ ^ 2, ‖p + EuclideanSpace.single 0 ‖K‖‖ ^ 2) :=
      lintegral_comp_linearIsometryEquiv L _ hmeas
    _ = ∫⁻ p : Mom 3, g (p 0, p 1 ^ 2 + p 2 ^ 2) := by
      apply lintegral_congr
      intro p
      dsimp only [g]
      rw [norm_sq_three, norm_sq_add_axis]
    _ = ENNReal.ofReal Real.pi * ∫⁻ z : ℝ, ∫⁻ t in Ioi 0, g (z, t) :=
      lintegral_cylinder g hg
    _ = ENNReal.ofReal Real.pi *
          (ENNReal.ofReal (1 / (2 * ‖K‖)) * ∫⁻ w in dSet ‖K‖, f w) := by
      exact congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal Real.pi * x)
        (lintegral_shear f hf ‖K‖ (norm_pos_iff.mpr hK))
    _ = ENNReal.ofReal (Real.pi / (2 * ‖K‖)) * ∫⁻ w in dSet ‖K‖, f w := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le] <;>
        simp only [div_eq_mul_inv, one_mul]

end HubbardFerro.Cert3D
