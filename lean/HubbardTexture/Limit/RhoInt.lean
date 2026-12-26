-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Limit.Rho

/-! # The square integral of `ρ`

The Cauchy-Schwarz bound for the pairs with large `K` needs `θ / (1 - θ) ∫ |ρ|² dp ≤ L_{1,3} = ∫ (1 - |p|²)_+ dp`. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open MeasureTheory

private lemma radial_integral (f : ℝ → ℝ) :
    (∫ p : Mom 3, f ‖p‖ ∂momMeasure 3) =
      (1 / (2 * Real.pi ^ 2)) * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r := by
  have hd : Module.finrank ℝ (Mom 3) = 3 := by
    simp [Mom]
  have hball :
      (volume : Measure (Mom 3)).real (Metric.ball 0 1) =
        Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    norm_num [ENNReal.toReal_ofReal
      (by positivity : 0 ≤ Real.pi * 4 / 3)]
  have hr :
      (∫ p : Mom 3, f ‖p‖) =
        (3 : ℝ) * (Real.pi * 4 / 3) *
          (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * f r) := by
    simpa [hd, hball, nsmul_eq_mul, smul_eq_mul, mul_assoc] using
      (integral_fun_norm_addHaar (volume : Measure (Mom 3)) f)
  rw [momMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal
      (by positivity : 0 ≤ ((2 * Real.pi) ^ 3)⁻¹)]
  simp only [smul_eq_mul]
  rw [hr]
  field_simp [ne_of_gt Real.pi_pos] <;> ring

private lemma radial_integrable (f : ℝ → ℝ)
    (hf : IntegrableOn (fun r => r ^ 2 * f r) (Set.Ioi (0 : ℝ))) :
    Integrable (fun p : Mom 3 => f ‖p‖) (momMeasure 3) := by
  have hv :
      Integrable (fun p : Mom 3 => f ‖p‖)
        (volume : Measure (Mom 3)) := by
    apply (integrable_fun_norm_addHaar (volume : Measure (Mom 3))).2
    simpa [Mom, smul_eq_mul] using hf
  unfold momMeasure
  exact hv.smul_measure ENNReal.ofReal_ne_top

private lemma integrable_Ioi_of_zero_tail (f : ℝ → ℝ)
    (hcompact : IntegrableOn f (Set.Ioc (0 : ℝ) 1))
    (hz : ∀ r : ℝ, 1 < r → f r = 0) :
    IntegrableOn f (Set.Ioi (0 : ℝ)) ∧
      (∫ r in Set.Ioi (0 : ℝ), f r) =
        ∫ r in Set.Ioc (0 : ℝ) 1, f r := by
  have hzero :
      Integrable (fun _ : ℝ => (0 : ℝ))
        (volume.restrict (Set.Ioi (1 : ℝ))) := by
    simp
  have htail : IntegrableOn f (Set.Ioi (1 : ℝ)) := by
    apply hzero.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (hz r hr).symm
  have hsets :
      Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := by
    ext r
    constructor
    · intro hr
      rcases hr with hr | hr
      · exact hr.1
      · exact lt_trans (by norm_num : (0 : ℝ) < 1) hr
    · intro hr
      by_cases hr1 : r ≤ 1
      · exact Or.inl ⟨hr, hr1⟩
      · exact Or.inr (lt_of_not_ge hr1)
  have hd : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := by
    apply Set.disjoint_left.mpr
    intro r hr ht
    exact (not_lt_of_ge hr.2) ht
  have htail_zero : (∫ r in Set.Ioi (1 : ℝ), f r) = 0 := by
    calc
      _ = ∫ r in Set.Ioi (1 : ℝ), (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        exact hz r hr
      _ = 0 := by simp
  refine ⟨?_, ?_⟩
  · rw [← hsets]
    exact hcompact.union htail
  · have hu :
        (∫ r in Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1, f r) =
          (∫ r in Set.Ioc (0 : ℝ) 1, f r) +
            ∫ r in Set.Ioi (1 : ℝ), f r := by
      first
      | exact setIntegral_union hd measurableSet_Ioi hcompact htail
      | exact integral_union hd measurableSet_Ioi hcompact htail
      | solve_by_elim [setIntegral_union, measurableSet_Ioc, measurableSet_Ioi]
      | solve_by_elim [integral_union, measurableSet_Ioc, measurableSet_Ioi]
    rw [← hsets, hu, htail_zero, add_zero]

private lemma radial_negPart_data :
    IntegrableOn (fun r : ℝ => r ^ 2 * max 0 (1 - r ^ 2))
        (Set.Ioi (0 : ℝ)) ∧
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * max 0 (1 - r ^ 2)) =
        (2 : ℝ) / 15 := by
  have hc : Continuous (fun r : ℝ => r ^ 2 * max 0 (1 - r ^ 2)) := by
    fun_prop
  have hcompact :
      IntegrableOn (fun r : ℝ => r ^ 2 * max 0 (1 - r ^ 2))
        (Set.Ioc (0 : ℝ) 1) := by
    have hIcc :
        IntegrableOn (fun r : ℝ => r ^ 2 * max 0 (1 - r ^ 2))
          (Set.Icc (0 : ℝ) 1) := by
      first
      | exact hc.integrableOn_Icc
      | exact hc.continuousOn.integrableOn_Icc
      | exact hc.integrableOn_compact isCompact_Icc
      | exact hc.continuousOn.integrableOn_compact isCompact_Icc
    exact hIcc.mono_set (fun r hr => ⟨le_of_lt hr.1, hr.2⟩)
  have htail :
      ∀ r : ℝ, 1 < r → r ^ 2 * max 0 (1 - r ^ 2) = 0 := by
    intro r hr
    have hr2 : 1 ≤ r ^ 2 := by
      nlinarith [sq_nonneg (r - 1)]
    rw [max_eq_left (by linarith : 1 - r ^ 2 ≤ 0), mul_zero]
  have hsplit :=
    integrable_Ioi_of_zero_tail
      (fun r : ℝ => r ^ 2 * max 0 (1 - r ^ 2)) hcompact htail
  refine ⟨hsplit.1, ?_⟩
  calc
    _ = ∫ r in Set.Ioc (0 : ℝ) 1, r ^ 2 * max 0 (1 - r ^ 2) := hsplit.2
    _ = ∫ r in Set.Ioc (0 : ℝ) 1, (r ^ 2 - r ^ 4) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      change r ^ 2 * max 0 (1 - r ^ 2) = r ^ 2 - r ^ 4
      have hpos : 0 ≤ 1 - r ^ 2 := by
        nlinarith [mul_nonneg (le_of_lt hr.1) (sub_nonneg.mpr hr.2)]
      rw [max_eq_right hpos]
      ring
    _ = (2 : ℝ) / 15 := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      calc
        (∫ r in (0 : ℝ)..1, r ^ 2 - r ^ 4) =
            (∫ r in (0 : ℝ)..1, r ^ 2) -
              ∫ r in (0 : ℝ)..1, r ^ 4 :=
          intervalIntegral.integral_sub
            ((continuous_id.pow 2).intervalIntegrable 0 1)
            ((continuous_id.pow 4).intervalIntegrable 0 1)
        _ = (2 : ℝ) / 15 := by
          norm_num [integral_pow]

private lemma negPart_constant :
    (1 / (2 * Real.pi ^ 2)) * ((2 : ℝ) / 15) = L13 := by
  unfold L13
  field_simp [ne_of_gt Real.pi_pos] <;> ring

private def rhoMajorant (r : ℝ) : ℝ :=
  if r ≤ 1 then (Real.sqrt theta0 + 0.195) ^ 2 * r ^ 2
  else theta0 / r ^ 6

private lemma norm_rho_sq_le_majorant (p : Mom 3) :
    ‖rho p‖ ^ 2 ≤ rhoMajorant ‖p‖ := by
  by_cases hp : ‖p‖ ≤ 1
  · rw [rhoMajorant, ite_eq_left hp]
    have h := norm_rho_inside p hp
    have hB : 0 ≤ (Real.sqrt theta0 + 0.195) * ‖p‖ := by
      positivity
    calc
      ‖rho p‖ ^ 2 ≤ ((Real.sqrt theta0 + 0.195) * ‖p‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg (rho p)) hB).2 h
      _ = (Real.sqrt theta0 + 0.195) ^ 2 * ‖p‖ ^ 2 := by ring
  · rw [rhoMajorant, ite_eq_right hp]
    have hp1 : 1 ≤ ‖p‖ := le_of_lt (lt_of_not_ge hp)
    have hn : 0 < ‖p‖ := lt_of_lt_of_le zero_lt_one hp1
    have h := norm_rho_outside p hp1
    have hq : 0 ≤ Real.sqrt theta0 / ‖p‖ ^ 3 := by
      positivity
    calc
      ‖rho p‖ ^ 2 ≤ (Real.sqrt theta0 / ‖p‖ ^ 3) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg (rho p)) hq).2 h
      _ = theta0 / ‖p‖ ^ 6 := by
        rw [div_pow, Real.sq_sqrt (by norm_num [theta0]), ← pow_mul]

private lemma rho_majorant_radial_data :
    IntegrableOn (fun r : ℝ => r ^ 2 * rhoMajorant r) (Set.Ioi (0 : ℝ)) ∧
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * rhoMajorant r) =
        (Real.sqrt theta0 + 0.195) ^ 2 / 5 + theta0 / 3 := by
  let A : ℝ := (Real.sqrt theta0 + 0.195) ^ 2
  have hhead_eq (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
      r ^ 2 * rhoMajorant r = A * r ^ 4 := by
    rw [rhoMajorant, ite_eq_left hr.2]
    dsimp [A]
    ring
  have htail_eq (r : ℝ) (hr : r ∈ Set.Ioi (1 : ℝ)) :
      r ^ 2 * rhoMajorant r = theta0 * r ^ (-4 : ℝ) := by
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    have hrne : r ≠ 0 := ne_of_gt hr0
    have hp4 : r ^ (-4 : ℝ) = (r ^ 4)⁻¹ := by
      first
      | (norm_num [Real.rpow_neg, Real.rpow_natCast, le_of_lt hr0] <;> rfl)
      | (rw [show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num,
          Real.rpow_intCast]
         norm_num)
    rw [rhoMajorant, ite_eq_right (not_le.mpr hr), hp4]
    field_simp [hrne] <;> ring
  have hc : Continuous (fun r : ℝ => A * r ^ 4) := by
    fun_prop
  have hcompact : IntegrableOn (fun r : ℝ => A * r ^ 4)
      (Set.Ioc (0 : ℝ) 1) := by
    have hIcc : IntegrableOn (fun r : ℝ => A * r ^ 4)
        (Set.Icc (0 : ℝ) 1) := by
      first
      | exact hc.integrableOn_Icc
      | exact hc.continuousOn.integrableOn_Icc
      | exact hc.integrableOn_compact isCompact_Icc
      | exact hc.continuousOn.integrableOn_compact isCompact_Icc
    exact hIcc.mono_set (fun r hr => ⟨le_of_lt hr.1, hr.2⟩)
  have hpow_integrable :
      IntegrableOn (fun r : ℝ => r ^ (-4 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt
      (by norm_num : (-4 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
  have htail_model :
      IntegrableOn (fun r : ℝ => theta0 * r ^ (-4 : ℝ))
        (Set.Ioi (1 : ℝ)) :=
    hpow_integrable.const_mul theta0
  have hhead :
      IntegrableOn (fun r : ℝ => r ^ 2 * rhoMajorant r)
        (Set.Ioc (0 : ℝ) 1) := by
    apply hcompact.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (hhead_eq r hr).symm
  have htail :
      IntegrableOn (fun r : ℝ => r ^ 2 * rhoMajorant r)
        (Set.Ioi (1 : ℝ)) := by
    apply htail_model.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (htail_eq r hr).symm
  have hcompact_value :
      (∫ r in Set.Ioc (0 : ℝ) 1, A * r ^ 4) = A / 5 := by
    rw [integral_const_mul]
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num [integral_pow] <;> ring
  have hpow_value :
      (∫ r in Set.Ioi (1 : ℝ), r ^ (-4 : ℝ)) = (1 : ℝ) / 3 := by
    rw [integral_Ioi_rpow_of_lt
      (by norm_num : (-4 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
    norm_num
  have hhead_value :
      (∫ r in Set.Ioc (0 : ℝ) 1, r ^ 2 * rhoMajorant r) = A / 5 := by
    calc
      _ = ∫ r in Set.Ioc (0 : ℝ) 1, A * r ^ 4 := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        exact hhead_eq r hr
      _ = A / 5 := hcompact_value
  have htail_value :
      (∫ r in Set.Ioi (1 : ℝ), r ^ 2 * rhoMajorant r) = theta0 / 3 := by
    calc
      _ = ∫ r in Set.Ioi (1 : ℝ), theta0 * r ^ (-4 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        exact htail_eq r hr
      _ = theta0 * ((1 : ℝ) / 3) := by
        rw [integral_const_mul, hpow_value]
      _ = theta0 / 3 := by ring
  have hsets :
      Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := by
    ext r
    constructor
    · intro hr
      rcases hr with hr | hr
      · exact hr.1
      · exact lt_trans (by norm_num : (0 : ℝ) < 1) hr
    · intro hr
      by_cases hr1 : r ≤ 1
      · exact Or.inl ⟨hr, hr1⟩
      · exact Or.inr (lt_of_not_ge hr1)
  have hd : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := by
    apply Set.disjoint_left.mpr
    intro r hr ht
    exact (not_lt_of_ge hr.2) ht
  refine ⟨?_, ?_⟩
  · rw [← hsets]
    exact hhead.union htail
  · have hu :
        (∫ r in Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1, r ^ 2 * rhoMajorant r) =
          (∫ r in Set.Ioc (0 : ℝ) 1, r ^ 2 * rhoMajorant r) +
            ∫ r in Set.Ioi (1 : ℝ), r ^ 2 * rhoMajorant r := by
      first
      | exact setIntegral_union hd measurableSet_Ioi hhead htail
      | exact integral_union hd measurableSet_Ioi hhead htail
      | solve_by_elim [setIntegral_union, measurableSet_Ioc, measurableSet_Ioi]
      | solve_by_elim [integral_union, measurableSet_Ioc, measurableSet_Ioi]
    rw [← hsets, hu, hhead_value, htail_value]

private lemma integrable_rho_majorant :
    Integrable (fun p : Mom 3 => rhoMajorant ‖p‖) (momMeasure 3) := by
  exact radial_integrable rhoMajorant rho_majorant_radial_data.1

private lemma rho_coefficient_le :
    theta0 / (1 - theta0) *
        ((Real.sqrt theta0 + 0.195) ^ 2 / 5 + theta0 / 3) ≤
      (2 : ℝ) / 15 := by
  have hs : (Real.sqrt theta0) ^ 2 = theta0 :=
    Real.sq_sqrt (by norm_num [theta0])
  have hu : Real.sqrt theta0 ≤ 0.5891 := by
    by_contra h
    have hp :
        0 < (Real.sqrt theta0 - 0.5891) * (Real.sqrt theta0 + 0.5891) :=
      mul_pos (sub_pos.mpr (lt_of_not_ge h)) (by positivity)
    have ht : theta0 = (0.347 : ℝ) := rfl
    nlinarith only [hs, ht, hp]
  have hsquare :
      (Real.sqrt theta0 + 0.195) ^ 2 ≤ ((0.5891 : ℝ) + 0.195) ^ 2 := by
    apply (sq_le_sq₀
      (show 0 ≤ Real.sqrt theta0 + 0.195 by positivity)
      (show 0 ≤ (0.5891 : ℝ) + 0.195 by norm_num)).2
    linarith
  have hfactor : theta0 / (1 - theta0) = (347 : ℝ) / 653 := by
    norm_num [theta0]
  have htail : theta0 / 3 = (347 : ℝ) / 3000 := by
    norm_num [theta0]
  rw [hfactor, htail]
  norm_num at hsquare
  nlinarith only [hsquare]

theorem integrable_rho_sq : Integrable (fun p => ‖rho p‖ ^ 2) (momMeasure 3) := by
  apply integrable_rho_majorant.mono'
  · have hc : Continuous (fun x : Mom 3 => ‖x‖ ^ 2) := by
      fun_prop
    exact (hc.measurable.comp measurable_rho).aestronglyMeasurable
  · filter_upwards [] with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖rho p‖)]
    exact norm_rho_sq_le_majorant p

theorem integrable_negPart : Integrable (fun p : Mom 3 => max 0 (1 - ‖p‖ ^ 2)) (momMeasure 3) := by
  exact radial_integrable (fun r : ℝ => max 0 (1 - r ^ 2)) radial_negPart_data.1

/-- `∫ (1 - |p|²)_+ dp = L_{1,3}`. -/
theorem integral_negPart : ∫ p : Mom 3, max 0 (1 - ‖p‖ ^ 2) ∂momMeasure 3 = L13 := by
  rw [radial_integral (fun r : ℝ => max 0 (1 - r ^ 2)), radial_negPart_data.2]
  exact negPart_constant

/-- `θ / (1 - θ) ∫ |ρ|² dp ≤ L_{1,3}`. -/
theorem integral_rho_sq_le : theta0 / (1 - theta0) * ∫ p, ‖rho p‖ ^ 2 ∂momMeasure 3 ≤ L13 := by
  have hi :
      (∫ p, ‖rho p‖ ^ 2 ∂momMeasure 3) ≤
        (1 / (2 * Real.pi ^ 2)) *
          ((Real.sqrt theta0 + 0.195) ^ 2 / 5 + theta0 / 3) := by
    calc
      _ ≤ ∫ p : Mom 3, rhoMajorant ‖p‖ ∂momMeasure 3 := by
        apply integral_mono_ae integrable_rho_sq integrable_rho_majorant
        exact Filter.Eventually.of_forall norm_rho_sq_le_majorant
      _ = (1 / (2 * Real.pi ^ 2)) *
          ((Real.sqrt theta0 + 0.195) ^ 2 / 5 + theta0 / 3) := by
        rw [radial_integral rhoMajorant, rho_majorant_radial_data.2]
  have ht : 0 ≤ theta0 / (1 - theta0) := by
    norm_num [theta0]
  have hc : 0 ≤ (1 : ℝ) / (2 * Real.pi ^ 2) := by
    positivity
  calc
    theta0 / (1 - theta0) * (∫ p, ‖rho p‖ ^ 2 ∂momMeasure 3) ≤
        theta0 / (1 - theta0) *
          ((1 / (2 * Real.pi ^ 2)) *
            ((Real.sqrt theta0 + 0.195) ^ 2 / 5 + theta0 / 3)) :=
      mul_le_mul_of_nonneg_left hi ht
    _ = (1 / (2 * Real.pi ^ 2)) *
        (theta0 / (1 - theta0) *
          ((Real.sqrt theta0 + 0.195) ^ 2 / 5 + theta0 / 3)) := by ring
    _ ≤ (1 / (2 * Real.pi ^ 2)) * ((2 : ℝ) / 15) :=
      mul_le_mul_of_nonneg_left rho_coefficient_le hc
    _ = L13 := negPart_constant

end HubbardTexture
