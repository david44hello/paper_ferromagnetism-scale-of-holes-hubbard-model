-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseSplit.Scaled
import Mathlib

/-! # Section 8: energy balance of an almost minimizing ensemble -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Split

open scoped BigOperators

/-! ### Scales -/

lemma toReal_eq (d : Dim) : d.toReal = (d.toNat : ℝ) := by
  cases d <;> norm_num [Dim.toNat, Dim.toReal]

lemma exchangeJ_pos {U : ℝ} (hU : 0 < U) : 0 < exchangeJ U := by unfold exchangeJ; positivity

lemma polaronR_pos (d : Dim) {U : ℝ} (hU : 0 < U) : 0 < polaronR d U :=
  Real.rpow_pos_of_pos (exchangeJ_pos hU) _

/-- `J R^(d+2) = 1`. -/
lemma exchangeJ_mul (d : Dim) {U : ℝ} (hU : 0 < U) :
    exchangeJ U * (polaronR d U ^ d.toNat * polaronR d U ^ 2) = 1 := by
  have hJ := exchangeJ_pos hU
  have h1 : polaronR d U ^ d.toNat * polaronR d U ^ 2 = (exchangeJ U)⁻¹ := by
    rw [← pow_add]
    unfold polaronR
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ.le, ← Real.rpow_neg_one, toReal_eq]
    congr 1
    push_cast
    field_simp
  rw [h1, mul_inv_cancel₀ hJ.ne']

/-! ### The energy as a sum of three terms -/

/-- Hopping energy and exchange energy of a vector with `H` vacancies. -/
lemma qf_tj {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (s : SignRule (Site d L)) (J : ℝ) (H : ℕ)
    {φ : TJConf (Site d L) → ℂ} (hφ : SuppOn (fun η => (holes η).card = H) φ) :
    qf (tjMat s (torusGraph d L) J) φ = kin s (torusGraph d L) φ - 2 * d * H * nsq φ -
      J * qf (exchangeMat (torusGraph d L)) φ := by
  have hsos := kinetic_sos s (torusGraph d L) φ
  have hdiag : ∑ η, (∑ x ∈ holes η,
      ((Finset.univ.filter fun y => (torusGraph d L).Adj x y).card : ℝ)) * ‖φ η‖ ^ 2 =
      2 * d * H * nsq φ := by
    unfold nsq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases h0 : (holes η).card = H
    · simp_rw [torus_degree d L hL]
      rw [Finset.sum_const, h0]; push_cast; ring
    · rw [hφ η h0]; simp
  rw [hdiag] at hsos
  unfold tjMat
  rw [qf_sub_mat, qf_mul_mat]
  linarith

/-- Upper bound for the ground energy at density of order `R^(-d)`. -/
theorem ground_upper (d : Dim) : ∃ R₀ C₁ C : ℝ, 0 < R₀ ∧ 0 < C₁ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U c : ℝ) (h : ℕ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
      C₁ * polaronR d U ≤ L → 1 ≤ h → h ≤ torusSites d L → 0 < c → 2 * c ≤ 1 →
      (h : ℝ) * polaronR d U ^ d.toNat ≤ 2 * c * (L : ℝ) ^ d.toNat →
      eTJ (torusGraph d.toNat L) (exchangeJ U) h ≤
        -(exchangeJ U * exMax (torusGraph d.toNat L)) - 2 * d.toNat * h +
          C * c * (exchangeJ U * (L : ℝ) ^ d.toNat) := by
  obtain ⟨R₀, C₁, c', C, hR₀, hC₁, -, hC, H⟩ := tj_crossover d
  refine ⟨R₀, C₁, 2 * C, hR₀, hC₁, by positivity, fun L _ U c h hL hU hR hLR hh hhN hc hc1 hd => ?_⟩
  obtain ⟨-, h2⟩ := H L U h hL hU hR hLR hh hhN
  have hJ := exchangeJ_pos hU
  have hRp := polaronR_pos d hU
  have hJR := exchangeJ_mul d hU
  set R := polaronR d U with hRdef
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hD0 : (d.toNat : ℝ) ≠ 0 := by cases d <;> norm_num [Dim.toNat]
  have hdens : holeDensity d L h ≤ R ^ (-(d.toNat : ℝ)) := by
    unfold holeDensity torusSites
    rw [Real.rpow_neg hRp.le, Real.rpow_natCast]
    push_cast
    rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    refine hd.trans ?_
    have : (0 : ℝ) < (L : ℝ) ^ d.toNat := by positivity
    nlinarith
  have hdens0 : 0 ≤ holeDensity d L h := by unfold holeDensity; positivity
  have hmax : max (R ^ (-(2 : ℝ))) (holeDensity d L h ^ ((2 : ℝ) / d.toReal)) = (R ^ 2)⁻¹ := by
    have e : R ^ (-(2 : ℝ)) = (R ^ 2)⁻¹ := by rw [Real.rpow_neg hRp.le]; norm_num
    rw [max_eq_left, e]
    calc holeDensity d L h ^ ((2 : ℝ) / d.toReal)
        ≤ (R ^ (-(d.toNat : ℝ))) ^ ((2 : ℝ) / d.toReal) :=
          Real.rpow_le_rpow hdens0 hdens (by rw [toReal_eq]; positivity)
      _ = R ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_mul hRp.le, toReal_eq]; congr 1; field_simp
  rw [hmax] at h2
  have hY : torusY d L U h = eTJ (torusGraph d.toNat L) (exchangeJ U) h +
      exchangeJ U * exMax (torusGraph d.toNat L) + 2 * d.toNat * h := by
    have hJ' : 0 < 4 / U := hJ
    unfold torusY excessY
    rw [torusF_eq d L hL U h hhN, torusF_eq d L hL U 0 (Nat.zero_le _), eTJ_zero _ _ hJ', toReal_eq]
    unfold exchangeJ maxExchange exMax
    ring
  rw [hY] at h2
  have h3 : C * h * (R ^ 2)⁻¹ ≤ 2 * C * c * (exchangeJ U * (L : ℝ) ^ d.toNat) := by
    have e1 : exchangeJ U = (R ^ d.toNat * R ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left hJR
    rw [e1, mul_inv]
    have e2 : (h : ℝ) ≤ 2 * c * (L : ℝ) ^ d.toNat * (R ^ d.toNat)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact hd
    calc C * h * (R ^ 2)⁻¹ ≤ C * (2 * c * (L : ℝ) ^ d.toNat * (R ^ d.toNat)⁻¹) * (R ^ 2)⁻¹ := by
          gcongr
      _ = _ := by ring
  linarith

/-! ### Kinetic form and exchange deficit of the ensemble -/

/-- The kinetic form and the exchange deficit of an ensemble are both small. -/
lemma ensemble_balance {d L : ℕ} [NeZero L] (hL : 3 ≤ L) {J B : ℝ} (hJ : 0 ≤ J) {h n : ℕ}
    {Φ : Fin n → TJConf (Site d L) → ℂ} {k : Fin n → ℕ}
    (hsupp : ∀ ω, SuppOn (fun η => (holes η).card = h + k ω) (Φ ω)) (hn : ∑ ω, nsq (Φ ω) = 1)
    (hE : (∑ ω, (qf (tjMat (stdSign _) (torusGraph d L) J) (Φ ω) + 2 * d * k ω * nsq (Φ ω))) ≤
      -(J * exMax (torusGraph d L)) - 2 * d * h + B) :
    (∑ ω, kin (stdSign _) (torusGraph d L) (Φ ω)) ≤ B ∧
      J * (exMax (torusGraph d L) - ∑ ω, qf (exchangeMat (torusGraph d L)) (Φ ω)) ≤ B := by
  have h1 : (∑ ω, (qf (tjMat (stdSign _) (torusGraph d L) J) (Φ ω) + 2 * d * k ω * nsq (Φ ω))) =
      (∑ ω, kin (stdSign _) (torusGraph d L) (Φ ω)) - 2 * d * h -
        J * ∑ ω, qf (exchangeMat (torusGraph d L)) (Φ ω) := by
    have : ∀ ω, qf (tjMat (stdSign _) (torusGraph d L) J) (Φ ω) + 2 * d * k ω * nsq (Φ ω) =
        kin (stdSign _) (torusGraph d L) (Φ ω) - 2 * d * h * nsq (Φ ω) -
          J * qf (exchangeMat (torusGraph d L)) (Φ ω) := fun ω => by
      rw [qf_tj hL _ J _ (hsupp ω)]; push_cast; ring
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hn, mul_one]
  have h2 : (∑ ω, qf (exchangeMat (torusGraph d L)) (Φ ω)) ≤ exMax (torusGraph d L) := by
    refine (Finset.sum_le_sum fun ω _ =>
      Measurement.qf_exchange_le_exMax_complex (torusGraph d L) (Φ ω)).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, hn, mul_one]
  have h3 : 0 ≤ ∑ ω, kin (stdSign _) (torusGraph d L) (Φ ω) :=
    Finset.sum_nonneg fun ω _ => kin_nonneg _ _
  have h4 := mul_le_mul_of_nonneg_left h2 hJ
  rw [h1] at hE
  constructor <;> linarith

/-- Kinetic form, exchange deficit and vacancy number of an almost minimizing ensemble. -/
lemma ensemble_facts {d L : ℕ} [NeZero L] (hL : 3 ≤ L) {J N g δ₀ : ℝ} (hJ : 0 < J) {h n : ℕ}
    {Φ : Fin n → TJConf (Site d L) → ℂ} {k : Fin n → ℕ}
    (hsupp : ∀ ω, SuppOn (fun η => (holes η).card = h + k ω) (Φ ω)) (hn : ∑ ω, nsq (Φ ω) = 1)
    (hg : eTJ (torusGraph d L) J h ≤ -(J * exMax (torusGraph d L)) - 2 * d * h + g * (J * N))
    (hE : (∑ ω, (qf (tjMat (stdSign _) (torusGraph d L) J) (Φ ω) + 2 * d * k ω * nsq (Φ ω))) ≤
      eTJ (torusGraph d L) J h + δ₀ * J * N) :
    (∑ ω, kin (stdSign _) (torusGraph d L) (Φ ω)) ≤ (g + δ₀) * (J * N) ∧
      exMax (torusGraph d L) - ∑ ω, qf (exchangeMat (torusGraph d L)) (Φ ω) ≤ (g + δ₀) * N ∧
      0 ≤ ∑ ω, k ω * nsq (Φ ω) ∧
      ∑ ω, ((h + k ω : ℕ) : ℝ) * nsq (Φ ω) = h + ∑ ω, k ω * nsq (Φ ω) := by
  obtain ⟨h1, h2⟩ := ensemble_balance hL (B := (g + δ₀) * (J * N)) hJ.le hsupp hn
    (hE.trans (by linarith))
  refine ⟨h1, le_of_mul_le_mul_left (by linarith) hJ,
    Finset.sum_nonneg fun ω _ => mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg _), ?_⟩
  push_cast
  simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hn, mul_one]

/-- Energy of an ensemble with fixed vacancy numbers. -/
lemma sum_qf_tj {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (s : SignRule (Site d L)) (J : ℝ) {n : ℕ}
    {Φ : Fin n → TJConf (Site d L) → ℂ} {H : Fin n → ℕ}
    (hsupp : ∀ ω, SuppOn (fun η => (holes η).card = H ω) (Φ ω)) :
    ∑ ω, qf (tjMat s (torusGraph d L) J) (Φ ω) = (∑ ω, kin s (torusGraph d L) (Φ ω)) -
      2 * d * (∑ ω, (H ω : ℝ) * nsq (Φ ω)) - J * ∑ ω, qf (exchangeMat (torusGraph d L)) (Φ ω) := by
  simp_rw [fun ω => qf_tj hL s J _ (hsupp ω), Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- The vacancy probabilities add up to the number of vacancies. -/
lemma sum_vacProb {d L : ℕ} [NeZero L] (H : ℕ) {φ : TJConf (Site d L) → ℂ}
    (hφ : SuppOn (fun η => (holes η).card = H) φ) : ∑ x, vacProb x φ = H * nsq φ := by
  unfold vacProb nsq
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h0 : (holes η).card = H
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← h0]
    rfl
  · rw [hφ η h0]; simp

/-- The exchange sum of the cells after the measurement, compared with the one before. -/
lemma excess_transfer {K₁ K₂ D' M J X₁ X₂ S g y N : ℝ} (hJ : 0 ≤ J) (h1 : S ≤ X₂) (h2 : X₁ ≤ S + g * N)
    (hK : K₂ ≤ K₁ + y) {A B δ₀ : ℝ} (hA : A = K₁ - D' - J * X₁) (hB : B = K₂ - D' - J * X₂)
    (hE : A ≤ M + δ₀ * J * N) : B - M ≤ y + δ₀ * (J * N) + g * (J * N) := by
  have h3 := mul_le_mul_of_nonneg_left (h2.trans (by linarith : S + g * N ≤ X₂ + g * N)) hJ
  rw [hA] at hE
  rw [hB]
  linarith

end HubbardCoexistence.Phys.Split
