-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseCells
public import HubbardCoexistence.Phys.PhaseMeasure
public import HubbardCoexistence.Phys.PhaseCutoff
public import HubbardCoexistence.Phys.PhaseVolume
public import HubbardCoexistence.Phys.TheoremTwo
import Mathlib

/-! # Section 8: the cell estimates for vectors of any norm -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Split

open scoped BigOperators

variable {d L : ℕ} [NeZero L]

/-! ### Homogeneity -/

lemma norm_smul_sq (t : ℝ) (z : ℂ) : ‖t • z‖ ^ 2 = t ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

lemma vacProb_smul (t : ℝ) (φ : TJConf (Site d L) → ℂ) (x : Site d L) :
    vacProb x (fun η => t • φ η) = t ^ 2 * vacProb x φ := by
  unfold vacProb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs
  · exact norm_smul_sq _ _
  · ring

lemma vacProb_nonneg (φ : TJConf (Site d L) → ℂ) (x : Site d L) : 0 ≤ vacProb x φ :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma vacAmp_nonneg (φ : TJConf (Site d L) → ℂ) (x : Site d L) : 0 ≤ vacAmp φ x := Real.sqrt_nonneg _

lemma vacAmp_sq (φ : TJConf (Site d L) → ℂ) (x : Site d L) : vacAmp φ x ^ 2 = vacProb x φ :=
  Real.sq_sqrt (vacProb_nonneg φ x)

lemma vacAmp_smul {t : ℝ} (ht : 0 ≤ t) (φ : TJConf (Site d L) → ℂ) (x : Site d L) :
    vacAmp (fun η => t • φ η) x = t * vacAmp φ x := by
  unfold vacAmp
  rw [vacProb_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

lemma torEnergy_vacAmp_smul {t : ℝ} (ht : 0 ≤ t) (φ : TJConf (Site d L) → ℂ) :
    torEnergy (vacAmp fun η => t • φ η) = t ^ 2 * torEnergy (vacAmp φ) := by
  unfold torEnergy
  simp_rw [vacAmp_smul ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma torEnergy_nonneg (v : Site d L → ℝ) : 0 ≤ torEnergy v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sngl_smul (t : ℝ) (φ : TJConf (Site d L) → ℂ) (x y : Site d L) :
    Crossover.sngl x y (fun η => t • φ η) = t ^ 2 * Crossover.sngl x y φ := by
  unfold Crossover.sngl
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs
  · rw [← smul_sub, norm_smul_sq]; ring
  · ring

lemma cellSinglets_smul (t : ℝ) (l : ℕ) (i : Fin d → Fin (L + 1)) (φ : TJConf (Site d L) → ℂ) :
    cellSinglets l i (fun η => t • φ η) = t ^ 2 * cellSinglets l i φ := by
  unfold cellSinglets
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · exact sngl_smul _ _ _ _
  · ring

lemma ordCost_smul (s : SignRule (Site d L)) (t : ℝ) (φ : TJConf (Site d L) → ℂ) (x y : Site d L) :
    ordCost s x y (fun η => t • φ η) = t ^ 2 * ordCost s x y φ := by
  unfold ordCost
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs
  · exact norm_smul_sq _ _
  · rw [smul_comm, ← smul_sub, norm_smul_sq]; ring
  · ring

lemma kin_smul (s : SignRule (Site d L)) (t : ℝ) (φ : TJConf (Site d L) → ℂ) :
    kin s (torusGraph d L) (fun η => t • φ η) = t ^ 2 * kin s (torusGraph d L) φ := by
  unfold kin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · exact ordCost_smul _ _ _ _ _
  · ring

lemma kin_nonneg (s : SignRule (Site d L)) (φ : TJConf (Site d L) → ℂ) :
    0 ≤ kin s (torusGraph d L) φ := by
  unfold kin ordCost
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
  · exact le_rfl

/-- A vector is a multiple of a unit vector. -/
lemma exists_unit (φ : TJConf (Site d L) → ℂ) (h0 : nsq φ ≠ 0) :
    ∃ χ : TJConf (Site d L) → ℂ, nsq χ = 1 ∧ (φ = fun η => Real.sqrt (nsq φ) • χ η) ∧
      ∀ P : TJConf (Site d L) → Prop, SuppOn P φ → SuppOn P χ := by
  have hpos : 0 < nsq φ := lt_of_le_of_ne (nsq_nonneg _) (Ne.symm h0)
  have hs : Real.sqrt (nsq φ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨fun η => (Real.sqrt (nsq φ))⁻¹ • φ η, ?_, ?_, ?_⟩
  · rw [nsq_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ h0]
  · funext η
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  · intro P hP η hη
    change (Real.sqrt (nsq φ))⁻¹ • φ η = 0
    rw [hP η hη, smul_zero]

/-! ### Cells -/

lemma sum_cellCard (l : ℕ) : ∑ i, (cellCard d L l i : ℝ) = (L : ℝ) ^ d := by
  have h1 : ∑ i, cellCard d L l i = Fintype.card (Site d L) := by
    unfold cellCard
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_univ (torCell l x)).symm
  rw [card_site] at h1
  exact_mod_cast h1

/-- A sum over sites, sorted by cells. -/
lemma sum_site_cell (l : ℕ) (f : Site d L → ℝ) :
    ∑ x, f x = ∑ i, ∑ x, if torCell l x = i then f x else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

lemma sum_site_cell_const (l : ℕ) (g : (Fin d → Fin (L + 1)) → ℝ) :
    ∑ x : Site d L, g (torCell l x) = ∑ i, cellCard d L l i * g i := by
  rw [sum_site_cell l]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cellCard
  rw [← Finset.sum_filter, Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2],
    Finset.sum_const, nsmul_eq_mul]

/-! ### The four estimates for any norm -/

lemma cutoff_scaled (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l q h K : ℕ) (J ε : ℝ) (φ : TJConf (Site d L) → ℂ),
      1 ≤ l → 1 ≤ q → 4 * (l * q) ≤ L → 1 ≤ K → 0 ≤ J → 0 < ε →
      SuppOn (fun η => (holes η).card = h) φ →
      J * (∑ i with ∀ x : Site d L, torCell l x = i →
          vacAmp φ x ≤ ε * Real.exp (-K) * Real.sqrt (nsq φ),
          (exchangeDensity d * cellCard d L l i * nsq φ - cellSinglets l i φ)) ≤
        C * (qf (tjMat (stdSign _) (torusGraph d L) J) φ - eTJ (torusGraph d L) J h * nsq φ) +
          C * (torEnergy (vacAmp φ) / K ^ 2 +
            ε ^ 2 * (L : ℝ) ^ d / ((l * q : ℕ) : ℝ) ^ 2 * nsq φ) +
          C * J * (ε ^ 2 * ((l * q : ℕ) : ℝ) ^ d * (L : ℝ) ^ d + (L : ℝ) ^ d / l) * nsq φ := by
  obtain ⟨C, hC, H⟩ := cutoff_test d hd
  refine ⟨C, hC, fun L _ l q h K J ε φ hl hq hL hK hJ hε hs => ?_⟩
  by_cases h0 : nsq φ = 0
  · have h1 : φ = 0 := nsq_eq_zero.mp h0
    have hS : ∀ i, cellSinglets l i φ = 0 := fun i => by
      have := cellSinglets_smul 0 l i φ
      simpa [h1, Pi.zero_def] using this
    have hq0 : qf (tjMat (stdSign _) (torusGraph d L) J) φ = 0 := by simp [h1, qf]
    have ht : 0 ≤ torEnergy (vacAmp φ) := torEnergy_nonneg _
    simp only [hS, h0, hq0, mul_zero, sub_zero, Finset.sum_const_zero, add_zero, zero_add]
    positivity
  · obtain ⟨χ, h1, h2, h3⟩ := exists_unit φ h0
    have key := H L l q h K J ε χ hl hq hL hK hJ hε (h3 _ hs) h1
    set t := Real.sqrt (nsq φ) with ht
    have ht0 : 0 < t := Real.sqrt_pos.mpr (lt_of_le_of_ne (nsq_nonneg _) (Ne.symm h0))
    have ht2 : nsq φ = t ^ 2 := (Real.sq_sqrt (nsq_nonneg _)).symm
    have e1 : ∀ x, vacAmp φ x = t * vacAmp χ x := fun x => by
      conv_lhs => rw [h2]
      exact vacAmp_smul ht0.le χ x
    have e2 : ∀ i, cellSinglets l i φ = t ^ 2 * cellSinglets l i χ := fun i => by
      conv_lhs => rw [h2]
      exact cellSinglets_smul t l i χ
    have e3 : torEnergy (vacAmp φ) = t ^ 2 * torEnergy (vacAmp χ) := by
      conv_lhs => rw [h2]
      exact torEnergy_vacAmp_smul ht0.le χ
    have e4 : qf (tjMat (stdSign _) (torusGraph d L) J) φ =
        t ^ 2 * qf (tjMat (stdSign _) (torusGraph d L) J) χ := by
      conv_lhs => rw [h2]
      exact qf_smul _ t χ
    have hiff : ∀ x, vacAmp φ x ≤ ε * Real.exp (-K) * t ↔ vacAmp χ x ≤ ε * Real.exp (-K) := by
      intro x
      rw [e1, mul_comm t, mul_le_mul_iff_left₀ ht0]
    simp_rw [hiff, e2, e3, e4, ht2]
    have e5 : ∀ i, exchangeDensity d * cellCard d L l i * t ^ 2 - t ^ 2 * cellSinglets l i χ =
        t ^ 2 * (exchangeDensity d * cellCard d L l i - cellSinglets l i χ) := fun i => by ring
    simp_rw [e5, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left key (sq_nonneg t)
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))

lemma volume_scaled (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (m h : ℕ) (δ : ℝ) (s : SignRule (Site d L)) (φ : TJConf (Site d L) → ℂ),
      3 ≤ L → 1 ≤ m → m ≤ L → 0 ≤ δ → SuppOn (fun η => (holes η).card = h) φ →
      (h : ℝ) * nsq φ ≤ C * (m : ℝ) ^ 2 * kin s (torusGraph d L) φ +
        C * δ ^ 2 * (L : ℝ) ^ d * nsq φ + C / (m : ℝ) ^ d *
          ((Finset.univ.filter fun x : Site d L => δ * Real.sqrt (nsq φ) < vacAmp φ x).card * nsq φ) := by
  obtain ⟨C, hC, H⟩ := vacancy_volume d hd
  refine ⟨C, hC, fun L _ m h δ s φ hL hm hmL hδ hs => ?_⟩
  by_cases h0 : nsq φ = 0
  · have := kin_nonneg s φ
    rw [h0]
    simp only [mul_zero, add_zero]
    positivity
  · obtain ⟨χ, h1, h2, h3⟩ := exists_unit φ h0
    have key := H L m h δ s χ hL hm hmL hδ (h3 _ hs) h1
    set t := Real.sqrt (nsq φ) with ht
    have ht0 : 0 < t := Real.sqrt_pos.mpr (lt_of_le_of_ne (nsq_nonneg _) (Ne.symm h0))
    have ht2 : nsq φ = t ^ 2 := (Real.sq_sqrt (nsq_nonneg _)).symm
    have e1 : ∀ x, vacAmp φ x = t * vacAmp χ x := fun x => by
      conv_lhs => rw [h2]
      exact vacAmp_smul ht0.le χ x
    have e4 : kin s (torusGraph d L) φ = t ^ 2 * kin s (torusGraph d L) χ := by
      conv_lhs => rw [h2]
      exact kin_smul s t χ
    have hiff : ∀ x, δ * t < vacAmp φ x ↔ δ < vacAmp χ x := by
      intro x
      rw [e1, mul_comm t, mul_lt_mul_iff_left₀ ht0]
    simp_rw [hiff, e4, ht2]
    have := mul_le_mul_of_nonneg_left key (sq_nonneg t)
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))

lemma oscillation_scaled (d : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l : ℕ) (δ : ℝ) (s : SignRule (Site d L)) (φ : TJConf (Site d L) → ℂ),
      3 ≤ L → 1 ≤ l → l ≤ L → 0 < δ →
      ((Finset.univ.filter fun x : Site d L =>
        (∃ y, torCell l y = torCell l x ∧ δ * Real.sqrt (nsq φ) < vacAmp φ y) ∧
        ∃ y, torCell l y = torCell l x ∧ vacAmp φ y < δ * Real.sqrt (nsq φ) / 2).card : ℝ) * nsq φ ≤
        C * (l : ℝ) ^ (d + 1) / δ ^ 2 * kin s (torusGraph d L) φ := by
  obtain ⟨C, hC, H⟩ := cell_oscillation d
  refine ⟨C, hC, fun L _ l δ s φ hL hl hlL hδ => ?_⟩
  have hk := kin_nonneg s φ
  by_cases h0 : nsq φ = 0
  · rw [h0, mul_zero]
    positivity
  · have hpos : 0 < nsq φ := lt_of_le_of_ne (nsq_nonneg _) (Ne.symm h0)
    have ht0 : 0 < Real.sqrt (nsq φ) := Real.sqrt_pos.mpr hpos
    have key := H L l (vacAmp φ) (δ * Real.sqrt (nsq φ)) hL hl hlL (by positivity)
    have key2 := key.trans (mul_le_mul_of_nonneg_left (torEnergy_vacAmp_le hL s φ) (by positivity))
    rw [mul_pow, Real.sq_sqrt hpos.le] at key2
    refine (mul_le_mul_of_nonneg_right key2 hpos.le).trans (le_of_eq ?_)
    field_simp

end HubbardCoexistence.Phys.Split
