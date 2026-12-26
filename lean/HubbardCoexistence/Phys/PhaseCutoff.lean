-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseCells
public import HubbardCoexistence.Phys.TheoremTwo
public import HubbardCoexistence.Phys.PhaseCutoff.Assemble
import Mathlib

/-! # The variational test in cells without vacancies (Section 8) -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators

/-- Cells where the vacancy amplitude is small carry in total almost the maximal number of singlets, up to the energy
excess of the state. -/
theorem cutoff_test (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l q h K : ℕ) (J ε : ℝ) (φ : TJConf (Site d L) → ℂ),
      1 ≤ l → 1 ≤ q → 4 * (l * q) ≤ L → 1 ≤ K → 0 ≤ J → 0 < ε →
      SuppOn (fun η => (holes η).card = h) φ → nsq φ = 1 →
      J * (∑ i with ∀ x : Site d L, torCell l x = i → vacAmp φ x ≤ ε * Real.exp (-K),
          (exchangeDensity d * cellCard d L l i - cellSinglets l i φ)) ≤
        C * (qf (tjMat (stdSign _) (torusGraph d L) J) φ - eTJ (torusGraph d L) J h) +
          C * (torEnergy (vacAmp φ) / K ^ 2 + ε ^ 2 * (L : ℝ) ^ d / ((l * q : ℕ) : ℝ) ^ 2) +
          C * J * (ε ^ 2 * ((l * q : ℕ) : ℝ) ^ d * (L : ℝ) ^ d + (L : ℝ) ^ d / l) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C₁, hC₁, hcell⟩ := PhaseCutoff.exists_cell_state d hd1
  obtain ⟨C₂, hC₂, hbonds⟩ := sum_cellSinglets d
  have ha := (exchange_density_tendsto d hd1).2
  set a := exchangeDensity d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  set A : ℝ := 7 ^ d * Real.pi ^ 2 * d with hA
  have hA0 : 0 < A := by positivity
  set B : ℝ := a * 7 ^ d with hB
  have hB0 : 0 < B := by positivity
  refine ⟨1 + A + (C₁ + C₂) + B, by positivity, fun L _ l q h K J ε φ hl hq hL hK hJ hε hφ h1 => ?_⟩
  have hlq : 1 ≤ l * q := Nat.mul_pos hl hq
  have hlL : l ≤ L := (Nat.le_mul_of_pos_right l hq).trans (by omega)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb := (hbonds L l φ (by omega) hl hlL).2
  rw [h1, mul_one] at hb
  have hcore := PhaseCutoff.cutoff_core hd1 hl hq (by omega) hJ hε hK' hC₁.le ha.le hφ h1
    (fun I => hcell L l I hl hlL) hb
    (Finset.univ.filter fun i => ∀ x : Site d L, torCell l x = i → vacAmp φ x ≤ ε * Real.exp (-K))
    fun i hi => (Finset.mem_filter.mp hi).2
  refine hcore.trans ?_
  have hE : 0 ≤ torEnergy (vacAmp φ) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hex : 0 ≤ qf (tjMat (stdSign _) (torusGraph d L) J) φ - eTJ (torusGraph d L) J h := by
    have := bot_mul_nsq_le (tjMat (stdSign (Site d L)) (torusGraph d L) J) _ hφ
    rw [h1, mul_one] at this
    exact sub_nonneg.mpr this
  set X := qf (tjMat (stdSign _) (torusGraph d L) J) φ - eTJ (torusGraph d L) J h
  set Y := torEnergy (vacAmp φ) / (K : ℝ) ^ 2 + ε ^ 2 * (L : ℝ) ^ d / ((l * q : ℕ) : ℝ) ^ 2 with hY
  have hY0 : 0 ≤ Y := by positivity
  set Z₁ := ε ^ 2 * ((l * q : ℕ) : ℝ) ^ d * (L : ℝ) ^ d with hZ₁
  set Z₂ := (L : ℝ) ^ d / l with hZ₂
  have hZ₁0 : 0 ≤ Z₁ := by positivity
  have hZ₂0 : 0 ≤ Z₂ := by positivity
  have e : J * ((C₁ + C₂) * (L : ℝ) ^ d / l + a * ((7 * ((l * q : ℕ) : ℝ)) ^ d * ε ^ 2) * (L : ℝ) ^ d) =
      (C₁ + C₂) * (J * Z₂) + B * (J * Z₁) := by
    rw [hZ₁, hZ₂, hB, mul_pow]; ring
  rw [e]
  have h3 := mul_nonneg hJ hZ₁0
  have h4 := mul_nonneg hJ hZ₂0
  have hC : 0 < C₁ + C₂ := by positivity
  have g1 := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 1 + A + (C₁ + C₂) + B) hex
  have g2 := mul_le_mul_of_nonneg_right (by linarith : A ≤ 1 + A + (C₁ + C₂) + B) hY0
  have g3 := mul_le_mul_of_nonneg_right (by linarith : C₁ + C₂ ≤ 1 + A + (C₁ + C₂) + B) h4
  have g4 := mul_le_mul_of_nonneg_right (by linarith : B ≤ 1 + A + (C₁ + C₂) + B) h3
  rw [mul_assoc _ J, mul_add J, mul_add]
  linarith

end HubbardCoexistence.Phys
