-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseDefs
public import HubbardCoexistence.Phys.Measurement
public import HubbardCoexistence.Phys.PhaseCells.Energy
public import HubbardCoexistence.Phys.PhaseCells.Singlets
import Mathlib

/-! # Cells of the torus and simple bounds -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators

/-- A nonempty cell has between `l^d` and `(2l)^d` sites. -/
theorem cellCard_bounds {d L l : ℕ} [NeZero L] (hl : 1 ≤ l) (hlL : l ≤ L) (x : Site d L) :
    l ^ d ≤ cellCard d L l (torCell l x) ∧ cellCard d L l (torCell l x) ≤ (2 * l) ^ d := by
  exact PhaseCells.cellCard_bounds_aux hl hlL x

/-- The singlet density of a cell hardly exceeds the maximal density. -/
theorem cellSinglets_le (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l : ℕ) (i : Fin d → Fin (L + 1)) (φ : TJConf (Site d L) → ℂ),
      3 ≤ L → 1 ≤ l → l ≤ L →
      0 ≤ cellSinglets l i φ ∧
        cellSinglets l i φ ≤ (exchangeDensity d + C / l) * cellCard d L l i * nsq φ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  exact ⟨2 * d, by positivity, fun L _ l i φ _ hl hlL =>
    ⟨PhaseCells.cellSinglets_nonneg i φ, PhaseCells.cellSinglets_le_aux hl hlL i φ⟩⟩

/-- Bonds between different cells carry few singlets. -/
theorem sum_cellSinglets (d : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l : ℕ) (φ : TJConf (Site d L) → ℂ), 3 ≤ L → 1 ≤ l → l ≤ L →
      ∑ i, cellSinglets l i φ ≤ qf (exchangeMat (torusGraph d L)) φ ∧
        qf (exchangeMat (torusGraph d L)) φ ≤
          ∑ i, cellSinglets l i φ + C * (L : ℝ) ^ d / l * nsq φ := by
  refine ⟨2 * d + 1, by positivity, fun L _ l φ _ hl hlL => ?_⟩
  obtain ⟨h1, h2⟩ := PhaseCells.sum_cellSinglets_aux hl hlL φ
  refine ⟨h1, h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ ?_))⟩
  · gcongr; linarith
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Few sites leave their cell under a fixed translation. -/
theorem card_leave_cell (d : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : Fin d → ℤ), 1 ≤ l → l ≤ L →
      ((Finset.univ.filter fun x : Site d L => torCell l (x + toTorus L v) ≠ torCell l x).card : ℝ) ≤
        C * (∑ j, |(v j : ℝ)|) * (L : ℝ) ^ d / l := by
  exact ⟨2, by norm_num, fun L _ l v hl hlL => PhaseCells.card_leave_aux hl hlL v⟩

/-- The undoped energy of the torus. -/
theorem torus_exMax (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L], 3 ≤ L →
    |exMax (torusGraph d L) - exchangeDensity d * (L : ℝ) ^ d| ≤ C * (L : ℝ) ^ d / L := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  exact ⟨4 * d, by positivity, fun L _ _ => PhaseCells.torus_exMax_aux d L⟩

/-- The Dirichlet energy of the vacancy amplitude is at most the kinetic form. -/
theorem torEnergy_vacAmp_le {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (s : SignRule (Site d L))
    (φ : TJConf (Site d L) → ℂ) : torEnergy (vacAmp φ) ≤ kin s (torusGraph d L) φ := by
  exact PhaseCells.torEnergy_vacAmp_le_aux hL s φ

/-- Cells on which a function takes a value above `δ` and a value below `δ / 2` are rare. -/
theorem cell_oscillation (d : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : Site d L → ℝ) (δ : ℝ), 3 ≤ L → 1 ≤ l → l ≤ L → 0 < δ →
      ((Finset.univ.filter fun x : Site d L => (∃ y, torCell l y = torCell l x ∧ δ < v y) ∧
        ∃ y, torCell l y = torCell l x ∧ v y < δ / 2).card : ℝ) ≤
        C * (l : ℝ) ^ (d + 1) / δ ^ 2 * torEnergy v := by
  refine ⟨2 ^ d * 8 * (d : ℝ) ^ 2 + 1, by positivity, fun L _ l v δ _ hl hlL hδ => ?_⟩
  refine (PhaseCells.cell_oscillation_aux hl hlL v hδ).trans ?_
  have hE : 0 ≤ torEnergy v :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  gcongr
  linarith

end HubbardCoexistence.Phys
