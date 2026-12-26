-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Boxes

/-! # Cells of a cube and the exchange density in a cell: definitions -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators

/-- Index of the interval of a coordinate `t ∈ [0, m)`. For `1 ≤ l ≤ m`, `[0, m)` is cut into `m / l` intervals
of lengths between `l` and `2l`. -/
def cellIdx (l m : ℕ) (t : ℤ) : ℕ := min (t.toNat / l) (m / l - 1)

/-- The cell of a site of the cube `[0, m)^d`. -/
def cellOf {d : ℕ} (l m : ℕ) (x : Fin d → ℤ) : Fin d → Fin (m + 1) := fun j =>
  ⟨min (cellIdx l m (x j)) m, by omega⟩

/-- Sites of the cell `i`. -/
def cellSites (d l m : ℕ) (i : Fin d → Fin (m + 1)) : Finset (Fin d → ℤ) :=
  (latBox (0 : Fin d → ℤ) fun _ => m).filter fun x => cellOf l m x = i

/-- Mean singlet number per site in the cell `i`, for a state on the cube. -/
def cellExchange (d l m : ℕ) (i : Fin d → Fin (m + 1))
    (ψ : TJConf {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => m} → ℝ) : ℝ :=
  (1 / 2 * ∑ x, ∑ y, if (regionGraph (latBox (0 : Fin d → ℤ) fun _ => m)).Adj x y ∧
      cellOf l m x.1 = i ∧ cellOf l m y.1 = i then qf (singletMat x y) ψ else 0) /
    (cellSites d l m i).card

end HubbardCoexistence.Phys
