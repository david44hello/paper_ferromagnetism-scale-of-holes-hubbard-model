-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Bot

/-! # Bond costs of the projected hopping and torus boxes (Section 2): definitions -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cost of the ordered pair `(x, y)` for a vacancy at `x`: half the squared covariant difference when
`y` is occupied, and one diagonal unit when `y` is vacant as well. -/
def ordCost (s : SignRule V) (x y : V) (ψ : TJConf V → H) : ℝ :=
  ∑ η, if η x = none then
      (if η y = none then ‖ψ η‖ ^ 2
       else (1 / 2) * ‖ψ (swapAt x y η) - holeSign s x y η • ψ η‖ ^ 2)
    else 0

/-- The kinetic form `K` on a graph: all ordered bond costs. -/
def kin (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : TJConf V → H) : ℝ :=
  ∑ x, ∑ y, if G.Adj x y then ordCost s x y ψ else 0

/-- Singlet expectation on the pair `(i, j)` in the event `Q` (an event not depending on the spins). -/
def singletIn (i j : V) (Q : TJConf V → Prop) [DecidablePred Q] (ψ : TJConf V → H) : ℝ :=
  ∑ η, if Q η ∧ η i ≠ none ∧ η j ≠ none then ‖ψ (swapAt i j η) - ψ η‖ ^ 2 / 4 else 0

section Boxes

variable {d L : ℕ}

/-- The point `c + v` of the torus. -/
def boxPt (c : Site d L) (v : Fin d → ℕ) : Site d L := fun j => c j + (v j : ZMod L)

/-- Coordinates of a box with side lengths `ℓ`. -/
def boxIdx (ℓ : Fin d → ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun j => Finset.range (ℓ j)

variable [NeZero L]

/-- Free-boundary kinetic form `K_B` of the box `c + ∏ [0, ℓ_j)`. -/
def kinBox (s : SignRule (Site d L)) (c : Site d L) (ℓ : Fin d → ℕ) (ψ : TJConf (Site d L) → H) : ℝ :=
  ∑ v ∈ boxIdx ℓ, ∑ j, if v j + 1 < ℓ j then
      ordCost s (boxPt c v) (boxPt c (v + Pi.single j 1)) ψ +
        ordCost s (boxPt c (v + Pi.single j 1)) (boxPt c v) ψ
    else 0

/-- Number of vacancies in the box. -/
def boxHoles (c : Site d L) (ℓ : Fin d → ℕ) (η : TJConf (Site d L)) : ℕ :=
  ((boxIdx ℓ).filter fun v => η (boxPt c v) = none).card

end Boxes

end HubbardCoexistence.Phys
