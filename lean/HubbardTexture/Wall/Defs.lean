-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Flip.Defs

/-! # Walls between cells (Appendix A.2)

The cells are `cellIdx l v`: every coordinate circle is divided into `L / l` intervals of length `l`, the last one longer. A
wall between two neighbouring cells is of weak type if no hole of `Y` lies in them, at most `κ² l²` of their sites are
flipped, and the angle of their directions is small. (The paper allows `κ² |D|` flipped sites. With `κ² l²` almost every
line through the two cells has no flipped site near it.) -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory

variable {L : ℕ} [NeZero L]

/-- `t(χ_D, χ_{D'}) = 1 - |⟨χ_D, χ_{D'}⟩|²` for the directions of two cells. -/
def cellAngle (ω : T3 L → Label (T3 L)) (I I' : T3 L) : ℝ := angle (dirVec (ω I).1) (dirVec (ω I').1)

/-- The wall between the neighbouring cells `I` and `I'` is of weak type. -/
def WeakWall (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (I I' : T3 L) : Prop :=
  (∀ z ∈ Y, cellIdx l v z ≠ I ∧ cellIdx l v z ≠ I') ∧ ((ω I).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 ∧
    ((ω I').2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 ∧ cellAngle ω I I' ≤ κ ^ 2

/-- A weak bond: a bond across a wall of weak type whose ends are not flipped. -/
def WeakB (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (a : Fin 3) (x : T3 L) : Prop :=
  cellIdx l v x ≠ cellIdx l v (x + ee a) ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω (x + ee a) ∧
    WeakWall κ l v Y ω (cellIdx l v x) (cellIdx l v (x + ee a))

/-- All other bonds are dropped. -/
def DropB (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (a : Fin 3) (x : T3 L) : Prop :=
  ¬freeBond l v ω a x ∧ ¬WeakB κ l v Y ω a x

/-- A marked site: it is not flipped, and it is an end of a dropped bond whose other end is not an isolated flipped site. -/
def Marked (b : ℕ) (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (x : T3 L) : Prop :=
  ¬Flipped l v ω x ∧ ∃ a,
    (DropB κ l v Y ω a x ∧ ¬(Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a))) ∨
    (DropB κ l v Y ω a (x - ee a) ∧ ¬(Flipped l v ω (x - ee a) ∧ Isolated b l v Y ω (x - ee a)))

/-- The length of the interval with the number `i` in the division of a coordinate circle. -/
def lenCell (l L i : ℕ) : ℕ := if i + 1 = L / l then L - (L / l - 1) * l else l

/-- The next cell in the direction `a`. -/
def nxtCell (l : ℕ) (I : T3 L) (a : Fin 3) : T3 L :=
  Function.update I a (if (I a).val + 1 < L / l then (((I a).val + 1 : ℕ) : ZMod L) else 0)

/-- The previous cell in the direction `a`. -/
def prvCell (l : ℕ) (I : T3 L) (a : Fin 3) : T3 L :=
  Function.update I a (if (I a).val = 0 then ((L / l - 1 : ℕ) : ZMod L) else (((I a).val - 1 : ℕ) : ZMod L))

/-- The coordinate of a site inside its cell. -/
def cellPos (l : ℕ) (v : T3 L) (a : Fin 3) (x : T3 L) : ℕ := (x a - v a).val - (cellIdx l v x a).val * l

/-- The site lies behind the plane in the middle of its cell. -/
def Behind (l : ℕ) (v : T3 L) (a : Fin 3) (x : T3 L) : Prop :=
  lenCell l L (cellIdx l v x a).val / 2 < cellPos l v a x

open Classical in
/-- The cell on the left side of the wall that is nearest to `x` in the direction `a`. -/
def wallL (l : ℕ) (v : T3 L) (a : Fin 3) (x : T3 L) : T3 L :=
  if Behind l v a x then cellIdx l v x else prvCell l (cellIdx l v x) a

/-- The distance `ℓ` of the planes in the middle of the cell `I` and of the next one. -/
def gapLen (l : ℕ) (I : T3 L) (a : Fin 3) : ℕ :=
  lenCell l L (I a).val - lenCell l L (I a).val / 2 + lenCell l L (nxtCell l I a a).val / 2

open Classical in
/-- The potential of equation (A.5): `V^a(x) = t(χ_D, χ_{D'}) / ℓ²` for the wall of `x` in the direction `a`, if it is of weak
type, and `0` otherwise. -/
def potV (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (a : Fin 3) (x : T3 L) : ℝ :=
  if WeakWall κ l v Y ω (wallL l v a x) (nxtCell l (wallL l v a x) a) then
    cellAngle ω (wallL l v a x) (nxtCell l (wallL l v a x) a) / (gapLen l (wallL l v a x) a : ℝ) ^ 2 else 0

end HubbardTexture
