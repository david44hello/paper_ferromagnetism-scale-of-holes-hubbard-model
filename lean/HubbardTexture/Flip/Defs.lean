-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Body.Cells
public import HubbardDoping.Body.Reduce
public import HubbardTexture.Limit.Defs

/-! # Flipped spins (Section 4): isolated sites, dipoles, and hops onto flipped sites

The amplitude for a label `ω` is `amplAt l v Y g ω x`, where `Y` are the other holes and `x` is the position of the hole. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory

/-- The torus `(ℤ/Lℤ)³`. -/
abbrev T3 (L : ℕ) : Type := Tor 3 L

variable {L : ℕ} [NeZero L]

/-- The unit vector `e_a`. -/
abbrev ee (a : Fin 3) : T3 L := Pi.single a 1

/-- The site `y` belongs to the set `B_D` of its cell. -/
def Flipped (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (y : T3 L) : Prop := y ∈ (ω (cellIdx l v y)).2

/-- The label with the additional flipped site `y`. -/
def addFlip (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (y : T3 L) : T3 L → Label (T3 L) :=
  Function.update ω (cellIdx l v y) ((ω (cellIdx l v y)).1, insert y (ω (cellIdx l v y)).2)

/-- `y` is isolated from the flipped sites: all sites within distance `2b` of `y` belong to the cell of `y`, carry no hole of
`Y`, and are not flipped, apart from `y` itself. -/
def Isolated (b l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (y : T3 L) : Prop :=
  ∀ z, Near (2 * b) y z → cellIdx l v z = cellIdx l v y ∧ z ∉ Y ∧ (z ≠ y → ¬Flipped l v ω z)

open Classical in
/-- The energy on the free bonds inside the cells. -/
def freeE (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ) : ℝ :=
  ∑ a, ∑ x, if freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0

open Classical in
/-- `∑_y ∑_a |β(y + e_a) - β(y - e_a)|²` over the isolated flipped sites. -/
def dipE (b l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ) : ℝ :=
  ∑ y, if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ a, ‖β (y + ee a) - β (y - ee a)‖ ^ 2 else 0

/-- `m^a_B(y) = ½ (f_{B+y}(y + e_a) + f_{B+y}(y - e_a))` of equation (4.2). -/
def meanM (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (ω : T3 L → Label (T3 L)) (a : Fin 3)
    (y : T3 L) : ℂ :=
  (amplAt l v Y g (addFlip l v ω y) (y + ee a) + amplAt l v Y g (addFlip l v ω y) (y - ee a)) / 2

open Classical in
/-- The integrand of `G` in equation (4.3): `∑_{y,a} |m^a_B(y + e_a) - m^a_B(y)|²` over the `y` such that `y` and `y + e_a` do not
belong to `B` and are isolated from `B`. -/
def gradM (b l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (ω : T3 L → Label (T3 L)) : ℝ :=
  ∑ a, ∑ y, if ¬Flipped l v ω y ∧ ¬Flipped l v ω (y + ee a) ∧ Isolated b l v Y ω y ∧ Isolated b l v Y ω (y + ee a) then
    ‖meanM l v Y g ω a (y + ee a) - meanM l v Y g ω a y‖ ^ 2 else 0

/-- A lower bound for `κ₀ = (1 - γ) / (2γ)`, from `γ < 0.2099`. -/
def kap0 : ℝ := 0.7901 / 0.4198

/-- A lower bound for `α₃ = κ₀ / (1 + κ₀) = (1 - γ) / (1 + γ)`. It is larger than `0.653`. -/
def alpha3 : ℝ := 0.7901 / 1.2099

end HubbardTexture
