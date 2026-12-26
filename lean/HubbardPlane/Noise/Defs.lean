-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Wall.Defs

/-! # The uncertainty of the direction of a cell (Section 6)

`nAmp l v Y g ω I x` is the function `N_D(x)` of equation (6.1) for the cell `D` with the name `I`, and `jumpAmp` is `J_{DD'}(x)` of
equation (6.3). The vector `perp χ` is `-χ^⊥` in the notation of the paper. This changes the sign of `N_D` and of the amplitudes with one
more flipped site together, so that the formulas keep their form. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory
open scoped ComplexConjugate Matrix

/-- The lowering operator `S^-_A` for the direction `χ`: it maps `χ` to `perp χ` at one site of `A` at a time. -/
def lowerOp {V : Type} [Fintype V] [DecidableEq V] (A : Finset V) (χ : Fin 2 → ℂ) : Op V :=
  ∑ y ∈ A, siteOp y (Matrix.vecMulVec (perp χ) (star χ))

/-- `(2j)⁻¹ S^-_A b_{χ,B}` with `2j = |A| - 2 |B|`. (For `2j = 0` it is zero.) -/
def lowVec {V : Type} [Fintype V] [DecidableEq V] (A : Finset V) (p : Label V) : Cfg V → ℂ :=
  ((A.card - 2 * p.2.card : ℕ) : ℂ)⁻¹ • (lowerOp A (dirVec p.1) *ᵥ cellVec A p)

variable {L : ℕ} [NeZero L]

/-- `N_D(x)` of equation (6.1), for the cell `D` with the name `I`: the amplitude with `(2j)⁻¹ S^- b` in place of `b` in this cell. -/
def nAmp (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (I x : T2 L) : ℂ :=
  ∑ σ : Cfg (T2 L), conj (lowVec (cellSites (cellIdx l v) (insert x Y) I) (ω I) σ *
    ∏ k ∈ Finset.univ.erase I, cellVec (cellSites (cellIdx l v) (insert x Y) k) (ω k) σ) * g x σ

/-- The determinant of two vectors. -/
def det2 (χ χ' : Fin 2 → ℂ) : ℂ := χ 0 * χ' 1 - χ 1 * χ' 0

/-- `J_{DD'}(x)` of equation (6.3), for the cells with the names `I` and `I'`. The coefficients have the absolute values `t^{1/2}`,
`(1 - t)^{1/2}` and `(1 - t)^{1/2}`. -/
def jumpAmp (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (I I' x : T2 L) : ℂ :=
  det2 (dirVec (ω I).1) (dirVec (ω I').1) * amplAt l v Y g ω x +
  det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1) * nAmp l v Y g ω I x +
  det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)) * nAmp l v Y g ω I' x

open Classical in
/-- The energy of the jumps for one label: `ℓ⁻² |J_{DD'}(x)|²` for the wall of `x` in the direction `a`, if it is of weak type. -/
def jumpE (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (x : T2 L) : ℝ :=
  if WeakWall κ l v Y ω (wallL l v a x) (nxtCell l (wallL l v a x) a) then
    ‖jumpAmp l v Y g ω (wallL l v a x) (nxtCell l (wallL l v a x) a) x‖ ^ 2 / (gapLen l (wallL l v a x) a : ℝ) ^ 2 else 0

open Classical in
/-- The energy on a weak bond, for the amplitudes. -/
def weakE (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (x : T2 L) : ℝ :=
  if WeakB κ l v Y ω a x then ‖amplAt l v Y g ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y g ω x‖ ^ 2 else 0

end HubbardPlane
