-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Limit.Defs
public import HubbardPlane.Noise.Defs
public import HubbardPlane.Flip.Isolate

/-! # The bounded form on the torus, and the energies for one label (Appendices A.4 and A.7)

`g` stands for the amplitude `M f_ω` and `N I` for `M N_D`, where `I` is the name of the cell `D`. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body
open scoped ComplexConjugate Matrix

variable {L : ℕ} [NeZero L]

/-- `|χ⟩⟨χ|`. -/
def chiP (χ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec χ (star χ)

/-- `𝒬_{s,a}[F]` on the torus, for the projections `|χ(x)⟩⟨χ(x)|`. -/
def torQ (δ : ℝ) (χ F : T2 L → Fin 2 → ℂ) (a : Fin 2) (s : ℕ) : ℝ :=
  1 / (s : ℝ) ^ 2 * ∑ x, formXY δ (chiP (χ x)) (chiP (χ (x + Pi.single a (s : ZMod L)))) (F (x + Pi.single a (s : ZMod L)) - F x)

/-- `𝒬̄[F] = ∑_a ∫ 𝒬_{s,a}[F] dν(s)` on the torus. -/
def torQbar (δ : ℝ) (n₀ s₀ : ℕ) (χ F : T2 L → Fin 2 → ℂ) : ℝ := ∑ a, scaleAvg n₀ s₀ (torQ δ χ F a)

/-- The complex conjugate of the direction of the cell of `x`. -/
def cbar (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (x : T2 L) (i : Fin 2) : ℂ := conj (dirVec (ω (cellIdx l v x)).1 i)

/-- `J_{DD'}(x)` for given functions `g` and `N`. For `g = f_ω` and `N = N_D` it is `jumpAmp`. -/
def jumpOf (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ) (N : T2 L → T2 L → ℂ) (I I' x : T2 L) : ℂ :=
  det2 (dirVec (ω I).1) (dirVec (ω I').1) * g x + det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1) * N I x +
    det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)) * N I' x

/-- The two cells at the wall that is nearest to `x` in the direction `a`. -/
def wallCell (l : ℕ) (v : T2 L) (a : Fin 2) (x : T2 L) (e : Bool) : T2 L :=
  if e then nxtCell l (wallL l v a x) a else wallL l v a x

open Classical in
/-- The energy of the jumps `∑_walls ℓ⁻² ∑_{x ∈ I_{DD'}} |J_{DD'}(x)|²` for given functions `g` and `N`. -/
def jumpSum (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ) (N : T2 L → T2 L → ℂ) : ℝ :=
  ∑ a, ∑ x, if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) then
    ‖jumpOf ω g N (wallCell l v a x false) (wallCell l v a x true) x‖ ^ 2 / (gapLen l (wallL l v a x) a : ℝ) ^ 2 else 0

open Classical in
/-- The energy on the weak bonds. -/
def weakSum (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ) : ℝ :=
  ∑ a, ∑ x, if WeakB κ l v Y ω a x then ‖g (x + ee a) - bondPhase l v ω a x * g x‖ ^ 2 else 0

open Classical in
/-- The weight of the marked sites. -/
def markSum (b : ℕ) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ) : ℝ :=
  ∑ x, if Marked b κ l v Y ω x then ‖g x‖ ^ 2 else 0

/-- A bond of `free*`: a free bond, or a bond at an isolated flipped site. -/
def StarB (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L) : Prop :=
  freeBond l v ω a x ∨ (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨ (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a))

open Classical in
/-- The noise `𝒩` of equation (A.7), without the values in the middle of the cells: the size of `N_D` at the walls of weak type, and its
changes on the bonds. -/
def noiseSum (b : ℕ) (κ : ℝ) (l s₀ : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (N : T2 L → T2 L → ℂ) : ℝ :=
  1 / ((s₀ : ℝ) * l) * (∑ a, ∑ x, ∑ e : Bool, if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) then
      ‖N (wallCell l v a x e) x‖ ^ 2 else 0) +
    (∑ a, ∑ x, ∑ e : Bool, if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) ∧ StarB b l v Y ω a x then
      ‖N (wallCell l v a x e) (x + ee a) - N (wallCell l v a x e) x‖ ^ 2 else 0) +
    1 / (l : ℝ) * (∑ a, ∑ x, ∑ e : Bool, if WeakB κ l v Y ω a x then
      ‖N (cellIdx l v (if e then x + ee a else x)) (x + ee a) -
        bondPhase l v ω a x * N (cellIdx l v (if e then x + ee a else x)) x‖ ^ 2 else 0)

end HubbardPlane
