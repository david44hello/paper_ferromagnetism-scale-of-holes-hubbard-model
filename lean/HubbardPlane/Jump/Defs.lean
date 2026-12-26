-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Noise.Main
public import HubbardPlane.Flip.Hops

/-! # The error terms in the proof of Proposition A.2

For the wall between the cells `D` and `D'` in the direction `a` the proof compares the amplitudes for the pairs of sites
`s ∈ D` and `s' = s + M e_a ∈ D'`, with a fixed distance `M` of about `δ³ l`. All error terms are sums over sites for one
label `ω`. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory

variable {L : ℕ} [NeZero L]

/-- The site `x + i e_a`. -/
def sh (a : Fin 2) (i : ℕ) (x : T2 L) : T2 L := x + Pi.single a (i : ZMod L)

/-- The change of the spin vector if the hole goes from `x` to `y` and the spin at `y` goes to `x`, for any two sites. -/
def longHop (g : T2 L → Cfg (T2 L) → ℂ) (x y : T2 L) (σ : Cfg (T2 L)) : ℂ := g y σ - g x (swapCfg x y σ)

/-- No hole of `Y` lies in the cell `I`, and at most `κ² l` of its sites are flipped. -/
def Quiet (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (I : T2 L) : Prop :=
  (∀ z ∈ Y, cellIdx l v z ≠ I) ∧ ((ω I).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ)

/-- The left side of the identity in Lemma D.2 for the hole at `z` and the spins at `s` and `s'`: the jump amplitude at `z`
and the two amplitudes with one more flipped spin. The coefficients are the components of `√2` times the singlet. -/
def singR (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (s s' z : T2 L) : ℂ :=
  jumpAmp l v Y g ω (cellIdx l v s) (cellIdx l v s') z +
  det2 (perp (dirVec (ω (cellIdx l v s)).1)) (dirVec (ω (cellIdx l v s')).1) * amplAt l v Y g (addFlip l v ω s) z +
  det2 (dirVec (ω (cellIdx l v s)).1) (perp (dirVec (ω (cellIdx l v s')).1)) * amplAt l v Y g (addFlip l v ω s') z

/-- `d^a_B(y) = f_{B+y}(y + e_a) - f_{B+y}(y - e_a)` of equation (4.3). -/
def dipM (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (y : T2 L) : ℂ :=
  amplAt l v Y g (addFlip l v ω y) (y + ee a) - amplAt l v Y g (addFlip l v ω y) (y - ee a)

/-- The line from `s - e_a` to `s' + e_a`, `s' = s + M e_a`, crosses one wall of weak type, between `s` and `s'`, and none of
its sites is flipped. -/
def LineOK (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (a : Fin 2) (M : ℕ) (s : T2 L) : Prop :=
  WeakWall κ l v Y ω (cellIdx l v s) (cellIdx l v (sh a M s)) ∧ cellIdx l v s ≠ cellIdx l v (sh a M s) ∧
    (∀ i ≤ M + 2, ¬Flipped l v ω (sh a i (s - ee a))) ∧
    ∃ k, 2 ≤ k ∧ k < M ∧ (∀ i ≤ k, cellIdx l v (sh a i (s - ee a)) = cellIdx l v s) ∧
      ∀ i, k < i → i ≤ M + 2 → cellIdx l v (sh a i (s - ee a)) = cellIdx l v (sh a M s)

open Classical in
/-- Differences of the amplitudes at two sites of one cell with distance at most `ρ`. -/
def errPair (ρ l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ x, ∑ x', if cellIdx l v x = cellIdx l v x' ∧ Near ρ x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x' then
    ‖amplAt l v Y g ω x' - amplAt l v Y g ω x‖ ^ 2 else 0

open Classical in
/-- Differences of the uncertainties `N_I` at two sites of one cell, for the cell itself and its two neighbours in the
direction `a`. -/
def errNoise (ρ l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ x, ∑ x', if cellIdx l v x = cellIdx l v x' ∧ Near ρ x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x' then
    ∑ I ∈ {cellIdx l v x, nxtCell l (cellIdx l v x) a, prvCell l (cellIdx l v x) a},
      (if Calm l v Y ω I then ‖nAmp l v Y g ω I x' - nAmp l v Y g ω I x‖ ^ 2 else 0) else 0

open Classical in
/-- The rest in Lemma D.2, for the holes at `s - e_a` and `s' + e_a`. -/
def errSing (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (M : ℕ)
    (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ s, if LineOK κ l v Y ω a M s then
    ‖singR l v Y g ω s (sh a M s) (s - ee a)‖ ^ 2 + ‖singR l v Y g ω s (sh a M s) (sh a M s + ee a)‖ ^ 2 else 0

open Classical in
/-- The dipoles at the sites inside of a cell. -/
def errDip (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ s, if ¬Flipped l v ω s ∧ cellIdx l v (s + ee a) = cellIdx l v s ∧ cellIdx l v (s - ee a) = cellIdx l v s ∧
      ¬Flipped l v ω (s + ee a) ∧ ¬Flipped l v ω (s - ee a) then ‖dipM l v Y g ω a s‖ ^ 2 else 0

/-- The phase of the wall between the cells of `s` and `s'`. -/
def cellPhase (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (s s' : T2 L) : ℂ :=
  wallPhase (dirVec (ω (cellIdx l v s)).1) (dirVec (ω (cellIdx l v s')).1)

open Classical in
/-- The change of the amplitude if the hole crosses the wall on a line, with a flipped spin at one end of the line. -/
def errCross (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (M : ℕ)
    (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ s, if LineOK κ l v Y ω a M s then
    ‖amplAt l v Y g (addFlip l v ω (sh a M s)) (sh a M s - ee a) -
      cellPhase l v ω s (sh a M s) * amplAt l v Y g (addFlip l v ω (sh a M s)) (s - ee a)‖ ^ 2 +
    ‖amplAt l v Y g (addFlip l v ω s) (sh a M s + ee a) -
      cellPhase l v ω s (sh a M s) * amplAt l v Y g (addFlip l v ω s) (s + ee a)‖ ^ 2 else 0

open Classical in
/-- The hole next to a flipped spin and the hole anywhere in the cell. -/
def errMean (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2)
    (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ s, if ¬Flipped l v ω s ∧ Quiet κ l v Y ω (cellIdx l v s) ∧ ¬Flipped l v ω (s - ee a) ∧
      cellIdx l v (s - ee a) = cellIdx l v s then
    ∑ y, (if cellIdx l v y = cellIdx l v s ∧ ¬Flipped l v ω y ∧ y ≠ s then
      ‖amplAt l v Y g (addFlip l v ω s) (s - ee a) - amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0) else 0

open Classical in
/-- The weight of a flipped spin next to the hole. -/
def errSelf (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2)
    (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ s, if ¬Flipped l v ω s then ‖amplAt l v Y g (addFlip l v ω s) (s - ee a)‖ ^ 2 else 0

open Classical in
/-- The weight of a flipped spin and the hole in the same cell. -/
def errWeight (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) : ℝ :=
  ∑ s, if ¬Flipped l v ω s ∧ Quiet κ l v Y ω (cellIdx l v s) then
    ∑ y, (if cellIdx l v y = cellIdx l v s ∧ y ≠ s then ‖amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0) else 0

/-- All errors, with their weights. -/
def errAll (δ κ : ℝ) (l M : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) : ℝ :=
  κ ^ 2 / ((l : ℝ) ^ 3 * M) * errPair (2 * l) l v Y g ω +
    ∑ a, (1 / ((l : ℝ) ^ 3 * M) * errNoise (2 * l) l v Y g a ω +
      1 / ((l : ℝ) * M) * (errSing κ l v Y g a M ω + errDip l v Y g a ω + errCross κ l v Y g a M ω) +
      1 / (l : ℝ) ^ 4 * errMean κ l v Y g a ω + 1 / (l : ℝ) ^ 6 * errSelf l v Y g a ω) +
    δ ^ 2 / (l : ℝ) ^ 4 * errWeight κ l v Y g ω

end HubbardPlane
