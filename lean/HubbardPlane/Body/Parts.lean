-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.Defs
public import HubbardPlane.Body.FlipStep
public import HubbardPlane.Noise.Main

/-! # The parts of the energy for one label (Appendix A.7)

`FlipMap` collects what Lemma 4.2 says about the linear map `M`. `rawSize`, `rawFree` and `rawWeak` are the three sums over the uncertainties
`N_D` before the map `M` is applied. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body

variable {L : ℕ} [NeZero L]

/-- The cell `D` itself, and its neighbours in the four directions. -/
def nbr (l : ℕ) (D : T2 L) : Option (Fin 2 × Bool) → T2 L
  | none => D
  | some (a, false) => prvCell l D a
  | some (a, true) => nxtCell l D a

open Classical in
/-- The properties of the linear map `M` of Lemma 4.2. -/
structure FlipMap (δ : ℝ) (b : ℕ) (Cb : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L))
    (M : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ)) : Prop where
  near : ∀ β x, M β x ≠ β x → ∃ y, Flipped l v ω y ∧ Isolated b l v Y ω y ∧ Near (b - 1) y x
  energy : ∀ β : T2 L → ℂ, (∀ y, Flipped l v ω y → β y = 0) →
    (1 - δ) * freeStarE b l v Y ω (M β) + (1 - δ) * kap0 * dipE b l v Y ω β ≤ freeE l v ω β
  cube : ∀ β : T2 L → ℂ, (∀ y, Flipped l v ω y → β y = 0) → ∀ y, Flipped l v ω y → Isolated b l v Y ω y →
    ∑ x, (if Near b y x then ‖M β x - β x‖ ^ 2 else 0) ≤ δ / b * ∑ x, (if Near b y x then ‖β x‖ ^ 2 else 0) +
      Cb * ∑ a, ∑ x, if Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0

open Classical in
/-- The size of the uncertainties of the cell of `x` and of its neighbours. -/
def rawSize (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (N : T2 L → T2 L → ℂ) : ℝ :=
  ∑ x, ∑ k, if Calm l v Y ω (nbr l (cellIdx l v x) k) then ‖N (nbr l (cellIdx l v x) k) x‖ ^ 2 else 0

open Classical in
/-- Their changes on the free bonds. -/
def rawFree (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (N : T2 L → T2 L → ℂ) : ℝ :=
  ∑ a, ∑ x, ∑ k, if Calm l v Y ω (nbr l (cellIdx l v x) k) ∧ freeBond l v ω a x then
    ‖N (nbr l (cellIdx l v x) k) (x + ee a) - N (nbr l (cellIdx l v x) k) x‖ ^ 2 else 0

open Classical in
/-- Their changes on the weak bonds. -/
def rawWeak (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (N : T2 L → T2 L → ℂ) : ℝ :=
  ∑ a, ∑ x, ∑ e : Bool, if WeakB κ l v Y ω a x then
    ‖N (cellIdx l v (if e then x + ee a else x)) (x + ee a) -
      bondPhase l v ω a x * N (cellIdx l v (if e then x + ee a else x)) x‖ ^ 2 else 0

end HubbardPlane
