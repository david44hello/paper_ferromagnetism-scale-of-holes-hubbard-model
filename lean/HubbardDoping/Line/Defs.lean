-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # Functions on a cycle with phases on the bonds -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Line

open scoped BigOperators

variable {L : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The covariant difference `(D g)(n) = g (n + 1) - π n • g n` on the cycle `ZMod L`. The bond `(n, n+1)` is
named by its left end `n`. -/
def dif (π : ZMod L → ℂ) (g : ZMod L → E) (n : ZMod L) : E := g (n + 1) - π n • g n

/-- The sites that are ends of bonds in `D`. -/
def ends [NeZero L] (D : Finset (ZMod L)) : Finset (ZMod L) :=
  Finset.univ.filter fun n => n ∈ D ∨ n - 1 ∈ D

/-- The left ends of different bonds in `W` have distance at least `l`. -/
def Separated (l : ℕ) (W : Finset (ZMod L)) : Prop :=
  ∀ m ∈ W, ∀ n ∈ W, ∀ i : ℕ, i < l → n = m + (i : ZMod L) → n = m

end HubbardDoping.Line
