-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Line.Defs
public import HubbardTexture.Pair.Lattice

/-! # The bounded form on `ℤ³` -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin (ip)
open scoped Matrix

/-- Sites of `ℤ³`. -/
abbrev Z3 : Type := Fin 3 → ℤ

/-- `s e_a`. -/
def stepZ (s : ℕ) (a : Fin 3) : Z3 := Pi.single a (s : ℤ)

/-- `⟨v, (α + θ P) v⟩` for a projection `P` of `ℂ²`. -/
def formP (P : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : ℝ := alpha0 * sq2 v + theta0 * sq2 (P *ᵥ v)

/-- `𝒬_{s,a}[F]` of equation (A.6), for functions `F` of finite support. -/
def latQ (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (F : Z3 → Fin 2 → ℂ) (a : Fin 3) (s : ℕ) : ℝ :=
  1 / (2 * (s : ℝ) ^ 2) * ∑' x, (formP (P x) (F (x + stepZ s a) - F x) + formP (P (x + stepZ s a)) (F (x + stepZ s a) - F x))

/-- The bounded form `𝒬̄[F] = ∑_a ∫ 𝒬_{s,a}[F] dν(s)`. -/
def latQbar (n₀ s₀ : ℕ) (P : Z3 → Matrix (Fin 2) (Fin 2) ℂ) (F : Z3 → Fin 2 → ℂ) : ℝ :=
  ∑ a, scaleAvg n₀ s₀ (latQ P F a)

/-- The weight `w(p) = ∑_a ∫ (2 - 2 cos s p_a) / s² dν(s)` of Lemma A.3, at the momentum `p = 2π t`. -/
def latW (n₀ s₀ : ℕ) (t : TorMom 3) : ℝ :=
  ∑ a, scaleAvg n₀ s₀ fun s => ‖(UnitAddTorus.mFourier (stepZ s a) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2

end HubbardTexture
