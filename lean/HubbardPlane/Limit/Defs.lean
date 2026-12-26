-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Defs
public import HubbardPlane.Line.Defs
public import HubbardTexture.Pair.Lattice

/-! # The bounded form on `ℤ²` (Appendix A.5) -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardTexture (TorMom)
open scoped Matrix

/-- Sites of `ℤ²`. -/
abbrev Z2 : Type := Fin 2 → ℤ

/-- `s e_a`. -/
def stepZ (s : ℕ) (a : Fin 2) : Z2 := Pi.single a (s : ℤ)

/-- `‖P - P'‖² = 1 - tr P P'` for two projections of rank one. -/
def projDist (P P' : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := 1 - (P * P').trace.re

open Classical in
/-- `⟨v, A v⟩` with the matrix `A` of equation (A.10): `A = α + (θ / 2) (P + P')` if `‖P - P'‖ ≤ δ`, and `A = 1` otherwise. -/
def formXY (δ : ℝ) (P P' : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : ℝ :=
  if projDist P P' ≤ δ ^ 2 then alpha0 * sq2 v + theta0 / 2 * (sq2 (P *ᵥ v) + sq2 (P' *ᵥ v)) else sq2 v

/-- `𝒬_{s,a}[F]` of Appendix A.5, for functions `F` of finite support. -/
def latQ (δ : ℝ) (P : Z2 → Matrix (Fin 2) (Fin 2) ℂ) (F : Z2 → Fin 2 → ℂ) (a : Fin 2) (s : ℕ) : ℝ :=
  1 / (s : ℝ) ^ 2 * ∑' x, formXY δ (P x) (P (x + stepZ s a)) (F (x + stepZ s a) - F x)

/-- The bounded form `𝒬̄[F] = ∑_a ∫ 𝒬_{s,a}[F] dν(s)` of equation (A.11). -/
def latQbar (δ : ℝ) (n₀ s₀ : ℕ) (P : Z2 → Matrix (Fin 2) (Fin 2) ℂ) (F : Z2 → Fin 2 → ℂ) : ℝ :=
  ∑ a, scaleAvg n₀ s₀ (latQ δ P F a)

/-- The weight `w(p) = ∑_a ∫ (2 - 2 cos s p_a) / s² dν(s)` of Lemma A.4, at the momentum `p = 2π t`. -/
def latW (n₀ s₀ : ℕ) (t : TorMom 2) : ℝ :=
  ∑ a, scaleAvg n₀ s₀ fun s => ‖(UnitAddTorus.mFourier (stepZ s a) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2

end HubbardPlane
