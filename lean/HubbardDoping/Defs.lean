-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Definitions that only the older library uses -/

@[expose] public section

noncomputable section

/-! ## The trace inequality of the older library -/

namespace HubbardDoping

section TracePart

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory

/-! ### The Hilbert space `ℓ²(ℤ^d)` and its operators -/

/-- The Hilbert space `ℓ²(ℤ^d)`. -/
abbrev LatSpace (d : ℕ) : Type := lp (fun _ : Fin d → ℤ => ℂ) 2

/-- The unit vector at the site `x`. -/
def latDelta {d : ℕ} (x : Fin d → ℤ) : LatSpace d := lp.single 2 x (1 : ℂ)

/-- A shifted square summable function is square summable. -/
lemma memℓp_shift {d : ℕ} (g : LatSpace d) (e : Fin d → ℤ) : Memℓp (fun x => g (x + e)) 2 := by
  have h := lp.memℓp g
  rw [memℓp_gen_iff (by norm_num)] at h ⊢
  exact h.comp_injective (add_left_injective e)

/-- The shift `(S g)(x) = g (x + e)`, as a linear map. -/
def shiftLin {d : ℕ} (e : Fin d → ℤ) : LatSpace d →ₗ[ℂ] LatSpace d where
  toFun g := ⟨fun x => g (x + e), memℓp_shift g e⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The shift is bounded. -/
lemma shiftLin_bound {d : ℕ} (e : Fin d → ℤ) : ∃ B, ∀ g : LatSpace d, ‖shiftLin e g‖ ≤ B * ‖g‖ := by
  refine ⟨1, fun g => ?_⟩
  rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  refine le_of_eq ?_
  congr 1
  exact (Equiv.addRight e).tsum_eq fun x => ‖g x‖ ^ (2 : ℝ≥0∞).toReal

/-- The product of a bounded and a square summable function is square summable. -/
lemma memℓp_mul {d : ℕ} (V : (Fin d → ℤ) → ℂ) (hV : ∃ B, ∀ x, ‖V x‖ ≤ B) (g : LatSpace d) :
    Memℓp (fun x => V x * g x) 2 := by
  obtain ⟨B, hB⟩ := hV
  have h := lp.memℓp g
  rw [memℓp_gen_iff (by norm_num)] at h ⊢
  refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_) (h.mul_left (B ^ 2))
  have h0 := hB x
  simp only [Complex.norm_mul, ENNReal.toReal_ofNat, Real.rpow_ofNat, mul_pow]
  gcongr

/-- Multiplication by a bounded function, as a linear map. -/
def mulLin {d : ℕ} (V : (Fin d → ℤ) → ℂ) (hV : ∃ B, ∀ x, ‖V x‖ ≤ B) : LatSpace d →ₗ[ℂ] LatSpace d where
  toFun g := ⟨fun x => V x * g x, memℓp_mul V hV g⟩
  map_add' f g := lp.ext (funext fun x => mul_add (V x) (f x) (g x))
  map_smul' z g := lp.ext (funext fun x => mul_left_comm (V x) z (g x))

/-- Multiplication by a bounded function is a bounded operator. -/
lemma mulLin_bound {d : ℕ} (V : (Fin d → ℤ) → ℂ) (hV : ∃ B, ∀ x, ‖V x‖ ≤ B) :
    ∃ B, ∀ g, ‖mulLin V hV g‖ ≤ B * ‖g‖ := by
  obtain ⟨B, hB⟩ := id hV
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨B, fun g => ?_⟩
  refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s => ?_
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) g s
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h ⊢
  calc ∑ x ∈ s, ‖V x * g x‖ ^ 2 ≤ ∑ x ∈ s, B ^ 2 * ‖g x‖ ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h0 := hB x
        rw [norm_mul, mul_pow]
        gcongr
    _ = B ^ 2 * ∑ x ∈ s, ‖g x‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (B * ‖g‖) ^ 2 := by rw [mul_pow]; gcongr

/-- The covariant difference `(D_a g)(x) = g (x + e_a) - π_{x,a} g x`, with a phase on every bond in the direction
`a`. -/
def covDiff {d : ℕ} (π : Fin d → (Fin d → ℤ) → Circle) (a : Fin d) : LatSpace d →L[ℂ] LatSpace d :=
  (shiftLin (Pi.single a 1)).mkContinuousOfExistsBound (shiftLin_bound _) -
    (mulLin (fun x => (π a x : ℂ)) ⟨1, fun x => (Circle.norm_coe (π a x)).le⟩).mkContinuousOfExistsBound
      (mulLin_bound _ _)

/-- `T_a = D_a^* D_a`. -/
def covLap {d : ℕ} (π : Fin d → (Fin d → ℤ) → Circle) (a : Fin d) : LatSpace d →L[ℂ] LatSpace d :=
  ContinuousLinearMap.adjoint (covDiff π a) ∘L covDiff π a

section Calculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `φ(t) = Λ₀ t / (Λ₀ + t)`, for `Λ₀ > 0` and `t ≥ 0`. -/
def capFun (Λ₀ t : ℝ) : ℝ := Λ₀ * t / (Λ₀ + t)

/-- `φ(T)` for a bounded self-adjoint operator `T ≥ 0` and `Λ₀ > 0`, with the continuous functional calculus. -/
def capOp (Λ₀ : ℝ) (T : H →L[ℂ] H) : H →L[ℂ] H := cfc (capFun Λ₀) T

/-- `(A_-)^p` for a bounded self-adjoint operator `A` and `p > 0`, where `A_- ≥ 0` is its negative part. The operator in
the trace inequality is self-adjoint. -/
def negPow (p : ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H := cfc (fun t : ℝ => (max 0 (-t)) ^ p) A

end Calculus

/-- The operator `∑_a φ(T_a)` on `ℓ²(ℤ^d)`, for `Λ₀ > 0`. -/
def cappedKinetic {d : ℕ} (Λ₀ : ℝ) (π : Fin d → (Fin d → ℤ) → Circle) : LatSpace d →L[ℂ] LatSpace d :=
  ∑ a, capOp Λ₀ (covLap π a)

/-- Multiplication by a bounded real function on `ℓ²(ℤ^d)`. -/
def potential {d : ℕ} (V : (Fin d → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B) : LatSpace d →L[ℂ] LatSpace d :=
  (mulLin (fun x => (V x : ℂ)) (hV.imp fun _ h x =>
    ((Complex.norm_real (V x)).trans (Real.norm_eq_abs (V x))).trans_le (h x))).mkContinuousOfExistsBound
      (mulLin_bound _ _)

/-- The trace of a positive operator on `ℓ²(ℤ^d)`: the sum of its diagonal elements, possibly infinite. -/
def latTrace {d : ℕ} (A : LatSpace d →L[ℂ] LatSpace d) : ℝ≥0∞ :=
  ∑' x : Fin d → ℤ, ENNReal.ofReal (⟪latDelta x, A (latDelta x)⟫_ℂ).re

/-- For `γ ≥ 0`, the classical Lieb--Thirring constant `L_{γ,d} = Γ(γ+1) / ((4π)^{d/2} Γ(γ+1+d/2))`. -/
def ltConst (γ : ℝ) (d : ℕ) : ℝ :=
  Real.Gamma (γ + 1) / ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (γ + 1 + (d : ℝ) / 2))

/-- The matrix of the compression of `∑_a φ(T_a) - V` to `ℓ²(Ω)`, for `Λ₀ > 0`, where `T_a` is the operator on
`ℤ^d`. -/
def boxMatrix {d : ℕ} (Λ₀ : ℝ) (π : Fin d → (Fin d → ℤ) → Circle) (Ω : Finset (Fin d → ℤ)) (V : Ω → ℝ) :
    Matrix Ω Ω ℂ :=
  Matrix.of (fun x y => ⟪latDelta x.1, cappedKinetic Λ₀ π (latDelta y.1)⟫_ℂ) - Matrix.diagonal fun x => (V x : ℂ)

/-- The constant `R_d` of its corollary. -/
def ltRatio (d : ℕ) : ℝ :=
  2 * ((d : ℝ) + 2) ^ (1 / 2 : ℝ) / (3 * Real.sqrt 3) * (((d : ℝ) + 3) / (d + 2)) ^ (((d : ℝ) + 3) / 2) *
    (ltConst (3 / 2) d / ltConst 1 d)

/-- `Tr (M_-)^p` of a Hermitian matrix, for `p > 0`: the sum of `(max 0 (-λ))^p` over the eigenvalues. -/
def Trace.negMoment {N : Type*} [Fintype N] [DecidableEq N] (p : ℝ) {M : Matrix N N ℂ} (hM : M.IsHermitian) : ℝ :=
  ∑ k, (max 0 (-hM.eigenvalues k)) ^ p

end TracePart

section NumbersPart

open HubbardCoexistence

/-- `θ_2 = 2 (3/5)^{3/2}` and `θ_3 = (100/(27π))^{2/3} (3/5)^{1/3}`. -/
def theta : Dim → ℝ
  | .d2 => 2 * (3 / 5 : ℝ) ^ (3 / 2 : ℝ)
  | .d3 => (100 / (27 * Real.pi)) ^ (2 / 3 : ℝ) * (3 / 5 : ℝ) ^ (1 / 3 : ℝ)

/-- The positive solutions of `d θ_d q^{-2/d} + 2 q = d + 2`. -/
def qRoots (d : Dim) : Set ℝ :=
  {q : ℝ | 0 < q ∧ d.toReal * theta d * q ^ (-(2 / d.toReal)) + 2 * q = d.toReal + 2}

/-- The smaller solution `q_d^-`. -/
def qMinus (d : Dim) : ℝ := sInf (qRoots d)

/-- The larger solution `q_d^+`. -/
def qPlus (d : Dim) : ℝ := sSup (qRoots d)

end NumbersPart

end HubbardDoping
