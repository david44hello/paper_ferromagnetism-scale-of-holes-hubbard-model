-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseSplit.Scaled
import Mathlib

/-! # Section 8: measuring all members of an ensemble -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Split

open scoped BigOperators

lemma sq_add_le {x y θ : ℝ} (hθ : 0 < θ) : (x + y) ^ 2 ≤ (1 + θ) * x ^ 2 + (1 + 1 / θ) * y ^ 2 := by
  have h : (1 + θ) * x ^ 2 + (1 + 1 / θ) * y ^ 2 - (x + y) ^ 2 = (θ * x - y) ^ 2 / θ := by
    field_simp; ring
  have h2 : 0 ≤ (θ * x - y) ^ 2 / θ := by positivity
  linarith

/-- The outcomes of the measurement of all members form one ensemble. -/
theorem measured_ensemble (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l q n : ℕ) (s : SignRule (Site d L)) (Φ : Fin n → TJConf (Site d L) → ℂ)
      (H : Fin n → ℕ), 1 ≤ l → 100 * l ≤ L → 1 ≤ q →
      (∀ ω, SuppOn (fun η => (holes η).card = H ω) (Φ ω)) → ∑ ω, nsq (Φ ω) = 1 →
      ∃ (n' : ℕ) (Ψ : Fin n' → TJConf (Site d L) → ℂ) (H' : Fin n' → ℕ)
        (r : Fin n' → (Fin d → Fin (L + 1)) → ℝ),
        (∀ ω, SuppOn (fun η => (holes η).card = H' ω) (Ψ ω)) ∧ (∀ ω i, 0 ≤ r ω i) ∧
        (∀ f : ℕ → ℝ, ∑ ω, f (H' ω) * nsq (Ψ ω) = ∑ ω, f (H ω) * nsq (Φ ω)) ∧
        (∀ θ : ℝ, 0 < θ → (∑ ω, kin s (torusGraph d L) (Ψ ω)) ≤
          (1 + θ) * (∑ ω, kin s (torusGraph d L) (Φ ω)) +
            (1 + 1 / θ) * (C * q / (l : ℝ) ^ d) ^ 2 * ∑ ω, (H ω : ℝ) * nsq (Φ ω)) ∧
        (∑ ω, ∑ i, cellSinglets l i (Ψ ω) = ∑ ω, ∑ i, cellSinglets l i (Φ ω)) ∧
        (∑ ω, ∑ i, |cellSinglets l i (Ψ ω) - r ω i * (cellCard d L l i * nsq (Ψ ω))| ≤
          C / q * (L : ℝ) ^ d) ∧
        (∑ ω, ∑ x, vacProb x (Ψ ω) * r ω (torCell l x) ≤
          C * (l : ℝ) ^ 2 * (∑ ω, kin s (torusGraph d L) (Φ ω)) +
            C / q * ∑ ω, (H ω : ℝ) * nsq (Φ ω)) ∧
        ∀ (x : Site d L) (W : Window d) (σ τ : W → Fin 2),
          (Function.Injective fun i : W => toTorus L i.1) →
          ‖∑ ω, windowMat (Ψ ω) x W σ τ - ∑ ω, windowMat (Φ ω) x W σ τ‖ ≤
            C * W.card * q / (l : ℝ) ^ d := by
  obtain ⟨C, hC, H0⟩ := torus_measurement d hd
  refine ⟨C, hC, fun L _ l q n s Φ H hl hL hq hs hn => ?_⟩
  choose nn ΨΨ rr h1 h2 h3 h4 h5 h6 h7 h8 using
    fun ω => H0 L l q (H ω) s (Φ ω) hl hL hq (hs ω)
  let e : (Σ i : Fin n, Fin (nn i)) ≃ Fin (∑ i, nn i) := finSigmaFinEquiv
  have key : ∀ {M : Type} [AddCommMonoid M] (F : (i : Fin n) → Fin (nn i) → M),
      ∑ j, F (e.symm j).1 (e.symm j).2 = ∑ i, ∑ j, F i j := by
    intro M _ F
    rw [e.symm.sum_comp fun p => F p.1 p.2, Fintype.sum_sigma]
  refine ⟨_, fun j => ΨΨ (e.symm j).1 (e.symm j).2, fun j => H (e.symm j).1,
    fun j => rr (e.symm j).1 (e.symm j).2, fun j => h1 _ _, fun j => h2 _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    rw [key fun i j => f (H i) * nsq (ΨΨ i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, h3]
  · intro θ hθ
    rw [key fun i j => kin s (torusGraph d L) (ΨΨ i j), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => (h4 i).trans ((sq_add_le hθ).trans (le_of_eq ?_))
    rw [Real.sq_sqrt (kin_nonneg s _), mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg _))]
    ring
  · rw [key fun i j => ∑ a, cellSinglets l a (ΨΨ i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => h5 i a
  · rw [key fun i j => ∑ a, |cellSinglets l a (ΨΨ i j) - rr i j a * (cellCard d L l a * nsq (ΨΨ i j))|]
    calc _ ≤ ∑ i, C / q * (L : ℝ) ^ d * nsq (Φ i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_comm]
          simp_rw [← mul_assoc]
          refine (Finset.sum_le_sum fun a _ => h6 i a).trans (le_of_eq ?_)
          rw [← Finset.sum_mul, ← Finset.mul_sum, sum_cellCard]
      _ = C / q * (L : ℝ) ^ d := by rw [← Finset.mul_sum, hn, mul_one]
  · rw [key fun i j => ∑ x, vacProb x (ΨΨ i j) * rr i j (torCell l x), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => h7 i
  · intro x W σ τ hW
    rw [key fun i j => windowMat (ΨΨ i j) x W σ τ, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h8 i x W σ τ hW).trans (le_of_eq ?_))
    rw [← Finset.mul_sum, hn, mul_one]

end HubbardCoexistence.Phys.Split
