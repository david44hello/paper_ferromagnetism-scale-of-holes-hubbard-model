-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Boxes
public import HubbardCoexistence.Phys.Measurement.Defs
public import HubbardCoexistence.Phys.Plaquette
public import HubbardCoexistence.Phys.ExchangeDensity
public import HubbardCoexistence.Phys.Measurement.Assemble

/-! # Measuring the local exchange (Lemma 6.1) -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators

/-- Lemma 6.1 in the cube, with finitely many outcomes. A normalized one-vacancy state with kinetic
cost `k` yields weighted outcomes `ω`, each with a vacancy amplitude `v ω` and a reading `r ω i ≥ 0` of the
exchange density in every cell, such that the kinetic cost hardly grows, the readings are correct on
average, the vacancy sits in cells with small readings, and readings hardly exceed the maximal density. -/
theorem exchange_measurement (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (l m n : ℕ) (s : SignRule {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => m})
      (ψ : TJConf {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => m} → ℝ) (k : ℝ),
      2 ≤ l → l ≤ m → 1 ≤ n → SuppOn (fun η => (holes η).card = 1) ψ → nsq ψ = 1 →
      k = qf (tjHopMat s (regionGraph (latBox (0 : Fin d → ℤ) fun _ => m))) ψ + 2 * d →
      ∃ (N : ℕ) (v : Fin N → (Fin d → ℤ) →₀ ℝ) (r : Fin N → (Fin d → Fin (m + 1)) → ℝ),
        (∀ ω x, 0 ≤ v ω x) ∧ (∀ ω, (v ω).support ⊆ latBox 0 fun _ => m) ∧ (∀ ω i, 0 ≤ r ω i) ∧
        (∑ ω, ∑ x ∈ latBox (0 : Fin d → ℤ) (fun _ => m), v ω x ^ 2) = 1 ∧
        (∑ ω, latEnergy (v ω)) ≤ (Real.sqrt k + C * n / (l : ℝ) ^ d) ^ 2 ∧
        (∑ ω, ∑ x ∈ latBox (0 : Fin d → ℤ) (fun _ => m), v ω x ^ 2 * r ω (cellOf l m x)) ≤
          C * (l : ℝ) ^ 2 * k + C / n ∧
        ∀ i, (cellSites d l m i).Nonempty →
          |(∑ ω, (∑ x ∈ latBox (0 : Fin d → ℤ) (fun _ => m), v ω x ^ 2) * r ω i) -
              cellExchange d l m i ψ| ≤ C / n ∧
          (∑ ω, (∑ x ∈ latBox (0 : Fin d → ℤ) (fun _ => m), v ω x ^ 2) *
              max 0 (r ω i - exchangeDensity d)) ≤ C / n + C / l := by
  obtain ⟨C, hC, hcore⟩ := Measurement.measure_core d hd
  refine ⟨C, hC, fun l m n s ψ k hl hlm hn hψ h1 hk => ?_⟩
  obtain ⟨N, u, r, hu, hr, h2, h3, h4, h5⟩ := hcore l m n s ψ k (by omega) hlm hn hψ h1 hk
  have hsum : ∀ (ω : Fin N) (g : (Fin d → ℤ) → ℝ),
      ∑ x ∈ latBox (0 : Fin d → ℤ) (fun _ => m), Measurement.liftS _ (u ω) x ^ 2 * g x =
        ∑ x : {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => m}, u ω x ^ 2 * g x.1 := by
    intro ω g
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun x _ => by rw [Measurement.liftS_mem]
  have hsum1 : ∀ ω : Fin N,
      ∑ x ∈ latBox (0 : Fin d → ℤ) (fun _ => m), Measurement.liftS _ (u ω) x ^ 2 =
        ∑ x : {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => m}, u ω x ^ 2 := by
    intro ω
    simpa only [mul_one] using hsum ω fun _ => 1
  refine ⟨N, fun ω => Measurement.liftS _ (u ω), r, fun ω => Measurement.liftS_nonneg (hu ω),
    fun ω => Measurement.liftS_support _, hr, ?_, h3, ?_, fun i hi => ?_⟩
  · simp_rw [hsum1]; exact h2
  · simp_rw [fun ω => hsum ω fun x => r ω (cellOf l m x)]; exact h4
  · simp_rw [hsum1]; exact h5 i hi

end HubbardCoexistence.Phys
