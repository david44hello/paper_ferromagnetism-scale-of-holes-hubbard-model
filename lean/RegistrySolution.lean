-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro

/-!
# RegistrySolution — Proved Statements Matching `RegistryChallenge.lean`

Exports the 5 compared statements of `RegistryChallenge.lean` (Theorems 1.1 and 1.2)
in `namespace HubbardFerro` with identical fully-qualified names and definitionally equal types,
proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

noncomputable section

namespace HubbardFerro

open Filter Topology MeasureTheory HubbardCoexistence
open HubbardTexture (TorMom Mom)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

theorem theorem_1_1_finiteU (d : Dim)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (U : ℕ → ℝ) (hU : ∀ n, 0 < U n) (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hground : ∀ n, IsHubbardGround d (L n) (U n) (h n) (ρ n))
    (hδ : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0))
    (hLδ : Tendsto (fun n => (L n : ℝ) * (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal)) atTop atTop)
    (hc_lim : (∃ c : ℝ, rhoStarConst d ≤ c ∧
      Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop (𝓝 c)) ∨
      Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop atTop)
    (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ y : Site d.toNat (L n), 0 < torusDist y →
        torusDist y ≤ ℓ * (holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal) →
        |(1 / 4 : ℝ) - avgSpinDot (ρ n) y| ≤ ε :=
  HubbardFerro.Assembly.theorem_1_1_finiteU_proved d L hL U hU h hh ρ hground hδ hLδ hc_lim ℓ hℓ

theorem theorem_1_1_infU (d : Dim)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hground : ∀ n, IsInfUGround d (L n) (h n) (ρ n))
    (hδ : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0))
    (hLδ : Tendsto (fun n => (L n : ℝ) * (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal)) atTop atTop)
    (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ y : Site d.toNat (L n), 0 < torusDist y →
        torusDist y ≤ ℓ * (holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal) →
        |(1 / 4 : ℝ) - avgSpinDot (ρ n) y| ≤ ε :=
  HubbardFerro.Assembly.theorem_1_1_infU_proved d L hL h hh ρ hground hδ hLδ ℓ hℓ

theorem theorem_1_1_iterated (d : Dim) (ℓ ζ : ℝ) (hℓ : 0 < ℓ) (hζ : 0 < ζ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ U : ℝ, 0 < δ → δ ≤ δ₀ →
      4 * (1 + ζ) * (rhoStarConst d / δ) ^ ((d.toReal + 2) / d.toReal) ≤ U →
      ∃ (r : ℝ) (L₀ : ℕ), 0 < r ∧ ∀ (L : ℕ) [NeZero L] (h : ℕ)
        (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
        IsEvenTorusSize L → L₀ ≤ L → h ≤ torusSites d L →
        |holeDensity d L h - δ| ≤ r * δ →
        IsHubbardGround d L U h ρ →
        ∀ y : Site d.toNat L, 0 < torusDist y →
          torusDist y ≤ ℓ * δ ^ (-(1 : ℝ) / d.toReal) →
          (1 / 4 : ℝ) - ζ ≤ avgSpinDot ρ y :=
  HubbardFerro.Assembly.theorem_1_1_iterated_proved d ℓ ζ hℓ hζ

private lemma fermiEnergy_pos (d : Dim) {c : ℝ} (hc : 0 < c) : 0 < fermiEnergy d c := by
  unfold fermiEnergy
  split_ifs
  · cases d with
    | d2 =>
      have ha : 0 < exchangeDensity 2 :=
        (HubbardCoexistence.Phys.exchange_density_tendsto 2 (by decide)).2
      unfold kappaConst fermiL1 unitBallVol; norm_num [Dim.toNat, Dim.toReal]; positivity
    | d3 =>
      have ha : 0 < exchangeDensity 3 :=
        (HubbardCoexistence.Phys.exchange_density_tendsto 3 (by decide)).2
      unfold kappaConst fermiL1 unitBallVol; norm_num [Dim.toNat, Dim.toReal]; positivity
  · cases d <;> (unfold unitBallVol; norm_num [Dim.toNat, Dim.toReal]; positivity)

private lemma fermiEnergyInf_pos (d : Dim) : 0 < fermiEnergyInf d := by
  cases d <;> (unfold fermiEnergyInf unitBallVol; norm_num [Dim.toNat, Dim.toReal]; positivity)

theorem theorem_1_2 (d : Dim) (c : ℝ) (hc : 0 < c)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (U : ℕ → ℝ) (hU : ∀ n, 0 < U n) (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (η : ℕ → ℝ) (hη : Tendsto (fun n => η n / ((torusSites d (L n) : ℝ) * exchangeJ (U n))) atTop (𝓝 0))
    (hstate : (∀ n, IsHubbardGround d (L n) (U n) (h n) (ρ n)) ∨
      (∀ n, IsNearTJGround d (L n) (U n) (h n) (η n) (ρ n)))
    (hR : Tendsto (fun n => polaronR d (U n)) atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop)
    (hc_lim : Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop (𝓝 c))
    (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hp0 : 0 ≤ ferroFrac d c) (hp1 : ferroFrac d c ≤ 1)
    (hpos : ∀ n, (ρ n).IsPositive) (htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
    (hRpos : ∀ n, 0 < polaronR d (U n)) :
    ∃! μ_dpp : ProbabilityMeasure (PointConfig d.toNat ℓ),
      IsDeterminantalProcess d (fermiEnergy d c) ℓ μ_dpp ∧
      Tendsto (fun n => holeProcessLaw d (L n) (polaronR d (U n)) ℓ (hRpos n) (ρ n) (hpos n) (htr n))
        atTop (𝓝 (mixEmpty (ferroFrac d c) hp0 hp1 μ_dpp)) ∧
      ferroFrac d c ≤ Filter.liminf (fun n => avgBoxSpinNorm d (L n) (polaronR d (U n)) ℓ (ρ n)) atTop ∧
      Tendsto (fun n => avgEventASpinNorm d (L n) (polaronR d (U n)) ℓ (ρ n) -
        avgEventAProb d (L n) (polaronR d (U n)) ℓ (ρ n)) atTop (𝓝 0) := by
  obtain ⟨μ, hμ, huniq⟩ :=
    HubbardFerro.Holes.dpp_exists_unique_proved d (fermiEnergy d c) ℓ (fermiEnergy_pos d hc) hℓ
  have hmain := HubbardFerro.Assembly.theorem_1_2_proved d c hc L hL U hU h hh ρ η hη hstate
    hR hLR hc_lim ℓ hℓ μ hμ hp0 hp1 hpos htr hRpos
  exact ⟨μ, ⟨hμ, hmain⟩, fun ν hν => huniq ν hν.1⟩

theorem theorem_1_2_inf (d : Dim)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hregime : (∀ n, IsInfUGround d (L n) (h n) (ρ n)) ∨
      ∃ (U : ℕ → ℝ) (η : ℕ → ℝ), (∀ n, 0 < U n) ∧
        Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop atTop ∧
        Tendsto (fun n => η n / ((holeDensity d (L n) (h n)) ^ (1 + 2 / d.toReal) * (torusSites d (L n) : ℝ))) atTop (𝓝 0) ∧
        ((∀ n, IsHubbardGround d (L n) (U n) (h n) (ρ n)) ∨
          (∀ n, IsNearTJGround d (L n) (U n) (h n) (η n) (ρ n))))
    (hδ : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0))
    (hLδ : Tendsto (fun n => (L n : ℝ) * (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal)) atTop atTop)
    (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hpos : ∀ n, (ρ n).IsPositive) (htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
    (hR'pos : ∀ n, 0 < (holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) :
    ∃! μ_dpp : ProbabilityMeasure (PointConfig d.toNat ℓ),
      IsDeterminantalProcess d (fermiEnergyInf d) ℓ μ_dpp ∧
      Tendsto (fun n => holeProcessLaw d (L n) ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) ℓ
          (hR'pos n) (ρ n) (hpos n) (htr n)) atTop (𝓝 μ_dpp) ∧
      (1 : ℝ) ≤ Filter.liminf (fun n => avgBoxSpinNorm d (L n)
          ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) ℓ (ρ n)) atTop ∧
      Tendsto (fun n => avgEventASpinNorm d (L n) ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) ℓ (ρ n) -
        avgEventAProb d (L n) ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) ℓ (ρ n)) atTop (𝓝 0) := by
  obtain ⟨μ, hμ, huniq⟩ :=
    HubbardFerro.Holes.dpp_exists_unique_proved d (fermiEnergyInf d) ℓ (fermiEnergyInf_pos d) hℓ
  have hmain := HubbardFerro.Assembly.theorem_1_2_inf_proved d L hL h hh ρ hregime hδ hLδ ℓ hℓ
    μ hμ hpos htr hR'pos
  exact ⟨μ, ⟨hμ, hmain⟩, fun ν hν => huniq ν hν.1⟩

end HubbardFerro
