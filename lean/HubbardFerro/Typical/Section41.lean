-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import HubbardFerro.Excess.LatticeJ
public import HubbardFerro.Total.Section3
public import HubbardFerro.Total.RetainedExcess
public import HubbardFerro.Holes.TraceNorm
public import HubbardFerro.Holes.CARAndDPP
public import HubbardFerro.Spins.Section43
public import HubbardFerro.Hubbard.Section44
public import HubbardFerro.Sec45.EveryDistance
public import HubbardCoexistence.Phys.LocalGauge
public import HubbardCoexistence.Phys.Bridge
public import HubbardCoexistence.Phys.PhaseMeasure
public import HubbardCoexistence.Phys.PhaseMeasure.Abstract
public import HubbardCoexistence.Phys.PhaseMeasure.Hopping
public import HubbardCoexistence.Phys.PhaseMeasure.Cells
public import HubbardCoexistence.Phys.PhaseMeasure.Window
public import HubbardCoexistence.Phys.PhaseCells
public import HubbardCoexistence.Phys.OpenPlaquette
public import HubbardCoexistence.Phys.DropletKinetic
public import HubbardPlane.Main.States
public import HubbardPlane.Limit.PairTerm
public import HubbardTexture.Main.States
public import HubbardDoping.Main.Bridge
public import HubbardDoping.Main.Infinite

import all HubbardFerro.Typical.Section41Front
import all HubbardFerro.Typical.Section41Mid
import all HubbardFerro.Typical.Section41Back
import all HubbardFerro.Typical.Section41Spin
import all HubbardFerro.Typical.Section41Ens

/-!
# Section 4.1 Typical Windows and Final Assembly of Theorems 1.2 and 1.1

Combines:
- Hook D-5 (`fermi_window_hs_tendsto`): exact scaling `ϱ(m R^{-2}) (ℓ R)^d = ϱ(m) ℓ^d`
- Section 4.1 typical window Markov bounds (4.1)–(4.2) + Case 1 / Case 2 dichotomy
- Theorem 1.2 (finite `c ∈ (0, ∞)` and `c = ∞` / `U = ∞`) for `H_{tJ}` and `H`
- Theorem 1.1 (finite `U`, `U = ∞`, and thermodynamic-limit-first remark)
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Assembly

open Filter Topology MeasureTheory HubbardCoexistence HubbardDoping
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ENNReal

/-- **Hook D-5:** For every `d ∈ {2, 3}`, `m > 0`, `ℓ > 0`, `ϱ(m R^{-2}) (ℓ R)^d → ϱ(m) ℓ^d`
as `R → ∞` (in fact it is identically equal to `ϱ(m) ℓ^d` for all `R > 0`!). -/
theorem fermi_window_hs_tendsto (d : Dim) (m ℓ : ℝ) (hm : 0 < m) (hℓ : 0 < ℓ) :
    Tendsto (fun R : ℝ =>
      fermiDensity d (m * R ^ (-2 : ℤ)) * (ℓ * R) ^ d.toNat)
      atTop (𝓝 (fermiDensity d m * ℓ ^ d.toNat)) := by
  refine tendsto_const_nhds.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun R hR => ?_)
  unfold fermiDensity
  cases d with
  | d2 =>
    simp only [Dim.toNat, Dim.toReal, zpow_neg, zpow_two]
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
    field_simp [hR.ne']
  | d3 =>
    simp only [Dim.toNat, Dim.toReal, zpow_neg, zpow_two]
    rw [Real.mul_rpow hm.le (by positivity), show (R * R) = R ^ 2 by ring,
      Real.inv_rpow (sq_nonneg R)]
    have hR3 : (R ^ 2) ^ ((3 : ℝ) / 2) = R ^ 3 := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
      norm_num
    rw [hR3]
    field_simp [hR.ne']




/-! ## Module 5C: Proof of Theorem 1.2 (`U = ∞` / `δ R^d → ∞`) and Theorem 1.1 (`U = ∞`) -/

section Theorem12Inf

open HubbardCoexistence.Phys HubbardCoexistence.Phys.Measurement HubbardDoping.Spin HubbardDoping.Body
  HubbardFerro.Excess HubbardTexture

private lemma fermiEnergyInf_pos (d : Dim) : 0 < fermiEnergyInf d := by
  unfold fermiEnergyInf unitBallVol; cases d <;> positivity

private lemma fermiEnergyInf_weylK (d : Dim) :
    fermiEnergyInf d - fermiL1 d * (fermiEnergyInf d) ^ (1 + d.toReal / 2) =
      HubbardDoping.Weyl.weylK d.toNat := by
  cases d with
  | d2 =>
    rw [Dim.toNat, HubbardDoping.Weyl.weylK_two]
    unfold fermiEnergyInf fermiL1 unitBallVol
    simp only [Dim.toNat, Dim.toReal]
    have h12 : (1 : ℝ) + 2 / 2 = 2 := by norm_num
    have h2 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h12, h2, Real.rpow_one, Real.rpow_two]
    field_simp [Real.pi_ne_zero]; ring
  | d3 =>
    rw [Dim.toNat, HubbardDoping.Weyl.weylK_three]
    unfold fermiEnergyInf fermiL1 unitBallVol
    simp only [Dim.toNat, Dim.toReal]
    have hbase : (2 * Real.pi) ^ 3 / (4 * Real.pi / 3) = 6 * Real.pi ^ 2 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hbase]
    have h6pos : 0 < 6 * Real.pi ^ 2 := by positivity
    have hpow : ((6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) + 3 / 2) =
        (6 * Real.pi ^ 2) * (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_mul h6pos.le,
        show (2 : ℝ) / 3 * (1 + 3 / 2) = 1 + (2 : ℝ) / 3 by norm_num,
        Real.rpow_add h6pos, Real.rpow_one]
    rw [hpow]
    have hcoef : (1 + (3 : ℝ) / 2)⁻¹ * (4 * Real.pi / 3 / (2 * Real.pi) ^ 3) * (6 * Real.pi ^ 2) = 2 / 5 := by
      field_simp [Real.pi_ne_zero]; ring
    linarith [show (1 + (3 : ℝ) / 2)⁻¹ * (4 * Real.pi / 3 / (2 * Real.pi) ^ 3) *
        (6 * Real.pi ^ 2 * (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3)) =
      ((1 + (3 : ℝ) / 2)⁻¹ * (4 * Real.pi / 3 / (2 * Real.pi) ^ 3) * (6 * Real.pi ^ 2)) *
        (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) by ring,
      congrArg (· * (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3)) hcoef]

private lemma mixEmpty_one {d : ℕ} {ℓ : ℝ} (μ : ProbabilityMeasure (PointConfig d ℓ)) :
    mixEmpty 1 zero_le_one le_rfl μ = μ := by
  apply Subtype.ext
  change ENNReal.ofReal (1 - 1) • Measure.dirac (emptyConfig d ℓ) + ENNReal.ofReal 1 • (μ : Measure _) = (μ : Measure _)
  simp

/-- Core proof of Theorem 1.2 (`U = ∞` / `δ R^d → ∞`) for any `IsNearInfUGround` sequence with `η / (δ^{1+2/d} N) → 0`. -/
private lemma theorem_1_2_inf_nearInfU (d : Dim)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (η : ℕ → ℝ)
    (hη : Tendsto (fun n => η n / ((holeDensity d (L n) (h n)) ^ (1 + 2 / d.toReal) * (torusSites d (L n) : ℝ))) atTop (𝓝 0))
    (hnear : ∀ n, IsNearInfUGround d (L n) (h n) (η n) (ρ n))
    (hδ : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0))
    (hLδ : Tendsto (fun n => (L n : ℝ) * (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal)) atTop atTop)
    (ℓ : ℝ) (hℓ : 0 < ℓ)
    (μ_dpp : ProbabilityMeasure (PointConfig d.toNat ℓ))
    (hμ_dpp : IsDeterminantalProcess d (fermiEnergyInf d) ℓ μ_dpp)
    (hpos : ∀ n, (ρ n).IsPositive) (htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
    (hR'pos : ∀ n, 0 < (holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) :
    Tendsto (fun n => holeProcessLaw d (L n) ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) ℓ
        (hR'pos n) (ρ n) (hpos n) (htr n)) atTop (𝓝 μ_dpp) ∧
    (1 : ℝ) ≤ Filter.liminf (fun n => avgBoxSpinNorm d (L n)
        ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) ℓ (ρ n)) atTop ∧
    Tendsto (fun n => avgEventASpinNorm d (L n) ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) ℓ (ρ n) -
      avgEventAProb d (L n) ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) ℓ (ρ n)) atTop (𝓝 0) := by
  let R' : ℕ → ℝ := fun n => (holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)
  have hd_pos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hd_eq : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
  have hδpos : ∀ n, 0 < holeDensity d (L n) (h n) := fun n => by
    unfold holeDensity torusSites
    exact div_pos (Nat.cast_pos.mpr (hh n).1) (by exact_mod_cast pow_pos (NeZero.pos (L n)) d.toNat)
  have hNpos : ∀ n, (0 : ℝ) < (torusSites d (L n) : ℝ) := fun n => by
    unfold torusSites; exact_mod_cast pow_pos (NeZero.pos (L n)) d.toNat
  have hR'_top : Tendsto R' atTop atTop := by
    have h1 : Tendsto (fun n => (holeDensity d (L n) (h n))⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ
        (Eventually.of_forall fun n => hδpos n))
    have h2 := (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / d.toReal)).comp h1
    refine h2.congr fun n => ?_
    dsimp only [Function.comp_apply, R']
    rw [Real.inv_rpow (hδpos n).le, ← Real.rpow_neg (hδpos n).le]; congr 1; ring
  have hLR'_top : Tendsto (fun n => (L n : ℝ) / R' n) atTop atTop := by
    refine hLδ.congr fun n => ?_
    dsimp only [R']
    rw [show -(1 : ℝ) / d.toReal = -((1 : ℝ) / d.toReal) by ring, Real.rpow_neg (hδpos n).le, div_inv_eq_mul]
  have hδR'_one : ∀ n, holeDensity d (L n) (h n) * (R' n) ^ d.toReal = 1 := fun n => by
    dsimp only [R']
    rw [← Real.rpow_mul (hδpos n).le, show -(1 : ℝ) / d.toReal * d.toReal = -1 by field_simp [hd_pos.ne'],
      Real.rpow_neg_one, mul_inv_cancel₀ (hδpos n).ne']
  have hR'_d2 : ∀ n, (R' n) ^ (-(d.toReal + 2)) = (holeDensity d (L n) (h n)) ^ (1 + 2 / d.toReal) := fun n => by
    dsimp only [R']
    rw [← Real.rpow_mul (hδpos n).le]; congr 1; field_simp [hd_pos.ne']
  have h_top : Tendsto (fun n => (h n : ℝ)) atTop atTop := by
    have h1 := (tendsto_pow_atTop (by cases d <;> decide : d.toNat ≠ 0)).comp hLδ
    refine h1.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [mul_pow, ← Real.rpow_natCast (holeDensity d (L n) (h n) ^ ((1 : ℝ) / d.toReal)) d.toNat,
      ← Real.rpow_mul (hδpos n).le, hd_eq, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    unfold holeDensity torusSites; push_cast
    have hLp : ((L n : ℝ) ^ d.toNat) ≠ 0 := (pow_pos (Nat.cast_pos.mpr (NeZero.pos (L n))) _).ne'
    field_simp [hLp]
  have hm_pos := fermiEnergyInf_pos d
  have hweyl := fermiEnergyInf_weylK d
  have hKpos : 0 < HubbardDoping.Weyl.weylK d.toNat := by
    cases d <;> simp [Dim.toNat, HubbardDoping.Weyl.weylK_two, HubbardDoping.Weyl.weylK_three] <;> positivity
  have hfl1_pos : 0 < fermiL1 d := by unfold fermiL1 unitBallVol; cases d <;> positivity
  have hass := assemble_theorem_1_2_from_ensemble d (fermiEnergyInf d) 1 1 ℓ hm_pos one_pos
    zero_le_one le_rfl hℓ L h hh R' hR'pos hR'_top hLR'_top
    (tendsto_const_nhds.congr fun n => (hδR'_one n).symm) ρ hpos htr μ_dpp hμ_dpp ?_
  · rw [mixEmpty_one] at hass; exact hass
  · -- Verify `hens` for `IsNearInfUGround` with `Ω k := Finset.univ`!
    refine ⟨HubbardDoping.Weyl.weylK d.toNat + fermiL1 d * (fermiEnergyInf d) ^ (1 + d.toReal / 2) + 4, 1,
      by positivity, one_pos, fun ζ hζ hζ1 η_b hη_b μ_b hμ_b => ?_⟩
    obtain ⟨n₀, η_sc, ε₀, C₁, Q₀, hn₀, hη_pos, hη_le, hε₀, hμ₀_bd, hC₁, hQ₀, hcre⟩ :=
      coupled_retained_excess d ζ (fermiEnergyInf d) (fermiEnergyInf d) hζ hζ1 hm_pos le_rfl η_b hη_b μ_b hμ_b
    refine ⟨n₀, η_sc, hn₀, hη_pos, hη_le, fun ε_err hε_err => ?_⟩
    obtain ⟨ρ₀_u, C₁_u, hρ₀_u, hC₁_u, hkin_up⟩ := HubbardDoping.kineticMin_upper d (ε_err / 4) (by positivity)
    filter_upwards [hR'_top.eventually (eventually_ge_atTop (1 / ε₀)),
      hLR'_top.eventually (eventually_ge_atTop C₁),
      (tendsto_order.1 hδ).2 ρ₀_u hρ₀_u,
      h_top.eventually (eventually_ge_atTop C₁_u),
      (tendsto_order.1 hη).2 (ε_err / 4) (by positivity)] with n hRε hLRC hδρ hhc hηsm
    have hRp := hR'pos n
    have hε_le : 1 / R' n ≤ ε₀ := by rw [div_le_iff₀ hRp]; have := (div_le_iff₀ hε₀).mp hRε; linarith
    have hL_ge : C₁ / (1 / R' n) ≤ (L n : ℝ) := by
      rw [one_div, div_inv_eq_mul]; exact (le_div_iff₀ hRp).mp hLRC
    let μ := fermiEnergyInf d * (R' n) ^ (-2 : ℤ)
    have hμ_eq : μ = fermiEnergyInf d * (1 / R' n) ^ 2 := by
      dsimp only [μ]; rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, one_div, inv_pow]
    have hμ_le_b : μ ≤ μ_b n₀ η_sc := by
      rw [hμ_eq]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hε_le 2) hm_pos.le).trans hμ₀_bd
    refine ⟨hμ_le_b, ?_⟩
    -- Decompose `ρ n` via `tj_ensemble_of_state`
    obtain ⟨K_ens, Φ, hsuppΦ, hnsq1, htJ_eq, hhole_eq, hbox_eq, hevA_eq, hprob_eq⟩ :=
      tj_ensemble_of_state d (L n) (hL n) (h n) (hh n).2 (ρ n) (hpos n) (htr n) (hnear n).2.2.1
    -- Call `coupled_retained_excess` on each `(Φ k, Finset.univ)`
    have hcre_k : ∀ k : Fin K_ens, ∃ (s₀ l : ℕ) (v : Site d.toNat (L n))
        (nW M : ℕ) (c : Fin nW → Site d.toNat (L n)) (m : Fin nW → Fin d.toNat → ℕ)
        (z : Fin nW → Site d.toNat (L n) → ℝ),
        1 ≤ s₀ ∧ η_sc / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ∧ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_sc ∧
        1 ≤ l ∧ 10 * l ≤ L n ∧ (l : ℝ) * (1 / R' n) ≤ ζ ∧
        2 * M + 2 ≤ L n ∧ (∀ α j, m α j ≤ M) ∧
        (∀ α x, z α x ≠ 0 → ∃ u : Fin d.toNat → ℕ, (∀ j, 1 ≤ u j ∧ u j + 1 < m α j) ∧ x = torPt (c α) u) ∧
        (∀ x, ∑ α, z α x ^ 2 = 1) ∧
        (∀ x a, ∑ α, (z α (x + Pi.single a 1) - z α x) ^ 2 ≤ ζ * (1 / R' n) ^ 2) ∧
        (∑ α, ((boxPts (m α)).card : ℝ)) ≤ (1 + ζ) * (torusSites d (L n) : ℝ) ∧
        (∑ α, (((boxPts (m α)).filter fun u => torPt (c α) u ∈ (Finset.univ : Finset (Site d.toNat (L n)))).card : ℝ)) ≤
          (1 + ζ) * ((Finset.univ : Finset (Site d.toNat (L n))).card : ℝ) ∧
        Integrable (fun ω => labelWeight l v (holeVec (Φ k)) ω * ∑ α : Fin nW,
          excessX d n₀ s₀ μ (winOmega Finset.univ (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
            (normGamma d (L n) l v orbSign (holeVec (Φ k)) Finset.univ (c α) (m α) (z α) ω))
          (allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))) ∧
        μ * holeSum orbSign (holeVec (Φ k)) - (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) *
            ((Finset.univ : Finset (Site d.toNat (L n))).card : ℝ) * (∑ X, sqn (holeVec (Φ k) X)) -
          ζ * (1 / R' n) ^ 2 * holeSum orbSign (holeVec (Φ k)) +
          (∫ ω, labelWeight l v (holeVec (Φ k)) ω * ∑ α : Fin nW,
            excessX d n₀ s₀ μ (winOmega Finset.univ (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
              (normGamma d (L n) l v orbSign (holeVec (Φ k)) Finset.univ (c α) (m α) (z α) ω)
            ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))) ≤
        (1 + ζ) * kinSum orbSign (holeVec (Φ k)) +
          Q₀ * (1 / R' n) ^ 2 * ∑ Y : Finset (Site d.toNat (L n)), ∑ x ∈ (Finset.univ : Finset (Site d.toNat (L n)))ᶜ,
            sqn (amp orbSign (holeVec (Φ k)) Y x) := fun k =>
      hcre (1 / R' n) μ (L n) Finset.univ orbSign (holeVec (Φ k)) (one_div_pos.mpr hRp) hε_le hL_ge
        hμ_eq.ge hμ_eq.le (orbSign_isSignRule d (L n)) (dummy_holeVec' (Φ k))
    choose s₀ l v nW M c m z hcre_spec using hcre_k
    have hcard_univ : ((Finset.univ : Finset (Site d.toNat (L n))).card : ℝ) = (torusSites d (L n) : ℝ) := by
      unfold Site torusSites; rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    refine ⟨K_ens, Φ, fun _ => Finset.univ, s₀, l, v, nW, M, c, m, z,
      fun k => ⟨(hcre_spec k).1, (hcre_spec k).2.1, (hcre_spec k).2.2.1, (hcre_spec k).2.2.2.1,
        (hcre_spec k).2.2.2.2.1, (hcre_spec k).2.2.2.2.2.1⟩,
      hsuppΦ, hnsq1, hhole_eq,
      fun W => by rw [hbox_eq W, sub_self, abs_zero]; exact mul_nonneg hε_err.le (sq_nonneg _),
      fun W => by rw [hevA_eq W, sub_self, abs_zero]; exact mul_nonneg hε_err.le (sq_nonneg _),
      hprob_eq,
      fun k => ⟨(hcre_spec k).2.2.2.2.2.2.1, (hcre_spec k).2.2.2.2.2.2.2.1, (hcre_spec k).2.2.2.2.2.2.2.2.1,
        (hcre_spec k).2.2.2.2.2.2.2.2.2.1, (hcre_spec k).2.2.2.2.2.2.2.2.2.2.1, (hcre_spec k).2.2.2.2.2.2.2.2.2.2.2.1,
        (hcre_spec k).2.2.2.2.2.2.2.2.2.2.2.2.1, (hcre_spec k).2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      ?_, ?_, ?_⟩
    · simp only [Finset.compl_univ, Finset.sum_empty, Finset.sum_const_zero]; positivity
    · -- Bound `∑ k, X_k` via `hcre_spec` + `kineticMin_upper` + `fermiEnergyInf_weylK`!
      have hkin_sum : ∑ k : Fin K_ens, kinSum orbSign (holeVec (Φ k)) ≤
          (HubbardDoping.Weyl.weylK d.toNat + ε_err / 4) * (torusSites d (L n) : ℝ) * (R' n) ^ (-(d.toReal + 2)) +
          (ε_err / 4) * (torusSites d (L n) : ℝ) * (R' n) ^ (-(d.toReal + 2)) := by
        have hkin_k : ∀ k : Fin K_ens, kinSum orbSign (holeVec (Φ k)) =
            qf (tjMat (stdSign _) (torusGraph d.toNat (L n)) 0) (Φ k) + 2 * d.toReal * (h n : ℝ) * nsq (Φ k) := fun k => by
          have h1 : kin (stdSign _) (torusGraph d.toNat (L n)) (Φ k) = kinSum orbSign (holeVec (Φ k)) :=
            HubbardDoping.kin_eq_kinSum (by have := (hL n).1; omega) (stdSign _) (Φ k)
          have h2 := HubbardCoexistence.Phys.OpenPlaquette.kin_eq_of_supp (by have := (hL n).1; omega) (stdSign _) (hsuppΦ k)
          have hmat : tjMat (stdSign _) (torusGraph d.toNat (L n)) 0 = tjHopMat (stdSign _) (torusGraph d.toNat (L n)) := by
            unfold tjMat; simp
          rw [← h1, h2, hmat, hd_eq]
        simp_rw [hkin_k, Finset.sum_add_distrib, ← Finset.mul_sum, hnsq1, mul_one, ← htJ_eq 0]
        have hnear_en := (hnear n).2.2.2
        have hkinMin : tJEnergy (torusGraph d.toNat (L n)) 0 (torusSites d (L n) - h n) + 2 * d.toReal * (h n : ℝ) =
            HubbardDoping.kineticMin d (L n) (h n) := by
          unfold HubbardDoping.kineticMin; rfl
        have hup := hkin_up (L n) (h n) (hL n) (hh n).1 (hh n).2 hδρ.le hhc
        rw [div_le_iff₀ (hNpos n)] at hup
        have hη_bd : η n ≤ (ε_err / 4) * ((holeDensity d (L n) (h n)) ^ (1 + 2 / d.toReal) * (torusSites d (L n) : ℝ)) :=
          (div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos (hδpos n) _) (hNpos n))).mp hηsm.le
        rw [← hR'_d2 n] at hup hη_bd
        linarith
      have hhole_k : ∀ k : Fin K_ens, holeSum orbSign (holeVec (Φ k)) = (h n : ℝ) * nsq (Φ k) := fun k => by
        unfold holeSum; rw [Finset.sum_comm]
        simp_rw [sum_amp_sq_eq_vacProb orbSign (orbSign_isSignRule d (L n)) (Φ k)]
        exact sum_vacProb_eq_h_mul_nsq (Φ k) (hsuppΦ k)
      have hsum_cre := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hcre_spec k).2.2.2.2.2.2.2.2.2.2.2.2.2.2
      simp_rw [hhole_k, sum_sqn_holeVec, hcard_univ, Finset.compl_univ, Finset.sum_empty, Finset.sum_const_zero, mul_zero, add_zero,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hnsq1, mul_one] at hsum_cre
      -- Convert `μ * h` and `μ ^ (1 + d/2) * N` and `(1/R')^2 * h` into `N * R'^{-(d+2)}`!
      have hμh_eq : μ * (h n : ℝ) = fermiEnergyInf d * (torusSites d (L n) : ℝ) * (R' n) ^ (-(d.toReal + 2)) := by
        have hh_eq : (h n : ℝ) = holeDensity d (L n) (h n) * (torusSites d (L n) : ℝ) := by
          unfold holeDensity; field_simp [(hNpos n).ne']
        have hδR : holeDensity d (L n) (h n) = ((R' n) ^ d.toReal)⁻¹ := eq_inv_of_mul_eq_one_left (hδR'_one n)
        dsimp only [μ]; rw [hh_eq, hδR, Real.rpow_neg hRp.le, Real.rpow_add hRp, Real.rpow_two,
          zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, mul_inv]; ring
      have hR2h_eq : (1 / R' n) ^ 2 * (h n : ℝ) = (torusSites d (L n) : ℝ) * (R' n) ^ (-(d.toReal + 2)) := by
        have hh_eq : (h n : ℝ) = holeDensity d (L n) (h n) * (torusSites d (L n) : ℝ) := by
          unfold holeDensity; field_simp [(hNpos n).ne']
        have hδR : holeDensity d (L n) (h n) = ((R' n) ^ d.toReal)⁻¹ := eq_inv_of_mul_eq_one_left (hδR'_one n)
        rw [hh_eq, hδR, one_div, inv_pow, Real.rpow_neg hRp.le, Real.rpow_add hRp, Real.rpow_two, mul_inv]; ring
      have hμpow_eq : μ ^ (1 + d.toReal / 2) = (fermiEnergyInf d) ^ (1 + d.toReal / 2) * (R' n) ^ (-(d.toReal + 2)) := by
        dsimp only [μ]
        rw [Real.mul_rpow hm_pos.le (by positivity), ← Real.rpow_intCast (R' n) (-2 : ℤ), ← Real.rpow_mul hRp.le]
        congr 2; push_cast; ring
      rw [hμh_eq, mul_assoc ζ, hR2h_eq, hμpow_eq] at hsum_cre
      have hNR_nn : 0 ≤ (torusSites d (L n) : ℝ) * (R' n) ^ (-(d.toReal + 2)) :=
        mul_nonneg (hNpos n).le (Real.rpow_pos_of_pos hRp _).le
      have h1 : (1 + ζ) * ∑ k : Fin K_ens, kinSum orbSign (holeVec (Φ k)) ≤
          (1 + ζ) * ((HubbardDoping.Weyl.weylK d.toNat + ε_err / 2) * (torusSites d (L n) : ℝ) * (R' n) ^ (-(d.toReal + 2))) :=
        mul_le_mul_of_nonneg_left (by linarith [hkin_sum]) (by linarith)
      -- Simplify coefficients using `hweyl`!
      have hcoef : (1 + ζ) * (HubbardDoping.Weyl.weylK d.toNat + ε_err / 2) -
          (fermiEnergyInf d - (1 + ζ) * fermiL1 d * (fermiEnergyInf d) ^ (1 + d.toReal / 2) - ζ) ≤
          (HubbardDoping.Weyl.weylK d.toNat + fermiL1 d * (fermiEnergyInf d) ^ (1 + d.toReal / 2) + 4) * (ζ + ε_err) := by
        have hfl_nn : 0 ≤ fermiL1 d * (fermiEnergyInf d) ^ (1 + d.toReal / 2) := by positivity
        nlinarith [hweyl, hζ, hζ1, hε_err, hKpos, hfl_nn]
      have hfin := mul_le_mul_of_nonneg_right hcoef hNR_nn
      linarith [hsum_cre, h1, hfin]
    · simp only [hcard_univ, ← Finset.mul_sum, hnsq1, mul_one, div_self (hNpos n).ne', sub_self, abs_zero]
      positivity

/-- **Theorem 1.2 (`U = ∞` or `δ R^d → ∞`, proved).** -/
theorem theorem_1_2_inf_proved (d : Dim)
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
    (μ_dpp : ProbabilityMeasure (PointConfig d.toNat ℓ))
    (hμ_dpp : IsDeterminantalProcess d (fermiEnergyInf d) ℓ μ_dpp)
    (hpos : ∀ n, (ρ n).IsPositive) (htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
    (hR'pos : ∀ n, 0 < (holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) :
    Tendsto (fun n => holeProcessLaw d (L n) ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) ℓ
        (hR'pos n) (ρ n) (hpos n) (htr n)) atTop (𝓝 μ_dpp) ∧
    (1 : ℝ) ≤ Filter.liminf (fun n => avgBoxSpinNorm d (L n)
        ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) ℓ (ρ n)) atTop ∧
    Tendsto (fun n => avgEventASpinNorm d (L n) ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) ℓ (ρ n) -
      avgEventAProb d (L n) ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) ℓ (ρ n)) atTop (𝓝 0) := by
  have hd_pos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hd_eq : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
  have hδpos : ∀ n, 0 < holeDensity d (L n) (h n) := fun n => by
    unfold holeDensity torusSites
    exact div_pos (Nat.cast_pos.mpr (hh n).1) (by exact_mod_cast pow_pos (NeZero.pos (L n)) d.toNat)
  rcases hregime with hinf | ⟨U, η, hU, hδR_top, hη, hhub | htJ⟩
  · -- Regime 1: `IsInfUGround` (`η = 0`)
    exact theorem_1_2_inf_nearInfU d L hL h hh ρ (fun _ => 0)
      (by simp)
      (fun n => ⟨(hinf n).1, (hinf n).2.1, (hinf n).2.2.1, by rw [add_zero]; exact (hinf n).2.2.2.le⟩)
      hδ hLδ ℓ hℓ μ_dpp hμ_dpp hpos htr hR'pos
  · -- Regime 2: `IsHubbardGround` with `δ R^d → ∞` → transfer via `hubbard_to_tJ_transfer` + `isNearInfUGround_of_isNearTJGround`!
    obtain ⟨hR_top, hU_top⟩ := polaronR_tendsto_of_delta_zero d L U hU h hh hδ
      ⟨1, one_pos, hδR_top.eventually (eventually_ge_atTop 1)⟩
    obtain ⟨U₀, C, hU₀, hC, htrans⟩ := Hubbard.hubbard_to_tJ_transfer d
    obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp hU_top U₀
    let Ls : ℕ → ℕ := fun n => L (n + N₀)
    haveI : ∀ n, NeZero (Ls n) := fun n => inferInstanceAs (NeZero (L (n + N₀)))
    let hs : ℕ → ℕ := fun n => h (n + N₀)
    let Us : ℕ → ℝ := fun n => U (n + N₀)
    let R' : ℕ → ℝ := fun n => (holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)
    have htr_ex : ∀ n, ∃ (ρ' : Module.End ℂ (Fock (Site d.toNat (Ls n) × Fin 2)))
        (hρ' : IsNearTJGround d (Ls n) (Us n) (hs n) (C * ((torusSites d (Ls n) : ℝ) / (Us n) ^ 2 + (hs n : ℝ) / Us n)) ρ'),
        let Wcard := ((windowBox d (Ls n) (R' (n + N₀)) ℓ 0).card : ℝ)
        let err := C * Wcard * (1 / Us n + 1 / (Us n) ^ 3 + holeDensity d (Ls n) (hs n) / (Us n) ^ 2)
        |avgBoxSpinNorm d (Ls n) (R' (n + N₀)) ℓ (ρ (n + N₀)) - avgBoxSpinNorm d (Ls n) (R' (n + N₀)) ℓ ρ'| ≤ err ∧
        |avgEventASpinNorm d (Ls n) (R' (n + N₀)) ℓ (ρ (n + N₀)) - avgEventASpinNorm d (Ls n) (R' (n + N₀)) ℓ ρ'| ≤ err ∧
        |avgEventAProb d (Ls n) (R' (n + N₀)) ℓ (ρ (n + N₀)) - avgEventAProb d (Ls n) (R' (n + N₀)) ℓ ρ'| ≤ err ∧
        ∀ (F : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ),
          |∫ ξ, F ξ ∂(holeProcessLaw d (Ls n) (R' (n + N₀)) ℓ (hR'pos (n + N₀)) (ρ (n + N₀)) (hpos (n + N₀)) (htr (n + N₀)) : Measure _) -
            ∫ ξ, F ξ ∂(holeProcessLaw d (Ls n) (R' (n + N₀)) ℓ (hR'pos (n + N₀)) ρ' hρ'.1 hρ'.2.1 : Measure _)| ≤
          ‖F‖ * err := fun n => by
      obtain ⟨ρ', hρ', _, hW⟩ := htrans (Ls n) (Us n) (hs n) (ρ (n + N₀)) (hL (n + N₀))
        (hN₀ (n + N₀) (Nat.le_add_left N₀ n)) (hh (n + N₀)).1 (hh (n + N₀)).2 (hhub (n + N₀))
      exact ⟨ρ', hρ', hW (R' (n + N₀)) ℓ (hR'pos (n + N₀)) hℓ⟩
    choose ρ' hρ' hclose using htr_ex
    -- Show `err n → 0` and shifted `η_inf n / (δ^{1+2/d} N) → 0`
    have hR_pos_s : ∀ n, 0 < polaronR d (Us n) := fun n => by
      have hUp : 0 < Us n := hU (n + N₀); unfold polaronR exchangeJ; positivity
    have hU_eq_R : ∀ n, Us n = 4 * (polaronR d (Us n)) ^ (d.toReal + 2) := fun n => by
      have hUp : 0 < Us n := hU (n + N₀)
      have h1 := exchangeJ_mul_polaronR d hUp
      unfold exchangeJ at h1; field_simp [hUp.ne'] at h1; linarith
    have hJ_div : Tendsto (fun n => exchangeJ (Us n) / (holeDensity d (Ls n) (hs n)) ^ (1 + 2 / d.toReal)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ((holeDensity d (Ls n) (hs n) * polaronR d (Us n) ^ d.toReal) ^ (1 + 2 / d.toReal))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by positivity)).comp (hδR_top.comp (tendsto_add_atTop_nat N₀)))
      refine h1.congr fun n => ?_
      have hUp : 0 < Us n := hU (n + N₀)
      have hδp : 0 < holeDensity d (Ls n) (hs n) := hδpos (n + N₀)
      have hRp : 0 < polaronR d (Us n) := hR_pos_s n
      have hJeq : exchangeJ (Us n) = (polaronR d (Us n)) ^ (-(d.toReal + 2)) := by
        rw [Real.rpow_neg hRp.le]
        exact eq_inv_of_mul_eq_one_left (exchangeJ_mul_polaronR d hUp)
      rw [hJeq, Real.mul_rpow hδp.le (Real.rpow_nonneg hRp.le _), ← Real.rpow_mul hRp.le,
        show d.toReal * (1 + 2 / d.toReal) = d.toReal + 2 by field_simp [hd_pos.ne'],
        mul_inv, Real.rpow_neg hRp.le, div_eq_mul_inv, mul_comm]; ring
    have hδ_s : Tendsto (fun n => holeDensity d (Ls n) (hs n)) atTop (𝓝 0) := hδ.comp (tendsto_add_atTop_nat N₀)
    have hLδ_s : Tendsto (fun n => (Ls n : ℝ) * (holeDensity d (Ls n) (hs n)) ^ ((1 : ℝ) / d.toReal)) atTop atTop :=
      hLδ.comp (tendsto_add_atTop_nat N₀)
    have hU_s : Tendsto Us atTop atTop := hU_top.comp (tendsto_add_atTop_nat N₀)
    have herr_lim : Tendsto (fun n => C * ((windowBox d (Ls n) (R' (n + N₀)) ℓ 0).card : ℝ) *
        (1 / Us n + 1 / (Us n) ^ 3 + holeDensity d (Ls n) (hs n) / (Us n) ^ 2)) atTop (𝓝 0) := by
      have hR'_s_top : Tendsto (fun n => R' (n + N₀)) atTop atTop := by
        have h1 : Tendsto (fun n => (holeDensity d (Ls n) (hs n))⁻¹) atTop atTop :=
          tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_s
            (Eventually.of_forall fun n => hδpos (n + N₀)))
        refine ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / d.toReal)).comp h1).congr fun n => ?_
        dsimp only [Function.comp_apply, R']; rw [Real.inv_rpow (hδpos _).le, ← Real.rpow_neg (hδpos _).le]; congr 1; ring
      have hLR'_s_top : Tendsto (fun n => (Ls n : ℝ) / R' (n + N₀)) atTop atTop := by
        refine hLδ_s.congr fun n => ?_
        dsimp only [R']; rw [show -(1 : ℝ) / d.toReal = -((1 : ℝ) / d.toReal) by ring, Real.rpow_neg (hδpos _).le, div_inv_eq_mul]
      have hW_s := windowBox_card_ratio_tendsto d ℓ hℓ Ls (fun n => R' (n + N₀)) hR'_s_top hLR'_s_top
      have hδU_zero : Tendsto (fun n => (holeDensity d (Ls n) (hs n) * Us n)⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => (4 : ℝ) * (holeDensity d (Ls n) (hs n) * polaronR d (Us n) ^ d.toReal) *
            (polaronR d (Us n)) ^ 2) atTop atTop :=
          ((tendsto_const_nhds.pos_mul_atTop (by norm_num : (0 : ℝ) < 4)
            (hδR_top.comp (tendsto_add_atTop_nat N₀))).atTop_mul_atTop₀
            ((tendsto_pow_atTop two_ne_zero).comp (hR_top.comp (tendsto_add_atTop_nat N₀))))
        refine (tendsto_inv_atTop_zero.comp h1).congr fun n => ?_
        dsimp only [Function.comp_apply]; congr 1
        have hRp : 0 < polaronR d (Us n) := hR_pos_s n
        calc 4 * (holeDensity d (Ls n) (hs n) * polaronR d (Us n) ^ d.toReal) * polaronR d (Us n) ^ 2
            = holeDensity d (Ls n) (hs n) * (4 * (polaronR d (Us n) ^ d.toReal * polaronR d (Us n) ^ 2)) := by ring
          _ = holeDensity d (Ls n) (hs n) * (4 * polaronR d (Us n) ^ (d.toReal + 2)) := by
              rw [Real.rpow_add hRp, Real.rpow_two]
          _ = holeDensity d (Ls n) (hs n) * Us n := by rw [← hU_eq_R n]
      have hU_inv : Tendsto (fun n => (Us n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hU_s
      refine squeeze_zero_norm' (a := fun n => C * (2 * ℓ ^ d.toNat) *
          ((holeDensity d (Ls n) (hs n) * Us n)⁻¹ * (1 + (Us n)⁻¹ ^ 2) + (Us n)⁻¹ ^ 2)) ?_ ?_
      · filter_upwards [(tendsto_order.1 hW_s).2 2 (by norm_num)] with n hWn
        have hUp : 0 < Us n := hU (n + N₀)
        have hδp : 0 < holeDensity d (Ls n) (hs n) := hδpos (n + N₀)
        have hRp := hR'pos (n + N₀)
        set S_err : ℝ := 1 / Us n + 1 / (Us n) ^ 3 + holeDensity d (Ls n) (hs n) / (Us n) ^ 2
        have hS_nn : 0 ≤ S_err := by dsimp only [S_err]; positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) hS_nn)]
        have hWle : ((windowBox d (Ls n) (R' (n + N₀)) ℓ 0).card : ℝ) ≤ 2 * ℓ ^ d.toNat * (holeDensity d (Ls n) (hs n))⁻¹ := by
          have h1 := (div_lt_iff₀ (pow_pos (mul_pos hℓ hRp) d.toNat)).mp hWn
          have hRpow : (R' (n + N₀)) ^ d.toNat = (holeDensity d (Ls n) (hs n))⁻¹ := by
            dsimp only [R', Ls, hs]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδp.le, hd_eq,
              show -(1 : ℝ) / d.toReal * d.toReal = -1 by field_simp [hd_pos.ne'], Real.rpow_neg_one]
          rw [mul_pow, hRpow] at h1; linarith
        have hcalc : (holeDensity d (Ls n) (hs n))⁻¹ * S_err =
            (holeDensity d (Ls n) (hs n) * Us n)⁻¹ * (1 + (Us n)⁻¹ ^ 2) + (Us n)⁻¹ ^ 2 := by
          dsimp only [S_err]; field_simp [hδp.ne', hUp.ne']
        calc C * ((windowBox d (Ls n) (R' (n + N₀)) ℓ 0).card : ℝ) * S_err
            ≤ C * (2 * ℓ ^ d.toNat * (holeDensity d (Ls n) (hs n))⁻¹) * S_err := by gcongr
          _ = C * (2 * ℓ ^ d.toNat) * ((holeDensity d (Ls n) (hs n))⁻¹ * S_err) := by ring
          _ = _ := by rw [hcalc]
      · have h0 := ((hδU_zero.mul ((tendsto_const_nhds (x := (1 : ℝ))).add (hU_inv.pow 2))).add (hU_inv.pow 2)).const_mul (C * (2 * ℓ ^ d.toNat))
        simpa using h0
    let η_inf : ℕ → ℝ := fun n =>
      C * ((torusSites d (Ls n) : ℝ) / (Us n) ^ 2 + (hs n : ℝ) / Us n) +
      (2 * d.toReal * (torusSites d (Ls n) : ℝ)) * exchangeJ (Us n)
    have hη_inf_lim : Tendsto (fun n => η_inf n / ((holeDensity d (Ls n) (hs n)) ^ (1 + 2 / d.toReal) * (torusSites d (Ls n) : ℝ))) atTop (𝓝 0) := by
      have hU_inv : Tendsto (fun n => (Us n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hU_s
      have hδ2U : Tendsto (fun n => (holeDensity d (Ls n) (hs n)) ^ (-(2 / d.toReal)) * (Us n)⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => (1 / 4 : ℝ) * (exchangeJ (Us n) / (holeDensity d (Ls n) (hs n)) ^ (1 + 2 / d.toReal)) *
            holeDensity d (Ls n) (hs n)) atTop (𝓝 0) := by
          simpa using ((hJ_div.const_mul (1 / 4 : ℝ)).mul hδ_s)
        refine h1.congr fun n => ?_
        have hUp : 0 < Us n := hU (n + N₀)
        have hδp : 0 < holeDensity d (Ls n) (hs n) := hδpos (n + N₀)
        unfold exchangeJ
        rw [Real.rpow_add hδp, Real.rpow_one, Real.rpow_neg hδp.le]
        field_simp [hUp.ne', hδp.ne', (Real.rpow_pos_of_pos hδp _).ne']
      have hcomb : Tendsto (fun n => C * ((1 / 4 : ℝ) * (exchangeJ (Us n) / (holeDensity d (Ls n) (hs n)) ^ (1 + 2 / d.toReal)) * (Us n)⁻¹ +
            (holeDensity d (Ls n) (hs n)) ^ (-(2 / d.toReal)) * (Us n)⁻¹) +
          2 * d.toReal * (exchangeJ (Us n) / (holeDensity d (Ls n) (hs n)) ^ (1 + 2 / d.toReal))) atTop (𝓝 0) := by
        simpa using ((((hJ_div.const_mul (1 / 4 : ℝ)).mul hU_inv).add hδ2U).const_mul C).add (hJ_div.const_mul (2 * d.toReal))
      refine hcomb.congr fun n => ?_
      have hUp : 0 < Us n := hU (n + N₀)
      have hδp : 0 < holeDensity d (Ls n) (hs n) := hδpos (n + N₀)
      have hNp : (0 : ℝ) < (torusSites d (Ls n) : ℝ) := by unfold torusSites; exact_mod_cast pow_pos (NeZero.pos (Ls n)) d.toNat
      have hh_eq : (hs n : ℝ) = holeDensity d (Ls n) (hs n) * (torusSites d (Ls n) : ℝ) := by
        unfold holeDensity; field_simp [hNp.ne']
      dsimp only [η_inf]; unfold exchangeJ
      rw [hh_eq, Real.rpow_add hδp, Real.rpow_one, Real.rpow_neg hδp.le]
      field_simp [hUp.ne', hδp.ne', hNp.ne', (Real.rpow_pos_of_pos hδp _).ne']
    have hinf_res := theorem_1_2_inf_nearInfU d Ls (fun n => hL (n + N₀)) hs (fun n => hh (n + N₀)) ρ' η_inf hη_inf_lim
      (fun n => isNearInfUGround_of_isNearTJGround d (Ls n) (hL (n + N₀)) (hU (n + N₀)) (hs n) (hh (n + N₀)).2 (ρ' n) (hρ' n))
      hδ_s hLδ_s ℓ hℓ μ_dpp hμ_dpp (fun n => (hρ' n).1) (fun n => (hρ' n).2.1) (fun n => hR'pos (n + N₀))
    exact transfer_theorem_1_2_conclusions d ℓ 1 N₀ L R' hR'pos ρ hpos htr ρ'
      (fun n => (hρ' n).1) (fun n => (hρ' n).2.1) _ herr_lim hℓ hclose μ_dpp hinf_res.1 hinf_res.2.1 hinf_res.2.2
  · -- Regime 3: `IsNearTJGround` with `δ R^d → ∞` → directly `isNearInfUGround_of_isNearTJGround`!
    have hJ_div : Tendsto (fun n => exchangeJ (U n) / (holeDensity d (L n) (h n)) ^ (1 + 2 / d.toReal)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ((holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) ^ (1 + 2 / d.toReal))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by positivity)).comp hδR_top)
      refine h1.congr fun n => ?_
      have hUp := hU n; have hδp := hδpos n
      have hRp : 0 < polaronR d (U n) := by unfold polaronR exchangeJ; positivity
      have hJeq : exchangeJ (U n) = (polaronR d (U n)) ^ (-(d.toReal + 2)) := by
        rw [Real.rpow_neg hRp.le]
        exact eq_inv_of_mul_eq_one_left (exchangeJ_mul_polaronR d hUp)
      rw [hJeq, Real.mul_rpow hδp.le (Real.rpow_nonneg hRp.le _), ← Real.rpow_mul hRp.le,
        show d.toReal * (1 + 2 / d.toReal) = d.toReal + 2 by field_simp [hd_pos.ne'],
        mul_inv, Real.rpow_neg hRp.le, div_eq_mul_inv, mul_comm]; ring
    let η' : ℕ → ℝ := fun n => η n + (2 * d.toReal * (torusSites d (L n) : ℝ)) * exchangeJ (U n)
    have hη' : Tendsto (fun n => η' n / ((holeDensity d (L n) (h n)) ^ (1 + 2 / d.toReal) * (torusSites d (L n) : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => η n / ((holeDensity d (L n) (h n)) ^ (1 + 2 / d.toReal) * (torusSites d (L n) : ℝ)) +
          2 * d.toReal * (exchangeJ (U n) / (holeDensity d (L n) (h n)) ^ (1 + 2 / d.toReal))) atTop (𝓝 0) := by
        simpa using hη.add (hJ_div.const_mul (2 * d.toReal))
      refine h1.congr fun n => ?_
      have hNp : (0 : ℝ) < (torusSites d (L n) : ℝ) := by unfold torusSites; exact_mod_cast pow_pos (NeZero.pos (L n)) d.toNat
      dsimp only [η']; field_simp [hNp.ne', (Real.rpow_pos_of_pos (hδpos n) _).ne']
    exact theorem_1_2_inf_nearInfU d L hL h hh ρ η' hη'
      (fun n => isNearInfUGround_of_isNearTJGround d (L n) (hL n) (hU n) (h n) (hh n).2 (ρ n) (htJ n))
      hδ hLδ ℓ hℓ μ_dpp hμ_dpp hpos htr hR'pos

end Theorem12Inf

/-- **Theorem 1.1 (`U = ∞`, proved directly from `theorem_1_2_inf_proved` + `Sec45.uniform_ferro_of_boxSpin`).** -/
theorem theorem_1_1_infU_proved (d : Dim)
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
        |(1 / 4 : ℝ) - avgSpinDot (ρ n) y| ≤ ε := by
  have hm_pos : 0 < fermiEnergyInf d := fermiEnergyInf_pos d
  obtain ⟨μ_dpp, hμ_dpp⟩ := Holes.dpp_exists d (fermiEnergyInf d) (6 * ℓ) hm_pos (by positivity)
  have hR'pos : ∀ n, 0 < (holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal) := fun n => by
    apply Real.rpow_pos_of_pos
    unfold holeDensity torusSites
    have hh1 : (0 : ℝ) < (h n : ℝ) := Nat.cast_pos.mpr (hh n).1
    exact div_pos hh1 (by exact_mod_cast pow_pos (NeZero.pos (L n)) d.toNat)
  have h12 := theorem_1_2_inf_proved d L hL h hh ρ (Or.inl hground) hδ hLδ (6 * ℓ) (by positivity)
    μ_dpp hμ_dpp (fun n => (hground n).1) (fun n => (hground n).2.1) hR'pos
  exact Sec45.uniform_ferro_of_boxSpin d ℓ hℓ L hL h hh ρ
    (fun n => (hground n).1) (fun n => (hground n).2.1) (fun n => (hground n).2.2.1)
    hδ hLδ h12.2.1

/-! ## Module 5D: Proof of Theorem 1.2 (`0 < c < ∞`) -/

section Theorem12Finite

open HubbardCoexistence.Phys HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
  HubbardDoping.Spin HubbardDoping.Body HubbardFerro.Excess HubbardTexture

private lemma fermiL1_kappa_eq (d : Dim) :
    fermiL1 d * (kappaConst d) ^ (1 + d.toReal / 2) = exchangeDensity d.toNat := by
  have ha : 0 < exchangeDensity d.toNat := exchangeDensity_pos' d
  have hf : 0 < fermiL1 d := by unfold fermiL1 unitBallVol Dim.toReal; cases d <;> positivity
  have hd : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  unfold kappaConst
  rw [← Real.rpow_mul (by positivity), show 2 / (d.toReal + 2) * (1 + d.toReal / 2) = 1 by field_simp [show d.toReal + 2 ≠ 0 by linarith]; ring,
    Real.rpow_one, mul_div_cancel₀ _ hf.ne']

private lemma fermiEnergy_pos' (d : Dim) {c : ℝ} (hc : 0 < c) : 0 < fermiEnergy d c := by
  have ha : 0 < exchangeDensity d.toNat := exchangeDensity_pos' d
  have hf : 0 < fermiL1 d := by unfold fermiL1 unitBallVol Dim.toReal; cases d <;> positivity
  have hv : 0 < unitBallVol d := by unfold unitBallVol; cases d <;> positivity
  unfold fermiEnergy kappaConst; split_ifs <;> positivity

private lemma fermiL1_fermiEnergy_gt (d : Dim) {c : ℝ} (hc : rhoStarConst d < c) :
    exchangeDensity d.toNat < fermiL1 d * (fermiEnergy d c) ^ (1 + d.toReal / 2) := by
  have hrho_pos : 0 < rhoStarConst d := rhoStarConst_pos' d
  have hc_pos : 0 < c := lt_trans hrho_pos hc
  have hd : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hf : 0 < fermiL1 d := by unfold fermiL1 unitBallVol; cases d <;> positivity
  have hv : 0 < unitBallVol d := by unfold unitBallVol; cases d <;> positivity
  have hκ_pos : 0 < kappaConst d := by
    have ha := exchangeDensity_pos' d
    unfold kappaConst; positivity
  have hlt_m : kappaConst d < fermiEnergy d c := by
    unfold fermiEnergy; rw [ite_eq_right (not_le.mpr hc)]
    have hdens_eq : fermiDensity d ((c * (2 * Real.pi) ^ d.toNat / unitBallVol d) ^ (2 / d.toReal)) = c := by
      unfold fermiDensity
      rw [← Real.rpow_mul (by positivity), show 2 / d.toReal * (d.toReal / 2) = 1 by field_simp [hd.ne'],
        Real.rpow_one]
      field_simp [hv.ne', (pow_pos (mul_pos two_pos Real.pi_pos) d.toNat).ne']
    by_contra hle; push Not at hle
    have hmono : fermiDensity d ((c * (2 * Real.pi) ^ d.toNat / unitBallVol d) ^ (2 / d.toReal)) ≤ fermiDensity d (kappaConst d) := by
      unfold fermiDensity
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle (by positivity)) (by positivity)
    rw [hdens_eq] at hmono
    exact not_lt_of_ge hmono hc
  rw [← fermiL1_kappa_eq d]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hκ_pos.le hlt_m (by positivity)) hf

/-- Difference of `tjBoxSpinSq` across `coupled_torus_measurement` outcomes (using `tjBoxSpinSq_eq_sing`). -/
private lemma tjBoxSpinSq_meas_diff {d L n : ℕ} [NeZero L]
    (φ : TJConf (Site d L) → ℂ) (Ψ : Fin n → TJConf (Site d L) → ℂ)
    (W : Finset (Site d L)) {ε : ℝ} (hε : 0 ≤ ε)
    (hhole : ∀ X : Finset (Site d L),
      ∑ ω, ∑ η : TJConf (Site d L), (if holes η = X then ‖Ψ ω η‖ ^ 2 else 0) =
        ∑ η : TJConf (Site d L), if holes η = X then ‖φ η‖ ^ 2 else 0)
    (hsing : ∀ x y : Site d L,
      ‖∑ ω, ⟪sing x y (WithLp.toLp 2 (Ψ ω)), WithLp.toLp 2 (Ψ ω)⟫_ℂ -
        ⟪sing x y (WithLp.toLp 2 φ), WithLp.toLp 2 φ⟫_ℂ‖ ≤ ε) :
    |tjBoxSpinSq W φ - ∑ ω, tjBoxSpinSq W (Ψ ω)| ≤ ε * (W.card : ℝ) ^ 2 := by
  have hhole_fun : ∀ (g : Finset (Site d L) → ℝ),
      ∑ ω, ∑ η : TJConf (Site d L), g (holes η) * ‖Ψ ω η‖ ^ 2 =
      ∑ η : TJConf (Site d L), g (holes η) * ‖φ η‖ ^ 2 := fun g => by
    have hfib : ∀ χ : TJConf (Site d L) → ℂ,
        ∑ η : TJConf (Site d L), g (holes η) * ‖χ η‖ ^ 2 =
        ∑ X : Finset (Site d L), g X * ∑ η : TJConf (Site d L), if holes η = X then ‖χ η‖ ^ 2 else 0 := fun χ => by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (TJConf (Site d L))))
        (t := (Finset.univ : Finset (Finset (Site d L)))) (g := holes) (fun _ _ => Finset.mem_univ _)
        (fun η => g (holes η) * ‖χ η‖ ^ 2)
      rw [← h1]; refine Finset.sum_congr rfl fun X _ => ?_
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => by split_ifs with h <;> simp [h]
    simp_rw [hfib]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => by rw [← Finset.mul_sum, hhole X]
  have hnsq_eq : ∑ ω, nsq (Ψ ω) = nsq φ := by simpa [nsq] using hhole_fun (fun _ => 1)
  have hvac_eq : ∀ x : Site d L, ∑ ω, vacProb x (Ψ ω) = vacProb x φ := fun x => by
    have h1 := hhole_fun (fun X => if x ∈ X then 1 else 0)
    have hrew : ∀ χ : TJConf (Site d L) → ℂ,
        ∑ η : TJConf (Site d L), (if x ∈ holes η then (1 : ℝ) else 0) * ‖χ η‖ ^ 2 = vacProb x χ := fun χ => by
      unfold vacProb; exact Finset.sum_congr rfl fun η _ => by
        by_cases h : η x = none <;> simp [holes, h]
    simpa only [hrew] using h1
  have hocc2_eq : ∀ x y : Site d L,
      (∑ ω, ∑ η : TJConf (Site d L), if η x ≠ none ∧ η y ≠ none then ‖Ψ ω η‖ ^ 2 else 0) =
      ∑ η : TJConf (Site d L), if η x ≠ none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0 := fun x y => by
    have h1 := hhole_fun (fun X => if x ∉ X ∧ y ∉ X then 1 else 0)
    have hrew : ∀ χ : TJConf (Site d L) → ℂ,
        ∑ η : TJConf (Site d L), (if x ∉ holes η ∧ y ∉ holes η then (1 : ℝ) else 0) * ‖χ η‖ ^ 2 =
        ∑ η : TJConf (Site d L), if η x ≠ none ∧ η y ≠ none then ‖χ η‖ ^ 2 else 0 := fun χ =>
      Finset.sum_congr rfl fun η _ => by by_cases hx : η x = none <;> by_cases hy : η y = none <;> simp [holes, hx, hy]
    simpa only [hrew] using h1
  simp_rw [tjBoxSpinSq_eq_sing, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ i : Fin n, (∑ x ∈ W, nsq (Ψ i) - ∑ x ∈ W, vacProb x (Ψ i))) =
      ∑ x ∈ W, nsq φ - ∑ x ∈ W, vacProb x φ := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.univ) (t := W),
      Finset.sum_comm (s := Finset.univ) (t := W)]
    simp_rw [hnsq_eq, hvac_eq]
  have h2 : (∑ ω, ∑ x ∈ W, ∑ y ∈ W.erase x, ∑ η : TJConf (Site d L), if η x ≠ none ∧ η y ≠ none then ‖Ψ ω η‖ ^ 2 else 0) =
      ∑ x ∈ W, ∑ y ∈ W.erase x, ∑ η : TJConf (Site d L), if η x ≠ none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => hocc2_eq x y
  rw [h1, h2]
  have hsub : ((3 / 4 : ℝ) * (∑ x ∈ W, nsq φ - ∑ x ∈ W, vacProb x φ) +
        (1 / 4 : ℝ) * ∑ x ∈ W, ∑ y ∈ W.erase x, (∑ η, if η x ≠ none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0) -
        ∑ x ∈ W, ∑ y ∈ W.erase x, (⟪sing x y (WithLp.toLp 2 φ), WithLp.toLp 2 φ⟫_ℂ).re) -
      ((3 / 4 : ℝ) * (∑ x ∈ W, nsq φ - ∑ x ∈ W, vacProb x φ) +
        (1 / 4 : ℝ) * ∑ x ∈ W, ∑ y ∈ W.erase x, (∑ η, if η x ≠ none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0) -
        ∑ ω, ∑ x ∈ W, ∑ y ∈ W.erase x, (⟪sing x y (WithLp.toLp 2 (Ψ ω)), WithLp.toLp 2 (Ψ ω)⟫_ℂ).re) =
      ∑ x ∈ W, ∑ y ∈ W.erase x,
        ((∑ ω, ⟪sing x y (WithLp.toLp 2 (Ψ ω)), WithLp.toLp 2 (Ψ ω)⟫_ℂ) -
          ⟪sing x y (WithLp.toLp 2 φ), WithLp.toLp 2 φ⟫_ℂ).re := by
    have hswap : (∑ ω, ∑ x ∈ W, ∑ y ∈ W.erase x, (⟪sing x y (WithLp.toLp 2 (Ψ ω)), WithLp.toLp 2 (Ψ ω)⟫_ℂ).re) =
        ∑ x ∈ W, ∑ y ∈ W.erase x, (∑ ω, ⟪sing x y (WithLp.toLp 2 (Ψ ω)), WithLp.toLp 2 (Ψ ω)⟫_ℂ).re := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Complex.re_sum _ _).symm
    rw [hswap]; simp_rw [Complex.sub_re, Finset.sum_sub_distrib]; ring
  rw [hsub]
  calc |∑ x ∈ W, ∑ y ∈ W.erase x, _|
      ≤ ∑ x ∈ W, ∑ y ∈ W.erase x, |((∑ ω, ⟪sing x y (WithLp.toLp 2 (Ψ ω)), WithLp.toLp 2 (Ψ ω)⟫_ℂ) -
          ⟪sing x y (WithLp.toLp 2 φ), WithLp.toLp 2 φ⟫_ℂ).re| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _x ∈ W, ∑ _y ∈ W.erase _x, ε := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        (Complex.abs_re_le_norm _).trans (hsing x y)
    _ ≤ ∑ _x ∈ W, ∑ _y ∈ W, ε := Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x W) fun _ _ _ => hε
    _ = ε * (W.card : ℝ) ^ 2 := by simp [sq]; ring

set_option maxHeartbeats 4000000 in
/-- Core proof of Theorem 1.2 (`0 < c < ∞`) for any `IsNearTJGround` sequence. -/
private lemma theorem_1_2_nearTJ (d : Dim) (c : ℝ) (hc : 0 < c)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (U : ℕ → ℝ) (hU : ∀ n, 0 < U n) (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (η : ℕ → ℝ) (hη : Tendsto (fun n => η n / ((torusSites d (L n) : ℝ) * exchangeJ (U n))) atTop (𝓝 0))
    (htJ : ∀ n, IsNearTJGround d (L n) (U n) (h n) (η n) (ρ n))
    (hR : Tendsto (fun n => polaronR d (U n)) atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop)
    (hc_lim : Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop (𝓝 c))
    (ℓ : ℝ) (hℓ : 0 < ℓ)
    (μ_dpp : ProbabilityMeasure (PointConfig d.toNat ℓ))
    (hμ_dpp : IsDeterminantalProcess d (fermiEnergy d c) ℓ μ_dpp)
    (hp0 : 0 ≤ ferroFrac d c) (hp1 : ferroFrac d c ≤ 1)
    (hpos : ∀ n, (ρ n).IsPositive) (htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
    (hRpos : ∀ n, 0 < polaronR d (U n)) :
    Tendsto (fun n => holeProcessLaw d (L n) (polaronR d (U n)) ℓ (hRpos n) (ρ n) (hpos n) (htr n))
      atTop (𝓝 (mixEmpty (ferroFrac d c) hp0 hp1 μ_dpp)) ∧
    ferroFrac d c ≤ Filter.liminf (fun n => avgBoxSpinNorm d (L n) (polaronR d (U n)) ℓ (ρ n)) atTop ∧
    Tendsto (fun n => avgEventASpinNorm d (L n) (polaronR d (U n)) ℓ (ρ n) -
      avgEventAProb d (L n) (polaronR d (U n)) ℓ (ρ n)) atTop (𝓝 0) := by
  let R : ℕ → ℝ := fun n => polaronR d (U n)
  let m_c : ℝ := fermiEnergy d c
  let a_ex : ℝ := exchangeDensity d.toNat
  have hd_pos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hd_eq : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
  have hd2 : 2 ≤ d.toNat := by cases d <;> norm_num [Dim.toNat]
  have hm_pos : 0 < m_c := fermiEnergy_pos' d hc
  have ha_pos : 0 < a_ex := exchangeDensity_pos' d
  have hrho_pos : 0 < rhoStarConst d := rhoStarConst_pos' d
  have hfl1_pos : 0 < fermiL1 d := by unfold fermiL1 unitBallVol; cases d <;> positivity
  have hJ_eq_R : ∀ n, exchangeJ (U n) = (R n) ^ (-(d.toReal + 2)) := fun n => by
    have hUp := hU n; have hRp := hRpos n
    rw [Real.rpow_neg hRp.le]
    exact eq_inv_of_mul_eq_one_left (exchangeJ_mul_polaronR d hUp)
  have hNpos : ∀ n, (0 : ℝ) < (torusSites d (L n) : ℝ) := fun n => by
    unfold torusSites; exact_mod_cast pow_pos (NeZero.pos (L n)) d.toNat
  obtain ⟨C_meas, hCmeas, hmeas⟩ := coupled_torus_measurement d.toNat hd2
  obtain ⟨C_cell, hCcell, hcell_le⟩ := HubbardCoexistence.Phys.cellSinglets_le d.toNat (by omega)
  obtain ⟨C_sumc, hCsumc, hsumc⟩ := HubbardCoexistence.Phys.sum_cellSinglets d.toNat
  obtain ⟨C_exm, hCexm, hexm⟩ := HubbardCoexistence.Phys.torus_exMax d.toNat (by omega)
  obtain ⟨c₁_21, C_21, hc₁_21, hC21, hL21_raw⟩ := Excess.lemma_2_1_proved d
  obtain ⟨C_22, hC22, hL22_raw⟩ := Excess.lemma_2_2_proved d
  -- Choose `C_X` and `C_p` uniformly for both `c ≤ ρ_*` and `c > ρ_*`!
  let C_X : ℝ := 4 + 2 * a_ex + 4 * m_c * c + 4 * c + 2 * fermiL1 d * m_c ^ (1 + d.toReal / 2)
  let Δ_gt : ℝ := if c ≤ rhoStarConst d then 1 else fermiL1 d * m_c ^ (1 + d.toReal / 2) - a_ex
  have hΔ_pos : 0 < Δ_gt := by
    dsimp only [Δ_gt]; split_ifs with hle
    · exact one_pos
    · linarith [fermiL1_fermiEnergy_gt d (lt_of_not_ge hle)]
  let C_p : ℝ := max (C_X / Δ_gt) ((rhoStarConst d)⁻¹ * (4 * rhoStarConst d + 6 * C_21 * (2 * m_c ^ (d.toReal / 2) + 2 * m_c⁻¹ * C_X) + 4 * c + 4))
  refine assemble_theorem_1_2_from_ensemble d m_c c (ferroFrac d c) ℓ hm_pos hc hp0 hp1 hℓ
    L h hh R hRpos hR hLR hc_lim ρ hpos htr μ_dpp hμ_dpp ⟨C_X, C_p, by positivity, by positivity, ?_⟩
  intro ζ hζ hζ1 η_b hη_b μ_b hμ_b
  -- Strengthen `(η_b, μ_b)` with `lemma_2_1_proved`, `lemma_2_2_proved`, and `fermi_rho_and_negE_asymp` (for `c ≤ ρ_*`)!
  have hcomb_b : ∀ k : ℕ, ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ r : ℝ, 0 < r → ∃ μ₀ : ℝ, 0 < μ₀ ∧
      (1 ≤ k → r ≤ η₀ → ∀ (R_v : ℝ) (s₀ : ℕ), 0 < R_v → m_c * R_v ^ (-2 : ℤ) ≤ μ₀ → 1 ≤ s₀ →
        let μ := m_c * R_v ^ (-2 : ℤ)
        r / 2 ≤ Real.sqrt μ * (2 ^ k * (s₀ : ℝ)) → Real.sqrt μ * (2 ^ k * (s₀ : ℝ)) ≤ r →
        |R_v ^ d.toNat * fermiRho d k s₀ μ - fermiDensity d m_c| ≤ ζ * fermiDensity d m_c ∧
        (∀ (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
          (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
          (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) → IsAdmissibleGamma Ω χ Γ →
          let X := excessX d k s₀ μ Ω χ Γ
          let B := C_21 * (μ ^ (d.toReal / 2) * (Ω.card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X) ^ (1 / 2 : ℝ) + C_21 * (μ⁻¹ * X)
          (c₁_21 * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ + c₁_21 * turnW d k s₀ Ω χ Γ ≤ X ∧
            hsDistSq d k s₀ μ Ω χ Γ ≤ B ∧
            0 ≤ fermiRho d k s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d k s₀ μ) Ω Γ ∧
            fermiRho d k s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d k s₀ μ) Ω Γ ≤ 3 * B ∧
            momTrace (fun p => 1 - fermiInd d k s₀ μ p) Ω Γ ≤ 3 * B ∧
            impurityTrace Γ ≤ 3 * B ∧ 0 ≤ X) ∧
          (∀ y : Fin d.toNat → ℤ,
            ∑' x : Fin d.toNat → ℤ, ∑ a : Fin 3, (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2 ≤
              4 * (1 + μ * ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2) * boundaryB d μ Ω χ))) := fun k => by
    by_cases hk : 1 ≤ k
    · obtain ⟨η₁, hη₁, h1⟩ := hL21_raw k hk
      obtain ⟨η₂, hη₂, h2⟩ := hL22_raw k hk
      obtain ⟨η₃, hη₃, h3⟩ := Excess.fermi_rho_and_negE_asymp d k hk hζ
      refine ⟨min (η_b k) (min η₁ (min η₂ η₃)), lt_min (hη_b k) (lt_min hη₁ (lt_min hη₂ hη₃)), fun r hr => ?_⟩
      by_cases hrle : r ≤ min (η_b k) (min η₁ (min η₂ η₃))
      · obtain ⟨μ₁, hμ₁, hm1⟩ := h1 r hr (hrle.trans ((min_le_right _ _).trans (min_le_left _ _)))
        obtain ⟨μ₂, hμ₂, hm2⟩ := h2 r hr (hrle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        obtain ⟨μ₃, hμ₃, hm3⟩ := h3 r hr (hrle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        refine ⟨min (μ_b k r) (min μ₁ (min μ₂ μ₃)), lt_min (hμ_b k r hr) (lt_min hμ₁ (lt_min hμ₂ hμ₃)),
          fun _ _ R_v s₀ hRv hμle hs₀ hlo hhi => ?_⟩
        have hμpos : 0 < m_c * R_v ^ (-2 : ℤ) := by positivity
        have hμ1 := hμle.trans ((min_le_right _ _).trans (min_le_left _ _))
        have hμ2 := hμle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have hμ3 := hμle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        refine ⟨?_, fun Ω χ Γ hχ hΓ => ?_⟩
        · have hrho := (hm3 (m_c * R_v ^ (-2 : ℤ)) s₀ hμpos hμ3 hs₀ hlo hhi).1
          have hdens : fermiDensity d (m_c * R_v ^ (-2 : ℤ)) = fermiDensity d m_c * (R_v ^ d.toNat)⁻¹ := by
            unfold fermiDensity
            rw [Real.mul_rpow hm_pos.le (by positivity), ← Real.rpow_intCast R_v (-2 : ℤ), ← Real.rpow_mul hRv.le,
              show ((-2 : ℤ) : ℝ) * (d.toReal / 2) = -d.toReal by push_cast; ring,
              Real.rpow_neg hRv.le, ← hd_eq, Real.rpow_natCast]; ring
          rw [hdens] at hrho
          have hRd_pos : 0 < R_v ^ d.toNat := pow_pos hRv d.toNat
          calc |R_v ^ d.toNat * fermiRho d k s₀ (m_c * R_v ^ (-2 : ℤ)) - fermiDensity d m_c|
              = |R_v ^ d.toNat * (fermiRho d k s₀ (m_c * R_v ^ (-2 : ℤ)) - fermiDensity d m_c * (R_v ^ d.toNat)⁻¹)| := by
                congr 1; field_simp [hRd_pos.ne']
            _ = R_v ^ d.toNat * |fermiRho d k s₀ (m_c * R_v ^ (-2 : ℤ)) - fermiDensity d m_c * (R_v ^ d.toNat)⁻¹| := by
                rw [abs_mul, abs_of_pos hRd_pos]
            _ ≤ R_v ^ d.toNat * (ζ * (fermiDensity d m_c * (R_v ^ d.toNat)⁻¹)) :=
                mul_le_mul_of_nonneg_left hrho hRd_pos.le
            _ = ζ * fermiDensity d m_c := by field_simp [hRd_pos.ne']
        · have h21 := hm1 (m_c * R_v ^ (-2 : ℤ)) s₀ hμpos hμ1 hs₀ hlo hhi Ω χ Γ hχ hΓ
          have h22 := hm2 (m_c * R_v ^ (-2 : ℤ)) s₀ hμpos hμ2 hs₀ hlo hhi Ω χ Γ hχ hΓ
          have hX0 : 0 ≤ excessX d k s₀ (m_c * R_v ^ (-2 : ℤ)) Ω χ Γ := by
            have hW0 := (excessX_eq_pos_neg_sub_turnW d k s₀ hk hs₀ (m_c * R_v ^ (-2 : ℤ)) Ω χ hχ Γ hΓ).2
            have hB0 : 0 ≤ boundaryB d (m_c * R_v ^ (-2 : ℤ)) Ω χ := by
              unfold boundaryB; refine integral_nonneg fun K => mul_nonneg ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              exact le_min (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hμpos.le) zero_le_one
            linarith [h21.1, mul_nonneg (mul_nonneg hc₁_21.le (Real.rpow_nonneg hμpos.le (1 + d.toReal / 2))) hB0, mul_nonneg hc₁_21.le hW0]
          exact ⟨⟨h21.1, h21.2.2.1, h21.2.2.2.1, h21.2.2.2.2.1, h21.2.2.2.2.2.1, h21.2.2.2.2.2.2, hX0⟩, h22.1⟩
      · exact ⟨μ_b k r, hμ_b k r hr, fun _ hle => absurd hle hrle⟩
    · exact ⟨η_b k, hη_b k, fun r hr => ⟨μ_b k r, hμ_b k r hr, fun h1 => absurd h1 hk⟩⟩
  choose η_b' hη_b' hrest' using hcomb_b
  have hμ_ex' : ∀ (k : ℕ) (r : ℝ), ∃ μ₀ : ℝ, (0 < r → 0 < μ₀ ∧ _) := fun k r => by
    by_cases hr : 0 < r
    · obtain ⟨μ₀, hμ₀, hs⟩ := hrest' k r hr; exact ⟨μ₀, fun _ => ⟨hμ₀, hs⟩⟩
    · exact ⟨1, fun h => absurd h hr⟩
  choose μ_b' hμ_spec' using hμ_ex'
  -- Pass `min (η_b k) (η_b' k)` and `min (μ_b k r) (μ_b' k r)` to `coupled_retained_excess`!
  obtain ⟨n₀, η_sc, ε₀, C₁, Q₀, hn₀, hη_pos, hη_le_both, hε₀, hμ₀_bd, hC₁, hQ₀, hcre⟩ :=
    coupled_retained_excess d ζ m_c m_c hζ hζ1 hm_pos le_rfl
      (fun k => min (η_b k) (η_b' k)) (fun k => lt_min (hη_b k) (hη_b' k))
      (fun k r => min (μ_b k r) (μ_b' k r)) (fun k r hr => lt_min (hμ_b k r hr) (hμ_spec' k r hr).1)
  refine ⟨n₀, η_sc, hn₀, hη_pos, hη_le_both.trans (min_le_left _ _), fun ε_err hε_err => ?_⟩
  let ε_e : ℝ := min (min 1 ζ) ε_err
  have hεe_pos : 0 < ε_e := lt_min (lt_min one_pos hζ) hε_err
  have hεe_le1 : ε_e ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεe_leζ : ε_e ≤ ζ := (min_le_left _ _).trans (min_le_right _ _)
  have hεe_le : ε_e ≤ ε_err := min_le_right _ _
  let η₁ : ℝ := min (a_ex / 4) ζ
  have hη₁_pos : 0 < η₁ := lt_min (by positivity) hζ
  have hη₁_le : η₁ ≤ ζ := min_le_right _ _
  -- Energy upper bound from `Total.doping_energy_upper_all_c`!
  let ε_u : ℝ := min (ε_e / 8) (c / 2)
  have hεu_pos : 0 < ε_u := lt_min (by positivity) (by positivity)
  have hdup := Total.doping_energy_upper_all_c d c hc L hL U hU h hh hR hLR hc_lim ε_u hεu_pos
  -- Scales `l_m = ⌊R^{3/4}⌋₊`, `q_m = ⌊R^{1/4}⌋₊`
  let lm : ℕ → ℕ := fun n => max 1 ⌊(R n) ^ ((3 : ℝ) / 4)⌋₊
  let qm : ℕ → ℕ := fun n => max 1 ⌊(R n) ^ ((1 : ℝ) / 4)⌋₊
  have hlm_top : Tendsto (fun n => (lm n : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_mono (fun n => by
      dsimp only [Function.comp_apply, R]
      have : (⌊(polaronR d (U n)) ^ ((3 : ℝ) / 4)⌋₊ : ℝ) ≤ (lm n : ℝ) := by exact_mod_cast le_max_right 1 _
      linarith [Nat.lt_floor_add_one ((polaronR d (U n)) ^ ((3 : ℝ) / 4))])
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hR).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  have hqm_top : Tendsto (fun n => (qm n : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_mono (fun n => by
      dsimp only [Function.comp_apply, R]
      have : (⌊(polaronR d (U n)) ^ ((1 : ℝ) / 4)⌋₊ : ℝ) ≤ (qm n : ℝ) := by exact_mod_cast le_max_right 1 _
      linarith [Nat.lt_floor_add_one ((polaronR d (U n)) ^ ((1 : ℝ) / 4))])
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hR).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  have hqm_div_lmd : Tendsto (fun n => (qm n : ℝ) / (lm n : ℝ) ^ d.toNat) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) (g := fun n => 4 * (R n) ^ (-(1 : ℝ) / 4)) ?_ ?_
    · filter_upwards [hR.eventually (eventually_ge_atTop (16 : ℝ))] with n hRn
      have hRp := hRpos n
      have hR34 : 2 ≤ (R n) ^ ((3 : ℝ) / 4) := by
        have h1 : (16 : ℝ) ^ ((3 : ℝ) / 4) ≤ (R n) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hRn (by norm_num)
        have h2 : (2 : ℝ) ≤ (16 : ℝ) ^ ((3 : ℝ) / 4) := by
          have : (2 : ℝ) ^ 4 = 16 := by norm_num
          rw [← this, ← Real.rpow_natCast 2 4, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      have hR14 : 2 ≤ (R n) ^ ((1 : ℝ) / 4) := by
        have h1 : (16 : ℝ) ^ ((1 : ℝ) / 4) ≤ (R n) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hRn (by norm_num)
        have h2 : (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := by
          have : (2 : ℝ) ^ 4 = 16 := by norm_num
          rw [← this, ← Real.rpow_natCast 2 4, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      have hlm_ge : (1 / 2 : ℝ) * (R n) ^ ((3 : ℝ) / 4) ≤ (lm n : ℝ) := by
        have h1 : (R n) ^ ((3 : ℝ) / 4) - 1 ≤ (⌊(R n) ^ ((3 : ℝ) / 4)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one ((R n) ^ ((3 : ℝ) / 4))]
        have h2 : (⌊(R n) ^ ((3 : ℝ) / 4)⌋₊ : ℝ) ≤ (lm n : ℝ) := by exact_mod_cast le_max_right 1 _
        linarith
      have hqm_le : (qm n : ℝ) ≤ (R n) ^ ((1 : ℝ) / 4) := by
        have h1 : 1 ≤ ⌊(R n) ^ ((1 : ℝ) / 4)⌋₊ := Nat.one_le_iff_ne_zero.mpr (by
          have : (1 : ℝ) ≤ (R n) ^ ((1 : ℝ) / 4) := by linarith
          exact (Nat.floor_pos.mpr this).ne')
        have h2 : qm n = ⌊(R n) ^ ((1 : ℝ) / 4)⌋₊ := max_eq_right h1
        rw [h2]; exact Nat.floor_le (by positivity)
      have hlm_pow : (1 / 4 : ℝ) * (R n) ^ ((3 : ℝ) / 2) ≤ (lm n : ℝ) ^ d.toNat := by
        have hsq : (1 / 4 : ℝ) * (R n) ^ ((3 : ℝ) / 2) ≤ (lm n : ℝ) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hlm_ge 2
          dsimp only [R] at h1 ⊢
          rw [mul_pow, ← Real.rpow_natCast (polaronR d (U n) ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hRp.le] at h1
          norm_num at h1; linarith
        have hlm1 : (1 : ℝ) ≤ (lm n : ℝ) := by exact_mod_cast le_max_left 1 _
        exact hsq.trans (pow_le_pow_right₀ hlm1 hd2)
      rw [div_le_iff₀ (pow_pos (by linarith : (0 : ℝ) < (lm n : ℝ)) d.toNat)]
      calc (qm n : ℝ) ≤ (R n) ^ ((1 : ℝ) / 4) := hqm_le
        _ = 4 * (R n) ^ (-(1 : ℝ) / 4) * ((1 / 4 : ℝ) * (R n) ^ ((3 : ℝ) / 2)) * (R n) ^ (-(1 : ℝ)) := by
            dsimp only [R]
            rw [show 4 * polaronR d (U n) ^ (-(1 : ℝ) / 4) * ((1 / 4 : ℝ) * polaronR d (U n) ^ ((3 : ℝ) / 2)) *
                polaronR d (U n) ^ (-(1 : ℝ)) =
              polaronR d (U n) ^ (-(1 : ℝ) / 4) * polaronR d (U n) ^ ((3 : ℝ) / 2) * polaronR d (U n) ^ (-(1 : ℝ)) by ring,
              ← Real.rpow_add hRp, ← Real.rpow_add hRp]; congr 1; norm_num
        _ ≤ 4 * (R n) ^ (-(1 : ℝ) / 4) * ((1 / 4 : ℝ) * (R n) ^ ((3 : ℝ) / 2)) := by
            have hRinv : (R n) ^ (-(1 : ℝ)) ≤ 1 := by
              rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ (by linarith)
            exact mul_le_of_le_one_right (by positivity) hRinv
        _ ≤ 4 * (R n) ^ (-(1 : ℝ) / 4) * (lm n : ℝ) ^ d.toNat := mul_le_mul_of_nonneg_left hlm_pow (by positivity)
    · have h0 := tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hR)
      refine ((h0.const_mul 4).congr fun n => ?_).trans (by rw [mul_zero])
      dsimp only [Function.comp_apply, R]
      rw [show -(1 : ℝ) / 4 = -(1 / 4 : ℝ) by ring, Real.rpow_neg (hRpos n).le]
  have hlm2_R2 : Tendsto (fun n => (lm n : ℝ) ^ 2 / (R n) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) (g := fun n => (R n) ^ (-(1 : ℝ) / 2)) ?_ ?_
    · filter_upwards [hR.eventually (eventually_ge_atTop (16 : ℝ))] with n hRn
      have hRp := hRpos n
      have hlm_le : (lm n : ℝ) ≤ (R n) ^ ((3 : ℝ) / 4) := by
        have h1 : (1 : ℝ) ≤ (R n) ^ ((3 : ℝ) / 4) := by
          have : (1 : ℝ) ^ ((3 : ℝ) / 4) ≤ (R n) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow zero_le_one (by linarith) (by norm_num)
          simpa using this
        have h2 : lm n = ⌊(R n) ^ ((3 : ℝ) / 4)⌋₊ := max_eq_right (Nat.floor_pos.mpr h1)
        rw [h2]; exact Nat.floor_le (by positivity)
      rw [div_le_iff₀ (pow_pos hRp 2)]
      calc (lm n : ℝ) ^ 2 ≤ ((R n) ^ ((3 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (by positivity) hlm_le 2
        _ = (R n) ^ (-(1 : ℝ) / 2) * (R n) ^ 2 := by
            dsimp only [R]
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hRp.le, ← Real.rpow_natCast (polaronR d (U n)) 2, ← Real.rpow_add hRp]
            congr 1; norm_num
    · have h0 := tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hR)
      refine h0.congr fun n => ?_
      dsimp only [Function.comp_apply, R]
      rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (hRpos n).le]
  have hlm_div_L : Tendsto (fun n => (lm n : ℝ) / (L n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (lm n : ℝ) / R n * ((L n : ℝ) / R n)⁻¹) atTop (𝓝 (0 * 0)) := by
      have hlmR : Tendsto (fun n => (lm n : ℝ) / R n) atTop (𝓝 0) := by
        have hsq := (Real.continuous_sqrt.tendsto 0).comp hlm2_R2
        rw [Real.sqrt_zero] at hsq
        refine hsq.congr fun n => ?_
        dsimp only [Function.comp_apply]
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_sq (hRpos n).le]
      exact hlmR.mul (tendsto_inv_atTop_zero.comp hLR)
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    have hRp := (hRpos n).ne'; have hLp : (L n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos (L n))).ne'
    dsimp only [R]; field_simp [hRp, hLp]
  have hL_top : Tendsto (fun n => (L n : ℝ)) atTop atTop := by
    have h1 := hLR.atTop_mul_atTop₀ hR
    exact h1.congr fun n => div_mul_cancel₀ _ (hRpos n).ne'
  -- Bound the kinetic energy constant `C_kin` for `∑ k₀, kin (Φ₀ k₀) ≤ C_kin * N * J`!
  let C_kin : ℝ := m_c * (2 * c) + a_ex + 2
  have hCkin_pos : 0 < C_kin := by dsimp only [C_kin]; linarith only [mul_pos hm_pos (mul_pos zero_lt_two hc), ha_pos]
  -- Filter all eventual bounds!
  have hR_div_lmd : Tendsto (fun n => (R n) * (qm n : ℝ) / (lm n : ℝ) ^ d.toNat) atTop (𝓝 0) := by
    -- Actually `(R n) * (qm / lm^d) ≤ 4 * R^{1 - 5/4} = 4 * R^{-1/4} → 0`!
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (mul_nonneg (hRpos n).le (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)) (g := fun n => 4 * (R n) ^ (-(1 : ℝ) / 4)) ?_ ?_
    · filter_upwards [hR.eventually (eventually_ge_atTop (16 : ℝ))] with n hRn
      have hRp := hRpos n
      have hlm_ge : (1 / 2 : ℝ) * (R n) ^ ((3 : ℝ) / 4) ≤ (lm n : ℝ) := by
        have hR34 : 2 ≤ (R n) ^ ((3 : ℝ) / 4) := by
          have h1 : (16 : ℝ) ^ ((3 : ℝ) / 4) ≤ (R n) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hRn (by norm_num)
          have h2 : (2 : ℝ) ≤ (16 : ℝ) ^ ((3 : ℝ) / 4) := by
            have : (2 : ℝ) ^ 4 = 16 := by norm_num
            rw [← this, ← Real.rpow_natCast 2 4, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith
        have h1 : (R n) ^ ((3 : ℝ) / 4) - 1 ≤ (⌊(R n) ^ ((3 : ℝ) / 4)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one ((R n) ^ ((3 : ℝ) / 4))]
        have h2 : (⌊(R n) ^ ((3 : ℝ) / 4)⌋₊ : ℝ) ≤ (lm n : ℝ) := by exact_mod_cast le_max_right 1 _
        linarith
      have hqm_le : (qm n : ℝ) ≤ (R n) ^ ((1 : ℝ) / 4) := by
        have hR14 : 2 ≤ (R n) ^ ((1 : ℝ) / 4) := by
          have h1 : (16 : ℝ) ^ ((1 : ℝ) / 4) ≤ (R n) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hRn (by norm_num)
          have h2 : (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := by
            have : (2 : ℝ) ^ 4 = 16 := by norm_num
            rw [← this, ← Real.rpow_natCast 2 4, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith
        have h2 : qm n = ⌊(R n) ^ ((1 : ℝ) / 4)⌋₊ := max_eq_right (Nat.floor_pos.mpr (by linarith))
        rw [h2]; exact Nat.floor_le (by positivity)
      have hlm_pow : (1 / 4 : ℝ) * (R n) ^ ((3 : ℝ) / 2) ≤ (lm n : ℝ) ^ d.toNat := by
        have hsq : (1 / 4 : ℝ) * (R n) ^ ((3 : ℝ) / 2) ≤ (lm n : ℝ) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hlm_ge 2
          dsimp only [R] at h1 ⊢
          rw [mul_pow, ← Real.rpow_natCast (polaronR d (U n) ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hRp.le] at h1; norm_num at h1; linarith
        exact hsq.trans (pow_le_pow_right₀ (by exact_mod_cast le_max_left 1 _ : (1 : ℝ) ≤ (lm n : ℝ)) hd2)
      have hlm_pos : (0 : ℝ) < (lm n : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast le_max_left 1 _)
      rw [div_le_iff₀ (pow_pos hlm_pos d.toNat)]
      calc R n * (qm n : ℝ) ≤ R n * (R n) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hqm_le hRp.le
        _ = 4 * (R n) ^ (-(1 : ℝ) / 4) * ((1 / 4 : ℝ) * (R n) ^ ((3 : ℝ) / 2)) := by
            dsimp only [R]
            rw [show 4 * polaronR d (U n) ^ (-(1 : ℝ) / 4) * ((1 / 4 : ℝ) * polaronR d (U n) ^ ((3 : ℝ) / 2)) =
              polaronR d (U n) ^ (-(1 : ℝ) / 4) * polaronR d (U n) ^ ((3 : ℝ) / 2) by ring,
              ← Real.rpow_one_add' hRp.le (by norm_num), ← Real.rpow_add hRp]; congr 1; norm_num
        _ ≤ 4 * (R n) ^ (-(1 : ℝ) / 4) * (lm n : ℝ) ^ d.toNat := mul_le_mul_of_nonneg_left hlm_pow (by positivity)
    · have h0 := tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hR)
      refine ((h0.const_mul 4).congr fun n => ?_).trans (by rw [mul_zero])
      dsimp only [Function.comp_apply, R]
      rw [show -(1 : ℝ) / 4 = -(1 / 4 : ℝ) by ring, Real.rpow_neg (hRpos n).le]
  -- Assemble the `Eventually` block!
  filter_upwards [hdup,
    hR.eventually (eventually_ge_atTop (1 / ε₀)),
    hLR.eventually (eventually_ge_atTop C₁),
    (tendsto_order.1 hlm_div_L).2 (1 / 200) (by norm_num),
    (tendsto_order.1 hc_lim).1 (c / 2) (by linarith),
    (tendsto_order.1 hc_lim).2 (2 * c) (by linarith),
    (tendsto_order.1 hc_lim).1 (c - min (c / 4) (ε_e / (8 * (m_c + 2 + Q₀ + 1)))) (by linarith [lt_min (show 0 < c / 4 by positivity) (show 0 < ε_e / (8 * (m_c + 2 + Q₀ + 1)) by positivity)]),
    (tendsto_order.1 hc_lim).2 (c + min (c / 4) (ε_e / (8 * (m_c + 2 + Q₀ + 1)))) (by linarith [lt_min (show 0 < c / 4 by positivity) (show 0 < ε_e / (8 * (m_c + 2 + Q₀ + 1)) by positivity)]),
    (tendsto_order.1 hη).2 (ε_e / 16) (by positivity),
    (tendsto_order.1 hqm_div_lmd).2 (ε_e / (4 * C_meas + 1)) (by positivity),
    (tendsto_order.1 hR_div_lmd).2 (min 1 (ε_e / (32 * C_meas * (Real.sqrt C_kin * Real.sqrt (2 * c) + C_meas * (2 * c) + 1) + 1))) (by positivity),
    (tendsto_order.1 hlm2_R2).2 (η₁ * (c / 2) * min (ε_e / (4 * C_meas * C_kin + 1)) (ε_e / (16 * Q₀ * (2 * c) * (C_meas * C_kin + 1) + 1))) (by positivity),
    (tendsto_inv_atTop_zero.comp hqm_top |> tendsto_order.1).2 (min (η₁ * min (ε_e / (4 * C_meas + 1)) (ε_e / (16 * Q₀ * (2 * c) * (C_meas + 1) + 1))) (ε_e / (16 * C_meas + 1))) (by positivity),
    (tendsto_inv_atTop_zero.comp hlm_top |> tendsto_order.1).2 (ε_e / (16 * (C_cell + C_sumc) + 1)) (by positivity),
    (tendsto_inv_atTop_zero.comp hL_top |> tendsto_order.1).2 (ε_e / (16 * C_exm + 1)) (by positivity)] with
    n hdup_n hRε hLRC hlmL hc_lo hc_hi hc_lo' hc_hi' hηn hq_lmd hR_q_lmd hlm2_n hqm_inv hlm_inv hL_inv
  have hRp := hRpos n
  have hNp := hNpos n
  have hJp : 0 < exchangeJ (U n) := by unfold exchangeJ; exact div_pos (by norm_num) (hU n)
  have hε_le : 1 / R n ≤ ε₀ := by rw [div_le_iff₀ hRp]; have := (div_le_iff₀ hε₀).mp hRε; linarith
  have hL_ge : C₁ / (1 / R n) ≤ (L n : ℝ) := by rw [one_div, div_inv_eq_mul]; exact (le_div_iff₀ hRp).mp hLRC
  let μ := m_c * (R n) ^ (-2 : ℤ)
  have hμ_eq : μ = m_c * (1 / R n) ^ 2 := by
    dsimp only [μ]; rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, one_div, inv_pow]
  have hμ_le_both : μ ≤ min (μ_b n₀ η_sc) (μ_b' n₀ η_sc) := by
    rw [hμ_eq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hε_le 2) hm_pos.le).trans hμ₀_bd
  refine ⟨hμ_le_both.trans (min_le_left _ _), ?_⟩
  -- Step 1: Decompose `ρ n` into `(K₀, Φ₀)` via `tj_ensemble_of_state`
  obtain ⟨K₀, Φ₀, hsupp0, hnsq0, htJ0, hhole0, hbox0, hevA0, hprob0⟩ :=
    tj_ensemble_of_state d (L n) (hL n) (h n) (hh n).2 (ρ n) (hpos n) (htr n) (htJ n).2.2.1
  -- Step 2: Apply `coupled_torus_measurement` to each `Φ₀ k₀` at `(lm n, qm n)`
  have h100lm : 100 * lm n ≤ L n := by
    have hLpos : (0 : ℝ) < (L n : ℝ) := Nat.cast_pos.mpr (NeZero.pos (L n))
    have h1 := (div_lt_iff₀ hLpos).mp hlmL
    have h2 : (100 * lm n : ℝ) ≤ (L n : ℝ) := by linarith
    exact_mod_cast h2
  have hmeas_k0 : ∀ k₀ : Fin K₀, ∃ (M_k : ℕ) (Ψ : Fin M_k → TJConf (Site d.toNat (L n)) → ℂ)
      (r : Fin M_k → (Fin d.toNat → Fin (L n + 1)) → ℝ), _ := fun k₀ =>
    hmeas (L n) (lm n) (qm n) (h n) (stdSign _) (Φ₀ k₀) (le_max_left 1 _) h100lm (le_max_left 1 _) (hsupp0 k₀)
  choose M_k Ψ r hmeas_spec using hmeas_k0
  -- Flatten `(k₀, s)` into `Fin K_ens` via `eFlat`
  let eFlat := (Fintype.equivFin (Σ k₀ : Fin K₀, Fin (M_k k₀))).symm
  let K_ens := Fintype.card (Σ k₀ : Fin K₀, Fin (M_k k₀))
  let Φ_f : Fin K_ens → TJConf (Site d.toNat (L n)) → ℂ := fun k => Ψ (eFlat k).1 (eFlat k).2
  let Ω_f : Fin K_ens → Finset (Site d.toNat (L n)) := fun k =>
    Finset.univ.filter fun x : Site d.toNat (L n) => r (eFlat k).1 (eFlat k).2 (torCell (lm n) x) ≤ η₁
  -- Step 3: Call `coupled_retained_excess` on each `(Φ_f k, Ω_f k)`
  have hcre_k : ∀ k : Fin K_ens, ∃ (s₀ l : ℕ) (v : Site d.toNat (L n))
      (nW M : ℕ) (c' : Fin nW → Site d.toNat (L n)) (m : Fin nW → Fin d.toNat → ℕ)
      (z : Fin nW → Site d.toNat (L n) → ℝ), _ := fun k =>
    hcre (1 / R n) μ (L n) (Ω_f k) orbSign (holeVec (Φ_f k)) (one_div_pos.mpr hRp) hε_le hL_ge
      hμ_eq.ge hμ_eq.le (orbSign_isSignRule d (L n)) (dummy_holeVec' (Φ_f k))
  choose s₀ l v nW M c' m z hcre_spec using hcre_k
  -- Helper for summing over `Fin K_ens` vs `∑ k₀, ∑ s`
  have hsum_flat : ∀ (g : (Σ k₀ : Fin K₀, Fin (M_k k₀)) → ℝ),
      ∑ k : Fin K_ens, g (eFlat k) = ∑ k₀ : Fin K₀, ∑ s : Fin (M_k k₀), g ⟨k₀, s⟩ := fun g => by
    rw [eFlat.sum_comp g, Fintype.sum_sigma]
  have hnsq_flat : ∑ k : Fin K_ens, nsq (Φ_f k) = 1 := by
    rw [hsum_flat (fun p => nsq (Ψ p.1 p.2))]
    simp_rw [(hmeas_spec _).2.2.1]; exact hnsq0
  have hhole_flat : ∀ X, holeSetProb (ρ n) X = ∑ k : Fin K_ens, sqn (holeVec (Φ_f k) X) := fun X => by
    rw [hhole0 X, hsum_flat (fun p => sqn (holeVec (Ψ p.1 p.2) X))]
    refine Finset.sum_congr rfl fun k₀ _ => ?_
    simp_rw [sqn_holeVec_eq_sum', Finset.sum_filter]
    exact ((hmeas_spec k₀).2.2.2.1 X).symm
  -- Step 4: Bound `boxSpinSq`, `eventASpinSq`, `eventAProb` preservation across `coupled_torus_measurement`
  have hbox_flat : ∀ W : Finset (Site d.toNat (L n)),
      |stateExpect (boxSpinSq W) (ρ n) - ∑ k : Fin K_ens, tjBoxSpinSq W (Φ_f k)| ≤ ε_err * (W.card : ℝ) ^ 2 := fun W => by
    rw [hbox0 W, hsum_flat (fun p => tjBoxSpinSq W (Ψ p.1 p.2)), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k₀ : Fin K₀, |tjBoxSpinSq W (Φ₀ k₀) - ∑ s : Fin (M_k k₀), tjBoxSpinSq W (Ψ k₀ s)|
        ≤ ∑ k₀ : Fin K₀, (C_meas * (qm n : ℝ) / (lm n : ℝ) ^ d.toNat * nsq (Φ₀ k₀)) * (W.card : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun k₀ _ => tjBoxSpinSq_meas_diff (Φ₀ k₀) (Ψ k₀) W
            (mul_nonneg (div_nonneg (mul_nonneg hCmeas.le (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _))
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            (hmeas_spec k₀).2.2.2.1 fun x y => ?_
          have h1 := (hmeas_spec k₀).2.2.2.2.2.2.2.2 x y (fun _ => 1) (fun _ => by norm_num)
          have hdia1 : ∀ χ : Amp (Site d.toNat (L n)), dia (fun _ : TJConf (Site d.toNat (L n)) => (1 : ℝ)) χ = χ := fun χ => by
            ext η; simp [dia]
          simpa only [hdia1] using h1
      _ = (C_meas * ((qm n : ℝ) / (lm n : ℝ) ^ d.toNat)) * (W.card : ℝ) ^ 2 := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hnsq0, mul_one]; ring
      _ ≤ ε_err * (W.card : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have h1 := mul_le_mul_of_nonneg_left hq_lmd.le hCmeas.le
          have h2 : C_meas * (ε_e / (4 * C_meas + 1)) ≤ ε_e := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith only [hεe_pos, hCmeas]
          linarith only [h1, h2, hεe_le]
  have hevA_flat : ∀ W : Finset (Site d.toNat (L n)),
      |stateExpect (hasHoleOp W * boxSpinSq W) (ρ n) - ∑ k : Fin K_ens, tjEventASpinSq W (Φ_f k)| ≤ ε_err * (W.card : ℝ) ^ 2 := fun W => by
    rw [hevA0 W, hsum_flat (fun p => tjEventASpinSq W (Ψ p.1 p.2)), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let indW : Finset (Site d.toNat (L n)) → ℝ := fun X => if (X ∩ W).Nonempty then 1 else 0
    have hindW_bd : ∀ X, |indW X| ≤ 1 := fun X => by dsimp only [indW]; split_ifs <;> norm_num
    calc ∑ k₀ : Fin K₀, |tjEventASpinSq W (Φ₀ k₀) - ∑ s : Fin (M_k k₀), tjEventASpinSq W (Ψ k₀ s)|
        ≤ ∑ k₀ : Fin K₀, (C_meas * (qm n : ℝ) / (lm n : ℝ) ^ d.toNat * nsq (Φ₀ k₀)) * (W.card : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun k₀ _ => ?_
          unfold tjEventASpinSq
          refine tjBoxSpinSq_meas_diff _ _ W
            (mul_nonneg (div_nonneg (mul_nonneg hCmeas.le (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _))
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            (fun X => ?_) (fun x y => ?_)
          · by_cases hXW : (X ∩ W).Nonempty
            · have hrew : ∀ χ : TJConf (Site d.toNat (L n)) → ℂ,
                  (∑ η : TJConf (Site d.toNat (L n)), if holes η = X then ‖if (holes η ∩ W).Nonempty then χ η else 0‖ ^ 2 else 0) =
                  ∑ η : TJConf (Site d.toNat (L n)), if holes η = X then ‖χ η‖ ^ 2 else 0 := fun χ =>
                Finset.sum_congr rfl fun η _ => by split_ifs with h1 h2 <;> [rfl; exact absurd (h1 ▸ hXW) h2; rfl]
              simp_rw [hrew]; exact (hmeas_spec k₀).2.2.2.1 X
            · have h0 : ∀ χ : TJConf (Site d.toNat (L n)) → ℂ,
                  (∑ η : TJConf (Site d.toNat (L n)), if holes η = X then ‖if (holes η ∩ W).Nonempty then χ η else 0‖ ^ 2 else 0) = 0 := fun χ =>
                Finset.sum_eq_zero fun η _ => by split_ifs with h1 h2 <;> [exact absurd (h1 ▸ h2) hXW; simp; rfl]
              simp_rw [h0, Finset.sum_const_zero]
          · have h1 := (hmeas_spec k₀).2.2.2.2.2.2.2.2 x y indW hindW_bd
            have h2 : ∀ χ : TJConf (Site d.toNat (L n)) → ℂ,
                WithLp.toLp 2 (fun η => if (holes η ∩ W).Nonempty then χ η else 0) =
                dia (fun η => indW (holes η)) (WithLp.toLp 2 χ) := fun χ => by
              ext η; by_cases h : (holes η ∩ W).Nonempty <;> simp [dia, indW, h]
            simpa only [h2] using h1
      _ = (C_meas * ((qm n : ℝ) / (lm n : ℝ) ^ d.toNat)) * (W.card : ℝ) ^ 2 := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hnsq0, mul_one]; ring
      _ ≤ ε_err * (W.card : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have h1 := mul_le_mul_of_nonneg_left hq_lmd.le hCmeas.le
          have h2 : C_meas * (ε_e / (4 * C_meas + 1)) ≤ ε_e := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith only [hεe_pos, hCmeas]
          linarith only [h1, h2, hεe_le]
  have hprob_flat : ∀ W : Finset (Site d.toNat (L n)),
      stateExpect (hasHoleOp W) (ρ n) = ∑ k : Fin K_ens, tjEventAProb W (Φ_f k) := fun W => by
    rw [hprob0 W, hsum_flat (fun p => tjEventAProb W (Ψ p.1 p.2))]
    refine Finset.sum_congr rfl fun k₀ _ => ?_
    have hfib : ∀ χ : TJConf (Site d.toNat (L n)) → ℂ,
        tjEventAProb W χ = ∑ X : Finset (Site d.toNat (L n)), if (X ∩ W).Nonempty then
          ∑ η : TJConf (Site d.toNat (L n)), if holes η = X then ‖χ η‖ ^ 2 else 0 else 0 := fun χ => by
      unfold tjEventAProb
      have h1 := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (TJConf (Site d.toNat (L n)))))
        (t := (Finset.univ : Finset (Finset (Site d.toNat (L n))))) (g := holes) (fun _ _ => Finset.mem_univ _)
        (fun η => if (holes η ∩ W).Nonempty then ‖χ η‖ ^ 2 else 0)
      rw [← h1]; refine Finset.sum_congr rfl fun X _ => ?_
      rw [Finset.sum_filter]; by_cases hXW : (X ∩ W).Nonempty
      · rw [ite_eq_left hXW]; exact Finset.sum_congr rfl fun η _ => by split_ifs with h1 h2 <;> [rfl; exact absurd (h1 ▸ hXW) h2; rfl]
      · rw [ite_eq_right hXW]; exact Finset.sum_eq_zero fun η _ => by split_ifs with h1 h2 <;> [exact absurd (h1 ▸ h2) hXW; rfl; rfl]
    simp_rw [hfib]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases hXW : (X ∩ W).Nonempty
    · simp only [ite_eq_left hXW]; exact ((hmeas_spec k₀).2.2.2.1 X).symm
    · simp [hXW]
  -- Step 5: Energy bounds on `Φ₀`, `H_out_all`, `kin(Φ_f)`, and `X_all`!
  have hkin_ex_0 : (∑ k₀ : Fin K₀, kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀)) +
        exchangeJ (U n) * (exMax (torusGraph d.toNat (L n)) - ∑ k₀ : Fin K₀, qf (exchangeMat (torusGraph d.toNat (L n))) (Φ₀ k₀)) ≤
      torusF d (L n) (U n) (h n) - torusF d (L n) (U n) 0 + 2 * d.toReal * (h n : ℝ) + η n := by
    have hF0_eq : torusF d (L n) (U n) 0 = eTJ (torusGraph d.toNat (L n)) (exchangeJ (U n)) 0 := by
      unfold torusF
      have hcard : Fintype.card (Site d.toNat (L n)) = torusSites d (L n) := by
        unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [← hcard, Nat.sub_zero]
      have h := HubbardCoexistence.Phys.tJEnergy_eq (torusGraph d.toNat (L n))
        (HubbardCoexistence.Phys.torus_bipartite d.toNat (L n) (hL n).2) (exchangeJ (U n)) 0 (Nat.zero_le _)
      simpa using h
    have hF0_le : torusF d (L n) (U n) 0 ≤ -(exchangeJ (U n) * exMax (torusGraph d.toNat (L n))) := by
      rw [hF0_eq]; exact HubbardCoexistence.Phys.OneHole.eTJ_zero_le (torusGraph d.toNat (L n)) (exchangeJ (U n))
    have hkin_k0 : ∀ k₀ : Fin K₀, kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀) -
          exchangeJ (U n) * qf (exchangeMat (torusGraph d.toNat (L n))) (Φ₀ k₀) =
        qf (tjMat (stdSign _) (torusGraph d.toNat (L n)) (exchangeJ (U n))) (Φ₀ k₀) +
          2 * d.toReal * (h n : ℝ) * nsq (Φ₀ k₀) := fun k₀ => by
      have h1 := HubbardCoexistence.Phys.OpenPlaquette.kin_eq_of_supp (by have := (hL n).1; omega) (stdSign _) (hsupp0 k₀)
      have h2 := HubbardCoexistence.Phys.DropletKinetic.qf_tjMat (stdSign _) (torusGraph d.toNat (L n)) (exchangeJ (U n)) (Φ₀ k₀)
      rw [h1, h2, hd_eq]; ring
    have hsum0 : (∑ k₀ : Fin K₀, kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀)) -
          exchangeJ (U n) * ∑ k₀ : Fin K₀, qf (exchangeMat (torusGraph d.toNat (L n))) (Φ₀ k₀) =
        stateExpect (tJOp (torusGraph d.toNat (L n)) (exchangeJ (U n))) (ρ n) + 2 * d.toReal * (h n : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp_rw [hkin_k0, Finset.sum_add_distrib, ← Finset.mul_sum, hnsq0, mul_one, ← htJ0]
    linarith [(htJ n).2.2.2, hF0_le]
  -- Helper: `∑ i, cellCard d (L n) (lm n) i = N` and `∑ i, (if r k₀ s i ≤ η₁ then cellCard i else 0) = (Ω_f k).card`
  have hcellCard_sum : ∀ (p_cell : (Fin d.toNat → Fin (L n + 1)) → Prop) [DecidablePred p_cell],
      ∑ i : Fin d.toNat → Fin (L n + 1), (if p_cell i then (cellCard d.toNat (L n) (lm n) i : ℝ) else 0) =
      ((Finset.univ.filter fun x : Site d.toNat (L n) => p_cell (torCell (lm n) x)).card : ℝ) := fun p_cell _ => by
    have hnat : ∑ i : Fin d.toNat → Fin (L n + 1), (if p_cell i then cellCard d.toNat (L n) (lm n) i else 0) =
        (Finset.univ.filter fun x : Site d.toNat (L n) => p_cell (torCell (lm n) x)).card := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter fun x : Site d.toNat (L n) => p_cell (torCell (lm n) x))
        (t := (Finset.univ : Finset (Fin d.toNat → Fin (L n + 1)))) (g := torCell (lm n))
        (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))
      rw [Finset.sum_const, smul_eq_mul, mul_one] at hfib
      rw [← hfib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one]; unfold cellCard
      by_cases hp : p_cell i
      · rw [ite_eq_left hp]; congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h ▸ hp, h⟩, fun h => h.2⟩
      · rw [ite_eq_right hp]; symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; exact hp ((Finset.mem_filter.mp hx).2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2)
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using hcast
  have hcellCard_all : ∑ i : Fin d.toNat → Fin (L n + 1), (cellCard d.toNat (L n) (lm n) i : ℝ) = (torusSites d (L n) : ℝ) := by
    have h := hcellCard_sum (fun _ => True)
    have hcard : Fintype.card (Site d.toNat (L n)) = torusSites d (L n) := by
      unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    simpa [hcard] using h
  have hL3 : 3 ≤ L n := by have := (hL n).1; omega
  have hlm_le_L : lm n ≤ L n := by omega
  -- Singlet lower bound on `exMax - ∑ k₀, qf (exchangeMat) (Φ₀ k₀)`!
  have hex_gap : (a_ex - η₁) * (∑ k : Fin K_ens, ((Ω_f k).card : ℝ) * nsq (Φ_f k)) -
        ((C_meas / (qm n : ℝ)) + (C_cell + C_sumc) / (lm n : ℝ) + C_exm / (L n : ℝ)) * (torusSites d (L n) : ℝ) ≤
      exMax (torusGraph d.toNat (L n)) - ∑ k₀ : Fin K₀, qf (exchangeMat (torusGraph d.toNat (L n))) (Φ₀ k₀) := by
    have h1 : exMax (torusGraph d.toNat (L n)) ≥ a_ex * (torusSites d (L n) : ℝ) - C_exm / (L n : ℝ) * (torusSites d (L n) : ℝ) := by
      have h := (abs_le.mp (hexm (L n) hL3)).1
      unfold torusSites; dsimp only [a_ex]; push_cast; linarith [show C_exm * (L n : ℝ) ^ d.toNat / (L n : ℝ) = C_exm / (L n : ℝ) * (L n : ℝ) ^ d.toNat by ring]
    have h2 : ∑ k₀ : Fin K₀, qf (exchangeMat (torusGraph d.toNat (L n))) (Φ₀ k₀) ≤
        (∑ k₀ : Fin K₀, ∑ i : Fin d.toNat → Fin (L n + 1), cellSinglets (lm n) i (Φ₀ k₀)) +
        C_sumc / (lm n : ℝ) * (torusSites d (L n) : ℝ) := by
      have hpt := fun k₀ => (hsumc (L n) (lm n) (Φ₀ k₀) hL3 (le_max_left 1 _) hlm_le_L).2
      have hsum := Finset.sum_le_sum fun k₀ (_ : k₀ ∈ Finset.univ) => hpt k₀
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hnsq0, mul_one] at hsum
      unfold torusSites; push_cast; linarith [show C_sumc * (L n : ℝ) ^ d.toNat / (lm n : ℝ) = C_sumc / (lm n : ℝ) * (L n : ℝ) ^ d.toNat by ring]
    have h3 : ∑ k₀ : Fin K₀, ∑ i : Fin d.toNat → Fin (L n + 1), cellSinglets (lm n) i (Φ₀ k₀) ≤
        (a_ex + C_cell / (lm n : ℝ)) * (torusSites d (L n) : ℝ) -
        (a_ex - η₁) * (∑ k : Fin K_ens, ((Ω_f k).card : ℝ) * nsq (Φ_f k)) +
        C_meas / (qm n : ℝ) * (torusSites d (L n) : ℝ) := by
      have hpres : ∀ k₀, ∑ i, cellSinglets (lm n) i (Φ₀ k₀) =
          ∑ s : Fin (M_k k₀), ∑ i, cellSinglets (lm n) i (Ψ k₀ s) := fun k₀ => by
        simp_rw [← (hmeas_spec k₀).2.2.2.2.2.1]; exact Finset.sum_comm
      simp_rw [hpres]
      have hcell_pt : ∀ (k₀ : Fin K₀) (s : Fin (M_k k₀)) (i : Fin d.toNat → Fin (L n + 1)),
          cellSinglets (lm n) i (Ψ k₀ s) ≤
          (a_ex + C_cell / (lm n : ℝ)) * (cellCard d.toNat (L n) (lm n) i : ℝ) * nsq (Ψ k₀ s) -
          (a_ex - η₁) * (if r k₀ s i ≤ η₁ then (cellCard d.toNat (L n) (lm n) i : ℝ) else 0) * nsq (Ψ k₀ s) +
          |cellSinglets (lm n) i (Ψ k₀ s) - r k₀ s i * (cellCard d.toNat (L n) (lm n) i : ℝ) * nsq (Ψ k₀ s)| := fun k₀ s i => by
        by_cases hr : r k₀ s i ≤ η₁
        · rw [ite_eq_left hr]
          have h1 := le_abs_self (cellSinglets (lm n) i (Ψ k₀ s) - r k₀ s i * (cellCard d.toNat (L n) (lm n) i : ℝ) * nsq (Ψ k₀ s))
          have hnn1 : 0 ≤ C_cell / (lm n : ℝ) * (cellCard d.toNat (L n) (lm n) i : ℝ) * nsq (Ψ k₀ s) :=
            mul_nonneg (mul_nonneg (div_nonneg hCcell.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have hnn2 : 0 ≤ (cellCard d.toNat (L n) (lm n) i : ℝ) * nsq (Ψ k₀ s) :=
            mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          nlinarith
        · rw [ite_eq_right hr, mul_zero, zero_mul, sub_zero]
          have h1 := (hcell_le (L n) (lm n) i (Ψ k₀ s) hL3 (le_max_left 1 _) hlm_le_L).2
          linarith [abs_nonneg (cellSinglets (lm n) i (Ψ k₀ s) - r k₀ s i * (cellCard d.toNat (L n) (lm n) i : ℝ) * nsq (Ψ k₀ s))]
      have hsum_all := Finset.sum_le_sum fun k₀ (_ : k₀ ∈ Finset.univ) =>
        Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcell_pt k₀ s i
      have hpartA : ∑ k₀ : Fin K₀, ∑ s : Fin (M_k k₀), ∑ i,
            (a_ex + C_cell / (lm n : ℝ)) * (cellCard d.toNat (L n) (lm n) i : ℝ) * nsq (Ψ k₀ s) =
          (a_ex + C_cell / (lm n : ℝ)) * (torusSites d (L n) : ℝ) := by
        have h1 : ∀ k₀ s, ∑ i, (a_ex + C_cell / (lm n : ℝ)) * (cellCard d.toNat (L n) (lm n) i : ℝ) * nsq (Ψ k₀ s) =
            (a_ex + C_cell / (lm n : ℝ)) * (torusSites d (L n) : ℝ) * nsq (Ψ k₀ s) := fun k₀ s => by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hcellCard_all]
        simp_rw [h1]; simp_rw [← Finset.mul_sum, (hmeas_spec _).2.2.1]; rw [hnsq0, mul_one]
      have hpartB : ∑ k₀ : Fin K₀, ∑ s : Fin (M_k k₀), ∑ i,
            (a_ex - η₁) * (if r k₀ s i ≤ η₁ then (cellCard d.toNat (L n) (lm n) i : ℝ) else 0) * nsq (Ψ k₀ s) =
          (a_ex - η₁) * ∑ k : Fin K_ens, ((Ω_f k).card : ℝ) * nsq (Φ_f k) := by
        rw [hsum_flat (fun p => ((Finset.univ.filter fun x : Site d.toNat (L n) => r p.1 p.2 (torCell (lm n) x) ≤ η₁).card : ℝ) * nsq (Ψ p.1 p.2)),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₀ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hcellCard_sum (fun i => r k₀ s i ≤ η₁), mul_assoc]
      have hpartC : ∑ k₀ : Fin K₀, ∑ s : Fin (M_k k₀), ∑ i,
            |cellSinglets (lm n) i (Ψ k₀ s) - r k₀ s i * (cellCard d.toNat (L n) (lm n) i : ℝ) * nsq (Ψ k₀ s)| ≤
          C_meas / (qm n : ℝ) * (torusSites d (L n) : ℝ) := by
        calc ∑ k₀ : Fin K₀, ∑ s : Fin (M_k k₀), ∑ i, _
            = ∑ k₀ : Fin K₀, ∑ i, ∑ s : Fin (M_k k₀), _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ ≤ ∑ k₀ : Fin K₀, ∑ i, C_meas / (qm n : ℝ) * (cellCard d.toNat (L n) (lm n) i : ℝ) * nsq (Φ₀ k₀) :=
              Finset.sum_le_sum fun k₀ _ => Finset.sum_le_sum fun i _ => (hmeas_spec k₀).2.2.2.2.2.2.1 i
          _ = C_meas / (qm n : ℝ) * (torusSites d (L n) : ℝ) := by
              have h1 : ∀ k₀, ∑ i, C_meas / (qm n : ℝ) * (cellCard d.toNat (L n) (lm n) i : ℝ) * nsq (Φ₀ k₀) =
                  C_meas / (qm n : ℝ) * (torusSites d (L n) : ℝ) * nsq (Φ₀ k₀) := fun k₀ => by
                rw [← Finset.sum_mul, ← Finset.mul_sum, hcellCard_all]
              simp_rw [h1, ← Finset.mul_sum, hnsq0, mul_one]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_all
      linarith [hsum_all, hpartA, hpartB, hpartC]
    linarith [h1, h2, h3, show ((C_meas / (qm n : ℝ)) + (C_cell + C_sumc) / (lm n : ℝ) + C_exm / (L n : ℝ)) * (torusSites d (L n) : ℝ) =
      C_meas / (qm n : ℝ) * (torusSites d (L n) : ℝ) + C_cell / (lm n : ℝ) * (torusSites d (L n) : ℝ) +
      C_sumc / (lm n : ℝ) * (torusSites d (L n) : ℝ) + C_exm / (L n : ℝ) * (torusSites d (L n) : ℝ) by ring]
  -- Deduce `∑ k₀, kin (Φ₀ k₀) ≤ C_kin * N * J`!
  have hN_J_pos : 0 < (torusSites d (L n) : ℝ) * exchangeJ (U n) := mul_pos hNp hJp
  have hη_bd : η n ≤ (ε_e / 16) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) :=
    (div_le_iff₀ hN_J_pos).mp hηn.le
  have hμh_eq : μ * (h n : ℝ) = m_c * (holeDensity d (L n) (h n) * (R n) ^ d.toReal) *
      ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
    have hh_eq : (h n : ℝ) = holeDensity d (L n) (h n) * (torusSites d (L n) : ℝ) := by
      unfold holeDensity; field_simp [hNp.ne']
    dsimp only [μ, R]; rw [hh_eq, hJ_eq_R n, Real.rpow_neg hRp.le, Real.rpow_add hRp, Real.rpow_two,
      zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, mul_inv]
    field_simp [(Real.rpow_pos_of_pos hRp _).ne', hRp.ne']
  have hR2h_eq : (1 / R n) ^ 2 * (h n : ℝ) = (holeDensity d (L n) (h n) * (R n) ^ d.toReal) *
      ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
    have hh_eq : (h n : ℝ) = holeDensity d (L n) (h n) * (torusSites d (L n) : ℝ) := by
      unfold holeDensity; field_simp [hNp.ne']
    rw [hh_eq, hJ_eq_R n, one_div, inv_pow, Real.rpow_neg hRp.le, Real.rpow_add hRp, Real.rpow_two, mul_inv]
    dsimp only [R]; field_simp [(Real.rpow_pos_of_pos hRp _).ne', hRp.ne']
  have hμpow_eq : μ ^ (1 + d.toReal / 2) = m_c ^ (1 + d.toReal / 2) * exchangeJ (U n) := by
    dsimp only [μ]; rw [Real.mul_rpow hm_pos.le (by positivity), hJ_eq_R n,
      ← Real.rpow_intCast (R n) (-2 : ℤ), ← Real.rpow_mul hRp.le]
    congr 2; push_cast; ring
  have hsmall_err : (C_meas / (qm n : ℝ)) + (C_cell + C_sumc) / (lm n : ℝ) + C_exm / (L n : ℝ) ≤ 3 * (ε_e / 16) := by
    have hq_inv : (qm n : ℝ)⁻¹ < ε_e / (16 * C_meas + 1) := lt_of_lt_of_le hqm_inv (min_le_right _ _)
    have h1 : C_meas / (qm n : ℝ) ≤ ε_e / 16 := by
      rw [div_eq_mul_inv]
      calc C_meas * (qm n : ℝ)⁻¹ ≤ C_meas * (ε_e / (16 * C_meas + 1)) := mul_le_mul_of_nonneg_left hq_inv.le hCmeas.le
        _ ≤ ε_e / 16 := by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hεe_pos, hCmeas]
    have h2 : (C_cell + C_sumc) / (lm n : ℝ) ≤ ε_e / 16 := by
      rw [div_eq_mul_inv]
      calc (C_cell + C_sumc) * (lm n : ℝ)⁻¹ ≤ (C_cell + C_sumc) * (ε_e / (16 * (C_cell + C_sumc) + 1)) :=
            mul_le_mul_of_nonneg_left hlm_inv.le (by positivity)
        _ ≤ ε_e / 16 := by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hεe_pos, hCcell, hCsumc]
    have h3 : C_exm / (L n : ℝ) ≤ ε_e / 16 := by
      rw [div_eq_mul_inv]
      calc C_exm * (L n : ℝ)⁻¹ ≤ C_exm * (ε_e / (16 * C_exm + 1)) := mul_le_mul_of_nonneg_left hL_inv.le hCexm.le
        _ ≤ ε_e / 16 := by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hεe_pos, hCexm]
    linarith only [h1, h2, h3]
  have hkin0_ex_bd : (∑ k₀ : Fin K₀, kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀)) +
        (a_ex - η₁) * (∑ k : Fin K_ens, ((Ω_f k).card : ℝ) * nsq (Φ_f k)) * exchangeJ (U n) ≤
      μ * (h n : ℝ) + (a_ex - fermiL1 d * m_c ^ (1 + d.toReal / 2)) * ferroFrac d c *
        ((torusSites d (L n) : ℝ) * exchangeJ (U n)) + (ε_u + ε_e / 4) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
    have h1 := mul_le_mul_of_nonneg_left hex_gap hJp.le
    have h2 : exchangeJ (U n) * (((C_meas / (qm n : ℝ)) + (C_cell + C_sumc) / (lm n : ℝ) + C_exm / (L n : ℝ)) *
          (torusSites d (L n) : ℝ)) ≤ 3 * (ε_e / 16) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      have := mul_le_mul_of_nonneg_right hsmall_err hN_J_pos.le; linarith
    have hdup' : torusF d (L n) (U n) (h n) - torusF d (L n) (U n) 0 + 2 * d.toReal * (h n : ℝ) ≤
        μ * (h n : ℝ) + (a_ex - fermiL1 d * m_c ^ (1 + d.toReal / 2)) * ferroFrac d c *
          ((torusSites d (L n) : ℝ) * exchangeJ (U n)) + ε_u * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      have h3 := hdup_n; dsimp only at h3
      have heq_μ : fermiEnergy d c * polaronR d (U n) ^ (-2 : ℤ) = μ := rfl
      rw [heq_μ, hμpow_eq] at h3
      linarith [h3, show (exchangeDensity d.toNat * exchangeJ (U n) -
          fermiL1 d * (m_c ^ (1 + d.toReal / 2) * exchangeJ (U n))) * (ferroFrac d c * (torusSites d (L n) : ℝ)) =
        (a_ex - fermiL1 d * m_c ^ (1 + d.toReal / 2)) * ferroFrac d c * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) by
          dsimp only [a_ex]; ring]
    linarith [hkin_ex_0, hdup', hη_bd, h1, h2]
  have hkin0_bd : ∑ k₀ : Fin K₀, kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀) ≤
      C_kin * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
    have hΩ_nn : 0 ≤ (a_ex - η₁) * (∑ k : Fin K_ens, ((Ω_f k).card : ℝ) * nsq (Φ_f k)) * exchangeJ (U n) :=
      mul_nonneg (mul_nonneg (by linarith [min_le_left (a_ex / 4) ζ])
        (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))) hJp.le
    have hup_c : μ * (h n : ℝ) + (a_ex - fermiL1 d * m_c ^ (1 + d.toReal / 2)) * ferroFrac d c *
          ((torusSites d (L n) : ℝ) * exchangeJ (U n)) + (ε_u + ε_e / 4) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) ≤
        C_kin * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      rw [hμh_eq]
      have hfl_nn : 0 ≤ fermiL1 d * m_c ^ (1 + d.toReal / 2) * ferroFrac d c := by positivity
      have ha_p : a_ex * ferroFrac d c ≤ a_ex := mul_le_of_le_one_right ha_pos.le hp1
      have hε_small : ε_u + ε_e / 4 ≤ 2 := by linarith only [min_le_left (ε_e / 8) (c / 2), hεe_le1]
      have hcoef : m_c * (holeDensity d (L n) (h n) * (R n) ^ d.toReal) +
          (a_ex - fermiL1 d * m_c ^ (1 + d.toReal / 2)) * ferroFrac d c + (ε_u + ε_e / 4) ≤ C_kin := by
        dsimp only [C_kin]
        have h1 : m_c * (holeDensity d (L n) (h n) * (R n) ^ d.toReal) ≤ m_c * (2 * c) :=
          mul_le_mul_of_nonneg_left hc_hi.le hm_pos.le
        have h2 : (a_ex - fermiL1 d * m_c ^ (1 + d.toReal / 2)) * ferroFrac d c =
            a_ex * ferroFrac d c - fermiL1 d * m_c ^ (1 + d.toReal / 2) * ferroFrac d c := by ring
        linarith only [h1, h2, ha_p, hfl_nn, hε_small]
      have hmul := mul_le_mul_of_nonneg_right hcoef hN_J_pos.le
      linarith only [hmul, show (m_c * (holeDensity d (L n) (h n) * (R n) ^ d.toReal) +
          (a_ex - fermiL1 d * m_c ^ (1 + d.toReal / 2)) * ferroFrac d c + (ε_u + ε_e / 4)) *
            ((torusSites d (L n) : ℝ) * exchangeJ (U n)) =
          m_c * (holeDensity d (L n) (h n) * (R n) ^ d.toReal) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) +
          (a_ex - fermiL1 d * m_c ^ (1 + d.toReal / 2)) * ferroFrac d c * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) +
          (ε_u + ε_e / 4) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) by ring]
    linarith only [hkin0_ex_bd, hΩ_nn, hup_c]
  -- Step 5b: Bound `H_out_all` (both relative to `h n` and with `Q₀ * (1/R)^2` relative to `N * J`)
  set H_out_all : ℝ := ∑ k : Fin K_ens, ∑ x ∈ (Ω_f k)ᶜ, vacProb x (Φ_f k)
  have hHout_raw : η₁ * H_out_all ≤
      C_meas * (lm n : ℝ) ^ 2 * (∑ k₀ : Fin K₀, kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀)) +
      C_meas / (qm n : ℝ) * (h n : ℝ) := by
    calc η₁ * H_out_all
        = ∑ k : Fin K_ens, ∑ x ∈ (Ω_f k)ᶜ, η₁ * vacProb x (Φ_f k) := by
            dsimp only [H_out_all]; simp_rw [Finset.mul_sum]
      _ ≤ ∑ k : Fin K_ens, ∑ x : Site d.toNat (L n),
            vacProb x (Φ_f k) * r (eFlat k).1 (eFlat k).2 (torCell (lm n) x) := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc ∑ x ∈ (Ω_f k)ᶜ, η₁ * vacProb x (Φ_f k)
              ≤ ∑ x ∈ (Ω_f k)ᶜ, vacProb x (Φ_f k) * r (eFlat k).1 (eFlat k).2 (torCell (lm n) x) := by
                refine Finset.sum_le_sum fun x hx => ?_
                have hgt : η₁ < r (eFlat k).1 (eFlat k).2 (torCell (lm n) x) := by
                  simp only [Ω_f, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx; exact hx
                have hvnn : 0 ≤ vacProb x (Φ_f k) := Finset.sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_refl 0
                rw [mul_comm]; exact mul_le_mul_of_nonneg_left hgt.le hvnn
            _ ≤ ∑ x : Site d.toNat (L n), vacProb x (Φ_f k) * r (eFlat k).1 (eFlat k).2 (torCell (lm n) x) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
                  mul_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_refl 0)
                    ((hmeas_spec (eFlat k).1).2.1 (eFlat k).2 _)
      _ = ∑ k₀ : Fin K₀, ∑ s : Fin (M_k k₀), ∑ x : Site d.toNat (L n),
            vacProb x (Ψ k₀ s) * r k₀ s (torCell (lm n) x) :=
          hsum_flat (fun p => ∑ x, vacProb x (Ψ p.1 p.2) * r p.1 p.2 (torCell (lm n) x))
      _ ≤ ∑ k₀ : Fin K₀, (C_meas * (lm n : ℝ) ^ 2 * kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀) +
            C_meas / (qm n : ℝ) * ((h n : ℝ) * nsq (Φ₀ k₀))) :=
          Finset.sum_le_sum fun k₀ _ => (hmeas_spec k₀).2.2.2.2.2.2.2.1
      _ = C_meas * (lm n : ℝ) ^ 2 * (∑ k₀ : Fin K₀, kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀)) +
            C_meas / (qm n : ℝ) * (h n : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
          simp_rw [← mul_assoc, ← Finset.mul_sum, hnsq0, mul_one]
  have hR2NJ_le_h : (R n) ^ 2 * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) ≤ (2 / c) * (h n : ℝ) := by
    have h1 : (holeDensity d (L n) (h n) * (R n) ^ d.toReal) * ((R n) ^ 2 * ((torusSites d (L n) : ℝ) * exchangeJ (U n))) = (h n : ℝ) := by
      have h2 := hR2h_eq
      rw [one_div, inv_pow] at h2
      have h3 := congrArg ((R n) ^ 2 * ·) h2
      rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hRp 2).ne', one_mul] at h3
      linarith
    have hmul : (c / 2) * ((R n) ^ 2 * ((torusSites d (L n) : ℝ) * exchangeJ (U n))) ≤ (h n : ℝ) := by
      have hnn : 0 ≤ (R n) ^ 2 * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by positivity
      nlinarith only [hc_lo, h1, hnn]
    have h2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 / c by positivity)
    rwa [← mul_assoc, show (2 / c) * (c / 2) = 1 by field_simp [hc.ne'], one_mul] at h2
  have hHout_le_core : ∀ (M_sc : ℝ), 0 < M_sc →
      (lm n : ℝ) ^ 2 / (R n) ^ 2 ≤ η₁ * (c / 2) * (ε_e / (4 * M_sc * C_meas * C_kin + 1)) →
      (qm n : ℝ)⁻¹ ≤ η₁ * (ε_e / (4 * M_sc * C_meas + 1)) →
      M_sc * H_out_all ≤ (ε_e / 2) * (h n : ℝ) := fun M_sc hMsc hlm_b hqm_b => by
    have hterm1 : C_meas * (lm n : ℝ) ^ 2 * (∑ k₀ : Fin K₀, kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀)) ≤
        η₁ * (ε_e / (4 * M_sc)) * (h n : ℝ) := by
      calc C_meas * (lm n : ℝ) ^ 2 * (∑ k₀ : Fin K₀, kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀))
          ≤ C_meas * (lm n : ℝ) ^ 2 * (C_kin * ((torusSites d (L n) : ℝ) * exchangeJ (U n))) :=
            mul_le_mul_of_nonneg_left hkin0_bd (by positivity)
        _ = C_meas * C_kin * ((lm n : ℝ) ^ 2 / (R n) ^ 2) * ((R n) ^ 2 * ((torusSites d (L n) : ℝ) * exchangeJ (U n))) := by
            dsimp only [R]; field_simp [(pow_pos hRp 2).ne']
        _ ≤ C_meas * C_kin * (η₁ * (c / 2) * (ε_e / (4 * M_sc * C_meas * C_kin + 1))) * ((2 / c) * (h n : ℝ)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hlm_b (by positivity)) hR2NJ_le_h (by positivity) (by positivity)
        _ = η₁ * (C_meas * C_kin * (ε_e / (4 * M_sc * C_meas * C_kin + 1))) * (h n : ℝ) := by
            field_simp [hc.ne']
        _ ≤ η₁ * (ε_e / (4 * M_sc)) * (h n : ℝ) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hη₁_pos.le) (Nat.cast_nonneg _)
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith only [hεe_pos, hMsc, hCmeas, hCkin_pos]
    have hterm2 : C_meas / (qm n : ℝ) * (h n : ℝ) ≤ η₁ * (ε_e / (4 * M_sc)) * (h n : ℝ) := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      calc C_meas * (qm n : ℝ)⁻¹ ≤ C_meas * (η₁ * (ε_e / (4 * M_sc * C_meas + 1))) :=
            mul_le_mul_of_nonneg_left hqm_b hCmeas.le
        _ = η₁ * (C_meas * (ε_e / (4 * M_sc * C_meas + 1))) := by ring
        _ ≤ η₁ * (ε_e / (4 * M_sc)) := by
            refine mul_le_mul_of_nonneg_left ?_ hη₁_pos.le
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith only [hεe_pos, hMsc, hCmeas]
    have hcomb : η₁ * H_out_all ≤ η₁ * (ε_e / (2 * M_sc) * (h n : ℝ)) := by
      have : η₁ * (ε_e / (4 * M_sc)) * (h n : ℝ) + η₁ * (ε_e / (4 * M_sc)) * (h n : ℝ) =
          η₁ * (ε_e / (2 * M_sc) * (h n : ℝ)) := by field_simp [hMsc.ne']; ring
      linarith [hHout_raw, hterm1, hterm2]
    have hdiv := le_of_mul_le_mul_left hcomb hη₁_pos
    have hmul := mul_le_mul_of_nonneg_left hdiv hMsc.le
    rwa [← mul_assoc, show M_sc * (ε_e / (2 * M_sc)) = ε_e / 2 by field_simp [hMsc.ne']] at hmul
  have hHout_all : H_out_all ≤ ε_err * (h n : ℝ) := by
    have h1 := hHout_le_core 1 one_pos
      (hlm2_n.le.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity) |>.trans (by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [show 4 * (1 : ℝ) * C_meas * C_kin + 1 = 4 * C_meas * C_kin + 1 by ring])))
      ((hqm_inv.le.trans (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hη₁_pos.le |>.trans (by
        refine mul_le_mul_of_nonneg_left ?_ hη₁_pos.le
        rw [show 4 * (1 : ℝ) * C_meas + 1 = 4 * C_meas + 1 by ring])))
    rw [one_mul] at h1
    nlinarith only [h1, hεe_le, hεe_pos, show (0 : ℝ) ≤ (h n : ℝ) from Nat.cast_nonneg _]
  have hHout_en : Q₀ * (1 / R n) ^ 2 * H_out_all ≤ (ε_e / 8) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
    have hMpos : 0 < 4 * Q₀ * (2 * c) := by positivity
    have h1 := hHout_le_core (4 * Q₀ * (2 * c)) hMpos
      (hlm2_n.le.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity) |>.trans (by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hεe_pos.le (by positivity) ?_) (by positivity)
        have hnn : 0 ≤ Q₀ * (2 * c) := by positivity
        nlinarith only [hnn, hCmeas, hCkin_pos])))
      ((hqm_inv.le.trans (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hη₁_pos.le |>.trans (by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hεe_pos.le (by positivity) ?_) hη₁_pos.le
        have hnn : 0 ≤ Q₀ * (2 * c) := by positivity
        nlinarith only [hnn, hCmeas])))
    have h2 : Q₀ * (2 * c) * H_out_all ≤ (ε_e / 8) * (h n : ℝ) := by linarith
    have h3 : (1 / R n) ^ 2 * (h n : ℝ) ≤ (2 * c) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      rw [hR2h_eq]; exact mul_le_mul_of_nonneg_right hc_hi.le hN_J_pos.le
    have h4 : Q₀ * (1 / R n) ^ 2 * H_out_all = (1 / R n) ^ 2 * (Q₀ * H_out_all) := by ring
    have h5 : (2 * c) * (Q₀ * (1 / R n) ^ 2 * H_out_all) = (1 / R n) ^ 2 * (Q₀ * (2 * c) * H_out_all) := by ring
    have h6 : (1 / R n) ^ 2 * (Q₀ * (2 * c) * H_out_all) ≤ (1 / R n) ^ 2 * ((ε_e / 8) * (h n : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h7 : (1 / R n) ^ 2 * ((ε_e / 8) * (h n : ℝ)) ≤ (2 * c) * ((ε_e / 8) * ((torusSites d (L n) : ℝ) * exchangeJ (U n))) := by
      have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ε_e / 8 by positivity); linarith
    exact le_of_mul_le_mul_left (by linarith [h5, h6, h7]) (show 0 < 2 * c by positivity)
  -- Step 5c: Bound `∑ k, kinSum orbSign (holeVec (Φ_f k))` via `(hmeas_spec k₀).2.2.2.2.1` + Cauchy-Schwarz!
  have hkin_flat : ∑ k : Fin K_ens, kinSum orbSign (holeVec (Φ_f k)) ≤
      (∑ k₀ : Fin K₀, kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀)) +
      (ε_e / 8) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
    have hkin_eq_f : ∀ k : Fin K_ens, kinSum orbSign (holeVec (Φ_f k)) =
        kin (stdSign _) (torusGraph d.toNat (L n)) (Φ_f k) := fun k =>
      (HubbardDoping.kin_eq_kinSum (by have := (hL n).1; omega) (stdSign _) (Φ_f k)).symm
    have hkin0_nn : ∀ k₀ : Fin K₀, 0 ≤ kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀) := fun k₀ => by
      rw [HubbardDoping.kin_eq_kinSum (by have := (hL n).1; omega) (stdSign _) (Φ₀ k₀)]
      unfold kinSum; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    let α_m : ℝ := C_meas * (qm n : ℝ) / (lm n : ℝ) ^ d.toNat
    have hα_nn : 0 ≤ α_m := by positivity
    simp_rw [hkin_eq_f]
    rw [hsum_flat (fun p => kin (stdSign _) (torusGraph d.toNat (L n)) (Ψ p.1 p.2))]
    have hstep1 : ∑ k₀ : Fin K₀, ∑ s : Fin (M_k k₀), kin (stdSign _) (torusGraph d.toNat (L n)) (Ψ k₀ s) ≤
        ∑ k₀ : Fin K₀, (Real.sqrt (kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀)) +
          α_m * Real.sqrt ((h n : ℝ) * nsq (Φ₀ k₀))) ^ 2 :=
      Finset.sum_le_sum fun k₀ _ => (hmeas_spec k₀).2.2.2.2.1
    have hexp : ∀ k₀ : Fin K₀, (Real.sqrt (kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀)) +
          α_m * Real.sqrt ((h n : ℝ) * nsq (Φ₀ k₀))) ^ 2 =
        kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀) +
        2 * α_m * (Real.sqrt (kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀)) *
          Real.sqrt ((h n : ℝ) * nsq (Φ₀ k₀))) +
        α_m ^ 2 * ((h n : ℝ) * nsq (Φ₀ k₀)) := fun k₀ => by
      have hnsq_nn : 0 ≤ (h n : ℝ) * nsq (Φ₀ k₀) :=
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [add_sq, Real.sq_sqrt (hkin0_nn k₀), mul_pow, Real.sq_sqrt hnsq_nn]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum] at hstep1
    have hsum_h : ∑ k₀ : Fin K₀, (h n : ℝ) * nsq (Φ₀ k₀) = (h n : ℝ) := by
      rw [← Finset.mul_sum, hnsq0, mul_one]
    have hcs : ∑ k₀ : Fin K₀, Real.sqrt (kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀)) *
          Real.sqrt ((h n : ℝ) * nsq (Φ₀ k₀)) ≤
        Real.sqrt (∑ k₀ : Fin K₀, kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀)) * Real.sqrt (h n : ℝ) := by
      have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K₀))
        (fun k₀ => Real.sqrt (kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀)))
        (fun k₀ => Real.sqrt ((h n : ℝ) * nsq (Φ₀ k₀)))
      have hsq1 : ∑ k₀ : Fin K₀, (Real.sqrt (kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀))) ^ 2 =
          ∑ k₀ : Fin K₀, kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀) :=
        Finset.sum_congr rfl fun k₀ _ => Real.sq_sqrt (hkin0_nn k₀)
      have hsq2 : ∑ k₀ : Fin K₀, (Real.sqrt ((h n : ℝ) * nsq (Φ₀ k₀))) ^ 2 = (h n : ℝ) := by
        trans ∑ k₀ : Fin K₀, (h n : ℝ) * nsq (Φ₀ k₀)
        · exact Finset.sum_congr rfl fun k₀ _ =>
            Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        · exact hsum_h
      rw [hsq1, hsq2] at hcs_sq
      have hrt := Real.sqrt_le_sqrt hcs_sq
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
        Real.sqrt_mul (Finset.sum_nonneg fun k₀ _ => hkin0_nn k₀)] at hrt
      exact hrt
    have hh_le_R2 : (h n : ℝ) ≤ (2 * c) * (R n) ^ 2 * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      have h1 := congrArg ((R n) ^ 2 * ·) hR2h_eq
      rw [one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_pos hRp 2).ne', one_mul] at h1
      rw [h1]
      have hnn : 0 ≤ (R n) ^ 2 * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by positivity
      nlinarith only [hc_hi, hnn]
    have hαR_le : R n * ((qm n : ℝ) / (lm n : ℝ) ^ d.toNat) ≤
        min 1 (ε_e / (32 * C_meas * (Real.sqrt C_kin * Real.sqrt (2 * c) + C_meas * (2 * c) + 1) + 1)) := by
      simpa only [mul_div_assoc] using hR_q_lmd.le
    have hαR_le1 : R n * ((qm n : ℝ) / (lm n : ℝ) ^ d.toNat) ≤ 1 := hαR_le.trans (min_le_left _ _)
    have hαR_le_ε : R n * ((qm n : ℝ) / (lm n : ℝ) ^ d.toNat) ≤
        ε_e / (32 * C_meas * (Real.sqrt C_kin * Real.sqrt (2 * c) + C_meas * (2 * c) + 1) + 1) :=
      hαR_le.trans (min_le_right _ _)
    have hcross : 2 * α_m * (Real.sqrt (∑ k₀ : Fin K₀, kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀)) *
          Real.sqrt (h n : ℝ)) ≤
        (2 * C_meas * (Real.sqrt C_kin * Real.sqrt (2 * c))) * (R n * ((qm n : ℝ) / (lm n : ℝ) ^ d.toNat)) *
          ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      have h1 : Real.sqrt (∑ k₀ : Fin K₀, kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀)) ≤
          Real.sqrt C_kin * Real.sqrt ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
        rw [← Real.sqrt_mul hCkin_pos.le]; exact Real.sqrt_le_sqrt hkin0_bd
      have h2 : Real.sqrt (h n : ℝ) ≤
          Real.sqrt (2 * c) * R n * Real.sqrt ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
        calc Real.sqrt (h n : ℝ)
            ≤ Real.sqrt ((2 * c) * (R n) ^ 2 * ((torusSites d (L n) : ℝ) * exchangeJ (U n))) := Real.sqrt_le_sqrt hh_le_R2
          _ = Real.sqrt (2 * c) * Real.sqrt ((R n) ^ 2) * Real.sqrt ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
          _ = Real.sqrt (2 * c) * R n * Real.sqrt ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
              rw [Real.sqrt_sq hRp.le]
      have h3 := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      have h4 : (Real.sqrt C_kin * Real.sqrt ((torusSites d (L n) : ℝ) * exchangeJ (U n))) *
          (Real.sqrt (2 * c) * R n * Real.sqrt ((torusSites d (L n) : ℝ) * exchangeJ (U n))) =
          Real.sqrt C_kin * Real.sqrt (2 * c) * R n * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
        have hsq : Real.sqrt ((torusSites d (L n) : ℝ) * exchangeJ (U n)) *
            Real.sqrt ((torusSites d (L n) : ℝ) * exchangeJ (U n)) = (torusSites d (L n) : ℝ) * exchangeJ (U n) :=
          Real.mul_self_sqrt hN_J_pos.le
        calc _ = Real.sqrt C_kin * Real.sqrt (2 * c) * R n *
              (Real.sqrt ((torusSites d (L n) : ℝ) * exchangeJ (U n)) * Real.sqrt ((torusSites d (L n) : ℝ) * exchangeJ (U n))) := by ring
          _ = _ := by rw [hsq]
      rw [h4] at h3
      have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * α_m by positivity)
      dsimp only [α_m] at h5 ⊢
      linarith [h5, show 2 * (C_meas * (qm n : ℝ) / (lm n : ℝ) ^ d.toNat) *
          (Real.sqrt C_kin * Real.sqrt (2 * c) * R n * ((torusSites d (L n) : ℝ) * exchangeJ (U n))) =
        (2 * C_meas * (Real.sqrt C_kin * Real.sqrt (2 * c))) * (R n * ((qm n : ℝ) / (lm n : ℝ) ^ d.toNat)) *
          ((torusSites d (L n) : ℝ) * exchangeJ (U n)) by ring]
    have hquad : α_m ^ 2 * (h n : ℝ) ≤
        (C_meas ^ 2 * (2 * c)) * (R n * ((qm n : ℝ) / (lm n : ℝ) ^ d.toNat)) *
          ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      have h1 : α_m ^ 2 * (h n : ℝ) ≤ (α_m * R n) ^ 2 * (2 * c) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
        have := mul_le_mul_of_nonneg_left hh_le_R2 (sq_nonneg α_m); linarith
      have h2 : (α_m * R n) ^ 2 = C_meas ^ 2 * (R n * ((qm n : ℝ) / (lm n : ℝ) ^ d.toNat)) ^ 2 := by
        dsimp only [α_m]; ring
      have h3 : (R n * ((qm n : ℝ) / (lm n : ℝ) ^ d.toNat)) ^ 2 ≤ R n * ((qm n : ℝ) / (lm n : ℝ) ^ d.toNat) := by
        have hnn : 0 ≤ R n * ((qm n : ℝ) / (lm n : ℝ) ^ d.toNat) := by positivity
        nlinarith only [hnn, hαR_le1]
      rw [h2] at h1
      have h4 : C_meas ^ 2 * (R n * ((qm n : ℝ) / (lm n : ℝ) ^ d.toNat)) ^ 2 * (2 * c) *
            ((torusSites d (L n) : ℝ) * exchangeJ (U n)) ≤
          (C_meas ^ 2 * (2 * c)) * (R n * ((qm n : ℝ) / (lm n : ℝ) ^ d.toNat)) *
            ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
        have hnn : 0 ≤ C_meas ^ 2 * (2 * c) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by positivity
        nlinarith only [h3, hnn]
      linarith only [h1, h4]
    have hsmall_kin : (2 * C_meas * (Real.sqrt C_kin * Real.sqrt (2 * c)) + C_meas ^ 2 * (2 * c)) *
          (R n * ((qm n : ℝ) / (lm n : ℝ) ^ d.toNat)) ≤ ε_e / 8 := by
      have hcoef : 2 * C_meas * (Real.sqrt C_kin * Real.sqrt (2 * c)) + C_meas ^ 2 * (2 * c) ≤
          2 * C_meas * (Real.sqrt C_kin * Real.sqrt (2 * c) + C_meas * (2 * c) + 1) := by
        have hnn : 0 ≤ C_meas ^ 2 * (2 * c) := by positivity
        nlinarith only [hCmeas, hnn]
      calc _ ≤ (2 * C_meas * (Real.sqrt C_kin * Real.sqrt (2 * c) + C_meas * (2 * c) + 1)) *
            (ε_e / (32 * C_meas * (Real.sqrt C_kin * Real.sqrt (2 * c) + C_meas * (2 * c) + 1) + 1)) :=
          mul_le_mul hcoef hαR_le_ε (by positivity) (by positivity)
        _ ≤ ε_e / 8 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          have hnn : 0 ≤ C_meas * (Real.sqrt C_kin * Real.sqrt (2 * c) + C_meas * (2 * c) + 1) := by positivity
          nlinarith only [hεe_pos, hnn]
    have hfin := mul_le_mul_of_nonneg_right hsmall_kin hN_J_pos.le
    have hcs_m := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * α_m by positivity)
    rw [hnsq0, mul_one] at hstep1
    dsimp only
    linarith only [hstep1, hcs_m, hcross, hquad, hfin]
  -- Step 5d: Combine `hcre_spec` summed over `k` with `hkin_flat`, `hkin0_ex_bd`, and `hHout_en`!
  set X_all : ℝ := ∑ k : Fin K_ens, ∫ ω, labelWeight (l k) (v k) (holeVec (Φ_f k)) ω *
    ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω_f k) (c' k α) (m k α))
      (fun u => cbarD (l k) (v k) ω (torChD (c' k α) u))
      (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ_f k)) (Ω_f k) (c' k α) (m k α) (z k α) ω)
    ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))
  set p_n : ℝ := (∑ k : Fin K_ens, ((Ω_f k).card : ℝ) * nsq (Φ_f k)) / (torusSites d (L n) : ℝ)
  have hsupp_f : ∀ k : Fin K_ens, SuppOn (fun η => (holes η).card = h n) (Φ_f k) := fun k =>
    (hmeas_spec (eFlat k).1).1 (eFlat k).2
  have hpn_ge0 : 0 ≤ p_n := div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hNp.le
  have hpn_le1 : p_n ≤ 1 := by
    rw [div_le_one hNp]
    calc ∑ k : Fin K_ens, ((Ω_f k).card : ℝ) * nsq (Φ_f k)
        ≤ ∑ k : Fin K_ens, (torusSites d (L n) : ℝ) * nsq (Φ_f k) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have h1 : (Ω_f k).card ≤ Fintype.card (Site d.toNat (L n)) := Finset.card_le_univ _
          have h2 : Fintype.card (Site d.toNat (L n)) = torusSites d (L n) := by
            unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
          exact_mod_cast (h2 ▸ h1)
      _ = (torusSites d (L n) : ℝ) := by rw [← Finset.mul_sum, hnsq_flat, mul_one]
  have hX_nn : 0 ≤ X_all := by
    refine Finset.sum_nonneg fun k _ => integral_nonneg fun ω => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    refine Finset.sum_nonneg fun α _ => ?_
    have hsp := (hμ_spec' n₀ η_sc hη_pos).2 hn₀ (hη_le_both.trans (min_le_right _ _)) (R n) (s₀ k) hRp
      (hμ_le_both.trans (min_le_right _ _)) (hcre_spec k).1 (hcre_spec k).2.1 (hcre_spec k).2.2.1
    exact (hsp.2 _ _ _ (fun _ _ => cbarD_norm_sq _ _ ω _)
      (normGamma_admissible d (L n) (l k) (v k) orbSign (orbSign_isSignRule d (L n)) (holeVec (Φ_f k))
        (Ω_f k) (c' k α) (m k α) (fun j => by have := (hcre_spec k).2.2.2.2.2.2.2.1 α j; have := (hcre_spec k).2.2.2.2.2.2.1; omega)
        (z k α) (fun y => by
          have h1 : z k α y ^ 2 ≤ 1 := by
            rw [← (hcre_spec k).2.2.2.2.2.2.2.2.2.1 y]
            exact Finset.single_le_sum (f := fun β => z k β y ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ α)
          rw [← sq_abs] at h1; nlinarith only [h1, abs_nonneg (z k α y)]) ω)).1.2.2.2.2.2.2
  have hmaster : X_all + (1 + ζ) * (fermiL1 d * m_c ^ (1 + d.toReal / 2) - a_ex) * (ferroFrac d c - p_n) *
        ((torusSites d (L n) : ℝ) * exchangeJ (U n)) ≤
      C_X * (ζ + ε_e) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
    have hhole_k : ∀ k : Fin K_ens, holeSum orbSign (holeVec (Φ_f k)) = (h n : ℝ) * nsq (Φ_f k) := fun k => by
      unfold holeSum; rw [Finset.sum_comm]
      simp_rw [sum_amp_sq_eq_vacProb orbSign (orbSign_isSignRule d (L n)) (Φ_f k)]
      exact sum_vacProb_eq_h_mul_nsq (Φ_f k) (hsupp_f k)
    have hout_k : ∀ k : Fin K_ens, ∑ Y : Finset (Site d.toNat (L n)), ∑ x ∈ (Ω_f k)ᶜ,
          sqn (amp orbSign (holeVec (Φ_f k)) Y x) = ∑ x ∈ (Ω_f k)ᶜ, vacProb x (Φ_f k) := fun k => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => sum_amp_sq_eq_vacProb orbSign (orbSign_isSignRule d (L n)) (Φ_f k) x
    have hsum_cre := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hcre_spec k).2.2.2.2.2.2.2.2.2.2.2.2.2.2
    simp_rw [hhole_k, sum_sqn_holeVec, hout_k] at hsum_cre
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_cre
    have hs1 : ∑ k : Fin K_ens, μ * ((h n : ℝ) * nsq (Φ_f k)) = μ * (h n : ℝ) := by
      have hpull : ∀ k : Fin K_ens, μ * ((h n : ℝ) * nsq (Φ_f k)) = (μ * (h n : ℝ)) * nsq (Φ_f k) := fun _ => by ring
      simp_rw [hpull]; rw [← Finset.mul_sum, hnsq_flat, mul_one]
    have hs2 : ∑ k : Fin K_ens, ζ * (1 / R n) ^ 2 * ((h n : ℝ) * nsq (Φ_f k)) = ζ * (1 / R n) ^ 2 * (h n : ℝ) := by
      have hpull : ∀ k : Fin K_ens, ζ * (1 / R n) ^ 2 * ((h n : ℝ) * nsq (Φ_f k)) = (ζ * (1 / R n) ^ 2 * (h n : ℝ)) * nsq (Φ_f k) := fun _ => by ring
      simp_rw [hpull]; rw [← Finset.mul_sum, hnsq_flat, mul_one]
    have hs3 : ∑ k : Fin K_ens, (1 + ζ) * kinSum orbSign (holeVec (Φ_f k)) =
        (1 + ζ) * ∑ k : Fin K_ens, kinSum orbSign (holeVec (Φ_f k)) := (Finset.mul_sum _ _ _).symm
    have hs4 : ∑ k : Fin K_ens, Q₀ * (1 / R n) ^ 2 * ∑ x ∈ (Ω_f k)ᶜ, vacProb x (Φ_f k) =
        Q₀ * (1 / R n) ^ 2 * H_out_all := (Finset.mul_sum _ _ _).symm
    have hpn_mul : ∑ k : Fin K_ens, ((Ω_f k).card : ℝ) * nsq (Φ_f k) = p_n * (torusSites d (L n) : ℝ) :=
      (div_mul_cancel₀ _ hNp.ne').symm
    have hfl_sum : ∑ k : Fin K_ens, (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * ((Ω_f k).card : ℝ) * nsq (Φ_f k) =
        (1 + ζ) * (fermiL1 d * m_c ^ (1 + d.toReal / 2)) * p_n * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      have hpull : ∀ k : Fin K_ens, (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * ((Ω_f k).card : ℝ) * nsq (Φ_f k) =
          ((1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2)) * (((Ω_f k).card : ℝ) * nsq (Φ_f k)) := fun _ => by ring
      simp_rw [hpull]; rw [← Finset.mul_sum, hpn_mul, hμpow_eq]; ring
    rw [hs1, hs2, hs3, hs4, hfl_sum] at hsum_cre
    have hkin0_ex' : ∑ k₀ : Fin K₀, kin (stdSign _) (torusGraph d.toNat (L n)) (Φ₀ k₀) ≤
        μ * (h n : ℝ) + (a_ex - fermiL1 d * m_c ^ (1 + d.toReal / 2)) * ferroFrac d c *
          ((torusSites d (L n) : ℝ) * exchangeJ (U n)) -
        (a_ex - η₁) * p_n * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) +
        (ε_u + ε_e / 4) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      rw [hpn_mul] at hkin0_ex_bd; linarith only [hkin0_ex_bd]
    have hkin_flat' : ∑ k : Fin K_ens, kinSum orbSign (holeVec (Φ_f k)) ≤
        μ * (h n : ℝ) + (a_ex - fermiL1 d * m_c ^ (1 + d.toReal / 2)) * ferroFrac d c *
          ((torusSites d (L n) : ℝ) * exchangeJ (U n)) -
        (a_ex - η₁) * p_n * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) +
        (ε_u + 3 * ε_e / 8) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      linarith only [hkin_flat, hkin0_ex']
    have hkin_s := mul_le_mul_of_nonneg_left hkin_flat' (show 0 ≤ 1 + ζ by linarith only [hζ])
    have hcomb : X_all + (1 + ζ) * (fermiL1 d * m_c ^ (1 + d.toReal / 2) - a_ex) * (ferroFrac d c - p_n) *
          ((torusSites d (L n) : ℝ) * exchangeJ (U n)) ≤
        (ζ * m_c * (holeDensity d (L n) (h n) * (R n) ^ d.toReal) +
          ζ * (holeDensity d (L n) (h n) * (R n) ^ d.toReal) +
          (1 + ζ) * η₁ * p_n + (1 + ζ) * (ε_u + 3 * ε_e / 8) + ε_e / 8) *
          ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      have h1 : (1 + ζ) * (μ * (h n : ℝ)) - μ * (h n : ℝ) =
          ζ * m_c * (holeDensity d (L n) (h n) * (R n) ^ d.toReal) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
        rw [hμh_eq]; ring
      have h2 : ζ * (1 / R n) ^ 2 * (h n : ℝ) =
          ζ * (holeDensity d (L n) (h n) * (R n) ^ d.toReal) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
        rw [mul_assoc, hR2h_eq]; ring
      have hcomb_alg : (1 + ζ) * (μ * (h n : ℝ) + (a_ex - fermiL1 d * m_c ^ (1 + d.toReal / 2)) * ferroFrac d c *
            ((torusSites d (L n) : ℝ) * exchangeJ (U n)) -
            (a_ex - η₁) * p_n * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) +
            (ε_u + 3 * ε_e / 8) * ((torusSites d (L n) : ℝ) * exchangeJ (U n))) -
          μ * (h n : ℝ) + (1 + ζ) * (fermiL1 d * m_c ^ (1 + d.toReal / 2)) * p_n * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) +
          ζ * (1 / R n) ^ 2 * (h n : ℝ) + (ε_e / 8) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) +
          (1 + ζ) * (fermiL1 d * m_c ^ (1 + d.toReal / 2) - a_ex) * (ferroFrac d c - p_n) *
            ((torusSites d (L n) : ℝ) * exchangeJ (U n)) =
          ((1 + ζ) * (μ * (h n : ℝ)) - μ * (h n : ℝ)) + ζ * (1 / R n) ^ 2 * (h n : ℝ) +
          ((1 + ζ) * η₁ * p_n + (1 + ζ) * (ε_u + 3 * ε_e / 8) + ε_e / 8) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by ring
      have hrhs_alg : (ζ * m_c * (holeDensity d (L n) (h n) * (R n) ^ d.toReal) +
          ζ * (holeDensity d (L n) (h n) * (R n) ^ d.toReal) +
          (1 + ζ) * η₁ * p_n + (1 + ζ) * (ε_u + 3 * ε_e / 8) + ε_e / 8) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) =
          ζ * m_c * (holeDensity d (L n) (h n) * (R n) ^ d.toReal) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) +
          ζ * (holeDensity d (L n) (h n) * (R n) ^ d.toReal) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) +
          ((1 + ζ) * η₁ * p_n + (1 + ζ) * (ε_u + 3 * ε_e / 8) + ε_e / 8) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by ring
      dsimp only [X_all] at hsum_cre ⊢
      linarith only [hsum_cre, hkin_s, hHout_en, h1, h2, hcomb_alg, hrhs_alg]
    have hcoef : ζ * m_c * (holeDensity d (L n) (h n) * (R n) ^ d.toReal) +
          ζ * (holeDensity d (L n) (h n) * (R n) ^ d.toReal) +
          (1 + ζ) * η₁ * p_n + (1 + ζ) * (ε_u + 3 * ε_e / 8) + ε_e / 8 ≤ C_X * (ζ + ε_e) := by
      have hεu_le : ε_u ≤ ε_e / 8 := min_le_left _ _
      have hfl_nn : 0 ≤ fermiL1 d * m_c ^ (1 + d.toReal / 2) := by positivity
      have hb1 : ζ * m_c * (holeDensity d (L n) (h n) * (R n) ^ d.toReal) ≤ 2 * m_c * c * ζ := by
        have := mul_le_mul_of_nonneg_left hc_hi.le (mul_nonneg hζ.le hm_pos.le); linarith only [this]
      have hb2 : ζ * (holeDensity d (L n) (h n) * (R n) ^ d.toReal) ≤ 2 * c * ζ := by
        have := mul_le_mul_of_nonneg_left hc_hi.le hζ.le; linarith only [this]
      have hb3 : (1 + ζ) * η₁ * p_n ≤ 2 * ζ := by
        have h1 : (1 + ζ) * η₁ ≤ 2 * ζ := by nlinarith only [hζ, hζ1, hη₁_le, hη₁_pos]
        exact (mul_le_of_le_one_right (mul_nonneg (by linarith only [hζ]) hη₁_pos.le) hpn_le1).trans h1
      have hb4 : (1 + ζ) * (ε_u + 3 * ε_e / 8) + ε_e / 8 ≤ 2 * ε_e := by
        nlinarith only [hζ, hζ1, hεu_le, hεe_pos]
      have hnn_rest : 0 ≤ (2 * a_ex + 2 * m_c * c + 2 * c + 2 * fermiL1 d * m_c ^ (1 + d.toReal / 2)) * ζ +
          (2 + 2 * a_ex + 4 * m_c * c + 4 * c + 2 * fermiL1 d * m_c ^ (1 + d.toReal / 2)) * ε_e := by
        refine add_nonneg (mul_nonneg ?_ hζ.le) (mul_nonneg ?_ hεe_pos.le)
        · linarith only [ha_pos, mul_pos hm_pos hc, hc, hfl_nn]
        · linarith only [ha_pos, mul_pos hm_pos hc, hc, hfl_nn]
      dsimp only [C_X]
      have hexp : (4 + 2 * a_ex + 4 * m_c * c + 4 * c + 2 * fermiL1 d * m_c ^ (1 + d.toReal / 2)) * (ζ + ε_e) =
          (2 * m_c * c * ζ + 2 * c * ζ + 2 * ζ + 2 * ε_e) + 2 * ζ +
          ((2 * a_ex + 2 * m_c * c + 2 * c + 2 * fermiL1 d * m_c ^ (1 + d.toReal / 2)) * ζ +
           (2 + 2 * a_ex + 4 * m_c * c + 4 * c + 2 * fermiL1 d * m_c ^ (1 + d.toReal / 2)) * ε_e) := by ring
      linarith only [hb1, hb2, hb3, hb4, hnn_rest, hexp, hζ]
    exact hcomb.trans (mul_le_mul_of_nonneg_right hcoef hN_J_pos.le)
  -- Dispatch `c ≤ rhoStarConst d` vs `rhoStarConst d < c` to get BOTH `hX_bd` and `hp_bd`!
  have hX_and_p : X_all ≤ C_X * (ζ + ε_err) * (torusSites d (L n) : ℝ) * (R n) ^ (-(d.toReal + 2)) ∧
      |p_n - ferroFrac d c| ≤ C_p * (ζ + Real.sqrt ζ + ε_err) := by
    by_cases hcle : c ≤ rhoStarConst d
    · -- Case 2: `c ≤ ρ_*` (`m_c = κ`, `fermiL1 d * m_c^(1+d/2) = a_ex`, `ferroFrac d c = c / ρ_*`)
      have hm_eq_κ : m_c = kappaConst d := by dsimp only [m_c]; unfold fermiEnergy; rw [ite_eq_left hcle]
      have hdiff0 : fermiL1 d * m_c ^ (1 + d.toReal / 2) - a_ex = 0 := by
        rw [hm_eq_κ, fermiL1_kappa_eq d]; dsimp only [a_ex]; ring
      have hX_e : X_all ≤ C_X * (ζ + ε_e) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
        rw [hdiff0, mul_zero, zero_mul, zero_mul, add_zero] at hmaster; exact hmaster
      have hX_fin : X_all ≤ C_X * (ζ + ε_err) * (torusSites d (L n) : ℝ) * (R n) ^ (-(d.toReal + 2)) := by
        rw [← hJ_eq_R n]
        calc X_all ≤ C_X * (ζ + ε_e) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := hX_e
          _ ≤ C_X * (ζ + ε_err) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hεe_le]) (by positivity)) hN_J_pos.le
          _ = C_X * (ζ + ε_err) * (torusSites d (L n) : ℝ) * exchangeJ (U n) := by ring
      refine ⟨hX_fin, ?_⟩
      -- Apply `single_phi_volume_and_outside` part (2) at `t = Real.sqrt ζ` to each `k`!
      have hff_eq : ferroFrac d c = c / rhoStarConst d := by
        unfold ferroFrac; exact min_eq_right ((div_le_one hrho_pos).mpr hcle)
      have hdens_eq : fermiDensity d m_c = rhoStarConst d := by rw [hm_eq_κ]; rfl
      have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
      have hRd_eq : (R n) ^ d.toNat = (R n) ^ d.toReal := by rw [← hd_eq, Real.rpow_natCast]
      have hRd_pos : 0 < (R n) ^ d.toNat := pow_pos hRp d.toNat
      have hRd_μhalf : (R n) ^ d.toNat * μ ^ (d.toReal / 2) = m_c ^ (d.toReal / 2) := by
        dsimp only [μ]
        rw [Real.mul_rpow hm_pos.le (by positivity), ← Real.rpow_intCast (R n) (-2 : ℤ), ← Real.rpow_mul hRp.le,
          show ((-2 : ℤ) : ℝ) * (d.toReal / 2) = -d.toReal by push_cast; ring,
          Real.rpow_neg hRp.le, ← hRd_eq]
        field_simp [hRd_pos.ne']
      have hRd_μinv : (R n) ^ d.toNat * μ⁻¹ = m_c⁻¹ * (exchangeJ (U n))⁻¹ := by
        dsimp only [μ]
        rw [mul_inv, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, inv_inv, hJ_eq_R n,
          Real.rpow_neg hRp.le, inv_inv, Real.rpow_add hRp, Real.rpow_two, ← hRd_eq]; ring
      have hk_vol : ∀ k : Fin K_ens,
          |(rhoStarConst d * ((Ω_f k).card : ℝ) - (R n) ^ d.toNat * (h n : ℝ)) * nsq (Φ_f k)| ≤
          3 * ζ * rhoStarConst d * ((Ω_f k).card : ℝ) * nsq (Φ_f k) +
          3 * C_21 * (Real.sqrt ζ * (2 * m_c ^ (d.toReal / 2) * ((Ω_f k).card : ℝ) * nsq (Φ_f k)) +
            (1 / (4 * Real.sqrt ζ) + 1) * (m_c⁻¹ * (exchangeJ (U n))⁻¹ *
              (∫ ω, labelWeight (l k) (v k) (holeVec (Φ_f k)) ω *
                ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω_f k) (c' k α) (m k α))
                  (fun u => cbarD (l k) (v k) ω (torChD (c' k α) u))
                  (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ_f k)) (Ω_f k) (c' k α) (m k α) (z k α) ω)
                ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))))) +
          (R n) ^ d.toNat * (∑ x ∈ (Ω_f k)ᶜ, vacProb x (Φ_f k)) := fun k => by
        have hsp := (hμ_spec' n₀ η_sc hη_pos).2 hn₀ (hη_le_both.trans (min_le_right _ _)) (R n) (s₀ k) hRp
          (hμ_le_both.trans (min_le_right _ _)) (hcre_spec k).1 (hcre_spec k).2.1 (hcre_spec k).2.2.1
        have hrho_k : |(R n) ^ d.toNat * fermiRho d n₀ (s₀ k) μ - rhoStarConst d| ≤ ζ * rhoStarConst d := by
          rw [← hdens_eq]; exact hsp.1
        have hrho_le2 : (R n) ^ d.toNat * fermiRho d n₀ (s₀ k) μ ≤ 2 * rhoStarConst d := by
          linarith [(abs_le.mp hrho_k).2, mul_le_mul_of_nonneg_right hζ1 hrho_pos.le]
        have hvol := (single_phi_volume_and_outside d (L n) (R n) ℓ hRp hℓ (Φ_f k) (hsupp_f k) (Ω_f k)
          n₀ (s₀ k) (l k) hn₀ (hcre_spec k).1 μ hμ_pos (v k) (c' k) (m k) (z k) hζ hζ1
          (hcre_spec k).2.2.2.2.2.2.1 (hcre_spec k).2.2.2.2.2.2.2.1
          (hcre_spec k).2.2.2.2.2.2.2.2.1 (hcre_spec k).2.2.2.2.2.2.2.2.2.1
          (hcre_spec k).2.2.2.2.2.2.2.2.2.2.2.2.1 hc₁_21 hC21
          (fun ω α => (hsp.2 _ _ _ (fun _ _ => cbarD_norm_sq _ _ ω _)
            (normGamma_admissible d (L n) (l k) (v k) orbSign (orbSign_isSignRule d (L n)) (holeVec (Φ_f k))
              (Ω_f k) (c' k α) (m k α) (fun j => by have := (hcre_spec k).2.2.2.2.2.2.2.1 α j; have := (hcre_spec k).2.2.2.2.2.2.1; omega)
              (z k α) (fun y => by
                have h1 : z k α y ^ 2 ≤ 1 := by
                  rw [← (hcre_spec k).2.2.2.2.2.2.2.2.2.1 y]
                  exact Finset.single_le_sum (f := fun β => z k β y ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ α)
                rw [← sq_abs] at h1; nlinarith only [h1, abs_nonneg (z k α y)]) ω)).1)
          (fun ω α y => (hsp.2 _ _ _ (fun _ _ => cbarD_norm_sq _ _ ω _)
            (normGamma_admissible d (L n) (l k) (v k) orbSign (orbSign_isSignRule d (L n)) (holeVec (Φ_f k))
              (Ω_f k) (c' k α) (m k α) (fun j => by have := (hcre_spec k).2.2.2.2.2.2.2.1 α j; have := (hcre_spec k).2.2.2.2.2.2.1; omega)
              (z k α) (fun y' => by
                have h1 : z k α y' ^ 2 ≤ 1 := by
                  rw [← (hcre_spec k).2.2.2.2.2.2.2.2.2.1 y']
                  exact Finset.single_le_sum (f := fun β => z k β y' ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ α)
                rw [← sq_abs] at h1; nlinarith only [h1, abs_nonneg (z k α y')]) ω)).2 y)
          (hcre_spec k).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Real.sqrt_pos.mpr hζ)).2.1
        have hvol_sc : |(R n) ^ d.toNat * ((fermiRho d n₀ (s₀ k) μ * ((Ω_f k).card : ℝ) - (h n : ℝ)) * nsq (Φ_f k) +
              ∑ x ∈ (Ω_f k)ᶜ, vacProb x (Φ_f k))| ≤
            (R n) ^ d.toNat * (ζ * fermiRho d n₀ (s₀ k) μ * ((Ω_f k).card : ℝ) * nsq (Φ_f k)) +
            (R n) ^ d.toNat * (3 * (C_21 * (Real.sqrt ζ * (2 * μ ^ (d.toReal / 2) * ((Ω_f k).card : ℝ) * nsq (Φ_f k)) +
              (1 / (4 * Real.sqrt ζ) + 1) * (μ⁻¹ *
                (∫ ω, labelWeight (l k) (v k) (holeVec (Φ_f k)) ω *
                  ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω_f k) (c' k α) (m k α))
                    (fun u => cbarD (l k) (v k) ω (torChD (c' k α) u))
                    (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ_f k)) (Ω_f k) (c' k α) (m k α) (z k α) ω)
                  ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))))))) := by
          have h1 := mul_le_mul_of_nonneg_left hvol hRd_pos.le
          rw [mul_add] at h1
          rwa [abs_mul, abs_of_nonneg hRd_pos.le]
        have hnsq_k_nn : 0 ≤ nsq (Φ_f k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hH_k_nn : 0 ≤ ∑ x ∈ (Ω_f k)ᶜ, vacProb x (Φ_f k) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_refl 0
        have hsplit : (rhoStarConst d * ((Ω_f k).card : ℝ) - (R n) ^ d.toNat * (h n : ℝ)) * nsq (Φ_f k) =
            (R n) ^ d.toNat * ((fermiRho d n₀ (s₀ k) μ * ((Ω_f k).card : ℝ) - (h n : ℝ)) * nsq (Φ_f k) +
              ∑ x ∈ (Ω_f k)ᶜ, vacProb x (Φ_f k)) -
            ((R n) ^ d.toNat * fermiRho d n₀ (s₀ k) μ - rhoStarConst d) * ((Ω_f k).card : ℝ) * nsq (Φ_f k) -
            (R n) ^ d.toNat * (∑ x ∈ (Ω_f k)ᶜ, vacProb x (Φ_f k)) := by ring
        have htri1 : |(rhoStarConst d * ((Ω_f k).card : ℝ) - (R n) ^ d.toNat * (h n : ℝ)) * nsq (Φ_f k)| ≤
            |(R n) ^ d.toNat * ((fermiRho d n₀ (s₀ k) μ * ((Ω_f k).card : ℝ) - (h n : ℝ)) * nsq (Φ_f k) +
              ∑ x ∈ (Ω_f k)ᶜ, vacProb x (Φ_f k))| +
            |((R n) ^ d.toNat * fermiRho d n₀ (s₀ k) μ - rhoStarConst d) * ((Ω_f k).card : ℝ) * nsq (Φ_f k)| +
            |(R n) ^ d.toNat * (∑ x ∈ (Ω_f k)ᶜ, vacProb x (Φ_f k))| := by
          rw [hsplit]
          exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        have hcard_nn : (0 : ℝ) ≤ ((Ω_f k).card : ℝ) := Nat.cast_nonneg _
        have hterm_rho : |((R n) ^ d.toNat * fermiRho d n₀ (s₀ k) μ - rhoStarConst d) * ((Ω_f k).card : ℝ) * nsq (Φ_f k)| ≤
            ζ * rhoStarConst d * ((Ω_f k).card : ℝ) * nsq (Φ_f k) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hcard_nn, abs_of_nonneg hnsq_k_nn]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrho_k hcard_nn) hnsq_k_nn
        have hterm_H : |(R n) ^ d.toNat * (∑ x ∈ (Ω_f k)ᶜ, vacProb x (Φ_f k))| =
            (R n) ^ d.toNat * (∑ x ∈ (Ω_f k)ᶜ, vacProb x (Φ_f k)) := abs_of_nonneg (mul_nonneg hRd_pos.le hH_k_nn)
        have hterm_vol1 : (R n) ^ d.toNat * (ζ * fermiRho d n₀ (s₀ k) μ * ((Ω_f k).card : ℝ) * nsq (Φ_f k)) ≤
            2 * ζ * rhoStarConst d * ((Ω_f k).card : ℝ) * nsq (Φ_f k) := by
          have : (R n) ^ d.toNat * (ζ * fermiRho d n₀ (s₀ k) μ * ((Ω_f k).card : ℝ) * nsq (Φ_f k)) =
              ζ * ((R n) ^ d.toNat * fermiRho d n₀ (s₀ k) μ) * ((Ω_f k).card : ℝ) * nsq (Φ_f k) := by ring
          rw [this]
          have h1 := mul_le_mul_of_nonneg_left hrho_le2 hζ.le
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hcard_nn) hnsq_k_nn
          linarith only [h2]
        have hterm_vol2 : (R n) ^ d.toNat * (3 * (C_21 * (Real.sqrt ζ * (2 * μ ^ (d.toReal / 2) * ((Ω_f k).card : ℝ) * nsq (Φ_f k)) +
              (1 / (4 * Real.sqrt ζ) + 1) * (μ⁻¹ *
                (∫ ω, labelWeight (l k) (v k) (holeVec (Φ_f k)) ω *
                  ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω_f k) (c' k α) (m k α))
                    (fun u => cbarD (l k) (v k) ω (torChD (c' k α) u))
                    (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ_f k)) (Ω_f k) (c' k α) (m k α) (z k α) ω)
                  ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))))))) =
            3 * C_21 * (Real.sqrt ζ * (2 * m_c ^ (d.toReal / 2) * ((Ω_f k).card : ℝ) * nsq (Φ_f k)) +
              (1 / (4 * Real.sqrt ζ) + 1) * (m_c⁻¹ * (exchangeJ (U n))⁻¹ *
                (∫ ω, labelWeight (l k) (v k) (holeVec (Φ_f k)) ω *
                  ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω_f k) (c' k α) (m k α))
                    (fun u => cbarD (l k) (v k) ω (torChD (c' k α) u))
                    (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ_f k)) (Ω_f k) (c' k α) (m k α) (z k α) ω)
                  ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))))) := by
          set I_k : ℝ := ∫ ω, labelWeight (l k) (v k) (holeVec (Φ_f k)) ω *
            ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω_f k) (c' k α) (m k α))
              (fun u => cbarD (l k) (v k) ω (torChD (c' k α) u))
              (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ_f k)) (Ω_f k) (c' k α) (m k α) (z k α) ω)
            ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))
          have h1 : (R n) ^ d.toNat * (2 * μ ^ (d.toReal / 2) * ((Ω_f k).card : ℝ) * nsq (Φ_f k)) =
              2 * m_c ^ (d.toReal / 2) * ((Ω_f k).card : ℝ) * nsq (Φ_f k) := by
            rw [← hRd_μhalf]; ring
          have h2 : (R n) ^ d.toNat * (μ⁻¹ * I_k) = m_c⁻¹ * (exchangeJ (U n))⁻¹ * I_k := by
            rw [← hRd_μinv]; ring
          calc (R n) ^ d.toNat * (3 * (C_21 * (Real.sqrt ζ * (2 * μ ^ (d.toReal / 2) * ((Ω_f k).card : ℝ) * nsq (Φ_f k)) +
                (1 / (4 * Real.sqrt ζ) + 1) * (μ⁻¹ * I_k))))
              = 3 * C_21 * (Real.sqrt ζ * ((R n) ^ d.toNat * (2 * μ ^ (d.toReal / 2) * ((Ω_f k).card : ℝ) * nsq (Φ_f k))) +
                (1 / (4 * Real.sqrt ζ) + 1) * ((R n) ^ d.toNat * (μ⁻¹ * I_k))) := by ring
            _ = _ := by rw [h1, h2]
        linarith only [htri1, hvol_sc, hterm_rho, hterm_H, hterm_vol1, hterm_vol2]
      -- Sum `hk_vol` over `k` and divide by `N`!
      have hsum_vol := (Finset.abs_sum_le_sum_abs
        (fun k : Fin K_ens => (rhoStarConst d * ((Ω_f k).card : ℝ) - (R n) ^ d.toNat * (h n : ℝ)) * nsq (Φ_f k))
        (Finset.univ : Finset (Fin K_ens))).trans (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk_vol k)
      have hlhs_vol : ∑ k : Fin K_ens, (rhoStarConst d * ((Ω_f k).card : ℝ) - (R n) ^ d.toNat * (h n : ℝ)) * nsq (Φ_f k) =
          (torusSites d (L n) : ℝ) * (rhoStarConst d * p_n - holeDensity d (L n) (h n) * (R n) ^ d.toReal) := by
        have hpull : ∀ k : Fin K_ens, (rhoStarConst d * ((Ω_f k).card : ℝ) - (R n) ^ d.toNat * (h n : ℝ)) * nsq (Φ_f k) =
            rhoStarConst d * (((Ω_f k).card : ℝ) * nsq (Φ_f k)) - ((R n) ^ d.toNat * (h n : ℝ)) * nsq (Φ_f k) := fun _ => by ring
        simp_rw [hpull]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hnsq_flat, mul_one]
        have h1 : ∑ k : Fin K_ens, ((Ω_f k).card : ℝ) * nsq (Φ_f k) = p_n * (torusSites d (L n) : ℝ) :=
          (div_mul_cancel₀ _ hNp.ne').symm
        have h2 : (h n : ℝ) = holeDensity d (L n) (h n) * (torusSites d (L n) : ℝ) := by
          unfold holeDensity; field_simp [hNp.ne']
        rw [h1, h2, hRd_eq]; ring
      rw [hlhs_vol, abs_mul, abs_of_pos hNp] at hsum_vol
      have hrhs_vol : ∑ k : Fin K_ens, (3 * ζ * rhoStarConst d * ((Ω_f k).card : ℝ) * nsq (Φ_f k) +
            3 * C_21 * (Real.sqrt ζ * (2 * m_c ^ (d.toReal / 2) * ((Ω_f k).card : ℝ) * nsq (Φ_f k)) +
              (1 / (4 * Real.sqrt ζ) + 1) * (m_c⁻¹ * (exchangeJ (U n))⁻¹ *
                (∫ ω, labelWeight (l k) (v k) (holeVec (Φ_f k)) ω *
                  ∑ α : Fin (nW k), excessX d n₀ (s₀ k) μ (winOmega (Ω_f k) (c' k α) (m k α))
                    (fun u => cbarD (l k) (v k) ω (torChD (c' k α) u))
                    (normGamma d (L n) (l k) (v k) orbSign (holeVec (Φ_f k)) (Ω_f k) (c' k α) (m k α) (z k α) ω)
                  ∂allMeasure (Site d.toNat (L n)) (Site d.toNat (L n))))) +
            (R n) ^ d.toNat * (∑ x ∈ (Ω_f k)ᶜ, vacProb x (Φ_f k))) =
          3 * ζ * rhoStarConst d * (p_n * (torusSites d (L n) : ℝ)) +
          3 * C_21 * (Real.sqrt ζ * (2 * m_c ^ (d.toReal / 2) * (p_n * (torusSites d (L n) : ℝ))) +
            (1 / (4 * Real.sqrt ζ) + 1) * (m_c⁻¹ * (exchangeJ (U n))⁻¹ * X_all)) +
          (R n) ^ d.toNat * H_out_all := by
        have h1 : ∑ k : Fin K_ens, ((Ω_f k).card : ℝ) * nsq (Φ_f k) = p_n * (torusSites d (L n) : ℝ) :=
          (div_mul_cancel₀ _ hNp.ne').symm
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · have hpa : ∀ k : Fin K_ens, 3 * ζ * rhoStarConst d * ((Ω_f k).card : ℝ) * nsq (Φ_f k) =
                (3 * ζ * rhoStarConst d) * (((Ω_f k).card : ℝ) * nsq (Φ_f k)) := fun _ => by ring
            simp_rw [hpa]; rw [← Finset.mul_sum, h1]
          · rw [← Finset.mul_sum, Finset.sum_add_distrib]
            congr 1
            · congr 1
              · have hpb : ∀ k : Fin K_ens, Real.sqrt ζ * (2 * m_c ^ (d.toReal / 2) * ((Ω_f k).card : ℝ) * nsq (Φ_f k)) =
                    (Real.sqrt ζ * (2 * m_c ^ (d.toReal / 2))) * (((Ω_f k).card : ℝ) * nsq (Φ_f k)) := fun _ => by ring
                simp_rw [hpb]; rw [← Finset.mul_sum, h1]; ring
              · rw [← Finset.mul_sum, ← Finset.mul_sum]
        · rw [← Finset.mul_sum]
      rw [hrhs_vol] at hsum_vol
      -- Bound each term after dividing by `N`!
      have hX_term : (1 / (4 * Real.sqrt ζ) + 1) * (m_c⁻¹ * (exchangeJ (U n))⁻¹ * X_all) ≤
          2 * m_c⁻¹ * C_X * (ζ + Real.sqrt ζ) * (torusSites d (L n) : ℝ) := by
        have h1 : (exchangeJ (U n))⁻¹ * X_all ≤ C_X * (ζ + ε_e) * (torusSites d (L n) : ℝ) := by
          have := mul_le_mul_of_nonneg_left hX_e (inv_nonneg.mpr hJp.le)
          rwa [show (exchangeJ (U n))⁻¹ * (C_X * (ζ + ε_e) * ((torusSites d (L n) : ℝ) * exchangeJ (U n))) =
            C_X * (ζ + ε_e) * (torusSites d (L n) : ℝ) by field_simp [hJp.ne']] at this
        have h2 : (1 / (4 * Real.sqrt ζ) + 1) * (ζ + ε_e) ≤ 2 * (ζ + Real.sqrt ζ) := by
          have hsq : Real.sqrt ζ * Real.sqrt ζ = ζ := Real.mul_self_sqrt hζ.le
          have hrt : 0 < Real.sqrt ζ := Real.sqrt_pos.mpr hζ
          have h3 : (1 / (4 * Real.sqrt ζ) + 1) * (ζ + ε_e) ≤ (1 / (4 * Real.sqrt ζ) + 1) * (2 * ζ) :=
            mul_le_mul_of_nonneg_left (by linarith [hεe_leζ]) (by positivity)
          have h4 : (1 / (4 * Real.sqrt ζ) + 1) * (2 * ζ) = (1 / 2) * Real.sqrt ζ + 2 * ζ := by
            field_simp [hrt.ne']; nlinarith only [hsq]
          linarith only [h3, h4, hrt]
        calc (1 / (4 * Real.sqrt ζ) + 1) * (m_c⁻¹ * (exchangeJ (U n))⁻¹ * X_all)
            = (1 / (4 * Real.sqrt ζ) + 1) * (m_c⁻¹ * ((exchangeJ (U n))⁻¹ * X_all)) := by ring
          _ ≤ (1 / (4 * Real.sqrt ζ) + 1) * (m_c⁻¹ * (C_X * (ζ + ε_e) * (torusSites d (L n) : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm_pos.le)) (by positivity)
          _ = m_c⁻¹ * C_X * ((1 / (4 * Real.sqrt ζ) + 1) * (ζ + ε_e)) * (torusSites d (L n) : ℝ) := by ring
          _ ≤ m_c⁻¹ * C_X * (2 * (ζ + Real.sqrt ζ)) * (torusSites d (L n) : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hNp.le
          _ = 2 * m_c⁻¹ * C_X * (ζ + Real.sqrt ζ) * (torusSites d (L n) : ℝ) := by ring
      have hH_term : (R n) ^ d.toNat * H_out_all ≤ (2 * c) * ε_err * (torusSites d (L n) : ℝ) := by
        have h1 : (R n) ^ d.toNat * (h n : ℝ) = (holeDensity d (L n) (h n) * (R n) ^ d.toReal) * (torusSites d (L n) : ℝ) := by
          have hh_eq : (h n : ℝ) = holeDensity d (L n) (h n) * (torusSites d (L n) : ℝ) := by
            unfold holeDensity; field_simp [hNp.ne']
          rw [hh_eq, hRd_eq]; ring
        calc (R n) ^ d.toNat * H_out_all
            ≤ (R n) ^ d.toNat * (ε_err * (h n : ℝ)) := mul_le_mul_of_nonneg_left hHout_all hRd_pos.le
          _ = ε_err * ((R n) ^ d.toNat * (h n : ℝ)) := by ring
          _ = ε_err * ((holeDensity d (L n) (h n) * (R n) ^ d.toReal) * (torusSites d (L n) : ℝ)) := by rw [h1]
          _ ≤ ε_err * ((2 * c) * (torusSites d (L n) : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_hi.le hNp.le) hε_err.le
          _ = (2 * c) * ε_err * (torusSites d (L n) : ℝ) := by ring
      have hc_diff : |holeDensity d (L n) (h n) * (R n) ^ d.toReal - c| ≤ ε_err := by
        rw [abs_le]
        have h1 : min (c / 4) (ε_e / (8 * (m_c + 2 + Q₀ + 1))) ≤ ε_err := by
          calc min (c / 4) (ε_e / (8 * (m_c + 2 + Q₀ + 1)))
              ≤ ε_e / (8 * (m_c + 2 + Q₀ + 1)) := min_le_right _ _
            _ ≤ ε_e := div_le_self hεe_pos.le (by linarith [hm_pos, hQ₀])
            _ ≤ ε_err := hεe_le
        constructor <;> linarith [hc_lo', hc_hi', h1]
      have hdiv_N : |rhoStarConst d * p_n - holeDensity d (L n) (h n) * (R n) ^ d.toReal| ≤
          3 * ζ * rhoStarConst d +
          3 * C_21 * (2 * m_c ^ (d.toReal / 2) * Real.sqrt ζ + 2 * m_c⁻¹ * C_X * (ζ + Real.sqrt ζ)) +
          (2 * c) * ε_err := by
        have h1 : 3 * ζ * rhoStarConst d * (p_n * (torusSites d (L n) : ℝ)) ≤
            3 * ζ * rhoStarConst d * (torusSites d (L n) : ℝ) := by
          have hnn : 0 ≤ 3 * ζ * rhoStarConst d * (torusSites d (L n) : ℝ) := by positivity
          nlinarith only [hpn_le1, hnn]
        have h2 : Real.sqrt ζ * (2 * m_c ^ (d.toReal / 2) * (p_n * (torusSites d (L n) : ℝ))) ≤
            2 * m_c ^ (d.toReal / 2) * Real.sqrt ζ * (torusSites d (L n) : ℝ) := by
          have hnn : 0 ≤ Real.sqrt ζ * (2 * m_c ^ (d.toReal / 2)) * (torusSites d (L n) : ℝ) := by positivity
          nlinarith only [hpn_le1, hnn]
        have h3 : (torusSites d (L n) : ℝ) * |rhoStarConst d * p_n - holeDensity d (L n) (h n) * (R n) ^ d.toReal| ≤
            (torusSites d (L n) : ℝ) * (3 * ζ * rhoStarConst d +
              3 * C_21 * (2 * m_c ^ (d.toReal / 2) * Real.sqrt ζ + 2 * m_c⁻¹ * C_X * (ζ + Real.sqrt ζ)) +
              (2 * c) * ε_err) := by
          have hmid := mul_le_mul_of_nonneg_left (add_le_add h2 hX_term) (show 0 ≤ 3 * C_21 by positivity)
          have hfac : (torusSites d (L n) : ℝ) * (3 * ζ * rhoStarConst d +
              3 * C_21 * (2 * m_c ^ (d.toReal / 2) * Real.sqrt ζ + 2 * m_c⁻¹ * C_X * (ζ + Real.sqrt ζ)) +
              (2 * c) * ε_err) =
            3 * ζ * rhoStarConst d * (torusSites d (L n) : ℝ) +
            3 * C_21 * (2 * m_c ^ (d.toReal / 2) * Real.sqrt ζ * (torusSites d (L n) : ℝ) +
              2 * m_c⁻¹ * C_X * (ζ + Real.sqrt ζ) * (torusSites d (L n) : ℝ)) +
            (2 * c) * ε_err * (torusSites d (L n) : ℝ) := by ring
          linarith only [hsum_vol, h1, hmid, hH_term, hfac]
        exact le_of_mul_le_mul_left h3 hNp
      have hρ_p_c : |rhoStarConst d * p_n - c| ≤
          (4 * rhoStarConst d + 6 * C_21 * (2 * m_c ^ (d.toReal / 2) + 2 * m_c⁻¹ * C_X) + 4 * c + 4) *
            (ζ + Real.sqrt ζ + ε_err) := by
        have htri := abs_add_le (rhoStarConst d * p_n - holeDensity d (L n) (h n) * (R n) ^ d.toReal)
          (holeDensity d (L n) (h n) * (R n) ^ d.toReal - c)
        rw [sub_add_sub_cancel] at htri
        have hnn1 : 0 ≤ m_c ^ (d.toReal / 2) := by positivity
        have hnn2 : 0 ≤ m_c⁻¹ * C_X := by positivity
        have hrt_nn : 0 ≤ Real.sqrt ζ := Real.sqrt_nonneg ζ
        have hsum_nn : 0 ≤ ζ + Real.sqrt ζ + ε_err := by linarith only [hζ, hrt_nn, hε_err]
        have hb1 : 3 * ζ * rhoStarConst d ≤ 4 * rhoStarConst d * (ζ + Real.sqrt ζ + ε_err) := by
          nlinarith only [hζ, hrt_nn, hε_err, hrho_pos]
        have hb2 : 3 * C_21 * (2 * m_c ^ (d.toReal / 2) * Real.sqrt ζ + 2 * m_c⁻¹ * C_X * (ζ + Real.sqrt ζ)) ≤
            6 * C_21 * (2 * m_c ^ (d.toReal / 2) + 2 * m_c⁻¹ * C_X) * (ζ + Real.sqrt ζ + ε_err) := by
          have ha : 2 * m_c ^ (d.toReal / 2) * Real.sqrt ζ ≤ 2 * m_c ^ (d.toReal / 2) * (ζ + Real.sqrt ζ + ε_err) :=
            mul_le_mul_of_nonneg_left (by linarith only [hζ, hε_err]) (by linarith only [hnn1])
          have hb : 2 * m_c⁻¹ * C_X * (ζ + Real.sqrt ζ) ≤ 2 * m_c⁻¹ * C_X * (ζ + Real.sqrt ζ + ε_err) :=
            mul_le_mul_of_nonneg_left (by linarith only [hε_err]) (by linarith only [hnn2])
          have hc' := mul_le_mul_of_nonneg_left (add_le_add ha hb) (show 0 ≤ 3 * C_21 by positivity)
          have hnn3 : 0 ≤ 3 * C_21 * (2 * m_c ^ (d.toReal / 2) + 2 * m_c⁻¹ * C_X) * (ζ + Real.sqrt ζ + ε_err) :=
            mul_nonneg (mul_nonneg (by linarith only [hC21]) (by linarith only [hnn1, hnn2])) hsum_nn
          have heq : 3 * C_21 * (2 * m_c ^ (d.toReal / 2) * (ζ + Real.sqrt ζ + ε_err) +
              2 * m_c⁻¹ * C_X * (ζ + Real.sqrt ζ + ε_err)) =
            3 * C_21 * (2 * m_c ^ (d.toReal / 2) + 2 * m_c⁻¹ * C_X) * (ζ + Real.sqrt ζ + ε_err) := by ring
          linarith only [hc', hnn3, heq]
        have hb3 : (2 * c) * ε_err + ε_err ≤ (4 * c + 4) * (ζ + Real.sqrt ζ + ε_err) := by
          nlinarith only [hc, hζ, hrt_nn, hε_err]
        have hexp : (4 * rhoStarConst d + 6 * C_21 * (2 * m_c ^ (d.toReal / 2) + 2 * m_c⁻¹ * C_X) + 4 * c + 4) *
            (ζ + Real.sqrt ζ + ε_err) =
          4 * rhoStarConst d * (ζ + Real.sqrt ζ + ε_err) +
          6 * C_21 * (2 * m_c ^ (d.toReal / 2) + 2 * m_c⁻¹ * C_X) * (ζ + Real.sqrt ζ + ε_err) +
          (4 * c + 4) * (ζ + Real.sqrt ζ + ε_err) := by ring
        linarith only [htri, hdiv_N, hc_diff, hb1, hb2, hb3, hexp]
      rw [hff_eq]
      have hdiv_ρ : |p_n - c / rhoStarConst d| = (rhoStarConst d)⁻¹ * |rhoStarConst d * p_n - c| := by
        rw [← abs_of_pos (inv_pos.mpr hrho_pos), ← abs_mul]
        congr 1; rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hrho_pos.ne', one_mul, div_eq_inv_mul]
      rw [hdiv_ρ]
      calc (rhoStarConst d)⁻¹ * |rhoStarConst d * p_n - c|
          ≤ (rhoStarConst d)⁻¹ * ((4 * rhoStarConst d + 6 * C_21 * (2 * m_c ^ (d.toReal / 2) + 2 * m_c⁻¹ * C_X) + 4 * c + 4) *
              (ζ + Real.sqrt ζ + ε_err)) := mul_le_mul_of_nonneg_left hρ_p_c (inv_nonneg.mpr hrho_pos.le)
        _ = ((rhoStarConst d)⁻¹ * (4 * rhoStarConst d + 6 * C_21 * (2 * m_c ^ (d.toReal / 2) + 2 * m_c⁻¹ * C_X) + 4 * c + 4)) *
              (ζ + Real.sqrt ζ + ε_err) := by ring
        _ ≤ C_p * (ζ + Real.sqrt ζ + ε_err) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · -- Case 1: `ρ_* < c` (`ferroFrac d c = 1`, `Δ_gt = fermiL1 d * m_c^(1+d/2) - a_ex > 0`)
      have hgt : rhoStarConst d < c := lt_of_not_ge hcle
      have hff1 : ferroFrac d c = 1 := by
        unfold ferroFrac; exact min_eq_left ((one_le_div hrho_pos).mpr hgt.le)
      have hΔ_eq : fermiL1 d * m_c ^ (1 + d.toReal / 2) - a_ex = Δ_gt := by
        dsimp only [Δ_gt]; rw [ite_eq_right hcle]
      rw [hff1, hΔ_eq] at hmaster
      have hterm_p_nn : 0 ≤ (1 + ζ) * Δ_gt * (1 - p_n) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hΔ_pos.le) (by linarith [hpn_le1])) hN_J_pos.le
      refine ⟨?_, ?_⟩
      · rw [← hJ_eq_R n]
        calc X_all ≤ C_X * (ζ + ε_e) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by linarith [hmaster, hterm_p_nn]
          _ ≤ C_X * (ζ + ε_err) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hεe_le]) (by positivity)) hN_J_pos.le
          _ = C_X * (ζ + ε_err) * (torusSites d (L n) : ℝ) * exchangeJ (U n) := by ring
      · rw [hff1, abs_of_nonpos (by linarith [hpn_le1] : p_n - 1 ≤ 0), neg_sub]
        have h1 : Δ_gt * (1 - p_n) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) ≤
            C_X * (ζ + ε_e) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
          have hge1 : Δ_gt * (1 - p_n) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) ≤
              (1 + ζ) * Δ_gt * (1 - p_n) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
            have hnn : 0 ≤ Δ_gt * (1 - p_n) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) :=
              mul_nonneg (mul_nonneg hΔ_pos.le (by linarith [hpn_le1])) hN_J_pos.le
            nlinarith [hζ]
          linarith [hmaster, hX_nn, hge1]
        have h2 : Δ_gt * (1 - p_n) ≤ C_X * (ζ + ε_e) := le_of_mul_le_mul_right h1 hN_J_pos
        have h3 : 1 - p_n ≤ (C_X / Δ_gt) * (ζ + ε_e) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hΔ_pos]; linarith
        calc 1 - p_n ≤ (C_X / Δ_gt) * (ζ + ε_e) := h3
          _ ≤ C_p * (ζ + Real.sqrt ζ + ε_err) :=
              mul_le_mul (le_max_left _ _) (by linarith [Real.sqrt_nonneg ζ, hεe_le]) (by positivity) (by positivity)
  -- Return the final ensemble tuple!
  exact ⟨K_ens, Φ_f, Ω_f, s₀, l, v, nW, M, c', m, z,
    fun k => ⟨(hcre_spec k).1, (hcre_spec k).2.1, (hcre_spec k).2.2.1, (hcre_spec k).2.2.2.1,
      (hcre_spec k).2.2.2.2.1, (hcre_spec k).2.2.2.2.2.1⟩,
    hsupp_f, hnsq_flat, hhole_flat, hbox_flat, hevA_flat, hprob_flat,
    fun k => ⟨(hcre_spec k).2.2.2.2.2.2.1, (hcre_spec k).2.2.2.2.2.2.2.1, (hcre_spec k).2.2.2.2.2.2.2.2.1,
      (hcre_spec k).2.2.2.2.2.2.2.2.2.1, (hcre_spec k).2.2.2.2.2.2.2.2.2.2.1, (hcre_spec k).2.2.2.2.2.2.2.2.2.2.2.1,
      (hcre_spec k).2.2.2.2.2.2.2.2.2.2.2.2.1, (hcre_spec k).2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    hHout_all, hX_and_p.1, hX_and_p.2⟩

/-- **Theorem 1.2 (`0 < c < ∞`, proved).** -/
theorem theorem_1_2_proved (d : Dim) (c : ℝ) (hc : 0 < c)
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
    (μ_dpp : ProbabilityMeasure (PointConfig d.toNat ℓ))
    (hμ_dpp : IsDeterminantalProcess d (fermiEnergy d c) ℓ μ_dpp)
    (hp0 : 0 ≤ ferroFrac d c) (hp1 : ferroFrac d c ≤ 1)
    (hpos : ∀ n, (ρ n).IsPositive) (htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
    (hRpos : ∀ n, 0 < polaronR d (U n)) :
    Tendsto (fun n => holeProcessLaw d (L n) (polaronR d (U n)) ℓ (hRpos n) (ρ n) (hpos n) (htr n))
      atTop (𝓝 (mixEmpty (ferroFrac d c) hp0 hp1 μ_dpp)) ∧
    ferroFrac d c ≤ Filter.liminf (fun n => avgBoxSpinNorm d (L n) (polaronR d (U n)) ℓ (ρ n)) atTop ∧
    Tendsto (fun n => avgEventASpinNorm d (L n) (polaronR d (U n)) ℓ (ρ n) -
      avgEventAProb d (L n) (polaronR d (U n)) ℓ (ρ n)) atTop (𝓝 0) := by
  rcases hstate with hhub | htJ
  · -- Reduce `IsHubbardGround` to `IsNearTJGround` via `Hubbard.hubbard_to_tJ_transfer` + `transfer_theorem_1_2_conclusions`!
    have hd_pos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
    have hU_top : Tendsto U atTop atTop := by
      have h1 := tendsto_const_nhds.pos_mul_atTop (by norm_num : (0 : ℝ) < 4)
        ((tendsto_rpow_atTop (by positivity : 0 < d.toReal + 2)).comp hR)
      refine h1.congr fun n => ?_
      dsimp only [Function.comp_apply]
      have hUp := hU n
      have h2 := exchangeJ_mul_polaronR d hUp
      unfold exchangeJ at h2; field_simp [hUp.ne'] at h2; linarith
    obtain ⟨U₀, C, hU₀, hC, htrans⟩ := Hubbard.hubbard_to_tJ_transfer d
    obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp hU_top U₀
    let Ls : ℕ → ℕ := fun n => L (n + N₀)
    haveI : ∀ n, NeZero (Ls n) := fun n => inferInstanceAs (NeZero (L (n + N₀)))
    let Us : ℕ → ℝ := fun n => U (n + N₀)
    let hs : ℕ → ℕ := fun n => h (n + N₀)
    have htr_ex : ∀ n, ∃ (ρ' : Module.End ℂ (Fock (Site d.toNat (Ls n) × Fin 2)))
        (hρ' : IsNearTJGround d (Ls n) (Us n) (hs n) (C * ((torusSites d (Ls n) : ℝ) / (Us n) ^ 2 + (hs n : ℝ) / Us n)) ρ'),
        let Wcard := ((windowBox d (Ls n) (polaronR d (Us n)) ℓ 0).card : ℝ)
        let err := C * Wcard * (1 / Us n + 1 / (Us n) ^ 3 + holeDensity d (Ls n) (hs n) / (Us n) ^ 2)
        |avgBoxSpinNorm d (Ls n) (polaronR d (Us n)) ℓ (ρ (n + N₀)) - avgBoxSpinNorm d (Ls n) (polaronR d (Us n)) ℓ ρ'| ≤ err ∧
        |avgEventASpinNorm d (Ls n) (polaronR d (Us n)) ℓ (ρ (n + N₀)) - avgEventASpinNorm d (Ls n) (polaronR d (Us n)) ℓ ρ'| ≤ err ∧
        |avgEventAProb d (Ls n) (polaronR d (Us n)) ℓ (ρ (n + N₀)) - avgEventAProb d (Ls n) (polaronR d (Us n)) ℓ ρ'| ≤ err ∧
        ∀ (F : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ),
          |∫ ξ, F ξ ∂(holeProcessLaw d (Ls n) (polaronR d (Us n)) ℓ (hRpos (n + N₀)) (ρ (n + N₀)) (hpos (n + N₀)) (htr (n + N₀)) : Measure _) -
            ∫ ξ, F ξ ∂(holeProcessLaw d (Ls n) (polaronR d (Us n)) ℓ (hRpos (n + N₀)) ρ' hρ'.1 hρ'.2.1 : Measure _)| ≤
          ‖F‖ * err := fun n => by
      obtain ⟨ρ', hρ', _, hW⟩ := htrans (Ls n) (Us n) (hs n) (ρ (n + N₀)) (hL (n + N₀))
        (hN₀ (n + N₀) (Nat.le_add_left N₀ n)) (hh (n + N₀)).1 (hh (n + N₀)).2 (hhub (n + N₀))
      exact ⟨ρ', hρ', hW (polaronR d (Us n)) ℓ (hRpos (n + N₀)) hℓ⟩
    choose ρ' hρ' hclose using htr_ex
    have hR_s : Tendsto (fun n => polaronR d (Us n)) atTop atTop := hR.comp (tendsto_add_atTop_nat N₀)
    have hLR_s : Tendsto (fun n => (Ls n : ℝ) / polaronR d (Us n)) atTop atTop := hLR.comp (tendsto_add_atTop_nat N₀)
    have hc_s : Tendsto (fun n => holeDensity d (Ls n) (hs n) * polaronR d (Us n) ^ d.toReal) atTop (𝓝 c) :=
      hc_lim.comp (tendsto_add_atTop_nat N₀)
    have hU_s : Tendsto Us atTop atTop := hU_top.comp (tendsto_add_atTop_nat N₀)
    have hδ_s : Tendsto (fun n => holeDensity d (Ls n) (hs n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (holeDensity d (Ls n) (hs n) * polaronR d (Us n) ^ d.toReal) * (polaronR d (Us n) ^ d.toReal)⁻¹) atTop (𝓝 (c * 0)) :=
        hc_s.mul (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hd_pos).comp hR_s))
      rw [mul_zero] at h1
      refine h1.congr fun n => ?_
      have hRp : polaronR d (Us n) ^ d.toReal ≠ 0 := (Real.rpow_pos_of_pos (hRpos (n + N₀)) _).ne'
      field_simp [hRp]
    have hη_s : Tendsto (fun n => C * ((torusSites d (Ls n) : ℝ) / (Us n) ^ 2 + (hs n : ℝ) / Us n) /
        ((torusSites d (Ls n) : ℝ) * exchangeJ (Us n))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n => (C / 4) * ((Us n)⁻¹ + holeDensity d (Ls n) (hs n))) atTop (𝓝 0) := by
        simpa using ((tendsto_inv_atTop_zero.comp hU_s).add hδ_s).const_mul (C / 4)
      refine h0.congr fun n => ?_
      have hUp : Us n ≠ 0 := (hU (n + N₀)).ne'
      have hNp : (torusSites d (Ls n) : ℝ) ≠ 0 := by
        unfold torusSites; exact_mod_cast (pow_pos (NeZero.pos (Ls n)) d.toNat).ne'
      unfold exchangeJ holeDensity; field_simp [hUp, hNp]
    have herr_lim : Tendsto (fun n => C * ((windowBox d (Ls n) (polaronR d (Us n)) ℓ 0).card : ℝ) *
        (1 / Us n + 1 / (Us n) ^ 3 + holeDensity d (Ls n) (hs n) / (Us n) ^ 2)) atTop (𝓝 0) := by
      have hW_s := windowBox_card_ratio_tendsto d ℓ hℓ Ls (fun n => polaronR d (Us n)) hR_s hLR_s
      have hR2_zero : Tendsto (fun n => ((polaronR d (Us n)) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hR_s)
      have hU_inv : Tendsto (fun n => (Us n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hU_s
      refine squeeze_zero_norm' (a := fun n => C * (2 * ℓ ^ d.toNat) * (1 / 4 : ℝ) *
          (((polaronR d (Us n)) ^ 2)⁻¹ * (1 + (Us n)⁻¹ ^ 2 + holeDensity d (Ls n) (hs n) * (Us n)⁻¹))) ?_ ?_
      · filter_upwards [(tendsto_order.1 hW_s).2 2 (by norm_num)] with n hWn
        have hUp : 0 < Us n := hU (n + N₀)
        have hRp : 0 < polaronR d (Us n) := hRpos (n + N₀)
        have hδ_nn : 0 ≤ holeDensity d (Ls n) (hs n) := by unfold holeDensity; positivity
        set S_err : ℝ := 1 / Us n + 1 / (Us n) ^ 3 + holeDensity d (Ls n) (hs n) / (Us n) ^ 2
        have hS_nn : 0 ≤ S_err := by dsimp only [S_err]; positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) hS_nn)]
        have hWle : ((windowBox d (Ls n) (polaronR d (Us n)) ℓ 0).card : ℝ) ≤ 2 * ℓ ^ d.toNat * (polaronR d (Us n)) ^ d.toNat := by
          have h1 := (div_lt_iff₀ (pow_pos (mul_pos hℓ hRp) d.toNat)).mp hWn
          rw [mul_pow] at h1; linarith
        have hUeq : Us n = 4 * (polaronR d (Us n)) ^ d.toNat * (polaronR d (Us n)) ^ 2 := by
          have h1 : Us n = 4 * (polaronR d (Us n)) ^ (d.toReal + 2) := by
            have h2 := exchangeJ_mul_polaronR d hUp
            unfold exchangeJ at h2; field_simp [hUp.ne'] at h2; linarith
          have hd_eq : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
          calc Us n = 4 * (polaronR d (Us n)) ^ (d.toReal + 2) := h1
            _ = 4 * ((polaronR d (Us n)) ^ d.toReal * (polaronR d (Us n)) ^ (2 : ℝ)) := by rw [Real.rpow_add hRp]
            _ = 4 * (polaronR d (Us n)) ^ d.toNat * (polaronR d (Us n)) ^ 2 := by
                rw [← hd_eq, Real.rpow_natCast, Real.rpow_two]; ring
        have hcalc : (polaronR d (Us n)) ^ d.toNat * S_err =
            (1 / 4 : ℝ) * (((polaronR d (Us n)) ^ 2)⁻¹ * (1 + (Us n)⁻¹ ^ 2 + holeDensity d (Ls n) (hs n) * (Us n)⁻¹)) := by
          have h1 : (polaronR d (Us n)) ^ d.toNat / Us n = (1 / 4 : ℝ) * ((polaronR d (Us n)) ^ 2)⁻¹ :=
            calc (polaronR d (Us n)) ^ d.toNat / Us n
                = (polaronR d (Us n)) ^ d.toNat / (4 * (polaronR d (Us n)) ^ d.toNat * (polaronR d (Us n)) ^ 2) :=
                  congrArg ((polaronR d (Us n)) ^ d.toNat / ·) hUeq
              _ = (1 / 4 : ℝ) * ((polaronR d (Us n)) ^ 2)⁻¹ := by
                  field_simp [(pow_pos hRp d.toNat).ne', (pow_pos hRp 2).ne']
          have h2 : (polaronR d (Us n)) ^ d.toNat * S_err =
              ((polaronR d (Us n)) ^ d.toNat / Us n) * (1 + (Us n)⁻¹ ^ 2 + holeDensity d (Ls n) (hs n) * (Us n)⁻¹) := by
            dsimp only [S_err]; field_simp [hUp.ne']
          rw [h2, h1]; ring
        calc C * ((windowBox d (Ls n) (polaronR d (Us n)) ℓ 0).card : ℝ) * S_err
            ≤ C * (2 * ℓ ^ d.toNat * (polaronR d (Us n)) ^ d.toNat) * S_err := by gcongr
          _ = C * (2 * ℓ ^ d.toNat) * ((polaronR d (Us n)) ^ d.toNat * S_err) := by ring
          _ = _ := by rw [hcalc]; ring
      · have h0 := (hR2_zero.mul ((((tendsto_const_nhds (x := (1 : ℝ))).add (hU_inv.pow 2))).add (hδ_s.mul hU_inv))).const_mul (C * (2 * ℓ ^ d.toNat) * (1 / 4 : ℝ))
        simpa using h0
    have htJ_res := theorem_1_2_nearTJ d c hc Ls (fun n => hL (n + N₀)) Us (fun n => hU (n + N₀)) hs
      (fun n => hh (n + N₀)) ρ' _ hη_s hρ' hR_s hLR_s hc_s ℓ hℓ μ_dpp hμ_dpp hp0 hp1
      (fun n => (hρ' n).1) (fun n => (hρ' n).2.1) (fun n => hRpos (n + N₀))
    exact transfer_theorem_1_2_conclusions d ℓ (ferroFrac d c) N₀ L (fun n => polaronR d (U n)) hRpos ρ hpos htr
      ρ' (fun n => (hρ' n).1) (fun n => (hρ' n).2.1) _ herr_lim hℓ hclose
      (mixEmpty (ferroFrac d c) hp0 hp1 μ_dpp) htJ_res.1 htJ_res.2.1 htJ_res.2.2
  · exact theorem_1_2_nearTJ d c hc L hL U hU h hh ρ η hη htJ hR hLR hc_lim ℓ hℓ μ_dpp hμ_dpp hp0 hp1 hpos htr hRpos

end Theorem12Finite


theorem theorem_1_1_finiteU_proved (d : Dim)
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
        |(1 / 4 : ℝ) - avgSpinDot (ρ n) y| ≤ ε := by
  have hd_pos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hrho_pos : 0 < rhoStarConst d := rhoStarConst_pos' d
  have hc_ge : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop,
      c₀ ≤ holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal := by
    rcases hc_lim with ⟨c, hcge, hclim⟩ | hctop
    · refine ⟨rhoStarConst d / 2, by positivity, ?_⟩
      exact ((tendsto_order.1 hclim).1 (rhoStarConst d / 2) (by linarith)).mono fun n hn => hn.le
    · exact ⟨1, one_pos, hctop.eventually (eventually_ge_atTop 1)⟩
  obtain ⟨hR, hUtop⟩ := polaronR_tendsto_of_delta_zero d L U hU h hh hδ hc_ge
  obtain ⟨U₀, C, hU₀, hC, htrans⟩ := Hubbard.hubbard_to_tJ_transfer d
  obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp hUtop U₀
  -- Shift indices by `N₀` so `U₀ ≤ U (n + N₀)` for all `n`
  let Ls : ℕ → ℕ := fun n => L (n + N₀)
  letI : ∀ n, NeZero (Ls n) := fun n => inferInstanceAs (NeZero (L (n + N₀)))
  let Us : ℕ → ℝ := fun n => U (n + N₀)
  let hs : ℕ → ℕ := fun n => h (n + N₀)
  let ρs : ∀ n, Module.End ℂ (Fock (Site d.toNat (Ls n) × Fin 2)) := fun n => ρ (n + N₀)
  have htrans_n : ∀ n, ∃ (ρ' : Module.End ℂ (Fock (Site d.toNat (Ls n) × Fin 2)))
      (hρ' : IsNearTJGround d (Ls n) (Us n) (hs n)
        (C * ((torusSites d (Ls n) : ℝ) / (Us n) ^ 2 + (hs n : ℝ) / Us n)) ρ'),
      ∀ y : Site d.toNat (Ls n), |avgSpinDot (ρs n) y - avgSpinDot ρ' y| ≤ C / Us n := by
    intro n
    obtain ⟨ρ', hρ', hspin, -⟩ := htrans (Ls n) (Us n) (hs n) (ρs n) (hL (n + N₀))
      (hN₀ (n + N₀) (Nat.le_add_left N₀ n)) (hh (n + N₀)).1 (hh (n + N₀)).2 (hground (n + N₀))
    exact ⟨ρ', hρ', hspin⟩
  choose ρ' hρ' hspin using htrans_n
  have hshift : Tendsto (fun n : ℕ => n + N₀) atTop atTop :=
    Filter.tendsto_add_atTop_nat N₀
  have hδs : Tendsto (fun n => holeDensity d (Ls n) (hs n)) atTop (𝓝 0) := hδ.comp hshift
  have hLδs : Tendsto (fun n => (Ls n : ℝ) * (holeDensity d (Ls n) (hs n)) ^ ((1 : ℝ) / d.toReal))
      atTop atTop := hLδ.comp hshift
  have hRs : Tendsto (fun n => polaronR d (Us n)) atTop atTop := hR.comp hshift
  have hUs_top : Tendsto Us atTop atTop := hUtop.comp hshift
  have hδs_pos : ∀ n, 0 < holeDensity d (Ls n) (hs n) := fun n => by
    unfold holeDensity torusSites
    exact div_pos (Nat.cast_pos.mpr (hh (n + N₀)).1)
      (by exact_mod_cast pow_pos (NeZero.pos (Ls n)) d.toNat)
  have hR'pos : ∀ n, 0 < (holeDensity d (Ls n) (hs n)) ^ (-(1 : ℝ) / d.toReal) := fun n =>
    Real.rpow_pos_of_pos (hδs_pos n) _
  -- Establish `(1 : ℝ) ≤ liminf avgBoxSpinNorm ... (6 * ℓ) ρ'` in both branches of `hc_lim`
  have hbox : (1 : ℝ) ≤ Filter.liminf (fun n =>
      avgBoxSpinNorm d (Ls n) ((holeDensity d (Ls n) (hs n)) ^ (-(1 : ℝ) / d.toReal)) (6 * ℓ) (ρ' n)) atTop := by
    rcases hc_lim with ⟨c, hcge, hclim⟩ | hctop
    · have hc_pos : 0 < c := lt_of_lt_of_le hrho_pos hcge
      have hclims : Tendsto (fun n => holeDensity d (Ls n) (hs n) * polaronR d (Us n) ^ d.toReal)
          atTop (𝓝 c) := hclim.comp hshift
      have hLRs : Tendsto (fun n => (Ls n : ℝ) / polaronR d (Us n)) atTop atTop := by
        have h1 : Tendsto (fun n => ((Ls n : ℝ) * (holeDensity d (Ls n) (hs n)) ^ ((1 : ℝ) / d.toReal)) *
            ((holeDensity d (Ls n) (hs n) * polaronR d (Us n) ^ d.toReal) ^ ((1 : ℝ) / d.toReal))⁻¹)
            atTop atTop :=
          Filter.Tendsto.atTop_mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos hc_pos _)) hLδs
            ((hclims.rpow_const (Or.inl hc_pos.ne')).inv₀ (Real.rpow_pos_of_pos hc_pos _).ne')
        refine h1.congr fun n => ?_
        have hRp : 0 < polaronR d (Us n) := by unfold polaronR exchangeJ; have := hU (n + N₀); positivity
        rw [Real.mul_rpow (hδs_pos n).le (Real.rpow_nonneg hRp.le _),
          ← Real.rpow_mul hRp.le, mul_one_div_cancel hd_pos.ne', Real.rpow_one]
        have hdp := (Real.rpow_pos_of_pos (hδs_pos n) ((1 : ℝ) / d.toReal)).ne'
        field_simp [hdp, hRp.ne']
      have hferro1 : ferroFrac d c = 1 := min_eq_left ((one_le_div hrho_pos).mpr hcge)
      have hηs : Tendsto (fun n =>
          (C * ((torusSites d (Ls n) : ℝ) / (Us n) ^ 2 + (hs n : ℝ) / Us n)) /
            ((torusSites d (Ls n) : ℝ) * exchangeJ (Us n))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => C * (1 / (4 * Us n) + holeDensity d (Ls n) (hs n) / 4)) atTop (𝓝 0) := by
          have ha : Tendsto (fun n => 1 / (4 * Us n)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              ((tendsto_const_nhds (x := (4 : ℝ))).pos_mul_atTop (by norm_num) hUs_top)
          have hb : Tendsto (fun n => holeDensity d (Ls n) (hs n) / 4) atTop (𝓝 0) := by
            simpa using hδs.div_const (4 : ℝ)
          simpa using (tendsto_const_nhds (x := C)).mul (ha.add hb)
        refine h1.congr fun n => ?_
        unfold exchangeJ holeDensity
        have hNp : (0 : ℝ) < (torusSites d (Ls n) : ℝ) := by
          unfold torusSites; exact_mod_cast pow_pos (NeZero.pos (Ls n)) d.toNat
        have hUp : Us n ≠ 0 := (hU (n + N₀)).ne'
        field_simp [hNp.ne', hUp]
      have h12_all : ∀ ℓ₁ : ℝ, 0 < ℓ₁ →
          (1 : ℝ) ≤ Filter.liminf (fun n => avgBoxSpinNorm d (Ls n) (polaronR d (Us n)) ℓ₁ (ρ' n)) atTop := by
        intro ℓ₁ hℓ₁
        have hm_pos : 0 < fermiEnergy d c := by
          have ha := exchangeDensity_pos' d
          unfold fermiEnergy
          split_ifs
          · unfold kappaConst fermiL1 unitBallVol
            cases d <;> (norm_num [Dim.toNat, Dim.toReal] at ha ⊢; positivity)
          · unfold unitBallVol
            cases d <;> positivity
        obtain ⟨μ_dpp, hμ_dpp⟩ := Holes.dpp_exists d (fermiEnergy d c) ℓ₁ hm_pos hℓ₁
        have hRpos' : ∀ n, 0 < polaronR d (Us n) := fun n => by
          unfold polaronR exchangeJ; have := hU (n + N₀); positivity
        have hth := theorem_1_2_proved d c hc_pos Ls (fun n => hL (n + N₀)) Us (fun n => hU (n + N₀))
          hs (fun n => hh (n + N₀)) ρ'
          (fun n => C * ((torusSites d (Ls n) : ℝ) / (Us n) ^ 2 + (hs n : ℝ) / Us n))
          hηs (Or.inr hρ') hRs hLRs hclims ℓ₁ hℓ₁ μ_dpp hμ_dpp
          (by rw [hferro1]; norm_num) (by rw [hferro1])
          (fun n => (hρ' n).1) (fun n => (hρ' n).2.1) hRpos'
        simpa [hferro1] using hth.2.1
      exact liminf_avgBoxSpinNorm_change_scale d c ℓ hc_pos hℓ Ls Us (fun n => hU (n + N₀))
        hs (fun n => hh (n + N₀)) ρ' (fun n => (hρ' n).1) (fun n => (hρ' n).2.1)
        hRs hLRs hclims h12_all
    · have hctops : Tendsto (fun n => holeDensity d (Ls n) (hs n) * polaronR d (Us n) ^ d.toReal)
          atTop atTop := hctop.comp hshift
      have hηs : Tendsto (fun n =>
          (C * ((torusSites d (Ls n) : ℝ) / (Us n) ^ 2 + (hs n : ℝ) / Us n)) /
            ((holeDensity d (Ls n) (hs n)) ^ (1 + 2 / d.toReal) * (torusSites d (Ls n) : ℝ))) atTop (𝓝 0) := by
        -- `U n * δ^(2/d) = 4 * (δ R^d)^(2/d) * R^d → ∞` and `U n * δ = 4 * (δ R^d) * R^2 → ∞`
        have hUδ2 : Tendsto (fun n => Us n * (holeDensity d (Ls n) (hs n)) ^ (2 / d.toReal)) atTop atTop := by
          have h1 : Tendsto (fun n => 4 * (holeDensity d (Ls n) (hs n) * polaronR d (Us n) ^ d.toReal) ^ (2 / d.toReal) *
              polaronR d (Us n) ^ d.toReal) atTop atTop := by
            have ha : Tendsto (fun n => (holeDensity d (Ls n) (hs n) * polaronR d (Us n) ^ d.toReal) ^ (2 / d.toReal))
                atTop atTop :=
              (tendsto_rpow_atTop (by positivity : 0 < 2 / d.toReal)).comp hctops
            have hb : Tendsto (fun n => polaronR d (Us n) ^ d.toReal) atTop atTop :=
              (tendsto_rpow_atTop hd_pos).comp hRs
            exact (tendsto_const_nhds.pos_mul_atTop (by norm_num) ha).atTop_mul_atTop₀ hb
          refine h1.congr fun n => ?_
          have hRp : 0 < polaronR d (Us n) := by unfold polaronR exchangeJ; have := hU (n + N₀); positivity
          have hUeq : Us n = 4 * polaronR d (Us n) ^ (d.toReal + 2) := by
            have hJ := exchangeJ_mul_polaronR d (hU (n + N₀))
            unfold exchangeJ at hJ
            have hUne := (hU (n + N₀)).ne'
            field_simp [hUne] at hJ; linarith
          conv_rhs => rw [hUeq]
          rw [Real.mul_rpow (hδs_pos n).le (Real.rpow_nonneg hRp.le _),
            ← Real.rpow_mul hRp.le, mul_div_cancel₀ _ hd_pos.ne']
          have hadd : polaronR d (Us n) ^ (d.toReal + 2) =
              polaronR d (Us n) ^ d.toReal * polaronR d (Us n) ^ (2 : ℝ) := Real.rpow_add hRp _ _
          rw [hadd]; ring
        have hUδ : Tendsto (fun n => Us n * holeDensity d (Ls n) (hs n)) atTop atTop := by
          have h1 : Tendsto (fun n => 4 * (holeDensity d (Ls n) (hs n) * polaronR d (Us n) ^ d.toReal) *
              polaronR d (Us n) ^ (2 : ℝ)) atTop atTop :=
            (tendsto_const_nhds.pos_mul_atTop (by norm_num) hctops).atTop_mul_atTop₀
              ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp hRs)
          refine h1.congr fun n => ?_
          have hRp : 0 < polaronR d (Us n) := by unfold polaronR exchangeJ; have := hU (n + N₀); positivity
          have hUeq : Us n = 4 * polaronR d (Us n) ^ (d.toReal + 2) := by
            have hJ := exchangeJ_mul_polaronR d (hU (n + N₀))
            unfold exchangeJ at hJ
            have hUne := (hU (n + N₀)).ne'
            field_simp [hUne] at hJ; linarith
          conv_rhs => rw [hUeq]
          rw [Real.rpow_add hRp]; ring
        have hinv1 : Tendsto (fun n => (Us n * (holeDensity d (Ls n) (hs n)) ^ (2 / d.toReal))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hUδ2
        have hinv2 : Tendsto (fun n => (Us n * holeDensity d (Ls n) (hs n))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hUδ
        have hsum : Tendsto (fun n => C * ((Us n * (holeDensity d (Ls n) (hs n)) ^ (2 / d.toReal))⁻¹ *
            (Us n * holeDensity d (Ls n) (hs n))⁻¹ + (Us n * (holeDensity d (Ls n) (hs n)) ^ (2 / d.toReal))⁻¹))
            atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul ((hinv1.mul hinv2).add hinv1)
        refine hsum.congr fun n => ?_
        have hNp : (0 : ℝ) < (torusSites d (Ls n) : ℝ) := by
          unfold torusSites; exact_mod_cast pow_pos (NeZero.pos (Ls n)) d.toNat
        have hUp := (hU (n + N₀)).ne'
        have hdp := (hδs_pos n).ne'
        have hpow : (holeDensity d (Ls n) (hs n)) ^ (1 + 2 / d.toReal) =
            holeDensity d (Ls n) (hs n) * (holeDensity d (Ls n) (hs n)) ^ (2 / d.toReal) := by
          rw [Real.rpow_add (hδs_pos n), Real.rpow_one]
        have hpow2ne : (holeDensity d (Ls n) (hs n)) ^ (2 / d.toReal) ≠ 0 :=
          (Real.rpow_pos_of_pos (hδs_pos n) _).ne'
        have hh_eq : (hs n : ℝ) = holeDensity d (Ls n) (hs n) * (torusSites d (Ls n) : ℝ) := by
          unfold holeDensity; field_simp [hNp.ne']
        rw [hpow, hh_eq]
        field_simp [hNp.ne', hUp, hdp, hpow2ne]
      have hm_pos : 0 < fermiEnergyInf d := by
        unfold fermiEnergyInf unitBallVol; cases d <;> positivity
      obtain ⟨μ_dpp, hμ_dpp⟩ := Holes.dpp_exists d (fermiEnergyInf d) (6 * ℓ) hm_pos (by positivity)
      have hth := theorem_1_2_inf_proved d Ls (fun n => hL (n + N₀)) hs (fun n => hh (n + N₀)) ρ'
        (Or.inr ⟨Us, fun n => C * ((torusSites d (Ls n) : ℝ) / (Us n) ^ 2 + (hs n : ℝ) / Us n),
          fun n => hU (n + N₀), hctops, hηs, Or.inr hρ'⟩)
        hδs hLδs (6 * ℓ) (by positivity) μ_dpp hμ_dpp
        (fun n => (hρ' n).1) (fun n => (hρ' n).2.1) hR'pos
      exact hth.2.1
  -- Apply `Sec45.uniform_ferro_of_boxSpin` to `ρ'` and combine with `|avgSpinDot ρ - avgSpinDot ρ'| ≤ C / U`
  intro ε hε
  have huf := Sec45.uniform_ferro_of_boxSpin d ℓ hℓ Ls (fun n => hL (n + N₀)) hs (fun n => hh (n + N₀))
    ρ' (fun n => (hρ' n).1) (fun n => (hρ' n).2.1) (fun n => (hρ' n).2.2.1)
    hδs hLδs hbox (ε / 2) (by positivity)
  have hCU : ∀ᶠ n in atTop, C / Us n ≤ ε / 2 := by
    have h0 : Tendsto (fun n => C / Us n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hUs_top
    exact ((tendsto_order.1 h0).2 (ε / 2) (by positivity)).mono fun n hn => hn.le
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (huf.and hCU)
  rw [Filter.eventually_atTop]
  refine ⟨K + N₀, fun n hn y hy0 hyle => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + N₀ := ⟨n - N₀, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm' := hK m (by omega)
  have h1 := hm'.1 y hy0 hyle
  have h2 := (hspin m y).trans hm'.2
  have htri : |(1 / 4 : ℝ) - avgSpinDot (ρ (m + N₀)) y| ≤
      |(1 / 4 : ℝ) - avgSpinDot (ρ' m) y| + |avgSpinDot (ρs m) y - avgSpinDot (ρ' m) y| := by
    have heq : (1 / 4 : ℝ) - avgSpinDot (ρ (m + N₀)) y =
        ((1 / 4 : ℝ) - avgSpinDot (ρ' m) y) - (avgSpinDot (ρs m) y - avgSpinDot (ρ' m) y) := by
      dsimp only [ρs]; ring
    rw [heq]
    exact abs_sub _ _
  linarith

private lemma rhoStarConst_pos (d : Dim) : 0 < rhoStarConst d := rhoStarConst_pos' d

private lemma rpow_polaronR_pow_d (d : Dim) {U : ℝ} (hU : 0 < U) :
    polaronR d U ^ d.toReal = (U / 4) ^ (d.toReal / (d.toReal + 2)) := by
  unfold polaronR exchangeJ
  have h1 : (4 / U) ^ (-(1 : ℝ) / (d.toReal + 2)) = (U / 4) ^ ((1 : ℝ) / (d.toReal + 2)) := by
    rw [show -(1 : ℝ) / (d.toReal + 2) = -((1 : ℝ) / (d.toReal + 2)) by ring,
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  rw [h1, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private lemma unbounded_subseq (c : ℕ → ℝ) (hunb : ∀ M : ℝ, ∃ n : ℕ, M < c n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (c ∘ φ) atTop atTop := by
  have hstep : ∀ (k : ℕ) (m : ℕ), ∃ n : ℕ, m < n ∧ (k : ℝ) < c n := by
    intro k m
    let B : ℝ := max (k : ℝ) ((Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ c)
    obtain ⟨n, hn⟩ := hunb B
    refine ⟨n, ?_, lt_of_le_of_lt (le_max_left _ _) hn⟩
    by_contra hle
    push_neg at hle
    have hmem : n ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    have hle' : c n ≤ B := (Finset.le_sup' c hmem).trans (le_max_right _ _)
    linarith
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hunb 0))
    (fun k prev => Classical.choose (hstep (k + 1) prev))
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    (Classical.choose_spec (hstep (k + 1) (φ k))).1
  have htend : Tendsto (c ∘ φ) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨K, hK⟩ := exists_nat_gt b
    refine ⟨K + 1, fun k hk => ?_⟩
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hgt : ((k' + 1 : ℕ) : ℝ) < c (φ (k' + 1)) :=
      (Classical.choose_spec (hstep (k' + 1) (φ k'))).2
    have hK' : (K : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ k' + 1)
    change b ≤ c (φ (k' + 1))
    linarith
  exact ⟨φ, hmono, htend⟩

/-- **Remark after Theorem 1.1 (thermodynamic limit first, proved via diagonal sequence + `theorem_1_1_finiteU_proved`).** -/
theorem theorem_1_1_iterated_proved (d : Dim) (ℓ ζ : ℝ) (hℓ : 0 < ℓ) (hζ : 0 < ζ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ U : ℝ, 0 < δ → δ ≤ δ₀ →
      4 * (1 + ζ) * (rhoStarConst d / δ) ^ ((d.toReal + 2) / d.toReal) ≤ U →
      ∃ (r : ℝ) (L₀ : ℕ), 0 < r ∧ ∀ (L : ℕ) [NeZero L] (h : ℕ)
        (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
        IsEvenTorusSize L → L₀ ≤ L → h ≤ torusSites d L →
        |holeDensity d L h - δ| ≤ r * δ →
        IsHubbardGround d L U h ρ →
        ∀ y : Site d.toNat L, 0 < torusDist y →
          torusDist y ≤ ℓ * δ ^ (-(1 : ℝ) / d.toReal) →
          (1 / 4 : ℝ) - ζ ≤ avgSpinDot ρ y := by
  have hd_pos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hrho_pos : 0 < rhoStarConst d := rhoStarConst_pos d
  by_contra hnot
  push_neg at hnot
  have hpow_gt : 1 < (1 + ζ) ^ (d.toReal / (d.toReal + 2)) :=
    Real.one_lt_rpow (by linarith) (by positivity)
  have hpow_pos : 0 < (1 + ζ) ^ (d.toReal / (d.toReal + 2)) := by positivity
  let r0 : ℝ := min (1 / 4) ((1 - ((1 + ζ) ^ (d.toReal / (d.toReal + 2)))⁻¹) / 2)
  have hr0_pos : 0 < r0 := by
    refine lt_min (by norm_num) ?_
    have hinv : ((1 + ζ) ^ (d.toReal / (d.toReal + 2)))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow_gt
    linarith
  have hr0_14 : r0 ≤ 1 / 4 := min_le_left _ _
  have hr0_ge : 1 ≤ (1 - r0) * (1 + ζ) ^ (d.toReal / (d.toReal + 2)) := by
    have hinv : ((1 + ζ) ^ (d.toReal / (d.toReal + 2)))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow_gt
    have hr0_le : r0 ≤ (1 - ((1 + ζ) ^ (d.toReal / (d.toReal + 2)))⁻¹) / 2 := min_le_right _ _
    have h3 : ((1 + ζ) ^ (d.toReal / (d.toReal + 2)))⁻¹ ≤ 1 - r0 := by linarith
    calc (1 : ℝ) = ((1 + ζ) ^ (d.toReal / (d.toReal + 2)))⁻¹ * (1 + ζ) ^ (d.toReal / (d.toReal + 2)) :=
          (inv_mul_cancel₀ hpow_pos.ne').symm
      _ ≤ (1 - r0) * (1 + ζ) ^ (d.toReal / (d.toReal + 2)) :=
          mul_le_mul_of_nonneg_right h3 hpow_pos.le
  -- Extract diagonal counterexample sequence with `r = r0`
  have hdiag : ∀ n : ℕ, ∃ (δ U : ℝ) (L h : ℕ) (_ : NeZero L)
      (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) (y : Site d.toNat L),
      0 < δ ∧ δ ≤ 1 / ((n : ℝ) + 1) ∧
      4 * (1 + ζ) * (rhoStarConst d / δ) ^ ((d.toReal + 2) / d.toReal) ≤ U ∧
      IsEvenTorusSize L ∧
      max 4 (Nat.ceil (((n : ℝ) + 1) * δ ^ (-(1 : ℝ) / d.toReal))) ≤ L ∧
      h ≤ torusSites d L ∧
      |holeDensity d L h - δ| ≤ r0 * δ ∧
      IsHubbardGround d L U h ρ ∧
      0 < torusDist y ∧ torusDist y ≤ ℓ * δ ^ (-(1 : ℝ) / d.toReal) ∧
      avgSpinDot ρ y < (1 / 4 : ℝ) - ζ := by
    intro n
    obtain ⟨δ, U, hδpos, hδle, hUge, hnoL⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    let Lreq : ℕ := max 4 (Nat.ceil (((n : ℝ) + 1) * δ ^ (-(1 : ℝ) / d.toReal)))
    obtain ⟨L, hLnz, h, ρ, hLeven, hLge, hhle, hdens, hgr, y, hy0, hyle, hbad⟩ := hnoL r0 Lreq hr0_pos
    exact ⟨δ, U, L, h, hLnz, ρ, y, hδpos, hδle, hUge, hLeven, hLge, hhle, hdens, hgr, hy0, hyle, hbad⟩
  choose δSeq USeq LSeq hSeq hLnzSeq ρSeq ySeq hδpos hδle hUge hLeven hLge hhle hdens hgr hy0 hyle hbad using hdiag
  letI : ∀ n, NeZero (LSeq n) := hLnzSeq
  have hUpos : ∀ n, 0 < USeq n := fun n => lt_of_lt_of_le (by
    have := hδpos n
    positivity) (hUge n)
  have hL4 : ∀ n, (4 : ℝ) ≤ (LSeq n : ℝ) := fun n => by
    have : 4 ≤ LSeq n := (le_max_left _ _).trans (hLge n)
    exact_mod_cast this
  have hdens_bounds : ∀ n, (1 - r0) * δSeq n ≤ holeDensity d (LSeq n) (hSeq n) ∧
      holeDensity d (LSeq n) (hSeq n) ≤ (1 + r0) * δSeq n := fun n => by
    have h1 := abs_le.mp (hdens n)
    constructor <;> ring_nf at h1 ⊢ <;> linarith
  have hh1 : ∀ n, 1 ≤ hSeq n := fun n => by
    have hLpos : (0 : ℝ) < (LSeq n : ℝ) := by linarith [hL4 n]
    have hd_pos' : 0 < holeDensity d (LSeq n) (hSeq n) := by
      have := (hdens_bounds n).1
      have := hδpos n
      nlinarith
    unfold holeDensity at hd_pos'
    have hNpos : (0 : ℝ) < (torusSites d (LSeq n) : ℝ) := by
      unfold torusSites; push_cast; exact pow_pos hLpos _
    have hhpos : (0 : ℝ) < (hSeq n : ℝ) := (div_pos_iff_of_pos_right hNpos).mp hd_pos'
    have : 0 < hSeq n := by exact_mod_cast hhpos
    omega
  have hc_ge : ∀ n, rhoStarConst d ≤ holeDensity d (LSeq n) (hSeq n) * polaronR d (USeq n) ^ d.toReal := by
    intro n
    have hU4 : (1 + ζ) * (rhoStarConst d / δSeq n) ^ ((d.toReal + 2) / d.toReal) ≤ USeq n / 4 := by
      linarith [hUge n]
    have hRpow : (1 + ζ) ^ (d.toReal / (d.toReal + 2)) * (rhoStarConst d / δSeq n) ≤
        polaronR d (USeq n) ^ d.toReal := by
      rw [rpow_polaronR_pow_d d (hUpos n)]
      have hle := Real.rpow_le_rpow (by have := hδpos n; positivity) hU4 (by positivity : 0 ≤ d.toReal / (d.toReal + 2))
      rw [Real.mul_rpow (by linarith) (by have := hδpos n; positivity),
        ← Real.rpow_mul (by have := hδpos n; positivity)] at hle
      have hexp : (d.toReal + 2) / d.toReal * (d.toReal / (d.toReal + 2)) = 1 := by
        field_simp [hd_pos.ne', (show d.toReal + 2 ≠ 0 by linarith)]
      rw [hexp, Real.rpow_one] at hle
      exact hle
    have hδ0 := hδpos n
    calc rhoStarConst d = 1 * rhoStarConst d := (one_mul _).symm
      _ ≤ ((1 - r0) * (1 + ζ) ^ (d.toReal / (d.toReal + 2))) * rhoStarConst d :=
          mul_le_mul_of_nonneg_right hr0_ge hrho_pos.le
      _ = ((1 - r0) * δSeq n) *
            ((1 + ζ) ^ (d.toReal / (d.toReal + 2)) * (rhoStarConst d / δSeq n)) := by
          field_simp [hδ0.ne']
      _ ≤ holeDensity d (LSeq n) (hSeq n) * polaronR d (USeq n) ^ d.toReal :=
          mul_le_mul (hdens_bounds n).1 hRpow (by positivity) (by nlinarith [(hdens_bounds n).1])
  -- Extract a subsequence along which `c_n = δ_n R_n^d` converges in `[ρ_*, ∞]`
  let cSeq : ℕ → ℝ := fun n => holeDensity d (LSeq n) (hSeq n) * polaronR d (USeq n) ^ d.toReal
  have hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ c : ℝ, rhoStarConst d ≤ c ∧ Tendsto (cSeq ∘ φ) atTop (𝓝 c)) ∨
        Tendsto (cSeq ∘ φ) atTop atTop) := by
    by_cases hbd : ∃ M : ℝ, ∀ n, cSeq n ≤ M
    · obtain ⟨M, hM⟩ := hbd
      have hmem : ∀ n, cSeq n ∈ Set.Icc (rhoStarConst d) M := fun n => ⟨hc_ge n, hM n⟩
      obtain ⟨c, hcIcc, φ, hφmono, hφlim⟩ := isCompact_Icc.tendsto_subseq hmem
      exact ⟨φ, hφmono, Or.inl ⟨c, hcIcc.1, hφlim⟩⟩
    · push_neg at hbd
      obtain ⟨φ, hφmono, hφlim⟩ := unbounded_subseq cSeq hbd
      exact ⟨φ, hφmono, Or.inr hφlim⟩
  obtain ⟨φ, hφmono, hc_sub⟩ := hsub
  have hδ_zero : Tendsto (fun k => holeDensity d (LSeq (φ k)) (hSeq (φ k))) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) (fun k => by
      have := (hdens_bounds (φ k)).1
      have := hδpos (φ k)
      nlinarith) (fun k => (hdens_bounds (φ k)).2.trans ?_) ?_
    · show (1 + r0) * δSeq (φ k) ≤ 2 * (1 / ((k : ℝ) + 1))
      have hφge : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφmono.id_le k
      have hinv : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hδle' := (hδle (φ k)).trans hinv
      have := hδpos (φ k)
      nlinarith
    · simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hLδ_top : Tendsto (fun k => (LSeq (φ k) : ℝ) *
      (holeDensity d (LSeq (φ k)) (hSeq (φ k))) ^ ((1 : ℝ) / d.toReal)) atTop atTop := by
    refine Filter.tendsto_atTop_mono (fun k => ?_)
      ((tendsto_const_nhds (x := ((1 / 2 : ℝ) ^ ((1 : ℝ) / d.toReal)))).pos_mul_atTop
        (by positivity) (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    show (1 / 2 : ℝ) ^ ((1 : ℝ) / d.toReal) * ((k : ℝ) + 1) ≤
      (LSeq (φ k) : ℝ) * (holeDensity d (LSeq (φ k)) (hSeq (φ k))) ^ ((1 : ℝ) / d.toReal)
    have hdens_half : (1 / 2 : ℝ) * δSeq (φ k) ≤ holeDensity d (LSeq (φ k)) (hSeq (φ k)) := by
      have := (hdens_bounds (φ k)).1
      have := hδpos (φ k)
      nlinarith
    have hpow_half : (1 / 2 : ℝ) ^ ((1 : ℝ) / d.toReal) * (δSeq (φ k)) ^ ((1 : ℝ) / d.toReal) ≤
        (holeDensity d (LSeq (φ k)) (hSeq (φ k))) ^ ((1 : ℝ) / d.toReal) := by
      rw [← Real.mul_rpow (by norm_num) (hδpos (φ k)).le]
      exact Real.rpow_le_rpow (by have := hδpos (φ k); positivity) hdens_half (by positivity)
    have hLceil : ((φ k : ℝ) + 1) * (δSeq (φ k)) ^ (-(1 : ℝ) / d.toReal) ≤ (LSeq (φ k) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (hLge (φ k)))
    have hφge : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
      have : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφmono.id_le k
      linarith
    have hcancel : (δSeq (φ k)) ^ (-(1 : ℝ) / d.toReal) * (δSeq (φ k)) ^ ((1 : ℝ) / d.toReal) = 1 := by
      rw [← Real.rpow_add (hδpos (φ k))]
      have : -(1 : ℝ) / d.toReal + (1 : ℝ) / d.toReal = 0 := by ring
      rw [this, Real.rpow_zero]
    calc (1 / 2 : ℝ) ^ ((1 : ℝ) / d.toReal) * ((k : ℝ) + 1)
        = (1 / 2 : ℝ) ^ ((1 : ℝ) / d.toReal) * (((k : ℝ) + 1) *
            ((δSeq (φ k)) ^ (-(1 : ℝ) / d.toReal) * (δSeq (φ k)) ^ ((1 : ℝ) / d.toReal))) := by
          rw [hcancel, mul_one]
      _ ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / d.toReal) * (((φ k : ℝ) + 1) *
            ((δSeq (φ k)) ^ (-(1 : ℝ) / d.toReal) * (δSeq (φ k)) ^ ((1 : ℝ) / d.toReal))) := by
          gcongr
      _ = (((φ k : ℝ) + 1) * (δSeq (φ k)) ^ (-(1 : ℝ) / d.toReal)) *
            ((1 / 2 : ℝ) ^ ((1 : ℝ) / d.toReal) * (δSeq (φ k)) ^ ((1 : ℝ) / d.toReal)) := by ring
      _ ≤ (LSeq (φ k) : ℝ) * (holeDensity d (LSeq (φ k)) (hSeq (φ k))) ^ ((1 : ℝ) / d.toReal) := by
          refine mul_le_mul hLceil hpow_half (by have := hδpos (φ k); positivity) (by linarith [hL4 (φ k)])
  -- Apply `theorem_1_1_finiteU_proved` at `2 * ℓ` with `ε = ζ / 2`!
  have h11 := theorem_1_1_finiteU_proved d
    (fun k => LSeq (φ k)) (fun k => hLeven (φ k))
    (fun k => USeq (φ k)) (fun k => hUpos (φ k))
    (fun k => hSeq (φ k)) (fun k => ⟨hh1 (φ k), hhle (φ k)⟩)
    (fun k => ρSeq (φ k)) (fun k => hgr (φ k))
    hδ_zero hLδ_top hc_sub (2 * ℓ) (by positivity) (ζ / 2) (by positivity)
  obtain ⟨k, hk⟩ := h11.exists
  have hdist_le : torusDist (ySeq (φ k)) ≤
      (2 * ℓ) * (holeDensity d (LSeq (φ k)) (hSeq (φ k))) ^ (-(1 : ℝ) / d.toReal) := by
    have hdens_le : holeDensity d (LSeq (φ k)) (hSeq (φ k)) ≤ 2 * δSeq (φ k) := by
      have := (hdens_bounds (φ k)).2
      have := hδpos (φ k)
      nlinarith
    have hdens_pos : 0 < holeDensity d (LSeq (φ k)) (hSeq (φ k)) := by
      have := (hdens_bounds (φ k)).1
      have := hδpos (φ k)
      nlinarith
    have hpow_ge : (2 * δSeq (φ k)) ^ (-(1 : ℝ) / d.toReal) ≤
        (holeDensity d (LSeq (φ k)) (hSeq (φ k))) ^ (-(1 : ℝ) / d.toReal) := by
      rw [show -(1 : ℝ) / d.toReal = -((1 : ℝ) / d.toReal) by ring,
        Real.rpow_neg (by have := hδpos (φ k); positivity),
        Real.rpow_neg hdens_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hdens_pos _)
        (Real.rpow_le_rpow hdens_pos.le hdens_le (by positivity))
    have htwo_le : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / d.toReal) := by
      have hexp : -(1 : ℝ) ≤ -(1 : ℝ) / d.toReal := by
        cases d <;> norm_num [Dim.toReal]
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by norm_num
        _ ≤ (2 : ℝ) ^ (-(1 : ℝ) / d.toReal) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hscale : (δSeq (φ k)) ^ (-(1 : ℝ) / d.toReal) ≤
        2 * (holeDensity d (LSeq (φ k)) (hSeq (φ k))) ^ (-(1 : ℝ) / d.toReal) := by
      rw [Real.mul_rpow (by norm_num) (hδpos (φ k)).le] at hpow_ge
      have h1 : (1 / 2 : ℝ) * (δSeq (φ k)) ^ (-(1 : ℝ) / d.toReal) ≤
          (holeDensity d (LSeq (φ k)) (hSeq (φ k))) ^ (-(1 : ℝ) / d.toReal) :=
        (mul_le_mul_of_nonneg_right htwo_le (by have := hδpos (φ k); positivity)).trans hpow_ge
      linarith
    calc torusDist (ySeq (φ k)) ≤ ℓ * (δSeq (φ k)) ^ (-(1 : ℝ) / d.toReal) := hyle (φ k)
      _ ≤ ℓ * (2 * (holeDensity d (LSeq (φ k)) (hSeq (φ k))) ^ (-(1 : ℝ) / d.toReal)) :=
          mul_le_mul_of_nonneg_left hscale hℓ.le
      _ = (2 * ℓ) * (holeDensity d (LSeq (φ k)) (hSeq (φ k))) ^ (-(1 : ℝ) / d.toReal) := by ring
  have hgood := hk (ySeq (φ k)) (hy0 (φ k)) hdist_le
  have hlow := (abs_le.mp hgood).2
  linarith [hbad (φ k)]

end HubbardFerro.Assembly
