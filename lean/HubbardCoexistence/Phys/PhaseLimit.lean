-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseCells
public import HubbardCoexistence.Phys.LocalStates
import HubbardCoexistence.Phys.PhaseLimit.Limit
import Mathlib

/-! # Limits of two-phase ensembles (Section 8) -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators Topology
open Filter PhaseLimit

section Weights

variable {d L l n : ℕ} [NeZero L] {Ψ : Fin n → TJConf (Site d L) → ℂ}
variable {low : Fin n → Finset (Fin d → Fin (L + 1))}

private lemma cellWeight_add_compl (ω : Fin n) (x : Site d L) :
    cellWeight l low ω x + cellWeight l (fun ω => (low ω)ᶜ) ω x = 1 := by
  unfold cellWeight
  by_cases h : torCell l x ∈ low ω <;> simp [h]

private lemma weight_low {η p : ℝ} (h : IsPhaseSplit d L l η p Ψ low) :
    ∑ ω, ∑ x, cellWeight l low ω x * nsq (Ψ ω) = p * (L : ℝ) ^ d := by
  rw [← h.frac]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun x _ => ?_
  unfold cellWeight
  split_ifs <;> simp

private lemma weight_high {η p : ℝ} (h : IsPhaseSplit d L l η p Ψ low) :
    ∑ ω, ∑ x, cellWeight l (fun ω => (low ω)ᶜ) ω x * nsq (Ψ ω) = (1 - p) * (L : ℝ) ^ d := by
  have h1 : ∑ ω, ∑ x, (cellWeight l low ω x * nsq (Ψ ω) +
      cellWeight l (fun ω => (low ω)ᶜ) ω x * nsq (Ψ ω)) = (L : ℝ) ^ d := by
    simp_rw [← add_mul, cellWeight_add_compl, one_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum]
    rw [h.norm, card_site, mul_one]
    exact Nat.cast_pow L d
  simp_rw [Finset.sum_add_distrib] at h1
  rw [weight_low h] at h1
  linarith

/-- The volume of the selected cells. -/
private lemma sum_cellCard (S : Fin n → Finset (Fin d → Fin (L + 1))) :
    ∑ ω, ∑ i ∈ S ω, (cellCard d L l i : ℝ) * nsq (Ψ ω) =
      ∑ ω, ∑ x, cellWeight l S ω x * nsq (Ψ ω) := by
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  congr 1
  unfold cellCard cellWeight
  simp_rw [Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

private lemma low_density {η p : ℝ} (h : IsPhaseSplit d L l η p Ψ low) :
    ‖((L : ℝ) ^ d)⁻¹ * ∑ ω, ∑ i ∈ low ω, cellSinglets l i (Ψ ω)‖ ≤ η := by
  have hV : (0 : ℝ) < (L : ℝ) ^ d := vol_pos
  have h0 : 0 ≤ ∑ ω, ∑ i ∈ low ω, cellSinglets l i (Ψ ω) :=
    Finset.sum_nonneg fun ω _ => Finset.sum_nonneg fun i _ => by
      unfold cellSinglets
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
      split_ifs
      exacts [Crossover.sngl_nonneg _ _ _, le_rfl]
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hV.le) h0), inv_mul_le_iff₀ hV, mul_comm]
  exact h.low_singlets

private lemma high_density {η p : ℝ} (h : IsPhaseSplit d L l η p Ψ low) :
    ‖((L : ℝ) ^ d)⁻¹ * (∑ ω, ∑ i ∈ (low ω)ᶜ, cellSinglets l i (Ψ ω)) - exchangeDensity d * (1 - p)‖ ≤
      η := by
  have hV : (0 : ℝ) < (L : ℝ) ^ d := vol_pos
  have h1 : ∑ ω, ∑ i ∈ (low ω)ᶜ,
      (exchangeDensity d * cellCard d L l i * nsq (Ψ ω) - cellSinglets l i (Ψ ω)) =
      exchangeDensity d * ((1 - p) * (L : ℝ) ^ d) - ∑ ω, ∑ i ∈ (low ω)ᶜ, cellSinglets l i (Ψ ω) := by
    rw [← weight_high h, ← sum_cellCard, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 := h.high_singlets
  rw [h1] at h2
  set s := ∑ ω, ∑ i ∈ (low ω)ᶜ, cellSinglets l i (Ψ ω)
  have h3 : ((L : ℝ) ^ d)⁻¹ * s - exchangeDensity d * (1 - p) =
      -(((L : ℝ) ^ d)⁻¹ * (exchangeDensity d * ((1 - p) * (L : ℝ) ^ d) - s)) := by
    field_simp
    ring
  rw [h3, norm_neg, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hV.le), Real.norm_eq_abs,
    inv_mul_le_iff₀ hV, mul_comm ((L : ℝ) ^ d)]
  exact h2

private lemma avgFam_add (W : Window d) (σ τ : W → Fin 2) :
    avgFam Ψ (cellWeight l low) W σ τ + avgFam Ψ (cellWeight l fun ω => (low ω)ᶜ) W σ τ =
      ((L : ℂ) ^ d)⁻¹ * ∑ x, ∑ ω, windowMat (Ψ ω) x W σ τ := by
  unfold avgFam
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← add_mul, ← Complex.ofReal_add, cellWeight_add_compl, Complex.ofReal_one, one_mul]

end Weights

/-- Two approximate states whose sum converges, one without singlets and one with the maximal singlet
density, have a common subsequence that converges to a mixture. -/
private lemma mixture_of_limits (d : Dim) {lo hi : ℝ} (h0 : 0 < lo) (h1 : hi < 1)
    {ω : LocalFamily d.toNat} {A B : ℕ → LocalFamily d.toNat} {p : ℕ → ℝ}
    (hA : IsApproxState A p) (hB : IsApproxState B fun k => 1 - p k)
    (hp : ∀ k, lo ≤ p k ∧ p k ≤ hi)
    (hsum : ∀ W σ τ, Tendsto (fun k => A k W σ τ + B k W σ τ) atTop (𝓝 (ω W σ τ)))
    (hlow : Tendsto (fun k => ∑ j, bondNum (A k) j) atTop (𝓝 0))
    (hhigh : Tendsto (fun k => ∑ j, bondNum (B k) j - exchangeDensity d.toNat * (1 - p k)) atTop
      (𝓝 0)) :
    ∃ p : ℝ, lo ≤ p ∧ p ≤ hi ∧ IsCoexistenceMixture d p ω := by
  have hd : 1 ≤ d.toNat := by cases d <;> decide
  obtain ⟨f, A', hf, hA'⟩ := exists_local_subsequence A 1 hA.bdd
  obtain ⟨g, B', hg, hB'⟩ := exists_local_subsequence (fun k => B (f k)) 1 (hB.comp hf).bdd
  have hfg : StrictMono fun k => f (g k) := hf.comp hg
  have hA2 : LocalTendsto (fun k => A (f (g k))) A' := fun W σ τ => (hA' W σ τ).comp hg.tendsto_atTop
  have sA := hA.comp hfg
  have sB := hB.comp hfg
  obtain ⟨r, hr, htA⟩ := sA.exists_weight hA2
  obtain ⟨r', hr', htB⟩ := sB.exists_weight hB'
  have hr1 : r' = 1 - r := tendsto_nhds_unique hr' (hr.const_sub 1)
  subst hr1
  have hlo : lo ≤ r := ge_of_tendsto' hr fun k => (hp _).1
  have hhi : r ≤ hi := le_of_tendsto' hr fun k => (hp _).2
  have hr0 : 0 < r := h0.trans_le hlo
  have hr2 : 0 < 1 - r := by linarith
  have bA : ∑ j, bondNum A' j = 0 := tendsto_nhds_unique
    (tendsto_finsetSum _ fun j _ => tendsto_bondNum hA2 j) (hlow.comp hfg.tendsto_atTop)
  have bB : ∑ j, bondNum B' j = exchangeDensity d.toNat * (1 - r) := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => tendsto_bondNum hB' j) ?_
    have := (hhigh.comp hfg.tendsto_atTop).add (hr'.const_mul (exchangeDensity d.toNat))
    simpa [Function.comp_def] using this
  have stA := sA.isSpinState hA2 hr0 htA
  have stB := sB.isSpinState hB' hr2 htB
  have tiA := sA.isTranslationInvariant hA2 (r : ℂ)⁻¹
  have tiB := sB.isTranslationInvariant hB' ((1 - r : ℝ) : ℂ)⁻¹
  refine ⟨r, hlo, hhi, fun W => (r : ℂ)⁻¹ • A' W, fun W => ((1 - r : ℝ) : ℂ)⁻¹ • B' W, stA, stB, tiA,
    saturated_of_no_singlets hd _ stA tiA ?_, ⟨tiB, ?_⟩, fun W => ?_⟩
  · simp_rw [bondSinglet_normalized hr0 htA]
    rw [← Finset.mul_sum, bA, mul_zero]
  · simp_rw [bondSinglet_normalized hr2 htB]
    rw [← Finset.mul_sum, bB]
    field_simp
  · have c1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have c2 : ((1 - r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr2.ne'
    rw [smul_smul, smul_smul, mul_inv_cancel₀ c1, mul_inv_cancel₀ c2, one_smul, one_smul]
    ext σ τ
    exact tendsto_nhds_unique ((hsum W σ τ).comp hfg.tendsto_atTop) ((hA2 W σ τ).add (hB' W σ τ))

/-- A family that is approximated on every window by two-phase ensembles is a mixture of a saturated state
and an antiferromagnetic energy minimizer. -/
theorem mixture_of_splits (d : Dim) (lo hi : ℝ) (h0 : 0 < lo) (h1 : hi < 1) (ω : LocalFamily d.toNat)
    (H : ∀ (η : ℝ) (T : Finset (Window d.toNat)), 0 < η →
      ∃ (L : ℕ) (_ : NeZero L) (l n : ℕ) (Ψ : Fin n → TJConf (Site d.toNat L) → ℂ)
        (low : Fin n → Finset (Fin d.toNat → Fin (L + 1))) (p : ℝ),
        1 / η ≤ l ∧ (l : ℝ) ≤ η * L ∧ lo ≤ p ∧ p ≤ hi ∧ IsPhaseSplit d.toNat L l η p Ψ low ∧
        ∀ W ∈ T, ∀ σ τ : W → Fin 2,
          ‖ω W σ τ - ((L : ℂ) ^ d.toNat)⁻¹ * ∑ x, ∑ i, windowMat (Ψ i) x W σ τ‖ ≤ η) :
    ∃ p : ℝ, lo ≤ p ∧ p ≤ hi ∧ IsCoexistenceMixture d p ω := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Window d.toNat)
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose L ne l n Ψ low p hl hlL hlo hhi hsplit happ using fun k : ℕ =>
    H (1 / ((k : ℝ) + 1)) ((Finset.range (k + 1)).image enum) (hpos k)
  set η : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hηdef
  have hη : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlk : ∀ k : ℕ, (k : ℝ) + 1 ≤ l k := fun k => by simpa using hl k
  have hl1 : ∀ k, 1 ≤ l k := fun k => by
    have h2 := hlk k
    have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact_mod_cast (by linarith : (1 : ℝ) ≤ l k)
  have hη1 : ∀ k, η k ≤ 1 := fun k => by
    rw [hηdef]
    exact (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hlL' : ∀ k, l k ≤ L k := fun k => by
    have h2 : (l k : ℝ) ≤ L k :=
      (hlL k).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (hη1 k))
    exact_mod_cast h2
  have hkL : ∀ k, k ≤ L k := fun k => by
    have h2 : (k : ℝ) ≤ l k := by linarith [hlk k]
    exact (by exact_mod_cast h2 : k ≤ l k).trans (hlL' k)
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono hkL tendsto_id
  have hlη : ∀ k, 1 / (l k : ℝ) ≤ η k := fun k =>
    one_div_le_one_div_of_le (by positivity) (hlk k)
  have hA := isApproxState_avgFam hη hL hl1 hlL' hlη (fun k => (hsplit k).norm)
    (fun k => (hsplit k).vac) fun k => weight_low (hsplit k)
  have hB := isApproxState_avgFam hη hL hl1 hlL' hlη (fun k => (hsplit k).norm)
    (fun k => (hsplit k).vac) fun k => weight_high (hsplit k)
  refine mixture_of_limits d h0 h1 hA hB (fun k => ⟨hlo k, hhi k⟩) (fun W σ τ => ?_) ?_ ?_
  · obtain ⟨m, rfl⟩ := henum W
    have h2 : Tendsto (fun k => ω (enum m) σ τ - (avgFam (Ψ k) (cellWeight (l k) (low k)) (enum m) σ τ +
        avgFam (Ψ k) (cellWeight (l k) fun ω => (low k ω)ᶜ) (enum m) σ τ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ((eventually_ge_atTop m).mono fun k hk => ?_) hη
      rw [avgFam_add]
      exact happ k _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))) σ τ
    simpa using h2.const_sub (ω (enum m) σ τ)
  · have h2 := tendsto_sum_bondNum (S := low) hη hL hl1 hlL' hlη fun k => (hsplit k).norm
    have h3 := squeeze_zero_norm (fun k => low_density (hsplit k)) hη
    simpa using h2.add h3
  · have h2 := tendsto_sum_bondNum (S := fun k ω => (low k ω)ᶜ) hη hL hl1 hlL' hlη
      fun k => (hsplit k).norm
    have h3 := squeeze_zero_norm (fun k => high_density (hsplit k)) hη
    simpa using h2.add h3

end HubbardCoexistence.Phys
