-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseSplit.Scaled
public import HubbardCoexistence.Phys.PhaseSplit.Kinds
import Mathlib

/-! # Section 8: bounds for the three kinds of cells of an ensemble -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Split

open scoped BigOperators

variable {d L : ℕ} [NeZero L] {n : ℕ}

/-- The amplitude is at most `δ` (for the normalized vector) on the whole cell. -/
def SmallCell (l : ℕ) (δ : ℝ) (Ψ : Fin n → TJConf (Site d L) → ℂ) (ω : Fin n)
    (i : Fin d → Fin (L + 1)) : Prop :=
  ∀ x : Site d L, torCell l x = i → vacAmp (Ψ ω) x ≤ δ * Real.sqrt (nsq (Ψ ω))

/-- The amplitude takes a value above `δ` and a value below `δ / 2` in the cell. -/
def MixedCell (l : ℕ) (δ : ℝ) (Ψ : Fin n → TJConf (Site d L) → ℂ) (ω : Fin n)
    (i : Fin d → Fin (L + 1)) : Prop :=
  (∃ y : Site d L, torCell l y = i ∧ δ * Real.sqrt (nsq (Ψ ω)) < vacAmp (Ψ ω) y) ∧
    ∃ y : Site d L, torCell l y = i ∧ vacAmp (Ψ ω) y < δ * Real.sqrt (nsq (Ψ ω)) / 2

/-- Weighted volume of a cell. -/
def cellVol (l : ℕ) (Ψ : Fin n → TJConf (Site d L) → ℂ) (ω : Fin n) (i : Fin d → Fin (L + 1)) : ℝ :=
  cellCard d L l i * nsq (Ψ ω)

lemma cellVol_nonneg (l : ℕ) (Ψ : Fin n → TJConf (Site d L) → ℂ) (ω : Fin n)
    (i : Fin d → Fin (L + 1)) : 0 ≤ cellVol l Ψ ω i :=
  mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg _)

lemma dsum_cellVol (l : ℕ) (Ψ : Fin n → TJConf (Site d L) → ℂ) (hn : ∑ ω, nsq (Ψ ω) = 1) :
    dsum (cellVol l Ψ) = (L : ℝ) ^ d := by
  unfold dsum cellVol
  simp_rw [← Finset.sum_mul, sum_cellCard]
  rw [← Finset.mul_sum, hn, mul_one]

/-- Total deficit of the cells. -/
lemma dsum_deficit (l : ℕ) (a : ℝ) (Ψ : Fin n → TJConf (Site d L) → ℂ) (hn : ∑ ω, nsq (Ψ ω) = 1) :
    dsum (fun ω i => a * cellVol l Ψ ω i - cellSinglets l i (Ψ ω)) =
      a * (L : ℝ) ^ d - ∑ ω, ∑ i, cellSinglets l i (Ψ ω) := by
  rw [← dsum_cellVol l Ψ hn]
  unfold dsum
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The volume estimate summed over the members. -/
lemma volume_sum (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (m n : ℕ) (δ : ℝ) (s : SignRule (Site d L))
      (Ψ : Fin n → TJConf (Site d L) → ℂ) (H : Fin n → ℕ), 3 ≤ L → 1 ≤ m → m ≤ L → 0 ≤ δ →
      (∀ ω, SuppOn (fun η => (holes η).card = H ω) (Ψ ω)) → ∑ ω, nsq (Ψ ω) = 1 →
      ∑ ω, (H ω : ℝ) * nsq (Ψ ω) ≤ C * (m : ℝ) ^ 2 * (∑ ω, kin s (torusGraph d L) (Ψ ω)) +
        C * δ ^ 2 * (L : ℝ) ^ d + C / (m : ℝ) ^ d * ∑ ω, ((Finset.univ.filter fun x : Site d L =>
          δ * Real.sqrt (nsq (Ψ ω)) < vacAmp (Ψ ω) x).card : ℝ) * nsq (Ψ ω) := by
  obtain ⟨C, hC, H0⟩ := volume_scaled d hd
  refine ⟨C, hC, fun L _ m n δ s Ψ H hL hm hmL hδ hs hn => ?_⟩
  refine (Finset.sum_le_sum fun ω _ =>
    H0 L m (H ω) δ s (Ψ ω) hL hm hmL hδ (hs ω)).trans (le_of_eq ?_)
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hn, mul_one]

open Classical in
/-- Kind `A`: the variational test. -/
lemma small_cells (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l q K n : ℕ) (J ε : ℝ) (s : SignRule (Site d L))
      (Ψ : Fin n → TJConf (Site d L) → ℂ) (H : Fin n → ℕ),
      3 ≤ L → 1 ≤ l → 1 ≤ q → 4 * (l * q) ≤ L → 1 ≤ K → 0 ≤ J → 0 < ε →
      (∀ ω, SuppOn (fun η => (holes η).card = H ω) (Ψ ω)) → ∑ ω, nsq (Ψ ω) = 1 →
      J * defA (exchangeDensity d) (cellVol l Ψ) (fun ω i => cellSinglets l i (Ψ ω))
          (SmallCell l (ε * Real.exp (-K)) Ψ) ≤
        C * (∑ ω, (qf (tjMat (stdSign _) (torusGraph d L) J) (Ψ ω) -
            eTJ (torusGraph d L) J (H ω) * nsq (Ψ ω))) +
          C * ((∑ ω, kin s (torusGraph d L) (Ψ ω)) / K ^ 2 +
            ε ^ 2 * (L : ℝ) ^ d / ((l * q : ℕ) : ℝ) ^ 2) +
          C * J * (ε ^ 2 * ((l * q : ℕ) : ℝ) ^ d * (L : ℝ) ^ d + (L : ℝ) ^ d / l) := by
  obtain ⟨C, hC, H0⟩ := cutoff_scaled d hd
  refine ⟨C, hC, fun L _ l q K n J ε s Ψ H hL hl hq hqL hK hJ hε hs hn => ?_⟩
  have h1 : ∀ ω, J * (∑ i, if SmallCell l (ε * Real.exp (-K)) Ψ ω i then
        exchangeDensity d * cellVol l Ψ ω i - cellSinglets l i (Ψ ω) else 0) ≤
      C * (qf (tjMat (stdSign _) (torusGraph d L) J) (Ψ ω) -
            eTJ (torusGraph d L) J (H ω) * nsq (Ψ ω)) +
          C * (kin s (torusGraph d L) (Ψ ω) / K ^ 2 +
            ε ^ 2 * (L : ℝ) ^ d / ((l * q : ℕ) : ℝ) ^ 2 * nsq (Ψ ω)) +
          C * J * (ε ^ 2 * ((l * q : ℕ) : ℝ) ^ d * (L : ℝ) ^ d + (L : ℝ) ^ d / l) * nsq (Ψ ω) := by
    intro ω
    have h2 := H0 L l q (H ω) K J ε (Ψ ω) hl hq hqL hK hJ hε (hs ω)
    have h3 := torEnergy_vacAmp_le hL s (Ψ ω)
    rw [Finset.sum_filter] at h2
    have h4 : torEnergy (vacAmp (Ψ ω)) / (K : ℝ) ^ 2 ≤ kin s (torusGraph d L) (Ψ ω) / (K : ℝ) ^ 2 := by
      gcongr
    have h5 := mul_le_mul_of_nonneg_left h4 hC.le
    refine le_trans (le_of_eq ?_) (h2.trans (by linarith))
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold SmallCell cellVol
    simp only [mul_assoc]
  unfold defA dsum
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun ω _ => h1 ω).trans (le_of_eq ?_)
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, hn, mul_one]

open Classical in
/-- Neither kind: the readings are controlled by the leakage. -/
lemma large_cells (l : ℕ) {δ : ℝ} (hδ : 0 < δ) (Ψ : Fin n → TJConf (Site d L) → ℂ)
    (r : Fin n → (Fin d → Fin (L + 1)) → ℝ) (hr : ∀ ω i, 0 ≤ r ω i) :
    readB (cellVol l Ψ) r (SmallCell l δ Ψ) (MixedCell l δ Ψ) ≤
      4 / δ ^ 2 * ∑ ω, ∑ x, vacProb x (Ψ ω) * r ω (torCell l x) := by
  unfold readB dsum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [sum_site_cell l, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hnn : 0 ≤ 4 / δ ^ 2 * ∑ x : Site d L,
      if torCell l x = i then vacProb x (Ψ ω) * r ω (torCell l x) else 0 := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
    split_ifs
    · exact mul_nonneg (vacProb_nonneg _ _) (hr _ _)
    · exact le_rfl
  beta_reduce
  split_ifs with h
  swap
  · exact hnn
  obtain ⟨hA, hM⟩ := h
  have h1 : ∀ x : Site d L, torCell l x = i → nsq (Ψ ω) ≤ 4 / δ ^ 2 * vacProb x (Ψ ω) := by
    intro x hx
    have h2 : ∃ y : Site d L, torCell l y = i ∧ δ * Real.sqrt (nsq (Ψ ω)) < vacAmp (Ψ ω) y := by
      unfold SmallCell at hA
      push Not at hA
      exact hA
    have h3 : δ * Real.sqrt (nsq (Ψ ω)) / 2 ≤ vacAmp (Ψ ω) x := by
      by_contra h4
      exact hM ⟨h2, x, hx, not_le.mp h4⟩
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    rw [vacAmp_sq, div_pow, mul_pow, Real.sq_sqrt (nsq_nonneg _)] at h4
    calc nsq (Ψ ω) = 4 / δ ^ 2 * (δ ^ 2 * nsq (Ψ ω) / 2 ^ 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  unfold cellVol cellCard
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with hx
  · rw [hx]
    have := mul_le_mul_of_nonneg_left (h1 x hx) (hr ω i)
    linarith
  · simp

open Classical in
/-- The sites whose cell has a property, counted by cells. -/
lemma sum_cell_prop (l : ℕ) (w : ℝ) (P : (Fin d → Fin (L + 1)) → Prop) :
    (∑ i, if P i then (cellCard d L l i : ℝ) * w else 0) =
      ((Finset.univ.filter fun x : Site d L => P (torCell l x)).card : ℝ) * w := by
  have h := sum_site_cell_const (d := d) (L := L) l fun i => if P i then w else 0
  have h2 : ∑ x : Site d L, (if P (torCell l x) then w else 0) =
      ((Finset.univ.filter fun x : Site d L => P (torCell l x)).card : ℝ) * w := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [← h2, h]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

open Classical in
/-- Kind `C` is rare. -/
lemma mixed_cells (d : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l n : ℕ) (δ : ℝ) (s : SignRule (Site d L))
      (Ψ : Fin n → TJConf (Site d L) → ℂ), 3 ≤ L → 1 ≤ l → l ≤ L → 0 < δ →
      volC (cellVol l Ψ) (MixedCell l δ Ψ) ≤
        C * (l : ℝ) ^ (d + 1) / δ ^ 2 * ∑ ω, kin s (torusGraph d L) (Ψ ω) := by
  obtain ⟨C, hC, H⟩ := oscillation_scaled d
  refine ⟨C, hC, fun L _ l n δ s Ψ hL hl hlL hδ => ?_⟩
  unfold volC dsum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  have h := H L l δ s (Ψ ω) hL hl hlL hδ
  refine le_trans (le_of_eq ?_) h
  unfold cellVol
  rw [sum_cell_prop]
  unfold MixedCell
  congr!

open Classical in
/-- Sites of large amplitude do not lie in cells of kind `A`. -/
lemma large_sites (l : ℕ) (δ : ℝ) (Ψ : Fin n → TJConf (Site d L) → ℂ) :
    ∑ ω, ((Finset.univ.filter fun x : Site d L =>
        δ * Real.sqrt (nsq (Ψ ω)) < vacAmp (Ψ ω) x).card : ℝ) * nsq (Ψ ω) ≤
      dsum fun ω i => if SmallCell l δ Ψ ω i then 0 else cellVol l Ψ ω i := by
  refine Finset.sum_le_sum fun ω _ => ?_
  have h := sum_cell_prop (d := d) (L := L) l (nsq (Ψ ω)) fun i => ¬SmallCell l δ Ψ ω i
  have h2 : (∑ i, if SmallCell l δ Ψ ω i then 0 else cellVol l Ψ ω i) =
      ∑ i, if ¬SmallCell l δ Ψ ω i then (cellCard d L l i : ℝ) * nsq (Ψ ω) else 0 :=
    Finset.sum_congr rfl fun i _ => by rw [ite_not]; rfl
  change _ ≤ ∑ i, if SmallCell l δ Ψ ω i then 0 else cellVol l Ψ ω i
  rw [h2]
  refine le_of_le_of_eq ?_ (h.symm.trans (by congr!))
  refine mul_le_mul_of_nonneg_right ?_ (nsq_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact fun hs => absurd (hs x rfl) (not_le.mpr hx)

end HubbardCoexistence.Phys.Split
