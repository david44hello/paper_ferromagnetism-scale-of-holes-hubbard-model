-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseCutoff.Angle
public import HubbardCoexistence.Phys.PhaseCutoff.Partition
public import HubbardCoexistence.Phys.PhaseCutoff.Replace
public import HubbardCoexistence.Phys.PhaseCutoff.Cells
public import HubbardCoexistence.Phys.Crossover.Bonds
import Mathlib

/-! # The trial ensemble: localize the vacancies, then refill the cells that they left -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.PhaseCutoff

open scoped BigOperators
open Crossover (sngl sngl_nonneg stepBy sum_adj_le)

variable {d L : ℕ} [NeZero L]

/-! ### The angles -/

/-- The angle of the event around the cell `Q`, for the amplitude `v`. -/
def alpha (n : ℕ) (ε K : ℝ) (v : Site d L → ℝ) (Q : Fin d → Fin (L + 1)) (x : Site d L) : ℝ :=
  gam n Q x * (Real.pi / 2 * tau ε K (v x))

lemma alpha_isAngle (n : ℕ) (ε K : ℝ) (v : Site d L → ℝ) (Q : Fin d → Fin (L + 1)) :
    IsAngle (alpha n ε K v Q) := by
  intro x
  have h1 := gam_nonneg n Q x
  have h2 := gam_le_one n Q x
  have h3 := tau_nonneg ε K (v x)
  have h4 := tau_le_one ε K (v x)
  have hπ : 0 ≤ Real.pi / 2 := by positivity
  refine ⟨mul_nonneg h1 (mul_nonneg hπ h3), ?_⟩
  calc gam n Q x * (Real.pi / 2 * tau ε K (v x)) ≤ 1 * (Real.pi / 2 * 1) := by gcongr
    _ = _ := by ring

/-- Total change of the angles along a bond. -/
lemma sum_alpha_step {n : ℕ} (hn : 1 ≤ n) (hnL : n ≤ L) {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    {v : Site d L → ℝ} (hv : ∀ x, 0 ≤ v x) {x y : Site d L} (h : (torusGraph d L).Adj x y) :
    (∑ Q, (alpha n ε K v Q x - alpha n ε K v Q y) ^ 2) / 2 * (v x * v y) ≤
      7 ^ d * (Real.pi ^ 2 / 2) * ((v x - v y) ^ 2 / K ^ 2 + ε ^ 2 / (n : ℝ) ^ 2) := by
  classical
  set B : ℝ := Real.pi ^ 2 / 2 * ((v x - v y) ^ 2 / K ^ 2 + ε ^ 2 * (1 / (n : ℝ)) ^ 2) with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 : ∀ Q, v x * v y * (alpha n ε K v Q x - alpha n ε K v Q y) ^ 2 ≤
      (if gam n Q x ≠ 0 then B else 0) + if gam n Q y ≠ 0 then B else 0 := by
    intro Q
    have h2 := angle_step hε hK (hv x) (hv y) ⟨gam_nonneg n Q x, gam_le_one n Q x⟩
      ⟨gam_nonneg n Q y, gam_le_one n Q y⟩ (gam_step (n := n) Q h)
    by_cases hx : gam n Q x = 0
    · by_cases hy : gam n Q y = 0
      · simp [alpha, hx, hy]
      · simp only [hx, hy, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false, zero_add]
        exact h2
    · refine h2.trans ?_
      simp only [hx, ne_eq, not_false_eq_true, ite_true]
      split_ifs <;> linarith
  have h3 : ∀ z : Site d L, ∑ Q : Fin d → Fin (L + 1), (if gam n Q z ≠ 0 then B else 0) ≤ 7 ^ d * B := by
    intro z
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hB0
    exact_mod_cast card_gam_overlap hn hnL z
  have h4 : v x * v y * ∑ Q, (alpha n ε K v Q x - alpha n ε K v Q y) ^ 2 ≤ 7 ^ d * B + 7 ^ d * B := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun Q _ => h1 Q).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (h3 x) (h3 y)
  calc _ = (v x * v y * ∑ Q, (alpha n ε K v Q x - alpha n ε K v Q y) ^ 2) / 2 := by ring
    _ ≤ (7 ^ d * B + 7 ^ d * B) / 2 := by gcongr
    _ = _ := by rw [hB]; ring

/-- Squared differences over ordered bonds. -/
lemma sum_adj_diff_le (v : Site d L → ℝ) :
    (∑ x, ∑ y, if (torusGraph d L).Adj x y then (v x - v y) ^ 2 else 0) ≤ 2 * torEnergy v := by
  have h1 : ∀ x : Site d L, (∑ y, if (torusGraph d L).Adj x y then (v x - v y) ^ 2 else 0) ≤
      ∑ j : Fin d, ((v (x + Pi.single j 1) - v x) ^ 2 + (v x - v (x + Pi.single j (-1))) ^ 2) := by
    intro x
    refine (sum_adj_le x (g := fun y => (v x - v y) ^ 2) fun y => sq_nonneg _).trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    simp only [stepBy, ite_true, Bool.false_eq_true, ite_false]
    ring
  refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
  unfold torEnergy
  simp_rw [Finset.sum_add_distrib]
  rw [two_mul]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (Equiv.sum_comp (Equiv.addRight (Pi.single j 1 : Site d L)) fun x =>
    (v x - v (x + Pi.single j (-1))) ^ 2).symm.trans (Finset.sum_congr rfl fun x _ => ?_)
  have : x + Pi.single j 1 + Pi.single j (-1) = x := by
    rw [add_assoc, ← Pi.single_add, add_neg_cancel, Pi.single_zero, add_zero]
  rw [Equiv.coe_addRight, this]

lemma sum_adj_one_le : (∑ x : Site d L, ∑ y, if (torusGraph d L).Adj x y then (1 : ℝ) else 0) ≤
    2 * d * (L : ℝ) ^ d := by
  have h1 : ∀ x : Site d L, (∑ y, if (torusGraph d L).Adj x y then (1 : ℝ) else 0) ≤ 2 * d := by
    intro x
    refine (sum_adj_le x (g := fun _ => (1 : ℝ)) fun _ => zero_le_one).trans (le_of_eq ?_)
    simp; ring
  refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, card_site, nsmul_eq_mul]
  push_cast; ring

/-- Localization error of the partition. -/
lemma sum_loc_error (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) (hnL : n ≤ L) {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    {v : Site d L → ℝ} (hv : ∀ x, 0 ≤ v x) :
    (∑ x, ∑ y, if (torusGraph d L).Adj x y then
      (∑ Q, (alpha n ε K v Q x - alpha n ε K v Q y) ^ 2) / 2 * (v x * v y) else 0) ≤
      7 ^ d * Real.pi ^ 2 * d * (torEnergy v / K ^ 2 + ε ^ 2 * (L : ℝ) ^ d / (n : ℝ) ^ 2) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hE : 0 ≤ torEnergy v :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  set c : ℝ := 7 ^ d * (Real.pi ^ 2 / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  calc _ ≤ ∑ x : Site d L, ∑ y, (c / K ^ 2 * (if (torusGraph d L).Adj x y then (v x - v y) ^ 2 else 0) +
        c * (ε ^ 2 / (n : ℝ) ^ 2) * if (torusGraph d L).Adj x y then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs with h
        · refine (sum_alpha_step hn hnL hε hK hv h).trans (le_of_eq ?_)
          rw [← hc]; ring
        · simp
    _ = c / K ^ 2 * (∑ x, ∑ y, if (torusGraph d L).Adj x y then (v x - v y) ^ 2 else 0) +
        c * (ε ^ 2 / (n : ℝ) ^ 2) *
          ∑ x : Site d L, ∑ y, if (torusGraph d L).Adj x y then (1 : ℝ) else 0 := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ c / K ^ 2 * (2 * torEnergy v) + c * (ε ^ 2 / (n : ℝ) ^ 2) * (2 * d * (L : ℝ) ^ d) := by
        gcongr
        · exact sum_adj_diff_le v
        · exact sum_adj_one_le
    _ = 7 ^ d * Real.pi ^ 2 * (1 * (torEnergy v / K ^ 2)) +
        7 ^ d * Real.pi ^ 2 * (d * (ε ^ 2 * (L : ℝ) ^ d / (n : ℝ) ^ 2)) := by rw [hc]; ring
    _ ≤ 7 ^ d * Real.pi ^ 2 * (d * (torEnergy v / K ^ 2)) +
        7 ^ d * Real.pi ^ 2 * (d * (ε ^ 2 * (L : ℝ) ^ d / (n : ℝ) ^ 2)) := by gcongr
    _ = _ := by ring

/-! ### The branches on the torus -/

section Branches

variable {n : ℕ} {ε K : ℝ} (φ : TJConf (Site d L) → ℂ)

/-- The event around a cell fails rarely: a vacancy must sit near the cell where the amplitude is below
`ε`. -/
lemma fail_le (hn : 1 ≤ n) (hnL : n ≤ L) (hε : 0 < ε) (hK : 0 < K) (Q : Fin d → Fin (L + 1)) :
    ∑ F with Q ∈ F, nsq (loc (alpha n ε K (vacAmp φ)) F φ) ≤ (7 * (n : ℝ)) ^ d * ε ^ 2 := by
  classical
  refine (sum_nsq_loc_mem (alpha_isAngle n ε K (vacAmp φ)) Q φ).trans ?_
  have h1 : ∀ x : Site d L, Real.sin (alpha n ε K (vacAmp φ) Q x) ^ 2 *
      (∑ η : TJConf (Site d L), if η x = none then ‖φ η‖ ^ 2 else 0) ≤ if gam n Q x ≠ 0 then ε ^ 2 else 0 := by
    intro x
    have h0 : 0 ≤ vacProb x φ := Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
    change _ * vacProb x φ ≤ _
    by_cases hx : gam n Q x = 0
    · simp [alpha, hx]
    rw [ite_eq_left hx]
    rcases le_or_gt ε (vacAmp φ x) with h | h
    · rw [alpha, tau_high hε hK h, mul_zero, mul_zero, Real.sin_zero]
      have := sq_nonneg ε
      simpa using this
    · have h2 : vacProb x φ ≤ ε ^ 2 := by
        rw [← Real.sq_sqrt h0]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h.le 2
      calc _ ≤ 1 * vacProb x φ := by gcongr; exact Real.sin_sq_le_one _
        _ ≤ _ := by rw [one_mul]; exact h2
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast card_gam_supp hn hnL Q

lemma cellSinglets_nonneg (l : ℕ) (i : Fin d → Fin (L + 1)) (ψ : TJConf (Site d L) → ℂ) :
    0 ≤ cellSinglets l i ψ :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    split_ifs; exacts [sngl_nonneg _ _ _, le_rfl])

lemma sum_cellSinglets_loc {α : (Fin d → Fin (L + 1)) → Site d L → ℝ} (hα : ∀ Q, IsAngle (α Q)) (l : ℕ)
    (i : Fin d → Fin (L + 1)) : ∑ F, cellSinglets l i (loc α F φ) = cellSinglets l i φ := by
  unfold cellSinglets
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · exact sum_sngl_loc hα φ x y
  · simp

/-- The singlets inside the other cells stay. -/
lemma sum_compl_cellSinglets_le (l : ℕ) (I : Finset (Fin d → Fin (L + 1))) (ψ : TJConf (Site d L) → ℂ) :
    ∑ i ∈ Iᶜ, cellSinglets l i ψ ≤ 1 / 2 * ∑ x, ∑ y,
      if (torusGraph d L).Adj x y ∧ ¬torCell l x ∈ I ∧ ¬torCell l y ∈ I then sngl x y ψ else 0 := by
  classical
  unfold cellSinglets
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  have h0 := sngl_nonneg x y ψ
  by_cases h : (torusGraph d L).Adj x y ∧ torCell l y = torCell l x ∧ torCell l x ∉ I
  · obtain ⟨h1, h2, h3⟩ := h
    rw [Finset.sum_eq_single (torCell l x)]
    · simp [h1, h2, h3]
    · intro i _ hi
      exact ite_eq_right fun h => hi h.2.1.symm
    · intro h; exact absurd (Finset.mem_compl.mpr h3) h
  · rw [Finset.sum_eq_zero]
    · split_ifs; exacts [h0, le_rfl]
    · intro i hi
      refine ite_eq_right fun h' => h ⟨h'.1, h'.2.2.trans h'.2.1.symm, ?_⟩
      rw [h'.2.1]
      exact Finset.mem_compl.mp hi

/-- Energy balance of one branch: the cells in `I` are free of vacancies and get new spins. -/
lemma branch_energy {l q h : ℕ} (hq : 1 ≤ q) (hε : 0 < ε) (hK : 0 < K) {J : ℝ} (hJ : 0 ≤ J)
    (hφ : SuppOn (fun η => (holes η).card = h) φ) (F I : Finset (Fin d → Fin (L + 1)))
    (hI : ∀ i ∈ I, mac l q i ∉ F ∧ ∀ x : Site d L, torCell l x = i → vacAmp φ x ≤ ε * Real.exp (-K))
    {D : TJConf (Site d L) → ℝ} (hD : SuppOn (fun η => holes η = ∅) D) (hD1 : nsq D = 1) {M : ℝ}
    (hM : M ≤ 1 / 2 * ∑ x, ∑ y, if (torusGraph d L).Adj x y ∧ torCell l x ∈ I ∧ torCell l y ∈ I then
      sngl x y D else 0) :
    eTJ (torusGraph d L) J h * nsq (loc (alpha (l * q) ε K (vacAmp φ)) F φ) ≤
      qf (tjHopMat (stdSign _) (torusGraph d L)) (loc (alpha (l * q) ε K (vacAmp φ)) F φ) -
        J * (nsq (loc (alpha (l * q) ε K (vacAmp φ)) F φ) * M +
          ∑ i ∈ Iᶜ, cellSinglets l i (loc (alpha (l * q) ε K (vacAmp φ)) F φ)) := by
  classical
  set ψ := loc (alpha (l * q) ε K (vacAmp φ)) F φ with hψ
  have h1 : SuppOn (fun η => ∀ x, torCell l x ∈ I → η x ≠ none) ψ := by
    intro η hη
    simp only [not_forall] at hη
    obtain ⟨x, hx, hn⟩ := hη
    obtain ⟨h2, h3⟩ := hI _ hx
    rw [mac_torCell hq] at h2
    have h4 : alpha (l * q) ε K (vacAmp φ) (torCell (l * q) x) x = Real.pi / 2 := by
      rw [alpha, gam_self, tau_low hε hK (h3 x rfl), one_mul, mul_one]
    rw [hψ, loc, branch_eq_zero h2 h4 (not_not.mp hn), zero_smul]
  have h2 : SuppOn (fun η => (holes η).card = h) ψ := fun η hη => by
    rw [hψ, loc, hφ η hη, smul_zero]
  refine (replace_energy (fun x => torCell l x ∈ I) (torusGraph d L) hJ hD hD1 h1 h2).trans ?_
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hJ) _
  · exact mul_le_mul_of_nonneg_left hM (nsq_nonneg _)
  · exact sum_compl_cellSinglets_le l I ψ

end Branches

lemma sum_cellCard_le (l : ℕ) (I : Finset (Fin d → Fin (L + 1))) :
    ∑ i ∈ I, (cellCard d L l i : ℝ) ≤ (L : ℝ) ^ d := by
  have h1 : ∑ i, cellCard d L l i = L ^ d := by
    rw [← card_site d L, ← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_univ (torCell l x)).symm
  calc ∑ i ∈ I, (cellCard d L l i : ℝ) ≤ ∑ i, (cellCard d L l i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    _ = _ := by exact_mod_cast h1

/-- The variational test with all error terms explicit. `Low` is any set of cells on which the vacancy
amplitude is at most `ε e^{-K}`. -/
theorem cutoff_core (hd : 1 ≤ d) {l q h : ℕ} (hl : 1 ≤ l) (hq : 1 ≤ q) (hL : l * q ≤ L) {J ε K C₁ C₂ : ℝ}
    (hJ : 0 ≤ J) (hε : 0 < ε) (hK : 0 < K) (hC₁ : 0 ≤ C₁) (ha : 0 ≤ exchangeDensity d)
    {φ : TJConf (Site d L) → ℂ} (hφ : SuppOn (fun η => (holes η).card = h) φ) (h1 : nsq φ = 1)
    (hcell : ∀ I : Finset (Fin d → Fin (L + 1)),
      ∃ D : TJConf (Site d L) → ℝ, SuppOn (fun η => holes η = ∅) D ∧ nsq D = 1 ∧
        ∑ i ∈ I, (exchangeDensity d - C₁ / l) * cellCard d L l i ≤
          1 / 2 * ∑ x, ∑ y, if (torusGraph d L).Adj x y ∧ torCell l x ∈ I ∧ torCell l y ∈ I then
            sngl x y D else 0)
    (hbonds : qf (exchangeMat (torusGraph d L)) φ ≤ ∑ i, cellSinglets l i φ + C₂ * (L : ℝ) ^ d / l)
    (Low : Finset (Fin d → Fin (L + 1)))
    (hLow : ∀ i ∈ Low, ∀ x : Site d L, torCell l x = i → vacAmp φ x ≤ ε * Real.exp (-K)) :
    J * ∑ i ∈ Low, (exchangeDensity d * cellCard d L l i - cellSinglets l i φ) ≤
      (qf (tjMat (stdSign _) (torusGraph d L) J) φ - eTJ (torusGraph d L) J h) +
        7 ^ d * Real.pi ^ 2 * d *
          (torEnergy (vacAmp φ) / K ^ 2 + ε ^ 2 * (L : ℝ) ^ d / ((l * q : ℕ) : ℝ) ^ 2) +
        J * ((C₁ + C₂) * (L : ℝ) ^ d / l +
          exchangeDensity d * ((7 * ((l * q : ℕ) : ℝ)) ^ d * ε ^ 2) * (L : ℝ) ^ d) := by
  classical
  set a := exchangeDensity d with ha'
  set α := alpha (l * q) ε K (vacAmp φ) with hαdef
  have hα : ∀ Q, IsAngle (α Q) := alpha_isAngle _ _ _ _
  have hn : 1 ≤ l * q := Nat.mul_pos hl hq
  set f : ℝ := (7 * ((l * q : ℕ) : ℝ)) ^ d * ε ^ 2 with hf
  set w : (Fin d → Fin (L + 1)) → ℝ := fun i => (a - C₁ / l) * cellCard d L l i with hw
  let I : Finset (Fin d → Fin (L + 1)) → Finset (Fin d → Fin (L + 1)) := fun F =>
    Low.filter fun i => mac l q i ∉ F
  -- the energy balance of every branch
  have hbranch : ∀ F, eTJ (torusGraph d L) J h * nsq (loc α F φ) ≤
      qf (tjHopMat (stdSign _) (torusGraph d L)) (loc α F φ) -
        J * (nsq (loc α F φ) * ∑ i ∈ I F, w i + ∑ i ∈ (I F)ᶜ, cellSinglets l i (loc α F φ)) := by
    intro F
    obtain ⟨D, hD, hD1, hM⟩ := hcell (I F)
    refine branch_energy φ hq hε hK hJ hφ F (I F) (fun i hi => ?_) hD hD1 hM
    obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hi
    exact ⟨h3, hLow i h2⟩
  have hsum := Finset.sum_le_sum fun F (_ : F ∈ Finset.univ) => hbranch F
  rw [← Finset.mul_sum, sum_nsq_loc hα, h1, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib] at hsum
  -- localization error
  have hhop := sum_qf_loc hα (stdSign _) (torusGraph d L) φ
  have herr := sum_loc_error hd hn hL hε hK (v := vacAmp φ) fun x => Real.sqrt_nonneg _
  have hhop' : ∑ F, qf (tjHopMat (stdSign _) (torusGraph d L)) (loc α F φ) ≤
      qf (tjHopMat (stdSign _) (torusGraph d L)) φ + 7 ^ d * Real.pi ^ 2 * d *
          (torEnergy (vacAmp φ) / K ^ 2 + ε ^ 2 * (L : ℝ) ^ d / ((l * q : ℕ) : ℝ) ^ 2) :=
    hhop.trans (add_le_add le_rfl herr)
  -- the new singlets
  have hnew : ∑ i ∈ Low, (a * cellCard d L l i - C₁ / l * cellCard d L l i - a * f * cellCard d L l i) ≤
      ∑ F, nsq (loc α F φ) * ∑ i ∈ I F, w i := by
    have h2 : ∑ F, nsq (loc α F φ) * ∑ i ∈ I F, w i =
        ∑ i ∈ Low, w i * ∑ F, if mac l q i ∉ F then nsq (loc α F φ) else 0 := by
      simp_rw [I, Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun F _ => ?_
      split_ifs <;> ring
    rw [h2]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 : (∑ F, if mac l q i ∉ F then nsq (loc α F φ) else 0) =
        1 - ∑ F with mac l q i ∈ F, nsq (loc α F φ) := by
      rw [← h1, ← sum_nsq_loc hα φ, Finset.sum_filter, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun F _ => by by_cases hm : mac l q i ∈ F <;> simp [hm]
    have h4 : ∑ F with mac l q i ∈ F, nsq (loc α F φ) ≤ f := fail_le φ hn hL hε hK _
    have h5 : 0 ≤ ∑ F with mac l q i ∈ F, nsq (loc α F φ) := Finset.sum_nonneg fun F _ => nsq_nonneg _
    rw [h3]
    set z := ∑ F with mac l q i ∈ F, nsq (loc α F φ)
    have h6 : (0 : ℝ) ≤ cellCard d L l i := Nat.cast_nonneg _
    have h7 : 0 ≤ C₁ / l := by positivity
    have h8 := mul_nonneg (mul_nonneg h7 h6) h5
    have h9 := mul_le_mul_of_nonneg_left h4 (mul_nonneg ha h6)
    simp only [hw]
    nlinarith
  -- the old singlets
  have hold : ∑ i, cellSinglets l i φ - ∑ i ∈ Low, cellSinglets l i φ ≤
      ∑ F, ∑ i ∈ (I F)ᶜ, cellSinglets l i (loc α F φ) := by
    have h2 : ∀ F, ∑ i ∈ Lowᶜ, cellSinglets l i (loc α F φ) ≤ ∑ i ∈ (I F)ᶜ, cellSinglets l i (loc α F φ) :=
      fun F => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.compl_subset_compl.mpr (Finset.filter_subset _ _)) fun i _ _ => cellSinglets_nonneg l i _
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun F _ => h2 F)
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => sum_cellSinglets_loc φ hα l i,
      ← Finset.sum_add_sum_compl Low]
    ring
  have hcard := sum_cellCard_le (d := d) (L := L) l Low
  have hcoef : 0 ≤ C₁ / l + a * f := by positivity
  have hcard' := mul_le_mul_of_nonneg_left hcard hcoef
  have hnew' : a * ∑ i ∈ Low, (cellCard d L l i : ℝ) -
      (C₁ / l + a * f) * ∑ i ∈ Low, (cellCard d L l i : ℝ) ≤ ∑ F, nsq (loc α F φ) * ∑ i ∈ I F, w i := by
    refine le_trans (le_of_eq ?_) hnew
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hkey : ∑ i ∈ Low, (a * cellCard d L l i - cellSinglets l i φ) ≤
      (∑ F, nsq (loc α F φ) * ∑ i ∈ I F, w i + ∑ F, ∑ i ∈ (I F)ᶜ, cellSinglets l i (loc α F φ)) -
        qf (exchangeMat (torusGraph d L)) φ + ((C₁ + C₂) * (L : ℝ) ^ d / l + a * f * (L : ℝ) ^ d) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have e : (C₁ + C₂) * (L : ℝ) ^ d / l + a * f * (L : ℝ) ^ d =
        (C₁ / l + a * f) * (L : ℝ) ^ d + C₂ * (L : ℝ) ^ d / l := by ring
    rw [e]
    linarith
  have hkey' := mul_le_mul_of_nonneg_left hkey hJ
  rw [qf_tjMat_split]
  rw [mul_add, mul_sub] at hkey'
  linarith

end HubbardCoexistence.Phys.PhaseCutoff
