-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Exclusion
public import HubbardCoexistence.Phys.Plaquette
public import HubbardCoexistence.Phys.Bridge
public import HubbardCoexistence.Phys.Crossover.Singlet
public import HubbardCoexistence.Phys.Crossover.Bonds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Proposition 3.2: the inputs to the crossover lower bound -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

namespace Crossover

lemma dim_two_le (d : Dim) : 2 ≤ d.toNat := by cases d <;> simp [Dim.toNat]

lemma dim_toReal (d : Dim) : d.toReal = (d.toNat : ℝ) := by cases d <;> simp [Dim.toReal, Dim.toNat]

section Boxes

variable {d L : ℕ} [NeZero L] {q : ℕ}

/-- Boxes containing a vacancy. -/
def hitCells (q : ℕ) (X : Finset (Site d L)) : Finset (Fin d → ℕ) := X.image (cell q)

omit [NeZero L] in
lemma hitCells_subset (hq : 1 ≤ q) (hqL : q ≤ L) (X : Finset (Site d L)) :
    hitCells q X ⊆ cells d L q := by
  intro B hB
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hB
  exact cell_mem_cells hq hqL x

/-- Number of vacancies in boxes with at least two of them. -/
def crowded (q : ℕ) (η : TJConf (Site d L)) : ℕ :=
  ∑ B ∈ cells d L q, if 2 ≤ boxHoles (corner L q B) (sides L q B) η then
    boxHoles (corner L q B) (sides L q B) η else 0

lemma card_holes_le (hq : 1 ≤ q) (hqL : q ≤ L) (η : TJConf (Site d L)) :
    (holes η).card ≤ (hitCells q (holes η)).card + crowded q η := by
  classical
  have h1 : (hitCells q (holes η)).card =
      ∑ B ∈ cells d L q, if B ∈ hitCells q (holes η) then 1 else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hitCells_subset hq hqL _)]
    simp
  rw [h1, crowded, ← sum_boxHoles hq hqL η, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun B hB => ?_
  by_cases h2 : 2 ≤ boxHoles (corner L q B) (sides L q B) η
  · simp [h2]
  · by_cases h0 : boxHoles (corner L q B) (sides L q B) η = 0
    · simp [h0]
    · have h3 : B ∈ hitCells q (holes η) := by
        rw [boxHoles_eq hq hB] at h0
        obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp h0
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_image.mpr ⟨x, hx1, hx2⟩
      simp only [h2, h3, ite_true, ite_false]
      omega

end Boxes

/-- Lemma 2.1 summed over the boxes. -/
lemma crowded_le (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (s : SignRule (Site d L)) (q : ℕ) (ψ : TJConf (Site d L) → ℝ),
      3 ≤ L → 1 ≤ q → q ≤ L →
      ∑ η, (crowded q η : ℝ) * ‖ψ η‖ ^ 2 ≤ C * (q : ℝ) ^ 2 * kin s (torusGraph d L) ψ := by
  obtain ⟨c, hc, h⟩ := box_exclusion (H := ℝ) d 2 hd
  refine ⟨4 / c, by positivity, fun L _ s q ψ hL hq hqL => ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ∀ B ∈ cells d L q, ∑ η, (if 2 ≤ boxHoles (corner L q B) (sides L q B) η then
      (boxHoles (corner L q B) (sides L q B) η : ℝ) else 0) * ‖ψ η‖ ^ 2 ≤
      4 / c * (q : ℝ) ^ 2 * kinBox s (corner L q B) (sides L q B) ψ := by
    intro B hB
    have hb := fun j => cellLen_bounds hq (mem_cells.mp hB j)
    have h2 := h L s (corner L q B) (sides L q B) (2 * q) ψ
      (fun j => ⟨by have := (hb j).1; simp only [sides]; omega,
        by have := (hb j).2.2; simp only [sides]; omega, (hb j).2.1⟩)
      (fun i j => by have := (hb i).2.1; have := (hb j).1; simp only [sides]; omega)
    push_cast at h2
    set S := ∑ η, (if 2 ≤ boxHoles (corner L q B) (sides L q B) η then
      (boxHoles (corner L q B) (sides L q B) η : ℝ) else 0) * ‖ψ η‖ ^ 2
    calc S = 4 / c * (q : ℝ) ^ 2 * (c / (2 * q) ^ 2 * S) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc ∑ η, (crowded q η : ℝ) * ‖ψ η‖ ^ 2
      = ∑ B ∈ cells d L q, ∑ η, (if 2 ≤ boxHoles (corner L q B) (sides L q B) η then
        (boxHoles (corner L q B) (sides L q B) η : ℝ) else 0) * ‖ψ η‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [← Finset.sum_mul, crowded]
        push_cast
        rfl
    _ ≤ ∑ B ∈ cells d L q, 4 / c * (q : ℝ) ^ 2 * kinBox s (corner L q B) (sides L q B) ψ :=
        Finset.sum_le_sum h1
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_kinBox_le hL hq hqL s ψ) (by positivity)

/-- The box side used in `kin_density_lower`. -/
lemma exists_side {d L h : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hh : 2 ≤ h) (hhL : h ≤ L ^ d) :
    ∃ q, 1 ≤ q ∧ q ≤ L ∧ 2 * L ^ d ≤ h * q ^ d ∧ h * q ^ d ≤ 4 ^ d * L ^ d := by
  classical
  have hex : ∃ q, 2 * L ^ d ≤ h * q ^ d := ⟨L, Nat.mul_le_mul_right _ hh⟩
  have hLd : 1 ≤ L ^ d := Nat.one_le_pow _ _ hL
  obtain ⟨q, hq, hmin⟩ : ∃ q, 2 * L ^ d ≤ h * q ^ d ∧ ∀ p < q, ¬2 * L ^ d ≤ h * p ^ d :=
    ⟨Nat.find hex, Nat.find_spec hex, fun p hp => Nat.find_min hex hp⟩
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | h0
    · rw [zero_pow (by omega)] at hq; omega
    · exact h0
  refine ⟨q, hq1, ?_, hq, ?_⟩
  · by_contra hlt
    exact hmin L (by omega) (Nat.mul_le_mul_right _ hh)
  · rcases Nat.eq_or_lt_of_le hq1 with rfl | h2
    · rw [one_pow, mul_one]
      exact hhL.trans (Nat.le_mul_of_pos_left _ (by positivity))
    · have h3 := hmin (q - 1) (by omega)
      have h4 : q ^ d ≤ 2 ^ d * (q - 1) ^ d := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d
      have h5 : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      calc h * q ^ d ≤ h * (2 ^ d * (q - 1) ^ d) := Nat.mul_le_mul_left _ h4
        _ = 2 ^ d * (h * (q - 1) ^ d) := by ring
        _ ≤ 2 ^ d * (2 * L ^ d) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ d * 2 * L ^ d := by ring
        _ ≤ 2 ^ d * 2 ^ d * L ^ d := by gcongr
        _ = 4 ^ d * L ^ d := by rw [← mul_pow]; norm_num

lemma density_rpow_le {d L h q : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hle : h * q ^ d ≤ 4 ^ d * L ^ d) :
    ((h : ℝ) / (L ^ d : ℕ)) ^ ((2 : ℝ) / d) * (q : ℝ) ^ 2 ≤ 16 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hLd : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos (by omega)
  have key : ∀ a : ℝ, 0 ≤ a → (a ^ d) ^ ((2 : ℝ) / d) = a ^ 2 := by
    intro a ha
    rw [← Real.rpow_natCast a d, ← Real.rpow_mul ha, mul_div_cancel₀ _ hd0.ne']
    exact Real.rpow_natCast a 2
  rw [← key q (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  have h1 : (h : ℝ) / (L ^ d : ℕ) * (q : ℝ) ^ d ≤ 4 ^ d := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hLd]
    exact_mod_cast hle
  calc _ ≤ ((4 : ℝ) ^ d) ^ ((2 : ℝ) / d) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = 16 := by rw [key 4 (by norm_num)]; norm_num

lemma weight_ge_of_supp {V : Type*} [Fintype V] [DecidableEq V] {h : ℕ} {ψ : TJConf V → ℝ}
    (hψ : SuppOn (fun η => (holes η).card = h) ψ) (w : TJConf V → ℝ) {c : ℝ}
    (hw : ∀ η, (holes η).card = h → c ≤ w η) : c * nsq ψ ≤ ∑ η, w η * ‖ψ η‖ ^ 2 := by
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases hη : (holes η).card = h
  · exact mul_le_mul_of_nonneg_right (hw η hη) (by positivity)
  · simp [hψ η hη]

end Crossover

/-- Box partition and Lemma 2.1. -/
theorem kin_density_lower (d : Dim) : ∃ c : ℝ, 0 < c ∧
    ∀ (L : ℕ) [NeZero L] (s : SignRule (Site d.toNat L)) (h : ℕ) (ψ : TJConf (Site d.toNat L) → ℝ),
      IsEvenTorusSize L → 2 ≤ h → SuppOn (fun η => (holes η).card = h) ψ →
      c * h * holeDensity d L h ^ ((2 : ℝ) / d.toReal) * nsq ψ ≤
        kin s (torusGraph d.toNat L) ψ := by
  obtain ⟨C, hC, hcr⟩ := Crossover.crowded_le d.toNat (Crossover.dim_two_le d)
  have hd := Crossover.dim_two_le d
  refine ⟨1 / (32 * C), by positivity, fun L _ s h ψ hL hh hψ => ?_⟩
  have hK := Crossover.kin_nonneg s (torusGraph d.toNat L) ψ
  by_cases hhL : h ≤ L ^ d.toNat
  · obtain ⟨q, hq1, hqL, hq2, hq3⟩ := Crossover.exists_side (by omega) (by have := hL.1; omega) hh hhL
    have h1 := hcr L s q ψ (by have := hL.1; omega) hq1 hqL
    have hbox : 2 * (L / q) ^ d.toNat ≤ h := by
      have h2 : (L / q) ^ d.toNat * q ^ d.toNat ≤ L ^ d.toNat := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (Nat.div_mul_le_self L q) _
      refine Nat.le_of_mul_le_mul_right (c := q ^ d.toNat) ?_ (by positivity)
      calc 2 * (L / q) ^ d.toNat * q ^ d.toNat = 2 * ((L / q) ^ d.toNat * q ^ d.toNat) := by ring
        _ ≤ 2 * L ^ d.toNat := Nat.mul_le_mul_left _ h2
        _ ≤ _ := hq2
    have h3 : (h / 2 : ℝ) * nsq ψ ≤ ∑ η, (Crossover.crowded q η : ℝ) * ‖ψ η‖ ^ 2 := by
      refine Crossover.weight_ge_of_supp hψ _ fun η hη => ?_
      have h4 := Crossover.card_holes_le hq1 hqL η
      have h5 := Finset.card_le_card (Crossover.hitCells_subset hq1 hqL (holes η))
      rw [Crossover.card_cells] at h5
      have h6 : h ≤ 2 * Crossover.crowded q η := by omega
      have h7 : (h : ℝ) ≤ 2 * Crossover.crowded q η := by exact_mod_cast h6
      linarith
    have h8 := Crossover.density_rpow_le (by omega) (by have := hL.1; omega) hq3
    rw [Crossover.dim_toReal, holeDensity, torusSites]
    set δ := ((h : ℝ) / (L ^ d.toNat : ℕ)) ^ ((2 : ℝ) / d.toNat)
    have hδ : 0 ≤ δ := by positivity
    have h9 : (h / 2 : ℝ) * nsq ψ * δ ≤ 16 * C * kin s (torusGraph d.toNat L) ψ := by
      calc (h / 2 : ℝ) * nsq ψ * δ ≤ C * (q : ℝ) ^ 2 * kin s (torusGraph d.toNat L) ψ * δ :=
            mul_le_mul_of_nonneg_right (h3.trans h1) hδ
        _ = C * kin s (torusGraph d.toNat L) ψ * (δ * (q : ℝ) ^ 2) := by ring
        _ ≤ C * kin s (torusGraph d.toNat L) ψ * 16 := mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = _ := by ring
    calc 1 / (32 * C) * h * δ * nsq ψ = 1 / (16 * C) * ((h / 2 : ℝ) * nsq ψ * δ) := by
          field_simp; ring
      _ ≤ 1 / (16 * C) * (16 * C * kin s (torusGraph d.toNat L) ψ) :=
          mul_le_mul_of_nonneg_left h9 (by positivity)
      _ = kin s (torusGraph d.toNat L) ψ := by field_simp
  · have h0 : ψ = 0 := by
      funext η
      refine hψ η fun hη => hhL ?_
      rw [← hη]
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      simp [Site]
    subst h0
    simpa [nsq] using hK

/-- Largest exchange sum `A(Λ)` of the undoped torus. -/
def maxExchange (d L : ℕ) [NeZero L] : ℝ :=
  -bot (fun η' η => -exchangeMat (torusGraph d L) η' η) fun η => (holes η).card = 0

namespace Crossover

section Sector

variable {d L : ℕ} [NeZero L] {q : ℕ}

open Classical in
/-- Left side of Lemma 3.1. -/
def nearSinglets (b : ℕ) (ψ : TJConf (Site d L) → ℝ) : ℝ :=
  ∑ x : Site d L, ∑ i : Site d L, ∑ j : Site d L,
    (if (torusGraph d L).Adj i j ∧ Near b x i ∧ Near b x j then
      singletIn i j (fun η => η x = none) ψ else 0)

lemma sum_holePart_nearSinglets (b : ℕ) (ψ : TJConf (Site d L) → ℝ) :
    ∑ X, nearSinglets b (holePart X ψ) = nearSinglets b ψ := by
  classical
  unfold nearSinglets
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact sum_holePart_singletIn i j _ ψ
  · simp

/-- Bonds inside the boxes hit by `X` are seen by Lemma 3.1. -/
lemma inside_le (hq : 1 ≤ q) (hqL : q ≤ L) (X : Finset (Site d L)) (ψ : TJConf (Site d L) → ℝ) :
    (∑ i, ∑ j, if (torusGraph d L).Adj i j ∧ cell q i ∈ hitCells q X ∧ cell q j = cell q i then
      sngl i j (holePart X ψ) else 0) ≤ nearSinglets (2 * q) (holePart X ψ) := by
  classical
  unfold nearSinglets
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have hnn : ∀ x : Site d L, 0 ≤ if (torusGraph d L).Adj i j ∧ Near (2 * q) x i ∧ Near (2 * q) x j then
      singletIn i j (fun η => η x = none) (holePart X ψ) else 0 := fun x => by
    split_ifs
    exacts [singletIn_nonneg _ _ _ _, le_rfl]
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp h2
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ x))
    rw [ite_eq_left ⟨h1, near_of_cell hq hqL hxi, near_of_cell hq hqL (hxi.trans h3.symm)⟩,
      sngl_holePart_eq hx]
  · exact Finset.sum_nonneg fun x _ => hnn x

lemma boundary_sngl_le (hq : 1 ≤ q) {Y : Finset (Fin d → ℕ)} (hY : Y ⊆ cells d L q)
    (ψ : TJConf (Site d L) → ℝ) :
    (∑ i, ∑ j, if (torusGraph d L).Adj i j ∧ cell q i ∈ Y ∧ cell q j ≠ cell q i then
      sngl i j ψ else 0) ≤ Y.card * (2 * d * (2 * q) ^ (d - 1)) * nsq ψ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_boundary_le hq hY) (nsq_nonneg ψ))
  simp_rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · simpa using sngl_le_nsq i j ψ
  · simp

lemma sngl_symm {V : Type*} [Fintype V] [DecidableEq V] (i j : V) (ψ : TJConf V → ℝ) :
    sngl i j ψ = sngl j i ψ := by
  unfold sngl swapAt
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Equiv.swap_comm]
  simp only [and_comm]

lemma boundary_sngl_le' (hq : 1 ≤ q) {Y : Finset (Fin d → ℕ)} (hY : Y ⊆ cells d L q)
    (ψ : TJConf (Site d L) → ℝ) :
    (∑ i, ∑ j, if (torusGraph d L).Adj i j ∧ cell q j ∈ Y ∧ cell q j ≠ cell q i then
      sngl i j ψ else 0) ≤ Y.card * (2 * d * (2 * q) ^ (d - 1)) * nsq ψ := by
  refine le_trans (le_of_eq ?_) (boundary_sngl_le hq hY ψ)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : ((torusGraph d L).Adj j i ∧ cell q i ∈ Y ∧ cell q i ≠ cell q j) ↔
      ((torusGraph d L).Adj i j ∧ cell q i ∈ Y ∧ cell q j ≠ cell q i) := by
    rw [(torusGraph d L).adj_comm j i, ne_comm]
  simp only [e, sngl_symm j i ψ]

/-- Dimer replacement for a fixed vacancy set. -/
lemma sector_bound (hd : 1 ≤ d) (hL : Even L) (hL2 : 2 ≤ L) (hq : 1 ≤ q) (hqL : q ≤ L)
    (hbig : (4 + 16 * d) * 2 ^ (d - 1) ≤ q) (X : Finset (Site d L)) (ψ : TJConf (Site d L) → ℝ) :
    (q : ℝ) ^ d / 8 * ((hitCells q X).card * nsq (holePart X ψ)) -
        (1 / 2) * nearSinglets (2 * q) (holePart X ψ) ≤
      maxExchange d L * nsq (holePart X ψ) - qf (exchangeMat (torusGraph d L)) (holePart X ψ) := by
  classical
  set Y := hitCells q X
  have hY : Y ⊆ cells d L q := hitCells_subset hq hqL X
  set φ := holePart X ψ
  have hφ : SuppOn (fun η => ∀ x ∈ holes η, cell q x ∈ Y) φ := by
    intro η hη
    refine ite_eq_right fun he => hη fun x hx => ?_
    exact Finset.mem_image_of_mem _ (he ▸ hx)
  let j₀ : Fin d := ⟨0, hd⟩
  have h1 := dimer_trial (torusGraph d L) (fun x => cell q x ∈ Y) (dimerLeft L q j₀ Y)
    (stepBy (j₀, true)) (stepBy_injective_left _).injOn (stepBy_not_mem_dimerLeft hL j₀ Y)
    (fun a ha => by
      obtain ⟨-, h1, -, h3⟩ := Finset.mem_filter.mp ha
      exact ⟨h1, h3 ▸ h1, adj_stepBy hL2 _ _⟩) hφ
  have h2 := card_dimerLeft hq j₀ hY
  have h3 := boundary_sngl_le hq hY φ
  have h4 := boundary_sngl_le' hq hY φ
  have h5 := inside_le hq hqL X ψ
  have hsplit : (∑ i, ∑ j, if (torusGraph d L).Adj i j then sngl i j φ else 0) ≤
      (∑ i, ∑ j, if (torusGraph d L).Adj i j ∧ ¬cell q i ∈ Y ∧ ¬cell q j ∈ Y then
        sngl i j φ else 0) +
      (∑ i, ∑ j, if (torusGraph d L).Adj i j ∧ cell q i ∈ Y ∧ cell q j ≠ cell q i then
        sngl i j φ else 0) +
      (∑ i, ∑ j, if (torusGraph d L).Adj i j ∧ cell q j ∈ Y ∧ cell q j ≠ cell q i then
        sngl i j φ else 0) +
      ∑ i, ∑ j, if (torusGraph d L).Adj i j ∧ cell q i ∈ Y ∧ cell q j = cell q i then
        sngl i j φ else 0 := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h0 := sngl_nonneg i j φ
    by_cases a1 : (torusGraph d L).Adj i j
    · by_cases a4 : cell q j = cell q i
      · by_cases a2 : cell q i ∈ Y <;> simp [a1, a2, a4]
      · by_cases a2 : cell q i ∈ Y <;> by_cases a3 : cell q j ∈ Y <;> simp [a1, a2, a3, a4, h0]
    · simp [a1]
  have hE := qf_exchangeMat (torusGraph d L) φ
  have hN := nsq_nonneg φ
  change _ ≤ maxEx (torusGraph d L) * nsq φ - _
  set K : ℝ := (2 * q : ℝ) ^ (d - 1)
  have hK : (4 + 16 * d) * K ≤ (q : ℝ) ^ d := by
    have hb : ((4 + 16 * d : ℝ) * 2 ^ (d - 1)) ≤ q := by exact_mod_cast hbig
    calc (4 + 16 * d) * K = (4 + 16 * d) * 2 ^ (d - 1) * (q : ℝ) ^ (d - 1) := by
          simp only [K, mul_pow]; ring
      _ ≤ q * (q : ℝ) ^ (d - 1) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (q : ℝ) ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]
  have hA : (Y.card : ℝ) * (q : ℝ) ^ d ≤ 2 * (dimerLeft L q j₀ Y).card + 2 * (Y.card * K) := by
    simp only [K]
    exact_mod_cast h2
  have hYN : 0 ≤ (Y.card : ℝ) * nsq φ := by positivity
  have hA' := mul_le_mul_of_nonneg_right hA hN
  have hK' := mul_le_mul_of_nonneg_right hK hYN
  rw [hE]
  nlinarith

end Sector

end Crossover

/-- Dimer replacement in boxes of side about `b`, with Lemmas 2.1 and 3.1. -/
theorem exchange_deficit_lower (d : Dim) : ∃ C₁ c C : ℝ, 0 < C₁ ∧ 0 < c ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (s : SignRule (Site d.toNat L)) (h b : ℕ)
      (ψ : TJConf (Site d.toNat L) → ℝ),
      IsEvenTorusSize L → C₁ ≤ b → C₁ * b ≤ L → 1 ≤ h → SuppOn (fun η => (holes η).card = h) ψ →
      c * (b : ℝ) ^ d.toNat * h * nsq ψ -
          C * (b : ℝ) ^ (d.toNat + 2) * kin s (torusGraph d.toNat L) ψ ≤
        maxExchange d.toNat L * nsq ψ - qf (exchangeMat (torusGraph d.toNat L)) ψ := by
  obtain ⟨C₀, hC₀, hcr⟩ := Crossover.crowded_le d.toNat (Crossover.dim_two_le d)
  obtain ⟨Cp, hCp, hpl⟩ := plaquette_transport (H := ℝ) d.toNat (Crossover.dim_two_le d)
  have hd := Crossover.dim_two_le d
  set D := d.toNat
  refine ⟨80 + (4 + 16 * D) * 2 ^ (D - 1), 1 / 8, C₀ / 8 + Cp * 2 ^ (D + 1), by positivity,
    by norm_num, by positivity, fun L _ s h b ψ hL hb hbL _ hψ => ?_⟩
  have hb1 : 80 + (4 + 16 * D) * 2 ^ (D - 1) ≤ b := by exact_mod_cast hb
  have hbL1 : (80 + (4 + 16 * D) * 2 ^ (D - 1)) * b ≤ L := by exact_mod_cast hbL
  have hbL2 : 80 * b ≤ L := (Nat.mul_le_mul_right b (Nat.le_add_right _ _)).trans hbL1
  have hsum : (b : ℝ) ^ D / 8 * ∑ η, ((Crossover.hitCells b (holes η)).card : ℝ) * ‖ψ η‖ ^ 2 -
      (1 / 2) * Crossover.nearSinglets (2 * b) ψ ≤
      maxExchange D L * nsq ψ - qf (exchangeMat (torusGraph D L)) ψ := by
    rw [← Crossover.sum_holePart_weight _ ψ, ← Crossover.sum_holePart_nearSinglets, ← Crossover.sum_holePart_nsq ψ,
      ← Crossover.sum_holePart_exchange _ ψ, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun X _ => ?_
    refine le_trans (le_of_eq ?_) (Crossover.sector_bound (q := b) (by omega) hL.2 (by have := hL.1; omega)
      (by omega) (by omega) (by omega) X ψ)
    congr 2
    unfold nsq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases hη : holes η = X
    · rw [hη]
    · simp [Crossover.holePart, hη]
  have h1 := hcr L s b ψ (by have := hL.1; omega) (by omega) (by omega)
  have h2 : Crossover.nearSinglets (2 * b) ψ ≤
      Cp * ((2 * b : ℕ) : ℝ) ^ (D + 2) * kin s (torusGraph D L) ψ :=
    hpl L s (2 * b) ψ (by omega) (by omega)
  have h3 : (h : ℝ) * nsq ψ ≤ ∑ η, (((Crossover.hitCells b (holes η)).card : ℝ) + Crossover.crowded b η) * ‖ψ η‖ ^ 2 := by
    refine Crossover.weight_ge_of_supp hψ _ fun η hη => ?_
    have := Crossover.card_holes_le (q := b) (by omega) (by omega) η
    rw [hη] at this
    exact_mod_cast this
  simp_rw [add_mul, Finset.sum_add_distrib] at h3
  have h4 : (b : ℝ) ^ D / 8 * (h * nsq ψ - C₀ * (b : ℝ) ^ 2 * kin s (torusGraph D L) ψ) ≤
      (b : ℝ) ^ D / 8 * ∑ η, ((Crossover.hitCells b (holes η)).card : ℝ) * ‖ψ η‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine le_trans ?_ hsum
  refine le_trans (le_of_eq ?_) (sub_le_sub h4 (mul_le_mul_of_nonneg_left h2 (by norm_num)))
  push_cast
  ring

end HubbardCoexistence.Phys
