-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseDefs
public import HubbardCoexistence.Phys.Measurement.Kinetic
public import HubbardCoexistence.Phys.Plaquette
import HubbardCoexistence.Phys.Measurement.Cells
import Mathlib

/-! # The exchange density of the cells of the torus as commuting operators -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.PhaseMeasure

open scoped BigOperators InnerProductSpace
open Measurement

variable {d L l : ℕ} [NeZero L]

/-! ### Cells -/

/-- The representative of a site in `[0, L)^d`. -/
def rep (x : Site d L) : Fin d → ℤ := fun j => ((x j).val : ℤ)

lemma rep_mem (x : Site d L) : rep x ∈ latBox (0 : Fin d → ℤ) fun _ => L :=
  Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr
    ⟨Int.natCast_nonneg _, by have := ZMod.val_lt (x j); simp only [rep, Pi.zero_apply, zero_add]; omega⟩

lemma cellCard_eq (i : Fin d → Fin (L + 1)) : cellCard d L l i = (cellSites d l L i).card := by
  refine Finset.card_bij (fun x _ => rep x) (fun x hx => ?_) (fun x _ y _ h => ?_) fun y hy => ?_
  · exact Finset.mem_filter.mpr ⟨rep_mem x, (Finset.mem_filter.mp hx).2⟩
  · funext j
    refine ZMod.val_injective L ?_
    have := congrFun h j
    simp only [rep] at this
    exact_mod_cast this
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
    have h3 : rep (fun j => (y j : ZMod L) : Site d L) = y := by
      funext j
      have h4 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp h1 j)
      simp only [Pi.zero_apply, zero_add] at h4
      simp only [rep]
      rw [ZMod.val_intCast, Int.emod_eq_of_lt h4.1 h4.2]
    refine ⟨fun j => (y j : ZMod L), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, h3⟩
    change cellOf l L (rep _) = i
    rw [h3, h2]

lemma cellCard_ge (hl : 1 ≤ l) (hlL : l ≤ L) (x : Site d L) :
    (l : ℝ) ^ d ≤ cellCard d L l (torCell l x) := by
  rw [cellCard_eq]
  exact_mod_cast cellSites_card hl hlL ⟨rep x, Finset.mem_filter.mpr ⟨rep_mem x, rfl⟩⟩

/-- Two sites of one cell are close. -/
lemma near_of_cell (hl : 1 ≤ l) (hlL : l ≤ L) {x u : Site d L} (h : torCell l u = torCell l x) :
    Near (2 * l) x u := by
  refine ⟨fun j => rep u j - rep x j, fun j => ?_, ?_⟩
  · exact cell_close hl hlL (rep_mem x) (rep_mem u) h j
  · funext j
    simp [rep]

/-! ### The cell operators -/

/-- Weights of the exchange density in the cell `i`, divided by `d`. -/
def torWt (d L l : ℕ) [NeZero L] (i : Fin d → Fin (L + 1)) (u v : Site d L) : ℝ :=
  if (torusGraph d L).Adj u v ∧ torCell l u = i ∧ torCell l v = i then
    1 / (2 * d * cellCard d L l i) else 0

/-- The exchange density in the cell `i`, divided by `d`. -/
def torOp (d L l : ℕ) [NeZero L] (i : Fin d → Fin (L + 1)) : Amp (Site d L) →L[ℂ] Amp (Site d L) :=
  exOp (torWt d L l i)

lemma torWt_nonneg (i : Fin d → Fin (L + 1)) (u v : Site d L) : 0 ≤ torWt d L l i u v := by
  unfold torWt; split_ifs <;> positivity

lemma torWt_le (hd : 1 ≤ d) (hl : 1 ≤ l) (hlL : l ≤ L) (i : Fin d → Fin (L + 1)) (u v : Site d L) :
    torWt d L l i u v ≤ 1 / (2 * d * (l : ℝ) ^ d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  unfold torWt
  split_ifs with h
  · have hc := cellCard_ge hl hlL u
    rw [h.2.1] at hc
    gcongr
  · positivity

lemma sum_torWt_le (i : Fin d → Fin (L + 1)) : ∑ u, ∑ v, torWt d L l i u v ≤ 1 := by
  set c : ℝ := (cellCard d L l i : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hK : 0 ≤ 1 / (2 * d * c) := by positivity
  have hrow : ∀ u : Site d L, ∑ v, torWt d L l i u v ≤
      (if torCell l u = i then (1 : ℝ) else 0) * (2 * d * (1 / (2 * d * c))) := by
    intro u
    by_cases hu : torCell l u = i
    · rw [ite_eq_left hu, one_mul]
      calc ∑ v, torWt d L l i u v
          ≤ ∑ v, if (torusGraph d L).Adj u v then 1 / (2 * d * c) else 0 := by
            refine Finset.sum_le_sum fun v _ => ?_
            unfold torWt
            split_ifs with h1 h2 h2
            · exact le_rfl
            · exact absurd h1.1 h2
            · exact hK
            · exact le_rfl
        _ = ((Finset.univ.filter fun v => (torusGraph d L).Adj u v).card : ℝ) * (1 / (2 * d * c)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast torus_degLe d L u) hK
    · rw [ite_eq_right hu, zero_mul]
      exact (Finset.sum_eq_zero fun v _ => ite_eq_right fun h => hu h.2.1).le
  have hcount : ∑ u : Site d L, (if torCell l u = i then (1 : ℝ) else 0) = c := by
    rw [hc, cellCard, Finset.card_filter]; push_cast; rfl
  refine (Finset.sum_le_sum fun u _ => hrow u).trans ?_
  rw [← Finset.sum_mul, hcount]
  calc c * (2 * d * (1 / (2 * d * c))) = (2 * d * c) / (2 * d * c) := by ring
    _ ≤ 1 := div_self_le_one _

lemma torOp_selfAdjoint (i : Fin d → Fin (L + 1)) : IsSelfAdjoint (torOp d L l i) :=
  exOp_selfAdjoint _

lemma torOp_comm (i j : Fin d → Fin (L + 1)) : Commute (torOp d L l i) (torOp d L l j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  refine exOp_comm_exOp fun x y u v h1 h2 => ?_
  have a : torCell l x = i ∧ torCell l y = i := by
    by_contra h; exact h1 (ite_eq_right fun e => h e.2)
  have b : torCell l u = j ∧ torCell l v = j := by
    by_contra h; exact h2 (ite_eq_right fun e => h e.2)
  have key : ∀ p q : Site d L, torCell l p = j → torCell l q = i → p ≠ q := by
    rintro p q hp hq rfl; exact hij (hq.symm.trans hp)
  exact ⟨key _ _ b.1 a.1, key _ _ b.1 a.2, key _ _ b.2 a.1, key _ _ b.2 a.2⟩

lemma torOp_nonneg (i : Fin d → Fin (L + 1)) (φ : Amp (Site d L)) :
    0 ≤ (⟪φ, torOp d L l i φ⟫_ℂ).re := by
  unfold torOp
  rw [re_inner_exOp]
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (torWt_nonneg i u v) (Crossover.sngl_nonneg _ _ _)

lemma torOp_le_one (i : Fin d → Fin (L + 1)) (φ : Amp (Site d L)) :
    (⟪φ, torOp d L l i φ⟫_ℂ).re ≤ ‖φ‖ ^ 2 := by
  unfold torOp
  rw [re_inner_exOp]
  calc _ ≤ ∑ u, ∑ v, torWt d L l i u v * ‖φ‖ ^ 2 := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (torWt_nonneg i u v)
        rw [norm_sq_eq]; exact Crossover.sngl_le_nsq _ _ _
    _ = (∑ u, ∑ v, torWt d L l i u v) * ‖φ‖ ^ 2 := by simp_rw [Finset.sum_mul]
    _ ≤ 1 * ‖φ‖ ^ 2 := mul_le_mul_of_nonneg_right (sum_torWt_le i) (by positivity)
    _ = _ := one_mul _

/-- The singlet number of a cell in terms of the cell operator. -/
lemma cellSinglets_eq (hd : 1 ≤ d) (i : Fin d → Fin (L + 1)) (φ : Amp (Site d L)) :
    cellSinglets l i (fun η => φ η) = d * cellCard d L l i * (⟪φ, torOp d L l i φ⟫_ℂ).re := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  unfold torOp cellSinglets
  rw [re_inner_exOp, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold torWt
  split_ifs with h
  · have hc : (cellCard d L l i : ℝ) ≠ 0 := by
      have : 0 < cellCard d L l i :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1⟩⟩
      exact_mod_cast this.ne'
    field_simp
  · simp

/-! ### The generators -/

/-- Weights of the generator with frequencies `a`. -/
def genWt (l : ℕ) {N : ℕ} (a : (Fin d → Fin (L + 1)) → ZMod N) (u v : Site d L) : ℝ :=
  ∑ i, ((a i).val : ℝ) * torWt d L l i u v

lemma gen_eq {N : ℕ} (a : (Fin d → Fin (L + 1)) → ZMod N) :
    gen (torOp d L l) a = exOp (genWt l a) := gen_exOp _ a

lemma genWt_nonneg {N : ℕ} (a : (Fin d → Fin (L + 1)) → ZMod N) (u v : Site d L) :
    0 ≤ genWt l a u v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (torWt_nonneg i u v)

lemma genWt_eq {N : ℕ} (a : (Fin d → Fin (L + 1)) → ZMod N) (u v : Site d L) :
    genWt l a u v = ((a (torCell l u)).val : ℝ) * torWt d L l (torCell l u) u v := by
  refine Finset.sum_eq_single _ (fun i _ hi => ?_) (by simp)
  have : torWt d L l i u v = 0 := ite_eq_right fun h => hi h.2.1.symm
  rw [this, mul_zero]

lemma genWt_zero {N : ℕ} (a : (Fin d → Fin (L + 1)) → ZMod N) (u v : Site d L)
    (h : ¬(torusGraph d L).Adj u v) : genWt l a u v = 0 := by
  rw [genWt_eq]
  have : torWt d L l (torCell l u) u v = 0 := ite_eq_right fun e => h e.1
  rw [this, mul_zero]

lemma genWt_le (hd : 1 ≤ d) (hl : 1 ≤ l) (hlL : l ≤ L) {N : ℕ} [NeZero N]
    (a : (Fin d → Fin (L + 1)) → ZMod N) (u v : Site d L) :
    genWt l a u v ≤ N * (1 / (2 * d * (l : ℝ) ^ d)) := by
  rw [genWt_eq]
  refine mul_le_mul ?_ (torWt_le hd hl hlL _ u v) (torWt_nonneg _ u v) (by positivity)
  exact_mod_cast (ZMod.val_lt _).le

/-- Transport along one pair changes the generator by at most `8 N / l ^ d`. -/
lemma gen_transport_le (hd : 1 ≤ d) (hl : 1 ≤ l) (hlL : l ≤ L) {N : ℕ} [NeZero N]
    (a : (Fin d → Fin (L + 1)) → ZMod N) (x y : Site d L) :
    ‖sw x y * gen (torOp d L l) a * sw x y - gen (torOp d L l) a‖ ≤ 8 * N / (l : ℝ) ^ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  rw [gen_eq]
  have key := norm_transport_le (torusGraph d L) (Δ := 2 * d) (torus_degLe d L) (w := genWt l a)
    (W := N * (1 / (2 * d * (l : ℝ) ^ d))) (by positivity) (genWt_nonneg a)
    (genWt_le hd hl hlL a) (genWt_zero a) x y
  refine key.trans (le_of_eq ?_)
  push_cast
  field_simp

/-! ### Exchange near a vacancy -/

/-- Singlet expectations conditioned on the vacancy. -/
lemma sngl_vac (x u v : Site d L) (φ : Amp (Site d L)) :
    Crossover.sngl u v (fun η => vac x φ η) = singletIn u v (fun η => η x = none) fun η => φ η := by
  unfold Crossover.sngl singletIn
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h : η u ≠ none ∧ η v ≠ none
  · rw [ite_eq_left h]
    simp only [vac_apply, sw_none_iff h x]
    by_cases hx : η x = none
    · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left ⟨hx, h⟩]
    · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right fun e => hx e.1]; simp
  · rw [ite_eq_right h, ite_eq_right fun e => h e.2]

/-- The vacancies sit in cells with little exchange. -/
theorem sum_vac_torOp_le (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l : ℕ) (s : SignRule (Site d L)) (φ : Amp (Site d L)), 1 ≤ l → 100 * l ≤ L →
      ∑ x : Site d L, d * (⟪vac x φ, torOp d L l (torCell l x) (vac x φ)⟫_ℂ).re ≤
        C * (l : ℝ) ^ 2 * kin s (torusGraph d L) fun η => φ η := by
  classical
  obtain ⟨C₁, hC₁, hmain⟩ := plaquette_transport (H := ℂ) d hd
  refine ⟨C₁ * 2 ^ (d + 1), by positivity, fun L _ l s φ hl hlL => ?_⟩
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hlL' : l ≤ L := by omega
  have hC := hmain L s (2 * l) (fun η => φ η) (by omega) (by omega)
  have hsn : ∀ x u v : Site d L, 0 ≤ singletIn u v (fun η => η x = none) fun η => φ η :=
    fun x u v => Crossover.singletIn_nonneg _ _ _ _
  have hx : ∀ x : Site d L,
      d * (⟪vac x φ, torOp d L l (torCell l x) (vac x φ)⟫_ℂ).re ≤
      1 / (2 * (l : ℝ) ^ d) * ∑ u : Site d L, ∑ v : Site d L,
        (if (torusGraph d L).Adj u v ∧ Near (2 * l) x u ∧ Near (2 * l) x v then
          singletIn u v (fun η => η x = none) (fun η => φ η) else 0) := by
    intro x
    have hc := cellCard_ge (d := d) hl hlL' x
    have hc0 : (0 : ℝ) < cellCard d L l (torCell l x) := lt_of_lt_of_le (by positivity) hc
    set T := ∑ u : Site d L, ∑ v : Site d L,
        (if (torusGraph d L).Adj u v ∧ Near (2 * l) x u ∧ Near (2 * l) x v then
          singletIn u v (fun η => η x = none) (fun η => φ η) else 0) with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
      split_ifs
      · exact hsn x u v
      · exact le_rfl
    have hle : cellSinglets l (torCell l x) (fun η => vac x φ η) ≤ 1 / 2 * T := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      rw [sngl_vac]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd ⟨h1.1, near_of_cell hl hlL' h1.2.1, near_of_cell hl hlL' h1.2.2⟩ h2
      · exact hsn x u v
      · exact le_rfl
    rw [cellSinglets_eq (by omega)] at hle
    calc (d : ℝ) * (⟪vac x φ, torOp d L l (torCell l x) (vac x φ)⟫_ℂ).re
        ≤ 1 / 2 * T / cellCard d L l (torCell l x) := by
          rw [le_div_iff₀ hc0]
          exact (le_of_eq (by ring)).trans hle
      _ ≤ 1 / 2 * T / (l : ℝ) ^ d :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hc
      _ = _ := by field_simp
  refine (Finset.sum_le_sum fun x _ => hx x).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans hC) (by positivity)).trans (le_of_eq ?_)
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => ?_
    congr
  · push_cast
    rw [mul_pow, pow_add (l : ℝ), pow_succ (2 : ℝ) (d + 1)]
    field_simp

end HubbardCoexistence.Phys.PhaseMeasure
