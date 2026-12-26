-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.ExchangeDensity.Region
import Mathlib

/-! # The exchange density of open boxes and of even tori -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators
open Filter

namespace ExDensity

/-- Supremum of the exchange maximum per site over all open boxes. -/
def boxDensity (d : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (c : Fin d → ℤ) (ℓ : Fin d → ℕ), (∀ j, 1 ≤ ℓ j) ∧
    r = regMax (latBox c ℓ) / (latBox c ℓ).card}

variable {d : ℕ}

lemma card_latBox_pos (c : Fin d → ℤ) {ℓ : Fin d → ℕ} (hℓ : ∀ j, 1 ≤ ℓ j) :
    (0 : ℝ) < (latBox c ℓ).card := by
  rw [card_latBox]
  exact_mod_cast Finset.prod_pos fun j _ => hℓ j

lemma boxDensity_bdd : BddAbove {r : ℝ | ∃ (c : Fin d → ℤ) (ℓ : Fin d → ℕ), (∀ j, 1 ≤ ℓ j) ∧
    r = regMax (latBox c ℓ) / (latBox c ℓ).card} := by
  refine ⟨2 * d, ?_⟩
  rintro r ⟨c, ℓ, hℓ, rfl⟩
  rw [div_le_iff₀ (card_latBox_pos c hℓ)]
  exact regMax_le_card _

/-- Every box is below the density. -/
lemma regMax_box_le (c : Fin d → ℤ) {ℓ : Fin d → ℕ} (hℓ : ∀ j, 1 ≤ ℓ j) :
    regMax (latBox c ℓ) ≤ boxDensity d * (latBox c ℓ).card := by
  rw [← div_le_iff₀ (card_latBox_pos c hℓ)]
  exact le_csSup boxDensity_bdd ⟨c, ℓ, hℓ, rfl⟩

/-- Every box reaches the density up to its boundary. -/
lemma boxDensity_mul_le (c : Fin d → ℤ) {ℓ : Fin d → ℕ} (hℓ : ∀ j, 1 ≤ ℓ j) :
    boxDensity d * (latBox c ℓ).card ≤ regMax (latBox c ℓ) + 2 * latBoundary (latBox c ℓ) := by
  rw [← le_div_iff₀ (card_latBox_pos c hℓ)]
  refine csSup_le ⟨_, c, ℓ, hℓ, rfl⟩ ?_
  rintro r ⟨c', ℓ', hℓ', rfl⟩
  rw [div_le_div_iff₀ (card_latBox_pos c' hℓ') (card_latBox_pos c hℓ), mul_comm, mul_comm (_ + _)]
  exact box_compare c' c hℓ' hℓ

/-- Rate of convergence for boxes with sides at least `l`. -/
lemma boxDensity_mul_le' (c : Fin d → ℤ) {ℓ : Fin d → ℕ} {l : ℕ} (hl : 1 ≤ l) (hℓ : ∀ j, l ≤ ℓ j) :
    boxDensity d * (latBox c ℓ).card ≤
      regMax (latBox c ℓ) + 4 * d / l * (latBox c ℓ).card := by
  have h1 := boxDensity_mul_le c fun j => hl.trans (hℓ j)
  have h2 := latBoundary_box_le c hℓ
  have hpos : (0 : ℝ) < l := by exact_mod_cast hl
  have h3 : (2 : ℝ) * latBoundary (latBox c ℓ) ≤ 4 * d / l * (latBox c ℓ).card := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  linarith

lemma boxDensity_le : boxDensity d ≤ 2 * d := by
  refine csSup_le ⟨_, 0, fun _ => 1, fun _ => le_rfl, rfl⟩ ?_
  rintro r ⟨c, ℓ, hℓ, rfl⟩
  rw [div_le_iff₀ (card_latBox_pos c hℓ)]
  exact regMax_le_card _

lemma boxDensity_nonneg : 0 ≤ boxDensity d :=
  le_trans (div_nonneg (exMax_nonneg _) (Nat.cast_nonneg _))
    (le_csSup boxDensity_bdd ⟨0, fun _ => 1, fun _ => le_rfl, rfl⟩)

/-- A single bond makes the density positive. -/
lemma boxDensity_pos (hd : 1 ≤ d) : 0 < boxDensity d := by
  have hℓ : ∀ _ : Fin d, 1 ≤ 2 := fun _ => by norm_num
  let j₀ : Fin d := ⟨0, hd⟩
  have h0 : (0 : Fin d → ℤ) ∈ latBox (0 : Fin d → ℤ) fun _ => 2 := by simp [mem_latBox]
  have h1 : (Pi.single j₀ 1 : Fin d → ℤ) ∈ latBox (0 : Fin d → ℤ) fun _ => 2 := by
    rw [mem_latBox]
    intro j
    by_cases hj : j = j₀
    · subst hj; simp
    · simp [hj]
  have hadj : (regionGraph (latBox (0 : Fin d → ℤ) fun _ => 2)).Adj ⟨0, h0⟩ ⟨_, h1⟩ :=
    ⟨j₀, Or.inl (zero_add _).symm⟩
  have h2 := half_le_exMax _ hadj
  have h3 := regMax_box_le (0 : Fin d → ℤ) hℓ
  have h4 := card_latBox_pos (0 : Fin d → ℤ) hℓ
  by_contra hneg
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) h4.le
  linarith

/-! ### Even tori -/

/-- Reduction modulo `L` identifies the open cube of side `L` with the torus. -/
def cubeEquiv (d L : ℕ) [NeZero L] : {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => L} ≃ Site d L where
  toFun x := fun j => (x.1 j : ZMod L)
  invFun y := ⟨fun j => ((y j).val : ℤ), mem_latBox.mpr fun j =>
    ⟨Int.natCast_nonneg _, by
      rw [Pi.zero_apply, zero_add]
      exact_mod_cast ZMod.val_lt (y j)⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    have h := mem_latBox.mp x.2 j
    simp only [Pi.zero_apply, zero_add] at h
    simp only [ZMod.val_intCast]
    exact Int.emod_eq_of_lt h.1 h.2
  right_inv y := funext fun j => by
    change (((y j).val : ℤ) : ZMod L) = y j
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]

lemma cubeEquiv_add (d L : ℕ) [NeZero L] (x y : {x // x ∈ latBox (0 : Fin d → ℤ) fun _ => L})
    (j : Fin d) (h : y.1 = x.1 + Pi.single j 1) :
    cubeEquiv d L y = cubeEquiv d L x + Pi.single j 1 := by
  funext k
  change ((y.1 k : ℤ) : ZMod L) = ((x.1 k : ℤ) : ZMod L) + (Pi.single j 1 : Site d L) k
  rw [h]
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

/-- The torus has the bonds of the open cube and at most one more for every bond leaving the cube. -/
lemma torus_exMax (d L : ℕ) [NeZero L] :
    regMax (latBox (0 : Fin d → ℤ) fun _ => L) ≤ exMax (torusGraph d L) ∧
      exMax (torusGraph d L) ≤ regMax (latBox (0 : Fin d → ℤ) fun _ => L) +
        latBoundary (latBox (0 : Fin d → ℤ) fun _ => L) := by
  classical
  set Q := latBox (0 : Fin d → ℤ) fun _ => L with hQ
  let e := cubeEquiv d L
  let K : SimpleGraph {x // x ∈ Q} := (torusGraph d L).comap e
  have hK : ∀ x y, K.Adj x y ↔ (torusGraph d L).Adj (e x) (e y) := fun x y => Iff.rfl
  have : DecidableRel K.Adj := fun x y => decidable_of_iff _ (hK x y).symm
  have hval : exMax K = exMax (torusGraph d L) := exMax_congr e hK
  have hsub : ∀ x y, (regionGraph Q).Adj x y → K.Adj x y := by
    rintro x y hxy
    refine ⟨fun h => (regionGraph Q).ne_of_adj hxy (e.injective h), ?_⟩
    obtain ⟨j, hj | hj⟩ := hxy
    · exact ⟨j, Or.inl (cubeEquiv_add d L x y j hj)⟩
    · exact ⟨j, Or.inr (cubeEquiv_add d L y x j hj)⟩
  rw [← hval]
  refine ⟨exMax_mono hsub, (exMax_le_add (regionGraph Q) K).trans (add_le_add le_rfl ?_)⟩
  rw [latBoundary_eq, ← Finset.sum_coe_sort Q]
  refine Finset.sum_le_sum fun x _ => ?_
  refine sum_dir_le e e.injective _ (fun j => e x + Pi.single j 1) (fun j => e x - Pi.single j 1)
    (fun j => x.1 + Pi.single j 1 ∉ Q) (fun j => x.1 - Pi.single j 1 ∉ Q) ?_
  rintro y ⟨⟨-, j, hj | hj⟩, hno⟩
  · refine ⟨j, Or.inl ⟨hj, fun hmem => hno ?_⟩⟩
    have h1 : e ⟨_, hmem⟩ = e y := (cubeEquiv_add d L x ⟨_, hmem⟩ j rfl).trans hj.symm
    have h2 := congrArg Subtype.val (e.injective h1)
    exact ⟨j, Or.inl h2.symm⟩
  · refine ⟨j, Or.inr ⟨by rw [hj, add_sub_cancel_right], fun hmem => hno ?_⟩⟩
    have h1 : e x = e ⟨_, hmem⟩ + Pi.single j 1 :=
      cubeEquiv_add d L ⟨_, hmem⟩ x j (by simp)
    have h2 := congrArg Subtype.val (e.injective (add_right_cancel (hj.symm.trans h1)))
    exact ⟨j, Or.inr (by rw [h2, sub_add_cancel])⟩

/-- The torus and the open boxes have the same density. -/
lemma torus_density_bound (d L : ℕ) [NeZero L] :
    |exMax (torusGraph d L) / (L : ℝ) ^ d - boxDensity d| ≤ 4 * d / L := by
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hcard : ((latBox (0 : Fin d → ℤ) fun _ => L).card : ℝ) = (L : ℝ) ^ d := by
    rw [card_latBox]; simp
  obtain ⟨h1, h2⟩ := torus_exMax d L
  have h3 := regMax_box_le (0 : Fin d → ℤ) fun _ : Fin d => hL
  have h4 := boxDensity_mul_le' (0 : Fin d → ℤ) hL fun _ : Fin d => le_rfl
  have h5 := latBoundary_box_le (0 : Fin d → ℤ) fun _ : Fin d => (le_refl L)
  rw [hcard] at h3 h4 h5
  have hpow : (0 : ℝ) < (L : ℝ) ^ d := pow_pos hpos d
  have h6 : (latBoundary (latBox (0 : Fin d → ℤ) fun _ => L) : ℝ) ≤ 4 * d / L * (L : ℝ) ^ d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    have : (0 : ℝ) ≤ 2 * d * (L : ℝ) ^ d := by positivity
    linarith
  rw [div_sub' hpow.ne', abs_div, abs_of_pos hpow, div_le_iff₀ hpow, abs_le]
  constructor <;> linarith

lemma torus_density_tendsto (d : ℕ) :
    Tendsto (fun n : ℕ => exMax (torusGraph d (2 * n + 4)) / ((2 * n + 4 : ℕ) : ℝ) ^ d) atTop
      (nhds (boxDensity d)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => 4 * (d : ℝ) / ((2 * n + 4 : ℕ) : ℝ)) atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ?_)
    exact tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  rw [Real.norm_eq_abs]
  exact torus_density_bound d (2 * n + 4)

end ExDensity

end HubbardCoexistence.Phys
