-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Gauge
public import HubbardCoexistence.Phys.Exclusion.Walkers
public import HubbardCoexistence.Phys.Exclusion.Pairs
import Mathlib

/-! # Lemma 2.1: exclusion from two different hole exchanges -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace
open Exclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The projected hopping plus one unit per neighbour of each vacancy is a sum of squares. -/
theorem kinetic_sos {V : Type*} [Fintype V] [DecidableEq V] (s : SignRule V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (ψ : TJConf V → H) :
    qf (tjHopMat s G) ψ +
        ∑ η, (∑ x ∈ holes η, ((Finset.univ.filter fun y => G.Adj x y).card : ℝ)) * ‖ψ η‖ ^ 2 =
      kin s G ψ := by
  have h1 : kin s G ψ = (∑ x, ∑ y, if G.Adj x y then siteWt ψ x else 0) +
      (1 / 2) * (∑ x, ∑ y, if G.Adj x y then edgeWt ψ y x else 0) -
      (1 / 2) * (∑ x, ∑ y, if G.Adj x y then edgeWt ψ x y else 0) -
      ∑ x, ∑ y, if G.Adj x y then edgeHop s ψ x y else 0 := by
    unfold kin
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · exact ordCost_expand s x y ψ
    · ring
  rw [h1, qf_tjHopMat, degree_sum, edgeWt_symm_sum]
  ring

namespace Exclusion

section Box

variable {d L : ℕ}

/-- Distinct coordinates in a box with sides at most `L` are distinct sites of the torus. -/
lemma boxPt_injOn (c : Site d L) {ℓ : Fin d → ℕ} (h : ∀ j, ℓ j ≤ L) :
    Set.InjOn (boxPt c) (boxIdx ℓ : Set (Fin d → ℕ)) := by
  intro v hv w hw he
  rw [Finset.mem_coe, mem_boxIdx] at hv hw
  funext j
  have h1 : (v j : ZMod L) = (w j : ZMod L) := by
    have := congrFun he j
    simpa [boxPt] using this
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rwa [Nat.mod_eq_of_lt ((hv j).trans_le (h j)), Nat.mod_eq_of_lt ((hw j).trans_le (h j))] at h1

lemma add_single_eq_update (v : Fin d → ℕ) (j : Fin d) :
    v + Pi.single j 1 = Function.update v j (v j + 1) := by
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

variable [NeZero L]

lemma boxHoles_eq (c : Site d L) {ℓ : Fin d → ℕ} (h : ∀ j, ℓ j ≤ L) (η : TJConf (Site d L)) :
    boxHoles c ℓ η = (holes η ∩ (boxIdx ℓ).image (boxPt c)).card := by
  have h1 : holes η ∩ (boxIdx ℓ).image (boxPt c) =
      ((boxIdx ℓ).filter fun v => η (boxPt c v) = none).image (boxPt c) := by
    ext x
    simp only [Finset.mem_inter, mem_holes, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨h2, v, hv, rfl⟩; exact ⟨v, ⟨hv, h2⟩, rfl⟩
    · rintro ⟨v, ⟨hv, h2⟩, rfl⟩; exact ⟨h2, v, hv, rfl⟩
  rw [h1, Finset.card_image_of_injOn, boxHoles]
  exact (boxPt_injOn c h).mono fun v hv => Finset.mem_of_mem_filter v hv

/-- Nearest-neighbour costs of all pair amplitudes, summed over the spectators. -/
lemma sum_stepSum_le (s : SignRule (Site d L)) (c : Site d L) {ℓ : Fin d → ℕ} (h : ∀ j, ℓ j ≤ L)
    (ψ : TJConf (Site d L) → H) :
    ∑ Z : Finset (Site d L), specWt ((boxIdx ℓ).image (boxPt c)) Z *
        ∑ y ∈ boxIdx ℓ, stepSum (boxPt c) ℓ (spinAct (Site d L) H)
          (fun v => pairAmp s ψ Z v (boxPt c y)) ≤ 2 * kinBox s c ℓ ψ := by
  set B := (boxIdx ℓ).image (boxPt c) with hB
  have hinj := boxPt_injOn c h
  calc _ = ∑ x ∈ boxIdx ℓ, ∑ j, ∑ Z : Finset (Site d L), specWt B Z * ∑ y ∈ boxIdx ℓ,
        stepE (boxPt c) ℓ (spinAct (Site d L) H) (fun v => pairAmp s ψ Z v (boxPt c y)) j x := by
        rw [Finset.sum_comm' (s := boxIdx ℓ) (t := fun _ => Finset.univ)
          (t' := Finset.univ) (s' := fun _ => boxIdx ℓ) (by simp)]
        rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun Z _ => ?_
        simp only [stepSum, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ ≤ ∑ x ∈ boxIdx ℓ, ∑ j, 2 * (if x j + 1 < ℓ j then
          ordCost s (boxPt c x) (boxPt c (x + Pi.single j 1)) ψ +
            ordCost s (boxPt c (x + Pi.single j 1)) (boxPt c x) ψ else 0) := by
        refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun j _ => ?_
        by_cases hj : x j + 1 < ℓ j
        · have hx' := update_mem_boxIdx hx hj
          have hne : boxPt c x ≠ boxPt c (Function.update x j (x j + 1)) := fun he => by
            have := congrFun (hinj hx hx' he) j
            simp at this
          have := sum_step_pairAmp s ψ B (Finset.mem_image_of_mem _ hx)
            (Finset.mem_image_of_mem _ hx') hne
          rw [ite_eq_left hj, add_single_eq_update]
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun Z _ => ?_)) this
          rw [hB, Finset.sum_image fun v hv w hw he => hinj hv hw he]
          simp only [stepE, ite_eq_left hj]
        · simp [stepE, hj]
    _ = 2 * kinBox s c ℓ ψ := by
        simp only [kinBox, Finset.mul_sum]

end Box

end Exclusion

/-- Lemma 2.1 with an explicit constant, the same for every value space `H`. -/
theorem Exclusion.box_exclusion_const {d κ : ℕ} (hd : 2 ≤ d) {L : ℕ} [NeZero L]
    (s : SignRule (Site d L)) (c₀ : Site d L) (ℓ : Fin d → ℕ) (m : ℕ) (ψ : TJConf (Site d L) → H)
    (hℓ : ∀ j, 1 ≤ ℓ j ∧ ℓ j ≤ L ∧ ℓ j ≤ m) (hκ : ∀ i j, ℓ i ≤ κ * ℓ j) :
    (2 * walkConst d κ)⁻¹ / (m : ℝ) ^ 2 *
        ∑ η, (if 2 ≤ boxHoles c₀ ℓ η then (boxHoles c₀ ℓ η : ℝ) else 0) * ‖ψ η‖ ^ 2 ≤
      kinBox s c₀ ℓ ψ := by
  have hK := walkConst_pos d κ
  have hL : ∀ j, ℓ j ≤ L := fun j => (hℓ j).2.1
  have hinj := boxPt_injOn c₀ hL
  have hm : 1 ≤ m := (hℓ ⟨0, by omega⟩).1.trans (hℓ ⟨0, by omega⟩).2.2
  have hm0 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have key : ∑ η, (if 2 ≤ boxHoles c₀ ℓ η then (boxHoles c₀ ℓ η : ℝ) else 0) * ‖ψ η‖ ^ 2 ≤
      walkConst d κ * (m : ℝ) ^ 2 * (2 * kinBox s c₀ ℓ ψ) := by
    simp only [boxHoles_eq c₀ hL]
    rw [← sum_norm_pairAmp s ψ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_stepSum_le s c₀ hL ψ) (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Z _ => ?_
    have h1 := two_walker_bound hd hinj (isPair_pairAmp s ψ Z)
      (fun o w w' h1 h2 h3 φ => three_spin_bound h1 h2 h3 φ) (fun j => (hℓ j).1)
      (fun j => (hℓ j).2.2) hκ
    rw [Finset.sum_image fun v hv w hw he => hinj hv hw he,
      Finset.sum_congr rfl fun x _ => Finset.sum_image fun v hv w hw he => hinj hv hw he]
    calc _ ≤ _ := mul_le_mul_of_nonneg_left h1 (specWt_nonneg _ Z)
      _ = _ := by ring
  calc _ ≤ (2 * walkConst d κ)⁻¹ / (m : ℝ) ^ 2 *
        (walkConst d κ * (m : ℝ) ^ 2 * (2 * kinBox s c₀ ℓ ψ)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = kinBox s c₀ ℓ ψ := by field_simp

/-- Lemma 2.1 on boxes of bounded aspect ratio `κ` with longest side at most `m`. -/
theorem box_exclusion (d κ : ℕ) (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧
    ∀ (L : ℕ) [NeZero L] (s : SignRule (Site d L)) (c₀ : Site d L) (ℓ : Fin d → ℕ) (m : ℕ)
      (ψ : TJConf (Site d L) → H),
      (∀ j, 1 ≤ ℓ j ∧ ℓ j ≤ L ∧ ℓ j ≤ m) → (∀ i j, ℓ i ≤ κ * ℓ j) →
      c / (m : ℝ) ^ 2 *
          ∑ η, (if 2 ≤ boxHoles c₀ ℓ η then (boxHoles c₀ ℓ η : ℝ) else 0) * ‖ψ η‖ ^ 2 ≤
        kinBox s c₀ ℓ ψ := by
  have hK := walkConst_pos d κ
  exact ⟨(2 * walkConst d κ)⁻¹, by positivity, fun _ _ s c₀ ℓ m ψ hℓ hκ =>
    Exclusion.box_exclusion_const hd s c₀ ℓ m ψ hℓ hκ⟩

end HubbardCoexistence.Phys
