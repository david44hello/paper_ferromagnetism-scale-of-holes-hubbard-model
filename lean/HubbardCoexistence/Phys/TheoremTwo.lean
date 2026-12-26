-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Localize
public import HubbardCoexistence.Phys.Crossover
public import HubbardCoexistence.Phys.CubeTrial
public import HubbardCoexistence.Phys.CrossoverScalar
import HubbardCoexistence.Phys.Scales
import Mathlib

/-!
# Theorem 1.2 for the Hubbard and projected `t-J` Hamiltonians
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open HubbardCoexistence.Proofs
open scoped BigOperators InnerProductSpace

/-! ### The torus energies as bottoms -/

lemma even_size_ne_zero {L : ℕ} (hL : IsEvenTorusSize L) : L ≠ 0 := by
  have := hL.1; omega

lemma card_site (d L : ℕ) [NeZero L] : Fintype.card (Site d L) = L ^ d := by
  simp [Site, ZMod.card]

lemma torusE_eq (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) :
    torusE d L U h = eHub (torusGraph d.toNat L) U (torusSites d L - h) := hubbardEnergy_eq _ _ _

lemma torusF_eq (d : Dim) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L) (U : ℝ) (h : ℕ)
    (hh : h ≤ torusSites d L) :
    torusF d L U h = eTJ (torusGraph d.toNat L) (4 / U) h := by
  have := tJEnergy_eq (torusGraph d.toNat L) (torus_bipartite _ _ hL.2) (exchangeJ U) h
    (by rw [card_site]; exact hh)
  rw [card_site] at this
  exact this

/-! ### Uniform comparison -/

theorem uniform_comparison (d : Dim) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ), IsEvenTorusSize L → U₀ ≤ U → 1 ≤ h → h ≤ torusSites d L →
      |torusX d L U h - torusY d L U h| ≤ C * h * U ^ (-(2 : ℝ) / (d.toReal + 1)) := by
  obtain ⟨U₁, C₁, hU₁, hC₁, hloc⟩ := localized_bounds d
  obtain ⟨U₂, C₂, hU₂, hC₂, hwind⟩ := winding_bound (2 * d.toNat) (2 * d.toNat)
  obtain ⟨U₃, hU₃, hhalf⟩ := free_eq_half (2 * d.toNat) (2 * d.toNat)
  refine ⟨max U₁ (max U₂ U₃), 14 * C₁ + C₂, lt_of_lt_of_le one_pos (hU₁.trans (le_max_left _ _)),
    by positivity, ?_⟩
  intro L _ U h hL hU hh1 hhN
  have hU1 : U₁ ≤ U := (le_max_left _ _).trans hU
  have hU2 : U₂ ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans hU)
  have hU3 : U₃ ≤ U := (le_max_right _ _).trans ((le_max_right _ _).trans hU)
  have hUge : 1 ≤ U := hU₁.trans hU1
  have hUpos : 0 < U := by linarith
  set G := torusGraph d.toNat L with hG
  have hdeg : DegLe G (2 * d.toNat) := torus_degLe _ _
  have hstep : StepCover G (2 * d.toNat) := torus_stepCover _ _
  have hbip : Bipartite G := torus_bipartite _ _ hL.2
  have hcard : Fintype.card (Site d.toNat L) = torusSites d L := card_site _ _
  obtain ⟨hell, hopt⟩ := sec_4_3_sparse_scale_opt d U hUge
  set n : ℕ := Nat.ceil (U ^ ((1 : ℝ) / (d.toReal + 1))) with hn
  have hn1 : 1 ≤ n := by exact_mod_cast hell
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨hlo, hhi⟩ := hloc L U h n hL hU1 hh1 hhN hn1
  have hW := hwind (Site d.toNat L) G U h hdeg hstep hU2 (by rw [hcard]; exact hhN)
  have hF := hhalf (Site d.toNat L) G U hdeg hstep hbip hU3
  rw [hcard] at hW hF
  set b : ℝ := U * h / 2 + eTJ G (4 / U) h - eTJ G (4 / U) 0 with hb
  set e : ℝ := (h : ℝ) * (((n : ℝ) ^ 2)⁻¹ + (n : ℝ) ^ (d.toNat - 1) / U +
    (n : ℝ) ^ d.toNat / U ^ 2) with he
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
  have e1 : (n : ℝ) ^ (-(2 : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hnpos.le]; norm_num
  have e2 : (n : ℝ) ^ (d.toReal - 1) = (n : ℝ) ^ (d.toNat - 1) := by
    cases d
    · norm_num [Dim.toReal, Dim.toNat]
    · rw [show Dim.toReal .d3 - 1 = ((2 : ℕ) : ℝ) by norm_num [Dim.toReal], Real.rpow_natCast]
      rfl
  have e3 : (n : ℝ) ^ d.toReal = (n : ℝ) ^ d.toNat := by
    cases d
    · rw [show Dim.toReal .d2 = ((2 : ℕ) : ℝ) by norm_num [Dim.toReal], Real.rpow_natCast]; rfl
    · rw [show Dim.toReal .d3 = ((3 : ℕ) : ℝ) by norm_num [Dim.toReal], Real.rpow_natCast]; rfl
  rw [e1, e2, e3] at hopt
  set w : ℝ := U ^ (-(2 : ℝ) / (d.toReal + 1)) with hw
  have herr : e + h / U ≤ 14 * h * w := by
    have := mul_le_mul_of_nonneg_left hopt hh0.le
    calc e + h / U = h * (((n : ℝ) ^ 2)⁻¹ + (n : ℝ) ^ (d.toNat - 1) / U +
          (n : ℝ) ^ d.toNat / U ^ 2 + 1 / U) := by rw [he]; ring
      _ ≤ h * (14 * w) := this
      _ = 14 * h * w := by ring
  have hhU : (0 : ℝ) ≤ h / U := by positivity
  have hinv : (h : ℝ) / U ≤ h * w := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hh0.le
    rw [hw, ← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le hUge ?_
    cases d <;> norm_num [Dim.toReal]
  have hdiff : torusX d L U h - torusY d L U h =
      (eHub G U (torusSites d L - h) - eHub G U (torusSites d L)) - b := by
    unfold torusX torusY excessX excessY
    rw [torusE_eq, torusE_eq, torusF_eq d L hL U h hhN, torusF_eq d L hL U 0 (Nat.zero_le _), hb,
      Nat.sub_zero]
    ring
  rw [hdiff, abs_le]
  have hC1e : C₁ * e ≤ 14 * C₁ * (h * w) := by nlinarith
  have hC1e' : C₁ * (e + h / U) ≤ 14 * C₁ * (h * w) := by nlinarith
  have hC2e : C₂ * h / U ≤ C₂ * (h * w) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hinv hC₂.le
  have hC2n : 0 ≤ C₂ * (h * w) := by positivity
  have hexp : (14 * C₁ + C₂) * h * w = 14 * C₁ * (h * w) + C₂ * (h * w) := by ring
  rw [hexp]
  constructor
  · have : b - C₁ * e - C₂ * h / U ≤ eHub G U (torusSites d L - h) - eHub G U (torusSites d L) := by
      rw [← hF]; linarith
    linarith
  · linarith

/-! ### Crossover bounds -/

/-- `Y_h` as a total function of `L`. -/
def totalY (d : Dim) (L : ℕ) (U : ℝ) (h : ℕ) : ℝ :=
  if h0 : L = 0 then 0 else haveI : NeZero L := ⟨h0⟩; torusY d L U h

lemma totalY_eq (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) : totalY d L U h = torusY d L U h := by
  unfold totalY; rw [dite_eq_right (NeZero.ne L)]

/-- With no vacancies the projected bottom is `-J` times the largest exchange sum. -/
lemma eTJ_zero (d L : ℕ) [NeZero L] {J : ℝ} (hJ : 0 < J) :
    eTJ (torusGraph d L) J 0 = -J * maxExchange d L := by
  have hne : ∃ η : TJConf (Site d L), (holes η).card = 0 := ⟨fun _ => some 0, by simp [holes]⟩
  have key : ∀ ψ : TJConf (Site d L) → ℝ, SuppOn (fun η => (holes η).card = 0) ψ →
      qf (tjMat (stdSign (Site d L)) (torusGraph d L) J) ψ =
        J * qf (fun η' η => -exchangeMat (torusGraph d L) η' η) ψ := by
    intro ψ hψ
    rw [← qf_mul_mat]
    unfold qf
    refine Finset.sum_congr rfl fun η' _ => Finset.sum_congr rfl fun η _ => ?_
    by_cases h0 : (holes η).card = 0
    · have hno : ∀ x, η x ≠ none := by
        intro x hx
        have : x ∈ holes η := by simp [holes, hx]
        rw [Finset.card_eq_zero.mp h0] at this
        exact absurd this (Finset.notMem_empty x)
      have : tjHopMat (stdSign (Site d L)) (torusGraph d L) η' η = 0 := by
        unfold tjHopMat
        simp [hno]
      unfold tjMat
      rw [this]; ring
    · rw [hψ η h0]; simp
  obtain ⟨ψ, h1, h2, h3⟩ := exists_minimizer (tjMat (stdSign (Site d L)) (torusGraph d L) J) hne
  obtain ⟨χ, g1, g2, g3⟩ :=
    exists_minimizer (fun η' η => -exchangeMat (torusGraph d L) η' η) hne
  unfold eTJ maxExchange
  refine le_antisymm ?_ ?_
  · have := bot_mul_nsq_le_real (tjMat (stdSign (Site d L)) (torusGraph d L) J) _ g1
    rw [g2, key χ g1, g3] at this
    linarith
  · have := bot_mul_nsq_le_real (fun η' η => -exchangeMat (torusGraph d L) η' η) _ h1
    rw [h2] at this
    rw [← h3, key ψ h1]
    nlinarith

section Singlets

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The singlet projection has a nonnegative form, a quarter of the squared change under the exchange. -/
lemma qf_singletMat (x y : V) (ψ : TJConf V → ℝ) :
    qf (singletMat x y) ψ =
      ∑ η, if η x ≠ none ∧ η y ≠ none then (ψ (swapAt x y η) - ψ η) ^ 2 / 4 else 0 := by
  have hinv : ∀ f : TJConf V → ℝ, ∑ η, f (swapAt x y η) = ∑ η, f η := fun f =>
    Equiv.sum_comp (Function.Involutive.toPerm (swapAt x y) (swapAt_swapAt x y)) f
  have h1 : qf (singletMat x y) ψ =
      ∑ η, if η x ≠ none ∧ η y ≠ none then (ψ η ^ 2 - ψ (swapAt x y η) * ψ η) / 2 else 0 := by
    unfold qf
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    unfold singletMat
    by_cases h : η x ≠ none ∧ η y ≠ none
    · simp only [h, ne_eq, not_false_eq_true, and_self, if_true]
      simp only [RCLike.inner_apply, conj_trivial, sub_div, sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single η (by intro b _ hb; simp [hb]) (by simp),
        Finset.sum_eq_single (swapAt x y η) (by intro b _ hb; simp [hb]) (by simp)]
      simp; ring
    · simp [h]
  have h2 : ∑ η, (if η x ≠ none ∧ η y ≠ none then ψ (swapAt x y η) ^ 2 else 0) =
      ∑ η, if η x ≠ none ∧ η y ≠ none then ψ η ^ 2 else 0 := by
    rw [← hinv]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [swapAt_left, swapAt_right, swapAt_swapAt]
    exact if_congr and_comm rfl rfl
  have h3 : ∀ η : TJConf V, (if η x ≠ none ∧ η y ≠ none then (ψ (swapAt x y η) - ψ η) ^ 2 / 4 else 0) =
      (if η x ≠ none ∧ η y ≠ none then (ψ η ^ 2 - ψ (swapAt x y η) * ψ η) / 2 else 0) +
      ((if η x ≠ none ∧ η y ≠ none then ψ (swapAt x y η) ^ 2 else 0) -
        (if η x ≠ none ∧ η y ≠ none then ψ η ^ 2 else 0)) / 4 := by
    intro η; split_ifs <;> ring
  rw [h1, Finset.sum_congr rfl fun η _ => h3 η, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_sub_distrib, h2, sub_self, zero_div, add_zero]

lemma qf_exchangeMat (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : TJConf V → ℝ) :
    qf (exchangeMat G) ψ = 1 / 2 * ∑ x, ∑ y, if G.Adj x y then qf (singletMat x y) ψ else 0 := by
  unfold exchangeMat
  rw [qf_mul_mat]
  congr 1
  unfold qf
  simp_rw [Finset.sum_mul]
  have e : ∀ x y : V, (if G.Adj x y then ∑ s, ∑ t, singletMat x y s t * ⟪ψ s, ψ t⟫_ℝ else 0) =
      ∑ s, ∑ t, (if G.Adj x y then singletMat x y s t else 0) * ⟪ψ s, ψ t⟫_ℝ := by
    intro x y; split_ifs <;> simp
  simp_rw [e]
  calc ∑ s, ∑ t, ∑ x, ∑ y, (if G.Adj x y then singletMat x y s t else 0) * ⟪ψ s, ψ t⟫_ℝ
      = ∑ s, ∑ x, ∑ t, ∑ y, (if G.Adj x y then singletMat x y s t else 0) * ⟪ψ s, ψ t⟫_ℝ :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ x, ∑ s, ∑ t, ∑ y, (if G.Adj x y then singletMat x y s t else 0) * ⟪ψ s, ψ t⟫_ℝ :=
        Finset.sum_comm
    _ = ∑ x, ∑ s, ∑ y, ∑ t, (if G.Adj x y then singletMat x y s t else 0) * ⟪ψ s, ψ t⟫_ℝ :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ s, ∑ t, (if G.Adj x y then singletMat x y s t else 0) * ⟪ψ s, ψ t⟫_ℝ :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- Vacate the sites of `X`. -/
def vacate (X : Finset V) (η : TJConf V) : TJConf V := fun x => if x ∈ X then none else η x

/-- `η` has no vacancy and carries up spins on `X`. -/
def FilledUp (X : Finset V) (η : TJConf V) : Prop :=
  (∀ x, η x ≠ none) ∧ ∀ x ∈ X, η x = some 0

instance (X : Finset V) : DecidablePred (FilledUp X) := fun η => by
  unfold FilledUp; infer_instance

/-- Filled configurations with up spins on `X` correspond to configurations with vacancy set `X`. -/
lemma sum_filledUp (X : Finset V) (g : TJConf V → ℝ) :
    ∑ η, (if FilledUp X η then g (vacate X η) else 0) = ∑ ζ, if holes ζ = X then g ζ else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun η _ => vacate X η)
    (fun ζ _ => fun x => if x ∈ X then some 0 else ζ x) ?_ ?_ ?_ ?_ ?_
  · intro η hη
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη ⊢
    ext x; by_cases hx : x ∈ X <;> simp [holes, vacate, hx, hη.1 x]
  · intro ζ hζ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hζ ⊢
    refine ⟨fun x => ?_, fun x hx => by simp [hx]⟩
    by_cases hx : x ∈ X
    · simp [hx]
    · have : x ∉ holes ζ := hζ ▸ hx
      simpa [hx, holes] using this
  · intro η hη
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη
    funext x; by_cases hx : x ∈ X <;> simp [vacate, hx, hη.2 x]
  · intro ζ hζ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hζ
    funext x
    by_cases hx : x ∈ X
    · have : x ∈ holes ζ := hζ ▸ hx
      simp only [vacate, hx, if_true]
      simpa [holes, eq_comm] using this
    · simp [vacate, hx]
  · intro η _; rfl

/-- Filling the vacancies with up spins, recorded by the old vacancy set, does not lower the total
exchange sum. -/
lemma exchange_fill (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : TJConf V → ℝ) :
    qf (exchangeMat G) ψ ≤
      ∑ X : Finset V, qf (exchangeMat G) fun η => if FilledUp X η then ψ (vacate X η) else 0 := by
  simp_rw [qf_exchangeMat]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x hx => ?_
  clear hx
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y hy => ?_
  clear hy
  by_cases hG : G.Adj x y
  swap
  · simp [hG]
  simp only [hG, if_true]
  simp_rw [qf_singletMat]
  have hfib : ∑ η : TJConf V, (if η x ≠ none ∧ η y ≠ none then (ψ (swapAt x y η) - ψ η) ^ 2 / 4 else 0) =
      ∑ X : Finset V, ∑ ζ, if holes ζ = X then
        (if ζ x ≠ none ∧ ζ y ≠ none then (ψ (swapAt x y ζ) - ψ ζ) ^ 2 / 4 else 0) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    simp
  rw [hfib]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [← sum_filledUp X fun ζ =>
    if ζ x ≠ none ∧ ζ y ≠ none then (ψ (swapAt x y ζ) - ψ ζ) ^ 2 / 4 else 0]
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases hη : FilledUp X η
  swap
  · simp only [hη, if_false]; split_ifs <;> positivity
  have hocc : η x ≠ none ∧ η y ≠ none := ⟨hη.1 x, hη.1 y⟩
  simp only [hη, if_true, hocc, ne_eq, not_false_eq_true, and_self]
  by_cases hx : x ∈ X
  · simp only [vacate, hx, if_true, not_true_eq_false, false_and, if_false]; positivity
  by_cases hy : y ∈ X
  · simp only [vacate, hy, if_true, not_true_eq_false, and_false, if_false]; positivity
  have hsw : FilledUp X (swapAt x y η) := by
    refine ⟨fun z => hη.1 _, fun z hz => ?_⟩
    have h1 : z ≠ x := fun h => hx (h ▸ hz)
    have h2 : z ≠ y := fun h => hy (h ▸ hz)
    simp [swapAt, Equiv.swap_apply_of_ne_of_ne h1 h2, hη.2 z hz]
  have hcomm : vacate X (swapAt x y η) = swapAt x y (vacate X η) := by
    funext z
    by_cases h1 : z = x
    · subst h1; simp [vacate, swapAt, hx, hy]
    by_cases h2 : z = y
    · subst h2; simp [vacate, swapAt, hx, hy]
    simp [vacate, swapAt, Equiv.swap_apply_of_ne_of_ne h1 h2]
  simp only [hsw, if_true, hcomm]
  split_ifs
  · exact le_rfl
  · positivity

end Singlets

/-- The exchange deficit is nonnegative: filling the vacancies with spins only adds nonnegative
singlet expectations. -/
lemma exchange_deficit_nonneg (d L : ℕ) [NeZero L] (ψ : TJConf (Site d L) → ℝ) (h1 : nsq ψ = 1) :
    0 ≤ maxExchange d L - qf (exchangeMat (torusGraph d L)) ψ := by
  have hfill := exchange_fill (torusGraph d L) ψ
  have hX : ∀ X : Finset (Site d L),
      qf (exchangeMat (torusGraph d L)) (fun η => if FilledUp X η then ψ (vacate X η) else 0) ≤
        maxExchange d L * nsq fun η => if FilledUp X η then ψ (vacate X η) else 0 := by
    intro X
    have := bot_mul_nsq_le_real (fun η' η => -exchangeMat (torusGraph d L) η' η)
      (fun η => (holes η).card = 0)
      (ψ := fun η => if FilledUp X η then ψ (vacate X η) else 0) (by
        intro η hη
        have : ¬FilledUp X η := fun hf => hη (by simp [holes, hf.1])
        simp [this])
    have e : qf (fun η' η => -exchangeMat (torusGraph d L) η' η)
        (fun η => if FilledUp X η then ψ (vacate X η) else 0) =
        -qf (exchangeMat (torusGraph d L)) (fun η => if FilledUp X η then ψ (vacate X η) else 0) := by
      have := qf_mul_mat (-1) (exchangeMat (torusGraph d L))
        (fun η => if FilledUp X η then ψ (vacate X η) else 0)
      simpa using this
    rw [e] at this
    unfold maxExchange
    linarith
  have hn : ∑ X : Finset (Site d L), nsq (fun η => if FilledUp X η then ψ (vacate X η) else 0) = 1 := by
    rw [← h1]
    unfold nsq
    have : ∀ X : Finset (Site d L),
        ∑ η, ‖(if FilledUp X η then ψ (vacate X η) else 0)‖ ^ 2 =
          ∑ ζ, if holes ζ = X then ‖ψ ζ‖ ^ 2 else 0 := by
      intro X
      rw [← sum_filledUp X fun ζ => ‖ψ ζ‖ ^ 2]
      refine Finset.sum_congr rfl fun η _ => ?_
      split_ifs <;> simp
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    simp
  have := hfill.trans (Finset.sum_le_sum fun X _ => hX X)
  rw [← Finset.mul_sum, hn, mul_one] at this
  linarith

/-- Kinetic cost and exchange deficit of a projected minimizer. -/
lemma tj_minimizer_data (d : Dim) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L) (U : ℝ) (hU : 0 < U)
    (h : ℕ) (hhN : h ≤ torusSites d L) :
    ∃ ψ : TJConf (Site d.toNat L) → ℝ, SuppOn (fun η => (holes η).card = h) ψ ∧ nsq ψ = 1 ∧
      torusY d L U h = kin (stdSign _) (torusGraph d.toNat L) ψ +
        exchangeJ U * (maxExchange d.toNat L - qf (exchangeMat (torusGraph d.toNat L)) ψ) := by
  have hJ : 0 < 4 / U := by positivity
  have hne : ∃ η : TJConf (Site d.toNat L), (holes η).card = h := by
    obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Site d.toNat L))) (n := h) (by
        rw [Finset.card_univ, card_site]; exact hhN)
    refine ⟨fun x => if x ∈ X then none else some 0, ?_⟩
    rw [← hX]; congr 1; ext x; simp [holes]
  obtain ⟨ψ, h1, h2, h3⟩ := exists_minimizer
    (tjMat (stdSign (Site d.toNat L)) (torusGraph d.toNat L) (4 / U)) hne
  refine ⟨ψ, h1, h2, ?_⟩
  have hsos := kinetic_sos (stdSign (Site d.toNat L)) (torusGraph d.toNat L) ψ
  have hdiag : ∑ η, (∑ x ∈ holes η,
      ((Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℝ)) * ‖ψ η‖ ^ 2 =
      2 * d.toNat * h := by
    have : ∀ η, (∑ x ∈ holes η,
        ((Finset.univ.filter fun y => (torusGraph d.toNat L).Adj x y).card : ℝ)) * ‖ψ η‖ ^ 2 =
        2 * d.toNat * h * ‖ψ η‖ ^ 2 := by
      intro η
      by_cases h0 : (holes η).card = h
      · have h4 := hL.1
        simp_rw [torus_degree d.toNat L (by omega)]
        rw [Finset.sum_const, h0]; push_cast; ring
      · rw [h1 η h0]; simp
    simp_rw [this, ← Finset.mul_sum]
    change 2 * (d.toNat : ℝ) * h * nsq ψ = _
    rw [h2, mul_one]
  have hsplit : qf (tjMat (stdSign (Site d.toNat L)) (torusGraph d.toNat L) (4 / U)) ψ =
      qf (tjHopMat (stdSign (Site d.toNat L)) (torusGraph d.toNat L)) ψ -
        4 / U * qf (exchangeMat (torusGraph d.toNat L)) ψ := by
    rw [← qf_mul_mat, ← qf_sub_mat]; rfl
  have hdim : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
  unfold torusY excessY
  rw [torusF_eq d L hL U h hhN, torusF_eq d L hL U 0 (Nat.zero_le _), eTJ_zero _ _ hJ]
  have h3' : eTJ (torusGraph d.toNat L) (4 / U) h =
      qf (tjMat (stdSign (Site d.toNat L)) (torusGraph d.toNat L) (4 / U)) ψ := h3.symm
  rw [h3', hsplit]
  rw [hdiag, hdim] at hsos
  unfold exchangeJ
  linarith

theorem tj_crossover (d : Dim) : ∃ R₀ C₁ c C : ℝ, 0 < R₀ ∧ 0 < C₁ ∧ 0 < c ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
      C₁ * polaronR d U ≤ L → 1 ≤ h → h ≤ torusSites d L →
      c * h * max (polaronR d U ^ (-(2 : ℝ))) (holeDensity d L h ^ ((2 : ℝ) / d.toReal)) ≤
        torusY d L U h ∧
      torusY d L U h ≤
        C * h * max (polaronR d U ^ (-(2 : ℝ))) (holeDensity d L h ^ ((2 : ℝ) / d.toReal)) := by
  classical
  obtain ⟨c₁, hc₁, hexc⟩ := kin_density_lower d
  obtain ⟨C₁, c₂, C₂, hC₁, hc₂, hC₂, hdef⟩ := exchange_deficit_lower d
  obtain ⟨C₃, hC₃, htrial⟩ := cube_trial d
  let good : ℕ → ℝ → ℕ → Prop := fun L U h => IsEvenTorusSize L ∧ 0 < U ∧ h ≤ torusSites d L
  have hex : ∀ L U h, good L U h → ∃ q : ℝ × ℝ, 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
      totalY d L U h = q.1 + exchangeJ U * q.2 ∧
      (2 ≤ h → c₁ * h * holeDensity d L h ^ ((2 : ℝ) / d.toReal) ≤ q.1) ∧
      (∀ b : ℕ, C₁ ≤ b → C₁ * b ≤ L → 1 ≤ h →
        c₂ * (b : ℝ) ^ d.toNat * h - C₂ * (b : ℝ) ^ (d.toNat + 2) * q.1 ≤ q.2) := by
    rintro L U h ⟨hL, hU, hhN⟩
    have : NeZero L := ⟨even_size_ne_zero hL⟩
    obtain ⟨ψ, h1, h2, h3⟩ := tj_minimizer_data d L hL U hU h hhN
    refine ⟨(kin (stdSign _) (torusGraph d.toNat L) ψ,
      maxExchange d.toNat L - qf (exchangeMat (torusGraph d.toNat L)) ψ), ?_, ?_, ?_, ?_, ?_⟩
    · unfold kin ordCost
      refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
      split_ifs
      · refine Finset.sum_nonneg fun η _ => ?_
        split_ifs <;> positivity
      · exact le_rfl
    · exact exchange_deficit_nonneg d.toNat L ψ h2
    · rw [totalY_eq]; exact h3
    · intro hh2
      have := hexc L (stdSign _) h ψ hL hh2 h1
      rwa [h2, mul_one] at this
    · intro b hb hbL hh1
      have := hdef L (stdSign _) h b ψ hL hb hbL hh1 h1
      rwa [h2, mul_one, mul_one] at this
  choose! q hq1 hq2 hq3 hq4 hq5 using hex
  let K : CrossoverData d (totalY d) :=
    { k_ground := fun L U h => if good L U h then (q L U h).1 else 0
      D_ex_ground := fun L U h => if good L U h then (q L U h).2 else 0
      hk_nonneg := fun L U h => by
        by_cases hg : good L U h
        · simpa [hg] using hq1 L U h hg
        · simp [hg]
      hDex_nonneg := fun L U h => by
        by_cases hg : good L U h
        · simpa [hg] using hq2 L U h hg
        · simp [hg]
      excess_decomp := fun L U h hL hU _ hhN => by
        have hg : good L U h := ⟨hL, hU, hhN⟩
        simpa [hg] using hq3 L U h hg
      c_excl := c₁
      hc_excl_pos := hc₁
      exclusion_density_bound := fun L U h hL hU hh2 hhN => by
        have hg : good L U h := ⟨hL, hU, hhN⟩
        simpa [hg] using hq4 L U h hg hh2
      R_cross := 2 * C₁ + 2
      C_box := C₁
      c_dim := c₂ / 2 ^ d.toNat
      C_plaq := C₂
      hR_cross_pos := by positivity
      hC_box_pos := hC₁
      hc_dim_pos := by positivity
      hC_plaq_pos := hC₂
      dimer_plaquette_lower := fun L U h hL hU hR hbox hh1 hhN => by
        have hg : good L U h := ⟨hL, hU, hhN⟩
        simp only [hg, if_true]
        set R := polaronR d U with hRdef
        have hRpos : 0 < R := by linarith
        set b : ℕ := ⌊R⌋₊ with hb
        have hbR : (b : ℝ) ≤ R := Nat.floor_le hRpos.le
        have hRb : R < b + 1 := Nat.lt_floor_add_one R
        have hbhalf : R / 2 ≤ b := by linarith
        have hk0 := hq1 L U h hg
        have key := hq5 L U h hg b (by linarith)
          ((mul_le_mul_of_nonneg_left hbR hC₁.le).trans hbox) hh1
        have p1 : R ^ d.toReal = R ^ d.toNat := by
          rw [← Real.rpow_natCast]; congr 1; cases d <;> norm_num [Dim.toReal, Dim.toNat]
        have p2 : R ^ (d.toReal + 2) = R ^ (d.toNat + 2) := by
          rw [← Real.rpow_natCast]; congr 1; cases d <;> norm_num [Dim.toReal, Dim.toNat]
        rw [p1, p2]
        have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
        have m1 : c₂ / 2 ^ d.toNat * R ^ d.toNat * h ≤ c₂ * (b : ℝ) ^ d.toNat * h := by
          have : R ^ d.toNat / 2 ^ d.toNat ≤ (b : ℝ) ^ d.toNat := by
            rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hbhalf _
          calc c₂ / 2 ^ d.toNat * R ^ d.toNat * h = c₂ * (R ^ d.toNat / 2 ^ d.toNat) * h := by ring
            _ ≤ c₂ * (b : ℝ) ^ d.toNat * h := by gcongr
        have m2 : C₂ * (b : ℝ) ^ (d.toNat + 2) * (q L U h).1 ≤
            C₂ * R ^ (d.toNat + 2) * (q L U h).1 := by gcongr
        linarith
      C_upper := C₃
      hC_upper_pos := hC₃
      polarized_cubes_trial := fun L U h s hL hU hh1 hhN hs hfit => by
        have : NeZero L := ⟨even_size_ne_zero hL⟩
        have := htrial L (4 / U) h s hL (by positivity) hh1 hhN hs hfit
        rw [totalY_eq]
        unfold torusY excessY
        rw [torusF_eq d L hL U h hhN, torusF_eq d L hL U 0 (Nat.zero_le _)]
        unfold exchangeJ
        exact this }
  obtain ⟨R₀, Cb, c, C, h1, h2, h3, h4, H⟩ := crossover_of_data K
  refine ⟨R₀, Cb, c, C, h1, h2, h3, h4, fun L _ U h hL hU hR hbox hh1 hhN => ?_⟩
  have := H L U h hL hU hR hbox hh1 hhN
  rwa [totalY_eq] at this

/-- Theorem 1.2, crossover bounds, for both Hamiltonians. -/
theorem crossover_bounds (d : Dim) : ∃ U₀ C' c C : ℝ, 0 < U₀ ∧ 0 < C' ∧ 0 < c ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ), IsEvenTorusSize L → U₀ ≤ U →
      C' * polaronR d U ≤ L → 1 ≤ h → h ≤ torusSites d L →
      ∀ Z, Z = torusX d L U h ∨ Z = torusY d L U h →
        c * max (polaronR d U ^ (-(2 : ℝ))) (holeDensity d L h ^ ((2 : ℝ) / d.toReal)) ≤ Z / h ∧
        Z / h ≤ C * max (polaronR d U ^ (-(2 : ℝ))) (holeDensity d L h ^ ((2 : ℝ) / d.toReal)) := by
  obtain ⟨R₀, C₁, c, C, hR₀, hC₁, hc, hC, hcross⟩ := tj_crossover d
  obtain ⟨U₁, C₂, hU₁, hC₂, hcmp⟩ := uniform_comparison d
  obtain ⟨U₂, hU₂, hdom⟩ := sec_5_error_dominance_over_R d (c / (2 * C₂)) (by positivity)
  refine ⟨max (max U₁ U₂) (4 * R₀ ^ (d.toReal + 2)), C₁, c / 2, C + c / 2,
    lt_of_lt_of_le hU₁ ((le_max_left _ _).trans (le_max_left _ _)), hC₁, by linarith, by linarith, ?_⟩
  intro L _ U h hL hU hbox hh1 hhN Z hZ
  have hU1 : U₁ ≤ U := (le_max_left _ _).trans ((le_max_left _ _).trans hU)
  have hU2 : U₂ ≤ U := (le_max_right _ _).trans ((le_max_left _ _).trans hU)
  have hUpos : 0 < U := hU₁.trans_le hU1
  have hR : R₀ ≤ polaronR d U := polaronR_large d hR₀ ((le_max_right _ _).trans hU)
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
  obtain ⟨hlo, hhi⟩ := hcross L U h hL hUpos hR hbox hh1 hhN
  set mx := max (polaronR d U ^ (-(2 : ℝ))) (holeDensity d L h ^ ((2 : ℝ) / d.toReal)) with hmx
  have hmx1 : polaronR d U ^ (-(2 : ℝ)) ≤ mx := le_max_left _ _
  have hmx0 : 0 ≤ mx := (Real.rpow_nonneg (hR₀.le.trans hR) _).trans hmx1
  have herr : |torusX d L U h - torusY d L U h| ≤ c / 2 * mx * h := by
    have h1 := hcmp L U h hL hU1 hh1 hhN
    have h2 := mul_le_mul_of_nonneg_left (hdom U hU2) hC₂.le
    have h3 : C₂ * (c / (2 * C₂) * polaronR d U ^ (-(2 : ℝ))) = c / 2 * polaronR d U ^ (-(2 : ℝ)) := by
      field_simp
    rw [h3] at h2
    calc |torusX d L U h - torusY d L U h| ≤ C₂ * h * U ^ (-(2 : ℝ) / (d.toReal + 1)) := h1
      _ = C₂ * U ^ (-(2 : ℝ) / (d.toReal + 1)) * h := by ring
      _ ≤ c / 2 * polaronR d U ^ (-(2 : ℝ)) * h := by gcongr
      _ ≤ c / 2 * mx * h := by gcongr
  obtain ⟨e1, e2⟩ := abs_le.mp herr
  have hp : 0 ≤ c / 2 * mx * h := by positivity
  rw [le_div_iff₀ hh0, div_le_iff₀ hh0]
  rcases hZ with rfl | rfl <;> constructor <;> nlinarith

end HubbardCoexistence.Phys
