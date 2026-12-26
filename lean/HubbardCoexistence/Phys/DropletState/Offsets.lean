-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.DropletState.Transfer
public import HubbardCoexistence.Phys.DropletState.Count
import Mathlib

/-!
# Sums over all offsets

Pairs `x, z` and triples `x, p, z` are grouped by their offsets. One of the points lies in a small central
cube, so all walks stay in a ball that is slightly larger than the ball of `x` and `p`.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Droplet

open scoped BigOperators
open Plaquette

variable {d : ℕ}

lemma sum_eq_sum_offsets {P V : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (h : ∀ p ∈ P, p - x ∈ V)
    (f : (Fin d → ℤ) → ℝ) : ∑ p ∈ P, f p = ∑ v ∈ V, if x + v ∈ P then f (x + v) else 0 := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun p => p - x) (fun v => x + v) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simpa using ⟨h p hp, hp⟩
  · intro v hv
    exact (Finset.mem_filter.mp hv).2
  · intro p _; simp
  · intro v _; simp
  · intro p _; simp

lemma sum_pairs_offsets {X P V : Finset (Fin d → ℤ)} (h : ∀ x ∈ X, ∀ p ∈ P, p - x ∈ V)
    (F : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) :
    ∑ x ∈ X, ∑ p ∈ P, F x p = ∑ v ∈ V, ∑ x ∈ X.filter fun x => x + v ∈ P, F x (x + v) := by
  rw [Finset.sum_congr rfl fun x hx => sum_eq_sum_offsets (h x hx) (F x), Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => (Finset.sum_filter _ _).symm

lemma sum_triples_offsets {X P Q V : Finset (Fin d → ℤ)} (hP : ∀ x ∈ X, ∀ p ∈ P, p - x ∈ V)
    (hQ : ∀ x ∈ X, ∀ q ∈ Q, q - x ∈ V) (F : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ) :
    ∑ x ∈ X, ∑ p ∈ P, ∑ q ∈ Q, F x p q =
      ∑ v ∈ V, ∑ v' ∈ V, ∑ x ∈ X.filter fun x => x + v ∈ P ∧ x + v' ∈ Q, F x (x + v) (x + v') := by
  have h1 : ∀ x ∈ X, ∑ p ∈ P, ∑ q ∈ Q, F x p q = ∑ v ∈ V, ∑ v' ∈ V,
      if x + v ∈ P ∧ x + v' ∈ Q then F x (x + v) (x + v') else 0 := by
    intro x hx
    rw [sum_eq_sum_offsets (hP x hx) fun p => ∑ q ∈ Q, F x p q]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_eq_sum_offsets (hQ x hx) fun q => F x (x + v) q]
    split_ifs with h
    · exact Finset.sum_congr rfl fun v' _ => by simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v' _ => (Finset.sum_filter _ _).symm

/-- Points near the box of a point of a ball and a central point stay in a slightly larger ball. -/
lemma near_box_mem {R r₁ r₂ β : ℝ} (hR : 0 < R) (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) (hβ : 0 ≤ β)
    (hrr : r₁ ^ 2 + 2 * β * d * r₁ + d * β ^ 2 ≤ r₂ ^ 2) {b : ℕ} (hb : (b : ℝ) + 3 ≤ β * R)
    {x z y : Fin d → ℤ} (hx : x ∈ latticeBall d (R * r₁)) (hz : z ∈ ctrCube d b)
    (hy : ∀ j, min (x j) (z j) - 3 ≤ y j ∧ y j ≤ max (x j) (z j) + 3) :
    y ∈ latticeBall d (R * r₂) := by
  rw [mem_ctrCube] at hz
  have hx1 := abs_coord_lt (mul_nonneg hR.le h1) hx
  rw [mem_latticeBall (by positivity)] at hx ⊢
  have hc : ∀ j, |(y j : ℝ)| ≤ |(x j : ℝ)| + β * R := by
    intro j
    have h3 : |y j| ≤ |x j| + (b + 3) := by
      have h4 := abs_le.mp (hz j)
      have h5 := le_abs_self (x j)
      have h6 := neg_abs_le (x j)
      have h7 := hy j
      have h8 := abs_nonneg (x j)
      rw [abs_le]
      omega
    have h4 : (|y j| : ℝ) ≤ |(x j : ℝ)| + (b + 3) := by exact_mod_cast h3
    linarith
  have hsq : ∀ j, (y j : ℝ) ^ 2 ≤ (x j : ℝ) ^ 2 + (2 * β * r₁ + β ^ 2) * R ^ 2 := by
    intro j
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (hc j) 2
    rw [sq_abs] at h3
    have h4 := (hx1 j).le
    have h5 : |(x j : ℝ)| * (β * R) ≤ R * r₁ * (β * R) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h6 := sq_abs (x j : ℝ)
    nlinarith
  calc ∑ j, (y j : ℝ) ^ 2 ≤ ∑ j, ((x j : ℝ) ^ 2 + (2 * β * r₁ + β ^ 2) * R ^ 2) :=
        Finset.sum_le_sum fun j _ => hsq j
    _ = ∑ j, (x j : ℝ) ^ 2 + d * ((2 * β * r₁ + β ^ 2) * R ^ 2) := by
        rw [Finset.sum_add_distrib]; simp
    _ < (R * r₁) ^ 2 + d * ((2 * β * r₁ + β ^ 2) * R ^ 2) := by gcongr
    _ = R ^ 2 * (r₁ ^ 2 + 2 * β * d * r₁ + d * β ^ 2) := by ring
    _ ≤ R ^ 2 * r₂ ^ 2 := by gcongr
    _ = (R * r₂) ^ 2 := by ring

section Region

variable {S T X Z : Finset (Fin d → ℤ)}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The vacancy amplitude varies little between a ball and the central cube. -/
theorem sum_amp_pairs_le (hTS : T ⊆ S) (s : SignRule {x // x ∈ S}) {w : TJConf {x // x ∈ S} → H}
    (hw : OneVac w) {K : ℕ} (hK : ∀ x ∈ X, ∀ z ∈ Z, z - x ∈ ctrCube d K)
    (hT : ∀ x ∈ X, ∀ z ∈ Z, ∀ y : Fin d → ℤ,
      (∀ j, min (x j) (z j) - 3 ≤ y j ∧ y j ≤ max (x j) (z j) + 3) → y ∈ T) :
    ∑ x ∈ X, ∑ z ∈ Z, (√(siteProb w x) - √(siteProb w z)) ^ 2 ≤
      (2 * K + 1 : ℝ) ^ d * (2 * (d * K : ℝ) ^ 2 * regE T s w) := by
  classical
  have hE := regE_nonneg T s w
  rw [sum_pairs_offsets hK fun x z => (√(siteProb w x) - √(siteProb w z)) ^ 2]
  have h1 : ∀ v ∈ ctrCube d K, ∑ x ∈ X.filter (fun x => x + v ∈ Z),
      (√(siteProb w x) - √(siteProb w (x + v))) ^ 2 ≤ 2 * (d * K : ℝ) ^ 2 * regE T s w := by
    intro v hv
    obtain ⟨l, h1, h2, h3, h4⟩ := exists_box_walk _ 0 v rfl
    have hlen : l.length ≤ d * K := by
      rw [h3]
      exact dist1_le (a := 0) (b := v) fun j => by simpa using mem_ctrCube.mp hv j
    have hlen' : (l.length : ℝ) ≤ d * K := by exact_mod_cast hlen
    refine (sum_amp_sq_le hTS s hw h1 h2 fun x hx y hy => ?_).trans (by gcongr)
    obtain ⟨hxX, hxZ⟩ := Finset.mem_filter.mp hx
    refine hT x hxX _ hxZ _ fun j => ?_
    have h5 : min 0 (v j) ≤ y j ∧ y j ≤ max 0 (v j) := by
      rcases List.mem_cons.mp hy with rfl | hy
      · simp
      · exact h4 y hy j
    simp only [Pi.add_apply]
    omega
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_ctrCube, nsmul_eq_mul]
  push_cast; ring

omit [InnerProductSpace ℝ H] in
lemma singAt_nonneg (x p q : Fin d → ℤ) (ψ : TJConf {x // x ∈ S} → H) : 0 ≤ singAt x p q ψ := by
  unfold singAt singletIn
  split_ifs
  · exact Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
  · exact le_rfl

omit [InnerProductSpace ℝ H] in
/-- A singlet expectation is at most the probability of the vacancy. -/
lemma singAt_le_siteProb (x p q : Fin d → ℤ) (ψ : TJConf {x // x ∈ S} → H) :
    singAt x p q ψ ≤ siteProb ψ x := by
  unfold singAt
  split_ifs with h
  swap
  · exact siteProb_nonneg ψ x
  rw [siteProb, dite_eq_left h.1]
  obtain ⟨hx, hp, hq⟩ := h
  set x' : {x // x ∈ S} := ⟨x, hx⟩
  set p' : {x // x ∈ S} := ⟨p, hp⟩
  set q' : {x // x ∈ S} := ⟨q, hq⟩
  let f : TJConf {x // x ∈ S} → ℝ := fun η =>
    if η x' = none ∧ η p' ≠ none ∧ η q' ≠ none then ‖ψ η‖ ^ 2 else 0
  have hf : ∑ η, f η ≤ vacProb x' ψ := by
    refine Finset.sum_le_sum fun η _ => ?_
    simp only [f]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd h1.1 h2
    · positivity
    · exact le_rfl
  have h1 : singletIn p' q' (fun η => η x' = none) ψ ≤ ∑ η, (f (swapAt p' q' η) + f η) / 2 := by
    refine Finset.sum_le_sum fun η _ => ?_
    have key : (η x' = none ∧ η p' ≠ none ∧ η q' ≠ none) →
        (swapAt p' q' η x' = none ∧ swapAt p' q' η p' ≠ none ∧ swapAt p' q' η q' ≠ none) := by
      rintro ⟨h1, h2, h3⟩
      have e1 : x' ≠ p' := fun e => h2 (e ▸ h1)
      have e2 : x' ≠ q' := fun e => h3 (e ▸ h1)
      refine ⟨?_, ?_, ?_⟩
      · rw [swapAt, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne e1 e2, h1]
      · simpa [swapAt] using h3
      · simpa [swapAt] using h2
    have hf0 : ∀ ζ, 0 ≤ f ζ := fun ζ => by simp only [f]; split_ifs <;> positivity
    split_ifs with h2
    · have e1 : f η = ‖ψ η‖ ^ 2 := by simp only [f]; rw [ite_eq_left h2]
      have e2 : f (swapAt p' q' η) = ‖ψ (swapAt p' q' η)‖ ^ 2 := by
        simp only [f]; rw [ite_eq_left (key h2)]
      rw [e1, e2]
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (ψ (swapAt p' q' η)) (ψ η)) 2
      nlinarith [sq_nonneg (‖ψ (swapAt p' q' η)‖ - ‖ψ η‖)]
    · have := hf0 η
      have := hf0 (swapAt p' q' η)
      linarith
  refine h1.trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_swapAt p' q' f]
  linarith

/-- Number of pairs without room for a straight route. -/
lemma card_not_generic_le {i₀ i₁ : Fin d} {k : ℕ} (hP : X ⊆ ctrCube d k) (hZ : Z ⊆ ctrCube d k)
    (x : Fin d → ℤ) : ∑ p ∈ X, ∑ z ∈ Z, (open Classical in if Generic i₀ i₁ x p z then (0 : ℝ) else 1) ≤
      16 * (2 * k + 1 : ℝ) ^ (d - 1) * (2 * k + 1 : ℝ) ^ d := by
  classical
  set N : ℝ := (2 * k + 1 : ℝ) ^ (d - 1) with hN
  have hN0 : 0 ≤ N := by positivity
  have cX : (X.card : ℝ) ≤ (2 * k + 1 : ℝ) ^ d := by
    have := Finset.card_le_card hP
    rw [card_ctrCube] at this
    exact_mod_cast this
  have cZ : (Z.card : ℝ) ≤ (2 * k + 1 : ℝ) ^ d := by
    have := Finset.card_le_card hZ
    rw [card_ctrCube] at this
    exact_mod_cast this
  have slab : ∀ (Y : Finset (Fin d → ℤ)), Y ⊆ ctrCube d k → ∀ (i : Fin d) (A : Finset ℤ),
      ∑ y ∈ Y, (if y i ∈ A then (1 : ℝ) else 0) ≤ A.card * N := by
    intro Y hY i A
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine le_trans ?_ (card_slab_le k i A)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hY)
  have h1 : ∀ p ∈ X, ∀ z ∈ Z, (if Generic i₀ i₁ x p z then (0 : ℝ) else 1) ≤
      (if p i₁ ∈ ({x i₁} : Finset ℤ) then 1 else 0) + (if z i₁ ∈ ({x i₁} : Finset ℤ) then 1 else 0) +
        (if z i₀ ∈ Finset.Icc (p i₀ - 3) (p i₀ + 3) then 1 else 0) +
        (if z i₁ ∈ Finset.Icc (p i₁ - 3) (p i₁ + 3) then 1 else 0) := by
    intro p _ z _
    have n1 : (0 : ℝ) ≤ if p i₁ ∈ ({x i₁} : Finset ℤ) then 1 else 0 := by split_ifs <;> norm_num
    have n2 : (0 : ℝ) ≤ if z i₁ ∈ ({x i₁} : Finset ℤ) then 1 else 0 := by split_ifs <;> norm_num
    have n3 : (0 : ℝ) ≤ if z i₀ ∈ Finset.Icc (p i₀ - 3) (p i₀ + 3) then 1 else 0 := by
      split_ifs <;> norm_num
    have n4 : (0 : ℝ) ≤ if z i₁ ∈ Finset.Icc (p i₁ - 3) (p i₁ + 3) then 1 else 0 := by
      split_ifs <;> norm_num
    by_cases hg : Generic i₀ i₁ x p z
    · rw [ite_eq_left hg]; linarith
    · rw [ite_eq_right hg]
      by_cases c1 : p i₁ ∈ ({x i₁} : Finset ℤ)
      · rw [ite_eq_left c1]; linarith
      by_cases c2 : z i₁ ∈ ({x i₁} : Finset ℤ)
      · rw [ite_eq_left c2]; linarith
      by_cases c3 : z i₀ ∈ Finset.Icc (p i₀ - 3) (p i₀ + 3)
      · rw [ite_eq_left c3]; linarith
      by_cases c4 : z i₁ ∈ Finset.Icc (p i₁ - 3) (p i₁ + 3)
      · rw [ite_eq_left c4]; linarith
      exfalso
      apply hg
      rw [Finset.mem_singleton] at c1 c2
      rw [Finset.mem_Icc] at c3 c4
      refine ⟨fun h => c1 h.symm, fun h => c2 h.symm, ?_, ?_⟩
      · rw [le_abs]; omega
      · rw [le_abs]; omega
  have cI : ∀ a : ℤ, ((Finset.Icc (a - 3) (a + 3)).card : ℝ) = 7 := by
    intro a
    have : (Finset.Icc (a - 3) (a + 3)).card = 7 := by rw [Int.card_Icc]; omega
    rw [this]; norm_num
  have h2 : ∀ p ∈ X, ∑ z ∈ Z, (if Generic i₀ i₁ x p z then (0 : ℝ) else 1) ≤
      (if p i₁ ∈ ({x i₁} : Finset ℤ) then 1 else 0) * Z.card + 15 * N := by
    intro p hp
    refine (Finset.sum_le_sum (h1 p hp)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul]
    have s1 := slab Z hZ i₁ {x i₁}
    have s2 := slab Z hZ i₀ (Finset.Icc (p i₀ - 3) (p i₀ + 3))
    have s3 := slab Z hZ i₁ (Finset.Icc (p i₁ - 3) (p i₁ + 3))
    rw [cI] at s2 s3
    rw [Finset.card_singleton, Nat.cast_one, one_mul] at s1
    linarith
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  have s1 := slab X hP i₁ {x i₁}
  rw [Finset.card_singleton, Nat.cast_one, one_mul] at s1
  calc _ ≤ N * (2 * k + 1 : ℝ) ^ d + (2 * k + 1 : ℝ) ^ d * (15 * N) := by gcongr
    _ = _ := by ring

/-- Singlets between a point of a ball and a central point, the vacancy being in the ball. -/
theorem sum_singAt_triples_le {i₀ i₁ : Fin d} (hi : i₁ ≠ i₀) (hTS : T ⊆ S)
    (s : SignRule {x // x ∈ S}) (w : TJConf {x // x ∈ S} → H) {K k : ℕ}
    (hXX : ∀ x ∈ X, ∀ p ∈ X, p - x ∈ ctrCube d K) (hXZ : ∀ x ∈ X, ∀ z ∈ Z, z - x ∈ ctrCube d K)
    (hP : X ⊆ ctrCube d k) (hZ : Z ⊆ ctrCube d k)
    (hT : ∀ x ∈ X, ∀ z ∈ Z, ∀ y : Fin d → ℤ,
      (∀ j, min (x j) (z j) - 3 ≤ y j ∧ y j ≤ max (x j) (z j) + 3) → y ∈ T) :
    ∑ x ∈ X, ∑ p ∈ X, ∑ z ∈ Z, singAt x p z w ≤
      (2 * K + 1 : ℝ) ^ d * ((2 * K + 1 : ℝ) ^ d * (3 * (38 * d * (K + 1) : ℝ) ^ 2 * regE T s w)) +
        16 * (2 * k + 1 : ℝ) ^ (d - 1) * (2 * k + 1 : ℝ) ^ d * ∑ x ∈ X, siteProb w x := by
  classical
  have hE := regE_nonneg T s w
  have split : ∀ x p z : Fin d → ℤ, singAt x p z w ≤ (if Generic i₀ i₁ x p z then singAt x p z w else 0) +
      siteProb w x * (if Generic i₀ i₁ x p z then 0 else 1) := by
    intro x p z
    split_ifs
    · simp
    · simpa using singAt_le_siteProb x p z w
  have h1 : ∑ x ∈ X, ∑ p ∈ X, ∑ z ∈ Z, (if Generic i₀ i₁ x p z then singAt x p z w else 0) ≤
      (2 * K + 1 : ℝ) ^ d * ((2 * K + 1 : ℝ) ^ d * (3 * (38 * d * (K + 1) : ℝ) ^ 2 * regE T s w)) := by
    rw [sum_triples_offsets hXX hXZ fun x p z => if Generic i₀ i₁ x p z then singAt x p z w else 0]
    have h2 : ∀ v ∈ ctrCube d K, ∀ v' ∈ ctrCube d K,
        ∑ x ∈ X.filter (fun x => x + v ∈ X ∧ x + v' ∈ Z),
          (if Generic i₀ i₁ x (x + v) (x + v') then singAt x (x + v) (x + v') w else 0) ≤
        3 * (38 * d * (K + 1) : ℝ) ^ 2 * regE T s w := by
      intro v hv v' hv'
      have htr : ∀ x, Generic i₀ i₁ x (x + v) (x + v') ↔ Generic i₀ i₁ 0 v v' := by
        intro x
        simp only [Generic, Pi.add_apply, Pi.zero_apply, add_sub_add_left_eq_sub, ne_eq,
          left_eq_add, eq_comm (a := (0 : ℤ))]
      simp only [htr]
      by_cases hg : Generic i₀ i₁ 0 v v'
      · simp only [hg, ite_true]
        rcases (X.filter fun x => x + v ∈ X ∧ x + v' ∈ Z).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
        · rw [he, Finset.sum_empty]; positivity
        have hB : ∀ j, |(0 : Fin d → ℤ) j - v' j| ≤ K ∧ |v j - v' j| ≤ K := by
          intro j
          obtain ⟨-, hx1, hx2⟩ := Finset.mem_filter.mp hx₀
          refine ⟨by simpa using mem_ctrCube.mp hv' j, ?_⟩
          have := mem_ctrCube.mp (hXZ _ hx1 _ hx2) j
          rw [abs_sub_comm]
          simpa using this
        obtain ⟨D⟩ := exists_loopData hi hg hB
        have h3 := sum_singAt_le (T := T) hTS s w D (X := X.filter fun x => x + v ∈ X ∧ x + v' ∈ Z) ?_
        · push_cast at h3; exact h3
        · intro x hx y hy
          obtain ⟨hxX, hxv, hxv'⟩ := Finset.mem_filter.mp hx
          rcases hy with hy | hy
          · refine hT x hxX _ hxv' _ fun j => ?_
            have := hy j
            simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
            omega
          · refine hT _ hxv _ hxv' _ fun j => ?_
            have := hy j
            simp only [Pi.add_apply] at this ⊢
            omega
      · simp only [hg, ite_false, Finset.sum_const_zero]; positivity
    refine (Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun v' hv' => h2 v hv v' hv').trans
      (le_of_eq ?_)
    rw [Finset.sum_const, Finset.sum_const, card_ctrCube, nsmul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  have h2 : ∑ x ∈ X, ∑ p ∈ X, ∑ z ∈ Z, siteProb w x * (if Generic i₀ i₁ x p z then (0 : ℝ) else 1) ≤
      16 * (2 * k + 1 : ℝ) ^ (d - 1) * (2 * k + 1 : ℝ) ^ d * ∑ x ∈ X, siteProb w x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [← Finset.mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (card_not_generic_le hP hZ x) (siteProb_nonneg w x)
  refine le_trans ?_ (add_le_add h1 h2)
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun z _ => split x p z

end Region

end HubbardCoexistence.Phys.Droplet
