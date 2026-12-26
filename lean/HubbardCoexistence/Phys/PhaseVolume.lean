-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseDefs
public import HubbardCoexistence.Phys.Measurement
import Mathlib

/-! # The vacancies occupy a positive volume (Section 8) -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators

namespace PhaseVolume

open Exclusion (PermAct stepE stepSum hop axes hop_sum_le nodup_axes length_axes dest_axes
  holeSign_mul_self swapAt_swapAt swapEquiv swapAt_left)

/-! ### Poincare inequality on a box -/

/-- The trivial action of the site permutations on scalars. -/
def idAct (V : Type*) : PermAct V ℝ where
  act _ φ := φ
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_sub _ _ _ := rfl
  norm_act _ _ := rfl

/-- Squared nearest-neighbour differences inside a box. -/
def boxDiff {d : ℕ} {V : Type*} (pt : (Fin d → ℕ) → V) (ℓ : Fin d → ℕ) (u : V → ℝ) : ℝ :=
  ∑ x ∈ boxIdx ℓ, ∑ j, if x j + 1 < ℓ j then (u (pt (x + Pi.single j 1)) - u (pt x)) ^ 2 else 0

/-- Poincare inequality for all pairs of points of a box. -/
lemma pair_sum_le {d : ℕ} (hd : 1 ≤ d) {V : Type*} (pt : (Fin d → ℕ) → V) {ℓ : Fin d → ℕ} {m : ℕ}
    (hm : ∀ j, ℓ j ≤ m) (u : V → ℝ) :
    ∑ x ∈ boxIdx ℓ, ∑ o ∈ boxIdx ℓ, (u (pt o) - u (pt x)) ^ 2 ≤
      4 ^ d * ((boxIdx ℓ).card * (m : ℝ) ^ 2 * boxDiff pt ℓ u) := by
  classical
  have h := hop_sum_le pt ℓ (idAct V) u hm (axes (⟨0, hd⟩ : Fin d)) (nodup_axes _)
  have h1 : ∀ x o : Fin d → ℕ, hop pt (idAct V) u (axes (⟨0, hd⟩ : Fin d)) x o ^ 2 =
      (u (pt o) - u (pt x)) ^ 2 := by
    intro x o
    rw [hop, dest_axes, Real.norm_eq_abs, sq_abs]
    rfl
  have h2 : stepSum pt ℓ (idAct V) u = boxDiff pt ℓ u := by
    rw [stepSum, boxDiff, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
    rw [stepE, Exclusion.add_single_eq_update]
    split_ifs
    · rw [Real.norm_eq_abs, sq_abs]; rfl
    · rfl
  rw [length_axes, h2] at h
  simpa only [h1] using h

/-- A function that is at most `δ` on at least half of a box is controlled by its differences. -/
lemma sq_sum_le {d : ℕ} (hd : 1 ≤ d) {V : Type*} (pt : (Fin d → ℕ) → V) {ℓ : Fin d → ℕ} {m : ℕ}
    (hm : ∀ j, ℓ j ≤ m) (hℓ : ∀ j, 1 ≤ ℓ j) {u : V → ℝ} (hu : ∀ x, 0 ≤ u x) {δ : ℝ}
    (hG : 2 * ((boxIdx ℓ).filter fun x => δ < u (pt x)).card ≤ (boxIdx ℓ).card) :
    ∑ x ∈ boxIdx ℓ, u (pt x) ^ 2 ≤
      4 * 4 ^ d * (m : ℝ) ^ 2 * boxDiff pt ℓ u + 2 * δ ^ 2 * (boxIdx ℓ).card := by
  classical
  set B := boxIdx ℓ with hB
  set G := B.filter fun x => ¬ δ < u (pt x) with hGdef
  have hcard : (B.filter fun x => δ < u (pt x)).card + G.card = B.card :=
    Finset.card_filter_add_card_filter_not _
  have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨fun _ => 0, by
    simp only [hB, boxIdx, Fintype.mem_piFinset, Finset.mem_range]; exact fun j => hℓ j⟩
  have hGn : (B.card : ℝ) ≤ 2 * G.card := by exact_mod_cast (by omega : B.card ≤ 2 * G.card)
  have hBp : (0 : ℝ) < B.card := by exact_mod_cast hBpos
  have hGp : (0 : ℝ) < G.card := by linarith
  have hD : 0 ≤ boxDiff pt ℓ u := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  have h1 : ∑ x ∈ B, ∑ z ∈ G, u (pt x) ^ 2 ≤
      2 * (∑ x ∈ B, ∑ z ∈ B, (u (pt z) - u (pt x)) ^ 2) + 2 * δ ^ 2 * B.card * G.card := by
    calc _ ≤ ∑ x ∈ B, ∑ z ∈ G, (2 * (u (pt z) - u (pt x)) ^ 2 + 2 * δ ^ 2) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z hz => ?_
          have h2 : u (pt z) ≤ δ := not_lt.mp (Finset.mem_filter.mp hz).2
          have h3 := pow_le_pow_left₀ (hu (pt z)) h2 2
          nlinarith [sq_nonneg (u (pt x) - 2 * u (pt z))]
      _ = 2 * (∑ x ∈ B, ∑ z ∈ G, (u (pt z) - u (pt x)) ^ 2) + 2 * δ ^ 2 * B.card * G.card := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          ring
      _ ≤ _ := by
          gcongr with x _
          exact Finset.filter_subset _ _
  have h2 := pair_sum_le hd pt hm u
  rw [← hB] at h2
  have h3 : ∑ x ∈ B, ∑ _z ∈ G, u (pt x) ^ 2 = G.card * ∑ x ∈ B, u (pt x) ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  rw [h3] at h1
  set Q := (m : ℝ) ^ 2 * boxDiff pt ℓ u with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine le_of_mul_le_mul_left ?_ hGp
  calc (G.card : ℝ) * ∑ x ∈ B, u (pt x) ^ 2
      ≤ 2 * (4 ^ d * (B.card * (m : ℝ) ^ 2 * boxDiff pt ℓ u)) + 2 * δ ^ 2 * B.card * G.card := by
        linarith
    _ = 2 * 4 ^ d * Q * B.card + 2 * δ ^ 2 * B.card * G.card := by rw [hQ]; ring
    _ ≤ 2 * 4 ^ d * Q * (2 * G.card) + 2 * δ ^ 2 * B.card * G.card := by gcongr
    _ = _ := by rw [hQ]; ring

/-! ### The vacancy amplitude across a bond -/

section Bond

variable {ι : Type*} [Fintype ι]

/-- Difference of two Euclidean norms. -/
lemma sqrt_sub_sq_le (p q : ι → ℝ) :
    (Real.sqrt (∑ i, q i ^ 2) - Real.sqrt (∑ i, p i ^ 2)) ^ 2 ≤ ∑ i, (q i - p i) ^ 2 := by
  have hp : 0 ≤ ∑ i, p i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ q p
  have h2 : ∑ i, (q i - p i) ^ 2 = ∑ i, q i ^ 2 + ∑ i, p i ^ 2 - 2 * ∑ i, q i * p i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, sub_sq, Real.sq_sqrt hp, Real.sq_sqrt hq]
  linarith

end Bond

variable {d L : ℕ} [NeZero L]

lemma vacProb_nonneg {V H : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup H] (x : V)
    (φ : TJConf V → H) : 0 ≤ vacProb x φ :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma vacAmp_sq (φ : TJConf (Site d L) → ℂ) (x : Site d L) : vacAmp φ x ^ 2 = vacProb x φ :=
  Real.sq_sqrt (vacProb_nonneg x φ)

/-- The step of the vacancy amplitude is controlled by the cost of the ordered bond. -/
lemma vacAmp_step_le (s : SignRule (Site d L)) (x y : Site d L) (φ : TJConf (Site d L) → ℂ) :
    (vacAmp φ y - vacAmp φ x) ^ 2 ≤ 2 * ordCost s x y φ := by
  have hx : vacProb x φ = ∑ η, (if η x = none then ‖φ η‖ else 0) ^ 2 :=
    Finset.sum_congr rfl fun η _ => by split_ifs <;> simp
  have hy : vacProb y φ = ∑ η, (if η x = none then ‖φ (swapAt x y η)‖ else 0) ^ 2 := by
    unfold vacProb
    rw [← (swapEquiv x y).sum_comp]
    refine Finset.sum_congr rfl fun η _ => ?_
    change (if swapAt x y η y = none then ‖φ (swapAt x y η)‖ ^ 2 else 0) = _
    rw [Exclusion.swapAt_right]
    split_ifs <;> simp
  rw [vacAmp, vacAmp, hx, hy]
  refine (sqrt_sub_sq_le _ _).trans ?_
  rw [ordCost, Finset.mul_sum]
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases h1 : η x = none
  · by_cases h2 : η y = none
    · have h3 : swapAt x y η = η := by
        funext z
        simp only [swapAt, Function.comp_apply, Equiv.swap_apply_def]
        split_ifs with h4 h5
        · rw [h4, h1, h2]
        · rw [h5, h1, h2]
        · rfl
      simp only [h1, h2, h3, ite_true, sub_self, zero_pow two_ne_zero]
      positivity
    · simp only [h1, h2, ite_true, ite_false]
      have h4 : ‖holeSign s x y η • φ η‖ = ‖φ η‖ := by
        have h5 : |holeSign s x y η| = 1 := by
          rcases mul_self_eq_one_iff.mp (holeSign_mul_self s x y η) with h | h <;> simp [h]
        rw [norm_smul, Real.norm_eq_abs, h5, one_mul]
      have h6 := abs_norm_sub_norm_le (φ (swapAt x y η)) (holeSign s x y η • φ η)
      rw [h4] at h6
      have h7 := pow_le_pow_left₀ (abs_nonneg _) h6 2
      rw [sq_abs] at h7
      linarith
  · simp [h1]

/-- The differences of the vacancy amplitude in a box are controlled by the box form. -/
lemma boxDiff_vacAmp_le (s : SignRule (Site d L)) (c : Site d L) (ℓ : Fin d → ℕ)
    (φ : TJConf (Site d L) → ℂ) : boxDiff (boxPt c) ℓ (vacAmp φ) ≤ 2 * kinBox s c ℓ φ := by
  unfold boxDiff kinBox
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · have h1 := vacAmp_step_le s (boxPt c v) (boxPt c (v + Pi.single j 1)) φ
    have h2 := Crossover.ordCost_nonneg s (boxPt c (v + Pi.single j 1)) (boxPt c v) φ
    linarith
  · simp

/-! ### One box -/

/-- Mean number of vacancies in a box. -/
lemma sum_vacProb_box (c : Site d L) (ℓ : Fin d → ℕ) (φ : TJConf (Site d L) → ℂ) :
    ∑ v ∈ boxIdx ℓ, vacProb (boxPt c v) φ = ∑ η, (boxHoles c ℓ η : ℝ) * ‖φ η‖ ^ 2 := by
  unfold vacProb boxHoles
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- At most one vacancy, up to the crowded configurations. -/
lemma box_mean_le (c : Site d L) (ℓ : Fin d → ℕ) (φ : TJConf (Site d L) → ℂ) :
    ∑ v ∈ boxIdx ℓ, vacProb (boxPt c v) φ ≤ nsq φ +
      ∑ η, (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) * ‖φ η‖ ^ 2 := by
  rw [sum_vacProb_box, nsq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun η _ => ?_
  rw [← one_add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  split_ifs with h
  · linarith
  · have : (boxHoles c ℓ η : ℝ) ≤ 1 := by exact_mod_cast (by omega : boxHoles c ℓ η ≤ 1)
    linarith

/-- The two cases in one box with sides between `m` and `2 m`. -/
lemma box_volume {a : ℝ} (ha : 0 < a) (hd : 1 ≤ d) (s : SignRule (Site d L)) (c : Site d L)
    (ℓ : Fin d → ℕ) {m : ℕ} (hm : 1 ≤ m) (hℓ : ∀ j, m ≤ ℓ j ∧ ℓ j ≤ 2 * m) {δ : ℝ}
    (φ : TJConf (Site d L) → ℂ) (h1 : nsq φ = 1)
    (hex : a / ((2 * m : ℕ) : ℝ) ^ 2 *
        ∑ η, (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) * ‖φ η‖ ^ 2 ≤
      kinBox s c ℓ φ) :
    ∑ v ∈ boxIdx ℓ, vacProb (boxPt c v) φ ≤
      (4 / a + 32 * 4 ^ d) * (m : ℝ) ^ 2 * kinBox s c ℓ φ +
        2 * δ ^ 2 * (∑ _v ∈ boxIdx ℓ, 1) +
        2 / (m : ℝ) ^ d * ∑ v ∈ boxIdx ℓ, if δ < vacAmp φ (boxPt c v) then 1 else 0 := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hK : 0 ≤ kinBox s c ℓ φ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs
    exacts [add_nonneg (Crossover.ordCost_nonneg _ _ _ _) (Crossover.ordCost_nonneg _ _ _ _), le_rfl]
  have hcard : (m : ℝ) ^ d ≤ (boxIdx ℓ).card := by
    have : m ^ d ≤ (boxIdx ℓ).card := by
      rw [boxIdx, Fintype.card_piFinset]
      calc m ^ d = ∏ _j : Fin d, m := by simp
        _ ≤ _ := Finset.prod_le_prod fun j _ => by rw [Finset.card_range]; exact (hℓ j).1
    exact_mod_cast this
  have hbad : (∑ v ∈ boxIdx ℓ, if δ < vacAmp φ (boxPt c v) then (1 : ℝ) else 0) =
      ((boxIdx ℓ).filter fun v => δ < vacAmp φ (boxPt c v)).card := by simp
  have hone : (∑ _v ∈ boxIdx ℓ, (1 : ℝ)) = (boxIdx ℓ).card := by simp
  rw [hbad, hone]
  by_cases hG : 2 * ((boxIdx ℓ).filter fun v => δ < vacAmp φ (boxPt c v)).card ≤ (boxIdx ℓ).card
  · have h2 := sq_sum_le hd (boxPt c) (m := 2 * m) (fun j => (hℓ j).2) (fun j => hm.trans (hℓ j).1)
      (u := vacAmp φ) (fun x => Real.sqrt_nonneg _) hG
    simp only [vacAmp_sq] at h2
    have h3 := boxDiff_vacAmp_le s c ℓ φ
    push_cast at h2
    have h4 : 4 * 4 ^ d * (2 * (m : ℝ)) ^ 2 * boxDiff (boxPt c) ℓ (vacAmp φ) ≤
        4 * 4 ^ d * (2 * (m : ℝ)) ^ 2 * (2 * kinBox s c ℓ φ) := by gcongr
    have h5 : 0 ≤ 4 / a * (m : ℝ) ^ 2 * kinBox s c ℓ φ := by positivity
    have h6 : 0 ≤ 2 / (m : ℝ) ^ d *
        (((boxIdx ℓ).filter fun v => δ < vacAmp φ (boxPt c v)).card : ℝ) := by positivity
    calc _ ≤ _ := h2
      _ ≤ _ := by linarith
  · have h2 := box_mean_le c ℓ φ
    rw [h1] at h2
    set S := ∑ η, (if 2 ≤ boxHoles c ℓ η then (boxHoles c ℓ η : ℝ) else 0) * ‖φ η‖ ^ 2
    set N := ((boxIdx ℓ).filter fun v => δ < vacAmp φ (boxPt c v)).card
    have h3 : S ≤ 4 / a * (m : ℝ) ^ 2 * kinBox s c ℓ φ := by
      push_cast at hex
      calc S = 4 / a * (m : ℝ) ^ 2 * (a / (2 * m) ^ 2 * S) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hex (by positivity)
    have h4 : (1 : ℝ) ≤ 2 / (m : ℝ) ^ d * N := by
      have h5 : ((boxIdx ℓ).card : ℝ) ≤ 2 * N := by exact_mod_cast (not_le.mp hG).le
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]
      exact hcard.trans h5
    have h5 : 0 ≤ 32 * 4 ^ d * (m : ℝ) ^ 2 * kinBox s c ℓ φ := by positivity
    have h6 : 0 ≤ 2 * δ ^ 2 * ((boxIdx ℓ).card : ℝ) := by positivity
    linarith

/-! ### Sums over the boxes -/

lemma sum_cells (g : Site d L → ℝ) {m : ℕ} (hm : 1 ≤ m) (hmL : m ≤ L) :
    ∑ B ∈ Crossover.cells d L m, ∑ v ∈ boxIdx (Crossover.sides L m B),
      g (boxPt (Crossover.corner L m B) v) = ∑ x, g x := by
  classical
  rw [Finset.sum_congr rfl fun B hB => Crossover.sum_box_eq hm hB g, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Crossover.cell_mem_cells hm hmL x)]

/-- The vacancy densities add up to the number of vacancies. -/
lemma sum_vacProb_eq {h : ℕ} {φ : TJConf (Site d L) → ℂ}
    (hφ : SuppOn (fun η => (holes η).card = h) φ) (h1 : nsq φ = 1) : ∑ x, vacProb x φ = h := by
  unfold vacProb
  rw [Finset.sum_comm]
  calc _ = ∑ η, (h : ℝ) * ‖φ η‖ ^ 2 := by
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        by_cases hη : (holes η).card = h
        · rw [← hη]; rfl
        · simp [hφ η hη]
    _ = h := by rw [← Finset.mul_sum]; change (h : ℝ) * nsq φ = h; rw [h1, mul_one]

end PhaseVolume

open PhaseVolume in
/-- Mutual exclusion and the Poincare inequality: many vacancies with small kinetic energy need a large set
of sites with a large vacancy amplitude. -/
theorem vacancy_volume (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (m h : ℕ) (δ : ℝ) (s : SignRule (Site d L)) (φ : TJConf (Site d L) → ℂ),
      3 ≤ L → 1 ≤ m → m ≤ L → 0 ≤ δ → SuppOn (fun η => (holes η).card = h) φ → nsq φ = 1 →
      (h : ℝ) ≤ C * (m : ℝ) ^ 2 * kin s (torusGraph d L) φ + C * δ ^ 2 * (L : ℝ) ^ d +
        C / (m : ℝ) ^ d * (Finset.univ.filter fun x : Site d L => δ < vacAmp φ x).card := by
  classical
  obtain ⟨a, ha, hexcl⟩ := box_exclusion (H := ℂ) d 2 hd
  refine ⟨4 / a + 32 * 4 ^ d + 2, by positivity, fun L _ m h δ s φ hL hm hmL _ hφ h1 => ?_⟩
  set A : ℝ := 4 / a + 32 * 4 ^ d with hA
  have hA0 : 0 < A := by positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hK := Crossover.kin_nonneg s (torusGraph d L) φ
  have hbox : ∀ B ∈ Crossover.cells d L m,
      ∑ v ∈ boxIdx (Crossover.sides L m B), vacProb (boxPt (Crossover.corner L m B) v) φ ≤
      A * (m : ℝ) ^ 2 * kinBox s (Crossover.corner L m B) (Crossover.sides L m B) φ +
        2 * δ ^ 2 * (∑ _v ∈ boxIdx (Crossover.sides L m B), 1) +
        2 / (m : ℝ) ^ d * ∑ v ∈ boxIdx (Crossover.sides L m B),
          if δ < vacAmp φ (boxPt (Crossover.corner L m B) v) then 1 else 0 := by
    intro B hB
    have hb := fun j => Crossover.cellLen_bounds hm (Crossover.mem_cells.mp hB j)
    refine box_volume ha (by omega) s _ _ hm (fun j => ⟨(hb j).1, (hb j).2.1⟩) φ h1
      (hexcl L s _ _ (2 * m) φ (fun j => ⟨?_, ?_, (hb j).2.1⟩) fun i j => ?_)
    · exact hm.trans (hb j).1
    · have := (hb j).2.2
      change Crossover.cellLen L m (B j) ≤ L
      omega
    · have := (hb i).2.1
      have := (hb j).1
      change Crossover.cellLen L m (B i) ≤ 2 * Crossover.cellLen L m (B j)
      omega
  have hsum := Finset.sum_le_sum hbox
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [sum_cells (fun x => vacProb x φ) hm hmL, sum_cells (fun _ => (1 : ℝ)) hm hmL,
    sum_cells (fun x => if δ < vacAmp φ x then (1 : ℝ) else 0) hm hmL, sum_vacProb_eq hφ h1,
    Finset.sum_boole] at hsum
  have hvol : (∑ _x : Site d L, (1 : ℝ)) = (L : ℝ) ^ d := by simp [Site]
  rw [hvol] at hsum
  have hkin := mul_le_mul_of_nonneg_left (Crossover.sum_kinBox_le hL hm hmL s φ)
    (by positivity : 0 ≤ A * (m : ℝ) ^ 2)
  set N : ℝ := ((Finset.univ.filter fun x : Site d L => δ < vacAmp φ x).card : ℝ)
  calc (h : ℝ) ≤ A * (m : ℝ) ^ 2 * kin s (torusGraph d L) φ + 2 * δ ^ 2 * (L : ℝ) ^ d +
        2 / (m : ℝ) ^ d * N := by linarith
    _ ≤ (A + 2) * (m : ℝ) ^ 2 * kin s (torusGraph d L) φ + (A + 2) * δ ^ 2 * (L : ℝ) ^ d +
        (A + 2) / (m : ℝ) ^ d * N := by
        gcongr <;> linarith

end HubbardCoexistence.Phys
