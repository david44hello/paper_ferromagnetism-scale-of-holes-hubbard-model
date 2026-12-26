-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Droplet
public import HubbardCoexistence.Phys.Plaquette
import Mathlib

/-! # The Jacobi identity for one vacancy -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Droplet

open scoped BigOperators InnerProductSpace
open Plaquette

section General

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Divide the amplitude by the value of `g` at the vacancy. -/
def divHole (g : V → ℝ) (ψ : TJConf V → H) (η : TJConf V) : H := (∑ x ∈ holes η, (g x)⁻¹) • ψ η

/-- One-vacancy vectors. -/
abbrev OneVac (ψ : TJConf V → H) : Prop := SuppOn (fun η => (holes η).card = 1) ψ

omit [InnerProductSpace ℝ H] in
lemma vacProb_nonneg (x : V) (ψ : TJConf V → H) : 0 ≤ vacProb x ψ :=
  Finset.sum_nonneg fun η _ => by split_ifs <;> positivity

omit [DecidableEq V] in
lemma holes_eq_singleton {η : TJConf V} (h : (holes η).card = 1) {x : V} (hx : η x = none) :
    holes η = {x} := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h
  have : x ∈ holes η := Plaquette.mem_holes.mpr hx
  rw [hy, Finset.mem_singleton] at this
  rw [hy, this]

omit [InnerProductSpace ℝ H] [DecidableEq V] in
lemma oneVac_two {ψ : TJConf V → H} (hψ : OneVac ψ) {η : TJConf V} {x y : V} (hxy : x ≠ y)
    (hx : η x = none) (hy : η y = none) : ψ η = 0 := by
  refine hψ η fun h => ?_
  have h1 := holes_eq_singleton h hx
  have h2 : y ∈ holes η := Plaquette.mem_holes.mpr hy
  rw [h1, Finset.mem_singleton] at h2
  exact hxy h2.symm

omit [DecidableEq V] in
lemma oneVac_divHole {ψ : TJConf V → H} (hψ : OneVac ψ) (g : V → ℝ) : OneVac (divHole g ψ) :=
  fun η h => by rw [divHole, hψ η h, smul_zero]

omit [DecidableEq V] in
lemma divHole_apply {ψ : TJConf V → H} (hψ : OneVac ψ) (g : V → ℝ) {η : TJConf V} {x : V}
    (hx : η x = none) : divHole g ψ η = (g x)⁻¹ • ψ η := by
  by_cases h : (holes η).card = 1
  · rw [divHole, holes_eq_singleton h hx, Finset.sum_singleton]
  · rw [divHole, hψ η h, smul_zero, smul_zero]

/-- Two-site identity. -/
lemma jacobi_pair (u v : H) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / 2 * ‖u - v‖ ^ 2 = b * a * (1 / 2 * ‖b⁻¹ • u - a⁻¹ • v‖ ^ 2) + 1 / 2 * (1 - a / b) * ‖u‖ ^ 2 +
      1 / 2 * (1 - b / a) * ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  field_simp
  ring

omit [InnerProductSpace ℝ H] in
lemma vacProb_swap (x y : V) (ψ : TJConf V → H) :
    ∑ η, (if η x = none then ‖ψ (swapAt x y η)‖ ^ 2 else 0) = vacProb y ψ := by
  unfold vacProb
  rw [← sum_swapAt x y fun η => if η y = none then ‖ψ η‖ ^ 2 else 0]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [swapAt_right]

lemma ordCost_jacobi {s : SignRule V} {ψ : TJConf V → H} (hψ : OneVac ψ) {g : V → ℝ}
    (hg : ∀ x, 0 < g x) {x y : V} (hxy : x ≠ y) :
    ordCost s x y ψ = g x * g y * ordCost s x y (divHole g ψ) +
      1 / 2 * (1 - g x / g y) * vacProb y ψ + 1 / 2 * (1 - g y / g x) * vacProb x ψ := by
  rw [← vacProb_swap x y ψ]
  unfold ordCost vacProb
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hx : η x = none
  · simp only [hx, ite_true]
    have hy' : swapAt x y η y = none := by rw [swapAt_right, hx]
    by_cases hy : η y = none
    · have h1 : ψ η = 0 := oneVac_two hψ hxy hx hy
      have h2 : swapAt x y η = η := by
        funext z
        simp only [swapAt, Function.comp_apply]
        by_cases h : z = x
        · subst h; simp [hx, hy]
        · by_cases h' : z = y
          · subst h'; simp [hx, hy]
          · rw [Equiv.swap_apply_of_ne_of_ne h h']
      simp [hy, h1, h2, divHole]
    · simp only [hy, ite_false]
      rw [divHole_apply hψ g hx, divHole_apply hψ g hy']
      have hs : ‖holeSign s x y η • ψ η‖ ^ 2 = ‖ψ η‖ ^ 2 := by
        rw [holeSign_eq, mul_smul, norm_spectSign_smul, norm_spectSign_smul]
      have := jacobi_pair (ψ (swapAt x y η)) (holeSign s x y η • ψ η) (hg x) (hg y)
      rw [hs] at this
      rw [this, smul_comm (g x)⁻¹]
      ring
  · simp [hx]

omit [InnerProductSpace ℝ H] in
/-- Exchange of the sums over vacancies and configurations. -/
lemma sum_holes (c : V → ℝ) (ψ : TJConf V → H) :
    ∑ η, (∑ x ∈ holes η, c x) * ‖ψ η‖ ^ 2 = ∑ x, c x * vacProb x ψ := by
  simp only [vacProb, Finset.mul_sum, holes, Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun η _ => ?_
  split_ifs <;> simp

omit [InnerProductSpace ℝ H] in
lemma sum_vacProb {ψ : TJConf V → H} (hψ : OneVac ψ) : ∑ x, vacProb x ψ = nsq ψ := by
  have := sum_holes (fun _ => 1) ψ
  simp only [one_mul] at this
  rw [← this, nsq]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h : (holes η).card = 1
  · simp [h]
  · simp [hψ η h]

/-- The hopping energy of one vacancy after division by a positive function. -/
theorem hop_jacobi (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] {ψ : TJConf V → H}
    (hψ : OneVac ψ) {g : V → ℝ} (hg : ∀ x, 0 < g x) :
    qf (tjHopMat s G) ψ = (∑ x, ∑ y, if G.Adj x y then g x * g y * ordCost s x y (divHole g ψ) else 0) -
      ∑ x, (∑ y, if G.Adj x y then g y / g x else 0) * vacProb x ψ := by
  have h1 := kinetic_sos s G ψ
  rw [sum_holes] at h1
  have h2 : kin s G ψ = (∑ x, ∑ y, if G.Adj x y then g x * g y * ordCost s x y (divHole g ψ) else 0) +
      (1 / 2 * ∑ x, ∑ y, (if G.Adj x y then (1 - g x / g y) * vacProb y ψ else 0)) +
      1 / 2 * ∑ x, ∑ y, (if G.Adj x y then (1 - g y / g x) * vacProb x ψ else 0) := by
    unfold kin
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rw [ordCost_jacobi hψ hg h.ne]; ring
    · simp
  have h3 : ∑ x, ∑ y, (if G.Adj x y then (1 - g x / g y) * vacProb y ψ else 0) =
      ∑ x, ∑ y, (if G.Adj x y then (1 - g y / g x) * vacProb x ψ else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [G.adj_comm]
  have h4 : ∑ x, ∑ y, (if G.Adj x y then (1 - g y / g x) * vacProb x ψ else 0) =
      (∑ x, ((Finset.univ.filter fun y => G.Adj x y).card : ℝ) * vacProb x ψ) -
        ∑ x, (∑ y, if G.Adj x y then g y / g x else 0) * vacProb x ψ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sub_mul, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [h3] at h2
  linarith

end General

/-! ### Regions of the lattice -/

section Region

variable {d : ℕ} {S : Finset (Fin d → ℤ)}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `2d g(x)` minus the sum of `g` over the neighbours. -/
def latLap (g : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  ∑ j : Fin d, (2 * g x - g (x + Pi.single j 1) - g (x - Pi.single j 1))

lemma sum_subtype_ite_le {g : (Fin d → ℤ) → ℝ} (hg : ∀ x, 0 < g x) (z : Fin d → ℤ) :
    ∑ y : {x // x ∈ S}, (if y.1 = z then g y.1 else 0) ≤ g z := by
  by_cases hz : z ∈ S
  · rw [Finset.sum_eq_single (⟨z, hz⟩ : {x // x ∈ S})]
    · simp
    · intro y _ hy
      exact ite_eq_right fun h => hy (Subtype.ext h)
    · simp
  · rw [Finset.sum_eq_zero fun y _ => ite_eq_right fun h : y.1 = z => hz (h ▸ y.2)]
    exact (hg z).le

lemma sum_neighbors_le {g : (Fin d → ℤ) → ℝ} (hg : ∀ x, 0 < g x) (x : {x // x ∈ S}) :
    (∑ y : {x // x ∈ S}, if (regionGraph S).Adj x y then g y.1 / g x.1 else 0) ≤
      2 * d - latLap g x.1 / g x.1 := by
  have h0 := hg x.1
  have h1 : (∑ y : {x // x ∈ S}, if (regionGraph S).Adj x y then g y.1 else 0) ≤
      ∑ j : Fin d, (g (x.1 + Pi.single j 1) + g (x.1 - Pi.single j 1)) := by
    calc _ ≤ ∑ y : {x // x ∈ S}, ∑ j : Fin d, ((if y.1 = x.1 + Pi.single j 1 then g y.1 else 0) +
            if y.1 = x.1 - Pi.single j 1 then g y.1 else 0) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hnn : ∀ j : Fin d, 0 ≤ (if y.1 = x.1 + Pi.single j 1 then g y.1 else 0) +
              if y.1 = x.1 - Pi.single j 1 then g y.1 else 0 := fun j => by
            have := hg y.1
            split_ifs <;> linarith
          have hy := hg y.1
          split_ifs with h
          · obtain ⟨j, hj⟩ := h
            refine le_trans ?_ (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j))
            rcases hj with hj | hj
            · rw [ite_eq_left hj]
              have : (0 : ℝ) ≤ if y.1 = x.1 - Pi.single j 1 then g y.1 else 0 := by
                split_ifs <;> linarith
              linarith
            · have hj' : y.1 = x.1 - Pi.single j 1 := by rw [hj, add_sub_cancel_right]
              rw [ite_eq_left hj']
              have : (0 : ℝ) ≤ if y.1 = x.1 + Pi.single j 1 then g y.1 else 0 := by
                split_ifs <;> linarith
              linarith
          · exact Finset.sum_nonneg fun j _ => hnn j
      _ ≤ _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Finset.sum_add_distrib]
          exact add_le_add (sum_subtype_ite_le hg _) (sum_subtype_ite_le hg _)
  have h2 : (∑ y : {x // x ∈ S}, if (regionGraph S).Adj x y then g y.1 / g x.1 else 0) =
      (∑ y : {x // x ∈ S}, if (regionGraph S).Adj x y then g y.1 else 0) / g x.1 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  have h3 : latLap g x.1 = 2 * d * g x.1 -
      ∑ j : Fin d, (g (x.1 + Pi.single j 1) + g (x.1 - Pi.single j 1)) := by
    unfold latLap
    rw [show (2 * d * g x.1 : ℝ) = ∑ _j : Fin d, 2 * g x.1 by simp; ring, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, h3, sub_div, mul_div_cancel_right₀ _ h0.ne']
  have := div_le_div_of_nonneg_right h1 h0.le
  linarith

/-- Kinetic energy of one vacancy, missing neighbours included. -/
theorem kinetic_jacobi (s : SignRule {x // x ∈ S}) {ψ : TJConf {x // x ∈ S} → H} (hψ : OneVac ψ)
    (h1 : nsq ψ = 1) {g : (Fin d → ℤ) → ℝ} (hg : ∀ x, 0 < g x) :
    (∑ x : {x // x ∈ S}, ∑ y : {x // x ∈ S}, if (regionGraph S).Adj x y then
        g x.1 * g y.1 * ordCost s x y (divHole (fun z => g z.1) ψ) else 0) +
      ∑ x : {x // x ∈ S}, latLap g x.1 / g x.1 * vacProb x ψ ≤
    qf (tjHopMat s (regionGraph S)) ψ + 2 * d := by
  rw [hop_jacobi s (regionGraph S) hψ (g := fun z => g z.1) fun x => hg x.1]
  have h2 : (2 * d : ℝ) = ∑ x : {x // x ∈ S}, 2 * d * vacProb x ψ := by
    rw [← Finset.mul_sum, sum_vacProb hψ, h1, mul_one]
  have h3 : ∑ x : {x // x ∈ S}, latLap g x.1 / g x.1 * vacProb x ψ ≤
      (∑ x : {x // x ∈ S}, 2 * d * vacProb x ψ) - ∑ x : {x // x ∈ S},
        (∑ y : {x // x ∈ S}, if (regionGraph S).Adj x y then g y.1 / g x.1 else 0) * vacProb x ψ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ (vacProb_nonneg x ψ)
    linarith [sum_neighbors_le hg x]
  rw [← h2] at h3
  linarith

end Region

end HubbardCoexistence.Phys.Droplet
