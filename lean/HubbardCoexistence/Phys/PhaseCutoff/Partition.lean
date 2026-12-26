-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Droplet
public import HubbardCoexistence.Phys.Exclusion.Sos
public import HubbardCoexistence.Phys.Crossover.Singlet
public import HubbardCoexistence.Phys.Compare.Fill
import Mathlib

/-! # A quadratic partition with one event per region

For angles `α i x ∈ [0, π/2]` the event `i` has the amplitude `∏ cos (α i x)` over the vacancies `x`. The
branches are the subsets `F` of failed events. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.PhaseCutoff

open scoped BigOperators InnerProductSpace
open Exclusion (edgeHop edgeWt edgeWt_swap qf_tjHopMat)
open Crossover (sngl)

/-! ### Products over subsets -/

section Subsets

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sum_subsets (f g : ι → ℝ) :
    ∑ F : Finset ι, ∏ i, (if i ∈ F then g i else f i) = ∏ i, (g i + f i) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
  congr 1
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext i; simp

omit [Fintype ι] [DecidableEq ι] in
lemma one_sub_prod_le (S : Finset ι) (p : ι → ℝ) (h : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1) :
    1 - ∏ i ∈ S, p i ≤ ∑ i ∈ S, (1 - p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have h1 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h2 := h a (Finset.mem_insert_self a S)
    have h3 : ∏ i ∈ S, p i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => (h i (Finset.mem_insert_of_mem hi)).1)
        fun i hi => (h i (Finset.mem_insert_of_mem hi)).2
    have h4 : 0 ≤ ∏ i ∈ S, p i := Finset.prod_nonneg fun i hi => (h i (Finset.mem_insert_of_mem hi)).1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    nlinarith

end Subsets

/-- The spherical distance shrinks when both cosines are multiplied by the same number. -/
lemma overlap_ge {A a b : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) :
    Real.cos (a - b) ≤ A * Real.cos a * (A * Real.cos b) +
      √(1 - (A * Real.cos a) ^ 2) * √(1 - (A * Real.cos b) ^ 2) := by
  have hA2 : A ^ 2 ≤ 1 := pow_le_one₀ hA0 hA1
  have e : ∀ t : ℝ, 1 - (A * Real.cos t) ^ 2 = Real.sin t ^ 2 + (1 - A ^ 2) * Real.cos t ^ 2 := fun t => by
    linear_combination (-1 : ℝ) * Real.sin_sq_add_cos_sq t
  have h0 : ∀ t : ℝ, 0 ≤ 1 - (A * Real.cos t) ^ 2 := fun t => by
    rw [e]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have h1 : Real.sin a * Real.sin b + (1 - A ^ 2) * (Real.cos a * Real.cos b) ≤
      √(1 - (A * Real.cos a) ^ 2) * √(1 - (A * Real.cos b) ^ 2) := by
    rw [← Real.sqrt_mul (h0 a)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [e, e]
    have h2 : 0 ≤ 1 - A ^ 2 := by linarith
    nlinarith [mul_nonneg h2 (sq_nonneg (Real.sin a * Real.cos b - Real.cos a * Real.sin b))]
  rw [Real.cos_sub]
  nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The amplitude of one event -/

/-- Amplitude of the event that no vacancy is seen, for the angles `a`. -/
def fac (a : V → ℝ) (η : TJConf V) : ℝ := ∏ x ∈ holes η, Real.cos (a x)

/-- Amplitude of the complementary event. -/
def cofac (a : V → ℝ) (η : TJConf V) : ℝ := √(1 - fac a η ^ 2)

/-- Angles between `0` and `π / 2`. -/
def IsAngle (a : V → ℝ) : Prop := ∀ x, 0 ≤ a x ∧ a x ≤ Real.pi / 2

omit [Fintype V] [DecidableEq V] in
lemma IsAngle.cos_mem {a : V → ℝ} (ha : IsAngle a) (x : V) : 0 ≤ Real.cos (a x) ∧ Real.cos (a x) ≤ 1 :=
  ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [(ha x).1, Real.pi_pos], (ha x).2⟩, Real.cos_le_one _⟩

omit [DecidableEq V] in
lemma fac_nonneg {a : V → ℝ} (ha : IsAngle a) (η : TJConf V) : 0 ≤ fac a η :=
  Finset.prod_nonneg fun x _ => (ha.cos_mem x).1

omit [DecidableEq V] in
lemma fac_le_one {a : V → ℝ} (ha : IsAngle a) (η : TJConf V) : fac a η ≤ 1 :=
  Finset.prod_le_one₀ (fun x _ => (ha.cos_mem x).1) fun x _ => (ha.cos_mem x).2

omit [DecidableEq V] in
lemma cofac_sq {a : V → ℝ} (ha : IsAngle a) (η : TJConf V) : cofac a η ^ 2 = 1 - fac a η ^ 2 :=
  Real.sq_sqrt (by linarith [pow_le_one₀ (n := 2) (fac_nonneg ha η) (fac_le_one ha η)])

omit [DecidableEq V] in
/-- The complementary event needs a vacancy at a site with a nonzero angle. -/
lemma cofac_sq_le {a : V → ℝ} (ha : IsAngle a) (η : TJConf V) :
    cofac a η ^ 2 ≤ ∑ x ∈ holes η, Real.sin (a x) ^ 2 := by
  rw [cofac_sq ha, fac, ← Finset.prod_pow]
  refine (one_sub_prod_le _ _ fun x _ => ⟨sq_nonneg _, ?_⟩).trans (le_of_eq ?_)
  · exact pow_le_one₀ (ha.cos_mem x).1 (ha.cos_mem x).2
  · exact Finset.sum_congr rfl fun x _ => by rw [Real.sin_sq]

/-- Overlap of the two resolutions before and after a vacancy move. -/
lemma overlap_bounds {a : V → ℝ} (ha : IsAngle a) {x y : V} {η : TJConf V} (hx : η x = none)
    (hy : η y ≠ none) :
    1 - (a x - a y) ^ 2 / 2 ≤ cofac a (swapAt x y η) * cofac a η + fac a (swapAt x y η) * fac a η ∧
      cofac a (swapAt x y η) * cofac a η + fac a (swapAt x y η) * fac a η ≤ 1 := by
  constructor
  · have hxm : x ∈ holes η := by simp [holes, hx]
    have hyn : y ∉ (holes η).erase x := fun h => hy (by simpa [holes] using Finset.mem_of_mem_erase h)
    set A : ℝ := ∏ z ∈ (holes η).erase x, Real.cos (a z) with hA
    have hA0 : 0 ≤ A := Finset.prod_nonneg fun z _ => (ha.cos_mem z).1
    have hA1 : A ≤ 1 := Finset.prod_le_one₀ (fun z _ => (ha.cos_mem z).1) fun z _ => (ha.cos_mem z).2
    have h1 : fac a η = A * Real.cos (a x) := by
      rw [fac, ← Finset.prod_erase_mul _ _ hxm]
    have h2 : fac a (swapAt x y η) = A * Real.cos (a y) := by
      rw [fac, Compare.holes_swapAt hx hy, Finset.prod_insert hyn, mul_comm]
    have h3 := overlap_ge (a := a y) (b := a x) hA0 hA1
    have h4 := Real.one_sub_sq_div_two_le_cos (x := a y - a x)
    unfold cofac
    rw [h1, h2]
    have h5 : (a x - a y) ^ 2 = (a y - a x) ^ 2 := by ring
    linarith
  · have h1 := cofac_sq ha η
    have h2 := cofac_sq ha (swapAt x y η)
    nlinarith [sq_nonneg (cofac a (swapAt x y η) - cofac a η), sq_nonneg (fac a (swapAt x y η) - fac a η)]

/-! ### The branches -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Amplitude of the branch in which exactly the events in `F` fail. -/
def branch (α : ι → V → ℝ) (F : Finset ι) (η : TJConf V) : ℝ :=
  ∏ i, if i ∈ F then cofac (α i) η else fac (α i) η

omit [DecidableEq V] in
lemma branch_holes (α : ι → V → ℝ) (F : Finset ι) {η η' : TJConf V} (h : holes η' = holes η) :
    branch α F η' = branch α F η := by
  unfold branch cofac fac; rw [h]

omit [DecidableEq V] in
lemma sum_branch_mul (α : ι → V → ℝ) (η η' : TJConf V) :
    ∑ F, branch α F η' * branch α F η =
      ∏ i, (cofac (α i) η' * cofac (α i) η + fac (α i) η' * fac (α i) η) := by
  rw [← sum_subsets]
  refine Finset.sum_congr rfl fun F _ => ?_
  unfold branch
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl

omit [DecidableEq V] in
lemma sum_branch_sq {α : ι → V → ℝ} (hα : ∀ i, IsAngle (α i)) (η : TJConf V) :
    ∑ F, branch α F η ^ 2 = 1 := by
  simp_rw [sq (branch α _ η)]
  rw [sum_branch_mul]
  refine Finset.prod_eq_one fun i _ => ?_
  have := cofac_sq (hα i) η
  nlinarith

omit [DecidableEq V] in
/-- Total weight of the branches in which the event `i` fails. -/
lemma sum_branch_sq_mem {α : ι → V → ℝ} (hα : ∀ i, IsAngle (α i)) (i : ι) (η : TJConf V) :
    ∑ F with i ∈ F, branch α F η ^ 2 = cofac (α i) η ^ 2 := by
  have h1 : ∀ F : Finset ι, (if i ∈ F then branch α F η ^ 2 else 0) =
      ∏ k, if k ∈ F then cofac (α k) η ^ 2 else if k = i then 0 else fac (α k) η ^ 2 := by
    intro F
    split_ifs with h
    · unfold branch
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k ∈ F
      · simp [hk]
      · have : k ≠ i := fun e => hk (e ▸ h)
        simp [hk, this]
    · symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])
  rw [Finset.sum_filter, Finset.sum_congr rfl fun F _ => h1 F, sum_subsets,
    Finset.prod_eq_single i]
  · simp
  · intro k _ hk
    rw [ite_eq_right hk, cofac_sq (hα k)]; ring
  · simp

omit [DecidableEq V] in
/-- A branch without the event `i` has no vacancy where the angle `α i` is a right angle. -/
lemma branch_eq_zero {α : ι → V → ℝ} {F : Finset ι} {i : ι} (hi : i ∉ F) {x : V}
    (hx : α i x = Real.pi / 2) {η : TJConf V} (h : η x = none) : branch α F η = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [ite_eq_right hi]
  exact Finset.prod_eq_zero (i := x) (by simp [holes, h]) (by rw [hx, Real.cos_pi_div_two])

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The vector of a branch. -/
def loc (α : ι → V → ℝ) (F : Finset ι) (φ : TJConf V → H) (η : TJConf V) : H := branch α F η • φ η

lemma nsq_loc (α : ι → V → ℝ) (F : Finset ι) (φ : TJConf V → H) :
    nsq (loc α F φ) = ∑ η, branch α F η ^ 2 * ‖φ η‖ ^ 2 :=
  Finset.sum_congr rfl fun η _ => by rw [loc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

lemma sum_nsq_loc {α : ι → V → ℝ} (hα : ∀ i, IsAngle (α i)) (φ : TJConf V → H) :
    ∑ F, nsq (loc α F φ) = nsq φ := by
  simp_rw [nsq_loc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun η _ => by rw [← Finset.sum_mul, sum_branch_sq hα, one_mul]

/-- Probability that the event `i` fails. -/
lemma sum_nsq_loc_mem {α : ι → V → ℝ} (hα : ∀ i, IsAngle (α i)) (i : ι) (φ : TJConf V → H) :
    ∑ F with i ∈ F, nsq (loc α F φ) ≤ ∑ x, Real.sin (α i x) ^ 2 * ∑ η, if η x = none then ‖φ η‖ ^ 2 else 0 := by
  simp_rw [nsq_loc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_branch_sq_mem hα]
  calc ∑ η, cofac (α i) η ^ 2 * ‖φ η‖ ^ 2
      ≤ ∑ η, (∑ x ∈ holes η, Real.sin (α i x) ^ 2) * ‖φ η‖ ^ 2 := by
        gcongr with η _
        exact cofac_sq_le (hα i) η
    _ = ∑ η, ∑ x, Real.sin (α i x) ^ 2 * (if η x = none then ‖φ η‖ ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [holes, Finset.sum_filter, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]

/-! ### Exchange -/

lemma sngl_loc (α : ι → V → ℝ) (F : Finset ι) (φ : TJConf V → H) (x y : V) :
    sngl x y (loc α F φ) = ∑ η, branch α F η ^ 2 *
      (if η x ≠ none ∧ η y ≠ none then ‖φ (swapAt x y η) - φ η‖ ^ 2 / 4 else 0) := by
  unfold sngl loc
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs with h
  · rw [branch_holes α F (Crossover.holes_swapAt h.1 h.2), ← smul_sub, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  · simp

lemma sum_sngl_loc {α : ι → V → ℝ} (hα : ∀ i, IsAngle (α i)) (φ : TJConf V → H) (x y : V) :
    ∑ F, sngl x y (loc α F φ) = sngl x y φ := by
  simp_rw [sngl_loc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun η _ => by rw [← Finset.sum_mul, sum_branch_sq hα, one_mul]

/-! ### Hopping -/

/-- Localization error of one ordered bond. -/
lemma sum_edgeHop_loc {α : ι → V → ℝ} (hα : ∀ i, IsAngle (α i)) (s : SignRule V)
    (φ : TJConf V → H) (x y : V) :
    edgeHop s φ x y - (∑ i, (α i x - α i y) ^ 2) / 2 * (√(vacProb x φ) * √(vacProb y φ)) ≤
      ∑ F, edgeHop s (loc α F φ) x y := by
  set e : ℝ := (∑ i, (α i x - α i y) ^ 2) / 2 with he
  have he0 : 0 ≤ e := by positivity
  let W : TJConf V → ℝ := fun η => ∑ F, branch α F (swapAt x y η) * branch α F η
  have hW : ∀ η, η x = none → η y ≠ none → 0 ≤ 1 - W η ∧ 1 - W η ≤ e := by
    intro η hx hy
    have hb := fun i => overlap_bounds (hα i) hx hy
    have h0 : ∀ i ∈ Finset.univ, 0 ≤ cofac (α i) (swapAt x y η) * cofac (α i) η +
        fac (α i) (swapAt x y η) * fac (α i) η := fun i _ =>
      add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (fac_nonneg (hα i) _) (fac_nonneg (hα i) _))
    have hWe : W η = _ := sum_branch_mul α η (swapAt x y η)
    rw [hWe]
    constructor
    · have := Finset.prod_le_one₀ h0 fun i _ => (hb i).2
      linarith
    · refine (one_sub_prod_le _ _ fun i hi => ⟨h0 i hi, (hb i).2⟩).trans ?_
      rw [he, Finset.sum_div]
      exact Finset.sum_le_sum fun i _ => by linarith [(hb i).1]
  have h1 : ∑ F, edgeHop s (loc α F φ) x y = ∑ η, if η x = none ∧ η y ≠ none then
      W η * (holeSign s x y η * ⟪φ (swapAt x y η), φ η⟫_ℝ) else 0 := by
    unfold edgeHop
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    split_ifs
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun F _ => ?_
      rw [loc, loc, real_inner_smul_left, real_inner_smul_right]
      ring
    · simp
  have h2 : edgeHop s φ x y - ∑ F, edgeHop s (loc α F φ) x y ≤
      ∑ η, e * ((if η x = none ∧ η y ≠ none then ‖φ (swapAt x y η)‖ else 0) *
        if η x = none ∧ η y ≠ none then ‖φ η‖ else 0) := by
    rw [h1]
    unfold edgeHop
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun η _ => ?_
    split_ifs with h
    · obtain ⟨h3, h4⟩ := hW η h.1 h.2
      have h5 : holeSign s x y η * ⟪φ (swapAt x y η), φ η⟫_ℝ ≤ ‖φ (swapAt x y η)‖ * ‖φ η‖ := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        calc _ ≤ 1 * (‖φ (swapAt x y η)‖ * ‖φ η‖) :=
              mul_le_mul (Compare.abs_holeSign s x y η) (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      calc _ = (1 - W η) * (holeSign s x y η * ⟪φ (swapAt x y η), φ η⟫_ℝ) := by ring
        _ ≤ (1 - W η) * (‖φ (swapAt x y η)‖ * ‖φ η‖) := by gcongr
        _ ≤ _ := by gcongr
    · simp
  have h3 : ∑ η, ((if η x = none ∧ η y ≠ none then ‖φ (swapAt x y η)‖ else 0) *
        if η x = none ∧ η y ≠ none then ‖φ η‖ else 0) ≤ √(vacProb y φ) * √(vacProb x φ) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · calc _ = edgeWt φ y x := by
            rw [← edgeWt_swap]
            exact Finset.sum_congr rfl fun η _ => by split_ifs <;> simp
        _ ≤ _ := Finset.sum_le_sum fun η _ => by
            by_cases h : η y = none <;> by_cases h' : η x = none <;> simp [h, h']
    · exact Finset.sum_le_sum fun η _ => by
        by_cases h : η y = none <;> by_cases h' : η x = none <;> simp [h, h']
  rw [← Finset.mul_sum] at h2
  have h4 := mul_le_mul_of_nonneg_left h3 he0
  linarith [mul_comm (√(vacProb y φ)) (√(vacProb x φ))]

/-- Localization error of the projected hopping. -/
theorem sum_qf_loc {α : ι → V → ℝ} (hα : ∀ i, IsAngle (α i)) (s : SignRule V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (φ : TJConf V → H) :
    ∑ F, qf (tjHopMat s G) (loc α F φ) ≤ qf (tjHopMat s G) φ +
      ∑ x, ∑ y, if G.Adj x y then
        (∑ i, (α i x - α i y) ^ 2) / 2 * (√(vacProb x φ) * √(vacProb y φ)) else 0 := by
  simp_rw [qf_tjHopMat]
  have h1 : (∑ x, ∑ y, if G.Adj x y then edgeHop s φ x y else 0) -
      (∑ x, ∑ y, if G.Adj x y then
        (∑ i, (α i x - α i y) ^ 2) / 2 * (√(vacProb x φ) * √(vacProb y φ)) else 0) ≤
      ∑ F, ∑ x, ∑ y, if G.Adj x y then edgeHop s (loc α F φ) x y else 0 := by
    have h2 : ∑ F, ∑ x, ∑ y, (if G.Adj x y then edgeHop s (loc α F φ) x y else 0) =
        ∑ x, ∑ y, ∑ F, if G.Adj x y then edgeHop s (loc α F φ) x y else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs
    · exact sum_edgeHop_loc hα s φ x y
    · simp
  rw [Finset.sum_neg_distrib]
  linarith

end HubbardCoexistence.Phys.PhaseCutoff
