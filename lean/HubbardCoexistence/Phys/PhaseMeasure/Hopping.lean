-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Measurement.Kinetic
public import HubbardCoexistence.Phys.Droplet
import HubbardCoexistence.Phys.Compare.Fill
import HubbardCoexistence.Phys.Crossover
import Mathlib

/-! # The kinetic form of any number of vacancies under the measurement -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.PhaseMeasure

open scoped BigOperators InnerProductSpace
open Measurement

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Functions of the vacancy set -/

/-- Multiplication by a function of the configuration. -/
def dia (c : TJConf V → ℝ) : Amp V →L[ℂ] Amp V := LinearMap.toContinuousLinearMap
  { toFun := fun φ => WithLp.toLp 2 fun η => (c η : ℂ) * φ η
    map_add' := fun φ χ => by ext η; simp [mul_add]
    map_smul' := fun z φ => by ext η; simp [mul_left_comm] }

@[simp] lemma dia_apply (c : TJConf V → ℝ) (φ : Amp V) (η : TJConf V) :
    dia c φ η = (c η : ℂ) * φ η := rfl

/-- Functions that do not change when two electrons trade places. -/
def HoleFun (c : TJConf V → ℝ) : Prop :=
  ∀ (u v : V) (η : TJConf V), η u ≠ none → η v ≠ none → c (swapAt u v η) = c η

lemma holeFun_comp (f : Finset V → ℝ) : HoleFun fun η : TJConf V => f (holes η) :=
  fun u v η hu hv => by dsimp only; rw [Crossover.holes_swapAt hu hv]

lemma dia_comm_sing {c : TJConf V → ℝ} (hc : HoleFun c) (u v : V) :
    Commute (dia c) (sing u v : Amp V →L[ℂ] Amp V) := by
  ext φ η
  change dia c (sing u v φ) η = sing u v (dia c φ) η
  rw [dia_apply, sing_apply, sing_apply]
  split_ifs with h
  · rw [dia_apply, dia_apply, hc u v η h.1 h.2]; ring
  · rw [mul_zero]

lemma dia_comm_exOp {c : TJConf V → ℝ} (hc : HoleFun c) (w : V → V → ℝ) :
    Commute (dia c) (exOp w) :=
  Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ =>
    (dia_comm_sing hc u v).smul_right _

lemma norm_dia_sq (c : TJConf V → ℝ) (φ : Amp V) :
    ‖dia c φ‖ ^ 2 = ∑ η, c η ^ 2 * ‖φ η‖ ^ 2 := by
  rw [norm_sq_eq]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [dia_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### Vacancy probabilities -/

lemma vacProb_eq (x : V) (φ : Amp V) : vacProb x (fun η => φ η) = ‖vac x φ‖ ^ 2 := by
  rw [norm_sq_eq]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [vac_apply]
  split_ifs <;> simp

lemma sum_vac_card {h : ℕ} {φ : Amp V} (hφ : SuppOn (fun η => (holes η).card = h) fun η => φ η) :
    ∑ x, ‖vac x φ‖ ^ 2 = h * ‖φ‖ ^ 2 := by
  simp_rw [norm_sq_eq, vac_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hη : (holes η).card = h
  · have e : ∀ x, ‖(if η x = none then φ η else 0)‖ ^ 2 = if η x = none then ‖φ η‖ ^ 2 else 0 := by
      intro x; split_ifs <;> simp
    simp_rw [e]
    rw [← Finset.sum_filter, Finset.sum_const]
    change (holes η).card • _ = _
    rw [hη, nsmul_eq_mul]
  · have := hφ η hη
    dsimp only at this
    simp [this]

/-- The number of vacancies is not changed by the measurement. -/
lemma suppOn_meas {N : ℕ} [NeZero N] {I : Type*} [Fintype I] [DecidableEq I] (w : I → V → V → ℝ)
    (ω : I → ZMod N) {h : ℕ} {φ : Amp V} (hφ : SuppOn (fun η => (holes η).card = h) fun η => φ η) :
    SuppOn (fun η => (holes η).card = h) fun η => meas (fun i => exOp (w i)) ω φ η := by
  set c : TJConf V → ℝ := fun η => if (holes η).card = h then 1 else 0 with hc
  have hcf : HoleFun c := holeFun_comp fun X => if X.card = h then 1 else 0
  have h1 : dia c φ = φ := by
    ext η
    rw [dia_apply]
    by_cases hη : (holes η).card = h
    · simp [hc, hη]
    · have := hφ η hη
      dsimp only at this
      rw [this, mul_zero]
  have h2 := commute_meas (A := fun i => exOp (w i)) (fun i => dia_comm_exOp hcf (w i)) ω φ
  rw [h1] at h2
  intro η hη
  dsimp only
  rw [← h2, dia_apply]
  simp [hc, hη]

/-! ### Bond costs as squared norms -/

variable (s : SignRule V)

/-- Both sites vacant. -/
def bothVac (x y : V) (η : TJConf V) : ℝ := if η x = none ∧ η y = none then 1 else 0

/-- A vacancy at `x` that can move to `y`. -/
def movable (x y : V) (η : TJConf V) : ℝ := if η x = none ∧ η y ≠ none then 1 else 0

/-- The sign of the move, zero if there is none. -/
def moveSign (x y : V) (η : TJConf V) : ℝ :=
  if η x = none ∧ η y ≠ none then holeSign s x y η else 0

omit [Fintype V] in
lemma bothVac_holeFun (x y : V) : HoleFun (bothVac x y) := fun u v η hu hv => by
  unfold bothVac
  simp only [sw_none_iff ⟨hu, hv⟩]

omit [Fintype V] in
lemma movable_holeFun (x y : V) : HoleFun (movable x y) := fun u v η hu hv => by
  unfold movable
  simp only [ne_eq, sw_none_iff ⟨hu, hv⟩]

lemma moveSign_holeFun (x y : V) : HoleFun (moveSign s x y) := fun u v η hu hv => by
  unfold moveSign holeSign
  simp only [ne_eq, sw_none_iff ⟨hu, hv⟩, Crossover.holes_swapAt hu hv]

/-- The covariant difference along `(x, y)`. -/
def covDiff (x y : V) : Amp V →L[ℂ] Amp V := dia (movable x y) * sw x y - dia (moveSign s x y)

lemma covDiff_apply (x y : V) (φ : Amp V) :
    covDiff s x y φ = dia (movable x y) (sw x y φ) - dia (moveSign s x y) φ := rfl

lemma ordCost_eq (x y : V) (φ : Amp V) :
    ordCost s x y (fun η => φ η) = ‖dia (bothVac x y) φ‖ ^ 2 + 1 / 2 * ‖covDiff s x y φ‖ ^ 2 := by
  rw [norm_dia_sq, norm_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [covDiff_apply, PiLp.sub_apply, dia_apply, dia_apply, sw_apply]
  unfold bothVac movable moveSign
  by_cases hx : η x = none <;> by_cases hy : η y = none <;> simp [hx, hy]

lemma norm_moveSign_le (x y : V) (φ : Amp V) : ‖dia (moveSign s x y) φ‖ ≤ ‖vac x φ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_dia_sq, norm_sq_eq]
  refine Finset.sum_le_sum fun η _ => ?_
  rw [vac_apply]
  unfold moveSign
  by_cases hx : η x = none
  · by_cases hy : η y = none
    · simp [hx, hy]
    · have h1 : holeSign s x y η ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one]; exact Compare.abs_holeSign s x y η
      simp only [hx, hy, ne_eq, not_false_eq_true, and_self, ite_true]
      exact mul_le_of_le_one_left (sq_nonneg _) h1
  · simp [hx]

variable {s}

/-- The kinetic form as a sum of squared norms. -/
lemma kin_eq (G : SimpleGraph V) [DecidableRel G.Adj] (φ : Amp V) :
    kin s G (fun η => φ η) =
      (∑ x, ∑ y, (if G.Adj x y then (1 / 2 : ℝ) else 0) * ‖covDiff s x y φ‖ ^ 2) +
        ∑ x, ∑ y, (if G.Adj x y then (1 : ℝ) else 0) * ‖dia (bothVac x y) φ‖ ^ 2 := by
  unfold kin
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [ordCost_eq]; ring
  · ring

lemma norm_dia_expI {c : TJConf V → ℝ} (hc : HoleFun c) (w : V → V → ℝ) (φ : Amp V) :
    ‖dia c (expI (exOp w) φ)‖ = ‖dia c φ‖ := by
  have := congrArg (fun T : Amp V →L[ℂ] Amp V => T φ) (commute_expI (dia_comm_exOp hc w)).eq
  change dia c (expI (exOp w) φ) = expI (exOp w) (dia c φ) at this
  rw [this, norm_expI_apply (exOp_selfAdjoint w)]

/-- One unitary step changes a covariant difference by at most its transport defect. -/
lemma norm_covDiff_expI_le {w : V → V → ℝ} {δ : ℝ} (x y : V)
    (htr : ‖sw x y * exOp w * sw x y - exOp w‖ ≤ δ) (φ : Amp V) :
    ‖covDiff s x y (expI (exOp w) φ)‖ ≤ ‖covDiff s x y φ‖ + δ * ‖vac x φ‖ := by
  have hsa := exOp_selfAdjoint w
  set w' : V → V → ℝ := fun u v => w (Equiv.swap x y u) (Equiv.swap x y v) with hw'
  have hU : sw x y * expI (exOp w) * sw x y = expI (exOp w') := by
    rw [← expI_conj (sw_mul_sw x y) (sw_mul_sw x y), sw_exOp_sw]
  have e1 : sw x y (expI (exOp w) φ) = expI (exOp w') (sw x y φ) := by
    rw [← hU]
    change _ = sw x y (expI (exOp w) ((sw x y * sw x y) φ))
    rw [sw_mul_sw]; rfl
  have c1 := congrArg (fun T : Amp V →L[ℂ] Amp V => T (sw x y φ))
    (commute_expI (dia_comm_exOp (movable_holeFun x y) w')).eq
  change dia (movable x y) (expI (exOp w') (sw x y φ)) =
    expI (exOp w') (dia (movable x y) (sw x y φ)) at c1
  have c2 := congrArg (fun T : Amp V →L[ℂ] Amp V => T φ)
    (commute_expI (dia_comm_exOp (moveSign_holeFun s x y) w)).eq
  change dia (moveSign s x y) (expI (exOp w) φ) = expI (exOp w) (dia (moveSign s x y) φ) at c2
  have e2 : covDiff s x y (expI (exOp w) φ) = expI (exOp w') (covDiff s x y φ) +
      (expI (exOp w') - expI (exOp w)) (dia (moveSign s x y) φ) := by
    rw [covDiff_apply, covDiff_apply, e1, c1, c2, map_sub, sub_apply]; abel
  rw [e2]
  refine (norm_add_le _ _).trans (add_le_add (norm_expI_apply (exOp_selfAdjoint w') _).le ?_)
  have hδ : ‖expI (exOp w') - expI (exOp w)‖ ≤ δ := by
    refine (norm_expI_sub_le (exOp_selfAdjoint w') hsa).trans ?_
    rw [← sw_exOp_sw]; exact htr
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul hδ (norm_moveSign_le s x y φ) (norm_nonneg _) ((norm_nonneg _).trans hδ))

/-- One unitary step raises the square root of the kinetic form by at most its transport defect. -/
theorem kin_expI_le {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : DegLe G Δ)
    {w : V → V → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (htr : ∀ x y, ‖sw x y * exOp w * sw x y - exOp w‖ ≤ δ) {h : ℕ} {φ : Amp V}
    (hφ : SuppOn (fun η => (holes η).card = h) fun η => φ η) :
    kin s G (fun η => expI (exOp w) φ η) ≤
      (Real.sqrt (kin s G fun η => φ η) + δ * Real.sqrt (Δ / 2 * (h * ‖φ‖ ^ 2))) ^ 2 := by
  rw [kin_eq, kin_eq]
  simp_rw [norm_dia_expI (bothVac_holeFun _ _)]
  set R := ∑ x, ∑ y, (if G.Adj x y then (1 : ℝ) else 0) * ‖dia (bothVac x y) φ‖ ^ 2 with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    split_ifs <;> positivity
  have hm := mink (ι := V × V) (fun q => if G.Adj q.1 q.2 then (1 / 2 : ℝ) else 0)
    (fun q => ‖covDiff s q.1 q.2 (expI (exOp w) φ)‖) (fun q => ‖covDiff s q.1 q.2 φ‖)
    (fun q => δ * ‖vac q.1 φ‖) (fun q => by split_ifs <;> norm_num) (fun _ => norm_nonneg _)
    (fun q => norm_covDiff_expI_le q.1 q.2 (htr q.1 q.2) φ) hR0
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hm
  refine hm.trans (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ?_) 2)
  have hlast : ∑ x, ∑ y, (if G.Adj x y then (1 / 2 : ℝ) else 0) * (δ * ‖vac x φ‖) ^ 2 ≤
      (δ * Real.sqrt (Δ / 2 * (h * ‖φ‖ ^ 2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← sum_vac_card hφ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_pow]
    have h1 : ((Finset.univ.filter fun y => G.Adj x y).card : ℝ) ≤ Δ := by exact_mod_cast hΔ x
    have h2 : 0 ≤ δ ^ 2 * ‖vac x φ‖ ^ 2 := by positivity
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hlast⟩

/-- The averaged kinetic form of the measured state. -/
theorem sum_kin_meas {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : DegLe G Δ)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → V → V → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (htr : ∀ (a : I → ZMod N) (x y : V),
      ‖sw x y * gen (fun i => exOp (w i)) a * sw x y - gen (fun i => exOp (w i)) a‖ ≤ δ)
    {h : ℕ} {φ : Amp V} (hφ : SuppOn (fun η => (holes η).card = h) fun η => φ η) :
    ∑ ω : I → ZMod N, kin s G (fun η => meas (fun i => exOp (w i)) ω φ η) ≤
      (Real.sqrt (kin s G fun η => φ η) + δ * Real.sqrt (Δ / 2 * (h * ‖φ‖ ^ 2))) ^ 2 := by
  set A : I → Amp V →L[ℂ] Amp V := fun i => exOp (w i) with hA
  have hgen : ∀ a : I → ZMod N, gen A a = exOp fun u v => ∑ i, ((a i).val : ℝ) * w i u v := gen_exOp w
  have e1 : ∑ ω : I → ZMod N, kin s G (fun η => meas A ω φ η) =
      ∑ a : I → ZMod N, wt a ^ 2 * kin s G (fun η => expI (gen A a) φ η) := by
    have piece : ∀ (c : ℝ) (L : Amp V →L[ℂ] Amp V), ∑ ω : I → ZMod N, c * ‖L (meas A ω φ)‖ ^ 2 =
        ∑ a : I → ZMod N, wt a ^ 2 * (c * ‖L (expI (gen A a) φ)‖ ^ 2) := by
      intro c L
      rw [← Finset.mul_sum, sum_norm_map_meas, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp_rw [kin_eq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    all_goals
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := I → ZMod N))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := I → ZMod N))]
      exact Finset.sum_congr rfl fun y _ => piece _ _
  rw [e1]
  calc ∑ a : I → ZMod N, wt a ^ 2 * kin s G (fun η => expI (gen A a) φ η)
      ≤ ∑ a : I → ZMod N, wt a ^ 2 *
          (Real.sqrt (kin s G fun η => φ η) + δ * Real.sqrt (Δ / 2 * (h * ‖φ‖ ^ 2))) ^ 2 := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hgen]
        refine kin_expI_le hΔ hδ (fun x y => ?_) hφ
        rw [← hgen]; exact htr a x y
    _ = _ := by rw [← Finset.sum_mul, sum_wt_sq hN, one_mul]

end HubbardCoexistence.Phys.PhaseMeasure
