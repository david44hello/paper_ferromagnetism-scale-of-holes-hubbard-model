-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Measurement.Reading
public import HubbardCoexistence.Phys.Measurement.Spin
public import HubbardCoexistence.Phys.Exclusion
public import HubbardCoexistence.Phys.Boxes
import Mathlib

/-! # Kinetic cost of one vacancy under the measurement -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Measurement

open scoped BigOperators InnerProductSpace

section General

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma amp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Amp V) (η : TJConf V) :
    (∑ i ∈ s, f i) η = ∑ i ∈ s, f i η := by simp

lemma amp_nsmul_apply (n : ℕ) (T : Amp V →L[ℂ] Amp V) (φ : Amp V) (η : TJConf V) :
    (n • T) φ η = (n : ℂ) * T φ η := by
  rw [← Nat.cast_smul_eq_nsmul ℂ n T]; rfl

lemma gen_exOp {N : ℕ} {I : Type*} [Fintype I] (w : I → V → V → ℝ) (a : I → ZMod N) :
    gen (fun i => exOp (w i)) a = exOp fun u v => ∑ i, ((a i).val : ℝ) * w i u v := by
  ext φ η
  have h1 : gen (fun i => exOp (w i)) a φ η = ∑ i, ((a i).val : ℂ) * (exOp (w i) φ η) := by
    unfold gen
    rw [sum_apply, amp_sum_apply]
    exact Finset.sum_congr rfl fun i _ => amp_nsmul_apply _ _ _ _
  rw [h1, exOp_apply]
  simp only [exOp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Degree of a site as a real number. -/
def dg (x : V) : ℝ := ((Finset.univ.filter fun y => G.Adj x y).card : ℝ)

/-- Transported differences of a one-vacancy state, with `D - dg x` extra units on each site. -/
def cost (D : ℝ) (φ : Amp V) : ℝ :=
  (∑ x, ∑ y, (if G.Adj x y then (1 / 2 : ℝ) else 0) * ‖vac x (sw x y φ - φ)‖ ^ 2) +
    ∑ x, (D - dg G x) * ‖vac x φ‖ ^ 2

/-- Exactly one vacancy. -/
def OneHole (φ : Amp V) : Prop := ∀ η, (holes η).card ≠ 1 → φ η = 0

omit [DecidableEq V] in
lemma sum_vac_sq [DecidableEq V] {φ : Amp V} (h : OneHole φ) : ∑ x, ‖vac x φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  simp_rw [norm_sq_eq, vac_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hη : (holes η).card = 1
  · have e : ∀ x, ‖(if η x = none then φ η else 0)‖ ^ 2 = if η x = none then ‖φ η‖ ^ 2 else 0 := by
      intro x; split_ifs <;> simp
    simp_rw [e]
    rw [← Finset.sum_filter, Finset.sum_const]
    change (holes η).card • _ = _
    rw [hη, one_smul]
  · simp [h η hη]

lemma oneHole_iff (φ : Amp V) : OneHole φ ↔ (∑ x, vac x : Amp V →L[ℂ] Amp V) φ = φ := by
  have e : ∀ η, (∑ x, vac x : Amp V →L[ℂ] Amp V) φ η = ((holes η).card : ℂ) * φ η := by
    intro η
    have h1 : (∑ x, vac x : Amp V →L[ℂ] Amp V) φ = ∑ x, vac x φ := by simp only [sum_apply]
    have h2 : (∑ x, vac x φ) η = ∑ x, vac x φ η := by simp
    rw [h1, h2]
    simp_rw [vac_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  constructor
  · intro h
    ext η
    rw [e]
    by_cases hη : (holes η).card = 1
    · rw [hη]; simp
    · rw [h η hη, mul_zero]
  · intro h η hη
    have h1 := congrArg (fun χ : Amp V => χ η) h
    simp only [e] at h1
    have h2 : ((holes η).card - 1 : ℂ) * φ η = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (by exact_mod_cast sub_eq_zero.mp h3) hη
    · exact h3

lemma holeSign_one (s : SignRule V) {x y : V} {η : TJConf V} (hx : η x = none)
    (h : (holes η).card = 1) : holeSign s x y η = 1 := by
  have hm : x ∈ holes η := by simp [holes, hx]
  have : (holes η).erase x = ∅ := by
    rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hm, h]
  unfold holeSign
  rw [this, Finset.prod_empty]

/-- Complexification. -/
def cplx (ψ : TJConf V → ℝ) : Amp V := WithLp.toLp 2 fun η => (ψ η : ℂ)

omit [DecidableEq V] in
@[simp] lemma cplx_apply (ψ : TJConf V → ℝ) (η : TJConf V) : cplx ψ η = (ψ η : ℂ) := rfl

omit [DecidableEq V] in
lemma norm_cplx [DecidableEq V] (ψ : TJConf V → ℝ) : ‖cplx ψ‖ ^ 2 = nsq ψ := by
  rw [norm_sq_eq]; unfold nsq
  exact Finset.sum_congr rfl fun η _ => by rw [cplx_apply, Complex.norm_real]

lemma ordCost_one (s : SignRule V) {x y : V} {ψ : TJConf V → ℝ}
    (hψ : SuppOn (fun η => (holes η).card = 1) ψ) (hxy : x ≠ y) :
    ordCost s x y ψ = (1 / 2) * ‖vac x (sw x y (cplx ψ) - cplx ψ)‖ ^ 2 := by
  rw [norm_sq_eq, Finset.mul_sum]
  unfold ordCost
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [vac_apply]
  by_cases hx : η x = none
  swap
  · simp [hx]
  simp only [ite_eq_left hx]
  have e : (sw x y (cplx ψ) - cplx ψ) η = ((ψ (swapAt x y η) - ψ η : ℝ) : ℂ) := by
    rw [PiLp.sub_apply, sw_apply, cplx_apply, cplx_apply]; push_cast; rfl
  rw [e, Complex.norm_real]
  by_cases hy : η y = none
  · rw [ite_eq_left hy]
    have two : ∀ ζ : TJConf V, ζ x = none → ζ y = none → ψ ζ = 0 := by
      intro ζ h1 h2
      refine hψ ζ fun hc => ?_
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
      have a : x ∈ holes ζ := by simp [holes, h1]
      have b : y ∈ holes ζ := by simp [holes, h2]
      rw [hz, Finset.mem_singleton] at a b
      exact hxy (a.trans b.symm)
    rw [two η hx hy, two (swapAt x y η) (by rw [sw_left]; exact hy) (by rw [sw_right]; exact hx)]
    simp
  · rw [ite_eq_right hy]
    by_cases hc : (holes η).card = 1
    · rw [holeSign_one s hx hc, one_smul]
    · have h1 : ψ η = 0 := hψ η hc
      have h2 : ψ (swapAt x y η) = 0 := by
        refine hψ _ fun h => hc ?_
        have h : (holes (swapAt x y η)).card = 1 := h
        rw [holes_swapAt_hop hx hy, hopTo] at h
        have hyn : y ∉ (holes η).erase x := by simp [holes, hy]
        rw [Finset.card_insert_of_notMem hyn] at h
        have := Finset.card_erase_add_one (show x ∈ holes η by simp [holes, hx])
        omega
      rw [h1, h2]; simp

/-- The cost is the shifted hopping energy. -/
theorem cost_cplx (s : SignRule V) (D : ℝ) {ψ : TJConf V → ℝ}
    (hψ : SuppOn (fun η => (holes η).card = 1) ψ) :
    cost G D (cplx ψ) = qf (tjHopMat s G) ψ + D * nsq ψ := by
  have hone : OneHole (cplx ψ) := fun η hη => by rw [cplx_apply, hψ η hη, Complex.ofReal_zero]
  have h1 := kinetic_sos s G ψ
  have h2 : kin s G ψ =
      ∑ x, ∑ y, (if G.Adj x y then (1 / 2 : ℝ) else 0) * ‖vac x (sw x y (cplx ψ) - cplx ψ)‖ ^ 2 := by
    unfold kin
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · exact ordCost_one s hψ (G.ne_of_adj h)
    · rw [zero_mul]
  have h3 : ∑ η, (∑ x ∈ holes η, dg G x) * ‖ψ η‖ ^ 2 = ∑ x, dg G x * ‖vac x (cplx ψ)‖ ^ 2 := by
    simp_rw [norm_sq_eq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun x => Finset.univ.filter fun η => η x = none)
      (by intro η x; simp [holes])]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [vac_apply, cplx_apply]
    split_ifs <;> simp
  have h4 := sum_vac_sq hone
  rw [norm_cplx] at h4
  unfold cost
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, h4, ← h2, ← h1, ← h3]
  unfold dg
  ring

/-- Weighted Minkowski inequality with a common remainder. -/
lemma mink {ι : Type*} [Fintype ι] (c p f h : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i)
    (hle : ∀ i, p i ≤ f i + h i) {R : ℝ} (hR : 0 ≤ R) :
    ∑ i, c i * p i ^ 2 + R ≤
      (Real.sqrt (∑ i, c i * f i ^ 2 + R) + Real.sqrt (∑ i, c i * h i ^ 2)) ^ 2 := by
  set F := ∑ i, c i * f i ^ 2 with hF
  set K := ∑ i, c i * h i ^ 2 with hK
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  have cs : ∑ i, c i * (f i * h i) ≤ Real.sqrt F * Real.sqrt K := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (c i) * f i)
      fun i => Real.sqrt (c i) * h i
    have e1 : ∀ i, Real.sqrt (c i) * f i * (Real.sqrt (c i) * h i) = c i * (f i * h i) := fun i => by
      linear_combination (f i * h i) * Real.mul_self_sqrt (hc i)
    have e2 : ∀ g : ι → ℝ, ∀ i, (Real.sqrt (c i) * g i) ^ 2 = c i * g i ^ 2 := fun g i => by
      rw [mul_pow, Real.sq_sqrt (hc i)]
    simp_rw [e1, e2] at h1
    rw [← Real.sqrt_mul hF0]
    exact Real.le_sqrt_of_sq_le h1
  have h1 : ∑ i, c i * p i ^ 2 ≤ F + 2 * ∑ i, c i * (f i * h i) + K := by
    rw [hF, hK, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 : p i ^ 2 ≤ (f i + h i) ^ 2 := pow_le_pow_left₀ (hp i) (hle i) 2
    have := mul_le_mul_of_nonneg_left h2 (hc i)
    linarith
  have h2 : Real.sqrt F * Real.sqrt K ≤ Real.sqrt (F + R) * Real.sqrt K :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
  rw [add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt hK0]
  linarith

variable {G}

/-- One unitary step raises the square root of the cost by at most its transport defect. -/
theorem cost_expI_le {D : ℝ} (hD : ∀ x, dg G x ≤ D) {w : V → V → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (htr : ∀ x y, ‖sw x y * exOp w * sw x y - exOp w‖ ≤ δ) {φ : Amp V} (hφ : OneHole φ) :
    cost G D (expI (exOp w) φ) ≤ (Real.sqrt (cost G D φ) + δ * Real.sqrt (D / 2) * ‖φ‖) ^ 2 := by
  have hsa := exOp_selfAdjoint w
  have hvac : ∀ x, ‖vac x (expI (exOp w) φ)‖ = ‖vac x φ‖ := by
    intro x
    have := congrArg (fun T : Amp V →L[ℂ] Amp V => T φ) (commute_expI (vac_comm_exOp x w)).eq
    change vac x (expI (exOp w) φ) = expI (exOp w) (vac x φ) at this
    rw [this, norm_expI_apply hsa]
  have hstep : ∀ x y, ‖vac x (sw x y (expI (exOp w) φ) - expI (exOp w) φ)‖ ≤
      ‖vac x (sw x y φ - φ)‖ + δ * ‖vac x φ‖ := by
    intro x y
    set w' : V → V → ℝ := fun u v => w (Equiv.swap x y u) (Equiv.swap x y v) with hw'
    have hU : sw x y * expI (exOp w) * sw x y = expI (exOp w') := by
      rw [← expI_conj (sw_mul_sw x y) (sw_mul_sw x y), sw_exOp_sw]
    have e1 : sw x y (expI (exOp w) φ) = expI (exOp w') (sw x y φ) := by
      rw [← hU]
      change _ = sw x y (expI (exOp w) ((sw x y * sw x y) φ))
      rw [sw_mul_sw]; rfl
    have e2 : sw x y (expI (exOp w) φ) - expI (exOp w) φ =
        expI (exOp w') (sw x y φ - φ) + (expI (exOp w') - expI (exOp w)) φ := by
      rw [e1, map_sub, sub_apply]; abel
    have c1 := congrArg (fun T : Amp V →L[ℂ] Amp V => T (sw x y φ - φ))
      (commute_expI (vac_comm_exOp x w')).eq
    change vac x (expI (exOp w') (sw x y φ - φ)) = expI (exOp w') (vac x (sw x y φ - φ)) at c1
    have c2 := congrArg (fun T : Amp V →L[ℂ] Amp V => T φ)
      ((commute_expI (vac_comm_exOp x w')).sub_right (commute_expI (vac_comm_exOp x w))).eq
    change vac x ((expI (exOp w') - expI (exOp w)) φ) =
      (expI (exOp w') - expI (exOp w)) (vac x φ) at c2
    rw [e2, map_add, c1, c2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_expI_apply (exOp_selfAdjoint w')]
    · refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine (norm_expI_sub_le (exOp_selfAdjoint w') hsa).trans ?_
      rw [← sw_exOp_sw]; exact htr x y
  have hR : 0 ≤ ∑ x, (D - dg G x) * ‖vac x φ‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sub_nonneg.mpr (hD x)) (by positivity)
  have hm := mink (ι := V × V) (fun q => if G.Adj q.1 q.2 then (1 / 2 : ℝ) else 0)
    (fun q => ‖vac q.1 (sw q.1 q.2 (expI (exOp w) φ) - expI (exOp w) φ)‖)
    (fun q => ‖vac q.1 (sw q.1 q.2 φ - φ)‖) (fun q => δ * ‖vac q.1 φ‖)
    (fun q => by split_ifs <;> norm_num) (fun _ => norm_nonneg _) (fun q => hstep q.1 q.2) hR
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hm
  unfold cost
  simp_rw [hvac]
  refine hm.trans (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ?_) 2)
  have hlast : ∑ x, ∑ y, (if G.Adj x y then (1 / 2 : ℝ) else 0) * (δ * ‖vac x φ‖) ^ 2 ≤
      (δ * Real.sqrt (D / 2) * ‖φ‖) ^ 2 := by
    have e : ∀ x, ∑ y, (if G.Adj x y then (1 / 2 : ℝ) else 0) * (δ * ‖vac x φ‖) ^ 2 =
        dg G x * (1 / 2) * (δ ^ 2 * ‖vac x φ‖ ^ 2) := by
      intro x
      rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_pow]
      rfl
    simp_rw [e]
    by_cases hne : Nonempty V
    · have hD0 : 0 ≤ D := le_trans (by unfold dg; positivity) (hD hne.some)
      calc ∑ x, dg G x * (1 / 2) * (δ ^ 2 * ‖vac x φ‖ ^ 2)
          ≤ ∑ x, D * (1 / 2) * (δ ^ 2 * ‖vac x φ‖ ^ 2) := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (hD x) (by norm_num)
        _ = D / 2 * δ ^ 2 * ‖φ‖ ^ 2 := by
            rw [← sum_vac_sq hφ, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
        _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    · have : IsEmpty V := not_nonempty_iff.mp hne
      simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hlast⟩

lemma cost_nonneg {D : ℝ} (hD : ∀ x, dg G x ≤ D) (φ : Amp V) : 0 ≤ cost G D φ := by
  refine add_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
    (Finset.sum_nonneg fun x _ => mul_nonneg (sub_nonneg.mpr (hD x)) (by positivity))
  split_ifs <;> positivity

/-- The averaged cost of the measured state. -/
theorem sum_cost_meas {N : ℕ} [NeZero N] (hN : 2 ≤ N) {I : Type*} [Fintype I] [DecidableEq I]
    {D : ℝ} (hD : ∀ x, dg G x ≤ D) (w : I → V → V → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (htr : ∀ (a : I → ZMod N) (x y : V),
      ‖sw x y * gen (fun i => exOp (w i)) a * sw x y - gen (fun i => exOp (w i)) a‖ ≤ δ)
    {φ : Amp V} (hφ : OneHole φ) :
    ∑ ω : I → ZMod N, cost G D (meas (fun i => exOp (w i)) ω φ) ≤
      (Real.sqrt (cost G D φ) + δ * Real.sqrt (D / 2) * ‖φ‖) ^ 2 := by
  set A : I → Amp V →L[ℂ] Amp V := fun i => exOp (w i) with hA
  have hgen : ∀ a : I → ZMod N, gen A a = exOp fun u v => ∑ i, ((a i).val : ℝ) * w i u v := gen_exOp w
  have e1 : ∑ ω : I → ZMod N, cost G D (meas A ω φ) =
      ∑ a : I → ZMod N, wt a ^ 2 * cost G D (expI (gen A a) φ) := by
    have piece : ∀ (c : ℝ) (L : Amp V →L[ℂ] Amp V), ∑ ω : I → ZMod N, c * ‖L (meas A ω φ)‖ ^ 2 =
        ∑ a : I → ZMod N, wt a ^ 2 * (c * ‖L (expI (gen A a) φ)‖ ^ 2) := by
      intro c L
      rw [← Finset.mul_sum, sum_norm_map_meas, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hsub : ∀ (x y : V) (χ : Amp V), vac x (sw x y χ - χ) = (vac x * (sw x y - 1)) χ :=
      fun x y χ => rfl
    unfold cost
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, hsub]
    congr 1
    · rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := I → ZMod N))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := I → ZMod N))]
      exact Finset.sum_congr rfl fun y _ => piece _ _
    · rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := I → ZMod N))]
      exact Finset.sum_congr rfl fun x _ => piece _ _
  rw [e1]
  calc ∑ a : I → ZMod N, wt a ^ 2 * cost G D (expI (gen A a) φ)
      ≤ ∑ a : I → ZMod N, wt a ^ 2 *
          (Real.sqrt (cost G D φ) + δ * Real.sqrt (D / 2) * ‖φ‖) ^ 2 := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hgen]
        refine cost_expI_le hD hδ (fun x y => ?_) hφ
        rw [← hgen]; exact htr a x y
    _ = _ := by rw [← Finset.sum_mul, sum_wt_sq hN, one_mul]

end General

end HubbardCoexistence.Phys.Measurement
