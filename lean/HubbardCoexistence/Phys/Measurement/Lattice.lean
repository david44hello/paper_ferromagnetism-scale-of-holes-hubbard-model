-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Measurement.Kinetic
import Mathlib

/-! # Lattice Dirichlet energy of the vacancy amplitude -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Measurement

open scoped BigOperators

variable {d : ℕ} (S : Finset (Fin d → ℤ))

/-- Extension by zero of a function on `S`. -/
def liftS (u : {x // x ∈ S} → ℝ) : (Fin d → ℤ) →₀ ℝ :=
  Finsupp.onFinset S (fun x => if h : x ∈ S then u ⟨x, h⟩ else 0) fun x hx => by
    by_contra h; exact hx (dite_eq_right h)

variable {S}

lemma liftS_mem (u : {x // x ∈ S} → ℝ) (x : {x // x ∈ S}) : liftS S u x.1 = u x := by
  change (if h : x.1 ∈ S then u ⟨x.1, h⟩ else 0) = _
  rw [dite_eq_left x.2]

lemma liftS_out (u : {x // x ∈ S} → ℝ) {x : Fin d → ℤ} (hx : x ∉ S) : liftS S u x = 0 := by
  change (if h : x ∈ S then u ⟨x, h⟩ else 0) = _
  rw [dite_eq_right hx]

lemma liftS_nonneg {u : {x // x ∈ S} → ℝ} (hu : ∀ x, 0 ≤ u x) (x : Fin d → ℤ) : 0 ≤ liftS S u x := by
  by_cases h : x ∈ S
  · rw [liftS_mem u ⟨x, h⟩]; exact hu _
  · rw [liftS_out u h]

lemma liftS_support (u : {x // x ∈ S} → ℝ) : (liftS S u).support ⊆ S := by
  intro x hx
  by_contra h
  exact Finsupp.mem_support_iff.mp hx (liftS_out u h)

/-- The neighbours of a site are its `2 d` translates. -/
lemma adj_indicator (x y : Fin d → ℤ) : (if (latGraph d).Adj x y then (1 : ℝ) else 0) =
    ∑ j, ((if y = x + Pi.single j 1 then 1 else 0) + if y = x - Pi.single j 1 then 1 else 0) := by
  have hiff : (latGraph d).Adj x y ↔ ∃ j, y = x + Pi.single j 1 ∨ y = x - Pi.single j 1 := by
    change (∃ j : Fin d, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1) ↔ _
    refine exists_congr fun j => or_congr Iff.rfl ?_
    rw [eq_sub_iff_add_eq, eq_comm]
  have hne : ∀ (j k : Fin d), k ≠ j → (Pi.single k 1 : Fin d → ℤ) j = 0 := fun j k h => by simp [h.symm]
  by_cases h : (latGraph d).Adj x y
  · rw [ite_eq_left h]
    obtain ⟨j, hj⟩ := hiff.mp h
    rw [Finset.sum_eq_single j]
    · rcases hj with rfl | rfl
      · rw [ite_eq_left rfl, ite_eq_right, add_zero]
        intro e
        have := congrFun e j
        simp at this
        omega
      · rw [ite_eq_right, ite_eq_left rfl, zero_add]
        intro e
        have := congrFun e j
        simp at this
        omega
    · intro k _ hk
      have h0 := hne j k hk
      have h1 : (Pi.single j 1 : Fin d → ℤ) j = 1 := by simp
      rw [ite_eq_right, ite_eq_right, add_zero]
      all_goals
        intro e
        have := congrFun e j
        rcases hj with rfl | rfl <;>
          simp only [Pi.add_apply, Pi.sub_apply, h0, h1] at this <;> omega
    · simp
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    intro j _
    rw [ite_eq_right fun e => h (hiff.mpr ⟨j, Or.inl e⟩), ite_eq_right fun e => h (hiff.mpr ⟨j, Or.inr e⟩),
      add_zero]

/-- Sum over the neighbours inside `S`. -/
lemma sum_nbr (u : {x // x ∈ S} → ℝ) (x : {x // x ∈ S}) :
    ∑ y, (if (regionGraph S).Adj x y then u y else 0) =
      ∑ j, (liftS S u (x.1 + Pi.single j 1) + liftS S u (x.1 - Pi.single j 1)) := by
  have hpt : ∀ z : Fin d → ℤ, ∑ y : {y // y ∈ S}, (if y.1 = z then (1 : ℝ) else 0) * u y = liftS S u z := by
    intro z
    by_cases hz : z ∈ S
    · rw [Finset.sum_eq_single ⟨z, hz⟩]
      · rw [ite_eq_left rfl, one_mul]; exact (liftS_mem u ⟨z, hz⟩).symm
      · intro y _ hy
        rw [ite_eq_right fun e => hy (Subtype.ext e), zero_mul]
      · simp
    · rw [liftS_out u hz]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hy : y.1 ≠ z := fun e => hz (by rw [← e]; exact y.2)
      rw [ite_eq_right hy, zero_mul]
  have h1 : ∀ y : {y // y ∈ S}, (if (regionGraph S).Adj x y then u y else 0) =
      ∑ j, ((if y.1 = x.1 + Pi.single j 1 then (1 : ℝ) else 0) * u y +
        (if y.1 = x.1 - Pi.single j 1 then (1 : ℝ) else 0) * u y) := by
    intro y
    have h2 : (if (regionGraph S).Adj x y then u y else 0) =
        (if (latGraph d).Adj x.1 y.1 then (1 : ℝ) else 0) * u y := by
      by_cases h : (latGraph d).Adj x.1 y.1
      · rw [ite_eq_left h, one_mul]; exact ite_eq_left h
      · rw [ite_eq_right h, zero_mul]; exact ite_eq_right h
    rw [h2, adj_indicator, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => add_mul _ _ _
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_add_distrib, hpt, hpt]

lemma dg_eq (x : {x // x ∈ S}) : dg (regionGraph S) x =
    ∑ y, if (regionGraph S).Adj x y then (1 : ℝ) else 0 := by
  unfold dg
  rw [Finset.card_filter]
  push_cast; rfl

lemma dg_le (x : {x // x ∈ S}) : dg (regionGraph S) x ≤ 2 * d := by
  have hle : ∀ z, liftS S (fun _ => (1 : ℝ)) z ≤ 1 := by
    intro z
    by_cases h : z ∈ S
    · rw [liftS_mem _ ⟨z, h⟩]
    · rw [liftS_out _ h]; norm_num
  rw [dg_eq, sum_nbr fun _ => (1 : ℝ)]
  calc _ ≤ ∑ _j : Fin d, (2 : ℝ) := Finset.sum_le_sum fun j _ => by
        linarith [hle (x.1 + Pi.single j 1), hle (x.1 - Pi.single j 1)]
    _ = 2 * d := by simp [mul_comm]

lemma region_degLe : DegLe (regionGraph S) (2 * d) := fun x => by
  have := dg_le x
  unfold dg at this
  exact_mod_cast this

lemma hasSum_shift {f : (Fin d → ℤ) → ℝ} {a : ℝ} (h : HasSum f a) (e : Fin d → ℤ) :
    HasSum (fun x => f (x + e)) a := (Equiv.addRight e).hasSum_iff.mpr h

lemma hasSum_liftS_mul (u : {x // x ∈ S} → ℝ) (g : (Fin d → ℤ) → ℝ) :
    HasSum (fun x => liftS S u x * g x) (∑ x : {x // x ∈ S}, u x * g x.1) := by
  have h : HasSum (fun x => liftS S u x * g x) (∑ x ∈ S, liftS S u x * g x) :=
    hasSum_sum_of_ne_finset_zero fun x hx => by rw [liftS_out u hx, zero_mul]
  have e : ∑ x ∈ S, liftS S u x * g x = ∑ x : {x // x ∈ S}, u x * g x.1 := by
    rw [← Finset.sum_coe_sort S fun x => liftS S u x * g x]
    exact Finset.sum_congr rfl fun x _ => by rw [liftS_mem]
  rwa [e] at h

lemma hasSum_diff_sq (u : {x // x ∈ S} → ℝ) (e : Fin d → ℤ) :
    HasSum (fun x => (liftS S u (x + e) - liftS S u x) ^ 2)
      (2 * ∑ x, u x ^ 2 - ∑ x : {x // x ∈ S}, u x * (liftS S u (x.1 + e) + liftS S u (x.1 - e))) := by
  have ha : HasSum (fun x => liftS S u x ^ 2) (∑ x, u x ^ 2) := by
    have h := hasSum_liftS_mul u fun x => liftS S u x
    have e1 : ∑ x : {x // x ∈ S}, u x * liftS S u x.1 = ∑ x, u x ^ 2 :=
      Finset.sum_congr rfl fun x _ => by rw [liftS_mem, sq]
    rw [e1] at h
    simpa only [← sq] using h
  have hb := hasSum_shift ha e
  have hc := hasSum_liftS_mul u fun x => liftS S u (x + e)
  have hc' := hasSum_shift (hasSum_liftS_mul u fun x => liftS S u (x - e)) e
  simp only [add_sub_cancel_right] at hc'
  have key := (hb.add ha).sub (hc.add hc')
  have e1 : (fun x => (liftS S u (x + e) - liftS S u x) ^ 2) = fun x =>
      liftS S u (x + e) ^ 2 + liftS S u x ^ 2 -
        (liftS S u x * liftS S u (x + e) + liftS S u (x + e) * liftS S u x) :=
    funext fun x => by ring
  have e2 : 2 * ∑ x, u x ^ 2 -
      ∑ x : {x // x ∈ S}, u x * (liftS S u (x.1 + e) + liftS S u (x.1 - e)) =
      ∑ x, u x ^ 2 + ∑ x, u x ^ 2 - (∑ x : {x // x ∈ S}, u x * liftS S u (x.1 + e) +
        ∑ x : {x // x ∈ S}, u x * liftS S u (x.1 - e)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]; ring
  rw [e1, e2]
  exact key

lemma latEnergy_liftS (u : {x // x ∈ S} → ℝ) : latEnergy (liftS S u) =
    2 * d * ∑ x, u x ^ 2 - ∑ x, ∑ y, if (regionGraph S).Adj x y then u x * u y else 0 := by
  have hall := hasSum_sum (s := Finset.univ) fun (j : Fin d) _ => hasSum_diff_sq u (Pi.single j 1)
  unfold latEnergy
  rw [hall.tsum_eq, Finset.sum_sub_distrib]
  congr 1
  · simp; ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, ← sum_nbr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp

/-- The vacancy amplitude costs at most the state. -/
theorem latEnergy_le_cost (φ : Amp {x // x ∈ S}) :
    latEnergy (liftS S fun x => ‖vac x φ‖) ≤ cost (regionGraph S) (2 * d) φ := by
  set u : {x // x ∈ S} → ℝ := fun x => ‖vac x φ‖ with hu
  have h1 : ∀ x y, (u y - u x) ^ 2 ≤ ‖vac x (sw x y φ - φ)‖ ^ 2 := by
    intro x y
    rw [← sq_abs, map_sub]
    have := abs_norm_sub_norm_le (vac x (sw x y φ)) (vac x φ)
    rw [norm_vac_sw] at this
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have h2 : ∑ x, ∑ y, (if (regionGraph S).Adj x y then (1 / 2 : ℝ) else 0) * (u y - u x) ^ 2 =
      ∑ x, dg (regionGraph S) x * u x ^ 2 -
        ∑ x, ∑ y, if (regionGraph S).Adj x y then u x * u y else 0 := by
    have e : ∀ x y, (if (regionGraph S).Adj x y then (1 / 2 : ℝ) else 0) * (u y - u x) ^ 2 =
        (1 / 2) * ((if (regionGraph S).Adj x y then (1 : ℝ) else 0) * u x ^ 2) +
          (1 / 2) * ((if (regionGraph S).Adj y x then (1 : ℝ) else 0) * u y ^ 2) -
          if (regionGraph S).Adj x y then u x * u y else 0 := by
      intro x y
      simp only [(regionGraph S).adj_comm y x]
      split_ifs <;> ring
    simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h3 : ∑ x, ∑ y, (if (regionGraph S).Adj x y then (1 : ℝ) else 0) * u x ^ 2 =
        ∑ x, dg (regionGraph S) x * u x ^ 2 :=
      Finset.sum_congr rfl fun x _ => by rw [dg_eq, Finset.sum_mul]
    have h4 : ∑ x, ∑ y, (if (regionGraph S).Adj y x then (1 : ℝ) else 0) * u y ^ 2 =
        ∑ x, dg (regionGraph S) x * u x ^ 2 := by rw [Finset.sum_comm]; exact h3
    rw [h3, h4]; ring
  have h5 : ∑ x, ∑ y, (if (regionGraph S).Adj x y then (1 / 2 : ℝ) else 0) * (u y - u x) ^ 2 ≤
      ∑ x, ∑ y, (if (regionGraph S).Adj x y then (1 / 2 : ℝ) else 0) * ‖vac x (sw x y φ - φ)‖ ^ 2 :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (h1 x y) (by split_ifs <;> norm_num)
  rw [latEnergy_liftS]
  unfold cost
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change _ ≤ _ + (2 * d * ∑ x, u x ^ 2 - ∑ x, dg (regionGraph S) x * u x ^ 2)
  linarith

end HubbardCoexistence.Phys.Measurement
