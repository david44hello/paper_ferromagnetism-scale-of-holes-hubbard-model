-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.OneHoleBox.Cells
public import HubbardCoexistence.Phys.CubeTrial.Exterior
import Mathlib

/-! # Kinetic cost and exchange of a one-vacancy state in the open cube -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.OneHole

open scoped BigOperators

variable {d : ℕ}

lemma regionGraph_degLe (S : Finset (Fin d → ℤ)) : DegLe (regionGraph S) (2 * d) := by
  classical
  intro x
  let F : Finset (Fin d → ℤ) := (Finset.univ : Finset (Fin d × Bool)).image fun p =>
    if p.2 then x.1 + Pi.single p.1 1 else x.1 - Pi.single p.1 1
  have hF : F.card ≤ 2 * d := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    simp [mul_comm]
  refine le_trans (Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) hF
  intro y hy
  obtain ⟨j, hj | hj⟩ := (Finset.mem_filter.mp hy).2
  · exact Finset.mem_image.mpr ⟨(j, true), Finset.mem_univ _, by simp [hj]⟩
  · exact Finset.mem_image.mpr ⟨(j, false), Finset.mem_univ _, by simp [hj]⟩

/-- The shifted kinetic cost of one vacancy is nonnegative. -/
lemma kinetic_nonneg (S : Finset (Fin d → ℤ)) (s : SignRule {x // x ∈ S})
    {ψ : TJConf {x // x ∈ S} → ℝ} (hψ : SuppOn (fun η => (holes η).card = 1) ψ) (h1 : nsq ψ = 1) :
    0 ≤ qf (tjHopMat s (regionGraph S)) ψ + 2 * d := by
  have hsos := kinetic_sos s (regionGraph S) ψ
  have hkin : 0 ≤ kin s (regionGraph S) ψ := by
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · unfold ordCost
      refine Finset.sum_nonneg fun η _ => ?_
      split_ifs <;> positivity
    · exact le_rfl
  have hdeg : ∑ η, (∑ x ∈ holes η,
      ((Finset.univ.filter fun y => (regionGraph S).Adj x y).card : ℝ)) * ‖ψ η‖ ^ 2 ≤
      2 * d * nsq ψ := by
    unfold nsq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun η _ => ?_
    by_cases hη : (holes η).card = 1
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hη
      rw [hx, Finset.sum_singleton]
      exact_mod_cast regionGraph_degLe S x
    · simp [hψ η hη]
  rw [h1] at hdeg
  linarith

lemma qf_neg_exchange {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ψ : TJConf V → ℝ) : qf (fun η' η => -exchangeMat G η' η) ψ = -qf (exchangeMat G) ψ := by
  unfold qf
  simp [Finset.sum_neg_distrib]

/-- The undoped energy is at most minus `J` times the largest exchange sum. -/
lemma eTJ_zero_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : ℝ) : eTJ G J 0 ≤ -(J * exMax G) := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_minimizer (fun η' η => -exchangeMat G η' η)
    (P := fun η : TJConf V => (holes η).card = 0) ⟨fun _ => some 0, by simp [holes]⟩
  have hhop : qf (tjHopMat (stdSign V) G) ψ = 0 := by
    rw [CubeTrial.qf_tjHopMat_eq, neg_eq_zero]
    refine Finset.sum_eq_zero fun η _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hc
    · have : ψ η = 0 := h1 η fun hcard => by
        have hx : x ∈ holes η := CubeTrial.mem_holes.mpr hc.2.1
        rw [Finset.card_eq_zero.mp hcard] at hx
        exact absurd hx (Finset.notMem_empty x)
      rw [this, inner_zero_right, mul_zero]
    · rfl
  have h4 := bot_mul_nsq_le_real (tjMat (stdSign V) G J) (fun η : TJConf V => (holes η).card = 0) h1
  rw [h2, mul_one] at h4
  refine h4.trans (le_of_eq ?_)
  unfold tjMat exMax
  rw [qf_sub_mat, qf_mul_mat, hhop, ← h3, qf_neg_exchange]
  ring

/-- Sum over the cube of a function of the cell. -/
lemma sum_cell (l m : ℕ) (f : (Fin d → Fin (m + 1)) → ℝ) :
    ∑ x ∈ cube d m, f (cellOf l m x) = ∑ i, ((cellSites d l m i).card : ℝ) * f i := by
  classical
  rw [← Finset.sum_fiberwise (cube d m) (cellOf l m)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const,
    nsmul_eq_mul]
  rfl

/-- Exchange inside the cells, site by site. -/
lemma sum_cellExchange (l m : ℕ) (ψ : TJConf {x // x ∈ cube d m} → ℝ) :
    ∑ x ∈ cube d m, cellExchange d l m (cellOf l m x) ψ =
      1 / 2 * ∑ x : {x // x ∈ cube d m}, ∑ y : {x // x ∈ cube d m},
        if (regionGraph (cube d m)).Adj x y ∧ cellOf l m x.1 = cellOf l m y.1 then
          qf (singletMat x y) ψ else 0 := by
  classical
  rw [sum_cell l m fun i => cellExchange d l m i ψ]
  have h1 : ∀ i, ((cellSites d l m i).card : ℝ) * cellExchange d l m i ψ =
      1 / 2 * ∑ x : {x // x ∈ cube d m}, ∑ y : {x // x ∈ cube d m},
        if (regionGraph (cube d m)).Adj x y ∧ cellOf l m x.1 = i ∧ cellOf l m y.1 = i then
          qf (singletMat x y) ψ else 0 := by
    intro i
    unfold cellExchange
    rcases Nat.eq_zero_or_pos (cellSites d l m i).card with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul]
      symm
      rw [mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ite_eq_right fun hc => ?_
      have : x.1 ∈ cellSites d l m i := Finset.mem_filter.mpr ⟨x.2, hc.2.1⟩
      rw [Finset.card_eq_zero.mp h0] at this
      exact absurd this (Finset.notMem_empty _)
    · have : ((cellSites d l m i).card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [mul_div_cancel₀ _ this]
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (cellOf l m x.1)]
  · refine if_congr ?_ rfl rfl
    simp [eq_comm]
  · intro i _ hi
    exact ite_eq_right fun hc => hi hc.2.1.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma adj_close {S : Finset (Fin d → ℤ)} {x y : {x // x ∈ S}} (h : (regionGraph S).Adj x y) (i : Fin d) :
    x.1 i ≤ y.1 i + 2 ∧ y.1 i ≤ x.1 i + 2 := by
  obtain ⟨j, hj | hj⟩ := h
  · have := congrFun hj i
    by_cases hij : i = j
    · subst hij
      simp at this
      omega
    · simp [hij] at this
      omega
  · have := congrFun hj i
    by_cases hij : i = j
    · subst hij
      simp at this
      omega
    · simp [hij] at this
      omega

/-- The exchange sum is at most the exchange inside the cells plus the number of bonds between cells. -/
lemma exchange_le_cells (l m : ℕ) (hl : 1 ≤ l) {ψ : TJConf {x // x ∈ cube d m} → ℝ} (h1 : nsq ψ = 1) :
    qf (exchangeMat (regionGraph (cube d m))) ψ ≤
      ∑ x ∈ cube d m, cellExchange d l m (cellOf l m x) ψ + d * (seam d l m).card := by
  classical
  rw [CubeTrial.qf_exchangeMat_eq, sum_cellExchange]
  have hcount := CubeTrial.card_bonds_le (regionGraph (cube d m)) (regionGraph_degLe (cube d m))
    fun x => x.1 ∈ seam d l m
  have hsub : Fintype.card {x : {x // x ∈ cube d m} // x.1 ∈ seam d l m} ≤ (seam d l m).card := by
    rw [Fintype.card_subtype]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hreal : (∑ x : {x // x ∈ cube d m}, ∑ y : {x // x ∈ cube d m},
      if (regionGraph (cube d m)).Adj x y ∧ x.1 ∈ seam d l m then (1 : ℝ) else 0) ≤
      2 * d * (seam d l m).card := by
    have := hcount.trans (Nat.mul_le_mul_left (2 * d) hsub)
    exact_mod_cast this
  have hterm : ∀ x y : {x // x ∈ cube d m},
      (if (regionGraph (cube d m)).Adj x y then qf (singletMat x y) ψ else 0) ≤
        (if (regionGraph (cube d m)).Adj x y ∧ cellOf l m x.1 = cellOf l m y.1 then
          qf (singletMat x y) ψ else 0) +
        if (regionGraph (cube d m)).Adj x y ∧ x.1 ∈ seam d l m then (1 : ℝ) else 0 := by
    intro x y
    have hle : qf (singletMat x y) ψ ≤ 1 := h1 ▸ CubeTrial.qf_singletMat_le x y ψ
    by_cases ha : (regionGraph (cube d m)).Adj x y
    · by_cases hc : cellOf l m x.1 = cellOf l m y.1
      · simp only [ha, hc, true_and, ite_true]
        split_ifs <;> linarith
      · have hs : x.1 ∈ seam d l m := mem_seam_of_cell_ne hl x.2 y.2 (fun j => (adj_close ha j).1)
          (fun j => (adj_close ha j).2) hc
        simp [ha, hc, hs, hle]
    · simp [ha]
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hterm x y
  simp_rw [Finset.sum_add_distrib] at hsum
  linarith

/-- The excess of the cube is reached by a one-vacancy state. -/
lemma exists_state (m : ℕ) (hm : 1 ≤ m) (J : ℝ) :
    ∃ ψ : TJConf {x // x ∈ cube d m} → ℝ, SuppOn (fun η => (holes η).card = 1) ψ ∧ nsq ψ = 1 ∧
      qf (tjHopMat (stdSign _) (regionGraph (cube d m))) ψ + 2 * d +
        J * (exMax (regionGraph (cube d m)) - qf (exchangeMat (regionGraph (cube d m))) ψ) ≤
      openExcess (cube d m) J := by
  classical
  have hne : ∃ η : TJConf {x // x ∈ cube d m}, (holes η).card = 1 := by
    let o : {x // x ∈ cube d m} := ⟨0, mem_cube.mpr fun j => ⟨le_rfl, by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩⟩
    refine ⟨fun x => if x = o then none else some 0, ?_⟩
    rw [Finset.card_eq_one]
    refine ⟨o, ?_⟩
    ext x
    simp [holes]
  obtain ⟨ψ, h1, h2, h3⟩ := exists_minimizer
    (tjMat (stdSign {x // x ∈ cube d m}) (regionGraph (cube d m)) J) hne
  refine ⟨ψ, h1, h2, ?_⟩
  have h4 := eTJ_zero_le (regionGraph (cube d m)) J
  have h5 : eTJ (regionGraph (cube d m)) J 1 =
      qf (tjHopMat (stdSign _) (regionGraph (cube d m))) ψ -
        J * qf (exchangeMat (regionGraph (cube d m))) ψ := by
    unfold eTJ
    rw [← h3]
    unfold tjMat
    rw [qf_sub_mat, qf_mul_mat]
  unfold openExcess
  rw [h5]
  linarith

end HubbardCoexistence.Phys.OneHole
