-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.CubeTrial.Polarized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Exchange lost by removing a region from the undoped lattice
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.CubeTrial

open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [Fintype V] in
theorem swapAt_swapAt (x y : V) (η : TJConf V) : swapAt x y (swapAt x y η) = η := by
  funext z
  simp [swapAt]

omit [Fintype V] in
theorem eq_swapAt_iff (x y : V) (η η' : TJConf V) : η' = swapAt x y η ↔ η = swapAt x y η' :=
  ⟨fun h => by rw [h, swapAt_swapAt], fun h => by rw [h, swapAt_swapAt]⟩

theorem abs_singletMat_le (x y : V) (η' η : TJConf V) :
    |singletMat x y η' η| ≤
      ((if η' = η then 1 else 0) + (if η' = swapAt x y η then 1 else 0)) / 2 := by
  unfold singletMat
  split_ifs <;> norm_num [abs_le]

/-- Singlet expectations are at most one. -/
theorem qf_singletMat_le (x y : V) (ψ : TJConf V → H) : qf (singletMat x y) ψ ≤ nsq ψ := by
  have h := abs_qf_le_of_row_sum (singletMat x y) (fun _ => 1) ψ ?_ ?_
  · refine (le_abs_self _).trans (h.trans (le_of_eq ?_))
    unfold nsq
    exact Finset.sum_congr rfl fun _ _ => one_mul _
  · intro η'
    refine (Finset.sum_le_sum fun η _ => abs_singletMat_le x y η' η).trans (le_of_eq ?_)
    simp_rw [eq_swapAt_iff x y _ η']
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    norm_num
  · intro η
    refine (Finset.sum_le_sum fun η' _ => abs_singletMat_le x y η' η).trans (le_of_eq ?_)
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    norm_num

theorem qf_exchangeMat_eq (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : TJConf V → H) :
    qf (exchangeMat G) ψ = (1 / 2) * ∑ x, ∑ y, if G.Adj x y then qf (singletMat x y) ψ else 0 := by
  unfold exchangeMat
  rw [qf_mul_mat]
  congr 1
  unfold qf
  simp_rw [Finset.sum_mul]
  have h1 : ∀ η' : TJConf V, (∑ η, ∑ x, ∑ y, (if G.Adj x y then singletMat x y η' η else 0) *
      ⟪ψ η', ψ η⟫_ℝ) = ∑ x, ∑ y, ∑ η, (if G.Adj x y then singletMat x y η' η else 0) *
      ⟪ψ η', ψ η⟫_ℝ := by
    intro η'
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rfl
  · simp

theorem qf_exchangeMat_le (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ)
    (ψ : TJConf V → H) : qf (exchangeMat G) ψ ≤ Δ * Fintype.card V * nsq ψ := by
  have h0 := nsq_nonneg ψ
  have h1 : ∀ x, (∑ y, if G.Adj x y then qf (singletMat x y) ψ else 0) ≤ Δ * nsq ψ := by
    intro x
    calc (∑ y, if G.Adj x y then qf (singletMat x y) ψ else 0)
        ≤ ∑ y, if G.Adj x y then nsq ψ else 0 := by
          refine Finset.sum_le_sum fun y _ => ?_
          split_ifs
          · exact qf_singletMat_le x y ψ
          · exact le_rfl
      _ = ((Finset.univ.filter fun y => G.Adj x y).card : ℝ) * nsq ψ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Δ * nsq ψ := by
          have := hG x
          gcongr
  rw [qf_exchangeMat_eq]
  have h2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h1 x
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  have h3 : 0 ≤ (Fintype.card V : ℝ) * (Δ * nsq ψ) := by positivity
  linarith

/-- Without vacancies the energy is at least minus the exchange constant times the number of bonds. -/
theorem eTJ_zero_lower (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ) {J : ℝ}
    (hJ : 0 ≤ J) : -(J * (Δ * Fintype.card V)) ≤ eTJ G J 0 := by
  unfold eTJ
  refine le_bot ⟨fun _ => some 0, by simp [holes]⟩ fun ψ hψ h1 => ?_
  have hhop : qf (tjHopMat (stdSign V) G) ψ = 0 := by
    rw [qf_tjHopMat_eq, neg_eq_zero]
    refine Finset.sum_eq_zero fun η _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hc
    · have : ψ η = 0 := hψ η fun hcard => by
        have hx : x ∈ holes η := mem_holes.mpr hc.2.1
        rw [Finset.card_eq_zero.mp hcard] at hx
        exact absurd hx (Finset.notMem_empty x)
      rw [this, inner_zero_right, mul_zero]
    · rfl
  have hex := qf_exchangeMat_le G hG ψ
  rw [h1, mul_one] at hex
  unfold tjMat
  rw [qf_sub_mat, qf_mul_mat, hhop]
  have := mul_le_mul_of_nonneg_left hex hJ
  linarith

omit [DecidableEq V] in
/-- Ordered bonds with one marked end in a region. -/
theorem card_bonds_le (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ) (p : V → Prop)
    [DecidablePred p] :
    (∑ x, ∑ y, if G.Adj x y ∧ p x then 1 else 0) ≤ Δ * Fintype.card {x // p x} := by
  calc (∑ x, ∑ y, if G.Adj x y ∧ p x then 1 else 0) ≤ ∑ x, if p x then Δ else 0 := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : p x
        · simp only [hx, and_true, ite_true]
          rw [← Finset.card_filter]
          exact hG x
        · simp [hx]
    _ = Δ * Fintype.card {x // p x} := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Fintype.card_subtype, mul_comm]

omit [DecidableEq V] in
/-- Ordered bonds leaving a region. -/
theorem cutSize_le (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ) (p : V → Prop)
    [DecidablePred p] : cutSize G p ≤ 2 * (Δ * Fintype.card {x // p x}) := by
  have h1 := card_bonds_le G hG p
  have h2 : (∑ x, ∑ y, if G.Adj x y ∧ p y then 1 else 0) ≤ Δ * Fintype.card {x // p x} := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) h1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [G.adj_comm x y]
  have h3 : cutSize G p ≤ ∑ x, ∑ y, ((if G.Adj x y ∧ p x then 1 else 0) +
      (if G.Adj x y ∧ p y then 1 else 0)) := by
    unfold cutSize
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases ha : G.Adj x y <;> by_cases hx : p x <;> by_cases hy : p y <;> simp [ha, hx, hy]
  simp_rw [Finset.sum_add_distrib] at h3
  omega

/-- Removing a region from the undoped lattice costs at most a constant per removed site. -/
theorem eTJ_compl_zero_le (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hG : DegLe G Δ)
    (p : V → Prop) [DecidablePred p] {J : ℝ} (hJ : 0 ≤ J) :
    eTJ (subGraph G fun x => ¬p x) J 0 ≤
      eTJ G J 0 + J * (3 * Δ * Fintype.card {x // p x}) := by
  have hne : ∃ η : TJConf V, (holes η).card = 0 ∧ ∀ x ∈ holes η, (fun _ : V => False) x :=
    ⟨fun _ => some 0, by simp [holes], fun x hx => by simp [holes] at hx⟩
  have h1 := tj_split_lower G p J 0 (fun _ => False) (fun _ h => h.elim) hne
  have h2 := tj_cut G p J hJ 0 (fun _ => False) (fun _ _ h => h.elim) hne
  have h3 := eTJ_zero_lower (subGraph G p) (subGraph_degLe G p hG) hJ
  have hP : (fun η : TJConf V => (holes η).card = 0 ∧ ∀ x ∈ holes η, (fun _ : V => False) x) =
      fun η => (holes η).card = 0 := by
    funext η
    refine propext ⟨fun h => h.1, fun h => ⟨h, fun x hx => ?_⟩⟩
    rw [Finset.card_eq_zero.mp h] at hx
    exact absurd hx (Finset.notMem_empty x)
  rw [hP] at h1 h2
  have h4 : (cutSize G p : ℝ) ≤ 2 * (Δ * Fintype.card {x // p x}) := by
    exact_mod_cast cutSize_le G hG p
  have h5 := mul_le_mul_of_nonneg_left h4 hJ
  change _ ≤ eTJ G J 0 at h2
  linarith

end HubbardCoexistence.Phys.CubeTrial
