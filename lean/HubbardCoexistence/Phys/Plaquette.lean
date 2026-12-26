-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Gauge
public import HubbardCoexistence.Phys.Plaquette.Route
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Lemma 3.1: the exchange cost of mobility

For a fixed pair of offsets the same closed route is used from every starting point, so each step of
the route costs at most the whole kinetic form once the starting points are summed. The route has
length `O(b)` and there are `O(b^d)` pairs of offsets.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Points of the torus within sup-distance `b` of `x`. -/
def Near {d L : ℕ} (b : ℕ) (x y : Site d L) : Prop :=
  ∃ v : Fin d → ℤ, (∀ j, |v j| ≤ b) ∧ y = fun j => x j + (v j : ZMod L)

namespace Plaquette

variable {d L : ℕ}

lemma near_add_iff {b : ℕ} {x v : Site d L} : Near b x (x + v) ↔ Close b v := by
  refine exists_congr fun u => and_congr_right fun _ => ?_
  constructor
  · intro h
    funext j
    exact add_left_cancel (congrFun h j)
  · rintro rfl; rfl

lemma adj_add_iff {x v w : Site d L} :
    (torusGraph d L).Adj (x + v) (x + w) ↔ (torusGraph d L).Adj v w := by
  refine ⟨fun h => ?_, adj_add_left⟩
  have := adj_add_left (x := -x) h
  rwa [neg_add_cancel_left, neg_add_cancel_left] at this

variable [NeZero L]

lemma kin_nonneg (s : SignRule (Site d L)) (ψ : TJConf (Site d L) → H) :
    0 ≤ kin s (torusGraph d L) ψ := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact ordCost_nonneg ..
  · exact le_rfl

/-- One step of a translated route, summed over all translations. -/
lemma sum_ordCost_translate_le (s : SignRule (Site d L)) (ψ : TJConf (Site d L) → H)
    {z y : Site d L} (h : (torusGraph d L).Adj z y) :
    ∑ x : Site d L, ordCost s (x + z) (x + y) ψ ≤ kin s (torusGraph d L) ψ := by
  have e : ∀ x : Site d L, x + y = (x + z) + (y - z) := fun x => by abel
  simp_rw [e]
  refine (Equiv.sum_comp (Equiv.addRight z)
    fun t : Site d L => ordCost s t (t + (y - z)) ψ).le.trans ?_
  refine Finset.sum_le_sum fun t _ => ?_
  have hadj : (torusGraph d L).Adj t (t + (y - z)) := by
    have := adj_add_left (x := t - z) h
    rwa [sub_add_cancel, show t - z + y = t + (y - z) by abel] at this
  refine le_trans (le_of_eq (ite_eq_left hadj).symm) (Finset.single_le_sum
    (f := fun u => if (torusGraph d L).Adj t u then ordCost s t u ψ else 0) (fun u _ => ?_)
    (Finset.mem_univ (t + (y - z))))
  split_ifs
  · exact ordCost_nonneg ..
  · exact le_rfl

lemma sum_pathCost_translate_le (s : SignRule (Site d L)) (ψ : TJConf (Site d L) → H)
    {z : Site d L} {l : List (Site d L)} (h : IsWalk (torusGraph d L).Adj z l) :
    ∑ x : Site d L, pathCost s ψ (x + z) (l.map (x + ·)) ≤
      l.length * kin s (torusGraph d L) ψ := by
  induction l generalizing z with
  | nil => simp [pathCost]
  | cons y l ih =>
    simp only [List.map_cons, pathCost, Finset.sum_add_distrib, List.length_cons]
    have h1 := sum_ordCost_translate_le s ψ h.1
    have h2 := ih h.2
    push_cast
    linarith

/-- Length of the closed routes. -/
def loopLen (d b : ℕ) : ℕ := 2 * ((d + 1) * (b + 1)) + 4

/-- A bond at fixed offsets from the vacancy, summed over the positions of the vacancy. -/
lemma sum_singletIn_offset_le (hd : 2 ≤ d) {b : ℕ} (hL : 20 * (b + 2) ≤ L)
    (s : SignRule (Site d L)) (ψ : TJConf (Site d L) → H) {v w : Site d L}
    (hvw : (torusGraph d L).Adj v w) (hv : Close b v) (hw : Close b w) :
    ∑ x : Site d L, singletIn (x + v) (x + w) (fun η => η x = none) ψ ≤
      3 * (loopLen d b : ℝ) ^ 2 * kin s (torusGraph d L) ψ := by
  have hk := kin_nonneg s ψ
  by_cases hv0 : v = 0
  · subst hv0
    refine le_trans (le_of_eq (Finset.sum_eq_zero fun x _ => ?_)) (by positivity)
    refine Finset.sum_eq_zero fun η _ => ite_eq_right ?_
    rw [add_zero]; tauto
  by_cases hw0 : w = 0
  · subst hw0
    refine le_trans (le_of_eq (Finset.sum_eq_zero fun x _ => ?_)) (by positivity)
    refine Finset.sum_eq_zero fun η _ => ite_eq_right ?_
    rw [add_zero]; tauto
  obtain ⟨i, j, r, l, hij, w1, hlen, a1, a2, a3, a4, hir, hi, hj, hr⟩ :=
    exists_route hd hL hvw hv0 hw0 hv hw
  have hsym : ∀ p q, (torusGraph d L).Adj p q → (torusGraph d L).Adj q p := fun _ _ h => h.symm
  have hW1 := isWalk_loop hsym w1 a1 a2 a3 a4
  have hW2 := isWalk_loop hsym w1 a4.symm a3.symm a2.symm a1.symm
  have hN1 : (loop 0 l i j r).length ≤ loopLen d b := by rw [length_loop, loopLen]; omega
  have hN2 : (loop 0 l r j i).length ≤ loopLen d b := by rw [length_loop, loopLen]; omega
  have hN1' : ((loop 0 l i j r).length : ℝ) ≤ loopLen d b := by exact_mod_cast hN1
  have hN2' : ((loop 0 l r j i).length : ℝ) ≤ loopLen d b := by exact_mod_cast hN2
  have each : ∀ x : Site d L, singletIn (x + v) (x + w) (fun η => η x = none) ψ ≤
      loopLen d b * (2 * pathCost s ψ (x + 0) ((loop 0 l i j r).map (x + ·)) +
        pathCost s ψ (x + 0) ((loop 0 l r j i).map (x + ·))) := by
    intro x
    have h0 : singletIn (x + v) (x + w) (fun η => η x = none) ψ =
        singletIn (x + i) (x + j) (fun η => η x = none) ψ := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact singletIn_symm _ _ _ _
    have inj : Function.Injective (x + · : Site d L → Site d L) := add_right_injective x
    have hnot : ∀ {z}, z ∉ 0 :: l → x + z ∉ (x + 0) :: l.map (x + ·) := by
      intro z hz hin
      rw [← List.map_cons (f := (x + ·)), List.mem_map_of_injective inj] at hin
      exact hz hin
    have hr0 : r ≠ 0 := fun h => hr (h ▸ List.mem_cons_self)
    have e1 := loop_map (x + ·) 0 l i j r
    have e2 := loop_map (x + ·) 0 l r j i
    rw [h0]
    have main := singletIn_le_of_loops s ψ (x := x + 0) (i := x + i) (j := x + j) (k := x + r)
      (l₁ := loop (x + 0) (l.map (x + ·)) (x + i) (x + j) (x + r))
      (l₂ := loop (x + 0) (l.map (x + ·)) (x + r) (x + j) (x + i)) (n := loopLen d b)
      (by rw [e1, List.length_map]; exact hN1) (by rw [e2, List.length_map]; exact hN2)
      (walkLast_loop ..) (walkLast_loop ..)
      (walkPerm_loop (hnot hi) (hnot hj) (hnot hr) (inj.ne a2.1) (inj.ne hir) (inj.ne a3.1))
      (walkPerm_loop (hnot hr) (hnot hj) (hnot hi) (inj.ne a3.1.symm) (inj.ne hir.symm)
        (inj.ne a2.1.symm))
      (inj.ne a2.1) (inj.ne hir) (inj.ne a3.1) (inj.ne hr0) (by simp [loop])
      (fun y hy => mem_loop_symm hy)
    rw [e1, e2] at main
    simpa only [add_zero] using main
  refine (Finset.sum_le_sum fun x _ => each x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have t1 := (sum_pathCost_translate_le s ψ hW1).trans (mul_le_mul_of_nonneg_right hN1' hk)
  have t2 := (sum_pathCost_translate_le s ψ hW2).trans (mul_le_mul_of_nonneg_right hN2' hk)
  calc _ ≤ (loopLen d b : ℝ) * (2 * (loopLen d b * kin s (torusGraph d L) ψ) +
        loopLen d b * kin s (torusGraph d L) ψ) := by gcongr
    _ = _ := by ring

/-! ### Counting the offsets -/

lemma card_neighbors_le (v : Site d L) :
    (Finset.univ.filter fun w => (torusGraph d L).Adj v w).card ≤ 2 * d := by
  classical
  have hsub : (Finset.univ.filter fun w => (torusGraph d L).Adj v w) ⊆
      (Finset.univ : Finset (Fin d × Bool)).image fun p =>
        if p.2 then v + Pi.single p.1 1 else v - Pi.single p.1 1 := by
    intro w hw
    obtain ⟨_, j, hj⟩ := (Finset.mem_filter.mp hw).2
    rw [Finset.mem_image]
    rcases hj with rfl | rfl
    · exact ⟨(j, true), Finset.mem_univ _, by simp⟩
    · exact ⟨(j, false), Finset.mem_univ _, by simp⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp [mul_comm]

open Classical in
lemma card_close_le (b : ℕ) :
    (Finset.univ.filter fun v : Site d L => Close b v).card ≤ (2 * b + 1) ^ d := by
  have hsub : (Finset.univ.filter fun v : Site d L => Close b v) ⊆
      (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(b : ℤ)) b).image toTorus := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mpr fun j =>
      Finset.mem_Icc.mpr (abs_le.mp (hu j)))
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  refine le_of_eq ?_
  congr 1
  omega

open Classical in
lemma sum_offsets_le (b : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∑ v : Site d L, ∑ w : Site d L,
        (if (torusGraph d L).Adj v w ∧ Close b v ∧ Close b w then K else 0) ≤
      (2 * b + 1 : ℝ) ^ d * (2 * d * K) := by
  have inner : ∀ v : Site d L, ∑ w : Site d L,
      (if (torusGraph d L).Adj v w ∧ Close b v ∧ Close b w then K else 0) ≤
        if Close b v then 2 * d * K else 0 := by
    intro v
    split_ifs with hv
    · calc _ ≤ ∑ w : Site d L, (if (torusGraph d L).Adj v w then K else 0) := by
            refine Finset.sum_le_sum fun w _ => ?_
            split_ifs with h1 h2 h2
            · exact le_rfl
            · exact absurd h1.1 h2
            · exact hK
            · exact le_rfl
        _ = ((Finset.univ.filter fun w => (torusGraph d L).Adj v w).card : ℝ) * K := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * d * K := by
            refine mul_le_mul_of_nonneg_right ?_ hK
            exact_mod_cast card_neighbors_le v
    · refine le_of_eq (Finset.sum_eq_zero fun w _ => ite_eq_right fun h => hv h.2.1)
  refine (Finset.sum_le_sum fun v _ => inner v).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_close_le (d := d) (L := L) b

end Plaquette

open Plaquette

open Classical in
/-- Lemma 3.1 on the torus. The inner sums run over ordered bonds. -/
theorem plaquette_transport (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (s : SignRule (Site d L)) (b : ℕ) (ψ : TJConf (Site d L) → H),
      1 ≤ b → 20 * (b + 2) ≤ L →
      ∑ x : Site d L, ∑ i : Site d L, ∑ j : Site d L,
          (if (torusGraph d L).Adj i j ∧ Near b x i ∧ Near b x j then
            singletIn i j (fun η => η x = none) ψ else 0) ≤
        C * (b : ℝ) ^ (d + 2) * kin s (torusGraph d L) ψ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨3 ^ d * (2 * d * (3 * (4 * (d + 2)) ^ 2)), by positivity, ?_⟩
  intro L _ s b ψ hb hL
  have hk := kin_nonneg s ψ
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set K : ℝ := 3 * (loopLen d b : ℝ) ^ 2 * kin s (torusGraph d L) ψ with hKdef
  have hK : 0 ≤ K := by positivity
  -- pass to offsets
  have h1 : ∑ x : Site d L, ∑ i : Site d L, ∑ j : Site d L,
          (if (torusGraph d L).Adj i j ∧ Near b x i ∧ Near b x j then
            singletIn i j (fun η => η x = none) ψ else 0) =
      ∑ v : Site d L, ∑ w : Site d L, if (torusGraph d L).Adj v w ∧ Close b v ∧ Close b w then
        ∑ x : Site d L, singletIn (x + v) (x + w) (fun η => η x = none) ψ else 0 := by
    have e : ∀ x : Site d L, ∑ i : Site d L, ∑ j : Site d L,
          (if (torusGraph d L).Adj i j ∧ Near b x i ∧ Near b x j then
            singletIn i j (fun η => η x = none) ψ else 0) =
        ∑ v : Site d L, ∑ w : Site d L,
          if (torusGraph d L).Adj v w ∧ Close b v ∧ Close b w then
            singletIn (x + v) (x + w) (fun η => η x = none) ψ else 0 := by
      intro x
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Equiv.coe_addLeft, adj_add_iff, near_add_iff]
    simp_rw [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · rfl
    · simp
  rw [h1]
  have h2 : ∑ v : Site d L, ∑ w : Site d L,
      (if (torusGraph d L).Adj v w ∧ Close b v ∧ Close b w then
        ∑ x : Site d L, singletIn (x + v) (x + w) (fun η => η x = none) ψ else 0) ≤
      ∑ v : Site d L, ∑ w : Site d L,
        (if (torusGraph d L).Adj v w ∧ Close b v ∧ Close b w then K else 0) := by
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
    split_ifs with h
    · exact sum_singletIn_offset_le hd hL s ψ h.1 h.2.1 h.2.2
    · exact le_rfl
  refine (h2.trans (sum_offsets_le b hK)).trans ?_
  -- powers of `b`
  have hlen : (loopLen d b : ℝ) ≤ 4 * (d + 2) * b := by
    unfold loopLen
    push_cast
    nlinarith
  calc (2 * b + 1 : ℝ) ^ d * (2 * d * K)
      ≤ (3 * b : ℝ) ^ d *
          (2 * d * (3 * (4 * (d + 2) * b) ^ 2 * kin s (torusGraph d L) ψ)) := by
        rw [hKdef]
        gcongr
        linarith
    _ = _ := by rw [mul_pow, pow_add]; ring

end HubbardCoexistence.Phys
