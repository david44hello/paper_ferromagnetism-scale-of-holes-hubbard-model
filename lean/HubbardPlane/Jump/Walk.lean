-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Jump.Defs
public import HubbardDoping.Main.Loops
public import HubbardTexture.Angle.Walk

/-! # Moving the hole over a long distance (Corollary E.3 (a))

The hole goes from `x` to `y`, the spin at `y` goes to `x`, and all other spins come back to their places. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping HubbardDoping.Spin HubbardDoping.Body HubbardCoexistence.Phys.Plaquette
open HubbardTexture (walk_sqn_nonneg sqn_comp_perm norm_add_sq_le_weighted ladder_walk)
open MeasureTheory

/-- One step on the torus. -/
def TStep {L : ℕ} (p q : T2 L) : Prop := ∃ j : Fin 2, q = p + ee j ∨ p = q + ee j

/-! ### The cost of a walk -/

section Cost

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
lemma longHop_ee (g : T2 L → Cfg (T2 L) → ℂ) (x : T2 L) (a : Fin 2) : longHop g x (x + ee a) = hopVec g a x := rfl

/-- The way back has the same cost. -/
lemma sqn_longHop_symm (g : T2 L → Cfg (T2 L) → ℂ) (x y : T2 L) : sqn (longHop g y x) = sqn (longHop g x y) := by
  rw [← sqn_comp_perm (longHop g y x) (Equiv.swap x y)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : swapCfg y x (σ ∘ ⇑(Equiv.swap x y)) = σ := by
    funext z
    simp [swapCfg, Equiv.swap_comm y x]
  simp only [longHop, h]
  rw [norm_sub_rev]
  rfl

/-- One step, for the sum over all translations. -/
lemma sum_step_le (g : T2 L → Cfg (T2 L) → ℂ) {z y : T2 L} (h : TStep z y) :
    ∑ x, sqn (longHop g (x + z) (x + y)) ≤ ∑ a, ∑ x, sqn (hopVec g a x) := by
  obtain ⟨j, hj⟩ := h
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun a => ∑ x, sqn (hopVec g a x))
    (fun a _ => Finset.sum_nonneg fun x _ => walk_sqn_nonneg _) (Finset.mem_univ j))
  rcases hj with rfl | rfl
  · refine (Finset.sum_congr rfl fun x _ => ?_).trans (Equiv.sum_comp (Equiv.addRight z) fun x => sqn (hopVec g j x))
    rw [← add_assoc, longHop_ee]
    rfl
  · refine (Finset.sum_congr rfl fun x _ => ?_).trans (Equiv.sum_comp (Equiv.addRight y) fun x => sqn (hopVec g j x))
    rw [← add_assoc, sqn_longHop_symm, longHop_ee]
    rfl

lemma walk_cost_from (g : T2 L → Cfg (T2 L) → ℂ) (l : List (T2 L)) : ∀ z, IsWalk TStep z l →
    ∑ x, sqn (fun σ => g (x + walkLast z l) σ - g (x + z) (σ ∘ ⇑(walkPerm (x + z) (l.map (x + ·)))⁻¹)) ≤
      (l.length : ℝ) ^ 2 * ∑ a, ∑ x, sqn (hopVec g a x) := by
  induction l with
  | nil =>
    intro z _
    simp [walkLast, walkPerm, sqn]
  | cons y l ih =>
    intro z hz
    have hK : 0 ≤ ∑ a, ∑ x, sqn (hopVec g a x) :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => walk_sqn_nonneg _
    set K := ∑ a, ∑ x, sqn (hopVec g a x) with hKdef
    have h1 := ih y hz.2
    have h2 := sum_step_le g hz.1
    rw [← hKdef] at h2
    -- the last step is written as a long hop
    have h3 : ∀ x, sqn (fun σ => longHop g (x + z) (x + y) (σ ∘ ⇑(walkPerm (x + y) (l.map (x + ·)))⁻¹)) =
        sqn (longHop g (x + z) (x + y)) := fun x => sqn_comp_perm _ _
    have split : ∀ x (σ : Cfg (T2 L)),
        g (x + walkLast z (y :: l)) σ - g (x + z) (σ ∘ ⇑(walkPerm (x + z) ((y :: l).map (x + ·)))⁻¹) =
        (g (x + walkLast y l) σ - g (x + y) (σ ∘ ⇑(walkPerm (x + y) (l.map (x + ·)))⁻¹)) +
          longHop g (x + z) (x + y) (σ ∘ ⇑(walkPerm (x + y) (l.map (x + ·)))⁻¹) := by
      intro x σ
      have e : σ ∘ ⇑(walkPerm (x + z) ((y :: l).map (x + ·)))⁻¹ =
          swapCfg (x + z) (x + y) (σ ∘ ⇑(walkPerm (x + y) (l.map (x + ·)))⁻¹) := by
        funext t
        simp only [List.map_cons, swapCfg, Function.comp_apply, Loops.walkPerm_cons_inv_apply]
      rw [e]
      simp only [walkLast, longHop]
      ring
    rcases Nat.eq_zero_or_pos l.length with h0 | h0
    · have hl : l = [] := List.eq_nil_of_length_eq_zero h0
      subst hl
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (h2.trans (by simp))
      rw [← h3 x]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have e := split x σ
      simp only [List.map_nil, walkLast, walkPerm, sub_self, inv_one, Equiv.Perm.coe_one, Function.comp_id, zero_add] at e ⊢
      rw [e]
    · have hn : (0 : ℝ) < l.length := by exact_mod_cast h0
      calc _ ≤ ∑ x, ((1 + (l.length : ℝ)⁻¹) *
              sqn (fun σ => g (x + walkLast y l) σ - g (x + y) (σ ∘ ⇑(walkPerm (x + y) (l.map (x + ·)))⁻¹)) +
              (1 + (l.length : ℝ)) * sqn (longHop g (x + z) (x + y))) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [← h3 x]
            simp only [sqn]
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun σ _ => ?_
            rw [split]
            exact norm_add_sq_le_weighted _ _ hn
        _ ≤ (1 + (l.length : ℝ)⁻¹) * ((l.length : ℝ) ^ 2 * K) + (1 + (l.length : ℝ)) * K := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            gcongr
        _ = _ := by
            rw [List.length_cons]
            push_cast
            field_simp
            ring

end Cost

/-- A walk of the hole costs at most the square of its length times the kinetic energy, for the sum over all translations. At
its end the spins are permuted by the permutation of the walk. -/
theorem walk_cost {L : ℕ} [NeZero L] (g : T2 L → Cfg (T2 L) → ℂ) (l : List (T2 L)) (hl : IsWalk TStep 0 l) :
    ∑ x, sqn (fun σ => g (x + walkLast 0 l) σ - g x (σ ∘ ⇑(walkPerm x (l.map (x + ·)))⁻¹)) ≤
      (l.length : ℝ) ^ 2 * ∑ a, ∑ x, sqn (hopVec g a x) := by
  simpa only [add_zero] using walk_cost_from g l 0 hl

/-! ### The ladder in the torus -/

/-- The walk on a ladder in the torus, for two directions given by the steps `s` and `t`. -/
lemma straight_hop_aux {L : ℕ} [NeZero L] (g : T2 L → Cfg (T2 L) → ℂ) (F : ℕ → Bool → T2 L) (m : ℕ) (hm : m % 2 = 1)
    (h0 : F 0 false = 0) (hF : ∀ i i' e e', i ≤ m → i' ≤ m → F i e = F i' e' → i = i' ∧ e = e')
    (h1 : ∀ i e, i ≤ m → TStep (F i e) (F i (!e))) (h2 : ∀ i e, i < m → TStep (F i e) (F (i + 1) e)) :
    ∑ x, sqn (longHop g x (x + F m false)) ≤ 121 * (m : ℝ) ^ 2 * ∑ a, ∑ x, sqn (hopVec g a x) := by
  obtain ⟨l, w1, w2, w3, w4⟩ := ladder_walk TStep F m hF h1 h2
    (fun i e hi => (h2 i e hi).imp fun _ h => h.symm) m hm le_rfl
  rw [h0] at w1 w3 w4
  have hK : 0 ≤ ∑ a, ∑ x, sqn (hopVec g a x) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => walk_sqn_nonneg _
  have hl : (l.length : ℝ) ≤ 11 * m := by exact_mod_cast w2
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) ((walk_cost g l w1).trans ?_)
  · have hp : walkPerm x (l.map (x + ·)) = Equiv.swap x (x + F m false) := by
      have hinj : Function.Injective (x + · : T2 L → T2 L) := add_right_injective x
      ext1 y
      obtain ⟨z, rfl⟩ : ∃ z, y = x + z := ⟨y - x, by abel⟩
      have e := Loops.walkPerm_map_inj hinj 0 z l
      have e2 := hinj.map_swap (0 : T2 L) (F m false) z
      simp only [add_zero] at e e2
      rw [e, w4, e2]
    rw [hp, w3, Equiv.swap_inv]
    rfl
  · calc (l.length : ℝ) ^ 2 * ∑ a, ∑ x, sqn (hopVec g a x) ≤ (11 * m) ^ 2 * ∑ a, ∑ x, sqn (hopVec g a x) := by gcongr
      _ = _ := by ring

/-- The two directions of the ladder are different. -/
lemma ladder_coord {L : ℕ} [NeZero L] (a : Fin 2) (m : ℕ) (hL : 2 * m + 4 ≤ L) (i i' : ℕ) (e e' : Bool) (hi : i ≤ m)
    (hi' : i' ≤ m) (h : (Pi.single a (i : ZMod L) + if e then ee (a + 1) else 0 : T2 L) =
      Pi.single a (i' : ZMod L) + if e' then ee (a + 1) else 0) : i = i' ∧ e = e' := by
  have hne : a + 1 ≠ a := by fin_cases a <;> decide
  have h1 := congrFun h a
  have h2 := congrFun h (a + 1)
  have : Fact (1 < L) := ⟨by omega⟩
  have q1 : ∀ e : Bool, (if e then ee (a + 1) else 0 : T2 L) a = 0 := by
    intro e; cases e <;> simp [hne.symm]
  have q2 : ∀ e : Bool, (if e then ee (a + 1) else 0 : T2 L) (a + 1) = if e then 1 else 0 := by
    intro e; cases e <;> simp
  simp only [Pi.add_apply, q1, q2, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero, zero_add] at h1 h2
  constructor
  · have := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  · cases e <;> cases e' <;> simp_all

/-- A long hop along a coordinate direction with an odd length. -/
theorem straight_hop {L : ℕ} [NeZero L] (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (m : ℕ) (hm : m % 2 = 1) (hL : 2 * m + 4 ≤ L) :
    ∑ x, sqn (longHop g x (x + Pi.single a (m : ZMod L))) ≤ 121 * (m : ℝ) ^ 2 * ∑ a, ∑ x, sqn (hopVec g a x) ∧
    ∑ x, sqn (longHop g x (x - Pi.single a (m : ZMod L))) ≤ 121 * (m : ℝ) ^ 2 * ∑ a, ∑ x, sqn (hopVec g a x) := by
  constructor
  · have h := straight_hop_aux g (fun i e => Pi.single a (i : ZMod L) + if e then ee (a + 1) else 0) m hm
      (by simp) (fun i i' e e' hi hi' h => ladder_coord a m hL i i' e e' hi hi' h) ?_ ?_
    · simpa using h
    · intro i e _
      refine ⟨a + 1, ?_⟩
      cases e
      · left; simp
      · right; simp
    · intro i e _
      refine ⟨a, Or.inl ?_⟩
      simp only [Nat.cast_add, Nat.cast_one, Pi.single_add]
      abel
  · have h := straight_hop_aux g (fun i e => -(Pi.single a (i : ZMod L) + if e then ee (a + 1) else 0)) m hm
      (by simp) (fun i i' e e' hi hi' h => ladder_coord a m hL i i' e e' hi hi' (neg_injective h)) ?_ ?_
    · simpa [sub_eq_add_neg] using h
    · intro i e _
      refine ⟨a + 1, ?_⟩
      cases e
      · right; simp
      · left; simp
    · intro i e _
      refine ⟨a, Or.inr ?_⟩
      simp only [Nat.cast_add, Nat.cast_one, Pi.single_add]
      abel

end HubbardPlane
