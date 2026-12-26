-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Angle.Defs
public import HubbardDoping.Main.Loops

/-! # Moving the hole over a long distance (Lemma D.1 (a))

The hole goes from `x` to `y`, the spin at `y` goes to `x`, and all other spins come back to their places. -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping HubbardDoping.Spin HubbardDoping.Body HubbardCoexistence.Phys.Plaquette
open MeasureTheory

/-- One step on the torus. -/
def TStep {L : ℕ} (p q : T3 L) : Prop := ∃ j : Fin 3, q = p + ee j ∨ p = q + ee j

/-! ### Squared norms -/

section Norms

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma walk_sqn_nonneg (Ψ : Cfg V → ℂ) : 0 ≤ sqn Ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A permutation of the sites does not change the norm. -/
lemma sqn_comp_perm (Ψ : Cfg V → ℂ) (P : Equiv.Perm V) : sqn (fun σ => Ψ (σ ∘ ⇑P)) = sqn Ψ :=
  (Equiv.arrowCongr P.symm (Equiv.refl (Fin 2))).sum_comp fun σ => ‖Ψ σ‖ ^ 2

lemma norm_add_sq_le_weighted (a b : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖a + b‖ ^ 2 ≤ (1 + t⁻¹) * ‖a‖ ^ 2 + (1 + t) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h2 : 0 ≤ t⁻¹ * (‖a‖ - t * ‖b‖) ^ 2 := by positivity
  have h3 : t⁻¹ * (‖a‖ - t * ‖b‖) ^ 2 = t⁻¹ * ‖a‖ ^ 2 - 2 * ‖a‖ * ‖b‖ + t * ‖b‖ ^ 2 := by
    field_simp
    ring
  nlinarith

end Norms

/-! ### The cost of a walk -/

section Cost

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
lemma longHop_ee (g : T3 L → Cfg (T3 L) → ℂ) (x : T3 L) (a : Fin 3) : longHop g x (x + ee a) = hopVec g a x := rfl

/-- The way back has the same cost. -/
lemma sqn_longHop_symm (g : T3 L → Cfg (T3 L) → ℂ) (x y : T3 L) : sqn (longHop g y x) = sqn (longHop g x y) := by
  rw [← sqn_comp_perm (longHop g y x) (Equiv.swap x y)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : swapCfg y x (σ ∘ ⇑(Equiv.swap x y)) = σ := by
    funext z
    simp [swapCfg, Equiv.swap_comm y x]
  simp only [longHop, h]
  rw [norm_sub_rev]
  rfl

/-- One step, for the sum over all translations. -/
lemma sum_step_le (g : T3 L → Cfg (T3 L) → ℂ) {z y : T3 L} (h : TStep z y) :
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

lemma walk_cost_from (g : T3 L → Cfg (T3 L) → ℂ) (l : List (T3 L)) : ∀ z, IsWalk TStep z l →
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
    have split : ∀ x (σ : Cfg (T3 L)),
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
theorem walk_cost {L : ℕ} [NeZero L] (g : T3 L → Cfg (T3 L) → ℂ) (l : List (T3 L)) (hl : IsWalk TStep 0 l) :
    ∑ x, sqn (fun σ => g (x + walkLast 0 l) σ - g x (σ ∘ ⇑(walkPerm x (l.map (x + ·)))⁻¹)) ≤
      (l.length : ℝ) ^ 2 * ∑ a, ∑ x, sqn (hopVec g a x) := by
  simpa only [add_zero] using walk_cost_from g l 0 hl

/-! ### The ladder

The hole walks on the ladder `ℕ × Bool` with the columns `0, 1, 2, …` and the rows `false` and `true`. -/

section Ladder

/-- One step on the first `n + 1` columns of the ladder. -/
def LStep (n : ℕ) (p q : ℕ × Bool) : Prop :=
  p.1 ≤ n ∧ q.1 ≤ n ∧ (q = (p.1, !p.2) ∨ q = (p.1 + 1, p.2) ∨ p = (q.1 + 1, q.2))

/-- The cyclic shift of the columns `0, …, m - 1` of the row `false`. -/
def cyc (m : ℕ) (z : ℕ × Bool) : ℕ × Bool :=
  if z.2 = false ∧ z.1 < m then (if z.1 = 0 then (m - 1, false) else (z.1 - 1, false)) else z

/-- The first part of the closed walk on four columns. It starts at `(3, false)` and ends at `(1, false)`. -/
def blockU : List (Fin 4 × Bool) :=
  [(3, true), (2, true), (2, false), (1, false), (0, false), (0, true), (1, true), (2, true), (2, false), (1, false),
    (1, true), (0, true), (0, false), (1, false)]

/-- The second part of the closed walk. It does not visit the column `0`. -/
def blockV : List (Fin 4 × Bool) := [(2, false), (2, true), (3, true), (3, false)]

/-- The cyclic shift of the sites `0, 1, 2` of the row `false`. -/
def blockX (w : Fin 4 × Bool) : Fin 4 × Bool :=
  if w = (0, false) then (2, false) else if w = (1, false) then (0, false) else if w = (2, false) then (1, false) else w

lemma block_facts : (∀ w, walkPerm (3, false) blockU (walkPerm (1, false) blockV w) = blockX w) ∧
    walkPerm (1, false) blockV (0, false) = (0, false) ∧ walkPerm (3, false) blockU (0, false) = (2, false) := by
  decide

/-- The four columns `k, …, k + 3`. -/
def blockG (k : ℕ) (w : Fin 4 × Bool) : ℕ × Bool := (k + w.1.val, w.2)

lemma blockG_inj (k : ℕ) : Function.Injective (blockG k) := by
  rintro ⟨i, e⟩ ⟨j, f⟩ h
  simp only [blockG, Prod.mk.injEq, Nat.add_left_cancel_iff] at h
  exact Prod.ext (Fin.ext h.1) h.2

lemma not_mem_blockG {k : ℕ} {z : ℕ × Bool} (hz : z.1 < k ∨ k + 3 < z.1) (w : Fin 4 × Bool)
    (l : List (Fin 4 × Bool)) : z ∉ blockG k w :: l.map (blockG k) := by
  rw [← List.map_cons, List.mem_map]
  rintro ⟨w', _, rfl⟩
  have := w'.1.isLt
  simp only [blockG] at hz
  omega

/-- A closed walk of the hole at the odd column `m = 2 k + 1` that shifts the spins at `0, …, m - 1`. -/
lemma exists_cycle_walk (k : ℕ) : ∃ l : List (ℕ × Bool), IsWalk (LStep (2 * k + 1)) (2 * k + 1, false) l ∧
    walkLast (2 * k + 1, false) l = (2 * k + 1, false) ∧ l.length = 18 * k ∧
    ∀ z, walkPerm (2 * k + 1, false) l z = cyc (2 * k + 1) z := by
  induction k with
  | zero =>
    refine ⟨[], trivial, rfl, rfl, ?_⟩
    rintro ⟨i, e⟩
    simp only [walkPerm, Equiv.Perm.one_apply, cyc]
    split_ifs with h1 h2
    · simp_all
    · omega
    · rfl
  | succ k ih =>
    obtain ⟨l, h1, h2, h3, h4⟩ := ih
    have g3 : (2 * (k + 1) + 1, false) = blockG (2 * k) (3, false) := rfl
    have g1 : (2 * k + 1, false) = blockG (2 * k) (1, false) := rfl
    have lU : walkLast (blockG (2 * k) (3, false)) (blockU.map (blockG (2 * k))) = (2 * k + 1, false) := by
      rw [walkLast_map]; rfl
    refine ⟨blockU.map (blockG (2 * k)) ++ (l ++ blockV.map (blockG (2 * k))), ?_, ?_, ?_, ?_⟩
    · rw [isWalk_append, isWalk_append, g3, lU, h2]
      refine ⟨?_, ?_, ?_⟩
      · simp [blockU, blockG, IsWalk, LStep]
        omega
      · have : ∀ (l : List (ℕ × Bool)) z, IsWalk (LStep (2 * k + 1)) z l → IsWalk (LStep (2 * (k + 1) + 1)) z l := by
          intro l
          induction l with
          | nil => exact fun _ _ => trivial
          | cons y l ih =>
            exact fun z hz => ⟨⟨by have := hz.1.1; omega, by have := hz.1.2.1; omega, hz.1.2.2⟩, ih _ hz.2⟩
        exact this l _ h1
      · simp [blockV, blockG, IsWalk, LStep]
        omega
    · rw [walkLast_append, walkLast_append, g3, lU, h2, g1, walkLast_map]
      rfl
    · simp only [List.length_append, List.length_map, h3, blockU, blockV, List.length_cons, List.length_nil]
      ring
    · intro z
      obtain ⟨b1, b2, b3⟩ := block_facts
      rw [walkPerm_append, walkPerm_append, g3, lU, h2, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h4]
      rw [g1]
      by_cases hz : z.1 < 2 * k ∨ 2 * k + 3 < z.1
      · rw [walkPerm_apply_of_notMem (not_mem_blockG hz _ _)]
        by_cases h0 : z = (0, false)
        · subst h0
          have e1 : cyc (2 * k + 1) (0, false) = blockG (2 * k) (0, false) := by simp [cyc, blockG]
          have e2 : cyc (2 * (k + 1) + 1) (0, false) = blockG (2 * k) (2, false) := by simp [cyc, blockG]; omega
          rw [e1, e2, Loops.walkPerm_map_inj (blockG_inj _), b3]
        · obtain ⟨i, e⟩ := z
          have h5 : cyc (2 * (k + 1) + 1) (i, e) = cyc (2 * k + 1) (i, e) := by
            simp only [cyc]
            simp only at hz
            cases e
            · have hi : i ≠ 0 := fun h => h0 (by rw [h])
              simp only [hi, ite_false, true_and]
              split_ifs <;> first | rfl | omega
            · simp
          have h6 : (cyc (2 * k + 1) (i, e)).1 < 2 * k ∨ 2 * k + 3 < (cyc (2 * k + 1) (i, e)).1 := by
            simp only [cyc]
            simp only at hz
            cases e
            · have hi : i ≠ 0 := fun h => h0 (by rw [h])
              simp only [hi, ite_false, true_and]
              split_ifs <;> simp only <;> omega
            · simpa using hz
          rw [walkPerm_apply_of_notMem (not_mem_blockG h6 _ _), h5]
      · obtain ⟨w, rfl⟩ : ∃ w, z = blockG (2 * k) w := by
          obtain ⟨i, e⟩ := z
          simp only [not_or, not_lt] at hz
          exact ⟨(⟨i - 2 * k, by omega⟩, e), Prod.ext (by simp only [blockG]; omega) rfl⟩
        rw [Loops.walkPerm_map_inj (blockG_inj _)]
        by_cases h0 : w = (0, false)
        · subst h0
          rw [b2]
          by_cases hk : k = 0
          · subst hk
            have e1 : cyc (2 * 0 + 1) (blockG (2 * 0) (0, false)) = blockG (2 * 0) (0, false) := by decide
            rw [e1, Loops.walkPerm_map_inj (blockG_inj _), b3]
            decide
          · have e1 : cyc (2 * k + 1) (blockG (2 * k) (0, false)) = (2 * k - 1, false) := by
              simp [cyc, blockG, hk]
            have e2 : cyc (2 * (k + 1) + 1) (blockG (2 * k) (0, false)) = (2 * k - 1, false) := by
              simp [cyc, blockG, hk]
            rw [e1, e2, walkPerm_apply_of_notMem (not_mem_blockG (Or.inl (by simp only; omega)) _ _)]
        · have h5 : walkPerm (1, false) blockV w ≠ (0, false) := fun h =>
            h0 ((walkPerm (1, false) blockV).injective (h.trans b2.symm))
          have h6 : ∀ w' : Fin 4 × Bool, w' ≠ (0, false) →
              cyc (2 * k + 1) (blockG (2 * k) w') = blockG (2 * k) w' := by
            rintro ⟨i, e⟩ hw
            simp only [cyc, blockG]
            refine ite_eq_right ?_
            rintro ⟨rfl, hi⟩
            exact hw (Prod.ext (Fin.ext (by simp only [Fin.val_zero]; omega)) rfl)
          rw [h6 _ h5, Loops.walkPerm_map_inj (blockG_inj _), b1]
          obtain ⟨i, e⟩ := w
          cases e
          · fin_cases i
            · exact absurd rfl h0
            · simp [blockX, blockG, cyc]
            · simp [blockX, blockG, cyc]
              omega
            · simp [blockX, blockG, cyc]
              omega
          · simp [blockX, blockG, cyc]

/-- The straight walk along the row `false`. -/
def straight (m : ℕ) : List (ℕ × Bool) := (List.range m).map fun i => (i + 1, false)

lemma straight_succ (m : ℕ) : straight (m + 1) = straight m ++ [(m + 1, false)] := by
  simp [straight, List.range_succ]

lemma walkLast_straight (m : ℕ) : walkLast (0, false) (straight m) = (m, false) := by
  cases m with
  | zero => rfl
  | succ m => rw [straight_succ, walkLast_append]; rfl

lemma isWalk_straight (n m : ℕ) (h : m ≤ n) : IsWalk (LStep n) (0, false) (straight m) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    rw [straight_succ, isWalk_append, walkLast_straight]
    exact ⟨ih (by omega), ⟨by simp only; omega, h, Or.inr (Or.inl rfl)⟩, trivial⟩

lemma walkPerm_straight (m : ℕ) (z : ℕ × Bool) : walkPerm (0, false) (straight m) z =
    if z.2 = false ∧ z.1 ≤ m then (if z.1 = m then (0, false) else (z.1 + 1, false)) else z := by
  induction m generalizing z with
  | zero =>
    obtain ⟨i, e⟩ := z
    simp only [straight, List.range_zero, List.map_nil, walkPerm, Equiv.Perm.one_apply]
    split_ifs with h1 h2
    · rw [h1.1, h2]
    · omega
    · rfl
  | succ m ih =>
    rw [straight_succ, walkPerm_append, walkLast_straight, Equiv.Perm.mul_apply]
    simp only [walkPerm, mul_one]
    obtain ⟨i, e⟩ := z
    by_cases h1 : (i, e) = (m, false)
    · rw [h1, Equiv.swap_apply_left, ih]
      simp
    by_cases h2 : (i, e) = (m + 1, false)
    · rw [h2, Equiv.swap_apply_right, ih]
      simp
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, ih]
    cases e
    · have h1' : i ≠ m := fun h => h1 (by rw [h])
      have h2' : i ≠ m + 1 := fun h => h2 (by rw [h])
      simp only [h1', h2', ite_false, true_and]
      split_ifs <;> first | rfl | omega
    · simp

/-- The walk on the ladder that exchanges the hole at `0` with the spin at the odd column `m`. -/
lemma exists_ladder_swap (m : ℕ) (hm : m % 2 = 1) : ∃ l : List (ℕ × Bool), IsWalk (LStep m) (0, false) l ∧
    l.length ≤ 11 * m ∧ walkLast (0, false) l = (m, false) ∧
    walkPerm (0, false) l = Equiv.swap (0, false) (m, false) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
  obtain ⟨l, h1, h2, h3, h4⟩ := exists_cycle_walk k
  refine ⟨straight (2 * k + 1) ++ l, ?_, ?_, ?_, ?_⟩
  · rw [isWalk_append, walkLast_straight]
    exact ⟨isWalk_straight _ _ le_rfl, h1⟩
  · rw [List.length_append, h3, straight, List.length_map, List.length_range]
    omega
  · rw [walkLast_append, walkLast_straight, h2]
  · ext1 z
    rw [walkPerm_append, walkLast_straight, Equiv.Perm.mul_apply, h4, walkPerm_straight]
    obtain ⟨i, e⟩ := z
    cases e
    · by_cases h5 : i = 0
      · subst h5
        rw [Equiv.swap_apply_left]
        simp [cyc]
      by_cases h6 : i = 2 * k + 1
      · subst h6
        rw [Equiv.swap_apply_right]
        simp [cyc]
      rw [Equiv.swap_apply_of_ne_of_ne (by simpa using h5) (by simpa using h6)]
      by_cases h7 : i < 2 * k + 1
      · have h8 : i - 1 ≤ 2 * k + 1 := by omega
        have h9 : i - 1 ≠ 2 * k + 1 := by omega
        have h10 : i - 1 + 1 = i := by omega
        simp [cyc, h5, h7, h8, h9, h10]
      · have h8 : ¬i ≤ 2 * k + 1 := by omega
        simp [cyc, h7, h8]
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      simp [cyc]

/-- The sites of a walk on the first `n + 1` columns. -/
lemma le_of_isWalk {n : ℕ} (l : List (ℕ × Bool)) : ∀ z, z.1 ≤ n → IsWalk (LStep n) z l → ∀ p ∈ z :: l, p.1 ≤ n := by
  induction l with
  | nil => intro z hz _ p hp; simp only [List.mem_singleton] at hp; rwa [hp]
  | cons y l ih =>
    intro z hz h p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hz
    · exact ih y h.1.2.1 h.2 p hp

end Ladder

/-- On a ladder there is a walk that exchanges the hole at the origin with the spin at an odd distance `m` and leaves all other
spins at their places. -/
theorem ladder_walk {V : Type*} [DecidableEq V] (R : V → V → Prop) (F : ℕ → Bool → V) (n : ℕ)
    (hF : ∀ i i' e e', i ≤ n → i' ≤ n → F i e = F i' e' → i = i' ∧ e = e')
    (h1 : ∀ i e, i ≤ n → R (F i e) (F i (!e))) (h2 : ∀ i e, i < n → R (F i e) (F (i + 1) e))
    (h3 : ∀ i e, i < n → R (F (i + 1) e) (F i e)) (m : ℕ) (hm : m % 2 = 1) (hmn : m ≤ n) :
    ∃ l : List V, IsWalk R (F 0 false) l ∧ l.length ≤ 11 * m ∧ walkLast (F 0 false) l = F m false ∧
      walkPerm (F 0 false) l = Equiv.swap (F 0 false) (F m false) := by
  obtain ⟨l, w1, w2, w3, w4⟩ := exists_ladder_swap m hm
  let f : ℕ × Bool → V := fun p => F p.1 p.2
  have hinj : Set.InjOn f {p | p.1 ≤ n} := by
    rintro ⟨i, e⟩ hi ⟨j, e'⟩ hj h
    obtain ⟨h5, h6⟩ := hF i j e e' hi hj h
    exact Prod.ext h5 h6
  have hmem : ∀ p ∈ (0, false) :: l, p ∈ {p : ℕ × Bool | p.1 ≤ n} := fun p hp =>
    (le_of_isWalk l _ (Nat.zero_le m) w1 p hp).trans hmn
  refine ⟨l.map f, isWalk_map (R := LStep m) (R' := R) (x := ((0, false) : ℕ × Bool)) f ?_ w1, by rwa [List.length_map],
    ?_, ?_⟩
  · rintro ⟨i, e⟩ ⟨j, e'⟩ ⟨hi, hj, h⟩
    simp only at hi hj h
    rcases h with h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact h1 _ _ (hi.trans hmn)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact h2 _ _ (by omega)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact h3 _ _ (by omega)
  · have := walkLast_map f (0, false) l
    rw [w3] at this
    exact this
  · have key : (walkPerm (f (0, false)) (l.map f))⁻¹ = Equiv.swap (F 0 false) (F m false) := by
      ext1 y
      by_cases hy : ∃ p : ℕ × Bool, p.1 ≤ n ∧ f p = y
      · obtain ⟨p, hp, rfl⟩ := hy
        rw [Loops.walkPerm_inv_map_injOn hinj hmem hp, w4, Equiv.swap_inv]
        by_cases p1 : p = (0, false)
        · subst p1; rw [Equiv.swap_apply_left]; exact (Equiv.swap_apply_left _ _).symm
        by_cases p2 : p = (m, false)
        · subst p2; rw [Equiv.swap_apply_right]; exact (Equiv.swap_apply_right _ _).symm
        rw [Equiv.swap_apply_of_ne_of_ne p1 p2]
        exact (Equiv.swap_apply_of_ne_of_ne (fun h => p1 (hinj hp (Nat.zero_le n) h))
          (fun h => p2 (hinj hp hmn h))).symm
      · have hn : y ∉ f (0, false) :: l.map f := by
          rw [← List.map_cons, List.mem_map]
          rintro ⟨p, hp, rfl⟩
          exact hy ⟨p, hmem p hp, rfl⟩
        rw [walkPerm_symm_apply_of_notMem hn, Equiv.swap_apply_of_ne_of_ne]
        · rintro rfl; exact hy ⟨(0, false), Nat.zero_le n, rfl⟩
        · rintro rfl; exact hy ⟨(m, false), hmn, rfl⟩
    rw [inv_eq_iff_eq_inv, Equiv.swap_inv] at key
    exact key

/-- The walk on a ladder in the torus, for two directions given by the steps `s` and `t`. -/
lemma straight_hop_aux {L : ℕ} [NeZero L] (g : T3 L → Cfg (T3 L) → ℂ) (F : ℕ → Bool → T3 L) (m : ℕ) (hm : m % 2 = 1)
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
      have hinj : Function.Injective (x + · : T3 L → T3 L) := add_right_injective x
      ext1 y
      obtain ⟨z, rfl⟩ : ∃ z, y = x + z := ⟨y - x, by abel⟩
      have e := Loops.walkPerm_map_inj hinj 0 z l
      have e2 := hinj.map_swap (0 : T3 L) (F m false) z
      simp only [add_zero] at e e2
      rw [e, w4, e2]
    rw [hp, w3, Equiv.swap_inv]
    rfl
  · calc (l.length : ℝ) ^ 2 * ∑ a, ∑ x, sqn (hopVec g a x) ≤ (11 * m) ^ 2 * ∑ a, ∑ x, sqn (hopVec g a x) := by gcongr
      _ = _ := by ring

/-- The two directions of the ladder are different. -/
lemma ladder_coord {L : ℕ} [NeZero L] (a : Fin 3) (m : ℕ) (hL : 2 * m + 4 ≤ L) (i i' : ℕ) (e e' : Bool) (hi : i ≤ m)
    (hi' : i' ≤ m) (h : (Pi.single a (i : ZMod L) + if e then ee (a + 1) else 0 : T3 L) =
      Pi.single a (i' : ZMod L) + if e' then ee (a + 1) else 0) : i = i' ∧ e = e' := by
  have hne : a + 1 ≠ a := by fin_cases a <;> decide
  have h1 := congrFun h a
  have h2 := congrFun h (a + 1)
  have : Fact (1 < L) := ⟨by omega⟩
  have q1 : ∀ e : Bool, (if e then ee (a + 1) else 0 : T3 L) a = 0 := by
    intro e; cases e <;> simp [hne.symm]
  have q2 : ∀ e : Bool, (if e then ee (a + 1) else 0 : T3 L) (a + 1) = if e then 1 else 0 := by
    intro e; cases e <;> simp
  simp only [Pi.add_apply, q1, q2, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero, zero_add] at h1 h2
  constructor
  · have := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  · cases e <;> cases e' <;> simp_all

/-- A long hop along a coordinate direction with an odd length. -/
theorem straight_hop {L : ℕ} [NeZero L] (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3) (m : ℕ) (hm : m % 2 = 1) (hL : 2 * m + 4 ≤ L) :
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

end HubbardTexture
