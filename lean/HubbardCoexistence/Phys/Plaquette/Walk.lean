-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Kinetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Perm.Basic

/-!
# Moving one vacancy along a walk

A vacancy at `x` is moved along a list of sites. If no other vacancy is met, the amplitude changes by
at most the sum of the bond costs along the walk; if another vacancy is met, the amplitude itself is
bounded by that sum. A closed walk whose net transport is a cyclic permutation of three occupied sites
`i, j, k` bounds the singlet expectation on `(i, j)`, because two of three spins `1/2` always agree.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Plaquette

open scoped BigOperators InnerProductSpace

/-! ### Walks as lists -/

section Lists

variable {V : Type*}

/-- Last site of the walk that starts at `x` and visits the list. -/
def walkLast : V → List V → V
  | x, [] => x
  | _, y :: l => walkLast y l

/-- The walk back from the last site to `x`. -/
def walkBack : V → List V → List V
  | _, [] => []
  | x, y :: l => walkBack y l ++ [x]

lemma walkLast_append (x : V) (l l' : List V) :
    walkLast x (l ++ l') = walkLast (walkLast x l) l' := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => exact ih y

lemma walkLast_mem (x : V) (l : List V) : walkLast x l ∈ x :: l := by
  induction l generalizing x with
  | nil => simp [walkLast]
  | cons y l ih => exact List.mem_cons_of_mem _ (ih y)

lemma walkLast_map {W : Type*} (f : V → W) (x : V) (l : List V) :
    walkLast (f x) (l.map f) = f (walkLast x l) := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => exact ih y

lemma walkLast_walkBack (x : V) (l : List V) : walkLast (walkLast x l) (walkBack x l) = x := by
  cases l with
  | nil => rfl
  | cons y l => simp [walkBack, walkLast_append, walkLast]

lemma length_walkBack (x : V) (l : List V) : (walkBack x l).length = l.length := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp [walkBack, ih]

lemma mem_of_mem_walkBack {x z : V} {l : List V} (h : z ∈ walkBack x l) : z ∈ x :: l := by
  induction l generalizing x with
  | nil => simp [walkBack] at h
  | cons y l ih =>
    simp only [walkBack, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (ih h)
    · simp [h]

lemma walkBack_map {W : Type*} (f : V → W) (x : V) (l : List V) :
    walkBack (f x) (l.map f) = (walkBack x l).map f := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp [walkBack, ih]

/-- Consecutive sites of the walk are related by `R`. -/
def IsWalk (R : V → V → Prop) : V → List V → Prop
  | _, [] => True
  | x, y :: l => R x y ∧ IsWalk R y l

lemma isWalk_append {R : V → V → Prop} {x : V} {l l' : List V} :
    IsWalk R x (l ++ l') ↔ IsWalk R x l ∧ IsWalk R (walkLast x l) l' := by
  induction l generalizing x with
  | nil => simp [IsWalk, walkLast]
  | cons y l ih => simp [IsWalk, walkLast, ih, and_assoc]

lemma isWalk_walkBack {R : V → V → Prop} (hR : ∀ x y, R x y → R y x) {x : V} {l : List V}
    (h : IsWalk R x l) : IsWalk R (walkLast x l) (walkBack x l) := by
  induction l generalizing x with
  | nil => trivial
  | cons y l ih =>
    refine isWalk_append.mpr ⟨ih h.2, ?_⟩
    rw [walkLast, walkLast_walkBack]
    exact ⟨hR _ _ h.1, trivial⟩

lemma isWalk_map {W : Type*} {R : V → V → Prop} {R' : W → W → Prop} (f : V → W)
    (hf : ∀ x y, R x y → R' (f x) (f y)) {x : V} {l : List V} (h : IsWalk R x l) :
    IsWalk R' (f x) (l.map f) := by
  induction l generalizing x with
  | nil => trivial
  | cons y l ih => exact ⟨hf _ _ h.1, ih h.2⟩

/-- Go to the last site `a` of `l`, visit `p, q, r`, return to `a` and walk back. -/
def loop (x : V) (l : List V) (p q r : V) : List V :=
  l ++ ([p, q, r, walkLast x l] ++ walkBack x l)

lemma walkLast_loop (x : V) (l : List V) (p q r : V) : walkLast x (loop x l p q r) = x := by
  rw [loop, walkLast_append, walkLast_append]
  exact walkLast_walkBack x l

lemma length_loop (x : V) (l : List V) (p q r : V) : (loop x l p q r).length = 2 * l.length + 4 := by
  simp [loop, length_walkBack]; omega

lemma loop_map {W : Type*} (f : V → W) (x : V) (l : List V) (p q r : V) :
    loop (f x) (l.map f) (f p) (f q) (f r) = (loop x l p q r).map f := by
  simp [loop, walkBack_map, walkLast_map]

lemma mem_loop_symm {x : V} {l : List V} {p q r z : V} (h : z ∈ loop x l p q r) :
    z ∈ loop x l r q p := by
  simp only [loop, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  tauto

lemma isWalk_loop {R : V → V → Prop} (hR : ∀ x y, R x y → R y x) {x : V} {l : List V} {p q r : V}
    (h : IsWalk R x l) (h1 : R (walkLast x l) p) (h2 : R p q) (h3 : R q r)
    (h4 : R r (walkLast x l)) : IsWalk R x (loop x l p q r) := by
  rw [loop, isWalk_append, isWalk_append]
  exact ⟨h, ⟨h1, h2, h3, h4, trivial⟩, isWalk_walkBack hR h⟩

end Lists

/-! ### Transport of the contents -/

section Perm

variable {V : Type*} [DecidableEq V]

/-- Net transport: a configuration `η` becomes `η ∘ walkPerm x l`. -/
def walkPerm : V → List V → Equiv.Perm V
  | _, [] => 1
  | x, y :: l => Equiv.swap x y * walkPerm y l

lemma walkPerm_append (x : V) (l l' : List V) :
    walkPerm x (l ++ l') = walkPerm x l * walkPerm (walkLast x l) l' := by
  induction l generalizing x with
  | nil => simp [walkPerm, walkLast]
  | cons y l ih => simp [walkPerm, walkLast, ih, mul_assoc]

lemma walkPerm_walkBack (x : V) (l : List V) :
    walkPerm (walkLast x l) (walkBack x l) = (walkPerm x l)⁻¹ := by
  induction l generalizing x with
  | nil => simp [walkPerm, walkBack]
  | cons y l ih =>
    simp [walkPerm, walkBack, walkLast, walkPerm_append, ih, walkLast_walkBack,
      Equiv.swap_comm y x]

lemma walkPerm_apply_of_notMem {x z : V} {l : List V} (h : z ∉ x :: l) : walkPerm x l z = z := by
  induction l generalizing x with
  | nil => simp [walkPerm]
  | cons y l ih =>
    simp only [List.mem_cons, not_or] at h
    rw [walkPerm, Equiv.Perm.mul_apply, ih (by simp [h.2.1, h.2.2]),
      Equiv.swap_apply_of_ne_of_ne h.1 h.2.1]

lemma walkPerm_symm_apply_of_notMem {x z : V} {l : List V} (h : z ∉ x :: l) :
    (walkPerm x l)⁻¹ z = z := by
  rw [Equiv.Perm.inv_eq_iff_eq, walkPerm_apply_of_notMem h]

/-- The square alone: `p → q → r → p`. -/
lemma walkPerm_square {a p q r : V} (hap : a ≠ p) (haq : a ≠ q) (har : a ≠ r) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) :
    walkPerm a [p, q, r, a] p = q ∧ walkPerm a [p, q, r, a] q = r ∧
      walkPerm a [p, q, r, a] r = p ∧
      ∀ z, z ≠ p → z ≠ q → z ≠ r → walkPerm a [p, q, r, a] z = z := by
  refine ⟨?_, ?_, ?_, fun z h1 h2 h3 => ?_⟩
  · simp [walkPerm, Equiv.swap_apply_def, hap.symm, hpq, hpr, haq.symm, hpq.symm]
  · simp [walkPerm, Equiv.swap_apply_def, haq.symm, har.symm, hqr, hqr.symm, hpr.symm]
  · simp [walkPerm, Equiv.swap_apply_def, haq, har, hap]
  · by_cases h0 : z = a
    · subst h0
      simp [walkPerm]
    · simp [walkPerm, Equiv.swap_apply_def, h0, h1, h2, h3]

/-- Walking to the square, around it and back permutes only `p, q, r`. -/
lemma walkPerm_loop {x p q r : V} {l : List V} (hp : p ∉ x :: l) (hq : q ∉ x :: l)
    (hr : r ∉ x :: l) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    walkPerm x (loop x l p q r) p = q ∧ walkPerm x (loop x l p q r) q = r ∧
      walkPerm x (loop x l p q r) r = p ∧
      ∀ z, z ≠ p → z ≠ q → z ≠ r → walkPerm x (loop x l p q r) z = z := by
  have ha : ∀ {z}, z ∉ x :: l → walkLast x l ≠ z := fun hz e => hz (e ▸ walkLast_mem x l)
  obtain ⟨h1, h2, h3, h4⟩ := walkPerm_square (ha hp) (ha hq) (ha hr) hpq hpr hqr
  have key : ∀ z, walkPerm x (loop x l p q r) z =
      walkPerm x l (walkPerm (walkLast x l) [p, q, r, walkLast x l] ((walkPerm x l)⁻¹ z)) := by
    intro z
    rw [loop, walkPerm_append, walkPerm_append]
    have : walkLast (walkLast x l) [p, q, r, walkLast x l] = walkLast x l := rfl
    rw [this, walkPerm_walkBack]
    rfl
  refine ⟨?_, ?_, ?_, fun z z1 z2 z3 => ?_⟩
  · rw [key, walkPerm_symm_apply_of_notMem hp, h1, walkPerm_apply_of_notMem hq]
  · rw [key, walkPerm_symm_apply_of_notMem hq, h2, walkPerm_apply_of_notMem hr]
  · rw [key, walkPerm_symm_apply_of_notMem hr, h3, walkPerm_apply_of_notMem hp]
  · have hne : ∀ {t}, t ∉ x :: l → z ≠ t → (walkPerm x l)⁻¹ z ≠ t := by
      intro t ht hzt e
      rw [Equiv.Perm.inv_eq_iff_eq, walkPerm_apply_of_notMem ht] at e
      exact hzt e
    rw [key, h4 _ (hne hp z1) (hne hq z2) (hne hr z3), ← Equiv.Perm.mul_apply, mul_inv_cancel,
      Equiv.Perm.one_apply]

end Perm

/-! ### Costs -/

section Costs

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One term of `ordCost`. -/
def stepCost (s : SignRule V) (x y : V) (ψ : TJConf V → H) (η : TJConf V) : ℝ :=
  if η x = none then
    (if η y = none then ‖ψ η‖ ^ 2
      else (1 / 2) * ‖ψ (swapAt x y η) - holeSign s x y η • ψ η‖ ^ 2)
  else 0

lemma ordCost_eq (s : SignRule V) (x y : V) (ψ : TJConf V → H) :
    ordCost s x y ψ = ∑ η, stepCost s x y ψ η := rfl

lemma stepCost_nonneg (s : SignRule V) (x y : V) (ψ : TJConf V → H) (η : TJConf V) :
    0 ≤ stepCost s x y ψ η := by
  unfold stepCost
  split_ifs <;> positivity

lemma ordCost_nonneg (s : SignRule V) (x y : V) (ψ : TJConf V → H) : 0 ≤ ordCost s x y ψ :=
  Finset.sum_nonneg fun η _ => stepCost_nonneg s x y ψ η

/-- Cost along the walk of the configuration that starts as `η`. -/
def walkCost (s : SignRule V) (ψ : TJConf V → H) : V → List V → TJConf V → ℝ
  | _, [], _ => 0
  | x, y :: l, η => stepCost s x y ψ η + walkCost s ψ y l (swapAt x y η)

/-- Sum of the ordered bond costs along the walk. -/
def pathCost (s : SignRule V) (ψ : TJConf V → H) : V → List V → ℝ
  | _, [] => 0
  | x, y :: l => ordCost s x y ψ + pathCost s ψ y l

lemma walkCost_nonneg (s : SignRule V) (ψ : TJConf V → H) (x : V) (l : List V) (η : TJConf V) :
    0 ≤ walkCost s ψ x l η := by
  induction l generalizing x η with
  | nil => exact le_rfl
  | cons y l ih => exact add_nonneg (stepCost_nonneg ..) (ih ..)

omit [Fintype V] in
lemma swapAt_swapAt (x y : V) (η : TJConf V) : swapAt x y (swapAt x y η) = η := by
  funext z; simp [swapAt]

/-- Exchanging the contents of two sites, as a permutation of the configurations. -/
def swapEquiv (x y : V) : TJConf V ≃ TJConf V :=
  ⟨swapAt x y, swapAt x y, swapAt_swapAt x y, swapAt_swapAt x y⟩

lemma sum_swapAt (x y : V) (f : TJConf V → ℝ) : ∑ η, f (swapAt x y η) = ∑ η, f η :=
  (swapEquiv x y).sum_comp f

lemma sum_walkCost (s : SignRule V) (ψ : TJConf V → H) (x : V) (l : List V) :
    ∑ η, walkCost s ψ x l η = pathCost s ψ x l := by
  induction l generalizing x with
  | nil => simp [walkCost, pathCost]
  | cons y l ih =>
    simp only [walkCost, pathCost, Finset.sum_add_distrib]
    rw [sum_swapAt x y (walkCost s ψ y l), ih, ordCost_eq]

/-! ### The gauge that makes the transport trivial -/

/-- Sign of a vacancy at `p` against the spectators `Z`. -/
def spectSign (s : SignRule V) (Z : Finset V) (p : V) : ℝ := ∏ z ∈ Z, s.sgn z p

omit [Fintype V] [DecidableEq V] in
lemma spectSign_mul_self (s : SignRule V) (Z : Finset V) (p : V) :
    spectSign s Z p * spectSign s Z p = 1 := by
  unfold spectSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun z _ => s.sq_one z p

omit [Fintype V] [DecidableEq V] in
lemma norm_spectSign_smul (s : SignRule V) (Z : Finset V) (p : V) (v : H) :
    ‖spectSign s Z p • v‖ = ‖v‖ := by
  have h : ‖spectSign s Z p‖ = 1 := by
    have := congrArg norm (spectSign_mul_self s Z p)
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (spectSign s Z p)]
  rw [norm_smul, h, one_mul]

lemma holeSign_eq (s : SignRule V) (x y : V) (η : TJConf V) :
    holeSign s x y η = spectSign s ((holes η).erase x) x * spectSign s ((holes η).erase x) y :=
  Finset.prod_mul_distrib

omit [DecidableEq V] in
lemma mem_holes {η : TJConf V} {x : V} : x ∈ holes η ↔ η x = none := by simp [holes]

omit [Fintype V] in
lemma swapAt_self (x : V) (η : TJConf V) : swapAt x x η = η := by
  funext z; simp [swapAt]

omit [Fintype V] in
lemma swapAt_right (x y : V) (η : TJConf V) : swapAt x y η y = η x := by simp [swapAt]

lemma erase_holes_swapAt {x y : V} {η : TJConf V} (hx : η x = none)
    (hy : y ∉ (holes η).erase x) : (holes (swapAt x y η)).erase y = (holes η).erase x := by
  by_cases hyx : y = x
  · subst hyx; rw [swapAt_self]
  · have hyn : η y ≠ none := fun h => hy (by simp [mem_holes, hyx, h])
    ext z
    simp only [Finset.mem_erase, mem_holes, swapAt, Function.comp_apply]
    by_cases hzy : z = y
    · subst hzy; simp [hyn]
    · by_cases hzx : z = x
      · subst hzx; simp [hyn]
      · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]; simp [hzy, hzx]

lemma covariant_step (s : SignRule V) (ψ : TJConf V → H) {x y : V} {η : TJConf V} (hx : η x = none)
    (hy : y ∉ (holes η).erase x) :
    ‖spectSign s ((holes η).erase x) y • ψ (swapAt x y η) -
        spectSign s ((holes η).erase x) x • ψ η‖ ^ 2 ≤ 2 * stepCost s x y ψ η := by
  set Z := (holes η).erase x with hZ
  by_cases hyn : η y = none
  · have hyx : y = x := by
      by_contra h
      exact hy (by simp [hZ, mem_holes, h, hyn])
    subst hyx
    rw [swapAt_self, sub_self, norm_zero]
    have := stepCost_nonneg s y y ψ η
    simpa using this
  · have h1 : spectSign s Z y • ψ (swapAt x y η) - spectSign s Z x • ψ η =
        spectSign s Z y • (ψ (swapAt x y η) - holeSign s x y η • ψ η) := by
      rw [holeSign_eq, ← hZ, smul_sub, smul_smul]
      congr 2
      linear_combination -spectSign s Z x * spectSign_mul_self s Z y
    rw [h1, norm_spectSign_smul]
    simp only [stepCost, hx, hyn, ite_true, ite_false]
    linarith

omit [InnerProductSpace ℝ H] in
lemma norm_add_sq_le_of {a c : H} {n : ℕ} {S T : ℝ} (hS : 0 ≤ S)
    (ha : ‖a‖ ^ 2 ≤ 2 * T) (hc : ‖c‖ ^ 2 ≤ 2 * n * S) :
    ‖a + c‖ ^ 2 ≤ 2 * ((n + 1 : ℕ) : ℝ) * (T + S) := by
  have h0 : ‖a + c‖ ^ 2 ≤ (‖a‖ + ‖c‖) ^ 2 := by
    have := norm_add_le a c
    gcongr
  refine h0.trans ?_
  push_cast
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have : ‖c‖ = 0 := by
      have h2 : ‖c‖ ^ 2 ≤ 0 := by simpa using hc
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h2 (by positivity))
    rw [this]; push_cast; nlinarith
  · have hn : (0 : ℝ) < n := by exact_mod_cast h
    refine le_of_mul_le_mul_left ?_ hn
    have e1 : (n : ℝ) * (n + 1) * ‖a‖ ^ 2 ≤ n * (n + 1) * (2 * T) := by gcongr
    have e2 : ((n : ℝ) + 1) * ‖c‖ ^ 2 ≤ (n + 1) * (2 * n * S) := by gcongr
    nlinarith [sq_nonneg ((n : ℝ) * ‖a‖ - ‖c‖)]

/-- No other vacancy on the walk: the gauged amplitude changes by at most the cost. -/
lemma walk_clear (s : SignRule V) (ψ : TJConf V → H) (x : V) (l : List V) (η : TJConf V)
    (hx : η x = none) (hl : ∀ y ∈ l, y ∉ (holes η).erase x) :
    ‖spectSign s ((holes η).erase x) (walkLast x l) • ψ (η ∘ walkPerm x l) -
        spectSign s ((holes η).erase x) x • ψ η‖ ^ 2 ≤ 2 * l.length * walkCost s ψ x l η := by
  induction l generalizing x η with
  | nil => simp [walkLast, walkPerm, walkCost]
  | cons y l ih =>
    have hy := hl y List.mem_cons_self
    have hZ := erase_holes_swapAt hx hy
    have h2 := ih y (swapAt x y η) (by rw [swapAt_right, hx])
      (fun z hz => by rw [hZ]; exact hl z (List.mem_cons_of_mem _ hz))
    rw [hZ] at h2
    have h1 := covariant_step s ψ hx hy
    have h3 := norm_add_sq_le_of (walkCost_nonneg s ψ y l _) h1 h2
    have e : η ∘ walkPerm x (y :: l) = swapAt x y η ∘ walkPerm y l := rfl
    rw [e]
    simp only [walkLast, walkCost, List.length_cons]
    refine le_trans (le_of_eq ?_) h3
    congr 2
    abel

/-- Another vacancy on the walk: the amplitude is bounded by the cost. -/
lemma walk_blocked (s : SignRule V) (ψ : TJConf V → H) (x : V) (l : List V) (η : TJConf V)
    (hx : η x = none) (hl : ∃ y ∈ l, y ∈ (holes η).erase x) :
    ‖ψ η‖ ^ 2 ≤ 2 * l.length * walkCost s ψ x l η := by
  induction l generalizing x η with
  | nil => simp at hl
  | cons y l ih =>
    by_cases hy : y ∈ (holes η).erase x
    · have hyn : η y = none := mem_holes.mp (Finset.mem_of_mem_erase hy)
      have h1 : stepCost s x y ψ η = ‖ψ η‖ ^ 2 := by simp [stepCost, hx, hyn]
      have h2 := walkCost_nonneg s ψ y l (swapAt x y η)
      simp only [walkCost, List.length_cons, h1]
      push_cast
      have h3 : (0 : ℝ) ≤ l.length := by positivity
      have h4 : (0 : ℝ) ≤ ‖ψ η‖ ^ 2 := by positivity
      nlinarith [mul_nonneg h3 h4, mul_nonneg h3 h2]
    · have hZ := erase_holes_swapAt hx hy
      have h2 := ih y (swapAt x y η) (by rw [swapAt_right, hx]) (by
        obtain ⟨z, hz, hz'⟩ := hl
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hz' hy
        · exact ⟨z, hz, by rw [hZ]; exact hz'⟩)
      have h1 := covariant_step s ψ hx hy
      rw [← norm_neg, neg_sub] at h1
      rw [← norm_spectSign_smul s ((holes η).erase x) y] at h2
      have h3 := norm_add_sq_le_of (walkCost_nonneg s ψ y l _) h1 h2
      rw [sub_add_cancel, norm_spectSign_smul] at h3
      simpa only [walkCost, List.length_cons] using h3

/-! ### Closed walks and singlets -/

/-- Two of three spins `1/2` agree. -/
lemma two_of_three {u v w : Option (Fin 2)} (hu : u ≠ none) (hv : v ≠ none) (hw : w ≠ none) :
    u = v ∨ w = u ∨ w = v := by
  revert u v w; decide

omit [InnerProductSpace ℝ H] in
lemma singletIn_symm (i j : V) (Q : TJConf V → Prop) [DecidablePred Q] (ψ : TJConf V → H) :
    singletIn i j Q ψ = singletIn j i Q ψ := by
  unfold singletIn
  refine Finset.sum_congr rfl fun η _ => ?_
  have : swapAt i j η = swapAt j i η := by simp [swapAt, Equiv.swap_comm]
  rw [this]
  simp only [and_comm]

/-- Closed walks from `x` that cycle the contents of `i, j, k` in both directions bound the singlet
expectation on `(i, j)` in the event that `x` is vacant. -/
theorem singletIn_le_of_loops (s : SignRule V) (ψ : TJConf V → H) {x i j k : V} {l₁ l₂ : List V}
    {n : ℕ} (hn1 : l₁.length ≤ n) (hn2 : l₂.length ≤ n)
    (he1 : walkLast x l₁ = x) (he2 : walkLast x l₂ = x)
    (hP1 : walkPerm x l₁ i = j ∧ walkPerm x l₁ j = k ∧ walkPerm x l₁ k = i ∧
      ∀ z, z ≠ i → z ≠ j → z ≠ k → walkPerm x l₁ z = z)
    (hP2 : walkPerm x l₂ k = j ∧ walkPerm x l₂ j = i ∧ walkPerm x l₂ i = k ∧
      ∀ z, z ≠ k → z ≠ j → z ≠ i → walkPerm x l₂ z = z)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hkx : k ≠ x) (hk : k ∈ l₁)
    (hsub : ∀ y ∈ l₂, y ∈ l₁) :
    singletIn i j (fun η => η x = none) ψ ≤
      n * (2 * pathCost s ψ x l₁ + pathCost s ψ x l₂) := by
  have key : ∀ η : TJConf V, (if η x = none ∧ η i ≠ none ∧ η j ≠ none then
        ‖ψ (swapAt i j η) - ψ η‖ ^ 2 / 4 else 0) ≤
      n * (walkCost s ψ x l₁ η + walkCost s ψ x l₁ (swapAt i j η) + walkCost s ψ x l₂ η) := by
    intro η
    have c1 := walkCost_nonneg s ψ x l₁ η
    have c2 := walkCost_nonneg s ψ x l₁ (swapAt i j η)
    have c3 := walkCost_nonneg s ψ x l₂ η
    have hn1' : (l₁.length : ℝ) ≤ n := by exact_mod_cast hn1
    have hn2' : (l₂.length : ℝ) ≤ n := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) ≤ n := by positivity
    split_ifs with h
    swap
    · positivity
    obtain ⟨hx, hi, hj⟩ := h
    have hix : x ≠ i := fun e => hi (e ▸ hx)
    have hjx : x ≠ j := fun e => hj (e ▸ hx)
    have p1 := mul_nonneg hn0 c1
    have p2 := mul_nonneg hn0 c2
    have p3 := mul_nonneg hn0 c3
    by_cases hb : ∃ y ∈ l₁, y ∈ (holes η).erase x
    · have b1 := walk_blocked s ψ x l₁ η hx hb
      have hx' : swapAt i j η x = none := by
        rw [swapAt, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hix hjx, hx]
      have hholes : holes (swapAt i j η) = holes η := by
        ext z
        simp only [mem_holes, swapAt, Function.comp_apply]
        by_cases hzi : z = i
        · subst hzi; simp [hi, hj]
        · by_cases hzj : z = j
          · subst hzj; simp [hi, hj]
          · rw [Equiv.swap_apply_of_ne_of_ne hzi hzj]
      have b2 := walk_blocked s ψ x l₁ (swapAt i j η) hx' (by rw [hholes]; exact hb)
      have b1' := b1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn1' zero_le_two) c1)
      have b2' := b2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn1' zero_le_two) c2)
      have t1 : ‖ψ (swapAt i j η) - ψ η‖ ^ 2 ≤ (‖ψ (swapAt i j η)‖ + ‖ψ η‖) ^ 2 := by
        have := norm_sub_le (ψ (swapAt i j η)) (ψ η)
        gcongr
      nlinarith [sq_nonneg (‖ψ (swapAt i j η)‖ - ‖ψ η‖)]
    · push Not at hb
      have closed : ∀ {l : List V}, walkLast x l = x → (∀ y ∈ l, y ∈ l₁) → l.length ≤ (n : ℝ) →
          ‖ψ (η ∘ walkPerm x l) - ψ η‖ ^ 2 ≤ 2 * n * walkCost s ψ x l η := by
        intro l hl hs hln
        have := walk_clear s ψ x l η hx fun y hy => hb y (hs y hy)
        rw [hl, ← smul_sub, norm_spectSign_smul] at this
        exact this.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hln zero_le_two) (walkCost_nonneg ..))
      have q1 := closed he1 (fun _ h => h) hn1'
      have q2 := closed he2 hsub hn2'
      have hkn : η k ≠ none := fun h => hb k hk (by simp [mem_holes, h, hkx])
      rcases two_of_three hi hj hkn with e | e | e
      · have : swapAt i j η = η := by
          funext z
          simp only [swapAt, Function.comp_apply]
          by_cases hzi : z = i
          · subst hzi; simp [e]
          · by_cases hzj : z = j
            · subst hzj; simp [e]
            · rw [Equiv.swap_apply_of_ne_of_ne hzi hzj]
        rw [congrArg ψ this, sub_self, norm_zero]
        nlinarith
      · have : swapAt i j η = η ∘ walkPerm x l₁ := by
          funext z
          simp only [swapAt, Function.comp_apply]
          by_cases hzi : z = i
          · subst hzi; simp [hP1.1]
          · by_cases hzj : z = j
            · subst hzj; simp [hP1.2.1, e]
            · rw [Equiv.swap_apply_of_ne_of_ne hzi hzj]
              by_cases hzk : z = k
              · subst hzk; rw [hP1.2.2.1, e]
              · rw [hP1.2.2.2 z hzi hzj hzk]
        rw [congrArg ψ this]
        nlinarith
      · have : swapAt i j η = η ∘ walkPerm x l₂ := by
          funext z
          simp only [swapAt, Function.comp_apply]
          by_cases hzi : z = i
          · subst hzi; simp [hP2.2.2.1, e]
          · by_cases hzj : z = j
            · subst hzj; simp [hP2.2.1]
            · rw [Equiv.swap_apply_of_ne_of_ne hzi hzj]
              by_cases hzk : z = k
              · subst hzk; rw [hP2.1, e]
              · rw [hP2.2.2.2 z hzk hzj hzi]
        rw [congrArg ψ this]
        nlinarith
  unfold singletIn
  refine (Finset.sum_le_sum fun η _ => key η).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_walkCost,
    sum_swapAt i j (walkCost s ψ x l₁), sum_walkCost, sum_walkCost]
  ring

end Costs

end HubbardCoexistence.Phys.Plaquette
