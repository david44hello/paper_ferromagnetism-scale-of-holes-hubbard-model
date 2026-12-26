-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.DropletState.Loops
public import HubbardCoexistence.Phys.DropletState.Jacobi
import Mathlib

/-!
# Translated walks in a region

The same walk is used from every starting point. Each of its steps then costs at most the whole kinetic
form of the region.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Droplet

open scoped BigOperators
open Plaquette

/-! ### Sums along walks -/

section PathSum

variable {E : Type*}

/-- Sum of `f` over the steps of a walk. -/
def pathSum (f : E → E → ℝ) : E → List E → ℝ
  | _, [] => 0
  | x, y :: l => f x y + pathSum f y l

lemma pathSum_nonneg {f : E → E → ℝ} (hf : ∀ x y, 0 ≤ f x y) (x : E) (l : List E) :
    0 ≤ pathSum f x l := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons y l ih => exact add_nonneg (hf x y) (ih y)

lemma sq_sub_walkLast_le {f : E → E → ℝ} (hf : ∀ x y, 0 ≤ f x y) {A : E → ℝ} {R : E → E → Prop}
    (hR : ∀ x y, R x y → (A x - A y) ^ 2 ≤ 2 * f x y) (x : E) (l : List E) (hw : IsWalk R x l) :
    (A x - A (walkLast x l)) ^ 2 ≤ 2 * l.length * pathSum f x l := by
  induction l generalizing x with
  | nil => simp [walkLast]
  | cons y l ih =>
    have h1 := hR _ _ hw.1
    have h2 := ih y hw.2
    have h3 := norm_add_sq_le_of (a := A x - A y) (c := A y - A (walkLast y l)) (n := l.length)
      (pathSum_nonneg hf y l) (by simpa using h1) (by simpa using h2)
    simpa [walkLast, pathSum] using h3

end PathSum

section Region

variable {d : ℕ} {S : Finset (Fin d → ℤ)}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bond cost at two lattice points, zero outside the region. -/
def stepAt (s : SignRule {x // x ∈ S}) (ψ : TJConf {x // x ∈ S} → H) (y z : Fin d → ℤ) : ℝ :=
  if h : y ∈ S ∧ z ∈ S then ordCost s ⟨y, h.1⟩ ⟨z, h.2⟩ ψ else 0

/-- Kinetic form of the bonds inside `T`. -/
def regE (T : Finset (Fin d → ℤ)) (s : SignRule {x // x ∈ S}) (ψ : TJConf {x // x ∈ S} → H) : ℝ :=
  ∑ y ∈ T, ∑ z ∈ T, if (latGraph d).Adj y z then stepAt s ψ y z else 0

/-- Vacancy probability at a lattice point, zero outside the region. -/
def siteProb (ψ : TJConf {x // x ∈ S} → H) (x : Fin d → ℤ) : ℝ :=
  if hx : x ∈ S then vacProb ⟨x, hx⟩ ψ else 0

/-- Singlet expectation on `p, q` with the vacancy at `x`, zero outside the region. -/
def singAt (x p q : Fin d → ℤ) (ψ : TJConf {x // x ∈ S} → H) : ℝ :=
  if h : x ∈ S ∧ p ∈ S ∧ q ∈ S then
    singletIn ⟨p, h.2.1⟩ ⟨q, h.2.2⟩ (fun η => η ⟨x, h.1⟩ = none) ψ else 0

omit [InnerProductSpace ℝ H] in
lemma siteProb_nonneg (ψ : TJConf {x // x ∈ S} → H) (x : Fin d → ℤ) : 0 ≤ siteProb ψ x := by
  unfold siteProb; split_ifs
  · exact vacProb_nonneg _ _
  · exact le_rfl

lemma stepAt_nonneg (s : SignRule {x // x ∈ S}) (ψ : TJConf {x // x ∈ S} → H) (y z : Fin d → ℤ) :
    0 ≤ stepAt s ψ y z := by
  unfold stepAt; split_ifs
  · exact ordCost_nonneg ..
  · exact le_rfl

lemma regE_nonneg (T : Finset (Fin d → ℤ)) (s : SignRule {x // x ∈ S})
    (ψ : TJConf {x // x ∈ S} → H) : 0 ≤ regE T s ψ :=
  Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => by
    split_ifs
    · exact stepAt_nonneg ..
    · exact le_rfl

lemma pathCost_eq (s : SignRule {x // x ∈ S}) (ψ : TJConf {x // x ∈ S} → H) (x : {x // x ∈ S})
    (l : List {x // x ∈ S}) :
    pathCost s ψ x l = pathSum (stepAt s ψ) x.1 (l.map Subtype.val) := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    simp only [pathCost, List.map_cons, pathSum, ih]
    rw [stepAt, dite_eq_left ⟨x.2, y.2⟩]

lemma sum_step_le {T : Finset (Fin d → ℤ)} (s : SignRule {x // x ∈ S})
    (ψ : TJConf {x // x ∈ S} → H) {X : Finset (Fin d → ℤ)} {y z : Fin d → ℤ} (hyz : IntStep y z)
    (hy : ∀ x ∈ X, x + y ∈ T) (hz : ∀ x ∈ X, x + z ∈ T) :
    ∑ x ∈ X, stepAt s ψ (x + y) (x + z) ≤ regE T s ψ := by
  classical
  let F : (Fin d → ℤ) → ℝ := fun u => ∑ v ∈ T, if (latGraph d).Adj u v then stepAt s ψ u v else 0
  have hF : ∀ u, 0 ≤ F u := fun u => Finset.sum_nonneg fun v _ => by
    split_ifs
    · exact stepAt_nonneg ..
    · exact le_rfl
  calc ∑ x ∈ X, stepAt s ψ (x + y) (x + z) ≤ ∑ x ∈ X, F (x + y) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hadj : (latGraph d).Adj (x + y) (x + z) := by
          have := intStep_add hyz x
          rwa [add_comm y, add_comm z] at this
        refine le_trans (le_of_eq (ite_eq_left hadj).symm) (Finset.single_le_sum
          (f := fun v => if (latGraph d).Adj (x + y) v then stepAt s ψ (x + y) v else 0)
          (fun v _ => ?_) (hz x hx))
        split_ifs
        · exact stepAt_nonneg ..
        · exact le_rfl
    _ = ∑ u ∈ X.image (· + y), F u := by
        rw [Finset.sum_image fun a _ b _ h => add_right_cancel h]
    _ ≤ ∑ u ∈ T, F u := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => hF u
        intro u hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        exact hy x hx

lemma sum_pathSum_le {T : Finset (Fin d → ℤ)} (s : SignRule {x // x ∈ S})
    (ψ : TJConf {x // x ∈ S} → H) {X : Finset (Fin d → ℤ)} {u : Fin d → ℤ} {l : List (Fin d → ℤ)}
    (hw : IsWalk IntStep u l) (hX : ∀ x ∈ X, ∀ y ∈ u :: l, x + y ∈ T) :
    ∑ x ∈ X, pathSum (stepAt s ψ) (x + u) (l.map (x + ·)) ≤ l.length * regE T s ψ := by
  induction l generalizing u with
  | nil => simp [pathSum]
  | cons y l ih =>
    simp only [List.map_cons, pathSum, Finset.sum_add_distrib, List.length_cons]
    have h1 := sum_step_le (T := T) (X := X) s ψ hw.1 (fun x hx => hX x hx u List.mem_cons_self)
      fun x hx => hX x hx y (List.mem_cons_of_mem _ List.mem_cons_self)
    have h2 := ih hw.2 fun x hx z hz => hX x hx z (List.mem_cons_of_mem _ hz)
    push_cast
    linarith

/-! ### The vacancy amplitude along a walk -/

lemma sqrt_vacProb_step {V : Type*} [Fintype V] [DecidableEq V] (s : SignRule V)
    {ψ : TJConf V → H} (hψ : OneVac ψ) {x y : V} (hxy : x ≠ y) :
    (√(vacProb x ψ) - √(vacProb y ψ)) ^ 2 ≤ 2 * ordCost s x y ψ := by
  let a : TJConf V → ℝ := fun η => if η x = none then ‖ψ η‖ else 0
  let b : TJConf V → ℝ := fun η => if η x = none then ‖ψ (swapAt x y η)‖ else 0
  have ha : ∑ η, a η ^ 2 = vacProb x ψ := by
    unfold vacProb
    refine Finset.sum_congr rfl fun η _ => ?_
    simp only [a]; split_ifs <;> simp
  have hb : ∑ η, b η ^ 2 = vacProb y ψ := by
    rw [← vacProb_swap x y ψ]
    refine Finset.sum_congr rfl fun η _ => ?_
    simp only [b]; split_ifs <;> simp
  have hcs : ∑ η, a η * b η ≤ √(vacProb x ψ) * √(vacProb y ψ) := by
    rw [← ha, ← hb]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h1 : ∑ η, (a η - b η) ^ 2 ≤ 2 * ordCost s x y ψ := by
    rw [ordCost_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun η _ => ?_
    simp only [a, b, stepCost]
    by_cases hx : η x = none
    · simp only [hx, ite_true]
      by_cases hy : η y = none
      · have h1 : ψ η = 0 := oneVac_two hψ hxy hx hy
        have h2 : ψ (swapAt x y η) = 0 := by
          refine oneVac_two hψ hxy ?_ ?_
          · simp [swapAt, hy]
          · simp [swapAt, hx]
        simp [hy, h1, h2]
      · simp only [hy, ite_false]
        have h3 := abs_norm_sub_norm_le (ψ (swapAt x y η)) (holeSign s x y η • ψ η)
        rw [holeSign_eq, mul_smul, norm_spectSign_smul, norm_spectSign_smul, ← mul_smul,
          ← holeSign_eq] at h3
        have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        rw [sq_abs] at h4
        nlinarith
    · simp [hx]
  have h2 : ∑ η, (a η - b η) ^ 2 = vacProb x ψ + vacProb y ψ - 2 * ∑ η, a η * b η := by
    rw [← ha, ← hb, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun η _ => by ring
  have e1 := Real.sq_sqrt (vacProb_nonneg x ψ)
  have e2 := Real.sq_sqrt (vacProb_nonneg y ψ)
  nlinarith

lemma sqrt_siteProb_step (s : SignRule {x // x ∈ S}) {ψ : TJConf {x // x ∈ S} → H} (hψ : OneVac ψ)
    {x y : Fin d → ℤ} (h : IntStep x y ∧ x ∈ S ∧ y ∈ S) :
    (√(siteProb ψ x) - √(siteProb ψ y)) ^ 2 ≤ 2 * stepAt s ψ x y := by
  obtain ⟨h1, hx, hy⟩ := h
  rw [siteProb, siteProb, stepAt, dite_eq_left hx, dite_eq_left hy, dite_eq_left ⟨hx, hy⟩]
  exact sqrt_vacProb_step s hψ fun e => intStep_ne h1 (congrArg Subtype.val e)

/-- Change of the vacancy amplitude under a fixed translation. -/
theorem sum_amp_sq_le {T : Finset (Fin d → ℤ)} (hTS : T ⊆ S) (s : SignRule {x // x ∈ S})
    {ψ : TJConf {x // x ∈ S} → H} (hψ : OneVac ψ) {X : Finset (Fin d → ℤ)} {v : Fin d → ℤ}
    {l : List (Fin d → ℤ)} (hw : IsWalk IntStep 0 l) (hl : walkLast 0 l = v)
    (hX : ∀ x ∈ X, ∀ y ∈ 0 :: l, x + y ∈ T) :
    ∑ x ∈ X, (√(siteProb ψ x) - √(siteProb ψ (x + v))) ^ 2 ≤
      2 * (l.length : ℝ) ^ 2 * regE T s ψ := by
  have h1 : ∀ x ∈ X, (√(siteProb ψ x) - √(siteProb ψ (x + v))) ^ 2 ≤
      2 * l.length * pathSum (stepAt s ψ) (x + 0) (l.map (x + ·)) := by
    intro x hx
    have hw1 : IsWalk IntStep (x + 0) (l.map (x + ·)) := by
      refine isWalk_map (x + ·) (fun a b h => ?_) hw
      have := intStep_add h x
      rwa [add_comm a, add_comm b] at this
    have hw2 := isWalk_restrict (R' := fun a b => IntStep a b ∧ a ∈ S ∧ b ∈ S) (K := (· ∈ S))
      (fun a b h ha hb => ⟨h, ha, hb⟩) _ _ hw1 (by
        rw [← List.map_cons (f := (x + ·))]
        intro y hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact hTS (hX x hx z hz))
    have := sq_sub_walkLast_le (stepAt_nonneg s ψ) (A := fun y => √(siteProb ψ y))
      (fun a b h => sqrt_siteProb_step s hψ h) _ _ hw2
    have e : walkLast (x + 0) (l.map (x + ·)) = x + walkLast 0 l := walkLast_map (x + ·) 0 l
    rw [e, hl, List.length_map] at this
    simpa only [add_zero] using this
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h2 := sum_pathSum_le (T := T) (X := X) s ψ hw hX
  calc _ ≤ 2 * (l.length : ℝ) * (l.length * regE T s ψ) := by gcongr
    _ = _ := by ring

/-! ### Singlets along closed walks -/

lemma walkPerm_map_inj {V W : Type*} [DecidableEq V] [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) (x : V) (l : List V) (z : V) :
    walkPerm (f x) (l.map f) (f z) = f (walkPerm x l z) := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    simp only [List.map_cons, walkPerm, Equiv.Perm.mul_apply, ih]
    exact hf.swap_apply _ _ _

/-- Singlets at fixed offsets from the vacancy, summed over the positions of the vacancy. -/
theorem sum_singAt_le {T : Finset (Fin d → ℤ)} (hTS : T ⊆ S) (s : SignRule {x // x ∈ S})
    (ψ : TJConf {x // x ∈ S} → H) {X : Finset (Fin d → ℤ)} {v v' : Fin d → ℤ} {n : ℕ}
    (D : LoopData 0 v v' n) (hX : ∀ x ∈ X, ∀ y ∈ Tube 0 v v', x + y ∈ T) :
    ∑ x ∈ X, singAt x (x + v) (x + v') ψ ≤ 3 * (n : ℝ) ^ 2 * regE T s ψ := by
  have hE := regE_nonneg T s ψ
  have m0 : (0 : Fin d → ℤ) ∈ Tube 0 v v' := mem_tube_self _ _ _
  have mv : v ∈ Tube 0 v v' := by right; intro j; omega
  have mv' : v' ∈ Tube 0 v v' := by right; intro j; omega
  have m1 : ∀ y ∈ (0 : Fin d → ℤ) :: D.l₁, y ∈ Tube 0 v v' := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact m0
    · exact D.tube y hy
  have m2 : ∀ y ∈ (0 : Fin d → ℤ) :: D.l₂, y ∈ Tube 0 v v' := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact m0
    · exact D.tube y (D.sub y hy)
  have hn1 : (D.l₁.length : ℝ) ≤ n := by exact_mod_cast D.len₁
  have hn2 : (D.l₂.length : ℝ) ≤ n := by exact_mod_cast D.len₂
  have each : ∀ x ∈ X, singAt x (x + v) (x + v') ψ ≤
      n * (2 * pathSum (stepAt s ψ) (x + 0) (D.l₁.map (x + ·)) +
        pathSum (stepAt s ψ) (x + 0) (D.l₂.map (x + ·))) := by
    intro x hx
    have hS : ∀ y ∈ Tube 0 v v', x + y ∈ S := fun y hy => hTS (hX x hx y hy)
    have hx0 : x ∈ S := by simpa using hS 0 m0
    rw [singAt, dite_eq_left ⟨hx0, hS v mv, hS v' mv'⟩]
    have g1 : ∀ y ∈ D.l₁.map (x + ·), y ∈ S := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact hS z (m1 z (List.mem_cons_of_mem _ hz))
    have g2 : ∀ y ∈ D.l₂.map (x + ·), y ∈ S := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact hS z (m2 z (List.mem_cons_of_mem _ hz))
    obtain ⟨L₁, hL₁⟩ : ∃ L : List {x // x ∈ S}, L.map Subtype.val = D.l₁.map (x + ·) :=
      ⟨(D.l₁.map (x + ·)).attachWith (· ∈ S) g1, List.attachWith_map_subtype_val _⟩
    obtain ⟨L₂, hL₂⟩ : ∃ L : List {x // x ∈ S}, L.map Subtype.val = D.l₂.map (x + ·) :=
      ⟨(D.l₂.map (x + ·)).attachWith (· ∈ S) g2, List.attachWith_map_subtype_val _⟩
    have hr : x + D.r ∈ S := hS _ (D.tube _ D.mem)
    have inj : Function.Injective (x + · : (Fin d → ℤ) → Fin d → ℤ) := add_right_injective x
    -- transport of the permutations
    have hp : ∀ (L : List {x // x ∈ S}) (l : List (Fin d → ℤ)), L.map Subtype.val = l.map (x + ·) →
        ∀ (a b : Fin d → ℤ) (ha : x + a ∈ S) (hb : x + b ∈ S), walkPerm 0 l a = b →
          walkPerm (⟨x, hx0⟩ : {x // x ∈ S}) L ⟨x + a, ha⟩ = ⟨x + b, hb⟩ := by
      intro L l hL a b ha hb hab
      apply Subtype.ext
      have e1 := walkPerm_map_inj Subtype.val_injective (⟨x, hx0⟩ : {x // x ∈ S}) L ⟨x + a, ha⟩
      have e2 := walkPerm_map_inj inj 0 l a
      simp only [add_zero] at e2
      rw [← e1, hL]
      exact e2.trans (by rw [hab])
    have hlast : ∀ (L : List {x // x ∈ S}) (l : List (Fin d → ℤ)),
        L.map Subtype.val = l.map (x + ·) → walkLast 0 l = 0 →
          walkLast (⟨x, hx0⟩ : {x // x ∈ S}) L = ⟨x, hx0⟩ := by
      intro L l hL hl
      apply Subtype.ext
      have e1 := walkLast_map (Subtype.val : {x // x ∈ S} → _) ⟨x, hx0⟩ L
      have e2 := walkLast_map (x + ·) 0 l
      simp only [add_zero] at e2
      rw [← e1, hL]
      exact e2.trans (by rw [hl, add_zero])
    have hsub : ∀ z : {x // x ∈ S}, ∃ (a : Fin d → ℤ) (ha : x + a ∈ S), z = ⟨x + a, ha⟩ := fun z =>
      ⟨z.1 - x, by rw [add_sub_cancel]; exact z.2, Subtype.ext (by simp)⟩
    have hne : ∀ {a b : Fin d → ℤ} (ha : x + a ∈ S) (hb : x + b ∈ S), a ≠ b →
        (⟨x + a, ha⟩ : {x // x ∈ S}) ≠ ⟨x + b, hb⟩ := fun ha hb hab h =>
      hab (inj (congrArg Subtype.val h))
    have hne' : ∀ {a b : Fin d → ℤ} (ha : x + a ∈ S) (hb : x + b ∈ S),
        (⟨x + a, ha⟩ : {x // x ∈ S}) ≠ ⟨x + b, hb⟩ → a ≠ b := fun ha hb h e => h (by subst e; rfl)
    have hmem : ∀ {L : List {x // x ∈ S}} {l : List (Fin d → ℤ)}, L.map Subtype.val = l.map (x + ·) →
        ∀ y : {x // x ∈ S}, y ∈ L ↔ y.1 ∈ l.map (x + ·) := by
      intro L l hL y
      rw [← hL, List.mem_map_of_injective Subtype.val_injective]
    obtain ⟨p1, p2, p3, p4⟩ := D.perm₁
    obtain ⟨q1, q2, q3, q4⟩ := D.perm₂
    have main := singletIn_le_of_loops s ψ (x := ⟨x, hx0⟩) (i := ⟨x + v, hS v mv⟩)
      (j := ⟨x + v', hS v' mv'⟩) (k := ⟨x + D.r, hr⟩) (l₁ := L₁) (l₂ := L₂) (n := n)
      (by rw [← List.length_map (f := Subtype.val), hL₁, List.length_map]; exact D.len₁)
      (by rw [← List.length_map (f := Subtype.val), hL₂, List.length_map]; exact D.len₂)
      (hlast _ _ hL₁ D.last₁) (hlast _ _ hL₂ D.last₂)
      ⟨hp _ _ hL₁ _ _ _ _ p1, hp _ _ hL₁ _ _ _ _ p2, hp _ _ hL₁ _ _ _ _ p3, fun z z1 z2 z3 => by
        obtain ⟨a, ha, rfl⟩ := hsub z
        exact hp _ _ hL₁ _ _ _ _ (p4 a (hne' _ _ z1) (hne' _ _ z2) (hne' _ _ z3))⟩
      ⟨hp _ _ hL₂ _ _ _ _ q1, hp _ _ hL₂ _ _ _ _ q2, hp _ _ hL₂ _ _ _ _ q3, fun z z1 z2 z3 => by
        obtain ⟨a, ha, rfl⟩ := hsub z
        exact hp _ _ hL₂ _ _ _ _ (q4 a (hne' _ _ z1) (hne' _ _ z2) (hne' _ _ z3))⟩
      (hne _ _ D.pq) (hne _ _ D.pr) (hne _ _ D.qr)
      (fun h => D.rx (inj (by simpa using congrArg Subtype.val h)))
      ((hmem hL₁ _).mpr (List.mem_map.mpr ⟨_, D.mem, rfl⟩))
      (fun y hy => by
        rw [hmem hL₂] at hy
        rw [hmem hL₁]
        obtain ⟨z, hz, hz'⟩ := List.mem_map.mp hy
        exact List.mem_map.mpr ⟨z, D.sub z hz, hz'⟩)
    rw [pathCost_eq, pathCost_eq, hL₁, hL₂] at main
    simpa only [add_zero] using main
  refine (Finset.sum_le_sum each).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have t1 := (sum_pathSum_le (T := T) (X := X) s ψ D.walk₁ fun x hx y hy => hX x hx y (m1 y hy)).trans
    (mul_le_mul_of_nonneg_right hn1 hE)
  have t2 := (sum_pathSum_le (T := T) (X := X) s ψ D.walk₂ fun x hx y hy => hX x hx y (m2 y hy)).trans
    (mul_le_mul_of_nonneg_right hn2 hE)
  calc _ ≤ (n : ℝ) * (2 * (n * regE T s ψ) + n * regE T s ψ) := by gcongr
    _ = _ := by ring

end Region

end HubbardCoexistence.Phys.Droplet
