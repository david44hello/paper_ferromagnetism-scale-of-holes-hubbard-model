-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Kinetic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib

/-!
# Routes of a walker in a box and their summed cost

A walker at `x` carries a dummy label; a step from `x` to `x'` exchanges the contents of the two
sites. `PermAct` records an isometric action of site permutations on the amplitudes. A route adjusts
the coordinates one axis after another. The summed squared cost of all routes in a box is bounded by
the nearest-neighbour cost (`hop_sum_le`).
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Exclusion

open scoped BigOperators

/-- An isometric action of the permutations of `V` on a normed group. -/
structure PermAct (V W : Type*) [NormedAddCommGroup W] where
  act : Equiv.Perm V → W → W
  act_one : ∀ φ, act 1 φ = φ
  act_mul : ∀ σ τ φ, act (σ * τ) φ = act σ (act τ φ)
  act_sub : ∀ σ φ χ, act σ (φ - χ) = act σ φ - act σ χ
  norm_act : ∀ σ φ, ‖act σ φ‖ = ‖φ‖

namespace PermAct

variable {V W : Type*} [NormedAddCommGroup W] (A : PermAct V W)

lemma act_zero (σ : Equiv.Perm V) : A.act σ 0 = 0 := by
  have := A.act_sub σ 0 0
  simpa using this

lemma act_neg (σ : Equiv.Perm V) (φ : W) : A.act σ (-φ) = -A.act σ φ := by
  have := A.act_sub σ 0 φ
  simpa [A.act_zero] using this

lemma act_inv_act (σ : Equiv.Perm V) (φ : W) : A.act σ⁻¹ (A.act σ φ) = φ := by
  rw [← A.act_mul, inv_mul_cancel, A.act_one]

lemma norm_act_sub (σ : Equiv.Perm V) (φ χ : W) : ‖A.act σ φ - A.act σ χ‖ = ‖φ - χ‖ := by
  rw [← A.act_sub, A.norm_act]

lemma norm_inv_sub (σ : Equiv.Perm V) (φ χ : W) : ‖A.act σ⁻¹ φ - χ‖ = ‖A.act σ χ - φ‖ := by
  rw [← A.norm_act_sub σ, ← A.act_mul, mul_inv_cancel, A.act_one, norm_sub_rev]

/-- Telescoping along two consecutive pieces of a route. -/
lemma tele (σ τ : Equiv.Perm V) (φ φ' φ'' : W) :
    ‖A.act (σ * τ) φ'' - φ‖ ≤ ‖A.act σ φ' - φ‖ + ‖A.act τ φ'' - φ'‖ := by
  rw [A.act_mul, ← A.norm_act_sub σ (A.act τ φ'') φ', add_comm]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end PermAct

/-- Discrete telescoping with Cauchy--Schwarz on an interval. -/
lemma norm_sub_sq_le_steps {W : Type*} [NormedAddCommGroup W] (φ : ℕ → W) {l s t : ℕ}
    (hs : s < l) (ht : t < l) :
    ‖φ t - φ s‖ ^ 2 ≤
      l * ∑ n ∈ Finset.range l, if n + 1 < l then ‖φ (n + 1) - φ n‖ ^ 2 else 0 := by
  wlog hst : s ≤ t generalizing s t
  · rw [norm_sub_rev]
    exact this ht hs (le_of_not_ge hst)
  rw [← Finset.sum_filter]
  have h1 : φ t - φ s = ∑ n ∈ Finset.Ico s t, (φ (n + 1) - φ n) := (Finset.sum_Ico_sub φ hst).symm
  have hsub : Finset.Ico s t ⊆ (Finset.range l).filter fun n => n + 1 < l := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  have hcard : ((Finset.Ico s t).card : ℝ) ≤ l := by
    rw [Nat.card_Ico]
    exact_mod_cast (Nat.sub_le t s).trans ht.le
  calc ‖φ t - φ s‖ ^ 2 ≤ (∑ n ∈ Finset.Ico s t, ‖φ (n + 1) - φ n‖) ^ 2 := by
        rw [h1]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (Finset.Ico s t).card * ∑ n ∈ Finset.Ico s t, ‖φ (n + 1) - φ n‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ l * ∑ n ∈ (Finset.range l).filter (fun n => n + 1 < l), ‖φ (n + 1) - φ n‖ ^ 2 := by
        refine mul_le_mul hcard (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ?_) ?_ ?_
        · positivity
        · exact Finset.sum_nonneg fun _ _ => by positivity
        · positivity

section Route

variable {V : Type*} [DecidableEq V] {d : ℕ} (pt : (Fin d → ℕ) → V)

/-- Content permutation of a straight walk along axis `j` from coordinate `0` to coordinate `n`. -/
def lineQ (x : Fin d → ℕ) (j : Fin d) : ℕ → Equiv.Perm V
  | 0 => 1
  | n + 1 => lineQ x j n *
      Equiv.swap (pt (Function.update x j n)) (pt (Function.update x j (n + 1)))

/-- Content permutation of a straight walk along axis `j` from coordinate `s` to coordinate `t`. -/
def lineP (x : Fin d → ℕ) (j : Fin d) (s t : ℕ) : Equiv.Perm V :=
  (lineQ pt x j s)⁻¹ * lineQ pt x j t

/-- Content permutation of the walk from `x` that adjusts the listed coordinates to those of `o`. -/
def route : List (Fin d) → (Fin d → ℕ) → (Fin d → ℕ) → Equiv.Perm V
  | [], _, _ => 1
  | j :: js, x, o => lineP pt x j (x j) (o j) * route js (Function.update x j (o j)) o

/-- End point of `route js x o`. -/
def dest (js : List (Fin d)) (x o : Fin d → ℕ) : Fin d → ℕ := fun i => if i ∈ js then o i else x i

lemma dest_nil (x o : Fin d → ℕ) : dest [] x o = x := by
  funext i; simp [dest]

lemma dest_cons (j : Fin d) (js : List (Fin d)) (x o : Fin d → ℕ) :
    dest (j :: js) x o = dest js (Function.update x j (o j)) o := by
  funext i
  unfold dest
  by_cases h1 : i ∈ js
  · simp [h1]
  · by_cases h2 : i = j
    · subst h2; simp [h1]
    · simp [h1, h2]

lemma lineQ_end (x : Fin d → ℕ) (j : Fin d) (n : ℕ) :
    lineQ pt x j n (pt (Function.update x j n)) = pt (Function.update x j 0) := by
  induction n with
  | zero => simp [lineQ]
  | succ n ih => simp [lineQ, Equiv.Perm.mul_apply, ih]

lemma lineP_end (x : Fin d → ℕ) (j : Fin d) (s t : ℕ) :
    lineP pt x j s t (pt (Function.update x j t)) = pt (Function.update x j s) := by
  rw [lineP, Equiv.Perm.mul_apply, lineQ_end, Equiv.Perm.inv_eq_iff_eq, lineQ_end]

lemma route_end (js : List (Fin d)) (x o : Fin d → ℕ) :
    route pt js x o (pt (dest js x o)) = pt x := by
  induction js generalizing x with
  | nil => simp [route, dest_nil]
  | cons j js ih =>
    rw [route, dest_cons, Equiv.Perm.mul_apply, ih, lineP_end, Function.update_eq_self]

/-- The permutation fixes everything outside `S`. -/
def FixesOff (S : Set V) (σ : Equiv.Perm V) : Prop := ∀ p, p ∉ S → σ p = p

omit [DecidableEq V] in
lemma FixesOff.mul {S : Set V} {σ τ : Equiv.Perm V} (h1 : FixesOff S σ) (h2 : FixesOff S τ) :
    FixesOff S (σ * τ) := fun p hp => by rw [Equiv.Perm.mul_apply, h2 p hp, h1 p hp]

omit [DecidableEq V] in
lemma FixesOff.inv {S : Set V} {σ : Equiv.Perm V} (h1 : FixesOff S σ) : FixesOff S σ⁻¹ :=
  fun p hp => by rw [Equiv.Perm.inv_eq_iff_eq, h1 _ hp]

lemma fixesOff_swap {S : Set V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    FixesOff S (Equiv.swap x y) := fun _ hp =>
  Equiv.swap_apply_of_ne_of_ne (fun h => hp (h ▸ hx)) (fun h => hp (h ▸ hy))

lemma fixesOff_lineP_of_le {S : Set V} (x : Fin d → ℕ) (j : Fin d) {s t : ℕ} (hst : s ≤ t)
    (h : ∀ n, s ≤ n → n ≤ t → pt (Function.update x j n) ∈ S) : FixesOff S (lineP pt x j s t) := by
  induction t, hst using Nat.le_induction with
  | base => intro _ _; simp [lineP]
  | succ t hst ih =>
    have h1 : lineP pt x j s (t + 1) = lineP pt x j s t *
        Equiv.swap (pt (Function.update x j t)) (pt (Function.update x j (t + 1))) := by
      simp only [lineP, lineQ, mul_assoc]
    rw [h1]
    exact (ih fun n h2 h3 => h n h2 (h3.trans (Nat.le_succ t))).mul
      (fixesOff_swap (h t hst (Nat.le_succ t)) (h (t + 1) (hst.trans (Nat.le_succ t)) le_rfl))

lemma fixesOff_lineP {S : Set V} (x : Fin d → ℕ) (j : Fin d) (s t : ℕ)
    (h : ∀ n ∈ Set.uIcc s t, pt (Function.update x j n) ∈ S) : FixesOff S (lineP pt x j s t) := by
  rcases le_total s t with hst | hst
  · exact fixesOff_lineP_of_le pt x j hst fun n h1 h2 => h n (Set.mem_uIcc.mpr (Or.inl ⟨h1, h2⟩))
  · have h1 : lineP pt x j s t = (lineP pt x j t s)⁻¹ := by simp [lineP]
    rw [h1]
    exact (fixesOff_lineP_of_le pt x j hst fun n h1 h2 =>
      h n (Set.mem_uIcc.mpr (Or.inr ⟨h1, h2⟩))).inv

/-- A route only touches points whose coordinates lie between those of its ends. -/
lemma fixesOff_route {S : Set V} (js : List (Fin d)) (x o : Fin d → ℕ)
    (h : ∀ p : Fin d → ℕ, (∀ i, p i ∈ Set.uIcc (x i) (o i)) → (∀ i, i ∉ js → p i = x i) → pt p ∈ S) :
    FixesOff S (route pt js x o) := by
  induction js generalizing x with
  | nil => intro _ _; simp [route]
  | cons j js ih =>
    refine (fixesOff_lineP pt x j _ _ fun n hn => h _ (fun i => ?_) fun i hi => ?_).mul
      (ih _ fun p h1 h2 => h p (fun i => ?_) fun i hi => ?_)
    · by_cases hij : i = j
      · subst hij; simpa using hn
      · simp [hij]
    · rw [Function.update_of_ne (fun e => hi (by simp [e]))]
    · by_cases hij : i = j
      · subst hij
        have := h1 i
        simp only [Function.update_self, Set.uIcc_self, Set.mem_singleton_iff] at this
        rw [this]; exact Set.right_mem_uIcc
      · have := h1 i
        rwa [Function.update_of_ne hij] at this
    · rw [List.mem_cons, not_or] at hi
      rw [h2 i hi.2, Function.update_of_ne hi.1]

lemma route_append (js ks : List (Fin d)) (x o : Fin d → ℕ) :
    route pt (js ++ ks) x o = route pt js x o * route pt ks (dest js x o) o := by
  induction js generalizing x with
  | nil => simp [route, dest_nil]
  | cons j js ih => rw [List.cons_append, route, route, ih, dest_cons, mul_assoc]

/-- A route only depends on the target coordinates it adjusts. -/
lemma route_congr (js : List (Fin d)) (x o o' : Fin d → ℕ) (h : ∀ i ∈ js, o i = o' i) :
    route pt js x o = route pt js x o' := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    rw [route, route, h j List.mem_cons_self, ih _ fun i hi => h i (List.mem_cons_of_mem _ hi)]

lemma dest_congr (js : List (Fin d)) (x o o' : Fin d → ℕ) (h : ∀ i ∈ js, o i = o' i) :
    dest js x o = dest js x o' := by
  funext i
  unfold dest
  by_cases hi : i ∈ js
  · simp [hi, h i hi]
  · simp [hi]

end Route

section Sums

variable {d : ℕ} {ℓ : Fin d → ℕ}

lemma mem_boxIdx {x : Fin d → ℕ} : x ∈ boxIdx ℓ ↔ ∀ i, x i < ℓ i := by
  simp [boxIdx, Fintype.mem_piFinset]

lemma update_mem_boxIdx {x : Fin d → ℕ} (hx : x ∈ boxIdx ℓ) {j : Fin d} {n : ℕ} (hn : n < ℓ j) :
    Function.update x j n ∈ boxIdx ℓ := by
  rw [mem_boxIdx] at hx ⊢
  intro i
  by_cases hij : i = j
  · subst hij; simpa using hn
  · simpa [hij] using hx i

/-- Exchanging one coordinate between two points of a box. -/
lemma sum_exchange (j : Fin d) (G : (Fin d → ℕ) → (Fin d → ℕ) → ℝ) :
    ∑ x ∈ boxIdx ℓ, ∑ o ∈ boxIdx ℓ, G (Function.update x j (o j)) (Function.update o j (x j)) =
      ∑ x ∈ boxIdx ℓ, ∑ o ∈ boxIdx ℓ, G x o := by
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (Function.update p.1 j (p.2 j), Function.update p.2 j (p.1 j)))
    (fun p => (Function.update p.1 j (p.2 j), Function.update p.2 j (p.1 j))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, o⟩ h
    rw [Finset.mem_product] at h ⊢
    exact ⟨update_mem_boxIdx h.1 (mem_boxIdx.mp h.2 j), update_mem_boxIdx h.2 (mem_boxIdx.mp h.1 j)⟩
  · rintro ⟨x, o⟩ h
    rw [Finset.mem_product] at h ⊢
    exact ⟨update_mem_boxIdx h.1 (mem_boxIdx.mp h.2 j), update_mem_boxIdx h.2 (mem_boxIdx.mp h.1 j)⟩
  · rintro ⟨x, o⟩ _; simp
  · rintro ⟨x, o⟩ _; simp
  · rintro ⟨x, o⟩ _; rfl

/-- Resampling one coordinate of a point of a box. -/
lemma sum_resample (j : Fin d) (h : (Fin d → ℕ) → ℝ) :
    ∑ x ∈ boxIdx ℓ, ∑ n ∈ Finset.range (ℓ j), h (Function.update x j n) =
      ℓ j * ∑ x ∈ boxIdx ℓ, h x := by
  have h1 : (ℓ j : ℝ) * ∑ x ∈ boxIdx ℓ, h x =
      ∑ x ∈ boxIdx ℓ, ∑ _n ∈ Finset.range (ℓ j), h x := by
    simp [Finset.mul_sum]
  rw [h1, ← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (Function.update p.1 j p.2, p.1 j))
    (fun p => (Function.update p.1 j p.2, p.1 j)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, n⟩ h
    rw [Finset.mem_product, Finset.mem_range] at h ⊢
    exact ⟨update_mem_boxIdx h.1 h.2, mem_boxIdx.mp h.1 j⟩
  · rintro ⟨x, n⟩ h
    rw [Finset.mem_product, Finset.mem_range] at h ⊢
    exact ⟨update_mem_boxIdx h.1 h.2, mem_boxIdx.mp h.1 j⟩
  · rintro ⟨x, n⟩ _; simp
  · rintro ⟨x, n⟩ _; simp
  · rintro ⟨x, n⟩ _; rfl

end Sums

section Hops

variable {V : Type*} [DecidableEq V] {d : ℕ} (pt : (Fin d → ℕ) → V) (ℓ : Fin d → ℕ)
variable {W : Type*} [NormedAddCommGroup W] (A : PermAct V W) (u : V → W)

/-- Squared covariant difference across one step along axis `j`, zero if the step leaves the box. -/
def stepE (j : Fin d) (x : Fin d → ℕ) : ℝ :=
  if x j + 1 < ℓ j then
    ‖A.act (Equiv.swap (pt x) (pt (Function.update x j (x j + 1))))
        (u (pt (Function.update x j (x j + 1)))) - u (pt x)‖ ^ 2
  else 0

/-- All nearest-neighbour costs in the box. -/
def stepSum : ℝ := ∑ j, ∑ x ∈ boxIdx ℓ, stepE pt ℓ A u j x

/-- Covariant difference along a route. -/
def hop (js : List (Fin d)) (x o : Fin d → ℕ) : ℝ :=
  ‖A.act (route pt js x o) (u (pt (dest js x o))) - u (pt x)‖

lemma stepE_nonneg (j : Fin d) (x : Fin d → ℕ) : 0 ≤ stepE pt ℓ A u j x := by
  unfold stepE; split_ifs <;> positivity

lemma stepSum_nonneg : 0 ≤ stepSum pt ℓ A u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => stepE_nonneg _ _ _ _ _ _

lemma line_sq_le (j : Fin d) (x : Fin d → ℕ) {t : ℕ} (hx : x j < ℓ j) (ht : t < ℓ j) :
    ‖A.act (lineP pt x j (x j) t) (u (pt (Function.update x j t))) - u (pt x)‖ ^ 2 ≤
      ℓ j * ∑ n ∈ Finset.range (ℓ j), stepE pt ℓ A u j (Function.update x j n) := by
  have h := norm_sub_sq_le_steps
    (fun n => A.act (lineQ pt x j n) (u (pt (Function.update x j n)))) hx ht
  have h1 : ‖A.act (lineP pt x j (x j) t) (u (pt (Function.update x j t))) - u (pt x)‖ =
      ‖A.act (lineQ pt x j t) (u (pt (Function.update x j t))) -
        A.act (lineQ pt x j (x j)) (u (pt (Function.update x j (x j))))‖ := by
    rw [lineP, A.act_mul, A.norm_inv_sub, norm_sub_rev, Function.update_eq_self]
  rw [h1]
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold stepE
  simp only [Function.update_self, Function.update_idem]
  split_ifs
  · rw [lineQ, A.act_mul, A.norm_act_sub]
  · rfl

lemma line_sum_le (j : Fin d) :
    ∑ x ∈ boxIdx ℓ, ∑ o ∈ boxIdx ℓ,
        ‖A.act (lineP pt x j (x j) (o j)) (u (pt (Function.update x j (o j)))) - u (pt x)‖ ^ 2 ≤
      (boxIdx ℓ).card * (ℓ j : ℝ) ^ 2 * ∑ x ∈ boxIdx ℓ, stepE pt ℓ A u j x := by
  calc _ ≤ ∑ x ∈ boxIdx ℓ, ∑ _o ∈ boxIdx ℓ,
        ℓ j * ∑ n ∈ Finset.range (ℓ j), stepE pt ℓ A u j (Function.update x j n) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun o ho =>
          line_sq_le pt ℓ A u j x (mem_boxIdx.mp hx j) (mem_boxIdx.mp ho j)
    _ = (boxIdx ℓ).card * (ℓ j : ℝ) * ∑ x ∈ boxIdx ℓ, ∑ n ∈ Finset.range (ℓ j),
        stepE pt ℓ A u j (Function.update x j n) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [sum_resample]; ring

/-- Summed squared cost of all routes through a box. -/
theorem hop_sum_le {m : ℕ} (hm : ∀ j, ℓ j ≤ m) (js : List (Fin d)) (hjs : js.Nodup) :
    ∑ x ∈ boxIdx ℓ, ∑ o ∈ boxIdx ℓ, hop pt A u js x o ^ 2 ≤
      4 ^ js.length * ((boxIdx ℓ).card * (m : ℝ) ^ 2 * stepSum pt ℓ A u) := by
  have hS := stepSum_nonneg pt ℓ A u
  induction js with
  | nil =>
    have : ∀ x o, hop pt A u [] x o = 0 := fun x o => by simp [hop, route, dest_nil, A.act_one]
    simp only [this]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity
  | cons j js ih =>
    rw [List.nodup_cons] at hjs
    set M : ℝ := (boxIdx ℓ).card * (m : ℝ) ^ 2 * stepSum pt ℓ A u with hM
    have hM0 : 0 ≤ M := by positivity
    have h1 : ∀ x o : Fin d → ℕ, hop pt A u (j :: js) x o ^ 2 ≤
        2 * ‖A.act (lineP pt x j (x j) (o j)) (u (pt (Function.update x j (o j)))) - u (pt x)‖ ^ 2 +
        2 * hop pt A u js (Function.update x j (o j)) (Function.update o j (x j)) ^ 2 := by
      intro x o
      have hc : ∀ i ∈ js, o i = Function.update o j (x j) i := fun i hi => by
        rw [Function.update_of_ne]; rintro rfl; exact hjs.1 hi
      have h2 := A.tele (lineP pt x j (x j) (o j)) (route pt js (Function.update x j (o j)) o)
        (u (pt x)) (u (pt (Function.update x j (o j)))) (u (pt (dest (j :: js) x o)))
      have h3 : hop pt A u (j :: js) x o ≤
          ‖A.act (lineP pt x j (x j) (o j)) (u (pt (Function.update x j (o j)))) - u (pt x)‖ +
          hop pt A u js (Function.update x j (o j)) (Function.update o j (x j)) := by
        unfold hop
        rw [← route_congr pt js _ o _ hc, ← dest_congr js _ o _ hc, ← dest_cons]
        exact h2
      have h4 : 0 ≤ hop pt A u (j :: js) x o := norm_nonneg _
      set aa := ‖A.act (lineP pt x j (x j) (o j)) (u (pt (Function.update x j (o j)))) - u (pt x)‖
      set bb := hop pt A u js (Function.update x j (o j)) (Function.update o j (x j))
      nlinarith [sq_nonneg (aa - bb), pow_le_pow_left₀ h4 h3 2]
    have h5 : (boxIdx ℓ).card * (ℓ j : ℝ) ^ 2 * ∑ x ∈ boxIdx ℓ, stepE pt ℓ A u j x ≤ M := by
      have h6 : ∑ x ∈ boxIdx ℓ, stepE pt ℓ A u j x ≤ stepSum pt ℓ A u :=
        Finset.single_le_sum (f := fun j => ∑ x ∈ boxIdx ℓ, stepE pt ℓ A u j x)
          (fun _ _ => Finset.sum_nonneg fun _ _ => stepE_nonneg _ _ _ _ _ _) (Finset.mem_univ j)
      have h7 : (ℓ j : ℝ) ≤ m := by exact_mod_cast hm j
      have h8 : 0 ≤ ∑ x ∈ boxIdx ℓ, stepE pt ℓ A u j x :=
        Finset.sum_nonneg fun _ _ => stepE_nonneg _ _ _ _ _ _
      rw [hM]
      gcongr
    calc _ ≤ ∑ x ∈ boxIdx ℓ, ∑ o ∈ boxIdx ℓ,
          (2 * ‖A.act (lineP pt x j (x j) (o j)) (u (pt (Function.update x j (o j)))) -
              u (pt x)‖ ^ 2 +
            2 * hop pt A u js (Function.update x j (o j)) (Function.update o j (x j)) ^ 2) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun o _ => h1 x o
      _ = 2 * ∑ x ∈ boxIdx ℓ, ∑ o ∈ boxIdx ℓ,
            ‖A.act (lineP pt x j (x j) (o j)) (u (pt (Function.update x j (o j)))) -
              u (pt x)‖ ^ 2 +
          2 * ∑ x ∈ boxIdx ℓ, ∑ o ∈ boxIdx ℓ, hop pt A u js x o ^ 2 := by
          rw [← sum_exchange j fun x o => hop pt A u js x o ^ 2]
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * M + 2 * (4 ^ js.length * M) := by
          gcongr
          · exact (line_sum_le pt ℓ A u j).trans h5
          · exact ih hjs.2
      _ ≤ 4 ^ (j :: js).length * M := by
          have h9 : (1 : ℝ) ≤ 4 ^ js.length := one_le_pow₀ (by norm_num)
          rw [List.length_cons, pow_succ]
          nlinarith [mul_le_mul_of_nonneg_right h9 hM0]

end Hops

end HubbardCoexistence.Phys.Exclusion
