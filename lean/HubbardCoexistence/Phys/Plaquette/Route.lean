-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Plaquette.Walk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Routes on the torus

From the origin to a unit square that contains a given bond, entering the square at a corner off the
bond and meeting none of the other three corners before. The route first moves along an axis
transverse to the bond, then along the remaining axes.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Plaquette

open scoped BigOperators

/-! ### Walks in boxes of the integer lattice -/

/-- Nearest neighbours in `ℤ^d`. -/
def IntStep {d : ℕ} (p q : Fin d → ℤ) : Prop :=
  ∃ j, q = p + Pi.single j 1 ∨ p = q + Pi.single j 1

/-- A shortest walk from `z` to `a` stays in the box spanned by `z` and `a`. -/
lemma exists_box_walk {d : ℕ} (n : ℕ) : ∀ z a : Fin d → ℤ, ∑ j, (a j - z j).natAbs = n →
    ∃ l : List (Fin d → ℤ), IsWalk IntStep z l ∧ walkLast z l = a ∧ l.length = n ∧
      ∀ p ∈ l, ∀ j, min (z j) (a j) ≤ p j ∧ p j ≤ max (z j) (a j) := by
  induction n with
  | zero =>
    intro z a h
    refine ⟨[], trivial, ?_, rfl, by simp⟩
    funext j
    have := (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ j)
    simp only [walkLast]
    omega
  | succ n ih =>
    intro z a h
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ z j := by
      by_contra hne
      push Not at hne
      simp [hne] at h
    -- one step in the direction of `a`
    obtain ⟨e, he, hstep⟩ : ∃ e : ℤ, (e = 1 ∧ z j < a j ∨ e = -1 ∧ a j < z j) ∧
        IntStep z (z + Pi.single j e) := by
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · refine ⟨-1, Or.inr ⟨rfl, hlt⟩, j, Or.inr ?_⟩
        rw [add_assoc, ← Pi.single_add]; simp
      · exact ⟨1, Or.inl ⟨rfl, hgt⟩, j, Or.inl rfl⟩
    obtain ⟨z', hz'⟩ : ∃ z' : Fin d → ℤ, z' = z + Pi.single j e := ⟨_, rfl⟩
    have hzj : z' j = z j + e := by simp [hz']
    have hzo : ∀ t, t ≠ j → z' t = z t := fun t ht => by simp [hz', ht]
    rw [← hz'] at hstep
    have hsum : ∑ t, (a t - z' t).natAbs = n := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h ⊢
      have h1 : ∑ t ∈ Finset.univ.erase j, (a t - z' t).natAbs =
          ∑ t ∈ Finset.univ.erase j, (a t - z t).natAbs :=
        Finset.sum_congr rfl fun t ht => by rw [hzo t (Finset.ne_of_mem_erase ht)]
      rw [h1, hzj]
      omega
    obtain ⟨l, h1, h2, h3, h4⟩ := ih z' a hsum
    have hbox : ∀ t, min (z t) (a t) ≤ z' t ∧ z' t ≤ max (z t) (a t) := by
      intro t
      by_cases htj : t = j
      · subst htj; omega
      · rw [hzo t htj]; omega
    refine ⟨z' :: l, ⟨hstep, h1⟩, h2, by simp [h3], fun p hp t => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hbox t
    · have := h4 p hp t
      have := hbox t
      omega

/-! ### Reduction to the torus -/

variable {d L : ℕ}

/-- Reduction of an integer point modulo `L`. -/
def toTorus (p : Fin d → ℤ) : Site d L := fun j => (p j : ZMod L)

lemma toTorus_add_single (p : Fin d → ℤ) (j : Fin d) :
    (toTorus (p + Pi.single j 1) : Site d L) = toTorus p + Pi.single j 1 := by
  funext t
  by_cases h : t = j
  · subst h; simp [toTorus]
  · simp [toTorus, h]

lemma coord_eq_of_toTorus_eq {p q : Fin d → ℤ} (h : (toTorus p : Site d L) = toTorus q) {j : Fin d}
    (hlt : |p j - q j| < L) : p j = q j := by
  have h1 : ((p j : ℤ) : ZMod L) = (q j : ℤ) := congrFun h j
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rwa [abs_sub_comm])
  omega

lemma adj_of_intStep (hL : 2 ≤ L) {p q : Fin d → ℤ} (h : IntStep p q) :
    (torusGraph d L).Adj (toTorus p) (toTorus q) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨fun e => ?_, j, ?_⟩
  · have h1 : |p j - q j| = 1 := by
      rcases hj with rfl | rfl <;> simp
    have h2 := coord_eq_of_toTorus_eq e (j := j) (by rw [h1]; exact_mod_cast hL)
    rw [h2] at h1
    simp at h1
  · rcases hj with rfl | rfl
    · exact Or.inl (toTorus_add_single p j)
    · exact Or.inr (toTorus_add_single q j)

lemma adj_add_left {x v w : Site d L} (h : (torusGraph d L).Adj v w) :
    (torusGraph d L).Adj (x + v) (x + w) := by
  obtain ⟨h1, j, h2⟩ := h
  refine ⟨fun e => h1 (add_left_cancel e), j, ?_⟩
  rcases h2 with rfl | rfl
  · exact Or.inl (add_assoc ..).symm
  · exact Or.inr (add_assoc ..).symm

/-! ### The route to the square -/

/-- The route for a bond `{I, J}` along the axis `k`, `I` being the end closer to the origin. -/
lemma exists_route_int {b : ℕ} (hL : 20 * (b + 2) ≤ L) {I J : Fin d → ℤ} {k m : Fin d}
    (hmk : m ≠ k) (hI : ∀ t, |I t| ≤ b + 1) (hJ : ∀ t, |J t| ≤ b + 1)
    (hIJ : ∀ t, t ≠ k → J t = I t) (hstep : IntStep I J)
    (hk : (0 ≤ I k ∧ I k < J k) ∨ (I k ≤ 0 ∧ J k < I k)) (hI0 : (toTorus I : Site d L) ≠ 0) :
    ∃ (r : Site d L) (l : List (Site d L)),
      IsWalk (torusGraph d L).Adj 0 l ∧ l.length ≤ (d + 1) * (b + 1) ∧
      (torusGraph d L).Adj (walkLast 0 l) (toTorus I) ∧
      (torusGraph d L).Adj (toTorus J) r ∧ (torusGraph d L).Adj r (walkLast 0 l) ∧
      toTorus I ≠ r ∧ toTorus I ∉ 0 :: l ∧ toTorus J ∉ 0 :: l ∧ r ∉ 0 :: l := by
  classical
  have hL2 : 2 ≤ L := by omega
  have hLz : (20 * (b + 2) : ℤ) ≤ L := by exact_mod_cast hL
  have hI' : ∀ t, -(b + 1 : ℤ) ≤ I t ∧ I t ≤ b + 1 := fun t => abs_le.mp (hI t)
  have hJ' : ∀ t, -(b + 1 : ℤ) ≤ J t ∧ J t ≤ b + 1 := fun t => abs_le.mp (hJ t)
  -- the side of the square along the axis `m`
  obtain ⟨e, he⟩ : ∃ e : ℤ, (0 < I m ∧ e = -1) ∨ (I m ≤ 0 ∧ e = 1) := by
    rcases lt_or_ge 0 (I m) with h | h
    · exact ⟨-1, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨h, rfl⟩⟩
  have hside : ∀ p : Fin d → ℤ, IntStep p (p + Pi.single m e) := by
    intro p
    rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨m, Or.inr (by rw [add_assoc, ← Pi.single_add]; simp)⟩
    · exact ⟨m, Or.inl rfl⟩
  have hsymm : ∀ p q : Fin d → ℤ, IntStep p q → IntStep q p := fun p q ⟨j, hj⟩ => ⟨j, hj.symm⟩
  let A : Fin d → ℤ := I + Pi.single m e
  let R : Fin d → ℤ := J + Pi.single m e
  let M : Fin d → ℤ := Pi.single m (I m + e)
  have hAm : A m = I m + e := by simp [A]
  have hAo : ∀ t, t ≠ m → A t = I t := fun t ht => by simp [A, ht]
  have hRm : R m = I m + e := by simp [R, hIJ m hmk]
  have hRo : ∀ t, t ≠ m → R t = J t := fun t ht => by simp [R, ht]
  have hMm : M m = I m + e := by simp [M]
  have hMo : ∀ t, t ≠ m → M t = 0 := fun t ht => by simp [M, ht]
  obtain ⟨l₁, w1, e1, n1, b1⟩ := exists_box_walk _ 0 M rfl
  obtain ⟨l₂, w2, e2, n2, b2⟩ := exists_box_walk _ M A rfl
  have hwalk : IsWalk IntStep 0 (l₁ ++ l₂) := isWalk_append.mpr ⟨w1, by rw [e1]; exact w2⟩
  have hlast : walkLast 0 (l₁ ++ l₂) = A := by rw [walkLast_append, e1, e2]
  have h0 : (toTorus (0 : Fin d → ℤ) : Site d L) = 0 := by funext t; simp [toTorus]
  have hlen : (l₁ ++ l₂).length ≤ (d + 1) * (b + 1) := by
    rw [List.length_append, n1, n2]
    have s1 : ∑ j, (M j - (0 : Fin d → ℤ) j).natAbs ≤ b + 1 := by
      rw [Finset.sum_eq_single m]
      · have := hI' m
        simp only [hMm, Pi.zero_apply]
        omega
      · intro t _ ht; simp [hMo t ht]
      · simp
    have s2 : ∑ j, (A j - M j).natAbs ≤ d * (b + 1) := by
      have : ∀ j ∈ Finset.univ, (A j - M j).natAbs ≤ b + 1 := by
        intro t _
        by_cases ht : t = m
        · subst ht; rw [hAm, hMm]; simp
        · rw [hAo t ht, hMo t ht]
          have := hI' t
          omega
      simpa using Finset.sum_le_card_nsmul _ _ _ this
    calc _ ≤ (b + 1) + d * (b + 1) := add_le_add s1 s2
      _ = (d + 1) * (b + 1) := by ring
  -- all points of the route
  have hk_all : ∀ p ∈ (0 : Fin d → ℤ) :: (l₁ ++ l₂), min 0 (I k) ≤ p k ∧ p k ≤ max 0 (I k) := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · rcases List.mem_append.mp hp with hp | hp
      · have := b1 p hp k
        rw [hMo k hmk.symm] at this
        simp only [Pi.zero_apply] at this
        omega
      · have := b2 p hp k
        rw [hMo k hmk.symm, hAo k hmk.symm] at this
        exact this
  have hmem : ∀ q : Fin d → ℤ, (toTorus q : Site d L) ∈ (0 : Site d L) :: (l₁ ++ l₂).map toTorus →
      ∃ p ∈ (0 : Fin d → ℤ) :: (l₁ ++ l₂), (toTorus p : Site d L) = toTorus q := by
    intro q hq
    rw [← h0, ← List.map_cons, List.mem_map] at hq
    exact hq
  -- the far column is never met
  have hfar : ∀ q : Fin d → ℤ, q k = J k →
      (toTorus q : Site d L) ∉ (0 : Site d L) :: (l₁ ++ l₂).map toTorus := by
    intro q hq hin
    obtain ⟨p, hp, hpq⟩ := hmem q hin
    have h1 := hk_all p hp
    have h2 := hI' k
    have h3 := hJ' k
    have := coord_eq_of_toTorus_eq hpq (j := k) (by rw [hq, abs_lt]; omega)
    omega
  refine ⟨toTorus R, (l₁ ++ l₂).map toTorus, ?_, by simpa using hlen, ?_⟩
  · rw [← h0]; exact isWalk_map toTorus (fun _ _ h => adj_of_intStep hL2 h) hwalk
  have hlast' : walkLast 0 ((l₁ ++ l₂).map toTorus) = (toTorus A : Site d L) := by
    rw [← h0, walkLast_map, hlast]
  rw [hlast']
  refine ⟨adj_of_intStep hL2 (hsymm _ _ (hside I)), adj_of_intStep hL2 (hside J), ?_, ?_, ?_,
    hfar J rfl, hfar R (hRo k hmk.symm)⟩
  · -- the square closes
    refine adj_of_intStep hL2 ?_
    obtain ⟨j, hj⟩ := hstep
    refine ⟨j, ?_⟩
    rcases hj with hj | hj
    · right; simp only [A, R]; rw [hj]; abel
    · left; simp only [A, R]; rw [hj]; abel
  · intro h
    have h2 := hI' k
    have h3 := hJ' k
    have := coord_eq_of_toTorus_eq h (j := k) (by rw [hRo k hmk.symm, abs_lt]; omega)
    rw [hRo k hmk.symm] at this
    omega
  · intro hin
    obtain ⟨p, hp, hpq⟩ := hmem I hin
    have h2 := hI' m
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hI0 (hpq ▸ h0)
    · rcases List.mem_append.mp hp with hp | hp
      · have h1 := b1 p hp
        have h1m := h1 m
        rw [hMm] at h1m
        simp only [Pi.zero_apply] at h1m
        have := coord_eq_of_toTorus_eq hpq (j := m) (by rw [abs_lt]; omega)
        have hp0 : p = 0 := by
          funext t
          by_cases ht : t = m
          · subst ht; simp only [Pi.zero_apply]; omega
          · have := h1 t
            rw [hMo t ht] at this
            simp only [Pi.zero_apply] at this ⊢
            omega
        exact hI0 (by rw [← hpq, hp0, h0])
      · have h1 := b2 p hp m
        rw [hMm, hAm] at h1
        have := coord_eq_of_toTorus_eq hpq (j := m) (by rw [abs_lt]; omega)
        omega

/-- Points at integer distance at most `b` from the origin of the torus. -/
def Close (b : ℕ) (v : Site d L) : Prop := ∃ u : Fin d → ℤ, (∀ j, |u j| ≤ b) ∧ v = toTorus u

/-- The route for any bond near the origin that does not contain it. -/
lemma exists_route (hd : 2 ≤ d) {b : ℕ} (hL : 20 * (b + 2) ≤ L) {v w : Site d L}
    (hvw : (torusGraph d L).Adj v w) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hv : Close b v) (hw : Close b w) :
    ∃ (i j r : Site d L) (l : List (Site d L)), ((i = v ∧ j = w) ∨ (i = w ∧ j = v)) ∧
      IsWalk (torusGraph d L).Adj 0 l ∧ l.length ≤ (d + 1) * (b + 1) ∧
      (torusGraph d L).Adj (walkLast 0 l) i ∧ (torusGraph d L).Adj i j ∧
      (torusGraph d L).Adj j r ∧ (torusGraph d L).Adj r (walkLast 0 l) ∧
      i ≠ r ∧ i ∉ 0 :: l ∧ j ∉ 0 :: l ∧ r ∉ 0 :: l := by
  -- by symmetry the bond is `(v, v + e_k)`
  wlog hor : ∃ k, w = v + Pi.single k 1 generalizing v w with H
  · obtain ⟨k, hk⟩ := hvw.2
    have hk' : v = w + Pi.single k 1 := hk.resolve_left fun h => hor ⟨k, h⟩
    obtain ⟨i, j, r, l, h1, h2⟩ := H hvw.symm hw0 hv0 hw hv ⟨k, hk'⟩
    exact ⟨i, j, r, l, h1.symm, h2⟩
  obtain ⟨k, hk⟩ := hor
  obtain ⟨u, hu, rfl⟩ := hv
  rw [← toTorus_add_single] at hk
  subst hk
  obtain ⟨m, hmk⟩ : ∃ m : Fin d, m ≠ k := by
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
    exact exists_ne k
  have hu1 : ∀ t, |u t| ≤ (b : ℤ) + 1 := fun t => (hu t).trans (by omega)
  obtain ⟨u', hu'⟩ : ∃ u' : Fin d → ℤ, u' = u + Pi.single k 1 := ⟨_, rfl⟩
  have hoff : ∀ t, t ≠ k → u' t = u t := fun t ht => by simp [hu', ht]
  have hon : u' k = u k + 1 := by simp [hu']
  have hu2 : ∀ t, |u' t| ≤ (b : ℤ) + 1 := by
    intro t
    have := abs_le.mp (hu t)
    rw [abs_le]
    by_cases ht : t = k
    · subst ht; omega
    · rw [hoff t ht]; omega
  rw [← hu'] at hvw hw0 ⊢
  rcases le_or_gt 0 (u k) with hpos | hneg
  · obtain ⟨r, l, h1, h2, h3, h4⟩ := exists_route_int hL hmk hu1 hu2 hoff ⟨k, Or.inl hu'⟩
      (Or.inl ⟨hpos, by omega⟩) hv0
    exact ⟨_, _, r, l, Or.inl ⟨rfl, rfl⟩, h1, h2, h3, hvw, h4⟩
  · obtain ⟨r, l, h1, h2, h3, h4⟩ := exists_route_int hL hmk hu2 hu1
      (fun t ht => (hoff t ht).symm) ⟨k, Or.inr hu'⟩ (Or.inr ⟨by omega, by omega⟩) hw0
    exact ⟨_, _, r, l, Or.inr ⟨rfl, rfl⟩, h1, h2, h3, hvw.symm, h4⟩

end HubbardCoexistence.Phys.Plaquette
