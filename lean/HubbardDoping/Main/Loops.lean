-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Main.Bridge
public import HubbardCoexistence.Phys.Plaquette

/-! # Singlets near a hole cost kinetic energy (Lemma 2.1)

The hole walks to one of the two spins, drags it to the other one, goes once around a unit square that contains both, and
walks the whole way back. This closed walk permutes three spins cyclically, among them the two given ones. The walk is
constructed in `ℤ^d` and then projected to the torus. -/

@[expose] public section

noncomputable section

namespace HubbardDoping

open HubbardCoexistence HubbardCoexistence.Phys HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

namespace Loops

open HubbardCoexistence.Phys.Plaquette

/-! ### The permutation of a closed walk -/

section Perm

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

omit [DecidableEq V] in
lemma perm_inv_apply (g : Equiv.Perm V) (z : V) : g⁻¹ (g z) = z := g.symm_apply_apply z

omit [DecidableEq V] in
lemma perm_apply_inv (g : Equiv.Perm V) (z : V) : g (g⁻¹ z) = z := g.apply_symm_apply z

lemma walkPerm_walkLast (x : V) (l : List V) : walkPerm x l (walkLast x l) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => rw [walkPerm, walkLast, Equiv.Perm.mul_apply, ih, Equiv.swap_apply_right]

lemma walkPerm_cons_inv_apply (x y z : V) (l : List V) :
    (walkPerm x (y :: l))⁻¹ z = (walkPerm y l)⁻¹ (Equiv.swap x y z) := by
  simp [walkPerm, mul_inv_rev]

/-- The closed walk along `l`, around the square and back is a conjugate of the cyclic permutation of the square. -/
lemma walkPerm_loop_conj {x p q r : V} {l : List V} (hp : walkLast x l ≠ p) (hq : walkLast x l ≠ q)
    (hr : walkLast x l ≠ r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    walkPerm x (loop x l p q r) (walkPerm x l p) = walkPerm x l q ∧
      walkPerm x (loop x l p q r) (walkPerm x l q) = walkPerm x l r ∧
      walkPerm x (loop x l p q r) (walkPerm x l r) = walkPerm x l p ∧
      ∀ z, z ≠ walkPerm x l p → z ≠ walkPerm x l q → z ≠ walkPerm x l r →
        walkPerm x (loop x l p q r) z = z := by
  obtain ⟨h1, h2, h3, h4⟩ := walkPerm_square hp hq hr hpq hpr hqr
  have key : ∀ z, walkPerm x (loop x l p q r) z =
      walkPerm x l (walkPerm (walkLast x l) [p, q, r, walkLast x l] ((walkPerm x l)⁻¹ z)) := by
    intro z
    rw [loop, walkPerm_append, walkPerm_append]
    have : walkLast (walkLast x l) [p, q, r, walkLast x l] = walkLast x l := rfl
    rw [this, walkPerm_walkBack]
    rfl
  refine ⟨?_, ?_, ?_, fun z z1 z2 z3 => ?_⟩
  · rw [key, perm_inv_apply, h1]
  · rw [key, perm_inv_apply, h2]
  · rw [key, perm_inv_apply, h3]
  · have hne : ∀ {t}, z ≠ walkPerm x l t → (walkPerm x l)⁻¹ z ≠ t := fun h e =>
      h (by rw [← e, perm_apply_inv])
    rw [key, h4 _ (hne z1) (hne z2) (hne z3), perm_apply_inv]

lemma walkPerm_mem {x z : V} {l : List V} (h : z ∈ x :: l) : walkPerm x l z ∈ x :: l := by
  by_contra hn
  have h1 := walkPerm_apply_of_notMem hn
  exact hn (((walkPerm x l).injective h1).symm ▸ h)

/-- The third site of the cycle lies on the closed walk. -/
lemma walkPerm_mem_loop {x p q r : V} {l : List V} (hr : walkLast x l ≠ r) :
    walkPerm x l r ≠ x ∧ walkPerm x l r ∈ loop x l p q r := by
  have h0 : walkPerm x l r ≠ x := fun h =>
    hr ((walkPerm x l).injective ((walkPerm_walkLast x l).trans h.symm))
  refine ⟨h0, ?_⟩
  by_cases h : r ∈ x :: l
  · rcases List.mem_cons.mp (walkPerm_mem h) with h1 | h1
    · exact absurd h1 h0
    · exact List.mem_append_left _ h1
  · rw [walkPerm_apply_of_notMem h]
    simp [loop]

lemma walkPerm_map_inj {f : V → W} (hf : Function.Injective f) (x z : V) (l : List V) :
    walkPerm (f x) (l.map f) (f z) = f (walkPerm x l z) := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons, walkPerm, walkPerm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hf.map_swap]

lemma walkPerm_inv_map_injOn {f : V → W} {S : Set V} (hf : Set.InjOn f S) {x : V} {l : List V}
    (hl : ∀ p ∈ x :: l, p ∈ S) {z : V} (hz : z ∈ S) :
    (walkPerm (f x) (l.map f))⁻¹ (f z) = f ((walkPerm x l)⁻¹ z) := by
  induction l generalizing x z with
  | nil => simp [walkPerm]
  | cons y l ih =>
    have hx : x ∈ S := hl x (by simp)
    have hy : y ∈ S := hl y (by simp)
    have e : Equiv.swap (f x) (f y) (f z) = f (Equiv.swap x y z) := by
      by_cases h1 : z = x
      · subst h1; simp
      by_cases h2 : z = y
      · subst h2; simp
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
        (fun h => h1 (hf hz hx h)) (fun h => h2 (hf hz hy h))]
    have hz' : Equiv.swap x y z ∈ S := by
      by_cases h1 : z = x
      · subst h1; simpa using hy
      by_cases h2 : z = y
      · subst h2; simpa using hx
      rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [List.map_cons, walkPerm_cons_inv_apply, walkPerm_cons_inv_apply, e]
    exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) hz'

end Perm

/-! ### The estimate for one route -/

section Route

variable {d L : ℕ} [NeZero L] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A route `l` from the origin to a corner of the unit square with the other corners `p, q, r`, such that the contents of
`v` and `w` are at `p` and `q` when the hole has arrived. -/
theorem sum_singletIn_route_le (s : SignRule (Site d L)) (ψ : TJConf (Site d L) → H) {l : List (Site d L)}
    {p q r v w : Site d L} {n : ℕ} (w1 : IsWalk (torusGraph d L).Adj 0 l)
    (a1 : (torusGraph d L).Adj (walkLast 0 l) p) (a2 : (torusGraph d L).Adj p q) (a3 : (torusGraph d L).Adj q r)
    (a4 : (torusGraph d L).Adj r (walkLast 0 l)) (hq : walkLast 0 l ≠ q) (hpr : p ≠ r)
    (hv : walkPerm 0 l p = v) (hw : walkPerm 0 l q = w) (hn : 2 * l.length + 4 ≤ n) :
    ∑ x : Site d L, singletIn (x + v) (x + w) (fun η => η x = none) ψ ≤
      3 * (n : ℝ) ^ 2 * kin s (torusGraph d L) ψ := by
  have hk := kin_nonneg s ψ
  have hsym : ∀ p q, (torusGraph d L).Adj p q → (torusGraph d L).Adj q p := fun _ _ h => h.symm
  have hW1 := isWalk_loop hsym w1 a1 a2 a3 a4
  have hW2 := isWalk_loop hsym w1 a4.symm a3.symm a2.symm a1.symm
  have hN1 : (loop 0 l p q r).length ≤ n := by rw [length_loop]; omega
  have hN2 : (loop 0 l r q p).length ≤ n := by rw [length_loop]; omega
  have hN1' : ((loop 0 l p q r).length : ℝ) ≤ n := by exact_mod_cast hN1
  have hN2' : ((loop 0 l r q p).length : ℝ) ≤ n := by exact_mod_cast hN2
  have each : ∀ x : Site d L, singletIn (x + v) (x + w) (fun η => η x = none) ψ ≤
      n * (2 * pathCost s ψ (x + 0) ((loop 0 l p q r).map (x + ·)) +
        pathCost s ψ (x + 0) ((loop 0 l r q p).map (x + ·))) := by
    intro x
    have inj : Function.Injective (x + · : Site d L → Site d L) := add_right_injective x
    have e1 := loop_map (x + ·) 0 l p q r
    have e2 := loop_map (x + ·) 0 l r q p
    have el : walkLast (x + 0) (l.map (x + ·)) = x + walkLast 0 l := walkLast_map (x + ·) 0 l
    have eg : ∀ z, walkPerm (x + 0) (l.map (x + ·)) (x + z) = x + walkPerm 0 l z := fun z =>
      walkPerm_map_inj inj 0 z l
    have h1 : walkLast (x + 0) (l.map (x + ·)) ≠ x + p := by rw [el]; exact inj.ne a1.1
    have h2 : walkLast (x + 0) (l.map (x + ·)) ≠ x + q := by rw [el]; exact inj.ne hq
    have h3 : walkLast (x + 0) (l.map (x + ·)) ≠ x + r := by rw [el]; exact inj.ne a4.1.symm
    have c1 := walkPerm_loop_conj h1 h2 h3 (inj.ne a2.1) (inj.ne hpr) (inj.ne a3.1)
    have c2 := walkPerm_loop_conj h3 h2 h1 (inj.ne a3.1.symm) (inj.ne hpr.symm) (inj.ne a2.1.symm)
    obtain ⟨k0, k1⟩ := walkPerm_mem_loop (p := x + p) (q := x + q) h3
    have ginj := (walkPerm (0 : Site d L) l).injective
    rw [eg, eg, eg] at c1 c2
    rw [eg] at k0 k1
    rw [← hv, ← hw]
    have main := singletIn_le_of_loops s ψ (x := x + 0) (i := x + walkPerm 0 l p) (j := x + walkPerm 0 l q)
      (k := x + walkPerm 0 l r)
      (l₁ := loop (x + 0) (l.map (x + ·)) (x + p) (x + q) (x + r))
      (l₂ := loop (x + 0) (l.map (x + ·)) (x + r) (x + q) (x + p)) (n := n)
      (by rw [e1, List.length_map]; exact hN1) (by rw [e2, List.length_map]; exact hN2)
      (walkLast_loop ..) (walkLast_loop ..) c1 c2
      (inj.ne (ginj.ne a2.1)) (inj.ne (ginj.ne hpr)) (inj.ne (ginj.ne a3.1)) k0 k1
      (fun y hy => mem_loop_symm hy)
    rw [e1, e2] at main
    simpa only [add_zero] using main
  refine (Finset.sum_le_sum fun x _ => each x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have t1 := (sum_pathCost_translate_le s ψ hW1).trans (mul_le_mul_of_nonneg_right hN1' hk)
  have t2 := (sum_pathCost_translate_le s ψ hW2).trans (mul_le_mul_of_nonneg_right hN2' hk)
  calc _ ≤ (n : ℝ) * (2 * (n * kin s (torusGraph d L) ψ) + n * kin s (torusGraph d L) ψ) := by gcongr
    _ = _ := by ring

end Route

/-! ### Moves of the hole and of two marked spins in the integer lattice -/

section Lattice

variable {d : ℕ}

lemma intStep_symm {p q : Fin d → ℤ} (h : IntStep p q) : IntStep q p := h.imp fun _ hj => hj.symm

lemma intStep_add (p : Fin d → ℤ) (j : Fin d) {a : ℤ} (ha : a = 1 ∨ a = -1) : IntStep p (p + Pi.single j a) := by
  rcases ha with rfl | rfl
  · exact ⟨j, Or.inl rfl⟩
  · exact ⟨j, Or.inr (by rw [add_assoc, ← Pi.single_add]; simp)⟩

/-- In at most `n` steps the hole goes from `z` to `z'`, and the spins at `s` and `t` are moved to `s'` and `t'`. -/
def Moves (n : ℕ) (z s t z' s' t' : Fin d → ℤ) : Prop :=
  ∃ l, IsWalk IntStep z l ∧ l.length ≤ n ∧ walkLast z l = z' ∧ (walkPerm z l)⁻¹ s = s' ∧ (walkPerm z l)⁻¹ t = t'

variable {n m k : ℕ} {z s t z₁ s₁ t₁ z₂ s₂ t₂ y : Fin d → ℤ}

lemma Moves.refl (n : ℕ) (z s t : Fin d → ℤ) : Moves n z s t z s t :=
  ⟨[], trivial, Nat.zero_le _, rfl, by simp [walkPerm], by simp [walkPerm]⟩

lemma Moves.trans (h : Moves n z s t z₁ s₁ t₁) (h' : Moves m z₁ s₁ t₁ z₂ s₂ t₂) (hk : n + m ≤ k) :
    Moves k z s t z₂ s₂ t₂ := by
  obtain ⟨l, w, hl, rfl, rfl, rfl⟩ := h
  obtain ⟨l', w', hl', rfl, rfl, rfl⟩ := h'
  refine ⟨l ++ l', isWalk_append.mpr ⟨w, w'⟩, by rw [List.length_append]; omega, walkLast_append .., ?_, ?_⟩ <;>
    rw [walkPerm_append, mul_inv_rev, Equiv.Perm.mul_apply]

lemma Moves.step (s t : Fin d → ℤ) (h : IntStep z y) : Moves 1 z s t y (Equiv.swap z y s) (Equiv.swap z y t) :=
  ⟨[y], ⟨h, trivial⟩, le_rfl, rfl, by simp [walkPerm], by simp [walkPerm]⟩

/-- A step that meets none of the marked spins. -/
lemma Moves.free (h : IntStep z y) (h1 : s ≠ z) (h2 : s ≠ y) (h3 : t ≠ z) (h4 : t ≠ y) : Moves 1 z s t y s t := by
  have := Moves.step s t h
  rwa [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4] at this

/-- A step onto the first marked spin. -/
lemma Moves.pushFst (h : IntStep z s) (h3 : t ≠ z) (h4 : t ≠ s) : Moves 1 z s t s z t := by
  have := Moves.step s t h
  rwa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h3 h4] at this

/-- A step onto the second marked spin. -/
lemma Moves.pushSnd (h : IntStep z t) (h1 : s ≠ z) (h2 : s ≠ t) : Moves 1 z s t t s z := by
  have := Moves.step s t h
  rwa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2] at this

/-- The `ℓ¹` distance. -/
def dst (p q : Fin d → ℤ) : ℕ := ∑ j, (p j - q j).natAbs

lemma dst_comm (p q : Fin d → ℤ) : dst p q = dst q p := Finset.sum_congr rfl fun j _ => by omega

lemma eq_of_dst {p q : Fin d → ℤ} (h : dst p q = 0) : p = q := by
  funext j
  have := (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ j)
  omega

lemma dst_self (p : Fin d → ℤ) : dst p p = 0 := by simp [dst]

lemma dst_le {p q : Fin d → ℤ} {c : ℕ} (h : ∀ j, |p j - q j| ≤ c) : dst p q ≤ d * c := by
  have : ∀ j ∈ Finset.univ, (p j - q j).natAbs ≤ c := fun j _ => by have := abs_le.mp (h j); omega
  simpa [dst] using Finset.sum_le_card_nsmul _ _ _ this

/-- A direction in which `s` comes closer to `t`. -/
lemma exists_dir (h : t ≠ s) : ∃ (j : Fin d) (a : ℤ), (a = 1 ∧ s j < t j ∨ a = -1 ∧ t j < s j) ∧
    dst t (s + Pi.single j a) + 1 = dst t s := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  have key : ∀ a : ℤ, (a = 1 ∧ s j < t j ∨ a = -1 ∧ t j < s j) → dst t (s + Pi.single j a) + 1 = dst t s := by
    intro a ha
    unfold dst
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have h1 : ∑ i ∈ Finset.univ.erase j, (t i - (s + Pi.single j a : Fin d → ℤ) i).natAbs =
        ∑ i ∈ Finset.univ.erase j, (t i - s i).natAbs :=
      Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
    rw [h1, Pi.add_apply, Pi.single_eq_same]
    omega
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact ⟨j, -1, Or.inr ⟨rfl, hlt⟩, key _ (Or.inr ⟨rfl, hlt⟩)⟩
  · exact ⟨j, 1, Or.inl ⟨rfl, hgt⟩, key _ (Or.inl ⟨rfl, hgt⟩)⟩

/-- In at most `n` steps one reaches three corners of a unit square, the first spin being next to the hole and to the
second spin. -/
def ToCorner (n : ℕ) (z s t : Fin d → ℤ) : Prop :=
  ∃ (s' : Fin d → ℤ) (j k : Fin d) (a c : ℤ), j ≠ k ∧ (a = 1 ∨ a = -1) ∧ (c = 1 ∨ c = -1) ∧
    Moves n z s t (s' + Pi.single k c) s' (s' + Pi.single j a)

lemma ToCorner.of_moves (h : ToCorner m z₁ s₁ t₁) (h' : Moves n z s t z₁ s₁ t₁) (hk : n + m ≤ k) :
    ToCorner k z s t := by
  obtain ⟨s', j, i, a, c, h1, h2, h3, h4⟩ := h
  exact ⟨s', j, i, a, c, h1, h2, h3, h'.trans h4 hk⟩

/-- The hole next to the first spin drags it to the second one. -/
lemma toCorner_of_adj (hd : 2 ≤ d) (m : ℕ) : ∀ z s t : Fin d → ℤ,
    (∃ (k : Fin d) (c : ℤ), (c = 1 ∨ c = -1) ∧ z = s + Pi.single k c) → z ≠ t → dst t s = m + 1 →
    ToCorner (5 * (m + 1)) z s t := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rintro z s t ⟨k, c, hc, rfl⟩ hzt hm
  have hts : t ≠ s := fun h => by rw [h, dst_self] at hm; omega
  obtain ⟨j, a, ha, hdst⟩ := exists_dir hts
  have ha' : a = 1 ∨ a = -1 := by omega
  -- the hole is in front of the spin
  have caseA : s + Pi.single j a ≠ t → ToCorner (5 * m + 1) (s + Pi.single j a) s t := by
    intro hne
    have hm0 : dst t (s + Pi.single j a) ≠ 0 := fun h => hne (eq_of_dst h).symm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h1 : Moves 1 (s + Pi.single j a) s t s (s + Pi.single j a) t :=
      Moves.pushFst (intStep_symm (intStep_add s j ha')) hne.symm hts
    exact (ih m' (by omega) s (s + Pi.single j a) t
      ⟨j, -a, by omega, by rw [add_assoc, ← Pi.single_add]; simp⟩ hts.symm (by omega)).of_moves h1 (by omega)
  -- the hole is on the side
  have caseB : ∀ (k : Fin d) (c : ℤ), (c = 1 ∨ c = -1) → k ≠ j → ToCorner (5 * m + 3) (s + Pi.single k c) s t := by
    intro k c hc hkj
    have hz : ∀ u : Fin d → ℤ, u = s + Pi.single k c → u j = s j := by rintro u rfl; simp [hkj.symm]
    have hs1 : s ≠ s + Pi.single k c := fun h => by
      have := congrFun h k
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      omega
    have hs2 : s ≠ s + Pi.single j a := fun h => by
      have := congrFun h j
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      omega
    have hs3 : s ≠ s + Pi.single k c + Pi.single j a := fun h => by
      have := congrFun h j
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hkj.symm] at this
      omega
    have ht1 : t ≠ s + Pi.single k c := fun h => by have := hz t h; omega
    by_cases h0 : t = s + Pi.single j a
    · exact ⟨s, j, k, a, c, hkj.symm, ha', hc, by rw [← h0]; exact Moves.refl ..⟩
    by_cases h1 : t = s + Pi.single k c + Pi.single j a
    · refine ⟨s + Pi.single k c, j, k, a, -c, hkj.symm, ha', by omega, ?_⟩
      have e : s + Pi.single k c + Pi.single k (-c) = s := by rw [add_assoc, ← Pi.single_add]; simp
      rw [e, ← h1]
      exact (Moves.refl 0 _ _ _).trans (Moves.pushFst (intStep_symm (intStep_add s k hc)) ht1 hts) (by omega)
    · have m1 : Moves 1 (s + Pi.single k c) s t (s + Pi.single k c + Pi.single j a) s t :=
        Moves.free (intStep_add _ j ha') hs1 hs3 ht1 h1
      have m2 : Moves 1 (s + Pi.single k c + Pi.single j a) s t (s + Pi.single j a) s t := by
        refine Moves.free (intStep_symm ?_) hs3 hs2 h1 h0
        rw [add_right_comm]
        exact intStep_add _ k hc
      exact (caseA (Ne.symm h0)).of_moves (m1.trans m2 le_rfl) (by omega)
  by_cases hkj : k = j
  · subst hkj
    by_cases hca : c = a
    · subst hca
      exact (caseA hzt).of_moves (Moves.refl 0 _ _ _) (by omega)
    · -- the hole is behind the spin
      have hca' : c = -a := by omega
      subst hca'
      obtain ⟨i, hik⟩ : ∃ i : Fin d, i ≠ k := by
        have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
        exact exists_ne k
      have hz1 : ∀ u : Fin d → ℤ, u = s + Pi.single k (-a) + Pi.single i 1 → u k = s k - a := by
        rintro u rfl; simp [hik.symm]; ring
      have hz2 : ∀ u : Fin d → ℤ, u = s + Pi.single k (-a) → u k = s k - a := by
        rintro u rfl; simp; ring
      have hz3 : ∀ u : Fin d → ℤ, u = s + Pi.single i 1 → u k = s k ∧ u i = s i + 1 := by
        rintro u rfl; simp [hik.symm]
      have m1 : Moves 1 (s + Pi.single k (-a)) s t (s + Pi.single k (-a) + Pi.single i 1) s t :=
        Moves.free (intStep_add _ i (Or.inl rfl)) (fun h => by have := hz2 _ h; omega)
          (fun h => by have := hz1 _ h; omega) hzt.symm (fun h => by have := hz1 _ h; omega)
      have m2 : Moves 1 (s + Pi.single k (-a) + Pi.single i 1) s t (s + Pi.single i 1) s t := by
        refine Moves.free (intStep_symm ?_) (fun h => by have := hz1 _ h; omega)
          (fun h => by have := hz3 _ h; omega) (fun h => by have := hz1 _ h; omega)
          (fun h => by have := hz3 _ h; omega)
        rw [add_right_comm]
        exact intStep_add _ k (by omega)
      exact (caseB i 1 (Or.inl rfl) hik).of_moves (m1.trans m2 le_rfl) (by omega)
  · exact (caseB k c hc hkj).of_moves (Moves.refl 0 _ _ _) (by omega)

/-- The hole goes to a neighbour of the first spin. -/
lemma exists_approach (M n : ℕ) : ∀ z s t : Fin d → ℤ, z ≠ t → s ≠ t → dst s z = n + 1 →
    dst t s ≤ M → n + 1 ≤ M → ∃ z' t', Moves n z s t z' s t' ∧
      (∃ (k : Fin d) (c : ℤ), (c = 1 ∨ c = -1) ∧ z' = s + Pi.single k c) ∧ z' ≠ t' ∧ t' ≠ s ∧ dst t' s ≤ M := by
  induction n with
  | zero =>
    intro z s t hzt hst h1 h2 _
    have hsz : s ≠ z := fun h => by rw [h, dst_self] at h1; omega
    obtain ⟨j, a, ha, hdst⟩ := exists_dir hsz
    have e := eq_of_dst (p := s) (q := z + Pi.single j a) (by omega)
    refine ⟨z, t, Moves.refl .., ⟨j, -a, by omega, ?_⟩, hzt, hst.symm, h2⟩
    rw [e, add_assoc, ← Pi.single_add]; simp
  | succ n ih =>
    intro z s t hzt hst h1 h2 h3
    have hsz : s ≠ z := fun h => by rw [h, dst_self] at h1; omega
    obtain ⟨j, a, ha, hdst⟩ := exists_dir hsz
    have hstep := intStep_add z j (a := a) (by omega)
    have hsy : s ≠ z + Pi.single j a := fun h => by
      rw [← h, dst_self] at hdst; omega
    by_cases hy : z + Pi.single j a = t
    · rw [hy] at hstep hdst hsy
      obtain ⟨z', t', g1, g2⟩ := ih t s z hzt.symm hsz (by omega) (by rw [dst_comm]; omega) (by omega)
      exact ⟨z', t', (Moves.pushSnd hstep hsz hst).trans g1 (by omega), g2⟩
    · obtain ⟨z', t', g1, g2⟩ := ih (z + Pi.single j a) s t hy hst (by omega) h2 (by omega)
      exact ⟨z', t', (Moves.free hstep hsz hsy hzt.symm (Ne.symm hy)).trans g1 (by omega), g2⟩

/-- From every position of two spins near the hole one reaches a unit square. -/
theorem exists_toCorner (hd : 2 ≤ d) {b : ℕ} (hs : s ≠ 0) (ht : t ≠ 0) (hst : s ≠ t) (hsb : ∀ j, |s j| ≤ b)
    (htb : ∀ j, |t j| ≤ b) : ToCorner (12 * (d * b)) 0 s t := by
  have h1 : dst s 0 ≤ d * b := dst_le fun j => by simpa using hsb j
  have h2 : dst t s ≤ d * (2 * b) := dst_le fun j => by
    have h3 := abs_le.mp (hsb j)
    have h4 := abs_le.mp (htb j)
    rw [abs_le]; push_cast
    omega
  have h2' : dst t s ≤ 2 * (d * b) := by rw [Nat.mul_left_comm] at h2; exact h2
  have h0 : dst s 0 ≠ 0 := fun h => hs (eq_of_dst h)
  obtain ⟨n, hn⟩ : ∃ n, dst s 0 = n + 1 := ⟨dst s 0 - 1, by omega⟩
  obtain ⟨z', t', g1, g2, g3, g4, g5⟩ := exists_approach (2 * (d * b)) n 0 s t ht.symm hst hn h2' (by omega)
  have h5 : dst t' s ≠ 0 := fun h => g4 (eq_of_dst h)
  obtain ⟨m, hm⟩ : ∃ m, dst t' s = m + 1 := ⟨dst t' s - 1, by omega⟩
  exact (toCorner_of_adj hd m z' s t' g2 g3 hm).of_moves g1 (by omega)

lemma abs_le_of_isWalk {l : List (Fin d → ℤ)} : ∀ {z : Fin d → ℤ} {m : ℕ}, IsWalk IntStep z l → (∀ j, |z j| ≤ m) →
    ∀ p ∈ z :: l, ∀ j, |p j| ≤ ((m + l.length : ℕ) : ℤ) := by
  induction l with
  | nil =>
    intro z m _ hz p hp j
    obtain rfl : p = z := by simpa using hp
    simpa using hz j
  | cons y l ih =>
    intro z m hw hz p hp j
    rcases List.mem_cons.mp hp with rfl | hp
    · have := hz j
      push_cast
      omega
    · have hy : ∀ i, |y i| ≤ ((m + 1 : ℕ) : ℤ) := by
        intro i
        obtain ⟨k, hk⟩ := hw.1
        have h1 := abs_le.mp (hz i)
        rw [abs_le]; push_cast
        rcases hk with hk | hk <;> have h2 := congrFun hk i <;> by_cases hik : i = k
        · subst hik; simp only [Pi.add_apply, Pi.single_eq_same] at h2; omega
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hik] at h2; omega
        · subst hik; simp only [Pi.add_apply, Pi.single_eq_same] at h2; omega
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hik] at h2; omega
      have := ih hw.2 hy p hp j
      rw [List.length_cons]
      push_cast at this ⊢
      omega

end Lattice

/-! ### Projection to the torus -/

variable {d L : ℕ} [NeZero L] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The estimate for a pair of offsets, with explicit constants. -/
theorem sum_singletIn_offsets_le (hd : 2 ≤ d) {b : ℕ} (hL : 24 * (d * b) + 2 * b + 6 < L) (s : SignRule (Site d L))
    (ψ : TJConf (Site d L) → H) {u u' : Fin d → ℤ} (hu : ∀ j, |u j| ≤ b) (hu' : ∀ j, |u' j| ≤ b) (h0 : u ≠ 0)
    (h0' : u' ≠ 0) (hne : u ≠ u') :
    ∑ x : Site d L, singletIn (x + Plaquette.toTorus u) (x + Plaquette.toTorus u') (fun η => η x = none) ψ ≤
      3 * ((24 * (d * b) + 4 : ℕ) : ℝ) ^ 2 * kin s (torusGraph d L) ψ := by
  obtain ⟨p, j, k, a, c, hjk, ha, hc, l, hw, hl, hlast, hp, hq⟩ := exists_toCorner hd h0 h0' hne hu hu'
  set N : ℕ := 12 * (d * b) with hN
  let F : (Fin d → ℤ) → Site d L := Plaquette.toTorus
  have hF0 : F 0 = 0 := by funext t; simp [F, Plaquette.toTorus]
  let S : Set (Fin d → ℤ) := {q | ∀ i, |q i| ≤ ((N + b + 3 : ℕ) : ℤ)}
  have hinj : Set.InjOn F S := by
    intro q1 h1 q2 h2 h
    funext i
    refine coord_eq_of_toTorus_eq h ?_
    have e1 := abs_le.mp (h1 i)
    have e2 := abs_le.mp (h2 i)
    rw [abs_lt]
    push_cast at e1 e2
    omega
  have hwalk : ∀ q ∈ (0 : Fin d → ℤ) :: l, ∀ i, |q i| ≤ (N : ℤ) := by
    intro q hq i
    have := abs_le_of_isWalk (m := 0) hw (by simp) q hq i
    push_cast at this
    omega
  have hwS : ∀ q ∈ (0 : Fin d → ℤ) :: l, q ∈ S := fun q hq i => (hwalk q hq i).trans (by push_cast; omega)
  have hz := hwalk _ (hlast ▸ walkLast_mem 0 l)
  have hsing : ∀ (i i' : Fin d) (e : ℤ), (e = 1 ∨ e = -1) → |(Pi.single i e : Fin d → ℤ) i'| ≤ 1 := by
    intro i i' e he
    by_cases h : i' = i
    · subst h; rw [Pi.single_eq_same]; rcases he with rfl | rfl <;> simp
    · rw [Pi.single_eq_of_ne h]; simp
  have hzS : p + Pi.single k c ∈ S := fun i => (hz i).trans (by push_cast; omega)
  have hpS : p ∈ S := fun i => by
    have e1 := abs_le.mp (hz i)
    have e2 := abs_le.mp (hsing k i c hc)
    rw [Pi.add_apply] at e1
    rw [abs_le]; push_cast; omega
  have hqS : p + Pi.single j a ∈ S := fun i => by
    have e1 := abs_le.mp (hz i)
    have e2 := abs_le.mp (hsing k i c hc)
    have e3 := abs_le.mp (hsing j i a ha)
    rw [Pi.add_apply] at e1
    rw [abs_le, Pi.add_apply]; push_cast; omega
  have hrS : p + Pi.single j a + Pi.single k c ∈ S := fun i => by
    have e1 := abs_le.mp (hz i)
    have e3 := abs_le.mp (hsing j i a ha)
    rw [Pi.add_apply] at e1
    rw [abs_le, Pi.add_apply, Pi.add_apply]; push_cast; omega
  have huS : ∀ {v : Fin d → ℤ}, (∀ i, |v i| ≤ b) → v ∈ S := fun hv i => (hv i).trans (by push_cast; omega)
  have hL2 : 2 ≤ L := by omega
  have hlast' : walkLast 0 (l.map F) = F (p + Pi.single k c) := by rw [← hF0, walkLast_map, hlast]
  have hperm : ∀ {v v' : Fin d → ℤ}, (∀ i, |v i| ≤ b) → (walkPerm 0 l)⁻¹ v = v' →
      walkPerm 0 (l.map F) (F v') = F v := by
    intro v v' hv h
    have := walkPerm_inv_map_injOn hinj hwS (huS hv)
    rw [h, hF0] at this
    exact (Equiv.Perm.inv_eq_iff_eq.mp this).symm
  refine sum_singletIn_route_le s ψ (l := l.map F) (p := F p) (q := F (p + Pi.single j a))
    (r := F (p + Pi.single j a + Pi.single k c)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hperm hu hp) (hperm hu' hq) ?_
  · rw [← hF0]; exact isWalk_map F (fun _ _ h => adj_of_intStep hL2 h) hw
  · rw [hlast']; exact adj_of_intStep hL2 (intStep_symm (intStep_add p k hc))
  · exact adj_of_intStep hL2 (intStep_add p j ha)
  · exact adj_of_intStep hL2 (intStep_add _ k hc)
  · rw [hlast']
    refine adj_of_intStep hL2 (intStep_symm ?_)
    rw [add_right_comm]
    exact intStep_add _ j ha
  · rw [hlast']
    intro h
    have := congrFun (hinj hzS hqS h) j
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk] at this
    omega
  · intro h
    have := congrFun (hinj hpS hrS h) j
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk] at this
    omega
  · rw [List.length_map]; omega

/-- The constant of Lemma 2.1. -/
def loopConst (d : ℕ) : ℝ := 3 * (24 * d + 4) ^ 2

lemma loopConst_pos (d : ℕ) : 0 < loopConst d := by unfold loopConst; positivity

lemma size_of_loopConst {d b L : ℕ} (hb : 1 ≤ b) (h : loopConst d * b ≤ L) : 24 * (d * b) + 2 * b + 6 < L := by
  have h1 : 3 * (24 * d + 4) ^ 2 * b ≤ L := by unfold loopConst at h; exact_mod_cast h
  nlinarith [Nat.zero_le (d * b), Nat.zero_le (d * d * b)]

omit [NeZero L] in
lemma toTorus_ne {b : ℕ} (hL : 2 * b < L) {u u' : Fin d → ℤ} (hu : ∀ j, |u j| ≤ b) (hu' : ∀ j, |u' j| ≤ b)
    (h : u ≠ u') : (Plaquette.toTorus u : Site d L) ≠ Plaquette.toTorus u' := by
  intro e
  refine h (funext fun j => coord_eq_of_toTorus_eq e ?_)
  have h1 := abs_le.mp (hu j)
  have h2 := abs_le.mp (hu' j)
  rw [abs_lt]
  omega

end Loops

open Loops

/-- Two sites `x + u` and `x + u'` at distance at most `b` from a hole at `x`, not necessarily neighbours. -/
theorem singletIn_offsets_le (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (s : SignRule (Site d L)) (b : ℕ)
    (ψ : TJConf (Site d L) → ℂ) (u u' : Fin d → ℤ), 1 ≤ b → C * b ≤ L → (∀ j, |u j| ≤ b) → (∀ j, |u' j| ≤ b) →
    u ≠ 0 → u' ≠ 0 → u ≠ u' →
    ∑ x : Site d L, singletIn (x + fun j => (u j : ZMod L)) (x + fun j => (u' j : ZMod L)) (fun η => η x = none) ψ ≤
      C * (b : ℝ) ^ 2 * kin s (torusGraph d L) ψ := by
  refine ⟨loopConst d, loopConst_pos d, ?_⟩
  intro L _ s b ψ u u' hb hL hu hu' h0 h0' hne
  refine (sum_singletIn_offsets_le hd (size_of_loopConst hb hL) s ψ hu hu' h0 h0' hne).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Plaquette.kin_nonneg s ψ)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : ((24 * (d * b) + 4 : ℕ) : ℝ) ≤ (24 * d + 4) * b := by push_cast; nlinarith
  calc 3 * ((24 * (d * b) + 4 : ℕ) : ℝ) ^ 2 ≤ 3 * ((24 * d + 4) * b) ^ 2 := by gcongr
    _ = loopConst d * (b : ℝ) ^ 2 := by unfold loopConst; ring

/-- **Lemma 2.1.** -/
theorem loopBound (d : ℕ) (hd : 2 ≤ d) : LoopBound d := by
  obtain ⟨C, hC, hmain⟩ := singletIn_offsets_le d hd
  refine ⟨max C (loopConst d), lt_max_of_lt_left hC, ?_⟩
  intro L _ b sg f u u' hb hL hsg hf hu hu' h0 h0' hne
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hL1 : C * b ≤ L := (mul_le_mul_of_nonneg_right (le_max_left _ _) hb0).trans hL
  have hL2 := size_of_loopConst (d := d) hb ((mul_le_mul_of_nonneg_right (le_max_right _ _) hb0).trans hL)
  let s : SignRule (Site d L) := ⟨sg, hsg.1, hsg.2⟩
  have hψ : holeVec (confOf f) = f := holeVec_confOf f hf
  have hkin := kin_eq_kinSum (by omega) s (confOf f)
  rw [hψ] at hkin
  have hz : (Plaquette.toTorus (0 : Fin d → ℤ) : Site d L) = 0 := by funext t; simp [Plaquette.toTorus]
  have h1 : (Plaquette.toTorus u : Site d L) ≠ 0 := hz ▸ toTorus_ne (b := b) (by omega) hu (by simp) h0
  have h2 : (Plaquette.toTorus u' : Site d L) ≠ 0 := hz ▸ toTorus_ne (b := b) (by omega) hu' (by simp) h0'
  have h3 : (Plaquette.toTorus u : Site d L) ≠ Plaquette.toTorus u' := toTorus_ne (b := b) (by omega) hu hu' hne
  have hsum := hmain L s b (confOf f) u u' hb hL1 hu hu' h0 h0' hne
  rw [hkin] at hsum
  have hk0 : 0 ≤ kinSum sg f := hkin ▸ Plaquette.kin_nonneg s (confOf f)
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq ?_) (hsum.trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    have := singletIn_eq s (confOf f) x (x + Plaquette.toTorus u) (x + Plaquette.toTorus u')
      (fun h => h3 (add_left_cancel h)) (fun h => h1 (by simpa using h)) (fun h => h2 (by simpa using h))
    rw [hψ] at this
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun Y _ => ?_
    congr
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hk0

end HubbardDoping
