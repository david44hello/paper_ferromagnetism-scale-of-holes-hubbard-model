-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Reset
import Mathlib

/-! # Cutoffs and boxes on the torus -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Localize

open scoped BigOperators

/-! ### A one-dimensional tent -/

lemma sum_zmod_val {L : ℕ} [NeZero L] (F : ℕ → ℝ) :
    ∑ k : ZMod L, F k.val = ∑ i ∈ Finset.range L, F i := by
  refine Finset.sum_nbij ZMod.val ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_range.mpr (ZMod.val_lt k)
  · exact (ZMod.val_injective L).injOn
  · intro i hi
    exact ⟨(i : ZMod L), by simp, ZMod.val_cast_of_lt (Finset.mem_range.mp hi)⟩
  · intro k _; rfl

/-- Tent of height `ell` on `[0, 2 ell)`. -/
def tent (ell k : ℕ) : ℕ := min (k + 1) (2 * ell - k)

lemma tent_sum_lower (ell : ℕ) :
    (ell : ℝ) ^ 3 / 3 ≤ ∑ i ∈ Finset.range ell, ((i : ℝ) + 1) ^ 2 := by
  induction ell with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma tent_sq_sum {L ell : ℕ} [NeZero L] (hL : 2 * ell < L) :
    (ell : ℝ) ^ 3 / 3 ≤ ∑ k : ZMod L, (tent ell k.val : ℝ) ^ 2 := by
  rw [sum_zmod_val (fun i => (tent ell i : ℝ) ^ 2)]
  refine (tent_sum_lower ell).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun i => (tent ell i : ℝ) ^ 2) fun i hi => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega)) fun _ _ _ => by positivity)
  have : tent ell i = i + 1 := by
    have := Finset.mem_range.mp hi
    unfold tent; omega
  simp [this]

lemma tent_diff_sum {L ell : ℕ} [NeZero L] (h1 : 1 ≤ ell) (hL : 2 * ell < L) :
    ∑ k : ZMod L, ((tent ell (k + 1).val : ℝ) - tent ell k.val) ^ 2 ≤ 3 * ell := by
  have h2 : ∀ k : ZMod L, ((tent ell (k + 1).val : ℝ) - tent ell k.val) ^ 2 ≤
      (fun i : ℕ => (if i ∈ Finset.range (2 * ell) then (1 : ℝ) else 0) +
        if i = L - 1 then 1 else 0) k.val := by
    intro k
    have hk := ZMod.val_lt k
    have hv : (k + 1).val = (k.val + 1) % L := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    have hb : ∀ a b : ℕ, a ≤ b + 1 → b ≤ a + 1 → ((a : ℝ) - b) ^ 2 ≤ 1 := by
      intro a b hab hba
      have h1 : (a : ℝ) ≤ b + 1 := by exact_mod_cast hab
      have h2 : (b : ℝ) ≤ a + 1 := by exact_mod_cast hba
      nlinarith
    by_cases hlast : k.val = L - 1
    · have h0 : (k + 1).val = 0 := by
        rw [hv, hlast, Nat.sub_add_cancel (by omega), Nat.mod_self]
      have : ((tent ell (k + 1).val : ℝ) - tent ell k.val) ^ 2 ≤ 1 := by
        apply hb <;> rw [h0, hlast] <;> unfold tent <;> omega
      refine this.trans ?_
      simp only [hlast, ite_true]
      split_ifs <;> norm_num
    · have h0 : (k + 1).val = k.val + 1 := by
        rw [hv, Nat.mod_eq_of_lt (by omega)]
      by_cases hin : k.val < 2 * ell
      · have : ((tent ell (k + 1).val : ℝ) - tent ell k.val) ^ 2 ≤ 1 := by
          apply hb <;> rw [h0] <;> unfold tent <;> omega
        refine this.trans ?_
        simp [hin, hlast]
      · have e1 : tent ell (k + 1).val = 0 := by rw [h0]; unfold tent; omega
        have e2 : tent ell k.val = 0 := by unfold tent; omega
        simp [e1, e2, hin, hlast]
  refine (Finset.sum_le_sum fun k _ => h2 k).trans ?_
  rw [sum_zmod_val (L := L) (fun i : ℕ => (if i ∈ Finset.range (2 * ell) then (1 : ℝ) else 0) +
        if i = L - 1 then 1 else 0), Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h3 : ((Finset.range L ∩ Finset.range (2 * ell)).card : ℝ) ≤ 2 * ell := by
    have := Finset.card_le_card (Finset.inter_subset_right
      (s₁ := Finset.range L) (s₂ := Finset.range (2 * ell)))
    rw [Finset.card_range] at this
    exact_mod_cast this
  have h4 : (1 : ℝ) ≤ ell := by exact_mod_cast h1
  split_ifs <;> linarith

/-- A normalized one-dimensional cutoff. -/
lemma exists_profile {L ell : ℕ} [NeZero L] (h1 : 1 ≤ ell) (hL : 2 * ell < L) :
    ∃ g : ZMod L → ℝ, ∑ k, g k ^ 2 = 1 ∧ ∑ k, (g (k + 1) - g k) ^ 2 ≤ 9 / (ell : ℝ) ^ 2 ∧
      ∀ k, g k ≠ 0 → k.val < 2 * ell := by
  set N : ℝ := ∑ k : ZMod L, (tent ell k.val : ℝ) ^ 2 with hN
  have hell : (0 : ℝ) < ell := by exact_mod_cast h1
  have hNl : (ell : ℝ) ^ 3 / 3 ≤ N := tent_sq_sum hL
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hNl
  have hs : (Real.sqrt N)⁻¹ ^ 2 = N⁻¹ := by rw [inv_pow, Real.sq_sqrt hNpos.le]
  refine ⟨fun k => (Real.sqrt N)⁻¹ * tent ell k.val, ?_, ?_, ?_⟩
  · simp_rw [mul_pow, hs]
    rw [← Finset.mul_sum, ← hN, inv_mul_cancel₀ hNpos.ne']
  · simp_rw [← mul_sub, mul_pow, hs]
    rw [← Finset.mul_sum]
    calc N⁻¹ * ∑ k : ZMod L, ((tent ell (k + 1).val : ℝ) - tent ell k.val) ^ 2
        ≤ ((ell : ℝ) ^ 3 / 3)⁻¹ * (3 * ell) := by
          refine mul_le_mul ?_ (tent_diff_sum h1 hL) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (by positivity)
          exact inv_anti₀ (by positivity) hNl
      _ = 9 / (ell : ℝ) ^ 2 := by field_simp; norm_num
  · intro k hk
    by_contra hcon
    apply hk
    have : tent ell k.val = 0 := by unfold tent; omega
    simp [this]

/-! ### Product cutoffs -/

variable {d L : ℕ} [NeZero L]

lemma sum_prod_coord (F : Fin d → ZMod L → ℝ) :
    ∑ z : Site d L, ∏ j, F j (z j) = ∏ j, ∑ k, F j k := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- Product cutoff with centre `z`. -/
def torusCut (g : ZMod L → ℝ) (z x : Site d L) : ℝ := ∏ j, g (x j - z j)

lemma sum_shift (g : ZMod L → ℝ) (a : ZMod L) : ∑ k, g (a - k) = ∑ k, g k :=
  (Equiv.subLeft a).sum_comp g

lemma sum_torusCut_sq {g : ZMod L → ℝ} (hg : ∑ k, g k ^ 2 = 1) (x : Site d L) :
    ∑ z, torusCut g z x ^ 2 = 1 := by
  unfold torusCut
  simp_rw [← Finset.prod_pow]
  rw [sum_prod_coord (fun j k => g (x j - k) ^ 2)]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [sum_shift (fun k => g k ^ 2), hg]

lemma sum_torusCut_step {g : ZMod L → ℝ} (hg : ∑ k, g k ^ 2 = 1) {ε : ℝ}
    (hε : ∑ k, (g (k + 1) - g k) ^ 2 ≤ ε) (x : Site d L) (i : Fin d) :
    ∑ z, (torusCut g z (x + Pi.single i 1) - torusCut g z x) ^ 2 ≤ ε := by
  classical
  have h1 : ∀ z : Site d L, (torusCut g z (x + Pi.single i 1) - torusCut g z x) ^ 2 =
      ∏ j, (if j = i then (g (x j - z j + 1) - g (x j - z j)) ^ 2 else g (x j - z j) ^ 2) := by
    intro z
    unfold torusCut
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => g (x j - z j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => if j = i then
        (g (x j - z j + 1) - g (x j - z j)) ^ 2 else g (x j - z j) ^ 2) (Finset.mem_univ i)]
    have e1 : ∏ j ∈ Finset.univ.erase i, g ((x + Pi.single i 1 : Site d L) j - z j) =
        ∏ j ∈ Finset.univ.erase i, g (x j - z j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [Finset.ne_of_mem_erase hj]
    have e2 : ∏ j ∈ Finset.univ.erase i, (if j = i then
        (g (x j - z j + 1) - g (x j - z j)) ^ 2 else g (x j - z j) ^ 2) =
        (∏ j ∈ Finset.univ.erase i, g (x j - z j)) ^ 2 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [Finset.ne_of_mem_erase hj]
    have e3 : (x + Pi.single i 1 : Site d L) i - z i = x i - z i + 1 := by
      simp only [Pi.add_apply, Pi.single_eq_same]; ring
    rw [e1, e2, e3, ite_eq_left rfl]
    ring
  simp_rw [h1]
  rw [sum_prod_coord (fun j k => if j = i then (g (x j - k + 1) - g (x j - k)) ^ 2
    else g (x j - k) ^ 2), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have e4 : ∏ j ∈ Finset.univ.erase i, ∑ k, (if j = i then (g (x j - k + 1) - g (x j - k)) ^ 2
      else g (x j - k) ^ 2) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    simp only [Finset.ne_of_mem_erase hj, ite_false]
    rw [sum_shift (fun k => g k ^ 2), hg]
  rw [e4, mul_one]
  simp only [ite_true]
  rw [sum_shift (fun k => (g (k + 1) - g k) ^ 2)]
  exact hε

lemma sum_torusCut_adj {g : ZMod L → ℝ} (hg : ∑ k, g k ^ 2 = 1) {ε : ℝ}
    (hε : ∑ k, (g (k + 1) - g k) ^ 2 ≤ ε) {x y : Site d L} (hxy : (torusGraph d L).Adj x y) :
    ∑ z, (torusCut g z x - torusCut g z y) ^ 2 ≤ ε := by
  obtain ⟨_, i, rfl | rfl⟩ := hxy
  · simp_rw [sub_sq_comm (torusCut g _ x)]
    exact sum_torusCut_step hg hε x i
  · exact sum_torusCut_step hg hε y i

/-! ### Boxes -/

/-- Cube of side `m` with corner `z`. -/
def coreBox (m : ℕ) (z : Site d L) : Finset (Site d L) :=
  Fintype.piFinset fun j => (Finset.range m).image fun k : ℕ => z j + k

/-- The same cube with one more layer on every side. -/
def wideBox (m : ℕ) (z : Site d L) : Finset (Site d L) :=
  Fintype.piFinset fun j => (Finset.range (m + 2)).image fun k : ℕ => z j + k - 1

/-- The two faces of `wideBox m z` in the direction `i`. -/
def boxFace (m : ℕ) (z : Site d L) (i : Fin d) : Finset (Site d L) :=
  Fintype.piFinset fun j => if j = i then {z j - 1, z j + m}
    else (Finset.range (m + 2)).image fun k : ℕ => z j + k - 1

lemma mem_coreBox_of_torusCut {g : ZMod L → ℝ} {m : ℕ} (hg : ∀ k, g k ≠ 0 → k.val < m)
    {z x : Site d L} (h : torusCut g z x ≠ 0) : x ∈ coreBox m z := by
  unfold coreBox
  rw [Fintype.mem_piFinset]
  intro j
  have h1 : g (x j - z j) ≠ 0 := fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  exact Finset.mem_image.mpr ⟨(x j - z j).val, Finset.mem_range.mpr (hg _ h1), by simp⟩

omit [NeZero L] in
lemma coreBox_subset_wideBox (m : ℕ) (z : Site d L) : coreBox m z ⊆ wideBox m z := by
  intro x hx
  unfold coreBox at hx
  unfold wideBox
  rw [Fintype.mem_piFinset] at hx ⊢
  intro j
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (hx j)
  refine Finset.mem_image.mpr ⟨k + 1, ?_, ?_⟩
  · simp only [Finset.mem_range] at hk ⊢; omega
  · rw [← he]; push_cast; ring

omit [NeZero L] in
lemma wideBox_of_adj {m : ℕ} {z x y : Site d L} (hx : x ∈ coreBox m z)
    (hxy : (torusGraph d L).Adj x y) : y ∈ wideBox m z := by
  unfold coreBox at hx
  unfold wideBox
  rw [Fintype.mem_piFinset] at hx ⊢
  intro j
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (hx j)
  rw [Finset.mem_range] at hk
  obtain ⟨_, i, rfl | rfl⟩ := hxy
  · by_cases hji : j = i
    · subst hji
      refine Finset.mem_image.mpr ⟨k + 2, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [Pi.add_apply, Pi.single_eq_same]
      rw [← he]; push_cast; ring
    · refine Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [Pi.add_apply, Pi.single_eq_of_ne hji]
      rw [← he]; push_cast; ring
  · by_cases hji : j = i
    · subst hji
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [Pi.add_apply, Pi.single_eq_same] at he
      rw [he]; ring
    · refine Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero] at he
      rw [← he]; push_cast; ring

omit [NeZero L] in
lemma boxFace_of_adj {m : ℕ} {z x y : Site d L} (hx : x ∈ wideBox m z) (hy : y ∉ wideBox m z)
    (hxy : (torusGraph d L).Adj x y) : ∃ i, x ∈ boxFace m z i := by
  unfold wideBox at hx hy
  rw [Fintype.mem_piFinset] at hx hy
  obtain ⟨_, i, h⟩ := hxy
  refine ⟨i, ?_⟩
  unfold boxFace
  rw [Fintype.mem_piFinset]
  intro j
  by_cases hji : j = i
  · subst hji
    simp only [ite_true, Finset.mem_insert, Finset.mem_singleton]
    by_contra hcon
    push Not at hcon
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (hx j)
    rw [Finset.mem_range] at hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hcon.1 (by rw [← he]; simp)
    have hk1 : k ≠ m + 1 := by
      rintro rfl
      exact hcon.2 (by rw [← he]; push_cast; ring)
    apply hy
    intro l
    by_cases hlj : l = j
    · subst hlj
      rcases h with rfl | rfl
      · refine Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [Pi.add_apply, Pi.single_eq_same]
        rw [← he]; push_cast; ring
      · refine Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
        simp only [Pi.add_apply, Pi.single_eq_same] at he
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        linear_combination he
    · have : y l = x l := by
        rcases h with rfl | rfl <;> simp [hlj]
      rw [this]
      exact hx l
  · simp only [hji, ite_false]
    exact hx j

omit [NeZero L] in
lemma card_wideBox_le (m : ℕ) (z : Site d L) : (wideBox m z).card ≤ (m + 2) ^ d := by
  unfold wideBox
  rw [Fintype.card_piFinset]
  refine (Finset.prod_le_prod fun j _ => Finset.card_image_le).trans ?_
  simp

omit [NeZero L] in
lemma card_boxFace_le (m : ℕ) (z : Site d L) (i : Fin d) :
    (boxFace m z i).card ≤ 2 * (m + 2) ^ (d - 1) := by
  unfold boxFace
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine Nat.mul_le_mul ?_ ?_
  · simp only [ite_true]; exact Finset.card_le_two
  · refine (Finset.prod_le_prod (g := fun _ => m + 2) fun j hj => ?_).trans ?_
    · simp only [Finset.ne_of_mem_erase hj, ite_false]
      exact Finset.card_image_le.trans (by simp)
    · simp [Finset.card_erase_of_mem]

/-- Union of the enlarged cubes. -/
def region (m : ℕ) (T : Finset (Site d L)) : Finset (Site d L) := T.biUnion (wideBox m)

omit [NeZero L] in
lemma card_region_le (m : ℕ) (T : Finset (Site d L)) : (region m T).card ≤ T.card * (m + 2) ^ d :=
  Finset.card_biUnion_le_card_mul _ _ _ fun z _ => card_wideBox_le m z

omit [NeZero L] in
lemma region_sep {m : ℕ} {T : Finset (Site d L)} {x y : Site d L}
    (hx : ∃ z ∈ T, x ∈ coreBox m z) (hxy : (torusGraph d L).Adj x y) :
    x ∈ region m T ∧ y ∈ region m T := by
  obtain ⟨z, hz, hxz⟩ := hx
  exact ⟨Finset.mem_biUnion.mpr ⟨z, hz, coreBox_subset_wideBox m z hxz⟩,
    Finset.mem_biUnion.mpr ⟨z, hz, wideBox_of_adj hxz hxy⟩⟩

/-- Sites of the region that can have a neighbour outside. -/
def regionFace (m : ℕ) (T : Finset (Site d L)) : Finset (Site d L) :=
  T.biUnion fun z => Finset.univ.biUnion fun i => boxFace m z i

omit [NeZero L] in
lemma card_regionFace_le (m : ℕ) (T : Finset (Site d L)) :
    (regionFace m T).card ≤ T.card * (d * (2 * (m + 2) ^ (d - 1))) := by
  refine Finset.card_biUnion_le_card_mul _ _ _ fun z _ => ?_
  refine (Finset.card_biUnion_le_card_mul _ _ _ fun i _ => card_boxFace_le m z i).trans ?_
  simp

omit [NeZero L] in
lemma regionFace_of_adj {m : ℕ} {T : Finset (Site d L)} {x y : Site d L} (hx : x ∈ region m T)
    (hy : y ∉ region m T) (hxy : (torusGraph d L).Adj x y) : x ∈ regionFace m T := by
  obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp hx
  have hyz : y ∉ wideBox m z := fun h => hy (Finset.mem_biUnion.mpr ⟨z, hz, h⟩)
  obtain ⟨i, hi⟩ := boxFace_of_adj hxz hyz hxy
  exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩⟩

lemma card_bonds_from_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : DegLe G Δ) (F : Finset V) :
    (Finset.univ.filter fun q : V × V => G.Adj q.1 q.2 ∧ q.1 ∈ F).card ≤ F.card * Δ := by
  have h : (Finset.univ.filter fun q : V × V => G.Adj q.1 q.2 ∧ q.1 ∈ F) =
      F.biUnion fun x => (Finset.univ.filter fun y => G.Adj x y).image fun y => (x, y) := by
    ext ⟨x, y⟩
    simp [and_comm]
  rw [h]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun x _ => Finset.card_image_le.trans (hΔ x)

lemma cutSize_region_le {Δ : ℕ} (hΔ : DegLe (torusGraph d L) Δ) (m : ℕ) (T : Finset (Site d L)) :
    cutSize (torusGraph d L) (fun x => x ∈ region m T) ≤
      2 * (T.card * (d * (2 * (m + 2) ^ (d - 1))) * Δ) := by
  set S := Finset.univ.filter fun q : Site d L × Site d L =>
    (torusGraph d L).Adj q.1 q.2 ∧ q.1 ∈ regionFace m T with hS
  have h1 : S.card ≤ T.card * (d * (2 * (m + 2) ^ (d - 1))) * Δ :=
    (card_bonds_from_le _ hΔ _).trans (Nat.mul_le_mul_right _ (card_regionFace_le m T))
  have h2 : (Finset.univ.filter fun q : Site d L × Site d L => (torusGraph d L).Adj q.1 q.2 ∧
      ¬(q.1 ∈ region m T ↔ q.2 ∈ region m T)) ⊆ S ∪ S.image Prod.swap := by
    rintro ⟨x, y⟩ hq
    rw [Finset.mem_filter] at hq
    obtain ⟨_, hxy, hne⟩ := hq
    simp only at hxy hne
    rw [Finset.mem_union]
    by_cases hx : x ∈ region m T
    · have hy : y ∉ region m T := fun hy => hne (by simp [hx, hy])
      exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, regionFace_of_adj hx hy hxy⟩)
    · have hy : y ∈ region m T := by
        by_contra hy
        exact hne (by simp [hx, hy])
      refine Or.inr (Finset.mem_image.mpr ⟨(y, x), ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm, regionFace_of_adj hy hx hxy.symm⟩
  unfold cutSize
  refine (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans ?_)
  have h3 : (S.image Prod.swap).card ≤ S.card := Finset.card_image_le
  omega

end HubbardCoexistence.Phys.Localize
