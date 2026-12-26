-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.Parts

/-! # The uncertainties after the map `M` (Appendix A.7) -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body

section Cells

open Classical

variable {L : ℕ} [NeZero L]

/-- The function `f` on the cell `D`, and `0` outside of it. -/
private def cut (l : ℕ) (v D : T2 L) (f : T2 L → ℂ) : T2 L → ℂ := fun x => if cellIdx l v x = D then f x else 0

omit [NeZero L] in
private lemma cut_in (l : ℕ) (v D : T2 L) (f : T2 L → ℂ) (x : T2 L) (h : cellIdx l v x = D) : cut l v D f x = f x := by
  unfold cut
  exact ite_eq_left h

omit [NeZero L] in
private lemma cut_out (l : ℕ) (v D : T2 L) (f : T2 L → ℂ) (x : T2 L) (h : ¬cellIdx l v x = D) : cut l v D f x = 0 := by
  unfold cut
  exact ite_eq_right h

private lemma cut_flip (l : ℕ) (v D : T2 L) (ω : T2 L → Label (T2 L)) (f : T2 L → ℂ)
    (hf : ∀ y, Flipped l v ω y → f y = 0) : ∀ y, Flipped l v ω y → cut l v D f y = 0 := by
  intro y hy
  by_cases h : cellIdx l v y = D
  · rw [cut_in l v D f y h, hf y hy]
  · exact cut_out l v D f y h

private lemma wall_nbr (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2) (x : T2 L) (e : Bool) :
    ∃ k, wallCell l v a x e = nbr l (cellIdx l v x) k := by
  unfold wallCell wallL
  by_cases h : Behind l v a x
  · cases e
    · exact ⟨none, by simp [h, nbr]⟩
    · exact ⟨some (a, true), by simp [h, nbr]⟩
  · cases e
    · exact ⟨some (a, false), by simp [h, nbr]⟩
    · exact ⟨none, by simp [h, nbr, nxt_prv l hl hL v x a]⟩

private lemma card_calm {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 8) {l n : ℕ} (hl : 5 ≤ l) (h : (n : ℝ) ≤ κ ^ 2 * (l : ℝ)) :
    8 * n ≤ l ^ 2 := by
  have hlr : (5 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have h2 : κ ^ 2 ≤ 1 / 64 := by nlinarith
  have h3 : κ ^ 2 * (l : ℝ) ≤ 1 / 64 * (l : ℝ) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 8 * (n : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  exact_mod_cast h4

private lemma weak_calm {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 8) {l : ℕ} (hl : 5 ≤ l) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L)
    (h : WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true)) (e : Bool) :
    Calm l v Y ω (wallCell l v a x e) := by
  cases e
  · exact ⟨fun z hz => (h.1 z hz).1, card_calm hκ hκ1 hl h.2.1⟩
  · exact ⟨fun z hz => (h.1 z hz).2, card_calm hκ hκ1 hl h.2.2.1⟩

omit [NeZero L] in
/-- Both ends of a bond of `free*` are in the same cell. -/
private lemma star_same (b : ℕ) (hb : 1 ≤ b) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (x : T2 L) (h : StarB b l v Y ω a x) : cellIdx l v x = cellIdx l v (x + ee a) := by
  rcases h with h | h | h
  · exact h.1
  · exact ((h.2 _ (near_mono' (by omega) (near_add (near_self 0 x) a))).1).symm
  · have h2 := near_sub (near_self 0 (x + ee a)) a
    rw [add_sub_cancel_right] at h2
    exact (h.2 _ (near_mono' (by omega) h2)).1

/-- If `h` vanishes on the cell of `x`, then `M h` vanishes at `x`. -/
private lemma map_zero_cell {δ : ℝ} {b : ℕ} {Cb : ℝ} {l : ℕ} {v : T2 L} {Y : Finset (T2 L)} {ω : T2 L → Label (T2 L)}
    {M : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ)} (hM : FlipMap δ b Cb l v Y ω M) (h : T2 L → ℂ)
    (hf : ∀ y, Flipped l v ω y → h y = 0) (x : T2 L) (h0 : ∀ z, cellIdx l v z = cellIdx l v x → h z = 0) : M h x = 0 := by
  have hx := h0 x rfl
  by_contra hne
  have hne' : M h x ≠ h x := by
    rw [hx]
    exact hne
  obtain ⟨y, hyf, hyi, hn⟩ := hM.near h x hne'
  have hn' : Near b y x := near_mono' (by omega) hn
  have hxy := (hyi x (near_mono' (by omega) hn)).1
  have hc : ∀ z, Near b y z → h z = 0 := fun z hz =>
    h0 z ((hyi z (near_mono' (by omega) hz)).1.trans hxy.symm)
  have hcube := hM.cube h hf y hyf hyi
  have e1 : ∑ z, (if Near b y z then ‖h z‖ ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : Near b y z
    · rw [ite_eq_left hz, hc z hz]
      simp
    · exact ite_eq_right hz
  have e2 : ∑ a, ∑ z, (if Near b y z ∧ Near b y (z + ee a) ∧ freeBond l v ω a z then ‖h (z + ee a) - h z‖ ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : Near b y z ∧ Near b y (z + ee a) ∧ freeBond l v ω a z
    · rw [ite_eq_left hz, hc z hz.1, hc _ hz.2.1]
      simp
    · exact ite_eq_right hz
  rw [e1, e2, mul_zero, mul_zero, add_zero] at hcube
  have h3 : (if Near b y x then ‖M h x - h x‖ ^ 2 else 0) ≤ ∑ z, (if Near b y z then ‖M h z - h z‖ ^ 2 else 0) :=
    Finset.single_le_sum (f := fun z => if Near b y z then ‖M h z - h z‖ ^ 2 else 0)
      (fun z _ => by
        change 0 ≤ (if Near b y z then ‖M h z - h z‖ ^ 2 else 0)
        split_ifs <;> positivity) (Finset.mem_univ x)
  rw [ite_eq_left hn', hx, sub_zero] at h3
  have hp : 0 < ‖M h x‖ := norm_pos_iff.2 hne
  have hp2 : 0 < ‖M h x‖ ^ 2 := pow_pos hp 2
  linarith

/-- `M` acts in one cell at a time. -/
private lemma map_cut {δ : ℝ} {b : ℕ} {Cb : ℝ} {l : ℕ} {v : T2 L} {Y : Finset (T2 L)} {ω : T2 L → Label (T2 L)}
    {M : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ)} (hM : FlipMap δ b Cb l v Y ω M) (f : T2 L → ℂ)
    (hf : ∀ y, Flipped l v ω y → f y = 0) (D x : T2 L) (hx : cellIdx l v x = D) : M (cut l v D f) x = M f x := by
  have h := map_zero_cell hM (f - cut l v D f) (fun y hy => by
    rw [Pi.sub_apply, hf y hy, cut_flip l v D ω f hf y hy, sub_zero]) x (fun z hz => by
    rw [Pi.sub_apply, cut_in l v D f z (hz.trans hx), sub_self])
  rw [map_sub, Pi.sub_apply] at h
  exact (sub_eq_zero.1 h).symm

private lemma free_cut (l : ℕ) (v D : T2 L) (ω : T2 L → Label (T2 L)) (f : T2 L → ℂ) :
    freeE l v ω (cut l v D f) = ∑ a, ∑ x, if cellIdx l v x = D then
      (if freeBond l v ω a x then ‖f (x + ee a) - f x‖ ^ 2 else 0) else 0 := by
  unfold freeE
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases hb : freeBond l v ω a x
  · have hs : cellIdx l v x = cellIdx l v (x + ee a) := hb.1
    by_cases hx : cellIdx l v x = D
    · rw [ite_eq_left hb, ite_eq_left hx, ite_eq_left hb, cut_in l v D f x hx, cut_in l v D f _ (hs.symm.trans hx)]
    · rw [ite_eq_left hb, ite_eq_right hx, cut_out l v D f x hx, cut_out l v D f _ fun h => hx (hs.trans h)]
      simp
  · rw [ite_eq_right hb, ite_eq_right hb, ite_self]

/-- The energy in one cell. -/
private lemma energy_cell {δ : ℝ} {b : ℕ} {Cb : ℝ} {l : ℕ} {v : T2 L} {Y : Finset (T2 L)} {ω : T2 L → Label (T2 L)}
    {M : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ)} (hM : FlipMap δ b Cb l v Y ω M) (hδ1 : δ ≤ 1 / 2) (hb : 1 ≤ b) (f : T2 L → ℂ)
    (hf : ∀ y, Flipped l v ω y → f y = 0) (D : T2 L) :
    ∑ a, ∑ x, (if cellIdx l v x = D then (if StarB b l v Y ω a x then ‖M f (x + ee a) - M f x‖ ^ 2 else 0) else 0) ≤
      2 * ∑ a, ∑ x, if cellIdx l v x = D then
        (if freeBond l v ω a x then ‖f (x + ee a) - f x‖ ^ 2 else 0) else 0 := by
  have h1 : ∑ a, ∑ x, (if cellIdx l v x = D then (if StarB b l v Y ω a x then ‖M f (x + ee a) - M f x‖ ^ 2 else 0) else 0) ≤
      freeStarE b l v Y ω (M (cut l v D f)) := by
    unfold freeStarE
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => ?_
    by_cases hx : cellIdx l v x = D
    · by_cases hs : StarB b l v Y ω a x
      · have hs' := hs
        unfold StarB at hs'
        have hy : cellIdx l v (x + ee a) = D := (star_same b hb l v Y ω a x hs).symm.trans hx
        rw [ite_eq_left hx, ite_eq_left hs, ite_eq_left hs', map_cut hM f hf D x hx, map_cut hM f hf D _ hy]
      · rw [ite_eq_left hx, ite_eq_right hs]
        split_ifs <;> positivity
    · rw [ite_eq_right hx]
      split_ifs <;> positivity
  have h2 := hM.energy (cut l v D f) (cut_flip l v D ω f hf)
  rw [← free_cut l v D ω f]
  have h3 : 0 ≤ dipE b l v Y ω (cut l v D f) := by
    unfold dipE
    refine Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact Finset.sum_nonneg fun a _ => by positivity
    · exact le_rfl
  have h4 : 0 ≤ freeStarE b l v Y ω (M (cut l v D f)) := by
    unfold freeStarE
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => ?_
    split_ifs <;> positivity
  have hk : 0 ≤ kap0 := by
    unfold kap0
    norm_num
  have h5 : 0 ≤ (1 - δ) * kap0 * dipE b l v Y ω (cut l v D f) := mul_nonneg (mul_nonneg (by linarith) hk) h3
  have h6 : 0 ≤ (1 / 2 - δ) * freeStarE b l v Y ω (M (cut l v D f)) := mul_nonneg (by linarith) h4
  have h7 : (1 - δ) * freeStarE b l v Y ω (M (cut l v D f)) = (1 / 2 - δ) * freeStarE b l v Y ω (M (cut l v D f)) +
      1 / 2 * freeStarE b l v Y ω (M (cut l v D f)) := by ring
  linarith

private lemma cubes_free (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (β : T2 L → ℂ) :
    ∑ y, (if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ a, ∑ x, (if Near b y x ∧ Near b y (x + ee a) ∧
      freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) else 0) ≤ freeE l v ω β := by
  have h1 : ∀ y, (if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ a, ∑ x, (if Near b y x ∧ Near b y (x + ee a) ∧
      freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) else 0) =
      ∑ a, (if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ x, (if Near b y x ∧ Near b y (x + ee a) then
        (if freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) else 0) else 0) := by
    intro y
    by_cases h : Flipped l v ω y ∧ Isolated b l v Y ω y
    · simp only [ite_eq_left h, ite_and]
    · simp only [ite_eq_right h, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
  unfold freeE
  refine Finset.sum_le_sum fun a _ => ?_
  exact cubes_sum_le b l v Y ω (fun x => if freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0)
    (fun x => by split_ifs <;> positivity) (fun y x => Near b y x ∧ Near b y (x + ee a)) fun y x h => h.1

/-- The size in one cell. -/
private lemma size_cell {δ : ℝ} {b : ℕ} {Cb : ℝ} {l : ℕ} {v : T2 L} {Y : Finset (T2 L)} {ω : T2 L → Label (T2 L)}
    {M : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ)} (hM : FlipMap δ b Cb l v Y ω M) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hb : 1 ≤ b)
    (hCb : 0 ≤ Cb) (f : T2 L → ℂ) (hf : ∀ y, Flipped l v ω y → f y = 0) (D : T2 L) :
    ∑ x, (if cellIdx l v x = D then ‖M f x‖ ^ 2 else 0) ≤ 3 * ∑ x, (if cellIdx l v x = D then ‖f x‖ ^ 2 else 0) +
      2 * Cb * ∑ a, ∑ x, if cellIdx l v x = D then
        (if freeBond l v ω a x then ‖f (x + ee a) - f x‖ ^ 2 else 0) else 0 := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hdb : δ / b ≤ 1 / 2 := (div_le_self hδ.le hb1).trans hδ1
  have hdb0 : 0 ≤ δ / b := div_nonneg hδ.le (by linarith)
  rw [← free_cut l v D ω f]
  have hA : ∑ x, (if cellIdx l v x = D then ‖f x‖ ^ 2 else 0) = ∑ x, ‖cut l v D f x‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : cellIdx l v x = D
    · rw [ite_eq_left hx, cut_in l v D f x hx]
    · rw [ite_eq_right hx, cut_out l v D f x hx]
      simp
  rw [hA]
  have h1 := cubes_total b l v Y ω (fun x => ‖M (cut l v D f) x - cut l v D f x‖ ^ 2) (fun x => ‖cut l v D f x‖ ^ 2)
    (fun y => ∑ a, ∑ x, if Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x then
      ‖cut l v D f (x + ee a) - cut l v D f x‖ ^ 2 else 0)
    hdb0 hCb (fun x => sq_nonneg _) (fun x => sq_nonneg _)
    (fun x hx => by
      obtain ⟨y, h1, h2, h3⟩ := hM.near (cut l v D f) x fun h => hx (by simp [h])
      exact ⟨y, h1, h2, near_mono' (by omega) h3⟩)
    (hM.cube (cut l v D f) (cut_flip l v D ω f hf)) (cubes_free b l v Y ω (cut l v D f))
  have h2 : ∑ x, (if cellIdx l v x = D then ‖M f x‖ ^ 2 else 0) ≤
      2 * ∑ x, ‖cut l v D f x‖ ^ 2 + 2 * ∑ x, ‖M (cut l v D f) x - cut l v D f x‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : cellIdx l v x = D
    · rw [ite_eq_left hx, ← map_cut hM f hf D x hx]
      have h3 := sq_split 1 one_pos (M (cut l v D f) x) (cut l v D f x)
      linarith
    · rw [ite_eq_right hx]
      positivity
  have h4 : 0 ≤ ∑ x, ‖cut l v D f x‖ ^ 2 := Finset.sum_nonneg fun x _ => by positivity
  have h5 : δ / b * ∑ x, ‖cut l v D f x‖ ^ 2 ≤ 1 / 2 * ∑ x, ‖cut l v D f x‖ ^ 2 := mul_le_mul_of_nonneg_right hdb h4
  have h6 : 2 * Cb * freeE l v ω (cut l v D f) = 2 * (Cb * freeE l v ω (cut l v D f)) := by ring
  rw [h6]
  linarith

/-- A sum over the sites is a sum over the cells. -/
private lemma by_cell (c : T2 L → T2 L) (F : T2 L → T2 L → ℝ) :
    ∑ x, F (c x) x = ∑ D, ∑ x, if c x = D then F D x else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

private lemma by_cell2 (c : T2 L → T2 L) (F : Fin 2 → T2 L → T2 L → ℝ) :
    ∑ a, ∑ x, F a (c x) x = ∑ D, ∑ a, ∑ x, if c x = D then F a D x else 0 := by
  rw [Finset.sum_comm (s := (Finset.univ : Finset (T2 L))) (t := (Finset.univ : Finset (Fin 2)))]
  exact Finset.sum_congr rfl fun a _ => by_cell c (F a)

private lemma size_nbr {δ : ℝ} {b : ℕ} {Cb : ℝ} {l : ℕ} {v : T2 L} {Y : Finset (T2 L)} {ω : T2 L → Label (T2 L)}
    {M : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ)} (hM : FlipMap δ b Cb l v Y ω M) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hb : 1 ≤ b)
    (hCb : 0 ≤ Cb) (N : T2 L → T2 L → ℂ) (hN : ∀ I y, Flipped l v ω y → N I y = 0) (k : Option (Fin 2 × Bool)) :
    ∑ x, (if Calm l v Y ω (nbr l (cellIdx l v x) k) then ‖M (N (nbr l (cellIdx l v x) k)) x‖ ^ 2 else 0) ≤
      3 * ∑ x, (if Calm l v Y ω (nbr l (cellIdx l v x) k) then ‖N (nbr l (cellIdx l v x) k) x‖ ^ 2 else 0) +
      2 * Cb * ∑ a, ∑ x, (if Calm l v Y ω (nbr l (cellIdx l v x) k) ∧ freeBond l v ω a x then
        ‖N (nbr l (cellIdx l v x) k) (x + ee a) - N (nbr l (cellIdx l v x) k) x‖ ^ 2 else 0) := by
  rw [by_cell (cellIdx l v) (fun D x => if Calm l v Y ω (nbr l D k) then ‖M (N (nbr l D k)) x‖ ^ 2 else 0),
    by_cell (cellIdx l v) (fun D x => if Calm l v Y ω (nbr l D k) then ‖N (nbr l D k) x‖ ^ 2 else 0),
    by_cell2 (cellIdx l v) (fun a D x => if Calm l v Y ω (nbr l D k) ∧ freeBond l v ω a x then
      ‖N (nbr l D k) (x + ee a) - N (nbr l D k) x‖ ^ 2 else 0),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun D _ => ?_
  by_cases hc : Calm l v Y ω (nbr l D k)
  · have h := size_cell hM hδ hδ1 hb hCb (N (nbr l D k)) (hN _) D
    simp only [ite_and, ite_eq_left hc]
    exact h
  · simp only [ite_and, ite_eq_right hc, ite_self, Finset.sum_const_zero, mul_zero, add_zero, le_refl]

private lemma energy_nbr {δ : ℝ} {b : ℕ} {Cb : ℝ} {l : ℕ} {v : T2 L} {Y : Finset (T2 L)} {ω : T2 L → Label (T2 L)}
    {M : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ)} (hM : FlipMap δ b Cb l v Y ω M) (hδ1 : δ ≤ 1 / 2) (hb : 1 ≤ b)
    (N : T2 L → T2 L → ℂ) (hN : ∀ I y, Flipped l v ω y → N I y = 0) (k : Option (Fin 2 × Bool)) :
    ∑ a, ∑ x, (if Calm l v Y ω (nbr l (cellIdx l v x) k) ∧ StarB b l v Y ω a x then
        ‖M (N (nbr l (cellIdx l v x) k)) (x + ee a) - M (N (nbr l (cellIdx l v x) k)) x‖ ^ 2 else 0) ≤
      2 * ∑ a, ∑ x, (if Calm l v Y ω (nbr l (cellIdx l v x) k) ∧ freeBond l v ω a x then
        ‖N (nbr l (cellIdx l v x) k) (x + ee a) - N (nbr l (cellIdx l v x) k) x‖ ^ 2 else 0) := by
  rw [by_cell2 (cellIdx l v) (fun a D x => if Calm l v Y ω (nbr l D k) ∧ StarB b l v Y ω a x then
      ‖M (N (nbr l D k)) (x + ee a) - M (N (nbr l D k)) x‖ ^ 2 else 0),
    by_cell2 (cellIdx l v) (fun a D x => if Calm l v Y ω (nbr l D k) ∧ freeBond l v ω a x then
      ‖N (nbr l D k) (x + ee a) - N (nbr l D k) x‖ ^ 2 else 0), Finset.mul_sum]
  refine Finset.sum_le_sum fun D _ => ?_
  by_cases hc : Calm l v Y ω (nbr l D k)
  · have h := energy_cell hM hδ1 hb (N (nbr l D k)) (hN _) D
    simp only [ite_and, ite_eq_left hc]
    exact h
  · simp only [ite_and, ite_eq_right hc, ite_self, Finset.sum_const_zero, mul_zero, le_refl]

private lemma first_sum {δ : ℝ} {b : ℕ} {Cb κ : ℝ} {l : ℕ} {v : T2 L} {Y : Finset (T2 L)} {ω : T2 L → Label (T2 L)}
    {M : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ)} (hM : FlipMap δ b Cb l v Y ω M) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hb : 1 ≤ b)
    (hCb : 0 ≤ Cb) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 8) (hl : 5 ≤ l) (hL : 2 * l ≤ L) (N : T2 L → T2 L → ℂ)
    (hN : ∀ I y, Flipped l v ω y → N I y = 0) :
    (∑ a, ∑ x, ∑ e : Bool, if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) then
      ‖M (N (wallCell l v a x e)) x‖ ^ 2 else 0) ≤ 12 * rawSize l v Y ω N + 8 * Cb * rawFree l v Y ω N := by
  have h1 : ∀ (a : Fin 2) (x : T2 L) (e : Bool),
      (if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) then
        ‖M (N (wallCell l v a x e)) x‖ ^ 2 else 0) ≤
      ∑ k, (if Calm l v Y ω (nbr l (cellIdx l v x) k) then ‖M (N (nbr l (cellIdx l v x) k)) x‖ ^ 2 else 0) := by
    intro a x e
    have h0 : ∀ k, 0 ≤ (if Calm l v Y ω (nbr l (cellIdx l v x) k) then ‖M (N (nbr l (cellIdx l v x) k)) x‖ ^ 2 else 0) := by
      intro k
      split_ifs <;> positivity
    by_cases h : WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true)
    · rw [ite_eq_left h]
      have hc := weak_calm hκ hκ1 hl v Y ω a x h e
      obtain ⟨k, hk⟩ := wall_nbr l (by omega) hL v a x e
      rw [hk] at hc ⊢
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ k))
      rw [ite_eq_left hc]
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun k _ => h0 k
  have h2 := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Option (Fin 2 × Bool)))) =>
    size_nbr hM hδ hδ1 hb hCb N hN k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have hS : rawSize l v Y ω N = ∑ k, ∑ x, (if Calm l v Y ω (nbr l (cellIdx l v x) k) then
      ‖N (nbr l (cellIdx l v x) k) x‖ ^ 2 else 0) := by
    unfold rawSize
    exact Finset.sum_comm
  have hF : rawFree l v Y ω N = ∑ k, ∑ a, ∑ x, (if Calm l v Y ω (nbr l (cellIdx l v x) k) ∧ freeBond l v ω a x then
      ‖N (nbr l (cellIdx l v x) k) (x + ee a) - N (nbr l (cellIdx l v x) k) x‖ ^ 2 else 0) := by
    unfold rawFree
    refine Eq.trans ?_ Finset.sum_comm
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [← hS, ← hF, Finset.sum_comm] at h2
  have h3 : ∀ S : T2 L → ℝ, ∑ _a : Fin 2, ∑ x, ∑ _e : Bool, S x = 4 * ∑ x, S x := by
    intro S
    simp only [Fin.sum_univ_two, Fintype.sum_bool, Finset.sum_add_distrib]
    ring
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e _ => h1 a x e).trans ?_
  rw [h3]
  linarith

private lemma second_sum {δ : ℝ} {b : ℕ} {Cb κ : ℝ} {l : ℕ} {v : T2 L} {Y : Finset (T2 L)} {ω : T2 L → Label (T2 L)}
    {M : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ)} (hM : FlipMap δ b Cb l v Y ω M) (hδ1 : δ ≤ 1 / 2) (hb : 1 ≤ b)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 8) (hl : 5 ≤ l) (hL : 2 * l ≤ L) (N : T2 L → T2 L → ℂ)
    (hN : ∀ I y, Flipped l v ω y → N I y = 0) :
    (∑ a, ∑ x, ∑ e : Bool, if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) ∧ StarB b l v Y ω a x then
      ‖M (N (wallCell l v a x e)) (x + ee a) - M (N (wallCell l v a x e)) x‖ ^ 2 else 0) ≤ 4 * rawFree l v Y ω N := by
  have h1 : ∀ (a : Fin 2) (x : T2 L) (e : Bool),
      (if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) ∧ StarB b l v Y ω a x then
        ‖M (N (wallCell l v a x e)) (x + ee a) - M (N (wallCell l v a x e)) x‖ ^ 2 else 0) ≤
      ∑ k, (if Calm l v Y ω (nbr l (cellIdx l v x) k) ∧ StarB b l v Y ω a x then
        ‖M (N (nbr l (cellIdx l v x) k)) (x + ee a) - M (N (nbr l (cellIdx l v x) k)) x‖ ^ 2 else 0) := by
    intro a x e
    have h0 : ∀ k, 0 ≤ (if Calm l v Y ω (nbr l (cellIdx l v x) k) ∧ StarB b l v Y ω a x then
        ‖M (N (nbr l (cellIdx l v x) k)) (x + ee a) - M (N (nbr l (cellIdx l v x) k)) x‖ ^ 2 else 0) := by
      intro k
      split_ifs <;> positivity
    by_cases h : WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) ∧ StarB b l v Y ω a x
    · rw [ite_eq_left h]
      have hc := weak_calm hκ hκ1 hl v Y ω a x h.1 e
      obtain ⟨k, hk⟩ := wall_nbr l (by omega) hL v a x e
      rw [hk] at hc ⊢
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ k))
      rw [ite_eq_left ⟨hc, h.2⟩]
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun k _ => h0 k
  have h2 := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Option (Fin 2 × Bool)))) =>
    energy_nbr hM hδ1 hb N hN k
  rw [← Finset.mul_sum] at h2
  have hF : ∀ G : Fin 2 → T2 L → Option (Fin 2 × Bool) → ℝ, ∑ a, ∑ x, ∑ k, G a x k = ∑ k, ∑ a, ∑ x, G a x k := by
    intro G
    refine Eq.trans ?_ Finset.sum_comm
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hR : rawFree l v Y ω N = ∑ k, ∑ a, ∑ x, (if Calm l v Y ω (nbr l (cellIdx l v x) k) ∧ freeBond l v ω a x then
      ‖N (nbr l (cellIdx l v x) k) (x + ee a) - N (nbr l (cellIdx l v x) k) x‖ ^ 2 else 0) := by
    unfold rawFree
    exact hF _
  rw [← hR, ← hF fun a x k => if Calm l v Y ω (nbr l (cellIdx l v x) k) ∧ StarB b l v Y ω a x then
        ‖M (N (nbr l (cellIdx l v x) k)) (x + ee a) - M (N (nbr l (cellIdx l v x) k)) x‖ ^ 2 else 0] at h2
  have h3 : ∀ S : Fin 2 → T2 L → ℝ, ∑ a, ∑ x, ∑ _e : Bool, S a x = 2 * ∑ a, ∑ x, S a x := by
    intro S
    simp only [Fintype.sum_bool, Finset.sum_add_distrib]
    ring
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e _ => h1 a x e).trans ?_
  rw [h3]
  linarith

private lemma third_sum {δ : ℝ} {b : ℕ} {Cb κ : ℝ} {l : ℕ} {v : T2 L} {Y : Finset (T2 L)} {ω : T2 L → Label (T2 L)}
    {M : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ)} (hM : FlipMap δ b Cb l v Y ω M) (hb : 1 ≤ b) (N : T2 L → T2 L → ℂ) :
    (∑ a, ∑ x, ∑ e : Bool, if WeakB κ l v Y ω a x then
      ‖M (N (cellIdx l v (if e then x + ee a else x))) (x + ee a) -
        bondPhase l v ω a x * M (N (cellIdx l v (if e then x + ee a else x))) x‖ ^ 2 else 0) = rawWeak κ l v Y ω N := by
  unfold rawWeak
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => ?_
  by_cases h : WeakB κ l v Y ω a x
  · obtain ⟨h1, h2⟩ := weak_end b hb κ l v Y ω (N (cellIdx l v (if e then x + ee a else x)))
      (M (N (cellIdx l v (if e then x + ee a else x)))) (fun z hz => hM.near _ z hz) a x h
    rw [ite_eq_left h, ite_eq_left h, h1, h2]
  · rw [ite_eq_right h, ite_eq_right h]

end Cells

/-- The noise of the functions `M N_D` is bounded by the three sums for the functions `N_D`. -/
theorem noise_step {L : ℕ} [NeZero L] (δ : ℝ) (b : ℕ) (Cb κ : ℝ) (l s₀ : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L))
    (M : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ)) (hM : FlipMap δ b Cb l v Y ω M) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hb : 1 ≤ b) (hCb : 0 ≤ Cb)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 8) (hl : 5 ≤ l) (hL : 2 * l ≤ L) (N : T2 L → T2 L → ℂ) (hN : ∀ I y, Flipped l v ω y → N I y = 0) :
    noiseSum b κ l s₀ v Y ω (fun I => M (N I)) ≤
      1 / ((s₀ : ℝ) * l) * (12 * rawSize l v Y ω N + 8 * Cb * rawFree l v Y ω N) + 4 * rawFree l v Y ω N +
        1 / (l : ℝ) * rawWeak κ l v Y ω N := by
  have h1 := first_sum hM hδ hδ1 hb hCb hκ hκ1 hl hL N hN
  have h2 := second_sum hM hδ1 hb hκ hκ1 hl hL N hN
  have h3 := third_sum (κ := κ) hM hb N
  have h0 : 0 ≤ 1 / ((s₀ : ℝ) * l) := by positivity
  unfold noiseSum
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 h0) h2) (le_of_eq (congrArg (fun t => 1 / (l : ℝ) * t) h3))

end HubbardPlane
