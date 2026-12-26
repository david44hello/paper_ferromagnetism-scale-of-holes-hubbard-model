-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Flip.Isolate
public import HubbardPlane.Body.Coord

/-! # Isolated flipped sites, marks, and sums over the cubes around them (Appendix A.7, Step 1) -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body

variable {L : ℕ} [NeZero L]

/-- The dropped bonds without the bonds at isolated flipped sites. -/
def DropS (b : ℕ) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L) : Prop :=
  DropB κ l v Y ω a x ∧ ¬(Flipped l v ω x ∧ Isolated b l v Y ω x) ∧
    ¬(Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a))

/-- The function `M` differs from `β` only near isolated flipped sites. -/
def NearFlips (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (β M : T2 L → ℂ) : Prop :=
  ∀ x, M x ≠ β x → ∃ y, Flipped l v ω y ∧ Isolated b l v Y ω y ∧ Near (b - 1) y x

omit [NeZero L] in
theorem near_mono' {r r' : ℕ} (h : r ≤ r') {x y : T2 L} (hn : Near r x y) : Near r' x y := by
  obtain ⟨u, hu, rfl⟩ := hn
  exact ⟨u, fun j => (hu j).trans (by exact_mod_cast h), rfl⟩

omit [NeZero L] in
theorem near_add {r : ℕ} {y x : T2 L} (hn : Near r y x) (a : Fin 2) : Near (r + 1) y (x + ee a) := by
  obtain ⟨u, hu, rfl⟩ := hn
  refine ⟨fun j => u j + (if j = a then 1 else 0), fun j => ?_, ?_⟩
  · have := abs_le.1 (hu j)
    push_cast
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  · funext j
    by_cases hj : j = a
    · subst hj; simp [add_assoc]
    · simp [hj]

omit [NeZero L] in
theorem near_sub {r : ℕ} {y x : T2 L} (hn : Near r y x) (a : Fin 2) : Near (r + 1) y (x - ee a) := by
  obtain ⟨u, hu, rfl⟩ := hn
  refine ⟨fun j => u j - (if j = a then 1 else 0), fun j => ?_, ?_⟩
  · have := abs_le.1 (hu j)
    push_cast
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  · funext j
    by_cases hj : j = a
    · subst hj; simp [add_sub_assoc]
    · simp [hj]

omit [NeZero L] in
theorem near_self (r : ℕ) (y : T2 L) : Near r y y := ⟨fun _ => 0, by simp, by funext j; simp⟩

omit [NeZero L] in
theorem near_both {r : ℕ} {x y y' : T2 L} (h : Near r y x) (h' : Near r y' x) : Near (2 * r) y y' := by
  obtain ⟨u, hu, hx⟩ := h
  obtain ⟨u', hu', hx'⟩ := h'
  refine ⟨fun j => u j - u' j, fun j => ?_, ?_⟩
  · have h1 := abs_le.1 (hu j)
    have h2 := abs_le.1 (hu' j)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · funext j
    have h1 := congrFun hx j
    have h2 := congrFun hx' j
    simp only [Pi.add_apply] at h1 h2
    simp only [Pi.add_apply, Int.cast_sub]
    rw [h1] at h2
    linear_combination -h2

omit [NeZero L] in
/-- At the ends of weak bonds `M = β`. -/
theorem weak_end (b : ℕ) (hb : 1 ≤ b) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L))
    (β M : T2 L → ℂ) (hM : NearFlips b l v Y ω β M) (a : Fin 2) (x : T2 L) (h : WeakB κ l v Y ω a x) :
    M x = β x ∧ M (x + ee a) = β (x + ee a) := by
  constructor
  · by_contra hne
    obtain ⟨y, -, hi, hn⟩ := hM _ hne
    have h1 := (hi x (near_mono' (by omega) hn)).1
    have h2 := (hi (x + ee a) (near_mono' (by omega) (near_add hn a))).1
    exact h.1 (h1.trans h2.symm)
  · by_contra hne
    obtain ⟨y, -, hi, hn⟩ := hM _ hne
    have h1 := (hi _ (near_mono' (by omega) hn)).1
    have h2 := near_sub hn a
    rw [add_sub_cancel_right] at h2
    have h3 := (hi x (near_mono' (by omega) h2)).1
    exact h.1 (h3.trans h1.symm)

omit [NeZero L] in
/-- The ends of dropped bonds with `M ≠ 0` are marked, and `M = β` there. -/
theorem drop_end (b : ℕ) (hb : 1 ≤ b) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L))
    (β M : T2 L → ℂ) (hβ : ∀ y, Flipped l v ω y → β y = 0) (hM : NearFlips b l v Y ω β M) (a : Fin 2) (x : T2 L)
    (h : DropS b κ l v Y ω a x ∨ DropS b κ l v Y ω a (x - ee a)) (h0 : M x ≠ 0) : Marked b κ l v Y ω x ∧ M x = β x := by
  have hiso : ¬(Flipped l v ω x ∧ Isolated b l v Y ω x) := by
    rcases h with h | h
    · exact h.2.1
    · have := h.2.2
      rwa [sub_add_cancel] at this
  have hxf : ¬Flipped l v ω x := by
    intro hf
    by_cases hne : M x = β x
    · exact h0 (hne.trans (hβ x hf))
    · obtain ⟨y, hyf, hi, hn⟩ := hM _ hne
      by_cases hxy : x = y
      · subst hxy
        exact hiso ⟨hyf, hi⟩
      · exact (hi x (near_mono' (by omega) hn)).2.2 hxy hf
  have hfree : ∀ y z : T2 L, Isolated b l v Y ω y → Near (b - 1) y x → Near b y z → z ≠ y →
      cellIdx l v x = cellIdx l v z ∧ ¬Flipped l v ω z := by
    intro y z hi hn hz hzy
    have h1 := hi x (near_mono' (by omega) hn)
    have h2 := hi z (near_mono' (by omega) hz)
    exact ⟨h1.1.trans h2.1.symm, h2.2.2 hzy⟩
  refine ⟨⟨hxf, a, h.imp (fun h => ⟨h.1, h.2.2⟩) (fun h => ⟨h.1, h.2.1⟩)⟩, ?_⟩
  by_contra hne
  obtain ⟨y, hyf, hi, hn⟩ := hM _ hne
  rcases h with h | h
  · have hz : Near b y (x + ee a) := near_mono' (by omega) (near_add hn a)
    by_cases hzy : x + ee a = y
    · exact h.2.2 (hzy ▸ ⟨hyf, hi⟩)
    · obtain ⟨h1, h2⟩ := hfree y _ hi hn hz hzy
      refine h.1.1 ⟨h1, hxf, ?_⟩
      have h3 := h2
      unfold Flipped at h3
      rwa [← h1] at h3
  · have hz : Near b y (x - ee a) := near_mono' (by omega) (near_sub hn a)
    by_cases hzy : x - ee a = y
    · exact h.2.1 (hzy ▸ ⟨hyf, hi⟩)
    · obtain ⟨h1, h2⟩ := hfree y _ hi hn hz hzy
      refine h.1.1 ⟨?_, h2, ?_⟩
      · change cellIdx l v (x - ee a) = cellIdx l v (x - ee a + ee a)
        rw [sub_add_cancel, h1]
      · change x - ee a + ee a ∉ _
        rw [sub_add_cancel, ← h1]
        exact hxf

omit [NeZero L] in
/-- Every bond is weak, dropped, or one of the bonds in `freeStarE`, and only one of these. -/
theorem bond_cases (b : ℕ) (hb : 1 ≤ b) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (x : T2 L) : ¬(WeakB κ l v Y ω a x ∧ DropS b κ l v Y ω a x) ∧
      (¬WeakB κ l v Y ω a x → ¬DropS b κ l v Y ω a x →
        (freeBond l v ω a x ∨ (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
          (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a))) ∧ cellIdx l v x = cellIdx l v (x + ee a)) := by
  refine ⟨fun h => h.2.1.2 h.1, fun hw hd => ?_⟩
  have h1 : freeBond l v ω a x ∨ (Flipped l v ω x ∧ Isolated b l v Y ω x) ∨
      (Flipped l v ω (x + ee a) ∧ Isolated b l v Y ω (x + ee a)) := by
    by_contra hcon
    push Not at hcon
    exact hd ⟨⟨hcon.1, hw⟩, fun h => hcon.2.1 h.1 h.2, fun h => hcon.2.2 h.1 h.2⟩
  refine ⟨h1, ?_⟩
  rcases h1 with h | h | h
  · exact h.1
  · exact ((h.2 _ (near_mono' (by omega) (near_add (near_self 0 x) a))).1).symm
  · have h2 := near_sub (near_self 0 (x + ee a)) a
    rw [add_sub_cancel_right] at h2
    exact (h.2 _ (near_mono' (by omega) h2)).1

open Classical in
/-- The cubes around the isolated flipped sites are disjoint. -/
theorem cubes_sum_le (b : ℕ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (f : T2 L → ℝ)
    (hf : ∀ x, 0 ≤ f x) (p : T2 L → T2 L → Prop) [∀ y x, Decidable (p y x)] (hp : ∀ y x, p y x → Near b y x) :
    ∑ y, (if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ x, (if p y x then f x else 0) else 0) ≤ ∑ x, f x := by
  have h1 : ∀ y, (if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ x, (if p y x then f x else 0) else 0) =
      ∑ x, (if (Flipped l v ω y ∧ Isolated b l v Y ω y) ∧ p y x then f x else 0) := by
    intro y
    by_cases h : Flipped l v ω y ∧ Isolated b l v Y ω y <;> simp [h]
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : ∃ y, (Flipped l v ω y ∧ Isolated b l v Y ω y) ∧ p y x
  · obtain ⟨y, hy, hpy⟩ := hx
    rw [Finset.sum_eq_single y]
    · rw [ite_eq_left ⟨hy, hpy⟩]
    · intro y' _ hne
      refine ite_eq_right fun h => ?_
      exact (hy.2 y' (near_both (hp y x hpy) (hp y' x h.2))).2.2 hne h.1.1
    · exact fun h => absurd (Finset.mem_univ y) h
  · push Not at hx
    refine (Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hx y h.1 h.2).trans_le (hf x)

open Classical in
theorem cubes_cover (b : ℕ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (f : T2 L → ℝ)
    (hf : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≠ 0 → ∃ y, Flipped l v ω y ∧ Isolated b l v Y ω y ∧ Near b y x) :
    ∑ x, f x ≤ ∑ y, (if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ x, (if Near b y x then f x else 0) else 0) := by
  have h1 : ∀ y, (if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ x, (if Near b y x then f x else 0) else 0) =
      ∑ x, (if (Flipped l v ω y ∧ Isolated b l v Y ω y) ∧ Near b y x then f x else 0) := by
    intro y
    by_cases h : Flipped l v ω y ∧ Isolated b l v Y ω y <;> simp [h]
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  have h0 : ∀ y, 0 ≤ (if (Flipped l v ω y ∧ Isolated b l v Y ω y) ∧ Near b y x then f x else 0) := by
    intro y
    split_ifs
    · exact hf x
    · exact le_rfl
  by_cases hx : f x = 0
  · rw [hx]
    exact Finset.sum_nonneg fun y _ => by simp
  · obtain ⟨y, h2, h3, h4⟩ := h x hx
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun y _ => h0 y) (Finset.mem_univ y))
    rw [ite_eq_left ⟨⟨h2, h3⟩, h4⟩]

theorem ite_sum_le {ι : Type*} [Fintype ι] (q : ι → Prop) [DecidablePred q] (s t u : ι → ℝ) (A B : ℝ)
    (h : ∀ y, q y → s y ≤ A * t y + B * u y) :
    ∑ y, (if q y then s y else 0) ≤ A * ∑ y, (if q y then t y else 0) + B * ∑ y, (if q y then u y else 0) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : q y
  · simpa [hy] using h y hy
  · simp [hy]

open Classical in
theorem cubes_total (b : ℕ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (f g e : T2 L → ℝ)
    {A B E : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hc : ∀ x, f x ≠ 0 → ∃ y, Flipped l v ω y ∧ Isolated b l v Y ω y ∧ Near b y x)
    (h : ∀ y, Flipped l v ω y → Isolated b l v Y ω y →
      ∑ x, (if Near b y x then f x else 0) ≤ A * ∑ x, (if Near b y x then g x else 0) + B * e y)
    (he : ∑ y, (if Flipped l v ω y ∧ Isolated b l v Y ω y then e y else 0) ≤ E) : ∑ x, f x ≤ A * ∑ x, g x + B * E := by
  have h1 := cubes_cover b l v Y ω f hf hc
  have h2 := ite_sum_le (fun y => Flipped l v ω y ∧ Isolated b l v Y ω y) (fun y => ∑ x, (if Near b y x then f x else 0))
    (fun y => ∑ x, (if Near b y x then g x else 0)) e A B fun y hy => h y hy.1 hy.2
  have h3 := cubes_sum_le b l v Y ω g hg (Near b) fun y x h => h
  exact h1.trans (h2.trans (add_le_add (mul_le_mul_of_nonneg_left h3 hA) (mul_le_mul_of_nonneg_left he hB)))

theorem free_arith {δ X D E : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 8) (hE : 0 ≤ E)
    (h : (1 - δ ^ 2) * X + (1 - δ ^ 2) * kap0 * D ≤ E) : (1 - δ) * X + δ / 4 * E ≤ E - (1 - δ) * kap0 * D := by
  have h1 : (1 + δ) * ((1 - δ) * X + (1 - δ) * kap0 * D) ≤ (1 + δ) * ((1 - δ / 4) * E) := by
    have h2 : E ≤ (1 + δ) * (1 - δ / 4) * E := le_mul_of_one_le_left hE (by nlinarith)
    linarith
  have h3 := le_of_mul_le_mul_left h1 (by linarith)
  linarith

theorem sq_split (δ : ℝ) (hδ : 0 < δ) (m c : ℂ) : ‖m‖ ^ 2 ≤ (1 + δ) * ‖c‖ ^ 2 + (1 + 1 / δ) * ‖m - c‖ ^ 2 := by
  have h1 : ‖m‖ ≤ ‖c‖ + ‖m - c‖ := by
    calc ‖m‖ = ‖c + (m - c)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  have h2 : ‖m‖ ^ 2 ≤ (‖c‖ + ‖m - c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : 0 ≤ (δ * ‖c‖ - ‖m - c‖) ^ 2 / δ := by positivity
  have h4 : (δ * ‖c‖ - ‖m - c‖) ^ 2 / δ = δ * ‖c‖ ^ 2 - 2 * ‖c‖ * ‖m - c‖ + 1 / δ * ‖m - c‖ ^ 2 := by
    field_simp
    ring
  rw [h4] at h3
  linarith

theorem freeE_nonneg (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (β : T2 L → ℂ) : 0 ≤ freeE l v ω β :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => by split_ifs <;> positivity

end HubbardPlane
