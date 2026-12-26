-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Jump.Site
public import HubbardTexture.Angle.Line
public import HubbardPlane.Jump.BadLines

/-! # The jumps at one wall -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture

variable {L : ℕ} [NeZero L]

/-! ### Definitions -/

open Classical in
/-- The term of `gradM` for the site `y` and the direction `a`. -/
def gradAt (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (y : T2 L) : ℝ :=
  if ¬Flipped l v ω y ∧ ¬Flipped l v ω (y + ee a) ∧ Isolated b l v Y ω y ∧ Isolated b l v Y ω (y + ee a) then
    ‖meanM l v Y g ω a (y + ee a) - meanM l v Y g ω a y‖ ^ 2 else 0

lemma gradAt_nonneg (b l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (a : Fin 2)
    (y : T2 L) : 0 ≤ gradAt b l v Y g ω a y := ite_nonneg' (sq_nonneg _)

/-- The weight of a site for the wall behind it. It increases linearly from `0` to `1` through the cell. -/
def wtR (b l : ℕ) (v : T2 L) (a : Fin 2) (x : T2 L) : ℝ :=
  if 2 * b ≤ cellPos l v a x ∧ cellPos l v a x + 2 * b + 1 < lenA l (cellIdx l v x) a then
    ((cellPos l v a x - 2 * b : ℕ) + 1 : ℝ) / ((lenA l (cellIdx l v x) a - 4 * b : ℕ) : ℝ) else 0

/-- The weight of a site for the wall before it. -/
def wtL (b l : ℕ) (v : T2 L) (a : Fin 2) (x : T2 L) : ℝ :=
  if 2 * b ≤ cellPos l v a x ∧ cellPos l v a x + 2 * b + 1 < lenA l (cellIdx l v x) a then
    (((lenA l (cellIdx l v x) a - 4 * b : ℕ) : ℝ) - 1 - (cellPos l v a x - 2 * b : ℕ)) /
      ((lenA l (cellIdx l v x) a - 4 * b : ℕ) : ℝ) else 0

/-- The two weights are nonnegative, and their sum is at most one. This is where the constant one comes from. -/
lemma weights (b l : ℕ) (v : T2 L) (a : Fin 2) (x : T2 L) :
    0 ≤ wtR b l v a x ∧ 0 ≤ wtL b l v a x ∧ wtR b l v a x + wtL b l v a x ≤ 1 := by
  unfold wtR wtL
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    set p := cellPos l v a x
    set n := lenA l (cellIdx l v x) a - 4 * b with hn
    obtain ⟨i, hi⟩ : ∃ i, i = p - 2 * b := ⟨_, rfl⟩
    have h3 : i + 1 < n := by omega
    rw [← hi]
    have h4 : (i : ℝ) + 1 < n := by exact_mod_cast h3
    have h5 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h6 : (0 : ℝ) < n := by linarith
    refine ⟨by positivity, div_nonneg (by linarith) h6.le, le_of_eq ?_⟩
    rw [← add_div, div_eq_one_iff_eq h6.ne']
    ring
  · norm_num

/-- The differences of the amplitude and of the uncertainties at two positions of the hole. -/
def movAt (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (ω : T2 L → Label (T2 L))
    (x : T2 L) : ℝ := κ ^ 2 * pairAt l v Y g ω x + noiseAt l v Y g a ω x

lemma movAt_nonneg {κ : ℝ} {l : ℕ} {v : T2 L} {Y : Finset (T2 L)} {g : T2 L → Cfg (T2 L) → ℂ} {a : Fin 2} {ω : T2 L → Label (T2 L)}
    (x : T2 L) : 0 ≤ movAt κ l v Y g a ω x :=
  add_nonneg (mul_nonneg (sq_nonneg κ) (pairAt_nonneg x)) (noiseAt_nonneg x)

/-- The density of all errors. -/
def dens (δ κ : ℝ) (l M : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (ω : T2 L → Label (T2 L))
    (s : T2 L) : ℝ :=
  1 / ((l : ℝ) ^ 3 * M) * movAt κ l v Y g a ω s +
    1 / ((l : ℝ) * M) * (singAt κ l M v Y g a ω s + dipAt l v Y g a ω s + crossAt κ l M v Y g a ω s) +
    1 / (l : ℝ) ^ 4 * meanAt κ l v Y g a ω s + 1 / (l : ℝ) ^ 6 * selfAt l v Y g a ω s +
    δ ^ 2 / (l : ℝ) ^ 4 * weightAt κ l v Y g ω s

lemma dens_nonneg (δ κ : ℝ) (l M : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2)
    (ω : T2 L → Label (T2 L)) (s : T2 L) : 0 ≤ dens δ κ l M v Y g a ω s := by
  have h1 := movAt_nonneg (κ := κ) (l := l) (v := v) (Y := Y) (g := g) (a := a) (ω := ω) s
  have h2 := singAt_nonneg (κ := κ) (l := l) (M := M) (v := v) (Y := Y) (g := g) (a := a) (ω := ω) s
  have h3 := dipAt_nonneg (l := l) (v := v) (Y := Y) (g := g) (a := a) (ω := ω) s
  have h4 := crossAt_nonneg (κ := κ) (l := l) (M := M) (v := v) (Y := Y) (g := g) (a := a) (ω := ω) s
  have h5 := meanAt_nonneg (κ := κ) (l := l) (v := v) (Y := Y) (g := g) (a := a) (ω := ω) s
  have h6 := selfAt_nonneg (l := l) (v := v) (Y := Y) (g := g) (a := a) (ω := ω) s
  have h7 := weightAt_nonneg (κ := κ) (l := l) (v := v) (Y := Y) (g := g) (ω := ω) s
  unfold dens
  positivity

/-! ### Elementary inequalities -/

/-- An average is at most the average of the squares. -/
lemma avg_sq' {ι : Type*} (T : Finset ι) (h : ι → ℂ) :
    ‖(∑ s ∈ T, h s) / (T.card : ℂ)‖ ^ 2 ≤ 1 / (T.card : ℝ) * ∑ s ∈ T, ‖h s‖ ^ 2 := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  have hc : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.2 hT
  have h1 : ‖∑ s ∈ T, h s‖ ^ 2 ≤ T.card * ∑ s ∈ T, ‖h s‖ ^ 2 := by
    calc ‖∑ s ∈ T, h s‖ ^ 2 ≤ (∑ s ∈ T, ‖h s‖) ^ 2 := by gcongr; exact norm_sum_le _ _
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  rw [norm_div, div_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine h1.trans (le_of_eq ?_)
  field_simp

/-- The norm of `p`, if `p + u m₁ + w m₂` is small on the average over `P`, and `T₁`, `T₂` are small. -/
lemma split_avg {ι : Type*} (P : Finset ι) (hP : P.Nonempty) (p u w T₁ T₂ : ℂ) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (m₁ m₂ : ι → ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖p‖ ^ 2 ≤ (1 + δ) * (‖(∑ s ∈ P, m₁ s) / (P.card : ℂ) - T₁‖ + ‖(∑ s ∈ P, m₂ s) / (P.card : ℂ) - T₂‖) ^ 2 +
      6 / δ * (‖T₁‖ ^ 2 + ‖T₂‖ ^ 2 + 1 / (P.card : ℝ) * ∑ s ∈ P, ‖p + u * m₁ s + w * m₂ s‖ ^ 2) := by
  have hc : (P.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hP).ne'
  set M₁ := (∑ s ∈ P, m₁ s) / (P.card : ℂ)
  set M₂ := (∑ s ∈ P, m₂ s) / (P.card : ℂ)
  have hD : (∑ s ∈ P, (p + u * m₁ s + w * m₂ s)) / (P.card : ℂ) = p + u * M₁ + w * M₂ := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, M₁, M₂]
    field_simp
  have hav := avg_sq' P fun s => p + u * m₁ s + w * m₂ s
  rw [hD] at hav
  set D := p + u * M₁ + w * M₂
  have hp : p = D - u * (M₁ - T₁) - w * (M₂ - T₂) - u * T₁ - w * T₂ := by simp only [D]; ring
  have hn : ∀ c x : ℂ, ‖c‖ ≤ 1 → ‖c * x‖ ≤ ‖x‖ := fun c x h => by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h
  have h1 : ‖p‖ ≤ (‖M₁ - T₁‖ + ‖M₂ - T₂‖) + (‖T₁‖ + ‖T₂‖ + ‖D‖) := by
    have a1 := norm_sub_le (D - u * (M₁ - T₁) - w * (M₂ - T₂) - u * T₁) (w * T₂)
    have a2 := norm_sub_le (D - u * (M₁ - T₁) - w * (M₂ - T₂)) (u * T₁)
    have a3 := norm_sub_le (D - u * (M₁ - T₁)) (w * (M₂ - T₂))
    have a4 := norm_sub_le D (u * (M₁ - T₁))
    rw [← hp] at a1
    linarith [hn u (M₁ - T₁) hu, hn w (M₂ - T₂) hw, hn u T₁ hu, hn w T₂ hw]
  set X := ‖M₁ - T₁‖ + ‖M₂ - T₂‖
  have hX : 0 ≤ X := by positivity
  have h2 : ‖p‖ ^ 2 ≤ (X + (‖T₁‖ + ‖T₂‖ + ‖D‖)) ^ 2 := by gcongr
  have h3 : (X + (‖T₁‖ + ‖T₂‖ + ‖D‖)) ^ 2 ≤ (1 + δ) * X ^ 2 + 2 / δ * (‖T₁‖ + ‖T₂‖ + ‖D‖) ^ 2 := by
    set Z := ‖T₁‖ + ‖T₂‖ + ‖D‖
    have e : (1 + δ) * X ^ 2 + 2 / δ * Z ^ 2 - (X + Z) ^ 2 = (δ * X - Z) ^ 2 / δ + (1 - δ) / δ * Z ^ 2 := by
      field_simp; ring
    have : 0 ≤ (δ * X - Z) ^ 2 / δ + (1 - δ) / δ * Z ^ 2 := by
      have : 0 ≤ (1 - δ) / δ := div_nonneg (by linarith) hδ.le
      positivity
    linarith
  have h4 : (‖T₁‖ + ‖T₂‖ + ‖D‖) ^ 2 ≤ 3 * (‖T₁‖ ^ 2 + ‖T₂‖ ^ 2 + ‖D‖ ^ 2) := by
    nlinarith [sq_nonneg (‖T₁‖ - ‖T₂‖), sq_nonneg (‖T₁‖ - ‖D‖), sq_nonneg (‖T₂‖ - ‖D‖)]
  have h5 : 2 / δ * (‖T₁‖ + ‖T₂‖ + ‖D‖) ^ 2 ≤ 2 / δ * (3 * (‖T₁‖ ^ 2 + ‖T₂‖ ^ 2 +
      1 / (P.card : ℝ) * ∑ s ∈ P, ‖p + u * m₁ s + w * m₂ s‖ ^ 2)) := by
    refine mul_le_mul_of_nonneg_left (h4.trans ?_) (by positivity)
    linarith
  have e : 2 / δ * (3 * (‖T₁‖ ^ 2 + ‖T₂‖ ^ 2 + 1 / (P.card : ℝ) * ∑ s ∈ P, ‖p + u * m₁ s + w * m₂ s‖ ^ 2)) =
      6 / δ * (‖T₁‖ ^ 2 + ‖T₂‖ ^ 2 + 1 / (P.card : ℝ) * ∑ s ∈ P, ‖p + u * m₁ s + w * m₂ s‖ ^ 2) := by ring
  linarith

/-! ### The good lines at one wall -/

/-- The assumptions on the sizes. -/
structure Sizes (δ κ : ℝ) (b l M : ℕ) (L : ℕ) : Prop where
  hδ : 0 < δ
  hδ1 : δ ≤ 1 / 4
  hκ : 0 < κ
  hκ1 : κ ≤ 1 / 4
  hb : 1 ≤ b
  hl : 5 ≤ l
  hL : 4 * l ≤ L
  hM : 8 * b ≤ M
  hMl : 2 * M ≤ l
  hε : 2 * (4 * (b : ℝ) + 1) ^ 2 * κ ^ 2 + 20 * b / l ≤ δ ^ 2

section Wall

variable {δ κ : ℝ} {b l M : ℕ} {v : T2 L} {Y : Finset (T2 L)} {ω : T2 L → Label (T2 L)} {a : Fin 2} {I : T2 L}

/-- A site near the wall on a good line. The number `j` is its position. -/
lemma good_site (h : Sizes δ κ b l M L) (hI : ValidCell l I) (hw : WeakWall κ l v Y ω I (nxtCell l I a)) {c : T2 L}
    (hc : c ∈ cross l v I a) (hg : GoodLine b l v Y ω a I c) {j : ℕ} (hj1 : lenA l I a + 2 * b ≤ j + M)
    (hj2 : j + 2 * b < lenA l I a) :
    LineOK κ l v Y ω a M (sh a j c) ∧ cellIdx l v (sh a j c) = I ∧ cellIdx l v (sh a M (sh a j c)) = nxtCell l I a ∧
      cellIdx l v (sh a j c - ee a) = I ∧ cellIdx l v (sh a M (sh a j c) + ee a) = nxtCell l I a ∧
      ¬Flipped l v ω (sh a j c - ee a) ∧ ¬Flipped l v ω (sh a M (sh a j c) + ee a) := by
  obtain ⟨b1, b2, b3, b4⟩ := len_bounds l (by have := h.hl; omega) (by have := h.hL; omega) I a hI
  have hb := h.hb
  have hM := h.hM
  have hMl := h.hMl
  have p1 := fun i hi => (pos_first l (by have := h.hl; omega) (by have := h.hL; omega) v I a hI c hc i hi).1
  have p2 := fun i hi => (pos_second l (by have := h.hl; omega) (by have := h.hL; omega) v I a hI c hc i hi).1
  have hne := nxt_ne l (by have := h.hl; omega) (by have := h.hL; omega) I a hI
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have es : sh a (j' + 1) c - ee a = sh a j' c := sh_sub_ee a j' c
  have eM : sh a M (sh a (j' + 1) c) = sh a (lenA l I a + (j' + 1 + M - lenA l I a)) c := by
    rw [sh_sh]; congr 1; omega
  have eM' : sh a M (sh a (j' + 1) c) + ee a = sh a (lenA l I a + (j' + 2 + M - lenA l I a)) c := by
    rw [sh_sh, sh_add_ee]; congr 1; omega
  have q1 : cellIdx l v (sh a (j' + 1) c) = I := p1 _ (by omega)
  have q2 : cellIdx l v (sh a M (sh a (j' + 1) c)) = nxtCell l I a := by rw [eM]; exact p2 _ (by omega)
  have q3 : cellIdx l v (sh a (j' + 1) c - ee a) = I := by rw [es]; exact p1 _ (by omega)
  have q4 : cellIdx l v (sh a M (sh a (j' + 1) c) + ee a) = nxtCell l I a := by rw [eM']; exact p2 _ (by omega)
  refine ⟨⟨by rw [q1, q2]; exact hw, by rw [q1, q2]; exact hne.symm, fun i hi => ?_, lenA l I a - 1 - j', by omega, by omega,
    fun i hi => ?_, fun i hi hi' => ?_⟩, q1, q2, q3, q4, by rw [es]; exact hg.1 _ (by omega),
    by rw [eM']; exact hg.1 _ (by omega)⟩
  · rw [es, sh_sh]; exact hg.1 _ (by omega)
  · rw [es, sh_sh, q1]; exact p1 _ (by omega)
  · rw [es, sh_sh, q2]
    have : j' + i = lenA l I a + (j' + i - lenA l I a) := by omega
    rw [this]; exact p2 _ (by omega)

lemma sum_shift_le (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) {q m n : ℕ} (hq : q + m ≤ n) :
    ∑ i ∈ Finset.range m, f (q + i) ≤ ∑ i ∈ Finset.range n, f i := by
  have h1 := Finset.sum_Ico_eq_sum_range f q (q + m)
  rw [Nat.add_sub_cancel_left] at h1
  rw [← h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hf i
  rw [Finset.mem_Ico] at hi
  exact Finset.mem_range.2 (by omega)

lemma mem_fullCell (J x : T2 L) : x ∈ fullCell l v J ↔ cellIdx l v x = J := by simp [fullCell]

/-- A sum over parts of lines in the first cell is at most the sum over the cell. -/
lemma sum_first_le (hl : 1 ≤ l) (hL : 2 * l ≤ L) (hI : ValidCell l I) (f : T2 L → ℝ) (hf : ∀ x, 0 ≤ f x)
    {G : Finset (T2 L)} (hG : G ⊆ cross l v I a) {q m : ℕ} (hq : q + m ≤ lenA l I a) :
    ∑ c ∈ G, ∑ i ∈ Finset.range m, f (sh a (q + i) c) ≤ ∑ x ∈ fullCell l v I, f x := by
  classical
  have h1 := sum_first l hl hL v I a hI f
  have h2 : ∑ x ∈ fullCell l v I, f x = ∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenA l I a), f (sh a i c) := by
    rw [← h1, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext x; simp [fullCell]) fun _ _ => rfl
  rw [h2]
  refine (Finset.sum_le_sum fun c _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hG fun c _ _ => Finset.sum_nonneg fun i _ => hf _)
  exact sum_shift_le (fun i => f (sh a i c)) (fun i => hf _) hq

/-- A sum over parts of lines in the second cell is at most the sum over the cell. -/
lemma sum_second_le (hl : 1 ≤ l) (hL : 2 * l ≤ L) (hI : ValidCell l I) (f : T2 L → ℝ) (hf : ∀ x, 0 ≤ f x)
    {G : Finset (T2 L)} (hG : G ⊆ cross l v I a) {q m : ℕ} (hq : q + m ≤ lenB l I a) :
    ∑ c ∈ G, ∑ i ∈ Finset.range m, f (sh a (lenA l I a + q + i) c) ≤ ∑ x ∈ fullCell l v (nxtCell l I a), f x := by
  classical
  have h1 := sum_second l hl hL v I a hI f
  have h2 : ∑ x ∈ fullCell l v (nxtCell l I a), f x =
      ∑ c ∈ cross l v I a, ∑ i ∈ Finset.range (lenB l I a), f (sh a (lenA l I a + i) c) := by
    rw [← h1, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext x; simp [fullCell]) fun _ _ => rfl
  rw [h2]
  refine (Finset.sum_le_sum fun c _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hG fun c _ _ => Finset.sum_nonneg fun i _ => hf _)
  have := sum_shift_le (fun i => f (sh a (lenA l I a + i) c)) (fun i => hf _) hq
  simpa only [add_assoc] using this

variable {g : T2 L → Cfg (T2 L) → ℂ}

/-- The errors at the sites of the two cells, apart from the long hops. -/
def restSum (κ : ℝ) (l M : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (ω : T2 L → Label (T2 L))
    (I : T2 L) : ℝ :=
  ∑ s ∈ fullCell l v I, (singAt κ l M v Y g a ω s + dipAt l v Y g a ω s + crossAt κ l M v Y g a ω s) +
    ∑ s ∈ fullCell l v (nxtCell l I a), dipAt l v Y g a ω s

/-- The average of `m` over the last `k` or the first `k` positions, and over all positions of the good lines. -/
def lineAvg (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (ω : T2 L → Label (T2 L))
    (G : Finset (T2 L)) (q m : ℕ) : ℂ :=
  (∑ c ∈ G, ∑ i ∈ Finset.range m, meanM l v Y g ω a (sh a (q + i) c)) / ((G.card : ℂ) * m)

/-- The dipole at a site next to the wall on a good line. -/
lemma dip_le {s : T2 L} {J : T2 L} (h1 : cellIdx l v s = J) (h2 : cellIdx l v (s + ee a) = J)
    (h3 : cellIdx l v (s - ee a) = J) (f1 : ¬Flipped l v ω s) (f2 : ¬Flipped l v ω (s + ee a))
    (f3 : ¬Flipped l v ω (s - ee a)) : ‖dipM l v Y g ω a s‖ ^ 2 = dipAt l v Y g a ω s := by
  unfold dipAt
  rw [ite_eq_left ⟨f1, by rw [h1, h2], by rw [h1, h3], f2, f3⟩]

/-- **Step 2**: the bound for one site `x` between the two planes. -/
lemma wall_point (h : Sizes δ κ b l M L) (hI : ValidCell l I) (hw : WeakWall κ l v Y ω I (nxtCell l I a))
    {G : Finset (T2 L)} (hG : G ⊆ cross l v I a) (hGood : ∀ c ∈ G, GoodLine b l v Y ω a I c) (hGne : G.Nonempty) (x : T2 L)
    (hx : cellIdx l v x = I ∨ cellIdx l v x = nxtCell l I a) (hxf : ¬Flipped l v ω x) :
    ‖jumpAmp l v Y g ω I (nxtCell l I a) x‖ ^ 2 ≤
      (1 + δ) * (‖lineAvg l v Y g a ω G (lenA l I a - 2 * b - (M - 4 * b)) (M - 4 * b) -
            lineAvg l v Y g a ω G (2 * b) (lenA l I a - 4 * b)‖ +
          ‖lineAvg l v Y g a ω G (lenA l I a + 2 * b) (M - 4 * b) -
            lineAvg l v Y g a ω G (lenA l I a + 2 * b) (lenB l I a - 4 * b)‖) ^ 2 +
        6 / δ * (‖lineAvg l v Y g a ω G (2 * b) (lenA l I a - 4 * b)‖ ^ 2 +
          ‖lineAvg l v Y g a ω G (lenA l I a + 2 * b) (lenB l I a - 4 * b)‖ ^ 2 +
          1 / ((G.card : ℝ) * (M - 4 * b : ℕ)) * (5 * (3 * movAt κ l v Y g a ω x + restSum κ l M v Y g a ω I))) := by
  classical
  obtain ⟨b1, b2, b3, b4⟩ := len_bounds l (by have := h.hl; omega) (by have := h.hL; omega) I a hI
  have hb := h.hb
  have hM := h.hM
  have hMl := h.hMl
  have hl := h.hl
  have hL := h.hL
  set I' := nxtCell l I a with hI'
  set l1 := lenA l I a with hl1
  set l2 := lenB l I a with hl2
  set k := M - 4 * b with hk
  have hk1 : 1 ≤ k := by omega
  set P : Finset (T2 L × ℕ) := G ×ˢ Finset.range k with hP
  have hPne : P.Nonempty := hGne.product ⟨0, Finset.mem_range.2 hk1⟩
  have hPc : P.card = G.card * k := by rw [hP, Finset.card_product, Finset.card_range]
  -- the sites near the wall
  let s : T2 L × ℕ → T2 L := fun q => sh a (l1 - 2 * b - k + q.2) q.1
  have hs' : ∀ q : T2 L × ℕ, sh a M (s q) = sh a (l1 + 2 * b + q.2) q.1 := by
    intro q
    simp only [s, sh_sh]
    congr 1
    omega
  have hq := fun q : T2 L × ℕ => fun hq : q ∈ P => good_site (j := l1 - 2 * b - k + q.2) h hI hw
    (hG (Finset.mem_product.1 hq).1) (hGood _ (Finset.mem_product.1 hq).1)
    (by have := Finset.mem_range.1 (Finset.mem_product.1 hq).2; omega)
    (by have := Finset.mem_range.1 (Finset.mem_product.1 hq).2; omega)
  -- more facts about these sites
  have p1 := fun c (hc : c ∈ G) i hi => (pos_first l (by omega) (by omega) v I a hI c (hG hc) i hi).1
  have p2 := fun c (hc : c ∈ G) i hi => (pos_second l (by omega) (by omega) v I a hI c (hG hc) i hi).1
  have hr : ∀ q ∈ P, ‖dipM l v Y g ω a (s q)‖ ^ 2 = dipAt l v Y g a ω (s q) ∧
      ‖dipM l v Y g ω a (sh a M (s q))‖ ^ 2 = dipAt l v Y g a ω (sh a M (s q)) := by
    intro q hqP
    obtain ⟨hc, hi⟩ := Finset.mem_product.1 hqP
    have hi := Finset.mem_range.1 hi
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hq q hqP
    constructor
    · refine dip_le e2 ?_ e4 ?_ ?_ e6
      · simp only [s, sh_add_ee]; exact p1 _ hc _ (by omega)
      · exact (hGood _ hc).1 _ (by omega)
      · simp only [s, sh_add_ee]; exact (hGood _ hc).1 _ (by omega)
    · obtain ⟨m, hm⟩ : ∃ m, l1 + 2 * b + q.2 = m + 1 := ⟨l1 + 2 * b + q.2 - 1, by omega⟩
      have hm' : m = l1 + (m - l1) := by omega
      refine dip_le e3 e5 ?_ ?_ e7 ?_
      · rw [hs', hm, sh_sub_ee, hm']; exact p2 _ hc _ (by omega)
      · rw [hs']; exact (hGood _ hc).1 _ (by omega)
      · rw [hs', hm, sh_sub_ee]; exact (hGood _ hc).1 _ (by omega)
  have hsing : ∀ q ∈ P, singAt κ l M v Y g a ω (s q) =
      ‖singR l v Y g ω (s q) (sh a M (s q)) (s q - ee a)‖ ^ 2 +
        ‖singR l v Y g ω (s q) (sh a M (s q)) (sh a M (s q) + ee a)‖ ^ 2 := fun q hqP => by
    unfold singAt; rw [ite_eq_left (hq q hqP).1]
  have hcross : ∀ q ∈ P, crossAt κ l M v Y g a ω (s q) =
      ‖amplAt l v Y g (addFlip l v ω (sh a M (s q))) (sh a M (s q) - ee a) -
        wallPhase (dirVec (ω I).1) (dirVec (ω I').1) * amplAt l v Y g (addFlip l v ω (sh a M (s q))) (s q - ee a)‖ ^ 2 +
      ‖amplAt l v Y g (addFlip l v ω (s q)) (sh a M (s q) + ee a) -
        wallPhase (dirVec (ω I).1) (dirVec (ω I').1) * amplAt l v Y g (addFlip l v ω (s q)) (s q + ee a)‖ ^ 2 := fun q hqP => by
    obtain ⟨e1, e2, e3, -⟩ := hq q hqP
    unfold crossAt cellPhase
    rw [ite_eq_left e1, e2, e3]
  -- the sums of the errors over the sites near the wall
  have hrest : ∑ q ∈ P, (singAt κ l M v Y g a ω (s q) + dipAt l v Y g a ω (s q) + crossAt κ l M v Y g a ω (s q) +
      dipAt l v Y g a ω (sh a M (s q))) ≤ restSum κ l M v Y g a ω I := by
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [hP, Finset.sum_product]
      exact sum_first_le (by omega) (by omega) hI
        (fun x => singAt κ l M v Y g a ω x + dipAt l v Y g a ω x + crossAt κ l M v Y g a ω x)
        (fun x => add_nonneg (add_nonneg (singAt_nonneg x) (dipAt_nonneg x)) (crossAt_nonneg x)) hG (by omega)
    · rw [hP, Finset.sum_product]
      simp only [hs']
      exact sum_second_le (by omega) (by omega) hI (fun x => dipAt l v Y g a ω x) (fun x => dipAt_nonneg x) hG
        (q := 2 * b) (m := k) (by omega)
  have hang : cellAngle ω I I' ≤ κ ^ 2 := hw.2.2.2
  have hII : I' ≠ I := nxt_ne l (by omega) (by omega) I a hI
  have hcalm : Calm l v Y ω I ∧ Calm l v Y ω I' := by
    have h1 : κ ^ 2 ≤ 1 / 16 := by have := h.hκ; have := h.hκ1; nlinarith
    have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
    have h2 : ∀ B : Finset (T2 L), (B.card : ℝ) ≤ κ ^ 2 * (l : ℝ) → 8 * B.card ≤ l ^ 2 := by
      intro B hB
      have h3 : (8 * B.card : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
      exact_mod_cast h3
    exact ⟨⟨fun z hz => (hw.1 z hz).1, h2 _ hw.2.1⟩, ⟨fun z hz => (hw.1 z hz).2, h2 _ hw.2.2.1⟩⟩
  obtain ⟨n0, n1, n2⟩ := det2_norm (ω I).1 (ω I').1
  have hph := wallPhase_norm' (dirVec (ω I).1) (dirVec (ω I').1)
  -- the pairs `x`, `z`
  have hpairs : ∀ z : T2 L → T2 L, (∀ f : T2 L → ℝ, (∀ y, 0 ≤ f y) → ∑ q ∈ P, f (z (s q)) ≤
        ∑ y ∈ fullCell l v (cellIdx l v x), f y) → (∀ q ∈ P, cellIdx l v (z (s q)) = cellIdx l v x) →
      (∀ q ∈ P, ¬Flipped l v ω (z (s q))) →
      ∑ q ∈ P, ‖jumpAmp l v Y g ω I I' x - jumpAmp l v Y g ω I I' (z (s q))‖ ^ 2 ≤ 3 * movAt κ l v Y g a ω x := by
    intro z hz hzc hzf
    let T : T2 L → ℝ := fun y => κ ^ 2 * (if cellIdx l v x = cellIdx l v y ∧ Near (2 * l) x y ∧ ¬Flipped l v ω x ∧
        ¬Flipped l v ω y then ‖amplAt l v Y g ω y - amplAt l v Y g ω x‖ ^ 2 else 0) +
      (if cellIdx l v x = cellIdx l v y ∧ Near (2 * l) x y ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω y then
        ∑ J ∈ {cellIdx l v x, nxtCell l (cellIdx l v x) a, prvCell l (cellIdx l v x) a},
          (if Calm l v Y ω J then ‖nAmp l v Y g ω J y - nAmp l v Y g ω J x‖ ^ 2 else 0) else 0)
    have hT0 : ∀ y, 0 ≤ T y := fun y => add_nonneg (mul_nonneg (sq_nonneg κ) (ite_nonneg' (sq_nonneg _)))
      (ite_nonneg' (Finset.sum_nonneg fun _ _ => ite_nonneg' (sq_nonneg _)))
    have hTs : ∑ y, T y = movAt κ l v Y g a ω x := by
      simp only [T, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    have e1 : ∀ q ∈ P, ‖jumpAmp l v Y g ω I I' x - jumpAmp l v Y g ω I I' (z (s q))‖ ^ 2 ≤ 3 * T (z (s q)) := by
      intro q hqP
      have hc : cellIdx l v x = cellIdx l v (z (s q)) ∧ Near (2 * l) x (z (s q)) ∧ ¬Flipped l v ω x ∧
          ¬Flipped l v ω (z (s q)) :=
        ⟨(hzc q hqP).symm, near_of_same_cell l (by omega) (by omega) v _ _ (hzc q hqP).symm, hxf, hzf q hqP⟩
      refine (jump_diff κ l v Y g ω I I' x (z (s q)) hang).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      simp only [T]
      rw [ite_eq_left hc, ite_eq_left hc]
      refine add_le_add le_rfl ?_
      rw [← Finset.sum_pair (f := fun J => ‖nAmp l v Y g ω J (z (s q)) - nAmp l v Y g ω J x‖ ^ 2) hII.symm]
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg (s := {I, I'}) ?_ fun _ _ _ => ite_nonneg' (sq_nonneg _))
      · refine Finset.sum_congr rfl fun J hJ => (ite_eq_left ?_).symm
        rcases Finset.mem_insert.1 hJ with rfl | hJ
        · exact hcalm.1
        · rw [Finset.mem_singleton.1 hJ]; exact hcalm.2
      · intro J hJ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hJ ⊢
        rcases hx with hx | hx
        · rcases hJ with rfl | rfl
          · exact Or.inl hx.symm
          · exact Or.inr (Or.inl (by rw [hx]))
        · rcases hJ with rfl | rfl
          · exact Or.inr (Or.inr (by rw [hx, prv_nxt l (by omega) (by omega) _ a hI]))
          · exact Or.inl hx.symm
    refine (Finset.sum_le_sum e1).trans ?_
    rw [← Finset.mul_sum, ← hTs]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (hz T hT0).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hT0 y)
  -- the averages
  have havg : ∀ q m, lineAvg l v Y g a ω G q m =
      (∑ r ∈ G ×ˢ Finset.range m, meanM l v Y g ω a (sh a (q + r.2) r.1)) / ((G ×ˢ Finset.range m).card : ℂ) := by
    intro q m
    unfold lineAvg
    rw [Finset.sum_product, Finset.card_product, Finset.card_range]
    push_cast
    rfl
  have finish : ∀ u w : ℂ, ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
      ∑ q ∈ P, ‖jumpAmp l v Y g ω I I' x + u * meanM l v Y g ω a (s q) +
        w * meanM l v Y g ω a (sh a M (s q))‖ ^ 2 ≤ 5 * (3 * movAt κ l v Y g a ω x + restSum κ l M v Y g a ω I) →
      ‖jumpAmp l v Y g ω I I' x‖ ^ 2 ≤
      (1 + δ) * (‖lineAvg l v Y g a ω G (l1 - 2 * b - k) k - lineAvg l v Y g a ω G (2 * b) (l1 - 4 * b)‖ +
          ‖lineAvg l v Y g a ω G (l1 + 2 * b) k - lineAvg l v Y g a ω G (l1 + 2 * b) (l2 - 4 * b)‖) ^ 2 +
        6 / δ * (‖lineAvg l v Y g a ω G (2 * b) (l1 - 4 * b)‖ ^ 2 +
          ‖lineAvg l v Y g a ω G (l1 + 2 * b) (l2 - 4 * b)‖ ^ 2 +
          1 / ((G.card : ℝ) * (k : ℕ)) * (5 * (3 * movAt κ l v Y g a ω x + restSum κ l M v Y g a ω I))) := by
    intro u w hu hw' hsum
    have hsp := split_avg P hPne (jumpAmp l v Y g ω I I' x) u w
      (lineAvg l v Y g a ω G (2 * b) (l1 - 4 * b)) (lineAvg l v Y g a ω G (l1 + 2 * b) (l2 - 4 * b)) hu hw'
      (fun q => meanM l v Y g ω a (s q)) (fun q => meanM l v Y g ω a (sh a M (s q))) h.hδ (by have := h.hδ1; linarith)
    have a1 : (∑ q ∈ P, meanM l v Y g ω a (s q)) / (P.card : ℂ) = lineAvg l v Y g a ω G (l1 - 2 * b - k) k := (havg _ _).symm
    have a2 : (∑ q ∈ P, meanM l v Y g ω a (sh a M (s q))) / (P.card : ℂ) = lineAvg l v Y g a ω G (l1 + 2 * b) k := by
      rw [havg]
      simp only [hs']
      rfl
    rw [a1, a2] at hsp
    refine hsp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by have := h.hδ; positivity)))
    rw [hPc]
    push_cast
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  rcases hx with hx | hx
  · -- `x` lies in the first cell
    refine finish (det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1))
      (det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)) * star (wallPhase (dirVec (ω I).1) (dirVec (ω I').1))) n1
      (by rw [norm_mul, norm_star, hph, mul_one]; exact n2) ?_
    have hpt : ∀ q ∈ P, ‖jumpAmp l v Y g ω I I' x +
        det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1) * meanM l v Y g ω a (s q) +
        det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)) * star (wallPhase (dirVec (ω I).1) (dirVec (ω I').1)) *
          meanM l v Y g ω a (sh a M (s q))‖ ^ 2 ≤
        5 * (‖jumpAmp l v Y g ω I I' x - jumpAmp l v Y g ω I I' (s q - ee a)‖ ^ 2 +
          (singAt κ l M v Y g a ω (s q) + dipAt l v Y g a ω (s q) + crossAt κ l M v Y g a ω (s q) +
            dipAt l v Y g a ω (sh a M (s q)))) := by
      intro q hqP
      refine (site_first l M v Y g a ω x (s q) I I' (hq q hqP).2.1 (hq q hqP).2.2.1).trans
        (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [hsing q hqP, hcross q hqP, ← (hr q hqP).1, ← (hr q hqP).2]
      nlinarith [sq_nonneg ‖singR l v Y g ω (s q) (sh a M (s q)) (sh a M (s q) + ee a)‖,
        sq_nonneg ‖amplAt l v Y g (addFlip l v ω (s q)) (sh a M (s q) + ee a) -
          wallPhase (dirVec (ω I).1) (dirVec (ω I').1) * amplAt l v Y g (addFlip l v ω (s q)) (s q + ee a)‖]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (add_le_add (hpairs (fun y => y - ee a) ?_ ?_ ?_) hrest) (by norm_num)
    · intro f hf
      rw [hx, hP, Finset.sum_product]
      have e : ∀ c i, s (c, i) - ee a = sh a (l1 - 2 * b - k - 1 + i) c := by
        intro c i
        have : l1 - 2 * b - k + i = l1 - 2 * b - k - 1 + i + 1 := by omega
        simp only [s]
        rw [this, sh_sub_ee]
      simp only [e]
      exact sum_first_le (by omega) (by omega) hI f hf hG (by omega)
    · intro q hqP; rw [hx]; exact (hq q hqP).2.2.2.1
    · intro q hqP; exact (hq q hqP).2.2.2.2.2.1
  · -- `x` lies in the second cell
    refine finish (det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1) * wallPhase (dirVec (ω I).1) (dirVec (ω I').1))
      (det2 (dirVec (ω I).1) (perp (dirVec (ω I').1))) (by rw [norm_mul, hph, mul_one]; exact n1) n2 ?_
    have hpt : ∀ q ∈ P, ‖jumpAmp l v Y g ω I I' x +
        det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1) * wallPhase (dirVec (ω I).1) (dirVec (ω I').1) *
          meanM l v Y g ω a (s q) +
        det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)) * meanM l v Y g ω a (sh a M (s q))‖ ^ 2 ≤
        5 * (‖jumpAmp l v Y g ω I I' x - jumpAmp l v Y g ω I I' (sh a M (s q) + ee a)‖ ^ 2 +
          (singAt κ l M v Y g a ω (s q) + dipAt l v Y g a ω (s q) + crossAt κ l M v Y g a ω (s q) +
            dipAt l v Y g a ω (sh a M (s q)))) := by
      intro q hqP
      refine (site_second l M v Y g a ω x (s q) I I' (hq q hqP).2.1 (hq q hqP).2.2.1).trans
        (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [hsing q hqP, hcross q hqP, ← (hr q hqP).1, ← (hr q hqP).2]
      nlinarith [sq_nonneg ‖singR l v Y g ω (s q) (sh a M (s q)) (s q - ee a)‖,
        sq_nonneg ‖amplAt l v Y g (addFlip l v ω (sh a M (s q))) (sh a M (s q) - ee a) -
          wallPhase (dirVec (ω I).1) (dirVec (ω I').1) * amplAt l v Y g (addFlip l v ω (sh a M (s q))) (s q - ee a)‖]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (add_le_add (hpairs (fun y => sh a M y + ee a) ?_ ?_ ?_) hrest) (by norm_num)
    · intro f hf
      rw [hx, hP, Finset.sum_product]
      have e : ∀ c i, sh a M (s (c, i)) + ee a = sh a (l1 + (2 * b + 1) + i) c := by
        intro c i
        rw [hs', sh_add_ee]
        congr 1
        simp only
        omega
      simp only [e]
      exact sum_second_le (by omega) (by omega) hI f hf hG (by omega)
    · intro q hqP; rw [hx]; exact (hq q hqP).2.2.2.2.1
    · intro q hqP; exact (hq q hqP).2.2.2.2.2.2

end Wall

end HubbardPlane
