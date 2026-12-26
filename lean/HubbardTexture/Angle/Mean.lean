-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Angle.Errors

/-! # The hole next to a flipped spin and the hole anywhere in the cell (Corollary D.2 (b)) -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory

private lemma mean_errPair_nonneg {L : ℕ} [NeZero L]
    (ρ l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (ω : T3 L → Label (T3 L)) :
    0 ≤ errPair ρ l v Y g ω := by
  classical
  unfold errPair
  exact Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => by
      split_ifs <;> positivity

private lemma mean_pair_arithmetic (D C κ t r K : ℝ)
    (ht : 0 ≤ t) (hr : 0 < r) (hK : 0 ≤ K)
    (h32 : 32 * D ≤ C) (h256 : 256 * D ≤ C) :
    32 * t ^ 3 / r ^ 3 * (D * r ^ 5 * K) +
        8 * κ ^ 2 * t ^ 2 / r ^ 3 * (D * (2 * t) ^ 5 * K) ≤
      C * (r ^ 2 * t ^ 3 + κ ^ 2 * t ^ 7 / r ^ 3) * K := by
  have hx : 0 ≤ r ^ 2 * t ^ 3 := by positivity
  have hy : 0 ≤ κ ^ 2 * t ^ 7 / r ^ 3 := by positivity
  calc
    32 * t ^ 3 / r ^ 3 * (D * r ^ 5 * K) +
          8 * κ ^ 2 * t ^ 2 / r ^ 3 * (D * (2 * t) ^ 5 * K) =
        32 * D * (r ^ 2 * t ^ 3) * K +
          256 * D * (κ ^ 2 * t ^ 7 / r ^ 3) * K := by
            field_simp
            ring
    _ ≤ C * (r ^ 2 * t ^ 3) * K +
          C * (κ ^ 2 * t ^ 7 / r ^ 3) * K :=
      add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h32 hx) hK)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h256 hy) hK)
    _ = C * (r ^ 2 * t ^ 3 + κ ^ 2 * t ^ 7 / r ^ 3) * K := by ring

private lemma mean_integrate_finset
    {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset I) (f : I → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ) =
        ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  exact ⟨integrable_finsetSum _ hf, integral_finsetSum _ hf⟩

open Classical in
/-- The term of the site `s` as a function of the label with the flipped site `s`. -/
private def mean_phi {L : ℕ} [NeZero L]
    (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3)
    (s : T3 L) (ω : T3 L → Label (T3 L)) : ℝ :=
  if (∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
      ((ω (cellIdx l v s)).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 + 1 ∧
      ¬Flipped l v ω (s - ee a) ∧
      cellIdx l v (s - ee a) = cellIdx l v s then
    ∑ y, if cellIdx l v y = cellIdx l v s ∧
        ¬Flipped l v ω y ∧ y ≠ s then
      ‖amplAt l v Y g ω (s - ee a) - amplAt l v Y g ω y‖ ^ 2
    else 0
  else 0

private lemma mean_phi_nonneg {L : ℕ} [NeZero L]
    (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3)
    (s : T3 L) (ω : T3 L → Label (T3 L)) :
    0 ≤ mean_phi κ l v Y g a s ω := by
  classical
  unfold mean_phi
  split_ifs
  · exact Finset.sum_nonneg fun y _ => by
      split_ifs <;> positivity
  · exact le_rfl

private lemma mean_measurable_phi {L : ℕ} [NeZero L]
    (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3) (s : T3 L) :
    Measurable (mean_phi κ l v Y g a s) := by
  classical
  have hc : MeasurableSet
      {ω : T3 L → Label (T3 L) |
        (∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
        ((ω (cellIdx l v s)).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 + 1 ∧
        ¬Flipped l v ω (s - ee a) ∧
        cellIdx l v (s - ee a) = cellIdx l v s} := by
    exact measurable_flips
      (fun B : T3 L → Finset (T3 L) =>
        (∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
        ((B (cellIdx l v s)).card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 + 1 ∧
        (s - ee a) ∉ B (cellIdx l v (s - ee a)) ∧
        cellIdx l v (s - ee a) = cellIdx l v s)
  have hsum : Measurable
      (fun ω : T3 L → Label (T3 L) =>
        ∑ y, if cellIdx l v y = cellIdx l v s ∧
            ¬Flipped l v ω y ∧ y ≠ s then
          ‖amplAt l v Y g ω (s - ee a) - amplAt l v Y g ω y‖ ^ 2
        else 0) := by
    apply Finset.measurable_sum
    intro y hy
    have hcy : MeasurableSet
        {ω : T3 L → Label (T3 L) |
          cellIdx l v y = cellIdx l v s ∧ ¬Flipped l v ω y ∧ y ≠ s} := by
      exact measurable_flips
        (fun B : T3 L → Finset (T3 L) =>
          cellIdx l v y = cellIdx l v s ∧
          y ∉ B (cellIdx l v y) ∧ y ≠ s)
    exact Measurable.ite hcy
      (((measurable_amplAt l v Y g (s - ee a)).sub
        (measurable_amplAt l v Y g y)).norm.pow_const 2)
      measurable_const
  unfold mean_phi
  exact Measurable.ite hc hsum measurable_const

private lemma mean_addFlip_flipped {L : ℕ} [NeZero L]
    (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L))
    (s x : T3 L) (hxs : x ≠ s) :
    Flipped l v (addFlip l v ω s) x ↔ Flipped l v ω x := by
  classical
  by_cases hc : cellIdx l v x = cellIdx l v s
  · simp [Flipped, addFlip, hc, hxs]
  · simp [Flipped, addFlip, hc]

private lemma mean_predecessor_ne {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (a : Fin 3) (s : T3 L) :
    s - ee a ≠ s := by
  intro he
  have hee : (ee a : T3 L) = 0 := by
    have hh : s + ee a = s + 0 := by
      calc
        s + ee a = (s - ee a) + ee a := by rw [he]
        _ = s + 0 := by simp
    exact add_left_cancel hh
  have hone : (1 : ZMod L) ≠ 0 :=
    HubbardCoexistence.Phys.Crossover.one_ne_zero_zmod hL
  apply hone
  simpa [ee] using congrFun hee a

open Classical in
private lemma mean_errMean_eq {L : ℕ} [NeZero L]
    (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3)
    (hL : 2 ≤ L) (ω : T3 L → Label (T3 L)) :
    errMean κ l v Y g a ω =
      ∑ s, if ¬Flipped l v ω s then
        mean_phi κ l v Y g a s (addFlip l v ω s)
      else 0 := by
  classical
  unfold errMean
  apply Finset.sum_congr rfl
  intro s hs_univ
  by_cases hs : Flipped l v ω s
  · simp [hs]
  · have hsB : s ∉ (ω (cellIdx l v s)).2 := hs
    have hzs : s - ee a ≠ s := mean_predecessor_ne hL a s
    have hcard :
        (((addFlip l v ω s) (cellIdx l v s)).2.card : ℝ) =
          ((ω (cellIdx l v s)).2.card : ℝ) + 1 := by
      simp [addFlip, Finset.card_insert_of_notMem hsB]
    have hcond :
        ((∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
          (((addFlip l v ω s) (cellIdx l v s)).2.card : ℝ) ≤
            κ ^ 2 * (l : ℝ) ^ 2 + 1 ∧
          ¬Flipped l v (addFlip l v ω s) (s - ee a) ∧
          cellIdx l v (s - ee a) = cellIdx l v s) ↔
        (Quiet κ l v Y ω (cellIdx l v s) ∧
          ¬Flipped l v ω (s - ee a) ∧
          cellIdx l v (s - ee a) = cellIdx l v s) := by
      rw [hcard, mean_addFlip_flipped l v ω s (s - ee a) hzs]
      unfold Quiet
      constructor
      · rintro ⟨hY, hB, hz, hc⟩
        exact ⟨⟨hY, by linarith⟩, hz, hc⟩
      · rintro ⟨⟨hY, hB⟩, hz, hc⟩
        exact ⟨hY, add_le_add hB le_rfl, hz, hc⟩
    have hinner :
        (∑ y : T3 L, if cellIdx l v y = cellIdx l v s ∧
            ¬Flipped l v ω y ∧ y ≠ s then
          ‖amplAt l v Y g (addFlip l v ω s) (s - ee a) -
            amplAt l v Y g (addFlip l v ω s) y‖ ^ 2
        else 0) =
        ∑ y : T3 L, if cellIdx l v y = cellIdx l v s ∧
            ¬Flipped l v (addFlip l v ω s) y ∧ y ≠ s then
          ‖amplAt l v Y g (addFlip l v ω s) (s - ee a) -
            amplAt l v Y g (addFlip l v ω s) y‖ ^ 2
        else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hys : y = s
      · subst y
        simp
      · simp only [mean_addFlip_flipped l v ω s y hys]
    simp only [hs, not_false_eq_true, true_and, ite_true]
    unfold mean_phi
    rw [hinner]
    exact if_congr hcond.symm rfl rfl

/-! ### Counting sites near a given site of a cell -/

open Classical in
/-- One coordinate: at least `ρ` points of an interval of the division lie within distance `ρ` of a given point of it. -/
private lemma mean_near_coordinate {L : ℕ} [NeZero L] (l ρ : ℕ) (hL : l ≤ L) (hρ : 1 ≤ ρ) (hρl : ρ ≤ l)
    (v x : ZMod L) :
    ρ ≤ (Finset.univ.filter fun y : ZMod L =>
      ((min ((x - v).val / l) (L / l - 1) : ℕ) : ZMod L) = ((min ((y - v).val / l) (L / l - 1) : ℕ) : ZMod L) ∧
        ∃ u : ℤ, |u| ≤ ρ ∧ y = x + (u : ZMod L)).card := by
  obtain ⟨p, hp⟩ : ∃ p, p = (x - v).val := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = L / l - 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = min (p / l) K := ⟨_, rfl⟩
  rw [← hp, ← hK, ← hq]
  have hpL : p < L := hp ▸ ZMod.val_lt _
  have hlpos : 0 < l := by omega
  have hN : 1 ≤ L / l := (Nat.le_div_iff_mul_le hlpos).2 (by simpa using hL)
  have hqK : q ≤ K := hq ▸ min_le_right _ _
  have hqp : q * l ≤ p :=
    (Nat.mul_le_mul_right l (hq ▸ min_le_left _ _ : q ≤ p / l)).trans (Nat.div_mul_le_self p l)
  have hqL : q * l + l ≤ L := by
    calc q * l + l = (q + 1) * l := by ring
      _ ≤ (L / l) * l := Nat.mul_le_mul_right l (by omega)
      _ ≤ L := Nat.div_mul_le_self L l
  have hidx : ∀ b, q * l ≤ b → (b < q * l + l ∨ b ≤ p) → min (b / l) K = q := by
    intro b hb h
    have h1 : q ≤ b / l := (Nat.le_div_iff_mul_le hlpos).2 hb
    rcases h with h | h
    · have h2 : b / l < q + 1 := (Nat.div_lt_iff_lt_mul hlpos).2 (by rw [Nat.add_mul, one_mul]; exact h)
      omega
    · have h3 : b / l ≤ p / l := Nat.div_le_div_right h
      omega
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ : ∃ t, q * l ≤ t ∧ t ≤ p ∧ p < t + ρ ∧ (t + ρ ≤ q * l + l ∨ t + ρ ≤ p + 1) := by
    by_cases h : p < q * l + l
    · by_cases h' : p + ρ ≤ q * l + l
      · exact ⟨p, hqp, le_rfl, by omega, Or.inl h'⟩
      · exact ⟨q * l + l - ρ, by omega, by omega, by omega, Or.inl (by omega)⟩
    · exact ⟨p + 1 - ρ, by omega, by omega, by omega, Or.inr (by omega)⟩
  let f : ℕ → ZMod L := fun i => ((t + i : ℕ) : ZMod L) + v
  have hval : ∀ i < ρ, (f i - v).val = t + i := by
    intro i hi
    have : t + i < L := by omega
    simp only [f, add_sub_cancel_right, ZMod.val_natCast, Nat.mod_eq_of_lt this]
  calc ρ = ((Finset.range ρ).image f).card := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro i hi j hj h
        have h2 : (f i - v).val = (f j - v).val := by rw [h]
        rw [hval i (Finset.mem_range.mp hi), hval j (Finset.mem_range.mp hj)] at h2
        omega
    _ ≤ _ := by
        refine Finset.card_le_card fun y hy => ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        have hi' := Finset.mem_range.mp hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ((t + i : ℕ) : ℤ) - p, ?_, ?_⟩
        · rw [hval i hi', hidx (t + i) (by omega) (by omega)]
        · rw [abs_le]
          constructor <;> omega
        · have h1 : (p : ZMod L) = x - v := by rw [hp, ZMod.natCast_zmod_val]
          simp only [f, Int.cast_sub, Int.cast_natCast, h1]
          ring

/-- At least `ρ³` sites of a cell lie within distance `ρ` of a given site of it. -/
private lemma mean_near_cell {L : ℕ} [NeZero L] (l ρ : ℕ) (hL : l ≤ L) (hρ : 1 ≤ ρ) (hρl : ρ ≤ l) (v z : T3 L) :
    ∃ N : Finset (T3 L), ρ ^ 3 ≤ N.card ∧ ∀ w ∈ N, cellIdx l v z = cellIdx l v w ∧ Near ρ z w := by
  classical
  let s : Fin 3 → Finset (ZMod L) := fun j => Finset.univ.filter fun y : ZMod L =>
    ((min ((z j - v j).val / l) (L / l - 1) : ℕ) : ZMod L) = ((min ((y - v j).val / l) (L / l - 1) : ℕ) : ZMod L) ∧
      ∃ u : ℤ, |u| ≤ ρ ∧ y = z j + (u : ZMod L)
  refine ⟨Fintype.piFinset s, ?_, fun w hw => ?_⟩
  · rw [Fintype.card_piFinset]
    calc ρ ^ 3 = ∏ _j : Fin 3, ρ := by simp
      _ ≤ _ := Finset.prod_le_prod fun j _ => mean_near_coordinate l ρ hL hρ hρl (v j) (z j)
  · have h : ∀ j, _ := fun j => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hw j)).2
    choose h1 u h2 h3 using h
    exact ⟨funext h1, u, h2, funext h3⟩

/-! ### The estimate for one label -/

/-- The differences from `c` are compared with the values at the points of `Q`. -/
private lemma mean_average {ι : Type*} (S Q : Finset ι) (β : ι → ℂ) (c : ℂ) (m n : ℝ) (hm : 0 < m)
    (hQ : m ≤ Q.card) (hS : (S.card : ℝ) ≤ n) :
    ∑ y ∈ S, ‖c - β y‖ ^ 2 ≤
      2 * n / m * ∑ w ∈ Q, ‖β w - c‖ ^ 2 + 2 / m * ∑ w ∈ Q, ∑ y ∈ S, ‖β y - β w‖ ^ 2 := by
  have hT : 0 ≤ ∑ y ∈ S, ‖c - β y‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD : 0 ≤ ∑ w ∈ Q, ‖β w - c‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (Q.card : ℝ) * ∑ y ∈ S, ‖c - β y‖ ^ 2 ≤
      2 * S.card * ∑ w ∈ Q, ‖β w - c‖ ^ 2 + 2 * ∑ w ∈ Q, ∑ y ∈ S, ‖β y - β w‖ ^ 2 := by
    calc (Q.card : ℝ) * ∑ y ∈ S, ‖c - β y‖ ^ 2 = ∑ _w ∈ Q, ∑ y ∈ S, ‖c - β y‖ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ Q, ∑ y ∈ S, (2 * ‖β w - c‖ ^ 2 + 2 * ‖β y - β w‖ ^ 2) := by
          refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun y _ => ?_
          have h : ‖c - β y‖ ≤ ‖β w - c‖ + ‖β y - β w‖ := by
            have e : c - β y = -((β w - c) + (β y - β w)) := by ring
            rw [e, norm_neg]
            exact norm_add_le _ _
          nlinarith [norm_nonneg (c - β y), norm_nonneg (β w - c), norm_nonneg (β y - β w),
            sq_nonneg (‖β w - c‖ - ‖β y - β w‖)]
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
  have h2 : m * ∑ y ∈ S, ‖c - β y‖ ^ 2 ≤
      2 * n * ∑ w ∈ Q, ‖β w - c‖ ^ 2 + 2 * ∑ w ∈ Q, ∑ y ∈ S, ‖β y - β w‖ ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_right hQ hT
    have h4 := mul_le_mul_of_nonneg_right hS hD
    linarith
  calc _ = (m * ∑ y ∈ S, ‖c - β y‖ ^ 2) / m := by field_simp
    _ ≤ (2 * n * ∑ w ∈ Q, ‖β w - c‖ ^ 2 + 2 * ∑ w ∈ Q, ∑ y ∈ S, ‖β y - β w‖ ^ 2) / m := by gcongr
    _ = _ := by ring

open Classical in
/-- The part of `errPair` that belongs to the first site `x`. -/
private def mean_row {L : ℕ} [NeZero L] (ρ l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
    (ω : T3 L → Label (T3 L)) (x : T3 L) : ℝ :=
  ∑ x', if cellIdx l v x = cellIdx l v x' ∧ Near ρ x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x' then
    ‖amplAt l v Y g ω x' - amplAt l v Y g ω x‖ ^ 2 else 0

private lemma mean_row_nonneg {L : ℕ} [NeZero L] (ρ l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
    (ω : T3 L → Label (T3 L)) (x : T3 L) : 0 ≤ mean_row ρ l v Y g ω x := by
  unfold mean_row
  exact Finset.sum_nonneg fun x' _ => by split_ifs <;> positivity

/-- The conditions on the flipped site `s` in the sum. -/
private def mean_good {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T3 L) (ω : T3 L → Label (T3 L)) (s : T3 L) : Prop :=
  Flipped l v ω s ∧ ((ω (cellIdx l v s)).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 + 1

open Classical in
/-- The estimate for one flipped site `s`: the hole at `s - e_a` is compared with the holes near it, and these with the holes
anywhere in the cell. -/
private lemma mean_one_site {L : ℕ} [NeZero L] (κ : ℝ) (l ρ : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3) (hL : 2 * l ≤ L) (hκl : 1 ≤ κ * l) (hρ : 1 ≤ ρ) (hρl : ρ ≤ l)
    (hsmall : 8 * κ ^ 2 * (l : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 3) (ω : T3 L → Label (T3 L)) (s : T3 L) :
    (if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0) ≤
      32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 * mean_row ρ l v Y g ω (s - ee a) +
        4 / (ρ : ℝ) ^ 3 * ∑ w, if mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
          mean_row (2 * l) l v Y g ω w else 0 := by
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ
  have hrhs : 0 ≤ 32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 * mean_row ρ l v Y g ω (s - ee a) +
        4 / (ρ : ℝ) ^ 3 * ∑ w, if mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
          mean_row (2 * l) l v Y g ω w else 0 := by
    have h1 := mean_row_nonneg ρ l v Y g ω (s - ee a)
    have h2 : 0 ≤ ∑ w, if mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
          mean_row (2 * l) l v Y g ω w else 0 := Finset.sum_nonneg fun w _ => by
      split_ifs
      · exact mean_row_nonneg _ _ _ _ _ _ _
      · exact le_rfl
    positivity
  by_cases hs : Flipped l v ω s
  swap
  · rw [ite_eq_right hs]; exact hrhs
  rw [ite_eq_left hs]
  unfold mean_phi
  by_cases hc : (∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
      ((ω (cellIdx l v s)).2.card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 + 1 ∧
      ¬Flipped l v ω (s - ee a) ∧ cellIdx l v (s - ee a) = cellIdx l v s
  swap
  · rw [ite_eq_right hc]; exact hrhs
  rw [ite_eq_left hc]
  obtain ⟨-, hB, hz, hcell⟩ := hc
  have hgood : mean_good κ l v ω s := ⟨hs, hB⟩
  obtain ⟨N, hN, hN'⟩ := mean_near_cell l ρ (by omega) hρ hρl v (s - ee a)
  let Q : Finset (T3 L) := N \ (ω (cellIdx l v s)).2
  let S : Finset (T3 L) := Finset.univ.filter fun y => cellIdx l v y = cellIdx l v s ∧ ¬Flipped l v ω y ∧ y ≠ s
  have hQ : ∀ w ∈ Q, cellIdx l v (s - ee a) = cellIdx l v w ∧ Near ρ (s - ee a) w ∧ ¬Flipped l v ω w := by
    intro w hw
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hw
    refine ⟨(hN' w h1).1, (hN' w h1).2, ?_⟩
    unfold Flipped
    rw [← (hN' w h1).1, hcell]
    exact h2
  have hκ2 : 1 ≤ κ ^ 2 * (l : ℝ) ^ 2 := by nlinarith
  have hQc : (ρ : ℝ) ^ 3 / 2 ≤ Q.card := by
    have h1 : N.card - (ω (cellIdx l v s)).2.card ≤ Q.card := Finset.le_card_sdiff _ _
    have h2 : (N.card : ℝ) ≤ Q.card + (ω (cellIdx l v s)).2.card := by
      have : N.card ≤ Q.card + (ω (cellIdx l v s)).2.card := by omega
      exact_mod_cast this
    have h3 : (ρ : ℝ) ^ 3 ≤ N.card := by exact_mod_cast hN
    linarith
  have hSc : (S.card : ℝ) ≤ 8 * (l : ℝ) ^ 3 := by
    have h1 : S ⊆ fullCell l v (cellIdx l v s) := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩
    have h2 := (Finset.card_le_card h1).trans (card_fullCell l (by omega) (by omega) v s).2
    have h3 : (S.card : ℝ) ≤ (2 * (l : ℝ)) ^ 3 := by exact_mod_cast h2
    linarith [mul_pow (2 : ℝ) (l : ℝ) 3]
  have h := mean_average S Q (fun y => amplAt l v Y g ω y) (amplAt l v Y g ω (s - ee a)) ((ρ : ℝ) ^ 3 / 2)
    (8 * (l : ℝ) ^ 3) (by positivity) hQc hSc
  have e1 : ∑ w ∈ Q, ‖amplAt l v Y g ω w - amplAt l v Y g ω (s - ee a)‖ ^ 2 ≤ mean_row ρ l v Y g ω (s - ee a) := by
    unfold mean_row
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun _ _ _ => sq_nonneg _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ w hw).1, (hQ w hw).2.1, hz, (hQ w hw).2.2⟩
  have e2 : ∑ w ∈ Q, ∑ y ∈ S, ‖amplAt l v Y g ω y - amplAt l v Y g ω w‖ ^ 2 ≤
      ∑ w, if mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s then mean_row (2 * l) l v Y g ω w else 0 := by
    rw [← Finset.sum_filter]
    refine le_trans (Finset.sum_le_sum fun w hw => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (s := Q) (fun w hw => ?_) fun _ _ _ => mean_row_nonneg _ _ _ _ _ _ _)
    · unfold mean_row
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => sq_nonneg _
      obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hy).2
      have h4 : cellIdx l v w = cellIdx l v y := (hQ w hw).1.symm.trans (hcell.trans h1.symm)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, near_of_same_cell l (by omega) (by omega) v w y h4,
        (hQ w hw).2.2, h2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood, (hQ w hw).1.symm.trans hcell⟩
  rw [← Finset.sum_filter]
  refine h.trans ?_
  have f1 : 2 * (8 * (l : ℝ) ^ 3) / ((ρ : ℝ) ^ 3 / 2) = 32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 := by ring
  have f2 : 2 / ((ρ : ℝ) ^ 3 / 2) = 4 / (ρ : ℝ) ^ 3 := by ring
  rw [f1, f2]
  gcongr

open Classical in
/-- **Step 2**: the sum over the flipped sites `s` for one label. -/
private lemma mean_shift_bound {L : ℕ} [NeZero L]
    (κ : ℝ) (l ρ : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3)
    (hL : 2 * l ≤ L) (hκl : 1 ≤ κ * l) (hρ : 1 ≤ ρ) (hρl : ρ ≤ l)
    (hsmall : 8 * κ ^ 2 * (l : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 3)
    (ω : T3 L → Label (T3 L)) :
    (∑ s, if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0) ≤
      32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 * errPair ρ l v Y g ω +
        8 * κ ^ 2 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 3 *
          errPair (2 * l) l v Y g ω := by
  have hκ2 : 1 ≤ κ ^ 2 * (l : ℝ) ^ 2 := by nlinarith
  have hE : ∀ r, errPair r l v Y g ω = ∑ x, mean_row r l v Y g ω x := fun r => rfl
  have hcount : ∀ w, ((Finset.univ.filter fun s : T3 L => mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s).card : ℝ) ≤
      2 * κ ^ 2 * (l : ℝ) ^ 2 := by
    intro w
    rcases (Finset.univ.filter fun s : T3 L => mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s).eq_empty_or_nonempty
      with h | ⟨s, hs⟩
    · rw [h, Finset.card_empty, Nat.cast_zero]
      positivity
    · obtain ⟨⟨-, hB⟩, hsc⟩ := (Finset.mem_filter.mp hs).2
      have hsub : (Finset.univ.filter fun s : T3 L => mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s) ⊆
          (ω (cellIdx l v w)).2 := by
        intro t ht
        obtain ⟨⟨h1, -⟩, h2⟩ := (Finset.mem_filter.mp ht).2
        rw [h2]
        exact h1
      have h1 : ((Finset.univ.filter fun s : T3 L => mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s).card : ℝ) ≤
          (ω (cellIdx l v w)).2.card := by exact_mod_cast Finset.card_le_card hsub
      rw [hsc] at h1
      rw [hsc]
      linarith
  have hfar : ∑ s, (∑ w, if mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
      mean_row (2 * l) l v Y g ω w else 0) ≤ 2 * κ ^ 2 * (l : ℝ) ^ 2 * errPair (2 * l) l v Y g ω := by
    rw [Finset.sum_comm, hE, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcount w) (mean_row_nonneg _ _ _ _ _ _ _)
  have hnear : ∑ s, mean_row ρ l v Y g ω (s - ee a) = errPair ρ l v Y g ω :=
    Equiv.sum_comp (Equiv.subRight (ee a : T3 L)) fun x => mean_row ρ l v Y g ω x
  calc _ ≤ ∑ s, (32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 * mean_row ρ l v Y g ω (s - ee a) +
        4 / (ρ : ℝ) ^ 3 * ∑ w, if mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
          mean_row (2 * l) l v Y g ω w else 0) :=
        Finset.sum_le_sum fun s _ => mean_one_site κ l ρ v Y g a hL hκl hρ hρl hsmall ω s
    _ = 32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 * errPair ρ l v Y g ω +
        4 / (ρ : ℝ) ^ 3 * ∑ s, (∑ w, if mean_good κ l v ω s ∧ cellIdx l v w = cellIdx l v s then
          mean_row (2 * l) l v Y g ω w else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hnear]
    _ ≤ 32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 * errPair ρ l v Y g ω +
        4 / (ρ : ℝ) ^ 3 * (2 * κ ^ 2 * (l : ℝ) ^ 2 * errPair (2 * l) l v Y g ω) := by gcongr
    _ = _ := by ring

/-- **Steps 1 and 2**: the integral for fixed positions of the other holes. -/
private lemma mean_integral_le_pairs {L : ℕ} [NeZero L]
    (κ : ℝ) (l ρ : ℕ) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (a : Fin 3)
    (hl : 5 ≤ l) (hL : 2 * l ≤ L)
    (hκl : 1 ≤ κ * l) (hρ : 1 ≤ ρ) (hρl : ρ ≤ l)
    (hsmall : 8 * κ ^ 2 * (l : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 3)
    (hnear : Integrable (fun ω => errPair ρ l v Y g ω) (allMeasure _ _))
    (hfar : Integrable (fun ω => errPair (2 * l) l v Y g ω) (allMeasure _ _)) :
    Integrable (fun ω => errMean κ l v Y g a ω) (allMeasure _ _) ∧
      (∫ ω, errMean κ l v Y g a ω ∂allMeasure _ _) ≤
        32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 *
            (∫ ω, errPair ρ l v Y g ω ∂allMeasure _ _) +
          8 * κ ^ 2 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 3 *
            (∫ ω, errPair (2 * l) l v Y g ω ∂allMeasure _ _) := by
  classical
  let A : ℝ := 32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3
  let B : ℝ := 8 * κ ^ 2 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 3
  let F : (T3 L → Label (T3 L)) → ℝ :=
    fun ω => A * errPair ρ l v Y g ω + B * errPair (2 * l) l v Y g ω
  have hFi : Integrable F (allMeasure _ _) :=
    (hnear.const_mul A).add (hfar.const_mul B)
  have hdom (ω : T3 L → Label (T3 L)) :
      (∑ s, if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0) ≤
        F ω :=
    mean_shift_bound κ l ρ v Y g a hL hκl hρ hρl hsmall ω
  have hnn (s : T3 L) (ω : T3 L → Label (T3 L)) :
      0 ≤ if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0 := by
    split_ifs
    · exact mean_phi_nonneg κ l v Y g a s ω
    · exact le_rfl
  have hm (s : T3 L) :
      Measurable
        (fun ω => if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0) := by
    exact Measurable.ite
      (measurable_flips
        (fun C : T3 L → Finset (T3 L) => s ∈ C (cellIdx l v s)))
      (mean_measurable_phi κ l v Y g a s)
      measurable_const
  have hterm (s : T3 L) :
      Integrable
        (fun ω => if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0)
        (allMeasure _ _) := by
    refine hFi.mono' (hm s).aestronglyMeasurable ?_
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn s ω)]
    exact
      (Finset.single_le_sum
        (fun t _ => hnn t ω) (Finset.mem_univ s)).trans (hdom ω)
  have hshift (s : T3 L) :=
    label_shift l v s (mean_phi κ l v Y g a s)
      (mean_phi_nonneg κ l v Y g a s) (hterm s)
  have hsource :=
    mean_integrate_finset (allMeasure (T3 L) (T3 L)) Finset.univ
      (fun s ω => if ¬Flipped l v ω s then
        mean_phi κ l v Y g a s (addFlip l v ω s) else 0)
      (fun s _ => (hshift s).1)
  have hright :=
    mean_integrate_finset (allMeasure (T3 L) (T3 L)) Finset.univ
      (fun s ω => if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0)
      (fun s _ => hterm s)
  have hL2 : 2 ≤ L := by omega
  have heqfun :
      (fun ω => errMean κ l v Y g a ω) =
        (fun ω => ∑ s : T3 L, if ¬Flipped l v ω s then
          mean_phi κ l v Y g a s (addFlip l v ω s) else 0) :=
    funext (fun ω => mean_errMean_eq κ l v Y g a hL2 ω)
  have hmean : Integrable (fun ω => errMean κ l v Y g a ω) (allMeasure _ _) := by
    rw [heqfun]
    exact hsource.1
  refine ⟨hmean, ?_⟩
  calc
    (∫ ω, errMean κ l v Y g a ω ∂allMeasure _ _) =
        ∑ s : T3 L, ∫ ω,
          (if ¬Flipped l v ω s then
            mean_phi κ l v Y g a s (addFlip l v ω s) else 0)
          ∂allMeasure _ _ := by
      rw [heqfun]
      exact hsource.2
    _ = ∑ s : T3 L, ∫ ω,
          (if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0)
          ∂allMeasure _ _ := by
      apply Finset.sum_congr rfl
      intro s hs
      exact (hshift s).2
    _ = ∫ ω, (∑ s : T3 L,
          if Flipped l v ω s then mean_phi κ l v Y g a s ω else 0)
          ∂allMeasure _ _ := hright.2.symm
    _ ≤ ∫ ω, F ω ∂allMeasure _ _ :=
      integral_mono hright.1 hFi hdom
    _ = 32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3 *
          (∫ ω, errPair ρ l v Y g ω ∂allMeasure _ _) +
        8 * κ ^ 2 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 3 *
          (∫ ω, errPair (2 * l) l v Y g ω ∂allMeasure _ _) := by
      dsimp [F]
      rw [integral_add (hnear.const_mul A) (hfar.const_mul B),
        integral_const_mul, integral_const_mul]

/-- **Corollary D.2 (b)**, in the form that is needed for `ϱ₅`. -/
theorem mean_sum (hloop : LoopBound 3) (htwo : TwoHoleBound 3) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (l ρ : ℕ) (v : T3 L)
    (κ : ℝ) (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ) (a : Fin 3), 5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 / 4 →
    1 ≤ κ * l → 1 ≤ ρ → ρ ≤ l → 8 * κ ^ 2 * (l : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 3 → IsSignRule sg → (∀ X, Dummy X (f X)) →
    (∀ Y, Integrable (fun ω => errMean κ l v Y (amp sg f Y) a ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T3 L), ∫ ω, errMean κ l v Y (amp sg f Y) a ω ∂allMeasure _ _ ≤
      C * ((ρ : ℝ) ^ 2 * (l : ℝ) ^ 3 + κ ^ 2 * (l : ℝ) ^ 7 / (ρ : ℝ) ^ 3) * kinSum sg f := by
  classical
  obtain ⟨D, hD, hpair⟩ := pair_sum hloop htwo
  let C : ℝ := 512 * (D + 1)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hC2 : (2 : ℝ) ≤ C := by
    dsimp [C]
    linarith
  have hCD : D ≤ C := by
    dsimp [C]
    linarith
  have hC2D : 2 * D ≤ C := by
    dsimp [C]
    linarith
  have hC32 : 32 * D ≤ C := by
    dsimp [C]
    linarith
  have hC256 : 256 * D ≤ C := by
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro L instL l ρ v κ sg f a hl hCL hκ hκquarter hκl hρ hρl hsmall hsg hf
  have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  have hρpos : (0 : ℝ) < (ρ : ℝ) := by
    have hρone : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hρl_real : (ρ : ℝ) ≤ (l : ℝ) := by exact_mod_cast hρl
  have hL_real : (2 : ℝ) * (l : ℝ) ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right hC2 hl0).trans hCL
  have hL : 2 * l ≤ L := by exact_mod_cast hL_real
  have hρL : D * (ρ : ℝ) ≤ (L : ℝ) := by
    calc
      D * (ρ : ℝ) ≤ D * (l : ℝ) :=
        mul_le_mul_of_nonneg_left hρl_real hD.le
      _ ≤ C * (l : ℝ) := mul_le_mul_of_nonneg_right hCD hl0
      _ ≤ (L : ℝ) := hCL
  have h2lL : D * ((2 * l : ℕ) : ℝ) ≤ (L : ℝ) := by
    calc
      D * ((2 * l : ℕ) : ℝ) = (2 * D) * (l : ℝ) := by
        push_cast
        ring
      _ ≤ C * (l : ℝ) := mul_le_mul_of_nonneg_right hC2D hl0
      _ ≤ (L : ℝ) := hCL
  have hpρ := hpair L l ρ v sg f hρ hρL hsg hf
  have hp2l := hpair L l (2 * l) v sg f (by omega) h2lL hsg hf
  have hlocal (Y : Finset (T3 L)) :=
    mean_integral_le_pairs κ l ρ v Y (amp sg f Y) a
      hl hL hκl hρ hρl hsmall (hpρ.1 Y) (hp2l.1 Y)
  have hpair_nonneg :
      0 ≤ ∑ Y : Finset (T3 L),
        ∫ ω, errPair ρ l v Y (amp sg f Y) ω ∂allMeasure _ _ := by
    apply Finset.sum_nonneg
    intro Y _
    exact integral_nonneg fun ω =>
      mean_errPair_nonneg ρ l v Y (amp sg f Y) ω
  have hK : 0 ≤ kinSum sg f := by
    have hprod : 0 ≤ D * (ρ : ℝ) ^ 5 * kinSum sg f :=
      hpair_nonneg.trans hpρ.2
    have hcoef : 0 < D * (ρ : ℝ) ^ 5 :=
      mul_pos hD (pow_pos hρpos 5)
    by_contra hn
    have hneg : D * (ρ : ℝ) ^ 5 * kinSum sg f < 0 :=
      mul_neg_of_pos_of_neg hcoef (lt_of_not_ge hn)
    linarith
  refine ⟨fun Y => (hlocal Y).1, ?_⟩
  let A : ℝ := 32 * (l : ℝ) ^ 3 / (ρ : ℝ) ^ 3
  let B : ℝ := 8 * κ ^ 2 * (l : ℝ) ^ 2 / (ρ : ℝ) ^ 3
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  calc
    (∑ Y : Finset (T3 L),
        ∫ ω, errMean κ l v Y (amp sg f Y) a ω ∂allMeasure _ _) ≤
        ∑ Y : Finset (T3 L),
          (A * (∫ ω, errPair ρ l v Y (amp sg f Y) ω ∂allMeasure _ _) +
            B * (∫ ω, errPair (2 * l) l v Y (amp sg f Y) ω ∂allMeasure _ _)) := by
      apply Finset.sum_le_sum
      intro Y _
      exact (hlocal Y).2
    _ = A * (∑ Y : Finset (T3 L),
          ∫ ω, errPair ρ l v Y (amp sg f Y) ω ∂allMeasure _ _) +
        B * (∑ Y : Finset (T3 L),
          ∫ ω, errPair (2 * l) l v Y (amp sg f Y) ω ∂allMeasure _ _) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ A * (D * (ρ : ℝ) ^ 5 * kinSum sg f) +
        B * (D * ((2 * l : ℕ) : ℝ) ^ 5 * kinSum sg f) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hpρ.2 hA)
        (mul_le_mul_of_nonneg_left hp2l.2 hB)
    _ ≤ C * ((ρ : ℝ) ^ 2 * (l : ℝ) ^ 3 +
        κ ^ 2 * (l : ℝ) ^ 7 / (ρ : ℝ) ^ 3) * kinSum sg f := by
      simpa only [A, B, Nat.cast_mul, Nat.cast_ofNat] using
        (mean_pair_arithmetic D C κ (l : ℝ) (ρ : ℝ) (kinSum sg f)
          hl0 hρpos hK hC32 hC256)

end HubbardTexture
