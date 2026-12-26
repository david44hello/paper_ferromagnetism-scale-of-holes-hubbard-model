-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Angle.LabelHop
public import HubbardTexture.Angle.Errors
public import HubbardDoping.Body.Bonds
import all HubbardDoping.Body.Bonds
import all HubbardDoping.Body.Reduce

/-! # The number of flipped spins in the cell of the hole -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory

section OneSite

variable {L : ℕ} [NeZero L]

/-- The other sites of the cell of the hole at `y`, without the holes. -/
private abbrev restCell (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (y : T3 L) : Finset (T3 L) :=
  cellSites (cellIdx l v) (insert y Y) (cellIdx l v y)

private lemma weight_pairE_nonneg (p q : T3 L) (Ψ : Cfg (T3 L) → ℂ) : 0 ≤ HubbardDoping.Spin.pairE p q Ψ :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)

open Classical in
/-- The weight for a flipped spin at `s` and the hole at `y`: at most `8 l⁻³` times the singlets of `s` with the cell. -/
private lemma weight_pair (l : ℕ) (hl : 5 ≤ l) (hL : 16 * l ≤ L) (v : T3 L) (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4)
    (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (hg : IsHoleFamily Y g) (s y : T3 L) :
    Integrable (fun ω => if ¬Flipped l v ω s ∧ Quiet κ l v Y ω (cellIdx l v s) then
      (if cellIdx l v y = cellIdx l v s ∧ y ≠ s then ‖amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0) else 0)
      (allMeasure _ _) ∧
    ∫ ω, (if ¬Flipped l v ω s ∧ Quiet κ l v Y ω (cellIdx l v s) then
      (if cellIdx l v y = cellIdx l v s ∧ y ≠ s then ‖amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0) else 0)
      ∂allMeasure _ _ ≤
      if s ∈ restCell l v Y y then
        8 / (l : ℝ) ^ 3 * ∑ q ∈ (restCell l v Y y).erase s, HubbardDoping.Spin.pairE s q (g y) else 0 := by
  have hR : 0 ≤ if s ∈ restCell l v Y y then
      8 / (l : ℝ) ^ 3 * ∑ q ∈ (restCell l v Y y).erase s, HubbardDoping.Spin.pairE s q (g y) else 0 := by
    split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => weight_pairE_nonneg s q (g y))
    · exact le_rfl
  by_cases hc : (cellIdx l v y = cellIdx l v s ∧ y ≠ s) ∧ ∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s
  swap
  · have h0 : (fun ω => if ¬Flipped l v ω s ∧ Quiet κ l v Y ω (cellIdx l v s) then
        (if cellIdx l v y = cellIdx l v s ∧ y ≠ s then ‖amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0) else 0) =
        fun _ => (0 : ℝ) := by
      funext ω
      by_cases h1 : ¬Flipped l v ω s ∧ Quiet κ l v Y ω (cellIdx l v s)
      · rw [ite_eq_left h1]
        exact ite_eq_right fun h2 => hc ⟨h2, h1.2.1⟩
      · exact ite_eq_right h1
    rw [h0, integral_zero]
    exact ⟨integrable_zero _ _ _, hR⟩
  obtain ⟨⟨hys, hne⟩, hY⟩ := hc
  have hsA : s ∈ restCell l v Y y := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hys.symm, ?_⟩
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact hne h.symm
    · exact hY s h rfl
  have hcard : l ^ 3 - 1 ≤ (restCell l v Y y).card := by
    refine (cell_card_bounds l (by omega) (by omega) v y y (insert y Y) fun w hw hwy => ?_).2.2.1
    rcases Finset.mem_insert.mp hw with h | h
    · exact h
    · exact absurd (hwy.trans hys) (hY w h)
  have hl3 : 125 ≤ l ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hl 3)
  have hcR : (l : ℝ) ^ 3 - 1 ≤ ((restCell l v Y y).card : ℝ) := by
    have h : l ^ 3 ≤ (restCell l v Y y).card + 1 := by omega
    have h' : ((l ^ 3 : ℕ) : ℝ) ≤ (((restCell l v Y y).card + 1 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have hlR : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hl3R : (125 : ℝ) ≤ (l : ℝ) ^ 3 := by exact_mod_cast hl3
  obtain ⟨f1, f2⟩ := flip_integral (cellIdx l v) (insert y Y) (g y) (hg.2 y) (cellIdx l v y) s hsA
  obtain ⟨h1, h2⟩ := shift_le l v s _ (fun ω => by split_ifs <;> positivity) f1
  -- few flipped spins, also with the one at `s`
  have hle : ∀ ω : T3 L → Label (T3 L), (if ¬Flipped l v ω s ∧ Quiet κ l v Y ω (cellIdx l v s) then
      (if cellIdx l v y = cellIdx l v s ∧ y ≠ s then ‖amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0) else 0) ≤
      if ¬Flipped l v ω s then (if s ∈ (addFlip l v ω s (cellIdx l v y)).2 ∧
        4 * (addFlip l v ω s (cellIdx l v y)).2.card ≤ (cellSites (cellIdx l v) (insert y Y) (cellIdx l v y)).card then
        ‖ampl (cellIdx l v) (insert y Y) (addFlip l v ω s) (g y)‖ ^ 2 else 0) else 0 := by
    intro ω
    by_cases hF : Flipped l v ω s
    · simp [hF]
    by_cases hQ : Quiet κ l v Y ω (cellIdx l v s)
    · rw [ite_eq_left ⟨hF, hQ⟩, ite_eq_left ⟨hys, hne⟩, ite_eq_left hF, ite_eq_left]
      · exact le_rfl
      · have e : (addFlip l v ω s (cellIdx l v y)).2 = insert s (ω (cellIdx l v s)).2 := by
          rw [hys, addFlip, Function.update_self]
        rw [e]
        refine ⟨Finset.mem_insert_self _ _, ?_⟩
        have h3 := Finset.card_insert_le s (ω (cellIdx l v s)).2
        have h4 := hQ.2
        have h5 : κ ^ 2 ≤ 1 / 16 := by nlinarith
        have h6 : (((ω (cellIdx l v s)).2.card : ℝ)) ≤ 1 / 16 * (l : ℝ) ^ 2 :=
          h4.trans (mul_le_mul_of_nonneg_right h5 (sq_nonneg _))
        have h7 : ((4 * (insert s (ω (cellIdx l v s)).2).card : ℕ) : ℝ) ≤ ((restCell l v Y y).card : ℝ) := by
          have h8 : (((insert s (ω (cellIdx l v s)).2).card : ℕ) : ℝ) ≤ (ω (cellIdx l v s)).2.card + 1 := by
            exact_mod_cast h3
          push_cast
          have h9 : 5 * (l : ℝ) ^ 2 ≤ (l : ℝ) ^ 3 := by nlinarith [sq_nonneg (l : ℝ)]
          nlinarith
        exact_mod_cast h7
    · rw [ite_eq_right fun h => hQ h.2, ite_eq_left hF]
      split_ifs <;> positivity
  have hmeas : Measurable fun ω => if ¬Flipped l v ω s ∧ Quiet κ l v Y ω (cellIdx l v s) then
      (if cellIdx l v y = cellIdx l v s ∧ y ≠ s then ‖amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0) else 0 := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurable_flips fun B => s ∉ B (cellIdx l v s) ∧ (∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v s) ∧
        ((B (cellIdx l v s)).card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2
    · simp only [hys, hne, ne_eq, not_false_eq_true, and_self, ite_true]
      exact ((measurable_amplAt l v Y g y).comp (measurable_addFlip l v s)).norm.pow_const 2
  have hint := h1.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
    exact hle ω)
  refine ⟨hint, ?_⟩
  rw [ite_eq_left hsA]
  refine (integral_mono hint h1 hle).trans (h2.trans (f2.trans ?_))
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun q _ => weight_pairE_nonneg s q (g y))
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

/-- The weight for fixed positions of the other holes. -/
private lemma weight_fixed (l : ℕ) (hl : 5 ≤ l) (hL : 16 * l ≤ L) (v : T3 L) (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4)
    (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (hg : IsHoleFamily Y g) :
    Integrable (fun ω => errWeight κ l v Y g ω) (allMeasure _ _) ∧
    ∫ ω, errWeight κ l v Y g ω ∂allMeasure _ _ ≤ 8 / (l : ℝ) ^ 3 * ∑ y, nearPairs l Y y (g y) := by
  classical
  have each := weight_pair l hl hL v κ hκ hκ1 Y g hg
  have heq : (fun ω => errWeight κ l v Y g ω) = fun ω => ∑ s, ∑ y,
      if ¬Flipped l v ω s ∧ Quiet κ l v Y ω (cellIdx l v s) then
        (if cellIdx l v y = cellIdx l v s ∧ y ≠ s then ‖amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0) else 0 := by
    funext ω
    unfold errWeight
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : ¬Flipped l v ω s ∧ Quiet κ l v Y ω (cellIdx l v s)
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h, Finset.sum_const_zero]
  rw [heq]
  have hi := fun s (_ : s ∈ (Finset.univ : Finset (T3 L))) =>
    integrable_finsetSum Finset.univ fun y (_ : y ∈ (Finset.univ : Finset (T3 L))) => (each s y).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  calc _ ≤ ∑ s, ∑ y, (if s ∈ restCell l v Y y then
        8 / (l : ℝ) ^ 3 * ∑ q ∈ (restCell l v Y y).erase s, HubbardDoping.Spin.pairE s q (g y) else 0) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [integral_finsetSum _ fun y _ => (each s y).1]
        exact Finset.sum_le_sum fun y _ => (each s y).2
    _ = ∑ y, 8 / (l : ℝ) ^ 3 * ∑ s ∈ restCell l v Y y, ∑ q ∈ (restCell l v Y y).erase s,
          HubbardDoping.Spin.pairE s q (g y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    _ ≤ ∑ y, 8 / (l : ℝ) ^ 3 * nearPairs l Y y (g y) := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine sum_le_nearPairs l Y _ y (g y) fun q hq => ?_
        have h := (Finset.mem_filter.mp hq).2
        exact ⟨h.2, near_own_cell l hl hL v y q h.1⟩
    _ = _ := (Finset.mul_sum _ _ _).symm

end OneSite

/-- The weight of the labels, times the number of flipped spins, is small. -/
theorem weight_sum (hloop : LoopBound 3) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : T3 L)
    (κ : ℝ) (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ), 5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 / 4 →
    IsSignRule sg → (∀ X, Dummy X (f X)) →
    (∀ Y, Integrable (fun ω => errWeight κ l v Y (amp sg f Y) ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T3 L), ∫ ω, errWeight κ l v Y (amp sg f Y) ω ∂allMeasure _ _ ≤ C * (l : ℝ) ^ 5 * kinSum sg f := by
  obtain ⟨C, hC, H⟩ := reduction_loop_pair_sums 3 (by norm_num) hloop
  refine ⟨8 * C + 16, by positivity, ?_⟩
  intro L _ l v κ sg f hl hL hκ hκ1 hsg hf
  have hl0 : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hK := walk_kinSum_nonneg sg f
  have hL16 : 16 * l ≤ L := by
    have : (16 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have h := fun Y => weight_fixed l hl hL16 v κ hκ hκ1 Y (amp sg f Y) (walk_isHoleFamily_amp sg f hf Y)
  refine ⟨fun Y => (h Y).1, (Finset.sum_le_sum fun Y _ => (h Y).2).trans ?_⟩
  rw [← Finset.mul_sum]
  have h2 := (H L l sg f hl (by nlinarith) hsg hf).2.2
  have hl3 : (0 : ℝ) < (l : ℝ) ^ 3 := by positivity
  calc _ ≤ 8 / (l : ℝ) ^ 3 * (C * (l : ℝ) ^ (2 * 3) * ((l : ℝ) ^ 2 * kinSum sg f)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 8 * C * (l : ℝ) ^ 5 * kinSum sg f := by
        field_simp
    _ ≤ _ := by
        have : 0 ≤ (l : ℝ) ^ 5 * kinSum sg f := by positivity
        nlinarith

end HubbardTexture
