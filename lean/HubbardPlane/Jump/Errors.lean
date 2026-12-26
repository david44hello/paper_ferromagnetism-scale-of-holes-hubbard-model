-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Jump.Transport
public import HubbardPlane.Jump.LabelHop

/-! # The integrals of the error terms -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory

section Aux

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- The amplitudes for fixed positions of the other holes. -/
lemma walk_isHoleFamily_amp (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (hf : ∀ X, Dummy X (f X))
    (Y : Finset (T2 L)) : IsHoleFamily Y (amp sg f Y) := by
  refine ⟨fun x hx => by simp [amp, hx], fun x σ hσ => ?_⟩
  by_cases hx : x ∈ Y
  · simp [amp, hx]
  · simp [amp, hx, hf (insert x Y) σ hσ]

omit [NeZero L] in
lemma flipped_addFlip_of_ne (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) {y z : T2 L} (h : z ≠ y) :
    Flipped l v (addFlip l v ω y) z ↔ Flipped l v ω z := by
  unfold Flipped addFlip
  by_cases hc : cellIdx l v z = cellIdx l v y
  · rw [hc, Function.update_self]
    simp [h]
  · rw [Function.update_of_ne hc]

open Classical in
/-- The sum over the labels without the flipped site `y`, for a function of the label with this site. -/
lemma shift_le (l : ℕ) (v y : T2 L) (φ : (T2 L → Label (T2 L)) → ℝ) (h0 : ∀ ω, 0 ≤ φ ω)
    (hφ : Integrable φ (allMeasure _ _)) :
    Integrable (fun ω => if ¬Flipped l v ω y then φ (addFlip l v ω y) else 0) (allMeasure _ _) ∧
    ∫ ω, (if ¬Flipped l v ω y then φ (addFlip l v ω y) else 0) ∂allMeasure _ _ ≤ ∫ ω, φ ω ∂allMeasure _ _ := by
  have hm : MeasurableSet {ω : T2 L → Label (T2 L) | Flipped l v ω y} :=
    measurable_flips fun B => y ∈ B (cellIdx l v y)
  have hi : Integrable (fun ω => if Flipped l v ω y then φ ω else 0) (allMeasure _ _) := hφ.indicator hm
  obtain ⟨h1, h2⟩ := label_shift l v y φ h0 hi
  refine ⟨h1, h2.le.trans (integral_mono hi hφ fun ω => ?_)⟩
  simp only
  split_ifs
  · exact le_rfl
  · exact h0 ω

/-- The integer vectors with entries of absolute value at most `ρ`. -/
def offBox (ρ : ℕ) : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(ρ : ℤ)) ρ

lemma mem_offBox {ρ : ℕ} {u : Fin 2 → ℤ} : u ∈ offBox ρ ↔ ∀ j, |u j| ≤ ρ := by
  simp [offBox, abs_le]

lemma card_offBox (ρ : ℕ) : (offBox ρ).card = (2 * ρ + 1) ^ 2 := by
  rw [offBox, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

open Classical in
/-- A sum over all sites near `x` is at most the sum over all offsets. -/
lemma sum_near_le (ρ : ℕ) (x : T2 L) (F : T2 L → ℝ) (hF : ∀ y, 0 ≤ F y) :
    ∑ y, (if Near ρ x y then F y else 0) ≤ ∑ u ∈ offBox ρ, F (x + tor2 u) := by
  calc ∑ y, (if Near ρ x y then F y else 0) ≤ ∑ y, ∑ u ∈ offBox ρ, (if x + tor2 u = y then F y else 0) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have h0 : ∀ u ∈ offBox ρ, 0 ≤ (if x + tor2 u = y then F y else 0) := by
          intro u _
          split_ifs
          · exact hF y
          · exact le_rfl
        split_ifs with h
        · obtain ⟨u, hu, rfl⟩ := h
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum h0 (mem_offBox.mpr hu))
          exact (ite_eq_left rfl).symm
        · exact Finset.sum_nonneg h0
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_ite_eq]
        simp

end Aux

open Classical in
/-- **Corollary E.3 (a)** for fixed positions of the other holes. -/
lemma integral_errPair_le {L : ℕ} [NeZero L] (ρ l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (hg : IsHoleFamily Y g) :
    Integrable (fun ω => errPair ρ l v Y g ω) (allMeasure _ _) ∧
    ∫ ω, errPair ρ l v Y g ω ∂allMeasure _ _ ≤ ∑ u ∈ offBox ρ, ∑ x, sqn (longHop g x (x + tor2 u)) := by
  have each : ∀ x x' : T2 L,
      Integrable (fun ω => if cellIdx l v x = cellIdx l v x' ∧ Near ρ x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x' then
        ‖amplAt l v Y g ω x' - amplAt l v Y g ω x‖ ^ 2 else 0) (allMeasure _ _) ∧
      ∫ ω, (if cellIdx l v x = cellIdx l v x' ∧ Near ρ x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x' then
        ‖amplAt l v Y g ω x' - amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
        if Near ρ x x' then sqn (longHop g x x') else 0 := by
    intro x x'
    by_cases hc : cellIdx l v x = cellIdx l v x'
    · by_cases hn : Near ρ x x'
      · simp only [hc, hn, true_and, ite_true]
        exact label_long_hop l v Y g hg x x' hc
      · simp [hn]
    · simp only [hc, false_and, ite_false, integral_zero]
      refine ⟨integrable_zero _ _ _, ?_⟩
      split_ifs
      · exact walk_sqn_nonneg _
      · exact le_rfl
  have hi : ∀ x ∈ (Finset.univ : Finset (T2 L)), Integrable (fun ω => ∑ x', if cellIdx l v x = cellIdx l v x' ∧
      Near ρ x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x' then ‖amplAt l v Y g ω x' - amplAt l v Y g ω x‖ ^ 2 else 0)
      (allMeasure _ _) := fun x _ => integrable_finsetSum _ fun x' _ => (each x x').1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold errPair
  rw [integral_finsetSum _ hi, Finset.sum_comm (s := offBox ρ)]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [integral_finsetSum _ fun x' _ => (each x x').1]
  exact (Finset.sum_le_sum fun x' _ => (each x x').2).trans
    (sum_near_le ρ x (fun x' => sqn (longHop g x x')) fun _ => walk_sqn_nonneg _)

/-- **Corollary E.3 (a)**, for pairs of sites with distance at most `ρ`. -/
theorem pair_sum (hloop : LoopBound 2) (htwo : TwoHoleBound 2) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (l ρ : ℕ) (v : T2 L)
    (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ), 1 ≤ ρ → C * ρ ≤ L → IsSignRule sg →
    (∀ X, Dummy X (f X)) →
    (∀ Y, Integrable (fun ω => errPair ρ l v Y (amp sg f Y) ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T2 L), ∫ ω, errPair ρ l v Y (amp sg f Y) ω ∂allMeasure _ _ ≤ C * (ρ : ℝ) ^ 4 * kinSum sg f := by
  obtain ⟨C, hC, H⟩ := long_hop hloop htwo
  refine ⟨9 * C, by positivity, ?_⟩
  intro L _ l ρ v sg f hρ hL hsg hf
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hK := walk_kinSum_nonneg sg f
  have h := fun Y => integral_errPair_le ρ l v Y (amp sg f Y) (walk_isHoleFamily_amp sg f hf Y)
  refine ⟨fun Y => (h Y).1, ?_⟩
  calc _ ≤ ∑ Y : Finset (T2 L), ∑ u ∈ offBox ρ, ∑ x, sqn (longHop (amp sg f Y) x (x + tor2 u)) :=
        Finset.sum_le_sum fun Y _ => (h Y).2
    _ = ∑ u ∈ offBox ρ, ∑ Y : Finset (T2 L), ∑ x, sqn (longHop (amp sg f Y) x (x + tor2 u)) := Finset.sum_comm
    _ ≤ ∑ u ∈ offBox ρ, C * (ρ : ℝ) ^ 2 * kinSum sg f :=
        Finset.sum_le_sum fun u hu => H L ρ sg f u hρ (by nlinarith) hsg hf (mem_offBox.mp hu)
    _ = (2 * (ρ : ℝ) + 1) ^ 2 * (C * (ρ : ℝ) ^ 2 * kinSum sg f) := by
        rw [Finset.sum_const, card_offBox, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (3 * (ρ : ℝ)) ^ 2 * (C * (ρ : ℝ) ^ 2 * kinSum sg f) := by
        gcongr
        linarith
    _ = _ := by ring

open Classical in
/-- The dipoles for fixed positions of the other holes. -/
lemma integral_errDip_le {L : ℕ} [NeZero L] (hL : 2 ≤ L) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (hg : IsHoleFamily Y g) :
    Integrable (fun ω => errDip l v Y g a ω) (allMeasure _ _) ∧
    ∫ ω, errDip l v Y g a ω ∂allMeasure _ _ ≤ ∑ x, sqn (longHop g x (x + tor2 (Pi.single a 2))) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hee : (ee a : T2 L) ≠ 0 := by
    intro h
    have := congrFun h a
    simp at this
  have each : ∀ s : T2 L,
      Integrable (fun ω => if ¬Flipped l v ω s ∧ cellIdx l v (s + ee a) = cellIdx l v s ∧
        cellIdx l v (s - ee a) = cellIdx l v s ∧ ¬Flipped l v ω (s + ee a) ∧ ¬Flipped l v ω (s - ee a) then
        ‖dipM l v Y g ω a s‖ ^ 2 else 0) (allMeasure _ _) ∧
      ∫ ω, (if ¬Flipped l v ω s ∧ cellIdx l v (s + ee a) = cellIdx l v s ∧
        cellIdx l v (s - ee a) = cellIdx l v s ∧ ¬Flipped l v ω (s + ee a) ∧ ¬Flipped l v ω (s - ee a) then
        ‖dipM l v Y g ω a s‖ ^ 2 else 0) ∂allMeasure _ _ ≤ sqn (longHop g (s - ee a) (s + ee a)) := by
    intro s
    by_cases hc : cellIdx l v (s + ee a) = cellIdx l v s ∧ cellIdx l v (s - ee a) = cellIdx l v s
    · obtain ⟨h1, h2⟩ := label_long_hop l v Y g hg (s - ee a) (s + ee a) (hc.2.trans hc.1.symm)
      obtain ⟨h3, h4⟩ := shift_le l v s (fun ω => if ¬Flipped l v ω (s - ee a) ∧ ¬Flipped l v ω (s + ee a) then
        ‖amplAt l v Y g ω (s + ee a) - amplAt l v Y g ω (s - ee a)‖ ^ 2 else 0)
        (fun ω => by split_ifs <;> positivity) h1
      have e1 : s - ee a ≠ s := by simp
      have e2 : s + ee a ≠ s := by simp
      have heq : (fun ω => if ¬Flipped l v ω s ∧ cellIdx l v (s + ee a) = cellIdx l v s ∧
          cellIdx l v (s - ee a) = cellIdx l v s ∧ ¬Flipped l v ω (s + ee a) ∧ ¬Flipped l v ω (s - ee a) then
          ‖dipM l v Y g ω a s‖ ^ 2 else 0) = fun ω => if ¬Flipped l v ω s then
            (if ¬Flipped l v (addFlip l v ω s) (s - ee a) ∧ ¬Flipped l v (addFlip l v ω s) (s + ee a) then
              ‖amplAt l v Y g (addFlip l v ω s) (s + ee a) - amplAt l v Y g (addFlip l v ω s) (s - ee a)‖ ^ 2 else 0)
            else 0 := by
        funext ω
        simp only [flipped_addFlip_of_ne l v ω e1, flipped_addFlip_of_ne l v ω e2, hc.1, hc.2, true_and, dipM]
        by_cases q1 : Flipped l v ω s <;> by_cases q2 : Flipped l v ω (s + ee a) <;>
          by_cases q3 : Flipped l v ω (s - ee a) <;> simp [q1, q2, q3]
      rw [heq]
      exact ⟨h3, h4.trans h2⟩
    · have heq : (fun ω => if ¬Flipped l v ω s ∧ cellIdx l v (s + ee a) = cellIdx l v s ∧
          cellIdx l v (s - ee a) = cellIdx l v s ∧ ¬Flipped l v ω (s + ee a) ∧ ¬Flipped l v ω (s - ee a) then
          ‖dipM l v Y g ω a s‖ ^ 2 else 0) = fun _ => 0 := by
        funext ω
        exact ite_eq_right fun h => hc ⟨h.2.1, h.2.2.1⟩
      rw [heq]
      exact ⟨integrable_zero _ _ _, by rw [integral_zero]; exact walk_sqn_nonneg _⟩
  refine ⟨integrable_finsetSum _ fun s _ => (each s).1, ?_⟩
  unfold errDip
  rw [integral_finsetSum _ fun s _ => (each s).1]
  refine (Finset.sum_le_sum fun s _ => (each s).2).trans (le_of_eq ?_)
  rw [← Equiv.sum_comp (Equiv.addRight (ee a : T2 L))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : x + ee a + ee a = x + tor2 (Pi.single a 2) := by
    rw [tor2_single, add_assoc, ← Pi.single_add]
    norm_num
  simp only [Equiv.coe_addRight, add_sub_cancel_right, e]

/-- The dipoles. -/
theorem dip_sum (hloop : LoopBound 2) (htwo : TwoHoleBound 2) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L)
    (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (a : Fin 2), C ≤ L → IsSignRule sg →
    (∀ X, Dummy X (f X)) →
    (∀ Y, Integrable (fun ω => errDip l v Y (amp sg f Y) a ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T2 L), ∫ ω, errDip l v Y (amp sg f Y) a ω ∂allMeasure _ _ ≤ C * kinSum sg f := by
  obtain ⟨C, hC, H⟩ := long_hop hloop htwo
  refine ⟨4 * C + 4, by positivity, ?_⟩
  intro L _ l v sg f a hL hsg hf
  have hK := walk_kinSum_nonneg sg f
  have hL4 : 4 ≤ L := by
    have : (4 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have h := fun Y => integral_errDip_le (by omega) l v Y (amp sg f Y) a (walk_isHoleFamily_amp sg f hf Y)
  refine ⟨fun Y => (h Y).1, (Finset.sum_le_sum fun Y _ => (h Y).2).trans ?_⟩
  have h2 := H L 2 sg f (Pi.single a 2) (by norm_num) (by push_cast; linarith) hsg hf
    (fun j => by by_cases hj : j = a <;> simp [hj])
  refine h2.trans ?_
  push_cast
  nlinarith

/-- The flipped spin next to the hole. -/
theorem self_sum {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2)
    (hg : IsHoleFamily Y g) :
    Integrable (fun ω => errSelf l v Y g a ω) (allMeasure _ _) ∧
    ∫ ω, errSelf l v Y g a ω ∂allMeasure _ _ ≤ ∑ x, sqn (g x) := by
  classical
  have each := fun s : T2 L => shift_le l v s (fun ω => ‖amplAt l v Y g ω (s - ee a)‖ ^ 2) (fun ω => sq_nonneg _)
    (integrable_amplAt l v Y g hg (s - ee a)).1
  have hi := fun s (_ : s ∈ (Finset.univ : Finset (T2 L))) => (each s).1
  unfold errSelf
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_sum fun s _ => (each s).2).trans (le_of_eq ?_)
  refine (Finset.sum_congr rfl fun s _ => (integrable_amplAt l v Y g hg (s - ee a)).2.1).trans ?_
  exact Equiv.sum_comp (Equiv.subRight (ee a : T2 L)) fun x => sqn (g x)

end HubbardPlane
