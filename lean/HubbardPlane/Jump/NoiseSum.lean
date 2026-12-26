-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Jump.Errors
public import HubbardPlane.Jump.Geometry

/-! # The uncertainties at two positions of the hole (Corollary E.3 (c)) -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory

open Classical in
/-- **Corollary E.3 (c)** for fixed positions of the other holes. -/
lemma integral_errNoise_le {L : ℕ} [NeZero L] (ρ l : ℕ) (hl : 5 ≤ l) (hL : 4 * l ≤ L) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g) (a : Fin 2) :
    Integrable (fun ω => errNoise ρ l v Y g a ω) (allMeasure _ _) ∧
    ∫ ω, errNoise ρ l v Y g a ω ∂allMeasure _ _ ≤ 12 / (l : ℝ) ^ 2 * ∑ u ∈ offBox ρ, ∑ x, sqn (longHop g x (x + tor2 u)) := by
  have hl0 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  let S : T2 L → Finset (T2 L) := fun x => {cellIdx l v x, nxtCell l (cellIdx l v x) a, prvCell l (cellIdx l v x) a}
  have hS : ∀ x, ∀ I ∈ S x, ∀ j, (I j).val < L / l := by
    intro x I hI
    have h1 := valid_cellIdx l (by omega) (by omega) v x
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl
    · exact h1
    · exact valid_nxt l (by omega) (by omega) _ a h1
    · exact valid_prv l (by omega) (by omega) _ a h1
  have hSc : ∀ x, ((S x).card : ℝ) ≤ 3 := fun x => by exact_mod_cast Finset.card_le_three
  let F : T2 L → T2 L → T2 L → (T2 L → Label (T2 L)) → ℝ := fun x x' I ω =>
    if (cellIdx l v x = cellIdx l v x' ∧ Near ρ x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x') ∧ Calm l v Y ω I then
      ‖nAmp l v Y g ω I x' - nAmp l v Y g ω I x‖ ^ 2 else 0
  have hF : ∀ ω, errNoise ρ l v Y g a ω = ∑ x, ∑ x', ∑ I ∈ S x, F x x' I ω := by
    intro ω
    unfold errNoise
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    by_cases h : cellIdx l v x = cellIdx l v x' ∧ Near ρ x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x'
    · rw [ite_eq_left h]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hI : Calm l v Y ω I
      · exact (ite_eq_left hI).trans (ite_eq_left ⟨h, hI⟩).symm
      · exact (ite_eq_right hI).trans (ite_eq_right fun h' => hI h'.2).symm
    · rw [ite_eq_right h]
      exact (Finset.sum_eq_zero fun I _ => ite_eq_right fun h' => h h'.1).symm
  have each : ∀ x x' I, I ∈ S x → Integrable (F x x' I) (allMeasure _ _) ∧ ∫ ω, F x x' I ω ∂allMeasure _ _ ≤
      if Near ρ x x' then 4 / (l : ℝ) ^ 2 * sqn (longHop g x x') else 0 := by
    intro x x' I hI
    have hnn : 0 ≤ if Near ρ x x' then 4 / (l : ℝ) ^ 2 * sqn (longHop g x x') else 0 := by
      split_ifs
      · exact mul_nonneg (by positivity) (walk_sqn_nonneg _)
      · exact le_rfl
    by_cases hc : cellIdx l v x = cellIdx l v x' ∧ Near ρ x x'
    · rw [ite_eq_left hc.2]
      have hm : MeasurableSet {ω : T2 L → Label (T2 L) | (cellIdx l v x = cellIdx l v x' ∧ Near ρ x x' ∧ ¬Flipped l v ω x ∧
          ¬Flipped l v ω x') ∧ Calm l v Y ω I} :=
        (measurable_flips fun B => cellIdx l v x = cellIdx l v x' ∧ Near ρ x x' ∧ x ∉ B (cellIdx l v x) ∧
          x' ∉ B (cellIdx l v x')).inter (measurable_calm l v Y I)
      exact noise_long l hl hL v Y g hg I x x' (hS x I hI) hc.1 _ hm fun ω h =>
        ⟨h.2, h.1.2.2.1, by have := h.1.2.2.2; unfold Flipped at this; rwa [hc.1]⟩
    · have hz : F x x' I = fun _ => 0 := funext fun ω => ite_eq_right fun h => hc ⟨h.1.1, h.1.2.1⟩
      rw [hz, integral_zero]
      exact ⟨integrable_zero _ _ _, hnn⟩
  have i1 : ∀ x x', Integrable (fun ω => ∑ I ∈ S x, F x x' I ω) (allMeasure _ _) := fun x x' =>
    integrable_finsetSum _ fun I hI => (each x x' I hI).1
  have i2 : ∀ x, Integrable (fun ω => ∑ x', ∑ I ∈ S x, F x x' I ω) (allMeasure _ _) := fun x =>
    integrable_finsetSum _ fun x' _ => i1 x x'
  have hfun : (fun ω => errNoise ρ l v Y g a ω) = fun ω => ∑ x, ∑ x', ∑ I ∈ S x, F x x' I ω := funext hF
  rw [hfun]
  refine ⟨integrable_finsetSum _ fun x _ => i2 x, ?_⟩
  rw [integral_finsetSum _ fun x _ => i2 x]
  have hx : ∀ x, ∫ ω, ∑ x', ∑ I ∈ S x, F x x' I ω ∂allMeasure _ _ ≤
      12 / (l : ℝ) ^ 2 * ∑ u ∈ offBox ρ, sqn (longHop g x (x + tor2 u)) := by
    intro x
    rw [integral_finsetSum _ fun x' _ => i1 x x']
    have h1 : ∀ x', ∫ ω, ∑ I ∈ S x, F x x' I ω ∂allMeasure _ _ ≤
        if Near ρ x x' then 12 / (l : ℝ) ^ 2 * sqn (longHop g x x') else 0 := by
      intro x'
      rw [integral_finsetSum _ fun I hI => (each x x' I hI).1]
      refine (Finset.sum_le_sum fun I hI => (each x x' I hI).2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      split_ifs
      · have h2 : 0 ≤ 4 / (l : ℝ) ^ 2 * sqn (longHop g x x') := mul_nonneg (by positivity) (walk_sqn_nonneg _)
        refine (mul_le_mul_of_nonneg_right (hSc x) h2).trans (le_of_eq ?_)
        ring
      · rw [mul_zero]
    refine (Finset.sum_le_sum fun x' _ => h1 x').trans ?_
    rw [Finset.mul_sum]
    exact sum_near_le ρ x (fun x' => 12 / (l : ℝ) ^ 2 * sqn (longHop g x x')) fun _ => mul_nonneg (by positivity) (walk_sqn_nonneg _)
  refine (Finset.sum_le_sum fun x _ => hx x).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- **Corollary E.3 (c)**, for the sites of one cell. -/
theorem noise_sum (hloop : LoopBound 2) (htwo : TwoHoleBound 2) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L)
    (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (a : Fin 2), 5 ≤ l → C * l ≤ L → IsSignRule sg →
    (∀ X, Dummy X (f X)) →
    (∀ Y, Integrable (fun ω => errNoise (2 * l) l v Y (amp sg f Y) a ω) (allMeasure _ _)) ∧
    ∑ Y : Finset (T2 L), ∫ ω, errNoise (2 * l) l v Y (amp sg f Y) a ω ∂allMeasure _ _ ≤ C * (l : ℝ) ^ 2 * kinSum sg f := by
  obtain ⟨C, hC, H⟩ := long_hop hloop htwo
  refine ⟨4 + 1200 * C, by positivity, ?_⟩
  intro L _ l v sg f a hl hL hsg hf
  have hl1 : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hK := walk_kinSum_nonneg sg f
  have hL4 : 4 * l ≤ L := by
    have : (4 : ℝ) * l ≤ L := by nlinarith
    exact_mod_cast this
  have hLC : C * ((2 * l : ℕ) : ℝ) ≤ L := by
    push_cast
    nlinarith
  have h := fun Y => integral_errNoise_le (2 * l) l hl hL4 v Y (amp sg f Y) (walk_isHoleFamily_amp sg f hf Y) a
  refine ⟨fun Y => (h Y).1, ?_⟩
  have hl0 : (0 : ℝ) < l := by linarith
  calc _ ≤ ∑ Y : Finset (T2 L), 12 / (l : ℝ) ^ 2 * ∑ u ∈ offBox (2 * l), ∑ x, sqn (longHop (amp sg f Y) x (x + tor2 u)) :=
        Finset.sum_le_sum fun Y _ => (h Y).2
    _ = 12 / (l : ℝ) ^ 2 * ∑ u ∈ offBox (2 * l), ∑ Y : Finset (T2 L), ∑ x, sqn (longHop (amp sg f Y) x (x + tor2 u)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 12 / (l : ℝ) ^ 2 * ∑ u ∈ offBox (2 * l), C * ((2 * l : ℕ) : ℝ) ^ 2 * kinSum sg f :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => H L (2 * l) sg f u (by omega) hLC hsg hf (mem_offBox.mp hu))
          (by positivity)
    _ = 12 / (l : ℝ) ^ 2 * ((4 * (l : ℝ) + 1) ^ 2 * (C * (2 * (l : ℝ)) ^ 2 * kinSum sg f)) := by
        rw [Finset.sum_const, card_offBox, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 12 / (l : ℝ) ^ 2 * ((5 * (l : ℝ)) ^ 2 * (C * (2 * (l : ℝ)) ^ 2 * kinSum sg f)) := by
        gcongr
        linarith
    _ = 1200 * C * (l : ℝ) ^ 2 * kinSum sg f := by
        field_simp
        ring
    _ ≤ _ := by
        gcongr
        linarith

end HubbardPlane
