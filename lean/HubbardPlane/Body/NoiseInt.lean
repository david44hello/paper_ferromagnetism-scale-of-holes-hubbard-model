-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.Parts
public import HubbardPlane.Body.Coord

/-! # The uncertainties of a state, integrated over the labels -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory

private lemma amp_hole_family {L : ℕ} [NeZero L] (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ)
    (hf : ∀ X, Dummy X (f X)) (Y : Finset (T2 L)) : IsHoleFamily Y (amp sg f Y) := by
  classical
  constructor
  · intro x hx
    simp [amp, hx]
  · intro x σ hσ
    by_cases hx : x ∈ Y
    · simp [amp, hx]
    · simp only [amp, if_neg hx, Pi.smul_apply, hf (insert x Y) σ hσ, smul_zero]

private lemma integrate_finset_le {Ξ ι : Type*} [MeasurableSpace Ξ] {m : Measure Ξ} (s : Finset ι) (g : ι → Ξ → ℝ) (b : ι → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) m ∧ (∫ ω, g i ω ∂m) ≤ b i) :
    Integrable (fun ω => ∑ i ∈ s, g i ω) m ∧ (∫ ω, (∑ i ∈ s, g i ω) ∂m) ≤ ∑ i ∈ s, b i := by
  classical
  revert hg
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert i s hi ih =>
      intro hg
      have hgi := hg i (Finset.mem_insert_self i s)
      have hgs := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
      constructor
      · simp only [Finset.sum_insert hi]
        exact hgi.1.add hgs.1
      · simp only [Finset.sum_insert hi]
        rw [integral_add hgi.1 hgs.1]
        exact add_le_add hgi.2 hgs.2

private lemma integrate_sum_le {Ξ ι : Type*} [MeasurableSpace Ξ] [Fintype ι] {m : Measure Ξ} (g : ι → Ξ → ℝ) (b : ι → ℝ)
    (hg : ∀ i, Integrable (g i) m ∧ (∫ ω, g i ω ∂m) ≤ b i) :
    Integrable (fun ω => ∑ i, g i ω) m ∧ (∫ ω, (∑ i, g i ω) ∂m) ≤ ∑ i, b i :=
  integrate_finset_le Finset.univ g b (fun i _ => hg i)

private lemma validIdx_nbr {L : ℕ} [NeZero L] (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v x : T2 L) (k : Option (Fin 2 × Bool)) :
    ValidIdx l (nbr l (cellIdx l v x) k) := by
  intro j
  have hcell : ∀ i, (cellIdx l v x i).val < L / l := cellIdx_val_lt l hl hL v x
  rcases k with _ | ⟨a, b⟩
  · exact hcell j
  · cases b with
    | false =>
        by_cases hja : j = a
        · subst hja
          exact (nxt_prv_val_lt l hl hL (cellIdx l v x) j (hcell j)).2
        · simp only [nbr, prvCell, Function.update_of_ne hja]
          exact hcell j
    | true =>
        by_cases hja : j = a
        · subst hja
          exact (nxt_prv_val_lt l hl hL (cellIdx l v x) j (hcell j)).1
        · simp only [nbr, nxtCell, Function.update_of_ne hja]
          exact hcell j

private lemma sum_option_const (c : ℝ) : (∑ _k : Option (Fin 2 × Bool), c) = 5 * c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_option, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  push_cast
  ring

/-- The function `N_D` vanishes on the flipped sites. -/
theorem nAmp_flipped {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L))
    (I x : T2 L) (hx : Flipped l v ω x) : nAmp l v Y g ω I x = 0 := by
  have hxA : x ∉ cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) := by
    simp [cellSites]
  have hcell : cellVec (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x)) (ω (cellIdx l v x)) = 0 := by
    rw [cellVec, if_neg fun h => hxA (h.1 hx)]
  by_cases hI : I = cellIdx l v x
  · have hlow : lowVec (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x)) (ω (cellIdx l v x)) = 0 := by
      rw [lowVec, hcell, Matrix.mulVec_zero, smul_zero]
    simp [nAmp, hI, hlow]
  · have hmem : cellIdx l v x ∈ Finset.univ.erase I := Finset.mem_erase.mpr ⟨Ne.symm hI, Finset.mem_univ _⟩
    have hprod : ∀ σ, (∏ k ∈ Finset.univ.erase I, cellVec (cellSites (cellIdx l v) (insert x Y) k) (ω k) σ) = 0 :=
      fun σ => Finset.prod_eq_zero hmem (by simp [hcell])
    simp [nAmp, hprod]

/-- The integrals of the first two sums over the uncertainties, for the amplitudes of a state. -/
theorem noise_total : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L) (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ),
    5 ≤ l → 4 * l ≤ L → (∀ X, Dummy X (f X)) →
    Integrable (fun ω => ∑ Y : Finset (T2 L), rawSize l v Y ω (nAmp l v Y (amp sg f Y) ω)) (allMeasure _ _) ∧
    ∫ ω, (∑ Y : Finset (T2 L), rawSize l v Y ω (nAmp l v Y (amp sg f Y) ω)) ∂allMeasure _ _ ≤ C / (l : ℝ) ^ 2 * holeSum sg f ∧
    Integrable (fun ω => ∑ Y : Finset (T2 L), rawFree l v Y ω (nAmp l v Y (amp sg f Y) ω)) (allMeasure _ _) ∧
    ∫ ω, (∑ Y : Finset (T2 L), rawFree l v Y ω (nAmp l v Y (amp sg f Y) ω)) ∂allMeasure _ _ ≤ C / (l : ℝ) ^ 2 * kinSum sg f := by
  obtain ⟨C₁, hC₁, hSize⟩ := noise_size
  obtain ⟨C₂, hC₂, hFree⟩ := noise_free
  refine ⟨5 * (C₁ + C₂), by linarith, ?_⟩
  intro L _ l v sg f hl hL hf
  have hS : Integrable (fun ω => ∑ Y : Finset (T2 L), rawSize l v Y ω (nAmp l v Y (amp sg f Y) ω)) (allMeasure _ _) ∧
      ∫ ω, (∑ Y : Finset (T2 L), rawSize l v Y ω (nAmp l v Y (amp sg f Y) ω)) ∂allMeasure _ _ ≤
        ∑ Y : Finset (T2 L), ∑ x : T2 L, ∑ _k : Option (Fin 2 × Bool), (C₁ / (l : ℝ) ^ 2 * sqn (amp sg f Y x)) := by
    refine integrate_sum_le _ _ fun Y => ?_
    unfold rawSize
    refine integrate_sum_le _ _ fun x => ?_
    refine integrate_sum_le _ _ fun k => ?_
    exact hSize L l v Y (amp sg f Y) (nbr l (cellIdx l v x) k) x hl hL
      (validIdx_nbr l (by omega) (by omega) v x k) (amp_hole_family sg f hf Y)
  have hF : Integrable (fun ω => ∑ Y : Finset (T2 L), rawFree l v Y ω (nAmp l v Y (amp sg f Y) ω)) (allMeasure _ _) ∧
      ∫ ω, (∑ Y : Finset (T2 L), rawFree l v Y ω (nAmp l v Y (amp sg f Y) ω)) ∂allMeasure _ _ ≤
        ∑ Y : Finset (T2 L), ∑ a : Fin 2, ∑ x : T2 L, ∑ _k : Option (Fin 2 × Bool),
          (C₂ / (l : ℝ) ^ 2 * sqn (hopVec (amp sg f Y) a x)) := by
    refine integrate_sum_le _ _ fun Y => ?_
    unfold rawFree
    refine integrate_sum_le _ _ fun a => ?_
    refine integrate_sum_le _ _ fun x => ?_
    refine integrate_sum_le _ _ fun k => ?_
    exact hFree L l v Y (amp sg f Y) (nbr l (cellIdx l v x) k) x a hl hL
      (validIdx_nbr l (by omega) (by omega) v x k) (amp_hole_family sg f hf Y)
  have hhole : 0 ≤ holeSum sg f := by
    unfold holeSum sqn
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hkin : 0 ≤ kinSum sg f := by
    unfold kinSum sqn
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS_rhs : (∑ Y : Finset (T2 L), ∑ x : T2 L, ∑ _k : Option (Fin 2 × Bool),
      (C₁ / (l : ℝ) ^ 2 * sqn (amp sg f Y x))) = 5 * C₁ / (l : ℝ) ^ 2 * holeSum sg f := by
    calc
      (∑ Y : Finset (T2 L), ∑ x : T2 L, ∑ _k : Option (Fin 2 × Bool),
          (C₁ / (l : ℝ) ^ 2 * sqn (amp sg f Y x)))
        = ∑ Y : Finset (T2 L), ∑ x : T2 L, (5 * C₁ / (l : ℝ) ^ 2) * sqn (amp sg f Y x) := by
            refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun x _ => ?_
            rw [sum_option_const]
            ring
      _ = 5 * C₁ / (l : ℝ) ^ 2 * holeSum sg f := by
            simp only [holeSum, Finset.mul_sum]
  have hF_rhs : (∑ Y : Finset (T2 L), ∑ a : Fin 2, ∑ x : T2 L, ∑ _k : Option (Fin 2 × Bool),
      (C₂ / (l : ℝ) ^ 2 * sqn (hopVec (amp sg f Y) a x))) = 5 * C₂ / (l : ℝ) ^ 2 * kinSum sg f := by
    calc
      (∑ Y : Finset (T2 L), ∑ a : Fin 2, ∑ x : T2 L, ∑ _k : Option (Fin 2 × Bool),
          (C₂ / (l : ℝ) ^ 2 * sqn (hopVec (amp sg f Y) a x)))
        = ∑ Y : Finset (T2 L), ∑ a : Fin 2, ∑ x : T2 L,
            (5 * C₂ / (l : ℝ) ^ 2) * sqn (hopVec (amp sg f Y) a x) := by
            refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun x _ => ?_
            rw [sum_option_const]
            ring
      _ = 5 * C₂ / (l : ℝ) ^ 2 * kinSum sg f := by
            simp only [kinSum, Finset.mul_sum]
  refine ⟨hS.1, ?_, hF.1, ?_⟩
  · refine hS.2.trans ?_
    rw [hS_rhs]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)) hhole
  · refine hF.2.trans ?_
    rw [hF_rhs]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)) hkin

end HubbardPlane
