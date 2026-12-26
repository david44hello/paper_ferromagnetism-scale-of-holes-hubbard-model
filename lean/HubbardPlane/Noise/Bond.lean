-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Noise.Cells
public import HubbardDoping.Body.Reduce
import all HubbardDoping.Spin.Wall
import all HubbardDoping.Body.Bonds
import all HubbardDoping.Body.Labels

/-! # The uncertainty at one position and its change along one bond

The cells are those of the torus, with at least `l²` sites. The conditions on the labels are given by an event `W`. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open MeasureTheory
open scoped ComplexConjugate Matrix

section Swap

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-! ### The spin that moves across the wall -/

lemma ampF_split (cell : V → ι) (X : Finset V) (F : Label V → Cfg V → ℂ) (i i' : ι) (hi : i ≠ i') (ω : ι → Label V)
    (Ψ : Cfg V → ℂ) : ampF cell X F i ω Ψ = ∑ σ : Cfg V, conj (F (ω i) σ * cellVec (cellSites cell X i') (ω i') σ *
      ∏ k ∈ (Finset.univ.erase i).erase i', cellVec (cellSites cell X k) (ω k) σ) * Ψ σ := by
  unfold ampF
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => cellVec (cellSites cell X k) (ω k) σ)
    (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i'⟩), mul_assoc]

private lemma lowVec_swap_off (S : Finset V) (p : Label V) (x y : V) (hx : x ∉ S) (hy : y ∉ S) (σ : Cfg V) :
    lowVec S p (swapCfg x y σ) = lowVec S p σ := by
  apply lowVec_congr
  intro z hz
  have hzx : z ≠ x := fun h => hx (h ▸ hz)
  have hzy : z ≠ y := fun h => hy (h ▸ hz)
  simp only [swapCfg, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy]

variable (cell : V → ι) (Y : Finset V) (x y : V) (hc : cell x ≠ cell y) (hx : x ∉ Y) (hy : y ∉ Y) (ω : ι → Label V)

include hc hx in
private lemma image_own : (insert y (cellSites cell (insert x Y) (cell x))).image (Equiv.swap x y) =
    cellSites cell (insert y Y) (cell x) := by
  have hxA : x ∉ cellSites cell (insert x Y) (cell x) := not_mem_cellSites_self cell Y x _
  have hyA : y ∉ cellSites cell (insert x Y) (cell x) := not_mem_cellSites_ne cell _ y _ hc.symm
  rw [cellSites_insert_own cell Y x y hc hx, Finset.image_insert, Equiv.swap_apply_right]
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rwa [swap_mem_iff_aux _ x y w hxA hyA]
  · intro hz
    exact Finset.mem_image.mpr ⟨Equiv.swap x y z, (swap_mem_iff_aux _ x y z hxA hyA).mpr hz, swap_twice_aux x y z⟩

include hc in
private lemma rest_swap (σ : Cfg V) : ∏ k ∈ (Finset.univ.erase (cell x)).erase (cell y),
      cellVec (cellSites cell (insert x Y) k) (ω k) (swapCfg x y σ) =
    ∏ k ∈ (Finset.univ.erase (cell x)).erase (cell y), cellVec (cellSites cell (insert y Y) k) (ω k) σ := by
  apply Finset.prod_congr rfl
  intro k hk
  have hky : cell y ≠ k := fun h => (Finset.mem_erase.mp hk).1 h.symm
  have hkx : cell x ≠ k := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 h.symm
  rw [cellSites_insert_other cell Y x y k hkx hky]
  exact cellVec_swap_off _ _ x y (not_mem_cellSites_ne cell _ x _ hkx) (not_mem_cellSites_ne cell _ y _ hky) σ

include hc hx hy in
/-- The uncertainty of the first cell. -/
private lemma hop_error_one (hBx : x ∉ (ω (cell x)).2) (hBy : y ∉ (ω (cell x)).2) (Ψ : Cfg V → ℂ) :
    ampF cell (insert y Y) (lowVec (cellSites cell (insert y Y) (cell x))) (cell x) ω (fun σ => Ψ (swapCfg x y σ)) -
        wallPhase (dirVec (ω (cell x)).1) (dirVec (ω (cell y)).1) *
          ampF cell (insert x Y) (lowVec (cellSites cell (insert x Y) (cell x))) (cell x) ω Ψ =
      ∑ σ : Cfg V, conj (lowWallVec (cellSites cell (insert x Y) (cell x)) (cellSites cell (insert y Y) (cell y)) y
        (ω (cell x)) (ω (cell y)) σ *
          ∏ k ∈ (Finset.univ.erase (cell x)).erase (cell y), cellVec (cellSites cell (insert x Y) k) (ω k) σ) * Ψ σ := by
  have e1 : ampF cell (insert y Y) (lowVec (cellSites cell (insert y Y) (cell x))) (cell x) ω (fun σ => Ψ (swapCfg x y σ)) =
      ∑ σ : Cfg V, conj ((lowVec (insert y (cellSites cell (insert x Y) (cell x))) (ω (cell x)) σ *
        cellVec (cellSites cell (insert y Y) (cell y)) (ω (cell y)) σ) *
          ∏ k ∈ (Finset.univ.erase (cell x)).erase (cell y), cellVec (cellSites cell (insert x Y) k) (ω k) σ) * Ψ σ := by
    rw [ampF_split cell _ _ _ (cell y) hc]
    refine Eq.trans ?_ ((cfgSwapEquiv x y).sum_comp (fun σ =>
      conj ((lowVec (insert y (cellSites cell (insert x Y) (cell x))) (ω (cell x)) σ *
          cellVec (cellSites cell (insert y Y) (cell y)) (ω (cell y)) σ) *
            ∏ k ∈ (Finset.univ.erase (cell x)).erase (cell y), cellVec (cellSites cell (insert x Y) k) (ω k) σ) * Ψ σ))
    apply Finset.sum_congr rfl
    intro σ _
    change _ = conj ((lowVec (insert y (cellSites cell (insert x Y) (cell x))) (ω (cell x)) (swapCfg x y σ) *
          cellVec (cellSites cell (insert y Y) (cell y)) (ω (cell y)) (swapCfg x y σ)) *
            ∏ k ∈ (Finset.univ.erase (cell x)).erase (cell y),
              cellVec (cellSites cell (insert x Y) k) (ω k) (swapCfg x y σ)) * Ψ (swapCfg x y σ)
    rw [rest_swap cell Y x y hc ω σ, cellVec_swap_off _ _ x y (not_mem_cellSites_ne cell _ x _ hc)
      (not_mem_cellSites_self cell Y y _) σ, ← lowVec_swap _ x y (ω (cell x)) hBx hBy σ, image_own cell Y x y hc hx]
  rw [e1, ampF_split cell (insert x Y) _ _ (cell y) hc, cellSites_insert_own cell Y y x hc.symm hy, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [lowWallVec, map_mul, map_sub, Complex.conj_conj]
  ring

include hc hx hy in
/-- The uncertainty of the second cell. -/
private lemma hop_error_two (hBx : x ∉ (ω (cell x)).2) (hBy : y ∉ (ω (cell x)).2) (Ψ : Cfg V → ℂ) :
    ampF cell (insert y Y) (lowVec (cellSites cell (insert y Y) (cell y))) (cell y) ω (fun σ => Ψ (swapCfg x y σ)) -
        wallPhase (dirVec (ω (cell x)).1) (dirVec (ω (cell y)).1) *
          ampF cell (insert x Y) (lowVec (cellSites cell (insert x Y) (cell y))) (cell y) ω Ψ =
      ∑ σ : Cfg V, conj (lowWallVec' (cellSites cell (insert x Y) (cell x)) (cellSites cell (insert y Y) (cell y)) y
        (ω (cell x)) (ω (cell y)) σ *
          ∏ k ∈ (Finset.univ.erase (cell x)).erase (cell y), cellVec (cellSites cell (insert x Y) k) (ω k) σ) * Ψ σ := by
  have e1 : ampF cell (insert y Y) (lowVec (cellSites cell (insert y Y) (cell y))) (cell y) ω (fun σ => Ψ (swapCfg x y σ)) =
      ∑ σ : Cfg V, conj ((lowVec (cellSites cell (insert y Y) (cell y)) (ω (cell y)) σ *
        cellVec (insert y (cellSites cell (insert x Y) (cell x))) (ω (cell x)) σ) *
          ∏ k ∈ (Finset.univ.erase (cell x)).erase (cell y), cellVec (cellSites cell (insert x Y) k) (ω k) σ) * Ψ σ := by
    rw [ampF_split cell _ _ _ (cell x) hc.symm, Finset.erase_right_comm]
    refine Eq.trans ?_ ((cfgSwapEquiv x y).sum_comp (fun σ =>
      conj ((lowVec (cellSites cell (insert y Y) (cell y)) (ω (cell y)) σ *
          cellVec (insert y (cellSites cell (insert x Y) (cell x))) (ω (cell x)) σ) *
            ∏ k ∈ (Finset.univ.erase (cell x)).erase (cell y), cellVec (cellSites cell (insert x Y) k) (ω k) σ) * Ψ σ))
    apply Finset.sum_congr rfl
    intro σ _
    change _ = conj ((lowVec (cellSites cell (insert y Y) (cell y)) (ω (cell y)) (swapCfg x y σ) *
          cellVec (insert y (cellSites cell (insert x Y) (cell x))) (ω (cell x)) (swapCfg x y σ)) *
            ∏ k ∈ (Finset.univ.erase (cell x)).erase (cell y),
              cellVec (cellSites cell (insert x Y) k) (ω k) (swapCfg x y σ)) * Ψ (swapCfg x y σ)
    rw [rest_swap cell Y x y hc ω σ, lowVec_swap_off _ _ x y (not_mem_cellSites_ne cell _ x _ hc)
      (not_mem_cellSites_self cell Y y _) σ, ← cellVec_swap_image_aux _ x y (ω (cell x)) hBx hBy σ, image_own cell Y x y hc hx]
  rw [e1, ampF_split cell (insert x Y) _ _ (cell x) hc.symm, Finset.erase_right_comm,
    cellSites_insert_own cell Y y x hc.symm hy, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [lowWallVec', map_mul, map_sub, Complex.conj_conj]
  ring

/-- If the set of flipped sites does not lie in its cell, the amplitude is zero. -/
private lemma ampF_zero (X : Finset V) (i j : ι) (Ψ : Cfg V → ℂ) (h : ¬(ω j).2 ⊆ cellSites cell X j) :
    ampF cell X (lowVec (cellSites cell X i)) i ω Ψ = 0 := by
  unfold ampF
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases hj : j = i
  · subst hj
    rw [lowVec_zero h, zero_mul, map_zero, zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) (cellVec_zero_of_not_subset _ _ h σ), mul_zero,
      map_zero, zero_mul]

end Swap

section Torus

variable {L : ℕ} [NeZero L]

/-- Every name of a cell belongs to a site. -/
lemma exists_site (l : ℕ) (hl : 1 ≤ l) (v I : T2 L) (hI : ∀ j, (I j).val < L / l) : ∃ z : T2 L, cellIdx l v z = I := by
  refine ⟨fun j => v j + (((I j).val * l : ℕ) : ZMod L), funext fun j => ?_⟩
  have h1 : (I j).val * l < L := by
    have h2 := hI j
    have h3 : ((I j).val + 1) * l ≤ L / l * l := Nat.mul_le_mul_right l h2
    have h4 := Nat.div_mul_le_self L l
    nlinarith
  have h2 : (v j + (((I j).val * l : ℕ) : ZMod L) - v j).val = (I j).val * l := by
    rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt h1]
  simp only [cellIdx, h2]
  rw [Nat.mul_div_cancel _ (by omega : 0 < l), min_eq_left (by have := hI j; omega), ZMod.natCast_zmod_val]

private lemma ite_le {P Q : Prop} {hP : Decidable P} {hQ : Decidable Q} (h : P → Q) {a : ℝ} (ha : 0 ≤ a) :
    (if P then a else 0) ≤ if Q then a else 0 := by
  by_cases hp : P
  · rw [ite_eq_left hp, ite_eq_left (h hp)]
  · rw [ite_eq_right hp]
    split_ifs
    · exact ha
    · exact le_rfl

private lemma ite_nn {P : Prop} {hP : Decidable P} {a : ℝ} (ha : 0 ≤ a) : 0 ≤ if P then a else 0 := by
  split_ifs
  · exact ha
  · exact le_rfl

/-- **Lemma D.1 (a)** for a general state, and for labels in an event `W`. -/
theorem noise_restricted (l : ℕ) (hl : 5 ≤ l) (hL : 4 * l ≤ L) (v : T2 L) (Y : Finset (T2 L)) (x I : T2 L)
    (hI : ∀ j, (I j).val < L / l) (Ψ : Cfg (T2 L) → ℂ) (hΨ : Dummy (insert x Y) Ψ)
    (W : (T2 L → Label (T2 L)) → Prop) [DecidablePred W] (hW : MeasurableSet {ω | W ω})
    (hc : ∀ ω, W ω → (∀ z ∈ Y, cellIdx l v z ≠ I) ∧ 8 * (ω I).2.card ≤ l ^ 2) :
    Integrable (fun ω => if W ω then ‖ampF (cellIdx l v) (insert x Y) (lowVec (cellSites (cellIdx l v) (insert x Y) I)) I ω Ψ‖ ^ 2
      else 0) (allMeasure _ _) ∧
    ∫ ω, (if W ω then ‖ampF (cellIdx l v) (insert x Y) (lowVec (cellSites (cellIdx l v) (insert x Y) I)) I ω Ψ‖ ^ 2 else 0)
      ∂allMeasure _ _ ≤ 4 / (l : ℝ) ^ 2 * sqn Ψ := by
  have hN := sqn_nn Ψ
  by_cases hY : ∀ z ∈ Y, cellIdx l v z ≠ I
  swap
  · have hnot : ∀ ω, ¬W ω := fun ω h => hY (hc ω h).1
    simp only [hnot, ite_false, integral_zero]
    exact ⟨integrable_zero _ _ _, by positivity⟩
  obtain ⟨z, hz⟩ := exists_site l (by omega) v I hI
  have hcard := (cell_card_bounds l (by omega) (by omega) v z x (insert x Y) (by
    intro w hw hwc
    rcases Finset.mem_insert.mp hw with h | h
    · exact h
    · exact absurd (hwc.trans hz) (hY w h))).2.2.1
  rw [hz] at hcard
  set A := cellSites (cellIdx l v) (insert x Y) I with hA
  have hl2 : 25 ≤ l ^ 2 := by nlinarith
  have hnt : ∃ I' : T2 L, I ≠ I' := by
    refine ⟨I + ee 0, fun h => ?_⟩
    have h1 : (ee 0 : T2 L) = 0 := left_eq_add.1 h
    have h2 := congrFun h1 0
    simp only [Pi.single_eq_same, Pi.zero_apply] at h2
    have : Fact (1 < L) := ⟨by omega⟩
    exact one_ne_zero h2
  obtain ⟨I', hII⟩ := hnt
  obtain ⟨h1, h2⟩ := low_cell_bound (cellIdx l v) (insert x Y) Ψ hΨ I I' hII (l ^ 2) (by rw [← hA]; omega)
    (by rw [← hA]; omega)
  have hle : ∀ ω, (if W ω then ‖ampF (cellIdx l v) (insert x Y) (lowVec A) I ω Ψ‖ ^ 2 else 0) ≤
      if 8 * (ω I).2.card ≤ l ^ 2 then ‖ampF (cellIdx l v) (insert x Y) (lowVec A) I ω Ψ‖ ^ 2 else 0 := fun ω =>
    ite_le (fun h => (hc ω h).2) (sq_nonneg _)
  have hm : Measurable fun ω => if W ω then ‖ampF (cellIdx l v) (insert x Y) (lowVec A) I ω Ψ‖ ^ 2 else 0 :=
    Measurable.ite hW ((measurable_ampF _ _ _ (measurable_lowVec A) I Ψ).norm.pow_const 2) measurable_const
  have hint := h1.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
    exact hle ω)
  refine ⟨hint, (integral_mono hint h1 hle).trans (h2.trans (mul_le_mul_of_nonneg_right ?_ hN))⟩
  have h3 : (l : ℝ) ^ 2 ≤ 2 * (A.card : ℝ) := by exact_mod_cast (by omega : l ^ 2 ≤ 2 * A.card)
  have hl0 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ (by linarith) hl0]
  linarith

/-- **Lemma D.1 (b)**, for the hop between any two sites of one cell that are not flipped. -/
theorem noise_long (l : ℕ) (hl : 5 ≤ l) (hL : 4 * l ≤ L) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (hg : IsHoleFamily Y g) (I x y : T2 L) (hI : ∀ j, (I j).val < L / l) (hxy : cellIdx l v x = cellIdx l v y)
    (W : (T2 L → Label (T2 L)) → Prop) [DecidablePred W] (hW : MeasurableSet {ω | W ω})
    (hc : ∀ ω, W ω → ((∀ z ∈ Y, cellIdx l v z ≠ I) ∧ 8 * (ω I).2.card ≤ l ^ 2) ∧ x ∉ (ω (cellIdx l v x)).2 ∧
      y ∉ (ω (cellIdx l v x)).2) :
    Integrable (fun ω => if W ω then ‖nAmp l v Y g ω I y - nAmp l v Y g ω I x‖ ^ 2 else 0) (allMeasure _ _) ∧
    ∫ ω, (if W ω then ‖nAmp l v Y g ω I y - nAmp l v Y g ω I x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      4 / (l : ℝ) ^ 2 * sqn (fun σ => g y σ - g x (swapCfg x y σ)) := by
  by_cases hx : x ∈ Y
  · have hz : g x = 0 := hg.1 x hx
    have h0 : ∀ ω, nAmp l v Y g ω I x = 0 := fun ω => by simp [nAmp, hz]
    have h1 : (fun σ => g y σ - g x (swapCfg x y σ)) = g y := by funext σ; simp [hz]
    simp only [h0, sub_zero, h1]
    exact noise_restricted l hl hL v Y y I hI (g y) (hg.2 y) W hW fun ω h => (hc ω h).1
  by_cases hy : y ∈ Y
  · have hz : g y = 0 := hg.1 y hy
    have h0 : ∀ ω, nAmp l v Y g ω I y = 0 := fun ω => by simp [nAmp, hz]
    have h1 : sqn (fun σ => g y σ - g x (swapCfg x y σ)) = sqn (g x) := by
      rw [← sqn_swap (g x) x y]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [hz, Pi.zero_apply, zero_sub, norm_neg]
    simp only [h0, zero_sub, norm_neg, h1]
    exact noise_restricted l hl hL v Y x I hI (g x) (hg.2 x) W hW fun ω h => (hc ω h).1
  have hd : Dummy (insert y Y) (fun σ => g y σ - g x (swapCfg x y σ)) := by
    intro σ hσ
    have hs := dummy_swap_insert Y x y hx (g x) (hg.2 x) σ hσ
    simp only at hs
    simp only [hg.2 y σ hσ, hs, sub_self]
  have hamp : ∀ ω, W ω → nAmp l v Y g ω I y - nAmp l v Y g ω I x =
      ampF (cellIdx l v) (insert y Y) (lowVec (cellSites (cellIdx l v) (insert y Y) I)) I ω
        (fun σ => g y σ - g x (swapCfg x y σ)) := by
    intro ω h
    obtain ⟨-, h1, h2⟩ := hc ω h
    rw [ampF_sub, ampF_swap_same_cell (cellIdx l v) Y x y hxy hx hy ω h1 h2]
    rfl
  have heq : (fun ω => if W ω then ‖nAmp l v Y g ω I y - nAmp l v Y g ω I x‖ ^ 2 else 0) = fun ω => if W ω then
      ‖ampF (cellIdx l v) (insert y Y) (lowVec (cellSites (cellIdx l v) (insert y Y) I)) I ω
        (fun σ => g y σ - g x (swapCfg x y σ))‖ ^ 2 else 0 := by
    funext ω
    by_cases h : W ω
    · rw [ite_eq_left h, ite_eq_left h, hamp ω h]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [heq]
  exact noise_restricted l hl hL v Y y I hI _ hd W hW fun ω h => (hc ω h).1

theorem measurable_nAmp (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (I x : T2 L) :
    Measurable fun ω => nAmp l v Y g ω I x :=
  measurable_ampF (cellIdx l v) (insert x Y) (lowVec (cellSites (cellIdx l v) (insert x Y) I)) (measurable_lowVec _) I (g x)

theorem measurable_weakB (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (a : Fin 2) (x : T2 L) :
    MeasurableSet {ω : T2 L → Label (T2 L) | WeakB κ l v Y ω a x} := by
  unfold WeakB WeakWall Flipped cellAngle
  exact (measurable_const_condition _).inter ((measurable_label_set (cellIdx l v x) fun B => ¬x ∈ B).inter
    ((measurable_label_set (cellIdx l v (x + ee a)) fun B => ¬x + ee a ∈ B).inter
      ((measurable_const_condition _).inter
        ((measurable_label_set (cellIdx l v x) fun B => (B.card : ℝ) ≤ κ ^ 2 * (l : ℝ)).inter
          ((measurable_label_set (cellIdx l v (x + ee a)) fun B => (B.card : ℝ) ≤ κ ^ 2 * (l : ℝ)).inter
            (measurableSet_le (measurable_angle_labels _ _) measurable_const))))))

/-- The general step: the two parts of the change on a weak bond. -/
private lemma two_parts {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (W : Ω → Prop) [DecidablePred W] (f h : Ω → ℂ) (r : Ω → ℝ)
    (hf : Measurable fun ω => if W ω then ‖f ω‖ ^ 2 else 0) (hh : Integrable (fun ω => if W ω then ‖h ω‖ ^ 2 else 0) μ)
    (hr : Integrable r μ) (hr0 : ∀ ω, 0 ≤ r ω) (hle : ∀ ω, W ω → ‖f ω - h ω‖ ^ 2 ≤ r ω) (a b : ℝ)
    (ha : ∫ ω, (if W ω then ‖h ω‖ ^ 2 else 0) ∂μ ≤ a) (hb : ∫ ω, r ω ∂μ ≤ b) :
    Integrable (fun ω => if W ω then ‖f ω‖ ^ 2 else 0) μ ∧ ∫ ω, (if W ω then ‖f ω‖ ^ 2 else 0) ∂μ ≤ 2 * a + 2 * b := by
  have hle' : ∀ ω, (if W ω then ‖f ω‖ ^ 2 else 0) ≤ 2 * (if W ω then ‖h ω‖ ^ 2 else 0) + 2 * r ω := by
    intro ω
    by_cases hω : W ω
    · rw [ite_eq_left hω, ite_eq_left hω]
      have h1 := norm_add_sq_le_two (h ω) (f ω - h ω)
      rw [add_sub_cancel] at h1
      linarith [hle ω hω]
    · rw [ite_eq_right hω, ite_eq_right hω]
      have := hr0 ω
      positivity
  have hi := (hh.const_mul 2).add (hr.const_mul 2)
  have hint := hi.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
    exact hle' ω)
  refine ⟨hint, (integral_mono hint hi hle').trans ?_⟩
  refine (le_of_eq (integral_add (hh.const_mul 2) (hr.const_mul 2))).trans ?_
  rw [integral_const_mul, integral_const_mul]
  linarith

open Classical in
/-- **Lemma D.1 (c)** for one bond. -/
theorem noise_bond (l : ℕ) (hl : 5 ≤ l) (hL : 16 * l ≤ L) (v : T2 L) (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 8) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (hg : IsHoleFamily Y g) (a : Fin 2) (x : T2 L) (e : Bool) :
    Integrable (fun ω => if WeakB κ l v Y ω a x then
      ‖nAmp l v Y g ω (cellIdx l v (if e then x + ee a else x)) (x + ee a) -
        bondPhase l v ω a x * nAmp l v Y g ω (cellIdx l v (if e then x + ee a else x)) x‖ ^ 2 else 0) (allMeasure _ _) ∧
    ∫ ω, (if WeakB κ l v Y ω a x then
      ‖nAmp l v Y g ω (cellIdx l v (if e then x + ee a else x)) (x + ee a) -
        bondPhase l v ω a x * nAmp l v Y g ω (cellIdx l v (if e then x + ee a else x)) x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
      if cellIdx l v x = cellIdx l v (x + ee a) then 0 else
        80000 * (sqn (hopVec g a x) / (l : ℝ) ^ 2 + (sitePairs l Y x (x + ee a) (g x) + sqn (g x)) / (l : ℝ) ^ 4 +
          nearPairs l Y x (g x) / (l : ℝ) ^ 6) := by
  have hs := sitePairs_nonneg_aux l Y x (x + ee a) (g x)
  have hn := nearPairs_nonneg_aux l Y x (g x)
  have hq := sqn_nonneg_aux (g x)
  have hhop := sqn_nonneg_aux (hopVec g a x)
  have zero_case : (∀ ω, ¬WeakB κ l v Y ω a x) → ∀ (F : (T2 L → Label (T2 L)) → ℝ) (R : ℝ), 0 ≤ R →
      Integrable (fun ω => if WeakB κ l v Y ω a x then F ω else 0) (allMeasure _ _) ∧
      ∫ ω, (if WeakB κ l v Y ω a x then F ω else 0) ∂allMeasure _ _ ≤ R := by
    intro hnot F R hR
    simp only [hnot, ite_false, integral_zero]
    exact ⟨integrable_zero _ _ _, hR⟩
  by_cases hc : cellIdx l v x = cellIdx l v (x + ee a)
  · rw [ite_eq_left hc]
    exact zero_case (fun ω h => h.1 hc) _ 0 le_rfl
  rw [ite_eq_right hc]
  by_cases hY : ∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v x ∧ cellIdx l v z ≠ cellIdx l v (x + ee a)
  swap
  · exact zero_case (fun ω h => hY h.2.2.2.1) _ _ (by positivity)
  have hphase (ω : T2 L → Label (T2 L)) : bondPhase l v ω a x =
      wallPhase (dirVec (ω (cellIdx l v x)).1) (dirVec (ω (cellIdx l v (x + ee a))).1) := by
    simp only [bondPhase]
    exact ite_eq_right hc
  have hx : x ∉ Y := fun h => (hY x h).1 rfl
  have hy : x + ee a ∉ Y := fun h => (hY _ h).2 rfl
  have hne : x + ee a ≠ x := neighbor_ne (by omega) a x _ (Or.inl rfl)
  have hW := measurable_weakB κ l v Y a x
  have hfew : ∀ ω, WeakB κ l v Y ω a x → x ∉ (ω (cellIdx l v x)).2 ∧ x + ee a ∉ (ω (cellIdx l v (x + ee a))).2 ∧
      8 * (ω (cellIdx l v x)).2.card ≤ l ^ 2 - 1 ∧ 8 * (ω (cellIdx l v (x + ee a))).2.card ≤ l ^ 2 - 1 := by
    intro ω h
    have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
    have hk : κ ^ 2 ≤ 1 / 64 := by nlinarith
    have h2 : ∀ B : Finset (T2 L), (B.card : ℝ) ≤ κ ^ 2 * (l : ℝ) → 8 * B.card ≤ l ^ 2 - 1 := by
      intro B hB
      have h3 : (8 * B.card + 1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
      have h4 : 8 * B.card + 1 ≤ l ^ 2 := by exact_mod_cast h3
      omega
    exact ⟨h.2.1, h.2.2.1, h2 _ h.2.2.2.2.1, h2 _ h.2.2.2.2.2.1⟩
  have hhopeq : hopVec g a x = fun σ => g (x + ee a) σ - g x (swapCfg x (x + ee a) σ) := rfl
  rw [hhopeq] at hhop ⊢
  generalize hye : x + ee a = y at *
  have hnb : y = x + Pi.single a 1 ∨ y = x - Pi.single a 1 := Or.inl hye.symm
  set i := cellIdx l v x with hi
  set i' := cellIdx l v y with hi'
  have hA := cell_card_bounds l (by omega) (by omega) v x x (insert x Y) (by
    intro w hw hwc
    rcases Finset.mem_insert.mp hw with h | h
    · exact h
    · exact absurd hwc (hY w h).1)
  have hA' := cell_card_bounds l (by omega) (by omega) v y y (insert y Y) (by
    intro w hw hwc
    rcases Finset.mem_insert.mp hw with h | h
    · exact h
    · exact absurd hwc (hY w h).2)
  rw [← hi] at hA
  rw [← hi'] at hA'
  set A := cellSites (cellIdx l v) (insert x Y) i with hAdef
  set A' := cellSites (cellIdx l v) (insert y Y) i' with hAdef'
  have hl2 : 25 ≤ l ^ 2 := by nlinarith
  have hyA : y ∉ A := not_mem_cellSites_ne _ _ y _ (Ne.symm hc)
  have hyA' : y ∉ A' := not_mem_cellSites_self _ Y y _
  have hdisj : Disjoint A A' := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact hc ((Finset.mem_filter.mp hz).2.1.symm.trans (Finset.mem_filter.mp hz').2.1)
  have hyX : y ∉ insert x Y := by simp [hne, hy]
  have hyn : Near (4 * l) x y := near_next_cell l hl hL v x y y a hnb rfl
  have hunion : ∀ q ∈ A ∪ A', y ≠ q ∧ q ∉ insert x Y ∧ Near (4 * l) x q := by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp h
      exact ⟨fun e => hyA (e ▸ h), h2, near_own_cell l hl hL v x q h1⟩
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp h
      refine ⟨fun e => hyA' (e ▸ h), ?_, near_next_cell l hl hL v x y q a hnb h1⟩
      intro h3
      rcases Finset.mem_insert.mp h3 with h4 | h4
      · exact hc (by rw [← h1, h4])
      · exact h2 (Finset.mem_insert_of_mem h4)
  have hS1 : ∑ q ∈ A, HubbardDoping.Spin.pairE y q (g x) ≤ sitePairs l Y x y (g x) :=
    sum_le_sitePairs l Y _ x y (g x) hyX fun q hq => hunion q (Finset.mem_union_left _ hq)
  have hS1' : ∑ q ∈ A', HubbardDoping.Spin.pairE y q (g x) ≤ sitePairs l Y x y (g x) :=
    sum_le_sitePairs l Y _ x y (g x) hyX fun q hq => hunion q (Finset.mem_union_right _ hq)
  have hS2 : pairSum (A ∪ A') (g x) ≤ nearPairs l Y x (g x) :=
    sum_le_nearPairs l Y (A ∪ A') x (g x) fun q hq => (hunion q hq).2
  have hpn := pairSum_nonneg (A ∪ A') (g x)
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  set m := l ^ 2 - 1 with hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h2m : (l : ℝ) ^ 2 ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : l ^ 2 ≤ 2 * m)
  -- the bound for the two cells, with the scale `l`
  set E : ℝ := 40000 * ((sitePairs l Y x y (g x) + sqn (g x)) / (l : ℝ) ^ 4 + nearPairs l Y x (g x) / (l : ℝ) ^ 6) with hE
  have hE0 : 0 ≤ E := by positivity
  have scale : ∀ S : ℝ, S ≤ sitePairs l Y x y (g x) → 0 ≤ S →
      5000 * ((S + sqn (g x)) / (m : ℝ) ^ 2 + pairSum (A ∪ A') (g x) / (m : ℝ) ^ 3) ≤ E := by
    intro S hS hS0
    have r1 : 1 / (m : ℝ) ≤ 2 / (l : ℝ) ^ 2 := by rw [div_le_div_iff₀ hm0 hl0]; linarith
    have r2 : 1 / (m : ℝ) ^ 2 ≤ 4 / (l : ℝ) ^ 4 := by
      calc 1 / (m : ℝ) ^ 2 = (1 / (m : ℝ)) ^ 2 := by rw [div_pow, one_pow]
        _ ≤ (2 / (l : ℝ) ^ 2) ^ 2 := by gcongr
        _ = _ := by rw [div_pow, ← pow_mul]; norm_num
    have r3 : 1 / (m : ℝ) ^ 3 ≤ 8 / (l : ℝ) ^ 6 := by
      calc 1 / (m : ℝ) ^ 3 = (1 / (m : ℝ)) ^ 3 := by rw [div_pow, one_pow]
        _ ≤ (2 / (l : ℝ) ^ 2) ^ 3 := by gcongr
        _ = _ := by rw [div_pow, ← pow_mul]; norm_num
    have s1 : (S + sqn (g x)) / (m : ℝ) ^ 2 ≤ 4 * ((sitePairs l Y x y (g x) + sqn (g x)) / (l : ℝ) ^ 4) := by
      calc (S + sqn (g x)) / (m : ℝ) ^ 2 = (S + sqn (g x)) * (1 / (m : ℝ) ^ 2) := by ring
        _ ≤ (sitePairs l Y x y (g x) + sqn (g x)) * (4 / (l : ℝ) ^ 4) := by gcongr
        _ = _ := by ring
    have s2 : pairSum (A ∪ A') (g x) / (m : ℝ) ^ 3 ≤ 8 * (nearPairs l Y x (g x) / (l : ℝ) ^ 6) := by
      calc pairSum (A ∪ A') (g x) / (m : ℝ) ^ 3 = pairSum (A ∪ A') (g x) * (1 / (m : ℝ) ^ 3) := by ring
        _ ≤ nearPairs l Y x (g x) * (8 / (l : ℝ) ^ 6) := by gcongr
        _ = _ := by ring
    have s3 : 0 ≤ (sitePairs l Y x y (g x) + sqn (g x)) / (l : ℝ) ^ 4 := by positivity
    rw [hE]
    linarith
  have hφ : MeasurableSet {q : Label (T2 L) × Label (T2 L) | FewIn A q.1 ∧ FewIn A' q.2} :=
    ((measurable_fewIn A).preimage measurable_fst).inter ((measurable_fewIn A').preimage measurable_snd)
  have hT : insert y (A ∪ A') = cellSites (cellIdx l v) (insert x Y) i ∪ cellSites (cellIdx l v) (insert x Y) i' := by
    have := cellSites_insert_own (cellIdx l v) Y y x (Ne.symm hc) hy
    rw [hi', this, Finset.union_insert]
  have hdiff : Dummy (insert y Y) (fun σ => g y σ - g x (swapCfg x y σ)) := by
    intro σ hσ
    have h1 := hg.2 y σ hσ
    have h2 := dummy_swap_insert Y x y hx (g x) (hg.2 x) σ hσ
    simp only at h2
    simp only [h1, h2, sub_self]
  -- the two cells, for a vector `ρ`
  have cells : ∀ (ρ : Label (T2 L) → Label (T2 L) → Cfg (T2 L) → ℂ),
      (∀ σ, Measurable fun p : Label (T2 L) × Label (T2 L) => ρ p.1 p.2 σ) → (∃ M : ℝ, ∀ p p' σ, ‖ρ p p' σ‖ ≤ M) →
      (∀ p p' σ τ, (∀ z ∈ insert y (A ∪ A'), σ z = τ z) → ρ p p' σ = ρ p p' τ) →
      ∫⁻ q : Label (T2 L) × Label (T2 L), ENNReal.ofReal (if FewIn A q.1 ∧ FewIn A' q.2 then
        partNorm (insert y (A ∪ A')) (ρ q.1 q.2) (g x) else 0) ∂(labelMeasure _).prod (labelMeasure _) ≤ ENNReal.ofReal E →
      Integrable (fun ω => if FewIn A (ω i) ∧ FewIn A' (ω i') then ‖∑ σ : Cfg (T2 L), conj (ρ (ω i) (ω i') σ *
        ∏ k ∈ (Finset.univ.erase i).erase i', cellVec (cellSites (cellIdx l v) (insert x Y) k) (ω k) σ) * g x σ‖ ^ 2 else 0)
        (allMeasure _ _) ∧
      ∫ ω, (if FewIn A (ω i) ∧ FewIn A' (ω i') then ‖∑ σ : Cfg (T2 L), conj (ρ (ω i) (ω i') σ *
        ∏ k ∈ (Finset.univ.erase i).erase i', cellVec (cellSites (cellIdx l v) (insert x Y) k) (ω k) σ) * g x σ‖ ^ 2 else 0)
        ∂allMeasure _ _ ≤ E := by
    intro ρ h1 h2 h3 h4
    have h5 := integral_two_cells (cellIdx l v) (insert x Y) _ (g x) (hg.2 x) i i' hc hT ρ h1 h2 h3
      (fun p p' => FewIn A p ∧ FewIn A' p') hφ
    have hm : Measurable fun q : Label (T2 L) × Label (T2 L) => if FewIn A q.1 ∧ FewIn A' q.2 then
        partNorm (insert y (A ∪ A')) (ρ q.1 q.2) (g x) else 0 :=
      Measurable.ite hφ (measurable_partNorm_fun _ (fun q : Label (T2 L) × Label (T2 L) => ρ q.1 q.2) h1 (g x)) measurable_const
    have h6 := (integral_of_lintegral _ _ hm (fun q => by
      split_ifs
      · exact partNorm_nn _ _ _
      · exact le_rfl) E hE0 h4).2
    refine ⟨?_, ?_⟩
    · refine h5.1.congr (Filter.Eventually.of_forall fun ω => ?_)
      by_cases hω : FewIn A (ω i) ∧ FewIn A' (ω i')
      · exact (ite_eq_left hω).trans (ite_eq_left hω).symm
      · exact (ite_eq_right hω).trans (ite_eq_right hω).symm
    · refine le_trans (le_of_eq ?_) h6
      refine Eq.trans ?_ (h5.2.trans ?_)
      · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        by_cases hω : FewIn A (ω i) ∧ FewIn A' (ω i')
        · exact (ite_eq_left hω).trans (ite_eq_left hω).symm
        · exact (ite_eq_right hω).trans (ite_eq_right hω).symm
      · refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
        by_cases hω : FewIn A q.1 ∧ FewIn A' q.2
        · exact (ite_eq_left hω).trans (ite_eq_left hω).symm
        · exact (ite_eq_right hω).trans (ite_eq_right hω).symm
  have hvalid : ∀ z : T2 L, ∀ j, (cellIdx l v z j).val < L / l := by
    intro z j
    have h1 : 1 ≤ L / l := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have h2 := Nat.div_le_self L l
    simp only [cellIdx]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (min_le_right _ _) (by omega))]
    exact lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hphm : Measurable fun ω : T2 L → Label (T2 L) => bondPhase l v ω a x := by
    simp only [hphase]
    exact measurable_pair_apply (fun p => wallPhase (dirVec p.1.1) (dirVec p.2.1)) measurable_wallPhase i i'
  -- the end: both cases
  have finish : ∀ (I : T2 L) (_ : I = i ∨ I = i') (ρ : Label (T2 L) → Label (T2 L) → Cfg (T2 L) → ℂ),
      (∀ σ, Measurable fun p : Label (T2 L) × Label (T2 L) => ρ p.1 p.2 σ) → (∃ M : ℝ, ∀ p p' σ, ‖ρ p p' σ‖ ≤ M) →
      (∀ p p' σ τ, (∀ z ∈ insert y (A ∪ A'), σ z = τ z) → ρ p p' σ = ρ p p' τ) →
      ∫⁻ q : Label (T2 L) × Label (T2 L), ENNReal.ofReal (if FewIn A q.1 ∧ FewIn A' q.2 then
        partNorm (insert y (A ∪ A')) (ρ q.1 q.2) (g x) else 0) ∂(labelMeasure _).prod (labelMeasure _) ≤ ENNReal.ofReal E →
      (∀ ω : T2 L → Label (T2 L), x ∉ (ω i).2 → y ∉ (ω i).2 →
        ampF (cellIdx l v) (insert y Y) (lowVec (cellSites (cellIdx l v) (insert y Y) I)) I ω (fun σ => g x (swapCfg x y σ)) -
          wallPhase (dirVec (ω i).1) (dirVec (ω i').1) *
            ampF (cellIdx l v) (insert x Y) (lowVec (cellSites (cellIdx l v) (insert x Y) I)) I ω (g x) =
        ∑ σ : Cfg (T2 L), conj (ρ (ω i) (ω i') σ *
          ∏ k ∈ (Finset.univ.erase i).erase i', cellVec (cellSites (cellIdx l v) (insert x Y) k) (ω k) σ) * g x σ) →
      Integrable (fun ω => if WeakB κ l v Y ω a x then
        ‖nAmp l v Y g ω I y - bondPhase l v ω a x * nAmp l v Y g ω I x‖ ^ 2 else 0) (allMeasure _ _) ∧
      ∫ ω, (if WeakB κ l v Y ω a x then
        ‖nAmp l v Y g ω I y - bondPhase l v ω a x * nAmp l v Y g ω I x‖ ^ 2 else 0) ∂allMeasure _ _ ≤
        80000 * (sqn (fun σ => g y σ - g x (swapCfg x y σ)) / (l : ℝ) ^ 2 +
          (sitePairs l Y x y (g x) + sqn (g x)) / (l : ℝ) ^ 4 + nearPairs l Y x (g x) / (l : ℝ) ^ 6) := by
    intro I hIi ρ h1 h2 h3 h4 h5
    obtain ⟨k1, k2⟩ := cells ρ h1 h2 h3 h4
    have hIv : ∀ j, (I j).val < L / l := by
      rcases hIi with rfl | rfl
      · exact hvalid x
      · exact hvalid y
    obtain ⟨n1, n2⟩ := noise_restricted l hl (by omega) v Y y I hIv _ hdiff (fun ω => WeakB κ l v Y ω a x) hW (by
      intro ω h
      obtain ⟨-, -, f1, f2⟩ := hfew ω h
      rcases hIi with rfl | rfl
      · exact ⟨fun z hz => (hY z hz).1, by omega⟩
      · exact ⟨fun z hz => (hY z hz).2, by omega⟩)
    have hfm : Measurable fun ω => if WeakB κ l v Y ω a x then
        ‖nAmp l v Y g ω I y - bondPhase l v ω a x * nAmp l v Y g ω I x‖ ^ 2 else 0 :=
      Measurable.ite hW (((measurable_nAmp l v Y g I y).sub (hphm.mul (measurable_nAmp l v Y g I x))).norm.pow_const 2)
        measurable_const
    -- on the event with a flipped site `y` in the first cell all terms vanish
    have hle : ∀ ω, WeakB κ l v Y ω a x → ‖(if y ∈ (ω i).2 then 0 else
        (nAmp l v Y g ω I y - bondPhase l v ω a x * nAmp l v Y g ω I x)) - (if y ∈ (ω i).2 then 0 else
          ampF (cellIdx l v) (insert y Y) (lowVec (cellSites (cellIdx l v) (insert y Y) I)) I ω
            (fun σ => g y σ - g x (swapCfg x y σ)))‖ ^ 2 ≤
        if FewIn A (ω i) ∧ FewIn A' (ω i') then ‖∑ σ : Cfg (T2 L), conj (ρ (ω i) (ω i') σ *
        ∏ k ∈ (Finset.univ.erase i).erase i', cellVec (cellSites (cellIdx l v) (insert x Y) k) (ω k) σ) * g x σ‖ ^ 2 else 0 := by
      intro ω h
      obtain ⟨b1, b2, f1, f2⟩ := hfew ω h
      by_cases hy1 : y ∈ (ω i).2
      · rw [ite_eq_left hy1, ite_eq_left hy1, sub_zero, norm_zero, zero_pow two_ne_zero]
        exact ite_nn (sq_nonneg _)
      rw [ite_eq_right hy1, ite_eq_right hy1, ampF_sub]
      have e1 : nAmp l v Y g ω I y - bondPhase l v ω a x * nAmp l v Y g ω I x -
          (ampF (cellIdx l v) (insert y Y) (lowVec (cellSites (cellIdx l v) (insert y Y) I)) I ω (g y) -
            ampF (cellIdx l v) (insert y Y) (lowVec (cellSites (cellIdx l v) (insert y Y) I)) I ω (fun σ => g x (swapCfg x y σ))) =
          ∑ σ : Cfg (T2 L), conj (ρ (ω i) (ω i') σ *
            ∏ k ∈ (Finset.univ.erase i).erase i', cellVec (cellSites (cellIdx l v) (insert x Y) k) (ω k) σ) * g x σ := by
        rw [← h5 ω b1 hy1, hphase]
        change _ - _ * ampF (cellIdx l v) (insert x Y) _ I ω (g x) - _ = _
        change ampF (cellIdx l v) (insert y Y) _ I ω (g y) - _ - _ = _
        ring
      rw [e1]
      by_cases hB : (ω i).2 ⊆ A
      · by_cases hB' : (ω i').2 ⊆ A'
        · rw [ite_eq_left ⟨⟨hB, f1.trans hA.2.2.1⟩, ⟨hB', f2.trans hA'.2.2.1⟩⟩]
        · -- both amplitudes vanish
          have z1 : ∀ Ψ, ampF (cellIdx l v) (insert y Y) (lowVec (cellSites (cellIdx l v) (insert y Y) I)) I ω Ψ = 0 := fun Ψ =>
            ampF_zero (cellIdx l v) ω (insert y Y) I i' Ψ hB'
          have z2 : ∀ Ψ, ampF (cellIdx l v) (insert x Y) (lowVec (cellSites (cellIdx l v) (insert x Y) I)) I ω Ψ = 0 := fun Ψ => by
            refine ampF_zero (cellIdx l v) ω (insert x Y) I i' Ψ fun h => hB' fun w hw => ?_
            have := h hw
            rw [hi', cellSites_insert_own (cellIdx l v) Y y x (Ne.symm hc) hy] at this
            exact (Finset.mem_insert.1 this).resolve_left fun e => b2 (e ▸ hw)
          rw [← h5 ω b1 hy1, z1, z2]
          simp only [mul_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          split_ifs <;> positivity
      · have z2 : ∀ Ψ, ampF (cellIdx l v) (insert x Y) (lowVec (cellSites (cellIdx l v) (insert x Y) I)) I ω Ψ = 0 := fun Ψ =>
          ampF_zero (cellIdx l v) ω (insert x Y) I i Ψ hB
        have z1 : ∀ Ψ, ampF (cellIdx l v) (insert y Y) (lowVec (cellSites (cellIdx l v) (insert y Y) I)) I ω Ψ = 0 := fun Ψ => by
          refine ampF_zero (cellIdx l v) ω (insert y Y) I i Ψ fun h => hB fun w hw => ?_
          have := h hw
          rw [hi, cellSites_insert_own (cellIdx l v) Y x y hc hx] at this
          exact (Finset.mem_insert.1 this).resolve_left fun e => b1 (e ▸ hw)
        rw [← h5 ω b1 hy1, z1, z2]
        simp only [mul_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        split_ifs <;> positivity
    have hvan : ∀ ω : T2 L → Label (T2 L), y ∈ (ω i).2 →
        nAmp l v Y g ω I y - bondPhase l v ω a x * nAmp l v Y g ω I x = 0 ∧
        ampF (cellIdx l v) (insert y Y) (lowVec (cellSites (cellIdx l v) (insert y Y) I)) I ω
          (fun σ => g y σ - g x (swapCfg x y σ)) = 0 := by
      intro ω hy1
      have z : ∀ (X : Finset (T2 L)) (Ψ : Cfg (T2 L) → ℂ),
          ampF (cellIdx l v) X (lowVec (cellSites (cellIdx l v) X I)) I ω Ψ = 0 := fun X Ψ =>
        ampF_zero (cellIdx l v) ω X I i Ψ fun h => hc (Finset.mem_filter.1 (h hy1)).2.1.symm
      have z1 : nAmp l v Y g ω I y = 0 := z _ _
      have z2 : nAmp l v Y g ω I x = 0 := z _ _
      exact ⟨by rw [z1, z2]; ring, z _ _⟩
    have hle' : ∀ ω, WeakB κ l v Y ω a x → ‖(nAmp l v Y g ω I y - bondPhase l v ω a x * nAmp l v Y g ω I x) -
          ampF (cellIdx l v) (insert y Y) (lowVec (cellSites (cellIdx l v) (insert y Y) I)) I ω
            (fun σ => g y σ - g x (swapCfg x y σ))‖ ^ 2 ≤
        if FewIn A (ω i) ∧ FewIn A' (ω i') then ‖∑ σ : Cfg (T2 L), conj (ρ (ω i) (ω i') σ *
        ∏ k ∈ (Finset.univ.erase i).erase i', cellVec (cellSites (cellIdx l v) (insert x Y) k) (ω k) σ) * g x σ‖ ^ 2 else 0 := by
      intro ω h
      refine le_trans (le_of_eq ?_) (hle ω h)
      by_cases hy1 : y ∈ (ω i).2
      · rw [ite_eq_left hy1, ite_eq_left hy1, (hvan ω hy1).1, (hvan ω hy1).2]
      · rw [ite_eq_right hy1, ite_eq_right hy1]
    obtain ⟨r1, r2⟩ := two_parts (allMeasure _ _) (fun ω => WeakB κ l v Y ω a x) _ _ _ hfm n1 k1
      (fun ω => ite_nn (sq_nonneg _)) hle' _ _ n2 k2
    refine ⟨r1, r2.trans ?_⟩
    have t1 : 4 / (l : ℝ) ^ 2 * sqn (fun σ => g y σ - g x (swapCfg x y σ)) =
        4 * (sqn (fun σ => g y σ - g x (swapCfg x y σ)) / (l : ℝ) ^ 2) := by ring
    have t2 : 0 ≤ sqn (fun σ => g y σ - g x (swapCfg x y σ)) / (l : ℝ) ^ 2 := by positivity
    rw [t1, hE]
    linarith
  have hf1 : 0 ≤ ∑ q ∈ A, HubbardDoping.Spin.pairE y q (g x) := Finset.sum_nonneg fun q _ => spinPairE_nn _ _ _
  have hf2 : 0 ≤ ∑ q ∈ A', HubbardDoping.Spin.pairE y q (g x) := Finset.sum_nonneg fun q _ => spinPairE_nn _ _ _
  cases e with
  | false =>
    exact finish i (Or.inl rfl) (lowWallVec A A' y) (fun σ => (measurable_lowWallVec A A' y σ).1) (bounded_lowWallVec A A' y).1
      (fun p p' σ τ h => (lowWallVec_congr A A' y p p' σ τ h).1)
      ((low_wall_error A A' y m (g x) hdisj hyA hyA' (by omega) hA.2.2.1 hA'.2.2.1).trans (ENNReal.ofReal_le_ofReal (scale _ hS1' hf2)))
      fun ω h1 h2 => hop_error_one (cellIdx l v) Y x y hc hx hy ω h1 h2 (g x)
  | true =>
    exact finish i' (Or.inr rfl) (lowWallVec' A A' y) (fun σ => (measurable_lowWallVec A A' y σ).2) (bounded_lowWallVec A A' y).2
      (fun p p' σ τ h => (lowWallVec_congr A A' y p p' σ τ h).2)
      ((low_wall_error' A A' y m (g x) hdisj hyA hyA' (by omega) hA.2.2.1 hA'.2.2.1).trans (ENNReal.ofReal_le_ofReal (scale _ hS1 hf1)))
      fun ω h1 h2 => hop_error_two (cellIdx l v) Y x y hc hx hy ω h1 h2 (g x)

end Torus

end HubbardPlane
