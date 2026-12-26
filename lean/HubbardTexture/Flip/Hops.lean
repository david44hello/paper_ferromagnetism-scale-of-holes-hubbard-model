-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Flip.Defs
public import HubbardDoping.Body.Labels
public import HubbardDoping.Body.Bonds
import all HubbardDoping.Body.Bonds

/-! # The hops inside the cells (equation (3.1) and Proposition 4.4) -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory

open Finset (sum_congr mem_insert_self mem_insert_of_mem sum_add_distrib mul_sum mem_map_equiv mem_insert mem_filter map_insert mem_univ sum_eq_zero)

section Rename
variable {V : Type} [Fintype V] [DecidableEq V]

private def hhE (s : Equiv.Perm V) : Cfg V ≃ Cfg V where
 toFun σ := fun y => σ (s y)
 invFun σ := fun y => σ (s.symm y)
 left_inv σ := by funext y; simp
 right_inv σ := by funext y; simp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma hh_swap2 (x y : V) (σ : Cfg V) : swapCfg x y (swapCfg x y σ) = σ := by
 funext z
 show σ (Equiv.swap x y (Equiv.swap x y z)) = σ z
 rw [Equiv.swap_apply_self]

private lemma hh_prodVec (A B : Finset V) (x y : V) (χ : Fin 2 → ℂ) (τ : Cfg V) :
  prodVec (A.map (Equiv.swap x y).toEmbedding) χ (B.map (Equiv.swap x y).toEmbedding) τ = prodVec A χ B (swapCfg x y τ) := by
 unfold prodVec
 rw [Finset.prod_map]
 refine Finset.prod_congr rfl fun z _ => ?_
 unfold flipVec
 have h : (Equiv.swap x y).toEmbedding z ∈ B.map (Equiv.swap x y).toEmbedding ↔ z ∈ B := Finset.mem_map' _
 by_cases hz : z ∈ B
 ·rw [if_pos hz, if_pos (h.2 hz)]; rfl
 ·rw [if_neg hz, if_neg fun h' => hz (h.1 h')]; rfl

private lemma hh_cellVec (A : Finset V) (x y : V) (p : Label V) (σ : Cfg V) :
  cellVec (A.map (Equiv.swap x y).toEmbedding) (p.1, p.2.map (Equiv.swap x y).toEmbedding) (swapCfg x y σ) = cellVec A p σ := by
 have hc : ((p.2.map (Equiv.swap x y).toEmbedding ⊆ A.map (Equiv.swap x y).toEmbedding) ∧
   2 * (p.2.map (Equiv.swap x y).toEmbedding).card ≤ (A.map (Equiv.swap x y).toEmbedding).card) ↔
   (p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card) := by
  rw [Finset.map_subset_map, Finset.card_map, Finset.card_map]
 unfold cellVec
 by_cases h : p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card
 ·rw [if_pos h, if_pos (hc.2 h)]
  simp only [Finset.card_map, Pi.smul_apply]
  congr 1
  unfold Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp (hhE (Equiv.swap x y))]
  refine sum_congr rfl fun τ _ => ?_
  have e1 : hhE (Equiv.swap x y) τ = swapCfg x y τ := rfl
  rw [e1, hh_prodVec, hh_swap2, Finset.map_eq_image]
  have e2 := spinProj_swap_image_aux A x y (A.card - 2 * p.2.card) (swapCfg x y σ) (swapCfg x y τ)
  rw [hh_swap2, hh_swap2] at e2
  exact congrArg (· * prodVec A (dirVec p.1) p.2 τ) e2
 ·rw [if_neg h, if_neg fun h' => h (hc.1 h')]
  rfl

private lemma hh_cellSites (cell : V → ι) (x y : V) (hs : ∀ z, cell (Equiv.swap x y z) = cell z) (X : Finset V) (i : ι) :
  cellSites cell (X.map (Equiv.swap x y).toEmbedding) i = (cellSites cell X i).map (Equiv.swap x y).toEmbedding := by
 ext z
 rw [mem_map_equiv, Equiv.symm_swap]
 unfold cellSites
 rw [mem_filter, mem_filter, mem_map_equiv, Equiv.symm_swap, hs]
 simp only [mem_univ, true_and]

private lemma hh_ampl_swap (cell : V → ι) (x y : V) (hs : ∀ z, cell (Equiv.swap x y z) = cell z)
  (X : Finset V) (ω : ι → Label V) (Ψ : Cfg V → ℂ) :
  ampl cell X ω (fun σ => Ψ (hhE (Equiv.swap x y) σ)) =
   ampl cell (X.map (Equiv.swap x y).toEmbedding) (fun i => ((ω i).1, (ω i).2.map (Equiv.swap x y).toEmbedding)) Ψ := by
 unfold ampl
 rw [← Equiv.sum_comp (hhE (Equiv.swap x y)) (fun σ => (starRingEnd ℂ) (∏ i, cellVec (cellSites cell (X.map
  (Equiv.swap x y).toEmbedding) i) ((ω i).1, (ω i).2.map (Equiv.swap x y).toEmbedding) σ) * Ψ σ)]
 refine sum_congr rfl fun σ _ => ?_
 have h : ∀ i, cellVec (cellSites cell (X.map (Equiv.swap x y).toEmbedding) i)
   ((ω i).1, (ω i).2.map (Equiv.swap x y).toEmbedding) (hhE (Equiv.swap x y) σ) = cellVec (cellSites cell X i) (ω i) σ := by
  intro i
  rw [hh_cellSites cell x y hs X i]
  exact hh_cellVec _ x y (ω i) σ
 simp only [h]

private lemma hh_ampl_zero (cell : V → ι) (X : Finset V) (ω : ι → Label V) (Ψ : Cfg V → ℂ) (i : ι) (z : V)
  (hz : z ∈ (ω i).2) (h : cell z ≠ i ∨ z ∈ X) : ampl cell X ω Ψ = 0 := by
 unfold ampl
 refine sum_eq_zero fun σ _ => ?_
 have h0 : cellVec (cellSites cell X i) (ω i) σ = 0 := by
  unfold cellVec
  rw [if_neg]
  ·rfl
  ·rintro ⟨h1, -⟩
   have h2 := h1 hz
   unfold cellSites at h2
   rw [mem_filter] at h2
   rcases h with h | h
   ·exact h h2.2.1
   ·exact h2.2.2 h
 rw [Finset.prod_eq_zero (mem_univ i) h0, map_zero, zero_mul]

private lemma hh_ampl_sub (cell : V → ι) (X : Finset V) (ω : ι → Label V) (Ψ Φ : Cfg V → ℂ) :
  ampl cell X ω (fun σ => Ψ σ - Φ σ) = ampl cell X ω Ψ - ampl cell X ω Φ := by
 unfold ampl
 rw [← Finset.sum_sub_distrib]
 exact sum_congr rfl fun σ _ => mul_sub _ _ _

private lemma hh_map_fix {x y : V} {B : Finset V} (hx : x ∉ B) (hy : y ∉ B) :
  B.map (Equiv.swap x y).toEmbedding = B := by
 ext z
 rw [mem_map_equiv, Equiv.symm_swap]
 by_cases h1 : z = x
 ·subst h1
  rw [Equiv.swap_apply_left]
  exact iff_of_false hy hx
 by_cases h2 : z = y
 ·subst h2
  rw [Equiv.swap_apply_right]
  exact iff_of_false hx hy
 rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma hh_map_insert {x y : V} {B : Finset V} (hx : x ∉ B) (hy : y ∉ B) :
  (insert x B).map (Equiv.swap x y).toEmbedding = insert y B := by
 rw [map_insert, hh_map_fix hx hy]
 congr 1
 exact Equiv.swap_apply_left x y

private lemma hh_map_insert' {x y : V} {B : Finset V} (hx : x ∉ B) (hy : y ∉ B) :
  (insert y B).map (Equiv.swap x y).toEmbedding = insert x B := by
 rw [map_insert, hh_map_fix hx hy]
 congr 1
 exact Equiv.swap_apply_right x y

private lemma hh_cell_swap {cell : V → ι} {x y : V} (hc : cell x = cell y) (z : V) :
  cell (Equiv.swap x y z) = cell z := by
 by_cases h1 : z = x
 ·subst h1; rw [Equiv.swap_apply_left, hc]
 by_cases h2 : z = y
 ·subst h2; rw [Equiv.swap_apply_right, hc]
 rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma hh_ren (cell : V → ι) (X : Finset V) {x y : V} (hc : cell x = cell y) (ω₁ ω₂ : ι → Label V)
  (h1 : ∀ i, i ≠ cell x → ω₁ i = ω₂ i) (h2 : (ω₂ (cell x)).1 = (ω₁ (cell x)).1)
  (h3 : (ω₂ (cell x)).2 = (ω₁ (cell x)).2.map (Equiv.swap x y).toEmbedding) (Ψ : Cfg V → ℂ) :
  ampl cell X (fun i => ((ω₁ i).1, (ω₁ i).2.map (Equiv.swap x y).toEmbedding)) Ψ = ampl cell X ω₂ Ψ := by
 by_cases h : ∀ i, i ≠ cell x → x ∉ (ω₁ i).2 ∧ y ∉ (ω₁ i).2
 ·congr 1
  funext i
  by_cases hi : i = cell x
  ·rw [hi]
   exact Prod.ext h2.symm h3.symm
  ·rw [← h1 i hi]
   exact Prod.ext rfl (hh_map_fix (h i hi).1 (h i hi).2)
 ·have h' : ∃ i, i ≠ cell x ∧ ∃ z ∈ (ω₁ i).2, cell z = cell x := by
   by_contra hn
   apply h
   intro i hi
   exact ⟨fun hx => hn ⟨i, hi, x, hx, rfl⟩, fun hy => hn ⟨i, hi, y, hy, hc.symm⟩⟩
  obtain ⟨i, hi, z, hz, hcz⟩ := h'
  have hzi : cell z ≠ i := fun h => hi (h.symm.trans hcz)
  rw [hh_ampl_zero cell X ω₂ Ψ i z (by rw [← h1 i hi]; exact hz) (Or.inl hzi)]
  refine hh_ampl_zero cell X _ Ψ i (Equiv.swap x y z) ?_ (Or.inl ?_)
  ·exact (Finset.mem_map' _).2 hz
  ·rw [hh_cell_swap hc]
   exact hzi

end Rename

section Flip

private abbrev LL (L : ℕ) : Type := T3 L → Label (T3 L)

variable {L : ℕ} [NeZero L] (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
local notation "AA" => amplAt l v Y g
local notation "FF" => Flipped l v
local notation "AF" => addFlip l v
local notation "CI" => cellIdx l v

private lemma hh_add_same (ω : LL L) (y : T3 L) :
  AF ω y (CI y) = ((ω (CI y)).1, insert y (ω (CI y)).2) := by
 unfold addFlip
 rw [Function.update_self]

private lemma hh_add_other (ω : LL L) (y : T3 L) {i : T3 L}
  (hi : i ≠ CI y) : AF ω y i = ω i := by
 unfold addFlip
 rw [Function.update_of_ne hi]

private lemma hh_fl_self (ω : LL L) (y : T3 L) :
  FF (AF ω y) y := by
 unfold Flipped
 rw [hh_add_same]
 exact mem_insert_self _ _

private lemma hh_fl_other (ω : LL L) {y z : T3 L} (hz : z ≠ y) :
  FF (AF ω y) z ↔ FF ω z := by
 unfold Flipped
 by_cases h : CI z = CI y
 ·rw [h, hh_add_same]
  show z ∈ insert y (ω (CI y)).2 ↔ _
  rw [mem_insert]
  exact ⟨fun h' => h'.resolve_left hz, Or.inr⟩
 ·rw [hh_add_other l v ω y h]

private lemma hh_A_zero (ω : LL L) (x : T3 L) {z : T3 L} (hz : z ∈ insert x Y) (hf : FF ω z) :
  AA ω x = 0 := by
 unfold amplAt
 exact hh_ampl_zero _ _ _ _ (CI z) z hf (Or.inr hz)

private lemma hh_A_g (ω : LL L) (x : T3 L) (hx : g x = 0) : AA ω x = 0 := by
 unfold amplAt ampl
 rw [hx]
 exact sum_eq_zero fun σ _ => mul_zero _

private lemma hh_hop_dummy (hg : IsHoleFamily Y g) {x y : T3 L}
  (hx : x ∉ Y) (hy : y ∉ Y) : Dummy (insert y Y) (fun σ => g y σ - g x (swapCfg x y σ)) := by
 intro σ hσ
 have h1 : g y σ = 0 := hg.2 y σ hσ
 have h2 : g x (swapCfg x y σ) = 0 := by
  apply hg.2 x
  obtain ⟨z, hz, hz0⟩ := hσ
  rcases mem_insert.1 hz with h | h
  ·refine ⟨x, mem_insert_self _ _, ?_⟩
   show σ (Equiv.swap x y x) ≠ 0
   rw [Equiv.swap_apply_left, ← h]
   exact hz0
  ·refine ⟨z, mem_insert_of_mem h, ?_⟩
   show σ (Equiv.swap x y z) ≠ 0
   rw [Equiv.swap_apply_of_ne_of_ne (fun h' : z = x => hx (by rw [← h']; exact h))
    (fun h' : z = y => hy (by rw [← h']; exact h))]
   exact hz0
 show g y σ - g x (swapCfg x y σ) = 0
 rw [h1, h2, sub_zero]

private lemma hh_hop_ampl {x y : T3 L}
  (hc : CI x = CI y) (hx : x ∉ Y) (hy : y ∉ Y) (ω ω' : LL L)
  (h1 : ∀ i, i ≠ CI x → ω i = ω' i) (h2 : (ω' (CI x)).1 = (ω (CI x)).1)
  (h3 : (ω' (CI x)).2 = (ω (CI x)).2.map (Equiv.swap x y).toEmbedding) :
  ampl CI (insert y Y) ω (fun σ => g y σ - g x (swapCfg x y σ)) =
   AA ω y - AA ω' x := by
 rw [hh_ampl_sub]
 have h := hh_ampl_swap CI x y (hh_cell_swap hc) (insert y Y) ω (g x)
 rw [hh_map_insert' hx hy, hh_ren CI (insert x Y) hc ω ω' h1 h2 h3 (g x)] at h
 unfold amplAt
 rw [← h]
 rfl

private lemma hh_hop_free {x y : T3 L}
  (hc : CI x = CI y) (hx : x ∉ Y) (hy : y ∉ Y) (ω : LL L)
  (hfx : ¬FF ω x) (hfy : ¬FF ω y) :
  ampl CI (insert y Y) ω (fun σ => g y σ - g x (swapCfg x y σ)) =
   AA ω y - AA ω x := by
 refine hh_hop_ampl l v Y g hc hx hy ω ω (fun _ _ => rfl) rfl (hh_map_fix hfx ?_).symm
 unfold Flipped at hfy
 rw [hc]
 exact hfy

private lemma hh_hop_flip {x y : T3 L}
  (hc : CI x = CI y) (hx : x ∉ Y) (hy : y ∉ Y) (ω : LL L)
  (hfx : ¬FF ω x) (hfy : ¬FF ω y) :
  ampl CI (insert y Y) (AF ω x) (fun σ => g y σ - g x (swapCfg x y σ)) =
   AA (AF ω x) y - AA (AF ω y) x := by
 have h4 : AF ω y (CI x) = ((ω (CI x)).1, insert y (ω (CI x)).2) := by
  rw [hc]
  exact hh_add_same l v ω y
 unfold Flipped at hfx hfy
 rw [← hc] at hfy
 refine hh_hop_ampl l v Y g hc hx hy _ _ (fun i hi => ?_) ?_ ?_
 ·rw [hh_add_other l v ω x hi, hh_add_other l v ω y (fun h => hi (h.trans hc.symm))]
 ·rw [h4, hh_add_same]
 ·rw [h4, hh_add_same]
  exact (hh_map_insert hfx hfy).symm

private lemma hh_near (b : ℕ) (hb : 1 ≤ b) (y : T3 L) (a : Fin 3) : Near (2 * b) y (y + ee a) := by
 refine ⟨Pi.single a 1, fun j => ?_, ?_⟩
 ·by_cases h : j = a
  ·subst h
   rw [Pi.single_eq_same, abs_one]
   exact_mod_cast (by omega : 1 ≤ 2 * b)
  ·rw [Pi.single_eq_of_ne h, abs_zero]
   positivity
 ·congr 1
  funext j
  by_cases h : j = a
  ·subst h
   simp [ee]
  ·simp [ee, Pi.single_eq_of_ne h]

end Flip

section Meas
variable {V : Type} [Fintype V] [DecidableEq V]

private instance hh_disc : DiscreteMeasurableSpace (Finset V) :=
 ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private def hhTog (y : V) (B : Finset V) : Finset V := if y ∈ B then B.erase y else insert y B

private lemma hhTog_inv (y : V) : Function.Involutive (hhTog y) := by
 intro B
 unfold hhTog
 by_cases h : y ∈ B
 ·rw [if_pos h, if_neg (Finset.notMem_erase y B), Finset.insert_erase h]
 ·rw [if_neg h, if_pos (mem_insert_self y B), Finset.erase_insert h]

private lemma hhTog_mem (y : V) (B : Finset V) : y ∈ hhTog y B ↔ y ∉ B := by
 unfold hhTog
 by_cases h : y ∈ B
 ·rw [if_pos h]
  exact iff_of_false (Finset.notMem_erase y B) (not_not.2 h)
 ·rw [if_neg h]
  exact iff_of_true (mem_insert_self y B) h

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def hhF (c : ι) (y : V) (ω : ι → Label V) : ι → Label V :=
 fun i => (if i = c then Prod.map id (hhTog y) else id) (ω i)

private lemma hhF_same (c : ι) (y : V) (ω : ι → Label V) : hhF c y ω c = ((ω c).1, hhTog y (ω c).2) := by
 unfold hhF
 rw [if_pos rfl]
 rfl

private lemma hhF_other (c : ι) (y : V) (ω : ι → Label V) {i : ι} (hi : i ≠ c) : hhF c y ω i = ω i := by
 unfold hhF
 rw [if_neg hi]
 rfl

private lemma hhF_inv (c : ι) (y : V) : Function.Involutive (hhF (V := V) c y) := by
 intro ω
 funext i
 by_cases hi : i = c
 ·rw [hi, hhF_same, hhF_same]
  exact Prod.ext rfl (hhTog_inv y _)
 ·rw [hhF_other c y _ hi, hhF_other c y _ hi]

private lemma hhF_mp (c : ι) (y : V) :
  MeasurePreserving (hhF (V := V) c y) (allMeasure V ι) (allMeasure V ι) := by
 have hf : IsFiniteMeasure (labelMeasure V) := by unfold labelMeasure; infer_instance
 have ht : MeasurePreserving (hhTog (V := V) y) Measure.count Measure.count := by
  refine ⟨measurable_from_top, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply measurable_from_top hs,
   ← Set.image_eq_preimage_of_inverse (hhTog_inv y).leftInverse (hhTog_inv y).rightInverse]
  exact Measure.count_injective_image (hhTog_inv y).injective s
 have hp : MeasurePreserving (Prod.map id (hhTog (V := V) y)) (labelMeasure V) (labelMeasure V) := by
  have hd : IsFiniteMeasure (dirMeasure) := by infer_instance
  unfold labelMeasure
  exact (MeasurePreserving.id dirMeasure).prod ht
 unfold allMeasure
 refine measurePreserving_pi (fun _ : ι => labelMeasure V) (fun _ : ι => labelMeasure V)
  (f := fun i => if i = c then Prod.map id (hhTog y) else id) fun i => ?_
 by_cases hi : i = c
 ·rw [if_pos hi]
  exact hp
 ·rw [if_neg hi]
  exact MeasurePreserving.id _

private lemma hhF_emb (c : ι) (y : V) : MeasurableEmbedding (hhF (V := V) c y) := by
 let E : (ι → Label V) ≃ᵐ (ι → Label V) :=
  ⟨(hhF_inv (V := V) c y).toPerm _, (hhF_mp c y).measurable, (hhF_mp c y).measurable⟩
 exact E.measurableEmbedding

private lemma hh_measB (p : (ι → Finset V) → Prop) :
  MeasurableSet {ω : ι → Label V | p fun i => (ω i).2} := by
 have hm : Measurable fun (ω : ι → Label V) (i : ι) => (ω i).2 :=
  measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_pi_apply i)
 have hs : MeasurableSet {b : ι → Finset V | p b} := (Set.toFinite _).measurableSet
 exact hm hs

private lemma hh_meas_ampl (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) :
  Measurable fun ω : ι → Label V => ampl cell X ω Ψ := measurable_ampl cell X Ψ

end Meas

section Sq
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

private def HhSq (μ : Measure Ω) (f : Ω → ℂ) : Prop := Measurable f ∧ Integrable (fun ω => ‖f ω‖ ^ 2) μ

private lemma HhSq.sub {f g : Ω → ℂ} (hf : HhSq μ f) (hg : HhSq μ g) : HhSq μ fun ω => f ω - g ω := by
 have hm : Measurable fun ω => f ω - g ω := hf.1.sub hg.1
 refine ⟨hm, ((hf.2.const_mul 2).add (hg.2.const_mul 2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable
  (ae_of_all _ fun ω => ?_)⟩
 rw [Real.norm_of_nonneg (sq_nonneg _)]
 have h := norm_sub_le (f ω) (g ω)
 have h0 := norm_nonneg (f ω - g ω)
 show ‖f ω - g ω‖ ^ 2 ≤ 2 * ‖f ω‖ ^ 2 + 2 * ‖g ω‖ ^ 2
 nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖), norm_nonneg (f ω), norm_nonneg (g ω)]

private lemma HhSq.add {f g : Ω → ℂ} (hf : HhSq μ f) (hg : HhSq μ g) : HhSq μ fun ω => f ω + g ω := by
 have hm : Measurable fun ω => f ω + g ω := hf.1.add hg.1
 refine ⟨hm, ((hf.2.const_mul 2).add (hg.2.const_mul 2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable
  (ae_of_all _ fun ω => ?_)⟩
 rw [Real.norm_of_nonneg (sq_nonneg _)]
 have h := norm_add_le (f ω) (g ω)
 have h0 := norm_nonneg (f ω + g ω)
 show ‖f ω + g ω‖ ^ 2 ≤ 2 * ‖f ω‖ ^ 2 + 2 * ‖g ω‖ ^ 2
 nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖), norm_nonneg (f ω), norm_nonneg (g ω)]

private lemma HhSq.half {f : Ω → ℂ} (hf : HhSq μ f) : HhSq μ fun ω => f ω / 2 := by
 refine ⟨hf.1.div_const 2, (hf.2.div_const 4).congr (ae_of_all _ fun ω => ?_)⟩
 show ‖f ω‖ ^ 2 / 4 = ‖f ω / 2‖ ^ 2
 rw [norm_div, div_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
 norm_num

private lemma hh_ite {p : Ω → Prop} {dp : DecidablePred p} {f : Ω → ℝ} (hp : MeasurableSet {ω | p ω})
  (hf : Integrable f μ) : Integrable (fun ω => if p ω then f ω else 0) μ := by
 refine (hf.indicator hp).congr (ae_of_all _ fun ω => ?_)
 by_cases h : p ω
 ·rw [Set.indicator_of_mem (show ω ∈ {ω | p ω} from h)]
  exact (if_pos h).symm
 ·rw [Set.indicator_of_notMem (show ω ∉ {ω | p ω} from h)]
  exact (if_neg h).symm

end Sq

section Bond
variable {L : ℕ} [NeZero L] (b l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
local notation "ℳ" => allMeasure (T3 L) (T3 L)
local notation "AA" => amplAt l v Y g
local notation "FF" => Flipped l v
local notation "AF" => addFlip l v
local notation "CI" => cellIdx l v
local notation "II" => Isolated b l v Y

open Classical in
private def hU (x y : T3 L) (ω : LL L) : ℝ := if ¬FF ω x ∧ ¬FF ω y then ‖AA ω y - AA ω x‖ ^ 2 else 0

open Classical in
private def hV (x y : T3 L) (ω : LL L) : ℝ :=
 if ¬FF ω x ∧ ¬FF ω y then ‖AA (AF ω y) x - AA (AF ω x) y‖ ^ 2 else 0
local notation "UU" => hU l v Y g
local notation "VV" => hV l v Y g

open Classical in
private lemma hh_shift (y : T3 L) (φ : LL L → ℝ) (hφ : Integrable (fun ω => if FF ω y then φ ω else 0) ℳ) :
  Integrable (fun ω => if ¬FF ω y then φ (AF ω y) else 0) ℳ ∧
  ∫ ω, (if ¬FF ω y then φ (AF ω y) else 0) ∂ℳ = ∫ ω, (if FF ω y then φ ω else 0) ∂ℳ := by
 have hmp := hhF_mp (V := T3 L) (CI y) y
 have hemb := hhF_emb (V := T3 L) (CI y) y
 have hfun : (fun ω => if ¬FF ω y then φ (AF ω y) else 0) =
   (fun ω => if FF ω y then φ ω else 0) ∘ hhF (CI y) y := by
  funext ω
  have hfl : FF (hhF (CI y) y ω) y ↔ ¬FF ω y := by
   unfold Flipped
   rw [hhF_same]
   exact hhTog_mem y _
  show (if ¬FF ω y then φ (AF ω y) else 0) = if FF (hhF (CI y) y ω) y then φ (hhF (CI y) y ω) else 0
  by_cases h : FF ω y
  ·rw [if_neg (not_not.2 h), if_neg (show ¬FF (hhF (CI y) y ω) y from fun h' => hfl.1 h' h)]
  ·have he : hhF (CI y) y ω = AF ω y := by
    funext i
    by_cases hi : i = CI y
    ·rw [hi, hhF_same, hh_add_same]
     exact Prod.ext rfl (if_neg h)
    ·rw [hhF_other _ _ _ hi, hh_add_other l v ω y hi]
   rw [if_pos h, if_pos (hfl.2 h), he]
 rw [hfun]
 exact ⟨(hmp.integrable_comp_emb hemb).2 hφ, hmp.integral_comp hemb fun ω => if FF ω y then φ ω else 0⟩

private lemma hh_int_A (hg : IsHoleFamily Y g) (x : T3 L) :
  Integrable (fun ω => ‖AA ω x‖ ^ 2) ℳ ∧ ∫ ω, ‖AA ω x‖ ^ 2 ∂ℳ = sqn (g x) := by
 unfold amplAt
 exact integral_ampl CI (insert x Y) (g x) (hg.2 x)

open Classical in
private lemma hh_comb (x y : T3 L) (Φ : LL L → ℝ) (S : ℝ) (hi : Integrable Φ ℳ) (hS : ∫ ω, Φ ω ∂ℳ = S)
  (ha : ∀ ω, ¬FF ω x → ¬FF ω y → Φ ω = ‖AA ω y - AA ω x‖ ^ 2) (hb : ∀ ω, FF ω y → Φ ω = 0)
  (hc : ∀ ω, ¬FF ω x → ¬FF ω y → Φ (AF ω x) = ‖AA (AF ω y) x - AA (AF ω x) y‖ ^ 2) (hxy : x ≠ y) :
  Integrable (UU x y) ℳ ∧ Integrable (VV x y) ℳ ∧
  S = ∫ ω, UU x y ω ∂ℳ + ∫ ω, VV x y ω ∂ℳ := by
 have i1 : Integrable (fun ω => if ¬FF ω x ∧ ¬FF ω y then Φ ω else 0) ℳ :=
  hh_ite (hh_measB fun b => ¬x ∈ b (CI x) ∧ ¬y ∈ b (CI y)) hi
 have i2 : Integrable (fun ω => if FF ω x then Φ ω else 0) ℳ := hh_ite (hh_measB fun b => x ∈ b (CI x)) hi
 have e1 : (fun ω => if ¬FF ω x ∧ ¬FF ω y then Φ ω else 0) = UU x y := by
  funext ω
  unfold hU
  by_cases h : ¬FF ω x ∧ ¬FF ω y
  ·rw [if_pos h, if_pos h, ha ω h.1 h.2]
  ·rw [if_neg h, if_neg h]
 obtain ⟨j1, j2⟩ := hh_shift l v x Φ i2
 have e2 : (fun ω => if ¬FF ω x then Φ (AF ω x) else 0) = VV x y := by
  funext ω
  unfold hV
  by_cases h : ¬FF ω x ∧ ¬FF ω y
  ·rw [if_pos h, if_pos h.1, hc ω h.1 h.2]
  ·rw [if_neg h]
   by_cases h1 : ¬FF ω x
   ·rw [if_pos h1]
    exact hb _ ((hh_fl_other l v ω hxy.symm).2 (not_not.1 fun h2 => h ⟨h1, h2⟩))
   ·rw [if_neg h1]
 rw [e1] at i1
 rw [e2] at j1 j2
 refine ⟨i1, j1, ?_⟩
 rw [show ∫ ω, VV x y ω ∂ℳ = _ from j2, ← hS, ← integral_add i1 i2]
 refine integral_congr_ae (ae_of_all _ fun ω => ?_)
 show Φ ω = UU x y ω + if FF ω x then Φ ω else 0
 unfold hU
 by_cases h1 : FF ω x
 ·rw [if_neg (show ¬(¬FF ω x ∧ ¬FF ω y) from fun h => h.1 h1), if_pos h1, zero_add]
 ·by_cases h2 : FF ω y
  ·rw [if_neg (show ¬(¬FF ω x ∧ ¬FF ω y) from fun h => h.2 h2), if_neg h1, hb ω h2, add_zero]
  ·rw [if_pos (show ¬FF ω x ∧ ¬FF ω y from ⟨h1, h2⟩), if_neg h1, ha ω h1 h2, add_zero]

private lemma hh_sqn_y (x y : T3 L) (hy : g y = 0) :
  sqn (g x) = sqn (fun σ => g y σ - g x (swapCfg x y σ)) := by
 unfold sqn
 rw [← Equiv.sum_comp (hhE (Equiv.swap x y))]
 refine sum_congr rfl fun σ _ => ?_
 rw [hy]
 show ‖g x (hhE (Equiv.swap x y) σ)‖ ^ 2 = ‖(0 : ℂ) - g x (hhE (Equiv.swap x y) σ)‖ ^ 2
 rw [zero_sub, norm_neg]

private lemma hh_sqn_x (x y : T3 L) (hx : g x = 0) :
  sqn (g y) = sqn (fun σ => g y σ - g x (swapCfg x y σ)) := by
 congr 1
 funext σ
 rw [hx]
 exact (sub_zero _).symm

private lemma hh_bond (hg : IsHoleFamily Y g) (x y : T3 L) (hxy : x ≠ y) (hc : CI x = CI y) :
  Integrable (UU x y) ℳ ∧ Integrable (VV x y) ℳ ∧
  sqn (fun σ => g y σ - g x (swapCfg x y σ)) =
   ∫ ω, UU x y ω ∂ℳ + ∫ ω, VV x y ω ∂ℳ := by
 by_cases hy : y ∈ Y
 ·have gy : g y = 0 := hg.1 y hy
  obtain ⟨h1, h2⟩ := hh_int_A l v Y g hg x
  refine hh_comb l v Y g x y (fun ω => ‖AA ω x‖ ^ 2) _ h1 (h2.trans (hh_sqn_y g x y gy))
   (fun ω _ _ => ?_) (fun ω h => ?_) (fun ω _ _ => ?_) hxy
  ·rw [hh_A_g l v Y g ω y gy, zero_sub, norm_neg]
  ·rw [hh_A_zero l v Y g ω x (mem_insert_of_mem hy) h, norm_zero, zero_pow two_ne_zero]
  ·rw [hh_A_zero l v Y g _ x (mem_insert_self x Y) (hh_fl_self l v ω x),
    hh_A_zero l v Y g _ x (mem_insert_of_mem hy) (hh_fl_self l v ω y),
    hh_A_g l v Y g _ y gy, sub_zero]
 by_cases hx : x ∈ Y
 ·have gx : g x = 0 := hg.1 x hx
  obtain ⟨h1, h2⟩ := hh_int_A l v Y g hg y
  refine hh_comb l v Y g x y (fun ω => ‖AA ω y‖ ^ 2) _ h1 (h2.trans (hh_sqn_x g x y gx))
   (fun ω _ _ => ?_) (fun ω h => ?_) (fun ω _ _ => ?_) hxy
  ·rw [hh_A_g l v Y g ω x gx, sub_zero]
  ·rw [hh_A_zero l v Y g ω y (mem_insert_self y Y) h, norm_zero, zero_pow two_ne_zero]
  ·rw [hh_A_zero l v Y g _ y (mem_insert_of_mem hx) (hh_fl_self l v ω x),
    hh_A_g l v Y g _ x gx, sub_zero]
 obtain ⟨h1, h2⟩ := integral_ampl CI (insert y Y) (fun σ => g y σ - g x (swapCfg x y σ))
  (hh_hop_dummy Y g hg hx hy)
 refine hh_comb l v Y g x y (fun ω => ‖ampl CI (insert y Y) ω (fun σ => g y σ - g x (swapCfg x y σ))‖ ^ 2)
  _ h1 h2 (fun ω hfx hfy => ?_) (fun ω h => ?_) (fun ω hfx hfy => ?_) hxy
 ·rw [hh_hop_free l v Y g hc hx hy ω hfx hfy]
 ·rw [hh_ampl_zero _ _ _ _ (CI y) y h (Or.inr (mem_insert_self y Y)), norm_zero,
   zero_pow two_ne_zero]
 ·rw [hh_hop_flip l v Y g hc hx hy ω hfx hfy, norm_sub_rev]

private lemma hh_step_ne (hL : 4 ≤ L) (x : T3 L) (a : Fin 3) : x ≠ x + ee a := by
 intro h
 haveI : Fact (1 < L) := ⟨by omega⟩
 have h1 : (ee a : T3 L) = 0 := left_eq_add.1 h
 have h2 : (ee a : T3 L) a = 0 := by rw [h1]; rfl
 have h3 : (ee a : T3 L) a = 1 := Pi.single_eq_same _ _
 exact one_ne_zero (h3.symm.trans h2)

private lemma hh_sq_A (hg : IsHoleFamily Y g) (x : T3 L) : HhSq ℳ fun ω => AA ω x := by
 refine ⟨?_, (hh_int_A l v Y g hg x).1⟩
 unfold amplAt
 exact hh_meas_ampl _ _ _

private lemma hh_meas_add (y : T3 L) : Measurable fun ω => AF ω y := by
 refine measurable_pi_iff.2 fun i => ?_
 by_cases hi : i = CI y
 ·subst hi
  simp only [hh_add_same]
  have h : Measurable fun B : Finset (T3 L) => insert y B := measurable_from_top
  exact (measurable_fst.comp (measurable_pi_apply _)).prodMk (h.comp (measurable_snd.comp (measurable_pi_apply _)))
 ·have e : (fun ω : LL L => AF ω y i) = fun ω => ω i := funext fun ω => hh_add_other l v ω y hi
  rw [e]
  exact measurable_pi_apply i

open Classical in
private lemma hh_sq_F (hg : IsHoleFamily Y g) (y z : T3 L) :
  HhSq ℳ fun ω => if ¬FF ω y then AA (AF ω y) z else 0 := by
 constructor
 ·exact Measurable.ite (hh_measB fun b => ¬y ∈ b (CI y))
   ((hh_sq_A l v Y g hg z).1.comp (hh_meas_add l v y)) measurable_const
 ·have h := (hh_shift l v y (fun ω => ‖AA ω z‖ ^ 2)
   (hh_ite (hh_measB fun b => y ∈ b (CI y)) (hh_int_A l v Y g hg z).1)).1
  refine h.congr (ae_of_all _ fun ω => ?_)
  beta_reduce
  by_cases hf : ¬FF ω y
  ·rw [if_pos hf, if_pos hf]
  ·rw [if_neg hf, if_neg hf, norm_zero, zero_pow two_ne_zero]

open Classical in
private def hhP1 (a : Fin 3) (x : T3 L) (ω : LL L) : ℝ :=
 if freeBond l v ω a x then ‖AA ω (x + ee a) - AA ω x‖ ^ 2 else 0

open Classical in
private def hhQ (a : Fin 3) (x : T3 L) (ω : LL L) : ℝ := if CI x = CI (x + ee a) then VV x (x + ee a) ω else 0

open Classical in
private def hhD (a : Fin 3) (y : T3 L) (ω : LL L) : ℝ :=
 if ¬FF ω y ∧ II ω y then ‖AA (AF ω y) (y + ee a) - AA (AF ω y) (y - ee a)‖ ^ 2 else 0

open Classical in
private def hhG (a : Fin 3) (y : T3 L) (ω : LL L) : ℝ :=
 if ¬FF ω y ∧ ¬FF ω (y + ee a) ∧ II ω y ∧ II ω (y + ee a) then
  ‖meanM l v Y g ω a (y + ee a) - meanM l v Y g ω a y‖ ^ 2 else 0
local notation "QQ" => hhQ l v Y g
local notation "DD" => hhD b l v Y g
local notation "GG" => hhG b l v Y g

private lemma hhQ_nonneg (a : Fin 3) (x : T3 L) (ω : LL L) : 0 ≤ QQ a x ω := by
 unfold hhQ hV
 split_ifs <;> first | exact sq_nonneg _ | exact le_refl _

private lemma hhD_nonneg (a : Fin 3) (y : T3 L) (ω : LL L) : 0 ≤ DD a y ω := by
 unfold hhD
 split_ifs <;> first | exact sq_nonneg _ | exact le_refl _

private lemma hh_real (p q r t : ℝ) : alpha3 * ((r + p) / 2 - (q + t) / 2) ^ 2 ≤
  (p - q) ^ 2 + kap0 * (((q - t) ^ 2 + (r - p) ^ 2) / 2) := by
 unfold alpha3 kap0
 have h1 := sq_nonneg ((p - q) - 0.7901 / 0.4198 * ((r - p) + (q - t)) / 2)
 have h2 := sq_nonneg ((r - p) - (q - t))
 nlinarith [h1, h2]

private lemma hh_cplx (p q r t : ℂ) : alpha3 * ‖(r + p) / 2 - (q + t) / 2‖ ^ 2 ≤
  ‖p - q‖ ^ 2 + kap0 * ((‖q - t‖ ^ 2 + ‖r - p‖ ^ 2) / 2) := by
 have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring
 have h1 := hh_real p.re q.re r.re t.re
 have h2 := hh_real p.im q.im r.im t.im
 have e1 : ((r + p) / 2 - (q + t) / 2 : ℂ).re = (r.re + p.re) / 2 - (q.re + t.re) / 2 := by simp
 have e2 : ((r + p) / 2 - (q + t) / 2 : ℂ).im = (r.im + p.im) / 2 - (q.im + t.im) / 2 := by simp
 rw [hn, hn, hn, hn, e1, e2]
 simp only [Complex.sub_re, Complex.sub_im]
 linarith

private lemma hh_arith {F S D G J δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hS : 0 ≤ S) (h : alpha3 * G ≤ S + kap0 * D)
  (hJ : J = F - (1 - δ) * kap0 * D) : J + (1 - δ) * alpha3 * G ≤ F + S := by
 have h1 := mul_le_mul_of_nonneg_left h (sub_nonneg.2 hδ1)
 have h2 := mul_nonneg hδ hS
 rw [hJ]
 nlinarith [h1, h2]

private lemma hh_pos {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) : 0 ≤ p + kap0 * ((q + r) / 2) := by
 have : 0 < kap0 := by unfold kap0; norm_num
 positivity

private lemma hh_Gle (hb : 1 ≤ b) (a : Fin 3) (y : T3 L) (ω : LL L) : alpha3 * GG a y ω ≤
  QQ a y ω + kap0 * ((DD a y ω + DD a (y + ee a) ω) / 2) := by
 by_cases h : ¬FF ω y ∧ ¬FF ω (y + ee a) ∧ II ω y ∧ II ω (y + ee a)
 ·have hcell : CI y = CI (y + ee a) := (h.2.2.1 _ (hh_near b hb y a)).1.symm
  have c1 : ¬FF ω y ∧ ¬FF ω (y + ee a) := ⟨h.1, h.2.1⟩
  have c2 : ¬FF ω y ∧ II ω y := ⟨h.1, h.2.2.1⟩
  have c3 : ¬FF ω (y + ee a) ∧ II ω (y + ee a) := ⟨h.2.1, h.2.2.2⟩
  have hy : y + ee a - ee a = y := add_sub_cancel_right y (ee a)
  unfold hhG hhQ hV hhD meanM
  rw [if_pos h, if_pos hcell, if_pos c1, if_pos c2, if_pos c3, hy]
  exact hh_cplx _ _ _ _
 ·have h0 : GG a y ω = 0 := by
   unfold hhG
   rw [if_neg h]
  rw [h0, mul_zero]
  exact hh_pos (hhQ_nonneg l v Y g a y ω) (hhD_nonneg b l v Y g a y ω) (hhD_nonneg b l v Y g a (y + ee a) ω)

private lemma hh_all (hb : 1 ≤ b) (ω : LL L) : alpha3 * ∑ a, ∑ y, GG a y ω ≤
   ∑ a, ∑ y, QQ a y ω + kap0 * ∑ a, ∑ y, DD a y ω := by
 rw [mul_sum, mul_sum, ← sum_add_distrib]
 refine Finset.sum_le_sum fun a _ => ?_
 have hs : ∑ y, DD a (y + ee a) ω = ∑ y, DD a y ω :=
  Equiv.sum_comp (Equiv.addRight (ee a : T3 L)) fun y => DD a y ω
 have h := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hh_Gle b l v Y g hb a y ω
 rw [← mul_sum, sum_add_distrib, ← mul_sum, ← Finset.sum_div, sum_add_distrib, hs,
  add_self_div_two] at h
 exact h

private lemma hh_isoB (y : T3 L) : MeasurableSet {ω : LL L | II ω y} :=
 hh_measB fun B => ∀ z, Near (2 * b) y z → CI z = CI y ∧ z ∉ Y ∧ (z ≠ y → ¬z ∈ B (CI z))

private lemma hh_flB (y : T3 L) : MeasurableSet {ω : LL L | ¬FF ω y} := hh_measB fun B => ¬y ∈ B (CI y)

private lemma hhD_int (hg : IsHoleFamily Y g) (a : Fin 3) (y : T3 L) :
  Integrable (fun ω => DD a y ω) ℳ := by
 have h := hh_ite (p := fun ω => ¬FF ω y ∧ II ω y) (dp := fun _ => Classical.propDecidable _)
  ((hh_flB l v y).inter (hh_isoB b l v Y y))
  ((hh_sq_F l v Y g hg y (y + ee a)).sub (hh_sq_F l v Y g hg y (y - ee a))).2
 refine h.congr (ae_of_all _ fun ω => ?_)
 beta_reduce
 unfold hhD
 by_cases c : ¬FF ω y ∧ II ω y
 ·simp only [if_pos c, if_pos c.1]
 ·simp only [if_neg c]

private lemma hhG_int (hg : IsHoleFamily Y g) (a : Fin 3) (y : T3 L) :
  Integrable (fun ω => GG a y ω) ℳ := by
 have h := hh_ite (p := fun ω => ¬FF ω y ∧ ¬FF ω (y + ee a) ∧ II ω y ∧ II ω (y + ee a))
  (dp := fun _ => Classical.propDecidable _) ((hh_flB l v y).inter ((hh_flB l v (y + ee a)).inter
   ((hh_isoB b l v Y y).inter (hh_isoB b l v Y (y + ee a)))))
  (((hh_sq_F l v Y g hg (y + ee a) (y + ee a + ee a)).add
   (hh_sq_F l v Y g hg (y + ee a) (y + ee a - ee a))).half.sub
   ((hh_sq_F l v Y g hg y (y + ee a)).add (hh_sq_F l v Y g hg y (y - ee a))).half).2
 refine h.congr (ae_of_all _ fun ω => ?_)
 beta_reduce
 unfold hhG meanM
 by_cases c : ¬FF ω y ∧ ¬FF ω (y + ee a) ∧ II ω y ∧ II ω (y + ee a)
 ·simp only [if_pos c, if_pos c.1, if_pos c.2.1]
 ·simp only [if_neg c]

open Classical in
private lemma hh_dip (hg : IsHoleFamily Y g) :
  Integrable (fun ω => dipE b l v Y ω (AA ω)) ℳ ∧
  ∫ ω, dipE b l v Y ω (AA ω) ∂ℳ = ∫ ω, ∑ a, ∑ y, DD a y ω ∂ℳ := by
 have hiso : ∀ (ω : LL L) (y : T3 L), II (AF ω y) y ↔ II ω y := by
  intro ω y
  refine forall_congr' fun z => imp_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact imp_congr_right fun hz => not_congr (hh_fl_other l v ω hz)
 have h1 : ∀ a y, Integrable (fun ω => if FF ω y then (if II ω y then ‖AA ω (y + ee a) - AA ω (y - ee a)‖ ^ 2 else 0) else 0) ℳ :=
  fun a y => hh_ite (hh_measB fun B => y ∈ B (CI y))
   (hh_ite (hh_isoB b l v Y y) ((hh_sq_A l v Y g hg (y + ee a)).sub (hh_sq_A l v Y g hg (y - ee a))).2)
 have h2 : ∀ a y, Integrable (fun ω => DD a y ω) ℳ ∧ ∫ ω, DD a y ω ∂ℳ =
   ∫ ω, (if FF ω y then (if II ω y then ‖AA ω (y + ee a) - AA ω (y - ee a)‖ ^ 2 else 0) else 0) ∂ℳ := by
  intro a y
  have h := hh_shift l v y (fun ω => if II ω y then ‖AA ω (y + ee a) - AA ω (y - ee a)‖ ^ 2 else 0) (h1 a y)
  have e : (fun ω => if ¬FF ω y then (if II (AF ω y) y then ‖AA (AF ω y) (y + ee a) - AA (AF ω y) (y - ee a)‖ ^ 2 else 0) else 0) =
    fun ω => DD a y ω := by
   funext ω
   unfold hhD
   by_cases c1 : FF ω y
   ·rw [if_neg (not_not.2 c1), if_neg fun c => c.1 c1]
   ·by_cases c2 : II ω y
    ·rw [if_pos c1, if_pos ((hiso ω y).2 c2), if_pos ⟨c1, c2⟩]
    ·rw [if_pos c1, if_neg fun c => c2 ((hiso ω y).1 c), if_neg fun c => c2 c.2]
  beta_reduce at h
  rw [e] at h
  exact h
 have e3 : (fun ω => dipE b l v Y ω (AA ω)) = fun ω => ∑ a, ∑ y,
   (if FF ω y then (if II ω y then ‖AA ω (y + ee a) - AA ω (y - ee a)‖ ^ 2 else 0) else 0) := by
  funext ω
  unfold dipE
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases c1 : FF ω y
  ·by_cases c2 : II ω y
   ·rw [if_pos ⟨c1, c2⟩]
    exact sum_congr rfl fun a _ => by rw [if_pos c1, if_pos c2]
   ·rw [if_neg fun c => c2 c.2]
    exact (sum_eq_zero fun a _ => by rw [if_pos c1, if_neg c2]).symm
  ·rw [if_neg fun c => c1 c.1]
   exact (sum_eq_zero fun a _ => by rw [if_neg c1]).symm
 have hi : ∀ a, Integrable (fun ω => ∑ y, (if FF ω y then (if II ω y then ‖AA ω (y + ee a) - AA ω (y - ee a)‖ ^ 2 else 0) else 0)) ℳ :=
  fun a => integrable_finsetSum _ fun y _ => h1 a y
 rw [e3]
 refine ⟨integrable_finsetSum _ fun a _ => hi a, ?_⟩
 rw [integral_finsetSum _ fun a _ => hi a, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun y _ => (h2 a y).1]
 refine sum_congr rfl fun a _ => ?_
 rw [integral_finsetSum _ fun y _ => h1 a y, integral_finsetSum _ fun y _ => (h2 a y).1]
 exact sum_congr rfl fun y _ => (h2 a y).2.symm

end Bond

variable {L : ℕ} [NeZero L]

open Classical in
/-- **Equation (3.1)**: the energy of one bond inside a cell, exactly. The first integral belongs to the free hops, the
second one to the hops onto flipped sites. -/
theorem in_cell_identity (l : ℕ) (hl : 1 ≤ l) (hL : 4 ≤ L) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
    (hg : IsHoleFamily Y g) (a : Fin 3) (x : T3 L) (hx : cellIdx l v x = cellIdx l v (x + ee a)) :
    Integrable (fun ω => if freeBond l v ω a x then ‖amplAt l v Y g ω (x + ee a) - amplAt l v Y g ω x‖ ^ 2 else 0)
      (allMeasure _ _) ∧
    Integrable (fun ω => if ¬Flipped l v ω x ∧ ¬Flipped l v ω (x + ee a) then
      ‖amplAt l v Y g (addFlip l v ω (x + ee a)) x - amplAt l v Y g (addFlip l v ω x) (x + ee a)‖ ^ 2 else 0)
      (allMeasure _ _) ∧
    sqn (hopVec g a x) =
      ∫ ω, (if freeBond l v ω a x then ‖amplAt l v Y g ω (x + ee a) - amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _ +
      ∫ ω, (if ¬Flipped l v ω x ∧ ¬Flipped l v ω (x + ee a) then
        ‖amplAt l v Y g (addFlip l v ω (x + ee a)) x - amplAt l v Y g (addFlip l v ω x) (x + ee a)‖ ^ 2 else 0)
        ∂allMeasure _ _ := by
 obtain ⟨h1, h2, h3⟩ := hh_bond l v Y g hg x (x + ee a) (hh_step_ne hL x a) hx
 have e : (fun ω => if freeBond l v ω a x then ‖amplAt l v Y g ω (x + ee a) - amplAt l v Y g ω x‖ ^ 2 else 0) =
   fun ω => if ¬Flipped l v ω x ∧ ¬Flipped l v ω (x + ee a) then
    ‖amplAt l v Y g ω (x + ee a) - amplAt l v Y g ω x‖ ^ 2 else 0 := by
  funext ω
  have hiff : freeBond l v ω a x ↔ ¬Flipped l v ω x ∧ ¬Flipped l v ω (x + ee a) := by
   unfold freeBond Flipped
   constructor
   ·rintro ⟨-, h, h'⟩
    refine ⟨h, ?_⟩
    rw [← hx]
    exact h'
   ·rintro ⟨h, h'⟩
    refine ⟨hx, h, ?_⟩
    rw [← hx] at h'
    exact h'
  by_cases h : freeBond l v ω a x
  ·rw [if_pos h, if_pos (hiff.1 h)]
  ·rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
 rw [e]
 exact ⟨h1, h2, h3⟩

open Classical in
/-- A sum over the labels with the flipped site `y` is a sum over the labels without it. -/
theorem label_shift (l : ℕ) (v y : T3 L) (φ : (T3 L → Label (T3 L)) → ℝ) (h0 : ∀ ω, 0 ≤ φ ω)
    (hφ : Integrable (fun ω => if Flipped l v ω y then φ ω else 0) (allMeasure _ _)) :
    Integrable (fun ω => if ¬Flipped l v ω y then φ (addFlip l v ω y) else 0) (allMeasure _ _) ∧
    ∫ ω, (if ¬Flipped l v ω y then φ (addFlip l v ω y) else 0) ∂allMeasure _ _ =
      ∫ ω, (if Flipped l v ω y then φ ω else 0) ∂allMeasure _ _ := by
 exact hh_shift l v y φ hφ

open Classical in
/-- **Proposition 4.4**, for fixed positions `Y` of the other holes. The energy of the hops inside the cells is at least the
free energy without `(1 - δ) κ₀` times the dipole energy, plus `(1 - δ) α₃ G`. -/
theorem prop_4_4 (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (hg : IsHoleFamily Y g) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Integrable (fun ω => freeE l v ω (amplAt l v Y g ω)) (allMeasure _ _) ∧
    Integrable (fun ω => dipE b l v Y ω (amplAt l v Y g ω)) (allMeasure _ _) ∧
    Integrable (fun ω => gradM b l v Y g ω) (allMeasure _ _) ∧
    ∫ ω, (freeE l v ω (amplAt l v Y g ω) - (1 - δ) * kap0 * dipE b l v Y ω (amplAt l v Y g ω)) ∂allMeasure _ _ +
        (1 - δ) * alpha3 * ∫ ω, gradM b l v Y g ω ∂allMeasure _ _ ≤
      ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0 := by
 have key : ∀ a x, Integrable (fun ω => hhP1 l v Y g a x ω) (allMeasure (T3 L) (T3 L)) ∧
   Integrable (fun ω => hhQ l v Y g a x ω) (allMeasure (T3 L) (T3 L)) ∧
   (if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0) =
    ∫ ω, hhP1 l v Y g a x ω ∂allMeasure (T3 L) (T3 L) + ∫ ω, hhQ l v Y g a x ω ∂allMeasure (T3 L) (T3 L) := by
  intro a x
  by_cases hx : cellIdx l v x = cellIdx l v (x + ee a)
  ·have e : (fun ω => hhQ l v Y g a x ω) = fun ω => hV l v Y g x (x + ee a) ω := funext fun ω => if_pos hx
   rw [e, if_pos hx]
   exact in_cell_identity l hl (by omega) v Y g hg a x hx
  ·have e : (fun ω => hhQ l v Y g a x ω) = fun _ => 0 := funext fun ω => if_neg hx
   have e' : (fun ω => hhP1 l v Y g a x ω) = fun _ => 0 := funext fun ω => if_neg fun h => hx h.1
   rw [e, e', if_neg hx, integral_zero, add_zero]
   exact ⟨integrable_zero _ _ _, integrable_zero _ _ _, rfl⟩
 have hsum : ∀ F : Fin 3 → T3 L → LL L → ℝ, (∀ a x, Integrable (fun ω => F a x ω) (allMeasure (T3 L) (T3 L))) →
   Integrable (fun ω => ∑ a, ∑ x, F a x ω) (allMeasure (T3 L) (T3 L)) ∧
   ∫ ω, ∑ a, ∑ x, F a x ω ∂allMeasure (T3 L) (T3 L) = ∑ a, ∑ x, ∫ ω, F a x ω ∂allMeasure (T3 L) (T3 L) := by
  intro F h
  have h' := fun a => integrable_finsetSum Finset.univ fun x _ => h a x
  refine ⟨integrable_finsetSum _ fun a _ => h' a, ?_⟩
  rw [integral_finsetSum _ fun a _ => h' a]
  exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun x _ => h a x
 obtain ⟨hF, f1⟩ := hsum (hhP1 l v Y g) fun a x => (key a x).1
 obtain ⟨hQ, f2⟩ := hsum (hhQ l v Y g) fun a x => (key a x).2.1
 obtain ⟨hG, -⟩ := hsum (hhG b l v Y g) (hhG_int b l v Y g hg)
 obtain ⟨hDD, -⟩ := hsum (hhD b l v Y g) (hhD_int b l v Y g hg)
 obtain ⟨hD, hDe⟩ := hh_dip b l v Y g hg
 refine ⟨hF, hD, hG, ?_⟩
 have hR : (∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0) =
   ∫ ω, freeE l v ω (amplAt l v Y g ω) ∂allMeasure (T3 L) (T3 L) +
    ∫ ω, ∑ a, ∑ x, hhQ l v Y g a x ω ∂allMeasure (T3 L) (T3 L) := by
  refine Eq.trans ?_ (congrArg₂ (· + ·) f1 f2).symm
  beta_reduce
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => (key a x).2.2
 rw [hR]
 refine hh_arith hδ hδ1 (integral_nonneg fun ω => Finset.sum_nonneg fun a _ =>
  Finset.sum_nonneg fun x _ => hhQ_nonneg l v Y g a x ω)
  (D := ∫ ω, dipE b l v Y ω (amplAt l v Y g ω) ∂allMeasure (T3 L) (T3 L)) ?_ ?_
 ·rw [hDe, ← integral_const_mul, ← integral_const_mul, ← integral_add hQ (hDD.const_mul kap0)]
  exact integral_mono (hG.const_mul alpha3) (hQ.add (hDD.const_mul kap0)) fun ω => hh_all b l v Y g hb ω
 ·exact (integral_sub hF (hD.const_mul ((1 - δ) * kap0))).trans (congrArg _ (integral_const_mul _ _))

end HubbardTexture
