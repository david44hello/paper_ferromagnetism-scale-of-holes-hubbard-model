-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Wall.Defs
public import HubbardDoping.Body.Bonds
public import HubbardDoping.Body.Reduce
public import HubbardDoping.Spin.OneCell
import all HubbardDoping.Body.Reduce
import all HubbardDoping.Spin.OneCell

/-! # Marked sites and weak bonds (Proposition A.1) -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory Classical
open scoped BigOperators Matrix ComplexConjugate

private lemma marks_partNorm_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (ρ Ψ : Cfg V → ℂ) :
    0 ≤ partNorm A ρ Ψ := by
  unfold partNorm
  apply Finset.sum_nonneg
  intro τ _
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private lemma marks_flip_moment_integrable {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (Ψ : Cfg V → ℂ) :
    Integrable (fun p : Label V => (p.2.card : ℝ) * partNorm A (cellVec A p) Ψ)
      (labelMeasure V) := by
  have hi : Integrable (fun p : Label V => partNorm A (cellVec A p) Ψ)
      (labelMeasure V) :=
    (integrable_partNorm_cellVec A Ψ).2
  have hm : Measurable (fun p : Label V => (p.2.card : ℝ)) := by
    have hc : Measurable (fun B : Finset V => (B.card : ℝ)) := by
      intro s hs
      trivial
    exact hc.comp measurable_snd
  apply (hi.const_mul (Fintype.card V : ℝ)).mono'
    (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards [] with p
  change ‖(p.2.card : ℝ) * partNorm A (cellVec A p) Ψ‖ ≤
    (Fintype.card V : ℝ) * partNorm A (cellVec A p) Ψ
  have hp : 0 ≤ partNorm A (cellVec A p) Ψ :=
    marks_partNorm_nonneg A (cellVec A p) Ψ
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hp)]
  apply mul_le_mul_of_nonneg_right _ hp
  exact_mod_cast (Finset.card_le_univ p.2)

private lemma marks_quad_add {V : Type} [Fintype V] [DecidableEq V]
    (M N : Op V) (Ψ : Cfg V → ℂ) :
    quad (M + N) Ψ = quad M Ψ + quad N Ψ := by
  simp only [quad, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

private lemma marks_quad_sum {V ι : Type} [Fintype V] [DecidableEq V]
    (I : Finset ι) (M : ι → Op V) (Ψ : Cfg V → ℂ) :
    quad (∑ i ∈ I, M i) Ψ = ∑ i ∈ I, quad (M i) Ψ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [quad]
  | @insert i I hi ih =>
      rw [Finset.sum_insert hi, marks_quad_add, ih, Finset.sum_insert hi]

private lemma marks_quad_real_smul {V : Type} [Fintype V] [DecidableEq V]
    (r : ℝ) (M : Op V) (Ψ : Cfg V → ℂ) :
    quad ((r : ℂ) • M) Ψ = r * quad M Ψ := by
  have heq :
      star Ψ ⬝ᵥ (((r : ℂ) • M) *ᵥ Ψ) =
        (r : ℂ) * (star Ψ ⬝ᵥ (M *ᵥ Ψ)) := by
    change
      (∑ σ, star (Ψ σ) * ∑ τ, ((r : ℂ) * M σ τ) * Ψ τ) =
        (r : ℂ) * (∑ σ, star (Ψ σ) * ∑ τ, M σ τ * Ψ τ)
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    ring
  unfold quad
  rw [heq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private lemma marks_singlet_eigenvalue {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) :
    (∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) *
        spinProj A (A.card - 2 * ν) =
      (((ν : ℝ) * ((A.card : ℝ) + 1 - ν) : ℝ) : ℂ) •
        spinProj A (A.card - 2 * ν) := by
  have hcast :
      ((A.card - 2 * ν : ℕ) : ℝ) =
        (A.card : ℝ) - 2 * (ν : ℝ) := by
    rw [Nat.cast_sub hν]
    norm_num
  rw [sum_pairOp, sub_mul, smul_mul_assoc, one_mul,
    ((spinProj_facts A).1 (A.card - 2 * ν)).2.2, ← sub_smul]
  congr 1
  rw [hcast]
  push_cast
  ring

private lemma marks_energy_sectors {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (Ψ : Cfg V → ℂ) :
    (∑ p ∈ A, ∑ q ∈ A.erase p, HubbardDoping.Spin.pairE p q Ψ) =
      ∑ ν ∈ Finset.range (A.card / 2 + 1),
        (ν : ℝ) * ((A.card : ℝ) + 1 - ν) *
          quad (spinProj A (A.card - 2 * ν)) Ψ := by
  have hpairs :
      quad (∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) Ψ =
        ∑ p ∈ A, ∑ q ∈ A.erase p, HubbardDoping.Spin.pairE p q Ψ := by
    rw [marks_quad_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [marks_quad_sum]
    apply Finset.sum_congr rfl
    intro q hq
    exact (pairOp_proj (Ne.symm (Finset.mem_erase.mp hq).1)).2.2 Ψ
  calc
    (∑ p ∈ A, ∑ q ∈ A.erase p, HubbardDoping.Spin.pairE p q Ψ) =
        quad (∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) Ψ :=
      hpairs.symm
    _ = quad
        ((∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) *
          ∑ ν ∈ Finset.range (A.card / 2 + 1),
            spinProj A (A.card - 2 * ν)) Ψ := by
      rw [(spinProj_facts A).2.2.2, mul_one]
    _ = ∑ ν ∈ Finset.range (A.card / 2 + 1),
        quad
          ((∑ p ∈ A, ∑ q ∈ A.erase p, pairOp p q) *
            spinProj A (A.card - 2 * ν)) Ψ := by
      rw [Finset.mul_sum, marks_quad_sum]
    _ = ∑ ν ∈ Finset.range (A.card / 2 + 1),
        (ν : ℝ) * ((A.card : ℝ) + 1 - ν) *
          quad (spinProj A (A.card - 2 * ν)) Ψ := by
      apply Finset.sum_congr rfl
      intro ν hν
      have hν' : 2 * ν ≤ A.card := by
        have hv := Finset.mem_range.mp hν
        omega
      rw [marks_singlet_eigenvalue A ν hν', marks_quad_real_smul]

private lemma marks_flip_sector_data {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (Ψ : Cfg V → ℂ) :
    (∫ p, (p.2.card : ℝ) * partNorm A (cellVec A p) Ψ ∂labelMeasure V) =
      (∑ ν ∈ Finset.range (A.card / 2 + 1),
        (ν : ℝ) * quad (spinProj A (A.card - 2 * ν)) Ψ) ∧
    ∀ ν : ℕ, 2 * ν ≤ A.card →
      0 ≤ quad (spinProj A (A.card - 2 * ν)) Ψ := by
  classical
  refine ⟨?_, fun ν _ => oneCell_quad_projection_nonneg _ ((spinProj_facts A).1 _).1
    ((spinProj_facts A).1 _).2.1 Ψ⟩
  have hf0 : ∀ B : Finset V, ¬ (B ⊆ A ∧ 2 * B.card ≤ A.card) →
      (fun B : Finset V => (B.card : ℝ) * ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure) B = 0 := by
    intro B hB
    simp [cellVec, hB, partNorm]
  calc
    (∫ p, (p.2.card : ℝ) * partNorm A (cellVec A p) Ψ ∂labelMeasure V) =
        ∑ B : Finset V, (B.card : ℝ) * ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure := by
      change (∫ p : Dir × Finset V, (p.2.card : ℝ) * partNorm A (cellVec A p) Ψ
          ∂(dirMeasure.prod Measure.count)) = _
      rw [integral_prod_symm _ (marks_flip_moment_integrable A Ψ), integral_count]
      refine Finset.sum_congr rfl fun B _ => ?_
      change (∫ z, (B.card : ℝ) * partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure) = _
      rw [integral_const_mul]
    _ = ∑ ν ∈ Finset.range (A.card / 2 + 1),
        ∑ B ∈ A.powersetCard ν, (B.card : ℝ) * ∫ z, partNorm A (cellVec A (z, B)) Ψ ∂dirMeasure :=
      oneCell_sum_by_card A _ hf0
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ν hν
      have hν' : 2 * ν ≤ A.card := by
        have hv := Finset.mem_range.mp hν
        omega
      rw [← oneCell_sector_integral A ν hν' Ψ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B hB
      rw [(Finset.mem_powersetCard.mp hB).2]

private lemma marks_flip_number_estimate {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (Ψ : Cfg V → ℂ) (hA : A.Nonempty) :
    ∫ p, (p.2.card : ℝ) * partNorm A (cellVec A p) Ψ ∂labelMeasure V ≤
      2 / (A.card : ℝ) *
        ∑ p ∈ A, ∑ q ∈ A.erase p, HubbardDoping.Spin.pairE p q Ψ := by
  obtain ⟨hmoment, hpos⟩ := marks_flip_sector_data A Ψ
  rw [hmoment, marks_energy_sectors, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ν hν
  have hνn : 2 * ν ≤ A.card := by
    have hv := Finset.mem_range.mp hν
    omega
  have hn : (0 : ℝ) < (A.card : ℝ) := by
    exact_mod_cast hA.card_pos
  have hνR : 2 * (ν : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast hνn
  have hnumer :
      (A.card : ℝ) * (ν : ℝ) ≤
        2 * ((ν : ℝ) * ((A.card : ℝ) + 1 - ν)) := by
    have hh := mul_nonneg (Nat.cast_nonneg ν) (sub_nonneg.mpr hνR)
    nlinarith
  have hcoef :
      (ν : ℝ) ≤
        2 / (A.card : ℝ) * ((ν : ℝ) * ((A.card : ℝ) + 1 - ν)) := by
    calc
      (ν : ℝ) = ((A.card : ℝ) * (ν : ℝ)) / (A.card : ℝ) := by
        field_simp
      _ ≤ (2 * ((ν : ℝ) * ((A.card : ℝ) + 1 - ν))) / (A.card : ℝ) :=
        div_le_div_of_nonneg_right hnumer hn.le
      _ = _ := by ring
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right hcoef (hpos ν hνn)

private lemma marks_flip_number_nonempty {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (Ψ : Cfg V → ℂ) (hA : A.Nonempty) :
    Integrable (fun p : Label V => (p.2.card : ℝ) * partNorm A (cellVec A p) Ψ)
      (labelMeasure V) ∧
    ∫ p, (p.2.card : ℝ) * partNorm A (cellVec A p) Ψ ∂labelMeasure V ≤
      2 / (A.card : ℝ) *
        ∑ p ∈ A, ∑ q ∈ A.erase p, HubbardDoping.Spin.pairE p q Ψ := by
  exact ⟨marks_flip_moment_integrable A Ψ, marks_flip_number_estimate A Ψ hA⟩

/-- Many flipped spins cost singlets: `∑_B |B| |⟨b_{χ,B}, Ψ⟩|²`, integrated over `χ`, is at most
`(2 / |A|) ∑_{p,q} P_{pq}`. -/
theorem flip_number {V : Type} [Fintype V] [DecidableEq V] (A : Finset V) (Ψ : Cfg V → ℂ) :
    Integrable (fun p : Label V => (p.2.card : ℝ) * partNorm A (cellVec A p) Ψ) (labelMeasure V) ∧
    ∫ p, (p.2.card : ℝ) * partNorm A (cellVec A p) Ψ ∂labelMeasure V ≤
      2 / (A.card : ℝ) * ∑ p ∈ A, ∑ q ∈ A.erase p, HubbardDoping.Spin.pairE p q Ψ := by
  classical
  by_cases hA : A = ∅
  · subst A
    have hz : ∀ p : Label V,
        (p.2.card : ℝ) * partNorm (∅ : Finset V) (cellVec ∅ p) Ψ = 0 := by
      intro p
      by_cases hp : p.2 = ∅
      · simp [hp]
      · have hsub : ¬p.2 ⊆ (∅ : Finset V) := by
          simpa only [Finset.subset_empty] using hp
        simp [cellVec, hsub, partNorm]
    constructor
    · have hfun :
          (fun p : Label V =>
            (p.2.card : ℝ) * partNorm (∅ : Finset V) (cellVec ∅ p) Ψ) =
            (0 : Label V → ℝ) := by
        funext p
        exact hz p
      rw [hfun]
      exact integrable_zero (Label V) ℝ (labelMeasure V)
    · simp [hz]
  · exact marks_flip_number_nonempty A Ψ (Finset.nonempty_iff_ne_empty.mpr hA)

private lemma marks_one_cell_moment
    {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ)
    (hΨ : Dummy X Ψ) (i : ι) :
    Integrable (fun ω : ι → Label V =>
      ((ω i).2.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2) (allMeasure V ι) ∧
    (∫ ω : ι → Label V,
      ((ω i).2.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2 ∂allMeasure V ι) =
      ∫ p : Label V, (p.2.card : ℝ) *
        partNorm (cellSites cell X i) (cellVec (cellSites cell X i) p) Ψ
        ∂labelMeasure V := by
  classical
  let f : Finset V → (ι → Label V) → ℝ := fun B ω =>
    if (ω i).2 = B then ‖ampl cell X ω Ψ‖ ^ 2 else 0
  let g : Finset V → Label V → ℝ := fun B p =>
    if p.2 = B then
      partNorm (cellSites cell X i) (cellVec (cellSites cell X i) p) Ψ
    else 0
  have hset (B : Finset V) :
      MeasurableSet {p : Label V | p.2 = B} :=
    measurable_snd
      (show MeasurableSet {B' : Finset V | B' = B} from by trivial)
  have hf (B : Finset V) :
      Integrable (f B) (allMeasure V ι) ∧
      (∫ ω, f B ω ∂allMeasure V ι) =
        ∫ p, g B p ∂labelMeasure V := by
    exact integral_one_cell cell X Ψ hΨ i (fun p => p.2 = B) (hset B)
  have hg (B : Finset V) :
      Integrable (g B) (labelMeasure V) := by
    have hi :=
      ((integrable_partNorm_cellVec (cellSites cell X i) Ψ).2).indicator
        (hset B)
    apply hi.congr
    filter_upwards [] with p
    by_cases hp : p.2 = B <;> simp [Set.indicator, g, hp]
  have hω :
      (fun ω : ι → Label V =>
        ((ω i).2.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2) =
      (fun ω => ∑ B : Finset V, (B.card : ℝ) * f B ω) := by
    funext ω
    simp [f, mul_ite]
  have hp :
      (fun p : Label V => (p.2.card : ℝ) *
        partNorm (cellSites cell X i) (cellVec (cellSites cell X i) p) Ψ) =
      (fun p => ∑ B : Finset V, (B.card : ℝ) * g B p) := by
    funext p
    simp [g, mul_ite]
  constructor
  · rw [hω]
    exact integrable_finset_sum _ fun B _ => (hf B).1.const_mul (B.card : ℝ)
  · rw [hω, hp]
    rw [integral_finset_sum _
      (fun B _ => (hf B).1.const_mul (B.card : ℝ))]
    rw [integral_finset_sum _
      (fun B _ => (hg B).const_mul (B.card : ℝ))]
    apply Finset.sum_congr rfl
    intro B _
    rw [integral_const_mul, integral_const_mul, (hf B).2]

private lemma marks_one_cell_flip_bound
    {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ)
    (hΨ : Dummy X Ψ) (i : ι) :
    Integrable (fun ω : ι → Label V =>
      ((ω i).2.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2) (allMeasure V ι) ∧
    (∫ ω : ι → Label V,
      ((ω i).2.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2 ∂allMeasure V ι) ≤
      2 / ((cellSites cell X i).card : ℝ) *
        ∑ p ∈ cellSites cell X i, ∑ q ∈ (cellSites cell X i).erase p,
          HubbardDoping.Spin.pairE p q Ψ := by
  obtain ⟨hi, heq⟩ := marks_one_cell_moment cell X Ψ hΨ i
  refine ⟨hi, ?_⟩
  rw [heq]
  exact (flip_number (cellSites cell X i) Ψ).2

private lemma marks_drop_split {L : ℕ} [NeZero L]
    (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L)
    (h : DropB κ l v Y ω a x) :
    droppedBond l v κ ω Y a x ∨
      (weakBond l v κ ω Y a x ∧
        (κ ^ 2 * (l : ℝ) < ((ω (cellIdx l v x)).2.card : ℝ) ∨
          κ ^ 2 * (l : ℝ) <
            ((ω (cellIdx l v (x + ee a))).2.card : ℝ))) := by
  classical
  by_cases hw : weakBond l v κ ω Y a x
  · right
    refine ⟨hw, ?_⟩
    by_cases hx : κ ^ 2 * (l : ℝ) < ((ω (cellIdx l v x)).2.card : ℝ)
    · exact Or.inl hx
    · right
      by_contra hy
      apply h.2
      refine ⟨hw.1, hw.2.1, hw.2.2.1, ?_⟩
      exact ⟨hw.2.2.2.1, le_of_not_gt hx, le_of_not_gt hy,
        hw.2.2.2.2.2.2⟩
  · exact Or.inl ⟨h.1, hw⟩

private lemma marks_marked_split {L : ℕ} [NeZero L]
    (b : ℕ) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (x : T2 L)
    (h : Marked b κ l v Y ω x) :
    (∃ a, droppedBond l v κ ω Y a x ∨
      droppedBond l v κ ω Y a (x - ee a)) ∨
    ∃ a,
      (weakBond l v κ ω Y a x ∧
        (κ ^ 2 * (l : ℝ) < ((ω (cellIdx l v x)).2.card : ℝ) ∨
          κ ^ 2 * (l : ℝ) <
            ((ω (cellIdx l v (x + ee a))).2.card : ℝ))) ∨
      (weakBond l v κ ω Y a (x - ee a) ∧
        (κ ^ 2 * (l : ℝ) <
            ((ω (cellIdx l v (x - ee a))).2.card : ℝ) ∨
          κ ^ 2 * (l : ℝ) < ((ω (cellIdx l v x)).2.card : ℝ))) := by
  rcases h.2 with ⟨a, ha | ha⟩
  · rcases marks_drop_split κ l v Y ω a x ha.1 with hd | hw
    · exact Or.inl ⟨a, Or.inl hd⟩
    · exact Or.inr ⟨a, Or.inl hw⟩
  · rcases marks_drop_split κ l v Y ω a (x - ee a) ha.1 with hd | hw
    · exact Or.inl ⟨a, Or.inr hd⟩
    · apply Or.inr
      refine ⟨a, Or.inr ?_⟩
      simpa only [sub_add_cancel] using hw

private lemma marks_large_weight (t m w : ℝ)
    (ht : 0 < t) (hm : 0 ≤ m) (hw : 0 ≤ w) :
    (if t < m then w else 0) ≤ m / t * w := by
  by_cases htm : t < m
  · rw [if_pos htm]
    have hratio : 1 ≤ m / t := by
      apply (le_div_iff₀ ht).mpr
      simpa using htm.le
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hratio hw
  · rw [if_neg htm]
    exact mul_nonneg (div_nonneg hm ht.le) hw

private lemma marks_flip_card_bound (l m n : ℕ) (ρ : ℝ)
    (hl : 1 ≤ l) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1 / 4)
    (hn : l ^ 2 ≤ n) (hm : (m : ℝ) ≤ ρ ^ 2 * (l : ℝ)) :
    8 * m ≤ n := by
  have hlR : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hρsq : 8 * ρ ^ 2 ≤ 1 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hρ')
      (show (0 : ℝ) ≤ 1 / 4 + ρ by linarith)
    nlinarith
  have hp : 8 * ρ ^ 2 ≤ (l : ℝ) := hρsq.trans hlR
  have hh : 8 * (m : ℝ) ≤ (l : ℝ) ^ 2 := by
    calc
      8 * (m : ℝ) ≤ 8 * (ρ ^ 2 * (l : ℝ)) := by linarith
      _ = (8 * ρ ^ 2) * (l : ℝ) := by ring
      _ ≤ (l : ℝ) * (l : ℝ) :=
        mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg l)
      _ = (l : ℝ) ^ 2 := by ring
  have hnR : (l : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
  exact_mod_cast (hh.trans hnR)

private lemma marks_weakB_old {L : ℕ} [NeZero L]
    (ρ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (a : Fin 2) (x : T2 L)
    (hl : 1 ≤ l) (hL : l ≤ L) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1 / 4)
    (hw : WeakB ρ l v Y ω a x) :
    weakBond l v ρ ω Y a x := by
  rcases hw with ⟨hc, hx, hy, hY, hBx, hBy, ha⟩
  refine ⟨hc, hx, hy, hY, ?_, ?_, ha⟩
  · exact marks_flip_card_bound l _ _ ρ hl hρ hρ'
      (card_fullCell l hl hL v x).1 hBx
  · exact marks_flip_card_bound l _ _ ρ hl hρ hρ'
      (card_fullCell l hl hL v (x + ee a)).1 hBy

private lemma marks_sqn_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (Ψ : Cfg V → ℂ) : 0 ≤ sqn Ψ := by
  unfold sqn
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma marks_pair_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (p q : V) (Ψ : Cfg V → ℂ) :
    0 ≤ HubbardDoping.Spin.pairE p q Ψ := by
  unfold HubbardDoping.Spin.pairE
  exact Finset.sum_nonneg fun _ _ =>
    div_nonneg (sq_nonneg _) (by norm_num)

private lemma marks_site_nonneg {L : ℕ} [NeZero L]
    (l : ℕ) (Y : Finset (T2 L)) (x y : T2 L)
    (Ψ : Cfg (T2 L) → ℂ) :
    0 ≤ sitePairs l Y x y Ψ := by
  unfold sitePairs
  apply Finset.sum_nonneg
  intro q _
  split_ifs
  · exact marks_pair_nonneg y q Ψ
  · exact le_rfl

private lemma marks_near_nonneg {L : ℕ} [NeZero L]
    (l : ℕ) (Y : Finset (T2 L)) (x : T2 L)
    (Ψ : Cfg (T2 L) → ℂ) :
    0 ≤ nearPairs l Y x Ψ := by
  unfold nearPairs
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact marks_site_nonneg l Y x p Ψ
  · exact le_rfl

private lemma marks_kin_nonneg {L : ℕ} [NeZero L]
    (sg : T2 L → T2 L → ℝ)
    (f : Finset (T2 L) → Cfg (T2 L) → ℂ) :
    0 ≤ kinSum sg f := by
  unfold kinSum
  exact Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => marks_sqn_nonneg _

private lemma marks_hole_nonneg {L : ℕ} [NeZero L]
    (sg : T2 L → T2 L → ℝ)
    (f : Finset (T2 L) → Cfg (T2 L) → ℂ) :
    0 ≤ holeSum sg f := by
  unfold holeSum
  exact Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => marks_sqn_nonneg _

private lemma marks_amp_hole {L : ℕ} [NeZero L]
    (sg : T2 L → T2 L → ℝ)
    (f : Finset (T2 L) → Cfg (T2 L) → ℂ)
    (hf : ∀ X, Dummy X (f X)) (Y : Finset (T2 L)) :
    IsHoleFamily Y (amp sg f Y) := by
  constructor
  · intro x hx
    simp [amp, hx]
  · intro x σ hσ
    by_cases hx : x ∈ Y
    · simp [amp, hx]
    · simp only [amp, if_neg hx, Pi.smul_apply, smul_eq_mul]
      rw [hf (insert x Y) σ hσ, mul_zero]

private lemma marks_exists_le_of_sum_le {α : Type*} [Fintype α] [Nonempty α]
    (F : α → ℝ) (A : ℝ)
    (hsum : (∑ i, F i) ≤ (Fintype.card α : ℝ) * A) :
    ∃ i, F i ≤ A := by
  classical
  by_contra h
  push_neg at h
  have hlt : (∑ _ : α, A) < ∑ i : α, F i := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact le_of_lt (h i)
    · exact ⟨Classical.arbitrary α, Finset.mem_univ _, h _⟩
  have hc : (∑ _ : α, A) = (Fintype.card α : ℝ) * A := by simp
  rw [hc] at hlt
  exact (not_lt_of_ge hsum) hlt

private lemma marks_choose_two {α : Type*} [Fintype α] [Nonempty α]
    (X Y : α → ℝ) (A B : ℝ)
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsumX : (∑ i, X i) ≤ (Fintype.card α : ℝ) * A)
    (hsumY : (∑ i, Y i) ≤ (Fintype.card α : ℝ) * B) :
    ∃ i, X i ≤ 2 * A ∧ Y i ≤ 2 * B := by
  classical
  by_cases hAz : A = 0
  · have hXzero : ∀ i, X i = 0 := by
      intro i
      have hi : X i ≤ ∑ j : α, X j :=
        Finset.single_le_sum (fun j _ => hX j) (Finset.mem_univ i)
      have hs : (∑ j : α, X j) ≤ 0 := by simpa [hAz] using hsumX
      exact le_antisymm (hi.trans hs) (hX i)
    obtain ⟨i, hi⟩ := marks_exists_le_of_sum_le Y B hsumY
    refine ⟨i, ?_, ?_⟩
    · rw [hXzero i, hAz]
      norm_num
    · linarith
  by_cases hBz : B = 0
  · have hYzero : ∀ i, Y i = 0 := by
      intro i
      have hi : Y i ≤ ∑ j : α, Y j :=
        Finset.single_le_sum (fun j _ => hY j) (Finset.mem_univ i)
      have hs : (∑ j : α, Y j) ≤ 0 := by simpa [hBz] using hsumY
      exact le_antisymm (hi.trans hs) (hY i)
    obtain ⟨i, hi⟩ := marks_exists_le_of_sum_le X A hsumX
    refine ⟨i, ?_, ?_⟩
    · linarith
    · rw [hYzero i, hBz]
      norm_num
  have hAp : 0 < A := by
    by_contra h
    exact hAz (le_antisymm (le_of_not_gt h) hA)
  have hBp : 0 < B := by
    by_contra h
    exact hBz (le_antisymm (le_of_not_gt h) hB)
  have hscore :
      (∑ i : α, (B * X i + A * Y i)) ≤
        (Fintype.card α : ℝ) * (2 * A * B) := by
    calc
      (∑ i : α, (B * X i + A * Y i)) =
          B * (∑ i : α, X i) + A * (∑ i : α, Y i) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ B * ((Fintype.card α : ℝ) * A) +
          A * ((Fintype.card α : ℝ) * B) :=
        add_le_add (mul_le_mul_of_nonneg_left hsumX hB)
          (mul_le_mul_of_nonneg_left hsumY hA)
      _ = (Fintype.card α : ℝ) * (2 * A * B) := by ring
  obtain ⟨i, hi⟩ :=
    marks_exists_le_of_sum_le (fun i => B * X i + A * Y i) (2 * A * B) hscore
  have hiX : B * X i ≤ B * (2 * A) := by
    nlinarith [mul_nonneg hA (hY i)]
  have hiY : A * Y i ≤ A * (2 * B) := by
    nlinarith [mul_nonneg hB (hX i)]
  refine ⟨i, ?_, ?_⟩
  · by_contra hh
    have hp : 0 < B * (X i - 2 * A) :=
      mul_pos hBp (sub_pos.mpr (lt_of_not_ge hh))
    nlinarith
  · by_contra hh
    have hp : 0 < A * (Y i - 2 * B) :=
      mul_pos hAp (sub_pos.mpr (lt_of_not_ge hh))
    nlinarith

private lemma marks_absorb (c C κ T Z : ℝ)
    (hc : 0 ≤ c) (hT : 0 ≤ T) (hZ : 0 ≤ Z)
    (hκ : 0 < κ) (hκ' : κ ≤ 1) (hC : 4 * c ≤ C) :
    c / κ ^ 4 * (T + Z) + 3 * (c / κ ^ 2 * T) ≤
      C / κ ^ 4 * (T + Z) := by
  have hκsq : κ ^ 2 ≤ 1 := by
    have hh := mul_nonneg (sub_nonneg.mpr hκ')
      (show (0 : ℝ) ≤ 1 + κ by linarith)
    nlinarith
  have hcT : 0 ≤ 3 * c * T := by positivity
  have hterm : 3 * c * κ ^ 2 * T ≤ 3 * c * T := by
    calc
      3 * c * κ ^ 2 * T = (3 * c * T) * κ ^ 2 := by ring
      _ ≤ (3 * c * T) * 1 := mul_le_mul_of_nonneg_left hκsq hcT
      _ = 3 * c * T := mul_one _
  have hrest : 4 * c * (T + Z) ≤ C * (T + Z) :=
    mul_le_mul_of_nonneg_right hC (add_nonneg hT hZ)
  have hnum :
      c * (T + Z) + 3 * c * κ ^ 2 * T ≤ C * (T + Z) := by
    nlinarith [mul_nonneg hc hZ]
  calc
    c / κ ^ 4 * (T + Z) + 3 * (c / κ ^ 2 * T) =
        (c * (T + Z) + 3 * c * κ ^ 2 * T) / κ ^ 4 := by
          field_simp [ne_of_gt hκ] <;> ring
    _ ≤ (C * (T + Z)) / κ ^ 4 :=
      div_le_div_of_nonneg_right hnum (le_of_lt (pow_pos hκ 4))
    _ = C / κ ^ 4 * (T + Z) := by ring

private lemma marks_integral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F G : Ω → ℝ)
    (hF : ∀ ω, 0 ≤ F ω) (hG : Integrable G μ)
    (hFG : ∀ ω, F ω ≤ G ω) :
    (∫ ω, F ω ∂μ) ≤ ∫ ω, G ω ∂μ := by
  by_cases hi : Integrable F μ
  · exact MeasureTheory.integral_mono hi hG hFG
  · rw [MeasureTheory.integral_undef hi]
    exact MeasureTheory.integral_nonneg fun ω => (hF ω).trans (hFG ω)

private lemma marks_one_cell_tail
    {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ)
    (hΨ : Dummy X Ψ) (i : ι) (t : ℝ) (ht : 0 < t) :
    (∫ ω : ι → Label V,
      (if t < ((ω i).2.card : ℝ) then ‖ampl cell X ω Ψ‖ ^ 2 else 0)
      ∂allMeasure V ι) ≤
      (1 / t) * (2 / ((cellSites cell X i).card : ℝ) *
        ∑ p ∈ cellSites cell X i, ∑ q ∈ (cellSites cell X i).erase p,
          HubbardDoping.Spin.pairE p q Ψ) := by
  obtain ⟨hi, hb⟩ := marks_one_cell_flip_bound cell X Ψ hΨ i
  have hdom (ω : ι → Label V) :
      (if t < ((ω i).2.card : ℝ) then ‖ampl cell X ω Ψ‖ ^ 2 else 0) ≤
        (1 / t) * (((ω i).2.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2) := by
    calc
      _ ≤ (((ω i).2.card : ℝ) / t) * ‖ampl cell X ω Ψ‖ ^ 2 :=
        marks_large_weight t _ _ ht (Nat.cast_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∫ ω : ι → Label V,
        (1 / t) * (((ω i).2.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2)
        ∂allMeasure V ι := by
      apply marks_integral_le
      · intro ω
        split_ifs <;> positivity
      · exact hi.const_mul (1 / t)
      · exact hdom
    _ = (1 / t) * ∫ ω : ι → Label V,
        ((ω i).2.card : ℝ) * ‖ampl cell X ω Ψ‖ ^ 2
        ∂allMeasure V ι := by rw [integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

private lemma marks_sum_le_nearPairs {L : ℕ} [NeZero L]
    (l : ℕ) (Y S : Finset (T2 L)) (x : T2 L)
    (Ψ : Cfg (T2 L) → ℂ)
    (hS : ∀ q ∈ S, q ∉ insert x Y ∧ Near (4 * l) x q) :
    (∑ p ∈ S, ∑ q ∈ S.erase p, HubbardDoping.Spin.pairE p q Ψ) ≤
      nearPairs l Y x Ψ := by
  have hinner (p : T2 L) (hp : p ∈ S) :
      (∑ q ∈ S.erase p, HubbardDoping.Spin.pairE p q Ψ) ≤
        sitePairs l Y x p Ψ := by
    calc
      _ = ∑ q ∈ S.erase p,
          if p ≠ q ∧ p ∉ insert x Y ∧ q ∉ insert x Y ∧ Near (4 * l) x q then
            HubbardDoping.Spin.pairE p q Ψ else 0 := by
        apply Finset.sum_congr rfl
        intro q hq
        have hqS : q ∈ S := (Finset.mem_erase.mp hq).2
        rw [if_pos ⟨Ne.symm (Finset.mem_erase.mp hq).1,
          (hS p hp).1, (hS q hqS).1, (hS q hqS).2⟩]
      _ ≤ ∑ q : T2 L,
          if p ≠ q ∧ p ∉ insert x Y ∧ q ∉ insert x Y ∧ Near (4 * l) x q then
            HubbardDoping.Spin.pairE p q Ψ else 0 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro q _ _
        split_ifs
        · exact marks_pair_nonneg p q Ψ
        · exact le_rfl
      _ = sitePairs l Y x p Ψ := rfl
  calc
    _ ≤ ∑ p ∈ S, sitePairs l Y x p Ψ :=
      Finset.sum_le_sum fun p hp => hinner p hp
    _ = ∑ p ∈ S, if Near (4 * l) x p then sitePairs l Y x p Ψ else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [if_pos (hS p hp).2]
    _ ≤ ∑ p : T2 L,
        if Near (4 * l) x p then sitePairs l Y x p Ψ else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro p _ _
      split_ifs
      · exact marks_site_nonneg l Y x p Ψ
      · exact le_rfl
    _ = nearPairs l Y x Ψ := rfl

private lemma marks_cell_tail_near {L : ℕ} [NeZero L]
    (l : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L))
    (x i : T2 L) (Ψ : Cfg (T2 L) → ℂ)
    (hl : 1 ≤ l) (hκ : 0 < κ) (hΨ : Dummy (insert x Y) Ψ)
    (hsize : l ^ 2 ≤ 2 * (cellSites (cellIdx l v) (insert x Y) i).card)
    (hnear : ∀ q ∈ cellSites (cellIdx l v) (insert x Y) i, Near (4 * l) x q) :
    (∫ ω : T2 L → Label (T2 L),
      (if κ ^ 2 * (l : ℝ) < ((ω i).2.card : ℝ) then
        ‖ampl (cellIdx l v) (insert x Y) ω Ψ‖ ^ 2 else 0)
      ∂allMeasure _ _) ≤
      4 / (κ ^ 2 * (l : ℝ) ^ 3) * nearPairs l Y x Ψ := by
  let S := cellSites (cellIdx l v) (insert x Y) i
  have hlpos : (0 : ℝ) < (l : ℝ) := by
    exact_mod_cast (show 0 < l by omega)
  have hsizeR : (l : ℝ) ^ 2 ≤ 2 * (S.card : ℝ) := by
    exact_mod_cast hsize
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    have hp := pow_pos hlpos 2
    linarith
  have hcoef : 2 / (S.card : ℝ) ≤ 4 / (l : ℝ) ^ 2 := by
    apply (div_le_div_iff₀ hSpos (pow_pos hlpos 2)).mpr
    nlinarith
  have hpairs :
      (∑ p ∈ S, ∑ q ∈ S.erase p, HubbardDoping.Spin.pairE p q Ψ) ≤
        nearPairs l Y x Ψ := by
    apply marks_sum_le_nearPairs l Y S x Ψ
    intro q hq
    exact ⟨(Finset.mem_filter.mp hq).2.2, hnear q hq⟩
  have hpairs0 :
      0 ≤ ∑ p ∈ S, ∑ q ∈ S.erase p, HubbardDoping.Spin.pairE p q Ψ :=
    Finset.sum_nonneg fun p _ =>
      Finset.sum_nonneg fun q _ => marks_pair_nonneg p q Ψ
  calc
    _ ≤ (1 / (κ ^ 2 * (l : ℝ))) *
        (2 / (S.card : ℝ) *
          ∑ p ∈ S, ∑ q ∈ S.erase p, HubbardDoping.Spin.pairE p q Ψ) :=
      marks_one_cell_tail (cellIdx l v) (insert x Y) Ψ hΨ i
        (κ ^ 2 * (l : ℝ)) (by positivity)
    _ ≤ (1 / (κ ^ 2 * (l : ℝ))) *
        (4 / (l : ℝ) ^ 2 * nearPairs l Y x Ψ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hcoef hpairs hpairs0 (by positivity)) (by positivity)
    _ = _ := by
      field_simp [ne_of_gt hκ, ne_of_gt hlpos] <;> ring

private lemma marks_near_neighbor_cell {L : ℕ} [NeZero L]
    (l : ℕ) (hl : 1 ≤ l) (hL : l ≤ L) (v : T2 L)
    (a : Fin 2) (x y q : T2 L)
    (hy : y = x ∨ y = x + ee a ∨ y = x - ee a)
    (hq : cellIdx l v q = cellIdx l v y) :
    Near (4 * l) x q := by
  obtain ⟨u, hu, hqu⟩ :=
    near_of_same_cell l hl hL v y q hq.symm
  rcases hy with rfl | rfl | rfl
  · refine ⟨u, ?_, hqu⟩
    intro j
    exact (hu j).trans (by omega)
  · let w : Fin 2 → ℤ := fun j => u j + if j = a then 1 else 0
    refine ⟨w, ?_, ?_⟩
    · intro j
      have hj := abs_le.mp (hu j)
      dsimp only [w]
      apply abs_le.mpr
      by_cases hja : j = a
      · simp only [if_pos hja]
        constructor <;> omega
      · simp only [if_neg hja]
        constructor <;> omega
    · have hw :
          (fun j => (w j : ZMod L)) =
            (ee a : T2 L) + (fun j => (u j : ZMod L)) := by
        funext j
        by_cases hj : j = a
        · subst j
          simp [w, ee] <;> ring
        · have haj : a ≠ j := Ne.symm hj
          simp [w, ee, hj, haj]
      rw [hqu, hw]
      abel
  · let w : Fin 2 → ℤ := fun j => u j - if j = a then 1 else 0
    refine ⟨w, ?_, ?_⟩
    · intro j
      have hj := abs_le.mp (hu j)
      dsimp only [w]
      apply abs_le.mpr
      by_cases hja : j = a
      · simp only [if_pos hja]
        constructor <;> omega
      · simp only [if_neg hja]
        constructor <;> omega
    · have hw :
          (fun j => (w j : ZMod L)) =
            -(ee a : T2 L) + (fun j => (u j : ZMod L)) := by
        funext j
        by_cases hj : j = a
        · subst j
          simp [w, ee] <;> ring
        · have haj : a ≠ j := Ne.symm hj
          simp [w, ee, hj, haj]
      rw [hqu, hw]
      abel

private lemma marks_cell_card_half {L : ℕ} [NeZero L]
    (l : ℕ) (hl : 5 ≤ l) (hL : l ≤ L)
    (v : T2 L) (Y : Finset (T2 L)) (x y : T2 L)
    (hY : ∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v y) :
    l ^ 2 ≤
      2 * (cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)).card := by
  let S := cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)
  have hsub : fullCell l v (cellIdx l v y) ⊆ insert x S := by
    intro q hq
    have hcell : cellIdx l v q = cellIdx l v y :=
      (Finset.mem_filter.mp hq).2
    by_cases hqx : q = x
    · exact Finset.mem_insert.mpr (Or.inl hqx)
    · apply Finset.mem_insert_of_mem
      change q ∈ cellSites (cellIdx l v) (insert x Y) (cellIdx l v y)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ q, hcell, ?_⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨hqx, fun hqY => hY q hqY hcell⟩
  have hcard :
      (fullCell l v (cellIdx l v y)).card ≤ S.card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le x S)
  have hfull : l ^ 2 ≤ (fullCell l v (cellIdx l v y)).card :=
    (card_fullCell l (by omega) hL v y).1
  have hlcube : 5 ≤ l ^ 2 := by
    have hll : 1 ≤ l * l := by nlinarith
    have hmul := Nat.mul_le_mul_left l hll
    nlinarith
  change l ^ 2 ≤ 2 * S.card
  omega

private lemma marks_oldweak_cell_tail {L : ℕ} [NeZero L]
    (l : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (z x y : T2 L)
    (hl : 5 ≤ l) (hL : l ≤ L) (hκ : 0 < κ)
    (hg : IsHoleFamily Y g)
    (hx : x = z ∨ x = z + ee a)
    (hy : y = z ∨ y = z + ee a)
    (hw : ∃ η : T2 L → Label (T2 L), weakBond l v κ η Y a z) :
    (∫ ω : T2 L → Label (T2 L),
      (if κ ^ 2 * (l : ℝ) <
          ((ω (cellIdx l v y)).2.card : ℝ) then
        ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _) ≤
      4 / (κ ^ 2 * (l : ℝ) ^ 3) * nearPairs l Y x (g x) := by
  obtain ⟨η, hη⟩ := hw
  have hY : ∀ w ∈ Y, cellIdx l v w ≠ cellIdx l v y := by
    intro w hw
    rcases hy with rfl | rfl
    · exact (hη.2.2.2.1 w hw).1
    · exact (hη.2.2.2.1 w hw).2
  have hxy : y = x ∨ y = x + ee a ∨ y = x - ee a := by
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rcases hy with rfl | rfl
      · exact Or.inr (Or.inr (by simp))
      · exact Or.inl rfl
  apply marks_cell_tail_near l κ v Y x (cellIdx l v y) (g x)
    (by omega) hκ (hg.2 x)
    (marks_cell_card_half l hl hL v Y x y hY)
  intro q hq
  exact marks_near_neighbor_cell l (by omega) hL v a x y q hxy
    (Finset.mem_filter.mp hq).2.1

private lemma marks_wall_weight {L : ℕ} [NeZero L]
    (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L)
    (a : Fin 2) (x : T2 L) (E : ℝ) (hE : 0 ≤ E) :
    (∑ v : T2 L,
      if cellIdx l v x = cellIdx l v (x + ee a) then 0 else E) ≤
      (Fintype.card (T2 L) : ℝ) * (E / (l : ℝ)) := by
  classical
  have hcard : (Fintype.card (T2 L) : ℝ) = (L : ℝ) ^ 2 := by
    simp [T2, Tor]
  have hs :
      (∑ v : T2 L,
        if cellIdx l v x = cellIdx l v (x + ee a) then 0 else E) =
      ((Finset.univ.filter fun v : T2 L =>
        cellIdx l v x ≠ cellIdx l v (x + ee a)).card : ℝ) * E := by
    calc
      _ = ∑ v ∈ Finset.univ.filter (fun v : T2 L =>
          cellIdx l v x ≠ cellIdx l v (x + ee a)), E := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : cellIdx l v x = cellIdx l v (x + ee a)
        · simp [hv]
        · simp [hv]
      _ = _ := by simp
  calc
    _ = ((Finset.univ.filter fun v : T2 L =>
        cellIdx l v x ≠ cellIdx l v (x + ee a)).card : ℝ) * E := hs
    _ ≤ ((L : ℝ) ^ 2 / (l : ℝ)) * E :=
      mul_le_mul_of_nonneg_right (wall_fraction l hl hL x a) hE
    _ = (Fintype.card (T2 L) : ℝ) * (E / (l : ℝ)) := by
      rw [hcard]
      ring

private lemma marks_wall_sum {L : ℕ} [NeZero L]
    (l : ℕ) (hl : 1 ≤ l) (hL : 2 * l ≤ L)
    (F : Finset (T2 L) → Fin 2 → T2 L → ℝ)
    (hF : ∀ Y a x, 0 ≤ F Y a x) :
    (∑ v : T2 L, ∑ Y : Finset (T2 L), ∑ a, ∑ x,
      if cellIdx l v x = cellIdx l v (x + ee a) then 0 else F Y a x) ≤
      (Fintype.card (T2 L) : ℝ) *
        ((∑ Y : Finset (T2 L), ∑ a, ∑ x, F Y a x) / (l : ℝ)) := by
  classical
  calc
    _ = ∑ Y : Finset (T2 L), ∑ v : T2 L, ∑ a, ∑ x,
        if cellIdx l v x = cellIdx l v (x + ee a) then 0 else F Y a x :=
      Finset.sum_comm
    _ = ∑ Y : Finset (T2 L), ∑ a, ∑ v : T2 L, ∑ x,
        if cellIdx l v x = cellIdx l v (x + ee a) then 0 else F Y a x := by
      apply Finset.sum_congr rfl
      intro Y _
      exact Finset.sum_comm
    _ = ∑ Y : Finset (T2 L), ∑ a, ∑ x, ∑ v : T2 L,
        if cellIdx l v x = cellIdx l v (x + ee a) then 0 else F Y a x := by
      apply Finset.sum_congr rfl
      intro Y _
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ ≤ ∑ Y : Finset (T2 L), ∑ a, ∑ x,
        (Fintype.card (T2 L) : ℝ) * (F Y a x / (l : ℝ)) := by
      apply Finset.sum_le_sum
      intro Y _
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro x _
      exact marks_wall_weight l hl hL a x (F Y a x) (hF Y a x)
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_div]

private def marks_bondError {L : ℕ} [NeZero L]
    (l : ℕ) (κ : ℝ) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (x : T2 L) : ℝ :=
  (κ ^ 2 + 1 / (l : ℝ) ^ 2) *
    (sitePairs l Y x (x + ee a) (g x) / (l : ℝ) ^ 2 +
      nearPairs l Y x (g x) / (l : ℝ) ^ 4) +
    sqn (g x) / (l : ℝ) ^ 4

private lemma marks_bondError_nonneg {L : ℕ} [NeZero L]
    (l : ℕ) (κ : ℝ) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (x : T2 L) :
    0 ≤ marks_bondError l κ Y g a x := by
  have hs := marks_site_nonneg l Y x (x + ee a) (g x)
  have hn := marks_near_nonneg l Y x (g x)
  have hq := marks_sqn_nonneg (g x)
  unfold marks_bondError
  positivity

private lemma marks_bondError_scale {L : ℕ} [NeZero L]
    (l : ℕ) (κ : ℝ) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (x : T2 L) :
    marks_bondError l (2 * κ) Y g a x ≤ 4 * marks_bondError l κ Y g a x := by
  let s : ℝ := sitePairs l Y x (x + ee a) (g x) / (l : ℝ) ^ 2 +
    nearPairs l Y x (g x) / (l : ℝ) ^ 4
  let q : ℝ := sqn (g x) / (l : ℝ) ^ 4
  have hs : 0 ≤ s := by
    dsimp [s]
    exact add_nonneg
      (div_nonneg (marks_site_nonneg l Y x (x + ee a) (g x)) (by positivity))
      (div_nonneg (marks_near_nonneg l Y x (g x)) (by positivity))
  have hq : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (marks_sqn_nonneg (g x)) (by positivity)
  have hi : (0 : ℝ) ≤ 1 / (l : ℝ) ^ 2 := by positivity
  change ((2 * κ) ^ 2 + 1 / (l : ℝ) ^ 2) * s + q ≤
    4 * ((κ ^ 2 + 1 / (l : ℝ) ^ 2) * s + q)
  nlinarith [mul_nonneg hi hs]

private abbrev marks_offsets (l : ℕ) : Type :=
  Fin 2 → Fin (8 * l + 1)

private def marks_offset (l : ℕ) (i : marks_offsets l) : Fin 2 → ℤ :=
  fun j => ((i j).val : ℤ) - ((4 * l : ℕ) : ℤ)

private lemma marks_offset_bound (l : ℕ) (i : marks_offsets l) (j : Fin 2) :
    |marks_offset l i j| ≤ ((4 * l : ℕ) : ℤ) := by
  dsimp only [marks_offset]
  have hi := (i j).isLt
  apply abs_le.mpr
  constructor <;> omega

private lemma marks_offsets_card (l : ℕ) (hl : 1 ≤ l) :
    (Fintype.card (marks_offsets l) : ℝ) ≤
      (9 : ℝ) ^ 2 * (l : ℝ) ^ 2 := by
  have hcard :
      (Fintype.card (marks_offsets l) : ℝ) =
        (((8 * l + 1 : ℕ) : ℝ) ^ 2) := by
    simp [marks_offsets]
  have hlr : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hh : ((8 * l + 1 : ℕ) : ℝ) ≤ 9 * (l : ℝ) := by
    push_cast
    linarith
  calc
    _ = (((8 * l + 1 : ℕ) : ℝ) ^ 2) := hcard
    _ ≤ (9 * (l : ℝ)) ^ 2 := by gcongr
    _ = (9 : ℝ) ^ 2 * (l : ℝ) ^ 2 := by rw [mul_pow]

private lemma marks_near_offset {L : ℕ} [NeZero L]
    (l : ℕ) (x q : T2 L) (h : Near (4 * l) x q) :
    ∃ i : marks_offsets l,
      x + (fun j => (marks_offset l i j : ZMod L)) = q := by
  obtain ⟨u, hu, hq⟩ := h
  let i : marks_offsets l := fun j =>
    ⟨(u j + ((4 * l : ℕ) : ℤ)).toNat, by
      have hj := abs_le.mp (hu j)
      omega⟩
  have hi : marks_offset l i = u := by
    funext j
    dsimp only [marks_offset, i]
    have hj := abs_le.mp (hu j)
    omega
  refine ⟨i, ?_⟩
  rw [hi]
  exact hq.symm

private lemma marks_sum_cover
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (p : β → α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hcover : ∀ a, f a ≠ 0 → ∃ b, p b = a) :
    (∑ a, f a) ≤ ∑ b, f (p b) := by
  have hpoint (a : α) :
      f a ≤ ∑ b : β, if p b = a then f a else 0 := by
    by_cases ha : f a = 0
    · simp [ha]
    · obtain ⟨b, hb⟩ := hcover a ha
      calc
        f a = (if p b = a then f a else 0) := by rw [ite_eq_left hb]
        _ ≤ ∑ b : β, if p b = a then f a else 0 := by
          exact Finset.single_le_sum
            (s := Finset.univ)
            (f := fun b' : β => if p b' = a then f a else 0)
            (fun b' _ => by
              split_ifs
              · exact hf a
              · exact le_rfl)
            (Finset.mem_univ b)
  calc
    (∑ a, f a) ≤ ∑ a : α, ∑ b : β, if p b = a then f a else 0 :=
      Finset.sum_le_sum fun a _ => hpoint a
    _ = ∑ b : β, ∑ a : α, if p b = a then f a else 0 :=
      Finset.sum_comm
    _ = ∑ b : β, f (p b) := by simp

private lemma marks_near_sum {L : ℕ} [NeZero L]
    (l : ℕ) (x : T2 L) (F : T2 L → ℝ) (hF : ∀ q, 0 ≤ F q) :
    (∑ q : T2 L, if Near (4 * l) x q then F q else 0) ≤
      ∑ i : marks_offsets l,
        F (x + fun j => (marks_offset l i j : ZMod L)) := by
  let G : T2 L → ℝ := fun q => if Near (4 * l) x q then F q else 0
  have hG : ∀ q, 0 ≤ G q := by
    intro q
    dsimp only [G]
    split_ifs
    · exact hF q
    · exact le_rfl
  have hcover : ∀ q, G q ≠ 0 →
      ∃ i : marks_offsets l,
        x + (fun j => (marks_offset l i j : ZMod L)) = q := by
    intro q hq
    have hn : Near (4 * l) x q := by
      by_contra hh
      exact hq (by simp [G, hh])
    exact marks_near_offset l x q hn
  change (∑ q, G q) ≤ _
  calc
    _ ≤ ∑ i : marks_offsets l,
        G (x + fun j => (marks_offset l i j : ZMod L)) :=
      marks_sum_cover _ G hG hcover
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      dsimp only [G]
      split_ifs
      · exact le_rfl
      · exact hF _

private def marks_loopTerm {L : ℕ} [NeZero L]
    (Y : Finset (T2 L)) (x : T2 L) (u u' : Fin 2 → ℤ)
    (Ψ : Cfg (T2 L) → ℂ) : ℝ :=
  if x + (fun j => (u j : ZMod L)) ∉ insert x Y ∧
      x + (fun j => (u' j : ZMod L)) ∉ insert x Y then
    HubbardDoping.Spin.pairE
      (x + fun j => (u j : ZMod L))
      (x + fun j => (u' j : ZMod L)) Ψ
  else 0

private lemma marks_loopTerm_nonneg {L : ℕ} [NeZero L]
    (Y : Finset (T2 L)) (x : T2 L) (u u' : Fin 2 → ℤ)
    (Ψ : Cfg (T2 L) → ℂ) :
    0 ≤ marks_loopTerm Y x u u' Ψ := by
  unfold marks_loopTerm
  split_ifs
  · exact marks_pair_nonneg _ _ _
  · exact le_rfl

private lemma marks_site_offset_sum {L : ℕ} [NeZero L]
    (l : ℕ) (Y : Finset (T2 L)) (x : T2 L)
    (u : Fin 2 → ℤ) (Ψ : Cfg (T2 L) → ℂ) :
    sitePairs l Y x (x + fun j => (u j : ZMod L)) Ψ ≤
      ∑ i : marks_offsets l,
        marks_loopTerm Y x u (marks_offset l i) Ψ := by
  let y : T2 L := x + fun j => (u j : ZMod L)
  let F : T2 L → ℝ := fun q =>
    if y ≠ q ∧ y ∉ insert x Y ∧ q ∉ insert x Y ∧ Near (4 * l) x q then
      HubbardDoping.Spin.pairE y q Ψ else 0
  have hF : ∀ q, 0 ≤ F q := by
    intro q
    dsimp only [F]
    split_ifs
    · exact marks_pair_nonneg _ _ _
    · exact le_rfl
  have hcover : ∀ q, F q ≠ 0 →
      ∃ i : marks_offsets l,
        x + (fun j => (marks_offset l i j : ZMod L)) = q := by
    intro q hq
    have hc : y ≠ q ∧ y ∉ insert x Y ∧
        q ∉ insert x Y ∧ Near (4 * l) x q := by
      by_contra hh
      exact hq (by simp only [F, if_neg hh])
    exact marks_near_offset l x q hc.2.2.2
  change (∑ q, F q) ≤ _
  calc
    _ ≤ ∑ i : marks_offsets l,
        F (x + fun j => (marks_offset l i j : ZMod L)) :=
      marks_sum_cover _ F hF hcover
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      dsimp only [F]
      by_cases hc :
          y ≠ (x + fun j => (marks_offset l i j : ZMod L)) ∧
          y ∉ insert x Y ∧
          (x + fun j => (marks_offset l i j : ZMod L)) ∉ insert x Y ∧
          Near (4 * l) x (x + fun j => (marks_offset l i j : ZMod L))
      · rw [if_pos hc]
        change HubbardDoping.Spin.pairE y
            (x + fun j => (marks_offset l i j : ZMod L)) Ψ ≤
          if y ∉ insert x Y ∧
              (x + fun j => (marks_offset l i j : ZMod L)) ∉ insert x Y then
            HubbardDoping.Spin.pairE y
              (x + fun j => (marks_offset l i j : ZMod L)) Ψ
          else 0
        rw [if_pos ⟨hc.2.1, hc.2.2.1⟩]
      · rw [if_neg hc]
        exact marks_loopTerm_nonneg Y x u (marks_offset l i) Ψ

private lemma marks_near_offset_sum {L : ℕ} [NeZero L]
    (l : ℕ) (Y : Finset (T2 L)) (x : T2 L)
    (Ψ : Cfg (T2 L) → ℂ) :
    nearPairs l Y x Ψ ≤
      ∑ i : marks_offsets l, ∑ i' : marks_offsets l,
        marks_loopTerm Y x (marks_offset l i) (marks_offset l i') Ψ := by
  unfold nearPairs
  calc
    _ ≤ ∑ i : marks_offsets l,
        sitePairs l Y x (x + fun j => (marks_offset l i j : ZMod L)) Ψ :=
      marks_near_sum l x (fun p => sitePairs l Y x p Ψ)
        (fun p => marks_site_nonneg l Y x p Ψ)
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      marks_site_offset_sum l Y x (marks_offset l i) Ψ

private lemma marks_loop_degenerate {L : ℕ} [NeZero L]
    (Y : Finset (T2 L)) (x : T2 L)
    (u u' : Fin 2 → ℤ) (Ψ : Cfg (T2 L) → ℂ)
    (h : u = 0 ∨ u' = 0 ∨ u = u') :
    marks_loopTerm Y x u u' Ψ = 0 := by
  have hz :
      (fun j => ((0 : Fin 2 → ℤ) j : ZMod L)) = (0 : T2 L) := by
    funext j
    simp
  rcases h with h | h | h
  · subst u
    unfold marks_loopTerm
    rw [hz, add_zero]
    simp
  · subst u'
    unfold marks_loopTerm
    rw [hz, add_zero]
    simp
  · subst u'
    unfold marks_loopTerm
    split_ifs <;> simp [HubbardDoping.Spin.pairE, swapCfg]

private lemma marks_sum_rotate
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → ℝ) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, F a b c := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private lemma marks_loop_pair_sums (hloop : LoopBound 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (l : ℕ)
        (sg : T2 L → T2 L → ℝ)
        (f : Finset (T2 L) → Cfg (T2 L) → ℂ),
        5 ≤ l → C * l ≤ L → IsSignRule sg →
        (∀ X, Dummy X (f X)) →
        (∑ Y : Finset (T2 L), ∑ a, ∑ x,
          sitePairs l Y x (x + ee a) (amp sg f Y x)) ≤
          C * (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 * kinSum sg f) ∧
        (∑ Y : Finset (T2 L), ∑ x,
          nearPairs l Y x (amp sg f Y x)) ≤
          C * (l : ℝ) ^ 4 * ((l : ℝ) ^ 2 * kinSum sg f) := by
  obtain ⟨A, hA, hbound⟩ := hloop
  let B : ℝ := 16 * A * 9 ^ 2
  let C : ℝ := 10000000 * A + 1
  have hC : 0 < C := by
    dsimp [C]
    linarith
  have hCA : 4 * A ≤ C := by
    dsimp [C]
    linarith
  have hCB : 2 * B ≤ C := by
    dsimp [B, C]
    nlinarith
  have hCN : 16 * A * 9 ^ 4 ≤ C := by
    dsimp [C]
    nlinarith
  refine ⟨C, hC, ?_⟩
  intro L _ l sg f hl hL hsg hf
  have hl1 : 1 ≤ l := by omega
  have hlR : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  have hAL : A * ((4 * l : ℕ) : ℝ) ≤ (L : ℝ) := by
    calc
      A * ((4 * l : ℕ) : ℝ) = (4 * A) * (l : ℝ) := by
        push_cast
        ring
      _ ≤ C * (l : ℝ) := mul_le_mul_of_nonneg_right hCA hlR
      _ ≤ (L : ℝ) := hL
  let X : ℝ := (l : ℝ) ^ 2 * kinSum sg f
  let n : ℝ := Fintype.card (marks_offsets l)
  have hX : 0 ≤ X := mul_nonneg (sq_nonneg _) (marks_kin_nonneg sg f)
  have hn : 0 ≤ n := by
    dsimp only [n]
    positivity
  have hbase : 0 ≤ 16 * A * X := by positivity
  have hcard : n ≤ (9 : ℝ) ^ 2 * (l : ℝ) ^ 2 :=
    marks_offsets_card l hl1
  have hbox : 0 ≤ (9 : ℝ) ^ 2 * (l : ℝ) ^ 2 := by positivity
  have hterm (u u' : Fin 2 → ℤ)
      (hu : ∀ j, |u j| ≤ ((4 * l : ℕ) : ℤ))
      (hu' : ∀ j, |u' j| ≤ ((4 * l : ℕ) : ℤ)) :
      (∑ Y : Finset (T2 L), ∑ x : T2 L,
        marks_loopTerm Y x u u' (amp sg f Y x)) ≤ 16 * A * X := by
    by_cases hzero : u = 0 ∨ u' = 0 ∨ u = u'
    · have hz (Y : Finset (T2 L)) (x : T2 L) :
          marks_loopTerm Y x u u' (amp sg f Y x) = 0 :=
        marks_loop_degenerate Y x u u' (amp sg f Y x) hzero
      calc
        _ = 0 := by simp only [hz, Finset.sum_const_zero]
        _ ≤ 16 * A * X := hbase
    · have hu0 : u ≠ 0 := fun h => hzero (Or.inl h)
      have hu'0 : u' ≠ 0 := fun h => hzero (Or.inr (Or.inl h))
      have hne : u ≠ u' := fun h => hzero (Or.inr (Or.inr h))
      calc
        _ ≤ A * ((4 * l : ℕ) : ℝ) ^ 2 * kinSum sg f :=
          hbound L (4 * l) sg f u u' (by omega) hAL hsg hf hu hu' hu0 hu'0 hne
        _ = 16 * A * X := by
          dsimp only [X]
          push_cast
          ring
  have hrow (u : Fin 2 → ℤ)
      (hu : ∀ j, |u j| ≤ ((4 * l : ℕ) : ℤ)) :
      (∑ Y : Finset (T2 L), ∑ x : T2 L,
        ∑ i : marks_offsets l,
          marks_loopTerm Y x u (marks_offset l i) (amp sg f Y x)) ≤
        n * (16 * A * X) := by
    calc
      _ = ∑ i : marks_offsets l,
          ∑ Y : Finset (T2 L), ∑ x : T2 L,
            marks_loopTerm Y x u (marks_offset l i) (amp sg f Y x) :=
        marks_sum_rotate _
      _ ≤ ∑ _i : marks_offsets l, 16 * A * X :=
        Finset.sum_le_sum fun i _ =>
          hterm u (marks_offset l i) hu (marks_offset_bound l i)
      _ = n * (16 * A * X) := by simp [n]
  have hs (u : Fin 2 → ℤ)
      (hu : ∀ j, |u j| ≤ ((4 * l : ℕ) : ℤ)) :
      (∑ Y : Finset (T2 L), ∑ x : T2 L,
        sitePairs l Y x (x + fun j => (u j : ZMod L)) (amp sg f Y x)) ≤
        B * (l : ℝ) ^ 2 * X := by
    calc
      _ ≤ ∑ Y : Finset (T2 L), ∑ x : T2 L,
          ∑ i : marks_offsets l,
            marks_loopTerm Y x u (marks_offset l i) (amp sg f Y x) :=
        Finset.sum_le_sum fun Y _ =>
          Finset.sum_le_sum fun x _ =>
            marks_site_offset_sum l Y x u (amp sg f Y x)
      _ ≤ n * (16 * A * X) := hrow u hu
      _ ≤ ((9 : ℝ) ^ 2 * (l : ℝ) ^ 2) * (16 * A * X) :=
        mul_le_mul_of_nonneg_right hcard hbase
      _ = B * (l : ℝ) ^ 2 * X := by
        dsimp only [B]
        ring
  have hsmall : (1 : ℤ) ≤ ((4 * l : ℕ) : ℤ) := by omega
  have hunit (a : Fin 2) :
      ∀ j, |(Pi.single a (1 : ℤ) : Fin 2 → ℤ) j| ≤
        ((4 * l : ℕ) : ℤ) := by
    intro j
    by_cases hj : a = j
    · subst j
      simpa using hsmall
    · simp [Ne.symm hj]
  have hplus (a : Fin 2) :
      (fun j => ((Pi.single a (1 : ℤ) : Fin 2 → ℤ) j : ZMod L)) =
        (ee a : T2 L) := by
    funext j
    by_cases hj : a = j
    · subst j
      simp
    · simp [ee, Ne.symm hj]
  have hp (a : Fin 2) :
      (∑ Y : Finset (T2 L), ∑ x : T2 L,
        sitePairs l Y x (x + ee a) (amp sg f Y x)) ≤
        B * (l : ℝ) ^ 2 * X := by
    simpa only [hplus a] using hs (Pi.single a (1 : ℤ)) (hunit a)
  constructor
  · calc
      _ = ∑ a : Fin 2, ∑ Y : Finset (T2 L), ∑ x : T2 L,
          sitePairs l Y x (x + ee a) (amp sg f Y x) :=
        Finset.sum_comm
      _ ≤ ∑ _a : Fin 2, B * (l : ℝ) ^ 2 * X :=
        Finset.sum_le_sum fun a _ => hp a
      _ = (2 * B) * (l : ℝ) ^ 2 * X := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num <;> ring
      _ ≤ C * (l : ℝ) ^ 2 * X :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCB (pow_nonneg hlR _)) hX
  · have hn2 :
        n * n ≤ ((9 : ℝ) ^ 2 * (l : ℝ) ^ 2) *
          ((9 : ℝ) ^ 2 * (l : ℝ) ^ 2) :=
      mul_le_mul hcard hcard hn hbox
    calc
      _ ≤ ∑ Y : Finset (T2 L), ∑ x : T2 L,
          ∑ i : marks_offsets l, ∑ i' : marks_offsets l,
            marks_loopTerm Y x (marks_offset l i) (marks_offset l i')
              (amp sg f Y x) :=
        Finset.sum_le_sum fun Y _ =>
          Finset.sum_le_sum fun x _ =>
            marks_near_offset_sum l Y x (amp sg f Y x)
      _ = ∑ i : marks_offsets l, ∑ i' : marks_offsets l,
          ∑ Y : Finset (T2 L), ∑ x : T2 L,
            marks_loopTerm Y x (marks_offset l i) (marks_offset l i')
              (amp sg f Y x) := by
        rw [marks_sum_rotate]
        apply Finset.sum_congr rfl
        intro i _
        exact marks_sum_rotate _
      _ ≤ ∑ _i : marks_offsets l, ∑ _i' : marks_offsets l, 16 * A * X :=
        Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun i' _ =>
            hterm (marks_offset l i) (marks_offset l i')
              (marks_offset_bound l i) (marks_offset_bound l i')
      _ = (n * n) * (16 * A * X) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [n]
        ring
      _ ≤ (((9 : ℝ) ^ 2 * (l : ℝ) ^ 2) *
          ((9 : ℝ) ^ 2 * (l : ℝ) ^ 2)) * (16 * A * X) :=
        mul_le_mul_of_nonneg_right hn2 hbase
      _ = (16 * A * 9 ^ 4) * (l : ℝ) ^ 4 * X := by ring
      _ ≤ C * (l : ℝ) ^ 4 * X :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCN (pow_nonneg hlR _)) hX

private lemma marks_loop_remainders (hloop : LoopBound 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ)
        (sg : T2 L → T2 L → ℝ)
        (f : Finset (T2 L) → Cfg (T2 L) → ℂ),
        5 ≤ l → C * l ≤ L → IsSignRule sg →
        (∀ X, Dummy X (f X)) →
        (∑ Y : Finset (T2 L), ∑ a, ∑ x,
          marks_bondError l κ Y (amp sg f Y) a x) ≤
          C * ((κ ^ 2 + 1 / (l : ℝ) ^ 2) * (l : ℝ) ^ 2 * kinSum sg f +
            holeSum sg f / (l : ℝ) ^ 4) := by
  obtain ⟨D, hD, hpair⟩ := marks_loop_pair_sums hloop
  let C : ℝ := 3 * D + 4
  have hC : 0 < C := by
    dsimp [C]
    linarith
  have hDC : D ≤ C := by
    dsimp [C]
    linarith
  have h4DC : 3 * D ≤ C := by
    dsimp [C]
    linarith
  have h3C : (2 : ℝ) ≤ C := by
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro L _ l κ sg f hl hL hsg hf
  have hlpos : (0 : ℝ) < (l : ℝ) := by
    exact_mod_cast (show 0 < l by omega)
  have hDL : D * (l : ℝ) ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right hDC hlpos.le).trans hL
  obtain ⟨hs₀, hn₀⟩ := hpair L l sg f hl hDL hsg hf
  let S : ℝ := ∑ Y : Finset (T2 L), ∑ a, ∑ x,
    sitePairs l Y x (x + ee a) (amp sg f Y x)
  let N : ℝ := ∑ Y : Finset (T2 L), ∑ x,
    nearPairs l Y x (amp sg f Y x)
  let T : ℝ := (l : ℝ) ^ 2 * kinSum sg f
  let Z : ℝ := holeSum sg f / (l : ℝ) ^ 4
  let K : ℝ := κ ^ 2 + 1 / (l : ℝ) ^ 2
  change S ≤ D * (l : ℝ) ^ 2 * T at hs₀
  change N ≤ D * (l : ℝ) ^ 4 * T at hn₀
  have hT : 0 ≤ T := by
    dsimp [T]
    exact mul_nonneg (sq_nonneg _) (marks_kin_nonneg sg f)
  have hZ : 0 ≤ Z := by
    dsimp [Z]
    exact div_nonneg (marks_hole_nonneg sg f) (by positivity)
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hs : S / (l : ℝ) ^ 2 ≤ D * T := by
    calc
      S / (l : ℝ) ^ 2 ≤ (D * (l : ℝ) ^ 2 * T) / (l : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hs₀ (by positivity)
      _ = D * T := by
        field_simp [ne_of_gt hlpos] <;> ring
  have hn : N / (l : ℝ) ^ 4 ≤ D * T := by
    calc
      N / (l : ℝ) ^ 4 ≤ (D * (l : ℝ) ^ 4 * T) / (l : ℝ) ^ 4 :=
        div_le_div_of_nonneg_right hn₀ (by positivity)
      _ = D * T := by
        field_simp [ne_of_gt hlpos] <;> ring
  have hsn : S / (l : ℝ) ^ 2 + 2 * N / (l : ℝ) ^ 4 ≤ 3 * D * T := by
    calc
      _ = S / (l : ℝ) ^ 2 + 2 * (N / (l : ℝ) ^ 4) := by ring
      _ ≤ D * T + 2 * (D * T) :=
        add_le_add hs (mul_le_mul_of_nonneg_left hn (by norm_num))
      _ = 3 * D * T := by ring
  have hnear3 :
      (∑ Y : Finset (T2 L), ∑ _a : Fin 2, ∑ x,
        nearPairs l Y x (amp sg f Y x)) = 2 * N := by
    dsimp only [N]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
    norm_num
  have hnorm3 :
      (∑ Y : Finset (T2 L), ∑ _a : Fin 2, ∑ x,
        sqn (amp sg f Y x)) = 2 * holeSum sg f := by
    unfold holeSum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
    norm_num
  have hlinear :
      (∑ Y : Finset (T2 L), ∑ a, ∑ x,
        marks_bondError l κ Y (amp sg f Y) a x) =
      K * (S / (l : ℝ) ^ 2 +
        (∑ Y : Finset (T2 L), ∑ _a : Fin 2, ∑ x,
          nearPairs l Y x (amp sg f Y x)) / (l : ℝ) ^ 4) +
        (∑ Y : Finset (T2 L), ∑ _a : Fin 2, ∑ x,
          sqn (amp sg f Y x)) / (l : ℝ) ^ 4 := by
    dsimp only [marks_bondError, K, S]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] <;>
      ring
  have hid :
      (∑ Y : Finset (T2 L), ∑ a, ∑ x,
        marks_bondError l κ Y (amp sg f Y) a x) =
      K * (S / (l : ℝ) ^ 2 + 2 * N / (l : ℝ) ^ 4) + 2 * Z := by
    rw [hlinear, hnear3, hnorm3]
    dsimp only [Z]
    ring
  calc
    _ = K * (S / (l : ℝ) ^ 2 + 2 * N / (l : ℝ) ^ 4) + 2 * Z := hid
    _ ≤ K * (3 * D * T) + 2 * Z :=
      add_le_add (mul_le_mul_of_nonneg_left hsn hK) le_rfl
    _ = (3 * D) * (K * T) + 2 * Z := by ring
    _ ≤ C * (K * T) + C * Z :=
      add_le_add
        (mul_le_mul_of_nonneg_right h4DC (mul_nonneg hK hT))
        (mul_le_mul_of_nonneg_right h3C hZ)
    _ = C * (K * T + Z) := by ring
    _ = _ := by
      dsimp only [K, T, Z]
      ring

private lemma marks_first_part (hloop : LoopBound 2) (htwo : TwoHoleBound 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ)
        (sg : T2 L → T2 L → ℝ)
        (f : Finset (T2 L) → Cfg (T2 L) → ℂ),
        5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 → IsSignRule sg →
        (∀ X, Dummy X (f X)) → ∀ v : T2 L,
        (∑ Y : Finset (T2 L), ∑ x, ∫ ω,
          (if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - ee a) then
            ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2 else 0) ∂allMeasure _ _) ≤
          C / κ ^ 4 * ((l : ℝ) ^ 2 * kinSum sg f + holeSum sg f / (l : ℝ) ^ 4) := by
  obtain ⟨Cm, hCm, hmark⟩ := marked_site 2 (by norm_num)
  obtain ⟨Cl, hCl, hloops⟩ := reduction_loop_remainders 2 (by norm_num) hloop
  obtain ⟨Ct, hCt, htw⟩ := htwo
  let C : ℝ := 16 + Cl + 4 * Ct + (16 * Ct + Cm * (Cl + 1))
  have hmarkprod : 0 ≤ Cm * (Cl + 1) := by positivity
  have h16C : 16 ≤ C := by dsimp [C]; nlinarith
  have hloopC : Cl ≤ C := by dsimp [C]; nlinarith
  have htwoC : 4 * Ct ≤ C := by dsimp [C]; nlinarith
  have hmarkedC : 16 * Ct + Cm * (Cl + 1) ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, by linarith, ?_⟩
  intro L inst l κ sg f hl hL hκ hκ' hsg hf v
  have h16 : 16 * l ≤ L := by
    have hh : (16 : ℝ) * (l : ℝ) ≤ (L : ℝ) :=
      (mul_le_mul_of_nonneg_right h16C (Nat.cast_nonneg l)).trans hL
    exact_mod_cast hh
  have hloopL : Cl * (l : ℝ) ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right hloopC (Nat.cast_nonneg l)).trans hL
  have htwoL : Ct * ((4 * l : ℕ) : ℝ) ≤ (L : ℝ) := by
    calc
      Ct * ((4 * l : ℕ) : ℝ) = (4 * Ct) * (l : ℝ) := by
        push_cast
        ring
      _ ≤ C * (l : ℝ) :=
        mul_le_mul_of_nonneg_right htwoC (Nat.cast_nonneg l)
      _ ≤ (L : ℝ) := hL
  have hK := marks_kin_nonneg sg f
  have hH := marks_hole_nonneg sg f
  have hPsum := (hloops L l κ sg f hl hloopL hsg hf).2
  let T : ℝ := ∑ Y : Finset (T2 L), ∑ x : T2 L,
    if ∃ z ∈ Y, Near (4 * l) x z then sqn (amp sg f Y x) else 0
  let P : ℝ := ∑ Y : Finset (T2 L), ∑ x,
    reduction_pairError l Y (amp sg f Y) x
  have ht := htw L (4 * l) sg f (by omega) htwoL hsg hf
  have hT : T ≤ 16 * Ct * ((l : ℝ) ^ 2 * kinSum sg f) := by
    calc
      T ≤ Ct * ((4 * l : ℕ) : ℝ) ^ 2 * kinSum sg f := ht
      _ = 16 * Ct * ((l : ℝ) ^ 2 * kinSum sg f) := by
        push_cast
        ring
  have hP : P ≤ Cl * ((l : ℝ) ^ 2 * kinSum sg f) := by
    simpa only [mul_assoc] using hPsum
  have hκ4 : 0 < κ ^ 4 := pow_pos hκ _
  have hκ4' : κ ^ 4 ≤ 1 := pow_le_one₀ hκ.le hκ'
  have hm (Y : Finset (T2 L)) (x : T2 L) :
      (∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨
          droppedBond l v κ ω Y a (x - ee a) then
        ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2 else 0)
        ∂allMeasure _ _) ≤
      (if ∃ z ∈ Y, Near (4 * l) x z then sqn (amp sg f Y x) else 0) +
        Cm / κ ^ 4 *
          (reduction_pairError l Y (amp sg f Y) x +
            sqn (amp sg f Y x) / (l : ℝ) ^ (2 * 2)) := by
    simpa only [reduction_pairError] using
      (hmark L l v κ Y (amp sg f Y) x hl h16 hκ hκ' (marks_amp_hole sg f hf Y)).2
  calc
    _ ≤ ∑ Y : Finset (T2 L), ∑ x,
        ((if ∃ z ∈ Y, Near (4 * l) x z then sqn (amp sg f Y x) else 0) +
          Cm / κ ^ 4 *
            (reduction_pairError l Y (amp sg f Y) x +
              sqn (amp sg f Y x) / (l : ℝ) ^ (2 * 2))) :=
      Finset.sum_le_sum fun Y _ =>
        Finset.sum_le_sum fun x _ => hm Y x
    _ = T + Cm / κ ^ 4 *
        (P + holeSum sg f / (l : ℝ) ^ (2 * 2)) := by
      simp only [T, P, holeSum, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum, Finset.sum_div]
    _ ≤ C / κ ^ 4 *
        ((l : ℝ) ^ 2 * kinSum sg f +
          holeSum sg f / (l : ℝ) ^ (2 * 2)) :=
      reduction_marked_arithmetic T P
        ((l : ℝ) ^ 2 * kinSum sg f)
        (holeSum sg f / (l : ℝ) ^ (2 * 2))
        Ct Cl Cm (κ ^ 4) C
        hCt.le hCl.le hCm.le
        (mul_nonneg (sq_nonneg (l : ℝ)) hK)
        (div_nonneg hH (pow_nonneg (Nat.cast_nonneg l) _))
        hκ4 hκ4' hT hP hmarkedC

private lemma marks_tail_integrable {L : ℕ} [NeZero L]
    (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (hg : IsHoleFamily Y g) (x i : T2 L) (t : ℝ) :
    Integrable (fun ω : T2 L → Label (T2 L) =>
      if t < ((ω i).2.card : ℝ) then ‖amplAt l v Y g ω x‖ ^ 2 else 0) (allMeasure _ _) := by
  have h := (integral_ampl (cellIdx l v) (insert x Y) (g x) (hg.2 x)).1
  have hc : Measurable (fun B : Finset (T2 L) => (B.card : ℝ)) := fun s _ => trivial
  have hm : Measurable (fun ω : T2 L → Label (T2 L) => ((ω i).2.card : ℝ)) :=
    hc.comp (measurable_snd.comp (measurable_pi_apply i))
  have hs : MeasurableSet {ω : T2 L → Label (T2 L) | t < ((ω i).2.card : ℝ)} :=
    measurableSet_lt measurable_const hm
  refine (h.indicator hs).congr (ae_of_all _ fun ω => ?_)
  by_cases hω : t < ((ω i).2.card : ℝ)
  · rw [Set.indicator_of_mem (show ω ∈ {ω : T2 L → Label (T2 L) | t < ((ω i).2.card : ℝ)} from hω)]
    exact (if_pos hω).symm
  · rw [Set.indicator_of_notMem (show ω ∉ {ω : T2 L → Label (T2 L) | t < ((ω i).2.card : ℝ)} from hω)]
    exact (if_neg hω).symm

private def marks_tail {L : ℕ} [NeZero L] (l : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (z x : T2 L) (ω : T2 L → Label (T2 L)) : ℝ :=
  if ∃ η : T2 L → Label (T2 L), weakBond l v κ η Y a z then
    (if κ ^ 2 * (l : ℝ) < ((ω (cellIdx l v z)).2.card : ℝ) then ‖amplAt l v Y g ω x‖ ^ 2 else 0) +
    (if κ ^ 2 * (l : ℝ) < ((ω (cellIdx l v (z + ee a))).2.card : ℝ) then ‖amplAt l v Y g ω x‖ ^ 2 else 0)
  else 0

private lemma marks_tail_nonneg {L : ℕ} [NeZero L] (l : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (z x : T2 L) (ω : T2 L → Label (T2 L)) :
    0 ≤ marks_tail l κ v Y g a z x ω := by
  unfold marks_tail
  split_ifs <;> positivity

private lemma marks_tail_bound {L : ℕ} [NeZero L] (l : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (z x : T2 L)
    (hl : 5 ≤ l) (hL : l ≤ L) (hκ : 0 < κ) (hg : IsHoleFamily Y g)
    (hx : x = z ∨ x = z + ee a) :
    Integrable (marks_tail l κ v Y g a z x) (allMeasure _ _) ∧
    (∫ ω, marks_tail l κ v Y g a z x ω ∂allMeasure _ _) ≤
      if cellIdx l v z = cellIdx l v (z + ee a) then 0 else
        8 / (κ ^ 2 * (l : ℝ) ^ 3) * nearPairs l Y x (g x) := by
  have hn := marks_near_nonneg l Y x (g x)
  have hpos : 0 ≤ 8 / (κ ^ 2 * (l : ℝ) ^ 3) * nearPairs l Y x (g x) := by positivity
  by_cases hw : ∃ η : T2 L → Label (T2 L), weakBond l v κ η Y a z
  · have e : marks_tail l κ v Y g a z x = fun ω =>
        (if κ ^ 2 * (l : ℝ) < ((ω (cellIdx l v z)).2.card : ℝ) then ‖amplAt l v Y g ω x‖ ^ 2 else 0) +
        (if κ ^ 2 * (l : ℝ) < ((ω (cellIdx l v (z + ee a))).2.card : ℝ) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) := by
      funext ω
      exact if_pos hw
    have i1 := marks_tail_integrable l v Y g hg x (cellIdx l v z) (κ ^ 2 * (l : ℝ))
    have i2 := marks_tail_integrable l v Y g hg x (cellIdx l v (z + ee a)) (κ ^ 2 * (l : ℝ))
    have b1 := marks_oldweak_cell_tail l κ v Y g a z x z hl hL hκ hg hx (Or.inl rfl) hw
    have b2 := marks_oldweak_cell_tail l κ v Y g a z x (z + ee a) hl hL hκ hg hx (Or.inr rfl) hw
    obtain ⟨η, hη⟩ := hw
    rw [e, if_neg hη.1]
    refine ⟨i1.add i2, ?_⟩
    rw [integral_add i1 i2]
    refine (add_le_add b1 b2).trans (le_of_eq ?_)
    ring
  · have e : marks_tail l κ v Y g a z x = fun _ => 0 := by
      funext ω
      exact if_neg hw
    rw [e]
    refine ⟨integrable_zero _ _ _, ?_⟩
    rw [integral_zero]
    split_ifs
    · exact le_rfl
    · exact hpos

private lemma marks_marked_point {L : ℕ} [NeZero L] (b l : ℕ) (κ : ℝ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (x : T2 L)
    (hl : 5 ≤ l) (hL : l ≤ L) (hκ : 0 < κ) (hg : IsHoleFamily Y g)
    (hi : Integrable (fun ω => if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - ee a) then
      ‖amplAt l v Y g ω x‖ ^ 2 else 0) (allMeasure _ _)) :
    (∫ ω, (if Marked b κ l v Y ω x then ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _) ≤
      (∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - ee a) then
        ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _) +
      ∑ a, ((if cellIdx l v x = cellIdx l v (x + ee a) then 0 else
          8 / (κ ^ 2 * (l : ℝ) ^ 3) * nearPairs l Y x (g x)) +
        (if cellIdx l v (x - ee a) = cellIdx l v (x - ee a + ee a) then 0 else
          8 / (κ ^ 2 * (l : ℝ) ^ 3) * nearPairs l Y x (g x))) := by
  have t1 := fun a => marks_tail_bound l κ v Y g a x x hl hL hκ hg (Or.inl rfl)
  have t2 := fun a => marks_tail_bound l κ v Y g a (x - ee a) x hl hL hκ hg
    (Or.inr (sub_add_cancel x (ee a)).symm)
  have hs : ∀ a, Integrable (fun ω => marks_tail l κ v Y g a x x ω + marks_tail l κ v Y g a (x - ee a) x ω)
      (allMeasure _ _) := fun a => (t1 a).1.add (t2 a).1
  have hS : Integrable (fun ω => ∑ a, (marks_tail l κ v Y g a x x ω + marks_tail l κ v Y g a (x - ee a) x ω))
      (allMeasure _ _) := integrable_finsetSum _ fun a _ => hs a
  have hn : ∀ ω a, 0 ≤ marks_tail l κ v Y g a x x ω + marks_tail l κ v Y g a (x - ee a) x ω :=
    fun ω a => add_nonneg (marks_tail_nonneg _ _ _ _ _ _ _ _ _) (marks_tail_nonneg _ _ _ _ _ _ _ _ _)
  have hn' : ∀ ω, 0 ≤ ∑ a, (marks_tail l κ v Y g a x x ω + marks_tail l κ v Y g a (x - ee a) x ω) :=
    fun ω => Finset.sum_nonneg fun a _ => hn ω a
  calc
    _ ≤ ∫ ω, ((if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - ee a) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) +
        ∑ a, (marks_tail l κ v Y g a x x ω + marks_tail l κ v Y g a (x - ee a) x ω)) ∂allMeasure _ _ := by
      apply marks_integral_le
      · intro ω
        split_ifs <;> positivity
      · exact hi.add hS
      · intro ω
        have hsq : 0 ≤ ‖amplAt l v Y g ω x‖ ^ 2 := sq_nonneg _
        have hD : 0 ≤ (if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - ee a) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) := by split_ifs <;> positivity
        by_cases hm : Marked b κ l v Y ω x
        · rw [if_pos hm]
          rcases marks_marked_split b κ l v Y ω x hm with hd | ⟨a, ha⟩
          · rw [if_pos hd]
            exact le_add_of_nonneg_right (hn' ω)
          · have hle : ‖amplAt l v Y g ω x‖ ^ 2 ≤
                marks_tail l κ v Y g a x x ω + marks_tail l κ v Y g a (x - ee a) x ω := by
              rcases ha with ⟨hw, hc⟩ | ⟨hw, hc⟩
              · have h1 : ‖amplAt l v Y g ω x‖ ^ 2 ≤ marks_tail l κ v Y g a x x ω := by
                  unfold marks_tail
                  rw [if_pos ⟨ω, hw⟩]
                  rcases hc with hc | hc
                  · rw [if_pos hc]
                    exact le_add_of_nonneg_right (by split_ifs <;> positivity)
                  · rw [if_pos hc]
                    exact le_add_of_nonneg_left (by split_ifs <;> positivity)
                exact h1.trans (le_add_of_nonneg_right (marks_tail_nonneg _ _ _ _ _ _ _ _ _))
              · have h1 : ‖amplAt l v Y g ω x‖ ^ 2 ≤ marks_tail l κ v Y g a (x - ee a) x ω := by
                  unfold marks_tail
                  rw [if_pos ⟨ω, hw⟩, sub_add_cancel]
                  rcases hc with hc | hc
                  · rw [if_pos hc]
                    exact le_add_of_nonneg_right (by split_ifs <;> positivity)
                  · rw [if_pos hc]
                    exact le_add_of_nonneg_left (by split_ifs <;> positivity)
                exact h1.trans (le_add_of_nonneg_left (marks_tail_nonneg _ _ _ _ _ _ _ _ _))
            exact (hle.trans (Finset.single_le_sum (fun a _ => hn ω a) (Finset.mem_univ a))).trans
              (le_add_of_nonneg_left hD)
        · rw [if_neg hm]
          exact add_nonneg hD (hn' ω)
    _ = (∫ ω, (if ∃ a, droppedBond l v κ ω Y a x ∨ droppedBond l v κ ω Y a (x - ee a) then
          ‖amplAt l v Y g ω x‖ ^ 2 else 0) ∂allMeasure _ _) +
        ∑ a, ((∫ ω, marks_tail l κ v Y g a x x ω ∂allMeasure _ _) +
          ∫ ω, marks_tail l κ v Y g a (x - ee a) x ω ∂allMeasure _ _) := by
      rw [integral_add hi hS, integral_finsetSum _ fun a _ => hs a]
      congr 1
      exact Finset.sum_congr rfl fun a _ => integral_add (t1 a).1 (t2 a).1
    _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun a _ => add_le_add (t1 a).2 (t2 a).2)

private lemma marks_shift_sum {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (a : Fin 2) (N : T2 L → ℝ) :
    (∑ x, if cellIdx l v (x - ee a) = cellIdx l v (x - ee a + ee a) then 0 else N x) =
      ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then 0 else N (x + ee a) := by
  refine (Equiv.sum_comp (Equiv.addRight (ee a : T2 L)) (fun x =>
    if cellIdx l v (x - ee a) = cellIdx l v (x - ee a + ee a) then 0 else N x)).symm.trans
    (Finset.sum_congr rfl fun z _ => ?_)
  have e : (Equiv.addRight (ee a : T2 L)) z - ee a = z := add_sub_cancel_right z (ee a)
  beta_reduce
  rw [e]
  rfl

private lemma marks_marked_average (hloop : LoopBound 2) (htwo : TwoHoleBound 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ)
        (sg : T2 L → T2 L → ℝ)
        (f : Finset (T2 L) → Cfg (T2 L) → ℂ),
        5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 / 8 → IsSignRule sg →
        (∀ X, Dummy X (f X)) →
        ∃ M : T2 L → ℝ,
          (∀ v, 0 ≤ M v) ∧
          (∑ v, M v) ≤ (Fintype.card (T2 L) : ℝ) *
            (C / κ ^ 2 * ((l : ℝ) ^ 2 * kinSum sg f)) ∧
          ∀ (v : T2 L) (b : ℕ),
            (∑ Y : Finset (T2 L), ∑ x, ∫ ω,
              (if Marked b κ l v Y ω x then
                ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2 else 0)
                ∂allMeasure _ _) ≤
              C / κ ^ 4 *
                ((l : ℝ) ^ 2 * kinSum sg f + holeSum sg f / (l : ℝ) ^ 4) +
                M v := by
  obtain ⟨C₁, hC₁, hfirst⟩ := marks_first_part hloop htwo
  obtain ⟨D, hD, hpair⟩ := marks_loop_pair_sums hloop
  obtain ⟨Cm, hCm, hmark⟩ := marked_site 2 (by norm_num)
  refine ⟨C₁ + 48 * D + 16, by positivity, ?_⟩
  intro L _ l κ sg f hl hL hκ hκ' hsg hf
  have hlpos : (0 : ℝ) < (l : ℝ) := by
    exact_mod_cast (show 0 < l by omega)
  have hL₁ : C₁ * (l : ℝ) ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith) hlpos.le).trans hL
  have hL₂ : D * (l : ℝ) ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith) hlpos.le).trans hL
  have h16 : 16 * l ≤ L := by
    have hh : (16 : ℝ) * (l : ℝ) ≤ (L : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith) hlpos.le).trans hL
    exact_mod_cast hh
  have hκ1 : κ ≤ 1 := by linarith
  have hK := marks_kin_nonneg sg f
  have hH := marks_hole_nonneg sg f
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 8 / (κ ^ 2 * (l : ℝ) ^ 3) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨N, hN⟩ : ∃ N : Finset (T2 L) → T2 L → ℝ, N = fun Y x => c * nearPairs l Y x (amp sg f Y x) := ⟨_, rfl⟩
  have hN0 : ∀ Y x, 0 ≤ N Y x := fun Y x => by
    rw [hN]
    exact mul_nonneg hc0 (marks_near_nonneg l Y x _)
  have hNsum : (∑ Y : Finset (T2 L), ∑ x, N Y x) ≤ 8 * D / κ ^ 2 * (l : ℝ) * ((l : ℝ) ^ 2 * kinSum sg f) := by
    have h1 := (hpair L l sg f hl hL₂ hsg hf).2
    calc
      _ = c * ∑ Y : Finset (T2 L), ∑ x, nearPairs l Y x (amp sg f Y x) := by
        rw [hN]
        simp only [Finset.mul_sum]
      _ ≤ c * (D * (l : ℝ) ^ 4 * ((l : ℝ) ^ 2 * kinSum sg f)) := mul_le_mul_of_nonneg_left h1 hc0
      _ = _ := by
        rw [hc]
        field_simp
  refine ⟨fun v => ∑ Y : Finset (T2 L), ∑ a, ∑ x,
    if cellIdx l v x = cellIdx l v (x + ee a) then 0 else N Y x + N Y (x + ee a), ?_, ?_, ?_⟩
  · intro v
    refine Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hN0 _ _) (hN0 _ _)
  · refine (marks_wall_sum l (by omega) (by omega) (fun Y a x => N Y x + N Y (x + ee a))
      (fun Y a x => add_nonneg (hN0 _ _) (hN0 _ _))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hsum : (∑ Y : Finset (T2 L), ∑ a : Fin 2, ∑ x, (N Y x + N Y (x + ee a))) =
        4 * ∑ Y : Finset (T2 L), ∑ x, N Y x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y _ => ?_
      have h1 : ∀ a : Fin 2, (∑ x, (N Y x + N Y (x + ee a))) = 2 * ∑ x, N Y x := by
        intro a
        have e : (∑ x, N Y (x + ee a)) = ∑ x, N Y x := Equiv.sum_comp (Equiv.addRight (ee a : T2 L)) (N Y)
        rw [Finset.sum_add_distrib, e]
        ring
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring
    rw [hsum, div_le_iff₀ hlpos]
    calc
      _ ≤ 4 * (8 * D / κ ^ 2 * (l : ℝ) * ((l : ℝ) ^ 2 * kinSum sg f)) :=
        mul_le_mul_of_nonneg_left hNsum (by norm_num)
      _ = 32 * D / κ ^ 2 * ((l : ℝ) ^ 2 * kinSum sg f) * (l : ℝ) := by ring
      _ ≤ (C₁ + 48 * D + 16) / κ ^ 2 * ((l : ℝ) ^ 2 * kinSum sg f) * (l : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hlpos.le
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · intro v b
    have hp : ∀ (Y : Finset (T2 L)) (x : T2 L), _ := fun Y x =>
      marks_marked_point b l κ v Y (amp sg f Y) x hl (by omega) hκ (marks_amp_hole sg f hf Y)
        (hmark L l v κ Y (amp sg f Y) x hl h16 hκ hκ1 (marks_amp_hole sg f hf Y)).1
    refine (Finset.sum_le_sum fun Y _ => Finset.sum_le_sum fun x _ => hp Y x).trans ?_
    simp only [Finset.sum_add_distrib]
    have h1 := hfirst L l κ sg f hl hL₁ hκ hκ1 hsg hf v
    have h2 : C₁ / κ ^ 4 * ((l : ℝ) ^ 2 * kinSum sg f + holeSum sg f / (l : ℝ) ^ 4) ≤
        (C₁ + 48 * D + 16) / κ ^ 4 * ((l : ℝ) ^ 2 * kinSum sg f + holeSum sg f / (l : ℝ) ^ 4) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine add_le_add (h1.trans h2) (le_of_eq ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.sum_comm (s := (Finset.univ : Finset (T2 L)))
      (t := (Finset.univ : Finset (Fin 2))) (f := fun x a => if cellIdx l v (x - ee a) = cellIdx l v (x - ee a + ee a) then 0
        else 8 / (κ ^ 2 * (l : ℝ) ^ 3) * nearPairs l Y x (amp sg f Y x)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h3 := marks_shift_sum l v a (N Y)
    have h4 : ∀ x, 8 / (κ ^ 2 * (l : ℝ) ^ 3) * nearPairs l Y x (amp sg f Y x) = N Y x := fun x => by
      rw [hN, hc]
    simp only [h4]
    rw [h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · exact add_zero _
    · rfl

private lemma marks_weak_average (hloop : LoopBound 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ)
        (sg : T2 L → T2 L → ℝ)
        (f : Finset (T2 L) → Cfg (T2 L) → ℂ),
        5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 / 8 → IsSignRule sg →
        (∀ X, Dummy X (f X)) →
        ∃ W : T2 L → ℝ,
          (∀ v, 0 ≤ W v) ∧
          (∑ v, W v) ≤ (Fintype.card (T2 L) : ℝ) *
            (C / l * ((κ ^ 2 + 1 / (l : ℝ) ^ 2) *
              (l : ℝ) ^ 2 * kinSum sg f + holeSum sg f / (l : ℝ) ^ 4)) ∧
          ∀ v : T2 L,
            (∑ Y : Finset (T2 L), ∑ a, ∑ x, ∫ ω,
              (if WeakB (2 * κ) l v Y ω a x then
                ‖amplAt l v Y (amp sg f Y) ω (x + ee a) -
                  bondPhase l v ω a x * amplAt l v Y (amp sg f Y) ω x‖ ^ 2
                else 0) ∂allMeasure _ _) ≤
              2 * (∑ Y : Finset (T2 L), ∑ a, ∑ x,
                if cellIdx l v x = cellIdx l v (x + ee a) then 0
                else sqn (hopVec (amp sg f Y) a x)) + W v := by
  obtain ⟨C₀, hC₀, hrem⟩ := marks_loop_remainders hloop
  obtain ⟨Cᵦ, hCᵦ, hbond⟩ := weak_bond 2 (by norm_num)
  let C : ℝ := 16 + C₀ + 4 * Cᵦ * C₀
  have hprod : 0 < 4 * Cᵦ * C₀ := by positivity
  have hC : 0 < C := by
    dsimp [C]
    linarith
  have hC₀C : C₀ ≤ C := by
    dsimp [C]
    linarith
  have h16C : (16 : ℝ) ≤ C := by
    dsimp [C]
    linarith
  have hprodC : 4 * Cᵦ * C₀ ≤ C := by
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro L _ l κ sg f hl hL hκ hκ' hsg hf
  have hlR : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  have hL₀ : C₀ * (l : ℝ) ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right hC₀C hlR).trans hL
  have hL16 : 16 * l ≤ L := by
    have hh : (16 : ℝ) * (l : ℝ) ≤ (L : ℝ) :=
      (mul_le_mul_of_nonneg_right h16C hlR).trans hL
    exact_mod_cast hh
  have hl1 : 1 ≤ l := by omega
  have hlL : l ≤ L := by omega
  have hL2 : 2 * l ≤ L := by omega
  let R : ℝ :=
    (κ ^ 2 + 1 / (l : ℝ) ^ 2) * (l : ℝ) ^ 2 * kinSum sg f +
      holeSum sg f / (l : ℝ) ^ 4
  have hR : 0 ≤ R := by
    have hk := marks_kin_nonneg sg f
    have hh := marks_hole_nonneg sg f
    dsimp [R]
    positivity
  have hr :
      (∑ Y : Finset (T2 L), ∑ a, ∑ x,
        marks_bondError l κ Y (amp sg f Y) a x) ≤ C₀ * R :=
    hrem L l κ sg f hl hL₀ hsg hf
  let E : T2 L → ℝ := fun v =>
    ∑ Y : Finset (T2 L), ∑ a, ∑ x,
      if cellIdx l v x = cellIdx l v (x + ee a) then 0
      else marks_bondError l κ Y (amp sg f Y) a x
  let W : T2 L → ℝ := fun v => (4 * Cᵦ) * E v
  have hE : ∀ v, 0 ≤ E v := by
    intro v
    dsimp [E]
    apply Finset.sum_nonneg
    intro Y _
    apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro x _
    split_ifs
    · exact le_rfl
    · exact marks_bondError_nonneg l κ Y (amp sg f Y) a x
  have hpoint (v : T2 L) (Y : Finset (T2 L)) (a : Fin 2) (x : T2 L) :
      (∫ ω, (if WeakB (2 * κ) l v Y ω a x then
        ‖amplAt l v Y (amp sg f Y) ω (x + ee a) -
          bondPhase l v ω a x * amplAt l v Y (amp sg f Y) ω x‖ ^ 2
        else 0) ∂allMeasure _ _) ≤
      2 * (if cellIdx l v x = cellIdx l v (x + ee a) then 0
        else sqn (hopVec (amp sg f Y) a x)) +
      (4 * Cᵦ) * (if cellIdx l v x = cellIdx l v (x + ee a) then 0
        else marks_bondError l κ Y (amp sg f Y) a x) := by
    obtain ⟨hwi, hwb⟩ :=
      hbond L l v (2 * κ) Y (amp sg f Y) a x hl hL16
        (by linarith) (by linarith) (marks_amp_hole sg f hf Y)
    have hsmall :
        (∫ ω, (if WeakB (2 * κ) l v Y ω a x then
          ‖amplAt l v Y (amp sg f Y) ω (x + ee a) -
            bondPhase l v ω a x * amplAt l v Y (amp sg f Y) ω x‖ ^ 2
          else 0) ∂allMeasure _ _) ≤
        ∫ ω, (if weakBond l v (2 * κ) ω Y a x then
          ‖amplAt l v Y (amp sg f Y) ω (x + ee a) -
            bondPhase l v ω a x * amplAt l v Y (amp sg f Y) ω x‖ ^ 2
          else 0) ∂allMeasure _ _ := by
      apply marks_integral_le
      · intro ω
        split_ifs <;> positivity
      · exact hwi
      · intro ω
        by_cases hw : WeakB (2 * κ) l v Y ω a x
        · have ho := marks_weakB_old (2 * κ) l v Y ω a x hl1 hlL
            (by linarith) (by linarith) hw
          simp only [if_pos hw, if_pos ho]
          exact le_rfl
        · simp only [if_neg hw]
          split_ifs <;> positivity
    apply hsmall.trans
    apply hwb.trans
    by_cases hc : cellIdx l v x = cellIdx l v (x + ee a)
    · simp [hc]
    · simp only [if_neg hc]
      change
        2 * sqn (hopVec (amp sg f Y) a x) +
            Cᵦ * marks_bondError l (2 * κ) Y (amp sg f Y) a x ≤
          2 * sqn (hopVec (amp sg f Y) a x) +
            (4 * Cᵦ) * marks_bondError l κ Y (amp sg f Y) a x
      apply add_le_add le_rfl
      calc
        Cᵦ * marks_bondError l (2 * κ) Y (amp sg f Y) a x ≤
            Cᵦ * (4 * marks_bondError l κ Y (amp sg f Y) a x) :=
          mul_le_mul_of_nonneg_left
            (marks_bondError_scale l κ Y (amp sg f Y) a x) hCᵦ.le
        _ = _ := by ring
  refine ⟨W, ?_, ?_, ?_⟩
  · intro v
    dsimp [W]
    exact mul_nonneg (by positivity) (hE v)
  · change (∑ v, W v) ≤ (Fintype.card (T2 L) : ℝ) * (C / (l : ℝ) * R)
    have havg :
        (∑ v, E v) ≤ (Fintype.card (T2 L) : ℝ) *
          ((∑ Y : Finset (T2 L), ∑ a, ∑ x,
            marks_bondError l κ Y (amp sg f Y) a x) / (l : ℝ)) := by
      exact marks_wall_sum l hl1 hL2
        (fun Y a x => marks_bondError l κ Y (amp sg f Y) a x)
        (fun Y a x => marks_bondError_nonneg l κ Y (amp sg f Y) a x)
    calc
      (∑ v, W v) = (4 * Cᵦ) * (∑ v, E v) := by
        simp only [W, Finset.mul_sum]
      _ ≤ (4 * Cᵦ) * ((Fintype.card (T2 L) : ℝ) *
          ((∑ Y : Finset (T2 L), ∑ a, ∑ x,
            marks_bondError l κ Y (amp sg f Y) a x) / (l : ℝ))) :=
        mul_le_mul_of_nonneg_left havg (by positivity)
      _ ≤ (4 * Cᵦ) * ((Fintype.card (T2 L) : ℝ) *
          ((C₀ * R) / (l : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact div_le_div_of_nonneg_right hr hlR
      _ = (Fintype.card (T2 L) : ℝ) *
          ((4 * Cᵦ * C₀) / (l : ℝ) * R) := by ring
      _ ≤ (Fintype.card (T2 L) : ℝ) * (C / (l : ℝ) * R) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hprodC hlR) hR)
          (Nat.cast_nonneg _)
  · intro v
    calc
      _ ≤ ∑ Y : Finset (T2 L), ∑ a, ∑ x,
          (2 * (if cellIdx l v x = cellIdx l v (x + ee a) then 0
              else sqn (hopVec (amp sg f Y) a x)) +
            (4 * Cᵦ) * (if cellIdx l v x = cellIdx l v (x + ee a) then 0
              else marks_bondError l κ Y (amp sg f Y) a x)) := by
        apply Finset.sum_le_sum
        intro Y _
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro x _
        exact hpoint v Y a x
      _ = _ := by
        simp only [W, E, Finset.sum_add_distrib, Finset.mul_sum]

/-- One index at which three nonnegative quantities are at most three times their means. -/
private lemma marks_choose_three {α : Type*} [Fintype α] [Nonempty α]
    (X : Fin 3 → α → ℝ) (A : Fin 3 → ℝ) (hX : ∀ j i, 0 ≤ X j i)
    (hsum : ∀ j, (∑ i, X j i) ≤ (Fintype.card α : ℝ) * A j) :
    ∃ i, ∀ j, X j i ≤ 3 * A j := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have h0 : ∀ j, 0 ≤ ∑ i, X j i := fun j => Finset.sum_nonneg fun i _ => hX j i
  have hA : ∀ j, 0 ≤ A j := fun j => by
    by_contra h
    have h1 := mul_neg_of_pos_of_neg hcard (not_le.mp h)
    linarith [hsum j, h0 j]
  have hz : ∀ j, A j = 0 → ∀ i, X j i = 0 := fun j hj i => by
    have h1 : X j i ≤ ∑ i, X j i := Finset.single_le_sum (fun i _ => hX j i) (Finset.mem_univ i)
    have h2 := hsum j
    rw [hj, mul_zero] at h2
    exact le_antisymm (h1.trans h2) (hX j i)
  have hscore : (∑ i, ∑ j, X j i / A j) ≤ (Fintype.card α : ℝ) * 3 := by
    rw [Finset.sum_comm]
    have h1 : ∀ j, (∑ i, X j i / A j) ≤ (Fintype.card α : ℝ) := fun j => by
      rw [← Finset.sum_div]
      rcases (hA j).eq_or_lt with h | h
      · rw [← h, div_zero]
        exact hcard.le
      · exact (div_le_iff₀ h).2 (hsum j)
    calc
      _ ≤ ∑ _j : Fin 3, (Fintype.card α : ℝ) := Finset.sum_le_sum fun j _ => h1 j
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  obtain ⟨i, hi⟩ := marks_exists_le_of_sum_le (fun i => ∑ j, X j i / A j) 3 hscore
  refine ⟨i, fun j => ?_⟩
  rcases (hA j).eq_or_lt with h | h
  · rw [hz j h.symm i, ← h, mul_zero]
  · have h1 : X j i / A j ≤ ∑ j, X j i / A j :=
      Finset.single_le_sum (f := fun j => X j i / A j) (fun j _ => div_nonneg (hX j i) (hA j)) (Finset.mem_univ j)
    exact (div_le_iff₀ h).1 (h1.trans hi)

open Classical in
/-- **Proposition A.1.** For a suitable translation `v` of the cells: the weight of the marked sites, for every `b`, and the energy on the
weak bonds, here for the larger class of weak bonds with `2κ` in place of `κ`. A further nonnegative quantity `E v` with a bounded mean over the
translations can be kept small at the same time. -/
theorem prop_A_1 (hloop : LoopBound 2) (htwo : TwoHoleBound 2) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l : ℕ) (κ : ℝ) (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (E : T2 L → ℝ) (B : ℝ),
      5 ≤ l → C * l ≤ L → 0 < κ → κ ≤ 1 / 8 → IsSignRule sg → (∀ X, Dummy X (f X)) → (∀ v, 0 ≤ E v) → ∑ v, E v ≤ (L : ℝ) ^ 2 * B →
      ∃ v : T2 L,
      (∀ b : ℕ, ∑ Y : Finset (T2 L), ∑ x, ∫ ω, (if Marked b κ l v Y ω x then ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2 else 0)
          ∂allMeasure _ _ ≤ C / κ ^ 4 * ((l : ℝ) ^ 2 * kinSum sg f + holeSum sg f / (l : ℝ) ^ 4)) ∧
      ∑ Y : Finset (T2 L), ∑ a, ∑ x, ∫ ω, (if WeakB (2 * κ) l v Y ω a x then
          ‖amplAt l v Y (amp sg f Y) ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y (amp sg f Y) ω x‖ ^ 2 else 0)
          ∂allMeasure _ _ ≤
        2 * ∑ Y : Finset (T2 L), ∑ a, ∑ x, (if cellIdx l v x = cellIdx l v (x + ee a) then 0 else
            sqn (hopVec (amp sg f Y) a x)) +
          C / l * ((κ ^ 2 + 1 / (l : ℝ) ^ 2) * (l : ℝ) ^ 2 * kinSum sg f + holeSum sg f / (l : ℝ) ^ 4) ∧
      E v ≤ C * B := by
  obtain ⟨C₁, hC₁, hmarks⟩ := marks_marked_average hloop htwo
  obtain ⟨C₂, hC₂, hweak⟩ := marks_weak_average hloop
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 4 * (C₁ + C₂ + 1) := ⟨_, rfl⟩
  have hCpos : 0 < C := by linarith
  have hC₁C : C₁ ≤ C := by linarith
  have hC₂C : C₂ ≤ C := by linarith
  have h4C₁ : 4 * C₁ ≤ C := by linarith
  have h3C₂ : 3 * C₂ ≤ C := by linarith
  refine ⟨C, hCpos, ?_⟩
  intro L _ l κ sg f E B hl hL hκ hκ' hsg hf hE hEsum
  have hlpos : (0 : ℝ) < (l : ℝ) := by
    exact_mod_cast (show 0 < l by omega)
  have hlR : (0 : ℝ) ≤ (l : ℝ) := le_of_lt hlpos
  have hL₁ : C₁ * (l : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right hC₁C hlR).trans hL
  have hL₂ : C₂ * (l : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right hC₂C hlR).trans hL
  obtain ⟨M, hM, hMsum, hMbound⟩ := hmarks L l κ sg f hl hL₁ hκ hκ' hsg hf
  obtain ⟨W, hW, hWsum, hWbound⟩ := hweak L l κ sg f hl hL₂ hκ hκ' hsg hf
  have hcard : (Fintype.card (T2 L) : ℝ) = (L : ℝ) ^ 2 := by
    simp [T2, Tor, ZMod.card]
  have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  have hB : 0 ≤ B := by
    by_contra h
    have h1 := mul_neg_of_pos_of_neg hLpos (not_le.mp h)
    have h2 : 0 ≤ ∑ v, E v := Finset.sum_nonneg fun v _ => hE v
    linarith
  let T : ℝ := (l : ℝ) ^ 2 * kinSum sg f
  let Z : ℝ := holeSum sg f / (l : ℝ) ^ 4
  let R : ℝ := (κ ^ 2 + 1 / (l : ℝ) ^ 2) * T + Z
  have hT : 0 ≤ T := mul_nonneg (sq_nonneg _) (marks_kin_nonneg sg f)
  have hZ : 0 ≤ Z := div_nonneg (marks_hole_nonneg sg f) (by positivity)
  have hR : 0 ≤ R := by
    dsimp only [R]
    positivity
  let A₁ : ℝ := C₁ / κ ^ 2 * T
  let A₂ : ℝ := C₂ / (l : ℝ) * R
  have hMsum' : (∑ v, M v) ≤ (Fintype.card (T2 L) : ℝ) * A₁ := by
    simpa only [A₁, T] using hMsum
  have hWsum' : (∑ v, W v) ≤ (Fintype.card (T2 L) : ℝ) * A₂ := by
    simpa only [A₂, R, T, Z, mul_assoc] using hWsum
  have hEsum' : (∑ v, E v) ≤ (Fintype.card (T2 L) : ℝ) * B := by rw [hcard]; exact hEsum
  obtain ⟨v, hv⟩ := marks_choose_three ![M, W, E] ![A₁, A₂, B]
    (by intro j i; fin_cases j; exacts [hM i, hW i, hE i])
    (by intro j; fin_cases j; exacts [hMsum', hWsum', hEsum'])
  have hvM : M v ≤ 3 * A₁ := hv 0
  have hvW : W v ≤ 3 * A₂ := hv 1
  have hvE : E v ≤ 3 * B := hv 2
  refine ⟨v, ?_, ?_, ?_⟩
  · intro b
    calc
      _ ≤ C₁ / κ ^ 4 * (T + Z) + M v := by
        simpa only [T, Z] using hMbound v b
      _ ≤ C₁ / κ ^ 4 * (T + Z) + 3 * A₁ :=
        add_le_add le_rfl hvM
      _ ≤ C / κ ^ 4 * (T + Z) := by
        dsimp only [A₁]
        exact marks_absorb C₁ C κ T Z hC₁.le hT hZ hκ (by linarith) h4C₁
  · have hwerr : W v ≤ C / (l : ℝ) * R := by
      calc
        W v ≤ 3 * A₂ := hvW
        _ = ((3 * C₂) / (l : ℝ)) * R := by
          dsimp only [A₂]
          ring
        _ ≤ (C / (l : ℝ)) * R :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right h3C₂ hlR) hR
    calc
      _ ≤ 2 * (∑ Y : Finset (T2 L), ∑ a, ∑ x,
          if cellIdx l v x = cellIdx l v (x + ee a) then 0
          else sqn (hopVec (amp sg f Y) a x)) + W v := hWbound v
      _ ≤ 2 * (∑ Y : Finset (T2 L), ∑ a, ∑ x,
          if cellIdx l v x = cellIdx l v (x + ee a) then 0
          else sqn (hopVec (amp sg f Y) a x)) + C / (l : ℝ) * R :=
        add_le_add le_rfl hwerr
      _ = _ := by
        dsimp only [R, T, Z]
        ring
  · refine hvE.trans (mul_le_mul_of_nonneg_right ?_ hB)
    linarith

end HubbardPlane
