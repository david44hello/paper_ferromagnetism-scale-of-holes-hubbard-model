-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Wall.Defs
public import HubbardDoping.Body.Reduce
public import HubbardTexture.Angle.Pointwise
public import HubbardTexture.Angle.Assemble

/-! # The energy of the texture (Proposition A.2) -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory

/-- The angle between two directions lies between zero and one. -/
private lemma cellAngle_mem {L : ℕ} (ω : T3 L → Label (T3 L)) (I I' : T3 L) : 0 ≤ cellAngle ω I I' ∧ cellAngle ω I I' ≤ 1 := by
  refine ⟨angle_dir_nonneg _ _ (dirVec_unit _) (dirVec_unit _), ?_⟩
  unfold cellAngle angle
  have := sq_nonneg ‖ip (dirVec (ω I).1) (dirVec (ω I').1)‖
  linarith

private lemma measurable_cellAngle {L : ℕ} [NeZero L] (I I' : T3 L) :
    Measurable fun ω : T3 L → Label (T3 L) => cellAngle ω I I' := by
  have hd : ∀ (J : T3 L) (k : Fin 2), Measurable fun ω : T3 L → Label (T3 L) => dirVec (ω J).1 k := fun J k =>
    (measurable_pi_apply k).comp (measurable_dirVec.comp (measurable_fst.comp (measurable_pi_apply J)))
  unfold cellAngle angle ip dotProduct
  refine measurable_const.sub ((Finset.measurable_sum _ fun k _ => ?_).norm.pow_const 2)
  exact (Complex.continuous_conj.measurable.comp (hd I k)).mul (hd I' k)

private lemma main_measurable_weakWall {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (I I' : T3 L) :
    MeasurableSet {ω : T3 L → Label (T3 L) | WeakWall κ l v Y ω I I'} := by
  have h1 := measurable_flips (L := L) fun B => (∀ z ∈ Y, cellIdx l v z ≠ I ∧ cellIdx l v z ≠ I') ∧
    ((B I).card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2 ∧ ((B I').card : ℝ) ≤ κ ^ 2 * (l : ℝ) ^ 2
  have h2 : MeasurableSet {ω : T3 L → Label (T3 L) | cellAngle ω I I' ≤ κ ^ 2} :=
    measurableSet_le (measurable_cellAngle I I') measurable_const
  convert h1.inter h2 using 1
  ext ω
  simp only [WeakWall, Set.mem_setOf_eq, Set.mem_inter_iff]
  tauto

/-- The potential times the square of an amplitude is integrable. -/
private lemma integrable_potV {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)
    (hg : IsHoleFamily Y g) (a : Fin 3) (x : T3 L) :
    Integrable (fun ω => potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2) (allMeasure _ _) := by
  set I := wallL l v a x
  set I' := nxtCell l I a
  set q : ℝ := (gapLen l I a : ℝ) ^ 2
  have hq : 0 ≤ q := by positivity
  have hm : Measurable fun ω => potV κ l v Y ω a x := by
    unfold potV
    exact Measurable.ite (main_measurable_weakWall κ l v Y I I') ((measurable_cellAngle I I').div_const _) measurable_const
  refine ((integrable_amplAt l v Y g hg x).1.const_mul (1 / q)).mono'
    (hm.mul ((measurable_amplAt l v Y g x).norm.pow_const 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  have hA := cellAngle_mem ω I I'
  have hp : 0 ≤ potV κ l v Y ω a x ∧ potV κ l v Y ω a x ≤ 1 / q := by
    unfold potV
    split_ifs
    · exact ⟨div_nonneg hA.1 hq, div_le_div_of_nonneg_right hA.2 hq⟩
    · exact ⟨le_rfl, by positivity⟩
  rw [Real.norm_of_nonneg (mul_nonneg hp.1 (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right hp.2 (sq_nonneg _)

open Classical in
/-- **Proposition A.2.** The angles between neighbouring cells cost at most the energy `G` of the flipped spins, with the
constant one. The hypothesis on the weak bonds holds for the translation `v` of Proposition A.1. -/
theorem prop_A_2 (hloop : LoopBound 3) (htwo : TwoHoleBound 3) : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C →
    ∀ b : ℕ, 1 ≤ b → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ (l₀ : ℕ) (C' : ℝ), 0 < C' ∧
    ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : T3 L) (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ),
      l₀ ≤ l → C * l ≤ L → IsSignRule sg → (∀ X, Dummy X (f X)) →
      ∑ Y : Finset (T3 L), ∑ a, ∑ x, ∫ ω, (if WeakB (2 * κ) l v Y ω a x then
          ‖amplAt l v Y (amp sg f Y) ω (x + ee a) - bondPhase l v ω a x * amplAt l v Y (amp sg f Y) ω x‖ ^ 2 else 0)
          ∂allMeasure _ _ ≤ κ * l * kinSum sg f + holeSum sg f / (l : ℝ) ^ 5 →
      ∑ Y : Finset (T3 L), ∑ a, ∑ x, ∫ ω, potV κ l v Y ω a x * ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2 ∂allMeasure _ _ ≤
        (1 + C * δ) * ∑ Y : Finset (T3 L), ∫ ω, gradM b l v Y (amp sg f Y) ω ∂allMeasure _ _ +
          C * δ * kinSum sg f + C' / (l : ℝ) ^ 5 * holeSum sg f := by
  obtain ⟨Cp, hCp, hpoint⟩ := texture_pointwise
  obtain ⟨Ce, hCe, herr⟩ := errAll_sum hloop htwo
  set K : ℝ := 2 + Cp + Ce + Cp * Ce with hK
  have hKpos : 0 < K := by positivity
  refine ⟨K, hKpos, ?_⟩
  intro δ hδ hδK b hb
  have hδ2 : δ ≤ 1 / 2 := by
    refine hδK.le.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    have : 0 < Cp * Ce := by positivity
    linarith
  have hδp : δ < 1 / Cp := by
    refine hδK.trans_le (one_div_le_one_div_of_le hCp ?_)
    have : 0 < Cp * Ce := by positivity
    linarith
  obtain ⟨κ₁, hκ₁, hpt⟩ := hpoint δ hδ hδp b hb
  have hd3 : 0 < δ ^ 3 := by positivity
  refine ⟨min κ₁ (δ ^ 3), lt_min hκ₁ hd3, ?_⟩
  intro κ hκ hκ0
  obtain ⟨l₁, hl₁⟩ := hpt κ hκ (hκ0.trans (min_le_left _ _))
  refine ⟨l₁ + 5 + ⌈1 / δ ^ 3⌉₊ + ⌈1 / κ⌉₊ + 8 * b, Cp / δ * (Ce / δ ^ 3), by positivity, ?_⟩
  intro L _ l v sg f hl hL hsg hf hW
  have hk := kinSum_nonneg sg f
  have hh := holeSum_nonneg sg f
  have hl5 : 5 ≤ l := by omega
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl5
  have hKC : Cp * l ≤ L ∧ Ce * l ≤ L ∧ (2 : ℝ) * l ≤ L := by
    have h0 : 0 < Cp * Ce := by positivity
    refine ⟨?_, ?_, ?_⟩ <;> refine (mul_le_mul_of_nonneg_right ?_ (by linarith)).trans hL <;> linarith
  have hl1 : 1 ≤ δ ^ 3 * l := by
    have h1 : 1 / δ ^ 3 ≤ (l : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / δ ^ 3⌉₊ ≤ l))
    rw [div_le_iff₀ hd3] at h1
    linarith
  have hκl : 1 ≤ κ * l := by
    have h1 : 1 / κ ≤ (l : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / κ⌉₊ ≤ l))
    rw [div_le_iff₀ hκ] at h1
    linarith
  set M : ℕ := ⌈δ ^ 3 * l⌉₊ with hMdef
  have hM : δ ^ 3 * l ≤ M := Nat.le_ceil _
  have hM' : (M : ℝ) ≤ 2 * δ ^ 3 * l := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ δ ^ 3 * (l : ℝ) by positivity)).le
    linarith
  have hg := amp_hole sg f hf
  have hLb : 8 * b + 4 ≤ L := by
    have h1 : 2 * l ≤ L := by exact_mod_cast hKC.2.2
    omega
  have hG : ∀ Y, Integrable (fun ω => gradM b l v Y (amp sg f Y) ω) (allMeasure _ _) := fun Y =>
    (prop_4_4 b l hb (by omega) hLb v Y (amp sg f Y) (hg Y) 0 le_rfl zero_le_one).2.2.1
  obtain ⟨hE, hEs⟩ := herr δ κ L l M v sg f hδ hδ2 hκ (hκ0.trans (min_le_right _ _)) hl5 hKC.2.1 hl1 hκl hM hM' hsg hf
    (by simpa only [errWeak] using hW)
  have hone : ∀ Y : Finset (T3 L), ∑ a, ∑ x, ∫ ω, potV κ l v Y ω a x * ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2 ∂allMeasure _ _ ≤
      (1 + Cp * δ) * ∫ ω, gradM b l v Y (amp sg f Y) ω ∂allMeasure _ _ +
        Cp / δ * ∫ ω, errAll δ κ l M v Y (amp sg f Y) ω ∂allMeasure _ _ := by
    intro Y
    have hi := fun a x => integrable_potV κ l v Y (amp sg f Y) (hg Y) a x
    have e1 : ∑ a, ∑ x, ∫ ω, potV κ l v Y ω a x * ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2 ∂allMeasure _ _ =
        ∫ ω, ∑ a, ∑ x, potV κ l v Y ω a x * ‖amplAt l v Y (amp sg f Y) ω x‖ ^ 2 ∂allMeasure _ _ := by
      rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun x _ => hi a x]
      exact Finset.sum_congr rfl fun a _ => (integral_finset_sum _ fun x _ => hi a x).symm
    rw [e1, ← integral_const_mul, ← integral_const_mul, ← integral_add ((hG Y).const_mul _) ((hE Y).const_mul _)]
    refine integral_mono (integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun x _ => hi a x)
      (((hG Y).const_mul _).add ((hE Y).const_mul _)) fun ω => ?_
    exact hl₁ L l M v Y (amp sg f Y) ω (by omega) hKC.1 (hg Y) hM hM'
  refine (Finset.sum_le_sum fun Y _ => hone Y).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hGn : 0 ≤ ∑ Y : Finset (T3 L), ∫ ω, gradM b l v Y (amp sg f Y) ω ∂allMeasure _ _ :=
    Finset.sum_nonneg fun Y _ => integral_nonneg fun ω => by
      unfold gradM
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun y _ => ?_
      split_ifs
      · positivity
      · exact le_rfl
  have h1 : (1 + Cp * δ) * ∑ Y : Finset (T3 L), ∫ ω, gradM b l v Y (amp sg f Y) ω ∂allMeasure _ _ ≤
      (1 + K * δ) * ∑ Y : Finset (T3 L), ∫ ω, gradM b l v Y (amp sg f Y) ω ∂allMeasure _ _ := by
    refine mul_le_mul_of_nonneg_right ?_ hGn
    have : Cp * δ ≤ K * δ := mul_le_mul_of_nonneg_right (by have : 0 < Cp * Ce := by positivity
                                                            linarith) hδ.le
    linarith
  have h2 := mul_le_mul_of_nonneg_left hEs (show 0 ≤ Cp / δ by positivity)
  have h3 : Cp / δ * (Ce * δ ^ 2 * kinSum sg f + Ce / δ ^ 3 * (holeSum sg f / (l : ℝ) ^ 5)) =
      Cp * Ce * (δ * kinSum sg f) + Cp / δ * (Ce / δ ^ 3) / (l : ℝ) ^ 5 * holeSum sg f := by
    field_simp
  have h4 : Cp * Ce * (δ * kinSum sg f) ≤ K * δ * kinSum sg f := by
    rw [mul_assoc K]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

end HubbardTexture
