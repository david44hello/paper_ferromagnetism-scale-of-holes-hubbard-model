-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Noise.Main
public import HubbardPlane.Jump.Pointwise
public import HubbardPlane.Jump.Assemble
import all HubbardDoping.Body.Bonds

/-! # The energy of the jumps (Proposition A.2) -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body
open MeasureTheory

private lemma nAmp_bounded {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (I x : T2 L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖nAmp l v Y g ω I x‖ ≤ M := by
  obtain ⟨M0, h0, hM0⟩ := HubbardPlane.lowVec_bounded (cellSites (cellIdx l v) (insert x Y) I)
  choose M hMn hM using fun i => HubbardTexture.cellVec_bounded (cellSites (cellIdx l v) (insert x Y) i)
  have h1 : 0 ≤ ∏ k ∈ Finset.univ.erase I, M k := Finset.prod_nonneg fun i _ => hMn i
  refine ⟨∑ σ : Cfg (T2 L), (M0 * ∏ k ∈ Finset.univ.erase I, M k) * ‖g x σ‖, Finset.sum_nonneg fun σ _ => by positivity,
    fun ω => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul, RCLike.norm_conj, norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_right (mul_le_mul (hM0 _ _) ?_ (Finset.prod_nonneg fun i _ => norm_nonneg _) h0) (norm_nonneg _)
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hM i _ _

/-- The energy of the jumps is a bounded measurable function of the labels. -/
private lemma integrable_jumpE {L : ℕ} [NeZero L] (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (a : Fin 2) (x : T2 L) : Integrable (fun ω => jumpE κ l v Y g ω a x) (allMeasure _ _) := by
  have := isFiniteMeasure_allMeasure (L := L)
  set I := wallL l v a x
  set I' := nxtCell l I a
  set q : ℝ := (gapLen l I a : ℝ) ^ 2
  have hq : 0 ≤ q := by positivity
  have hd (J : T2 L) (j : Fin 2) : Measurable fun ω : T2 L → Label (T2 L) => dirVec (ω J).1 j :=
    (HubbardTexture.measurable_dirVec_label j).comp (measurable_pi_apply J)
  have hp (J : T2 L) (j : Fin 2) : Measurable fun ω : T2 L → Label (T2 L) => perp (dirVec (ω J).1) j :=
    (HubbardTexture.measurable_perp_label j).comp (measurable_pi_apply J)
  have hj : Measurable fun ω => jumpAmp l v Y g ω I I' x := by
    unfold jumpAmp det2
    exact (((((hd _ 0).mul (hd _ 1)).sub ((hd _ 1).mul (hd _ 0))).mul (measurable_amplAt l v Y g x)).add
      ((((hp _ 0).mul (hd _ 1)).sub ((hp _ 1).mul (hd _ 0))).mul (measurable_nAmp l v Y g I x))).add
      ((((hd _ 0).mul (hp _ 1)).sub ((hd _ 1).mul (hp _ 0))).mul (measurable_nAmp l v Y g I' x))
  have hm : Measurable fun ω => jumpE κ l v Y g ω a x := by
    unfold jumpE
    exact Measurable.ite (measurable_weakWall κ l v Y I I') ((hj.norm.pow_const 2).div_const _) measurable_const
  obtain ⟨M0, hM0⟩ := ampl_bounded (cellIdx l v) (insert x Y) (g x)
  obtain ⟨M1, h1, hM1⟩ := nAmp_bounded l v Y g I x
  obtain ⟨M2, h2, hM2⟩ := nAmp_bounded l v Y g I' x
  have hb : ∀ ω, ‖jumpAmp l v Y g ω I I' x‖ ≤ |M0| + M1 + M2 := by
    intro ω
    obtain ⟨-, d1, d2⟩ := det2_norm (ω I).1 (ω I').1
    have d0 : ‖det2 (dirVec (ω I).1) (dirVec (ω I').1)‖ ≤ 1 := by
      have h := HubbardTexture.lagrange_dir (ω I).1 (ω I').1
      have h' : ‖det2 (dirVec (ω I).1) (dirVec (ω I').1)‖ ^ 2 + ‖ip (dirVec (ω I).1) (dirVec (ω I').1)‖ ^ 2 = 1 := h
      nlinarith [norm_nonneg (det2 (dirVec (ω I).1) (dirVec (ω I').1)), sq_nonneg ‖ip (dirVec (ω I).1) (dirVec (ω I').1)‖]
    have hc : ∀ (c z : ℂ) (B : ℝ), ‖c‖ ≤ 1 → ‖z‖ ≤ B → ‖c * z‖ ≤ B := fun c z B h3 h4 => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans h4
    unfold jumpAmp
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact hc _ _ _ d0 ((hM0 ω).trans (le_abs_self _))
    · exact hc _ _ _ d1 (hM1 ω)
    · exact hc _ _ _ d2 (hM2 ω)
  refine Integrable.of_bound (C := (|M0| + M1 + M2) ^ 2 / q) hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  have hn : 0 ≤ (|M0| + M1 + M2) ^ 2 / q := by positivity
  unfold jumpE
  split_ifs
  · rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb ω) 2) hq
  · rw [norm_zero]
    exact hn

/-- **Proposition A.2.** The jumps cost at most the energy `G` of the flipped spins, with the constant one. The hypothesis on the weak bonds
holds for the translation `v` of Proposition A.1. -/
theorem prop_A_2 (hloop : LoopBound 2) (htwo : TwoHoleBound 2) : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C →
    ∀ b : ℕ, 1 ≤ b → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ (l₀ : ℕ) (C' : ℝ), 0 < C' ∧
    ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L) (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ),
      l₀ ≤ l → C * l ≤ L → IsSignRule sg → (∀ X, Dummy X (f X)) →
      ∑ Y : Finset (T2 L), ∑ a, ∑ x, ∫ ω, weakE (2 * κ) l v Y (amp sg f Y) ω a x ∂allMeasure _ _ ≤
        κ * l * kinSum sg f + holeSum sg f / (l : ℝ) ^ 4 →
      (∀ Y a x, Integrable (fun ω => jumpE κ l v Y (amp sg f Y) ω a x) (allMeasure _ _)) ∧
      ∑ Y : Finset (T2 L), ∑ a, ∑ x, ∫ ω, jumpE κ l v Y (amp sg f Y) ω a x ∂allMeasure _ _ ≤
        (1 + C * δ) * ∑ Y : Finset (T2 L), ∫ ω, gradM b l v Y (amp sg f Y) ω ∂allMeasure _ _ +
          C * δ * kinSum sg f + C' / (l : ℝ) ^ 5 * holeSum sg f := by
  obtain ⟨Cp, hCp, hpoint⟩ := jumps_pointwise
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
  refine ⟨l₁ + 5 + ⌈1 / δ ^ 3⌉₊ + ⌈1 / κ ^ 2⌉₊ + 8 * b, Cp / δ * (Ce / δ ^ 3), by positivity, ?_⟩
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
  have hκl : 1 ≤ κ ^ 2 * l := by
    have h1 : 1 / κ ^ 2 ≤ (l : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / κ ^ 2⌉₊ ≤ l))
    rw [div_le_iff₀ (by positivity)] at h1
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
    (prop_4_3 b l hb (by omega) hLb v Y (amp sg f Y) (hg Y) 0 le_rfl zero_le_one).2.2.1
  obtain ⟨hE, hEs⟩ := herr δ κ L l M v sg f hδ hδ2 hκ (hκ0.trans (min_le_right _ _)) hl5 hKC.2.1 hl1 hκl hM hM' hsg hf
    (by simpa only [errWeak, weakE] using hW)
  refine ⟨fun Y a x => integrable_jumpE κ l v Y (amp sg f Y) a x, ?_⟩
  have hone : ∀ Y : Finset (T2 L), ∑ a, ∑ x, ∫ ω, jumpE κ l v Y (amp sg f Y) ω a x ∂allMeasure _ _ ≤
      (1 + Cp * δ) * ∫ ω, gradM b l v Y (amp sg f Y) ω ∂allMeasure _ _ +
        Cp / δ * ∫ ω, errAll δ κ l M v Y (amp sg f Y) ω ∂allMeasure _ _ := by
    intro Y
    have hi := fun a x => integrable_jumpE κ l v Y (amp sg f Y) a x
    have e1 : ∑ a, ∑ x, ∫ ω, jumpE κ l v Y (amp sg f Y) ω a x ∂allMeasure _ _ =
        ∫ ω, ∑ a, ∑ x, jumpE κ l v Y (amp sg f Y) ω a x ∂allMeasure _ _ := by
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun x _ => hi a x]
      exact Finset.sum_congr rfl fun a _ => (integral_finsetSum _ fun x _ => hi a x).symm
    rw [e1, ← integral_const_mul, ← integral_const_mul, ← integral_add ((hG Y).const_mul _) ((hE Y).const_mul _)]
    refine integral_mono (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun x _ => hi a x)
      (((hG Y).const_mul _).add ((hE Y).const_mul _)) fun ω => ?_
    exact hl₁ L l M v Y (amp sg f Y) ω (by omega) hKC.1 (hg Y) hM hM'
  refine (Finset.sum_le_sum fun Y _ => hone Y).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hGn : 0 ≤ ∑ Y : Finset (T2 L), ∫ ω, gradM b l v Y (amp sg f Y) ω ∂allMeasure _ _ :=
    Finset.sum_nonneg fun Y _ => integral_nonneg fun ω => by
      unfold gradM
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun y _ => ?_
      split_ifs
      · positivity
      · exact le_rfl
  have h1 : (1 + Cp * δ) * ∑ Y : Finset (T2 L), ∫ ω, gradM b l v Y (amp sg f Y) ω ∂allMeasure _ _ ≤
      (1 + K * δ) * ∑ Y : Finset (T2 L), ∫ ω, gradM b l v Y (amp sg f Y) ω ∂allMeasure _ _ := by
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

end HubbardPlane
