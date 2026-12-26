-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import HubbardFerro.Excess.LatticeJ
public import HubbardFerro.Total.Section3
public import HubbardPlane.Body.Window
public import HubbardPlane.Body.General
public import HubbardTexture.Body.Window
public import HubbardTexture.Body.General
public import HubbardPlane.Main.States
public import HubbardTexture.Main.States
public import HubbardDoping.Main.Infinite
import HubbardCoexistence.Phys.PhaseSplit.Energy
import HubbardCoexistence.Phys.DropletFinal
import HubbardCoexistence.Phys.Bridge
import HubbardCoexistence.Phys.Compare.Density

/-!
# Section 3. Equation (3.3) and finite-weight estimates for Lemma 3.1

Adapts `HubbardPlane.Body.Window` / `HubbardPlane.Body.General` (2D) and
`HubbardTexture.Body.Window` / `HubbardTexture.Body.General` (3D) by retaining the positive
window excess `∑_ι 𝒳(Γ_{ω,ι})` in `window_trace` / `trace_step` (equation (3.3)),
and combines it with `Total/Section3.lean` to prove Lemma 3.1(a)–(b) and a finite-weight
form of (c) for a diagonal choice of cutoffs. Section 4.1 treats the coupled label law.
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Total

open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardDoping
  HubbardDoping.Body HubbardDoping.Spin
open HubbardTexture (TorMom)
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ComplexConjugate

/-! ### Section 1: Two-point realization of expectations and diagonalization -/

section Helpers

private lemma two_point_realize {Ξ : Type*} [MeasurableSpace Ξ] (m : Measure Ξ)
    [IsProbabilityMeasure m] {A B : Ξ → ℝ} (hA : Integrable A m) (hB : Integrable B m) :
    ∃ (ω₁ ω₂ : Ξ) (p₁ p₂ : ℝ),
      0 ≤ p₁ ∧ 0 ≤ p₂ ∧ p₁ + p₂ = 1 ∧
      p₁ * A ω₁ + p₂ * A ω₂ = ∫ ω, A ω ∂m ∧
      p₁ * B ω₁ + p₂ * B ω₂ ≤ ∫ ω, B ω ∂m := by
  set a₀ : ℝ := ∫ ω, A ω ∂m
  set b₀ : ℝ := ∫ ω, B ω ∂m
  by_cases h0 : ∃ ω : Ξ, A ω = a₀ ∧ B ω ≤ b₀
  · obtain ⟨ω, hAω, hBω⟩ := h0
    exact ⟨ω, ω, 1, 0, zero_le_one, le_rfl, add_zero 1, by simp [hAω], by simp [hBω]⟩
  push_neg at h0
  by_cases hpair : ∃ ω₁ ω₂ : Ξ, A ω₁ < a₀ ∧ a₀ < A ω₂ ∧
      (B ω₂ - b₀) / (A ω₂ - a₀) ≤ (B ω₁ - b₀) / (A ω₁ - a₀)
  · obtain ⟨ω₁, ω₂, h1, h2, hslope⟩ := hpair
    have hd : 0 < A ω₂ - A ω₁ := by linarith
    have hd1 : 0 < a₀ - A ω₁ := by linarith
    have hd2 : 0 < A ω₂ - a₀ := by linarith
    let p₁ : ℝ := (A ω₂ - a₀) / (A ω₂ - A ω₁)
    let p₂ : ℝ := (a₀ - A ω₁) / (A ω₂ - A ω₁)
    refine ⟨ω₁, ω₂, p₁, p₂, div_nonneg hd2.le hd.le, div_nonneg hd1.le hd.le, ?_, ?_, ?_⟩
    · dsimp only [p₁, p₂]; field_simp; ring
    · dsimp only [p₁, p₂]; field_simp; ring
    · have hneg : A ω₁ - a₀ < 0 := by linarith
      have hmul : (B ω₂ - b₀) * (a₀ - A ω₁) + (B ω₁ - b₀) * (A ω₂ - a₀) ≤ 0 := by
        have h' : (B ω₂ - b₀) / (A ω₂ - a₀) ≤ -(B ω₁ - b₀) / (a₀ - A ω₁) := by
          have : (B ω₁ - b₀) / (A ω₁ - a₀) = -(B ω₁ - b₀) / (a₀ - A ω₁) := by
            rw [show A ω₁ - a₀ = -(a₀ - A ω₁) by ring, div_neg, neg_div]
          linarith
        rw [div_le_div_iff₀ hd2 hd1] at h'
        linarith
      have hdiv : p₁ * (B ω₁ - b₀) + p₂ * (B ω₂ - b₀) ≤ 0 := by
        dsimp only [p₁, p₂]
        have heq : (A ω₂ - a₀) / (A ω₂ - A ω₁) * (B ω₁ - b₀) +
            (a₀ - A ω₁) / (A ω₂ - A ω₁) * (B ω₂ - b₀) =
            ((B ω₂ - b₀) * (a₀ - A ω₁) + (B ω₁ - b₀) * (A ω₂ - a₀)) / (A ω₂ - A ω₁) := by ring
        rw [heq]
        exact div_nonpos_of_nonpos_of_nonneg hmul hd.le
      have hp12 : p₁ + p₂ = 1 := by dsimp only [p₁, p₂]; field_simp; ring
      have hexp : p₁ * B ω₁ + p₂ * B ω₂ - b₀ = p₁ * (B ω₁ - b₀) + p₂ * (B ω₂ - b₀) := by
        linear_combination b₀ * hp12
      linarith
  push Not at hpair
  exfalso
  let Sm : Set Ξ := {ω | A ω < a₀}
  let Sp : Set Ξ := {ω | a₀ < A ω}
  have hAe_zero_of_ge : (∀ᵐ ω ∂m, a₀ ≤ A ω) → ∀ᵐ ω ∂m, A ω = a₀ := by
    intro hge
    have hint : Integrable (fun ω => A ω - a₀) m := hA.sub (integrable_const a₀)
    have hnn : 0 ≤ᵐ[m] fun ω => A ω - a₀ := hge.mono fun ω h => sub_nonneg.mpr h
    have hzero : ∫ ω, (A ω - a₀) ∂m = 0 := by
      rw [integral_sub hA (integrable_const a₀), integral_const, probReal_univ, one_smul, sub_self]
    exact ((integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero).mono fun ω h =>
      sub_eq_zero.mp h
  have hAe_zero_of_le : (∀ᵐ ω ∂m, A ω ≤ a₀) → ∀ᵐ ω ∂m, A ω = a₀ := by
    intro hle
    have hint : Integrable (fun ω => a₀ - A ω) m := (integrable_const a₀).sub hA
    have hnn : 0 ≤ᵐ[m] fun ω => a₀ - A ω := hle.mono fun ω h => sub_nonneg.mpr h
    have hzero : ∫ ω, (a₀ - A ω) ∂m = 0 := by
      rw [integral_sub (integrable_const a₀) hA, integral_const, probReal_univ, one_smul, sub_self]
    exact ((integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero).mono fun ω h =>
      (sub_eq_zero.mp h).symm
  have hcontra_ae : (∀ᵐ ω ∂m, A ω = a₀) → False := by
    intro hae
    have hBgt : ∀ᵐ ω ∂m, 0 < B ω - b₀ := hae.mono fun ω h => sub_pos.mpr (h0 ω h)
    have hint : Integrable (fun ω => B ω - b₀) m := hB.sub (integrable_const b₀)
    have hzero : ∫ ω, (B ω - b₀) ∂m = 0 := by
      rw [integral_sub hB (integrable_const b₀), integral_const, probReal_univ, one_smul, sub_self]
    have hBeq : (fun ω => B ω - b₀) =ᵐ[m] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hBgt.mono fun _ h => h.le) hint).mp hzero
    have hboth : ∀ᵐ ω ∂m, False := hBgt.and hBeq |>.mono fun ω ⟨h1, h2⟩ => by
      simp only [Pi.zero_apply] at h2; linarith
    have h1 : m Set.univ = 0 := by
      rw [ae_iff] at hboth
      simp at hboth
    exact absurd h1 (by simp)
  have hSm_pos : m Sm ≠ 0 := by
    intro hz
    apply hcontra_ae
    apply hAe_zero_of_ge
    rw [ae_iff]
    have hsub : {ω | ¬a₀ ≤ A ω} = Sm := by ext ω; simp [Sm]
    rw [hsub]
    exact hz
  have hSp_pos : m Sp ≠ 0 := by
    intro hz
    apply hcontra_ae
    apply hAe_zero_of_le
    rw [ae_iff]
    have hsub : {ω | ¬A ω ≤ a₀} = Sp := by ext ω; simp [Sp]
    rw [hsub]
    exact hz
  have hSm_ne : Sm.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hSm_pos (by simp [h])
  have hSp_ne : Sp.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hSp_pos (by simp [h])
  let slopes : Set ℝ := (fun ω => (B ω - b₀) / (A ω - a₀)) '' Sm
  have hne_s : slopes.Nonempty := hSm_ne.image _
  obtain ⟨ω₂₀, hω₂₀⟩ := hSp_ne
  have hbdd_s : BddAbove slopes := by
    refine ⟨(B ω₂₀ - b₀) / (A ω₂₀ - a₀), ?_⟩
    rintro _ ⟨ω₁, hω₁, rfl⟩
    exact (hpair ω₁ ω₂₀ hω₁ hω₂₀).le
  set lam : ℝ := sSup slopes
  let f : Ξ → ℝ := fun ω => B ω - b₀ - lam * (A ω - a₀)
  have hf_nn : ∀ ω, 0 ≤ f ω := by
    intro ω
    rcases lt_trichotomy (A ω) a₀ with hlt | heq | hgt
    · have hle : (B ω - b₀) / (A ω - a₀) ≤ lam :=
        le_csSup hbdd_s ⟨ω, hlt, rfl⟩
      have hneg : A ω - a₀ < 0 := sub_neg.mpr hlt
      have := (div_le_iff_of_neg hneg).mp hle
      dsimp only [f]; linarith
    · dsimp only [f]; rw [heq, sub_self, mul_zero, sub_zero]; linarith [h0 ω heq]
    · have hge : lam ≤ (B ω - b₀) / (A ω - a₀) := by
        refine csSup_le hne_s ?_
        rintro _ ⟨ω₁, hω₁, rfl⟩
        exact (hpair ω₁ ω hω₁ hgt).le
      have hpos : 0 < A ω - a₀ := sub_pos.mpr hgt
      have := (le_div_iff₀ hpos).mp hge
      dsimp only [f]; linarith
  have hf_int1 : Integrable (fun ω => B ω - b₀) m := hB.sub (integrable_const b₀)
  have hf_int2 : Integrable (fun ω => lam * (A ω - a₀)) m :=
    (hA.sub (integrable_const a₀)).const_mul lam
  have hf_int : Integrable f m := hf_int1.sub hf_int2
  have hf_zero : ∫ ω, f ω ∂m = 0 := by
    dsimp only [f]
    rw [integral_sub hf_int1 hf_int2, integral_const_mul,
      integral_sub hB (integrable_const b₀), integral_sub hA (integrable_const a₀),
      integral_const, integral_const, probReal_univ, one_smul, one_smul,
      sub_self, sub_self, mul_zero, sub_zero]
  have hf_ae : f =ᵐ[m] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf_nn) hf_int).mp hf_zero
  have hf_null : m {ω | f ω ≠ 0} = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hf_ae
    exact hf_ae
  have hex_m : ∃ ω₁ ∈ Sm, f ω₁ = 0 := by
    by_contra hall
    push Not at hall
    have hsub : Sm ⊆ {ω | f ω ≠ 0} := fun ω hω => hall ω hω
    exact hSm_pos (measure_mono_null hsub hf_null)
  have hex_p : ∃ ω₂ ∈ Sp, f ω₂ = 0 := by
    by_contra hall
    push Not at hall
    have hsub : Sp ⊆ {ω | f ω ≠ 0} := fun ω hω => hall ω hω
    exact hSp_pos (measure_mono_null hsub hf_null)
  obtain ⟨ω₁, hω₁, hf1⟩ := hex_m
  obtain ⟨ω₂, hω₂, hf2⟩ := hex_p
  have h1 : (B ω₁ - b₀) / (A ω₁ - a₀) = lam := by
    dsimp only [f] at hf1
    have hne : A ω₁ - a₀ ≠ 0 := ne_of_lt (sub_neg.mpr hω₁)
    rw [div_eq_iff hne]; linarith
  have h2 : (B ω₂ - b₀) / (A ω₂ - a₀) = lam := by
    dsimp only [f] at hf2
    have hne : A ω₂ - a₀ ≠ 0 := ne_of_gt (sub_pos.mpr hω₂)
    rw [div_eq_iff hne]; linarith
  have hlt := hpair ω₁ ω₂ hω₁ hω₂
  linarith

private lemma two_point_realize_density {Ξ : Type*} [MeasurableSpace Ξ] (m : Measure Ξ)
    {S A B : Ξ → ℝ} (hS0 : ∀ ω, 0 ≤ S ω) (hSm : Measurable S) (hSi : Integrable S m)
    (hS1 : ∫ ω, S ω ∂m = 1)
    (hSAi : Integrable (fun ω => S ω * A ω) m) (hSBi : Integrable (fun ω => S ω * B ω) m) :
    ∃ (ω₁ ω₂ : Ξ) (p₁ p₂ : ℝ),
      0 ≤ p₁ ∧ 0 ≤ p₂ ∧ p₁ + p₂ = 1 ∧
      p₁ * A ω₁ + p₂ * A ω₂ = ∫ ω, S ω * A ω ∂m ∧
      p₁ * B ω₁ + p₂ * B ω₂ ≤ ∫ ω, S ω * B ω ∂m := by
  let f : Ξ → ENNReal := fun ω => ENNReal.ofReal (S ω)
  let m' : Measure Ξ := m.withDensity f
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp hSm
  have hfl : ∀ ω, f ω < ⊤ := fun ω => ENNReal.ofReal_lt_top
  have hprob : IsProbabilityMeasure m' := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hSi (Eventually.of_forall hS0), hS1, ENNReal.ofReal_one]
  have hf_toReal : ∀ ω, (f ω).toReal = S ω := fun ω => ENNReal.toReal_ofReal (hS0 ω)
  have hA' : Integrable A m' := by
    rw [integrable_withDensity_iff hfm (Eventually.of_forall hfl)]
    simpa only [hf_toReal, smul_eq_mul, mul_comm (A _)] using hSAi
  have hB' : Integrable B m' := by
    rw [integrable_withDensity_iff hfm (Eventually.of_forall hfl)]
    simpa only [hf_toReal, smul_eq_mul, mul_comm (B _)] using hSBi
  have hAeq : ∫ ω, A ω ∂m' = ∫ ω, S ω * A ω ∂m := by
    rw [integral_withDensity_eq_integral_toReal_smul hfm (Eventually.of_forall hfl)]
    simp only [hf_toReal, smul_eq_mul]
  have hBeq : ∫ ω, B ω ∂m' = ∫ ω, S ω * B ω ∂m := by
    rw [integral_withDensity_eq_integral_toReal_smul hfm (Eventually.of_forall hfl)]
    simp only [hf_toReal, smul_eq_mul]
  obtain ⟨ω₁, ω₂, p₁, p₂, hp1, hp2, hsum, h1, h2⟩ := two_point_realize m' hA' hB'
  exact ⟨ω₁, ω₂, p₁, p₂, hp1, hp2, hsum, h1.trans hAeq, h2.trans_eq hBeq⟩

private lemma diag_seq {P : ℕ → ℕ → Prop} (hP : ∀ k, ∃ N, ∀ n ≥ N, P k n) :
    ∃ (k_of : ℕ → ℕ), Tendsto k_of atTop atTop ∧ ∀ᶠ n in atTop, P (k_of n) n := by
  choose N hN using hP
  let M : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (N 0) fun k Mk => max (Mk + 1) (N (k + 1))
  have hM_mono : StrictMono M := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_ge : ∀ k, N k ≤ M k := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let S : ℕ → Finset ℕ := fun n => (Finset.range (n + 1)).filter (fun k => Nat.ble (M k) n = true)
  let k_of : ℕ → ℕ := fun n => (S n).sup (id : ℕ → ℕ)
  refine ⟨k_of, ?_, ?_⟩
  · rw [tendsto_atTop_atTop]
    intro K
    refine ⟨M K, fun n hn => ?_⟩
    have hK_le : K ≤ n := (hM_mono.id_le K).trans hn
    have hmem : K ∈ S n :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hK_le), Nat.ble_eq.mpr hn⟩
    exact Finset.le_sup (f := (id : ℕ → ℕ)) hmem
  · rw [eventually_atTop]
    refine ⟨M 0, fun n hn => ?_⟩
    have hne : (S n).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), Nat.ble_eq.mpr hn⟩⟩
    obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_mem_eq_sup (S n) hne (id : ℕ → ℕ)
    have hk_eq : k_of n = k₀ := hmax
    rw [hk_eq]
    exact hN k₀ n ((hM_ge k₀).trans (Nat.ble_eq.mp (Finset.mem_filter.mp hk₀).2))

end Helpers

/-! ### Section 2: Cube-window partition of unity (`windowBox_cover`) -/

section WindowCover

private lemma torusCoord_val_int {L : ℕ} [NeZero L] (v : ℤ)
    (hlo : -(L : ℤ) < 2 * v) (hhi : 2 * v ≤ (L : ℤ)) :
    torusCoord (v : ZMod L) = v := by
  have hLpos : 0 < L := NeZero.pos L
  unfold torusCoord
  by_cases hv : 0 ≤ v
  · have hvL : v.toNat < L := by omega
    have hval : ((v : ZMod L).val : ℤ) = v := by
      rw [show (v : ZMod L) = ((v.toNat : ℕ) : ZMod L) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hv]]
      rw [ZMod.val_natCast_of_lt hvL, Int.toNat_of_nonneg hv]
    have h2 : 2 * (v : ZMod L).val ≤ L := by omega
    rw [if_pos h2, hval]
  · have hpos : 0 < (L : ℤ) + v := by omega
    have hlt : ((L : ℤ) + v).toNat < L := by omega
    have hcast : (v : ZMod L) = ((((L : ℤ) + v).toNat : ℕ) : ZMod L) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos.le, Int.cast_add, Int.cast_natCast,
        ZMod.natCast_self, zero_add]
    have hval : ((v : ZMod L).val : ℤ) = (L : ℤ) + v := by
      rw [hcast, ZMod.val_natCast_of_lt hlt, Int.toNat_of_nonneg hpos.le]
    have h2 : ¬ 2 * (v : ZMod L).val ≤ L := by omega
    rw [if_neg h2, hval]; omega

private lemma torusCoord_eq_cast {L : ℕ} [NeZero L] (a : ZMod L) :
    ((torusCoord a : ℤ) : ZMod L) = a := by
  unfold torusCoord
  split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
      sub_zero]

private lemma card_torusCoord_ball_1d {L H : ℕ} [NeZero L] (hHL : 2 * H < L) (c : ZMod L) :
    (Finset.univ.filter fun y : ZMod L => |(torusCoord (y - c) : ℝ)| ≤ (H : ℝ)).card ≤
      2 * H + 1 := by
  have hsub : (Finset.univ.filter fun y : ZMod L => |(torusCoord (y - c) : ℝ)| ≤ (H : ℝ)) ⊆
      (Finset.Icc (-(H : ℤ)) (H : ℤ)).image fun v : ℤ => c + (v : ZMod L) := by
    intro y hy
    have hle : |(torusCoord (y - c) : ℝ)| ≤ (H : ℝ) := (Finset.mem_filter.mp hy).2
    have hleZ : -(H : ℤ) ≤ torusCoord (y - c) ∧ torusCoord (y - c) ≤ (H : ℤ) := by
      have habs := abs_le.mp hle
      exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
    refine Finset.mem_image.mpr ⟨torusCoord (y - c), Finset.mem_Icc.mpr hleZ, ?_⟩
    rw [torusCoord_eq_cast, add_sub_cancel]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Int.card_Icc]
  omega

private lemma circ_nonneg_le_one :
    ∃ P Q : ℝ → ℝ,
      (∀ u, P u ^ 2 + Q u ^ 2 = 1) ∧
      (∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ P u ∧ P u ≤ 1 ∧ 0 ≤ Q u ∧ Q u ≤ 1) ∧
      P 0 = 0 ∧ Q 0 = 1 ∧ P 1 = 1 ∧ Q 1 = 0 ∧
      ∀ u v, (P v - P u) ^ 2 + (Q v - Q u) ^ 2 ≤ 4 * (v - u) ^ 2 := by
  refine ⟨fun u => 2 * u / (1 + u ^ 2), fun u => (1 - u ^ 2) / (1 + u ^ 2),
    ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro u
    have h : (1 + u ^ 2) ≠ 0 := by positivity
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h)]; ring
  · intro u hu0 hu1
    have hd : 0 < 1 + u ^ 2 := by positivity
    refine ⟨by positivity, (div_le_one hd).mpr (by nlinarith [sq_nonneg (1 - u)]),
      div_nonneg (by nlinarith) hd.le, (div_le_one hd).mpr (by nlinarith)⟩
  · intro u v
    have h : (1 + u ^ 2) ≠ 0 := by positivity
    have h' : (1 + v ^ 2) ≠ 0 := by positivity
    have e : (2 * v / (1 + v ^ 2) - 2 * u / (1 + u ^ 2)) ^ 2 +
        ((1 - v ^ 2) / (1 + v ^ 2) - (1 - u ^ 2) / (1 + u ^ 2)) ^ 2 =
        4 * (v - u) ^ 2 / ((1 + u ^ 2) * (1 + v ^ 2)) := by
      rw [div_sub_div _ _ h' h, div_sub_div _ _ h' h, div_pow, div_pow, ← add_div,
        div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero h' h)) (mul_ne_zero h h')]; ring
    rw [e]
    apply div_le_self (by positivity)
    nlinarith [sq_nonneg u, sq_nonneg v, mul_nonneg (sq_nonneg u) (sq_nonneg v)]

private lemma two_sum_fin {n : ℕ} (k q : Fin n) (h : q ≠ k) (A B : ℝ) :
    ∑ i, (A * (if i = k then 1 else 0) + B * (if i = q then 1 else 0)) ^ 2 = A ^ 2 + B ^ 2 := by
  have e : ∀ i : Fin n, (A * (if i = k then 1 else 0) + B * (if i = q then 1 else 0)) ^ 2 =
      (if i = k then A ^ 2 else 0) + (if i = q then B ^ 2 else 0) := by
    intro i
    by_cases h1 : i = k
    · simp [h1, Ne.symm h]
    · by_cases h2 : i = q
      · simp [h2, h]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib]; simp

private lemma real_prod_le_prod' {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    (∏ a ∈ s, f a) ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    have hfs : ∀ b ∈ s, 0 ≤ f b := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hfgs : ∀ b ∈ s, f b ≤ g b := fun b hb => hfg b (Finset.mem_insert_of_mem hb)
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    exact mul_le_mul hfga (ih hfs hfgs) (Finset.prod_nonneg hfs) (hfa.trans hfga)

private lemma one_dim_eq_aux (s K S L N q remL : ℕ) [NeZero L]
    (hs : 1 ≤ s) (hS : 4 * s ≤ S) (hN2 : 2 ≤ N) (hSq : S ≤ q)
    (hLdiv : N * q + remL = L) (hrem_lt : remL < N) :
    ∃ (a b : Fin N → ℕ) (ζ : Fin N → ZMod L → ℝ),
      (∀ i, q ≤ b i ∧ b i ≤ q + 1) ∧
      (∀ i x, 0 ≤ ζ i x ∧ ζ i x ≤ 1) ∧
      (∀ x, ∑ i, ζ i x ^ 2 = 1) ∧
      (∀ x, ∑ i, (ζ i (x + 1) - ζ i x) ^ 2 ≤ 4 / (s : ℝ) ^ 2) ∧
      (∀ i x, ζ i x ≠ 0 → ∃ v : ℕ, 1 ≤ v ∧ v ≤ q + s ∧ x = (a i : ZMod L) + (v : ZMod L)) ∧
      ((Finset.univ.filter fun x : ZMod L =>
          ¬∃ i : Fin N, ∀ y : ZMod L, |(torusCoord (y - x) : ℝ)| ≤ (K : ℝ) → ζ i y = 1).card : ℝ) ≤
        (N : ℝ) * (s + 2 * K) := by
  have hS0 : 0 < S := by omega
  have hNpos : 0 < N := by omega
  have hqpos : 0 < q := by omega
  let b : Fin N → ℕ := fun i => if i.val < remL then q + 1 else q
  let a : Fin N → ℕ := fun i => i.val * q + min i.val remL
  have hb_bounds : ∀ i, q ≤ b i ∧ b i ≤ q + 1 := fun i => by dsimp only [b]; split_ifs <;> omega
  have hab_step : ∀ (i : Fin N) (hi : i.val + 1 < N), a ⟨i.val + 1, hi⟩ = a i + b i := by
    intro i hi
    dsimp only [a, b]
    rw [Nat.succ_mul]
    by_cases h1 : i.val < remL
    · rw [ite_eq_left h1, min_eq_left (by omega : i.val + 1 ≤ remL), min_eq_left (by omega : i.val ≤ remL)]
      omega
    · rw [ite_eq_right h1, min_eq_right (by omega : remL ≤ i.val + 1), min_eq_right (by omega : remL ≤ i.val)]
      omega
  have ha_mono : ∀ i j : Fin N, i.val ≤ j.val → a i ≤ a j := by
    intro i j hij
    dsimp only [a]
    have h1 := Nat.mul_le_mul_right q hij
    have h2 : min i.val remL ≤ min j.val remL := min_le_min_right remL hij
    omega
  have hab_last : a ⟨N - 1, by omega⟩ + b ⟨N - 1, by omega⟩ = L := by
    dsimp only [a, b]
    have hnot : ¬ (N - 1 < remL) := by omega
    rw [ite_eq_right hnot, min_eq_right (by omega : remL ≤ N - 1)]
    have hmul : (N - 1) * q + q = N * q := by
      cases N with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    omega
  have hab_le_L : ∀ i : Fin N, a i + b i ≤ L := by
    intro i
    have hiLt := i.isLt
    by_cases hlast : i.val + 1 < N
    · rw [← hab_step i hlast]
      have hle := ha_mono ⟨i.val + 1, hlast⟩ ⟨N - 1, by omega⟩ (by dsimp; omega)
      omega
    · have hi_last : i = ⟨N - 1, by omega⟩ := by ext; dsimp; omega
      rw [hi_last, hab_last]
  let cut : ℕ := remL * (q + 1)
  have hcut_add : cut + (N - remL) * q = L := by
    dsimp only [cut]
    have hsub : (N - remL) * q + remL * q = N * q := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    nlinarith
  let kNat : ℕ → ℕ := fun p =>
    if p < cut then p / (q + 1) else remL + (p - cut) / q
  let rNat : ℕ → ℕ := fun p =>
    if p < cut then p % (q + 1) else (p - cut) % q
  have hk_lt : ∀ p < L, kNat p < N := by
    intro p hp
    dsimp only [kNat]
    split_ifs with hpc
    · have : p / (q + 1) < remL := (Nat.div_lt_iff_lt_mul (by omega)).2 (by dsimp only [cut] at hpc; omega)
      omega
    · have : (p - cut) / q < N - remL := (Nat.div_lt_iff_lt_mul hqpos).2 (by omega)
      omega
  let k : ZMod L → Fin N := fun x => ⟨kNat x.val, hk_lt x.val (ZMod.val_lt x)⟩
  let r : ZMod L → ℕ := fun x => rNat x.val
  let prev : Fin N → Fin N := fun i => ⟨if i.val = 0 then N - 1 else i.val - 1, by split_ifs <;> omega⟩
  have hprev_ne : ∀ i : Fin N, prev i ≠ i := by
    intro i h; have := congrArg Fin.val h; dsimp only [prev] at this; split_ifs at this <;> omega
  have hr_spec : ∀ x : ZMod L, r x < b (k x) ∧ x.val = a (k x) + r x := by
    intro x
    have hxl := ZMod.val_lt x
    by_cases hpc : x.val < cut
    · have hkval : (k x).val = x.val / (q + 1) := by simp [k, kNat, hpc]
      have hrval : r x = x.val % (q + 1) := by simp [r, rNat, hpc]
      have hdiv := Nat.div_add_mod x.val (q + 1)
      rw [mul_comm] at hdiv
      have hmod := Nat.mod_lt x.val (by omega : 0 < q + 1)
      have hlt : x.val / (q + 1) < remL := (Nat.div_lt_iff_lt_mul (by omega)).2 (by dsimp only [cut] at hpc; omega)
      dsimp only [a, b]
      rw [hkval, hrval, ite_eq_left hlt, min_eq_left (by omega : x.val / (q + 1) ≤ remL)]
      constructor
      · exact hmod
      · have : x.val / (q + 1) * (q + 1) = x.val / (q + 1) * q + x.val / (q + 1) := by ring
        omega
    · have hkval : (k x).val = remL + (x.val - cut) / q := by simp [k, kNat, hpc]
      have hrval : r x = (x.val - cut) % q := by simp [r, rNat, hpc]
      have hdiv := Nat.div_add_mod (x.val - cut) q
      rw [mul_comm] at hdiv
      have hmod := Nat.mod_lt (x.val - cut) hqpos
      have hge : ¬ (remL + (x.val - cut) / q < remL) := Nat.not_lt.mpr (Nat.le_add_right _ _)
      dsimp only [a, b]
      rw [hkval, hrval, ite_eq_right hge, min_eq_right (Nat.le_add_right _ _)]
      constructor
      · exact hmod
      · have h1 : (remL + (x.val - cut) / q) * q + remL = cut + (x.val - cut) / q * q := by
          dsimp only [cut]; ring
        omega
  have hx_eq_k : ∀ x : ZMod L, x = (a (k x) : ZMod L) + (r x : ZMod L) := by
    intro x
    rw [← Nat.cast_add, ← (hr_spec x).2, ZMod.natCast_zmod_val]
  have hx_eq_prev : ∀ x : ZMod L,
      x = (a (prev (k x)) : ZMod L) + ((b (prev (k x)) + r x : ℕ) : ZMod L) := by
    intro x
    have h1 := (hr_spec x).2
    by_cases hk0 : (k x).val = 0
    · have hprev_val : prev (k x) = ⟨N - 1, by omega⟩ := by ext; simp [prev, hk0]
      have ha0 : a (k x) = 0 := by dsimp only [a]; rw [hk0]; simp
      rw [hprev_val, ← Nat.cast_add, ← Nat.add_assoc, hab_last, Nat.cast_add, ZMod.natCast_self,
        zero_add, show r x = x.val by omega, ZMod.natCast_zmod_val]
    · have hlt : (prev (k x)).val + 1 < N := by dsimp only [prev]; rw [ite_eq_right hk0]; omega
      have heq : (⟨(prev (k x)).val + 1, hlt⟩ : Fin N) = k x := by
        ext; dsimp only [prev]; rw [ite_eq_right hk0]; omega
      have hstep : a (k x) = a (prev (k x)) + b (prev (k x)) := by
        rw [← heq]; exact hab_step (prev (k x)) hlt
      rw [← Nat.cast_add, ← Nat.add_assoc, ← hstep, ← h1, ZMod.natCast_zmod_val]
  have huniq : ∀ (p : ℕ) (i : Fin N) (v : ℕ), v < b i → p = a i + v →
      (kNat p = i.val ∧ rNat p = v) := by
    intro p i v hv hp
    have hiLt := i.isLt
    have hpL : p < L := by have := hab_le_L i; omega
    have hkpLt : kNat p < N := hk_lt p hpL
    have hsp := hr_spec (p : ZMod L)
    have hvalp : ((p : ZMod L).val) = p := ZMod.val_natCast_of_lt hpL
    have hk_eq : kNat p = i.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : a ⟨kNat p, hkpLt⟩ + b ⟨kNat p, hkpLt⟩ ≤ a i := by
          rw [← hab_step ⟨kNat p, hkpLt⟩ (by dsimp; omega)]
          exact ha_mono ⟨kNat p + 1, by omega⟩ i (by dsimp; omega)
        have hsp1 : p < a ⟨kNat p, hkpLt⟩ + b ⟨kNat p, hkpLt⟩ := by
          have h1 := hsp.1; have h2 := hsp.2
          have hk_p : k (p : ZMod L) = ⟨kNat p, hkpLt⟩ := by ext; simp [k, hvalp]
          rw [hk_p] at h1 h2; rw [hvalp] at h2; omega
        omega
      · have hle : a i + b i ≤ a ⟨kNat p, hkpLt⟩ := by
          rw [← hab_step i (by omega)]
          exact ha_mono ⟨i.val + 1, by omega⟩ ⟨kNat p, hkpLt⟩ (by dsimp; omega)
        have hsp2 : a ⟨kNat p, hkpLt⟩ ≤ p := by
          have h2 := hsp.2
          have hk_p : k (p : ZMod L) = ⟨kNat p, hkpLt⟩ := by ext; simp [k, hvalp]
          rw [hk_p, hvalp] at h2; omega
        omega
    refine ⟨hk_eq, ?_⟩
    have hk_p : k (p : ZMod L) = i := by ext; simp [k, hvalp, hk_eq]
    have h2 := hsp.2
    rw [hk_p, hvalp] at h2
    have hr_p : r (p : ZMod L) = rNat p := by simp [r, hvalp]
    rw [hr_p] at h2
    omega
  have hstep_x : ∀ x : ZMod L,
      (k (x + 1) = k x ∧ prev (k (x + 1)) = prev (k x) ∧ r (x + 1) = r x + 1) ∨
      (r (x + 1) = 0 ∧ prev (k (x + 1)) = k x ∧ S ≤ r x + 1) := by
    intro x
    have hkxLt := (k x).isLt
    have hsp := hr_spec x
    have hval1 : (x + 1).val = (x.val + 1) % L := by
      have : x + 1 = ((x.val + 1 : ℕ) : ZMod L) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [this, ZMod.val_natCast]
    by_cases hr1 : r x + 1 < b (k x)
    · left
      have hltL : x.val + 1 < L := by have := hab_le_L (k x); omega
      rw [Nat.mod_eq_of_lt hltL] at hval1
      have hu := huniq (x.val + 1) (k x) (r x + 1) hr1 (by omega)
      have hk1 : k (x + 1) = k x := by ext; dsimp only [k]; rw [hval1]; exact hu.1
      refine ⟨hk1, congrArg prev hk1, ?_⟩
      dsimp only [r]; rw [hval1]; exact hu.2
    · right
      have hrb : r x + 1 = b (k x) := by omega
      have hS_le : S ≤ r x + 1 := by have := (hb_bounds (k x)).1; omega
      by_cases hlast : (k x).val + 1 < N
      · have hltL : x.val + 1 < L := by
          have h1 := hab_step (k x) hlast
          have h2 := hab_le_L ⟨(k x).val + 1, hlast⟩
          have h3 := (hb_bounds ⟨(k x).val + 1, hlast⟩).1
          omega
        rw [Nat.mod_eq_of_lt hltL] at hval1
        have hbpos : 0 < b ⟨(k x).val + 1, hlast⟩ := by
          have := (hb_bounds ⟨(k x).val + 1, hlast⟩).1; omega
        have hu := huniq (x.val + 1) ⟨(k x).val + 1, hlast⟩ 0 hbpos
          (by rw [hab_step (k x) hlast]; omega)
        have hk1 : (k (x + 1)).val = (k x).val + 1 := by dsimp only [k]; rw [hval1]; exact hu.1
        refine ⟨by dsimp only [r]; rw [hval1]; exact hu.2, ?_, hS_le⟩
        ext; dsimp only [prev]; rw [hk1]; simp
      · have hklast : k x = ⟨N - 1, by omega⟩ := by ext; dsimp; omega
        have hxL : x.val + 1 = L := by
          have := hsp.2; rw [hklast] at this hrb; omega
        rw [hxL, Nat.mod_self] at hval1
        have hbpos0 : 0 < b ⟨0, hNpos⟩ := by
          have := (hb_bounds ⟨0, hNpos⟩).1; omega
        have hu := huniq 0 ⟨0, hNpos⟩ 0 hbpos0 (by simp [a])
        have hk1 : (k (x + 1)).val = 0 := by dsimp only [k]; rw [hval1]; exact hu.1
        refine ⟨by dsimp only [r]; rw [hval1]; exact hu.2, ?_, hS_le⟩
        ext; dsimp only [prev]; rw [hk1, ite_eq_left rfl, hklast]
  obtain ⟨P, Q, hPQ, hPQ01, hP0, hQ0, hP1, hQ1, hlip⟩ := circ_nonneg_le_one
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  let u : ZMod L → ℝ := fun x => min ((r x : ℝ) / s) 1
  have hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1 := fun x =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hu1 : ∀ x, s ≤ r x → u x = 1 := fun x hx =>
    min_eq_right ((one_le_div hs0).2 (by exact_mod_cast hx))
  have hu0 : ∀ x, r x = 0 → u x = 0 := fun x hx => by simp [u, hx]
  let ζ : Fin N → ZMod L → ℝ := fun i x =>
    P (u x) * (if i = k x then 1 else 0) + Q (u x) * (if i = prev (k x) then 1 else 0)
  refine ⟨a, b, ζ, hb_bounds, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    have h01 := hPQ01 (u x) (hu01 x).1 (hu01 x).2
    dsimp only [ζ]
    by_cases hi : i = k x
    · have hi' : i ≠ prev (k x) := fun h => hprev_ne (k x) (h.symm.trans hi)
      rw [ite_eq_left hi, ite_eq_right hi']
      simp [h01.1, h01.2.1]
    · by_cases hi' : i = prev (k x)
      · rw [ite_eq_right hi, ite_eq_left hi']
        simp [h01.2.2.1, h01.2.2.2]
      · simp [hi, hi']
  · intro x
    exact (two_sum_fin (k x) (prev (k x)) (hprev_ne (k x)) (P (u x)) (Q (u x))).trans (hPQ (u x))
  · intro x
    dsimp only [ζ]
    rcases hstep_x x with ⟨e1, _, e3⟩ | ⟨e1, e2, e3⟩
    · rw [e1]
      have e4 : ∀ i, (P (u (x + 1)) * (if i = k x then 1 else 0) +
            Q (u (x + 1)) * (if i = prev (k x) then 1 else 0) -
            (P (u x) * (if i = k x then 1 else 0) +
              Q (u x) * (if i = prev (k x) then 1 else 0))) ^ 2 =
          ((P (u (x + 1)) - P (u x)) * (if i = k x then 1 else 0) +
            (Q (u (x + 1)) - Q (u x)) * (if i = prev (k x) then 1 else 0)) ^ 2 := fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => e4 i, two_sum_fin (k x) (prev (k x)) (hprev_ne (k x))]
      refine (hlip _ _).trans ?_
      have h3 : |u (x + 1) - u x| ≤ 1 / (s : ℝ) := by
        dsimp only [u]; rw [e3]
        refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
        have h5 : ((r x + 1 : ℕ) : ℝ) / s - (r x : ℝ) / s = 1 / s := by push_cast; ring
        rw [h5, sub_self, abs_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / s)]
        exact max_le le_rfl (by positivity)
      have h4 : (u (x + 1) - u x) ^ 2 ≤ (1 / (s : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      calc 4 * (u (x + 1) - u x) ^ 2 ≤ 4 * (1 / (s : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left h4 (by norm_num)
        _ = 4 / (s : ℝ) ^ 2 := by ring
    · rw [hu0 _ e1, hu1 x (by omega), e2, hP0, hQ0, hP1, hQ1]
      exact le_of_eq_of_le (Finset.sum_eq_zero fun i _ => by ring) (by positivity)
  · intro i x hne
    dsimp only [ζ] at hne
    by_cases hi : i = k x
    · by_cases hr0 : r x = 0
      · exfalso; apply hne
        have h3 : i ≠ prev (k x) := fun h => hprev_ne (k x) (h.symm.trans hi)
        simp [hu0 x hr0, hP0, h3]
      · have h1 := (hr_spec x).1
        have h2 := (hb_bounds i).2
        rw [← hi] at h1
        refine ⟨r x, by omega, by omega, ?_⟩
        rw [hi]; exact hx_eq_k x
    · by_cases hi' : i = prev (k x)
      · by_cases hrs : s ≤ r x
        · exfalso; apply hne; simp [hu1 x hrs, hQ1, hi]
        · have h1 := (hb_bounds i).1
          have h2 := (hb_bounds i).2
          refine ⟨b i + r x, by omega, by omega, ?_⟩
          rw [hi']; exact hx_eq_prev x
      · exact (hne (by simp [hi, hi'])).elim
  · have hsub : (Finset.univ.filter fun x : ZMod L =>
        ¬∃ i : Fin N, ∀ y : ZMod L, |(torusCoord (y - x) : ℝ)| ≤ (K : ℝ) → ζ i y = 1) ⊆
        Finset.univ.filter fun x : ZMod L => r x < s + K ∨ b (k x) ≤ r x + K := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hgood
      push Not at hgood
      apply hx.2
      refine ⟨k x, fun y hy => ?_⟩
      have hK_int : -(K : ℤ) ≤ torusCoord (y - x) ∧ torusCoord (y - x) ≤ (K : ℤ) := by
        have habs := abs_le.mp hy
        exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
      set Δ : ℤ := torusCoord (y - x)
      have hy_eq : y = x + (Δ : ZMod L) := by
        rw [torusCoord_eq_cast, add_sub_cancel]
      have hnew_r : 0 ≤ (r x : ℤ) + Δ ∧ (r x : ℤ) + Δ < (b (k x) : ℤ) := by omega
      have hy_val : y.val = a (k x) + ((r x : ℤ) + Δ).toNat := by
        have hsum_lt : a (k x) + ((r x : ℤ) + Δ).toNat < L := by
          have := hab_le_L (k x); omega
        have hcast : y = ((a (k x) + ((r x : ℤ) + Δ).toNat : ℕ) : ZMod L) := by
          have h1 : (((r x : ℤ) + Δ).toNat : ZMod L) = (r x : ZMod L) + (Δ : ZMod L) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hnew_r.1, Int.cast_add, Int.cast_natCast]
          calc y = x + (Δ : ZMod L) := hy_eq
            _ = (a (k x) : ZMod L) + (r x : ZMod L) + (Δ : ZMod L) := congrArg (· + (Δ : ZMod L)) (hx_eq_k x)
            _ = (a (k x) : ZMod L) + ((r x : ZMod L) + (Δ : ZMod L)) := add_assoc _ _ _
            _ = (a (k x) : ZMod L) + (((r x : ℤ) + Δ).toNat : ZMod L) := by rw [← h1]
            _ = ((a (k x) + ((r x : ℤ) + Δ).toNat : ℕ) : ZMod L) := (Nat.cast_add _ _).symm
        rw [hcast, ZMod.val_natCast_of_lt hsum_lt]
      have hu := huniq y.val (k x) ((r x : ℤ) + Δ).toNat (by omega) hy_val
      have hky : k y = k x := by ext; exact hu.1
      have hry : s ≤ r y := by
        change s ≤ rNat y.val; rw [hu.2]; omega
      dsimp only [ζ]
      rw [hky, ite_eq_left rfl, ite_eq_right (hprev_ne (k x)).symm, hu1 y hry, hP1]
      ring
    have hcard_bad : (Finset.univ.filter fun x : ZMod L =>
        r x < s + K ∨ b (k x) ≤ r x + K).card ≤ N * (s + 2 * K) := by
      have hpart : (Finset.univ.filter fun x : ZMod L => r x < s + K ∨ b (k x) ≤ r x + K) ⊆
          (Finset.univ : Finset (Fin N)).biUnion fun i =>
            ((Finset.range (s + K)) ∪ Finset.Ico (b i - K) (b i)).image fun v : ℕ =>
              (a i : ZMod L) + (v : ZMod L) := by
        intro x hx
        have hcond := (Finset.mem_filter.mp hx).2
        have hrlt := (hr_spec x).1
        refine Finset.mem_biUnion.mpr ⟨k x, Finset.mem_univ _, Finset.mem_image.mpr ⟨r x, ?_, (hx_eq_k x).symm⟩⟩
        rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        rcases hcond with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨by omega, hrlt⟩
      refine (Finset.card_le_card hpart).trans (Finset.card_biUnion_le.trans ?_)
      calc ∑ i : Fin N, (((Finset.range (s + K)) ∪ Finset.Ico (b i - K) (b i)).image
              fun v : ℕ => (a i : ZMod L) + (v : ZMod L)).card
          ≤ ∑ i : Fin N, (s + 2 * K) := by
            refine Finset.sum_le_sum fun i _ => Finset.card_image_le.trans ?_
            refine (Finset.card_union_le _ _).trans ?_
            rw [Finset.card_range, Nat.card_Ico]; omega
        _ = N * (s + 2 * K) := by simp
    exact_mod_cast (Finset.card_le_card hsub).trans hcard_bad

/-- Equalized 1D partition of `ZMod L` into `N` intervals of lengths `q` or `q + 1` (with `S ≤ q ≤ 2 S`),
supporting ramp cutoffs of width `s` and `K`-thick plateaus. -/
private lemma one_dim_eq (s K S L : ℕ) [NeZero L]
    (hs : 1 ≤ s) (hS : 4 * s ≤ S) (hL : 2 * S ≤ L) :
    ∃ (N q : ℕ) (a b : Fin N → ℕ) (ζ : Fin N → ZMod L → ℝ),
      2 ≤ N ∧ N * S ≤ L ∧ S ≤ q ∧ q ≤ 2 * S ∧
      N * q ≤ L ∧ (∀ i, q ≤ b i ∧ b i ≤ q + 1) ∧
      (∀ i x, 0 ≤ ζ i x ∧ ζ i x ≤ 1) ∧
      (∀ x, ∑ i, ζ i x ^ 2 = 1) ∧
      (∀ x, ∑ i, (ζ i (x + 1) - ζ i x) ^ 2 ≤ 4 / (s : ℝ) ^ 2) ∧
      (∀ i x, ζ i x ≠ 0 → ∃ v : ℕ, 1 ≤ v ∧ v ≤ q + s ∧ x = (a i : ZMod L) + (v : ZMod L)) ∧
      ((Finset.univ.filter fun x : ZMod L =>
          ¬∃ i : Fin N, ∀ y : ZMod L, |(torusCoord (y - x) : ℝ)| ≤ (K : ℝ) → ζ i y = 1).card : ℝ) ≤
        (N : ℝ) * (s + 2 * K) := by
  have hS0 : 0 < S := by omega
  let N : ℕ := L / S
  have hN2 : 2 ≤ N := (Nat.le_div_iff_mul_le hS0).2 hL
  have hNpos : 0 < N := by omega
  have hNS : N * S ≤ L := Nat.div_mul_le_self L S
  have hNS_lt : L < (N + 1) * S := (Nat.div_lt_iff_lt_mul hS0).1 (Nat.lt_succ_self _)
  let q : ℕ := L / N
  let remL : ℕ := L % N
  have hLdiv : N * q + remL = L := Nat.div_add_mod L N
  have hrem_lt : remL < N := Nat.mod_lt L hNpos
  have hSq : S ≤ q := (Nat.le_div_iff_mul_le hNpos).2 (by linarith)
  have hq2S : q ≤ 2 * S := by
    have hlt : L < (2 * S) * N := by nlinarith
    have hlt2 : L / N < 2 * S := (Nat.div_lt_iff_lt_mul hNpos).2 hlt
    exact hlt2.le
  have hNq : N * q ≤ L := by omega
  obtain ⟨a, b, ζ, hb, h01, hsq, hst, hsup, hcol⟩ :=
    one_dim_eq_aux s K S L N q remL hs hS hN2 hSq hLdiv hrem_lt
  exact ⟨N, q, a, b, ζ, hN2, hNS, hSq, hq2S, hNq, hb, h01, hsq, hst, hsup, hcol⟩

private lemma pow_bound_win (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) (d : ℕ) :
    (1 + y) ^ d ≤ 1 + 3 ^ d * y := by
  induction d with
  | zero => simp [h0]
  | succ d ih =>
    have h3 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
    have h4 : (3 : ℝ) ^ d * (y * y) ≤ 3 ^ d * y :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h5 : y ≤ 3 ^ d * y := le_mul_of_one_le_left h0 h3
    have h6 : (3 : ℝ) ^ (d + 1) * y = 3 * (3 ^ d * y) := by ring
    calc (1 + y) ^ (d + 1) = (1 + y) ^ d * (1 + y) := pow_succ _ _
      _ ≤ (1 + 3 ^ d * y) * (1 + y) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + y + 3 ^ d * y + 3 ^ d * (y * y) := by ring
      _ ≤ 1 + 3 ^ (d + 1) * y := by rw [h6]; linarith

private lemma sum_prod_pi_win {d n : ℕ} (f : Fin d → Fin n → ℝ) :
    ∑ α : Fin d → Fin n, ∏ j, f j (α j) = ∏ j, ∑ i, f j i := by
  have h := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset (Fin n))) f
  rw [Fintype.piFinset_univ] at h
  exact h.symm

private lemma prod_diff_win {d n : ℕ} (a : Fin d) (f g : Fin d → Fin n → ℝ)
    (hfg : ∀ j, j ≠ a → f j = g j) (hg : ∀ j, ∑ i, g j i ^ 2 = 1) :
    ∑ α : Fin d → Fin n, (∏ j, f j (α j) - ∏ j, g j (α j)) ^ 2 = ∑ i, (f a i - g a i) ^ 2 := by
  have e : ∀ α : Fin d → Fin n, (∏ j, f j (α j) - ∏ j, g j (α j)) ^ 2 =
      ∏ j, (if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2) := by
    intro α
    have p1 := (Finset.mul_prod_erase Finset.univ (fun j => f j (α j)) (Finset.mem_univ a)).symm
    have p2 := (Finset.mul_prod_erase Finset.univ (fun j => g j (α j)) (Finset.mem_univ a)).symm
    have p3 := (Finset.mul_prod_erase Finset.univ
      (fun j => if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2) (Finset.mem_univ a)).symm
    have e1 : ∏ j ∈ Finset.univ.erase a, f j (α j) = ∏ j ∈ Finset.univ.erase a, g j (α j) :=
      Finset.prod_congr rfl fun j hj => by rw [hfg j (Finset.ne_of_mem_erase hj)]
    have e2 : ∏ j ∈ Finset.univ.erase a, (if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2) =
        (∏ j ∈ Finset.univ.erase a, g j (α j)) ^ 2 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [p3, e2, p1, p2, e1, ite_eq_left rfl]; ring
  have e' := sum_prod_pi_win fun j i => if j = a then (f j i - g j i) ^ 2 else g j i ^ 2
  rw [Finset.sum_congr rfl fun α _ => e α, e', Finset.prod_eq_single a]
  · exact Finset.sum_congr rfl fun i _ => ite_eq_left rfl
  · intro j _ hj; simp only [ite_eq_right hj]; exact hg j
  · intro h; exact absurd (Finset.mem_univ a) h

/-- **Cube-window cover on `(ℤ / Lℤ)^d`** with simultaneous IMS gradient, volume, `Ω`-overlap,
and `ℓ'`-plateau bounds. -/
private lemma windowBox_cover (d : Dim) (δ ℓ' : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hℓ' : 0 < ℓ') :
    ∃ C_win C_box : ℝ, 0 < C_win ∧ 0 < C_box ∧
      ∀ (ε : ℝ) (L : ℕ) [NeZero L] (Ω : Finset (Site d.toNat L)),
        0 < ε → ε ≤ 1 → C_win / ε ≤ (L : ℝ) →
        ∃ (nW : ℕ) (center : Fin nW → Site d.toNat L) (side : Fin nW → ℝ)
          (η : Fin nW → Site d.toNat L → ℝ),
          (∀ i, 0 < side i ∧ side i ≤ C_box / ε ∧ side i < (L : ℝ) / 2) ∧
          (∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) ∧
          (∀ x, ∑ i, (η i x) ^ 2 = 1) ∧
          (∀ i x, η i x ≠ 0 → x ∈ windowBox d L (1 / ε) (side i * ε) (center i)) ∧
          (∀ x y, (torusGraph d.toNat L).Adj x y → ∑ i, (η i x - η i y) ^ 2 ≤ δ * ε ^ 2) ∧
          (∑ i, ((windowBox d L (1 / ε) (side i * ε) (center i)).card : ℝ)) / (torusSites d L : ℝ) ≤ 1 + δ ∧
          (∑ i, ((Ω ∩ windowBox d L (1 / ε) (side i * ε) (center i)).card : ℝ)) ≤ (1 + δ) * (Ω.card : ℝ) ∧
          ((Finset.univ.filter fun x : Site d.toNat L =>
              ¬∃ i, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η i y = 1).card : ℝ) /
            (torusSites d L : ℝ) ≤ δ := by
  have hd_pos : 0 < d.toNat := by cases d <;> decide
  have hd_le3 : d.toNat ≤ 3 := by cases d <;> decide
  let Cs : ℝ := 3 / δ
  let CK : ℝ := ℓ' / 2 + 2
  let CS : ℝ := max (4 * Cs) (max (3 ^ d.toNat * (Cs + 4) / δ) (d.toNat * (Cs + 2 * CK) / δ)) + 2
  have hCs : 0 < Cs := by dsimp only [Cs]; positivity
  have hCK : 0 < CK := by dsimp only [CK]; positivity
  have hCS : 0 < CS := by
    dsimp only [CS]
    have : (0 : ℝ) ≤ max (4 * Cs) (max (3 ^ d.toNat * (Cs + 4) / δ) (d.toNat * (Cs + 2 * CK) / δ)) :=
      le_max_of_le_left (by positivity)
    linarith
  let C_box : ℝ := 2 * (CS + 1) + Cs + 4
  let C_win : ℝ := 4 * C_box + 4 * (CS + 1)
  have hC_box : 0 < C_box := by dsimp only [C_box]; positivity
  have hC_win : 0 < C_win := by dsimp only [C_win]; positivity
  refine ⟨C_win, C_box, hC_win, hC_box, ?_⟩
  intro ε L _ Ω hε hε1 hL
  have hδε : 0 < δ * ε := mul_pos hδ hε
  let s : ℕ := ⌈2 / (δ * ε)⌉₊
  have hs1 : 2 / (δ * ε) ≤ (s : ℝ) := Nat.le_ceil _
  have hs2 : (s : ℝ) ≤ Cs / ε := by
    have h1 : (s : ℝ) < 2 / (δ * ε) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ 1 / (δ * ε) := (one_le_div hδε).2 (by nlinarith)
    have h3 : 2 / (δ * ε) + 1 / (δ * ε) = Cs / ε := by dsimp only [Cs]; field_simp; ring
    linarith
  have hs_pos : 1 ≤ s := by
    have : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs1
    exact_mod_cast this
  let K : ℕ := ⌈ℓ' / (2 * ε)⌉₊ + 1
  have hK1 : ℓ' / (2 * ε) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hK2 : (K : ℝ) ≤ CK / ε := by
    have h1 : (⌈ℓ' / (2 * ε)⌉₊ : ℝ) < ℓ' / (2 * ε) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (K : ℝ) < ℓ' / (2 * ε) + 2 := by dsimp only [K]; push_cast; linarith
    have h3 : 2 ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
    have h4 : ℓ' / (2 * ε) + 2 / ε = CK / ε := by dsimp only [CK]; field_simp
    linarith
  let S : ℕ := ⌈CS / ε⌉₊
  have hS1 : CS / ε ≤ (S : ℝ) := Nat.le_ceil _
  have hS2 : (S : ℝ) ≤ (CS + 1) / ε := by
    have h1 : (S : ℝ) < CS / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ 1 / ε := (one_le_div hε).2 hε1
    have h3 : CS / ε + 1 / ε = (CS + 1) / ε := by ring
    linarith
  have h4sS : 4 * s ≤ S := by
    have h4 : (4 : ℝ) * (s : ℝ) ≤ (S : ℝ) := by
      have hc : 4 * Cs ≤ CS := le_trans (le_max_left _ _) (by dsimp only [CS]; linarith)
      calc (4 : ℝ) * (s : ℝ) ≤ 4 * (Cs / ε) := by gcongr
        _ = (4 * Cs) / ε := by ring
        _ ≤ CS / ε := div_le_div_of_nonneg_right hc hε.le
        _ ≤ (S : ℝ) := hS1
    exact_mod_cast h4
  have h2SL : 2 * S ≤ L := by
    have h2 : (2 : ℝ) * (S : ℝ) ≤ (L : ℝ) := by
      calc (2 : ℝ) * (S : ℝ) ≤ 2 * ((CS + 1) / ε) := by gcongr
        _ = (2 * (CS + 1)) / ε := by ring
        _ ≤ C_win / ε := div_le_div_of_nonneg_right (by dsimp only [C_win]; linarith) hε.le
        _ ≤ (L : ℝ) := hL
    exact_mod_cast h2
  obtain ⟨N, q, a, b, ζ1, hN2, hNS, hSq, hq2S, hNq, hb_bds, hζ01, hζsq, hζstep, hζsupp, hζcol⟩ :=
    one_dim_eq s K S L hs_pos h4sS h2SL
  let mid : ℕ := (q + s + 1) / 2
  let half : ℕ := (q + s + 2) / 2
  let sideVal : ℝ := (2 * half : ℕ)
  have hside_pos : 0 < sideVal := by
    dsimp only [sideVal, half]; have : 1 ≤ half := by omega
    exact_mod_cast (by omega : 0 < 2 * half)
  have hside_le_box : sideVal ≤ C_box / ε := by
    have h1 : sideVal ≤ (q : ℝ) + (s : ℝ) + 2 := by
      dsimp only [sideVal, half]; exact_mod_cast (by omega : 2 * ((q + s + 2) / 2) ≤ q + s + 2)
    have hq_le : (q : ℝ) ≤ 2 * ((CS + 1) / ε) :=
      le_trans (by exact_mod_cast hq2S) (mul_le_mul_of_nonneg_left hS2 (by norm_num))
    have h2 : 2 ≤ 4 / ε := by rw [le_div_iff₀ hε]; linarith
    calc sideVal ≤ (q : ℝ) + (s : ℝ) + 2 := h1
      _ ≤ 2 * ((CS + 1) / ε) + Cs / ε + 4 / ε := by linarith
      _ = C_box / ε := by dsimp only [C_box]; ring
  have hside_halfL : sideVal < (L : ℝ) / 2 := by
    have h1 : C_box / ε ≤ (L : ℝ) / 4 := by
      have hle : 4 * C_box ≤ C_win := by dsimp only [C_win]; linarith
      have h2 : 4 * (C_box / ε) ≤ C_win / ε := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hle hε.le
      linarith
    linarith
  have h2half_ltL : 2 * half < L := by
    have : (2 * half : ℝ) < (L : ℝ) / 2 := by simpa [sideVal] using hside_halfL
    have : ((2 * half : ℕ) : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast this
  have h4half_ltL : 4 * half < L := by
    have : ((2 * half : ℕ) : ℝ) < (L : ℝ) / 2 := by simpa [sideVal] using hside_halfL
    have : ((4 * half : ℕ) : ℝ) < (L : ℝ) := by push_cast at this ⊢; linarith
    exact_mod_cast this
  -- Volume ratio bound in d dimensions
  have hvol_ratio : ((N : ℝ) * (2 * half + 1)) ^ d.toNat ≤ (1 + δ) * (L : ℝ) ^ d.toNat := by
    have h2h : (2 * half + 1 : ℝ) ≤ (q : ℝ) + (s : ℝ) + 3 := by
      dsimp only [half]; exact_mod_cast (by omega : 2 * ((q + s + 2) / 2) + 1 ≤ q + s + 3)
    have hN_le : (N : ℝ) ≤ (L : ℝ) / (S : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < S))]
      exact_mod_cast hNS
    have hNq_le : (N : ℝ) * (q : ℝ) ≤ (L : ℝ) := by exact_mod_cast hNq
    have hy_le : ((s : ℝ) + 3) / (S : ℝ) ≤ δ / 3 ^ d.toNat := by
      have hSpos : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
      rw [div_le_div_iff₀ hSpos (by positivity)]
      have hc : 3 ^ d.toNat * (Cs + 4) / δ ≤ CS :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (by dsimp only [CS]; linarith))
      have hc' : 3 ^ d.toNat * (Cs + 4) ≤ CS * δ := (div_le_iff₀ hδ).mp hc
      have h3 : (3 : ℝ) ≤ 4 / ε := by rw [le_div_iff₀ hε]; linarith
      calc ((s : ℝ) + 3) * 3 ^ d.toNat ≤ (Cs / ε + 4 / ε) * 3 ^ d.toNat := by gcongr
        _ = (3 ^ d.toNat * (Cs + 4)) / ε := by ring
        _ ≤ (CS * δ) / ε := div_le_div_of_nonneg_right hc' hε.le
        _ = δ * (CS / ε) := by ring
        _ ≤ δ * (S : ℝ) := mul_le_mul_of_nonneg_left hS1 hδ.le
    have hy1 : ((s : ℝ) + 3) / (S : ℝ) ≤ 1 := by
      have : δ / 3 ^ d.toNat ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact hδ1.trans (one_le_pow₀ (by norm_num))
      exact hy_le.trans this
    have hbase : (N : ℝ) * (2 * half + 1) ≤ (L : ℝ) * (1 + ((s : ℝ) + 3) / (S : ℝ)) := by
      have hSpos : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
      calc (N : ℝ) * (2 * half + 1) ≤ (N : ℝ) * ((q : ℝ) + (s : ℝ) + 3) := by gcongr
        _ = (N : ℝ) * (q : ℝ) + (N : ℝ) * ((s : ℝ) + 3) := by ring
        _ ≤ (L : ℝ) + ((L : ℝ) / (S : ℝ)) * ((s : ℝ) + 3) := by gcongr
        _ = (L : ℝ) * (1 + ((s : ℝ) + 3) / (S : ℝ)) := by ring
    calc ((N : ℝ) * (2 * half + 1)) ^ d.toNat
        ≤ ((L : ℝ) * (1 + ((s : ℝ) + 3) / (S : ℝ))) ^ d.toNat :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ = (L : ℝ) ^ d.toNat * (1 + ((s : ℝ) + 3) / (S : ℝ)) ^ d.toNat := mul_pow _ _ _
      _ ≤ (L : ℝ) ^ d.toNat * (1 + 3 ^ d.toNat * (((s : ℝ) + 3) / (S : ℝ))) :=
          mul_le_mul_of_nonneg_left (pow_bound_win _ (by positivity) hy1 d.toNat) (by positivity)
      _ ≤ (L : ℝ) ^ d.toNat * (1 + δ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := mul_le_mul_of_nonneg_left hy_le (by positivity : (0 : ℝ) ≤ 3 ^ d.toNat)
          rw [mul_div_cancel₀ _ (by positivity : (3 : ℝ) ^ d.toNat ≠ 0)] at this
          linarith
      _ = (1 + δ) * (L : ℝ) ^ d.toNat := mul_comm _ _
  -- Product boxes before translation: center_0 α j = a (α j) + mid
  let center0 : (Fin d.toNat → Fin N) → Site d.toNat L :=
    fun α j => (a (α j) : ZMod L) + (mid : ZMod L)
  let Q0 : (Fin d.toNat → Fin N) → Finset (Site d.toNat L) :=
    fun α => windowBox d L (1 / ε) (sideVal * ε) (center0 α)
  have hside_simp : sideVal * ε * (1 / ε) / 2 = (half : ℝ) := by
    dsimp only [sideVal]; push_cast; field_simp
  have hQ0_card : ∀ α, ((Q0 α).card : ℝ) ≤ ((2 * half + 1 : ℕ) : ℝ) ^ d.toNat := by
    intro α
    have hprod : Q0 α = Fintype.piFinset fun j : Fin d.toNat =>
        Finset.univ.filter fun y : ZMod L => |(torusCoord (y - center0 α j) : ℝ)| ≤ (half : ℝ) := by
      ext y
      simp only [Q0, windowBox, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        hside_simp]
    rw [hprod, Fintype.card_piFinset]
    push_cast
    calc (∏ j : Fin d.toNat, ((Finset.univ.filter fun y : ZMod L =>
              |(torusCoord (y - center0 α j) : ℝ)| ≤ (half : ℝ)).card : ℝ))
        ≤ ∏ _j : Fin d.toNat, ((2 * half + 1 : ℕ) : ℝ) :=
          real_prod_le_prod' Finset.univ _ _ (fun _ _ => Nat.cast_nonneg _)
            (fun j _ => by exact_mod_cast card_torusCoord_ball_1d h2half_ltL (center0 α j))
      _ = ((2 * half + 1 : ℕ) : ℝ) ^ d.toNat := by simp
      _ = (2 * (half : ℝ) + 1) ^ d.toNat := by push_cast; rfl
  have hQ0_sum : ∑ α : Fin d.toNat → Fin N, ((Q0 α).card : ℝ) ≤ (1 + δ) * (torusSites d L : ℝ) := by
    calc ∑ α : Fin d.toNat → Fin N, ((Q0 α).card : ℝ)
        ≤ ∑ _α : Fin d.toNat → Fin N, ((2 * half + 1 : ℕ) : ℝ) ^ d.toNat :=
          Finset.sum_le_sum fun α _ => hQ0_card α
      _ = ((N : ℝ) * (2 * half + 1)) ^ d.toNat := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; rw [mul_pow]
      _ ≤ (1 + δ) * (torusSites d L : ℝ) := by
          simpa only [torusSites, Nat.cast_pow] using hvol_ratio
  -- Choose a translation t ∈ Site d L so that ∑_α |Ω ∩ (Q0 α + t)| ≤ (1 + δ) |Ω|
  have havg_t : ∃ t : Site d.toNat L,
      ∑ α : Fin d.toNat → Fin N,
        ((Ω ∩ windowBox d L (1 / ε) (sideVal * ε) (fun j => center0 α j + t j)).card : ℝ) ≤
        (1 + δ) * (Ω.card : ℝ) := by
    have hne : (Finset.univ : Finset (Site d.toNat L)).Nonempty := ⟨0, Finset.mem_univ _⟩
    have hsum_t : ∑ t : Site d.toNat L, ∑ α : Fin d.toNat → Fin N,
        ((Ω ∩ windowBox d L (1 / ε) (sideVal * ε) (fun j => center0 α j + t j)).card : ℝ) =
        (∑ α : Fin d.toNat → Fin N, ((Q0 α).card : ℝ)) * (Ω.card : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hcard_eq : ∀ t : Site d.toNat L,
          ((Ω ∩ windowBox d L (1 / ε) (sideVal * ε) (fun j => center0 α j + t j)).card : ℝ) =
          ∑ x ∈ Ω, if x - t ∈ Q0 α then (1 : ℝ) else 0 := by
        intro t
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1; congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_inter, Q0, windowBox, Finset.mem_univ, true_and,
          Pi.sub_apply]
        refine and_congr_right fun _ => forall_congr' fun j => ?_
        rw [show x j - t j - center0 α j = x j - (center0 α j + t j) by ring]
      simp_rw [hcard_eq]
      rw [Finset.sum_comm]
      calc ∑ x ∈ Ω, ∑ t : Site d.toNat L, (if x - t ∈ Q0 α then (1 : ℝ) else 0)
          = ∑ _x ∈ Ω, ((Q0 α).card : ℝ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            let e : Site d.toNat L ≃ Site d.toNat L :=
              { toFun := fun t => x - t
                invFun := fun y => x - y
                left_inv := fun t => by simp
                right_inv := fun y => by simp }
            exact (Equiv.sum_comp e (fun y => if y ∈ Q0 α then (1 : ℝ) else 0)).trans (by simp)
        _ = ((Q0 α).card : ℝ) * (Ω.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard_univ : ((Finset.univ : Finset (Site d.toNat L)).card : ℝ) = (torusSites d L : ℝ) := by
      simp [torusSites, ZMod.card]
    have hkey : ∑ t : Site d.toNat L, ∑ α : Fin d.toNat → Fin N,
        ((Ω ∩ windowBox d L (1 / ε) (sideVal * ε) (fun j => center0 α j + t j)).card : ℝ) ≤
        ∑ _t : Site d.toNat L, (1 + δ) * (Ω.card : ℝ) := by
      rw [hsum_t, Finset.sum_const, nsmul_eq_mul, hcard_univ]
      have h1 := mul_le_mul_of_nonneg_right hQ0_sum (Nat.cast_nonneg Ω.card)
      linarith
    obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le hne hkey
    exact ⟨t, ht⟩
  obtain ⟨t, ht_Ω⟩ := havg_t
  -- Reindex Fin d.toNat → Fin N into Fin (N ^ d.toNat)
  let eqv : Fin (Fintype.card (Fin d.toNat → Fin N)) ≃ (Fin d.toNat → Fin N) :=
    (Fintype.equivFin _).symm
  let center : Fin (Fintype.card (Fin d.toNat → Fin N)) → Site d.toNat L :=
    fun i j => center0 (eqv i) j + t j
  let η : Fin (Fintype.card (Fin d.toNat → Fin N)) → Site d.toNat L → ℝ :=
    fun i x => ∏ j : Fin d.toNat, ζ1 (eqv i j) (x j - t j)
  refine ⟨Fintype.card (Fin d.toNat → Fin N), center, fun _ => sideVal, η,
    fun _ => ⟨hside_pos, hside_le_box, hside_halfL⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    exact ⟨Finset.prod_nonneg fun j _ => (hζ01 _ _).1,
      (real_prod_le_prod' Finset.univ _ (fun _ => (1 : ℝ)) (fun j _ => (hζ01 _ _).1)
        (fun j _ => (hζ01 _ _).2)).trans (by simp)⟩
  · intro x
    rw [Equiv.sum_comp eqv (fun α => (∏ j : Fin d.toNat, ζ1 (α j) (x j - t j)) ^ 2)]
    simp_rw [← Finset.prod_pow]
    rw [sum_prod_pi_win fun j k => ζ1 k (x j - t j) ^ 2]
    exact Finset.prod_eq_one fun j _ => hζsq _
  · intro i x hne
    have hprod_ne : ∀ j : Fin d.toNat, ζ1 (eqv i j) (x j - t j) ≠ 0 :=
      fun j => Finset.prod_ne_zero_iff.mp hne j (Finset.mem_univ j)
    simp only [windowBox, Finset.mem_filter, Finset.mem_univ, true_and, hside_simp]
    intro j
    obtain ⟨v, hv1, hv2, hxv⟩ := hζsupp (eqv i j) (x j - t j) (hprod_ne j)
    let dZ : ℤ := (v : ℤ) - (mid : ℤ)
    have hdiff : x j - center i j = (dZ : ZMod L) := by
      have hx' : x j = (a (eqv i j) : ZMod L) + (v : ZMod L) + t j := by
        have := eq_add_of_sub_eq hxv; rw [this]
      dsimp only [center, center0, dZ]
      rw [hx', Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; ring
    have hlo : -(L : ℤ) < 2 * dZ := by
      dsimp only [dZ, mid, half] at h4half_ltL ⊢; omega
    have hhi : 2 * dZ ≤ (L : ℤ) := by
      dsimp only [dZ, mid, half] at h4half_ltL ⊢; omega
    have htc := torusCoord_val_int dZ hlo hhi
    rw [hdiff, htc, abs_le]
    have hZ1 : -((half : ℕ) : ℤ) ≤ dZ := by dsimp only [dZ, mid, half]; omega
    have hZ2 : dZ ≤ ((half : ℕ) : ℤ) := by dsimp only [dZ, mid, half]; omega
    exact ⟨by exact_mod_cast hZ1, by exact_mod_cast hZ2⟩
  · intro x y hadj
    have hstep_le : ∀ (z : Site d.toNat L) (c : Fin d.toNat),
        ∑ i, (η i (z + Pi.single c (1 : ZMod L)) - η i z) ^ 2 ≤ δ * ε ^ 2 := by
      intro z c
      let z' : Site d.toNat L := z + Pi.single c (1 : ZMod L)
      change ∑ i, (η i z' - η i z) ^ 2 ≤ δ * ε ^ 2
      rw [Equiv.sum_comp eqv (fun α =>
        (∏ j : Fin d.toNat, ζ1 (α j) (z' j - t j) -
          ∏ j : Fin d.toNat, ζ1 (α j) (z j - t j)) ^ 2)]
      have h1 : ∀ j, j ≠ c → (fun k => ζ1 k (z' j - t j)) = fun k => ζ1 k (z j - t j) := by
        intro j hj; funext k
        have : z' j = z j := by dsimp only [z']; simp [Pi.add_apply, Pi.single_eq_of_ne hj]
        rw [this]
      rw [prod_diff_win c _ _ h1 (fun j => hζsq (z j - t j))]
      have h2 : z' c - t c = (z c - t c) + 1 := by
        have : z' c = z c + 1 := by dsimp only [z']; simp [Pi.add_apply, Pi.single_eq_same]
        rw [this]; ring
      rw [h2]
      refine (hζstep (z c - t c)).trans ?_
      have hspos : (0 : ℝ) < s := by exact_mod_cast hs_pos
      rw [div_le_iff₀ (pow_pos hspos 2)]
      rw [div_le_iff₀ hδε] at hs1
      have hsq : (2 : ℝ) ^ 2 ≤ ((s : ℝ) * (δ * ε)) ^ 2 := pow_le_pow_left₀ (by norm_num) hs1 2
      have hle1 : δ * (δ * ε ^ 2 * (s : ℝ) ^ 2) ≤ 1 * (δ * ε ^ 2 * (s : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hδ1 (by positivity)
      linarith [show ((s : ℝ) * (δ * ε)) ^ 2 = δ * (δ * ε ^ 2 * (s : ℝ) ^ 2) by ring]
    obtain ⟨_, c, rfl | rfl⟩ := hadj
    · simpa only [sub_sq_comm] using hstep_le x c
    · exact hstep_le y c
  · have hQ_shift : ∀ α, (windowBox d L (1 / ε) (sideVal * ε) (fun j => center0 α j + t j)).card =
        (Q0 α).card := by
      intro α
      refine Finset.card_bij (fun y _ => y - t) ?_ (fun y₁ _ y₂ _ h => by
        simpa using congrArg (· + t) h) ?_
      · intro y hy
        simp only [Q0, windowBox, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply] at hy ⊢
        intro j
        simpa only [show y j - t j - center0 α j = y j - (center0 α j + t j) by ring] using hy j
      · intro y hy
        refine ⟨y + t, ?_, by simp⟩
        simp only [Q0, windowBox, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        intro j
        simpa only [Pi.add_apply, show y j + t j - (center0 α j + t j) = y j - center0 α j by ring] using hy j
    have hsum : ∑ i, ((windowBox d L (1 / ε) (sideVal * ε) (center i)).card : ℝ) =
        ∑ α, ((Q0 α).card : ℝ) := by
      rw [Equiv.sum_comp eqv (fun α =>
        ((windowBox d L (1 / ε) (sideVal * ε) (fun j => center0 α j + t j)).card : ℝ))]
      exact Finset.sum_congr rfl fun α _ => by exact_mod_cast hQ_shift α
    rw [hsum, div_le_iff₀ (InfiniteVolume.sites_pos d L)]
    exact hQ0_sum
  · rw [Equiv.sum_comp eqv (fun α =>
      ((Ω ∩ windowBox d L (1 / ε) (sideVal * ε) (fun j => center0 α j + t j)).card : ℝ))]
    exact ht_Ω
  · -- Collar fraction in d dimensions
    let bad1 : Finset (ZMod L) := Finset.univ.filter fun u : ZMod L =>
      ¬∃ k : Fin N, ∀ v : ZMod L, |(torusCoord (v - u) : ℝ)| ≤ (K : ℝ) → ζ1 k v = 1
    have hsub : (Finset.univ.filter fun x : Site d.toNat L =>
        ¬∃ i, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η i y = 1) ⊆
        (Finset.univ : Finset (Fin d.toNat)).biUnion fun j =>
          Finset.univ.filter fun x : Site d.toNat L => x j - t j ∈ bad1 := by
      intro x hx
      rw [Finset.mem_filter] at hx
      by_contra hnb
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, not_exists] at hnb
      apply hx.2
      have hgood : ∀ j : Fin d.toNat, ∃ k : Fin N,
          ∀ v : ZMod L, |(torusCoord (v - (x j - t j)) : ℝ)| ≤ (K : ℝ) → ζ1 k v = 1 := by
        intro j
        have hnj := hnb j
        simp only [bad1, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnj
        exact hnj
      choose α hα using hgood
      refine ⟨eqv.symm α, fun y hy => ?_⟩
      dsimp only [η]
      rw [Equiv.apply_symm_apply]
      refine Finset.prod_eq_one fun j _ => hα j (y j - t j) ?_
      have hyj := (Finset.mem_filter.mp hy).2 j
      have heq : y j - t j - (x j - t j) = y j - x j := by ring
      rw [heq]
      have hbd : ℓ' * (1 / ε) / 2 = ℓ' / (2 * ε) := by ring
      rw [hbd] at hyj
      exact hyj.trans hK1
    have hcard_j : ∀ j : Fin d.toNat,
        ((Finset.univ.filter fun x : Site d.toNat L => x j - t j ∈ bad1).card : ℝ) =
        (bad1.card : ℝ) * (L : ℝ) ^ (d.toNat - 1) := by
      intro j
      let e : Site d.toNat L ≃ ZMod L × ({i : Fin d.toNat // i ≠ j} → ZMod L) :=
        { toFun := fun x => (x j - t j, fun i => x i.1)
          invFun := fun p i => if h : i = j then p.1 + t j else p.2 ⟨i, h⟩
          left_inv := fun x => by funext i; by_cases h : i = j <;> simp [h]
          right_inv := fun p => by
            ext
            · simp
            · rename_i i; simp [i.2] }
      have hbij : (Finset.univ.filter fun x : Site d.toNat L => x j - t j ∈ bad1).card =
          (bad1 ×ˢ (Finset.univ : Finset ({i : Fin d.toNat // i ≠ j} → ZMod L))).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
        · intro x hx
          simp only [Finset.mem_product, Finset.mem_univ, and_true]
          exact (Finset.mem_filter.mp hx).2
        · intro p hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa [e] using (Finset.mem_product.mp hp).1
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
      push_cast; rfl
    have hcard_tot : ((Finset.univ.filter fun x : Site d.toNat L =>
        ¬∃ i, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η i y = 1).card : ℝ) ≤
        (d.toNat : ℝ) * (bad1.card : ℝ) * (L : ℝ) ^ (d.toNat - 1) := by
      have h1 : (Finset.univ.filter fun x : Site d.toNat L =>
          ¬∃ i, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η i y = 1).card ≤
          ∑ j : Fin d.toNat, (Finset.univ.filter fun x : Site d.toNat L => x j - t j ∈ bad1).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      calc _ ≤ ∑ j : Fin d.toNat,
              ((Finset.univ.filter fun x : Site d.toNat L => x j - t j ∈ bad1).card : ℝ) := by
            exact_mod_cast h1
        _ = ∑ _j : Fin d.toNat, (bad1.card : ℝ) * (L : ℝ) ^ (d.toNat - 1) :=
            Finset.sum_congr rfl fun j _ => hcard_j j
        _ = (d.toNat : ℝ) * (bad1.card : ℝ) * (L : ℝ) ^ (d.toNat - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
    rw [div_le_iff₀ (InfiniteVolume.sites_pos d L)]
    have hLpow : (torusSites d L : ℝ) = (L : ℝ) * (L : ℝ) ^ (d.toNat - 1) := by
      unfold torusSites; push_cast
      rw [← pow_succ', Nat.sub_add_cancel hd_pos]
    rw [hLpow]
    have hd_bad : (d.toNat : ℝ) * (bad1.card : ℝ) ≤ δ * (L : ℝ) := by
      have hSpos : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
      have hNS' : (N : ℝ) * (S : ℝ) ≤ (L : ℝ) := by exact_mod_cast hNS
      have hc : (d.toNat : ℝ) * (Cs + 2 * CK) / δ ≤ CS :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (by dsimp only [CS]; linarith))
      have hc' : (d.toNat : ℝ) * (Cs + 2 * CK) ≤ CS * δ := (div_le_iff₀ hδ).mp hc
      have h1 : (d.toNat : ℝ) * ((s : ℝ) + 2 * (K : ℝ)) ≤ δ * (S : ℝ) := by
        calc (d.toNat : ℝ) * ((s : ℝ) + 2 * (K : ℝ))
            ≤ (d.toNat : ℝ) * (Cs / ε + 2 * (CK / ε)) := by gcongr
          _ = ((d.toNat : ℝ) * (Cs + 2 * CK)) / ε := by ring
          _ ≤ (CS * δ) / ε := div_le_div_of_nonneg_right hc' hε.le
          _ = δ * (CS / ε) := by ring
          _ ≤ δ * (S : ℝ) := mul_le_mul_of_nonneg_left hS1 hδ.le
      calc (d.toNat : ℝ) * (bad1.card : ℝ)
          ≤ (d.toNat : ℝ) * ((N : ℝ) * ((s : ℝ) + 2 * (K : ℝ))) :=
            mul_le_mul_of_nonneg_left hζcol (Nat.cast_nonneg _)
        _ = (N : ℝ) * ((d.toNat : ℝ) * ((s : ℝ) + 2 * (K : ℝ))) := by ring
        _ ≤ (N : ℝ) * (δ * (S : ℝ)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = δ * ((N : ℝ) * (S : ℝ)) := by ring
        _ ≤ δ * (L : ℝ) := mul_le_mul_of_nonneg_left hNS' hδ.le
    calc ((Finset.univ.filter fun x : Site d.toNat L =>
            ¬∃ i, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η i y = 1).card : ℝ)
        ≤ (d.toNat : ℝ) * (bad1.card : ℝ) * (L : ℝ) ^ (d.toNat - 1) := hcard_tot
      _ ≤ (δ * (L : ℝ)) * (L : ℝ) ^ (d.toNat - 1) :=
          mul_le_mul_of_nonneg_right hd_bad (by positivity)
      _ = δ * ((L : ℝ) * (L : ℝ) ^ (d.toNat - 1)) := by ring

end WindowCover

/-! ### Section 3: General-`L` (even or odd) Fock-to-`TJConf` bridge -/

section GeneralGauge

private lemma norm_one_sub_exp_I_le (θ : ℝ) : ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ≤ |θ| := by
  have h1 : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.one_im]
    linear_combination Real.sin_sq_add_cos_sq θ
  have hcos : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [norm_sub_rev, h1, sq_abs]; linarith
  exact le_of_sq_le_sq hsq (abs_nonneg θ)

private lemma complex_sub_sq_twist (a b β : ℂ) (hβ : ‖β‖ = 1) {t : ℝ} (ht : 0 < t) :
    ‖a - b‖ ^ 2 ≤ (1 + t) * ‖a - β * b‖ ^ 2 + (1 + 1 / t) * ‖1 - β‖ ^ 2 * ‖b‖ ^ 2 := by
  have heq : a - b = (a - β * b) + (β - 1) * b := by ring
  rw [heq]
  have htri : ‖(a - β * b) + (β - 1) * b‖ ≤ ‖a - β * b‖ + ‖(β - 1) * b‖ := norm_add_le _ _
  have hreal : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ 2 ≤ (1 + t) * x ^ 2 + (1 + 1 / t) * y ^ 2 := by
    intro x y _ _
    have h0 : 0 ≤ (t * x - y) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
    have h2 : (t * x - y) ^ 2 / t = t * x ^ 2 + (1 / t) * y ^ 2 - 2 * x * y := by field_simp; ring
    rw [h2] at h0; linarith [add_sq x y]
  have h1 := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (hreal _ _ (norm_nonneg _) (norm_nonneg _))
  rw [norm_mul, mul_pow, norm_sub_rev β 1] at h1
  linarith

/-- Sign-only vacancy gauge (works on ANY finite graph without bipartiteness):
every bond hop picks up a uniform `-1` sign relative to `holeSign`. -/
private lemma sign_only_gauge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (s : SignRule (V × Fin 2)) (s' : SignRule V) :
    ∃ g : TJConf V → ℝ, (∀ η, g η * g η = 1) ∧
      ∀ x y η σ, G.Adj x y → η x = none → η y = some σ →
        hopAmp s (x, σ) (y, σ) (emb η) = -(g (swapAt x y η) * g η * holeSign s' x y η) := by
  obtain ⟨gF, hgF, hhop⟩ := exists_hopGauge (liftSign s') s
  let w : V → ℝ := fun z => colSign s' z
  have hw : ∀ z, w z * w z = 1 := fun z => colSign_mul_self s' z
  let gV : Finset V → ℝ := fun T => ∏ z ∈ T, w z
  have hgV : ∀ T, gV T * gV T = 1 := fun T => prod_mul_self_eq_one T w hw
  refine ⟨fun η => gF (emb η) * gV (holes η), fun η => ?_, ?_⟩
  · linear_combination (gV (holes η) * gV (holes η)) * hgF (emb η) + hgV (holes η)
  · intro x y η σ _ hx hy
    have hxS : (x, σ) ∉ emb η := by simp [mem_emb, hx]
    have hyS : (y, σ) ∈ emb η := by simp [mem_emb, hy]
    have hxh : x ∈ holes η := by simp [mem_holes, hx]
    have hyh : y ∉ holes η := by simp [mem_holes, hy]
    have h1 : gV (holes (swapAt x y η)) * gV (holes η) = w y * w x := by
      rw [holes_swapAt_hop hx (by simp [hy])]
      exact prod_hopTo_mul w hw hxh hyh
    have h2 : hopAmp s' x y (holes η)ᶜ * holeSign s' x y η = -(colSign s' y * colSign s' x) := by
      rw [holeSign_eq_hopAmp]
      exact hopAmp_compl s' hxh hyh
    have h3 : holeSign s' x y η * holeSign s' x y η = 1 := by
      rw [holeSign_eq_hopAmp]; exact hopAmp_mul_self _ _ _ _
    have h4 : hopAmp s' x y (holes η)ᶜ = -(gV (holes (swapAt x y η)) * gV (holes η) * holeSign s' x y η) := by
      rw [h1]
      change _ = -(colSign s' y * colSign s' x * holeSign s' x y η)
      linear_combination (-hopAmp s' x y (holes η)ᶜ) * h3 + holeSign s' x y η * h2
    change _ = -(gF (emb (swapAt x y η)) * gV (holes (swapAt x y η)) *
      (gF (emb η) * gV (holes η)) * holeSign s' x y η)
    rw [hhop _ _ _ hyS hxS, hopAmp_liftSign s' hx hy, emb_swapAt_hop hx hy, h4]
    ring

/-- **General-`L` (even OR odd) Fock-to-`TJConf` bridge:**
For any `L ≥ 3`, any projected `h`-hole unit vector `ψ`, and any `t > 0`, there is a `U(1)`-gauged
vacancy amplitude `φ : TJConf (Site d.toNat L) → ℂ` with identical hole probabilities and norm,
whose standard kinetic form `kin φ` is bounded by `(1 + t) ⟨K_op⟩_ψ + (1 + 1/t) d (π/L)² h`. -/
private lemma gauge_kin_le (d : Dim) (L h : ℕ) [NeZero L] (hL : 3 ≤ L) (hh : h ≤ torusSites d L)
    (ψ : Fock (Site d.toNat L × Fin 2))
    (hψP : ψ ∈ projectedSpace (Site d.toNat L))
    (hψE : ψ ∈ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h))
    (hψ1 : ‖ψ‖ = 1) {t : ℝ} (ht : 0 < t) :
    ∃ φ : TJConf (Site d.toNat L) → ℂ,
      SuppOn (fun η => (holes η).card = h) φ ∧
      nsq φ = 1 ∧
      (∀ x, vacProb x φ = (⟪ψ, emptyOp x ψ⟫_ℂ).re) ∧
      let K_op := projectionOp (Site d.toNat L) * hoppingOp (torusGraph d.toNat L) *
        projectionOp (Site d.toNat L) + ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
      0 ≤ (⟪ψ, K_op ψ⟫_ℂ).re ∧
      kin (stdSign (Site d.toNat L)) (torusGraph d.toNat L) φ ≤
        (1 + t) * (⟪ψ, K_op ψ⟫_ℂ).re +
          (1 + 1 / t) * (d.toReal * (Real.pi / (L : ℝ)) ^ 2) * (h : ℝ) := by
  let V := Site d.toNat L
  let G := torusGraph d.toNat L
  obtain ⟨g₀, hg₀_sq, hg₀_hop⟩ := sign_only_gauge G (stdSign (V × Fin 2)) (stdSign V)
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  let m : ℕ := L / 2
  let θstep : ℝ := 2 * Real.pi * (m : ℝ) / (L : ℝ)
  let u : V → ℂ := fun x => ∏ j : Fin d.toNat, Complex.exp (Complex.I * ((θstep * ((x j).val : ℝ) : ℝ) : ℂ))
  have hu_norm : ∀ x, ‖u x‖ = 1 := fun x => by
    dsimp only [u]
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => Complex.norm_exp_I_mul_ofReal _
  have hu_mul_conj : ∀ x, u x * star (u x) = 1 := fun x => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm, one_pow, Complex.ofReal_one]
  have hu_step : ∀ (x : V) (a : Fin d.toNat),
      u (x + Pi.single a (1 : ZMod L)) * star (u x) = Complex.exp (Complex.I * (θstep : ℂ)) := by
    intro x a
    let x' : V := x + Pi.single a (1 : ZMod L)
    change u x' * star (u x) = _
    dsimp only [u]
    rw [star_prod, ← Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single a]
    · have hval : (x' a).val = (x a).val + 1 ∨ ((x' a).val = 0 ∧ (x a).val + 1 = L) := by
        have hlt := ZMod.val_lt (x a)
        have hcast : x' a = (((x a).val + 1 : ℕ) : ZMod L) := by
          have : x' a = x a + 1 := by
            dsimp only [x']
            rw [Pi.add_apply, Pi.single_eq_same]
          rw [this, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [hcast, ZMod.val_natCast]
        by_cases hlt' : (x a).val + 1 < L
        · exact Or.inl (Nat.mod_eq_of_lt hlt')
        · have heq : (x a).val + 1 = L := by omega
          exact Or.inr ⟨by rw [heq, Nat.mod_self], heq⟩
      have hconj : star (Complex.exp (Complex.I * ((θstep * ((x a).val : ℝ) : ℝ) : ℂ))) =
          Complex.exp (-(Complex.I * ((θstep * ((x a).val : ℝ) : ℝ) : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        simp [Complex.conj_I, Complex.conj_ofReal]
      rw [hconj, ← Complex.exp_add]
      rcases hval with h1 | ⟨h1, h2⟩
      · rw [h1]; push_cast; congr 1; ring
      · rw [h1, Nat.cast_zero, mul_zero, Complex.ofReal_zero, mul_zero, zero_add]
        have hxL : ((x a).val : ℝ) = (L : ℝ) - 1 := by
          have : ((x a).val : ℝ) + 1 = (L : ℝ) := by exact_mod_cast h2
          linarith
        rw [hxL]
        let nm : ℤ := -(m : ℤ)
        have heq : -(Complex.I * ((θstep * ((L : ℝ) - 1) : ℝ) : ℂ)) =
            Complex.I * (θstep : ℂ) + (nm : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp only [θstep, nm]; push_cast; field_simp; ring
        rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · intro j _ hja
      have heq : x' j = x j := by
        dsimp only [x']
        rw [Pi.add_apply, Pi.single_eq_of_ne hja, add_zero]
      rw [heq, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_I_mul_ofReal, one_pow, Complex.ofReal_one]
    · intro h; exact absurd (Finset.mem_univ a) h
  let U : TJConf V → ℂ := fun η => ∏ z ∈ holes η, u z
  have hU_norm : ∀ η, ‖U η‖ = 1 := fun η => by
    dsimp only [U]; rw [norm_prod]; exact Finset.prod_eq_one fun z _ => hu_norm z
  have hU_swap : ∀ {x y : V} {η : TJConf V}, η x = none → η y ≠ none →
      U (swapAt x y η) * star (U η) = u y * star (u x) := by
    intro x y η hx hy
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    have hxh : x ∈ holes η := (mem_holes η x).mpr hx
    have hyh : y ∉ holes η := fun h => hy ((mem_holes η y).mp h)
    have hyne : y ∉ (holes η).erase x := fun h => hyh (Finset.mem_of_mem_erase h)
    have h1 : (∏ z ∈ (holes η).erase x, u z) * star (∏ z ∈ (holes η).erase x, u z) = 1 := by
      rw [star_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun z _ => hu_mul_conj z
    have hA : U (swapAt x y η) = u y * ∏ z ∈ (holes η).erase x, u z := by
      dsimp only [U]
      rw [holes_swapAt_hop hx hy, hopTo, Finset.prod_insert hyne]
    have hB : star (U η) = star (u x) * star (∏ z ∈ (holes η).erase x, u z) := by
      dsimp only [U]
      rw [← Finset.mul_prod_erase _ u hxh, star_mul', mul_comm]
    rw [hA, hB]
    calc (u y * ∏ z ∈ (holes η).erase x, u z) * (star (u x) * star (∏ z ∈ (holes η).erase x, u z))
        = u y * star (u x) * ((∏ z ∈ (holes η).erase x, u z) * star (∏ z ∈ (holes η).erase x, u z)) := by ring
      _ = u y * star (u x) := by rw [h1, mul_one]
  -- Phase α = - exp(i θstep), so |1 - α| ≤ π / L
  let α : ℂ := -Complex.exp (Complex.I * (θstep : ℂ))
  have hα_norm : ‖α‖ = 1 := by
    dsimp only [α]; rw [norm_neg, Complex.norm_exp_I_mul_ofReal]
  have h1sub_α : ‖(1 : ℂ) - α‖ ≤ Real.pi / (L : ℝ) := by
    have hcase : 2 * m = L ∨ 2 * m + 1 = L := by dsimp only [m]; omega
    rcases hcase with hev | hodd
    · have hθ : θstep = Real.pi := by
        dsimp only [θstep]
        have : 2 * (m : ℝ) = (L : ℝ) := by exact_mod_cast hev
        field_simp; linarith
      have hα1 : α = 1 := by
        dsimp only [α]; rw [hθ, mul_comm Complex.I, Complex.exp_pi_mul_I]; ring
      rw [hα1, sub_self, norm_zero]; positivity
    · have hθ : θstep = Real.pi - Real.pi / (L : ℝ) := by
        dsimp only [θstep]
        have : 2 * (m : ℝ) + 1 = (L : ℝ) := by exact_mod_cast hodd
        field_simp; linarith
      have hαeq : α = Complex.exp (Complex.I * ((-(Real.pi / (L : ℝ)) : ℝ) : ℂ)) := by
        dsimp only [α]
        rw [hθ]
        have h1 : Complex.I * (((Real.pi - Real.pi / (L : ℝ) : ℝ) : ℂ)) =
            Real.pi * Complex.I + Complex.I * ((-(Real.pi / (L : ℝ)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      rw [hαeq]
      exact (norm_one_sub_exp_I_le _).trans (by rw [abs_neg, abs_of_pos (by positivity)])
  let β_edge : V → V → ℂ := fun x y => -(u y * star (u x))
  have hβ_norm : ∀ x y, ‖β_edge x y‖ = 1 := fun x y => by
    dsimp only [β_edge]; rw [norm_neg, norm_mul, hu_norm, norm_star, hu_norm, mul_one]
  have hβ_close : ∀ x y, G.Adj x y → ‖(1 : ℂ) - β_edge x y‖ ≤ Real.pi / (L : ℝ) := by
    intro x y hadj
    obtain ⟨_, a, rfl | rfl⟩ := hadj
    · have : β_edge x (x + Pi.single a 1) = α := by dsimp only [β_edge, α]; rw [hu_step]
      rw [this]; exact h1sub_α
    · have : β_edge (y + Pi.single a 1) y = star α := by
        dsimp only [β_edge, α]
        rw [← hu_step y a, star_neg, star_mul', star_star, mul_comm]
      rw [this, show (1 : ℂ) - star α = star ((1 : ℂ) - α) by simp, norm_star]
      exact h1sub_α
  -- Define the U(1)-gauged amplitude φ
  let φ : TJConf V → ℂ := fun η => U η * (g₀ η : ℂ) * ψ (emb η)
  have hφ_norm : ∀ η, ‖φ η‖ ^ 2 = ‖ψ (emb η)‖ ^ 2 := fun η => by
    dsimp only [φ]
    rw [norm_mul, norm_mul, hU_norm, one_mul, mul_pow]
    have hg : ‖(g₀ η : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, hg₀_sq]
    rw [hg, one_mul]
  have hsupp : SuppOn (fun η => (holes η).card = h) φ := by
    intro η hη
    have h1 : (emb η).card + (holes η).card = Fintype.card V := Compare.card_emb η
    have h2 : Fintype.card V = torusSites d L := card_site_dim d L
    have h4 : ψ (emb η) = 0 := hψE _ (by omega)
    simp [φ, h4]
  have hnsq : nsq φ = 1 := by
    unfold nsq
    simp_rw [hφ_norm]
    have hemb := (HubbardPlane.sum_emb (fun S => ‖ψ S‖ ^ 2) fun S hS => by simp [hψP S hS]).symm
    rw [hemb, ← EuclideanSpace.norm_sq_eq, hψ1, one_pow]
  have hvac : ∀ x, vacProb x φ = (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    intro x
    unfold vacProb emptyOp
    rw [PiLp.inner_apply, Complex.re_sum]
    symm
    refine (HubbardPlane.sum_emb (fun S => (⟪ψ S, ((1 - create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2))) *
      (1 - create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2)))) ψ S⟫_ℂ).re)
      fun S hS => by simp [hψP S hS]).trans ?_
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [HubbardPlane.empty_apply, hφ_norm]
    by_cases h0 : η x = none
    · rw [ite_eq_right (by simp [h0]), ite_eq_left h0]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (ψ (emb η))
    · obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.mp h0
      have h1 : (x, (0 : Fin 2)) ∈ emb η ∨ (x, (1 : Fin 2)) ∈ emb η := by
        rcases (by decide : ∀ τ : Fin 2, τ = 0 ∨ τ = 1) σ with rfl | rfl <;> simp [hσ]
      rw [ite_eq_left h1, ite_eq_right h0, inner_zero_right, Complex.zero_re]
  refine ⟨φ, hsupp, hnsq, hvac, ?_⟩
  -- Express ⟨ψ, K_op ψ⟩ as the twisted kinetic sum of φ
  have hhop_exp : (⟪ψ, (projectionOp V * hoppingOp G * projectionOp V) ψ⟫_ℂ).re =
      -∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ η : TJConf V, if η x = none ∧ η y ≠ none then
          (star (φ (swapAt x y η)) * (β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η)).re
        else 0 else 0 := by
    rw [PiLp.inner_apply, Complex.re_sum]
    rw [HubbardPlane.sum_emb (fun S => (⟪ψ S, (projectionOp V * hoppingOp G * projectionOp V) ψ S⟫_ℂ).re)
      fun S hS => by simp [hψP S hS]]
    have hact : ∀ η' : TJConf V,
        (projectionOp V * hoppingOp G * projectionOp V) ψ (emb η') =
        -∑ x : V, ∑ y : V, if G.Adj x y then
          if η' y = none ∧ η' x ≠ none then
            (-(g₀ η' * g₀ (swapAt x y η') * holeSign (stdSign V) y x η' : ℝ) : ℂ) *
              ψ (emb (swapAt x y η')) else 0 else 0 := by
      intro η'
      rw [projected_apply _ hψP, hoppingOp_apply]
      congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hadj : G.Adj x y
      · rw [ite_eq_left hadj, ite_eq_left hadj]
        have hne : ∀ σ : Fin 2, ((x, σ) : V × Fin 2) ≠ (y, σ) := fun σ h =>
          G.ne_of_adj hadj (Prod.ext_iff.mp h).1
        simp_rw [create_annihilate_apply (hne _), mem_emb]
        cases hx : η' x with
        | none => simp
        | some σ₀ =>
          rw [Finset.sum_eq_single σ₀]
          · cases hy : η' y with
            | none =>
              rw [ite_eq_left (by simp), ite_eq_left (by simp),
                hg₀_hop y x η' σ₀ hadj.symm hy hx, ← emb_swapAt_hop hy hx, swapAt_comm y x]
              congr 1; push_cast; ring
            | some τ =>
              rw [ite_eq_right (c := some τ = none ∧ some σ₀ ≠ none) (by simp)]
              by_cases hτ : τ = σ₀
              · subst hτ; simp
              · rw [ite_eq_left (⟨rfl, by simpa using hτ⟩ : some σ₀ = some σ₀ ∧ ¬some τ = some σ₀),
                  hψP _ ?_, mul_zero]
                refine not_noDouble_of_mem (x := y) hτ ?_ (mem_hopTo_self _ _ _)
                have h1 : ((y, τ) : V × Fin 2) ≠ (x, σ₀) := fun h =>
                  G.ne_of_adj hadj (Prod.ext_iff.mp h).1.symm
                simp [hopTo, h1, mem_emb, hy]
          · intro σ _ hσ; exact ite_eq_right fun h => hσ (by simpa [eq_comm] using h.1)
          · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hadj]
    simp_rw [hact, inner_neg_right, Complex.neg_re, Finset.sum_neg_distrib]
    congr 1
    simp_rw [inner_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hadj : G.Adj x y
    · simp only [ite_eq_left hadj]
      let sw : TJConf V ≃ TJConf V :=
        { toFun := swapAt x y
          invFun := swapAt x y
          left_inv := swapAt_swapAt x y
          right_inv := swapAt_swapAt x y }
      rw [← Equiv.sum_comp sw]
      refine Finset.sum_congr rfl fun η _ => ?_
      change (⟪ψ (emb (swapAt x y η)),
        if swapAt x y η y = none ∧ swapAt x y η x ≠ none then
          (-(g₀ (swapAt x y η) * g₀ (swapAt x y (swapAt x y η)) *
              holeSign (stdSign V) y x (swapAt x y η) : ℝ) : ℂ) *
            ψ (emb (swapAt x y (swapAt x y η))) else 0⟫_ℂ).re = _
      rw [swapAt_right, swapAt_left, swapAt_swapAt]
      by_cases hcond : η x = none ∧ η y ≠ none
      · rw [ite_eq_left hcond, ite_eq_left hcond, holeSign_swapAt _ hcond.1 hcond.2]
        congr 1
        have hUprod : star (U (swapAt x y η)) * β_edge x y * U η = -1 := by
          dsimp only [β_edge]
          rw [← hU_swap hcond.1 hcond.2]
          have h1 : star (U (swapAt x y η)) * U (swapAt x y η) = 1 := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              hU_norm, one_pow, Complex.ofReal_one]
          have h2 : star (U η) * U η = 1 := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              hU_norm, one_pow, Complex.ofReal_one]
          calc star (U (swapAt x y η)) * -(U (swapAt x y η) * star (U η)) * U η
              = -(star (U (swapAt x y η)) * U (swapAt x y η)) * (star (U η) * U η) := by ring
            _ = -1 := by rw [h1, h2]; ring
        simp only [RCLike.inner_apply, φ, star_mul', Complex.star_def, Complex.conj_ofReal]
        push_cast
        have hUprod' : starRingEnd ℂ (U (swapAt x y η)) * β_edge x y * U η = -1 := hUprod
        linear_combination -((g₀ (swapAt x y η) : ℂ) * (g₀ η : ℂ) * (holeSign (stdSign V) x y η : ℂ) *
          starRingEnd ℂ (ψ (emb (swapAt x y η))) * ψ (emb η)) * hUprod'
      · rw [ite_eq_right hcond, ite_eq_right hcond, inner_zero_right, Complex.zero_re]
    · simp [hadj]
  -- Rewrite 2 d h as the sum of ‖φ η‖^2 over adjacent pairs (x, y) with η x = none
  have hdiag_sum : 2 * d.toReal * (h : ℝ) =
      ∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ η : TJConf V, if η x = none then ‖φ η‖ ^ 2 else 0 else 0 := by
    have hdeg : ∀ x : V, ∑ y : V, (if G.Adj x y then
        ∑ η : TJConf V, if η x = none then ‖φ η‖ ^ 2 else 0 else 0) =
        2 * d.toReal * vacProb x φ := by
      intro x
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, torus_degree d.toNat L hL x]
      rw [InfiniteVolume.toReal_cast]; unfold vacProb; push_cast; ring
    have hsum_vac : ∑ x : V, vacProb x φ = (h : ℝ) := by
      have := Split.sum_vacProb h hsupp
      rw [hnsq, mul_one] at this
      exact this
    simp_rw [hdeg, ← Finset.mul_sum, hsum_vac]
  -- Symmetry of ∑_{x,y adj, η x = none, η y ≠ none} ‖φ(swapAt x y η)‖^2 = ∑ ‖φ η‖^2
  have hswap_norm :
      (∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ η : TJConf V, if η x = none ∧ η y ≠ none then ‖φ (swapAt x y η)‖ ^ 2 else 0 else 0) =
      ∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ η : TJConf V, if η x = none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases hadj : G.Adj y x
    · rw [ite_eq_left hadj.symm, ite_eq_left hadj]
      let sw : TJConf V ≃ TJConf V :=
        { toFun := swapAt y x
          invFun := swapAt y x
          left_inv := swapAt_swapAt y x
          right_inv := swapAt_swapAt y x }
      rw [← Equiv.sum_comp sw]
      refine Finset.sum_congr rfl fun η _ => ?_
      change (if swapAt y x η x = none ∧ swapAt y x η y ≠ none then
          ‖φ (swapAt x y (swapAt y x η))‖ ^ 2 else 0) = _
      rw [swapAt_right, swapAt_left, swapAt_comm x y, swapAt_swapAt]
    · rw [ite_eq_right (fun h => hadj h.symm), ite_eq_right hadj]
  -- Twisted SOS identity for ⟨ψ, K_op ψ⟩
  let K_op : Module.End ℂ (Fock (V × Fin 2)) :=
    projectionOp V * hoppingOp G * projectionOp V +
      ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ (Fock (V × Fin 2)))
  have hK_sos : (⟪ψ, K_op ψ⟫_ℂ).re =
      ∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ η : TJConf V, if η x = none then
          (if η y = none then ‖φ η‖ ^ 2
           else (1 / 2) * ‖φ (swapAt x y η) - β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η‖ ^ 2)
        else 0 else 0 := by
    have hK_add : (⟪ψ, K_op ψ⟫_ℂ).re =
        (⟪ψ, (projectionOp V * hoppingOp G * projectionOp V) ψ⟫_ℂ).re + 2 * d.toReal * (h : ℝ) := by
      dsimp only [K_op]
      have hself : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) ψ
      rw [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, inner_add_right,
        Complex.add_re, inner_smul_right, Complex.re_ofReal_mul, hself, hψ1, one_pow, mul_one]
    rw [hK_add, hhop_exp, hdiag_sum]
    have hpt : ∀ (x y : V) (η : TJConf V), η x = none → η y ≠ none →
        (1 / 2 : ℝ) * ‖φ (swapAt x y η) - β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η‖ ^ 2 =
        (1 / 2) * ‖φ (swapAt x y η)‖ ^ 2 + (1 / 2) * ‖φ η‖ ^ 2 -
          (star (φ (swapAt x y η)) * (β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η)).re := by
      intro x y η _ _
      have hnb : ‖β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η‖ ^ 2 = ‖φ η‖ ^ 2 := by
        rw [norm_mul, norm_mul, hβ_norm, one_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, sq, holeSign_eq_hopAmp, hopAmp_mul_self, one_mul]
      have hsub : ∀ u v : ℂ, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (star u * v).re := fun u v => by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
          Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [hsub, hnb]; ring
    have hsplit : (∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ η : TJConf V, if η x = none then
          (if η y = none then ‖φ η‖ ^ 2
           else (1 / 2) * ‖φ (swapAt x y η) - β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η‖ ^ 2)
        else 0 else 0) =
        (∑ x : V, ∑ y : V, if G.Adj x y then
          ∑ η : TJConf V, if η x = none ∧ η y = none then ‖φ η‖ ^ 2 else 0 else 0) +
        (1 / 2) * (∑ x : V, ∑ y : V, if G.Adj x y then
          ∑ η : TJConf V, if η x = none ∧ η y ≠ none then ‖φ (swapAt x y η)‖ ^ 2 else 0 else 0) +
        (1 / 2) * (∑ x : V, ∑ y : V, if G.Adj x y then
          ∑ η : TJConf V, if η x = none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0 else 0) -
        (∑ x : V, ∑ y : V, if G.Adj x y then
          ∑ η : TJConf V, if η x = none ∧ η y ≠ none then
            (star (φ (swapAt x y η)) * (β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η)).re
          else 0 else 0) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hadj : G.Adj x y
      · simp only [ite_eq_left hadj]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun η _ => ?_
        by_cases hx : η x = none
        · by_cases hy : η y = none
          · simp [hx, hy]
          · simp only [hx, hy, true_and, ne_eq, not_false_eq_true, ↓reduceIte]
            rw [hpt x y η hx hy]; ring
        · simp [hx]
      · simp [hadj]
    rw [hsplit, hswap_norm]
    have hdiag_split : (∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ η : TJConf V, if η x = none then ‖φ η‖ ^ 2 else 0 else 0) =
        (∑ x : V, ∑ y : V, if G.Adj x y then
          ∑ η : TJConf V, if η x = none ∧ η y = none then ‖φ η‖ ^ 2 else 0 else 0) +
        (∑ x : V, ∑ y : V, if G.Adj x y then
          ∑ η : TJConf V, if η x = none ∧ η y ≠ none then ‖φ η‖ ^ 2 else 0 else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hadj : G.Adj x y
      · simp only [ite_eq_left hadj, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun η _ => ?_
        by_cases hx : η x = none <;> by_cases hy : η y = none <;> simp [hx, hy]
      · simp [hadj]
    linarith
  -- Term-by-term comparison via complex_sub_sq_twist
  dsimp only
  change 0 ≤ (⟪ψ, K_op ψ⟫_ℂ).re ∧ kin (stdSign V) G φ ≤ (1 + t) * (⟪ψ, K_op ψ⟫_ℂ).re +
    (1 + 1 / t) * (d.toReal * (Real.pi / (L : ℝ)) ^ 2) * (h : ℝ)
  rw [hK_sos]
  refine ⟨Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
    · exact le_rfl, ?_⟩
  unfold kin ordCost
  have h1 : ∑ x : V, ∑ y : V, (if G.Adj x y then
      ∑ η : TJConf V, if η x = none then
        (if η y = none then ‖φ η‖ ^ 2
         else (1 / 2) * ‖φ (swapAt x y η) - holeSign (stdSign V) x y η • φ η‖ ^ 2) else 0 else 0) ≤
      (1 + t) * (∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ η : TJConf V, if η x = none then
          (if η y = none then ‖φ η‖ ^ 2
           else (1 / 2) * ‖φ (swapAt x y η) - β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η‖ ^ 2)
        else 0 else 0) +
      (1 / 2) * (1 + 1 / t) * (Real.pi / (L : ℝ)) ^ 2 *
        (∑ x : V, ∑ y : V, if G.Adj x y then
          ∑ η : TJConf V, if η x = none then ‖φ η‖ ^ 2 else 0 else 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases hadj : G.Adj x y
    · simp only [ite_eq_left hadj, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun η _ => ?_
      by_cases hx : η x = none
      · simp only [ite_eq_left hx]
        by_cases hy : η y = none
        · simp only [ite_eq_left hy]
          have : 0 ≤ t * ‖φ η‖ ^ 2 + (1 / 2) * (1 + 1 / t) * (Real.pi / (L : ℝ)) ^ 2 * ‖φ η‖ ^ 2 := by
            positivity
          linarith
        · simp only [ite_eq_right hy]
          have htw := complex_sub_sq_twist (φ (swapAt x y η))
            (((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η) (β_edge x y) (hβ_norm x y) ht
          have hsmul : holeSign (stdSign V) x y η • φ η =
              ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η := by
            rw [Complex.real_smul]
          have hnb : ‖((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η‖ ^ 2 = ‖φ η‖ ^ 2 := by
            rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq,
              holeSign_eq_hopAmp, hopAmp_mul_self, one_mul]
          have hcl : ‖(1 : ℂ) - β_edge x y‖ ^ 2 ≤ (Real.pi / (L : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hβ_close x y hadj) 2
          have htw' : ‖φ (swapAt x y η) - ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η‖ ^ 2 ≤
              (1 + t) * ‖φ (swapAt x y η) - β_edge x y * ((holeSign (stdSign V) x y η : ℝ) : ℂ) * φ η‖ ^ 2 +
                (1 + 1 / t) * ‖(1 : ℂ) - β_edge x y‖ ^ 2 * ‖φ η‖ ^ 2 := by
            have h := htw
            rw [hnb] at h
            simpa only [mul_assoc] using h
          rw [hsmul]
          have h2 : (1 + 1 / t) * ‖(1 : ℂ) - β_edge x y‖ ^ 2 * ‖φ η‖ ^ 2 ≤
              (1 + 1 / t) * (Real.pi / (L : ℝ)) ^ 2 * ‖φ η‖ ^ 2 := by gcongr
          linarith
      · simp [hx]
    · simp [hadj]
  rw [← hdiag_sum] at h1
  linarith

end GeneralGauge

/-! ### Section 4: Retained excess `formQ ≤ latQbar`, IMS, and `kinetic_lower_with_excess` -/

section RetainedExcess

private lemma mFourier_int_ite {d : ℕ} (k : Fin d → ℤ) :
    (∫ p : TorMom d, (UnitAddTorus.mFourier k p : ℂ)) = if k = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp
    (UnitAddTorus.orthonormal_mFourier (d := Fin d))) 0 k
  simp only [ContinuousMap.inner_toLp, UnitAddTorus.mFourier_zero, ContinuousMap.coe_one,
    Pi.one_apply, map_one, mul_one] at h
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  have htvol : (volume : Measure (TorMom d)) =
      Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    change Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)) = _
    rw [hvol]
  rw [htvol]
  refine Eq.trans h ?_
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk]

private lemma mFourier_norm_sq_coe {d : ℕ} (k : Fin d → ℤ) (p : TorMom d) :
    ((‖(UnitAddTorus.mFourier k p : ℂ) - 1‖ ^ 2 : ℝ) : ℂ) =
      2 - (UnitAddTorus.mFourier k p : ℂ) - (UnitAddTorus.mFourier (-k) p : ℂ) := by
  have h1 : (UnitAddTorus.mFourier k p : ℂ) * (UnitAddTorus.mFourier (-k) p : ℂ) = 1 := by
    rw [← UnitAddTorus.mFourier_add, add_neg_cancel, UnitAddTorus.mFourier_zero,
      ContinuousMap.one_apply]
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sub, map_one, ← UnitAddTorus.mFourier_neg]
  linear_combination h1

private lemma dot_re_symm2 (u v : Fin 2 → ℂ) : (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def, Complex.add_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma sq2_eq_sum (u : Fin 2 → ℂ) : HubbardTexture.sq2 u = ∑ i : Fin 2, ‖u i‖ ^ 2 := rfl

private lemma momTrace_shift_rankOne {d : ℕ} (Ωz : Finset (Fin d → ℤ))
    (G : (Fin d → ℤ) → Fin 2 → ℂ) (hG0 : ∀ x, x ∉ Ωz → G x = 0) (k : Fin d → ℤ) :
    let Γ₁ : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ :=
      Matrix.of fun p q => G p.1.1 p.2 * star (G q.1.1 q.2)
    momTrace (fun p : TorMom d => ‖(UnitAddTorus.mFourier k p : ℂ) - 1‖ ^ 2) Ωz Γ₁ =
      2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
        ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + k)).re -
        ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - k)).re := by
  intro Γ₁
  unfold momTrace
  have hpt : ∀ p : TorMom d,
      ‖(UnitAddTorus.mFourier k p : ℂ) - 1‖ ^ 2 *
        (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ₁ (x, i) (y, i)).re =
      (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
        ((2 : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 - k) p : ℂ)) *
          (G x.1 i * star (G y.1 i))).re := by
    intro p
    rw [← Complex.re_ofReal_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Γ₁, Matrix.of_apply]
    rw [mFourier_norm_sq_coe]
    have ha : (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ) =
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (UnitAddTorus.mFourier k p : ℂ) :=
      UnitAddTorus.mFourier_add
    have hs : (UnitAddTorus.mFourier (y.1 - x.1 - k) p : ℂ) =
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (UnitAddTorus.mFourier (-k) p : ℂ) := by
      rw [sub_eq_add_neg]; exact UnitAddTorus.mFourier_add
    rw [ha, hs]; ring
  simp_rw [hpt]
  have hint_m : ∀ (m : Fin d → ℤ) (c : ℂ),
      Integrable (fun p : TorMom d => (UnitAddTorus.mFourier m p : ℂ) * c) := fun m c =>
    ((UnitAddTorus.mFourier m).continuous.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_term : ∀ (x y : ↥Ωz) (i : Fin 2),
      Integrable (fun p : TorMom d =>
        ((2 : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 - k) p : ℂ)) * (G x.1 i * star (G y.1 i))) := by
    intro x y i
    have hcont : Continuous (fun p : TorMom d =>
        ((2 : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 - k) p : ℂ)) * (G x.1 i * star (G y.1 i))) := by
      refine Continuous.mul ?_ continuous_const
      exact ((continuous_const.mul (UnitAddTorus.mFourier _).continuous).sub
        (UnitAddTorus.mFourier _).continuous).sub (UnitAddTorus.mFourier _).continuous
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_all : Integrable (fun p : TorMom d =>
      ∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
        ((2 : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 - k) p : ℂ)) * (G x.1 i * star (G y.1 i))) :=
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      integrable_finsetSum _ fun i _ => hint_term x y i
  have hre_all := integral_re hint_all
  change (∫ p : TorMom d, RCLike.re (K := ℂ) _) = _
  rw [hre_all]
  change Complex.re (∫ p : TorMom d, _) = _
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
    integrable_finsetSum _ fun i _ => hint_term x y i]
  have heval : ∀ (x y : ↥Ωz) (i : Fin 2),
      (∫ p : TorMom d,
        ((2 : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 - k) p : ℂ)) * (G x.1 i * star (G y.1 i))) =
      ((if y.1 = x.1 then (2 : ℂ) else 0) -
        (if y.1 = x.1 - k then (1 : ℂ) else 0) -
        (if y.1 = x.1 + k then (1 : ℂ) else 0)) * (G x.1 i * star (G y.1 i)) := by
    intro x y i
    rw [integral_mul_const]
    congr 1
    have h1 : Integrable (fun p : TorMom d => (2 : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ)) :=
      ((UnitAddTorus.mFourier _).continuous.const_mul _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun p : TorMom d => (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ)) :=
      (UnitAddTorus.mFourier _).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h3 : Integrable (fun p : TorMom d => (UnitAddTorus.mFourier (y.1 - x.1 - k) p : ℂ)) :=
      (UnitAddTorus.mFourier _).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h12 : Integrable (fun p : TorMom d => (2 : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) -
        (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ)) := h1.sub h2
    rw [integral_sub h12 h3, integral_sub h1 h2, integral_const_mul,
      mFourier_int_ite, mFourier_int_ite, mFourier_int_ite]
    have e1 : (y.1 - x.1 = 0) ↔ y.1 = x.1 := sub_eq_zero
    have e2 : (y.1 - x.1 + k = 0) ↔ y.1 = x.1 - k := by
      constructor <;> intro h <;> [exact eq_sub_of_add_eq (eq_of_sub_eq_zero (by rw [← h]; abel));
        (rw [h]; abel)]
    have e3 : (y.1 - x.1 - k = 0) ↔ y.1 = x.1 + k := by
      constructor <;> intro h <;> [exact eq_of_sub_eq_zero (by rw [← h]; abel); (rw [h]; abel)]
    simp only [e1, e2, e3, mul_ite, mul_one, mul_zero]
  have hinner : ∀ x : ↥Ωz,
      (∫ p : TorMom d, ∑ y : ↥Ωz, ∑ i : Fin 2,
        ((2 : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 + k) p : ℂ) -
          (UnitAddTorus.mFourier (y.1 - x.1 - k) p : ℂ)) * (G x.1 i * star (G y.1 i))).re =
      2 * HubbardTexture.sq2 (G x.1) - (star (G x.1) ⬝ᵥ G (x.1 + k)).re -
        (star (G x.1) ⬝ᵥ G (x.1 - k)).re := by
    intro x
    rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun i _ => hint_term x y i]
    simp_rw [integral_finsetSum _ fun i _ => hint_term x _ i, heval]
    have hsplit : ∀ y : ↥Ωz,
        (∑ i : Fin 2, ((if y.1 = x.1 then (2 : ℂ) else 0) -
            (if y.1 = x.1 - k then (1 : ℂ) else 0) -
            (if y.1 = x.1 + k then (1 : ℂ) else 0)) * (G x.1 i * star (G y.1 i))).re =
        (if y.1 = x.1 then 2 * HubbardTexture.sq2 (G x.1) else 0) -
        (if y.1 = x.1 - k then (star (G x.1) ⬝ᵥ G (x.1 - k)).re else 0) -
        (if y.1 = x.1 + k then (star (G x.1) ⬝ᵥ G (x.1 + k)).re else 0) := by
      intro y
      simp_rw [sub_mul, Finset.sum_sub_distrib, Complex.sub_re]
      congr 1
      · congr 1
        · by_cases hy : y.1 = x.1
          · rw [ite_eq_left hy, ite_eq_left hy, ← Finset.mul_sum]
            have h2 : ((2 : ℂ) * ∑ i : Fin 2, G x.1 i * star (G x.1 i)).re =
                2 * HubbardTexture.sq2 (G x.1) := by
              rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.re_sum]
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
            rw [hy]; exact h2
          · simp [hy]
        · by_cases hy : y.1 = x.1 - k
          · rw [ite_eq_left hy, ite_eq_left hy, hy]
            have : (∑ i : Fin 2, (1 : ℂ) * (G x.1 i * star (G (x.1 - k) i))).re =
                (star (G (x.1 - k)) ⬝ᵥ G x.1).re := by
              congr 1; simp only [one_mul, dotProduct, Pi.star_apply]
              exact Finset.sum_congr rfl fun i _ => mul_comm _ _
            rw [this, dot_re_symm2]
          · simp [hy]
      · by_cases hy : y.1 = x.1 + k
        · rw [ite_eq_left hy, ite_eq_left hy, hy]
          have : (∑ i : Fin 2, (1 : ℂ) * (G x.1 i * star (G (x.1 + k) i))).re =
              (star (G (x.1 + k)) ⬝ᵥ G x.1).re := by
            congr 1; simp only [one_mul, dotProduct, Pi.star_apply]
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [this, dot_re_symm2]
        · simp [hy]
    rw [Complex.re_sum]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hsum_eq : ∀ (z : Fin d → ℤ) (v : ℝ), (z ∉ Ωz → v = 0) →
        (∑ y : ↥Ωz, if y.1 = z then v else 0) = v := by
      intro z v hv
      by_cases hz : z ∈ Ωz
      · rw [Finset.sum_eq_single ⟨z, hz⟩]
        · simp
        · intro y _ hy
          have : y.1 ≠ z := fun h => hy (Subtype.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hv hz]
        exact Finset.sum_eq_zero fun y _ => by
          have : y.1 ≠ z := fun h => hz (h ▸ y.2)
          simp [this]
    rw [hsum_eq x.1 _ (fun h => absurd x.2 h),
      hsum_eq (x.1 - k) _ (fun h => by simp [hG0 _ h]),
      hsum_eq (x.1 + k) _ (fun h => by simp [hG0 _ h])]
    ring
  rw [Complex.re_sum]
  simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have s1 : ∑ x : ↥Ωz, HubbardTexture.sq2 (G x.1) = ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) :=
    Finset.sum_coe_sort Ωz (fun x => HubbardTexture.sq2 (G x))
  have s2 : ∑ x : ↥Ωz, (star (G x.1) ⬝ᵥ G (x.1 + k)).re = ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + k)).re :=
    Finset.sum_coe_sort Ωz (fun x => (star (G x) ⬝ᵥ G (x + k)).re)
  have s3 : ∑ x : ↥Ωz, (star (G x.1) ⬝ᵥ G (x.1 - k)).re = ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - k)).re :=
    Finset.sum_coe_sort Ωz (fun x => (star (G x) ⬝ᵥ G (x - k)).re)
  rw [s1, s2, s3]

private lemma momTrace_multiW_rankOne (d : Dim) (n₀ s₀ : ℕ) (Ωz : Finset (Fin d.toNat → ℤ))
    (G : (Fin d.toNat → ℤ) → Fin 2 → ℂ) (hG0 : ∀ x, x ∉ Ωz → G x = 0) :
    let Γ₁ : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ :=
      Matrix.of fun p q => G p.1.1 p.2 * star (G q.1.1 q.2)
    momTrace (multiW d n₀ s₀) Ωz Γ₁ =
      ∑ a : Fin d.toNat, scaleAvg n₀ s₀ fun s =>
        (1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + Pi.single a (s : ℤ))).re -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - Pi.single a (s : ℤ))).re) := by
  intro Γ₁
  let ker : TorMom d.toNat → ℝ := fun p =>
    (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
      (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ₁ (x, i) (y, i)).re
  have hK_cont : Continuous ker := by
    refine Complex.continuous_re.comp ?_
    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      continuous_finsetSum _ fun i _ => (UnitAddTorus.mFourier _).continuous.mul continuous_const
  have hint : ∀ (f : TorMom d.toNat → ℝ), Continuous f → Integrable (fun p => f p * ker p) :=
    fun f hf => (hf.mul hK_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∫ p : TorMom d.toNat, multiW d n₀ s₀ p * ker p = _
  unfold multiW scaleAvg
  simp_rw [Finset.sum_mul]
  refine (integral_finsetSum Finset.univ fun a _ => hint _ (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_finsetSum _ fun s _ =>
      (((UnitAddTorus.mFourier _).continuous.sub continuous_const).norm.pow 2).div_const _)))).trans
    (Finset.sum_congr rfl fun a _ => ?_)
  dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
  have hmul1 : (fun p : TorMom d.toNat => (1 / (n₀ : ℝ) * ∑ i ∈ Finset.range n₀,
      1 / ((2 : ℝ) ^ i * (s₀ : ℝ)) * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
        ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) p : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) * ker p) =
      fun p => (1 / (n₀ : ℝ)) * ∑ i ∈ Finset.range n₀,
        (1 / ((2 : ℝ) ^ i * (s₀ : ℝ)) * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
          ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) p : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) * ker p :=
    funext fun p => by rw [mul_assoc, Finset.sum_mul]
  rw [hmul1, integral_const_mul]
  congr 1
  refine (integral_finsetSum (Finset.range n₀) fun i _ => hint _ (continuous_const.mul (continuous_finsetSum _ fun s _ =>
    (((UnitAddTorus.mFourier _).continuous.sub continuous_const).norm.pow 2).div_const _))).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
  have hmul2 : (fun p : TorMom d.toNat => (1 / ((2 : ℝ) ^ i * (s₀ : ℝ)) *
      ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
        ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) p : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) * ker p) =
      fun p => (1 / ((2 : ℝ) ^ i * (s₀ : ℝ))) * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
        (‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) p : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) * ker p :=
    funext fun p => by rw [mul_assoc, Finset.sum_mul]
  rw [hmul2, integral_const_mul]
  congr 1
  refine (integral_finsetSum (Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀)) fun s _ => hint _
    ((((UnitAddTorus.mFourier _).continuous.sub continuous_const).norm.pow 2).div_const _)).trans
    (Finset.sum_congr rfl fun s _ => ?_)
  dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
  have hdiv : ∀ p : TorMom d.toNat,
      ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) p : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2 * ker p =
      (1 / (s : ℝ) ^ 2) * (‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) p : ℂ) - 1‖ ^ 2 * ker p) :=
    fun p => by ring
  simp_rw [hdiv, integral_const_mul]
  congr 1
  exact momTrace_shift_rankOne Ωz G hG0 (Pi.single a (s : ℤ))

private lemma trace_mul_rankOne_2 (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    (A * Matrix.of fun r c : Fin 2 => v r * star (v c)).trace = star v ⬝ᵥ A *ᵥ v := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two]
  ring

private lemma turnW_rankOne_pt (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A₁ - A₂) *
        Matrix.of fun r c : Fin 2 => v r * star (v c)).trace.re =
      2 * HubbardTexture.sq2 v - (star v ⬝ᵥ A₁ *ᵥ v).re - (star v ⬝ᵥ A₂ *ᵥ v).re := by
  rw [trace_mul_rankOne_2]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, Complex.sub_re]
  congr 1; congr 1
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  congr 1
  simp only [dotProduct, Pi.star_apply, HubbardTexture.sq2, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma turnW_shift_rankOne {d : ℕ} (Ωz : Finset (Fin d → ℤ))
    (G : (Fin d → ℤ) → Fin 2 → ℂ)
    (Q : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ)
    (hQ : ∀ (x : ↥Ωz) (i j : Fin 2), Q (x, i) (x, j) = G x.1 i * star (G x.1 j))
    (M : (Fin d → ℤ) → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin d → ℤ) :
    ∑ x : ↥Ωz, (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M (x.1 + k) - M (x.1 - k)) *
        Matrix.of fun r c => Q (x, r) (x, c)).trace.re =
      2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
        ∑ x ∈ Ωz, (star (G x) ⬝ᵥ M (x + k) *ᵥ G x).re -
        ∑ x ∈ Ωz, (star (G x) ⬝ᵥ M (x - k) *ᵥ G x).re := by
  have hpt : ∀ x : ↥Ωz,
      (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M (x.1 + k) - M (x.1 - k)) *
          Matrix.of fun r c => Q (x, r) (x, c)).trace.re =
        2 * HubbardTexture.sq2 (G x.1) -
          (star (G x.1) ⬝ᵥ M (x.1 + k) *ᵥ G x.1).re -
          (star (G x.1) ⬝ᵥ M (x.1 - k) *ᵥ G x.1).re := by
    intro x
    have hdiag : (Matrix.of fun r c : Fin 2 => Q (x, r) (x, c)) =
        Matrix.of fun r c : Fin 2 => G x.1 r * star (G x.1 c) := by
      ext r c; exact hQ x r c
    rw [hdiag]
    exact turnW_rankOne_pt _ _ (G x.1)
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have s1 : ∑ x : ↥Ωz, HubbardTexture.sq2 (G x.1) = ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) :=
    Finset.sum_coe_sort Ωz (fun x => HubbardTexture.sq2 (G x))
  have s2 : ∑ x : ↥Ωz, (star (G x.1) ⬝ᵥ M (x.1 + k) *ᵥ G x.1).re =
      ∑ x ∈ Ωz, (star (G x) ⬝ᵥ M (x + k) *ᵥ G x).re :=
    Finset.sum_coe_sort Ωz (fun x => (star (G x) ⬝ᵥ M (x + k) *ᵥ G x).re)
  have s3 : ∑ x : ↥Ωz, (star (G x.1) ⬝ᵥ M (x.1 - k) *ᵥ G x.1).re =
      ∑ x ∈ Ωz, (star (G x) ⬝ᵥ M (x - k) *ᵥ G x).re :=
    Finset.sum_coe_sort Ωz (fun x => (star (G x) ⬝ᵥ M (x - k) *ᵥ G x).re)
  rw [s1, s2, s3]

private def turnWBody (d : Dim) (n₀ s₀ : ℕ) (Ωz : Finset (Fin d.toNat → ℤ))
    (Q : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ)
    (M : (Fin d.toNat → ℤ) → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (if d = .d3 then (1 / 2 : ℝ) else 1 / 4) *
    ∑ a : Fin d.toNat, scaleAvg n₀ s₀ fun s =>
      (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ωz,
        (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          M (x.1 + Pi.single a (s : ℤ)) - M (x.1 - Pi.single a (s : ℤ))) *
          Matrix.of fun r c => Q (x, r) (x, c)).trace.re

private lemma turnW_eq_body (d : Dim) (n₀ s₀ : ℕ) (Ωz : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (Q : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ) :
    turnW d n₀ s₀ Ωz χ Q = turnWBody d n₀ s₀ Ωz Q (fun z =>
      if d = .d3 then (if z ∈ Ωz then rankOneProj (χ z) else 0)
      else HubbardPlane.signN (if z ∈ Ωz then rankOneProj (χ z) else 0)) := rfl

private lemma turnW_eq_sum_M (d : Dim) (n₀ s₀ : ℕ) (Ωz : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (Q : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ)
    (M : (Fin d.toNat → ℤ) → Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ z, M z = if d = .d3 then (if z ∈ Ωz then rankOneProj (χ z) else 0)
      else HubbardPlane.signN (if z ∈ Ωz then rankOneProj (χ z) else 0)) :
    turnW d n₀ s₀ Ωz χ Q = turnWBody d n₀ s₀ Ωz Q M :=
  (turnW_eq_body d n₀ s₀ Ωz χ Q).trans
    (congrArg (turnWBody d n₀ s₀ Ωz Q) (funext fun z => (hM z).symm))

private lemma turnW_eq_M (d : Dim) (n₀ s₀ : ℕ) (Ωz : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ) (G : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (Q : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ)
    (hQ : ∀ (x : ↥Ωz) (i j : Fin 2), Q (x, i) (x, j) = G x.1 i * star (G x.1 j))
    (M : (Fin d.toNat → ℤ) → Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ z, M z = if d = .d3 then (if z ∈ Ωz then rankOneProj (χ z) else 0)
      else HubbardPlane.signN (if z ∈ Ωz then rankOneProj (χ z) else 0)) :
    turnW d n₀ s₀ Ωz χ Q =
      (if d = .d3 then (1 / 2 : ℝ) else 1 / 4) *
        ∑ a : Fin d.toNat, scaleAvg n₀ s₀ fun s =>
          (1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ M (x + Pi.single a (s : ℤ)) *ᵥ G x).re -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ M (x - Pi.single a (s : ℤ)) *ᵥ G x).re) := by
  rw [turnW_eq_sum_M d n₀ s₀ Ωz χ Q M hM]
  unfold turnWBody
  exact congrArg ((if d = .d3 then (1 / 2 : ℝ) else 1 / 4) * ·)
    (Finset.sum_congr rfl fun a _ =>
      congrArg (scaleAvg n₀ s₀) (funext fun s =>
        congrArg ((1 / (s : ℝ) ^ 2) * ·) (turnW_shift_rankOne Ωz G Q hQ M (Pi.single a (s : ℤ)))))

private lemma chiP_eq_rankOneProj (χ : Fin 2 → ℂ) : HubbardPlane.chiP χ = rankOneProj χ := by
  ext i j; rfl

private lemma unit_ip_of_sum_norm_sq {χ : Fin 2 → ℂ} (h : ∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) :
    ip χ χ = 1 := by
  have e : ip χ χ = ((∑ i : Fin 2, ‖χ i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      Complex.conj_mul']
    push_cast; ring
  rw [e, h, Complex.ofReal_one]

/-- **2D rank-one comparison (`formQ ≤ latQbar`):**
Directly from `HubbardPlane.pair_both` and `HubbardPlane.pair_one` at `θ = 0.534`. -/
private lemma formQ_rankOne_le_d2 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 8)
    (n₀ s₀ : ℕ) (Ωz : Finset (Fin 2 → ℤ))
    (χ : (Fin 2 → ℤ) → Fin 2 → ℂ) (hχ : ∀ z, ∑ i : Fin 2, ‖χ z i‖ ^ 2 = 1)
    (G : (Fin 2 → ℤ) → Fin 2 → ℂ) (hG0 : ∀ z, z ∉ Ωz → G z = 0)
    (hGc : ∀ z, rankOneProj (χ z) *ᵥ G z = G z) :
    let Γ₁ : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ :=
      Matrix.of fun p q => G p.1.1 p.2 * star (G q.1.1 q.2)
    formQ .d2 (thetaVal .d2) n₀ s₀ Ωz χ Γ₁ ≤
      HubbardPlane.latQbar δ n₀ s₀ (fun z => HubbardPlane.chiP (χ z)) G := by
  intro Γ₁
  have hPproj : ∀ z, HubbardTexture.IsProj (HubbardPlane.chiP (χ z)) ∧
      (HubbardPlane.chiP (χ z)).trace = 1 := fun z =>
    HubbardPlane.chiP_proj (unit_ip_of_sum_norm_sq (hχ z))
  let P : (Fin 2 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ := fun z => HubbardPlane.chiP (χ z)
  have hPsite : ∀ z, (if z ∈ Ωz then rankOneProj (χ z) else 0) = HubbardPlane.cutP Ωz P z := by
    intro z
    by_cases hz : z ∈ Ωz
    · rw [ite_eq_left hz, HubbardPlane.cutP_in P hz]; exact (chiP_eq_rankOneProj (χ z)).symm
    · rw [ite_eq_right hz, HubbardPlane.cutP_out P hz]
  have hshift : ∀ (k : Fin 2 → ℤ),
      (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + k)).re -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - k)).re) -
        HubbardPlane.theta0 / 4 *
          (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, HubbardPlane.formN (HubbardPlane.cutP Ωz P (x + k)) (G x) -
            ∑ x ∈ Ωz, HubbardPlane.formN (HubbardPlane.cutP Ωz P (x - k)) (G x)) ≤
      ∑' z : Fin 2 → ℤ, HubbardPlane.formXY δ (P z) (P (z + k)) (G (z + k) - G z) := by
    intro k
    have sN : HasSum (fun y => HubbardTexture.sq2 (G y)) (∑ y ∈ Ωz, HubbardTexture.sq2 (G y)) :=
      hasSum_sum_of_ne_finset_zero fun y hy => by simp [hG0 y hy, HubbardTexture.sq2]
    have sN' : HasSum (fun x => HubbardTexture.sq2 (G (x + k))) (∑ y ∈ Ωz, HubbardTexture.sq2 (G y)) :=
      ((Equiv.addRight k).hasSum_iff (f := fun y => HubbardTexture.sq2 (G y))).mpr sN
    have sC : HasSum (fun y => (star (G y) ⬝ᵥ G (y + k)).re) (∑ y ∈ Ωz, (star (G y) ⬝ᵥ G (y + k)).re) :=
      hasSum_sum_of_ne_finset_zero fun y hy => by simp [hG0 y hy]
    have sC' : HasSum (fun y => (star (G y) ⬝ᵥ G (y - k)).re) (∑ y ∈ Ωz, (star (G y) ⬝ᵥ G (y - k)).re) :=
      hasSum_sum_of_ne_finset_zero fun y hy => by simp [hG0 y hy]
    have eC : ∑ y ∈ Ωz, (star (G y) ⬝ᵥ G (y - k)).re = ∑ y ∈ Ωz, (star (G y) ⬝ᵥ G (y + k)).re := by
      have h1 := ((Equiv.addRight k).hasSum_iff (f := fun y => (star (G y) ⬝ᵥ G (y - k)).re)).mpr sC'
      have e : (fun y => (star (G y) ⬝ᵥ G (y - k)).re) ∘ (Equiv.addRight k) =
          fun x => (star (G x) ⬝ᵥ G (x + k)).re := funext fun x => by
        simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right]
        exact dot_re_symm2 _ _
      rw [e] at h1; exact h1.unique sC
    have sB1 : HasSum (fun x => HubbardPlane.formN (HubbardPlane.cutP Ωz P (x + k)) (G x))
        (∑ x ∈ Ωz, HubbardPlane.formN (HubbardPlane.cutP Ωz P (x + k)) (G x)) :=
      hasSum_sum_of_ne_finset_zero fun x hx => by rw [hG0 x hx, HubbardPlane.formN_vec_zero]
    have sB2' : HasSum (fun y => HubbardPlane.formN (HubbardPlane.cutP Ωz P (y - k)) (G y))
        (∑ y ∈ Ωz, HubbardPlane.formN (HubbardPlane.cutP Ωz P (y - k)) (G y)) :=
      hasSum_sum_of_ne_finset_zero fun y hy => by rw [hG0 y hy, HubbardPlane.formN_vec_zero]
    have sB2 : HasSum (fun x => HubbardPlane.formN (HubbardPlane.cutP Ωz P x) (G (x + k)))
        (∑ y ∈ Ωz, HubbardPlane.formN (HubbardPlane.cutP Ωz P (y - k)) (G y)) := by
      have h1 := ((Equiv.addRight k).hasSum_iff
        (f := fun y => HubbardPlane.formN (HubbardPlane.cutP Ωz P (y - k)) (G y))).mpr sB2'
      have e : (fun y => HubbardPlane.formN (HubbardPlane.cutP Ωz P (y - k)) (G y)) ∘ (Equiv.addRight k) =
          fun x => HubbardPlane.formN (HubbardPlane.cutP Ωz P x) (G (x + k)) := funext fun x => by
        simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right]
      rwa [e] at h1
    have hs := ((sN.add sN').sub (sC.mul_left 2)).sub ((((sN.add sN').sub sB2).sub sB1).mul_left
      (HubbardPlane.theta0 / 4))
    have hr : Summable fun z : Fin 2 → ℤ => HubbardPlane.formXY δ (P z) (P (z + k)) (G (z + k) - G z) := by
      classical
      refine summable_of_ne_finset_zero (s := Ωz ∪ Ωz.image fun y => y - k) fun z hz => ?_
      rw [Finset.mem_union, not_or, Finset.mem_image] at hz
      have h1 : G z = 0 := hG0 z hz.1
      have h2 : G (z + k) = 0 := hG0 _ fun h => hz.2 ⟨z + k, h, by abel⟩
      rw [h1, h2, sub_zero]; simp [HubbardPlane.formXY, HubbardPlane.sq2]
    have hterm : ∀ z : Fin 2 → ℤ,
        (HubbardTexture.sq2 (G z) + HubbardTexture.sq2 (G (z + k)) -
            2 * (star (G z) ⬝ᵥ G (z + k)).re) -
          HubbardPlane.theta0 / 4 *
            (HubbardTexture.sq2 (G z) + HubbardTexture.sq2 (G (z + k)) -
              HubbardPlane.formN (HubbardPlane.cutP Ωz P z) (G (z + k)) -
              HubbardPlane.formN (HubbardPlane.cutP Ωz P (z + k)) (G z)) ≤
        HubbardPlane.formXY δ (P z) (P (z + k)) (G (z + k) - G z) := by
      intro z
      have hsqeq : ∀ u : Fin 2 → ℂ, HubbardTexture.sq2 u = HubbardPlane.sq2 u := fun _ => rfl
      simp_rw [hsqeq]
      have esub : HubbardPlane.sq2 (G z) + HubbardPlane.sq2 (G (z + k)) -
          2 * (star (G z) ⬝ᵥ G (z + k)).re = HubbardPlane.sq2 (G (z + k) - G z) := by
        simp only [HubbardPlane.sq2, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.star_apply,
          Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [esub]
      have hGc' : ∀ w, P w *ᵥ G w = G w := fun w => by rw [show P w = rankOneProj (χ w) from chiP_eq_rankOneProj _]; exact hGc w
      by_cases hz : z ∈ Ωz <;> by_cases hzk : z + k ∈ Ωz
      · rw [HubbardPlane.cutP_in P hz, HubbardPlane.cutP_in P hzk]
        exact HubbardPlane.pair_both δ (hPproj z).1 (hPproj (z + k)).1 (hPproj z).2 (hPproj (z + k)).2
          (hGc' z) (hGc' (z + k))
      · rw [hG0 _ hzk, HubbardPlane.cutP_out P hzk, HubbardPlane.formN_vec_zero,
          HubbardPlane.formN_zero, zero_sub]
        have hsq0 : HubbardPlane.sq2 (0 : Fin 2 → ℂ) = 0 := by simp [HubbardPlane.sq2]
        have hsqn : HubbardPlane.sq2 (-G z) = HubbardPlane.sq2 (G z) := by simp [HubbardPlane.sq2]
        have hfxn : HubbardPlane.formXY δ (P z) (P (z + k)) (-G z) =
            HubbardPlane.formXY δ (P z) (P (z + k)) (G z) := by
          simp only [HubbardPlane.formXY, Matrix.mulVec_neg, HubbardPlane.sq2, Pi.neg_apply, norm_neg]
        rw [hsq0, hsqn, hfxn]
        have h1 := (HubbardPlane.pair_one hδ hδ1 (hPproj z).1 (hPproj (z + k)).1 (hPproj z).2 (hGc' z)).1
        linarith
      · rw [hG0 _ hz, HubbardPlane.cutP_out P hz, HubbardPlane.formN_vec_zero,
          HubbardPlane.formN_zero, sub_zero]
        have hsq0 : HubbardPlane.sq2 (0 : Fin 2 → ℂ) = 0 := by simp [HubbardPlane.sq2]
        rw [hsq0]
        have h1 := (HubbardPlane.pair_one hδ hδ1 (hPproj (z + k)).1 (hPproj z).1 (hPproj (z + k)).2
          (hGc' (z + k))).2
        linarith
      · rw [hG0 _ hz, hG0 _ hzk, sub_zero, HubbardPlane.formN_vec_zero, HubbardPlane.formN_vec_zero]
        simp [HubbardPlane.formXY, HubbardPlane.sq2]
    have hkey := hasSum_le hterm hs hr.hasSum
    rw [eC]; linarith
  have hm : momTrace (multiW .d2 n₀ s₀) Ωz Γ₁ =
      ∑ a : Fin 2, scaleAvg n₀ s₀ fun s =>
        (1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + Pi.single a (s : ℤ))).re -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - Pi.single a (s : ℤ))).re) :=
    momTrace_multiW_rankOne .d2 n₀ s₀ Ωz G hG0
  have ht_raw := turnW_eq_M .d2 n₀ s₀ Ωz χ G Γ₁
    (fun x i j => Matrix.of_apply _ (x, i) (x, j))
    (fun z => HubbardPlane.signN (HubbardPlane.cutP Ωz P z))
    (fun z => by
      simp only [reduceCtorEq, ↓reduceIte]
      exact congrArg HubbardPlane.signN (hPsite z).symm)
  simp only [reduceCtorEq, ↓reduceIte] at ht_raw
  have ht : turnW .d2 n₀ s₀ Ωz χ Γ₁ =
      (1 / 4 : ℝ) *
        ∑ a : Fin 2, scaleAvg n₀ s₀ fun s =>
          (1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ HubbardPlane.signN (HubbardPlane.cutP Ωz P (x + Pi.single a (s : ℤ))) *ᵥ G x).re -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ HubbardPlane.signN (HubbardPlane.cutP Ωz P (x - Pi.single a (s : ℤ))) *ᵥ G x).re) :=
    ht_raw
  unfold formQ
  change momTrace (multiW .d2 n₀ s₀) Ωz Γ₁ - thetaVal .d2 * turnW .d2 n₀ s₀ Ωz χ Γ₁ ≤ _
  rw [hm, ht]
  have hθeq : thetaVal .d2 = HubbardPlane.theta0 := rfl
  rw [hθeq]
  unfold HubbardPlane.latQbar
  rw [← mul_assoc]
  conv_lhs => rhs; rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hscale_sub : ∀ (φ ψ : ℕ → ℝ) (c : ℝ),
      scaleAvg n₀ s₀ φ - c * scaleAvg n₀ s₀ ψ = scaleAvg n₀ s₀ fun s => φ s - c * ψ s := by
    intro φ ψ c; unfold scaleAvg
    rw [mul_left_comm, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hscale_sub]
  change HubbardPlane.scaleAvg n₀ s₀ _ ≤ HubbardPlane.scaleAvg n₀ s₀ _
  refine HubbardPlane.scaleAvg_mono n₀ s₀ fun s _ _ => ?_
  unfold HubbardPlane.latQ
  have hterm_eq :
      (1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + Pi.single a (s : ℤ))).re -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - Pi.single a (s : ℤ))).re) -
        HubbardPlane.theta0 * (1 / 4) * ((1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ HubbardPlane.signN (HubbardPlane.cutP Ωz P (x + Pi.single a (s : ℤ))) *ᵥ G x).re -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ HubbardPlane.signN (HubbardPlane.cutP Ωz P (x - Pi.single a (s : ℤ))) *ᵥ G x).re)) =
      (1 / (s : ℝ) ^ 2) *
        ((2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + HubbardPlane.stepZ s a)).re -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - HubbardPlane.stepZ s a)).re) -
          HubbardPlane.theta0 / 4 *
            (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
              ∑ x ∈ Ωz, HubbardPlane.formN (HubbardPlane.cutP Ωz P (x + HubbardPlane.stepZ s a)) (G x) -
              ∑ x ∈ Ωz, HubbardPlane.formN (HubbardPlane.cutP Ωz P (x - HubbardPlane.stepZ s a)) (G x))) := by
    unfold HubbardPlane.formN HubbardPlane.stepZ; ring
  rw [hterm_eq]
  exact mul_le_mul_of_nonneg_left (hshift (HubbardPlane.stepZ s a)) (by positivity)

/-- **3D rank-one comparison (`formQ = latQbar`):**
Exact equality at `θ = 0.347`. -/
private lemma formQ_rankOne_eq_d3 (n₀ s₀ : ℕ) (Ωz : Finset (Fin 3 → ℤ))
    (χ : (Fin 3 → ℤ) → Fin 2 → ℂ) (hχ : ∀ z, ∑ i : Fin 2, ‖χ z i‖ ^ 2 = 1)
    (G : (Fin 3 → ℤ) → Fin 2 → ℂ) (hG0 : ∀ z, z ∉ Ωz → G z = 0)
    (hGc : ∀ z, rankOneProj (χ z) *ᵥ G z = G z) :
    let Γ₁ : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ :=
      Matrix.of fun p q => G p.1.1 p.2 * star (G q.1.1 q.2)
    let Psite : (Fin 3 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun z => if z ∈ Ωz then rankOneProj (χ z) else 0
    formQ .d3 (thetaVal .d3) n₀ s₀ Ωz χ Γ₁ =
      HubbardTexture.latQbar n₀ s₀ Psite G := by
  intro Γ₁ Psite
  have hPproj : ∀ z, HubbardTexture.IsProj (Psite z) := by
    intro z; dsimp only [Psite]
    by_cases hz : z ∈ Ωz
    · rw [ite_eq_left hz, ← chiP_eq_rankOneProj]
      exact (HubbardPlane.chiP_proj (unit_ip_of_sum_norm_sq (hχ z))).1
    · rw [ite_eq_right hz]; exact ⟨by simp, by simp⟩
  have hPG : ∀ z, Psite z *ᵥ G z = G z := by
    intro z; dsimp only [Psite]
    by_cases hz : z ∈ Ωz
    · rw [ite_eq_left hz]; exact hGc z
    · rw [ite_eq_right hz, hG0 z hz, Matrix.zero_mulVec]
  have hdot_proj : ∀ (z : Fin 3 → ℤ) (v : Fin 2 → ℂ),
      (star v ⬝ᵥ Psite z *ᵥ v).re = HubbardTexture.sq2 (Psite z *ᵥ v) := by
    intro z v
    have h1 : Psite z *ᵥ (Psite z *ᵥ v) = Psite z *ᵥ v := by
      rw [Matrix.mulVec_mulVec, (hPproj z).2]
    have h2 : star v ⬝ᵥ Psite z *ᵥ (Psite z *ᵥ v) = star (Psite z *ᵥ v) ⬝ᵥ (Psite z *ᵥ v) := by
      rw [Matrix.star_mulVec, (hPproj z).1, Matrix.dotProduct_mulVec]
    calc (star v ⬝ᵥ Psite z *ᵥ v).re
        = (star v ⬝ᵥ Psite z *ᵥ (Psite z *ᵥ v)).re := by rw [h1]
      _ = (star (Psite z *ᵥ v) ⬝ᵥ (Psite z *ᵥ v)).re := by rw [h2]
      _ = HubbardTexture.sq2 (Psite z *ᵥ v) := by
          simp only [dotProduct, Pi.star_apply, HubbardTexture.sq2, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hshift : ∀ (k : Fin 3 → ℤ),
      (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + k)).re -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - k)).re) -
        HubbardTexture.theta0 / 2 *
          (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x + k) *ᵥ G x).re -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x - k) *ᵥ G x).re) =
      (1 / 2) * ∑' z : Fin 3 → ℤ,
        (HubbardTexture.formP (Psite z) (G (z + k) - G z) +
          HubbardTexture.formP (Psite (z + k)) (G (z + k) - G z)) := by
    intro k
    have sN : HasSum (fun y => HubbardTexture.sq2 (G y)) (∑ y ∈ Ωz, HubbardTexture.sq2 (G y)) :=
      hasSum_sum_of_ne_finset_zero fun y hy => by simp [hG0 y hy, HubbardTexture.sq2]
    have sN' : HasSum (fun x => HubbardTexture.sq2 (G (x + k))) (∑ y ∈ Ωz, HubbardTexture.sq2 (G y)) :=
      ((Equiv.addRight k).hasSum_iff (f := fun y => HubbardTexture.sq2 (G y))).mpr sN
    have sC : HasSum (fun y => (star (G y) ⬝ᵥ G (y + k)).re) (∑ y ∈ Ωz, (star (G y) ⬝ᵥ G (y + k)).re) :=
      hasSum_sum_of_ne_finset_zero fun y hy => by simp [hG0 y hy]
    have sC' : HasSum (fun y => (star (G y) ⬝ᵥ G (y - k)).re) (∑ y ∈ Ωz, (star (G y) ⬝ᵥ G (y - k)).re) :=
      hasSum_sum_of_ne_finset_zero fun y hy => by simp [hG0 y hy]
    have eC : ∑ y ∈ Ωz, (star (G y) ⬝ᵥ G (y - k)).re = ∑ y ∈ Ωz, (star (G y) ⬝ᵥ G (y + k)).re := by
      have h1 := ((Equiv.addRight k).hasSum_iff (f := fun y => (star (G y) ⬝ᵥ G (y - k)).re)).mpr sC'
      have e : (fun y => (star (G y) ⬝ᵥ G (y - k)).re) ∘ (Equiv.addRight k) =
          fun x => (star (G x) ⬝ᵥ G (x + k)).re := funext fun x => by
        simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right]
        exact dot_re_symm2 _ _
      rw [e] at h1; exact h1.unique sC
    have sB1 : HasSum (fun x => HubbardTexture.sq2 (Psite (x + k) *ᵥ G x))
        (∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x + k) *ᵥ G x).re) := by
      simp_rw [hdot_proj]
      exact hasSum_sum_of_ne_finset_zero fun x hx => by simp [hG0 x hx, HubbardTexture.sq2]
    have sB2' : HasSum (fun y => HubbardTexture.sq2 (Psite (y - k) *ᵥ G y))
        (∑ y ∈ Ωz, (star (G y) ⬝ᵥ Psite (y - k) *ᵥ G y).re) := by
      simp_rw [hdot_proj]
      exact hasSum_sum_of_ne_finset_zero fun y hy => by simp [hG0 y hy, HubbardTexture.sq2]
    have sB2 : HasSum (fun x => HubbardTexture.sq2 (Psite x *ᵥ G (x + k)))
        (∑ y ∈ Ωz, (star (G y) ⬝ᵥ Psite (y - k) *ᵥ G y).re) := by
      have h1 := ((Equiv.addRight k).hasSum_iff
        (f := fun y => HubbardTexture.sq2 (Psite (y - k) *ᵥ G y))).mpr sB2'
      have e : (fun y => HubbardTexture.sq2 (Psite (y - k) *ᵥ G y)) ∘ (Equiv.addRight k) =
          fun x => HubbardTexture.sq2 (Psite x *ᵥ G (x + k)) := funext fun x => by
        simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right]
      rwa [e] at h1
    have hsqsub : ∀ u v : Fin 2 → ℂ,
        HubbardTexture.sq2 (u - v) = HubbardTexture.sq2 u + HubbardTexture.sq2 v - 2 * (star v ⬝ᵥ u).re := by
      intro u v
      simp only [HubbardTexture.sq2, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.star_apply,
        Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hpt : ∀ z : Fin 3 → ℤ,
        HubbardTexture.formP (Psite z) (G (z + k) - G z) +
          HubbardTexture.formP (Psite (z + k)) (G (z + k) - G z) =
        (2 - HubbardTexture.theta0) * (HubbardTexture.sq2 (G z) + HubbardTexture.sq2 (G (z + k))) -
          4 * (star (G z) ⬝ᵥ G (z + k)).re +
          HubbardTexture.theta0 * (HubbardTexture.sq2 (Psite z *ᵥ G (z + k)) +
            HubbardTexture.sq2 (Psite (z + k) *ᵥ G z)) := by
      intro z
      unfold HubbardTexture.formP
      have h1 : HubbardTexture.sq2 (Psite z *ᵥ (G (z + k) - G z)) =
          HubbardTexture.sq2 (Psite z *ᵥ G (z + k)) + HubbardTexture.sq2 (G z) -
            2 * (star (G z) ⬝ᵥ G (z + k)).re := by
        rw [Matrix.mulVec_sub, hPG z, hsqsub]
        have hd : star (G z) ⬝ᵥ Psite z *ᵥ G (z + k) = star (G z) ⬝ᵥ G (z + k) := by
          rw [Matrix.dotProduct_mulVec, ← (hPproj z).1, ← Matrix.star_mulVec, hPG z]
        rw [hd]
      have h2 : HubbardTexture.sq2 (Psite (z + k) *ᵥ (G (z + k) - G z)) =
          HubbardTexture.sq2 (G (z + k)) + HubbardTexture.sq2 (Psite (z + k) *ᵥ G z) -
            2 * (star (G z) ⬝ᵥ G (z + k)).re := by
        rw [Matrix.mulVec_sub, hPG (z + k), hsqsub]
        have hd : (star (Psite (z + k) *ᵥ G z) ⬝ᵥ G (z + k)).re = (star (G z) ⬝ᵥ G (z + k)).re := by
          rw [Matrix.star_mulVec, (hPproj (z + k)).1, ← Matrix.dotProduct_mulVec, hPG (z + k)]
        rw [hd]
      have hα : HubbardTexture.alpha0 = 1 - HubbardTexture.theta0 := by
        norm_num [HubbardTexture.alpha0, HubbardTexture.theta0]
      rw [hsqsub, h1, h2, hα]; ring
    have hsum_all := ((((sN.add sN').mul_left (2 - HubbardTexture.theta0)).sub
      (sC.mul_left 4)).add ((sB2.add sB1).mul_left HubbardTexture.theta0))
    have htsum : ∑' z : Fin 3 → ℤ,
        (HubbardTexture.formP (Psite z) (G (z + k) - G z) +
          HubbardTexture.formP (Psite (z + k)) (G (z + k) - G z)) =
        (2 - HubbardTexture.theta0) * (∑ x ∈ Ωz, HubbardTexture.sq2 (G x) +
          ∑ x ∈ Ωz, HubbardTexture.sq2 (G x)) -
          4 * ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + k)).re +
          HubbardTexture.theta0 * (∑ y ∈ Ωz, (star (G y) ⬝ᵥ Psite (y - k) *ᵥ G y).re +
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x + k) *ᵥ G x).re) := by
      simp_rw [hpt]; exact hsum_all.tsum_eq
    rw [htsum, eC]; ring
  have hm : momTrace (multiW .d3 n₀ s₀) Ωz Γ₁ =
      ∑ a : Fin 3, scaleAvg n₀ s₀ fun s =>
        (1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + Pi.single a (s : ℤ))).re -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - Pi.single a (s : ℤ))).re) :=
    momTrace_multiW_rankOne .d3 n₀ s₀ Ωz G hG0
  have ht_raw := turnW_eq_M .d3 n₀ s₀ Ωz χ G Γ₁
    (fun x i j => Matrix.of_apply _ (x, i) (x, j))
    Psite (fun _ => by simp only [↓reduceIte]; rfl)
  simp only [↓reduceIte] at ht_raw
  have ht : turnW .d3 n₀ s₀ Ωz χ Γ₁ =
      (1 / 2 : ℝ) *
        ∑ a : Fin 3, scaleAvg n₀ s₀ fun s =>
          (1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x + Pi.single a (s : ℤ)) *ᵥ G x).re -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x - Pi.single a (s : ℤ)) *ᵥ G x).re) :=
    ht_raw
  unfold formQ
  change momTrace (multiW .d3 n₀ s₀) Ωz Γ₁ - thetaVal .d3 * turnW .d3 n₀ s₀ Ωz χ Γ₁ = _
  rw [hm, ht]
  have hθeq : thetaVal .d3 = HubbardTexture.theta0 := rfl
  rw [hθeq]
  unfold HubbardTexture.latQbar
  rw [← mul_assoc]
  conv_lhs => rhs; rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hscale_sub : ∀ (φ ψ : ℕ → ℝ) (c : ℝ),
      scaleAvg n₀ s₀ φ - c * scaleAvg n₀ s₀ ψ = scaleAvg n₀ s₀ fun s => φ s - c * ψ s := by
    intro φ ψ c; unfold scaleAvg
    rw [mul_left_comm, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hscale_sub]
  refine congrArg (scaleAvg n₀ s₀) (funext fun s => ?_)
  unfold HubbardTexture.latQ HubbardTexture.stepZ
  have hsh := hshift (Pi.single a (s : ℤ))
  calc (1 / (s : ℝ) ^ 2) * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + Pi.single a (s : ℤ))).re -
          ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - Pi.single a (s : ℤ))).re) -
        HubbardTexture.theta0 * (1 / 2) * ((1 / (s : ℝ) ^ 2) *
          (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x + Pi.single a (s : ℤ)) *ᵥ G x).re -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x - Pi.single a (s : ℤ)) *ᵥ G x).re))
      = (1 / (s : ℝ) ^ 2) * ((2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x + Pi.single a (s : ℤ))).re -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ G (x - Pi.single a (s : ℤ))).re) -
          HubbardTexture.theta0 / 2 * (2 * ∑ x ∈ Ωz, HubbardTexture.sq2 (G x) -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x + Pi.single a (s : ℤ)) *ᵥ G x).re -
            ∑ x ∈ Ωz, (star (G x) ⬝ᵥ Psite (x - Pi.single a (s : ℤ)) *ᵥ G x).re)) := by ring
    _ = (1 / (s : ℝ) ^ 2) * ((1 / 2) * ∑' z : Fin 3 → ℤ,
          (HubbardTexture.formP (Psite z) (G (z + Pi.single a (s : ℤ)) - G z) +
            HubbardTexture.formP (Psite (z + Pi.single a (s : ℤ))) (G (z + Pi.single a (s : ℤ)) - G z))) := by
        rw [hsh]
    _ = _ := by ring

private lemma formQ_sum_mat {ι : Type*} (s : Finset ι) (d : Dim) (θ : ℝ) (n₀ s₀ : ℕ)
    (Ωz : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
    (Q : ι → Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ) :
    formQ d θ n₀ s₀ Ωz χ (∑ k ∈ s, Q k) = ∑ k ∈ s, formQ d θ n₀ s₀ Ωz χ (Q k) := by
  have hm : momTrace (multiW d n₀ s₀) Ωz (∑ k ∈ s, Q k) =
      ∑ k ∈ s, momTrace (multiW d n₀ s₀) Ωz (Q k) := by
    have hcont : Continuous (multiW d n₀ s₀) := by
      unfold multiW scaleAvg
      refine continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_finsetSum _ fun s _ =>
          (((UnitAddTorus.mFourier _).continuous.sub continuous_const).norm.pow 2).div_const _))
    have hint : ∀ k : ι, Integrable (fun p : TorMom d.toNat => multiW d n₀ s₀ p *
        (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Q k (x, i) (y, i)).re) := by
      intro k
      refine (hcont.mul (Complex.continuous_re.comp ?_)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
        continuous_finsetSum _ fun i _ => (UnitAddTorus.mFourier _).continuous.mul continuous_const
    unfold momTrace
    have hpt : ∀ p : TorMom d.toNat,
        multiW d n₀ s₀ p * (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * (∑ k ∈ s, Q k) (x, i) (y, i)).re =
        ∑ k ∈ s, multiW d n₀ s₀ p * (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Q k (x, i) (y, i)).re := by
      intro p
      simp only [Matrix.sum_apply, Finset.mul_sum]
      have hswap : (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2, ∑ k ∈ s,
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Q k (x, i) (y, i)) =
          ∑ k ∈ s, ∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Q k (x, i) (y, i) := by
        calc _ = ∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ k ∈ s, ∑ i : Fin 2, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x : ↥Ωz, ∑ k ∈ s, ∑ y : ↥Ωz, ∑ i : Fin 2, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap, Complex.re_sum, Finset.mul_sum]
    simp_rw [hpt]
    exact integral_finsetSum s fun k _ => hint k
  have hw : turnW d n₀ s₀ Ωz χ (∑ k ∈ s, Q k) = ∑ k ∈ s, turnW d n₀ s₀ Ωz χ (Q k) := by
    let Msite (z : Fin d.toNat → ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
      if d = .d3 then (if z ∈ Ωz then rankOneProj (χ z) else 0)
      else HubbardPlane.signN (if z ∈ Ωz then rankOneProj (χ z) else 0)
    let term (a : Fin d.toNat) (r : ℕ) (x : ↥Ωz) (M : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ) : ℝ :=
      (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Msite (x.1 + Pi.single a (r : ℤ)) - Msite (x.1 - Pi.single a (r : ℤ))) *
        Matrix.of fun i j => M (x, i) (x, j)).trace.re
    have hinner : ∀ a r x, term a r x (∑ k ∈ s, Q k) = ∑ k ∈ s, term a r x (Q k) := by
      intro a r x; dsimp only [term]
      have hM : (Matrix.of fun i j : Fin 2 => (∑ k ∈ s, Q k) (x, i) (x, j)) =
          ∑ k ∈ s, Matrix.of fun i j : Fin 2 => Q k (x, i) (x, j) := by
        ext i j; simp [Matrix.sum_apply]
      rw [hM, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    have hturn : ∀ M, turnW d n₀ s₀ Ωz χ M =
        (if d = .d3 then (1 / 2 : ℝ) else 1 / 4) *
          ∑ a : Fin d.toNat, scaleAvg n₀ s₀ fun r => (1 / (r : ℝ) ^ 2) * ∑ x : ↥Ωz, term a r x M :=
      fun _ => rfl
    rw [hturn]; simp_rw [hturn, hinner]
    unfold scaleAvg
    simp_rw [Finset.mul_sum]
    have hcomm : ∀ (a : Fin d.toNat) (i : ℕ) (r : ℕ),
        ∑ x : ↥Ωz, ∑ k ∈ s,
          (if d = .d3 then (1 / 2 : ℝ) else 1 / 4) *
            ((1 / (n₀ : ℝ)) * ((1 / ((2 : ℝ) ^ i * (s₀ : ℝ))) * ((1 / (r : ℝ) ^ 2) * term a r x (Q k)))) =
        ∑ k ∈ s, ∑ x : ↥Ωz,
          (if d = .d3 then (1 / 2 : ℝ) else 1 / 4) *
            ((1 / (n₀ : ℝ)) * ((1 / ((2 : ℝ) ^ i * (s₀ : ℝ))) * ((1 / (r : ℝ) ^ 2) * term a r x (Q k)))) :=
      fun _ _ _ => Finset.sum_comm
    calc _ = ∑ a : Fin d.toNat, ∑ i ∈ Finset.range n₀, ∑ r ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
              ∑ x : ↥Ωz, ∑ k ∈ s,
                (if d = .d3 then (1 / 2 : ℝ) else 1 / 4) *
                  ((1 / (n₀ : ℝ)) * ((1 / ((2 : ℝ) ^ i * (s₀ : ℝ))) * ((1 / (r : ℝ) ^ 2) * term a r x (Q k)))) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ a : Fin d.toNat, ∑ i ∈ Finset.range n₀, ∑ r ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
              ∑ k ∈ s, ∑ x : ↥Ωz, _ := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun r _ => hcomm a i r
      _ = ∑ a : Fin d.toNat, ∑ i ∈ Finset.range n₀, ∑ k ∈ s,
              ∑ r ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), ∑ x : ↥Ωz, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin d.toNat, ∑ k ∈ s, ∑ i ∈ Finset.range n₀,
              ∑ r ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), ∑ x : ↥Ωz, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k ∈ s, ∑ a : Fin d.toNat, ∑ i ∈ Finset.range n₀,
              ∑ r ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), ∑ x : ↥Ωz, _ := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
  unfold formQ
  rw [hm, hw, Finset.mul_sum, ← Finset.sum_sub_distrib]

private lemma formQ_smul_real (d : Dim) (θ : ℝ) (n₀ s₀ : ℕ) (Ωz : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ) (r : ℝ)
    (Q : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ) :
    formQ d θ n₀ s₀ Ωz χ ((r : ℂ) • Q) = r * formQ d θ n₀ s₀ Ωz χ Q := by
  have hm : momTrace (multiW d n₀ s₀) Ωz ((r : ℂ) • Q) = r * momTrace (multiW d n₀ s₀) Ωz Q := by
    unfold momTrace
    have hpt : ∀ p : TorMom d.toNat,
        multiW d n₀ s₀ p * (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * ((r : ℂ) • Q) (x, i) (y, i)).re =
        r * (multiW d n₀ s₀ p * (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Q (x, i) (y, i)).re) := by
      intro p
      have h1 : (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * ((r : ℂ) • Q) (x, i) (y, i)) =
          (r : ℂ) * ∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Q (x, i) (y, i) := by
        simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, Complex.re_ofReal_mul]; ring
    simp_rw [hpt, integral_const_mul]
  have hw : turnW d n₀ s₀ Ωz χ ((r : ℂ) • Q) = r * turnW d n₀ s₀ Ωz χ Q := by
    let Msite (z : Fin d.toNat → ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
      if d = .d3 then (if z ∈ Ωz then rankOneProj (χ z) else 0)
      else HubbardPlane.signN (if z ∈ Ωz then rankOneProj (χ z) else 0)
    let term (a : Fin d.toNat) (s : ℕ) (x : ↥Ωz) (M : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ) : ℝ :=
      (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Msite (x.1 + Pi.single a (s : ℤ)) - Msite (x.1 - Pi.single a (s : ℤ))) *
        Matrix.of fun i j => M (x, i) (x, j)).trace.re
    have hinner : ∀ a s x, term a s x ((r : ℂ) • Q) = r * term a s x Q := by
      intro a s x; dsimp only [term]
      have hM : (Matrix.of fun i j : Fin 2 => ((r : ℂ) • Q) (x, i) (x, j)) =
          (r : ℂ) • Matrix.of fun i j : Fin 2 => Q (x, i) (x, j) := by
        ext i j; simp [Matrix.smul_apply]
      rw [hM, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hturn : ∀ M, turnW d n₀ s₀ Ωz χ M =
        (if d = .d3 then (1 / 2 : ℝ) else 1 / 4) *
          ∑ a : Fin d.toNat, scaleAvg n₀ s₀ fun s => (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ωz, term a s x M :=
      fun _ => rfl
    rw [hturn, hturn]; simp_rw [hinner]
    have hscale_r : ∀ a : Fin d.toNat,
        scaleAvg n₀ s₀ (fun s => (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ωz, r * term a s x Q) =
        r * scaleAvg n₀ s₀ (fun s => (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ωz, term a s x Q) := by
      intro a; unfold scaleAvg
      have h1 : ∀ s : ℕ, (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ωz, r * term a s x Q =
          r * ((1 / (s : ℝ) ^ 2) * ∑ x : ↥Ωz, term a s x Q) := fun s => by
        rw [← Finset.mul_sum]; ring
      have h2 : ∀ i : ℕ, (1 / ((2 : ℝ) ^ i * (s₀ : ℝ))) *
          ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
            r * ((1 / (s : ℝ) ^ 2) * ∑ x : ↥Ωz, term a s x Q) =
          r * ((1 / ((2 : ℝ) ^ i * (s₀ : ℝ))) *
            ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀),
              (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ωz, term a s x Q) := fun i => by
        rw [← Finset.mul_sum]; ring
      simp_rw [h1, h2, ← Finset.mul_sum]; ring
    simp_rw [hscale_r, ← Finset.mul_sum]
    ring
  unfold formQ; rw [hm, hw]; ring

/-- 2D IMS localization bound (reproducing the private `HubbardPlane.window_ims` using public `formXY` lemmas). -/
private lemma window_ims_2d {L : ℕ} [NeZero L] (δ : ℝ) {n : ℕ}
    (χ F : HubbardPlane.T2 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1)
    (z : Fin n → HubbardPlane.T2 L → ℝ) {k : ℝ}
    (hz : ∀ x, ∑ α, z α x ^ 2 = 1)
    (hk : ∀ x a, ∑ α, (z α (x + Pi.single a (1 : ZMod L)) - z α x) ^ 2 ≤ k)
    (a : Fin 2) (s : ℕ) (hs : 1 ≤ s) :
    ∑ α, HubbardPlane.torQ δ χ (fun x => (z α x : ℂ) • F x) a s ≤
      HubbardPlane.torQ δ χ F a s + k * ∑ x, HubbardTexture.sq2 (F x) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hst : ∀ x : HubbardPlane.T2 L,
      ∑ α, (z α (x + Pi.single a (s : ZMod L)) - z α x) ^ 2 ≤ (s : ℝ) ^ 2 * k := by
    intro x
    have hstep : ∀ i : ℕ, (x + Pi.single a ((i + 1 : ℕ) : ZMod L) : HubbardPlane.T2 L) =
        x + Pi.single a (i : ZMod L) + Pi.single a 1 := fun i => by
      rw [add_assoc, ← Pi.single_add]; push_cast; rfl
    have h1 : ∀ α, (z α (x + Pi.single a (s : ZMod L)) - z α x) ^ 2 ≤
        s * ∑ i ∈ Finset.range s, (z α (x + Pi.single a (i : ZMod L) + Pi.single a 1) -
          z α (x + Pi.single a (i : ZMod L))) ^ 2 := by
      intro α
      have h2 : z α (x + Pi.single a (s : ZMod L)) - z α x =
          ∑ i ∈ Finset.range s, (z α (x + Pi.single a (i : ZMod L) + Pi.single a 1) -
            z α (x + Pi.single a (i : ZMod L))) := by
        have h3 := Finset.sum_range_sub (fun i : ℕ => z α (x + Pi.single a (i : ZMod L))) s
        simp only [hstep] at h3; rw [h3]; simp
      rw [h2]
      have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.range s)
        (f := fun i : ℕ => z α (x + Pi.single a (i : ZMod L) + Pi.single a 1) -
          z α (x + Pi.single a (i : ZMod L)))
      rwa [Finset.card_range] at h4
    refine (Finset.sum_le_sum fun α _ => h1 α).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h5 : ∑ i ∈ Finset.range s, ∑ α, (z α (x + Pi.single a (i : ZMod L) + Pi.single a 1) -
        z α (x + Pi.single a (i : ZMod L))) ^ 2 ≤ s * k := by
      refine (Finset.sum_le_sum fun i _ => hk _ a).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc _ ≤ (s : ℝ) * (s * k) := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg s)
      _ = _ := by ring
  have hxy_ims : ∀ (χ₁ χ₂ : Fin 2 → ℂ), ip χ₁ χ₁ = 1 → ip χ₂ χ₂ = 1 →
      ∀ (z' z : Fin n → ℝ), ∑ α, z' α ^ 2 = 1 → ∑ α, z α ^ 2 = 1 →
      ∀ {d' : ℝ}, ∑ α, (z' α - z α) ^ 2 ≤ d' → ∀ (u' u : Fin 2 → ℂ),
      ∑ α, HubbardPlane.formXY δ (HubbardPlane.chiP χ₁) (HubbardPlane.chiP χ₂)
        ((z' α : ℂ) • u' - (z α : ℂ) • u) ≤
        HubbardPlane.formXY δ (HubbardPlane.chiP χ₁) (HubbardPlane.chiP χ₂) (u' - u) +
          d' / 2 * (HubbardPlane.sq2 u' + HubbardPlane.sq2 u) := by
    intro χ₁ χ₂ h1 h2 z' z hz' hz d' hd u' u
    set q := HubbardPlane.formXY δ (HubbardPlane.chiP χ₁) (HubbardPlane.chiP χ₂)
    set B := (q (u' + u) - q (u' - u)) / 4 with hB_def
    have hpar := HubbardPlane.formXY_parallelogram δ (HubbardPlane.chiP χ₁) (HubbardPlane.chiP χ₂) u' u
    have hb_sub := HubbardPlane.formXY_bounds δ h1 h2 (u' - u)
    have hb_u' := HubbardPlane.formXY_bounds δ h1 h2 u'
    have hb_u := HubbardPlane.formXY_bounds δ h1 h2 u
    have hq_nn : 0 ≤ q (u' - u) :=
      (mul_nonneg (by norm_num [HubbardPlane.alpha0]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hb_sub.1
    have hB : B ≤ (HubbardPlane.sq2 u' + HubbardPlane.sq2 u) / 2 := by
      rw [hB_def]; linarith [hb_u'.2, hb_u.2]
    have hrc : ∀ (r' r : ℝ), q ((r' : ℂ) • u' - (r : ℂ) • u) =
        r' ^ 2 * q u' + r ^ 2 * q u - 2 * r' * r * B := by
      intro r' r
      have hsq : ∀ (a b : ℝ) (v' v : Fin 2 → ℂ),
          HubbardPlane.sq2 ((a : ℂ) • v' - (b : ℂ) • v) =
            a ^ 2 * HubbardPlane.sq2 v' + b ^ 2 * HubbardPlane.sq2 v -
              2 * a * b * ((HubbardPlane.sq2 (v' + v) - HubbardPlane.sq2 (v' - v)) / 4) := by
        intro a b v' v
        simp only [HubbardPlane.sq2, Fin.sum_univ_two, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      dsimp only [B, q]; unfold HubbardPlane.formXY
      split_ifs
      · simp_rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_add]
        rw [hsq r' r u' u, hsq r' r _ _, hsq r' r _ _]
        ring
      · exact hsq r' r u' u
    have hcomb : ∑ α, q ((z' α : ℂ) • u' - (z α : ℂ) • u) =
        q (u' - u) + B * ∑ α, (z' α - z α) ^ 2 := by
      simp_rw [hrc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hz', hz,
        one_mul]
      have h3 : ∑ α, (z' α - z α) ^ 2 = 2 - 2 * ∑ α, z' α * z α := by
        have h4 : ∑ α, (z' α - z α) ^ 2 = ∑ α, (z' α ^ 2 + z α ^ 2 - 2 * (z' α * z α)) :=
          Finset.sum_congr rfl fun α _ => by ring
        rw [h4, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hz', hz]; ring
      have h5 : (∑ α, 2 * z' α * z α) * B = 2 * B * ∑ α, z' α * z α := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => by ring
      rw [h5, h3, hB_def]; linarith
    rw [hcomb]
    have hsnn : 0 ≤ ∑ α, (z' α - z α) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hqnn : 0 ≤ (HubbardPlane.sq2 u' + HubbardPlane.sq2 u) / 2 := by
      have : 0 ≤ HubbardPlane.sq2 u' := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have : 0 ≤ HubbardPlane.sq2 u := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hstep1 := mul_le_mul_of_nonneg_right hB hsnn
    have hstep2 := mul_le_mul_of_nonneg_left hd hqnn
    linarith
  unfold HubbardPlane.torQ
  generalize (Pi.single a (s : ZMod L) : HubbardPlane.T2 L) = S at hst ⊢
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∑ x, ∑ α, HubbardPlane.formXY δ (HubbardPlane.chiP (χ x)) (HubbardPlane.chiP (χ (x + S)))
        ((z α (x + S) : ℂ) • F (x + S) - (z α x : ℂ) • F x) ≤
      ∑ x, HubbardPlane.formXY δ (HubbardPlane.chiP (χ x)) (HubbardPlane.chiP (χ (x + S))) (F (x + S) - F x) +
        (s : ℝ) ^ 2 * k * ∑ x, HubbardPlane.sq2 (F x) := by
    have h3 : ∑ x, HubbardPlane.sq2 (F (x + S)) = ∑ x, HubbardPlane.sq2 (F x) :=
      Equiv.sum_comp (Equiv.addRight S) (fun x => HubbardPlane.sq2 (F x))
    have h4 : (s : ℝ) ^ 2 * k * ∑ x, HubbardPlane.sq2 (F x) =
        ∑ x, (s : ℝ) ^ 2 * k / 2 * (HubbardPlane.sq2 (F (x + S)) + HubbardPlane.sq2 (F x)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, h3]; ring
    rw [h4, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ =>
      hxy_ims _ _ (hχ x) (hχ (x + S)) (fun α => z α (x + S)) (fun α => z α x)
        (hz (x + S)) (hz x) (hst x) (F (x + S)) (F x)
  have hsq_eq : ∑ x, HubbardTexture.sq2 (F x) = ∑ x, HubbardPlane.sq2 (F x) := rfl
  rw [hsq_eq]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  rw [mul_add]; congr 1
  rw [← mul_assoc, ← mul_assoc, one_div_mul_cancel (pow_ne_zero 2 hs0.ne'), one_mul]

/-- Lifting a `windowBox` around `center` into `ℤ^d` is injective when `side < L / 2`,
and its elements lie in `[-M, M]^d` where `M = ⌊side / 2⌋₊ + 1`. -/
private lemma liftTorusBox_props (d : Dim) {L : ℕ} [NeZero L] {ε side : ℝ}
    (hε : 0 < ε) (hside0 : 0 < side) (hsideL : side < (L : ℝ) / 2)
    (center : Site d.toNat L) (Ω : Finset (Site d.toNat L)) :
    let Qi := windowBox d L (1 / ε) (side * ε) center
    let Ωz := liftTorusBox d L center (Ω ∩ Qi)
    let M : ℕ := ⌊side / 2⌋₊ + 1
    (∀ v ∈ Ωz, ∀ j : Fin d.toNat, -(M : ℤ) ≤ v j ∧ v j < (M : ℤ)) ∧
    (∀ y ∈ Ω ∩ Qi, (fun j => torusCoord (y j - center j)) ∈ Ωz) ∧
    (∀ v ∈ Ωz, (fun j => center j + (v j : ZMod L)) ∈ Ω ∩ Qi) ∧
    (∀ v ∈ Ωz, ∀ j : Fin d.toNat, torusCoord ((center j + (v j : ZMod L)) - center j) = v j) ∧
    (∀ v₁ ∈ Ωz, ∀ v₂ ∈ Ωz,
      (fun j => center j + (v₁ j : ZMod L)) = (fun j => center j + (v₂ j : ZMod L)) → v₁ = v₂) ∧
    (Ωz.card = (Ω ∩ Qi).card) := by
  intro Qi Ωz M
  have hside_simp : side * ε * (1 / ε) / 2 = side / 2 := by field_simp
  have hM_gt : side / 2 < (M : ℝ) := by dsimp only [M]; push_cast; exact Nat.lt_floor_add_one (side / 2)
  have h2ML : 2 * (M : ℤ) ≤ (L : ℤ) + 1 := by
    have h1 : (⌊side / 2⌋₊ : ℝ) ≤ side / 2 := Nat.floor_le (by positivity)
    have h2 : 2 * (⌊side / 2⌋₊ : ℝ) < (L : ℝ) / 2 := by linarith
    have h3 : 2 * ⌊side / 2⌋₊ < L := by
      have : (2 * ⌊side / 2⌋₊ : ℝ) < (L : ℝ) := by linarith
      exact_mod_cast this
    dsimp only [M]; omega
  have hbound : ∀ v ∈ Ωz, ∀ j : Fin d.toNat, -(M : ℤ) ≤ v j ∧ v j < (M : ℤ) ∧
      2 * |v j| < (L : ℤ) := by
    intro v hv j
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hyQ : y ∈ Qi := (Finset.mem_inter.mp hy).2
    have hle : |(torusCoord (y j - center j) : ℝ)| ≤ side / 2 := by
      have h := (Finset.mem_filter.mp hyQ).2 j
      rwa [hside_simp] at h
    have hltM : |(torusCoord (y j - center j) : ℝ)| < (M : ℝ) := lt_of_le_of_lt hle hM_gt
    have hltL : 2 * |(torusCoord (y j - center j) : ℝ)| < (L : ℝ) := by linarith
    have habsM : |torusCoord (y j - center j)| < (M : ℤ) := by exact_mod_cast hltM
    have habsL : 2 * |torusCoord (y j - center j)| < (L : ℤ) := by exact_mod_cast hltL
    rw [abs_lt] at habsM
    exact ⟨habsM.1.le, habsM.2, habsL⟩
  have hback : ∀ v ∈ Ωz, (fun j => center j + (v j : ZMod L)) ∈ Ω ∩ Qi := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have heq : (fun j => center j + ((torusCoord (y j - center j) : ℤ) : ZMod L)) = y := by
      funext j; rw [torusCoord_eq_cast, add_sub_cancel]
    rwa [heq]
  have htc : ∀ v ∈ Ωz, ∀ j : Fin d.toNat,
      torusCoord ((center j + (v j : ZMod L)) - center j) = v j := by
    intro v hv j
    rw [add_sub_cancel_left]
    have hL := (hbound v hv j).2.2
    have h1 : -(L : ℤ) < 2 * v j := by
      have := neg_abs_le (v j); linarith
    have h2 : 2 * v j ≤ (L : ℤ) := by
      have := le_abs_self (v j); linarith
    exact torusCoord_val_int (v j) h1 h2
  have hinj : ∀ v₁ ∈ Ωz, ∀ v₂ ∈ Ωz,
      (fun j => center j + (v₁ j : ZMod L)) = (fun j => center j + (v₂ j : ZMod L)) → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ heq
    funext j
    rw [← htc v₁ hv₁ j, ← htc v₂ hv₂ j]
    exact congrArg (fun x : Site d.toNat L => torusCoord (x j - center j)) heq
  have hcard : Ωz.card = (Ω ∩ Qi).card := by
    unfold Ωz liftTorusBox
    refine Finset.card_image_of_injOn ?_
    intro y₁ hy₁ y₂ hy₂ heq
    funext j
    have hj := congrFun heq j
    have h1 := congrArg (fun z : ℤ => (z : ZMod L)) hj
    rw [torusCoord_eq_cast, torusCoord_eq_cast] at h1
    exact sub_left_inj.mp h1
  exact ⟨fun v hv j => ⟨(hbound v hv j).1, (hbound v hv j).2.1⟩,
    fun y hy => Finset.mem_image.mpr ⟨y, hy, rfl⟩, hback, htc, hinj, hcard⟩

open Classical in
/-- Centered `latQbar ≤ torQbar` in 2D via shifting `[-M, M)^2` to `[0, 2M)^2`. -/
private lemma latQbar_le_torQbar_d2 {L : ℕ} [NeZero L] {δ ε side : ℝ}
    (hε : 0 < ε) (hside0 : 0 < side) (hsideL : side < (L : ℝ) / 2)
    (n₀ s₀ : ℕ) (center : HubbardPlane.T2 L) (Ω : Finset (HubbardPlane.T2 L))
    (hML : 2 * (⌊side / 2⌋₊ + 1) + 2 ^ n₀ * s₀ ≤ L)
    (χ_tor : HubbardPlane.T2 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ_tor x) (χ_tor x) = 1)
    (G_tor : HubbardPlane.T2 L → Fin 2 → ℂ)
    (hG_supp : ∀ x, G_tor x ≠ 0 → x ∈ Ω ∩ windowBox .d2 L (1 / ε) (side * ε) center) :
    let Qi := windowBox .d2 L (1 / ε) (side * ε) center
    let Ωz := liftTorusBox .d2 L center (Ω ∩ Qi)
    let χ_z : HubbardPlane.Z2 → Fin 2 → ℂ := fun v => χ_tor (fun j => center j + (v j : ZMod L))
    let G_z : HubbardPlane.Z2 → Fin 2 → ℂ :=
      fun v => if v ∈ Ωz then G_tor (fun j => center j + (v j : ZMod L)) else 0
    HubbardPlane.latQbar δ n₀ s₀ (fun v => HubbardPlane.chiP (χ_z v)) G_z ≤
      HubbardPlane.torQbar δ n₀ s₀ χ_tor G_tor := by
  intro Qi Ωz χ_z G_z
  set M : ℕ := ⌊side / 2⌋₊ + 1
  obtain ⟨hbd, hmem, hback, htc, hinj, _⟩ := liftTorusBox_props .d2 hε hside0 hsideL center Ω
  let c' : HubbardPlane.T2 L := fun j => center j - (M : ZMod L)
  let m : Fin 2 → ℕ := fun _ => 2 * M
  let sh : HubbardPlane.Z2 := fun _ => (M : ℤ)
  have htorCh : ∀ v : HubbardPlane.Z2,
      HubbardPlane.torCh c' v = fun j => center j + (((v j - (M : ℤ)) : ℤ) : ZMod L) := by
    intro v; funext j; simp only [HubbardPlane.torCh, c', Int.cast_sub, Int.cast_natCast]; ring
  have hG_box : ∀ x, G_tor x ≠ 0 → ∃ w ∈ HubbardPlane.boxZ m, x = HubbardPlane.torCh c' w := by
    intro x hx
    have hxΩ := hG_supp x hx
    let v : HubbardPlane.Z2 := fun j => torusCoord (x j - center j)
    have hv : v ∈ Ωz := hmem x hxΩ
    refine ⟨v + sh, Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr ?_, ?_⟩
    · have := hbd v hv j
      dsimp only [sh, m, Pi.add_apply]; omega
    · funext j
      rw [htorCh]
      simp only [sh, Pi.add_apply, add_sub_cancel_right, v, torusCoord_eq_cast, add_sub_cancel]
  refine Finset.sum_le_sum fun a _ => HubbardPlane.scaleAvg_mono n₀ s₀ fun s _ hs => ?_
  have hshift_eq : HubbardPlane.latQ δ (fun v => HubbardPlane.chiP (χ_z v)) G_z a s =
      HubbardPlane.latQ δ (fun w => HubbardPlane.chiP (χ_tor (HubbardPlane.torCh c' w)))
        (fun w => if w ∈ HubbardPlane.boxZ m then G_tor (HubbardPlane.torCh c' w) else 0) a s := by
    unfold HubbardPlane.latQ
    congr 1
    symm
    rw [← (Equiv.addRight sh).tsum_eq]
    refine tsum_congr fun v => ?_
    have hP1 : χ_tor (HubbardPlane.torCh c' (v + sh)) = χ_z v := by
      rw [htorCh]; simp [χ_z, sh]
    have hP2 : χ_tor (HubbardPlane.torCh c' (v + sh + HubbardPlane.stepZ s a)) =
        χ_z (v + HubbardPlane.stepZ s a) := by
      rw [htorCh]; simp only [χ_z, sh, Pi.add_apply]
      congr 1; funext j; congr 1; ring
    have hG_eq : ∀ u : HubbardPlane.Z2,
        (if u + sh ∈ HubbardPlane.boxZ m then G_tor (HubbardPlane.torCh c' (u + sh)) else 0) = G_z u := by
      intro u
      have ht : HubbardPlane.torCh c' (u + sh) = fun j => center j + (u j : ZMod L) := by
        rw [htorCh]; simp [sh]
      rw [ht]
      by_cases hu : u ∈ Ωz
      · have hub : u + sh ∈ HubbardPlane.boxZ m :=
          Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr (by
            have := hbd u hu j; dsimp only [sh, m, Pi.add_apply]; omega)
        simp [G_z, hu, hub]
      · rw [show G_z u = 0 from ite_eq_right hu]
        by_cases hub : u + sh ∈ HubbardPlane.boxZ m
        · rw [ite_eq_left hub]
          by_contra hne
          have hx := hG_supp _ hne
          have hmem' := hmem _ hx
          have heq : (fun j => torusCoord ((center j + (u j : ZMod L)) - center j)) = u := by
            funext j
            rw [add_sub_cancel_left]
            have h1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hub j)
            dsimp only [sh, m, Pi.add_apply] at h1
            have h2M_le : 2 * M ≤ L := by omega
            exact torusCoord_val_int (u j) (by omega) (by omega)
          exact hu (heq ▸ hmem')
        · exact ite_eq_right hub
    have hstep_comm : v + HubbardPlane.stepZ s a + sh = v + sh + HubbardPlane.stepZ s a := by abel
    have hG1 := hG_eq v
    have hG2 : (if v + sh + HubbardPlane.stepZ s a ∈ HubbardPlane.boxZ m then
        G_tor (HubbardPlane.torCh c' (v + sh + HubbardPlane.stepZ s a)) else 0) =
        G_z (v + HubbardPlane.stepZ s a) := by
      rw [← hstep_comm]; exact hG_eq (v + HubbardPlane.stepZ s a)
    dsimp only [Equiv.coe_addRight]
    rw [hP1, hP2]
    congr 1
    exact congrArg₂ Sub.sub (by convert hG2) (by convert hG1)
  rw [hshift_eq]
  exact HubbardPlane.latQ_le_torQ δ c' m (2 * M) (fun _ => le_rfl) χ_tor G_tor hχ hG_box a s
    (by omega)

open Classical in
/-- Centered `latQbar ≤ torQbar` in 3D via shifting `[-M, M)^3` to `[0, 2M)^3`. -/
private lemma latQbar_le_torQbar_d3 {L : ℕ} [NeZero L] {ε side : ℝ}
    (hε : 0 < ε) (hside0 : 0 < side) (hsideL : side < (L : ℝ) / 2)
    (n₀ s₀ : ℕ) (center : HubbardTexture.T3 L) (Ω : Finset (HubbardTexture.T3 L))
    (hML : 2 * (⌊side / 2⌋₊ + 1) + 2 ^ n₀ * s₀ ≤ L)
    (χ_tor : HubbardTexture.T3 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ_tor x) (χ_tor x) = 1)
    (G_tor : HubbardTexture.T3 L → Fin 2 → ℂ)
    (hG_supp : ∀ x, G_tor x ≠ 0 → x ∈ Ω ∩ windowBox .d3 L (1 / ε) (side * ε) center) :
    let Qi := windowBox .d3 L (1 / ε) (side * ε) center
    let Ωz := liftTorusBox .d3 L center (Ω ∩ Qi)
    let χ_z : HubbardTexture.Z3 → Fin 2 → ℂ := fun v => χ_tor (fun j => center j + (v j : ZMod L))
    let Psite : HubbardTexture.Z3 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun v => if v ∈ Ωz then rankOneProj (χ_z v) else 0
    let G_z : HubbardTexture.Z3 → Fin 2 → ℂ :=
      fun v => if v ∈ Ωz then G_tor (fun j => center j + (v j : ZMod L)) else 0
    HubbardTexture.latQbar n₀ s₀ Psite G_z ≤
      HubbardTexture.torQbar n₀ s₀ χ_tor G_tor := by
  intro Qi Ωz χ_z Psite G_z
  set M : ℕ := ⌊side / 2⌋₊ + 1
  obtain ⟨hbd, hmem, hback, htc, hinj, _⟩ := liftTorusBox_props .d3 hε hside0 hsideL center Ω
  let c' : HubbardTexture.T3 L := fun j => center j - (M : ZMod L)
  let m : Fin 3 → ℕ := fun _ => 2 * M
  let sh : HubbardTexture.Z3 := fun _ => (M : ℤ)
  have htorCh : ∀ v : HubbardTexture.Z3,
      HubbardTexture.torCh c' v = fun j => center j + (((v j - (M : ℤ)) : ℤ) : ZMod L) := by
    intro v; funext j; simp only [HubbardTexture.torCh, c', Int.cast_sub, Int.cast_natCast]; ring
  have hG_box : ∀ x, G_tor x ≠ 0 → ∃ w ∈ HubbardTexture.boxZ m, x = HubbardTexture.torCh c' w := by
    intro x hx
    have hxΩ := hG_supp x hx
    let v : HubbardTexture.Z3 := fun j => torusCoord (x j - center j)
    have hv : v ∈ Ωz := hmem x hxΩ
    refine ⟨v + sh, Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr ?_, ?_⟩
    · have := hbd v hv j; dsimp only [sh, m, Pi.add_apply]; omega
    · funext j; rw [htorCh]
      simp only [sh, Pi.add_apply, add_sub_cancel_right, v, torusCoord_eq_cast, add_sub_cancel]
  let Psh : HubbardTexture.Z3 → Matrix (Fin 2) (Fin 2) ℂ := fun w => Psite (w - sh)
  have hP_le : ∀ w u, HubbardTexture.formP (Psh w) u ≤
      HubbardTexture.formA (χ_tor (HubbardTexture.torCh c' w)) u := by
    intro w u
    dsimp only [Psh, Psite]
    by_cases hw : w - sh ∈ Ωz
    · rw [ite_eq_left hw]
      have hχeq : χ_z (w - sh) = χ_tor (HubbardTexture.torCh c' w) := by
        rw [htorCh]; simp [χ_z, sh]
      rw [hχeq]
      unfold HubbardTexture.formP HubbardTexture.formA
      have hmul : rankOneProj (χ_tor (HubbardTexture.torCh c' w)) *ᵥ u =
          fun i => ip (χ_tor (HubbardTexture.torCh c' w)) u * χ_tor (HubbardTexture.torCh c' w) i := by
        funext i
        simp only [rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply, ip, Fin.sum_univ_two,
          Pi.star_apply]
        ring
      have hsq1 : HubbardTexture.sq2 (χ_tor (HubbardTexture.torCh c' w)) = 1 := by
        have h := hχ (HubbardTexture.torCh c' w)
        have e : ip (χ_tor (HubbardTexture.torCh c' w)) (χ_tor (HubbardTexture.torCh c' w)) =
            ((HubbardTexture.sq2 (χ_tor (HubbardTexture.torCh c' w)) : ℝ) : ℂ) := by
          simp only [ip, HubbardTexture.sq2, dotProduct, Fin.sum_univ_two, Pi.star_apply,
            RCLike.star_def, Complex.conj_mul']; push_cast; ring
        rw [e] at h; exact_mod_cast h
      rw [hmul]
      have hsq2 : HubbardTexture.sq2 (fun i => ip (χ_tor (HubbardTexture.torCh c' w)) u *
          χ_tor (HubbardTexture.torCh c' w) i) =
          ‖ip (χ_tor (HubbardTexture.torCh c' w)) u‖ ^ 2 := by
        simp only [HubbardTexture.sq2, norm_mul, mul_pow, ← Finset.mul_sum]
        rw [show ∑ i : Fin 2, ‖χ_tor (HubbardTexture.torCh c' w) i‖ ^ 2 = 1 from hsq1, mul_one]
      rw [hsq2]
    · rw [ite_eq_right hw]
      unfold HubbardTexture.formP HubbardTexture.formA
      have : HubbardTexture.sq2 ((0 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) = 0 := by
        simp [HubbardTexture.sq2]
      rw [this, mul_zero, add_zero]
      have hθ : (0 : ℝ) ≤ HubbardTexture.theta0 := by norm_num [HubbardTexture.theta0]
      linarith [mul_nonneg hθ (sq_nonneg ‖ip (χ_tor (HubbardTexture.torCh c' w)) u‖)]
  refine Finset.sum_le_sum fun a _ => HubbardTexture.scaleAvg_mono n₀ s₀ fun s _ hs => ?_
  have hshift_eq : HubbardTexture.latQ Psite G_z a s =
      HubbardTexture.latQ Psh
        (fun w => if w ∈ HubbardTexture.boxZ m then G_tor (HubbardTexture.torCh c' w) else 0) a s := by
    unfold HubbardTexture.latQ
    congr 1
    symm
    rw [← (Equiv.addRight sh).tsum_eq]
    refine tsum_congr fun v => ?_
    have hP1 : Psh (v + sh) = Psite v := by simp [Psh]
    have hP2 : Psh (v + sh + HubbardTexture.stepZ s a) = Psite (v + HubbardTexture.stepZ s a) := by
      dsimp only [Psh]; congr 1; abel
    have hG_eq : ∀ u : HubbardTexture.Z3,
        (if u + sh ∈ HubbardTexture.boxZ m then G_tor (HubbardTexture.torCh c' (u + sh)) else 0) = G_z u := by
      intro u
      have ht : HubbardTexture.torCh c' (u + sh) = fun j => center j + (u j : ZMod L) := by
        rw [htorCh]; simp [sh]
      rw [ht]
      by_cases hu : u ∈ Ωz
      · have hub : u + sh ∈ HubbardTexture.boxZ m :=
          Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr (by
            have := hbd u hu j; dsimp only [sh, m, Pi.add_apply]; omega)
        simp [G_z, hu, hub]
      · rw [show G_z u = 0 from ite_eq_right hu]
        by_cases hub : u + sh ∈ HubbardTexture.boxZ m
        · rw [ite_eq_left hub]
          by_contra hne
          have hx := hG_supp _ hne
          have hmem' := hmem _ hx
          have heq : (fun j => torusCoord ((center j + (u j : ZMod L)) - center j)) = u := by
            funext j
            rw [add_sub_cancel_left]
            have h1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hub j)
            dsimp only [sh, m, Pi.add_apply] at h1
            have h2M_le : 2 * M ≤ L := by omega
            exact torusCoord_val_int (u j) (by omega) (by omega)
          exact hu (heq ▸ hmem')
        · exact ite_eq_right hub
    have hstep_comm : v + HubbardTexture.stepZ s a + sh = v + sh + HubbardTexture.stepZ s a := by abel
    have hG1 := hG_eq v
    have hG2 : (if v + sh + HubbardTexture.stepZ s a ∈ HubbardTexture.boxZ m then
        G_tor (HubbardTexture.torCh c' (v + sh + HubbardTexture.stepZ s a)) else 0) =
        G_z (v + HubbardTexture.stepZ s a) := by
      rw [← hstep_comm]; exact hG_eq (v + HubbardTexture.stepZ s a)
    dsimp only [Equiv.coe_addRight]
    rw [hP1, hP2]
    have hd : (if v + sh + HubbardTexture.stepZ s a ∈ HubbardTexture.boxZ m then
        G_tor (HubbardTexture.torCh c' (v + sh + HubbardTexture.stepZ s a)) else 0) -
        (if v + sh ∈ HubbardTexture.boxZ m then G_tor (HubbardTexture.torCh c' (v + sh)) else 0) =
        G_z (v + HubbardTexture.stepZ s a) - G_z v :=
      congrArg₂ Sub.sub (by convert hG2) (by convert hG1)
    congr 1 <;> [exact congrArg (HubbardTexture.formP (Psite v)) hd;
      exact congrArg (HubbardTexture.formP (Psite (v + HubbardTexture.stepZ s a))) hd]
  rw [hshift_eq]
  exact HubbardTexture.latQ_le_torQ c' m (2 * M) (fun _ => le_rfl) χ_tor G_tor Psh hP_le hG_box a s
    (by omega)

/-- Construction of the raw and normalized one-particle density matrices `Γ_raw` and `Γ`
for a label amplitude `F` on a window `Qi` around `center`. -/
private def windowGammaRaw (d : Dim) {L : ℕ} [NeZero L]
    (sg : Site d.toNat L → Site d.toNat L → ℝ) (F : Finset (Site d.toNat L) → ℂ)
    (χ_tor : Site d.toNat L → Fin 2 → ℂ)
    (center : Site d.toNat L) (η_i : Site d.toNat L → ℝ)
    (Ωz : Finset (Fin d.toNat → ℤ)) : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ :=
  Matrix.of fun p q =>
    let xp : Site d.toNat L := fun j => center j + (p.1.1 j : ZMod L)
    let xq : Site d.toNat L := fun j => center j + (q.1.1 j : ZMod L)
    ∑ Y : Finset (Site d.toNat L),
      (((η_i xp : ℂ) * amp sg F Y xp * χ_tor xp p.2) *
        star ((η_i xq : ℂ) * amp sg F Y xq * χ_tor xq q.2))

private def windowGamma (d : Dim) {L : ℕ} [NeZero L]
    (sg : Site d.toNat L → Site d.toNat L → ℝ) (F : Finset (Site d.toNat L) → ℂ)
    (χ_tor : Site d.toNat L → Fin 2 → ℂ)
    (center : Site d.toNat L) (η_i : Site d.toNat L → ℝ)
    (Ωz : Finset (Fin d.toNat → ℤ)) : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ :=
  let S : ℝ := ∑ X : Finset (Site d.toNat L), ‖F X‖ ^ 2
  if S = 0 then 0 else ((S⁻¹ : ℝ) : ℂ) • windowGammaRaw d sg F χ_tor center η_i Ωz

private lemma windowGamma_props (d : Dim) {L : ℕ} [NeZero L] {ε side : ℝ}
    (hε : 0 < ε) (hside0 : 0 < side) (hsideL : side < (L : ℝ) / 2)
    (sg : Site d.toNat L → Site d.toNat L → ℝ) (hsg : IsSignRule sg)
    (F : Finset (Site d.toNat L) → ℂ)
    (χ_tor : Site d.toNat L → Fin 2 → ℂ) (hχ : ∀ x, ∑ a : Fin 2, ‖χ_tor x a‖ ^ 2 = 1)
    (Ω : Finset (Site d.toNat L)) (center : Site d.toNat L) (η_i : Site d.toNat L → ℝ)
    (hη01 : ∀ x, 0 ≤ η_i x ∧ η_i x ≤ 1)
    (hηsupp : ∀ x, η_i x ≠ 0 → x ∈ windowBox d L (1 / ε) (side * ε) center) :
    let Qi := windowBox d L (1 / ε) (side * ε) center
    let Ωz := liftTorusBox d L center (Ω ∩ Qi)
    let χ_z : (Fin d.toNat → ℤ) → Fin 2 → ℂ := fun v => χ_tor (fun j => center j + (v j : ZMod L))
    let S : ℝ := ∑ X : Finset (Site d.toNat L), ‖F X‖ ^ 2
    let Γ_raw := windowGammaRaw d sg F χ_tor center η_i Ωz
    let Γ := windowGamma d sg F χ_tor center η_i Ωz
    IsAdmissibleGamma Ωz χ_z Γ ∧
    ((S : ℂ) • Γ = Γ_raw) ∧
    (Γ_raw.trace.re = ∑ Y : Finset (Site d.toNat L), ∑ x ∈ Ω, η_i x ^ 2 * ‖amp sg F Y x‖ ^ 2) ∧
    (S * Γ.trace.re = ∑ Y : Finset (Site d.toNat L), ∑ x ∈ Ω, η_i x ^ 2 * ‖amp sg F Y x‖ ^ 2) := by
  intro Qi Ωz χ_z S Γ_raw Γ
  obtain ⟨hbd, hmem, hback, htc, hinj, _⟩ := liftTorusBox_props d hε hside0 hsideL center Ω
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hF_of_S0 : S = 0 → ∀ X, F X = 0 := by
    intro h0 X
    have := (Finset.sum_eq_zero_iff_of_nonneg fun X _ => sq_nonneg ‖F X‖).mp h0 X (Finset.mem_univ X)
    simpa using this
  have hamp_of_S0 : S = 0 → ∀ Y x, amp sg F Y x = 0 := by
    intro h0 Y x; unfold amp; split_ifs
    · rfl
    · rw [hF_of_S0 h0, smul_zero]
  have hS_smul : (S : ℂ) • Γ = Γ_raw := by
    unfold Γ windowGamma
    by_cases h0 : S = 0
    · rw [ite_eq_left h0, smul_zero]
      ext ⟨x, a⟩ ⟨y, b⟩
      simp [Γ_raw, windowGammaRaw, hamp_of_S0 h0]
    · rw [ite_eq_right h0, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0,
        Complex.ofReal_one, one_smul]
  -- Trace of Γ_raw
  have htr_raw : Γ_raw.trace.re =
      ∑ Y : Finset (Site d.toNat L), ∑ x ∈ Ω, η_i x ^ 2 * ‖amp sg F Y x‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Γ_raw, windowGammaRaw, Matrix.of_apply,
      Fintype.sum_prod_type, Complex.re_sum]
    have hpt : ∀ x : ↥Ωz,
        (∑ a : Fin 2, ∑ Y : Finset (Site d.toNat L),
          (((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
              amp sg F Y (fun j => center j + (x.1 j : ZMod L)) *
              χ_tor (fun j => center j + (x.1 j : ZMod L)) a) *
            star ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
              amp sg F Y (fun j => center j + (x.1 j : ZMod L)) *
              χ_tor (fun j => center j + (x.1 j : ZMod L)) a)).re) =
        ∑ Y : Finset (Site d.toNat L),
          η_i (fun j => center j + (x.1 j : ZMod L)) ^ 2 *
            ‖amp sg F Y (fun j => center j + (x.1 j : ZMod L))‖ ^ 2 := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Y _ => ?_
      have hterm : ∀ a : Fin 2,
          (((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
              amp sg F Y (fun j => center j + (x.1 j : ZMod L)) *
              χ_tor (fun j => center j + (x.1 j : ZMod L)) a) *
            star ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
              amp sg F Y (fun j => center j + (x.1 j : ZMod L)) *
              χ_tor (fun j => center j + (x.1 j : ZMod L)) a)).re =
          η_i (fun j => center j + (x.1 j : ZMod L)) ^ 2 *
            ‖amp sg F Y (fun j => center j + (x.1 j : ZMod L))‖ ^ 2 *
            ‖χ_tor (fun j => center j + (x.1 j : ZMod L)) a‖ ^ 2 := by
        intro a
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
          norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hterm, ← Finset.mul_sum, hχ, mul_one]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [Finset.sum_coe_sort Ωz (fun v => η_i (fun j => center j + (v j : ZMod L)) ^ 2 *
        ‖amp sg F Y (fun j => center j + (v j : ZMod L))‖ ^ 2)]
    rw [← Finset.sum_image (f := fun x => η_i x ^ 2 * ‖amp sg F Y x‖ ^ 2)
      (g := fun v => fun j => center j + (v j : ZMod L))
      (fun v₁ hv₁ v₂ hv₂ h => hinj v₁ hv₁ v₂ hv₂ h)]
    refine Finset.sum_subset (fun x hx => ?_) (fun x hx hnx => ?_)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_inter.mp (hback v hv)).1
    · by_contra hne
      have hηne : η_i x ≠ 0 := fun h0 => hne (by simp [h0])
      have hxQ := hηsupp x hηne
      have hv := hmem x (Finset.mem_inter.mpr ⟨hx, hxQ⟩)
      apply hnx
      refine Finset.mem_image.mpr ⟨fun j => torusCoord (x j - center j), hv, ?_⟩
      funext j; rw [torusCoord_eq_cast, add_sub_cancel]
  have htr_S : S * Γ.trace.re =
      ∑ Y : Finset (Site d.toNat L), ∑ x ∈ Ω, η_i x ^ 2 * ‖amp sg F Y x‖ ^ 2 := by
    have h1 := congrArg (fun M : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ => M.trace.re) hS_smul
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h1
    exact h1.trans htr_raw
  -- Admissibility: 0 ≤ Γ ≤ projMat Ωz χ_z
  have hΓ_adm : IsAdmissibleGamma Ωz χ_z Γ := by
    have hP_psd : (projMat Ωz χ_z).PosSemidef := by
      have hPh : (projMat Ωz χ_z)ᴴ = projMat Ωz χ_z := by
        ext ⟨x, a⟩ ⟨y, b⟩
        simp only [Matrix.conjTranspose_apply, projMat, Matrix.of_apply]
        by_cases hxy : x = y
        · subst hxy; simp [rankOneProj, mul_comm]
        · simp [hxy, Ne.symm hxy]
      have hPp : projMat Ωz χ_z * projMat Ωz χ_z = projMat Ωz χ_z := by
        ext ⟨x, a⟩ ⟨y, b⟩
        simp only [Matrix.mul_apply, projMat, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x]
        · by_cases hxy : x = y
          · subst hxy
            simp only [↓reduceIte, rankOneProj, Matrix.of_apply]
            have hn : ∑ k : Fin 2, star (χ_z x.1 k) * χ_z x.1 k = 1 :=
              unit_ip_of_sum_norm_sq (hχ _)
            calc ∑ k : Fin 2, χ_z x.1 a * star (χ_z x.1 k) * (χ_z x.1 k * star (χ_z x.1 b))
                = χ_z x.1 a * (∑ k : Fin 2, star (χ_z x.1 k) * χ_z x.1 k) * star (χ_z x.1 b) := by
                  rw [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun _ _ => by ring
              _ = χ_z x.1 a * star (χ_z x.1 b) := by rw [hn, mul_one]
          · simp [hxy]
        · intro z _ hzx; simp [hzx.symm]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [← hPp]; nth_rw 1 [← hPh]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    by_cases h0 : S = 0
    · unfold Γ windowGamma; rw [ite_eq_left h0]
      exact ⟨Matrix.PosSemidef.zero, by simpa using hP_psd⟩
    · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm h0)
      have hΓraw_herm : Γ_rawᴴ = Γ_raw := by
        ext ⟨x, a⟩ ⟨y, b⟩
        simp only [Matrix.conjTranspose_apply, Γ_raw, windowGammaRaw, Matrix.of_apply,
          star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun Y _ => by ring
      have hquad_raw : ∀ w : ↥Ωz × Fin 2 → ℂ,
          star w ⬝ᵥ Γ_raw *ᵥ w =
          ((∑ Y : Finset (Site d.toNat L),
            ‖∑ x : ↥Ωz,
              (((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                ip (fun a => w (x, a)) (χ_z x.1)) *
                amp sg F Y (fun j => center j + (x.1 j : ZMod L)))‖ ^ 2 : ℝ) : ℂ) := by
        intro w
        simp only [dotProduct, Matrix.mulVec, Γ_raw, windowGammaRaw, Matrix.of_apply, Pi.star_apply,
          Fintype.sum_prod_type]
        have hswap : (∑ x : ↥Ωz, ∑ a : Fin 2, star (w (x, a)) *
            ∑ y : ↥Ωz, ∑ b : Fin 2, (∑ Y : Finset (Site d.toNat L),
              ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                  amp sg F Y (fun j => center j + (x.1 j : ZMod L)) * χ_z x.1 a) *
                star ((η_i (fun j => center j + (y.1 j : ZMod L)) : ℂ) *
                  amp sg F Y (fun j => center j + (y.1 j : ZMod L)) * χ_z y.1 b)) * w (y, b)) =
          ∑ Y : Finset (Site d.toNat L),
            (∑ x : ↥Ωz, ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                ip (fun a => w (x, a)) (χ_z x.1)) *
                amp sg F Y (fun j => center j + (x.1 j : ZMod L))) *
            star (∑ y : ↥Ωz, ((η_i (fun j => center j + (y.1 j : ZMod L)) : ℂ) *
                ip (fun b => w (y, b)) (χ_z y.1)) *
                amp sg F Y (fun j => center j + (y.1 j : ZMod L))) := by
          have hexp : ∀ Y : Finset (Site d.toNat L),
              (∑ x : ↥Ωz, ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                  ip (fun a => w (x, a)) (χ_z x.1)) *
                  amp sg F Y (fun j => center j + (x.1 j : ZMod L))) *
              star (∑ y : ↥Ωz, ((η_i (fun j => center j + (y.1 j : ZMod L)) : ℂ) *
                  ip (fun b => w (y, b)) (χ_z y.1)) *
                  amp sg F Y (fun j => center j + (y.1 j : ZMod L))) =
              ∑ x : ↥Ωz, ∑ a : Fin 2, ∑ y : ↥Ωz, ∑ b : Fin 2,
                star (w (x, a)) * (((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                    amp sg F Y (fun j => center j + (x.1 j : ZMod L)) * χ_z x.1 a) *
                  star ((η_i (fun j => center j + (y.1 j : ZMod L)) : ℂ) *
                    amp sg F Y (fun j => center j + (y.1 j : ZMod L)) * χ_z y.1 b)) * w (y, b) := by
            intro Y
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            have h1 : ∀ a : Fin 2, ∑ y : ↥Ωz, ∑ b : Fin 2,
                star (w (x, a)) * (((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                    amp sg F Y (fun j => center j + (x.1 j : ZMod L)) * χ_z x.1 a) *
                  star ((η_i (fun j => center j + (y.1 j : ZMod L)) : ℂ) *
                    amp sg F Y (fun j => center j + (y.1 j : ZMod L)) * χ_z y.1 b)) * w (y, b) =
                (star (w (x, a)) * ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                    amp sg F Y (fun j => center j + (x.1 j : ZMod L)) * χ_z x.1 a)) *
                ∑ y : ↥Ωz, ∑ b : Fin 2,
                  star ((η_i (fun j => center j + (y.1 j : ZMod L)) : ℂ) *
                    amp sg F Y (fun j => center j + (y.1 j : ZMod L)) * χ_z y.1 b) * w (y, b) := by
              intro a; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
            simp_rw [h1, ← Finset.sum_mul, Finset.mul_sum]
            have hL : ∑ a : Fin 2, star (w (x, a)) *
                ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                  amp sg F Y (fun j => center j + (x.1 j : ZMod L)) * χ_z x.1 a) =
                ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                  ip (fun a => w (x, a)) (χ_z x.1)) *
                  amp sg F Y (fun j => center j + (x.1 j : ZMod L)) := by
              simp only [ip, dotProduct, Pi.star_apply, Fin.sum_univ_two]; ring
            rw [hL]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            simp only [ip, dotProduct, Pi.star_apply, Fin.sum_univ_two, star_mul', star_add, star_star]
            ring
          simp_rw [hexp]
          calc _ = ∑ x : ↥Ωz, ∑ a : Fin 2, ∑ y : ↥Ωz, ∑ b : Fin 2, ∑ Y : Finset (Site d.toNat L),
                  star (w (x, a)) * (((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                      amp sg F Y (fun j => center j + (x.1 j : ZMod L)) * χ_z x.1 a) *
                    star ((η_i (fun j => center j + (y.1 j : ZMod L)) : ℂ) *
                      amp sg F Y (fun j => center j + (y.1 j : ZMod L)) * χ_z y.1 b)) * w (y, b) := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun Y _ => by ring
            _ = ∑ x : ↥Ωz, ∑ a : Fin 2, ∑ y : ↥Ωz, ∑ Y : Finset (Site d.toNat L), ∑ b : Fin 2, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ x : ↥Ωz, ∑ a : Fin 2, ∑ Y : Finset (Site d.toNat L), ∑ y : ↥Ωz, ∑ b : Fin 2, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ x : ↥Ωz, ∑ Y : Finset (Site d.toNat L), ∑ a : Fin 2, ∑ y : ↥Ωz, ∑ b : Fin 2, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        rw [hswap, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hquad_P : ∀ w : ↥Ωz × Fin 2 → ℂ,
          star w ⬝ᵥ projMat Ωz χ_z *ᵥ w =
          ((∑ x : ↥Ωz, ‖ip (fun a => w (x, a)) (χ_z x.1)‖ ^ 2 : ℝ) : ℂ) := by
        intro w
        simp only [dotProduct, Matrix.mulVec, projMat, Matrix.of_apply, Pi.star_apply,
          Fintype.sum_prod_type, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : ∀ a : Fin 2, ∑ y : ↥Ωz, ∑ b : Fin 2,
            (if x = y then rankOneProj (χ_z x.1) a b else 0) * w (y, b) =
            ∑ b : Fin 2, rankOneProj (χ_z x.1) a b * w (x, b) := by
          intro a
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hyx; simp [hyx.symm]
          · intro h; exact absurd (Finset.mem_univ x) h
        simp_rw [h1]
        have h2 : ∑ a : Fin 2, star (w (x, a)) * ∑ b : Fin 2, rankOneProj (χ_z x.1) a b * w (x, b) =
            ip (fun a => w (x, a)) (χ_z x.1) * star (ip (fun a => w (x, a)) (χ_z x.1)) := by
          simp only [rankOneProj, Matrix.of_apply, ip, dotProduct, Pi.star_apply, Fin.sum_univ_two,
            star_add, star_mul', star_star]
          ring
        rw [h2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hpauli_w : ∀ w : ↥Ωz × Fin 2 → ℂ,
          ∑ Y : Finset (Site d.toNat L),
            ‖∑ x : ↥Ωz,
              (((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
                ip (fun a => w (x, a)) (χ_z x.1)) *
                amp sg F Y (fun j => center j + (x.1 j : ZMod L)))‖ ^ 2 ≤
          S * ∑ x : ↥Ωz, ‖ip (fun a => w (x, a)) (χ_z x.1)‖ ^ 2 := by
        intro w
        let g : ↥Ωz → Site d.toNat L := fun x j => center j + (x.1 j : ZMod L)
        have hg_inj : Function.Injective g := fun x₁ x₂ h => Subtype.ext (hinj x₁.1 x₁.2 x₂.1 x₂.2 h)
        let dcoef : ↥Ωz → ℂ := fun x =>
          (η_i (g x) : ℂ) * ip (fun a => w (x, a)) (χ_z x.1)
        let bcoef : Site d.toNat L → ℂ := Function.extend g dcoef (fun _ => 0)
        have hb1 : ∀ x : ↥Ωz, bcoef (g x) = dcoef x := fun x => hg_inj.extend_apply dcoef (fun _ => 0) x
        have hb2 : ∀ y, y ∉ Set.range g → bcoef y = 0 := fun y hy => Function.extend_apply' dcoef (fun _ => 0) y hy
        have hsum_eq : ∀ Y, ∑ x : ↥Ωz, dcoef x * amp sg F Y (g x) = ∑ y, bcoef y * amp sg F Y y :=
          fun Y => Fintype.sum_of_injective g hg_inj _ _ (fun y hy => by rw [hb2 y hy, zero_mul])
            (fun x => by rw [hb1])
        have hnorm_eq : ∑ x : ↥Ωz, ‖dcoef x‖ ^ 2 = ∑ y, ‖bcoef y‖ ^ 2 :=
          Fintype.sum_of_injective g hg_inj _ _ (fun y hy => by rw [hb2 y hy]; simp)
            (fun x => by rw [hb1])
        have hpb := pauli_bound sg hsg.1 hsg.2 F bcoef
        simp_rw [show ∀ Y, ∑ x : ↥Ωz, ((η_i (fun j => center j + (x.1 j : ZMod L)) : ℂ) *
            ip (fun a => w (x, a)) (χ_z x.1)) * amp sg F Y (fun j => center j + (x.1 j : ZMod L)) =
            ∑ x : ↥Ωz, dcoef x * amp sg F Y (g x) from fun _ => rfl, hsum_eq]
        refine hpb.trans ?_
        rw [← hnorm_eq, mul_comm]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hS0
        dsimp only [dcoef]
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hηsq : η_i (g x) ^ 2 ≤ 1 := by
          have h := hη01 (g x); nlinarith
        exact mul_le_of_le_one_left (sq_nonneg _) hηsq
      have hfinsupp : ∀ (A : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ) (v : ↥Ωz × Fin 2 →₀ ℂ),
          (v.sum fun i xi => v.sum fun j xj => star xi * A i j * xj) = star (⇑v) ⬝ᵥ A *ᵥ (⇑v) := by
        intro A v
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hΓ_eq : Γ = ((S⁻¹ : ℝ) : ℂ) • Γ_raw := by unfold Γ windowGamma; rw [ite_eq_right h0]
      constructor
      · rw [hΓ_eq]
        refine Matrix.PosSemidef.smul ?_ (Complex.zero_le_real.mpr (inv_nonneg.mpr hS0))
        refine ⟨hΓraw_herm, fun v => ?_⟩
        rw [hfinsupp, hquad_raw]
        exact Complex.zero_le_real.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · refine ⟨show (projMat Ωz χ_z - Γ)ᴴ = projMat Ωz χ_z - Γ by
            rw [Matrix.conjTranspose_sub, hP_psd.isHermitian.eq, hΓ_eq,
              Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hΓraw_herm], fun v => ?_⟩
        rw [hfinsupp, Matrix.sub_mulVec, dotProduct_sub, hquad_P, hΓ_eq, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul, hquad_raw, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
        refine Complex.zero_le_real.mpr ?_
        have h1 := hpauli_w (⇑v)
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hS0)
        rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul] at h2
        linarith
  exact ⟨hΓ_adm, hS_smul, htr_raw, htr_S⟩

open Classical in
private lemma formQ_windowGammaRaw_le_d2 {L : ℕ} [NeZero L] {δ ε side : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1 / 8) (hε : 0 < ε) (hside0 : 0 < side) (hsideL : side < (L : ℝ) / 2)
    (n₀ s₀ : ℕ) (sg : HubbardPlane.T2 L → HubbardPlane.T2 L → ℝ)
    (F : Finset (HubbardPlane.T2 L) → ℂ)
    (χ_tor : HubbardPlane.T2 L → Fin 2 → ℂ) (hχ : ∀ x, ∑ a : Fin 2, ‖χ_tor x a‖ ^ 2 = 1)
    (Ω : Finset (HubbardPlane.T2 L)) (center : HubbardPlane.T2 L) (η_i : HubbardPlane.T2 L → ℝ)
    (hηsupp : ∀ x, η_i x ≠ 0 → x ∈ windowBox .d2 L (1 / ε) (side * ε) center)
    (hML : 2 * (⌊side / 2⌋₊ + 1) + 2 ^ n₀ * s₀ ≤ L) :
    let Qi := windowBox .d2 L (1 / ε) (side * ε) center
    let Ωz := liftTorusBox .d2 L center (Ω ∩ Qi)
    let χ_z : (Fin Dim.d2.toNat → ℤ) → Fin 2 → ℂ := fun v => χ_tor (fun j => center j + (v j : ZMod L))
    formQ .d2 (thetaVal .d2) n₀ s₀ Ωz χ_z (windowGammaRaw .d2 sg F χ_tor center η_i Ωz) ≤
      ∑ Y : Finset (HubbardPlane.T2 L),
        HubbardPlane.torQbar δ n₀ s₀ χ_tor
          (fun x => (η_i x : ℂ) • if x ∈ Ω then fun a => χ_tor x a * amp sg F Y x else 0) := by
  intro Qi Ωz χ_z
  obtain ⟨_, _, hback, _, _, _⟩ := liftTorusBox_props .d2 hε hside0 hsideL center Ω
  let G_tor : Finset (HubbardPlane.T2 L) → HubbardPlane.T2 L → Fin 2 → ℂ := fun Y x =>
    (η_i x : ℂ) • if x ∈ Ω then fun a => χ_tor x a * amp sg F Y x else 0
  let G_z : Finset (HubbardPlane.T2 L) → (Fin 2 → ℤ) → Fin 2 → ℂ := fun Y v =>
    if v ∈ Ωz then G_tor Y (fun j => center j + (v j : ZMod L)) else 0
  have hraw_eq : windowGammaRaw .d2 sg F χ_tor center η_i Ωz =
      ∑ Y : Finset (HubbardPlane.T2 L),
        Matrix.of fun p q : ↥Ωz × Fin 2 => G_z Y p.1.1 p.2 * star (G_z Y q.1.1 q.2) := by
    have hmul : ∀ a b c d e f : ℂ,
        (a * b * c) * star (d * e * f) = (a * (c * b)) * star (d * (f * e)) := by
      intro a b c d e f; simp only [star_mul']; ring
    ext ⟨x, a⟩ ⟨y, b⟩
    have hx : (x.1 : Fin 2 → ℤ) ∈ Ωz := x.2
    have hy : (y.1 : Fin 2 → ℤ) ∈ Ωz := y.2
    have hxΩ : (fun j => center j + (x.1 j : ZMod L)) ∈ Ω := (Finset.mem_inter.mp (hback x.1 x.2)).1
    have hyΩ : (fun j => center j + (y.1 j : ZMod L)) ∈ Ω := (Finset.mem_inter.mp (hback y.1 y.2)).1
    simp only [windowGammaRaw, Matrix.of_apply, Matrix.sum_apply, G_z, G_tor]
    refine Finset.sum_congr rfl fun Y _ => ?_
    split_ifs <;> try contradiction
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hmul _ _ _ _ _ _
  rw [hraw_eq, formQ_sum_mat]
  refine Finset.sum_le_sum fun Y _ => ?_
  have hGc : ∀ v : Fin 2 → ℤ, rankOneProj (χ_z v) *ᵥ G_z Y v = G_z Y v := by
    intro v; dsimp only [G_z, G_tor]
    by_cases hv : v ∈ Ωz
    · have hvΩ : (fun j => center j + (v j : ZMod L)) ∈ Ω := (Finset.mem_inter.mp (hback v hv)).1
      rw [if_pos hv, if_pos hvΩ]
      funext a
      simp only [rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      have hn : ∑ b : Fin 2, star (χ_z v b) * χ_z v b = 1 := unit_ip_of_sum_norm_sq (hχ _)
      calc ∑ b : Fin 2, χ_z v a * star (χ_z v b) * ((η_i _ : ℂ) * (χ_z v b * amp sg F Y _))
          = (η_i _ : ℂ) * (χ_z v a * amp sg F Y _) * ∑ b : Fin 2, star (χ_z v b) * χ_z v b := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = (η_i _ : ℂ) * (χ_z v a * amp sg F Y _) := by rw [hn, mul_one]
    · rw [if_neg hv, Matrix.mulVec_zero]
  have h1 := formQ_rankOne_le_d2 hδ hδ1 n₀ s₀ Ωz χ_z (fun v => hχ _) (G_z Y)
    (fun v hv => ite_eq_right hv) hGc
  have h2 := latQbar_le_torQbar_d2 (δ := δ) hε hside0 hsideL n₀ s₀ center Ω hML χ_tor
    (fun x => unit_ip_of_sum_norm_sq (hχ x)) (G_tor Y) (fun x hx => by
      dsimp only [G_tor] at hx
      by_cases hxΩ : x ∈ Ω
      · have hηne : η_i x ≠ 0 := fun h0 => hx (by simp [h0])
        exact Finset.mem_inter.mpr ⟨hxΩ, hηsupp x hηne⟩
      · exfalso; exact hx (by simp [hxΩ]))
  exact h1.trans h2

set_option maxHeartbeats 600000 in
open Classical in
private lemma formQ_windowGammaRaw_le_d3 {L : ℕ} [NeZero L] {ε side : ℝ}
    (hε : 0 < ε) (hside0 : 0 < side) (hsideL : side < (L : ℝ) / 2)
    (n₀ s₀ : ℕ) (sg : HubbardTexture.T3 L → HubbardTexture.T3 L → ℝ)
    (F : Finset (HubbardTexture.T3 L) → ℂ)
    (χ_tor : HubbardTexture.T3 L → Fin 2 → ℂ) (hχ : ∀ x, ∑ a : Fin 2, ‖χ_tor x a‖ ^ 2 = 1)
    (Ω : Finset (HubbardTexture.T3 L)) (center : HubbardTexture.T3 L) (η_i : HubbardTexture.T3 L → ℝ)
    (hηsupp : ∀ x, η_i x ≠ 0 → x ∈ windowBox .d3 L (1 / ε) (side * ε) center)
    (hML : 2 * (⌊side / 2⌋₊ + 1) + 2 ^ n₀ * s₀ ≤ L) :
    let Qi := windowBox .d3 L (1 / ε) (side * ε) center
    let Ωz := liftTorusBox .d3 L center (Ω ∩ Qi)
    let χ_z : (Fin Dim.d3.toNat → ℤ) → Fin 2 → ℂ := fun v => χ_tor (fun j => center j + (v j : ZMod L))
    formQ .d3 (thetaVal .d3) n₀ s₀ Ωz χ_z (windowGammaRaw .d3 sg F χ_tor center η_i Ωz) ≤
      ∑ Y : Finset (HubbardTexture.T3 L),
        HubbardTexture.torQbar n₀ s₀ χ_tor
          (fun x => (η_i x : ℂ) • if x ∈ Ω then fun a => χ_tor x a * amp sg F Y x else 0) := by
  intro Qi Ωz χ_z
  obtain ⟨_, _, hback, _, _, _⟩ := liftTorusBox_props .d3 hε hside0 hsideL center Ω
  let G_tor : Finset (HubbardTexture.T3 L) → HubbardTexture.T3 L → Fin 2 → ℂ := fun Y x =>
    (η_i x : ℂ) • if x ∈ Ω then fun a => χ_tor x a * amp sg F Y x else 0
  let G_z : Finset (HubbardTexture.T3 L) → (Fin 3 → ℤ) → Fin 2 → ℂ := fun Y v =>
    if v ∈ Ωz then G_tor Y (fun j => center j + (v j : ZMod L)) else 0
  have hraw_eq : windowGammaRaw .d3 sg F χ_tor center η_i Ωz =
      ∑ Y : Finset (HubbardTexture.T3 L),
        Matrix.of fun p q : ↥Ωz × Fin 2 => G_z Y p.1.1 p.2 * star (G_z Y q.1.1 q.2) := by
    have hmul : ∀ a b c d e f : ℂ,
        (a * b * c) * star (d * e * f) = (a * (c * b)) * star (d * (f * e)) := by
      intro a b c d e f; simp only [star_mul']; ring
    ext ⟨x, a⟩ ⟨y, b⟩
    have hx : (x.1 : Fin 3 → ℤ) ∈ Ωz := x.2
    have hy : (y.1 : Fin 3 → ℤ) ∈ Ωz := y.2
    have hxΩ : (fun j => center j + (x.1 j : ZMod L)) ∈ Ω := (Finset.mem_inter.mp (hback x.1 x.2)).1
    have hyΩ : (fun j => center j + (y.1 j : ZMod L)) ∈ Ω := (Finset.mem_inter.mp (hback y.1 y.2)).1
    simp only [windowGammaRaw, Matrix.of_apply, Matrix.sum_apply, G_z, G_tor]
    refine Finset.sum_congr rfl fun Y _ => ?_
    split_ifs <;> try contradiction
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hmul _ _ _ _ _ _
  rw [hraw_eq, formQ_sum_mat]
  refine Finset.sum_le_sum fun Y _ => ?_
  have hGc : ∀ v : Fin 3 → ℤ, rankOneProj (χ_z v) *ᵥ G_z Y v = G_z Y v := by
    intro v; dsimp only [G_z, G_tor]
    by_cases hv : v ∈ Ωz
    · have hvΩ : (fun j => center j + (v j : ZMod L)) ∈ Ω := (Finset.mem_inter.mp (hback v hv)).1
      rw [if_pos hv, if_pos hvΩ]
      funext a
      simp only [rankOneProj, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      have hn : ∑ b : Fin 2, star (χ_z v b) * χ_z v b = 1 := unit_ip_of_sum_norm_sq (hχ _)
      calc ∑ b : Fin 2, χ_z v a * star (χ_z v b) * ((η_i _ : ℂ) * (χ_z v b * amp sg F Y _))
          = (η_i _ : ℂ) * (χ_z v a * amp sg F Y _) * ∑ b : Fin 2, star (χ_z v b) * χ_z v b := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = (η_i _ : ℂ) * (χ_z v a * amp sg F Y _) := by rw [hn, mul_one]
    · rw [if_neg hv, Matrix.mulVec_zero]
  have h1 := formQ_rankOne_eq_d3 n₀ s₀ Ωz χ_z (fun v => hχ _) (G_z Y)
    (fun v hv => ite_eq_right hv) hGc
  have h2 := latQbar_le_torQbar_d3 hε hside0 hsideL n₀ s₀ center Ω hML χ_tor
    (fun x => unit_ip_of_sum_norm_sq (hχ x)) (G_tor Y) (fun x hx => by
      dsimp only [G_tor] at hx
      by_cases hxΩ : x ∈ Ω
      · have hηne : η_i x ≠ 0 := fun h0 => hx (by simp [h0])
        exact Finset.mem_inter.mpr ⟨hxΩ, hηsupp x hηne⟩
      · exfalso; exact hx (by simp [hxΩ]))
  have hlat_eq : ∀ (P₁ P₂ : (Fin 3 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ),
      P₁ = P₂ → HubbardTexture.latQbar n₀ s₀ P₁ (G_z Y) = HubbardTexture.latQbar n₀ s₀ P₂ (G_z Y) :=
    fun _ _ h => h ▸ rfl
  refine h1.le.trans ((le_of_eq (hlat_eq _ _ (funext fun v => by split_ifs <;> first | rfl | contradiction))).trans h2)

/-! ### Measurability and integrability of label-dependent quantities -/

set_option maxHeartbeats 400000 in
private lemma measurable_ampl_and_bound {V ι : Type} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] (cell : V → ι) (X : Finset V) (Ψ : Cfg V → ℂ) :
    Measurable (fun ω : ι → Label V => ampl cell X ω Ψ) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖ampl cell X ω Ψ‖ ≤ C := by
  classical
  have hmeas_dir : ∀ (k : Fin 2), Measurable (fun p : Label V => dirVec p.1 k) := fun k =>
    ((measurable_pi_apply k).comp measurable_dirVec).comp measurable_fst
  have hmeas_flip : ∀ (y : V) (j : Fin 2),
      Measurable (fun p : Label V => flipVec (dirVec p.1) p.2 y j) := by
    intro y j
    have hp : Measurable (fun p : Label V => perp (dirVec p.1) j) := by
      fin_cases j
      · exact (Complex.continuous_conj.measurable.comp (hmeas_dir 1)).neg
      · exact Complex.continuous_conj.measurable.comp (hmeas_dir 0)
    have hmem : MeasurableSet {p : Label V | y ∈ p.2} :=
      (show MeasurableSet {B : Finset V | y ∈ B} from by trivial).preimage measurable_snd
    have hm : Measurable (fun p : Label V => if y ∈ p.2 then perp (dirVec p.1) j else dirVec p.1 j) :=
      Measurable.ite hmem hp (hmeas_dir j)
    simpa only [flipVec, ite_apply] using hm
  have hmeas_cv : ∀ (A : Finset V) (σ : Cfg V),
      Measurable (fun p : Label V => cellVec A p σ) := by
    intro A σ
    have hgood : MeasurableSet {p : Label V | p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card} :=
      (show MeasurableSet {B : Finset V | B ⊆ A ∧ 2 * B.card ≤ A.card} from by trivial).preimage
        measurable_snd
    have hc : Measurable (fun p : Label V =>
        ((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ)) :=
      (show Measurable (fun B : Finset V =>
        ((Real.sqrt ((A.card - 2 * B.card : ℕ) + 1) : ℝ) : ℂ)) from fun _ _ => trivial).comp
        measurable_snd
    have hm : ∀ τ : Cfg V, Measurable (fun p : Label V =>
        spinProj A (A.card - 2 * p.2.card) σ τ) := fun τ =>
      (show Measurable (fun B : Finset V => spinProj A (A.card - 2 * B.card) σ τ) from
        fun _ _ => trivial).comp measurable_snd
    have hprod : ∀ τ : Cfg V, Measurable (fun p : Label V => prodVec A (dirVec p.1) p.2 τ) :=
      fun τ => Finset.measurable_prod _ fun y _ => hmeas_flip y (τ y)
    have hv : Measurable (fun p : Label V =>
        (spinProj A (A.card - 2 * p.2.card) *ᵥ prodVec A (dirVec p.1) p.2) σ) :=
      Finset.measurable_sum _ fun τ _ => (hm τ).mul (hprod τ)
    have hmul : Measurable (fun p : Label V =>
        ((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ) *
          (spinProj A (A.card - 2 * p.2.card) *ᵥ prodVec A (dirVec p.1) p.2) σ) := hc.mul hv
    have hite : Measurable (fun p : Label V =>
        if p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card then
          ((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ) *
            (spinProj A (A.card - 2 * p.2.card) *ᵥ prodVec A (dirVec p.1) p.2) σ
        else 0) := Measurable.ite hgood hmul measurable_const
    simpa only [cellVec, ite_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hite
  have hdir_le : ∀ (z : Dir) (j : Fin 2), ‖dirVec z j‖ ≤ 1 := by
    intro z j
    have h := dirVec_unit z
    have hs : ∑ k : Fin 2, ‖dirVec z k‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re h
      simp only [ip, dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    have hle : ‖dirVec z j‖ ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun k => ‖dirVec z k‖ ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ j)).trans hs.le
    nlinarith [norm_nonneg (dirVec z j)]
  have hcv_bdd : ∀ (A : Finset V), ∃ M : ℝ, 0 ≤ M ∧ ∀ p σ, ‖cellVec A p σ‖ ≤ M := by
    intro A
    let C : Finset V → Cfg V → ℝ := fun B σ =>
      ‖((Real.sqrt ((A.card - 2 * B.card : ℕ) + 1) : ℝ) : ℂ)‖ *
        ∑ τ : Cfg V, ‖spinProj A (A.card - 2 * B.card) σ τ‖
    have hCnn : ∀ B σ, 0 ≤ C B σ := fun B σ =>
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    refine ⟨∑ B : Finset V, ∑ σ : Cfg V, C B σ,
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hCnn _ _, fun p σ => ?_⟩
    have hleC : C p.2 σ ≤ ∑ B : Finset V, ∑ τ : Cfg V, C B τ :=
      (Finset.single_le_sum (fun τ _ => hCnn p.2 τ) (Finset.mem_univ σ)).trans
        (Finset.single_le_sum (fun B _ => Finset.sum_nonneg fun τ _ => hCnn B τ)
          (Finset.mem_univ p.2))
    by_cases hp : p.2 ⊆ A ∧ 2 * p.2.card ≤ A.card
    · refine le_trans ?_ hleC
      have hcv : cellVec A p σ =
          ((Real.sqrt ((A.card - 2 * p.2.card : ℕ) + 1) : ℝ) : ℂ) *
            (spinProj A (A.card - 2 * p.2.card) *ᵥ prodVec A (dirVec p.1) p.2) σ := by
        simp [cellVec, hp]
      rw [hcv, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      change ‖∑ τ : Cfg V, spinProj A (A.card - 2 * p.2.card) σ τ * prodVec A (dirVec p.1) p.2 τ‖ ≤ _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      unfold prodVec; rw [norm_prod]
      refine (real_prod_le_prod' A _ (fun _ => (1 : ℝ)) (fun _ _ => norm_nonneg _) fun y _ => ?_).trans
        (by simp)
      unfold flipVec; split_ifs
      · generalize τ y = ty; fin_cases ty <;> simp [perp, hdir_le]
      · exact hdir_le _ _
    · have hcv : cellVec A p σ = 0 := by simp [cellVec, hp]
      rw [hcv, norm_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hCnn _ _
  constructor
  · unfold ampl
    refine Finset.measurable_sum _ fun σ _ => ?_
    refine (Complex.continuous_conj.measurable.comp ?_).mul measurable_const
    exact Finset.measurable_prod _ fun i _ =>
      (hmeas_cv (cellSites cell X i) σ).comp (measurable_pi_apply i)
  · choose M hM0 hM using fun i => hcv_bdd (cellSites cell X i)
    refine ⟨∑ σ : Cfg V, (∏ i : ι, M i) * ‖Ψ σ‖,
      Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun i _ => hM0 i) (norm_nonneg _),
      fun ω => ?_⟩
    unfold ampl
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [norm_mul, Complex.norm_conj, norm_prod]
    exact mul_le_mul_of_nonneg_right
      (real_prod_le_prod' Finset.univ _ _ (fun _ _ => norm_nonneg _) fun i _ => hM i (ω i) σ)
      (norm_nonneg _)

private lemma integrable_of_measurable_bounded {V ι : Type} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {g : (ι → Label V) → ℝ} (hm : Measurable g)
    (hb : ∃ C : ℝ, ∀ ω, |g ω| ≤ C) : Integrable g (allMeasure V ι) := by
  letI : IsFiniteMeasure (labelMeasure V) := by unfold labelMeasure; infer_instance
  letI : IsFiniteMeasure (allMeasure V ι) := by unfold allMeasure; infer_instance
  obtain ⟨C, hC⟩ := hb
  exact (integrable_const C).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω)

private lemma dirVec_norm_sq_sum (z : Dir) : ∑ a : Fin 2, ‖dirVec z a‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (dirVec_unit z)
  simp only [ip, dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at h
  exact h

private lemma cbar_norm_sq_sum_2d {L : ℕ} [NeZero L] (l : ℕ) (v : HubbardPlane.T2 L)
    (ω : HubbardPlane.T2 L → Label (HubbardPlane.T2 L)) (x : HubbardPlane.T2 L) :
    ∑ a : Fin 2, ‖HubbardPlane.cbar l v ω x a‖ ^ 2 = 1 := by
  have h := dirVec_norm_sq_sum (ω (cellIdx l v x)).1
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold HubbardPlane.cbar; rw [Complex.norm_conj]

private lemma cbar_norm_sq_sum_3d {L : ℕ} [NeZero L] (l : ℕ) (v : HubbardTexture.T3 L)
    (ω : HubbardTexture.T3 L → Label (HubbardTexture.T3 L)) (x : HubbardTexture.T3 L) :
    ∑ a : Fin 2, ‖HubbardTexture.cbar l v ω x a‖ ^ 2 = 1 := by
  have h := dirVec_norm_sq_sum (ω (cellIdx l v x)).1
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold HubbardTexture.cbar; rw [Complex.norm_conj]

private lemma measurable_formQ_windowGammaRaw (d : Dim) {L : ℕ} [NeZero L]
    (n₀ s₀ : ℕ) (cell : Site d.toNat L → Site d.toNat L)
    (sg : Site d.toNat L → Site d.toNat L → ℝ)
    (f : Finset (Site d.toNat L) → Cfg (Site d.toNat L) → ℂ)
    (center : Site d.toNat L) (η_i : Site d.toNat L → ℝ)
    (Ωz : Finset (Fin d.toNat → ℤ)) :
    let F_of (ω : Site d.toNat L → Label (Site d.toNat L)) (X : Finset (Site d.toNat L)) : ℂ :=
      ampl cell X ω (f X)
    let χ_tor (ω : Site d.toNat L → Label (Site d.toNat L)) (x : Site d.toNat L) (a : Fin 2) : ℂ :=
      conj (dirVec (ω (cell x)).1 a)
    let χ_z (ω : Site d.toNat L → Label (Site d.toNat L)) (v : Fin d.toNat → ℤ) : Fin 2 → ℂ :=
      χ_tor ω (fun j => center j + (v j : ZMod L))
    Integrable (fun ω =>
      formQ d (thetaVal d) n₀ s₀ Ωz (χ_z ω)
        (windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz))
      (allMeasure (Site d.toNat L) (Site d.toNat L)) := by
  intro F_of χ_tor χ_z
  have hamp_mb : ∀ (Y : Finset (Site d.toNat L)) (x : Site d.toNat L),
      Measurable (fun ω => amp sg (F_of ω) Y x) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖amp sg (F_of ω) Y x‖ ≤ C := by
    intro Y x
    unfold amp
    by_cases hx : x ∈ Y
    · simp only [ite_eq_left hx]
      exact ⟨measurable_const, 0, le_rfl, fun _ => by simp⟩
    · simp only [ite_eq_right hx]
      obtain ⟨hm, C, hC0, hC⟩ := measurable_ampl_and_bound cell (insert x Y) (f (insert x Y))
      refine ⟨?_, |∏ z ∈ Y, sg z x| * C, by positivity, fun ω => ?_⟩
      · simp only [smul_eq_mul]
        exact measurable_const.mul hm
      · simp only [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg _)
  have hχ_mb : ∀ (x : Site d.toNat L) (a : Fin 2),
      Measurable (fun ω => χ_tor ω x a) ∧ ∀ ω, ‖χ_tor ω x a‖ ≤ 1 := by
    intro x a
    constructor
    · exact Complex.continuous_conj.measurable.comp
        (((measurable_pi_apply a).comp measurable_dirVec).comp
          (measurable_fst.comp (measurable_pi_apply (cell x))))
    · intro ω
      have hsum := dirVec_norm_sq_sum (ω (cell x)).1
      have hle : ‖dirVec (ω (cell x)).1 a‖ ^ 2 ≤ 1 :=
        (Finset.single_le_sum (f := fun b => ‖dirVec (ω (cell x)).1 b‖ ^ 2)
          (fun b _ => sq_nonneg _) (Finset.mem_univ a)).trans hsum.le
      dsimp only [χ_tor]; rw [Complex.norm_conj]
      nlinarith [norm_nonneg (dirVec (ω (cell x)).1 a)]
  have hΓ_mb : ∀ (p q : ↥Ωz × Fin 2),
      Measurable (fun ω => windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz p q) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz p q‖ ≤ C := by
    intro p q
    let xp : Site d.toNat L := fun j => center j + (p.1.1 j : ZMod L)
    let xq : Site d.toNat L := fun j => center j + (q.1.1 j : ZMod L)
    have hterm : ∀ Y : Finset (Site d.toNat L),
        Measurable (fun ω => ((η_i xp : ℂ) * amp sg (F_of ω) Y xp * χ_tor ω xp p.2) *
          star ((η_i xq : ℂ) * amp sg (F_of ω) Y xq * χ_tor ω xq q.2)) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖((η_i xp : ℂ) * amp sg (F_of ω) Y xp * χ_tor ω xp p.2) *
          star ((η_i xq : ℂ) * amp sg (F_of ω) Y xq * χ_tor ω xq q.2)‖ ≤ C := by
      intro Y
      obtain ⟨hm1, C1, hC10, hC1⟩ := hamp_mb Y xp
      obtain ⟨hm2, C2, hC20, hC2⟩ := hamp_mb Y xq
      refine ⟨((measurable_const.mul hm1).mul (hχ_mb xp p.2).1).mul
        (Complex.continuous_conj.measurable.comp ((measurable_const.mul hm2).mul (hχ_mb xq q.2).1)),
        (|η_i xp| * C1) * (|η_i xq| * C2), by positivity, fun ω => ?_⟩
      rw [norm_mul, norm_star, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have ha1 : |η_i xp| * ‖amp sg (F_of ω) Y xp‖ * ‖χ_tor ω xp p.2‖ ≤ |η_i xp| * C1 := by
        calc _ ≤ |η_i xp| * C1 * 1 := by gcongr; exact hC1 ω; exact (hχ_mb xp p.2).2 ω
          _ = _ := mul_one _
      have ha2 : |η_i xq| * ‖amp sg (F_of ω) Y xq‖ * ‖χ_tor ω xq q.2‖ ≤ |η_i xq| * C2 := by
        calc _ ≤ |η_i xq| * C2 * 1 := by gcongr; exact hC2 ω; exact (hχ_mb xq q.2).2 ω
          _ = _ := mul_one _
      exact mul_le_mul ha1 ha2 (by positivity) (by positivity)
    choose hmY CY hCY0 hCY using hterm
    refine ⟨Finset.measurable_sum _ fun Y _ => hmY Y, ∑ Y, CY Y,
      Finset.sum_nonneg fun Y _ => hCY0 Y, fun ω =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun Y _ => hCY Y ω)⟩
  -- momTrace is a finite linear combination of matrix entries
  have hm_eq : ∀ ω, momTrace (multiW d n₀ s₀) Ωz
      (windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz) =
      ∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ a : Fin 2,
        ((∫ p : TorMom d.toNat, ((multiW d n₀ s₀ p : ℝ) : ℂ) *
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ)) *
          windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz (x, a) (y, a)).re := by
    intro ω
    have hcont : Continuous (multiW d n₀ s₀) := by
      unfold multiW scaleAvg
      refine continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_finsetSum _ fun s _ =>
          (((UnitAddTorus.mFourier _).continuous.sub continuous_const).norm.pow 2).div_const _))
    have hint1 : ∀ (x y : ↥Ωz) (a : Fin 2),
        Integrable (fun p : TorMom d.toNat =>
          ((multiW d n₀ s₀ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) *
            windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz (x, a) (y, a)) := fun x y a =>
      (((Complex.continuous_ofReal.comp hcont).mul (UnitAddTorus.mFourier _).continuous).mul
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold momTrace
    have hpt : ∀ p : TorMom d.toNat,
        multiW d n₀ s₀ p * (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ a : Fin 2,
          (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) *
            windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz (x, a) (y, a)).re =
        (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ a : Fin 2,
          ((multiW d n₀ s₀ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) *
            windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz (x, a) (y, a)).re := by
      intro p
      rw [← Complex.re_ofReal_mul, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hpt]
    have hint_all : Integrable (fun p : TorMom d.toNat =>
        ∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ a : Fin 2,
          ((multiW d n₀ s₀ p : ℝ) : ℂ) * (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) *
            windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz (x, a) (y, a)) :=
      integrable_finsetSum Finset.univ fun x _ =>
        integrable_finsetSum Finset.univ fun y _ =>
          integrable_finsetSum Finset.univ fun a _ => hint1 x y a
    have hre_all := integral_re hint_all
    change (∫ p : TorMom d.toNat, RCLike.re (K := ℂ) _) = _
    rw [hre_all]
    change Complex.re (∫ p : TorMom d.toNat, _) = _
    rw [integral_finsetSum Finset.univ fun x _ => integrable_finsetSum Finset.univ fun y _ =>
      integrable_finsetSum Finset.univ fun a _ => hint1 x y a, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum Finset.univ fun y _ => integrable_finsetSum Finset.univ fun a _ => hint1 x y a, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_finsetSum Finset.univ fun a _ => hint1 x y a, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_mul_const]
  have hint_mom : Integrable (fun ω => momTrace (multiW d n₀ s₀) Ωz
      (windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz))
      (allMeasure (Site d.toNat L) (Site d.toNat L)) := by
    simp_rw [hm_eq]
    refine integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      integrable_finsetSum _ fun a _ => ?_
    obtain ⟨hm, C, hC0, hC⟩ := hΓ_mb (x, a) (y, a)
    set c : ℂ := ∫ p : TorMom d.toNat, ((multiW d n₀ s₀ p : ℝ) : ℂ) *
      (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ)
    refine integrable_of_measurable_bounded (Complex.continuous_re.measurable.comp (measurable_const.mul hm))
      ⟨‖c‖ * C, fun ω => ?_⟩
    calc |(c * windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz (x, a) (y, a)).re|
        ≤ ‖c * windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz (x, a) (y, a)‖ :=
          Complex.abs_re_le_norm _
      _ = ‖c‖ * ‖windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz (x, a) (y, a)‖ := norm_mul _ _
      _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC ω) (norm_nonneg _)
  have hint_turn : Integrable (fun ω => turnW d n₀ s₀ Ωz (χ_z ω)
      (windowGammaRaw d sg (F_of ω) (χ_tor ω) center η_i Ωz))
      (allMeasure (Site d.toNat L) (Site d.toNat L)) := by
    unfold turnW scaleAvg
    refine Integrable.const_mul (integrable_finsetSum _ fun a _ =>
      Integrable.const_mul (integrable_finsetSum _ fun i _ =>
        Integrable.const_mul (integrable_finsetSum _ fun s _ =>
          Integrable.const_mul (integrable_finsetSum _ fun x _ => ?_) _) _) _) _
    have hM_mb : ∀ (z : Fin d.toNat → ℤ) (r c : Fin 2),
        Measurable (fun ω => (if d = .d3 then (if z ∈ Ωz then rankOneProj (χ_z ω z) else 0)
          else HubbardPlane.signN (if z ∈ Ωz then rankOneProj (χ_z ω z) else 0)) r c) ∧
        ∃ K : ℝ, 0 ≤ K ∧ ∀ ω, ‖(if d = .d3 then (if z ∈ Ωz then rankOneProj (χ_z ω z) else 0)
          else HubbardPlane.signN (if z ∈ Ωz then rankOneProj (χ_z ω z) else 0)) r c‖ ≤ K := by
      intro z r c
      have hR_mb : ∀ r' c' : Fin 2,
          Measurable (fun ω => rankOneProj (χ_z ω z) r' c') ∧
          ∀ ω, ‖rankOneProj (χ_z ω z) r' c'‖ ≤ 1 := by
        intro r' c'
        refine ⟨(hχ_mb _ r').1.mul (Complex.continuous_conj.measurable.comp (hχ_mb _ c').1), fun ω => ?_⟩
        simp only [rankOneProj, Matrix.of_apply, norm_mul, norm_star]
        calc ‖χ_z ω z r'‖ * ‖χ_z ω z c'‖ ≤ 1 * 1 :=
              mul_le_mul ((hχ_mb _ r').2 ω) ((hχ_mb _ c').2 ω) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      by_cases hd : d = .d3
      · simp only [ite_eq_left hd]
        by_cases hz : z ∈ Ωz
        · simp only [ite_eq_left hz]
          exact ⟨(hR_mb r c).1, 1, zero_le_one, (hR_mb r c).2⟩
        · simp only [ite_eq_right hz, Matrix.zero_apply]
          exact ⟨measurable_const, 0, le_rfl, fun _ => by simp⟩
      · simp only [ite_eq_right hd]
        by_cases hz : z ∈ Ωz
        · simp only [ite_eq_left hz, HubbardPlane.signN, Matrix.sub_apply, Matrix.smul_apply,
            smul_eq_mul, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
          refine ⟨(measurable_const.mul (hR_mb r c).1).sub
            (((hR_mb 0 0).1.add (hR_mb 1 1).1).mul measurable_const), 4, by norm_num, fun ω => ?_⟩
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
          have h1 : ‖rankOneProj (χ_z ω z) r c‖ ≤ 1 := (hR_mb r c).2 ω
          have h2 : ‖rankOneProj (χ_z ω z) 0 0 + rankOneProj (χ_z ω z) 1 1‖ ≤ 2 :=
            (norm_add_le _ _).trans (by linarith [(hR_mb 0 0).2 ω, (hR_mb 1 1).2 ω])
          have h3 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) r c‖ ≤ 1 := by
            by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
          have h4 := mul_le_mul h2 h3 (norm_nonneg _) (by norm_num)
          linarith
        · simp only [ite_eq_right hz, HubbardPlane.signN, Matrix.trace_zero, zero_smul, smul_zero,
            sub_zero, Matrix.zero_apply]
          exact ⟨measurable_const, 0, le_rfl, fun _ => by simp⟩
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Complex.re_sum]
    refine integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun c _ => ?_
    obtain ⟨hm1, K1, hK10, hK1⟩ := hM_mb (x.1 + Pi.single a (s : ℤ)) r c
    obtain ⟨hm2, K2, hK20, hK2⟩ := hM_mb (x.1 - Pi.single a (s : ℤ)) r c
    obtain ⟨hmG, CG, hCG0, hCG⟩ := hΓ_mb (x, c) (x, r)
    refine integrable_of_measurable_bounded
      (Complex.continuous_re.measurable.comp (((measurable_const.sub hm1).sub hm2).mul hmG))
      ⟨(2 + K1 + K2) * CG, fun ω => ?_⟩
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    have h1 : ‖(2 : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) r c‖ ≤ 2 := by
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
    have hA : ‖(2 : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) r c -
        (if d = .d3 then (if x.1 + Pi.single a (s : ℤ) ∈ Ωz then rankOneProj (χ_z ω (x.1 + Pi.single a (s : ℤ))) else 0)
         else HubbardPlane.signN (if x.1 + Pi.single a (s : ℤ) ∈ Ωz then rankOneProj (χ_z ω (x.1 + Pi.single a (s : ℤ))) else 0)) r c -
        (if d = .d3 then (if x.1 - Pi.single a (s : ℤ) ∈ Ωz then rankOneProj (χ_z ω (x.1 - Pi.single a (s : ℤ))) else 0)
         else HubbardPlane.signN (if x.1 - Pi.single a (s : ℤ) ∈ Ωz then rankOneProj (χ_z ω (x.1 - Pi.single a (s : ℤ))) else 0)) r c‖ ≤
        2 + K1 + K2 := by
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ((norm_sub_le _ _).trans (add_le_add h1 (hK1 ω))) (hK2 ω)
    exact mul_le_mul hA (hCG ω) (norm_nonneg _) (by positivity)
  unfold formQ
  exact hint_mom.sub (hint_turn.const_mul _)

/-- Helper to choose the dyadic scale `s₀ ≥ 1` with `√μ * (2^n₀ * s₀) ∈ [η/2, η]`. -/
private lemma choose_s0_scale (n₀ : ℕ) {η μ : ℝ} (hη : 0 < η) (hμ : 0 < μ)
    (h : Real.sqrt μ * (2 : ℝ) ^ n₀ ≤ η) :
    ∃ s₀ : ℕ, 1 ≤ s₀ ∧
      η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ∧
      Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η := by
  have hq : 0 < Real.sqrt μ * (2 : ℝ) ^ n₀ := by positivity
  set q := Real.sqrt μ * (2 : ℝ) ^ n₀ with hqdef
  have h1 : 1 ≤ η / q := (one_le_div hq).2 h
  have hs : 1 ≤ ⌊η / q⌋₊ := Nat.le_floor (by simpa using h1)
  have h2 : ((⌊η / q⌋₊ : ℕ) : ℝ) ≤ η / q := Nat.floor_le (by positivity)
  have h3 : η / q < ((⌊η / q⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs' : (1 : ℝ) ≤ ((⌊η / q⌋₊ : ℕ) : ℝ) := by exact_mod_cast hs
  have e : ∀ t : ℝ, Real.sqrt μ * (2 ^ n₀ * t) = q * t := fun t => by rw [hqdef]; ring
  refine ⟨⌊η / q⌋₊, hs, ?_, ?_⟩
  · rw [e]
    have h4 : η < (((⌊η / q⌋₊ : ℕ) : ℝ) + 1) * q := (div_lt_iff₀ hq).1 h3
    nlinarith
  · rw [e]
    have h4 : ((⌊η / q⌋₊ : ℕ) : ℝ) * q ≤ η := (le_div_iff₀ hq).1 h2
    linarith

/-- Total hole amplitude norm `∑_Y ∑_x ‖amp sg F Y x‖^2 = h * ∑_X ‖F X‖^2` when `F` is supported on `h`-element sets. -/
private lemma sum_amp_sq_eq_h_mul {V : Type*} [Fintype V] [DecidableEq V]
    (sg : V → V → ℝ) (hsq : ∀ z x, sg z x * sg z x = 1) (h : ℕ) (F : Finset V → ℂ)
    (hF : ∀ X : Finset V, X.card ≠ h → F X = 0) :
    ∑ Y : Finset V, ∑ x : V, ‖amp sg F Y x‖ ^ 2 = (h : ℝ) * ∑ X : Finset V, ‖F X‖ ^ 2 := by
  have hterm : ∀ (Y : Finset V) (x : V),
      ‖amp sg F Y x‖ ^ 2 = if x ∈ Y then 0 else ‖F (insert x Y)‖ ^ 2 := by
    intro Y x
    unfold amp
    by_cases hx : x ∈ Y
    · simp [hx]
    · rw [ite_eq_right hx, ite_eq_right hx, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hprod : (∏ z ∈ Y, sg z x) ^ 2 = 1 := by
        rw [sq, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun z _ => hsq z x
      rw [hprod, one_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ x : V,
      ∑ Y : Finset V, (if x ∈ Y then (0 : ℝ) else ‖F (insert x Y)‖ ^ 2) =
      ∑ X : Finset V, if x ∈ X then ‖F X‖ ^ 2 else 0 := by
    intro x
    rw [← Finset.sum_filter (p := fun X => x ∈ X)]
    have hl : (∑ Y : Finset V, if x ∈ Y then (0 : ℝ) else ‖F (insert x Y)‖ ^ 2) =
        ∑ Y ∈ Finset.univ.filter fun Y : Finset V => x ∉ Y, ‖F (insert x Y)‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun Y _ => by by_cases hx : x ∈ Y <;> simp [hx]
    rw [hl]
    refine Finset.sum_nbij' (fun Y => insert x Y) (fun X => X.erase x) ?_ ?_ ?_ ?_ ?_
    · intro Y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self x Y⟩
    · intro X _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase x X⟩
    · intro Y hY; exact Finset.erase_insert (Finset.mem_filter.mp hY).2
    · intro X hX; exact Finset.insert_erase (Finset.mem_filter.mp hX).2
    · intro _ _; rfl
  simp_rw [hinner]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun x : V => x ∈ X).card = X.card := by
    have : (Finset.univ.filter fun x : V => x ∈ X) = X := by ext x; simp
    rw [this]
  rw [hcard]
  by_cases hX : X.card = h
  · rw [hX]
  · rw [hF X hX]; simp

set_option maxHeartbeats 1200000 in
/-- Pure-state retained-excess lower bound for `d = 2`, given a fixed window cover. -/
private lemma retained_excess_pure_2d
    (ζ c_min c_max : ℝ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hcmin : 0 < c_min) (hcmax : c_min ≤ c_max) :
    ∃ (n₀ : ℕ) (δ_win : ℝ), 1 ≤ n₀ ∧ 0 < δ_win ∧ δ_win ≤ ζ ∧
      ∀ (η_max μ_max C_box : ℝ), 0 < η_max → 0 < μ_max → 0 < C_box →
        ∃ η_scale ε₀ C₁ Q₀ : ℝ,
          0 < η_scale ∧ η_scale ≤ η_max ∧
          0 < ε₀ ∧ c_max * ε₀ ^ 2 ≤ μ_max ∧
          0 < C₁ ∧ 0 < Q₀ ∧
          ∀ (ε μ : ℝ) (L h s₀ nW : ℕ) [NeZero L]
            (ψ : Fock (Site 2 L × Fin 2))
            (Ω : Finset (Site 2 L))
            (center : Fin nW → Site 2 L) (side : Fin nW → ℝ) (η : Fin nW → Site 2 L → ℝ),
            0 < ε → ε ≤ ε₀ → C₁ / ε ≤ (L : ℝ) →
            c_min * ε ^ 2 ≤ μ → μ ≤ c_max * ε ^ 2 →
            1 ≤ s₀ → η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) →
            Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale →
            1 ≤ h → h ≤ torusSites .d2 L →
            ψ ∈ projectedSpace (Site 2 L) →
            ψ ∈ electronSector (Site 2 L × Fin 2) (torusSites .d2 L - h) →
            ‖ψ‖ = 1 →
            (∀ i, 0 < side i ∧ side i ≤ C_box / ε ∧ side i < (L : ℝ) / 2) →
            (∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) →
            (∀ x, ∑ i, (η i x) ^ 2 = 1) →
            (∀ i x, η i x ≠ 0 → x ∈ windowBox .d2 L (1 / ε) (side i * ε) (center i)) →
            (∀ x y, (torusGraph 2 L).Adj x y → ∑ i, (η i x - η i y) ^ 2 ≤ δ_win * ε ^ 2) →
            (∑ i, ((Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i)).card : ℝ)) ≤
              (1 + δ_win) * (Ω.card : ℝ) →
            ∃ (pw : Fin 2 → ℝ)
              (χ : Fin 2 → Fin nW → (Fin 2 → ℤ) → Fin 2 → ℂ)
              (Γ : Fin 2 → (i : Fin nW) →
                let Qi := windowBox .d2 L (1 / ε) (side i * ε) (center i)
                let Ωzi := liftTorusBox .d2 L (center i) (Ω ∩ Qi)
                Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
              let Qi := fun i => windowBox .d2 L (1 / ε) (side i * ε) (center i)
              let Ωzi := fun i => liftTorusBox .d2 L (center i) (Ω ∩ Qi i)
              (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
              (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ ω i x a‖ ^ 2 = 1) ∧
                IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
              (∀ ω, ∑ i, (Γ ω i).trace.re ≤ (h : ℝ)) ∧
              (∑ ω, pw ω * ∑ i, (Γ ω i).trace.re = ∑ x ∈ Ω, (⟪ψ, emptyOp x ψ⟫_ℂ).re) ∧
              let K_op := projectionOp (Site 2 L) * hoppingOp (torusGraph 2 L) *
                projectionOp (Site 2 L) + ((2 * Dim.d2.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
              μ * (h : ℝ) - (1 + ζ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) -
                ζ * ε ^ 2 * (h : ℝ) +
                ∑ ω, pw ω * ∑ i, excessX .d2 n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) ≤
              (1 + ζ) * (⟪ψ, K_op ψ⟫_ℂ).re + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
  classical
  obtain ⟨K, hK, hone⟩ := HubbardPlane.one_body
  obtain ⟨C₂, hC₂, hbrack⟩ := HubbardPlane.bracket_average
    (HubbardDoping.loopBound 2 (by norm_num)) (HubbardDoping.twoHoleBound 2 (by norm_num))
  let M₀ : ℝ := max 1 c_max
  have hM₀ : 1 ≤ M₀ := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hC₂0 : 0 < C₂ := by linarith
  let C_tot : ℝ := 100 * (K + 1) * (C₂ + 1)
  have hC_tot : 1 ≤ C_tot := by dsimp only [C_tot]; nlinarith
  let δ : ℝ := min (ζ / (4 * C_tot)) (min (1 / (10 * K)) (min (1 / (10 * C₂)) (min (1 / 16) c_min)))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδK : δ < 1 / K := by
    have h1 : δ ≤ 1 / (10 * K) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 1 / (10 * K) < 1 / K := by
      rw [div_lt_div_iff₀ (by positivity) hK0]; linarith
    linarith
  have hδC₂ : δ < 1 / C₂ := by
    have h1 : δ ≤ 1 / (10 * C₂) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : 1 / (10 * C₂) < 1 / C₂ := by
      rw [div_lt_div_iff₀ (by positivity) hC₂0]; linarith
    linarith
  have hδ8 : δ < 1 / 8 := by
    have h1 : δ ≤ 1 / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hδ_cmin : δ ≤ c_min :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hCtot_δ : C_tot * δ ≤ ζ / 4 := by
    have h1 : δ ≤ ζ / (4 * C_tot) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hδζ : δ ≤ ζ := by
    have : δ ≤ C_tot * δ := le_mul_of_one_le_left hδ.le hC_tot
    linarith
  obtain ⟨n₀, hn₀, hone⟩ := hone δ hδ hδK
  refine ⟨n₀, δ, hn₀, hδ, hδζ, fun η_max μ_max C_box hηmax hμmax hCbox => ?_⟩
  obtain ⟨η_F, hηF, hF⟩ := HubbardFerro.Excess.fermi_rho_and_negE_asymp .d2 n₀ hn₀ hδ
  let η_scale : ℝ := min η_max (min η_F 1)
  have hηs : 0 < η_scale := lt_min hηmax (lt_min hηF one_pos)
  have hηs_max : η_scale ≤ η_max := min_le_left _ _
  have hηs_F : η_scale ≤ η_F := (min_le_right _ _).trans (min_le_left _ _)
  have hηs_1 : η_scale ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨μ_F, hμF, hF⟩ := hF η_scale hηs hηs_F
  let A : ℝ := 4 * ((2 : ℝ) ^ n₀) ^ 2 * M₀ / η_scale ^ 2
  have hA1 : 1 ≤ A := by
    dsimp only [A]
    have h2 : (1 : ℝ) ≤ ((2 : ℝ) ^ n₀) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hη2 : η_scale ^ 2 ≤ 1 := pow_le_one₀ hηs.le hηs_1
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨b, D₁, hb, hD₁, hone⟩ := hone A hA1
  have hD₁0 : 0 < D₁ := by linarith
  let c_s0 : ℝ := η_scale / (2 * Real.sqrt M₀ * (2 : ℝ) ^ n₀)
  have hc_s0 : 0 < c_s0 := by dsimp only [c_s0]; positivity
  let D_br : ℝ := max (2 * D₁) 1
  have hD_br : 1 ≤ D_br := le_max_right _ _
  obtain ⟨κ, ε_br, C_br, hκ, hκδ, hε_br, hC_br, hbrack⟩ :=
    hbrack δ hδ hδC₂ b D_br c_s0 hb hD_br hc_s0
  let t_odd : ℝ := ζ / 4
  have ht_odd : 0 < t_odd := by dsimp only [t_odd]; positivity
  let C_odd : ℝ := Real.sqrt ((1 + 1 / t_odd) * (2 * Real.pi ^ 2) / (ζ / 8)) + 1
  have hC_odd : 0 < C_odd := by dsimp only [C_odd]; positivity
  let Q₀ : ℝ := 8 * (1 + 1 / δ) * A + M₀
  have hQ₀ : 0 < Q₀ := by dsimp only [Q₀]; positivity
  let ε₀ : ℝ := min 1 (min ε_br (min (1 / D₁) (Real.sqrt (min μ_max μ_F / c_max))))
  have hε₀ : 0 < ε₀ := by
    have hcmax0 : 0 < c_max := lt_of_lt_of_le hcmin hcmax
    dsimp only [ε₀]; positivity
  have hε₀_μ : c_max * ε₀ ^ 2 ≤ μ_max := by
    have hcmax0 : 0 < c_max := lt_of_lt_of_le hcmin hcmax
    have h1 : ε₀ ≤ Real.sqrt (min μ_max μ_F / c_max) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : ε₀ ^ 2 ≤ min μ_max μ_F / c_max := by
      have := pow_le_pow_left₀ hε₀.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    calc c_max * ε₀ ^ 2 ≤ c_max * (min μ_max μ_F / c_max) := mul_le_mul_of_nonneg_left h2 hcmax0.le
      _ = min μ_max μ_F := mul_div_cancel₀ _ hcmax0.ne'
      _ ≤ μ_max := min_le_left _ _
  let C₁ : ℝ := max (max C_br (D_br + 4)) (max (2 * C_box + 8 + 8 * η_scale / Real.sqrt c_min) C_odd)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le hC_br ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨η_scale, ε₀, C₁, Q₀, hηs, hηs_max, hε₀, hε₀_μ, hC₁, hQ₀, ?_⟩
  intro ε μ L h s₀ nW _ ψ Ω center side η hε hεle hL hμlo hμhi hs₀ hs1 hs2 hh1 hhN hψP hψE hψ1
    hside hη01 hηsq hηsupp hηgrad hΩcov
  have hε1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
  have hε_br' : ε ≤ ε_br := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεD₁ : ε ≤ 1 / D₁ := hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμlo
  have hμM : μ ≤ M₀ * ε ^ 2 := hμhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hμ_F' : μ ≤ μ_F := by
    have hcmax0 : 0 < c_max := lt_of_lt_of_le hcmin hcmax
    have h1 : ε ≤ Real.sqrt (min μ_max μ_F / c_max) :=
      hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : ε ^ 2 ≤ min μ_max μ_F / c_max := by
      have := pow_le_pow_left₀ hε.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    calc μ ≤ c_max * ε ^ 2 := hμhi
      _ ≤ c_max * (min μ_max μ_F / c_max) := mul_le_mul_of_nonneg_left h2 hcmax0.le
      _ = min μ_max μ_F := mul_div_cancel₀ _ hcmax0.ne'
      _ ≤ μ_F := min_le_right _ _
  have hL3 : 3 ≤ L := by
    have h1 : (3 : ℝ) ≤ C₁ := by
      have : D_br + 4 ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    have h2 : (3 : ℝ) ≤ (L : ℝ) := by
      calc (3 : ℝ) ≤ C₁ := h1
        _ ≤ C₁ / ε := le_div_self hC₁.le hε hε1
        _ ≤ (L : ℝ) := hL
    exact_mod_cast h2
  -- Gauge bridge from Fock vector ψ to TJConf amplitude φ and holeVec f
  obtain ⟨φ, hφ_supp, hφ_nsq, hφ_vac, hKop_nn, hφ_kin⟩ :=
    gauge_kin_le .d2 L h hL3 hhN ψ hψP hψE hψ1 ht_odd
  let sg := (stdSign (Site 2 L)).sgn
  have hsg : IsSignRule sg := signRule_isSignRule _
  let f : Finset (Site 2 L) → Cfg (Site 2 L) → ℂ := holeVec φ
  have hf_dummy : ∀ X, Dummy X (f X) := holeVec_dummy φ
  have hhole_eq : holeSum sg f = (h : ℝ) := by
    have h1 := sum_vacProb_eq (stdSign (Site 2 L)) φ fun _ => 1
    have h2 := Split.sum_vacProb h hφ_supp
    simp only [one_mul, hφ_nsq, mul_one] at h1 h2
    exact h1.trans h2
  have hkin_eq : kinSum sg f = kin (stdSign (Site 2 L)) (torusGraph 2 L) φ :=
    (kin_eq_kinSum hL3 (stdSign (Site 2 L)) φ).symm
  have hS_int_eq : ∑ X : Finset (Site 2 L), sqn (f X) = 1 :=
    (sum_sqn_holeVec φ).trans hφ_nsq
  have hΩ_vac : ∑ Y : Finset (Site 2 L), ∑ x ∈ Ω, sqn (amp sg f Y x) =
      ∑ x ∈ Ω, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    have h1 := sum_vacProb_eq (stdSign (Site 2 L)) φ fun x => if x ∈ Ω then 1 else 0
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun x _ => hφ_vac x
  have hΩc_vac : ∑ Y : Finset (Site 2 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x) =
      ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    have h1 := sum_vacProb_eq (stdSign (Site 2 L)) φ fun x => if x ∈ Ωᶜ then 1 else 0
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun x _ => hφ_vac x
  -- Check scale bounds for one_body & bracket_average
  have hD₁ε2 : D₁ * ε ^ 2 ≤ 1 := by
    have h1 : D₁ * ε ≤ 1 := by
      have := (le_div_iff₀ hD₁0).1 hεD₁; linarith
    have h2 : D₁ * ε ^ 2 = (D₁ * ε) * ε := by ring
    nlinarith [mul_le_mul h1 hε1 hε.le zero_le_one]
  have hsA : 1 / (s₀ : ℝ) ^ 2 ≤ A * ε ^ 2 := by
    have h1 : (η_scale / 2) ^ 2 ≤ (Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs1 2
    have h2 : (Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ))) ^ 2 = μ * (((2 : ℝ) ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hμ0.le, mul_pow]
    have h3 : μ * (((2 : ℝ) ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) ≤ M₀ * ε ^ 2 * (((2 : ℝ) ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hμM (by positivity)
    rw [div_le_iff₀ (by positivity)]
    dsimp only [A]
    have h4 : 4 * ((2 : ℝ) ^ n₀) ^ 2 * M₀ / η_scale ^ 2 * ε ^ 2 * (s₀ : ℝ) ^ 2 =
        4 * (M₀ * ε ^ 2 * (((2 : ℝ) ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2)) / η_scale ^ 2 := by ring
    rw [h4, le_div_iff₀ (by positivity)]
    linarith
  have hc_s0_le : c_s0 / ε ≤ (s₀ : ℝ) := by
    have hsμ : Real.sqrt μ ≤ Real.sqrt M₀ * ε := by
      refine (Real.sqrt_le_sqrt hμM).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hε.le]
    have h1 : η_scale / 2 ≤ Real.sqrt M₀ * ε * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) :=
      hs1.trans (mul_le_mul_of_nonneg_right hsμ (by positivity))
    dsimp only [c_s0]; rw [div_div, div_le_iff₀ (by positivity)]
    linarith [show (s₀ : ℝ) * (2 * Real.sqrt M₀ * (2 : ℝ) ^ n₀ * ε) =
      2 * (Real.sqrt M₀ * ε * ((2 : ℝ) ^ n₀ * (s₀ : ℝ))) by ring]
  have h2n3s0 : ((2 ^ (n₀ + 3) * s₀ : ℕ) : ℝ) ≤ 8 * η_scale / (Real.sqrt c_min * ε) := by
    have hsμ2 : Real.sqrt c_min * ε ≤ Real.sqrt μ := by
      refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt hμlo)
      rw [Real.sqrt_mul hcmin.le, Real.sqrt_sq hε.le]
    rw [le_div_iff₀ (by positivity)]
    have h1 : Real.sqrt c_min * ε * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) ≤ Real.sqrt μ * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) :=
      mul_le_mul_of_nonneg_right hsμ2 (by positivity)
    push_cast
    rw [pow_add]; norm_num
    linarith
  have hL3s0 : 2 ^ (n₀ + 3) * s₀ ≤ L := by
    have h1 : 8 * η_scale / (Real.sqrt c_min * ε) ≤ (L : ℝ) := by
      rw [← div_div]
      have h2 : 8 * η_scale / Real.sqrt c_min ≤ C₁ := by
        have : 2 * C_box + 8 + 8 * η_scale / Real.sqrt c_min ≤ C₁ :=
          (le_max_left _ _).trans (le_max_right _ _)
        linarith
      exact (div_le_div_of_nonneg_right h2 hε.le).trans hL
    exact_mod_cast h2n3s0.trans h1
  have hML_win : ∀ i : Fin nW, 2 * (⌊side i / 2⌋₊ + 1) + 2 ^ n₀ * s₀ ≤ L := by
    intro i
    have hfl : (⌊side i / 2⌋₊ : ℝ) ≤ side i / 2 := Nat.floor_le (by linarith [(hside i).1])
    have h1 : (2 * (⌊side i / 2⌋₊ + 1) : ℝ) ≤ C_box / ε + 2 := by
      have := (hside i).2.1; linarith
    have h2 : (2 : ℝ) ≤ 8 / ε := by rw [le_div_iff₀ hε]; linarith
    have h3 : ((2 ^ n₀ * s₀ : ℕ) : ℝ) ≤ 8 * η_scale / (Real.sqrt c_min * ε) := by
      have : 2 ^ n₀ * s₀ ≤ 2 ^ (n₀ + 3) * s₀ :=
        Nat.mul_le_mul_right s₀ (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact (Nat.cast_le.mpr this).trans h2n3s0
    have h4 : (2 * (⌊side i / 2⌋₊ + 1) + 2 ^ n₀ * s₀ : ℝ) ≤ C₁ / ε := by
      have h5 : 2 * C_box + 8 + 8 * η_scale / Real.sqrt c_min ≤ C₁ :=
        (le_max_left _ _).trans (le_max_right _ _)
      have h6 := div_le_div_of_nonneg_right h5 hε.le
      rw [add_div, add_div, div_div] at h6
      have : C_box / ε ≤ 2 * C_box / ε := by gcongr; linarith
      push_cast at h3 ⊢; linarith
    exact_mod_cast h4.trans hL
  have hLC_br : C_br / ε ≤ (L : ℝ) :=
    (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hε.le).trans hL
  obtain ⟨l, v, w_b, β₁, hlD, hlL, hls₀, hwl, hw_b, hβ₁, hβ₁s, hIA, hIB, hIC, hEA, hEB, hEC⟩ :=
    hbrack ε L sg f s₀ hε hε_br' hLC_br hc_s0_le hsg hf_dummy
  have hlD₁ : D₁ ≤ (l : ℝ) := (le_trans (by linarith) (le_max_left (2 * D₁) 1)).trans hlD
  have hlL₁ : D₁ * (l : ℝ) ≤ (L : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left (2 * D₁) 1)) (Nat.cast_nonneg l)).trans hlL
  -- Define label-dependent objects on the label space Ξ = T2 L → Label (T2 L)
  let F_of (ω : HubbardPlane.T2 L → Label (HubbardPlane.T2 L)) (X : Finset (HubbardPlane.T2 L)) : ℂ :=
    ampl (cellIdx l v) X ω (f X)
  let S_of (ω : HubbardPlane.T2 L → Label (HubbardPlane.T2 L)) : ℝ :=
    ∑ X : Finset (HubbardPlane.T2 L), ‖F_of ω X‖ ^ 2
  let χ_of (ω : HubbardPlane.T2 L → Label (HubbardPlane.T2 L)) (i : Fin nW) (z : Fin Dim.d2.toNat → ℤ) : Fin 2 → ℂ :=
    HubbardPlane.cbar l v ω (fun j => center i j + (z j : ZMod L))
  let Γ_of (ω : HubbardPlane.T2 L → Label (HubbardPlane.T2 L)) (i : Fin nW) :=
    windowGamma .d2 sg (F_of ω) (HubbardPlane.cbar l v ω) (center i) (η i)
      (liftTorusBox .d2 L (center i) (Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i)))
  let Γ_raw (ω : HubbardPlane.T2 L → Label (HubbardPlane.T2 L)) (i : Fin nW) :=
    windowGammaRaw .d2 sg (F_of ω) (HubbardPlane.cbar l v ω) (center i) (η i)
      (liftTorusBox .d2 L (center i) (Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i)))
  have hnegE_le : (∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p) ≤
      (1 + δ) * (fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2)) := by
    have h1 := (abs_le.mp (hF μ s₀ hμ0 hμ_F' hs₀ hs1 hs2).2).2
    linarith
  have hnegE_nn : 0 ≤ ∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p :=
    integral_nonneg fun _ => le_max_left _ _
  -- Per-label pointwise properties & inequality
  have hF_supp : ∀ ω X, X.card ≠ h → F_of ω X = 0 := by
    intro ω X hX
    have hset_all : ∀ η : TJConf _, (∀ y, η y = none ↔ y ∈ X) → (holes η).card = X.card :=
      fun η hη => congrArg Finset.card (by ext x; simp [holes, hη])
    have hf0 : f X = 0 := by
      funext σ
      change holeVec φ X σ = 0
      unfold holeVec
      split_ifs with hd
      · refine hφ_supp _ ?_
        dsimp only
        intro hEq
        exact hX ((hset_all _ (fun y => by split_ifs with hy <;> [exact iff_of_true rfl hy; exact iff_of_false (by simp) hy])).symm.trans hEq)
      · rfl
    dsimp only [F_of, ampl]
    simp [hf0]
  have hΓ_all : ∀ ω i,
      (∀ x ∈ liftTorusBox .d2 L (center i) (Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i)),
        ∑ a : Fin 2, ‖χ_of ω i x a‖ ^ 2 = 1) ∧
      IsAdmissibleGamma _ (χ_of ω i) (Γ_of ω i) ∧
      ((S_of ω : ℂ) • Γ_of ω i = Γ_raw ω i) ∧
      (S_of ω * (Γ_of ω i).trace.re =
        ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) := by
    intro ω i
    have hp := windowGamma_props .d2 hε (hside i).1 (hside i).2.2 sg hsg (F_of ω)
      (HubbardPlane.cbar l v ω) (cbar_norm_sq_sum_2d l v ω) Ω (center i) (η i)
      (hη01 i) (hηsupp i)
    exact ⟨fun _ _ => cbar_norm_sq_sum_2d l v ω _, hp.1, hp.2.1, hp.2.2.2⟩
  have htr_le_h : ∀ ω, ∑ i : Fin nW, (Γ_of ω i).trace.re ≤ (h : ℝ) := by
    intro ω
    by_cases hS0 : S_of ω = 0
    · have hz : ∀ i : Fin nW, (Γ_of ω i).trace.re = 0 := fun i => by
        change (windowGamma .d2 sg (F_of ω) (HubbardPlane.cbar l v ω) (center i) (η i) _).trace.re = 0
        unfold windowGamma
        have hS0' : (∑ X : Finset (Site Dim.d2.toNat L), ‖F_of ω X‖ ^ 2) = 0 := hS0
        simp only [hS0', ↓reduceIte, Matrix.trace_zero, Complex.zero_re]
      simp [hz]
    · have hSpos : 0 < S_of ω := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hS0)
      have hmul : S_of ω * ∑ i : Fin nW, (Γ_of ω i).trace.re =
          ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [Finset.mul_sum]
        simp_rw [fun i => (hΓ_all ω i).2.2.2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, hηsq x, one_mul]
      have hle : S_of ω * ∑ i : Fin nW, (Γ_of ω i).trace.re ≤ S_of ω * (h : ℝ) := by
        rw [hmul, mul_comm (S_of ω) (h : ℝ), ← sum_amp_sq_eq_h_mul sg hsg.1 h (F_of ω) (hF_supp ω)]
        exact Finset.sum_le_sum fun Y _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ω) fun _ _ _ => sq_nonneg _
      exact le_of_mul_le_mul_left hle hSpos
  -- Per-label retained excess inequality
  have hpoint : ∀ ω : HubbardPlane.T2 L → Label (HubbardPlane.T2 L),
      μ * (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) -
        (1 + 3 * δ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * S_of ω +
        S_of ω * ∑ i : Fin nW, excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ≤
      (1 + δ) * (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
        (1 + δ) * K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
        (1 + δ) * D₁ * HubbardPlane.energyC l s₀ v κ sg f ω +
        ((1 + δ) * K * δ + 2 * δ) * ε ^ 2 *
          (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        Q₀ * ε ^ 2 * (∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) := by
    intro ω
    have hS_ex : ∀ i : Fin nW,
        S_of ω * excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) =
        formQ .d2 (thetaVal .d2) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i) -
          μ * (∑ Y, ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) +
          S_of ω * (((Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i)).card : ℝ) *
            ∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p) := by
      intro i
      have hcard_i : ((liftTorusBox .d2 L (center i) (Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i))).card : ℝ) =
          ((Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i)).card : ℝ) :=
        Nat.cast_inj.mpr (liftTorusBox_props .d2 hε (hside i).1 (hside i).2.2 (center i) Ω).2.2.2.2.2
      unfold excessX
      rw [mul_add, mul_sub, ← formQ_smul_real, (hΓ_all ω i).2.2.1, mul_left_comm (S_of ω) μ,
        (hΓ_all ω i).2.2.2, hcard_i]
    have hsum_ex :
        μ * (∑ Y, ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) -
          (1 + 3 * δ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * S_of ω +
          S_of ω * ∑ i : Fin nW, excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ≤
        ∑ i : Fin nW, ∑ Y : Finset (HubbardPlane.T2 L),
          HubbardPlane.torQbar δ n₀ s₀ (HubbardPlane.cbar l v ω)
            (fun x => (η i x : ℂ) • if x ∈ Ω then fun a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x else 0) := by
      have hS_sum : S_of ω * ∑ i : Fin nW, excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) =
          (∑ i : Fin nW, formQ .d2 (thetaVal .d2) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i)) -
          μ * (∑ i : Fin nW, ∑ Y, ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) +
          S_of ω * ((∑ i : Fin nW, ((Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i)).card : ℝ)) *
            ∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p) := by
        rw [Finset.mul_sum]
        simp_rw [hS_ex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hS_sum]
      have htr_tot : ∑ i : Fin nW, ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ω,
          η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2 =
          ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, hηsq x, one_mul]
      rw [htr_tot]
      have hvol_le : S_of ω * ((∑ i : Fin nW,
            ((Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i)).card : ℝ)) *
            ∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p) ≤
          (1 + 3 * δ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * S_of ω := by
        have hSnn : 0 ≤ S_of ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hL1nn : 0 ≤ fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) := by
          unfold fermiL1 unitBallVol Dim.toReal; positivity
        have h1 : (∑ i : Fin nW, ((Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i)).card : ℝ)) *
            ∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p ≤
            ((1 + δ) * (Ω.card : ℝ)) * ((1 + δ) * (fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2))) :=
          mul_le_mul hΩcov hnegE_le hnegE_nn (by positivity)
        have h2 : (1 + δ) * (1 + δ) ≤ 1 + 3 * δ := by nlinarith only [hδ, hδ1]
        have h3 := mul_le_mul_of_nonneg_left h1 hSnn
        have h4 : S_of ω * (((1 + δ) * (Ω.card : ℝ)) *
            ((1 + δ) * (fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2)))) ≤
            (1 + 3 * δ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * S_of ω := by
          have : S_of ω * (((1 + δ) * (Ω.card : ℝ)) *
              ((1 + δ) * (fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2)))) =
              (1 + δ) * (1 + δ) * (fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * S_of ω) := by
            ring
          rw [this]
          have hnn_rhs : 0 ≤ fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) * S_of ω :=
            mul_nonneg (mul_nonneg hL1nn (Nat.cast_nonneg _)) hSnn
          have := mul_le_mul_of_nonneg_right h2 hnn_rhs
          linarith only [this]
        exact h3.trans h4
      have hform_le : ∑ i : Fin nW, formQ .d2 (thetaVal .d2) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i) ≤
          ∑ i : Fin nW, ∑ Y : Finset (HubbardPlane.T2 L),
            HubbardPlane.torQbar δ n₀ s₀ (HubbardPlane.cbar l v ω)
              (fun x => (η i x : ℂ) • if x ∈ Ω then fun a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x else 0) :=
        Finset.sum_le_sum fun i _ => formQ_windowGammaRaw_le_d2 hδ hδ8 hε (hside i).1 (hside i).2.2
          n₀ s₀ sg (F_of ω) (HubbardPlane.cbar l v ω) (cbar_norm_sq_sum_2d l v ω) Ω (center i)
          (η i) (hηsupp i) (hML_win i)
      linarith
    -- IMS bound over windows
    have hIMS : ∑ i : Fin nW, ∑ Y : Finset (HubbardPlane.T2 L),
          HubbardPlane.torQbar δ n₀ s₀ (HubbardPlane.cbar l v ω)
            (fun x => (η i x : ℂ) • if x ∈ Ω then fun a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x else 0) ≤
        (∑ Y : Finset (HubbardPlane.T2 L), HubbardPlane.torQbar δ n₀ s₀ (HubbardPlane.cbar l v ω)
          (fun x => if x ∈ Ω then fun a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x else 0)) +
        2 * δ * ε ^ 2 * ∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun Y _ => ?_
      let GY : HubbardPlane.T2 L → Fin 2 → ℂ := fun x =>
        if x ∈ Ω then fun a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x else 0
      have hsqGY : ∑ x, HubbardTexture.sq2 (GY x) ≤ ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        dsimp only [GY]; split_ifs
        · simp only [HubbardTexture.sq2, norm_mul, mul_pow, ← Finset.sum_mul,
            cbar_norm_sq_sum_2d, one_mul, le_rfl]
        · simp [HubbardTexture.sq2]
      have hstep_adj : ∀ (x : HubbardPlane.T2 L) (a : Fin 2),
          ∑ i : Fin nW, (η i (x + Pi.single a (1 : ZMod L)) - η i x) ^ 2 ≤ δ * ε ^ 2 := by
        intro x a
        have h1ne0 : (1 : ZMod L) ≠ 0 := by
          intro h1
          have := (ZMod.natCast_eq_zero_iff 1 L).mp (by simpa using h1)
          have := Nat.le_of_dvd one_pos this; omega
        have hadj : (torusGraph 2 L).Adj x (x + Pi.single a (1 : ZMod L)) := by
          refine ⟨?_, a, Or.inl rfl⟩
          intro heq
          have := congrFun heq a
          simp [Pi.add_apply, Pi.single_eq_same] at this
          exact h1ne0 this
        simpa only [sub_sq_comm] using hηgrad x _ hadj
      unfold HubbardPlane.torQbar
      rw [Finset.sum_comm]
      have ha_le : ∀ a : Fin 2,
          ∑ i : Fin nW, HubbardPlane.scaleAvg n₀ s₀
            (HubbardPlane.torQ δ (HubbardPlane.cbar l v ω) (fun x => (η i x : ℂ) • GY x) a) ≤
          HubbardPlane.scaleAvg n₀ s₀ (HubbardPlane.torQ δ (HubbardPlane.cbar l v ω) GY a) +
            δ * ε ^ 2 * ∑ x, HubbardTexture.sq2 (GY x) := by
        intro a
        have haff := HubbardPlane.scaleAvg_affine n₀ s₀ hn₀ hs₀
          (HubbardPlane.torQ δ (HubbardPlane.cbar l v ω) GY a) 1 (δ * ε ^ 2 * ∑ x, HubbardTexture.sq2 (GY x))
        rw [one_mul] at haff
        rw [← haff, ← HubbardPlane.scaleAvg_sum]
        refine HubbardPlane.scaleAvg_mono n₀ s₀ fun s hs _ => ?_
        rw [one_mul]
        exact window_ims_2d δ (HubbardPlane.cbar l v ω) GY
          (fun x => unit_ip_of_sum_norm_sq (cbar_norm_sq_sum_2d l v ω x))
          η hηsq hstep_adj a s (hs₀.trans hs)
      refine (Finset.sum_le_sum fun a _ => ha_le a).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have := mul_le_mul_of_nonneg_left hsqGY (by positivity : 0 ≤ 2 * δ * ε ^ 2)
      linarith
    -- Cutoff 1_Ω → all of Λ via torQbar_add_le
    have hcut : ∑ Y : Finset (HubbardPlane.T2 L),
          HubbardPlane.torQbar δ n₀ s₀ (HubbardPlane.cbar l v ω)
            (fun x => if x ∈ Ω then fun a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x else 0) ≤
        (1 + δ) * (∑ Y : Finset (HubbardPlane.T2 L), HubbardPlane.torQbar δ n₀ s₀ (HubbardPlane.cbar l v ω)
            (fun x a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x)) +
        8 * (1 + 1 / δ) * A * ε ^ 2 * ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun Y _ => ?_
      have h1 := HubbardPlane.torQbar_add_le δ n₀ s₀ hn₀ hs₀ (HubbardPlane.cbar l v ω)
        (fun x a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x)
        (fun x => if x ∈ Ω then 0 else fun a => HubbardPlane.cbar l v ω x a * (-amp sg (F_of ω) Y x))
        (fun x => unit_ip_of_sum_norm_sq (cbar_norm_sq_sum_2d l v ω x)) hδ
      have h2 : (fun x => (fun a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x) +
          (if x ∈ Ω then 0 else fun a => HubbardPlane.cbar l v ω x a * (-amp sg (F_of ω) Y x))) =
          fun x => if x ∈ Ω then fun a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x else 0 := by
        funext x a; by_cases hx : x ∈ Ω <;> simp [hx]
      have h3 : ∑ x, HubbardPlane.sq2 (if x ∈ Ω then 0 else fun a => HubbardPlane.cbar l v ω x a * (-amp sg (F_of ω) Y x)) =
          ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ Ω)]
        have e1 : ∑ x ∈ Finset.univ.filter (fun x => x ∈ Ω),
            HubbardPlane.sq2 (if x ∈ Ω then 0 else fun a => HubbardPlane.cbar l v ω x a * (-amp sg (F_of ω) Y x)) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2, HubbardPlane.sq2]
        rw [e1, zero_add]
        refine Finset.sum_congr (by ext x; simp) fun x hx => ?_
        have hx' : x ∉ Ω := by simpa using hx
        rw [ite_eq_right hx']
        simp only [HubbardPlane.sq2, norm_mul, norm_neg, mul_pow, ← Finset.sum_mul,
          cbar_norm_sq_sum_2d, one_mul]
      rw [h2, h3] at h1
      have hDT : (1 + 1 / δ) * (8 / (s₀ : ℝ) ^ 2) ≤ 8 * (1 + 1 / δ) * A * ε ^ 2 := by
        have : 8 / (s₀ : ℝ) ^ 2 = 8 * (1 / (s₀ : ℝ) ^ 2) := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_left hsA (by positivity : 0 ≤ 8 * (1 + 1 / δ))
        linarith
      have htc_nn : 0 ≤ ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have := mul_le_mul_of_nonneg_right hDT htc_nn
      linarith
    -- One-body bound via HubbardPlane.one_body
    have hamp_eq : ∀ Y : Finset (HubbardPlane.T2 L),
        amp sg (F_of ω) Y = amplAt l v Y (amp sg f Y) ω := by
      intro Y; funext x
      unfold amplAt amp
      by_cases hx : x ∈ Y
      · simp [hx, ampl]
      · simp only [ite_eq_right hx, smul_eq_mul, F_of, ampl, Pi.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by ring
    have hflip_zero : ∀ Y x, HubbardPlane.Flipped l v ω x → amp sg (F_of ω) Y x = 0 := by
      intro Y x hx
      rw [hamp_eq Y]
      unfold amplAt ampl
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hbad : ¬(ω (cellIdx l v x)).2 ⊆
          cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) := by
        intro hsub
        exact (Finset.mem_filter.mp (hsub hx)).2.2 (Finset.mem_insert_self x Y)
      have hz : (∏ i, cellVec (cellSites (cellIdx l v) (insert x Y) i) (ω i) σ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (cellIdx l v x)) (by simp [cellVec, hbad])
      simp [hz]
    have hOB : ∑ Y : Finset (HubbardPlane.T2 L),
          HubbardPlane.torQbar δ n₀ s₀ (HubbardPlane.cbar l v ω)
            (fun x a => HubbardPlane.cbar l v ω x a * amp sg (F_of ω) Y x) ≤
        (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
          K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
          K * δ * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) +
          D₁ * HubbardPlane.energyC l s₀ v κ sg f ω := by
      have hY := fun Y : Finset (HubbardPlane.T2 L) =>
        (hone ε κ w_b β₁ s₀ l L v Y ω (amp sg (F_of ω) Y) (HubbardPlane.nAmp l v Y (amp sg f Y) ω)
          hε hD₁ε2 hs₀ hsA hL3s0 hκ hκδ hlD₁ hlL₁ hls₀ hwl hw_b hβ₁ hβ₁s
          (hflip_zero Y) (HubbardPlane.nAmp_flipped l v Y (amp sg f Y) ω)).2
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun Y _ => hY Y
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      have hA_eq : ∑ Y, (HubbardPlane.freeE l v ω (amp sg (F_of ω) Y) -
          (1 - δ) * HubbardPlane.kap0 * HubbardPlane.dipE b l v Y ω (amp sg (F_of ω) Y) +
          HubbardPlane.alpha0 * HubbardPlane.jumpSum κ l v Y ω (amp sg (F_of ω) Y)
            (HubbardPlane.nAmp l v Y (amp sg f Y) ω)) = HubbardPlane.energyA b l v δ κ sg f ω := by
        unfold HubbardPlane.energyA; exact Finset.sum_congr rfl fun Y _ => by rw [hamp_eq Y]
      have hB_eq : ∑ Y, (w_b * HubbardPlane.weakSum κ l v Y ω (amp sg (F_of ω) Y) +
          β₁ * HubbardPlane.markSum b κ l v Y ω (amp sg (F_of ω) Y)) =
          HubbardPlane.energyB b l v κ w_b β₁ sg f ω := by
        unfold HubbardPlane.energyB; exact Finset.sum_congr rfl fun Y _ => by rw [hamp_eq Y]
      rw [hA_eq] at hsum
      have hsplitB : ∑ Y, (w_b * HubbardPlane.weakSum κ l v Y ω (amp sg (F_of ω) Y) +
          β₁ * HubbardPlane.markSum b κ l v Y ω (amp sg (F_of ω) Y) +
          ε ^ 2 * ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) =
          HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
          ε ^ 2 * ∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hB_eq]
      rw [hsplitB] at hsum
      have hC_eq : ∑ Y, (HubbardPlane.rawSize l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) / ((s₀ : ℝ) * l) +
          HubbardPlane.rawFree l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) +
          HubbardPlane.rawWeak κ l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) / l) =
          HubbardPlane.energyC l s₀ v κ sg f ω := rfl
      rw [hC_eq] at hsum
      linarith
    have hsplitH : ∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 =
        (∑ Y, ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun Y _ => (Finset.sum_add_sum_compl Ω _).symm
    have hμTc : μ * ∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 ≤
        M₀ * ε ^ 2 * ∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hμM (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1δ_OB := mul_le_mul_of_nonneg_left hOB (by positivity : 0 ≤ 1 + δ)
    have h1δ_exp : (1 + δ) * ((1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
          K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
          K * δ * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) +
          D₁ * HubbardPlane.energyC l s₀ v κ sg f ω) +
        2 * δ * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) =
        (1 + δ) * (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
        (1 + δ) * K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
        (1 + δ) * D₁ * HubbardPlane.energyC l s₀ v κ sg f ω +
        ((1 + δ) * K * δ + 2 * δ) * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) := by ring
    have hQ₀_T : Q₀ * ε ^ 2 * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) =
        8 * (1 + 1 / δ) * A * ε ^ 2 * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        M₀ * ε ^ 2 * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) := by dsimp only [Q₀]; ring
    have hμ_split : μ * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) =
        μ * (∑ Y, ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        μ * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) := by rw [hsplitH, mul_add]
    linarith only [hsum_ex, hIMS, hcut, h1δ_OB, h1δ_exp, hQ₀_T, hμ_split, hμTc]
  -- Integrate hpoint over ω w.r.t. allMeasure
  have hmass_int : Integrable (fun ω => ∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)
      (allMeasure (HubbardPlane.T2 L) (HubbardPlane.T2 L)) ∧
      (∫ ω, (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) ∂allMeasure _ _) = (h : ℝ) := by
    rw [← hhole_eq]
    unfold holeSum
    have h1 : ∀ Y x, Integrable (fun ω => ‖amp sg (F_of ω) Y x‖ ^ 2) (allMeasure _ _) ∧
        (∫ ω, ‖amp sg (F_of ω) Y x‖ ^ 2 ∂allMeasure _ _) = sqn (amp sg f Y x) := by
      intro Y x
      have heq : ∀ ω, amp sg (F_of ω) Y x = ampl (cellIdx l v) (insert x Y) ω (amp sg f Y x) := by
        intro ω; unfold amp
        by_cases hx : x ∈ Y
        · simp [hx, ampl]
        · simp only [ite_eq_right hx, smul_eq_mul, F_of, ampl, Pi.smul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [heq]
      refine integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x) ?_
      intro σ hσ; unfold amp; by_cases hx : x ∈ Y
      · simp [hx]
      · simp only [ite_eq_right hx, Pi.smul_apply, hf_dummy (insert x Y) σ hσ, smul_zero]
    refine ⟨integrable_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1, ?_⟩
    rw [integral_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [integral_finsetSum _ fun x _ => (h1 Y x).1]
    exact Finset.sum_congr rfl fun x _ => (h1 Y x).2
  have hS_int : Integrable S_of (allMeasure (HubbardPlane.T2 L) (HubbardPlane.T2 L)) ∧
      (∫ ω, S_of ω ∂allMeasure _ _) = 1 := by
    rw [← hS_int_eq]
    have h1 : ∀ X, Integrable (fun ω => ‖F_of ω X‖ ^ 2) (allMeasure _ _) ∧
        (∫ ω, ‖F_of ω X‖ ^ 2 ∂allMeasure _ _) = sqn (f X) :=
      fun X => integral_ampl (cellIdx l v) X (f X) (hf_dummy X)
    refine ⟨integrable_finsetSum _ fun X _ => (h1 X).1, ?_⟩
    rw [integral_finsetSum _ fun X _ => (h1 X).1]
    exact Finset.sum_congr rfl fun X _ => (h1 X).2
  have hΩ_int : Integrable (fun ω => ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2)
      (allMeasure (HubbardPlane.T2 L) (HubbardPlane.T2 L)) ∧
      (∫ ω, (∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) ∂allMeasure _ _) =
        ∑ x ∈ Ω, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    rw [← hΩ_vac]
    have h1 : ∀ Y x, Integrable (fun ω => ‖amp sg (F_of ω) Y x‖ ^ 2) (allMeasure _ _) ∧
        (∫ ω, ‖amp sg (F_of ω) Y x‖ ^ 2 ∂allMeasure _ _) = sqn (amp sg f Y x) := by
      intro Y x
      have heq : ∀ ω, amp sg (F_of ω) Y x = ampl (cellIdx l v) (insert x Y) ω (amp sg f Y x) := by
        intro ω; unfold amp
        by_cases hx : x ∈ Y
        · simp [hx, ampl]
        · simp only [ite_eq_right hx, smul_eq_mul, F_of, ampl, Pi.smul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [heq]
      refine integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x) ?_
      intro σ hσ; unfold amp; by_cases hx : x ∈ Y
      · simp [hx]
      · simp only [ite_eq_right hx, Pi.smul_apply, hf_dummy (insert x Y) σ hσ, smul_zero]
    refine ⟨integrable_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1, ?_⟩
    rw [integral_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [integral_finsetSum _ fun x _ => (h1 Y x).1]
    exact Finset.sum_congr rfl fun x _ => (h1 Y x).2
  have hΩc_int : Integrable (fun ω => ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2)
      (allMeasure (HubbardPlane.T2 L) (HubbardPlane.T2 L)) ∧
      (∫ ω, (∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) ∂allMeasure _ _) =
        ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    rw [← hΩc_vac]
    have h1 : ∀ Y x, Integrable (fun ω => ‖amp sg (F_of ω) Y x‖ ^ 2) (allMeasure _ _) ∧
        (∫ ω, ‖amp sg (F_of ω) Y x‖ ^ 2 ∂allMeasure _ _) = sqn (amp sg f Y x) := by
      intro Y x
      have heq : ∀ ω, amp sg (F_of ω) Y x = ampl (cellIdx l v) (insert x Y) ω (amp sg f Y x) := by
        intro ω; unfold amp
        by_cases hx : x ∈ Y
        · simp [hx, ampl]
        · simp only [ite_eq_right hx, smul_eq_mul, F_of, ampl, Pi.smul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [heq]
      refine integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x) ?_
      intro σ hσ; unfold amp; by_cases hx : x ∈ Y
      · simp [hx]
      · simp only [ite_eq_right hx, Pi.smul_apply, hf_dummy (insert x Y) σ hσ, smul_zero]
    refine ⟨integrable_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1, ?_⟩
    rw [integral_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [integral_finsetSum _ fun x _ => (h1 Y x).1]
    exact Finset.sum_congr rfl fun x _ => (h1 Y x).2
  have hSex_int : Integrable (fun ω => S_of ω * ∑ i : Fin nW, excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i))
      (allMeasure (HubbardPlane.T2 L) (HubbardPlane.T2 L)) := by
    have heq : (fun ω => S_of ω * ∑ i : Fin nW, excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i)) =
        fun ω => (∑ i : Fin nW, formQ .d2 (thetaVal .d2) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i)) -
          μ * (∑ Y, ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) +
          ((∑ i : Fin nW, ((liftTorusBox .d2 L (center i) (Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i))).card : ℝ)) *
            ∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p) * S_of ω := by
      funext ω
      rw [Finset.mul_sum]
      have hterm : ∀ i : Fin nW,
          S_of ω * excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) =
          formQ .d2 (thetaVal .d2) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i) -
            μ * (∑ Y, ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) +
            S_of ω * (((liftTorusBox .d2 L (center i) (Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i))).card : ℝ) *
              ∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p) := fun i => by
        unfold excessX
        rw [mul_add, mul_sub, ← formQ_smul_real, (hΓ_all ω i).2.2.1, mul_left_comm (S_of ω) μ,
          (hΓ_all ω i).2.2.2]
      have hS_sum : ∑ i : Fin nW, S_of ω * excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) =
          (∑ i : Fin nW, formQ .d2 (thetaVal .d2) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i)) -
          μ * (∑ i : Fin nW, ∑ Y, ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) +
          S_of ω * ((∑ i : Fin nW, ((liftTorusBox .d2 L (center i) (Ω ∩ windowBox .d2 L (1 / ε) (side i * ε) (center i))).card : ℝ)) *
            ∫ p : TorMom Dim.d2.toNat, negPartE .d2 n₀ s₀ μ p) := by
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hS_sum]
      have htr : ∑ i : Fin nW, ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ω,
          η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2 =
          ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, hηsq x, one_mul]
      rw [htr]; ring
    rw [heq]
    refine ((integrable_finsetSum _ fun i _ =>
      measurable_formQ_windowGammaRaw .d2 n₀ s₀ (cellIdx l v) sg f (center i) (η i) _).sub
      (hΩ_int.1.const_mul μ)).add (hS_int.1.const_mul _)
  let cV : ℝ := (1 + 3 * δ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ)
  have hI_lhs : (∫ ω, (μ * (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) -
        cV * S_of ω +
        S_of ω * ∑ i : Fin nW, excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i)) ∂allMeasure _ _) =
      μ * (h : ℝ) - cV +
        ∫ ω, S_of ω * ∑ i : Fin nW, excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ∂allMeasure _ _ := by
    have h1 : Integrable (fun ω => μ * ∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)
        (allMeasure _ _) := hmass_int.1.const_mul μ
    have h2 : Integrable (fun ω => cV * S_of ω) (allMeasure _ _) := hS_int.1.const_mul cV
    have h12 : Integrable (fun ω => μ * ∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 - cV * S_of ω)
        (allMeasure _ _) := h1.sub h2
    rw [integral_add h12 hSex_int, integral_sub h1 h2, integral_const_mul, integral_const_mul,
      hmass_int.2, hS_int.2, mul_one]
  have hI_rhs : (∫ ω, ((1 + δ) * (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
        (1 + δ) * K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
        (1 + δ) * D₁ * HubbardPlane.energyC l s₀ v κ sg f ω +
        ((1 + δ) * K * δ + 2 * δ) * ε ^ 2 *
          (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        Q₀ * ε ^ 2 * (∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2)) ∂allMeasure _ _) =
      (1 + δ) * (1 + K * δ) * (∫ ω, HubbardPlane.energyA b l v δ κ sg f ω ∂allMeasure _ _) +
        (1 + δ) * K * δ * (∫ ω, HubbardPlane.energyB b l v κ w_b β₁ sg f ω ∂allMeasure _ _) +
        (1 + δ) * D₁ * (∫ ω, HubbardPlane.energyC l s₀ v κ sg f ω ∂allMeasure _ _) +
        ((1 + δ) * K * δ + 2 * δ) * ε ^ 2 * (h : ℝ) +
        Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    have ha : Integrable (fun ω => (1 + δ) * (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω) (allMeasure _ _) :=
      hIA.const_mul _
    have hb' : Integrable (fun ω => (1 + δ) * K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω) (allMeasure _ _) :=
      hIB.const_mul _
    have hc' : Integrable (fun ω => (1 + δ) * D₁ * HubbardPlane.energyC l s₀ v κ sg f ω) (allMeasure _ _) :=
      hIC.const_mul _
    have hd' : Integrable (fun ω => ((1 + δ) * K * δ + 2 * δ) * ε ^ 2 *
        (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)) (allMeasure _ _) :=
      hmass_int.1.const_mul _
    have he' : Integrable (fun ω => Q₀ * ε ^ 2 *
        (∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2)) (allMeasure _ _) :=
      hΩc_int.1.const_mul _
    have hab : Integrable (fun ω => (1 + δ) * (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
        (1 + δ) * K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω) (allMeasure _ _) := ha.add hb'
    have habc : Integrable (fun ω => (1 + δ) * (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
        (1 + δ) * K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
        (1 + δ) * D₁ * HubbardPlane.energyC l s₀ v κ sg f ω) (allMeasure _ _) := hab.add hc'
    have habcd : Integrable (fun ω => (1 + δ) * (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
        (1 + δ) * K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
        (1 + δ) * D₁ * HubbardPlane.energyC l s₀ v κ sg f ω +
        ((1 + δ) * K * δ + 2 * δ) * ε ^ 2 *
          (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)) (allMeasure _ _) := habc.add hd'
    rw [integral_add habcd he', integral_add habc hd', integral_add hab hc', integral_add ha hb',
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hmass_int.2, hΩc_int.2]
  have hint_lhs : Integrable (fun ω =>
      μ * (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) -
        cV * S_of ω +
        S_of ω * ∑ i : Fin nW, excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i))
      (allMeasure (HubbardPlane.T2 L) (HubbardPlane.T2 L)) :=
    ((hmass_int.1.const_mul μ).sub (hS_int.1.const_mul cV)).add hSex_int
  have hint_rhs : Integrable (fun ω =>
      (1 + δ) * (1 + K * δ) * HubbardPlane.energyA b l v δ κ sg f ω +
        (1 + δ) * K * δ * HubbardPlane.energyB b l v κ w_b β₁ sg f ω +
        (1 + δ) * D₁ * HubbardPlane.energyC l s₀ v κ sg f ω +
        ((1 + δ) * K * δ + 2 * δ) * ε ^ 2 *
          (∑ Y : Finset (HubbardPlane.T2 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        Q₀ * ε ^ 2 * (∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2))
      (allMeasure (HubbardPlane.T2 L) (HubbardPlane.T2 L)) :=
    ((((hIA.const_mul _).add (hIB.const_mul _)).add (hIC.const_mul _)).add
      (hmass_int.1.const_mul _)).add (hΩc_int.1.const_mul _)
  have hI := integral_mono hint_lhs hint_rhs hpoint
  rw [hI_lhs, hI_rhs] at hI
  -- Apply bracket_average bounds hEA, hEB, hEC
  rw [hkin_eq, hhole_eq] at hEA hEB hEC
  have hK_nn : 0 ≤ kin (stdSign (Site 2 L)) (torusGraph 2 L) φ := by
    rw [← hkin_eq]; unfold kinSum sqn
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR1 : (1 + δ) * (1 + K * δ) * ∫ ω, HubbardPlane.energyA b l v δ κ sg f ω ∂allMeasure _ _ ≤
      (1 + δ) * (1 + K * δ) * ((1 + C₂ * δ) * kin (stdSign (Site 2 L)) (torusGraph 2 L) φ +
        C₂ * δ * ε ^ 2 * (h : ℝ)) :=
    mul_le_mul_of_nonneg_left hEA (by positivity)
  have hR2 : (1 + δ) * K * δ * ∫ ω, HubbardPlane.energyB b l v κ w_b β₁ sg f ω ∂allMeasure _ _ ≤
      (1 + δ) * K * (C₂ * δ * (kin (stdSign (Site 2 L)) (torusGraph 2 L) φ + ε ^ 2 * (h : ℝ))) := by
    have : (1 + δ) * K * δ * ∫ ω, HubbardPlane.energyB b l v κ w_b β₁ sg f ω ∂allMeasure _ _ =
        (1 + δ) * K * (δ * ∫ ω, HubbardPlane.energyB b l v κ w_b β₁ sg f ω ∂allMeasure _ _) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hEB (by positivity)
  have hR3 : (1 + δ) * D₁ * ∫ ω, HubbardPlane.energyC l s₀ v κ sg f ω ∂allMeasure _ _ ≤
      (1 + δ) * (C₂ * δ * (kin (stdSign (Site 2 L)) (torusGraph 2 L) φ + ε ^ 2 * (h : ℝ))) := by
    have hIC_nn : 0 ≤ ∫ ω, HubbardPlane.energyC l s₀ v κ sg f ω ∂allMeasure _ _ := by
      refine integral_nonneg fun ω => Finset.sum_nonneg fun Y _ => ?_
      have h1 : 0 ≤ HubbardPlane.rawSize l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have h2 : 0 ≤ HubbardPlane.rawFree l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs <;> positivity
      have h3 : 0 ≤ HubbardPlane.rawWeak κ l v Y ω (HubbardPlane.nAmp l v Y (amp sg f Y) ω) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs <;> positivity
      exact add_nonneg (add_nonneg (div_nonneg h1 (by positivity)) h2) (div_nonneg h3 (by positivity))
    have hD1_le : D₁ ≤ D_br := le_trans (by linarith) (le_max_left _ _)
    calc (1 + δ) * D₁ * ∫ ω, HubbardPlane.energyC l s₀ v κ sg f ω ∂allMeasure _ _
        ≤ (1 + δ) * (D_br * ∫ ω, HubbardPlane.energyC l s₀ v κ sg f ω ∂allMeasure _ _) := by
          have := mul_le_mul_of_nonneg_right hD1_le hIC_nn
          have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 1 + δ)
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hEC (by positivity)
  -- Combine kinetic and error coefficients
  have hcK : (1 + δ) * (1 + K * δ) * (1 + C₂ * δ) + (1 + δ) * K * C₂ * δ + (1 + δ) * C₂ * δ ≤
      1 + C_tot * δ := by
    have hKδ1 : K * δ ≤ 1 := by have := (lt_div_iff₀ hK0).1 hδK; linarith
    have hC₂δ1 : C₂ * δ ≤ 1 := by have := (lt_div_iff₀ hC₂0).1 hδC₂; linarith
    have h12 : (1 + δ) * (1 + K * δ) ≤ 1 + (K + 3) * δ := by nlinarith only [hδ, hδ1, hK, hKδ1]
    have h123 : (1 + δ) * (1 + K * δ) * (1 + C₂ * δ) ≤ (1 + (K + 3) * δ) * (1 + C₂ * δ) :=
      mul_le_mul_of_nonneg_right h12 (by positivity)
    have h4 : (1 + δ) * K * C₂ * δ ≤ 2 * K * C₂ * δ := by
      have : 0 ≤ K * C₂ * δ := by positivity
      nlinarith only [hδ1, this]
    have h5 : (1 + δ) * C₂ * δ ≤ 2 * C₂ * δ := by
      have : 0 ≤ C₂ * δ := by positivity
      nlinarith only [hδ1, this]
    have h6 : (K + 3) * δ * (C₂ * δ) ≤ (K + 3) * C₂ * δ := by
      have : 0 ≤ (K + 3) * C₂ * δ := by positivity
      nlinarith only [hδ1, this]
    have h7 : (K + 3 + C₂ + (K + 3) * C₂ + 2 * K * C₂ + 2 * C₂) * δ ≤ C_tot * δ := by
      refine mul_le_mul_of_nonneg_right ?_ hδ.le
      dsimp only [C_tot]; nlinarith only [hK, hC₂]
    linarith only [h123, h4, h5, h6, h7]
  have hcE : (1 + δ) * (1 + K * δ) * (C₂ * δ) + (1 + δ) * K * C₂ * δ + (1 + δ) * C₂ * δ +
      ((1 + δ) * K * δ + 2 * δ) ≤ C_tot * δ := by
    have hKδ1 : K * δ ≤ 1 := by have := (lt_div_iff₀ hK0).1 hδK; linarith
    have h12 : (1 + δ) * (1 + K * δ) ≤ 4 := by nlinarith only [hδ, hδ1, hK, hKδ1]
    have h1 : (1 + δ) * (1 + K * δ) * (C₂ * δ) ≤ 4 * C₂ * δ := by
      have : 0 ≤ C₂ * δ := by positivity
      nlinarith only [h12, this]
    have h2 : (1 + δ) * K * C₂ * δ ≤ 2 * K * C₂ * δ := by
      have : 0 ≤ K * C₂ * δ := by positivity
      nlinarith only [hδ1, this]
    have h3 : (1 + δ) * C₂ * δ ≤ 2 * C₂ * δ := by
      have : 0 ≤ C₂ * δ := by positivity
      nlinarith only [hδ1, this]
    have h4 : (1 + δ) * K * δ ≤ 2 * K * δ := by
      have : 0 ≤ K * δ := by positivity
      nlinarith only [hδ1, this]
    have h5 : (4 * C₂ + 2 * K * C₂ + 2 * C₂ + 2 * K + 2) * δ ≤ C_tot * δ := by
      refine mul_le_mul_of_nonneg_right ?_ hδ.le
      dsimp only [C_tot]; nlinarith only [hK, hC₂]
    linarith only [h1, h2, h3, h4, h5]
  -- Apply odd-L gauge bound hφ_kin
  have hodd_err : (1 + 1 / t_odd) * (Dim.d2.toReal * (Real.pi / (L : ℝ)) ^ 2) ≤ (ζ / 8) * ε ^ 2 := by
    have hCodd_le : C_odd ≤ C₁ := (le_max_right _ _).trans (le_max_right _ _)
    have hL_ge : C_odd / ε ≤ (L : ℝ) := (div_le_div_of_nonneg_right hCodd_le hε.le).trans hL
    have hCodd_gt : Real.sqrt ((1 + 1 / t_odd) * (2 * Real.pi ^ 2) / (ζ / 8)) ≤ C_odd := by
      dsimp only [C_odd]; linarith
    have hCsq : (1 + 1 / t_odd) * (2 * Real.pi ^ 2) / (ζ / 8) ≤ C_odd ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hCodd_gt 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
    have h1 : (C_odd / ε) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hL_ge 2
    rw [div_pow] at h1
    have h2 : (1 + 1 / t_odd) * (2 * Real.pi ^ 2) ≤ (ζ / 8) * C_odd ^ 2 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ζ / 8)).mp hCsq; linarith
    have h3 : (1 + 1 / t_odd) * (Dim.d2.toReal * (Real.pi / (L : ℝ)) ^ 2) =
        ((1 + 1 / t_odd) * (2 * Real.pi ^ 2)) / (L : ℝ) ^ 2 := by
      norm_num [Dim.toReal]; ring
    rw [h3, div_le_iff₀ (by positivity)]
    have h4 : (ζ / 8) * ε ^ 2 * (L : ℝ) ^ 2 ≥ (ζ / 8) * C_odd ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ζ / 8)
      have heq : ζ / 8 * (C_odd ^ 2 / ε ^ 2) * ε ^ 2 = ζ / 8 * C_odd ^ 2 := by field_simp
      have heq2 : ζ / 8 * ((L : ℝ) ^ 2) * ε ^ 2 = ζ / 8 * ε ^ 2 * (L : ℝ) ^ 2 := by ring
      have := mul_le_mul_of_nonneg_right this (sq_nonneg ε)
      linarith
    linarith
  let K_op := projectionOp (Site 2 L) * hoppingOp (torusGraph 2 L) *
    projectionOp (Site 2 L) + ((2 * Dim.d2.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
  have hKop_nn' : 0 ≤ (⟪ψ, K_op ψ⟫_ℂ).re := hKop_nn
  have hInt_final :
      μ * (h : ℝ) - (1 + ζ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) -
        ζ * ε ^ 2 * (h : ℝ) +
        ∫ ω, S_of ω * ∑ i : Fin nW, excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ∂allMeasure _ _ ≤
      (1 + ζ) * (⟪ψ, K_op ψ⟫_ℂ).re + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    have h3δ : cV ≤
        (1 + ζ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) := by
      have : 3 * δ ≤ ζ := by
        have : 3 * δ ≤ C_tot * δ := by
          have : (3 : ℝ) ≤ C_tot := by dsimp only [C_tot]; nlinarith only [hK, hC₂]
          exact mul_le_mul_of_nonneg_right this hδ.le
        linarith
      have hL1 : 0 ≤ fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) := by
        unfold fermiL1 unitBallVol Dim.toReal; positivity
      have := mul_le_mul_of_nonneg_right (show 1 + 3 * δ ≤ 1 + ζ by linarith) hL1
      dsimp only [cV]; linarith
    have hprod_le : (1 + C_tot * δ) * (1 + t_odd) ≤ 1 + ζ := by
      dsimp only [t_odd]; nlinarith only [hCtot_δ, hζ, hζ1, hC_tot, hδ]
    have herr_le : C_tot * δ + (1 + C_tot * δ) * (ζ / 8) ≤ ζ := by
      nlinarith only [hCtot_δ, hζ, hζ1, hC_tot, hδ]
    have hRHS_kin : (1 + C_tot * δ) * kin (stdSign (Site 2 L)) (torusGraph 2 L) φ +
        C_tot * δ * ε ^ 2 * (h : ℝ) ≤
        (1 + ζ) * (⟪ψ, K_op ψ⟫_ℂ).re + ζ * ε ^ 2 * (h : ℝ) := by
      have h1 : (1 + C_tot * δ) * kin (stdSign (Site 2 L)) (torusGraph 2 L) φ ≤
          (1 + C_tot * δ) * (1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re +
          (1 + C_tot * δ) * (ζ / 8) * (ε ^ 2 * (h : ℝ)) := by
        have h1a : (1 + C_tot * δ) * kin (stdSign (Site 2 L)) (torusGraph 2 L) φ ≤
            (1 + C_tot * δ) * ((1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re + (ζ / 8) * ε ^ 2 * (h : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h2 := mul_le_mul_of_nonneg_right hodd_err (Nat.cast_nonneg h)
          have hφ_kin' : kin (stdSign (Site 2 L)) (torusGraph 2 L) φ ≤
              (1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re +
              (1 + 1 / t_odd) * (Dim.d2.toReal * (Real.pi / (L : ℝ)) ^ 2) * (h : ℝ) := hφ_kin
          linarith only [hφ_kin', h2]
        have h1b : (1 + C_tot * δ) * ((1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re + (ζ / 8) * ε ^ 2 * (h : ℝ)) =
            (1 + C_tot * δ) * (1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re +
            (1 + C_tot * δ) * (ζ / 8) * (ε ^ 2 * (h : ℝ)) := by ring
        linarith only [h1a, h1b]
      have h3 := mul_le_mul_of_nonneg_right hprod_le hKop_nn'
      have h4 := mul_le_mul_of_nonneg_right herr_le (show 0 ≤ ε ^ 2 * (h : ℝ) by positivity)
      have h5 : (C_tot * δ + (1 + C_tot * δ) * (ζ / 8)) * (ε ^ 2 * (h : ℝ)) =
          C_tot * δ * ε ^ 2 * (h : ℝ) + (1 + C_tot * δ) * (ζ / 8) * (ε ^ 2 * (h : ℝ)) := by ring
      have h6 : ζ * (ε ^ 2 * (h : ℝ)) = ζ * ε ^ 2 * (h : ℝ) := by ring
      linarith only [h1, h3, h4, h5, h6]
    have hK_step : (1 + δ) * (1 + K * δ) * ((1 + C₂ * δ) * kin (stdSign (Site 2 L)) (torusGraph 2 L) φ +
          C₂ * δ * ε ^ 2 * (h : ℝ)) +
        (1 + δ) * K * (C₂ * δ * (kin (stdSign (Site 2 L)) (torusGraph 2 L) φ + ε ^ 2 * (h : ℝ))) +
        (1 + δ) * (C₂ * δ * (kin (stdSign (Site 2 L)) (torusGraph 2 L) φ + ε ^ 2 * (h : ℝ))) +
        ((1 + δ) * K * δ + 2 * δ) * ε ^ 2 * (h : ℝ) ≤
        (1 + C_tot * δ) * kin (stdSign (Site 2 L)) (torusGraph 2 L) φ + C_tot * δ * ε ^ 2 * (h : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hcK hK_nn
      have h2 := mul_le_mul_of_nonneg_right hcE (show 0 ≤ ε ^ 2 * (h : ℝ) by positivity)
      linarith only [h1, h2]
    linarith only [hI, hR1, hR2, hR3, hK_step, hRHS_kin, h3δ]
  -- Apply two_point_realize_density to extract 2 discrete labels (ω₁, ω₂) and weights (p₁, p₂)
  have hS_meas : Measurable S_of := Finset.measurable_sum _ fun X _ =>
    ((measurable_ampl_and_bound (cellIdx l v) X (f X)).1.norm).pow_const 2
  have hSA_eq : (fun ω => S_of ω * ∑ i : Fin nW, (Γ_of ω i).trace.re) =
      fun ω => ∑ Y : Finset (HubbardPlane.T2 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
    funext ω
    rw [Finset.mul_sum]
    simp_rw [fun i => (hΓ_all ω i).2.2.2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, hηsq x, one_mul]
  obtain ⟨ω₁, ω₂, p₁, p₂, hp1, hp2, hp12, hA_real, hB_real⟩ :=
    two_point_realize_density (allMeasure (HubbardPlane.T2 L) (HubbardPlane.T2 L))
      (fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _) hS_meas hS_int.1 hS_int.2
      (by rw [hSA_eq]; exact hΩ_int.1) hSex_int
  rw [hSA_eq, hΩ_int.2] at hA_real
  let ω_pair : Fin 2 → HubbardPlane.T2 L → Label (HubbardPlane.T2 L) := ![ω₁, ω₂]
  let pw : Fin 2 → ℝ := ![p₁, p₂]
  refine ⟨pw, fun k => χ_of (ω_pair k), fun k => Γ_of (ω_pair k), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> simpa [pw]
  · simp [pw, Fin.sum_univ_two, hp12]
  · intro k i; exact ⟨(hΓ_all (ω_pair k) i).1, (hΓ_all (ω_pair k) i).2.1⟩
  · intro k; exact htr_le_h (ω_pair k)
  · simpa [pw, ω_pair, Fin.sum_univ_two] using hA_real
  · have hB' : ∑ k : Fin 2, pw k * ∑ i : Fin nW, excessX .d2 n₀ s₀ μ _ (χ_of (ω_pair k) i) (Γ_of (ω_pair k) i) ≤
        ∫ ω, S_of ω * ∑ i : Fin nW, excessX .d2 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ∂allMeasure _ _ := by
      simpa [pw, ω_pair, Fin.sum_univ_two] using hB_real
    linarith

set_option maxHeartbeats 1200000 in
/-- Pure-state retained-excess lower bound for `d = 3`, given a fixed window cover. -/
private lemma retained_excess_pure_3d
    (ζ c_min c_max : ℝ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hcmin : 0 < c_min) (hcmax : c_min ≤ c_max) :
    ∃ (n₀ : ℕ) (δ_win : ℝ), 1 ≤ n₀ ∧ 0 < δ_win ∧ δ_win ≤ ζ ∧
      ∀ (η_max μ_max C_box : ℝ), 0 < η_max → 0 < μ_max → 0 < C_box →
        ∃ η_scale ε₀ C₁ Q₀ : ℝ,
          0 < η_scale ∧ η_scale ≤ η_max ∧
          0 < ε₀ ∧ c_max * ε₀ ^ 2 ≤ μ_max ∧
          0 < C₁ ∧ 0 < Q₀ ∧
          ∀ (ε μ : ℝ) (L h s₀ nW : ℕ) [NeZero L]
            (ψ : Fock (Site 3 L × Fin 2))
            (Ω : Finset (Site 3 L))
            (center : Fin nW → Site 3 L) (side : Fin nW → ℝ) (η : Fin nW → Site 3 L → ℝ),
            0 < ε → ε ≤ ε₀ → C₁ / ε ≤ (L : ℝ) →
            c_min * ε ^ 2 ≤ μ → μ ≤ c_max * ε ^ 2 →
            1 ≤ s₀ → η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) →
            Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale →
            1 ≤ h → h ≤ torusSites .d3 L →
            ψ ∈ projectedSpace (Site 3 L) →
            ψ ∈ electronSector (Site 3 L × Fin 2) (torusSites .d3 L - h) →
            ‖ψ‖ = 1 →
            (∀ i, 0 < side i ∧ side i ≤ C_box / ε ∧ side i < (L : ℝ) / 2) →
            (∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) →
            (∀ x, ∑ i, (η i x) ^ 2 = 1) →
            (∀ i x, η i x ≠ 0 → x ∈ windowBox .d3 L (1 / ε) (side i * ε) (center i)) →
            (∀ x y, (torusGraph 3 L).Adj x y → ∑ i, (η i x - η i y) ^ 2 ≤ δ_win * ε ^ 2) →
            (∑ i, ((Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i)).card : ℝ)) ≤
              (1 + δ_win) * (Ω.card : ℝ) →
            ∃ (pw : Fin 2 → ℝ)
              (χ : Fin 2 → Fin nW → (Fin 3 → ℤ) → Fin 2 → ℂ)
              (Γ : Fin 2 → (i : Fin nW) →
                let Qi := windowBox .d3 L (1 / ε) (side i * ε) (center i)
                let Ωzi := liftTorusBox .d3 L (center i) (Ω ∩ Qi)
                Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
              let Qi := fun i => windowBox .d3 L (1 / ε) (side i * ε) (center i)
              let Ωzi := fun i => liftTorusBox .d3 L (center i) (Ω ∩ Qi i)
              (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
              (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ ω i x a‖ ^ 2 = 1) ∧
                IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
              (∀ ω, ∑ i, (Γ ω i).trace.re ≤ (h : ℝ)) ∧
              (∑ ω, pw ω * ∑ i, (Γ ω i).trace.re = ∑ x ∈ Ω, (⟪ψ, emptyOp x ψ⟫_ℂ).re) ∧
              let K_op := projectionOp (Site 3 L) * hoppingOp (torusGraph 3 L) *
                projectionOp (Site 3 L) + ((2 * Dim.d3.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
              μ * (h : ℝ) - (1 + ζ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) -
                ζ * ε ^ 2 * (h : ℝ) +
                ∑ ω, pw ω * ∑ i, excessX .d3 n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) ≤
              (1 + ζ) * (⟪ψ, K_op ψ⟫_ℂ).re + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
  classical
  obtain ⟨K, hK, hone⟩ := HubbardTexture.one_body
  obtain ⟨C₂, hC₂, hbrack_raw⟩ := HubbardTexture.bracket_average
    (HubbardDoping.loopBound 3 (by norm_num)) (HubbardDoping.twoHoleBound 3 (by norm_num))
  let M₀ : ℝ := max 1 c_max
  have hM₀ : 1 ≤ M₀ := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hC₂0 : 0 < C₂ := by linarith
  let C_br2 : ℝ := 2 * C₂ + 1
  have hC_br2 : 1 ≤ C_br2 := by dsimp only [C_br2]; linarith
  let C_tot : ℝ := 100 * (K + 1) * (C_br2 + 1)
  have hC_tot : 1 ≤ C_tot := by dsimp only [C_tot]; nlinarith
  let δ : ℝ := min (ζ / (4 * C_tot)) (min (1 / (10 * K)) (min (1 / (10 * C_br2)) (min (1 / 16) c_min)))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδK : δ < 1 / K := by
    have h1 : δ ≤ 1 / (10 * K) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 1 / (10 * K) < 1 / K := by
      rw [div_lt_div_iff₀ (by positivity) hK0]; linarith
    linarith
  have hδC₂ : δ < 1 / C₂ := by
    have h1 : δ ≤ 1 / (10 * C_br2) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : 1 / (10 * C_br2) < 1 / C₂ := by
      rw [div_lt_div_iff₀ (by positivity) hC₂0]; dsimp only [C_br2]; linarith
    linarith
  have hδCbr2 : δ < 1 / C_br2 := by
    have h1 : δ ≤ 1 / (10 * C_br2) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : 1 / (10 * C_br2) < 1 / C_br2 := by
      rw [div_lt_div_iff₀ (by positivity) (by linarith)]; linarith
    linarith
  have hδ1 : δ ≤ 1 := by
    have h1 : δ ≤ 1 / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hCtot_δ : C_tot * δ ≤ ζ / 4 := by
    have h1 : δ ≤ ζ / (4 * C_tot) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hδζ : δ ≤ ζ := by
    have : δ ≤ C_tot * δ := le_mul_of_one_le_left hδ.le hC_tot
    linarith
  obtain ⟨n₀, hn₀, hone⟩ := hone δ hδ hδK
  refine ⟨n₀, δ, hn₀, hδ, hδζ, fun η_max μ_max C_box hηmax hμmax hCbox => ?_⟩
  obtain ⟨η_F, hηF, hF⟩ := HubbardFerro.Excess.fermi_rho_and_negE_asymp .d3 n₀ hn₀ hδ
  let η_scale : ℝ := min η_max (min η_F 1)
  have hηs : 0 < η_scale := lt_min hηmax (lt_min hηF one_pos)
  have hηs_max : η_scale ≤ η_max := min_le_left _ _
  have hηs_F : η_scale ≤ η_F := (min_le_right _ _).trans (min_le_left _ _)
  have hηs_1 : η_scale ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨μ_F, hμF, hF⟩ := hF η_scale hηs hηs_F
  let A : ℝ := 4 * ((2 : ℝ) ^ n₀) ^ 2 * M₀ / η_scale ^ 2
  have hA1 : 1 ≤ A := by
    dsimp only [A]
    have h2 : (1 : ℝ) ≤ ((2 : ℝ) ^ n₀) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hη2 : η_scale ^ 2 ≤ 1 := pow_le_one₀ hηs.le hηs_1
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨b, Cw, hb, hCw, κ_ob, hκ_ob, hone⟩ := hone A hA1
  obtain ⟨κ_br, hκ_br, hbrack_raw⟩ := hbrack_raw δ hδ hδC₂ b hb
  let κ : ℝ := min κ_ob (min κ_br (min 1 (δ / Cw)))
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hκ_ob' : κ ≤ κ_ob := min_le_left _ _
  have hκ_br' : κ ≤ κ_br := (min_le_right _ _).trans (min_le_left _ _)
  have hκ_1 : κ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ_Cw : Cw * κ ^ 2 ≤ δ := by
    have h1 : κ ≤ δ / Cw := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : Cw * κ ≤ δ := by have := (le_div_iff₀ hCw).mp h1; linarith
    have h3 : κ ^ 2 ≤ κ := by nlinarith
    exact (mul_le_mul_of_nonneg_left h3 hCw.le).trans h2
  obtain ⟨ε_ob, D_ob, hε_ob, hD_ob, hone⟩ := hone κ hκ hκ_ob'
  obtain ⟨l₀, C', hC', hbrack_raw⟩ := hbrack_raw κ hκ hκ_br'
  let A' : ℝ := max C' 1
  have hA'1 : 1 ≤ A' := le_max_right _ _
  have hC'A' : C' ≤ A' := le_max_left _ _
  have hA'0 : 0 < A' := by linarith
  obtain ⟨ε_sc, C_sc, hε_sc, hC_sc, hsc⟩ :=
    HubbardTexture.scale_choice (D_ob * A' + D_ob + C₂ + 2 * A') δ
      (max (max D_ob (l₀ : ℝ)) (max (4 * Cw) (8 * (b : ℝ) + 4))) (by positivity) hδ
  let t_odd : ℝ := ζ / 4
  have ht_odd : 0 < t_odd := by dsimp only [t_odd]; positivity
  let C_odd : ℝ := Real.sqrt ((1 + 1 / t_odd) * (3 * Real.pi ^ 2) / (ζ / 8)) + 1
  have hC_odd : 0 < C_odd := by dsimp only [C_odd]; positivity
  let Q₀ : ℝ := 12 * (1 + 1 / δ) * A + M₀
  have hQ₀ : 0 < Q₀ := by dsimp only [Q₀]; positivity
  let ε₀ : ℝ := min 1 (min ε_ob (min ε_sc (Real.sqrt (min μ_max μ_F / c_max))))
  have hε₀ : 0 < ε₀ := by
    have hcmax0 : 0 < c_max := lt_of_lt_of_le hcmin hcmax
    dsimp only [ε₀]; positivity
  have hε₀_μ : c_max * ε₀ ^ 2 ≤ μ_max := by
    have hcmax0 : 0 < c_max := lt_of_lt_of_le hcmin hcmax
    have h1 : ε₀ ≤ Real.sqrt (min μ_max μ_F / c_max) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : ε₀ ^ 2 ≤ min μ_max μ_F / c_max := by
      have := pow_le_pow_left₀ hε₀.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    calc c_max * ε₀ ^ 2 ≤ c_max * (min μ_max μ_F / c_max) := mul_le_mul_of_nonneg_left h2 hcmax0.le
      _ = min μ_max μ_F := mul_div_cancel₀ _ hcmax0.ne'
      _ ≤ μ_max := min_le_left _ _
  let C₁ : ℝ := max (max C_sc 4) (max (2 * C_box + 8 + 4 * η_scale / Real.sqrt c_min) C_odd)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le hC_sc ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨η_scale, ε₀, C₁, Q₀, hηs, hηs_max, hε₀, hε₀_μ, hC₁, hQ₀, ?_⟩
  intro ε μ L h s₀ nW _ ψ Ω center side η hε hεle hL hμlo hμhi hs₀ hs1 hs2 hh1 hhN hψP hψE hψ1
    hside hη01 hηsq hηsupp hηgrad hΩcov
  have hε1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
  have hε_ob' : ε ≤ ε_ob := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_sc' : ε ≤ ε_sc := hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμlo
  have hμM : μ ≤ M₀ * ε ^ 2 := hμhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hμ_F' : μ ≤ μ_F := by
    have hcmax0 : 0 < c_max := lt_of_lt_of_le hcmin hcmax
    have h1 : ε ≤ Real.sqrt (min μ_max μ_F / c_max) :=
      hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : ε ^ 2 ≤ min μ_max μ_F / c_max := by
      have := pow_le_pow_left₀ hε.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    calc μ ≤ c_max * ε ^ 2 := hμhi
      _ ≤ c_max * (min μ_max μ_F / c_max) := mul_le_mul_of_nonneg_left h2 hcmax0.le
      _ = min μ_max μ_F := mul_div_cancel₀ _ hcmax0.ne'
      _ ≤ μ_F := min_le_right _ _
  have hL3 : 3 ≤ L := by
    have h1 : (3 : ℝ) ≤ C₁ := by
      have : (4 : ℝ) ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    have h2 : (3 : ℝ) ≤ (L : ℝ) := by
      calc (3 : ℝ) ≤ C₁ := h1
        _ ≤ C₁ / ε := le_div_self hC₁.le hε hε1
        _ ≤ (L : ℝ) := hL
    exact_mod_cast h2
  -- Gauge bridge from Fock vector ψ to TJConf amplitude φ and holeVec f
  obtain ⟨φ, hφ_supp, hφ_nsq, hφ_vac, hKop_nn, hφ_kin⟩ :=
    gauge_kin_le .d3 L h hL3 hhN ψ hψP hψE hψ1 ht_odd
  let sg := (stdSign (Site 3 L)).sgn
  have hsg : IsSignRule sg := signRule_isSignRule _
  let f : Finset (Site 3 L) → Cfg (Site 3 L) → ℂ := holeVec φ
  have hf_dummy : ∀ X, Dummy X (f X) := holeVec_dummy φ
  have hhole_eq : holeSum sg f = (h : ℝ) := by
    have h1 := sum_vacProb_eq (stdSign (Site 3 L)) φ fun _ => 1
    have h2 := Split.sum_vacProb h hφ_supp
    simp only [one_mul, hφ_nsq, mul_one] at h1 h2
    exact h1.trans h2
  have hkin_eq : kinSum sg f = kin (stdSign (Site 3 L)) (torusGraph 3 L) φ :=
    (kin_eq_kinSum hL3 (stdSign (Site 3 L)) φ).symm
  have hS_int_eq : ∑ X : Finset (Site 3 L), sqn (f X) = 1 :=
    (sum_sqn_holeVec φ).trans hφ_nsq
  have hΩ_vac : ∑ Y : Finset (Site 3 L), ∑ x ∈ Ω, sqn (amp sg f Y x) =
      ∑ x ∈ Ω, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    have h1 := sum_vacProb_eq (stdSign (Site 3 L)) φ fun x => if x ∈ Ω then 1 else 0
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun x _ => hφ_vac x
  have hΩc_vac : ∑ Y : Finset (Site 3 L), ∑ x ∈ Ωᶜ, sqn (amp sg f Y x) =
      ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    have h1 := sum_vacProb_eq (stdSign (Site 3 L)) φ fun x => if x ∈ Ωᶜ then 1 else 0
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun x _ => hφ_vac x
  -- Scale bounds
  have hsA : 1 / (s₀ : ℝ) ^ 2 ≤ A * ε ^ 2 := by
    have h1 : (η_scale / 2) ^ 2 ≤ (Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs1 2
    have h2 : (Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ))) ^ 2 = μ * (((2 : ℝ) ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hμ0.le, mul_pow]
    have h3 : μ * (((2 : ℝ) ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) ≤ M₀ * ε ^ 2 * (((2 : ℝ) ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hμM (by positivity)
    rw [div_le_iff₀ (by positivity)]
    dsimp only [A]
    have h4 : 4 * ((2 : ℝ) ^ n₀) ^ 2 * M₀ / η_scale ^ 2 * ε ^ 2 * (s₀ : ℝ) ^ 2 =
        4 * (M₀ * ε ^ 2 * (((2 : ℝ) ^ n₀) ^ 2 * (s₀ : ℝ) ^ 2)) / η_scale ^ 2 := by ring
    rw [h4, le_div_iff₀ (by positivity)]
    linarith
  have h2n2s0 : ((2 ^ (n₀ + 2) * s₀ : ℕ) : ℝ) ≤ 4 * η_scale / (Real.sqrt c_min * ε) := by
    have hsμ2 : Real.sqrt c_min * ε ≤ Real.sqrt μ := by
      refine le_trans (le_of_eq ?_) (Real.sqrt_le_sqrt hμlo)
      rw [Real.sqrt_mul hcmin.le, Real.sqrt_sq hε.le]
    rw [le_div_iff₀ (by positivity)]
    have h1 : Real.sqrt c_min * ε * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) ≤ Real.sqrt μ * ((2 : ℝ) ^ n₀ * (s₀ : ℝ)) :=
      mul_le_mul_of_nonneg_right hsμ2 (by positivity)
    push_cast
    rw [pow_add]; norm_num
    linarith
  have hL2s0 : 2 ^ (n₀ + 2) * s₀ ≤ L := by
    have h1 : 4 * η_scale / (Real.sqrt c_min * ε) ≤ (L : ℝ) := by
      rw [← div_div]
      have h2 : 4 * η_scale / Real.sqrt c_min ≤ C₁ := by
        have : 2 * C_box + 8 + 4 * η_scale / Real.sqrt c_min ≤ C₁ :=
          (le_max_left _ _).trans (le_max_right _ _)
        linarith
      exact (div_le_div_of_nonneg_right h2 hε.le).trans hL
    exact_mod_cast h2n2s0.trans h1
  have hML_win : ∀ i : Fin nW, 2 * (⌊side i / 2⌋₊ + 1) + 2 ^ n₀ * s₀ ≤ L := by
    intro i
    have hfl : (⌊side i / 2⌋₊ : ℝ) ≤ side i / 2 := Nat.floor_le (by linarith [(hside i).1])
    have h1 : (2 * (⌊side i / 2⌋₊ + 1) : ℝ) ≤ C_box / ε + 2 := by
      have := (hside i).2.1; linarith
    have h2 : (2 : ℝ) ≤ 8 / ε := by rw [le_div_iff₀ hε]; linarith
    have h3 : ((2 ^ n₀ * s₀ : ℕ) : ℝ) ≤ 4 * η_scale / (Real.sqrt c_min * ε) := by
      have : 2 ^ n₀ * s₀ ≤ 2 ^ (n₀ + 2) * s₀ :=
        Nat.mul_le_mul_right s₀ (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact (Nat.cast_le.mpr this).trans h2n2s0
    have h4 : (2 * (⌊side i / 2⌋₊ + 1) + 2 ^ n₀ * s₀ : ℝ) ≤ C₁ / ε := by
      have h5 : 2 * C_box + 8 + 4 * η_scale / Real.sqrt c_min ≤ C₁ :=
        (le_max_left _ _).trans (le_max_right _ _)
      have h6 := div_le_div_of_nonneg_right h5 hε.le
      rw [add_div, add_div, div_div] at h6
      have : C_box / ε ≤ 2 * C_box / ε := by gcongr; linarith
      push_cast at h3 ⊢; linarith
    exact_mod_cast h4.trans hL
  -- Choose l, v, w_b, β₁ from scale_choice + bracket_average
  have hLC_sc : C_sc / ε ≤ (L : ℝ) :=
    (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hε.le).trans hL
  obtain ⟨l, hl1, hl0, hs1_sc, hs2_sc, hs3_sc, hL_sc⟩ := hsc ε hε hε_sc'
  obtain ⟨ht1_sc, ht2_sc⟩ := hL_sc L hLC_sc
  have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
  have hl_pos : (0 : ℝ) < (l : ℝ) := by linarith
  have hlDob : D_ob ≤ (l : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hl0)
  have hll0 : (l₀ : ℝ) ≤ (l : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hl0)
  have hl4Cw : 4 * Cw ≤ (l : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hl0)
  have hL8b : 8 * (b : ℝ) + 4 ≤ (L : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans ht2_sc)
  have hlL_Dob : D_ob * (l : ℝ) ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hD_ob.le hA'0.le, hC₂0, hA'0] :
      D_ob ≤ D_ob * A' + D_ob + C₂ + 2 * A') hl_pos.le) ht1_sc
  have hlL_C₂ : C₂ * (l : ℝ) ≤ (L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hD_ob.le hA'0.le, hD_ob, hA'0] :
      C₂ ≤ D_ob * A' + D_ob + C₂ + 2 * A') hl_pos.le) ht1_sc
  obtain ⟨v, hbr_v⟩ := hbrack_raw L l sg f (by exact_mod_cast hll0) hlL_C₂ (by exact_mod_cast hL8b) hsg hf_dummy
  let w_b : ℝ := Cw / (l : ℝ)
  let β₁ : ℝ := δ / (A' * (l : ℝ) ^ 2)
  have hw0 : 0 < w_b := by dsimp only [w_b]; positivity
  have hw14 : w_b ≤ 1 / 4 := by dsimp only [w_b]; rw [div_le_iff₀ hl_pos]; linarith only [hl4Cw]
  have hw1 : w_b ≤ 1 := by linarith only [hw14]
  have hwl : Cw ≤ w_b * (l : ℝ) := by dsimp only [w_b]; rw [div_mul_cancel₀ _ hl_pos.ne']
  have hβ0 : 0 < β₁ := by dsimp only [β₁]; positivity
  have hβ1 : β₁ ≤ 1 := by
    dsimp only [β₁]; rw [div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl_ge1
    nlinarith only [hδ1, hA'1, h1]
  have hDob_εl : D_ob * ε * (l : ℝ) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [mul_nonneg hD_ob.le hA'0.le, hC₂0, hA'0]) hε.le) hl_pos.le) hs2_sc
  have hDob_εβ : D_ob * ε ≤ β₁ := by
    dsimp only [β₁]; rw [le_div_iff₀ (by positivity)]
    calc D_ob * ε * (A' * (l : ℝ) ^ 2) = D_ob * A' * (ε * (l : ℝ) ^ 2) := by ring
      _ ≤ (D_ob * A' + D_ob + C₂ + 2 * A') * (ε * (l : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hD_ob, hC₂0, hA'0]) (by positivity)
      _ = (D_ob * A' + D_ob + C₂ + 2 * A') * ε * (l : ℝ) ^ 2 := by ring
      _ ≤ δ := hs1_sc
  obtain ⟨hI_br, hE_br_raw⟩ := hbr_v w_b β₁ hw0.le hw14 hβ0.le
  have hK_nn : 0 ≤ kin (stdSign (Site 3 L)) (torusGraph 3 L) φ := by
    rw [← hkin_eq]; unfold kinSum sqn
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE_br : ∫ ω, HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω ∂allMeasure _ _ ≤
      (1 + C_br2 * δ) * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ +
        C_br2 * δ * ε ^ 2 * (h : ℝ) := by
    rw [hkin_eq, hhole_eq] at hE_br_raw
    have e1 : C₂ * w_b * κ ^ 2 * (l : ℝ) * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ ≤
        C₂ * δ * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ := by
      have h1 : C₂ * w_b * κ ^ 2 * (l : ℝ) = C₂ * (Cw * κ ^ 2) := by dsimp only [w_b]; field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ_Cw hC₂0.le) hK_nn
    have e2 : C' * β₁ * (l : ℝ) ^ 2 * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ ≤
        δ * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ := by
      refine mul_le_mul_of_nonneg_right ?_ hK_nn
      have h1 : C' * β₁ * (l : ℝ) ^ 2 = C' / A' * δ := by dsimp only [β₁]; field_simp
      rw [h1]
      exact mul_le_of_le_one_left hδ.le ((div_le_one hA'0).mpr hC'A')
    have e3 : C' * (1 / (l : ℝ) ^ 5 + β₁ / (l : ℝ) ^ 6) ≤ δ * ε ^ 2 := by
      have h5 : 0 < (l : ℝ) ^ 5 := by positivity
      have h1 : β₁ / (l : ℝ) ^ 6 ≤ 1 / (l : ℝ) ^ 5 :=
        div_le_div₀ (by norm_num) hβ1 h5 (pow_le_pow_right₀ hl_ge1 (by norm_num))
      have h1' : 1 / (l : ℝ) ^ 5 + β₁ / (l : ℝ) ^ 6 ≤ 2 * (1 / (l : ℝ) ^ 5) := by linarith only [h1]
      have h2 : C' * (1 / (l : ℝ) ^ 5 + β₁ / (l : ℝ) ^ 6) ≤ A' * (2 * (1 / (l : ℝ) ^ 5)) :=
        mul_le_mul hC'A' h1' (by positivity) hA'0.le
      refine h2.trans (le_trans ?_ hs3_sc)
      rw [show A' * (2 * (1 / (l : ℝ) ^ 5)) = 2 * A' / (l : ℝ) ^ 5 by ring]
      exact div_le_div_of_nonneg_right (by linarith only [mul_nonneg hD_ob.le hA'0.le, hD_ob, hC₂0]) h5.le
    have e4 := mul_le_mul_of_nonneg_right e3 (Nat.cast_nonneg h)
    have e5 : 0 ≤ 2 * C₂ * δ * ε ^ 2 * (h : ℝ) := by positivity
    dsimp only [C_br2]; linarith only [hE_br_raw, e1, e2, e4, e5]
  -- Define label-dependent objects on Ξ = T3 L → Label (T3 L)
  let F_of (ω : HubbardTexture.T3 L → Label (HubbardTexture.T3 L)) (X : Finset (HubbardTexture.T3 L)) : ℂ :=
    ampl (cellIdx l v) X ω (f X)
  let S_of (ω : HubbardTexture.T3 L → Label (HubbardTexture.T3 L)) : ℝ :=
    ∑ X : Finset (HubbardTexture.T3 L), ‖F_of ω X‖ ^ 2
  let χ_of (ω : HubbardTexture.T3 L → Label (HubbardTexture.T3 L)) (i : Fin nW) (z : Fin Dim.d3.toNat → ℤ) : Fin 2 → ℂ :=
    HubbardTexture.cbar l v ω (fun j => center i j + (z j : ZMod L))
  let Γ_of (ω : HubbardTexture.T3 L → Label (HubbardTexture.T3 L)) (i : Fin nW) :=
    windowGamma .d3 sg (F_of ω) (HubbardTexture.cbar l v ω) (center i) (η i)
      (liftTorusBox .d3 L (center i) (Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i)))
  let Γ_raw (ω : HubbardTexture.T3 L → Label (HubbardTexture.T3 L)) (i : Fin nW) :=
    windowGammaRaw .d3 sg (F_of ω) (HubbardTexture.cbar l v ω) (center i) (η i)
      (liftTorusBox .d3 L (center i) (Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i)))
  have hnegE_le : (∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p) ≤
      (1 + δ) * (fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2)) := by
    have h1 := (abs_le.mp (hF μ s₀ hμ0 hμ_F' hs₀ hs1 hs2).2).2
    linarith
  have hnegE_nn : 0 ≤ ∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p :=
    integral_nonneg fun _ => le_max_left _ _
  have hF_supp : ∀ ω X, X.card ≠ h → F_of ω X = 0 := by
    intro ω X hX
    have hset_all : ∀ η : TJConf _, (∀ y, η y = none ↔ y ∈ X) → (holes η).card = X.card :=
      fun η hη => congrArg Finset.card (by ext x; simp [holes, hη])
    have hf0 : f X = 0 := by
      funext σ
      change holeVec φ X σ = 0
      unfold holeVec
      split_ifs with hd
      · refine hφ_supp _ ?_
        dsimp only
        intro hEq
        exact hX ((hset_all _ (fun y => by split_ifs with hy <;> [exact iff_of_true rfl hy; exact iff_of_false (by simp) hy])).symm.trans hEq)
      · rfl
    dsimp only [F_of, ampl]
    simp [hf0]
  have hΓ_all : ∀ ω i,
      (∀ x ∈ liftTorusBox .d3 L (center i) (Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i)),
        ∑ a : Fin 2, ‖χ_of ω i x a‖ ^ 2 = 1) ∧
      IsAdmissibleGamma _ (χ_of ω i) (Γ_of ω i) ∧
      ((S_of ω : ℂ) • Γ_of ω i = Γ_raw ω i) ∧
      (S_of ω * (Γ_of ω i).trace.re =
        ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) := by
    intro ω i
    have hp := windowGamma_props .d3 hε (hside i).1 (hside i).2.2 sg hsg (F_of ω)
      (HubbardTexture.cbar l v ω) (cbar_norm_sq_sum_3d l v ω) Ω (center i) (η i)
      (hη01 i) (hηsupp i)
    exact ⟨fun _ _ => cbar_norm_sq_sum_3d l v ω _, hp.1, hp.2.1, hp.2.2.2⟩
  have htr_le_h : ∀ ω, ∑ i : Fin nW, (Γ_of ω i).trace.re ≤ (h : ℝ) := by
    intro ω
    by_cases hS0 : S_of ω = 0
    · have hz : ∀ i : Fin nW, (Γ_of ω i).trace.re = 0 := fun i => by
        change (windowGamma .d3 sg (F_of ω) (HubbardTexture.cbar l v ω) (center i) (η i) _).trace.re = 0
        unfold windowGamma
        have hS0' : (∑ X : Finset (Site Dim.d3.toNat L), ‖F_of ω X‖ ^ 2) = 0 := hS0
        simp only [hS0', ↓reduceIte, Matrix.trace_zero, Complex.zero_re]
      simp [hz]
    · have hSpos : 0 < S_of ω := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hS0)
      have hmul : S_of ω * ∑ i : Fin nW, (Γ_of ω i).trace.re =
          ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [Finset.mul_sum]
        simp_rw [fun i => (hΓ_all ω i).2.2.2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, hηsq x, one_mul]
      have hle : S_of ω * ∑ i : Fin nW, (Γ_of ω i).trace.re ≤ S_of ω * (h : ℝ) := by
        rw [hmul, mul_comm (S_of ω) (h : ℝ), ← sum_amp_sq_eq_h_mul sg hsg.1 h (F_of ω) (hF_supp ω)]
        exact Finset.sum_le_sum fun Y _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ω) fun _ _ _ => sq_nonneg _
      exact le_of_mul_le_mul_left hle hSpos
  -- Per-label retained excess inequality
  have hpoint : ∀ ω : HubbardTexture.T3 L → Label (HubbardTexture.T3 L),
      μ * (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) -
        (1 + 3 * δ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * S_of ω +
        S_of ω * ∑ i : Fin nW, excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ≤
      (1 + δ) * (1 + K * δ) * HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω +
        ((1 + δ) * K * δ + 3 * δ) * ε ^ 2 *
          (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        Q₀ * ε ^ 2 * (∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) := by
    intro ω
    have hS_ex : ∀ i : Fin nW,
        S_of ω * excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) =
        formQ .d3 (thetaVal .d3) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i) -
          μ * (∑ Y, ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) +
          S_of ω * (((Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i)).card : ℝ) *
            ∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p) := by
      intro i
      have hcard_i : ((liftTorusBox .d3 L (center i) (Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i))).card : ℝ) =
          ((Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i)).card : ℝ) :=
        Nat.cast_inj.mpr (liftTorusBox_props .d3 hε (hside i).1 (hside i).2.2 (center i) Ω).2.2.2.2.2
      unfold excessX
      rw [mul_add, mul_sub, ← formQ_smul_real, (hΓ_all ω i).2.2.1, mul_left_comm (S_of ω) μ,
        (hΓ_all ω i).2.2.2, hcard_i]
    have hsum_ex :
        μ * (∑ Y, ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) -
          (1 + 3 * δ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * S_of ω +
          S_of ω * ∑ i : Fin nW, excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ≤
        ∑ i : Fin nW, ∑ Y : Finset (HubbardTexture.T3 L),
          HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω)
            (fun x => (η i x : ℂ) • if x ∈ Ω then fun a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x else 0) := by
      have hS_sum : S_of ω * ∑ i : Fin nW, excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) =
          (∑ i : Fin nW, formQ .d3 (thetaVal .d3) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i)) -
          μ * (∑ i : Fin nW, ∑ Y, ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) +
          S_of ω * ((∑ i : Fin nW, ((Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i)).card : ℝ)) *
            ∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p) := by
        rw [Finset.mul_sum]
        simp_rw [hS_ex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hS_sum]
      have htr_tot : ∑ i : Fin nW, ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ω,
          η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2 =
          ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, hηsq x, one_mul]
      rw [htr_tot]
      have hvol_le : S_of ω * ((∑ i : Fin nW,
            ((Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i)).card : ℝ)) *
            ∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p) ≤
          (1 + 3 * δ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * S_of ω := by
        have hSnn : 0 ≤ S_of ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hL1nn : 0 ≤ fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) := by
          unfold fermiL1 unitBallVol Dim.toReal; positivity
        have h1 : (∑ i : Fin nW, ((Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i)).card : ℝ)) *
            ∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p ≤
            ((1 + δ) * (Ω.card : ℝ)) * ((1 + δ) * (fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2))) :=
          mul_le_mul hΩcov hnegE_le hnegE_nn (by positivity)
        have h2 : (1 + δ) * (1 + δ) ≤ 1 + 3 * δ := by nlinarith only [hδ, hδ1]
        have h3 := mul_le_mul_of_nonneg_left h1 hSnn
        have h4 : S_of ω * (((1 + δ) * (Ω.card : ℝ)) *
            ((1 + δ) * (fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2)))) ≤
            (1 + 3 * δ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * S_of ω := by
          have : S_of ω * (((1 + δ) * (Ω.card : ℝ)) *
              ((1 + δ) * (fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2)))) =
              (1 + δ) * (1 + δ) * (fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * S_of ω) := by
            ring
          rw [this]
          have hnn_rhs : 0 ≤ fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) * S_of ω :=
            mul_nonneg (mul_nonneg hL1nn (Nat.cast_nonneg _)) hSnn
          have := mul_le_mul_of_nonneg_right h2 hnn_rhs
          linarith only [this]
        exact h3.trans h4
      have hform_le : ∑ i : Fin nW, formQ .d3 (thetaVal .d3) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i) ≤
          ∑ i : Fin nW, ∑ Y : Finset (HubbardTexture.T3 L),
            HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω)
              (fun x => (η i x : ℂ) • if x ∈ Ω then fun a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x else 0) :=
        Finset.sum_le_sum fun i _ => formQ_windowGammaRaw_le_d3 hε (hside i).1 (hside i).2.2
          n₀ s₀ sg (F_of ω) (HubbardTexture.cbar l v ω) (cbar_norm_sq_sum_3d l v ω) Ω (center i)
          (η i) (hηsupp i) (hML_win i)
      linarith
    -- IMS bound over windows
    have hIMS : ∑ i : Fin nW, ∑ Y : Finset (HubbardTexture.T3 L),
          HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω)
            (fun x => (η i x : ℂ) • if x ∈ Ω then fun a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x else 0) ≤
        (∑ Y : Finset (HubbardTexture.T3 L), HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω)
          (fun x => if x ∈ Ω then fun a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x else 0)) +
        3 * δ * ε ^ 2 * ∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun Y _ => ?_
      let GY : HubbardTexture.T3 L → Fin 2 → ℂ := fun x =>
        if x ∈ Ω then fun a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x else 0
      have hsqGY : ∑ x, HubbardTexture.sq2 (GY x) ≤ ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        dsimp only [GY]; split_ifs
        · simp only [HubbardTexture.sq2, norm_mul, mul_pow, ← Finset.sum_mul,
            cbar_norm_sq_sum_3d, one_mul, le_rfl]
        · simp [HubbardTexture.sq2]
      have hstep_adj : ∀ (x : HubbardTexture.T3 L) (a : Fin 3),
          ∑ i : Fin nW, (η i (x + Pi.single a (1 : ZMod L)) - η i x) ^ 2 ≤ δ * ε ^ 2 := by
        intro x a
        have h1ne0 : (1 : ZMod L) ≠ 0 := by
          intro h1
          have := (ZMod.natCast_eq_zero_iff 1 L).mp (by simpa using h1)
          have := Nat.le_of_dvd one_pos this; omega
        have hadj : (torusGraph 3 L).Adj x (x + Pi.single a (1 : ZMod L)) := by
          refine ⟨?_, a, Or.inl rfl⟩
          intro heq
          have := congrFun heq a
          simp [Pi.add_apply, Pi.single_eq_same] at this
          exact h1ne0 this
        simpa only [sub_sq_comm] using hηgrad x _ hadj
      unfold HubbardTexture.torQbar
      rw [Finset.sum_comm]
      have ha_le : ∀ a : Fin 3,
          ∑ i : Fin nW, HubbardTexture.scaleAvg n₀ s₀
            (HubbardTexture.torQ (HubbardTexture.cbar l v ω) (fun x => (η i x : ℂ) • GY x) a) ≤
          HubbardTexture.scaleAvg n₀ s₀ (HubbardTexture.torQ (HubbardTexture.cbar l v ω) GY a) +
            δ * ε ^ 2 * ∑ x, HubbardTexture.sq2 (GY x) := by
        intro a
        have haff := HubbardTexture.scaleAvg_affine n₀ s₀ hn₀ hs₀
          (HubbardTexture.torQ (HubbardTexture.cbar l v ω) GY a) 1 (δ * ε ^ 2 * ∑ x, HubbardTexture.sq2 (GY x))
        rw [one_mul] at haff
        rw [← haff, ← HubbardTexture.scaleAvg_sum]
        refine HubbardTexture.scaleAvg_mono n₀ s₀ fun s hs _ => ?_
        rw [one_mul]
        exact HubbardTexture.window_ims (HubbardTexture.cbar l v ω) GY
          (fun x => unit_ip_of_sum_norm_sq (cbar_norm_sq_sum_3d l v ω x))
          η hηsq hstep_adj a s (hs₀.trans hs)
      refine (Finset.sum_le_sum fun a _ => ha_le a).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have := mul_le_mul_of_nonneg_left hsqGY (by positivity : 0 ≤ 3 * δ * ε ^ 2)
      linarith
    -- Cutoff 1_Ω → all of Λ via HubbardTexture.avg_add_le summed over a : Fin 3
    have hcut : ∑ Y : Finset (HubbardTexture.T3 L),
          HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω)
            (fun x => if x ∈ Ω then fun a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x else 0) ≤
        (1 + δ) * (∑ Y : Finset (HubbardTexture.T3 L), HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω)
            (fun x a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x)) +
        12 * (1 + 1 / δ) * A * ε ^ 2 * ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun Y _ => ?_
      let F_full : HubbardTexture.T3 L → Fin 2 → ℂ := fun x a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x
      let R_out : HubbardTexture.T3 L → Fin 2 → ℂ :=
        fun x => if x ∈ Ω then 0 else fun a => HubbardTexture.cbar l v ω x a * (-amp sg (F_of ω) Y x)
      have h2 : (fun x => F_full x + R_out x) =
          fun x => if x ∈ Ω then fun a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x else 0 := by
        funext x a; dsimp only [F_full, R_out]; by_cases hx : x ∈ Ω <;> simp [hx]
      have h3 : ∑ x, HubbardTexture.sq2 (R_out x) = ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ Ω)]
        have e1 : ∑ x ∈ Finset.univ.filter (fun x => x ∈ Ω), HubbardTexture.sq2 (R_out x) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [R_out, (Finset.mem_filter.mp hx).2, HubbardTexture.sq2]
        rw [e1, zero_add]
        refine Finset.sum_congr (by ext x; simp) fun x hx => ?_
        have hx' : x ∉ Ω := by simpa using hx
        dsimp only [R_out]; rw [ite_eq_right hx']
        simp only [HubbardTexture.sq2, norm_mul, norm_neg, mul_pow, ← Finset.sum_mul,
          cbar_norm_sq_sum_3d, one_mul]
      have h1 : HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω) (fun x => F_full x + R_out x) ≤
          (1 + δ) * HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω) F_full +
          (1 + 1 / δ) * (12 / (s₀ : ℝ) ^ 2) * ∑ x, HubbardTexture.sq2 (R_out x) := by
        unfold HubbardTexture.torQbar
        have hsum := Finset.sum_le_sum (s := Finset.univ) fun a (_ : a ∈ Finset.univ) =>
          HubbardTexture.avg_add_le n₀ s₀ hn₀ hs₀ (HubbardTexture.cbar l v ω) F_full R_out
            (fun x => unit_ip_of_sum_norm_sq (cbar_norm_sq_sum_3d l v ω x)) a hδ
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul] at hsum
        push_cast at hsum
        have heq : (3 : ℝ) * ((1 + 1 / δ) * (4 / (s₀ : ℝ) ^ 2) * ∑ x, HubbardTexture.sq2 (R_out x)) =
            (1 + 1 / δ) * (12 / (s₀ : ℝ) ^ 2) * ∑ x, HubbardTexture.sq2 (R_out x) := by ring
        linarith only [hsum, heq]
      rw [h2, h3] at h1
      have hDT : (1 + 1 / δ) * (12 / (s₀ : ℝ) ^ 2) ≤ 12 * (1 + 1 / δ) * A * ε ^ 2 := by
        have : 12 / (s₀ : ℝ) ^ 2 = 12 * (1 / (s₀ : ℝ) ^ 2) := by ring
        rw [this]
        have := mul_le_mul_of_nonneg_left hsA (by positivity : 0 ≤ 12 * (1 + 1 / δ))
        linarith
      have htc_nn : 0 ≤ ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have := mul_le_mul_of_nonneg_right hDT htc_nn
      linarith
    -- One-body bound via HubbardTexture.one_body
    have hamp_eq : ∀ Y : Finset (HubbardTexture.T3 L),
        amp sg (F_of ω) Y = amplAt l v Y (amp sg f Y) ω := by
      intro Y; funext x
      unfold amplAt amp
      by_cases hx : x ∈ Y
      · simp [hx, ampl]
      · simp only [ite_eq_right hx, smul_eq_mul, F_of, ampl, Pi.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by ring
    have hflip_zero : ∀ Y x, HubbardTexture.Flipped l v ω x → amp sg (F_of ω) Y x = 0 := by
      intro Y x hx
      rw [hamp_eq Y]
      unfold amplAt ampl
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hbad : ¬(ω (cellIdx l v x)).2 ⊆
          cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) := by
        intro hsub
        exact (Finset.mem_filter.mp (hsub hx)).2.2 (Finset.mem_insert_self x Y)
      have hz : (∏ i, cellVec (cellSites (cellIdx l v) (insert x Y) i) (ω i) σ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (cellIdx l v x)) (by simp [cellVec, hbad])
      simp [hz]
    have hOB : ∑ Y : Finset (HubbardTexture.T3 L),
          HubbardTexture.torQbar n₀ s₀ (HubbardTexture.cbar l v ω)
            (fun x a => HubbardTexture.cbar l v ω x a * amp sg (F_of ω) Y x) ≤
        (1 + K * δ) * HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω +
          K * δ * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) := by
      have hY := fun Y : Finset (HubbardTexture.T3 L) =>
        (hone ε w_b β₁ s₀ l L v Y ω (amp sg (F_of ω) Y)
          hε hε_ob' hs₀ hsA hL2s0 hlDob hlL_Dob hw0 hw1 hwl hDob_εl hDob_εβ (hflip_zero Y)).2
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun Y _ => hY Y
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      have hB_eq : ∑ Y, HubbardTexture.bracket b κ δ w_b β₁ l v Y ω (amp sg (F_of ω) Y) =
          HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω := by
        unfold HubbardTexture.bracket HubbardTexture.labelBracket
        exact Finset.sum_congr rfl fun Y _ => by rw [hamp_eq Y]
      rw [hB_eq] at hsum
      exact hsum
    have hsplitH : ∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 =
        (∑ Y, ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun Y _ => (Finset.sum_add_sum_compl Ω _).symm
    have hμTc : μ * ∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 ≤
        M₀ * ε ^ 2 * ∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hμM (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1δ_OB := mul_le_mul_of_nonneg_left hOB (by positivity : 0 ≤ 1 + δ)
    have h1δ_exp : (1 + δ) * ((1 + K * δ) * HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω +
          K * δ * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)) +
        3 * δ * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) =
        (1 + δ) * (1 + K * δ) * HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω +
        ((1 + δ) * K * δ + 3 * δ) * ε ^ 2 * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) := by ring
    have hQ₀_T : Q₀ * ε ^ 2 * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) =
        12 * (1 + 1 / δ) * A * ε ^ 2 * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        M₀ * ε ^ 2 * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) := by dsimp only [Q₀]; ring
    have hμ_split : μ * (∑ Y, ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) =
        μ * (∑ Y, ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        μ * (∑ Y, ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) := by rw [hsplitH, mul_add]
    linarith only [hsum_ex, hIMS, hcut, h1δ_OB, h1δ_exp, hQ₀_T, hμ_split, hμTc]
  -- Integrate hpoint over ω w.r.t. allMeasure
  have hmass_int : Integrable (fun ω => ∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)
      (allMeasure (HubbardTexture.T3 L) (HubbardTexture.T3 L)) ∧
      (∫ ω, (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) ∂allMeasure _ _) = (h : ℝ) := by
    rw [← hhole_eq]
    unfold holeSum
    have h1 : ∀ Y x, Integrable (fun ω => ‖amp sg (F_of ω) Y x‖ ^ 2) (allMeasure _ _) ∧
        (∫ ω, ‖amp sg (F_of ω) Y x‖ ^ 2 ∂allMeasure _ _) = sqn (amp sg f Y x) := by
      intro Y x
      have heq : ∀ ω, amp sg (F_of ω) Y x = ampl (cellIdx l v) (insert x Y) ω (amp sg f Y x) := by
        intro ω; unfold amp
        by_cases hx : x ∈ Y
        · simp [hx, ampl]
        · simp only [ite_eq_right hx, smul_eq_mul, F_of, ampl, Pi.smul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [heq]
      refine integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x) ?_
      intro σ hσ; unfold amp; by_cases hx : x ∈ Y
      · simp [hx]
      · simp only [ite_eq_right hx, Pi.smul_apply, hf_dummy (insert x Y) σ hσ, smul_zero]
    refine ⟨integrable_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1, ?_⟩
    rw [integral_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [integral_finsetSum _ fun x _ => (h1 Y x).1]
    exact Finset.sum_congr rfl fun x _ => (h1 Y x).2
  have hS_int : Integrable S_of (allMeasure (HubbardTexture.T3 L) (HubbardTexture.T3 L)) ∧
      (∫ ω, S_of ω ∂allMeasure _ _) = 1 := by
    rw [← hS_int_eq]
    have h1 : ∀ X, Integrable (fun ω => ‖F_of ω X‖ ^ 2) (allMeasure _ _) ∧
        (∫ ω, ‖F_of ω X‖ ^ 2 ∂allMeasure _ _) = sqn (f X) :=
      fun X => integral_ampl (cellIdx l v) X (f X) (hf_dummy X)
    refine ⟨integrable_finsetSum _ fun X _ => (h1 X).1, ?_⟩
    rw [integral_finsetSum _ fun X _ => (h1 X).1]
    exact Finset.sum_congr rfl fun X _ => (h1 X).2
  have hΩ_int : Integrable (fun ω => ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2)
      (allMeasure (HubbardTexture.T3 L) (HubbardTexture.T3 L)) ∧
      (∫ ω, (∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) ∂allMeasure _ _) =
        ∑ x ∈ Ω, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    rw [← hΩ_vac]
    have h1 : ∀ Y x, Integrable (fun ω => ‖amp sg (F_of ω) Y x‖ ^ 2) (allMeasure _ _) ∧
        (∫ ω, ‖amp sg (F_of ω) Y x‖ ^ 2 ∂allMeasure _ _) = sqn (amp sg f Y x) := by
      intro Y x
      have heq : ∀ ω, amp sg (F_of ω) Y x = ampl (cellIdx l v) (insert x Y) ω (amp sg f Y x) := by
        intro ω; unfold amp
        by_cases hx : x ∈ Y
        · simp [hx, ampl]
        · simp only [ite_eq_right hx, smul_eq_mul, F_of, ampl, Pi.smul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [heq]
      refine integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x) ?_
      intro σ hσ; unfold amp; by_cases hx : x ∈ Y
      · simp [hx]
      · simp only [ite_eq_right hx, Pi.smul_apply, hf_dummy (insert x Y) σ hσ, smul_zero]
    refine ⟨integrable_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1, ?_⟩
    rw [integral_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [integral_finsetSum _ fun x _ => (h1 Y x).1]
    exact Finset.sum_congr rfl fun x _ => (h1 Y x).2
  have hΩc_int : Integrable (fun ω => ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2)
      (allMeasure (HubbardTexture.T3 L) (HubbardTexture.T3 L)) ∧
      (∫ ω, (∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2) ∂allMeasure _ _) =
        ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    rw [← hΩc_vac]
    have h1 : ∀ Y x, Integrable (fun ω => ‖amp sg (F_of ω) Y x‖ ^ 2) (allMeasure _ _) ∧
        (∫ ω, ‖amp sg (F_of ω) Y x‖ ^ 2 ∂allMeasure _ _) = sqn (amp sg f Y x) := by
      intro Y x
      have heq : ∀ ω, amp sg (F_of ω) Y x = ampl (cellIdx l v) (insert x Y) ω (amp sg f Y x) := by
        intro ω; unfold amp
        by_cases hx : x ∈ Y
        · simp [hx, ampl]
        · simp only [ite_eq_right hx, smul_eq_mul, F_of, ampl, Pi.smul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [heq]
      refine integral_ampl (cellIdx l v) (insert x Y) (amp sg f Y x) ?_
      intro σ hσ; unfold amp; by_cases hx : x ∈ Y
      · simp [hx]
      · simp only [ite_eq_right hx, Pi.smul_apply, hf_dummy (insert x Y) σ hσ, smul_zero]
    refine ⟨integrable_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1, ?_⟩
    rw [integral_finsetSum _ fun Y _ => integrable_finsetSum _ fun x _ => (h1 Y x).1]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [integral_finsetSum _ fun x _ => (h1 Y x).1]
    exact Finset.sum_congr rfl fun x _ => (h1 Y x).2
  have hSex_int : Integrable (fun ω => S_of ω * ∑ i : Fin nW, excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i))
      (allMeasure (HubbardTexture.T3 L) (HubbardTexture.T3 L)) := by
    have heq : (fun ω => S_of ω * ∑ i : Fin nW, excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i)) =
        fun ω => (∑ i : Fin nW, formQ .d3 (thetaVal .d3) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i)) -
          μ * (∑ Y, ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2) +
          ((∑ i : Fin nW, ((liftTorusBox .d3 L (center i) (Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i))).card : ℝ)) *
            ∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p) * S_of ω := by
      funext ω
      rw [Finset.mul_sum]
      have hterm : ∀ i : Fin nW,
          S_of ω * excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) =
          formQ .d3 (thetaVal .d3) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i) -
            μ * (∑ Y, ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) +
            S_of ω * (((liftTorusBox .d3 L (center i) (Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i))).card : ℝ) *
              ∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p) := fun i => by
        unfold excessX
        rw [mul_add, mul_sub, ← formQ_smul_real, (hΓ_all ω i).2.2.1, mul_left_comm (S_of ω) μ,
          (hΓ_all ω i).2.2.2]
      have hS_sum : ∑ i : Fin nW, S_of ω * excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) =
          (∑ i : Fin nW, formQ .d3 (thetaVal .d3) n₀ s₀ _ (χ_of ω i) (Γ_raw ω i)) -
          μ * (∑ i : Fin nW, ∑ Y, ∑ x ∈ Ω, η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2) +
          S_of ω * ((∑ i : Fin nW, ((liftTorusBox .d3 L (center i) (Ω ∩ windowBox .d3 L (1 / ε) (side i * ε) (center i))).card : ℝ)) *
            ∫ p : TorMom Dim.d3.toNat, negPartE .d3 n₀ s₀ μ p) := by
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hS_sum]
      have htr : ∑ i : Fin nW, ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ω,
          η i x ^ 2 * ‖amp sg (F_of ω) Y x‖ ^ 2 =
          ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun Y _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, hηsq x, one_mul]
      rw [htr]; ring
    rw [heq]
    refine ((integrable_finsetSum _ fun i _ =>
      measurable_formQ_windowGammaRaw .d3 n₀ s₀ (cellIdx l v) sg f (center i) (η i) _).sub
      (hΩ_int.1.const_mul μ)).add (hS_int.1.const_mul _)
  let cV : ℝ := (1 + 3 * δ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ)
  have hI_lhs : (∫ ω, (μ * (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) -
        cV * S_of ω +
        S_of ω * ∑ i : Fin nW, excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i)) ∂allMeasure _ _) =
      μ * (h : ℝ) - cV +
        ∫ ω, S_of ω * ∑ i : Fin nW, excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ∂allMeasure _ _ := by
    have h1 : Integrable (fun ω => μ * ∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)
        (allMeasure _ _) := hmass_int.1.const_mul μ
    have h2 : Integrable (fun ω => cV * S_of ω) (allMeasure _ _) := hS_int.1.const_mul cV
    have h12 : Integrable (fun ω => μ * ∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2 - cV * S_of ω)
        (allMeasure _ _) := h1.sub h2
    rw [integral_add h12 hSex_int, integral_sub h1 h2, integral_const_mul, integral_const_mul,
      hmass_int.2, hS_int.2, mul_one]
  have hI_rhs : (∫ ω, ((1 + δ) * (1 + K * δ) * HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω +
        ((1 + δ) * K * δ + 3 * δ) * ε ^ 2 *
          (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        Q₀ * ε ^ 2 * (∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2)) ∂allMeasure _ _) =
      (1 + δ) * (1 + K * δ) * (∫ ω, HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω ∂allMeasure _ _) +
        ((1 + δ) * K * δ + 3 * δ) * ε ^ 2 * (h : ℝ) +
        Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    have ha : Integrable (fun ω => (1 + δ) * (1 + K * δ) *
        HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω) (allMeasure _ _) := hI_br.const_mul _
    have hd' : Integrable (fun ω => ((1 + δ) * K * δ + 3 * δ) * ε ^ 2 *
        (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)) (allMeasure _ _) :=
      hmass_int.1.const_mul _
    have he' : Integrable (fun ω => Q₀ * ε ^ 2 *
        (∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2)) (allMeasure _ _) :=
      hΩc_int.1.const_mul _
    have had : Integrable (fun ω => (1 + δ) * (1 + K * δ) *
        HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω +
        ((1 + δ) * K * δ + 3 * δ) * ε ^ 2 *
          (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2)) (allMeasure _ _) := ha.add hd'
    rw [integral_add had he', integral_add ha hd',
      integral_const_mul, integral_const_mul, integral_const_mul, hmass_int.2, hΩc_int.2]
  have hint_lhs : Integrable (fun ω =>
      μ * (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) -
        cV * S_of ω +
        S_of ω * ∑ i : Fin nW, excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i))
      (allMeasure (HubbardTexture.T3 L) (HubbardTexture.T3 L)) :=
    ((hmass_int.1.const_mul μ).sub (hS_int.1.const_mul cV)).add hSex_int
  have hint_rhs : Integrable (fun ω =>
      (1 + δ) * (1 + K * δ) * HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω +
        ((1 + δ) * K * δ + 3 * δ) * ε ^ 2 *
          (∑ Y : Finset (HubbardTexture.T3 L), ∑ x, ‖amp sg (F_of ω) Y x‖ ^ 2) +
        Q₀ * ε ^ 2 * (∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ωᶜ, ‖amp sg (F_of ω) Y x‖ ^ 2))
      (allMeasure (HubbardTexture.T3 L) (HubbardTexture.T3 L)) :=
    ((hI_br.const_mul _).add (hmass_int.1.const_mul _)).add (hΩc_int.1.const_mul _)
  have hI := integral_mono hint_lhs hint_rhs hpoint
  rw [hI_lhs, hI_rhs] at hI
  have hR1 : (1 + δ) * (1 + K * δ) * ∫ ω, HubbardTexture.labelBracket b l v δ κ w_b β₁ sg f ω ∂allMeasure _ _ ≤
      (1 + δ) * (1 + K * δ) * ((1 + C_br2 * δ) * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ +
        C_br2 * δ * ε ^ 2 * (h : ℝ)) :=
    mul_le_mul_of_nonneg_left hE_br (by positivity)
  have hcK : (1 + δ) * (1 + K * δ) * (1 + C_br2 * δ) ≤ 1 + C_tot * δ := by
    have hKδ1 : K * δ ≤ 1 := by have := (lt_div_iff₀ hK0).1 hδK; linarith
    have h12 : (1 + δ) * (1 + K * δ) ≤ 1 + (K + 3) * δ := by nlinarith only [hδ, hδ1, hK, hKδ1]
    have h123 : (1 + δ) * (1 + K * δ) * (1 + C_br2 * δ) ≤ (1 + (K + 3) * δ) * (1 + C_br2 * δ) :=
      mul_le_mul_of_nonneg_right h12 (by positivity)
    have h6 : (K + 3) * δ * (C_br2 * δ) ≤ (K + 3) * C_br2 * δ := by
      have : 0 ≤ (K + 3) * C_br2 * δ := by positivity
      nlinarith only [hδ1, this]
    have h7 : (K + 3 + C_br2 + (K + 3) * C_br2) * δ ≤ C_tot * δ := by
      refine mul_le_mul_of_nonneg_right ?_ hδ.le
      dsimp only [C_tot]; nlinarith only [hK, hC_br2]
    linarith only [h123, h6, h7]
  have hcE : (1 + δ) * (1 + K * δ) * (C_br2 * δ) + ((1 + δ) * K * δ + 3 * δ) ≤ C_tot * δ := by
    have hKδ1 : K * δ ≤ 1 := by have := (lt_div_iff₀ hK0).1 hδK; linarith
    have h12 : (1 + δ) * (1 + K * δ) ≤ 4 := by nlinarith only [hδ, hδ1, hK, hKδ1]
    have h1 : (1 + δ) * (1 + K * δ) * (C_br2 * δ) ≤ 4 * C_br2 * δ := by
      have : 0 ≤ C_br2 * δ := by positivity
      nlinarith only [h12, this]
    have h4 : (1 + δ) * K * δ ≤ 2 * K * δ := by
      have : 0 ≤ K * δ := by positivity
      nlinarith only [hδ1, this]
    have h5 : (4 * C_br2 + 2 * K + 3) * δ ≤ C_tot * δ := by
      refine mul_le_mul_of_nonneg_right ?_ hδ.le
      dsimp only [C_tot]; nlinarith only [hK, hC_br2]
    linarith only [h1, h4, h5]
  -- Apply odd-L gauge bound hφ_kin
  have hodd_err : (1 + 1 / t_odd) * (Dim.d3.toReal * (Real.pi / (L : ℝ)) ^ 2) ≤ (ζ / 8) * ε ^ 2 := by
    have hCodd_le : C_odd ≤ C₁ := (le_max_right _ _).trans (le_max_right _ _)
    have hL_ge : C_odd / ε ≤ (L : ℝ) := (div_le_div_of_nonneg_right hCodd_le hε.le).trans hL
    have hCodd_gt : Real.sqrt ((1 + 1 / t_odd) * (3 * Real.pi ^ 2) / (ζ / 8)) ≤ C_odd := by
      dsimp only [C_odd]; linarith
    have hCsq : (1 + 1 / t_odd) * (3 * Real.pi ^ 2) / (ζ / 8) ≤ C_odd ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hCodd_gt 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
    have h1 : (C_odd / ε) ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hL_ge 2
    rw [div_pow] at h1
    have h2 : (1 + 1 / t_odd) * (3 * Real.pi ^ 2) ≤ (ζ / 8) * C_odd ^ 2 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ζ / 8)).mp hCsq; linarith
    have h3 : (1 + 1 / t_odd) * (Dim.d3.toReal * (Real.pi / (L : ℝ)) ^ 2) =
        ((1 + 1 / t_odd) * (3 * Real.pi ^ 2)) / (L : ℝ) ^ 2 := by
      norm_num [Dim.toReal]; ring
    rw [h3, div_le_iff₀ (by positivity)]
    have h4 : (ζ / 8) * ε ^ 2 * (L : ℝ) ^ 2 ≥ (ζ / 8) * C_odd ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ζ / 8)
      have heq : ζ / 8 * (C_odd ^ 2 / ε ^ 2) * ε ^ 2 = ζ / 8 * C_odd ^ 2 := by field_simp
      have heq2 : ζ / 8 * ((L : ℝ) ^ 2) * ε ^ 2 = ζ / 8 * ε ^ 2 * (L : ℝ) ^ 2 := by ring
      have := mul_le_mul_of_nonneg_right this (sq_nonneg ε)
      linarith
    linarith
  let K_op := projectionOp (Site 3 L) * hoppingOp (torusGraph 3 L) *
    projectionOp (Site 3 L) + ((2 * Dim.d3.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
  have hKop_nn' : 0 ≤ (⟪ψ, K_op ψ⟫_ℂ).re := hKop_nn
  have hInt_final :
      μ * (h : ℝ) - (1 + ζ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) -
        ζ * ε ^ 2 * (h : ℝ) +
        ∫ ω, S_of ω * ∑ i : Fin nW, excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ∂allMeasure _ _ ≤
      (1 + ζ) * (⟪ψ, K_op ψ⟫_ℂ).re + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, (⟪ψ, emptyOp x ψ⟫_ℂ).re := by
    have h3δ : cV ≤
        (1 + ζ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) := by
      have : 3 * δ ≤ ζ := by
        have : 3 * δ ≤ C_tot * δ := by
          have : (3 : ℝ) ≤ C_tot := by dsimp only [C_tot]; nlinarith only [hK, hC_br2]
          exact mul_le_mul_of_nonneg_right this hδ.le
        linarith
      have hL1 : 0 ≤ fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) := by
        unfold fermiL1 unitBallVol Dim.toReal; positivity
      have := mul_le_mul_of_nonneg_right (show 1 + 3 * δ ≤ 1 + ζ by linarith) hL1
      dsimp only [cV]; linarith
    have hprod_le : (1 + C_tot * δ) * (1 + t_odd) ≤ 1 + ζ := by
      dsimp only [t_odd]; nlinarith only [hCtot_δ, hζ, hζ1, hC_tot, hδ]
    have herr_le : C_tot * δ + (1 + C_tot * δ) * (ζ / 8) ≤ ζ := by
      nlinarith only [hCtot_δ, hζ, hζ1, hC_tot, hδ]
    have hRHS_kin : (1 + C_tot * δ) * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ +
        C_tot * δ * ε ^ 2 * (h : ℝ) ≤
        (1 + ζ) * (⟪ψ, K_op ψ⟫_ℂ).re + ζ * ε ^ 2 * (h : ℝ) := by
      have h1 : (1 + C_tot * δ) * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ ≤
          (1 + C_tot * δ) * (1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re +
          (1 + C_tot * δ) * (ζ / 8) * (ε ^ 2 * (h : ℝ)) := by
        have h1a : (1 + C_tot * δ) * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ ≤
            (1 + C_tot * δ) * ((1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re + (ζ / 8) * ε ^ 2 * (h : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h2 := mul_le_mul_of_nonneg_right hodd_err (Nat.cast_nonneg h)
          have hφ_kin' : kin (stdSign (Site 3 L)) (torusGraph 3 L) φ ≤
              (1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re +
              (1 + 1 / t_odd) * (Dim.d3.toReal * (Real.pi / (L : ℝ)) ^ 2) * (h : ℝ) := hφ_kin
          linarith only [hφ_kin', h2]
        have h1b : (1 + C_tot * δ) * ((1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re + (ζ / 8) * ε ^ 2 * (h : ℝ)) =
            (1 + C_tot * δ) * (1 + t_odd) * (⟪ψ, K_op ψ⟫_ℂ).re +
            (1 + C_tot * δ) * (ζ / 8) * (ε ^ 2 * (h : ℝ)) := by ring
        linarith only [h1a, h1b]
      have h3 := mul_le_mul_of_nonneg_right hprod_le hKop_nn'
      have h4 := mul_le_mul_of_nonneg_right herr_le (show 0 ≤ ε ^ 2 * (h : ℝ) by positivity)
      have h5 : (C_tot * δ + (1 + C_tot * δ) * (ζ / 8)) * (ε ^ 2 * (h : ℝ)) =
          C_tot * δ * ε ^ 2 * (h : ℝ) + (1 + C_tot * δ) * (ζ / 8) * (ε ^ 2 * (h : ℝ)) := by ring
      have h6 : ζ * (ε ^ 2 * (h : ℝ)) = ζ * ε ^ 2 * (h : ℝ) := by ring
      linarith only [h1, h3, h4, h5, h6]
    have hK_step : (1 + δ) * (1 + K * δ) * ((1 + C_br2 * δ) * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ +
          C_br2 * δ * ε ^ 2 * (h : ℝ)) +
        ((1 + δ) * K * δ + 3 * δ) * ε ^ 2 * (h : ℝ) ≤
        (1 + C_tot * δ) * kin (stdSign (Site 3 L)) (torusGraph 3 L) φ + C_tot * δ * ε ^ 2 * (h : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hcK hK_nn
      have h2 := mul_le_mul_of_nonneg_right hcE (show 0 ≤ ε ^ 2 * (h : ℝ) by positivity)
      linarith only [h1, h2]
    linarith only [hI, hR1, hK_step, hRHS_kin, h3δ]
  -- Apply two_point_realize_density to extract 2 discrete labels (ω₁, ω₂) and weights (p₁, p₂)
  have hS_meas : Measurable S_of := Finset.measurable_sum _ fun X _ =>
    ((measurable_ampl_and_bound (cellIdx l v) X (f X)).1.norm).pow_const 2
  have hSA_eq : (fun ω => S_of ω * ∑ i : Fin nW, (Γ_of ω i).trace.re) =
      fun ω => ∑ Y : Finset (HubbardTexture.T3 L), ∑ x ∈ Ω, ‖amp sg (F_of ω) Y x‖ ^ 2 := by
    funext ω
    rw [Finset.mul_sum]
    simp_rw [fun i => (hΓ_all ω i).2.2.2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, hηsq x, one_mul]
  obtain ⟨ω₁, ω₂, p₁, p₂, hp1, hp2, hp12, hA_real, hB_real⟩ :=
    two_point_realize_density (allMeasure (HubbardTexture.T3 L) (HubbardTexture.T3 L))
      (fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _) hS_meas hS_int.1 hS_int.2
      (by rw [hSA_eq]; exact hΩ_int.1) hSex_int
  rw [hSA_eq, hΩ_int.2] at hA_real
  let ω_pair : Fin 2 → HubbardTexture.T3 L → Label (HubbardTexture.T3 L) := ![ω₁, ω₂]
  let pw : Fin 2 → ℝ := ![p₁, p₂]
  refine ⟨pw, fun k => χ_of (ω_pair k), fun k => Γ_of (ω_pair k), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> simpa [pw]
  · simp [pw, Fin.sum_univ_two, hp12]
  · intro k i; exact ⟨(hΓ_all (ω_pair k) i).1, (hΓ_all (ω_pair k) i).2.1⟩
  · intro k; exact htr_le_h (ω_pair k)
  · simpa [pw, ω_pair, Fin.sum_univ_two] using hA_real
  · have hB' : ∑ k : Fin 2, pw k * ∑ i : Fin nW, excessX .d3 n₀ s₀ μ _ (χ_of (ω_pair k) i) (Γ_of (ω_pair k) i) ≤
        ∫ ω, S_of ω * ∑ i : Fin nW, excessX .d3 n₀ s₀ μ _ (χ_of ω i) (Γ_of ω i) ∂allMeasure _ _ := by
      simpa [pw, ω_pair, Fin.sum_univ_two] using hB_real
    linarith

/-- Fixed-`s₀` version of Hook D-1 (so `lemma_3_1_proved` can share one `s₀` across all components `s`). -/
private theorem kinetic_lower_with_excess_fixed_s0 (d : Dim) (ζ c_min c_max ℓ' : ℝ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hcmin : 0 < c_min) (hcmax : c_min ≤ c_max) (hℓ' : 0 < ℓ') :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (η_max μ_max : ℝ), 0 < η_max → 0 < μ_max →
        ∃ η_scale ε₀ C₁ C_box Q₀ : ℝ,
          0 < η_scale ∧ η_scale ≤ η_max ∧
          0 < ε₀ ∧ c_max * ε₀ ^ 2 ≤ μ_max ∧
          0 < C₁ ∧ 0 < C_box ∧ 0 < Q₀ ∧
          ∀ (ε μ : ℝ) (L h s₀ : ℕ) [NeZero L]
            (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
            (Ω : Finset (Site d.toNat L)),
            0 < ε → ε ≤ ε₀ → C₁ / ε ≤ (L : ℝ) →
            c_min * ε ^ 2 ≤ μ → μ ≤ c_max * ε ^ 2 →
            1 ≤ s₀ →
            η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) →
            Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale →
            1 ≤ h → h ≤ torusSites d L →
            ρ.IsPositive → LinearMap.trace ℂ _ ρ = 1 →
            LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
              electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
            ∃ (nW : ℕ)
              (center : Fin nW → Site d.toNat L)
              (side : Fin nW → ℝ)
              (η : Fin nW → Site d.toNat L → ℝ)
              (mL : ℕ) (pw : Fin mL → ℝ)
              (χ : Fin mL → Fin nW → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
              (Γ : Fin mL → (i : Fin nW) →
                let Qi := windowBox d L (1 / ε) (side i * ε) (center i)
                let Ωzi := liftTorusBox d L (center i) (Ω ∩ Qi)
                Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
              let Qi := fun i => windowBox d L (1 / ε) (side i * ε) (center i)
              let Ωzi := fun i => liftTorusBox d L (center i) (Ω ∩ Qi i)
              (∀ i, 0 < side i ∧ side i ≤ C_box / ε ∧ side i < (L : ℝ) / 2) ∧
              (∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) ∧
              (∀ x, ∑ i, (η i x) ^ 2 = 1) ∧
              (∀ i x, η i x ≠ 0 → x ∈ Qi i) ∧
              (∀ x y, (torusGraph d.toNat L).Adj x y →
                ∑ i, (η i x - η i y) ^ 2 ≤ ζ * ε ^ 2) ∧
              (∑ i, ((Qi i).card : ℝ)) / (torusSites d L : ℝ) ≤ 1 + ζ ∧
              ((Finset.univ.filter fun x : Site d.toNat L =>
                  ¬∃ i, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η i y = 1).card : ℝ) /
                (torusSites d L : ℝ) ≤ ζ ∧
              (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
              (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ ω i x a‖ ^ 2 = 1) ∧
                IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
              (∀ ω, ∑ i, (Γ ω i).trace.re ≤ (h : ℝ)) ∧
              (∑ ω, pw ω * ∑ i, (Γ ω i).trace.re =
                ∑ x ∈ Ω, stateExpect (emptyOp x) ρ) ∧
              let K_op := projectionOp (Site d.toNat L) * hoppingOp (torusGraph d.toNat L) *
                projectionOp (Site d.toNat L) + ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
              μ * (h : ℝ) - (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ) -
                ζ * ε ^ 2 * (h : ℝ) +
                ∑ ω, pw ω * ∑ i, excessX d n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) ≤
              (1 + ζ) * stateExpect K_op ρ + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (emptyOp x) ρ := by
  have hcmax0 : 0 < c_max := lt_of_lt_of_le hcmin hcmax
  cases d with
  | d2 =>
    obtain ⟨n₀, δ_win, hn₀, hδ_win, hδ_win_le, hpure⟩ :=
      retained_excess_pure_2d ζ c_min c_max hζ hζ1 hcmin hcmax
    obtain ⟨C_win, C_box, hC_win, hC_box, hcov⟩ :=
      windowBox_cover .d2 δ_win ℓ' hδ_win (hδ_win_le.trans hζ1) hℓ'
    refine ⟨n₀, hn₀, fun η_max μ_max hηmax hμmax => ?_⟩
    obtain ⟨η_scale, ε₀_p, C₁_p, Q₀, hηs, hηs_max, hε₀_p, hε₀_μ, hC₁_p, hQ₀, hpure⟩ :=
      hpure η_max μ_max C_box hηmax hμmax hC_box
    let ε₀ : ℝ := min ε₀_p (min 1 (η_scale / ((2 : ℝ) ^ n₀ * Real.sqrt c_max)))
    let C₁ : ℝ := max C₁_p C_win
    have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; positivity
    have hε₀_le_p : ε₀ ≤ ε₀_p := min_le_left _ _
    have hε₀_μ' : c_max * ε₀ ^ 2 ≤ μ_max :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε₀.le hε₀_le_p 2) hcmax0.le).trans hε₀_μ
    have hC₁ : 0 < C₁ := lt_of_lt_of_le hC₁_p (le_max_left _ _)
    refine ⟨η_scale, ε₀, C₁, C_box, Q₀, hηs, hηs_max, hε₀, hε₀_μ', hC₁, hC_box, hQ₀, ?_⟩
    intro ε μ L h s₀ _ ρ Ω hε hεle hL hμlo hμhi hs₀ hs1 hs2 hh1 hhN hρ_pos hρ_tr hρ_ran
    have hε_p : ε ≤ ε₀_p := hεle.trans hε₀_le_p
    have hε_1 : ε ≤ 1 := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hL_p : C₁_p / ε ≤ (L : ℝ) := (div_le_div_of_nonneg_right (le_max_left _ _) hε.le).trans hL
    have hL_w : C_win / ε ≤ (L : ℝ) := (div_le_div_of_nonneg_right (le_max_right _ _) hε.le).trans hL
    obtain ⟨nW, center, side, η, hside, hη01, hηsq, hηsupp, hηgrad, hvol, hΩcov, hplat⟩ :=
      hcov ε L Ω hε hε_1 hL_w
    obtain ⟨n_ρ, w, ψ, hw, hwsum, hψ, hρ_dec⟩ :=
      HubbardPlane.state_mixture _ ρ hρ_pos hρ_tr hρ_ran
    have hpure_k : ∀ k : Fin n_ρ,
        ∃ (pw : Fin 2 → ℝ)
          (χ : Fin 2 → Fin nW → (Fin 2 → ℤ) → Fin 2 → ℂ)
          (Γ : Fin 2 → (i : Fin nW) →
            let Qi := windowBox .d2 L (1 / ε) (side i * ε) (center i)
            let Ωzi := liftTorusBox .d2 L (center i) (Ω ∩ Qi)
            Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
          let Qi := fun i => windowBox .d2 L (1 / ε) (side i * ε) (center i)
          let Ωzi := fun i => liftTorusBox .d2 L (center i) (Ω ∩ Qi i)
          (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
          (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ ω i x a‖ ^ 2 = 1) ∧
            IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
          (∀ ω, ∑ i, (Γ ω i).trace.re ≤ (h : ℝ)) ∧
          (∑ ω, pw ω * ∑ i, (Γ ω i).trace.re = ∑ x ∈ Ω, (⟪ψ k, emptyOp x (ψ k)⟫_ℂ).re) ∧
          let K_op := projectionOp (Site 2 L) * hoppingOp (torusGraph 2 L) *
            projectionOp (Site 2 L) + ((2 * Dim.d2.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
          μ * (h : ℝ) - (1 + ζ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) -
            ζ * ε ^ 2 * (h : ℝ) +
            ∑ ω, pw ω * ∑ i, excessX .d2 n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) ≤
          (1 + ζ) * (⟪ψ k, K_op (ψ k)⟫_ℂ).re + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, (⟪ψ k, emptyOp x (ψ k)⟫_ℂ).re := by
      intro k
      obtain ⟨hmem, h1⟩ := hψ k
      obtain ⟨hP, hE⟩ := Submodule.mem_inf.mp hmem
      exact hpure ε μ L h s₀ nW (ψ k) Ω center side η hε hε_p hL_p hμlo hμhi hs₀ hs1 hs2
        hh1 hhN hP hE h1 hside hη01 hηsq hηsupp hηgrad hΩcov
    choose pw_k χ_k Γ_k hpw_nn hpw_sum hχΓ htr_le htr_eq hineq using hpure_k
    let e : Fin n_ρ × Fin 2 ≃ Fin (n_ρ * 2) := finProdFinEquiv
    let pw : Fin (n_ρ * 2) → ℝ := fun idx => w (e.symm idx).1 * pw_k (e.symm idx).1 (e.symm idx).2
    let χ := fun idx => χ_k (e.symm idx).1 (e.symm idx).2
    let Γ := fun idx => Γ_k (e.symm idx).1 (e.symm idx).2
    refine ⟨nW, center, side, η, n_ρ * 2, pw, χ, Γ,
      hside, hη01, hηsq, hηsupp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      exact (hηgrad x y hxy).trans (mul_le_mul_of_nonneg_right hδ_win_le (sq_nonneg ε))
    · exact hvol.trans (by linarith)
    · exact hplat.trans hδ_win_le
    · intro idx; exact mul_nonneg (hw _) (hpw_nn _ _)
    · rw [← e.sum_comp]
      simp only [pw, Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hpw_sum, mul_one]
      exact hwsum
    · intro idx i; exact hχΓ _ _ i
    · intro idx; exact htr_le _ _
    · rw [← e.sum_comp]
      simp only [pw, Γ, Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      have hL_sum : ∑ k : Fin n_ρ, ∑ b : Fin 2, w k * pw_k k b * ∑ i, (Γ_k k b i).trace.re =
          ∑ k : Fin n_ρ, w k * ∑ x ∈ Ω, (⟪ψ k, emptyOp x (ψ k)⟫_ℂ).re := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [mul_assoc, ← Finset.mul_sum, htr_eq k]
      rw [hL_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hρ_dec, DropletFinal.stateExpect_mixture]; rfl
    · let K_op := projectionOp (Site Dim.d2.toNat L) * hoppingOp (torusGraph Dim.d2.toNat L) *
        projectionOp (Site Dim.d2.toNat L) + ((2 * Dim.d2.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
      have hEx_sum : ∑ idx : Fin (n_ρ * 2), pw idx * ∑ i : Fin nW,
            excessX .d2 n₀ s₀ μ _ (χ idx i) (Γ idx i) =
          ∑ k : Fin n_ρ, w k * ∑ b : Fin 2, pw_k k b * ∑ i : Fin nW,
            excessX .d2 n₀ s₀ μ _ (χ_k k b i) (Γ_k k b i) := by
        rw [← e.sum_comp]
        simp only [pw, χ, Γ, Equiv.symm_apply_apply]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
      have hRHS_eq : (1 + ζ) * stateExpect K_op ρ + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (emptyOp x) ρ =
          ∑ k : Fin n_ρ, w k * ((1 + ζ) * (⟪ψ k, K_op (ψ k)⟫_ℂ).re +
            Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, (⟪ψ k, emptyOp x (ψ k)⟫_ℂ).re) := by
        have hK_mix : stateExpect K_op ρ = ∑ k : Fin n_ρ, w k * (⟪ψ k, K_op (ψ k)⟫_ℂ).re := by
          rw [hρ_dec, DropletFinal.stateExpect_mixture]; rfl
        have hE_mix : ∀ x : Site Dim.d2.toNat L, stateExpect (emptyOp x) ρ =
            ∑ k : Fin n_ρ, w k * (⟪ψ k, emptyOp x (ψ k)⟫_ℂ).re := fun x => by
          rw [hρ_dec, DropletFinal.stateExpect_mixture]; rfl
        rw [hK_mix]; simp_rw [hE_mix, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        · rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum]; ring
      change μ * (h : ℝ) - (1 + ζ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) -
        ζ * ε ^ 2 * (h : ℝ) + _ ≤ (1 + ζ) * stateExpect K_op ρ + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (emptyOp x) ρ
      rw [hEx_sum, hRHS_eq]
      let C_lhs : ℝ := μ * (h : ℝ) - (1 + ζ) * fermiL1 .d2 * μ ^ (1 + Dim.d2.toReal / 2) * (Ω.card : ℝ) -
        ζ * ε ^ 2 * (h : ℝ)
      have hC_lhs : C_lhs = ∑ k : Fin n_ρ, w k * C_lhs := by rw [← Finset.sum_mul, hwsum, one_mul]
      calc C_lhs + ∑ k : Fin n_ρ, w k * ∑ b : Fin 2, pw_k k b * ∑ i : Fin nW,
              excessX .d2 n₀ s₀ μ _ (χ_k k b i) (Γ_k k b i)
          = ∑ k : Fin n_ρ, w k * (C_lhs + ∑ b : Fin 2, pw_k k b * ∑ i : Fin nW,
              excessX .d2 n₀ s₀ μ _ (χ_k k b i) (Γ_k k b i)) := by
            nth_rw 1 [hC_lhs]; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hineq k) (hw k)
  | d3 =>
    obtain ⟨n₀, δ_win, hn₀, hδ_win, hδ_win_le, hpure⟩ :=
      retained_excess_pure_3d ζ c_min c_max hζ hζ1 hcmin hcmax
    obtain ⟨C_win, C_box, hC_win, hC_box, hcov⟩ :=
      windowBox_cover .d3 δ_win ℓ' hδ_win (hδ_win_le.trans hζ1) hℓ'
    refine ⟨n₀, hn₀, fun η_max μ_max hηmax hμmax => ?_⟩
    obtain ⟨η_scale, ε₀_p, C₁_p, Q₀, hηs, hηs_max, hε₀_p, hε₀_μ, hC₁_p, hQ₀, hpure⟩ :=
      hpure η_max μ_max C_box hηmax hμmax hC_box
    let ε₀ : ℝ := min ε₀_p (min 1 (η_scale / ((2 : ℝ) ^ n₀ * Real.sqrt c_max)))
    let C₁ : ℝ := max C₁_p C_win
    have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; positivity
    have hε₀_le_p : ε₀ ≤ ε₀_p := min_le_left _ _
    have hε₀_μ' : c_max * ε₀ ^ 2 ≤ μ_max :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε₀.le hε₀_le_p 2) hcmax0.le).trans hε₀_μ
    have hC₁ : 0 < C₁ := lt_of_lt_of_le hC₁_p (le_max_left _ _)
    refine ⟨η_scale, ε₀, C₁, C_box, Q₀, hηs, hηs_max, hε₀, hε₀_μ', hC₁, hC_box, hQ₀, ?_⟩
    intro ε μ L h s₀ _ ρ Ω hε hεle hL hμlo hμhi hs₀ hs1 hs2 hh1 hhN hρ_pos hρ_tr hρ_ran
    have hε_p : ε ≤ ε₀_p := hεle.trans hε₀_le_p
    have hε_1 : ε ≤ 1 := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hL_p : C₁_p / ε ≤ (L : ℝ) := (div_le_div_of_nonneg_right (le_max_left _ _) hε.le).trans hL
    have hL_w : C_win / ε ≤ (L : ℝ) := (div_le_div_of_nonneg_right (le_max_right _ _) hε.le).trans hL
    obtain ⟨nW, center, side, η, hside, hη01, hηsq, hηsupp, hηgrad, hvol, hΩcov, hplat⟩ :=
      hcov ε L Ω hε hε_1 hL_w
    obtain ⟨n_ρ, w, ψ, hw, hwsum, hψ, hρ_dec⟩ :=
      HubbardPlane.state_mixture _ ρ hρ_pos hρ_tr hρ_ran
    have hpure_k : ∀ k : Fin n_ρ,
        ∃ (pw : Fin 2 → ℝ)
          (χ : Fin 2 → Fin nW → (Fin 3 → ℤ) → Fin 2 → ℂ)
          (Γ : Fin 2 → (i : Fin nW) →
            let Qi := windowBox .d3 L (1 / ε) (side i * ε) (center i)
            let Ωzi := liftTorusBox .d3 L (center i) (Ω ∩ Qi)
            Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
          let Qi := fun i => windowBox .d3 L (1 / ε) (side i * ε) (center i)
          let Ωzi := fun i => liftTorusBox .d3 L (center i) (Ω ∩ Qi i)
          (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
          (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ ω i x a‖ ^ 2 = 1) ∧
            IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
          (∀ ω, ∑ i, (Γ ω i).trace.re ≤ (h : ℝ)) ∧
          (∑ ω, pw ω * ∑ i, (Γ ω i).trace.re = ∑ x ∈ Ω, (⟪ψ k, emptyOp x (ψ k)⟫_ℂ).re) ∧
          let K_op := projectionOp (Site 3 L) * hoppingOp (torusGraph 3 L) *
            projectionOp (Site 3 L) + ((2 * Dim.d3.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
          μ * (h : ℝ) - (1 + ζ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) -
            ζ * ε ^ 2 * (h : ℝ) +
            ∑ ω, pw ω * ∑ i, excessX .d3 n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) ≤
          (1 + ζ) * (⟪ψ k, K_op (ψ k)⟫_ℂ).re + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, (⟪ψ k, emptyOp x (ψ k)⟫_ℂ).re := by
      intro k
      obtain ⟨hmem, h1⟩ := hψ k
      obtain ⟨hP, hE⟩ := Submodule.mem_inf.mp hmem
      exact hpure ε μ L h s₀ nW (ψ k) Ω center side η hε hε_p hL_p hμlo hμhi hs₀ hs1 hs2
        hh1 hhN hP hE h1 hside hη01 hηsq hηsupp hηgrad hΩcov
    choose pw_k χ_k Γ_k hpw_nn hpw_sum hχΓ htr_le htr_eq hineq using hpure_k
    let e : Fin n_ρ × Fin 2 ≃ Fin (n_ρ * 2) := finProdFinEquiv
    let pw : Fin (n_ρ * 2) → ℝ := fun idx => w (e.symm idx).1 * pw_k (e.symm idx).1 (e.symm idx).2
    let χ := fun idx => χ_k (e.symm idx).1 (e.symm idx).2
    let Γ := fun idx => Γ_k (e.symm idx).1 (e.symm idx).2
    refine ⟨nW, center, side, η, n_ρ * 2, pw, χ, Γ,
      hside, hη01, hηsq, hηsupp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      exact (hηgrad x y hxy).trans (mul_le_mul_of_nonneg_right hδ_win_le (sq_nonneg ε))
    · exact hvol.trans (by linarith)
    · exact hplat.trans hδ_win_le
    · intro idx; exact mul_nonneg (hw _) (hpw_nn _ _)
    · rw [← e.sum_comp]
      simp only [pw, Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hpw_sum, mul_one]
      exact hwsum
    · intro idx i; exact hχΓ _ _ i
    · intro idx; exact htr_le _ _
    · rw [← e.sum_comp]
      simp only [pw, Γ, Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      have hL_sum : ∑ k : Fin n_ρ, ∑ b : Fin 2, w k * pw_k k b * ∑ i, (Γ_k k b i).trace.re =
          ∑ k : Fin n_ρ, w k * ∑ x ∈ Ω, (⟪ψ k, emptyOp x (ψ k)⟫_ℂ).re := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [mul_assoc, ← Finset.mul_sum, htr_eq k]
      rw [hL_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hρ_dec, DropletFinal.stateExpect_mixture]; rfl
    · let K_op := projectionOp (Site Dim.d3.toNat L) * hoppingOp (torusGraph Dim.d3.toNat L) *
        projectionOp (Site Dim.d3.toNat L) + ((2 * Dim.d3.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
      have hEx_sum : ∑ idx : Fin (n_ρ * 2), pw idx * ∑ i : Fin nW,
            excessX .d3 n₀ s₀ μ _ (χ idx i) (Γ idx i) =
          ∑ k : Fin n_ρ, w k * ∑ b : Fin 2, pw_k k b * ∑ i : Fin nW,
            excessX .d3 n₀ s₀ μ _ (χ_k k b i) (Γ_k k b i) := by
        rw [← e.sum_comp]
        simp only [pw, χ, Γ, Equiv.symm_apply_apply]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
      have hRHS_eq : (1 + ζ) * stateExpect K_op ρ + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (emptyOp x) ρ =
          ∑ k : Fin n_ρ, w k * ((1 + ζ) * (⟪ψ k, K_op (ψ k)⟫_ℂ).re +
            Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, (⟪ψ k, emptyOp x (ψ k)⟫_ℂ).re) := by
        have hK_mix : stateExpect K_op ρ = ∑ k : Fin n_ρ, w k * (⟪ψ k, K_op (ψ k)⟫_ℂ).re := by
          rw [hρ_dec, DropletFinal.stateExpect_mixture]; rfl
        have hE_mix : ∀ x : Site Dim.d3.toNat L, stateExpect (emptyOp x) ρ =
            ∑ k : Fin n_ρ, w k * (⟪ψ k, emptyOp x (ψ k)⟫_ℂ).re := fun x => by
          rw [hρ_dec, DropletFinal.stateExpect_mixture]; rfl
        rw [hK_mix]; simp_rw [hE_mix, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        · rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum]; ring
      change μ * (h : ℝ) - (1 + ζ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) -
        ζ * ε ^ 2 * (h : ℝ) + _ ≤ (1 + ζ) * stateExpect K_op ρ + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (emptyOp x) ρ
      rw [hEx_sum, hRHS_eq]
      let C_lhs : ℝ := μ * (h : ℝ) - (1 + ζ) * fermiL1 .d3 * μ ^ (1 + Dim.d3.toReal / 2) * (Ω.card : ℝ) -
        ζ * ε ^ 2 * (h : ℝ)
      have hC_lhs : C_lhs = ∑ k : Fin n_ρ, w k * C_lhs := by rw [← Finset.sum_mul, hwsum, one_mul]
      calc C_lhs + ∑ k : Fin n_ρ, w k * ∑ b : Fin 2, pw_k k b * ∑ i : Fin nW,
              excessX .d3 n₀ s₀ μ _ (χ_k k b i) (Γ_k k b i)
          = ∑ k : Fin n_ρ, w k * (C_lhs + ∑ b : Fin 2, pw_k k b * ∑ i : Fin nW,
              excessX .d3 n₀ s₀ μ _ (χ_k k b i) (Γ_k k b i)) := by
            nth_rw 1 [hC_lhs]; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hineq k) (hw k)

/-- **Hook D-1 (Equation (3.3) with genuine retained `excessX`, box-lift coupling, trace coupling,
IMS gradient, whole-window plateau containment, and composable Lemma 2.1 scaling).** -/
theorem kinetic_lower_with_excess (d : Dim) (ζ c_min c_max ℓ' : ℝ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hcmin : 0 < c_min) (hcmax : c_min ≤ c_max) (hℓ' : 0 < ℓ') :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (η_max μ_max : ℝ), 0 < η_max → 0 < μ_max →
        ∃ η_scale ε₀ C₁ C_box Q₀ : ℝ,
          0 < η_scale ∧ η_scale ≤ η_max ∧
          0 < ε₀ ∧ c_max * ε₀ ^ 2 ≤ μ_max ∧
          0 < C₁ ∧ 0 < C_box ∧ 0 < Q₀ ∧
          ∀ (ε μ : ℝ) (L h : ℕ) [NeZero L]
            (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
            (Ω : Finset (Site d.toNat L)),
            0 < ε → ε ≤ ε₀ → C₁ / ε ≤ (L : ℝ) →
            c_min * ε ^ 2 ≤ μ → μ ≤ c_max * ε ^ 2 →
            1 ≤ h → h ≤ torusSites d L →
            ρ.IsPositive → LinearMap.trace ℂ _ ρ = 1 →
            LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
              electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
            ∃ (s₀ nW : ℕ)
              (center : Fin nW → Site d.toNat L)
              (side : Fin nW → ℝ)
              (η : Fin nW → Site d.toNat L → ℝ)
              (mL : ℕ) (pw : Fin mL → ℝ)
              (χ : Fin mL → Fin nW → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
              (Γ : Fin mL → (i : Fin nW) →
                let Qi := windowBox d L (1 / ε) (side i * ε) (center i)
                let Ωzi := liftTorusBox d L (center i) (Ω ∩ Qi)
                Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
              let Qi := fun i => windowBox d L (1 / ε) (side i * ε) (center i)
              let Ωzi := fun i => liftTorusBox d L (center i) (Ω ∩ Qi i)
              1 ≤ s₀ ∧
              η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ∧
              Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale ∧
              (∀ i, 0 < side i ∧ side i ≤ C_box / ε ∧ side i < (L : ℝ) / 2) ∧
              (∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) ∧
              (∀ x, ∑ i, (η i x) ^ 2 = 1) ∧
              (∀ i x, η i x ≠ 0 → x ∈ Qi i) ∧
              (∀ x y, (torusGraph d.toNat L).Adj x y →
                ∑ i, (η i x - η i y) ^ 2 ≤ ζ * ε ^ 2) ∧
              (∑ i, ((Qi i).card : ℝ)) / (torusSites d L : ℝ) ≤ 1 + ζ ∧
              ((Finset.univ.filter fun x : Site d.toNat L =>
                  ¬∃ i, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η i y = 1).card : ℝ) /
                (torusSites d L : ℝ) ≤ ζ ∧
              (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
              (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ ω i x a‖ ^ 2 = 1) ∧
                IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
              (∀ ω, ∑ i, (Γ ω i).trace.re ≤ (h : ℝ)) ∧
              (∑ ω, pw ω * ∑ i, (Γ ω i).trace.re =
                ∑ x ∈ Ω, stateExpect (emptyOp x) ρ) ∧
              let K_op := projectionOp (Site d.toNat L) * hoppingOp (torusGraph d.toNat L) *
                projectionOp (Site d.toNat L) + ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
              μ * (h : ℝ) - (1 + ζ) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω.card : ℝ) -
                ζ * ε ^ 2 * (h : ℝ) +
                ∑ ω, pw ω * ∑ i, excessX d n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) ≤
              (1 + ζ) * stateExpect K_op ρ + Q₀ * ε ^ 2 * ∑ x ∈ Ωᶜ, stateExpect (emptyOp x) ρ := by
  have hcmax0 : 0 < c_max := lt_of_lt_of_le hcmin hcmax
  obtain ⟨n₀, hn₀, hfix⟩ := kinetic_lower_with_excess_fixed_s0 d ζ c_min c_max ℓ' hζ hζ1 hcmin hcmax hℓ'
  refine ⟨n₀, hn₀, fun η_max μ_max hηmax hμmax => ?_⟩
  obtain ⟨η_scale, ε₀_f, C₁, C_box, Q₀, hηs, hηs_max, hε₀_f, hε₀_μ, hC₁, hC_box, hQ₀, hfix⟩ :=
    hfix η_max μ_max hηmax hμmax
  let ε₀ : ℝ := min ε₀_f (η_scale / ((2 : ℝ) ^ n₀ * Real.sqrt c_max))
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; positivity
  have hε₀_μ' : c_max * ε₀ ^ 2 ≤ μ_max :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε₀.le (min_le_left _ _) 2) hcmax0.le).trans hε₀_μ
  refine ⟨η_scale, ε₀, C₁, C_box, Q₀, hηs, hηs_max, hε₀, hε₀_μ', hC₁, hC_box, hQ₀, ?_⟩
  intro ε μ L h _ ρ Ω hε hεle hL hμlo hμhi hh1 hhN hρ_pos hρ_tr hρ_ran
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμlo
  have hsqμ : Real.sqrt μ * (2 : ℝ) ^ n₀ ≤ η_scale := by
    have h1 : Real.sqrt μ ≤ Real.sqrt c_max * ε := by
      refine (Real.sqrt_le_sqrt hμhi).trans (le_of_eq ?_)
      rw [Real.sqrt_mul hcmax0.le, Real.sqrt_sq hε.le]
    have h2 : ε * ((2 : ℝ) ^ n₀ * Real.sqrt c_max) ≤ η_scale :=
      (le_div_iff₀ (by positivity)).mp (hεle.trans (min_le_right _ _))
    calc Real.sqrt μ * (2 : ℝ) ^ n₀ ≤ (Real.sqrt c_max * ε) * (2 : ℝ) ^ n₀ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε * ((2 : ℝ) ^ n₀ * Real.sqrt c_max) := by ring
      _ ≤ η_scale := h2
  obtain ⟨s₀, hs₀, hs1, hs2⟩ := choose_s0_scale n₀ hηs hμ0 hsqμ
  obtain ⟨nW, center, side, η, mL, pw, χ, Γ, hrest⟩ :=
    hfix ε μ L h s₀ ρ Ω hε (hεle.trans (min_le_left _ _)) hL hμlo hμhi hs₀ hs1 hs2 hh1 hhN hρ_pos hρ_tr hρ_ran
  exact ⟨s₀, nW, center, side, η, mL, pw, χ, Γ, hs₀, hs1, hs2, hrest⟩

end RetainedExcess

/-! ### Section 5: Helpers for Lemma 3.1 (finite `c` and infinite-scaling regimes) -/

section Lemma31Helpers

private lemma subst3 {α β γ : Type*} {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) {P : α → β → γ → Prop} (h : P a₁ b₁ c₁) :
    P a₂ b₂ c₂ := by subst ha; subst hb; subst hc; exact h

private lemma subst4 {α β γ δ : Type*} {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ} {d₁ d₂ : δ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) {P : α → β → γ → δ → Prop}
    (h : P a₁ b₁ c₁ d₁) : P a₂ b₂ c₂ d₂ := by subst ha; subst hb; subst hc; subst hd; exact h

private lemma exchangeDensity_pos (d : Dim) : 0 < exchangeDensity d.toNat :=
  (HubbardCoexistence.Phys.exchange_density_tendsto d.toNat (by cases d <;> simp [Dim.toNat])).2

private lemma unitBallVol_pos (d : Dim) : 0 < unitBallVol d := by
  cases d <;> unfold unitBallVol <;> positivity

private lemma fermiL1_pos (d : Dim) : 0 < fermiL1 d := by
  cases d <;> unfold fermiL1 unitBallVol Dim.toReal Dim.toNat <;> positivity

private lemma kappaConst_pos (d : Dim) : 0 < kappaConst d := by
  unfold kappaConst
  exact Real.rpow_pos_of_pos (div_pos (exchangeDensity_pos d) (fermiL1_pos d)) _

private lemma fermiL1_kappaConst (d : Dim) :
    fermiL1 d * kappaConst d ^ (1 + d.toReal / 2) = exchangeDensity d.toNat := by
  unfold kappaConst
  rw [← Real.rpow_mul (div_nonneg (exchangeDensity_pos d).le (fermiL1_pos d).le)]
  have hexp : 2 / (d.toReal + 2) * (1 + d.toReal / 2) = 1 := by
    cases d <;> norm_num [Dim.toReal]
  rw [hexp, Real.rpow_one, mul_div_cancel₀ _ (fermiL1_pos d).ne']

private lemma rhoStarConst_pos (d : Dim) : 0 < rhoStarConst d := by
  unfold rhoStarConst fermiDensity
  have h1 := unitBallVol_pos d
  have h2 := kappaConst_pos d
  positivity

private lemma fermiEnergy_pos (d : Dim) {c : ℝ} (hc : 0 < c) : 0 < fermiEnergy d c := by
  unfold fermiEnergy
  split_ifs
  · exact kappaConst_pos d
  · have h1 := unitBallVol_pos d
    exact Real.rpow_pos_of_pos (by positivity) _

private lemma fermiEnergyInf_pos (d : Dim) : 0 < fermiEnergyInf d := by
  unfold fermiEnergyInf
  have h1 := unitBallVol_pos d
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma fermiDensity_fermiEnergy_gt (d : Dim) {c : ℝ} (hgt : rhoStarConst d < c) :
    fermiDensity d (fermiEnergy d c) = c := by
  have hc : 0 < c := (rhoStarConst_pos d).trans hgt
  unfold fermiEnergy
  rw [if_neg (not_le.mpr hgt)]
  unfold fermiDensity
  have h1 := unitBallVol_pos d
  rw [← Real.rpow_mul (by positivity)]
  have hexp : 2 / d.toReal * (d.toReal / 2) = 1 := by cases d <;> norm_num [Dim.toReal]
  rw [hexp, Real.rpow_one]
  field_simp [h1.ne', Real.pi_ne_zero]

private lemma fermiL1_fermiEnergy_gt (d : Dim) {c : ℝ} (hgt : rhoStarConst d < c) :
    exchangeDensity d.toNat < fermiL1 d * fermiEnergy d c ^ (1 + d.toReal / 2) := by
  have hc : 0 < c := (rhoStarConst_pos d).trans hgt
  have hκ_lt : kappaConst d < fermiEnergy d c := by
    by_contra hle
    push_neg at hle
    have h1 : fermiDensity d (fermiEnergy d c) ≤ fermiDensity d (kappaConst d) := by
      unfold fermiDensity
      have hv := unitBallVol_pos d
      have hd0 : 0 ≤ d.toReal / 2 := by cases d <;> norm_num [Dim.toReal]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (fermiEnergy_pos d hc).le hle hd0) (by positivity)
    rw [fermiDensity_fermiEnergy_gt d hgt] at h1
    exact not_le_of_gt hgt h1
  rw [← fermiL1_kappaConst d]
  have hd : 0 < 1 + d.toReal / 2 := by cases d <;> norm_num [Dim.toReal]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (kappaConst_pos d).le hκ_lt hd) (fermiL1_pos d)

private lemma polaronR_pos (d : Dim) {U : ℝ} (hU : 0 < U) : 0 < polaronR d U := by
  unfold polaronR exchangeJ
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma polaronR_neg2_eq_inv_sq (d : Dim) (U : ℝ) :
    polaronR d U ^ (-2 : ℤ) = (polaronR d U)⁻¹ ^ 2 := by
  rw [zpow_neg, zpow_two, inv_pow, sq]

private lemma polaronR_neg2_rpow_eq_J (d : Dim) {U : ℝ} (hU : 0 < U) :
    (polaronR d U ^ (-2 : ℤ)) ^ (1 + d.toReal / 2) = exchangeJ U := by
  have hJ : 0 < exchangeJ U := by unfold exchangeJ; positivity
  rw [show polaronR d U ^ (-2 : ℤ) = polaronR d U ^ (-2 : ℝ) from by
    exact_mod_cast (Real.rpow_intCast (polaronR d U) (-2)).symm]
  unfold polaronR
  rw [← Real.rpow_mul hJ.le, ← Real.rpow_mul hJ.le]
  have hexp : -(1 : ℝ) / (d.toReal + 2) * (-2 : ℝ) * (1 + d.toReal / 2) = 1 := by
    cases d <;> norm_num [Dim.toReal]
  rw [hexp, Real.rpow_one]

private lemma polaronR_neg2_rpow_half_d (d : Dim) {U : ℝ} (hU : 0 < U) :
    (polaronR d U ^ (-2 : ℤ)) ^ (d.toReal / 2) = polaronR d U ^ (-d.toReal) := by
  have hR := polaronR_pos d hU
  rw [show polaronR d U ^ (-2 : ℤ) = polaronR d U ^ (-2 : ℝ) from by
    exact_mod_cast (Real.rpow_intCast (polaronR d U) (-2)).symm]
  rw [← Real.rpow_mul hR.le]
  congr 1; ring

private lemma polaronR_neg2_mul_negd_eq_J (d : Dim) {U : ℝ} (hU : 0 < U) :
    polaronR d U ^ (-2 : ℤ) * polaronR d U ^ (-d.toReal) = exchangeJ U := by
  have hJ : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hR := polaronR_pos d hU
  rw [show polaronR d U ^ (-2 : ℤ) = polaronR d U ^ (-2 : ℝ) from by
    exact_mod_cast (Real.rpow_intCast (polaronR d U) (-2)).symm, ← Real.rpow_add hR]
  unfold polaronR
  rw [← Real.rpow_mul hJ.le]
  have hexp : -(1 : ℝ) / (d.toReal + 2) * (-2 + -d.toReal) = 1 := by
    cases d <;> norm_num [Dim.toReal]
  rw [hexp, Real.rpow_one]

private lemma weylK_eq_fermiEnergyInf (d : Dim) :
    fermiEnergyInf d - fermiL1 d * fermiEnergyInf d ^ (1 + d.toReal / 2) =
      HubbardDoping.Weyl.weylK d.toNat := by
  cases d with
  | d2 =>
    rw [show Dim.d2.toNat = 2 from rfl, HubbardDoping.Weyl.weylK_two]
    unfold fermiEnergyInf fermiL1 unitBallVol Dim.toReal Dim.toNat
    have h1 : ((2 * Real.pi) ^ 2 / Real.pi) ^ (2 / (2 : ℝ)) = 4 * Real.pi := by
      rw [show (2 / (2 : ℝ)) = 1 by norm_num, Real.rpow_one]
      field_simp [Real.pi_ne_zero]; ring
    rw [h1, show (1 + (2 : ℝ) / 2) = (2 : ℝ) by norm_num, Real.rpow_two]
    field_simp [Real.pi_ne_zero]; ring
  | d3 =>
    rw [show Dim.d3.toNat = 3 from rfl, HubbardDoping.Weyl.weylK_three]
    unfold fermiEnergyInf fermiL1 unitBallVol Dim.toReal Dim.toNat
    have hbase : (2 * Real.pi) ^ 3 / (4 * Real.pi / 3) = 6 * Real.pi ^ 2 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hbase]
    have hpos : (0 : ℝ) < 6 * Real.pi ^ 2 := by positivity
    rw [← Real.rpow_mul hpos.le]
    have hexp : (2 : ℝ) / 3 * (1 + 3 / 2) = 1 + (2 : ℝ) / 3 := by norm_num
    rw [hexp, Real.rpow_add hpos, Real.rpow_one]
    have hcoeff : (1 + (3 : ℝ) / 2)⁻¹ * (4 * Real.pi / 3 / (2 * Real.pi) ^ 3) * (6 * Real.pi ^ 2) = 2 / 5 := by
      field_simp [Real.pi_ne_zero]; ring
    calc (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) -
          (1 + (3 : ℝ) / 2)⁻¹ * (4 * Real.pi / 3 / (2 * Real.pi) ^ 3) *
            (6 * Real.pi ^ 2 * (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3))
        = (1 - (1 + (3 : ℝ) / 2)⁻¹ * (4 * Real.pi / 3 / (2 * Real.pi) ^ 3) * (6 * Real.pi ^ 2)) *
            (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) := by ring
      _ = 3 / 5 * (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3) := by rw [hcoeff]; ring

private lemma momTrace_one_eq_trace {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    momTrace (fun _ => 1) Ω Γ = Γ.trace.re := by
  unfold momTrace
  simp only [one_mul]
  have hint : ∀ (x y : ↥Ω) (i : Fin 2),
      Integrable (fun p : TorMom d => (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, i) (y, i)) :=
    fun x y i => ((UnitAddTorus.mFourier _).continuous.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_all : Integrable (fun p : TorMom d =>
      ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2, (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, i) (y, i)) :=
    integrable_finsetSum Finset.univ fun x _ =>
      integrable_finsetSum Finset.univ fun y _ =>
        integrable_finsetSum Finset.univ fun i _ => hint x y i
  have hre := integral_re hint_all
  change (∫ p : TorMom d, RCLike.re (K := ℂ) _) = _
  rw [hre]
  change Complex.re (∫ p : TorMom d, _) = _
  rw [integral_finsetSum Finset.univ fun x _ => integrable_finsetSum Finset.univ fun y _ =>
    integrable_finsetSum Finset.univ fun i _ => hint x y i, Complex.re_sum]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum Finset.univ fun y _ => integrable_finsetSum Finset.univ fun i _ => hint x y i,
    Complex.re_sum]
  have hy : ∀ y : ↥Ω, (∫ p : TorMom d, ∑ i : Fin 2, (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, i) (y, i)).re =
      if y = x then ∑ i : Fin 2, (Γ (x, i) (x, i)).re else 0 := by
    intro y
    rw [integral_finsetSum Finset.univ fun i _ => hint x y i, Complex.re_sum]
    by_cases hyx : y = x
    · subst hyx
      rw [if_pos rfl]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_mul_const, mFourier_int_ite, if_pos (sub_self _), one_mul]
    · rw [if_neg hyx]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_mul_const, mFourier_int_ite, if_neg (sub_ne_zero.mpr (fun h => hyx (Subtype.ext h))),
        zero_mul, Complex.zero_re]
  simp_rw [hy, Finset.sum_ite_eq', Finset.mem_univ]
  simp

private lemma momTrace_fermiInd_add_compl (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ)
    (Ω : Finset (Fin d.toNat → ℤ)) (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    momTrace (fermiInd d n₀ s₀ μ) Ω Γ + momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ω Γ =
      Γ.trace.re := by
  let ker : TorMom d.toNat → ℝ := fun p =>
    (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
      (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, i) (y, i)).re
  have hker_cont : Continuous ker :=
    Complex.continuous_re.comp (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      continuous_finsetSum _ fun _ _ => (UnitAddTorus.mFourier _).continuous.mul continuous_const)
  have hker_int : Integrable ker :=
    hker_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw_cont : Continuous (multiW d n₀ s₀) := by
    unfold multiW scaleAvg
    refine continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_finsetSum _ fun s _ =>
        (((UnitAddTorus.mFourier _).continuous.sub continuous_const).norm.pow 2).div_const _))
  have hind_meas : Measurable (fermiInd d n₀ s₀ μ) := by
    unfold fermiInd
    exact Measurable.ite (isOpen_lt hw_cont continuous_const).measurableSet measurable_const measurable_const
  have hind_int : Integrable (fun p => fermiInd d n₀ s₀ μ p * ker p) := by
    refine Integrable.mono' hker_int.norm (hind_meas.aestronglyMeasurable.mul hker_cont.aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |fermiInd d n₀ s₀ μ p| ≤ 1 := by unfold fermiInd; split_ifs <;> norm_num
    calc |fermiInd d n₀ s₀ μ p| * |ker p| ≤ 1 * |ker p| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = ‖ker p‖ := by rw [one_mul, Real.norm_eq_abs]
  have hcompl_int : Integrable (fun p => (1 - fermiInd d n₀ s₀ μ p) * ker p) := by
    have : (fun p => (1 - fermiInd d n₀ s₀ μ p) * ker p) = fun p => ker p - fermiInd d n₀ s₀ μ p * ker p :=
      funext fun p => by ring
    rw [this]; exact hker_int.sub hind_int
  change (∫ p, fermiInd d n₀ s₀ μ p * ker p) + (∫ p, (1 - fermiInd d n₀ s₀ μ p) * ker p) = Γ.trace.re
  rw [← integral_add hind_int hcompl_int]
  have heq : (fun p => fermiInd d n₀ s₀ μ p * ker p + (1 - fermiInd d n₀ s₀ μ p) * ker p) =
      fun p => (1 : ℝ) * ker p := funext fun p => by ring
  rw [heq]
  exact momTrace_one_eq_trace Ω Γ

private lemma momTrace_nonneg_of_psd {d : ℕ} {f : TorMom d → ℝ} (hf : ∀ p, 0 ≤ f p)
    (Ω : Finset (Fin d → ℤ)) {Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ} (hΓ : Γ.PosSemidef) :
    0 ≤ momTrace f Ω Γ := by
  unfold momTrace
  refine integral_nonneg fun p => mul_nonneg (hf p) ?_
  have hker_eq : (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ a : Fin 2,
      (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, a) (y, a)).re =
      ∑ a : Fin 2, (star (fun q : ↥Ω × Fin 2 => if q.2 = a then (UnitAddTorus.mFourier q.1.1 p : ℂ) else 0) ⬝ᵥ
        Γ *ᵥ (fun q : ↥Ω × Fin 2 => if q.2 = a then (UnitAddTorus.mFourier q.1.1 p : ℂ) else 0)).re := by
    rw [← Complex.re_sum]; congr 1
    have ha : ∀ a : Fin 2,
        star (fun q : ↥Ω × Fin 2 => if q.2 = a then (UnitAddTorus.mFourier q.1.1 p : ℂ) else 0) ⬝ᵥ
          Γ *ᵥ (fun q : ↥Ω × Fin 2 => if q.2 = a then (UnitAddTorus.mFourier q.1.1 p : ℂ) else 0) =
        ∑ x : ↥Ω, ∑ y : ↥Ω, (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, a) (y, a) := by
      intro a
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]
          have hmf : (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) =
              star (UnitAddTorus.mFourier x.1 p : ℂ) * (UnitAddTorus.mFourier y.1 p : ℂ) := by
            have h1 : UnitAddTorus.mFourier (y.1 - x.1) p =
                UnitAddTorus.mFourier (-x.1) p * UnitAddTorus.mFourier y.1 p := by
              rw [sub_eq_neg_add, UnitAddTorus.mFourier_add]
            rw [h1, UnitAddTorus.mFourier_neg]
            rfl
          rw [hmf]; ring
        · intro b _ hba; simp [hba]
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro b _ hba; simp [hba]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp_rw [ha]
    calc _ = ∑ x : ↥Ω, ∑ a : Fin 2, ∑ y : ↥Ω,
            (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, a) (y, a) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hker_eq]
  refine Finset.sum_nonneg fun a _ => ?_
  let v : ↥Ω × Fin 2 → ℂ := fun q => if q.2 = a then (UnitAddTorus.mFourier q.1.1 p : ℂ) else 0
  have h1 := hΓ.2 (Finsupp.equivFunOnFinite.symm v)
  have h2 : (Finsupp.equivFunOnFinite.symm v).sum
      (fun i xi => (Finsupp.equivFunOnFinite.symm v).sum fun j xj => star xi * Γ i j * xj) =
      star v ⬝ᵥ Γ *ᵥ v := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      change star (v i) * Γ i j * v j = star (v i) * (Γ i j * v j); ring
  rw [h2] at h1
  exact (Complex.le_def.mp h1).1

private lemma window_omega_card_bounds (d : Dim) {L nW : ℕ} [NeZero L]
    (Ω : Finset (Site d.toNat L)) (Qi : Fin nW → Finset (Site d.toNat L))
    (η : Fin nW → Site d.toNat L → ℝ) {ζ : ℝ}
    (hηsq : ∀ x, ∑ i, (η i x) ^ 2 = 1)
    (hηsupp : ∀ i x, η i x ≠ 0 → x ∈ Qi i)
    (hvol : (∑ i, ((Qi i).card : ℝ)) / (torusSites d L : ℝ) ≤ 1 + ζ) :
    (Ω.card : ℝ) ≤ ∑ i, ((Ω ∩ Qi i).card : ℝ) ∧
    ∑ i, ((Ω ∩ Qi i).card : ℝ) ≤ (Ω.card : ℝ) + ζ * (torusSites d L : ℝ) := by
  have hcov_pt : ∀ x : Site d.toNat L, 1 ≤ (Finset.univ.filter fun i : Fin nW => x ∈ Qi i).card := by
    intro x
    by_contra hlt
    have h0 : (Finset.univ.filter fun i : Fin nW => x ∈ Qi i).card = 0 := by omega
    have hemp := Finset.card_eq_zero.mp h0
    have hη0 : ∀ i : Fin nW, η i x = 0 := fun i => by
      by_contra hne
      have : i ∈ Finset.univ.filter fun i : Fin nW => x ∈ Qi i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hηsupp i x hne⟩
      rw [hemp] at this; exact Finset.notMem_empty i this
    have h1 := hηsq x
    simp [hη0] at h1
  have hdbl : ∀ S : Finset (Site d.toNat L),
      ∑ i : Fin nW, ((S ∩ Qi i).card : ℝ) =
      ∑ x ∈ S, ((Finset.univ.filter fun i : Fin nW => x ∈ Qi i).card : ℝ) := by
    intro S
    have hnat : ∑ i : Fin nW, (S ∩ Qi i).card =
        ∑ x ∈ S, (Finset.univ.filter fun i : Fin nW => x ∈ Qi i).card := by
      have h1 : ∀ i : Fin nW, (S ∩ Qi i).card = ∑ x ∈ S, if x ∈ Qi i then 1 else 0 := fun i => by
        rw [Finset.sum_boole, Nat.cast_id]; rfl
      have h2 : ∀ x : Site d.toNat L, (Finset.univ.filter fun i : Fin nW => x ∈ Qi i).card =
          ∑ i : Fin nW, if x ∈ Qi i then 1 else 0 := fun x => by
        rw [Finset.sum_boole, Nat.cast_id]
      simp_rw [h1, h2]
      exact Finset.sum_comm
    exact_mod_cast hnat
  have hN : (torusSites d L : ℝ) = ((Finset.univ : Finset (Site d.toNat L)).card : ℝ) := by
    simp [torusSites, ZMod.card]
  have hvol' : ∑ i : Fin nW, ((Qi i).card : ℝ) ≤ (1 + ζ) * (torusSites d L : ℝ) :=
    (div_le_iff₀ (InfiniteVolume.sites_pos d L)).mp hvol
  constructor
  · rw [hdbl Ω]
    calc (Ω.card : ℝ) = ∑ _x ∈ Ω, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ Ω, ((Finset.univ.filter fun i : Fin nW => x ∈ Qi i).card : ℝ) :=
        Finset.sum_le_sum fun x _ => by exact_mod_cast hcov_pt x
  · have hdiff : ∑ i : Fin nW, ((Ω ∩ Qi i).card : ℝ) - (Ω.card : ℝ) =
        ∑ x ∈ Ω, (((Finset.univ.filter fun i : Fin nW => x ∈ Qi i).card : ℝ) - 1) := by
      rw [hdbl Ω, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hdiff_le : ∑ x ∈ Ω, (((Finset.univ.filter fun i : Fin nW => x ∈ Qi i).card : ℝ) - 1) ≤
        ∑ x : Site d.toNat L, (((Finset.univ.filter fun i : Fin nW => x ∈ Qi i).card : ℝ) - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ω) fun x _ _ => by
        have : (1 : ℝ) ≤ ((Finset.univ.filter fun i : Fin nW => x ∈ Qi i).card : ℝ) := by
          exact_mod_cast hcov_pt x
        linarith
    have htot : ∑ x : Site d.toNat L, (((Finset.univ.filter fun i : Fin nW => x ∈ Qi i).card : ℝ) - 1) =
        ∑ i : Fin nW, ((Qi i).card : ℝ) - (torusSites d L : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← hN]
      congr 1
      have h := hdbl Finset.univ
      simp only [Finset.univ_inter] at h
      exact h.symm
    linarith

private lemma stateExpect_emptyOp_props (d : Dim) {L h : ℕ} [NeZero L]
    (hh : h ≤ torusSites d L)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hρ_pos : ρ.IsPositive) (hρ_tr : LinearMap.trace ℂ _ ρ = 1)
    (hρ_ran : LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) :
    (∀ x, 0 ≤ stateExpect (emptyOp x) ρ) ∧
    (∑ x : Site d.toNat L, stateExpect (emptyOp x) ρ = (h : ℝ)) := by
  obtain ⟨n, w, ψ, hw, hwsum, hψ, hdec⟩ := HubbardPlane.state_mixture _ ρ hρ_pos hρ_tr hρ_ran
  have hpure : ∀ k : Fin n,
      (∀ x, 0 ≤ (⟪ψ k, emptyOp x (ψ k)⟫_ℂ).re) ∧
      ∑ x : Site d.toNat L, (⟪ψ k, emptyOp x (ψ k)⟫_ℂ).re = (h : ℝ) := by
    intro k
    obtain ⟨hmem, h1⟩ := hψ k
    obtain ⟨hP, hE⟩ := Submodule.mem_inf.mp hmem
    let φ : TJConf (Site d.toNat L) → ℂ := fun η => ψ k (emb η)
    have hvac : ∀ x : Site d.toNat L, (⟪ψ k, emptyOp x (ψ k)⟫_ℂ).re = vacProb x φ := by
      intro x
      unfold emptyOp vacProb
      rw [PiLp.inner_apply, Complex.re_sum]
      refine (HubbardPlane.sum_emb (fun S => (⟪ψ k S, ((1 - create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2))) *
        (1 - create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2)))) (ψ k) S⟫_ℂ).re)
        fun S hS => by simp [hP S hS]).trans ?_
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [HubbardPlane.empty_apply]
      by_cases hx : η x = none
      · rw [if_neg (by simp [hx]), if_pos hx]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) (ψ k (emb η))
      · obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.mp hx
        have h1' : (x, (0 : Fin 2)) ∈ emb η ∨ (x, (1 : Fin 2)) ∈ emb η := by
          rcases (by decide : ∀ τ : Fin 2, τ = 0 ∨ τ = 1) σ with rfl | rfl <;> simp [hσ]
        rw [if_pos h1', if_neg hx, inner_zero_right, Complex.zero_re]
    have hnsq : nsq φ = 1 := by
      have h' := HubbardPlane.nsq_holeAmp (g := fun _ => (1 : ℝ)) (fun _ => mul_one 1) hP
      have hφeq : HubbardPlane.holeAmp (fun _ => (1 : ℝ)) (ψ k) = φ := by
        funext η; simp [HubbardPlane.holeAmp, φ]
      rw [hφeq, h1, one_pow] at h'; exact h'
    have hsupp : SuppOn (fun η => (holes η).card = h) φ := by
      intro η hη
      have hcard := Compare.card_emb η
      have hN : Fintype.card (Site d.toNat L) = torusSites d L := by simp [torusSites, ZMod.card]
      exact hE _ (by omega)
    constructor
    · intro x; rw [hvac x]; unfold vacProb
      exact Finset.sum_nonneg fun η _ => by split_ifs <;> positivity
    · simp_rw [hvac]
      have hsum := Split.sum_vacProb h hsupp
      rw [hnsq, mul_one] at hsum; exact hsum
  have hex : ∀ x : Site d.toNat L, stateExpect (emptyOp x) ρ =
      ∑ k : Fin n, w k * (⟪ψ k, emptyOp x (ψ k)⟫_ℂ).re := fun x => by
    rw [hdec, DropletFinal.stateExpect_mixture]; rfl
  constructor
  · intro x; rw [hex x]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) ((hpure k).1 x)
  · simp_rw [hex]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun k => (hpure k).2, ← Finset.sum_mul, hwsum, one_mul]

private lemma stateExpect_K_op_le_of_nearInfU (d : Dim) {L h : ℕ} [NeZero L] {η : ℝ}
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hstate : IsNearInfUGround d L h η ρ) :
    let K_op := projectionOp (Site d.toNat L) * hoppingOp (torusGraph d.toNat L) *
      projectionOp (Site d.toNat L) + ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
    stateExpect K_op ρ ≤ kineticMin d L h + η := by
  intro K_op
  have hK_eq : K_op = tJOp (torusGraph d.toNat L) 0 +
      ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _) := by
    simp [K_op, tJOp]
  have htr : stateExpect K_op ρ = stateExpect (tJOp (torusGraph d.toNat L) 0) ρ + 2 * d.toReal * (h : ℝ) := by
    rw [hK_eq]
    unfold stateExpect
    rw [add_mul, map_add, Complex.add_re, smul_mul_assoc, one_mul, LinearMap.map_smul,
      hstate.2.1, smul_eq_mul, mul_one, Complex.ofReal_re]
  rw [htr]; unfold kineticMin; linarith [hstate.2.2.2]

set_option maxHeartbeats 600000 in
private lemma stateExpect_K_op_le_of_nearTJ (d : Dim) {L h : ℕ} [NeZero L] (hL : IsEvenTorusSize L)
    {U η : ℝ} (hU : 0 < U)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hstate : IsNearTJGround d L U h η ρ) :
    let K_op := projectionOp (Site d.toNat L) * hoppingOp (torusGraph d.toNat L) *
      projectionOp (Site d.toNat L) + ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
    stateExpect K_op ρ ≤ kineticMin d L h + η + d.toReal * exchangeJ U * (torusSites d L : ℝ) := by
  intro K_op
  set G := torusGraph d.toNat L
  set J := exchangeJ U
  have hJ : 0 < J := by dsimp only [J]; unfold exchangeJ; positivity
  obtain ⟨g, hg1, hg2, hg3⟩ := vacancy_gauge G (torus_bipartite d.toNat L hL.2)
    (stdSign (Site d.toNat L × Fin 2)) (stdSign (Site d.toNat L))
  have hg : IsVacancyGauge G g := ⟨hg1, hg2, hg3⟩
  -- For any projected vector ψ and adjacent x, y: 0 ≤ ⟨ψ, singletOp x y ψ⟩.re ≤ ‖ψ‖^2
  have hsing_pure : ∀ (ψ : Fock (Site d.toNat L × Fin 2)), ψ ∈ projectedSpace (Site d.toNat L) →
      ∀ x y : Site d.toNat L, G.Adj x y →
        0 ≤ (⟪ψ, singletOp x y ψ⟫_ℂ).re ∧ (⟪ψ, singletOp x y ψ⟫_ℂ).re ≤ ‖ψ‖ ^ 2 := by
    intro ψ hψ x y hadj
    let φ : TJConf (Site d.toNat L) → ℂ := HubbardPlane.holeAmp g ψ
    have hinner : (⟪ψ, singletOp x y ψ⟫_ℂ).re =
        (1 / 4 : ℝ) * ∑ η : TJConf (Site d.toNat L),
          if η x ≠ none ∧ η y ≠ none then ‖φ η - φ (swapAt x y η)‖ ^ 2 else 0 := by
      have hraw : (⟪ψ, singletOp x y ψ⟫_ℂ).re =
          (1 / 2 : ℝ) * ∑ η : TJConf (Site d.toNat L),
            if η x ≠ none ∧ η y ≠ none then ‖φ η‖ ^ 2 - (star (φ η) * φ (swapAt x y η)).re else 0 := by
        rw [PiLp.inner_apply, Complex.re_sum, Finset.mul_sum]
        refine (HubbardPlane.sum_emb (fun S => (⟪ψ S, singletOp x y ψ S⟫_ℂ).re)
          fun S hS => by simp [hψ S hS]).trans ?_
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [singletOp_projected hg ψ hadj η]
        by_cases hocc : η x ≠ none ∧ η y ≠ none
        · rw [if_pos hocc, if_pos hocc]
          have hsq : g η * g η = 1 := hg1 η
          have heq : ⟪ψ (emb η), (ψ (emb η) - ((g η * g (swapAt x y η) : ℝ) : ℂ) * ψ (emb (swapAt x y η))) / 2⟫_ℂ =
              ((1 / 2 : ℝ) : ℂ) * (star (φ η) * φ η - star (φ η) * φ (swapAt x y η)) := by
            simp only [RCLike.inner_apply, φ, HubbardPlane.holeAmp, star_mul',
              Complex.star_def, Complex.conj_ofReal]
            have hg1c : ((g η : ℂ) * (g η : ℂ)) = 1 := by exact_mod_cast hsq
            push_cast
            set a : ℂ := ψ (emb η)
            set b : ℂ := ψ (emb (swapAt x y η))
            set g1 : ℂ := (g η : ℂ)
            set g2 : ℂ := (g (swapAt x y η) : ℂ)
            linear_combination ((1 / 2 : ℂ) * (starRingEnd ℂ) a * (a - g1 * g2 * b)) * hg1c.symm -
              ((1 / 2 : ℂ) * (starRingEnd ℂ) a * g2 * b * g1) * hg1c
          rw [heq, Complex.re_ofReal_mul, Complex.sub_re]
          congr 1; congr 1
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        · rw [if_neg hocc, if_neg hocc, inner_zero_right, Complex.zero_re, mul_zero]
      rw [hraw]
      let sw : TJConf (Site d.toNat L) ≃ TJConf (Site d.toNat L) :=
        { toFun := swapAt x y
          invFun := swapAt x y
          left_inv := swapAt_swapAt x y
          right_inv := swapAt_swapAt x y }
      have hsw_occ : ∀ η, (swapAt x y η x ≠ none ∧ swapAt x y η y ≠ none) ↔ (η x ≠ none ∧ η y ≠ none) := by
        intro η; rw [swapAt_left, swapAt_right]; exact and_comm
      have hsum_sw : ∑ η : TJConf (Site d.toNat L),
            (if η x ≠ none ∧ η y ≠ none then ‖φ η‖ ^ 2 - (star (φ η) * φ (swapAt x y η)).re else 0) =
          ∑ η : TJConf (Site d.toNat L),
            (if η x ≠ none ∧ η y ≠ none then ‖φ (swapAt x y η)‖ ^ 2 - (star (φ (swapAt x y η)) * φ η).re else 0) := by
        rw [← Equiv.sum_comp sw]
        refine Finset.sum_congr rfl fun η _ => ?_
        simp only [sw, Equiv.coe_fn_mk, hsw_occ, swapAt_swapAt]
      have hadd : 2 * ∑ η : TJConf (Site d.toNat L),
            (if η x ≠ none ∧ η y ≠ none then ‖φ η‖ ^ 2 - (star (φ η) * φ (swapAt x y η)).re else 0) =
          ∑ η : TJConf (Site d.toNat L),
            if η x ≠ none ∧ η y ≠ none then ‖φ η - φ (swapAt x y η)‖ ^ 2 else 0 := by
        rw [two_mul]; nth_rw 2 [hsum_sw]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun η _ => ?_
        by_cases hocc : η x ≠ none ∧ η y ≠ none
        · rw [if_pos hocc, if_pos hocc, if_pos hocc]
          have hnorm : ‖φ η - φ (swapAt x y η)‖ ^ 2 =
              ‖φ η‖ ^ 2 + ‖φ (swapAt x y η)‖ ^ 2 - 2 * (star (φ η) * φ (swapAt x y η)).re := by
            simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
              Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
          have hsym : (star (φ (swapAt x y η)) * φ η).re = (star (φ η) * φ (swapAt x y η)).re := by
            simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
          linarith
        · simp [hocc]
      linarith
    rw [hinner]
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun η _ => by split_ifs <;> positivity)
    · have hle : ∑ η : TJConf (Site d.toNat L),
            (if η x ≠ none ∧ η y ≠ none then ‖φ η - φ (swapAt x y η)‖ ^ 2 else 0) ≤
          ∑ η : TJConf (Site d.toNat L), (2 * ‖φ η‖ ^ 2 + 2 * ‖φ (swapAt x y η)‖ ^ 2) := by
        refine Finset.sum_le_sum fun η _ => ?_
        split_ifs
        · have h1 : ‖φ η - φ (swapAt x y η)‖ ≤ ‖φ η‖ + ‖φ (swapAt x y η)‖ := norm_sub_le _ _
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (‖φ η‖ - ‖φ (swapAt x y η)‖)]
        · positivity
      let sw : TJConf (Site d.toNat L) ≃ TJConf (Site d.toNat L) :=
        { toFun := swapAt x y, invFun := swapAt x y, left_inv := swapAt_swapAt x y, right_inv := swapAt_swapAt x y }
      have hsw_norm : ∑ η : TJConf (Site d.toNat L), ‖φ (swapAt x y η)‖ ^ 2 = nsq φ :=
        Equiv.sum_comp sw fun η => ‖φ η‖ ^ 2
      have hsum_eq : ∑ η : TJConf (Site d.toNat L), (2 * ‖φ η‖ ^ 2 + 2 * ‖φ (swapAt x y η)‖ ^ 2) = 4 * nsq φ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsw_norm]; unfold nsq; ring
      have hnsq_eq : nsq φ = ‖ψ‖ ^ 2 := HubbardPlane.nsq_holeAmp hg1 hψ
      linarith
  -- tJEnergy G J (N - h) ≤ tJEnergy G 0 (N - h)
  have htJ_mono : torusF d L U h ≤ tJEnergy G 0 (torusSites d L - h) := by
    obtain ⟨n_ρ, w, ψ, hw, hwsum, hψ, -⟩ :=
      HubbardPlane.state_mixture _ ρ hstate.1 hstate.2.1 hstate.2.2.1
    have hne_K : ∃ ψ₀ : Fock (Site d.toNat L × Fin 2),
        ψ₀ ∈ projectedSpace (Site d.toNat L) ⊓ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) ∧
        ‖ψ₀‖ = 1 := by
      have hn0 : 0 < n_ρ := by
        by_contra h0; have : n_ρ = 0 := by omega
        subst this; simp at hwsum
      exact ⟨ψ ⟨0, hn0⟩, (hψ ⟨0, hn0⟩).1, (hψ ⟨0, hn0⟩).2⟩
    have hpt_le : ∀ v : Fock (Site d.toNat L × Fin 2),
        v ∈ projectedSpace (Site d.toNat L) ⊓ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
        (⟪v, tJOp G J v⟫_ℂ).re ≤ (⟪v, tJOp G 0 v⟫_ℂ).re := by
      intro v hv
      have hvP : v ∈ projectedSpace (Site d.toNat L) := (Submodule.mem_inf.mp hv).1
      have hsub : tJOp G 0 - tJOp G J =
          ((J / 2 : ℝ) : ℂ) • ∑ x : Site d.toNat L, ∑ y : Site d.toNat L, if G.Adj x y then singletOp x y else 0 := by
        simp [tJOp]
      have hdiff : (⟪v, tJOp G 0 v⟫_ℂ).re - (⟪v, tJOp G J v⟫_ℂ).re =
          (J / 2) * ∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
            if G.Adj x y then (⟪v, singletOp x y v⟫_ℂ).re else 0 := by
        have h1 : (⟪v, (tJOp G 0 - tJOp G J) v⟫_ℂ).re = (⟪v, tJOp G 0 v⟫_ℂ).re - (⟪v, tJOp G J v⟫_ℂ).re := by
          rw [LinearMap.sub_apply, inner_sub_right, Complex.sub_re]
        rw [← h1, hsub, LinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
        congr 1
        simp only [LinearMap.sum_apply, inner_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases hadj : G.Adj x y <;> simp [hadj]
      have hnn : 0 ≤ (J / 2) * ∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
          if G.Adj x y then (⟪v, singletOp x y v⟫_ℂ).re else 0 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
          split_ifs with hadj
          · exact (hsing_pure v hvP x y hadj).1
          · exact le_rfl)
      linarith
    unfold torusF tJEnergy groundEnergy
    have hne_S0 : {r : ℝ | ∃ v, v ∈ projectedSpace (Site d.toNat L) ⊓
        electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) ∧ ‖v‖ = 1 ∧
        r = (⟪v, tJOp G 0 v⟫_ℂ).re}.Nonempty := by
      obtain ⟨v₀, hv₀, h1⟩ := hne_K
      exact ⟨(⟪v₀, tJOp G 0 v₀⟫_ℂ).re, v₀, hv₀, h1, rfl⟩
    have hbdd_SJ : BddBelow {r : ℝ | ∃ v, v ∈ projectedSpace (Site d.toNat L) ⊓
        electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) ∧ ‖v‖ = 1 ∧
        r = (⟪v, tJOp G J v⟫_ℂ).re} := by
      let T : Fock (Site d.toNat L × Fin 2) →L[ℂ] Fock (Site d.toNat L × Fin 2) :=
        LinearMap.toContinuousLinearMap (tJOp G J)
      refine ⟨-‖T‖, ?_⟩
      rintro r ⟨v, -, h1, rfl⟩
      have h2 := Complex.abs_re_le_norm (⟪v, T v⟫_ℂ)
      have h3 := norm_inner_le_norm (𝕜 := ℂ) v (T v)
      have h4 := ContinuousLinearMap.le_opNorm T v
      rw [h1, one_mul] at h3
      rw [h1, mul_one] at h4
      have hTv : T v = (tJOp G J) v := rfl
      rw [hTv] at h2
      linarith [(abs_le.mp (h2.trans (h3.trans h4))).1]
    refine le_csInf hne_S0 ?_
    rintro r ⟨v, hv, h1, rfl⟩
    exact (csInf_le hbdd_SJ ⟨v, hv, h1, rfl⟩).trans (hpt_le v hv)
  -- State expectation difference bound: stateExpect (tJOp G 0) ρ - stateExpect (tJOp G J) ρ ≤ d * J * N
  have hdeg : ∑ x : Site d.toNat L, ∑ y : Site d.toNat L, (if G.Adj x y then (1 : ℝ) else 0) ≤
      2 * d.toReal * (torusSites d L : ℝ) := by
    have hx : ∀ x : Site d.toNat L, ∑ y : Site d.toNat L, (if G.Adj x y then (1 : ℝ) else 0) ≤ 2 * d.toReal := by
      intro x
      let nbrs : Finset (Site d.toNat L) :=
        Finset.univ.image (fun j : Fin d.toNat => x + Pi.single j (1 : ZMod L)) ∪
        Finset.univ.image (fun j : Fin d.toNat => x - Pi.single j (1 : ZMod L))
      have hsub : (Finset.univ.filter fun y => G.Adj x y) ⊆ nbrs := by
        intro y hy
        obtain ⟨-, j, rfl | rfl⟩ := (Finset.mem_filter.mp hy).2
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by abel⟩)
      have hcard_le : (Finset.univ.filter fun y => G.Adj x y).card ≤ 2 * d.toNat := by
        calc (Finset.univ.filter fun y => G.Adj x y).card ≤ nbrs.card := Finset.card_le_card hsub
          _ ≤ (Finset.univ.image (fun j : Fin d.toNat => x + Pi.single j (1 : ZMod L))).card +
              (Finset.univ.image (fun j : Fin d.toNat => x - Pi.single j (1 : ZMod L))).card :=
            Finset.card_union_le _ _
          _ ≤ d.toNat + d.toNat := add_le_add
            (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
          _ = 2 * d.toNat := by omega
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, InfiniteVolume.toReal_cast]
      exact_mod_cast hcard_le
    calc ∑ x : Site d.toNat L, ∑ y : Site d.toNat L, (if G.Adj x y then (1 : ℝ) else 0)
        ≤ ∑ _x : Site d.toNat L, (2 * d.toReal) := Finset.sum_le_sum fun x _ => hx x
      _ = 2 * d.toReal * (torusSites d L : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have : (Fintype.card (Site d.toNat L) : ℝ) = (torusSites d L : ℝ) := by
            simp [torusSites, ZMod.card]
          rw [this]; ring
  have hsing_ρ : ∀ x y : Site d.toNat L, G.Adj x y → stateExpect (singletOp x y) ρ ≤ 1 := by
    intro x y hadj
    obtain ⟨n_ρ, w, ψ, hw, hwsum, hψ, hdec⟩ :=
      HubbardPlane.state_mixture _ ρ hstate.1 hstate.2.1 hstate.2.2.1
    rw [hdec, DropletFinal.stateExpect_mixture]
    calc ∑ k, w k * expect (singletOp x y) (ψ k)
        ≤ ∑ k, w k * 1 := Finset.sum_le_sum fun k _ => by
          have h1 := (hsing_pure (ψ k) (Submodule.mem_inf.mp (hψ k).1).1 x y hadj).2
          rw [(hψ k).2, one_pow] at h1
          exact mul_le_mul_of_nonneg_left h1 (hw k)
      _ = 1 := by simp [hwsum]
  have hdiff_ρ : stateExpect (tJOp G 0) ρ - stateExpect (tJOp G J) ρ ≤
      d.toReal * J * (torusSites d L : ℝ) := by
    have hsub : tJOp G 0 - tJOp G J =
        ((J / 2 : ℝ) : ℂ) • ∑ x : Site d.toNat L, ∑ y : Site d.toNat L, if G.Adj x y then singletOp x y else 0 := by
      simp [tJOp]
    have heq : stateExpect (tJOp G 0) ρ - stateExpect (tJOp G J) ρ =
        (J / 2) * ∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
          if G.Adj x y then stateExpect (singletOp x y) ρ else 0 := by
      have h1 : stateExpect (tJOp G 0 - tJOp G J) ρ = stateExpect (tJOp G 0) ρ - stateExpect (tJOp G J) ρ := by
        unfold stateExpect; rw [sub_mul, map_sub, Complex.sub_re]
      rw [← h1, hsub]
      unfold stateExpect
      rw [smul_mul_assoc, LinearMap.map_smul, smul_eq_mul, Complex.re_ofReal_mul]
      congr 1
      simp only [Finset.sum_mul, map_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hadj : G.Adj x y <;> simp [hadj]
    rw [heq]
    calc (J / 2) * ∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
            (if G.Adj x y then stateExpect (singletOp x y) ρ else 0)
        ≤ (J / 2) * ∑ x : Site d.toNat L, ∑ y : Site d.toNat L, (if G.Adj x y then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
            split_ifs with hadj
            · exact hsing_ρ x y hadj
            · exact le_rfl) (by positivity)
      _ ≤ (J / 2) * (2 * d.toReal * (torusSites d L : ℝ)) := mul_le_mul_of_nonneg_left hdeg (by positivity)
      _ = d.toReal * J * (torusSites d L : ℝ) := by ring
  have hK_eq : K_op = tJOp G 0 + ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _) := by
    dsimp only [K_op, G]; unfold tJOp
    simp only [zero_div, Complex.ofReal_zero, zero_smul, sub_zero]
  have htr : stateExpect K_op ρ = stateExpect (tJOp G 0) ρ + 2 * d.toReal * (h : ℝ) := by
    rw [hK_eq]; unfold stateExpect
    rw [add_mul, map_add, Complex.add_re, smul_mul_assoc, one_mul, LinearMap.map_smul,
      hstate.2.1, smul_eq_mul, mul_one, Complex.ofReal_re]
  rw [htr]; unfold kineticMin
  linarith only [hstate.2.2.2, htJ_mono, hdiff_ρ]

end Lemma31Helpers

set_option maxHeartbeats 2400000 in
/-- **Lemma 3.1(a)–(b) and the finite-weight version of (c) for `0 < c < ∞`.**
Assembles `block_measurement_all_c`, `doping_energy_upper_all_c`, and `kinetic_lower_with_excess`
to prove the finite-scaling part of Lemma 3.1. -/
theorem lemma_3_1_proved (d : Dim) (c : ℝ) (hc : 0 < c)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (U : ℕ → ℝ) (hU : ∀ n, 0 < U n) (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (η : ℕ → ℝ) (hη : Tendsto (fun n => η n / ((torusSites d (L n) : ℝ) * exchangeJ (U n))) atTop (𝓝 0))
    (hstate : ∀ n, IsNearTJGround d (L n) (U n) (h n) (η n) (ρ n))
    (hR : Tendsto (fun n => polaronR d (U n)) atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop)
    (hc_lim : Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop (𝓝 c)) :
    ∃ (M : ℕ → ℕ) (w : ∀ n, Fin (M n) → ℝ)
      (ρs : ∀ n, Fin (M n) → Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
      (Ωs : ∀ n, Fin (M n) → Finset (Site d.toNat (L n))),
      (∀ n s, 0 ≤ w n s) ∧ (∀ n, ∑ s, w n s = 1) ∧
      (∀ n s, (ρs n s).IsPositive ∧ LinearMap.trace ℂ _ (ρs n s) = 1 ∧
        LinearMap.range (ρs n s) ≤ projectedSpace (Site d.toNat (L n)) ⊓
          electronSector (Site d.toNat (L n) × Fin 2) (torusSites d (L n) - h n)) ∧
      (∀ n (X : Finset (Site d.toNat (L n))),
        holeSetProb (ρ n) X = ∑ s, w n s * holeSetProb (ρs n s) X) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x y : Site d.toNat (L n),
        |stateExpect (spinDotOp x y) (ρ n) - ∑ s, w n s * stateExpect (spinDotOp x y) (ρs n s)| ≤ ε) ∧
      Tendsto (fun n => (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (h n : ℝ))
        atTop (𝓝 0) ∧
      Tendsto (fun n => (∑ s, w n s * ((Ωs n s).card : ℝ)) / (torusSites d (L n) : ℝ))
        atTop (𝓝 (ferroFrac d c)) ∧
      (∀ (ℓ' : ℝ), 0 < ℓ' →
        ∀ (η_bound : ℕ → ℝ), (∀ k, 0 < η_bound k) →
        ∀ (μ_bound : ℕ → ℝ → ℝ), (∀ k r, 0 < r → 0 < μ_bound k r) →
        ∃ (ζ ηScale Q : ℕ → ℝ) (n₀ s₀ : ℕ → ℕ)
          (nW : ∀ n, Fin (M n) → ℕ)
          (center : ∀ n s, Fin (nW n s) → Site d.toNat (L n))
          (side : ∀ n s, Fin (nW n s) → ℝ)
          (ηCut : ∀ n s, Fin (nW n s) → Site d.toNat (L n) → ℝ)
          (mL : ∀ n, Fin (M n) → ℕ)
          (pw : ∀ n s, Fin (mL n s) → ℝ)
          (χ : ∀ n s, Fin (mL n s) → Fin (nW n s) → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
          (Γ : ∀ n s ω (i : Fin (nW n s)),
            let Qi := windowBox d (L n) (polaronR d (U n)) (side n s i / polaronR d (U n)) (center n s i)
            let Ωzi := liftTorusBox d (L n) (center n s i) (Ωs n s ∩ Qi)
            Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
          Tendsto ζ atTop (𝓝 0) ∧
          Tendsto (fun n =>
            Q n * (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (h n : ℝ))
            atTop (𝓝 0) ∧
          (∀ᶠ n : ℕ in atTop,
            let R := polaronR d (U n)
            let μ := fermiEnergy d c * R ^ (-2 : ℤ)
            let K_op := projectionOp (Site d.toNat (L n)) * hoppingOp (torusGraph d.toNat (L n)) *
              projectionOp (Site d.toNat (L n)) + ((2 * d.toReal * (h n : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
            0 < ζ n ∧ 0 < Q n ∧ 1 ≤ n₀ n ∧ 1 ≤ s₀ n ∧
            0 < ηScale n ∧ ηScale n ≤ η_bound (n₀ n) ∧
            μ ≤ μ_bound (n₀ n) (ηScale n) ∧
            ηScale n / 2 ≤ Real.sqrt μ * (2 ^ n₀ n * (s₀ n : ℝ)) ∧
            Real.sqrt μ * (2 ^ n₀ n * (s₀ n : ℝ)) ≤ ηScale n ∧
            ∀ s,
              let Qi := fun i => windowBox d (L n) R (side n s i / R) (center n s i)
              let Ωzi := fun i => liftTorusBox d (L n) (center n s i) (Ωs n s ∩ Qi i)
              (∀ i, 0 < side n s i ∧ side n s i < (L n : ℝ) / 2) ∧
              (∀ i x, 0 ≤ ηCut n s i x ∧ ηCut n s i x ≤ 1) ∧
              (∀ x, ∑ i, (ηCut n s i x) ^ 2 = 1) ∧
              (∀ i x, ηCut n s i x ≠ 0 → x ∈ Qi i) ∧
              (∀ x y, (torusGraph d.toNat (L n)).Adj x y →
                ∑ i, (ηCut n s i x - ηCut n s i y) ^ 2 ≤ ζ n * R ^ (-2 : ℤ)) ∧
              (∑ i, ((Qi i).card : ℝ)) / (torusSites d (L n) : ℝ) ≤ 1 + ζ n ∧
              ((Finset.univ.filter fun x : Site d.toNat (L n) =>
                  ¬∃ i, ∀ y ∈ windowBox d (L n) R ℓ' x, ηCut n s i y = 1).card : ℝ) /
                (torusSites d (L n) : ℝ) ≤ ζ n ∧
              (∀ ω, 0 ≤ pw n s ω) ∧ (∑ ω, pw n s ω = 1) ∧
              (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ n s ω i x a‖ ^ 2 = 1) ∧
                IsAdmissibleGamma (Ωzi i) (χ n s ω i) (Γ n s ω i)) ∧
              (∀ ω, ∑ i, (Γ n s ω i).trace.re ≤ (h n : ℝ)) ∧
              (∑ ω, pw n s ω * ∑ i, (Γ n s ω i).trace.re =
                ∑ x ∈ Ωs n s, stateExpect (emptyOp x) (ρs n s)) ∧
              μ * (h n : ℝ) - (1 + ζ n) * fermiL1 d * μ ^ (1 + d.toReal / 2) * ((Ωs n s).card : ℝ) -
                ζ n * R ^ (-2 : ℤ) * (h n : ℝ) +
                ∑ ω, pw n s ω * ∑ i, excessX d (n₀ n) (s₀ n) μ (Ωzi i) (χ n s ω i) (Γ n s ω i) ≤
                (1 + ζ n) * stateExpect K_op (ρs n s) +
                  Q n * R ^ (-2 : ℤ) * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) ∧
          Tendsto (fun n =>
            let R := polaronR d (U n)
            let μ := fermiEnergy d c * R ^ (-2 : ℤ)
            (∑ s, w n s * ∑ ω, pw n s ω * ∑ i,
              let Qi := windowBox d (L n) R (side n s i / R) (center n s i)
              let Ωzi := liftTorusBox d (L n) (center n s i) (Ωs n s ∩ Qi)
              excessX d (n₀ n) (s₀ n) μ Ωzi (χ n s ω i) (Γ n s ω i)) /
            (μ ^ (1 + d.toReal / 2) * (torusSites d (L n) : ℝ))) atTop (𝓝 0)) := by
  have ha : 0 < exchangeDensity d.toNat := exchangeDensity_pos d
  have hmc : 0 < fermiEnergy d c := fermiEnergy_pos d hc
  have hL1 : 0 < fermiL1 d := fermiL1_pos d
  have hρstar : 0 < rhoStarConst d := rhoStarConst_pos d
  -- Step 1: Diagonalize block_measurement_all_c over η₁ k = a / (k + 2)
  have hbm : ∀ k : ℕ,
      ∃ (M : ℕ → ℕ) (w : ∀ n, Fin (M n) → ℝ)
        (ρs : ∀ n, Fin (M n) → Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
        (Ωs : ∀ n, Fin (M n) → Finset (Site d.toNat (L n))),
        (∀ n s, 0 ≤ w n s) ∧ (∀ n, ∑ s, w n s = 1) ∧
        (∀ n s, (ρs n s).IsPositive ∧ LinearMap.trace ℂ _ (ρs n s) = 1 ∧
          LinearMap.range (ρs n s) ≤ projectedSpace (Site d.toNat (L n)) ⊓
            electronSector (Site d.toNat (L n) × Fin 2) (torusSites d (L n) - h n)) ∧
        (∀ n (X : Finset (Site d.toNat (L n))),
          holeSetProb (ρ n) X = ∑ s, w n s * holeSetProb (ρs n s) X) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x y : Site d.toNat (L n),
          |stateExpect (spinDotOp x y) (ρ n) - ∑ s, w n s * stateExpect (spinDotOp x y) (ρs n s)| ≤ ε) ∧
        Tendsto (fun n => (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (h n : ℝ))
          atTop (𝓝 0) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
          let K_op := projectionOp (Site d.toNat (L n)) * hoppingOp (torusGraph d.toNat (L n)) *
            projectionOp (Site d.toNat (L n)) + ((2 * d.toReal * (h n : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
          ∑ s, w n s * (stateExpect K_op (ρs n s) +
            (exchangeDensity d.toNat - exchangeDensity d.toNat / ((k : ℝ) + 2)) * exchangeJ (U n) *
              ((Ωs n s).card : ℝ)) ≤
            torusF d (L n) (U n) (h n) - torusF d (L n) (U n) 0 +
              2 * d.toReal * (h n : ℝ) + ε * ((torusSites d (L n) : ℝ) * exchangeJ (U n))) := by
    intro k
    have hη1 : 0 < exchangeDensity d.toNat / ((k : ℝ) + 2) := by positivity
    have hη1a : exchangeDensity d.toNat / ((k : ℝ) + 2) < exchangeDensity d.toNat := by
      rw [div_lt_iff₀ (by positivity)]
      have : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      nlinarith
    exact block_measurement_all_c d c hc L hL U hU h hh ρ η hη hstate hR hLR hc_lim
      (exchangeDensity d.toNat / ((k : ℝ) + 2)) hη1 hη1a
  choose Mk wk ρsk Ωsk hwk_nn hwk_sum hρsk hhole_k hspin_k htail_k henergy_k using hbm
  have hP_bm : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (∀ x y : Site d.toNat (L n),
        |stateExpect (spinDotOp x y) (ρ n) - ∑ s, wk k n s * stateExpect (spinDotOp x y) (ρsk k n s)| ≤
          1 / ((k : ℝ) + 1)) ∧
      ((∑ s, wk k n s * ∑ x ∈ (Ωsk k n s)ᶜ, stateExpect (emptyOp x) (ρsk k n s)) / (h n : ℝ) ≤
        1 / ((k : ℝ) + 1)) ∧
      (let K_op := projectionOp (Site d.toNat (L n)) * hoppingOp (torusGraph d.toNat (L n)) *
        projectionOp (Site d.toNat (L n)) + ((2 * d.toReal * (h n : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
      ∑ s, wk k n s * (stateExpect K_op (ρsk k n s) +
        (exchangeDensity d.toNat - exchangeDensity d.toNat / ((k : ℝ) + 2)) * exchangeJ (U n) *
          ((Ωsk k n s).card : ℝ)) ≤
        torusF d (L n) (U n) (h n) - torusF d (L n) (U n) 0 +
          2 * d.toReal * (h n : ℝ) + (1 / ((k : ℝ) + 1)) * ((torusSites d (L n) : ℝ) * exchangeJ (U n))) := by
    intro k
    have hεk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h1 := hspin_k k (1 / ((k : ℝ) + 1)) hεk
    have h2 := (htail_k k).eventually (Metric.ball_mem_nhds 0 hεk)
    have h3 := henergy_k k (1 / ((k : ℝ) + 1)) hεk
    rw [eventually_atTop] at h1 h2 h3
    obtain ⟨N1, hN1⟩ := h1
    obtain ⟨N2, hN2⟩ := h2
    obtain ⟨N3, hN3⟩ := h3
    refine ⟨max N1 (max N2 N3), fun n hn => ⟨hN1 n ((le_max_left _ _).trans hn), ?_,
      hN3 n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)⟩⟩
    have hb := hN2 n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
    rw [Real.dist_eq, sub_zero] at hb
    exact (le_abs_self _).trans hb.le
  obtain ⟨k_bm, hk_bm_lim, hk_bm_ev⟩ := diag_seq hP_bm
  let M : ℕ → ℕ := fun n => Mk (k_bm n) n
  let w : ∀ n, Fin (M n) → ℝ := fun n => wk (k_bm n) n
  let ρs : ∀ n, Fin (M n) → Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)) := fun n => ρsk (k_bm n) n
  let Ωs : ∀ n, Fin (M n) → Finset (Site d.toNat (L n)) := fun n => Ωsk (k_bm n) n
  have hw_nn : ∀ n s, 0 ≤ w n s := fun n s => hwk_nn (k_bm n) n s
  have hw_sum : ∀ n, ∑ s, w n s = 1 := fun n => hwk_sum (k_bm n) n
  have hρs_ok : ∀ n s, (ρs n s).IsPositive ∧ LinearMap.trace ℂ _ (ρs n s) = 1 ∧
      LinearMap.range (ρs n s) ≤ projectedSpace (Site d.toNat (L n)) ⊓
        electronSector (Site d.toNat (L n) × Fin 2) (torusSites d (L n) - h n) :=
    fun n s => hρsk (k_bm n) n s
  have hhole_eq : ∀ n X, holeSetProb (ρ n) X = ∑ s, w n s * holeSetProb (ρs n s) X :=
    fun n X => hhole_k (k_bm n) n X
  have hk_inv_lim : Tendsto (fun n => (1 : ℝ) / ((k_bm n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).comp hk_bm_lim
  have hspin_ok : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x y : Site d.toNat (L n),
      |stateExpect (spinDotOp x y) (ρ n) - ∑ s, w n s * stateExpect (spinDotOp x y) (ρs n s)| ≤ ε := by
    intro ε hε
    filter_upwards [hk_bm_ev, hk_inv_lim.eventually (gt_mem_nhds hε)] with n hn hlt x y
    exact (hn.1 x y).trans hlt.le
  have htail_nn : ∀ n, 0 ≤ (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (h n : ℝ) := by
    intro n
    refine div_nonneg (Finset.sum_nonneg fun s _ => mul_nonneg (hw_nn n s) (Finset.sum_nonneg fun x _ => ?_))
      (Nat.cast_nonneg _)
    exact (stateExpect_emptyOp_props d (hh n).2 (ρs n s) (hρs_ok n s).1 (hρs_ok n s).2.1 (hρs_ok n s).2.2).1 x
  have htail_lim : Tendsto (fun n => (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (h n : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall htail_nn) (hk_bm_ev.mono fun n hn => hn.2.1) hk_inv_lim
  -- Combined energy upper bound from block_measurement + doping_energy_upper_all_c
  have henergy_up : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      let R := polaronR d (U n)
      let μ := fermiEnergy d c * R ^ (-2 : ℤ)
      let N := (torusSites d (L n) : ℝ)
      let J := exchangeJ (U n)
      let K_op := projectionOp (Site d.toNat (L n)) * hoppingOp (torusGraph d.toNat (L n)) *
        projectionOp (Site d.toNat (L n)) + ((2 * d.toReal * (h n : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
      ∑ s, w n s * stateExpect K_op (ρs n s) +
        (exchangeDensity d.toNat - ε) * J * (∑ s, w n s * ((Ωs n s).card : ℝ)) ≤
      μ * (h n : ℝ) + (exchangeDensity d.toNat * J - fermiL1 d * μ ^ (1 + d.toReal / 2)) *
        (ferroFrac d c * N) + ε * (N * J) := by
    intro ε hε
    have hdup := doping_energy_upper_all_c d c hc L hL U hU h hh hR hLR hc_lim (ε / 2) (by positivity)
    have hka : Tendsto (fun n => exchangeDensity d.toNat / ((k_bm n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => exchangeDensity d.toNat / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul
          (exchangeDensity d.toNat)
        rw [mul_zero] at h2
        refine h2.congr fun k => ?_
        dsimp only [Function.comp_apply]; push_cast; ring
      exact h1.comp hk_bm_lim
    filter_upwards [hk_bm_ev, hdup, hk_inv_lim.eventually (gt_mem_nhds (half_pos hε)),
      hka.eventually (gt_mem_nhds hε)] with n hn hdu h1 h2
    have hJ : 0 < exchangeJ (U n) := by unfold exchangeJ; have := hU n; positivity
    have hN : 0 < (torusSites d (L n) : ℝ) := InfiniteVolume.sites_pos d (L n)
    have hbm_n := hn.2.2
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] at hbm_n
    have hΩsum_nn : 0 ≤ ∑ s, w n s * ((Ωs n s).card : ℝ) :=
      Finset.sum_nonneg fun s _ => mul_nonneg (hw_nn n s) (Nat.cast_nonneg _)
    have hcoeff_le : (exchangeDensity d.toNat - ε) * exchangeJ (U n) * (∑ s, w n s * ((Ωs n s).card : ℝ)) ≤
        (exchangeDensity d.toNat - exchangeDensity d.toNat / ((k_bm n : ℝ) + 2)) * exchangeJ (U n) *
          (∑ s, w n s * ((Ωs n s).card : ℝ)) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hJ.le) hΩsum_nn
    have h1_mul : (1 / ((k_bm n : ℝ) + 1)) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) ≤
        (ε / 2) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) :=
      mul_le_mul_of_nonneg_right h1.le (by positivity)
    have hsum_eq : ∑ s, w n s * ((exchangeDensity d.toNat - exchangeDensity d.toNat / ((k_bm n : ℝ) + 2)) *
          exchangeJ (U n) * ((Ωs n s).card : ℝ)) =
        (exchangeDensity d.toNat - exchangeDensity d.toNat / ((k_bm n : ℝ) + 2)) * exchangeJ (U n) *
          ∑ s, w n s * ((Ωs n s).card : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    linarith
  -- Step 2: Universal part (c) + volume fraction convergence
  obtain ⟨c₁_21, C_21, hc₁_21, hC_21, h21⟩ := HubbardFerro.Excess.lemma_2_1_proved d
  have hpart_c :
      ∀ (ℓ' : ℝ), 0 < ℓ' →
        ∀ (η_bound : ℕ → ℝ), (∀ k, 0 < η_bound k) →
        ∀ (μ_bound : ℕ → ℝ → ℝ), (∀ k r, 0 < r → 0 < μ_bound k r) →
        ∃ (ζ ηScale Q : ℕ → ℝ) (n₀ s₀ : ℕ → ℕ)
          (nW : ∀ n, Fin (M n) → ℕ)
          (center : ∀ n s, Fin (nW n s) → Site d.toNat (L n))
          (side : ∀ n s, Fin (nW n s) → ℝ)
          (ηCut : ∀ n s, Fin (nW n s) → Site d.toNat (L n) → ℝ)
          (mL : ∀ n, Fin (M n) → ℕ)
          (pw : ∀ n s, Fin (mL n s) → ℝ)
          (χ : ∀ n s, Fin (mL n s) → Fin (nW n s) → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
          (Γ : ∀ n s ω (i : Fin (nW n s)),
            let Qi := windowBox d (L n) (polaronR d (U n)) (side n s i / polaronR d (U n)) (center n s i)
            let Ωzi := liftTorusBox d (L n) (center n s i) (Ωs n s ∩ Qi)
            Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
          Tendsto ζ atTop (𝓝 0) ∧
          Tendsto (fun n =>
            Q n * (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (h n : ℝ))
            atTop (𝓝 0) ∧
          (∀ᶠ n : ℕ in atTop,
            let R := polaronR d (U n)
            let μ := fermiEnergy d c * R ^ (-2 : ℤ)
            let K_op := projectionOp (Site d.toNat (L n)) * hoppingOp (torusGraph d.toNat (L n)) *
              projectionOp (Site d.toNat (L n)) + ((2 * d.toReal * (h n : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
            0 < ζ n ∧ 0 < Q n ∧ 1 ≤ n₀ n ∧ 1 ≤ s₀ n ∧
            0 < ηScale n ∧ ηScale n ≤ η_bound (n₀ n) ∧
            μ ≤ μ_bound (n₀ n) (ηScale n) ∧
            ηScale n / 2 ≤ Real.sqrt μ * (2 ^ n₀ n * (s₀ n : ℝ)) ∧
            Real.sqrt μ * (2 ^ n₀ n * (s₀ n : ℝ)) ≤ ηScale n ∧
            ∀ s,
              let Qi := fun i => windowBox d (L n) R (side n s i / R) (center n s i)
              let Ωzi := fun i => liftTorusBox d (L n) (center n s i) (Ωs n s ∩ Qi i)
              (∀ i, 0 < side n s i ∧ side n s i < (L n : ℝ) / 2) ∧
              (∀ i x, 0 ≤ ηCut n s i x ∧ ηCut n s i x ≤ 1) ∧
              (∀ x, ∑ i, (ηCut n s i x) ^ 2 = 1) ∧
              (∀ i x, ηCut n s i x ≠ 0 → x ∈ Qi i) ∧
              (∀ x y, (torusGraph d.toNat (L n)).Adj x y →
                ∑ i, (ηCut n s i x - ηCut n s i y) ^ 2 ≤ ζ n * R ^ (-2 : ℤ)) ∧
              (∑ i, ((Qi i).card : ℝ)) / (torusSites d (L n) : ℝ) ≤ 1 + ζ n ∧
              ((Finset.univ.filter fun x : Site d.toNat (L n) =>
                  ¬∃ i, ∀ y ∈ windowBox d (L n) R ℓ' x, ηCut n s i y = 1).card : ℝ) /
                (torusSites d (L n) : ℝ) ≤ ζ n ∧
              (∀ ω, 0 ≤ pw n s ω) ∧ (∑ ω, pw n s ω = 1) ∧
              (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ n s ω i x a‖ ^ 2 = 1) ∧
                IsAdmissibleGamma (Ωzi i) (χ n s ω i) (Γ n s ω i)) ∧
              (∀ ω, ∑ i, (Γ n s ω i).trace.re ≤ (h n : ℝ)) ∧
              (∑ ω, pw n s ω * ∑ i, (Γ n s ω i).trace.re =
                ∑ x ∈ Ωs n s, stateExpect (emptyOp x) (ρs n s)) ∧
              μ * (h n : ℝ) - (1 + ζ n) * fermiL1 d * μ ^ (1 + d.toReal / 2) * ((Ωs n s).card : ℝ) -
                ζ n * R ^ (-2 : ℤ) * (h n : ℝ) +
                ∑ ω, pw n s ω * ∑ i, excessX d (n₀ n) (s₀ n) μ (Ωzi i) (χ n s ω i) (Γ n s ω i) ≤
                (1 + ζ n) * stateExpect K_op (ρs n s) +
                  Q n * R ^ (-2 : ℤ) * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) ∧
          Tendsto (fun n =>
            let R := polaronR d (U n)
            let μ := fermiEnergy d c * R ^ (-2 : ℤ)
            (∑ s, w n s * ∑ ω, pw n s ω * ∑ i,
              let Qi := windowBox d (L n) R (side n s i / R) (center n s i)
              let Ωzi := liftTorusBox d (L n) (center n s i) (Ωs n s ∩ Qi)
              excessX d (n₀ n) (s₀ n) μ Ωzi (χ n s ω i) (Γ n s ω i)) /
            (μ ^ (1 + d.toReal / 2) * (torusSites d (L n) : ℝ))) atTop (𝓝 0) ∧
          Tendsto (fun n => (∑ s, w n s * ((Ωs n s).card : ℝ)) / (torusSites d (L n) : ℝ))
            atTop (𝓝 (ferroFrac d c)) := by
    intro ℓ' hℓ' η_bound hη_bound μ_bound hμ_bound
    -- For each k : ℕ, get Hook D-1 + Lemma 2.1 + fermi_rho_and_negE_asymp parameters at ζ_k = 1/(k+1)
    have hparams : ∀ k : ℕ,
        ∃ (n₀ : ℕ) (η_scale ε₀ C₁ C_box Q₀ μ_lim : ℝ),
          1 ≤ n₀ ∧ 0 < η_scale ∧ η_scale ≤ η_bound n₀ ∧
          0 < ε₀ ∧ 0 < C₁ ∧ 0 < C_box ∧ 0 < Q₀ ∧ 0 < μ_lim ∧
          μ_lim ≤ μ_bound n₀ η_scale ∧
          (∀ (ε μ : ℝ) (L' h' s₀' : ℕ) [NeZero L']
            (ρ' : Module.End ℂ (Fock (Site d.toNat L' × Fin 2)))
            (Ω' : Finset (Site d.toNat L')),
            0 < ε → ε ≤ ε₀ → C₁ / ε ≤ (L' : ℝ) →
            fermiEnergy d c * ε ^ 2 ≤ μ → μ ≤ fermiEnergy d c * ε ^ 2 →
            1 ≤ s₀' → η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀' : ℝ)) →
            Real.sqrt μ * (2 ^ n₀ * (s₀' : ℝ)) ≤ η_scale →
            1 ≤ h' → h' ≤ torusSites d L' →
            ρ'.IsPositive → LinearMap.trace ℂ _ ρ' = 1 →
            LinearMap.range ρ' ≤ projectedSpace (Site d.toNat L') ⊓
              electronSector (Site d.toNat L' × Fin 2) (torusSites d L' - h') →
            ∃ (nW : ℕ) (center : Fin nW → Site d.toNat L') (side : Fin nW → ℝ)
              (ηCut : Fin nW → Site d.toNat L' → ℝ)
              (mL : ℕ) (pw : Fin mL → ℝ)
              (χ : Fin mL → Fin nW → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
              (Γ : Fin mL → (i : Fin nW) →
                let Qi := windowBox d L' (1 / ε) (side i * ε) (center i)
                let Ωzi := liftTorusBox d L' (center i) (Ω' ∩ Qi)
                Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
              let Qi := fun i => windowBox d L' (1 / ε) (side i * ε) (center i)
              let Ωzi := fun i => liftTorusBox d L' (center i) (Ω' ∩ Qi i)
              (∀ i, 0 < side i ∧ side i ≤ C_box / ε ∧ side i < (L' : ℝ) / 2) ∧
              (∀ i x, 0 ≤ ηCut i x ∧ ηCut i x ≤ 1) ∧
              (∀ x, ∑ i, (ηCut i x) ^ 2 = 1) ∧
              (∀ i x, ηCut i x ≠ 0 → x ∈ Qi i) ∧
              (∀ x y, (torusGraph d.toNat L').Adj x y →
                ∑ i, (ηCut i x - ηCut i y) ^ 2 ≤ (1 / ((k : ℝ) + 1)) * ε ^ 2) ∧
              (∑ i, ((Qi i).card : ℝ)) / (torusSites d L' : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) ∧
              ((Finset.univ.filter fun x : Site d.toNat L' =>
                  ¬∃ i, ∀ y ∈ windowBox d L' (1 / ε) ℓ' x, ηCut i y = 1).card : ℝ) /
                (torusSites d L' : ℝ) ≤ 1 / ((k : ℝ) + 1) ∧
              (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
              (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ ω i x a‖ ^ 2 = 1) ∧
                IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
              (∀ ω, ∑ i, (Γ ω i).trace.re ≤ (h' : ℝ)) ∧
              (∑ ω, pw ω * ∑ i, (Γ ω i).trace.re = ∑ x ∈ Ω', stateExpect (emptyOp x) ρ') ∧
              let K_op := projectionOp (Site d.toNat L') * hoppingOp (torusGraph d.toNat L') *
                projectionOp (Site d.toNat L') + ((2 * d.toReal * (h' : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
              μ * (h' : ℝ) - (1 + 1 / ((k : ℝ) + 1)) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω'.card : ℝ) -
                (1 / ((k : ℝ) + 1)) * ε ^ 2 * (h' : ℝ) +
                ∑ ω, pw ω * ∑ i, excessX d n₀ s₀' μ (Ωzi i) (χ ω i) (Γ ω i) ≤
              (1 + 1 / ((k : ℝ) + 1)) * stateExpect K_op ρ' +
                Q₀ * ε ^ 2 * ∑ x ∈ Ω'ᶜ, stateExpect (emptyOp x) ρ') ∧
          (∀ (μ : ℝ) (s₀' : ℕ), 0 < μ → μ ≤ μ_lim → 1 ≤ s₀' →
            η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀' : ℝ)) →
            Real.sqrt μ * (2 ^ n₀ * (s₀' : ℝ)) ≤ η_scale →
            |fermiRho d n₀ s₀' μ - fermiDensity d μ| ≤ (1 / ((k : ℝ) + 1)) * fermiDensity d μ ∧
            ∀ (Ωz : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
              (Γ : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ),
              (∀ x ∈ Ωz, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) → IsAdmissibleGamma Ωz χ Γ →
              let X := excessX d n₀ s₀' μ Ωz χ Γ
              let B := C_21 * (μ ^ (d.toReal / 2) * (Ωz.card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X) ^ (1 / 2 : ℝ) +
                C_21 * (μ⁻¹ * X)
              0 ≤ X ∧
              0 ≤ fermiRho d n₀ s₀' μ * (Ωz.card : ℝ) - momTrace (fermiInd d n₀ s₀' μ) Ωz Γ ∧
              fermiRho d n₀ s₀' μ * (Ωz.card : ℝ) - momTrace (fermiInd d n₀ s₀' μ) Ωz Γ ≤ 3 * B ∧
              momTrace (fun p => 1 - fermiInd d n₀ s₀' μ p) Ωz Γ ≤ 3 * B) := by
      intro k
      have hζk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hζk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      obtain ⟨n₀, hn₀, hD1⟩ :=
        kinetic_lower_with_excess_fixed_s0 d (1 / ((k : ℝ) + 1)) (fermiEnergy d c) (fermiEnergy d c) ℓ'
          hζk hζk1 hmc le_rfl hℓ'
      obtain ⟨η_21, hη_21, h21_n⟩ := h21 n₀ hn₀
      obtain ⟨η_as, hη_as, has_n⟩ := HubbardFerro.Excess.fermi_rho_and_negE_asymp d n₀ hn₀ hζk
      let η_max := min (η_bound n₀) (min η_21 η_as)
      have hη_max : 0 < η_max := lt_min (hη_bound n₀) (lt_min hη_21 hη_as)
      obtain ⟨η_scale, ε₀, C₁, C_box, Q₀, hηs, hηs_le, hε₀, -, hC₁, hC_box, hQ₀, hD1_use⟩ :=
        hD1 η_max 1 hη_max one_pos
      obtain ⟨μ_21, hμ_21, h21_use⟩ :=
        h21_n η_scale hηs (hηs_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      obtain ⟨μ_as, hμ_as, has_use⟩ :=
        has_n η_scale hηs (hηs_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
      let μ_lim := min (μ_bound n₀ η_scale) (min μ_21 μ_as)
      have hμ_lim : 0 < μ_lim := lt_min (hμ_bound n₀ η_scale hηs) (lt_min hμ_21 hμ_as)
      refine ⟨n₀, η_scale, ε₀, C₁, C_box, Q₀, μ_lim, hn₀, hηs, hηs_le.trans (min_le_left _ _),
        hε₀, hC₁, hC_box, hQ₀, hμ_lim, min_le_left _ _, hD1_use, ?_⟩
      intro μ s₀' hμ hμle hs₀ h1 h2
      refine ⟨(has_use μ s₀' hμ (hμle.trans ((min_le_right _ _).trans (min_le_right _ _))) hs₀ h1 h2).1, ?_⟩
      intro Ωz χ Γ hχ hΓ
      have hstep := h21_use μ s₀' hμ (hμle.trans ((min_le_right _ _).trans (min_le_left _ _)))
        hs₀ h1 h2 Ωz χ Γ hχ hΓ
      have hXnn : 0 ≤ excessX d n₀ s₀' μ Ωz χ Γ := by
        have hW0 := (HubbardFerro.Excess.excessX_eq_pos_neg_sub_turnW d n₀ s₀' hn₀ hs₀ μ Ωz χ hχ Γ hΓ).2
        have hB0 : 0 ≤ boundaryB d μ Ωz χ := by
          unfold boundaryB
          refine integral_nonneg fun K => mul_nonneg (le_min (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hμ.le) zero_le_one)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have h1' : 0 ≤ c₁_21 * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ωz χ :=
          mul_nonneg (mul_nonneg hc₁_21.le (Real.rpow_nonneg hμ.le _)) hB0
        have h2' : 0 ≤ c₁_21 * turnW d n₀ s₀' Ωz χ Γ := mul_nonneg hc₁_21.le hW0
        linarith [hstep.1]
      exact ⟨hXnn, hstep.2.2.2.1, hstep.2.2.2.2.1, hstep.2.2.2.2.2.1⟩
    choose n₀k ηsk ε₀k C₁k C_boxk Q₀k μ_limk hn₀k hηsk hηsk_le hε₀k hC₁k hC_boxk hQ₀k hμ_limk
      hμ_limk_le hD1k h21k using hparams
    -- Diagonalize over k : ℕ so for each n ≥ N_k all smallness conditions hold
    have hP_c : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        (polaronR d (U n))⁻¹ ≤ ε₀k k ∧
        C₁k k * polaronR d (U n) ≤ (L n : ℝ) ∧
        fermiEnergy d c * polaronR d (U n) ^ (-2 : ℤ) ≤ μ_limk k ∧
        Real.sqrt (fermiEnergy d c * polaronR d (U n) ^ (-2 : ℤ)) * (2 : ℝ) ^ n₀k k ≤ ηsk k ∧
        Q₀k k * ((∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (h n : ℝ)) ≤
          1 / ((k : ℝ) + 1) := by
      intro k
      have hR_inv : Tendsto (fun n => (polaronR d (U n))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hR
      have hμ_lim0 : Tendsto (fun n => fermiEnergy d c * polaronR d (U n) ^ (-2 : ℤ)) atTop (𝓝 0) := by
        have h1 := ((hR_inv.pow 2).const_mul (fermiEnergy d c))
        rw [zero_pow two_ne_zero, mul_zero] at h1
        exact h1.congr fun n => by rw [polaronR_neg2_eq_inv_sq]
      have hsq_lim0 : Tendsto (fun n => Real.sqrt (fermiEnergy d c * polaronR d (U n) ^ (-2 : ℤ)) *
          (2 : ℝ) ^ n₀k k) atTop (𝓝 0) := by
        have h1 := (Real.continuous_sqrt.continuousAt.tendsto.comp hμ_lim0).mul_const ((2 : ℝ) ^ n₀k k)
        simpa using h1
      have hQtail0 : Tendsto (fun n => Q₀k k * ((∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ,
          stateExpect (emptyOp x) (ρs n s)) / (h n : ℝ))) atTop (𝓝 0) := by
        simpa using htail_lim.const_mul (Q₀k k)
      have e1 := hR_inv.eventually (gt_mem_nhds (hε₀k k))
      have e2 := hLR.eventually_ge_atTop (C₁k k)
      have e3 := hμ_lim0.eventually (gt_mem_nhds (hμ_limk k))
      have e4 := hsq_lim0.eventually (gt_mem_nhds (hηsk k))
      have e5 := hQtail0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
      rw [← eventually_atTop]
      filter_upwards [e1, e2, e3, e4, e5] with n h1 h2 h3 h4 h5
      have hRp := polaronR_pos d (hU n)
      exact ⟨h1.le, (le_div_iff₀ hRp).mp h2, h3.le, h4.le, h5.le⟩
    obtain ⟨kc, hkc_lim, hkc_ev⟩ := diag_seq hP_c
    let ζ : ℕ → ℝ := fun n => 1 / ((kc n : ℝ) + 1)
    let ηScale : ℕ → ℝ := fun n => ηsk (kc n)
    let Q : ℕ → ℝ := fun n => Q₀k (kc n)
    let n₀ : ℕ → ℕ := fun n => n₀k (kc n)
    have hζ_lim : Tendsto ζ atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hkc_lim
    have hQtail_lim : Tendsto (fun n =>
        Q n * (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (h n : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hζ_lim
      · rw [mul_div_assoc]; exact mul_nonneg (hQ₀k (kc n)).le (htail_nn n)
      · filter_upwards [hkc_ev] with n hn
        rw [mul_div_assoc]; exact hn.2.2.2.2
    -- Construct s₀ n and per-component window/excess data for all n
    have hbuild_n : ∀ n : ℕ,
        ∃ (s₀_n : ℕ)
          (nW_n : Fin (M n) → ℕ)
          (center_n : ∀ s, Fin (nW_n s) → Site d.toNat (L n))
          (side_n : ∀ s, Fin (nW_n s) → ℝ)
          (ηCut_n : ∀ s, Fin (nW_n s) → Site d.toNat (L n) → ℝ)
          (mL_n : Fin (M n) → ℕ)
          (pw_n : ∀ s, Fin (mL_n s) → ℝ)
          (χ_n : ∀ s, Fin (mL_n s) → Fin (nW_n s) → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
          (Γ_n : ∀ s ω (i : Fin (nW_n s)),
            let Qi := windowBox d (L n) (polaronR d (U n)) (side_n s i / polaronR d (U n)) (center_n s i)
            let Ωzi := liftTorusBox d (L n) (center_n s i) (Ωs n s ∩ Qi)
            Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
          ((polaronR d (U n))⁻¹ ≤ ε₀k (kc n) ∧
            C₁k (kc n) * polaronR d (U n) ≤ (L n : ℝ) ∧
            fermiEnergy d c * polaronR d (U n) ^ (-2 : ℤ) ≤ μ_limk (kc n) ∧
            Real.sqrt (fermiEnergy d c * polaronR d (U n) ^ (-2 : ℤ)) * (2 : ℝ) ^ n₀ n ≤ ηScale n) →
          let R := polaronR d (U n)
          let μ := fermiEnergy d c * R ^ (-2 : ℤ)
          let K_op := projectionOp (Site d.toNat (L n)) * hoppingOp (torusGraph d.toNat (L n)) *
            projectionOp (Site d.toNat (L n)) + ((2 * d.toReal * (h n : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
          1 ≤ s₀_n ∧
          ηScale n / 2 ≤ Real.sqrt μ * (2 ^ n₀ n * (s₀_n : ℝ)) ∧
          Real.sqrt μ * (2 ^ n₀ n * (s₀_n : ℝ)) ≤ ηScale n ∧
          ∀ s,
            let Qi := fun i => windowBox d (L n) R (side_n s i / R) (center_n s i)
            let Ωzi := fun i => liftTorusBox d (L n) (center_n s i) (Ωs n s ∩ Qi i)
            (∀ i, 0 < side_n s i ∧ side_n s i < (L n : ℝ) / 2) ∧
            (∀ i x, 0 ≤ ηCut_n s i x ∧ ηCut_n s i x ≤ 1) ∧
            (∀ x, ∑ i, (ηCut_n s i x) ^ 2 = 1) ∧
            (∀ i x, ηCut_n s i x ≠ 0 → x ∈ Qi i) ∧
            (∀ x y, (torusGraph d.toNat (L n)).Adj x y →
              ∑ i, (ηCut_n s i x - ηCut_n s i y) ^ 2 ≤ ζ n * R ^ (-2 : ℤ)) ∧
            (∑ i, ((Qi i).card : ℝ)) / (torusSites d (L n) : ℝ) ≤ 1 + ζ n ∧
            ((Finset.univ.filter fun x : Site d.toNat (L n) =>
                ¬∃ i, ∀ y ∈ windowBox d (L n) R ℓ' x, ηCut_n s i y = 1).card : ℝ) /
              (torusSites d (L n) : ℝ) ≤ ζ n ∧
            (∀ ω, 0 ≤ pw_n s ω) ∧ (∑ ω, pw_n s ω = 1) ∧
            (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ_n s ω i x a‖ ^ 2 = 1) ∧
              IsAdmissibleGamma (Ωzi i) (χ_n s ω i) (Γ_n s ω i)) ∧
            (∀ ω, ∑ i, (Γ_n s ω i).trace.re ≤ (h n : ℝ)) ∧
            (∑ ω, pw_n s ω * ∑ i, (Γ_n s ω i).trace.re =
              ∑ x ∈ Ωs n s, stateExpect (emptyOp x) (ρs n s)) ∧
            μ * (h n : ℝ) - (1 + ζ n) * fermiL1 d * μ ^ (1 + d.toReal / 2) * ((Ωs n s).card : ℝ) -
              ζ n * R ^ (-2 : ℤ) * (h n : ℝ) +
              ∑ ω, pw_n s ω * ∑ i, excessX d (n₀ n) s₀_n μ (Ωzi i) (χ_n s ω i) (Γ_n s ω i) ≤
              (1 + ζ n) * stateExpect K_op (ρs n s) +
                Q n * R ^ (-2 : ℤ) * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s) := by
      intro n
      by_cases hok : (polaronR d (U n))⁻¹ ≤ ε₀k (kc n) ∧
          C₁k (kc n) * polaronR d (U n) ≤ (L n : ℝ) ∧
          fermiEnergy d c * polaronR d (U n) ^ (-2 : ℤ) ≤ μ_limk (kc n) ∧
          Real.sqrt (fermiEnergy d c * polaronR d (U n) ^ (-2 : ℤ)) * (2 : ℝ) ^ n₀ n ≤ ηScale n
      · set R := polaronR d (U n)
        set μ := fermiEnergy d c * R ^ (-2 : ℤ)
        have hRp : 0 < R := polaronR_pos d (hU n)
        have hμp : 0 < μ := by
          dsimp only [μ]; rw [polaronR_neg2_eq_inv_sq]; positivity
        obtain ⟨s₀_n, hs₀, hs1, hs2⟩ := choose_s0_scale (n₀ n) (hηsk (kc n)) hμp hok.2.2.2
        have hcomp : ∀ s : Fin (M n),
            ∃ (nW : ℕ) (center : Fin nW → Site d.toNat (L n)) (side : Fin nW → ℝ)
              (ηCut : Fin nW → Site d.toNat (L n) → ℝ)
              (mL : ℕ) (pw : Fin mL → ℝ)
              (χ : Fin mL → Fin nW → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
              (Γ : Fin mL → (i : Fin nW) →
                let Qi := windowBox d (L n) R (side i / R) (center i)
                let Ωzi := liftTorusBox d (L n) (center i) (Ωs n s ∩ Qi)
                Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
              let Qi := fun i => windowBox d (L n) R (side i / R) (center i)
              let Ωzi := fun i => liftTorusBox d (L n) (center i) (Ωs n s ∩ Qi i)
              (∀ i, 0 < side i ∧ side i < (L n : ℝ) / 2) ∧
              (∀ i x, 0 ≤ ηCut i x ∧ ηCut i x ≤ 1) ∧
              (∀ x, ∑ i, (ηCut i x) ^ 2 = 1) ∧
              (∀ i x, ηCut i x ≠ 0 → x ∈ Qi i) ∧
              (∀ x y, (torusGraph d.toNat (L n)).Adj x y →
                ∑ i, (ηCut i x - ηCut i y) ^ 2 ≤ ζ n * R ^ (-2 : ℤ)) ∧
              (∑ i, ((Qi i).card : ℝ)) / (torusSites d (L n) : ℝ) ≤ 1 + ζ n ∧
              ((Finset.univ.filter fun x : Site d.toNat (L n) =>
                  ¬∃ i, ∀ y ∈ windowBox d (L n) R ℓ' x, ηCut i y = 1).card : ℝ) /
                (torusSites d (L n) : ℝ) ≤ ζ n ∧
              (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
              (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ ω i x a‖ ^ 2 = 1) ∧
                IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
              (∀ ω, ∑ i, (Γ ω i).trace.re ≤ (h n : ℝ)) ∧
              (∑ ω, pw ω * ∑ i, (Γ ω i).trace.re =
                ∑ x ∈ Ωs n s, stateExpect (emptyOp x) (ρs n s)) ∧
              let K_op := projectionOp (Site d.toNat (L n)) * hoppingOp (torusGraph d.toNat (L n)) *
                projectionOp (Site d.toNat (L n)) + ((2 * d.toReal * (h n : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
              μ * (h n : ℝ) - (1 + ζ n) * fermiL1 d * μ ^ (1 + d.toReal / 2) * ((Ωs n s).card : ℝ) -
                ζ n * R ^ (-2 : ℤ) * (h n : ℝ) +
                ∑ ω, pw ω * ∑ i, excessX d (n₀ n) s₀_n μ (Ωzi i) (χ ω i) (Γ ω i) ≤
                (1 + ζ n) * stateExpect K_op (ρs n s) +
                  Q n * R ^ (-2 : ℤ) * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s) := by
          intro s
          have h1R : (1 : ℝ) / R⁻¹ = R := by rw [div_inv_eq_mul, one_mul]
          have hsR : (fun r : ℝ => r * R⁻¹) = fun r : ℝ => r / R := funext fun r => (div_eq_mul_inv r R).symm
          have hR2 : R⁻¹ ^ 2 = R ^ (-2 : ℤ) := (polaronR_neg2_eq_inv_sq d (U n)).symm
          have hraw := hD1k (kc n) R⁻¹ μ (L n) (h n) s₀_n (ρs n s) (Ωs n s)
            (inv_pos.mpr hRp) hok.1 (by rw [div_inv_eq_mul]; exact hok.2.1)
            (by rw [← polaronR_neg2_eq_inv_sq]) (by rw [← polaronR_neg2_eq_inv_sq])
            hs₀ hs1 hs2 (hh n).1 (hh n).2 (hρs_ok n s).1 (hρs_ok n s).2.1 (hρs_ok n s).2.2
          let PropW (R_a : ℝ) (f_a : ℝ → ℝ) (r2_a : ℝ) : Prop :=
            ∃ (nW : ℕ) (center : Fin nW → Site d.toNat (L n)) (side : Fin nW → ℝ)
              (ηCut : Fin nW → Site d.toNat (L n) → ℝ)
              (mL : ℕ) (pw : Fin mL → ℝ)
              (χ : Fin mL → Fin nW → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
              (Γ : Fin mL → (i : Fin nW) →
                let Qi := windowBox d (L n) R_a (f_a (side i)) (center i)
                let Ωzi := liftTorusBox d (L n) (center i) (Ωs n s ∩ Qi)
                Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
              let Qi := fun i => windowBox d (L n) R_a (f_a (side i)) (center i)
              let Ωzi := fun i => liftTorusBox d (L n) (center i) (Ωs n s ∩ Qi i)
              (∀ i, 0 < side i ∧ side i < (L n : ℝ) / 2) ∧
              (∀ i x, 0 ≤ ηCut i x ∧ ηCut i x ≤ 1) ∧
              (∀ x, ∑ i, (ηCut i x) ^ 2 = 1) ∧
              (∀ i x, ηCut i x ≠ 0 → x ∈ Qi i) ∧
              (∀ x y, (torusGraph d.toNat (L n)).Adj x y →
                ∑ i, (ηCut i x - ηCut i y) ^ 2 ≤ ζ n * r2_a) ∧
              (∑ i, ((Qi i).card : ℝ)) / (torusSites d (L n) : ℝ) ≤ 1 + ζ n ∧
              ((Finset.univ.filter fun x : Site d.toNat (L n) =>
                  ¬∃ i, ∀ y ∈ windowBox d (L n) R_a ℓ' x, ηCut i y = 1).card : ℝ) /
                (torusSites d (L n) : ℝ) ≤ ζ n ∧
              (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
              (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ ω i x a‖ ^ 2 = 1) ∧
                IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
              (∀ ω, ∑ i, (Γ ω i).trace.re ≤ (h n : ℝ)) ∧
              (∑ ω, pw ω * ∑ i, (Γ ω i).trace.re =
                ∑ x ∈ Ωs n s, stateExpect (emptyOp x) (ρs n s)) ∧
              let K_op := projectionOp (Site d.toNat (L n)) * hoppingOp (torusGraph d.toNat (L n)) *
                projectionOp (Site d.toNat (L n)) + ((2 * d.toReal * (h n : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
              μ * (h n : ℝ) - (1 + ζ n) * fermiL1 d * μ ^ (1 + d.toReal / 2) * ((Ωs n s).card : ℝ) -
                ζ n * r2_a * (h n : ℝ) +
                ∑ ω, pw ω * ∑ i, excessX d (n₀ n) s₀_n μ (Ωzi i) (χ ω i) (Γ ω i) ≤
                (1 + ζ n) * stateExpect K_op (ρs n s) +
                  Q n * r2_a * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)
          have htr : PropW R (fun r => r / R) (R ^ (-2 : ℤ)) := by
            refine subst3 (P := PropW) h1R hsR hR2 ?_
            obtain ⟨nW, center, side, ηCut, mL, pw, χ, Γ, hside, hrest⟩ := hraw
            exact ⟨nW, center, side, ηCut, mL, pw, χ, Γ, fun i => ⟨(hside i).1, (hside i).2.2⟩, hrest⟩
          exact htr
        choose nW_n center_n side_n ηCut_n mL_n pw_n χ_n Γ_n hcomp_ok using hcomp
        exact ⟨s₀_n, nW_n, center_n, side_n, ηCut_n, mL_n, pw_n, χ_n, Γ_n,
          fun _ => ⟨hs₀, hs1, hs2, hcomp_ok⟩⟩
      · exact ⟨1, fun _ => 0, fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i,
          fun _ i => Fin.elim0 i, fun _ => 0, fun _ ω => Fin.elim0 ω, fun _ ω => Fin.elim0 ω,
          fun _ ω => Fin.elim0 ω, fun h => absurd h hok⟩
    choose s₀ nW center side ηCut mL pw χ Γ hbuild_ok using hbuild_n
    have hev_all : ∀ᶠ n : ℕ in atTop,
        let R := polaronR d (U n)
        let μ := fermiEnergy d c * R ^ (-2 : ℤ)
        let K_op := projectionOp (Site d.toNat (L n)) * hoppingOp (torusGraph d.toNat (L n)) *
          projectionOp (Site d.toNat (L n)) + ((2 * d.toReal * (h n : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
        0 < ζ n ∧ 0 < Q n ∧ 1 ≤ n₀ n ∧ 1 ≤ s₀ n ∧
        0 < ηScale n ∧ ηScale n ≤ η_bound (n₀ n) ∧
        μ ≤ μ_bound (n₀ n) (ηScale n) ∧
        ηScale n / 2 ≤ Real.sqrt μ * (2 ^ n₀ n * (s₀ n : ℝ)) ∧
        Real.sqrt μ * (2 ^ n₀ n * (s₀ n : ℝ)) ≤ ηScale n ∧
        ∀ s,
          let Qi := fun i => windowBox d (L n) R (side n s i / R) (center n s i)
          let Ωzi := fun i => liftTorusBox d (L n) (center n s i) (Ωs n s ∩ Qi i)
          (∀ i, 0 < side n s i ∧ side n s i < (L n : ℝ) / 2) ∧
          (∀ i x, 0 ≤ ηCut n s i x ∧ ηCut n s i x ≤ 1) ∧
          (∀ x, ∑ i, (ηCut n s i x) ^ 2 = 1) ∧
          (∀ i x, ηCut n s i x ≠ 0 → x ∈ Qi i) ∧
          (∀ x y, (torusGraph d.toNat (L n)).Adj x y →
            ∑ i, (ηCut n s i x - ηCut n s i y) ^ 2 ≤ ζ n * R ^ (-2 : ℤ)) ∧
          (∑ i, ((Qi i).card : ℝ)) / (torusSites d (L n) : ℝ) ≤ 1 + ζ n ∧
          ((Finset.univ.filter fun x : Site d.toNat (L n) =>
              ¬∃ i, ∀ y ∈ windowBox d (L n) R ℓ' x, ηCut n s i y = 1).card : ℝ) /
            (torusSites d (L n) : ℝ) ≤ ζ n ∧
          (∀ ω, 0 ≤ pw n s ω) ∧ (∑ ω, pw n s ω = 1) ∧
          (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ n s ω i x a‖ ^ 2 = 1) ∧
            IsAdmissibleGamma (Ωzi i) (χ n s ω i) (Γ n s ω i)) ∧
          (∀ ω, ∑ i, (Γ n s ω i).trace.re ≤ (h n : ℝ)) ∧
          (∑ ω, pw n s ω * ∑ i, (Γ n s ω i).trace.re =
            ∑ x ∈ Ωs n s, stateExpect (emptyOp x) (ρs n s)) ∧
          μ * (h n : ℝ) - (1 + ζ n) * fermiL1 d * μ ^ (1 + d.toReal / 2) * ((Ωs n s).card : ℝ) -
            ζ n * R ^ (-2 : ℤ) * (h n : ℝ) +
            ∑ ω, pw n s ω * ∑ i, excessX d (n₀ n) (s₀ n) μ (Ωzi i) (χ n s ω i) (Γ n s ω i) ≤
            (1 + ζ n) * stateExpect K_op (ρs n s) +
              Q n * R ^ (-2 : ℤ) * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s) := by
      filter_upwards [hkc_ev] with n hn
      have hbd := hbuild_ok n ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1⟩
      exact ⟨by dsimp only [ζ]; positivity, hQ₀k (kc n), hn₀k (kc n), hbd.1, hηsk (kc n),
        hηsk_le (kc n), hn.2.2.1.trans (hμ_limk_le (kc n)), hbd.2.1, hbd.2.2.1, hbd.2.2.2⟩
    -- Define the expected excess EX(n) and establish nonnegativity + upper bound
    let EX : ℕ → ℝ := fun n =>
      let R := polaronR d (U n)
      let μ := fermiEnergy d c * R ^ (-2 : ℤ)
      ∑ s, w n s * ∑ ω, pw n s ω * ∑ i,
        let Qi := windowBox d (L n) R (side n s i / R) (center n s i)
        let Ωzi := liftTorusBox d (L n) (center n s i) (Ωs n s ∩ Qi)
        excessX d (n₀ n) (s₀ n) μ Ωzi (χ n s ω i) (Γ n s ω i)
    have hEX_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ EX n := by
      filter_upwards [hkc_ev, hev_all] with n hn ha_n
      refine Finset.sum_nonneg fun s _ => mul_nonneg (hw_nn n s) (Finset.sum_nonneg fun ω _ =>
        mul_nonneg ((ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.1 ω) (Finset.sum_nonneg fun i _ => ?_))
      have hRp := polaronR_pos d (hU n)
      have hμp : 0 < fermiEnergy d c * polaronR d (U n) ^ (-2 : ℤ) := by
        rw [polaronR_neg2_eq_inv_sq]; positivity
      exact ((h21k (kc n) _ (s₀ n) hμp hn.2.2.1 ha_n.2.2.2.1 ha_n.2.2.2.2.2.2.2.1
        ha_n.2.2.2.2.2.2.2.2.1).2 _ _ _ ((ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.2.2.1 ω i).1
        ((ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.2.2.1 ω i).2).1
    -- Master inequality combining averaged Hook D-1 with henergy_up
    have hmaster : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop,
        let R := polaronR d (U n)
        let μ := fermiEnergy d c * R ^ (-2 : ℤ)
        let N := (torusSites d (L n) : ℝ)
        let J := exchangeJ (U n)
        let PΩ := (∑ s, w n s * ((Ωs n s).card : ℝ)) / N
        EX n / (N * J) + (1 + ζ n) * (fermiL1 d * fermiEnergy d c ^ (1 + d.toReal / 2) - exchangeDensity d.toNat) *
            (ferroFrac d c - PΩ) ≤ ε' := by
      intro ε' hε'
      set δ₀ : ℝ := ε' / 10
      have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; positivity
      -- Choose small ε₁ so 3 * ε₁ ≤ δ₀
      have heu := henergy_up (min δ₀ 1) (lt_min hδ₀ one_pos)
      have hhc_bdd : ∀ᶠ n in atTop, holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal ≤ c + 1 :=
        (hc_lim.eventually (gt_mem_nhds (by linarith : c < c + 1))).mono fun _ h => h.le
      have hζ_small : ∀ᶠ n in atTop, ζ n ≤ min 1 (δ₀ / (fermiEnergy d c * (c + 1) + (c + 1) + 1)) :=
        (hζ_lim.eventually (gt_mem_nhds (by positivity))).mono fun _ h => h.le
      have hQt_small : ∀ᶠ n in atTop,
          Q n * (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (h n : ℝ) ≤
            δ₀ / (c + 1) :=
        (hQtail_lim.eventually (gt_mem_nhds (by positivity))).mono fun _ h => h.le
      filter_upwards [hev_all, heu, hhc_bdd, hζ_small, hQt_small] with n ha_n hup hhc hζs hQts
      set R := polaronR d (U n)
      set μ := fermiEnergy d c * R ^ (-2 : ℤ)
      set N := (torusSites d (L n) : ℝ)
      set J := exchangeJ (U n)
      have hRp : 0 < R := polaronR_pos d (hU n)
      have hNp : 0 < N := InfiniteVolume.sites_pos d (L n)
      have hJp : 0 < J := by dsimp only [J]; unfold exchangeJ; have := hU n; positivity
      have hNJ : 0 < N * J := mul_pos hNp hJp
      have hμ_pow : μ ^ (1 + d.toReal / 2) = fermiEnergy d c ^ (1 + d.toReal / 2) * J := by
        dsimp only [μ]
        rw [Real.mul_rpow hmc.le (by rw [polaronR_neg2_eq_inv_sq]; positivity), polaronR_neg2_rpow_eq_J d (hU n)]
      have hR2h : R ^ (-2 : ℤ) * (h n : ℝ) = (holeDensity d (L n) (h n) * R ^ d.toReal) * (N * J) := by
        have h2 : R ^ (-2 : ℤ) = J * R ^ d.toReal := by
          have := polaronR_neg2_mul_negd_eq_J d (hU n)
          rw [Real.rpow_neg hRp.le] at this
          have hRd : (0 : ℝ) < R ^ d.toReal := Real.rpow_pos_of_pos hRp _
          have hmul := congrArg (· * R ^ d.toReal) this
          rw [mul_assoc, inv_mul_cancel₀ hRd.ne', mul_one] at hmul
          exact hmul
        have hNp' : (torusSites d (L n) : ℝ) ≠ 0 := hNp.ne'
        dsimp only [N]; unfold holeDensity
        rw [h2]; field_simp [hNp']
      -- Average Hook D-1 over s : Fin (M n) with weights w n s
      let K_op := projectionOp (Site d.toNat (L n)) * hoppingOp (torusGraph d.toNat (L n)) *
        projectionOp (Site d.toNat (L n)) + ((2 * d.toReal * (h n : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
      have havg : μ * (h n : ℝ) - (1 + ζ n) * fermiL1 d * μ ^ (1 + d.toReal / 2) *
            (∑ s, w n s * ((Ωs n s).card : ℝ)) -
          ζ n * R ^ (-2 : ℤ) * (h n : ℝ) + EX n ≤
          (1 + ζ n) * (∑ s, w n s * stateExpect K_op (ρs n s)) +
          Q n * R ^ (-2 : ℤ) * (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) := by
        have hsum := Finset.sum_le_sum (s := Finset.univ) fun s (_ : s ∈ Finset.univ) =>
          mul_le_mul_of_nonneg_left ((ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.2.2.2.2.2) (hw_nn n s)
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
        have h1 : ∑ s, w n s * (μ * (h n : ℝ)) = μ * (h n : ℝ) := by rw [← Finset.sum_mul, hw_sum n, one_mul]
        have h2 : ∑ s, w n s * ((1 + ζ n) * fermiL1 d * μ ^ (1 + d.toReal / 2) * ((Ωs n s).card : ℝ)) =
            (1 + ζ n) * fermiL1 d * μ ^ (1 + d.toReal / 2) * ∑ s, w n s * ((Ωs n s).card : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
        have h3 : ∑ s, w n s * (ζ n * R ^ (-2 : ℤ) * (h n : ℝ)) = ζ n * R ^ (-2 : ℤ) * (h n : ℝ) := by
          rw [← Finset.sum_mul, hw_sum n, one_mul]
        have h4 : ∑ s, w n s * ((1 + ζ n) * stateExpect K_op (ρs n s)) =
            (1 + ζ n) * ∑ s, w n s * stateExpect K_op (ρs n s) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
        have h5 : ∑ s, w n s * (Q n * R ^ (-2 : ℤ) * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) =
            Q n * R ^ (-2 : ℤ) * ∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
        rw [h1, h2, h3, h4, h5] at hsum
        exact hsum
      have h1ζ_nn : 0 ≤ 1 + ζ n := by linarith [ha_n.1]
      have hup_mul := mul_le_mul_of_nonneg_left hup h1ζ_nn
      set PΩ := (∑ s, w n s * ((Ωs n s).card : ℝ)) / N
      have hPΩ_le1 : PΩ ≤ 1 := by
        dsimp only [PΩ]; rw [div_le_one hNp]
        calc ∑ s, w n s * ((Ωs n s).card : ℝ) ≤ ∑ s, w n s * N :=
              Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by
                have : (Ωs n s).card ≤ Fintype.card (Site d.toNat (L n)) := Finset.card_le_univ _
                have hNcard : Fintype.card (Site d.toNat (L n)) = torusSites d (L n) := by
                  simp [torusSites, ZMod.card]
                dsimp only [N]; exact_mod_cast (hNcard ▸ this)) (hw_nn n s)
          _ = N := by rw [← Finset.sum_mul, hw_sum n, one_mul]
      have hPΩ_nn : 0 ≤ PΩ := div_nonneg (Finset.sum_nonneg fun s _ => mul_nonneg (hw_nn n s) (Nat.cast_nonneg _)) hNp.le
      have hΩsum_eq : ∑ s, w n s * ((Ωs n s).card : ℝ) = PΩ * N := by dsimp only [PΩ]; field_simp [hNp.ne']
      -- Bound each error term in units of N * J
      have hζ1 : ζ n ≤ 1 := hζs.trans (min_le_left _ _)
      have hζ_err : ζ n * (μ * (h n : ℝ) + R ^ (-2 : ℤ) * (h n : ℝ)) ≤ δ₀ * (N * J) := by
        have heq : μ * (h n : ℝ) + R ^ (-2 : ℤ) * (h n : ℝ) =
            (fermiEnergy d c + 1) * (holeDensity d (L n) (h n) * R ^ d.toReal) * (N * J) := by
          dsimp only [μ]; rw [mul_assoc, hR2h]; ring
        rw [heq]
        have h1 : (fermiEnergy d c + 1) * (holeDensity d (L n) (h n) * R ^ d.toReal) ≤
            fermiEnergy d c * (c + 1) + (c + 1) + 1 := by
          have := mul_le_mul_of_nonneg_left hhc (show 0 ≤ fermiEnergy d c + 1 by positivity)
          linarith
        have h2 : ζ n * (fermiEnergy d c * (c + 1) + (c + 1) + 1) ≤ δ₀ := by
          have := hζs.trans (min_le_right _ _)
          rwa [le_div_iff₀ (by positivity)] at this
        have h3 := mul_le_mul_of_nonneg_left h1 ha_n.1.le
        have h4 := mul_le_mul_of_nonneg_right (h3.trans h2) hNJ.le
        linarith [show ζ n * ((fermiEnergy d c + 1) * (holeDensity d (L n) (h n) * R ^ d.toReal) * (N * J)) =
          ζ n * ((fermiEnergy d c + 1) * (holeDensity d (L n) (h n) * R ^ d.toReal)) * (N * J) by ring]
      have hQt_err : Q n * R ^ (-2 : ℤ) * (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) ≤
          δ₀ * (N * J) := by
        have hh_pos : (0 : ℝ) < (h n : ℝ) := Nat.cast_pos.mpr (by have := (hh n).1; omega)
        have heq : Q n * R ^ (-2 : ℤ) * (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) =
            (Q n * (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (h n : ℝ)) *
              (R ^ (-2 : ℤ) * (h n : ℝ)) := by field_simp [hh_pos.ne']
        rw [heq, hR2h]
        have h1 : (Q n * (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (h n : ℝ)) *
            (holeDensity d (L n) (h n) * R ^ d.toReal) ≤ δ₀ := by
          have hnn : 0 ≤ Q n * (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (h n : ℝ) := by
            rw [mul_div_assoc]; exact mul_nonneg ha_n.2.1.le (htail_nn n)
          have hhc_nn : 0 ≤ holeDensity d (L n) (h n) * R ^ d.toReal := by
            unfold holeDensity; positivity
          calc _ ≤ (δ₀ / (c + 1)) * (c + 1) := mul_le_mul hQts hhc hhc_nn (by positivity)
            _ = δ₀ := div_mul_cancel₀ _ (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 hNJ.le
        linarith [show (Q n * (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (h n : ℝ)) *
            ((holeDensity d (L n) (h n) * R ^ d.toReal) * (N * J)) =
            (Q n * (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (h n : ℝ)) *
              (holeDensity d (L n) (h n) * R ^ d.toReal) * (N * J) by ring]
      -- Combine havg + hup_mul and divide by N * J
      have hcomb : EX n + (1 + ζ n) * (fermiL1 d * fermiEnergy d c ^ (1 + d.toReal / 2) - exchangeDensity d.toNat) *
            (ferroFrac d c - PΩ) * (N * J) ≤
          ζ n * (μ * (h n : ℝ) + R ^ (-2 : ℤ) * (h n : ℝ)) +
          Q n * R ^ (-2 : ℤ) * (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) +
          (1 + ζ n) * (min δ₀ 1) * (PΩ + 1) * (N * J) := by
        rw [hμ_pow, hΩsum_eq] at havg hup_mul
        linarith only [havg, hup_mul]
      have hmin_le : (1 + ζ n) * (min δ₀ 1) * (PΩ + 1) * (N * J) ≤ 4 * δ₀ * (N * J) := by
        have h1 : (1 + ζ n) * (min δ₀ 1) * (PΩ + 1) ≤ 4 * δ₀ := by
          have hm : min δ₀ 1 ≤ δ₀ := min_le_left _ _
          have h1a : (1 + ζ n) * (PΩ + 1) ≤ 4 := by nlinarith only [hζ1, hPΩ_le1, hPΩ_nn, ha_n.1]
          have h1b : (1 + ζ n) * (min δ₀ 1) * (PΩ + 1) = (1 + ζ n) * (PΩ + 1) * min δ₀ 1 := by ring
          rw [h1b]
          exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans
            (mul_le_mul_of_nonneg_right h1a hδ₀.le)
        exact mul_le_mul_of_nonneg_right h1 hNJ.le
      have htot : EX n + (1 + ζ n) * (fermiL1 d * fermiEnergy d c ^ (1 + d.toReal / 2) - exchangeDensity d.toNat) *
            (ferroFrac d c - PΩ) * (N * J) ≤ ε' * (N * J) := by
        have h6 : 6 * δ₀ ≤ ε' := by dsimp only [δ₀]; linarith
        have h6' := mul_le_mul_of_nonneg_right h6 hNJ.le
        linarith only [hcomb, hζ_err, hQt_err, hmin_le, h6']
      have hdiv := (div_le_iff₀ hNJ).mpr htot
      rw [add_div, mul_div_cancel_right₀ _ hNJ.ne'] at hdiv
      exact hdiv
    -- Deduce EX(n) / (μ^(1+d/2) * N) → 0 and PΩ(n) → ferroFrac d c by splitting on c ≤ ρ_* vs c > ρ_*
    have hEX_lim_NJ : Tendsto (fun n => EX n / ((torusSites d (L n) : ℝ) * exchangeJ (U n))) atTop (𝓝 0) ∧
        Tendsto (fun n => (∑ s, w n s * ((Ωs n s).card : ℝ)) / (torusSites d (L n) : ℝ))
          atTop (𝓝 (ferroFrac d c)) := by
      by_cases hc_le : c ≤ rhoStarConst d
      · -- Case 1: c ≤ ρ_*, so fermiEnergy d c = kappaConst d and L_{1,d} m_c^(1+d/2) = a
        have hdiff0 : fermiL1 d * fermiEnergy d c ^ (1 + d.toReal / 2) - exchangeDensity d.toNat = 0 := by
          unfold fermiEnergy; rw [if_pos hc_le, fermiL1_kappaConst, sub_self]
        have hEX_to0 : Tendsto (fun n => EX n / ((torusSites d (L n) : ℝ) * exchangeJ (U n))) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro ε' hε'
          rw [← eventually_atTop]
          have h1 := hmaster (ε' / 2) (by positivity)
          filter_upwards [h1, hEX_nn] with n hm hnn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnn (by
            have := InfiniteVolume.sites_pos d (L n); have : 0 < exchangeJ (U n) := by unfold exchangeJ; have := hU n; positivity
            positivity))]
          dsimp only at hm
          rw [hdiff0, mul_zero, zero_mul, add_zero] at hm
          linarith
        refine ⟨hEX_to0, ?_⟩
        -- Deduce PΩ → c / ρ_* = ferroFrac d c from Lemma 2.1 eq. (2.5) + Cauchy-Schwarz
        have hff : ferroFrac d c = c / rhoStarConst d := by
          unfold ferroFrac; exact min_eq_right ((div_le_one hρstar).mpr hc_le)
        rw [hff]
        -- Show |rhoStarConst d * PΩ(n) - c| → 0
        have hprod_lim : Tendsto (fun n => rhoStarConst d *
            ((∑ s, w n s * ((Ωs n s).card : ℝ)) / (torusSites d (L n) : ℝ))) atTop (𝓝 c) := by
          rw [Metric.tendsto_atTop]
          intro ε' hε'
          rw [← eventually_atTop]
          -- Split into: (1) |fermiRho_n / R^(-d) - rhoStarConst d| small,
          -- (2) |h/N * R^d - c| small, (3) tail_n/h small, (4) ζ_n small, (5) EX_n/(N J) small
          set K_B : ℝ := 3 * rhoStarConst d +
            6 * (C_21 * (2 * fermiEnergy d c ^ (d.toReal / 2) / fermiEnergy d c) ^ (1 / 2 : ℝ) +
              C_21 * (fermiEnergy d c)⁻¹) + c + 3
          have hKB : 0 < K_B := by dsimp only [K_B]; positivity
          set δ₁ : ℝ := min 1 (ε' / (2 * K_B))
          have hδ₁ : 0 < δ₁ := by dsimp only [δ₁]; positivity
          have hKB_δ : K_B * δ₁ ≤ ε' / 2 := by
            have h1 : δ₁ ≤ ε' / (2 * K_B) := min_le_right _ _
            have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K_B)).mp h1
            linarith
          have he_hc := hc_lim.eventually (Metric.ball_mem_nhds c hδ₁)
          have he_ζ := hζ_lim.eventually (gt_mem_nhds hδ₁)
          have he_tail := htail_lim.eventually (gt_mem_nhds hδ₁)
          have he_EX := hEX_to0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < min (δ₁ ^ 2) δ₁))
          filter_upwards [hkc_ev, hev_all, hEX_nn, he_hc, he_ζ, he_tail, he_EX] with
            n hn ha_n hEXn hhc hζn htn hEXs
          set R := polaronR d (U n)
          set μ := fermiEnergy d c * R ^ (-2 : ℤ)
          set N := (torusSites d (L n) : ℝ)
          set J := exchangeJ (U n)
          have hRp : 0 < R := polaronR_pos d (hU n)
          have hNp : 0 < N := InfiniteVolume.sites_pos d (L n)
          have hJp : 0 < J := by dsimp only [J]; unfold exchangeJ; have := hU n; positivity
          have hμp : 0 < μ := by dsimp only [μ]; rw [polaronR_neg2_eq_inv_sq]; positivity
          have hRdm : 0 < R ^ (-d.toReal) := Real.rpow_pos_of_pos hRp _
          have hNRd : 0 < N * R ^ (-d.toReal) := mul_pos hNp hRdm
          have h21_n := h21k (kc n) μ (s₀ n) hμp hn.2.2.1 ha_n.2.2.2.1
            ha_n.2.2.2.2.2.2.2.1 ha_n.2.2.2.2.2.2.2.2.1
          -- Density comparison: fermiDensity d μ = rhoStarConst d * R^(-d)
          have hfd_eq : fermiDensity d μ = rhoStarConst d * R ^ (-d.toReal) := by
            unfold rhoStarConst fermiDensity
            have hmc_eq : fermiEnergy d c = kappaConst d := by unfold fermiEnergy; exact if_pos hc_le
            dsimp only [μ]; rw [hmc_eq, Real.mul_rpow (kappaConst_pos d).le
              (by rw [polaronR_neg2_eq_inv_sq]; positivity), polaronR_neg2_rpow_half_d d (hU n)]
            ring
          -- For each (s, ω, i), |fermiRho * |Ωzi| - Γ.trace.re| ≤ 6 * B(s, ω, i)
          let Ωzi_f := fun s (i : Fin (nW n s)) =>
            liftTorusBox d (L n) (center n s i) (Ωs n s ∩ windowBox d (L n) R (side n s i / R) (center n s i))
          let X_f := fun s ω (i : Fin (nW n s)) =>
            excessX d (n₀ n) (s₀ n) μ (Ωzi_f s i) (χ n s ω i) (Γ n s ω i)
          let B_f := fun s ω (i : Fin (nW n s)) =>
            C_21 * (μ ^ (d.toReal / 2) * ((Ωzi_f s i).card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ) +
            C_21 * (μ⁻¹ * X_f s ω i)
          have hpt_diff : ∀ s ω i,
              |fermiRho d (n₀ n) (s₀ n) μ * ((Ωzi_f s i).card : ℝ) - (Γ n s ω i).trace.re| ≤ 6 * B_f s ω i := by
            intro s ω i
            have hs_ok := ha_n.2.2.2.2.2.2.2.2.2 s
            have hχΓ := hs_ok.2.2.2.2.2.2.2.2.2.1 ω i
            have hstep := h21_n.2 (Ωzi_f s i) (χ n s ω i) (Γ n s ω i) hχΓ.1 hχΓ.2
            have htr_split := momTrace_fermiInd_add_compl d (n₀ n) (s₀ n) μ (Ωzi_f s i) (Γ n s ω i)
            have hcompl_nn : 0 ≤ momTrace (fun p => 1 - fermiInd d (n₀ n) (s₀ n) μ p) (Ωzi_f s i) (Γ n s ω i) :=
              momTrace_nonneg_of_psd (fun p => by unfold fermiInd; split_ifs <;> norm_num) _ hχΓ.2.1
            have hB_nn : 0 ≤ B_f s ω i := by
              dsimp only [B_f]
              exact add_nonneg (mul_nonneg (mul_nonneg hC_21.le (Real.rpow_nonneg (by positivity) _))
                (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hμp.le) hstep.1) _))
                (mul_nonneg hC_21.le (mul_nonneg (inv_nonneg.mpr hμp.le) hstep.1))
            rw [abs_le]
            constructor <;> linarith [hstep.2.1, hstep.2.2.1, hstep.2.2.2, htr_split, hcompl_nn, hB_nn]
          -- Sum over (s, ω, i)
          have htr_tot : ∑ s, w n s * ∑ ω, pw n s ω * ∑ i, (Γ n s ω i).trace.re =
              (h n : ℝ) - ∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s) := by
            have hs_eq : ∀ s : Fin (M n), ∑ ω, pw n s ω * ∑ i, (Γ n s ω i).trace.re =
                (h n : ℝ) - ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s) := by
              intro s
              rw [(ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.2.2.2.2.1]
              have hsum_h := (stateExpect_emptyOp_props d (hh n).2 (ρs n s)
                (hρs_ok n s).1 (hρs_ok n s).2.1 (hρs_ok n s).2.2).2
              have hsplit := Finset.sum_add_sum_compl (Ωs n s) (fun x => stateExpect (emptyOp x) (ρs n s))
              linarith
            simp_rw [hs_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum n, one_mul]
          have hΩz_card : ∀ s i, ((Ωzi_f s i).card : ℝ) =
              ((Ωs n s ∩ windowBox d (L n) R (side n s i / R) (center n s i)).card : ℝ) := by
            intro s i
            have hs_ok := ha_n.2.2.2.2.2.2.2.2.2 s
            have h1R : (1 : ℝ) / R⁻¹ = R := by rw [div_inv_eq_mul, one_mul]
            have hsR : side n s i * R⁻¹ = side n s i / R := (div_eq_mul_inv _ R).symm
            have h1 := (liftTorusBox_props d (inv_pos.mpr hRp) (hs_ok.1 i).1 (hs_ok.1 i).2
              (center n s i) (Ωs n s)).2.2.2.2.2
            rw [h1R, hsR] at h1
            exact Nat.cast_inj.mpr h1
          have hΩsum_bd : ∀ s, ((Ωs n s).card : ℝ) ≤ ∑ i, ((Ωzi_f s i).card : ℝ) ∧
              ∑ i, ((Ωzi_f s i).card : ℝ) ≤ ((Ωs n s).card : ℝ) + ζ n * N := by
            intro s
            have hs_ok := ha_n.2.2.2.2.2.2.2.2.2 s
            simp_rw [hΩz_card s]
            exact window_omega_card_bounds d (Ωs n s) _ (ηCut n s)
              hs_ok.2.2.1 hs_ok.2.2.2.1 hs_ok.2.2.2.2.2.1
          -- Cauchy-Schwarz for ∑ w_s ∑ pw ∑ i B_f(s,ω,i)
          have hB_sum_le : ∑ s, w n s * ∑ ω, pw n s ω * ∑ i, B_f s ω i ≤
              C_21 * (μ ^ (d.toReal / 2) * ((1 + ζ n) * N)) ^ (1 / 2 : ℝ) * (μ⁻¹ * EX n) ^ (1 / 2 : ℝ) +
              C_21 * (μ⁻¹ * EX n) := by
            have hinner : ∀ s ω i, B_f s ω i =
                C_21 * ((μ ^ (d.toReal / 2) * ((Ωzi_f s i).card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ)) +
                C_21 * (μ⁻¹ * X_f s ω i) := fun s ω i => by dsimp only [B_f]; ring
            have hsplit : ∑ s, w n s * ∑ ω, pw n s ω * ∑ i, B_f s ω i =
                C_21 * (∑ s, w n s * ∑ ω, pw n s ω * ∑ i,
                  (μ ^ (d.toReal / 2) * ((Ωzi_f s i).card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ)) +
                C_21 * (μ⁻¹ * EX n) := by
              have h1 : ∀ s ω, ∑ i, B_f s ω i =
                  C_21 * (∑ i, (μ ^ (d.toReal / 2) * ((Ωzi_f s i).card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ)) +
                  C_21 * (μ⁻¹ * ∑ i, X_f s ω i) := fun s ω => by
                simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
              have h2 : ∀ s, ∑ ω, pw n s ω * ∑ i, B_f s ω i =
                  C_21 * (∑ ω, pw n s ω * ∑ i, (μ ^ (d.toReal / 2) * ((Ωzi_f s i).card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ)) +
                  C_21 * (μ⁻¹ * ∑ ω, pw n s ω * ∑ i, X_f s ω i) := fun s => by
                simp_rw [h1, mul_add, Finset.sum_add_distrib]
                congr 1
                · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
                · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
              simp_rw [h2, mul_add, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
              · dsimp only [EX, X_f]
                rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
            rw [hsplit]
            refine add_le_add ?_ le_rfl
            -- Weighted Cauchy-Schwarz: ∑_{s,ω,i} w_s pw_{s,ω} a b ≤ (∑ a^2)^(1/2) (∑ b^2)^(1/2)
            have hCS_i : ∀ s ω,
                ∑ i, (μ ^ (d.toReal / 2) * ((Ωzi_f s i).card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ) ≤
                (∑ i, μ ^ (d.toReal / 2) * ((Ωzi_f s i).card : ℝ)) ^ (1 / 2 : ℝ) *
                (∑ i, μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ) := by
              intro s ω
              have hXnn_i : ∀ i, 0 ≤ μ⁻¹ * X_f s ω i := fun i => by
                have hχΓ := (ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.2.2.1 ω i
                exact mul_nonneg (inv_nonneg.mpr hμp.le) (h21_n.2 _ _ _ hχΓ.1 hχΓ.2).1
              have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (nW n s)))
                (fun i => (μ ^ (d.toReal / 2) * ((Ωzi_f s i).card : ℝ)) ^ (1 / 2 : ℝ))
                (fun i => (μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ))
              have hsq1 : ∀ i, ((μ ^ (d.toReal / 2) * ((Ωzi_f s i).card : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 =
                  μ ^ (d.toReal / 2) * ((Ωzi_f s i).card : ℝ) := fun i => by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
              have hsq2 : ∀ i, ((μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ)) ^ 2 = μ⁻¹ * X_f s ω i := fun i => by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (hXnn_i i)]; norm_num
              simp_rw [hsq1, hsq2] at hsq
              have h1 := Real.sqrt_le_sqrt hsq
              rw [Real.sqrt_sq (Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (by positivity) _)
                (Real.rpow_nonneg (hXnn_i i) _)), Real.sqrt_mul (Finset.sum_nonneg fun _ _ => by positivity),
                Real.sqrt_eq_rpow, Real.sqrt_eq_rpow] at h1
              exact h1
            have hΩ_cap : ∀ s, ∑ i, μ ^ (d.toReal / 2) * ((Ωzi_f s i).card : ℝ) ≤
                μ ^ (d.toReal / 2) * ((1 + ζ n) * N) := by
              intro s
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hμp.le _)
              have hleN : ((Ωs n s).card : ℝ) ≤ N := by
                have : (Ωs n s).card ≤ Fintype.card (Site d.toNat (L n)) := Finset.card_le_univ _
                have hNcard : Fintype.card (Site d.toNat (L n)) = torusSites d (L n) := by simp [torusSites, ZMod.card]
                dsimp only [N]; exact_mod_cast (hNcard ▸ this)
              linarith [(hΩsum_bd s).2]
            have hCS_all : ∑ s, w n s * ∑ ω, pw n s ω *
                  ∑ i, (μ ^ (d.toReal / 2) * ((Ωzi_f s i).card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ) ≤
                (μ ^ (d.toReal / 2) * ((1 + ζ n) * N)) ^ (1 / 2 : ℝ) * (μ⁻¹ * EX n) ^ (1 / 2 : ℝ) := by
              have h1 : ∑ s, w n s * ∑ ω, pw n s ω *
                    ∑ i, (μ ^ (d.toReal / 2) * ((Ωzi_f s i).card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ) ≤
                  (μ ^ (d.toReal / 2) * ((1 + ζ n) * N)) ^ (1 / 2 : ℝ) *
                    ∑ s, w n s * ∑ ω, pw n s ω * (∑ i, μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun s _ => ?_
                rw [mul_left_comm]
                refine mul_le_mul_of_nonneg_left ?_ (hw_nn n s)
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun ω _ => ?_
                rw [mul_left_comm]
                refine mul_le_mul_of_nonneg_left ((hCS_i s ω).trans
                  (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity)
                    (hΩ_cap s) (by norm_num)) (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => by
                      have hχΓ := (ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.2.2.1 ω i
                      exact mul_nonneg (inv_nonneg.mpr hμp.le) (h21_n.2 _ _ _ hχΓ.1 hχΓ.2).1) _)))
                  ((ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.1 ω)
              refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _))
              -- Jensen / Cauchy-Schwarz on the probability weights w_s * pw_{s,ω}
              have hJ1 : ∀ s, ∑ ω, pw n s ω * (∑ i, μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ) ≤
                  (∑ ω, pw n s ω * ∑ i, μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ) := by
                intro s
                have hpw0 := (ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.1
                have hpw1 := (ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.2.1
                have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (mL n s)))
                  (fun ω => Real.sqrt (pw n s ω))
                  (fun ω => Real.sqrt (pw n s ω) * (∑ i, μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ))
                have hL : ∀ ω, Real.sqrt (pw n s ω) * (Real.sqrt (pw n s ω) * (∑ i, μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ)) =
                    pw n s ω * (∑ i, μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ) := fun ω => by
                  rw [← mul_assoc, Real.mul_self_sqrt (hpw0 ω)]
                have hR1 : ∑ ω, (Real.sqrt (pw n s ω)) ^ 2 = 1 := by
                  simp_rw [Real.sq_sqrt (hpw0 _)]; exact hpw1
                have hR2 : ∀ ω, (Real.sqrt (pw n s ω) * (∑ i, μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ)) ^ 2 =
                    pw n s ω * ∑ i, μ⁻¹ * X_f s ω i := fun ω => by
                  rw [mul_pow, Real.sq_sqrt (hpw0 ω), ← Real.rpow_natCast,
                    ← Real.rpow_mul (Finset.sum_nonneg fun i _ => by
                      have hχΓ := (ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.2.2.1 ω i
                      exact mul_nonneg (inv_nonneg.mpr hμp.le) (h21_n.2 _ _ _ hχΓ.1 hχΓ.2).1)]
                  norm_num
                simp_rw [hL, hR2] at hsq; rw [hR1, one_mul] at hsq
                have hrt := Real.sqrt_le_sqrt hsq
                rw [Real.sqrt_sq (Finset.sum_nonneg fun ω _ => mul_nonneg (hpw0 ω) (Real.rpow_nonneg
                  (Finset.sum_nonneg fun i _ => by
                    have hχΓ := (ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.2.2.1 ω i
                    exact mul_nonneg (inv_nonneg.mpr hμp.le) (h21_n.2 _ _ _ hχΓ.1 hχΓ.2).1) _)),
                  Real.sqrt_eq_rpow] at hrt
                exact hrt
              have hJ2 : ∑ s, w n s * (∑ ω, pw n s ω * ∑ i, μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ) ≤
                  (∑ s, w n s * ∑ ω, pw n s ω * ∑ i, μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ) := by
                have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (M n)))
                  (fun s => Real.sqrt (w n s))
                  (fun s => Real.sqrt (w n s) * (∑ ω, pw n s ω * ∑ i, μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ))
                have hL : ∀ s, Real.sqrt (w n s) * (Real.sqrt (w n s) *
                    (∑ ω, pw n s ω * ∑ i, μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ)) =
                    w n s * (∑ ω, pw n s ω * ∑ i, μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ) := fun s => by
                  rw [← mul_assoc, Real.mul_self_sqrt (hw_nn n s)]
                have hR1 : ∑ s, (Real.sqrt (w n s)) ^ 2 = 1 := by
                  simp_rw [Real.sq_sqrt (hw_nn n _)]; exact hw_sum n
                have hR2 : ∀ s, (Real.sqrt (w n s) *
                    (∑ ω, pw n s ω * ∑ i, μ⁻¹ * X_f s ω i) ^ (1 / 2 : ℝ)) ^ 2 =
                    w n s * ∑ ω, pw n s ω * ∑ i, μ⁻¹ * X_f s ω i := fun s => by
                  rw [mul_pow, Real.sq_sqrt (hw_nn n s), ← Real.rpow_natCast,
                    ← Real.rpow_mul (Finset.sum_nonneg fun ω _ => mul_nonneg
                      ((ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.1 ω) (Finset.sum_nonneg fun i _ => by
                        have hχΓ := (ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.2.2.1 ω i
                        exact mul_nonneg (inv_nonneg.mpr hμp.le) (h21_n.2 _ _ _ hχΓ.1 hχΓ.2).1))]
                  norm_num
                simp_rw [hL, hR2] at hsq; rw [hR1, one_mul] at hsq
                have hrt := Real.sqrt_le_sqrt hsq
                rw [Real.sqrt_sq (Finset.sum_nonneg fun s _ => mul_nonneg (hw_nn n s) (Real.rpow_nonneg
                  (Finset.sum_nonneg fun ω _ => mul_nonneg
                    ((ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.1 ω) (Finset.sum_nonneg fun i _ => by
                      have hχΓ := (ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.2.2.1 ω i
                      exact mul_nonneg (inv_nonneg.mpr hμp.le) (h21_n.2 _ _ _ hχΓ.1 hχΓ.2).1)) _)),
                  Real.sqrt_eq_rpow] at hrt
                exact hrt
              have hEX_eq : ∑ s, w n s * ∑ ω, pw n s ω * ∑ i, μ⁻¹ * X_f s ω i = μ⁻¹ * EX n := by
                symm; dsimp only [EX, X_f]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [mul_left_comm, Finset.mul_sum]
                congr 1; refine Finset.sum_congr rfl fun ω _ => ?_
                rw [mul_left_comm, Finset.mul_sum]
              exact (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hJ1 s) (hw_nn n s)).trans
                (hJ2.trans (le_of_eq (congrArg (· ^ (1 / 2 : ℝ)) hEX_eq)))
            exact (mul_le_mul_of_nonneg_left hCS_all hC_21.le).trans (le_of_eq (by ring))
          -- Now put all pieces together and divide by N * R^(-d)
          set Z := ∑ s, w n s * ∑ i, ((Ωzi_f s i).card : ℝ)
          set PΩ := (∑ s, w n s * ((Ωs n s).card : ℝ)) / N
          have hmain_abs : |fermiRho d (n₀ n) (s₀ n) μ * Z -
              ((h n : ℝ) - ∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s))| ≤
              6 * ∑ s, w n s * ∑ ω, pw n s ω * ∑ i, B_f s ω i := by
            rw [← htr_tot]
            have heq : fermiRho d (n₀ n) (s₀ n) μ * Z - ∑ s, w n s * ∑ ω, pw n s ω * ∑ i, (Γ n s ω i).trace.re =
                ∑ s, w n s * ∑ ω, pw n s ω * ∑ i,
                  (fermiRho d (n₀ n) (s₀ n) μ * ((Ωzi_f s i).card : ℝ) - (Γ n s ω i).trace.re) := by
              have hZ_exp : fermiRho d (n₀ n) (s₀ n) μ * Z =
                  ∑ s, w n s * ∑ ω, pw n s ω * ∑ i, fermiRho d (n₀ n) (s₀ n) μ * ((Ωzi_f s i).card : ℝ) := by
                dsimp only [Z]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => ?_
                have hpw1 := (ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.2.1
                simp_rw [← Finset.mul_sum]
                rw [← Finset.sum_mul, hpw1, one_mul]; ring
              rw [hZ_exp, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [← mul_sub, ← Finset.sum_sub_distrib]
              congr 1; refine Finset.sum_congr rfl fun ω _ => ?_
              rw [← mul_sub, ← Finset.sum_sub_distrib]
            rw [heq]
            calc |∑ s, w n s * ∑ ω, pw n s ω * ∑ i,
                    (fermiRho d (n₀ n) (s₀ n) μ * ((Ωzi_f s i).card : ℝ) - (Γ n s ω i).trace.re)|
                ≤ ∑ s, |w n s * ∑ ω, pw n s ω * ∑ i,
                    (fermiRho d (n₀ n) (s₀ n) μ * ((Ωzi_f s i).card : ℝ) - (Γ n s ω i).trace.re)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ s, w n s * ∑ ω, pw n s ω * ∑ i, (6 * B_f s ω i) := by
                  refine Finset.sum_le_sum fun s _ => ?_
                  rw [abs_mul, abs_of_nonneg (hw_nn n s)]
                  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun ω _ => ?_)) (hw_nn n s)
                  have hpw0 := (ha_n.2.2.2.2.2.2.2.2.2 s).2.2.2.2.2.2.2.1 ω
                  rw [abs_mul, abs_of_nonneg hpw0]
                  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun i _ => hpt_diff s ω i)) hpw0
              _ = 6 * ∑ s, w n s * ∑ ω, pw n s ω * ∑ i, B_f s ω i := by
                  simp_rw [← Finset.mul_sum, mul_left_comm _ (6 : ℝ), ← Finset.mul_sum]
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun s _ => by ring
          -- Scale everything by (N * R^(-d))⁻¹
          have hZ_bd : PΩ * N ≤ Z ∧ Z ≤ (PΩ + ζ n) * N := by
            have hPΩ_eq : PΩ * N = ∑ s, w n s * ((Ωs n s).card : ℝ) := by dsimp only [PΩ]; field_simp [hNp.ne']
            constructor
            · rw [hPΩ_eq]; exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hΩsum_bd s).1 (hw_nn n s)
            · calc Z ≤ ∑ s, w n s * (((Ωs n s).card : ℝ) + ζ n * N) :=
                    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hΩsum_bd s).2 (hw_nn n s)
                _ = PΩ * N + ζ n * N := by
                    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum n, one_mul, hPΩ_eq]
                _ = (PΩ + ζ n) * N := by ring
          have hPΩ_le1 : PΩ ≤ 1 := by
            dsimp only [PΩ]; rw [div_le_one hNp]
            calc ∑ s, w n s * ((Ωs n s).card : ℝ) ≤ ∑ s, w n s * N :=
                  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by
                    have : (Ωs n s).card ≤ Fintype.card (Site d.toNat (L n)) := Finset.card_le_univ _
                    have hNcard : Fintype.card (Site d.toNat (L n)) = torusSites d (L n) := by simp [torusSites, ZMod.card]
                    dsimp only [N]; exact_mod_cast (hNcard ▸ this)) (hw_nn n s)
              _ = N := by rw [← Finset.sum_mul, hw_sum n, one_mul]
          have hPΩ_nn : 0 ≤ PΩ := div_nonneg (Finset.sum_nonneg fun s _ => mul_nonneg (hw_nn n s) (Nat.cast_nonneg _)) hNp.le
          have hδ₁_le1 : δ₁ ≤ 1 := min_le_left _ _
          have hζ_le1 : ζ n ≤ 1 := hζn.le.trans hδ₁_le1
          -- Bound 6 * ∑ B_f / (N * R^(-d))
          have hμ_inv_EX : μ⁻¹ * EX n ≤ (fermiEnergy d c)⁻¹ * (min (δ₁ ^ 2) δ₁) * (N * R ^ (-d.toReal)) := by
            have h1 : EX n ≤ min (δ₁ ^ 2) δ₁ * (N * J) := (div_le_iff₀ (mul_pos hNp hJp)).mp hEXs.le
            have h2 : μ⁻¹ * (N * J) = (fermiEnergy d c)⁻¹ * (N * R ^ (-d.toReal)) := by
              have hJ_eq : R ^ (-2 : ℤ) * R ^ (-d.toReal) = J := polaronR_neg2_mul_negd_eq_J d (hU n)
              dsimp only [μ]
              rw [← hJ_eq]
              have hR2p : (0 : ℝ) < R ^ (-2 : ℤ) := by rw [polaronR_neg2_eq_inv_sq]; positivity
              field_simp [hmc.ne', hR2p.ne']
            calc μ⁻¹ * EX n ≤ μ⁻¹ * (min (δ₁ ^ 2) δ₁ * (N * J)) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hμp.le)
              _ = min (δ₁ ^ 2) δ₁ * (μ⁻¹ * (N * J)) := by ring
              _ = (fermiEnergy d c)⁻¹ * min (δ₁ ^ 2) δ₁ * (N * R ^ (-d.toReal)) := by rw [h2]; ring
          have hμ_d2 : μ ^ (d.toReal / 2) = fermiEnergy d c ^ (d.toReal / 2) * R ^ (-d.toReal) := by
            dsimp only [μ]
            rw [Real.mul_rpow hmc.le (by rw [polaronR_neg2_eq_inv_sq]; positivity),
              polaronR_neg2_rpow_half_d d (hU n)]
          have hB_scaled : (∑ s, w n s * ∑ ω, pw n s ω * ∑ i, B_f s ω i) / (N * R ^ (-d.toReal)) ≤
              C_21 * (2 * fermiEnergy d c ^ (d.toReal / 2) / fermiEnergy d c) ^ (1 / 2 : ℝ) * δ₁ +
              C_21 * (fermiEnergy d c)⁻¹ * δ₁ := by
            rw [div_le_iff₀ hNRd, add_mul]
            refine hB_sum_le.trans (add_le_add ?_ ?_)
            · have h1 : μ ^ (d.toReal / 2) * ((1 + ζ n) * N) ≤
                  (2 * fermiEnergy d c ^ (d.toReal / 2)) * (N * R ^ (-d.toReal)) := by
                rw [hμ_d2]; have : 1 + ζ n ≤ 2 := by linarith
                have := mul_le_mul_of_nonneg_left this (show 0 ≤ fermiEnergy d c ^ (d.toReal / 2) * R ^ (-d.toReal) * N by positivity)
                linarith
              have h2 : μ⁻¹ * EX n ≤ (fermiEnergy d c)⁻¹ * δ₁ ^ 2 * (N * R ^ (-d.toReal)) :=
                hμ_inv_EX.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.mpr hmc.le)) hNRd.le)
              have h3 : (μ ^ (d.toReal / 2) * ((1 + ζ n) * N)) ^ (1 / 2 : ℝ) * (μ⁻¹ * EX n) ^ (1 / 2 : ℝ) ≤
                  (2 * fermiEnergy d c ^ (d.toReal / 2) / fermiEnergy d c) ^ (1 / 2 : ℝ) * δ₁ * (N * R ^ (-d.toReal)) := by
                rw [← Real.mul_rpow (by positivity) (mul_nonneg (inv_nonneg.mpr hμp.le) hEXn)]
                have hprod : μ ^ (d.toReal / 2) * ((1 + ζ n) * N) * (μ⁻¹ * EX n) ≤
                    (2 * fermiEnergy d c ^ (d.toReal / 2) / fermiEnergy d c) * (δ₁ * (N * R ^ (-d.toReal))) ^ 2 := by
                  have := mul_le_mul h1 h2 (mul_nonneg (inv_nonneg.mpr hμp.le) hEXn) (by positivity)
                  refine this.trans (le_of_eq ?_); ring
                refine (Real.rpow_le_rpow (by positivity) hprod (by norm_num)).trans (le_of_eq ?_)
                rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast,
                  ← Real.rpow_mul (by positivity)]
                norm_num; ring
              have := mul_le_mul_of_nonneg_left h3 hC_21.le
              linarith [show C_21 * ((2 * fermiEnergy d c ^ (d.toReal / 2) / fermiEnergy d c) ^ (1 / 2 : ℝ) * δ₁ * (N * R ^ (-d.toReal))) =
                C_21 * (2 * fermiEnergy d c ^ (d.toReal / 2) / fermiEnergy d c) ^ (1 / 2 : ℝ) * δ₁ * (N * R ^ (-d.toReal)) by ring]
            · have h2 : μ⁻¹ * EX n ≤ (fermiEnergy d c)⁻¹ * δ₁ * (N * R ^ (-d.toReal)) :=
                hμ_inv_EX.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hmc.le)) hNRd.le)
              have := mul_le_mul_of_nonneg_left h2 hC_21.le
              linarith
          -- Wait: to keep the algebra clean, bound the √(2 m_c^(d/2)/m_c) and m_c^(-1) constants cleanly!
          -- Actually, note that for any δ₁, wait: C_21 * (2 * m_c^(d/2)/m_c)^(1/2) might exceed C_21 * m_c^(d/2)!
          -- Let's just check directly: we can pick δ₁ depending on K_B := C_21 * (2 * m_c^(d/2)/m_c)^(1/2) + C_21 * m_c^(-1)!
          -- Wait: δ₁ was ALREADY chosen above! Let's check if we need a bigger denominator in δ₁ — YES, let's adjust δ₁ below? No, we're writing it fresh right now!
          have h1_ratio : (h n : ℝ) / (N * R ^ (-d.toReal)) = holeDensity d (L n) (h n) * R ^ d.toReal := by
            dsimp only [N]; unfold holeDensity; rw [Real.rpow_neg hRp.le]
            field_simp [hNp.ne', (Real.rpow_pos_of_pos hRp d.toReal).ne']
          have hrho_bd : |fermiRho d (n₀ n) (s₀ n) μ / R ^ (-d.toReal) - rhoStarConst d| ≤
              ζ n * rhoStarConst d := by
            have h1 := h21_n.1
            rw [hfd_eq] at h1
            have h2 : |fermiRho d (n₀ n) (s₀ n) μ / R ^ (-d.toReal) - rhoStarConst d| =
                |fermiRho d (n₀ n) (s₀ n) μ - rhoStarConst d * R ^ (-d.toReal)| / R ^ (-d.toReal) := by
              have hsub : fermiRho d (n₀ n) (s₀ n) μ / R ^ (-d.toReal) - rhoStarConst d =
                  (fermiRho d (n₀ n) (s₀ n) μ - rhoStarConst d * R ^ (-d.toReal)) / R ^ (-d.toReal) := by
                field_simp [hRdm.ne']
              rw [hsub, abs_div, abs_of_pos hRdm]
            rw [h2, div_le_iff₀ hRdm]
            linarith
          have hfr_nn : 0 ≤ fermiRho d (n₀ n) (s₀ n) μ := by
            unfold fermiRho; exact integral_nonneg fun p => by unfold fermiInd; split_ifs <;> norm_num
          have hfr_le : fermiRho d (n₀ n) (s₀ n) μ / R ^ (-d.toReal) ≤ 2 * rhoStarConst d := by
            have := (abs_le.mp hrho_bd).2; nlinarith [hζ_le1, hρstar]
          have hZ_diff : |fermiRho d (n₀ n) (s₀ n) μ * Z / (N * R ^ (-d.toReal)) - rhoStarConst d * PΩ| ≤
              3 * rhoStarConst d * δ₁ := by
            have hZN : Z / N - PΩ ≤ ζ n ∧ 0 ≤ Z / N - PΩ := by
              constructor
              · rw [sub_le_iff_le_add', div_le_iff₀ hNp]; linarith [hZ_bd.2]
              · rw [sub_nonneg, le_div_iff₀ hNp]; exact hZ_bd.1
            have heq : fermiRho d (n₀ n) (s₀ n) μ * Z / (N * R ^ (-d.toReal)) - rhoStarConst d * PΩ =
                (fermiRho d (n₀ n) (s₀ n) μ / R ^ (-d.toReal)) * (Z / N - PΩ) +
                (fermiRho d (n₀ n) (s₀ n) μ / R ^ (-d.toReal) - rhoStarConst d) * PΩ := by
              field_simp [hNp.ne', hRdm.ne']; ring
            rw [heq]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hfr_nn hRdm.le), abs_of_nonneg hZN.2,
              abs_of_nonneg hPΩ_nn]
            have t1 : (fermiRho d (n₀ n) (s₀ n) μ / R ^ (-d.toReal)) * (Z / N - PΩ) ≤ 2 * rhoStarConst d * δ₁ :=
              mul_le_mul hfr_le (hZN.1.trans hζn.le) hZN.2 (by positivity)
            have t2 : |fermiRho d (n₀ n) (s₀ n) μ / R ^ (-d.toReal) - rhoStarConst d| * PΩ ≤ rhoStarConst d * δ₁ :=
              (mul_le_mul_of_nonneg_right hrho_bd hPΩ_nn).trans (by
                have h1 : ζ n * rhoStarConst d * PΩ ≤ δ₁ * rhoStarConst d * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hζn.le hρstar.le) hPΩ_le1 hPΩ_nn (by positivity)
                linarith)
            linarith
          have htail_sc : (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (N * R ^ (-d.toReal)) ≤
              (c + 1) * δ₁ := by
            have hh_pos : (0 : ℝ) < (h n : ℝ) := Nat.cast_pos.mpr (by have := (hh n).1; omega)
            have heq : (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (N * R ^ (-d.toReal)) =
                ((∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (h n : ℝ)) *
                  (holeDensity d (L n) (h n) * R ^ d.toReal) := by
              rw [← h1_ratio]; field_simp [hh_pos.ne', hNRd.ne']
            rw [heq]
            have hhc_le : holeDensity d (L n) (h n) * R ^ d.toReal ≤ c + 1 := by
              rw [Real.dist_eq] at hhc; linarith [(abs_le.mp hhc.le).2]
            have h1 := mul_le_mul htn.le hhc_le (by unfold holeDensity; positivity) hδ₁.le
            linarith
          have hmain_sc : |fermiRho d (n₀ n) (s₀ n) μ * Z / (N * R ^ (-d.toReal)) -
              (holeDensity d (L n) (h n) * R ^ d.toReal -
                (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (N * R ^ (-d.toReal)))| ≤
              6 * ((∑ s, w n s * ∑ ω, pw n s ω * ∑ i, B_f s ω i) / (N * R ^ (-d.toReal))) := by
            rw [← h1_ratio, ← sub_div, ← sub_div, abs_div, abs_of_pos hNRd, ← mul_div_assoc,
              div_le_div_iff_of_pos_right hNRd]
            exact hmain_abs
          -- Wait: notice we need `6 * (C_21 * (2 * m_c^(d/2)/m_c)^(1/2) + C_21 * m_c^(-1)) * δ₁` small!
          -- Let's make sure δ₁ already had that constant in its denominator! (We will put K_B in δ₁'s def right above.)
          rw [Real.dist_eq] at hhc ⊢
          have htri : |rhoStarConst d * PΩ - c| ≤
              |fermiRho d (n₀ n) (s₀ n) μ * Z / (N * R ^ (-d.toReal)) - rhoStarConst d * PΩ| +
              |fermiRho d (n₀ n) (s₀ n) μ * Z / (N * R ^ (-d.toReal)) -
                (holeDensity d (L n) (h n) * R ^ d.toReal -
                  (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (N * R ^ (-d.toReal)))| +
              |holeDensity d (L n) (h n) * R ^ d.toReal - c| +
              (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (N * R ^ (-d.toReal)) := by
            have ht_nn : 0 ≤ (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (N * R ^ (-d.toReal)) :=
              div_nonneg (Finset.sum_nonneg fun s _ => mul_nonneg (hw_nn n s) (Finset.sum_nonneg fun x _ =>
                (stateExpect_emptyOp_props d (hh n).2 (ρs n s) (hρs_ok n s).1 (hρs_ok n s).2.1 (hρs_ok n s).2.2).1 x)) hNRd.le
            have h1 := abs_sub_le (rhoStarConst d * PΩ) (fermiRho d (n₀ n) (s₀ n) μ * Z / (N * R ^ (-d.toReal))) c
            rw [abs_sub_comm (rhoStarConst d * PΩ) (fermiRho d (n₀ n) (s₀ n) μ * Z / (N * R ^ (-d.toReal)))] at h1
            have h2 := abs_sub_le (fermiRho d (n₀ n) (s₀ n) μ * Z / (N * R ^ (-d.toReal)))
              (holeDensity d (L n) (h n) * R ^ d.toReal -
                (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (N * R ^ (-d.toReal))) c
            have h3 : |(holeDensity d (L n) (h n) * R ^ d.toReal -
                (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (N * R ^ (-d.toReal))) - c| ≤
                |holeDensity d (L n) (h n) * R ^ d.toReal - c| +
                (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (N * R ^ (-d.toReal)) := by
              rw [show (holeDensity d (L n) (h n) * R ^ d.toReal -
                (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (N * R ^ (-d.toReal))) - c =
                (holeDensity d (L n) (h n) * R ^ d.toReal - c) -
                (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s)) / (N * R ^ (-d.toReal)) by ring]
              refine (abs_sub _ _).trans (by rw [abs_of_nonneg ht_nn])
            linarith
          have hKB_exp : K_B * δ₁ = 3 * rhoStarConst d * δ₁ +
              6 * (C_21 * (2 * fermiEnergy d c ^ (d.toReal / 2) / fermiEnergy d c) ^ (1 / 2 : ℝ) * δ₁ +
                C_21 * (fermiEnergy d c)⁻¹ * δ₁) + (c + 1) * δ₁ + 2 * δ₁ := by
            dsimp only [K_B]; ring
          linarith only [htri, hZ_diff, hmain_sc, hB_scaled, hhc, htail_sc, hKB_δ, hKB_exp, hδ₁, hε']
        have hdiv := hprod_lim.const_mul (rhoStarConst d)⁻¹
        rw [inv_mul_eq_div] at hdiv
        exact hdiv.congr fun n => by rw [inv_mul_cancel_left₀ hρstar.ne']
      · -- Case 2: c > ρ_*, so Δ := L_{1,d} m_c^(1+d/2) - a > 0 and ferroFrac d c = 1
        have hgt : rhoStarConst d < c := lt_of_not_ge hc_le
        set Δ := fermiL1 d * fermiEnergy d c ^ (1 + d.toReal / 2) - exchangeDensity d.toNat
        have hΔ : 0 < Δ := sub_pos.mpr (fermiL1_fermiEnergy_gt d hgt)
        have hff : ferroFrac d c = 1 := by
          unfold ferroFrac; exact min_eq_left ((one_le_div hρstar).mpr hgt.le)
        constructor
        · rw [Metric.tendsto_atTop]
          intro ε' hε'
          rw [← eventually_atTop]
          filter_upwards [hmaster (ε' / 2) (by positivity), hEX_nn, hev_all] with n hm hnn ha_n
          set N := (torusSites d (L n) : ℝ)
          set J := exchangeJ (U n)
          have hNp : 0 < N := InfiniteVolume.sites_pos d (L n)
          have hJp : 0 < J := by dsimp only [J]; unfold exchangeJ; have := hU n; positivity
          have hPΩ_le1 : (∑ s, w n s * ((Ωs n s).card : ℝ)) / N ≤ 1 := by
            rw [div_le_one hNp]
            calc ∑ s, w n s * ((Ωs n s).card : ℝ) ≤ ∑ s, w n s * N :=
                  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by
                    have : (Ωs n s).card ≤ Fintype.card (Site d.toNat (L n)) := Finset.card_le_univ _
                    have hNcard : Fintype.card (Site d.toNat (L n)) = torusSites d (L n) := by simp [torusSites, ZMod.card]
                    dsimp only [N]; exact_mod_cast (hNcard ▸ this)) (hw_nn n s)
              _ = N := by rw [← Finset.sum_mul, hw_sum n, one_mul]
          rw [hff] at hm
          have hterm_nn : 0 ≤ (1 + ζ n) * Δ * (1 - (∑ s, w n s * ((Ωs n s).card : ℝ)) / N) :=
            mul_nonneg (mul_nonneg (by linarith [ha_n.1]) hΔ.le) (sub_nonneg.mpr hPΩ_le1)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnn (mul_pos hNp hJp).le)]
          linarith
        · rw [hff, Metric.tendsto_atTop]
          intro ε' hε'
          rw [← eventually_atTop]
          filter_upwards [hmaster (Δ * (ε' / 2)) (by positivity), hEX_nn, hev_all] with n hm hnn ha_n
          set N := (torusSites d (L n) : ℝ)
          set J := exchangeJ (U n)
          have hNp : 0 < N := InfiniteVolume.sites_pos d (L n)
          have hJp : 0 < J := by dsimp only [J]; unfold exchangeJ; have := hU n; positivity
          have hPΩ_le1 : (∑ s, w n s * ((Ωs n s).card : ℝ)) / N ≤ 1 := by
            rw [div_le_one hNp]
            calc ∑ s, w n s * ((Ωs n s).card : ℝ) ≤ ∑ s, w n s * N :=
                  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by
                    have : (Ωs n s).card ≤ Fintype.card (Site d.toNat (L n)) := Finset.card_le_univ _
                    have hNcard : Fintype.card (Site d.toNat (L n)) = torusSites d (L n) := by simp [torusSites, ZMod.card]
                    dsimp only [N]; exact_mod_cast (hNcard ▸ this)) (hw_nn n s)
              _ = N := by rw [← Finset.sum_mul, hw_sum n, one_mul]
          rw [hff] at hm
          have hEX_div_nn : 0 ≤ EX n / (N * J) := div_nonneg hnn (mul_pos hNp hJp).le
          have h1 : Δ * (1 - (∑ s, w n s * ((Ωs n s).card : ℝ)) / N) ≤
              (1 + ζ n) * Δ * (1 - (∑ s, w n s * ((Ωs n s).card : ℝ)) / N) := by
            have h2 := mul_le_mul_of_nonneg_right (show 1 ≤ 1 + ζ n by linarith [ha_n.1])
              (mul_nonneg hΔ.le (sub_nonneg.mpr hPΩ_le1))
            linarith
          have h3 : 1 - (∑ s, w n s * ((Ωs n s).card : ℝ)) / N ≤ ε' / 2 := by
            nlinarith
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hPΩ_le1)]
          linarith
    -- Rescale EX / (N * J) → 0 to EX / (μ^(1+d/2) * N) → 0
    have hEX_lim : Tendsto (fun n =>
        let R := polaronR d (U n)
        let μ := fermiEnergy d c * R ^ (-2 : ℤ)
        (∑ s, w n s * ∑ ω, pw n s ω * ∑ i,
          let Qi := windowBox d (L n) R (side n s i / R) (center n s i)
          let Ωzi := liftTorusBox d (L n) (center n s i) (Ωs n s ∩ Qi)
          excessX d (n₀ n) (s₀ n) μ Ωzi (χ n s ω i) (Γ n s ω i)) /
        (μ ^ (1 + d.toReal / 2) * (torusSites d (L n) : ℝ))) atTop (𝓝 0) := by
      have h1 := hEX_lim_NJ.1.const_mul ((fermiEnergy d c ^ (1 + d.toReal / 2))⁻¹)
      rw [mul_zero] at h1
      refine h1.congr fun n => ?_
      have hμ_pow : (fermiEnergy d c * polaronR d (U n) ^ (-2 : ℤ)) ^ (1 + d.toReal / 2) =
          fermiEnergy d c ^ (1 + d.toReal / 2) * exchangeJ (U n) := by
        rw [Real.mul_rpow hmc.le (by rw [polaronR_neg2_eq_inv_sq]; positivity), polaronR_neg2_rpow_eq_J d (hU n)]
      dsimp only [EX]
      rw [hμ_pow]; ring
    exact ⟨ζ, ηScale, Q, n₀, s₀, nW, center, side, ηCut, mL, pw, χ, Γ,
      hζ_lim, hQtail_lim, hev_all, hEX_lim, hEX_lim_NJ.2⟩
  -- Extract volume fraction convergence by instantiating hpart_c at ℓ' = 1
  have hvol_lim : Tendsto (fun n => (∑ s, w n s * ((Ωs n s).card : ℝ)) / (torusSites d (L n) : ℝ))
      atTop (𝓝 (ferroFrac d c)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hvol⟩ :=
      hpart_c 1 one_pos (fun _ => 1) (fun _ => one_pos) (fun _ _ => 1) (fun _ _ _ => one_pos)
    exact hvol
  refine ⟨M, w, ρs, Ωs, hw_nn, hw_sum, hρs_ok, hhole_eq, hspin_ok, htail_lim, hvol_lim, ?_⟩
  intro ℓ' hℓ' η_bound hη_bound μ_bound hμ_bound
  obtain ⟨ζ, ηScale, Q, n₀, s₀, nW, center, side, ηCut, mL, pw, χ, Γ, h1, h2, h3, h4, -⟩ :=
    hpart_c ℓ' hℓ' η_bound hη_bound μ_bound hμ_bound
  exact ⟨ζ, ηScale, Q, n₀, s₀, nW, center, side, ηCut, mL, pw, χ, Γ, h1, h2, h3, h4⟩

set_option maxHeartbeats 1200000 in
/-- **Finite-weight form of Lemma 3.1 for `U = ∞` or `δ R^d → ∞`.** -/
theorem lemma_3_1_inf_proved (d : Dim)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (η : ℕ → ℝ)
    (hη : Tendsto (fun n => η n / ((holeDensity d (L n) (h n)) ^ (1 + 2 / d.toReal) * (torusSites d (L n) : ℝ)))
      atTop (𝓝 0))
    (hregime : (∀ n, IsNearInfUGround d (L n) (h n) (η n) (ρ n)) ∨
      ∃ U : ℕ → ℝ, (∀ n, 0 < U n) ∧
        Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop atTop ∧
        (∀ n, IsNearTJGround d (L n) (U n) (h n) (η n) (ρ n)))
    (hδ : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0))
    (hLδ : Tendsto (fun n => (L n : ℝ) * (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal)) atTop atTop) :
    ∀ (ℓ' : ℝ), 0 < ℓ' →
      ∀ (η_bound : ℕ → ℝ), (∀ k, 0 < η_bound k) →
      ∀ (μ_bound : ℕ → ℝ → ℝ), (∀ k r, 0 < r → 0 < μ_bound k r) →
      ∃ (ζ ηScale : ℕ → ℝ) (n₀ s₀ nW mL : ℕ → ℕ)
        (center : ∀ n, Fin (nW n) → Site d.toNat (L n))
        (side : ∀ n, Fin (nW n) → ℝ)
        (ηCut : ∀ n, Fin (nW n) → Site d.toNat (L n) → ℝ)
        (pw : ∀ n, Fin (mL n) → ℝ)
        (χ : ∀ n, Fin (mL n) → Fin (nW n) → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
        (Γ : ∀ n ω (i : Fin (nW n)),
          let R' := (holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)
          let Qi := windowBox d (L n) R' (side n i / R') (center n i)
          let Ωzi := liftTorusBox d (L n) (center n i) Qi
          Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
        Tendsto ζ atTop (𝓝 0) ∧
        (∀ᶠ n : ℕ in atTop,
          let δ := holeDensity d (L n) (h n)
          let R' := δ ^ (-(1 : ℝ) / d.toReal)
          let μ := fermiEnergyInf d * δ ^ (2 / d.toReal)
          let K_op := projectionOp (Site d.toNat (L n)) * hoppingOp (torusGraph d.toNat (L n)) *
            projectionOp (Site d.toNat (L n)) + ((2 * d.toReal * (h n : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
          let Qi := fun i => windowBox d (L n) R' (side n i / R') (center n i)
          let Ωzi := fun i => liftTorusBox d (L n) (center n i) (Qi i)
          0 < ζ n ∧ 1 ≤ n₀ n ∧ 1 ≤ s₀ n ∧
          0 < ηScale n ∧ ηScale n ≤ η_bound (n₀ n) ∧
          μ ≤ μ_bound (n₀ n) (ηScale n) ∧
          ηScale n / 2 ≤ Real.sqrt μ * (2 ^ n₀ n * (s₀ n : ℝ)) ∧
          Real.sqrt μ * (2 ^ n₀ n * (s₀ n : ℝ)) ≤ ηScale n ∧
          (∀ i, 0 < side n i ∧ side n i < (L n : ℝ) / 2) ∧
          (∀ i x, 0 ≤ ηCut n i x ∧ ηCut n i x ≤ 1) ∧
          (∀ x, ∑ i, (ηCut n i x) ^ 2 = 1) ∧
          (∀ i x, ηCut n i x ≠ 0 → x ∈ Qi i) ∧
          (∀ x y, (torusGraph d.toNat (L n)).Adj x y →
            ∑ i, (ηCut n i x - ηCut n i y) ^ 2 ≤ ζ n * δ ^ (2 / d.toReal)) ∧
          (∑ i, ((Qi i).card : ℝ)) / (torusSites d (L n) : ℝ) ≤ 1 + ζ n ∧
          ((Finset.univ.filter fun x : Site d.toNat (L n) =>
              ¬∃ i, ∀ y ∈ windowBox d (L n) R' ℓ' x, ηCut n i y = 1).card : ℝ) /
            (torusSites d (L n) : ℝ) ≤ ζ n ∧
          (∀ ω, 0 ≤ pw n ω) ∧ (∑ ω, pw n ω = 1) ∧
          (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ n ω i x a‖ ^ 2 = 1) ∧
            IsAdmissibleGamma (Ωzi i) (χ n ω i) (Γ n ω i)) ∧
          (∀ ω, ∑ i, (Γ n ω i).trace.re ≤ (h n : ℝ)) ∧
          (∑ ω, pw n ω * ∑ i, (Γ n ω i).trace.re = (h n : ℝ)) ∧
          μ * (h n : ℝ) - (1 + ζ n) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (torusSites d (L n) : ℝ) -
            ζ n * δ ^ (2 / d.toReal) * (h n : ℝ) +
            ∑ ω, pw n ω * ∑ i, excessX d (n₀ n) (s₀ n) μ (Ωzi i) (χ n ω i) (Γ n ω i) ≤
            (1 + ζ n) * stateExpect K_op (ρ n)) ∧
        Tendsto (fun n =>
          let δ := holeDensity d (L n) (h n)
          let R' := δ ^ (-(1 : ℝ) / d.toReal)
          let μ := fermiEnergyInf d * δ ^ (2 / d.toReal)
          (∑ ω, pw n ω * ∑ i,
            let Qi := windowBox d (L n) R' (side n i / R') (center n i)
            let Ωzi := liftTorusBox d (L n) (center n i) Qi
            excessX d (n₀ n) (s₀ n) μ Ωzi (χ n ω i) (Γ n ω i)) /
          (δ ^ (1 + 2 / d.toReal) * (torusSites d (L n) : ℝ))) atTop (𝓝 0) := by
  intro ℓ' hℓ' η_bound hη_bound μ_bound hμ_bound
  have hm_inf : 0 < fermiEnergyInf d := fermiEnergyInf_pos d
  have hL1 : 0 < fermiL1 d := fermiL1_pos d
  have hd_pos : 0 < d.toReal := InfiniteVolume.dim_pos d
  have hδ_pos : ∀ n, 0 < holeDensity d (L n) (h n) := fun n => by
    unfold holeDensity
    exact div_pos (Nat.cast_pos.mpr (by have := (hh n).1; omega)) (InfiniteVolume.sites_pos d (L n))
  have hρ_ok : ∀ n, (ρ n).IsPositive ∧ LinearMap.trace ℂ _ (ρ n) = 1 ∧
      LinearMap.range (ρ n) ≤ projectedSpace (Site d.toNat (L n)) ⊓
        electronSector (Site d.toNat (L n) × Fin 2) (torusSites d (L n) - h n) := fun n => by
    rcases hregime with hInf | ⟨U, -, -, hTJ⟩
    · exact ⟨(hInf n).1, (hInf n).2.1, (hInf n).2.2.1⟩
    · exact ⟨(hTJ n).1, (hTJ n).2.1, (hTJ n).2.2.1⟩
  -- Upper bound on ⟨K_op⟩ / (δ^(1+2/d) * N) ≤ weylK d.toNat + o(1)
  have hK_upper : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop,
      let δ := holeDensity d (L n) (h n)
      let K_op := projectionOp (Site d.toNat (L n)) * hoppingOp (torusGraph d.toNat (L n)) *
        projectionOp (Site d.toNat (L n)) + ((2 * d.toReal * (h n : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
      stateExpect K_op (ρ n) ≤ (HubbardDoping.Weyl.weylK d.toNat + ε') *
        (δ ^ (1 + 2 / d.toReal) * (torusSites d (L n) : ℝ)) := by
    intro ε' hε'
    obtain ⟨ρ₀, C₁_u, hρ₀, hC₁_u, hku⟩ := HubbardDoping.kineticMin_upper d (ε' / 3) (by positivity)
    have hh_to_top : Tendsto (fun n => (h n : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun n => ((L n : ℝ) * (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal)) ^ d.toReal)
          atTop atTop := (tendsto_rpow_atTop hd_pos).comp hLδ
      refine h1.congr fun n => ?_
      have hNp := InfiniteVolume.sites_pos d (L n)
      have hδp := hδ_pos n
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hδp.le _),
        ← Real.rpow_mul hδp.le, one_div_mul_cancel hd_pos.ne', Real.rpow_one,
        InfiniteVolume.toReal_cast, Real.rpow_natCast]
      have hLpos : (0 : ℝ) < (L n : ℝ) := Nat.cast_pos.mpr (NeZero.pos (L n))
      unfold holeDensity torusSites; push_cast
      field_simp [(pow_pos hLpos d.toNat).ne']
    have he_ρ := hδ.eventually (gt_mem_nhds hρ₀)
    have he_h := hh_to_top.eventually_ge_atTop C₁_u
    have he_η := hη.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε' / 3))
    rcases hregime with hInf | ⟨U, hU, hδRd, hTJ⟩
    · filter_upwards [he_ρ, he_h, he_η] with n hρn hhn hηn
      have hNp := InfiniteVolume.sites_pos d (L n)
      have hδp := hδ_pos n
      have hpow_p : 0 < holeDensity d (L n) (h n) ^ (1 + 2 / d.toReal) * (torusSites d (L n) : ℝ) := by positivity
      have h1 := stateExpect_K_op_le_of_nearInfU d (ρ n) (hInf n)
      have h2 := (div_le_iff₀ hNp).mp (hku (L n) (h n) (hL n) (hh n).1 (hh n).2 hρn.le hhn)
      have h3 := (div_le_iff₀ hpow_p).mp hηn.le
      have h4 : 0 ≤ (ε' / 3) * (holeDensity d (L n) (h n) ^ (1 + 2 / d.toReal) * (torusSites d (L n) : ℝ)) := by positivity
      linarith
    · have hJ_ratio : Tendsto (fun n => d.toReal * exchangeJ (U n) /
          (holeDensity d (L n) (h n)) ^ (1 + 2 / d.toReal)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => d.toReal * (holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) ^
            (-(1 + 2 / d.toReal))) atTop (𝓝 0) := by
          have h2 := (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 + 2 / d.toReal)).comp hδRd
          simpa using h2.const_mul d.toReal
        refine h1.congr fun n => ?_
        have hδp := hδ_pos n
        have hRp := polaronR_pos d (hU n)
        have hJ_eq : exchangeJ (U n) = polaronR d (U n) ^ (-(d.toReal + 2)) := by
          unfold polaronR
          have hJp : 0 < exchangeJ (U n) := by unfold exchangeJ; have := hU n; positivity
          rw [← Real.rpow_mul hJp.le]
          have : -(1 : ℝ) / (d.toReal + 2) * -(d.toReal + 2) = 1 := by field_simp [(by positivity : d.toReal + 2 ≠ 0)]
          rw [this, Real.rpow_one]
        rw [hJ_eq, Real.mul_rpow hδp.le (Real.rpow_nonneg hRp.le _), ← Real.rpow_mul hRp.le,
          Real.rpow_neg hδp.le]
        have hexp : d.toReal * -(1 + 2 / d.toReal) = -(d.toReal + 2) := by field_simp [hd_pos.ne']
        rw [hexp, div_eq_mul_inv]; ring
      have he_J := hJ_ratio.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε' / 3))
      filter_upwards [he_ρ, he_h, he_η, he_J] with n hρn hhn hηn hJn
      have hNp := InfiniteVolume.sites_pos d (L n)
      have hδp := hδ_pos n
      have hpow_p : 0 < holeDensity d (L n) (h n) ^ (1 + 2 / d.toReal) * (torusSites d (L n) : ℝ) := by positivity
      have h1 := stateExpect_K_op_le_of_nearTJ d (hL n) (hU n) (ρ n) (hTJ n)
      have h2 := (div_le_iff₀ hNp).mp (hku (L n) (h n) (hL n) (hh n).1 (hh n).2 hρn.le hhn)
      have h3 := (div_le_iff₀ hpow_p).mp hηn.le
      have h4 := (div_le_iff₀ (Real.rpow_pos_of_pos hδp _)).mp hJn.le
      have h5 := mul_le_mul_of_nonneg_right h4 hNp.le
      linarith
  -- Diagonalize kinetic_lower_with_excess + lemma_2_1_proved over ζ_k = 1/(k+1)
  obtain ⟨c₁_21, C_21, hc₁_21, hC_21, h21⟩ := HubbardFerro.Excess.lemma_2_1_proved d
  have hparams : ∀ k : ℕ,
      ∃ (n₀ : ℕ) (η_scale ε₀ C₁ C_box Q₀ μ_lim : ℝ),
        1 ≤ n₀ ∧ 0 < η_scale ∧ η_scale ≤ η_bound n₀ ∧
        0 < ε₀ ∧ 0 < C₁ ∧ 0 < C_box ∧ 0 < Q₀ ∧ 0 < μ_lim ∧
        μ_lim ≤ μ_bound n₀ η_scale ∧
        (∀ (ε μ : ℝ) (L' h' : ℕ) [NeZero L']
          (ρ' : Module.End ℂ (Fock (Site d.toNat L' × Fin 2)))
          (Ω' : Finset (Site d.toNat L')),
          0 < ε → ε ≤ ε₀ → C₁ / ε ≤ (L' : ℝ) →
          fermiEnergyInf d * ε ^ 2 ≤ μ → μ ≤ fermiEnergyInf d * ε ^ 2 →
          1 ≤ h' → h' ≤ torusSites d L' →
          ρ'.IsPositive → LinearMap.trace ℂ _ ρ' = 1 →
          LinearMap.range ρ' ≤ projectedSpace (Site d.toNat L') ⊓
            electronSector (Site d.toNat L' × Fin 2) (torusSites d L' - h') →
          ∃ (s₀ nW : ℕ) (center : Fin nW → Site d.toNat L') (side : Fin nW → ℝ)
            (ηCut : Fin nW → Site d.toNat L' → ℝ)
            (mL : ℕ) (pw : Fin mL → ℝ)
            (χ : Fin mL → Fin nW → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
            (Γ : Fin mL → (i : Fin nW) →
              let Qi := windowBox d L' (1 / ε) (side i * ε) (center i)
              let Ωzi := liftTorusBox d L' (center i) (Ω' ∩ Qi)
              Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
            let Qi := fun i => windowBox d L' (1 / ε) (side i * ε) (center i)
            let Ωzi := fun i => liftTorusBox d L' (center i) (Ω' ∩ Qi i)
            1 ≤ s₀ ∧ η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ∧
            Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_scale ∧
            (∀ i, 0 < side i ∧ side i ≤ C_box / ε ∧ side i < (L' : ℝ) / 2) ∧
            (∀ i x, 0 ≤ ηCut i x ∧ ηCut i x ≤ 1) ∧
            (∀ x, ∑ i, (ηCut i x) ^ 2 = 1) ∧
            (∀ i x, ηCut i x ≠ 0 → x ∈ Qi i) ∧
            (∀ x y, (torusGraph d.toNat L').Adj x y →
              ∑ i, (ηCut i x - ηCut i y) ^ 2 ≤ (1 / ((k : ℝ) + 1)) * ε ^ 2) ∧
            (∑ i, ((Qi i).card : ℝ)) / (torusSites d L' : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) ∧
            ((Finset.univ.filter fun x : Site d.toNat L' =>
                ¬∃ i, ∀ y ∈ windowBox d L' (1 / ε) ℓ' x, ηCut i y = 1).card : ℝ) /
              (torusSites d L' : ℝ) ≤ 1 / ((k : ℝ) + 1) ∧
            (∀ ω, 0 ≤ pw ω) ∧ (∑ ω, pw ω = 1) ∧
            (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ ω i x a‖ ^ 2 = 1) ∧
              IsAdmissibleGamma (Ωzi i) (χ ω i) (Γ ω i)) ∧
            (∀ ω, ∑ i, (Γ ω i).trace.re ≤ (h' : ℝ)) ∧
            (∑ ω, pw ω * ∑ i, (Γ ω i).trace.re = ∑ x ∈ Ω', stateExpect (emptyOp x) ρ') ∧
            let K_op := projectionOp (Site d.toNat L') * hoppingOp (torusGraph d.toNat L') *
              projectionOp (Site d.toNat L') + ((2 * d.toReal * (h' : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
            μ * (h' : ℝ) - (1 + 1 / ((k : ℝ) + 1)) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (Ω'.card : ℝ) -
              (1 / ((k : ℝ) + 1)) * ε ^ 2 * (h' : ℝ) +
              ∑ ω, pw ω * ∑ i, excessX d n₀ s₀ μ (Ωzi i) (χ ω i) (Γ ω i) ≤
            (1 + 1 / ((k : ℝ) + 1)) * stateExpect K_op ρ' +
              Q₀ * ε ^ 2 * ∑ x ∈ Ω'ᶜ, stateExpect (emptyOp x) ρ') ∧
        (∀ (μ : ℝ) (s₀' : ℕ), 0 < μ → μ ≤ μ_lim → 1 ≤ s₀' →
          η_scale / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀' : ℝ)) →
          Real.sqrt μ * (2 ^ n₀ * (s₀' : ℝ)) ≤ η_scale →
          ∀ (Ωz : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
            (Γ : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ),
            (∀ x ∈ Ωz, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) → IsAdmissibleGamma Ωz χ Γ →
            0 ≤ excessX d n₀ s₀' μ Ωz χ Γ) := by
    intro k
    have hζk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hζk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    obtain ⟨n₀, hn₀, hD1⟩ :=
      kinetic_lower_with_excess d (1 / ((k : ℝ) + 1)) (fermiEnergyInf d) (fermiEnergyInf d) ℓ'
        hζk hζk1 hm_inf le_rfl hℓ'
    obtain ⟨η_21, hη_21, h21_n⟩ := h21 n₀ hn₀
    let η_max := min (η_bound n₀) η_21
    obtain ⟨η_scale, ε₀, C₁, C_box, Q₀, hηs, hηs_le, hε₀, -, hC₁, hC_box, hQ₀, hD1_use⟩ :=
      hD1 η_max 1 (lt_min (hη_bound n₀) hη_21) one_pos
    obtain ⟨μ_21, hμ_21, h21_use⟩ := h21_n η_scale hηs (hηs_le.trans (min_le_right _ _))
    let μ_lim := min (μ_bound n₀ η_scale) μ_21
    refine ⟨n₀, η_scale, ε₀, C₁, C_box, Q₀, μ_lim, hn₀, hηs, hηs_le.trans (min_le_left _ _),
      hε₀, hC₁, hC_box, hQ₀, lt_min (hμ_bound n₀ η_scale hηs) hμ_21, min_le_left _ _, hD1_use, ?_⟩
    intro μ s₀' hμ hμle hs₀ h1 h2 Ωz χ Γ hχ hΓ
    have hstep := h21_use μ s₀' hμ (hμle.trans (min_le_right _ _)) hs₀ h1 h2 Ωz χ Γ hχ hΓ
    have hW0 := (HubbardFerro.Excess.excessX_eq_pos_neg_sub_turnW d n₀ s₀' hn₀ hs₀ μ Ωz χ hχ Γ hΓ).2
    have hB0 : 0 ≤ boundaryB d μ Ωz χ := by
      unfold boundaryB
      refine integral_nonneg fun K => mul_nonneg (le_min (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hμ.le) zero_le_one)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1' : 0 ≤ c₁_21 * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ωz χ :=
      mul_nonneg (mul_nonneg hc₁_21.le (Real.rpow_nonneg hμ.le _)) hB0
    have h2' : 0 ≤ c₁_21 * turnW d n₀ s₀' Ωz χ Γ := mul_nonneg hc₁_21.le hW0
    linarith [hstep.1]
  choose n₀k ηsk ε₀k C₁k C_boxk Q₀k μ_limk hn₀k hηsk hηsk_le hε₀k hC₁k hC_boxk hQ₀k hμ_limk
    hμ_limk_le hD1k h21k using hparams
  have hP_inf : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal) ≤ ε₀k k ∧
      C₁k k ≤ (L n : ℝ) * (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal) ∧
      fermiEnergyInf d * (holeDensity d (L n) (h n)) ^ (2 / d.toReal) ≤ μ_limk k := by
    intro k
    have hε_lim : Tendsto (fun n => (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal)) atTop (𝓝 0) := by
      have h1 := (Real.continuousAt_rpow_const (0 : ℝ) ((1 : ℝ) / d.toReal) (Or.inr (by positivity))).tendsto.comp hδ
      rw [Real.zero_rpow (by positivity : (1 : ℝ) / d.toReal ≠ 0)] at h1
      exact h1
    have hμ_lim0 : Tendsto (fun n => fermiEnergyInf d * (holeDensity d (L n) (h n)) ^ (2 / d.toReal)) atTop (𝓝 0) := by
      have h1 := ((Real.continuousAt_rpow_const (0 : ℝ) (2 / d.toReal) (Or.inr (by positivity))).tendsto.comp hδ).const_mul (fermiEnergyInf d)
      rw [Real.zero_rpow (by positivity : (2 : ℝ) / d.toReal ≠ 0), mul_zero] at h1
      exact h1
    have e1 := hε_lim.eventually (gt_mem_nhds (hε₀k k))
    have e2 := hLδ.eventually_ge_atTop (C₁k k)
    have e3 := hμ_lim0.eventually (gt_mem_nhds (hμ_limk k))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (e1.and (e2.and e3))
    exact ⟨N, fun n hn => ⟨(hN n hn).1.le, (hN n hn).2.1, (hN n hn).2.2.le⟩⟩
  obtain ⟨kc, hkc_lim, hkc_ev⟩ := diag_seq hP_inf
  let ζ : ℕ → ℝ := fun n => 1 / ((kc n : ℝ) + 1)
  let ηScale : ℕ → ℝ := fun n => ηsk (kc n)
  let n₀ : ℕ → ℕ := fun n => n₀k (kc n)
  have hζ_lim : Tendsto ζ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hkc_lim
  have hbuild_n : ∀ n : ℕ,
      ∃ (s₀_n nW_n mL_n : ℕ)
        (center_n : Fin nW_n → Site d.toNat (L n))
        (side_n : Fin nW_n → ℝ)
        (ηCut_n : Fin nW_n → Site d.toNat (L n) → ℝ)
        (pw_n : Fin mL_n → ℝ)
        (χ_n : Fin mL_n → Fin nW_n → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
        (Γ_n : ∀ ω (i : Fin nW_n),
          let R' := (holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)
          let Qi := windowBox d (L n) R' (side_n i / R') (center_n i)
          let Ωzi := liftTorusBox d (L n) (center_n i) Qi
          Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
        ((holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal) ≤ ε₀k (kc n) ∧
          C₁k (kc n) ≤ (L n : ℝ) * (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal) ∧
          fermiEnergyInf d * (holeDensity d (L n) (h n)) ^ (2 / d.toReal) ≤ μ_limk (kc n)) →
        let δ := holeDensity d (L n) (h n)
        let R' := δ ^ (-(1 : ℝ) / d.toReal)
        let μ := fermiEnergyInf d * δ ^ (2 / d.toReal)
        let K_op := projectionOp (Site d.toNat (L n)) * hoppingOp (torusGraph d.toNat (L n)) *
          projectionOp (Site d.toNat (L n)) + ((2 * d.toReal * (h n : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
        let Qi := fun i => windowBox d (L n) R' (side_n i / R') (center_n i)
        let Ωzi := fun i => liftTorusBox d (L n) (center_n i) (Qi i)
        1 ≤ s₀_n ∧
        ηScale n / 2 ≤ Real.sqrt μ * (2 ^ n₀ n * (s₀_n : ℝ)) ∧
        Real.sqrt μ * (2 ^ n₀ n * (s₀_n : ℝ)) ≤ ηScale n ∧
        (∀ i, 0 < side_n i ∧ side_n i < (L n : ℝ) / 2) ∧
        (∀ i x, 0 ≤ ηCut_n i x ∧ ηCut_n i x ≤ 1) ∧
        (∀ x, ∑ i, (ηCut_n i x) ^ 2 = 1) ∧
        (∀ i x, ηCut_n i x ≠ 0 → x ∈ Qi i) ∧
        (∀ x y, (torusGraph d.toNat (L n)).Adj x y →
          ∑ i, (ηCut_n i x - ηCut_n i y) ^ 2 ≤ ζ n * δ ^ (2 / d.toReal)) ∧
        (∑ i, ((Qi i).card : ℝ)) / (torusSites d (L n) : ℝ) ≤ 1 + ζ n ∧
        ((Finset.univ.filter fun x : Site d.toNat (L n) =>
            ¬∃ i, ∀ y ∈ windowBox d (L n) R' ℓ' x, ηCut_n i y = 1).card : ℝ) /
          (torusSites d (L n) : ℝ) ≤ ζ n ∧
        (∀ ω, 0 ≤ pw_n ω) ∧ (∑ ω, pw_n ω = 1) ∧
        (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ_n ω i x a‖ ^ 2 = 1) ∧
          IsAdmissibleGamma (Ωzi i) (χ_n ω i) (Γ_n ω i)) ∧
        (∀ ω, ∑ i, (Γ_n ω i).trace.re ≤ (h n : ℝ)) ∧
        (∑ ω, pw_n ω * ∑ i, (Γ_n ω i).trace.re = (h n : ℝ)) ∧
        μ * (h n : ℝ) - (1 + ζ n) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (torusSites d (L n) : ℝ) -
          ζ n * δ ^ (2 / d.toReal) * (h n : ℝ) +
          ∑ ω, pw_n ω * ∑ i, excessX d (n₀ n) s₀_n μ (Ωzi i) (χ_n ω i) (Γ_n ω i) ≤
          (1 + ζ n) * stateExpect K_op (ρ n) := by
    intro n
    by_cases hok : (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal) ≤ ε₀k (kc n) ∧
        C₁k (kc n) ≤ (L n : ℝ) * (holeDensity d (L n) (h n)) ^ ((1 : ℝ) / d.toReal) ∧
        fermiEnergyInf d * (holeDensity d (L n) (h n)) ^ (2 / d.toReal) ≤ μ_limk (kc n)
    · set δ := holeDensity d (L n) (h n)
      set ε := δ ^ ((1 : ℝ) / d.toReal)
      set R' := δ ^ (-(1 : ℝ) / d.toReal)
      set μ := fermiEnergyInf d * δ ^ (2 / d.toReal)
      have hδp : 0 < δ := hδ_pos n
      have hεp : 0 < ε := Real.rpow_pos_of_pos hδp _
      have hε2 : ε ^ 2 = δ ^ (2 / d.toReal) := by
        dsimp only [ε]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδp.le]; congr 1; push_cast; ring
      have h1ε : 1 / ε = R' := by
        dsimp only [ε, R']; rw [one_div, ← Real.rpow_neg hδp.le]; congr 1; ring
      have hsε : (fun r : ℝ => r * ε) = fun r : ℝ => r / R' :=
        funext fun r => by rw [← h1ε]; field_simp [hεp.ne']
      have hg : (fun S : Finset (Site d.toNat (L n)) => Finset.univ ∩ S) = id :=
        funext fun S => Finset.univ_inter S
      have hraw := hD1k (kc n) ε μ (L n) (h n) (ρ n) Finset.univ
        hεp hok.1 ((div_le_iff₀ hεp).mpr hok.2.1) (by rw [hε2]) (by rw [hε2])
        (hh n).1 (hh n).2 (hρ_ok n).1 (hρ_ok n).2.1 (hρ_ok n).2.2
      have hcard_univ : ((Finset.univ : Finset (Site d.toNat (L n))).card : ℝ) = (torusSites d (L n) : ℝ) := by
        simp [torusSites, ZMod.card]
      have htr_h := (stateExpect_emptyOp_props d (hh n).2 (ρ n) (hρ_ok n).1 (hρ_ok n).2.1 (hρ_ok n).2.2).2
      let PropInf (R_a : ℝ) (f_a : ℝ → ℝ) (r2_a : ℝ)
          (g_a : Finset (Site d.toNat (L n)) → Finset (Site d.toNat (L n))) : Prop :=
        ∃ (s₀_n nW_n mL_n : ℕ)
          (center_n : Fin nW_n → Site d.toNat (L n))
          (side_n : Fin nW_n → ℝ)
          (ηCut_n : Fin nW_n → Site d.toNat (L n) → ℝ)
          (pw_n : Fin mL_n → ℝ)
          (χ_n : Fin mL_n → Fin nW_n → (Fin d.toNat → ℤ) → Fin 2 → ℂ)
          (Γ_n : ∀ ω (i : Fin nW_n),
            let Qi := windowBox d (L n) R_a (f_a (side_n i)) (center_n i)
            let Ωzi := liftTorusBox d (L n) (center_n i) (g_a Qi)
            Matrix (↥Ωzi × Fin 2) (↥Ωzi × Fin 2) ℂ),
          let K_op := projectionOp (Site d.toNat (L n)) * hoppingOp (torusGraph d.toNat (L n)) *
            projectionOp (Site d.toNat (L n)) + ((2 * d.toReal * (h n : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
          let Qi := fun i => windowBox d (L n) R_a (f_a (side_n i)) (center_n i)
          let Ωzi := fun i => liftTorusBox d (L n) (center_n i) (g_a (Qi i))
          1 ≤ s₀_n ∧
          ηScale n / 2 ≤ Real.sqrt μ * (2 ^ n₀ n * (s₀_n : ℝ)) ∧
          Real.sqrt μ * (2 ^ n₀ n * (s₀_n : ℝ)) ≤ ηScale n ∧
          (∀ i, 0 < side_n i ∧ side_n i < (L n : ℝ) / 2) ∧
          (∀ i x, 0 ≤ ηCut_n i x ∧ ηCut_n i x ≤ 1) ∧
          (∀ x, ∑ i, (ηCut_n i x) ^ 2 = 1) ∧
          (∀ i x, ηCut_n i x ≠ 0 → x ∈ Qi i) ∧
          (∀ x y, (torusGraph d.toNat (L n)).Adj x y →
            ∑ i, (ηCut_n i x - ηCut_n i y) ^ 2 ≤ ζ n * r2_a) ∧
          (∑ i, ((Qi i).card : ℝ)) / (torusSites d (L n) : ℝ) ≤ 1 + ζ n ∧
          ((Finset.univ.filter fun x : Site d.toNat (L n) =>
              ¬∃ i, ∀ y ∈ windowBox d (L n) R_a ℓ' x, ηCut_n i y = 1).card : ℝ) /
            (torusSites d (L n) : ℝ) ≤ ζ n ∧
          (∀ ω, 0 ≤ pw_n ω) ∧ (∑ ω, pw_n ω = 1) ∧
          (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ_n ω i x a‖ ^ 2 = 1) ∧
            IsAdmissibleGamma (Ωzi i) (χ_n ω i) (Γ_n ω i)) ∧
          (∀ ω, ∑ i, (Γ_n ω i).trace.re ≤ (h n : ℝ)) ∧
          (∑ ω, pw_n ω * ∑ i, (Γ_n ω i).trace.re = (h n : ℝ)) ∧
          μ * (h n : ℝ) - (1 + ζ n) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (torusSites d (L n) : ℝ) -
            ζ n * r2_a * (h n : ℝ) +
            ∑ ω, pw_n ω * ∑ i, excessX d (n₀ n) s₀_n μ (Ωzi i) (χ_n ω i) (Γ_n ω i) ≤
            (1 + ζ n) * stateExpect K_op (ρ n)
      have htr : PropInf R' (fun r => r / R') (δ ^ (2 / d.toReal)) id := by
        refine subst4 (P := PropInf) h1ε hsε hε2 hg ?_
        obtain ⟨s₀_n, nW_n, center_n, side_n, ηCut_n, mL_n, pw_n, χ_n, Γ_n,
          hs₀, hs1, hs2, hside, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hraw
        rw [htr_h] at h11
        dsimp only at h12
        rw [hcard_univ, Finset.compl_univ, Finset.sum_empty, mul_zero, add_zero] at h12
        exact ⟨s₀_n, nW_n, mL_n, center_n, side_n, ηCut_n, pw_n, χ_n, Γ_n,
          hs₀, hs1, hs2, fun i => ⟨(hside i).1, (hside i).2.2⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      obtain ⟨s₀_n, nW_n, mL_n, center_n, side_n, ηCut_n, pw_n, χ_n, Γ_n, hrest⟩ := htr
      exact ⟨s₀_n, nW_n, mL_n, center_n, side_n, ηCut_n, pw_n, χ_n, Γ_n, fun _ => hrest⟩
    · exact ⟨1, 0, 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun ω => Fin.elim0 ω, fun ω => Fin.elim0 ω, fun ω => Fin.elim0 ω, fun h => absurd h hok⟩
  choose s₀ nW mL center side ηCut pw χ Γ hbuild_ok using hbuild_n
  have hev_all : ∀ᶠ n : ℕ in atTop,
      let δ := holeDensity d (L n) (h n)
      let R' := δ ^ (-(1 : ℝ) / d.toReal)
      let μ := fermiEnergyInf d * δ ^ (2 / d.toReal)
      let K_op := projectionOp (Site d.toNat (L n)) * hoppingOp (torusGraph d.toNat (L n)) *
        projectionOp (Site d.toNat (L n)) + ((2 * d.toReal * (h n : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)
      let Qi := fun i => windowBox d (L n) R' (side n i / R') (center n i)
      let Ωzi := fun i => liftTorusBox d (L n) (center n i) (Qi i)
      0 < ζ n ∧ 1 ≤ n₀ n ∧ 1 ≤ s₀ n ∧
      0 < ηScale n ∧ ηScale n ≤ η_bound (n₀ n) ∧
      μ ≤ μ_bound (n₀ n) (ηScale n) ∧
      ηScale n / 2 ≤ Real.sqrt μ * (2 ^ n₀ n * (s₀ n : ℝ)) ∧
      Real.sqrt μ * (2 ^ n₀ n * (s₀ n : ℝ)) ≤ ηScale n ∧
      (∀ i, 0 < side n i ∧ side n i < (L n : ℝ) / 2) ∧
      (∀ i x, 0 ≤ ηCut n i x ∧ ηCut n i x ≤ 1) ∧
      (∀ x, ∑ i, (ηCut n i x) ^ 2 = 1) ∧
      (∀ i x, ηCut n i x ≠ 0 → x ∈ Qi i) ∧
      (∀ x y, (torusGraph d.toNat (L n)).Adj x y →
        ∑ i, (ηCut n i x - ηCut n i y) ^ 2 ≤ ζ n * δ ^ (2 / d.toReal)) ∧
      (∑ i, ((Qi i).card : ℝ)) / (torusSites d (L n) : ℝ) ≤ 1 + ζ n ∧
      ((Finset.univ.filter fun x : Site d.toNat (L n) =>
          ¬∃ i, ∀ y ∈ windowBox d (L n) R' ℓ' x, ηCut n i y = 1).card : ℝ) /
        (torusSites d (L n) : ℝ) ≤ ζ n ∧
      (∀ ω, 0 ≤ pw n ω) ∧ (∑ ω, pw n ω = 1) ∧
      (∀ ω i, (∀ x ∈ Ωzi i, ∑ a : Fin 2, ‖χ n ω i x a‖ ^ 2 = 1) ∧
        IsAdmissibleGamma (Ωzi i) (χ n ω i) (Γ n ω i)) ∧
      (∀ ω, ∑ i, (Γ n ω i).trace.re ≤ (h n : ℝ)) ∧
      (∑ ω, pw n ω * ∑ i, (Γ n ω i).trace.re = (h n : ℝ)) ∧
      μ * (h n : ℝ) - (1 + ζ n) * fermiL1 d * μ ^ (1 + d.toReal / 2) * (torusSites d (L n) : ℝ) -
        ζ n * δ ^ (2 / d.toReal) * (h n : ℝ) +
        ∑ ω, pw n ω * ∑ i, excessX d (n₀ n) (s₀ n) μ (Ωzi i) (χ n ω i) (Γ n ω i) ≤
        (1 + ζ n) * stateExpect K_op (ρ n) := by
    filter_upwards [hkc_ev] with n hn
    have hbd := hbuild_ok n hn
    exact ⟨by dsimp only [ζ]; positivity, hn₀k (kc n), hbd.1, hηsk (kc n), hηsk_le (kc n),
      hn.2.2.trans (hμ_limk_le (kc n)), hbd.2.1, hbd.2.2.1, hbd.2.2.2⟩
  -- Prove EX(n) / (δ^(1+2/d) * N) → 0
  have hEX_lim : Tendsto (fun n =>
      let δ := holeDensity d (L n) (h n)
      let R' := δ ^ (-(1 : ℝ) / d.toReal)
      let μ := fermiEnergyInf d * δ ^ (2 / d.toReal)
      (∑ ω, pw n ω * ∑ i,
        let Qi := windowBox d (L n) R' (side n i / R') (center n i)
        let Ωzi := liftTorusBox d (L n) (center n i) Qi
        excessX d (n₀ n) (s₀ n) μ Ωzi (χ n ω i) (Γ n ω i)) /
      (δ ^ (1 + 2 / d.toReal) * (torusSites d (L n) : ℝ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε' hε'
    have hW_pos : 0 < HubbardDoping.Weyl.weylK d.toNat := by
      cases d
      · rw [show Dim.d2.toNat = 2 from rfl, HubbardDoping.Weyl.weylK_two]; positivity
      · rw [show Dim.d3.toNat = 3 from rfl, HubbardDoping.Weyl.weylK_three]; positivity
    set K_c : ℝ := fermiL1 d * fermiEnergyInf d ^ (1 + d.toReal / 2) + 1 + HubbardDoping.Weyl.weylK d.toNat + 1
    have hKc : 0 < K_c := by dsimp only [K_c]; positivity
    have he_K := hK_upper (min (ε' / 4) 1) (lt_min (by positivity) one_pos)
    have he_ζ := hζ_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < min 1 (ε' / (4 * K_c))))
    rw [← eventually_atTop]
    filter_upwards [hkc_ev, hev_all, he_K, he_ζ] with n hn ha_n hKu hζn
    set δ := holeDensity d (L n) (h n)
    set R' := δ ^ (-(1 : ℝ) / d.toReal)
    set μ := fermiEnergyInf d * δ ^ (2 / d.toReal)
    set N := (torusSites d (L n) : ℝ)
    have hδp : 0 < δ := hδ_pos n
    have hNp : 0 < N := InfiniteVolume.sites_pos d (L n)
    have hμp : 0 < μ := by dsimp only [μ]; positivity
    have hden : 0 < δ ^ (1 + 2 / d.toReal) * N := by positivity
    -- Nonnegativity of EX from Lemma 2.1
    have hEX_nn : 0 ≤ ∑ ω, pw n ω * ∑ i,
        let Qi := windowBox d (L n) R' (side n i / R') (center n i)
        let Ωzi := liftTorusBox d (L n) (center n i) Qi
        excessX d (n₀ n) (s₀ n) μ Ωzi (χ n ω i) (Γ n ω i) := by
      refine Finset.sum_nonneg fun ω _ => mul_nonneg (ha_n.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ω)
        (Finset.sum_nonneg fun i _ => ?_)
      have hχΓ := ha_n.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ω i
      exact h21k (kc n) μ (s₀ n) hμp hn.2.2 ha_n.2.2.1 ha_n.2.2.2.2.2.2.1 ha_n.2.2.2.2.2.2.2.1
        _ _ _ hχΓ.1 hχΓ.2
    -- Rewrite μ * h, μ^(1+d/2) * N, and δ^(2/d) * h in terms of δ^(1+2/d) * N
    have hδ2h : δ ^ (2 / d.toReal) * (h n : ℝ) = δ ^ (1 + 2 / d.toReal) * N := by
      have hh_eq : (h n : ℝ) = δ * N := by
        have hNp' : (torusSites d (L n) : ℝ) ≠ 0 := hNp.ne'
        dsimp only [δ, N]; unfold holeDensity; field_simp [hNp']
      rw [hh_eq, Real.rpow_add hδp, Real.rpow_one]; ring
    have hμh : μ * (h n : ℝ) = fermiEnergyInf d * (δ ^ (1 + 2 / d.toReal) * N) := by
      dsimp only [μ]; rw [mul_assoc, hδ2h]
    have hμpow : μ ^ (1 + d.toReal / 2) * N =
        fermiEnergyInf d ^ (1 + d.toReal / 2) * (δ ^ (1 + 2 / d.toReal) * N) := by
      dsimp only [μ]
      rw [Real.mul_rpow hm_inf.le (Real.rpow_nonneg hδp.le _), ← Real.rpow_mul hδp.le]
      have hexp : 2 / d.toReal * (1 + d.toReal / 2) = 1 + 2 / d.toReal := by
        field_simp [hd_pos.ne']; ring
      rw [hexp]; ring
    have hmain : μ * (h n : ℝ) - (1 + ζ n) * fermiL1 d * μ ^ (1 + d.toReal / 2) * N -
        ζ n * δ ^ (2 / d.toReal) * (h n : ℝ) +
        (∑ ω, pw n ω * ∑ i,
          let Qi := windowBox d (L n) R' (side n i / R') (center n i)
          let Ωzi := liftTorusBox d (L n) (center n i) Qi
          excessX d (n₀ n) (s₀ n) μ Ωzi (χ n ω i) (Γ n ω i)) ≤
        (1 + ζ n) * stateExpect
          (projectionOp (Site d.toNat (L n)) * hoppingOp (torusGraph d.toNat (L n)) *
            projectionOp (Site d.toNat (L n)) + ((2 * d.toReal * (h n : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _))
          (ρ n) := ha_n.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hK_mul := mul_le_mul_of_nonneg_left hKu (show 0 ≤ 1 + ζ n by linarith [ha_n.1])
    have hweyl := weylK_eq_fermiEnergyInf d
    rw [hμh, mul_assoc (ζ n), hδ2h, show (1 + ζ n) * fermiL1 d * μ ^ (1 + d.toReal / 2) * N =
        (1 + ζ n) * fermiL1 d * (μ ^ (1 + d.toReal / 2) * N) by ring, hμpow] at hmain
    have hEX_le : (∑ ω, pw n ω * ∑ i,
          let Qi := windowBox d (L n) R' (side n i / R') (center n i)
          let Ωzi := liftTorusBox d (L n) (center n i) Qi
          excessX d (n₀ n) (s₀ n) μ Ωzi (χ n ω i) (Γ n ω i)) ≤
        (ζ n * K_c + (1 + ζ n) * min (ε' / 4) 1) * (δ ^ (1 + 2 / d.toReal) * N) := by
      have hdiff : (1 + ζ n) * (HubbardDoping.Weyl.weylK d.toNat + min (ε' / 4) 1) -
          (fermiEnergyInf d - (1 + ζ n) * fermiL1 d * fermiEnergyInf d ^ (1 + d.toReal / 2) - ζ n) =
          ζ n * (HubbardDoping.Weyl.weylK d.toNat + fermiL1 d * fermiEnergyInf d ^ (1 + d.toReal / 2) + 1) +
          (1 + ζ n) * min (ε' / 4) 1 := by linarith only [hweyl]
      have h1 : (ζ n * (HubbardDoping.Weyl.weylK d.toNat + fermiL1 d * fermiEnergyInf d ^ (1 + d.toReal / 2) + 1) +
          (1 + ζ n) * min (ε' / 4) 1) * (δ ^ (1 + 2 / d.toReal) * N) ≤
          (ζ n * K_c + (1 + ζ n) * min (ε' / 4) 1) * (δ ^ (1 + 2 / d.toReal) * N) := by
        refine mul_le_mul_of_nonneg_right ?_ hden.le
        have : HubbardDoping.Weyl.weylK d.toNat + fermiL1 d * fermiEnergyInf d ^ (1 + d.toReal / 2) + 1 ≤ K_c := by
          dsimp only [K_c]; linarith
        nlinarith [ha_n.1]
      have hdiffD : (1 + ζ n) * ((HubbardDoping.Weyl.weylK d.toNat + min (ε' / 4) 1) * (δ ^ (1 + 2 / d.toReal) * N)) -
          (fermiEnergyInf d * (δ ^ (1 + 2 / d.toReal) * N) -
            (1 + ζ n) * fermiL1 d * (fermiEnergyInf d ^ (1 + d.toReal / 2) * (δ ^ (1 + 2 / d.toReal) * N)) -
            ζ n * (δ ^ (1 + 2 / d.toReal) * N)) =
          (ζ n * (HubbardDoping.Weyl.weylK d.toNat + fermiL1 d * fermiEnergyInf d ^ (1 + d.toReal / 2) + 1) +
            (1 + ζ n) * min (ε' / 4) 1) * (δ ^ (1 + 2 / d.toReal) * N) := by
        have hmul := congrArg (· * (δ ^ (1 + 2 / d.toReal) * N)) hdiff
        linarith only [hmul, show (1 + ζ n) * ((HubbardDoping.Weyl.weylK d.toNat + min (ε' / 4) 1) *
            (δ ^ (1 + 2 / d.toReal) * N)) -
            (fermiEnergyInf d * (δ ^ (1 + 2 / d.toReal) * N) -
              (1 + ζ n) * fermiL1 d * (fermiEnergyInf d ^ (1 + d.toReal / 2) * (δ ^ (1 + 2 / d.toReal) * N)) -
              ζ n * (δ ^ (1 + 2 / d.toReal) * N)) =
            ((1 + ζ n) * (HubbardDoping.Weyl.weylK d.toNat + min (ε' / 4) 1) -
              (fermiEnergyInf d - (1 + ζ n) * fermiL1 d * fermiEnergyInf d ^ (1 + d.toReal / 2) - ζ n)) *
            (δ ^ (1 + 2 / d.toReal) * N) by ring]
      linarith only [hmain, hK_mul, hdiffD, h1]
    have hζ1 : ζ n ≤ 1 := hζn.le.trans (min_le_left _ _)
    have hζK : ζ n * K_c ≤ ε' / 4 := by
      have hle := hζn.le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at hle
      linarith only [hle]
    have hmin_le : (1 + ζ n) * min (ε' / 4) 1 ≤ ε' / 2 := by
      have h1 : (1 + ζ n) * min (ε' / 4) 1 ≤ 2 * (ε' / 4) :=
        mul_le_mul (by linarith) (min_le_left _ _) (by positivity) (by norm_num)
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hEX_nn hden.le), div_lt_iff₀ hden]
    have hlt : (ζ n * K_c + (1 + ζ n) * min (ε' / 4) 1) * (δ ^ (1 + 2 / d.toReal) * N) <
        ε' * (δ ^ (1 + 2 / d.toReal) * N) :=
      mul_lt_mul_of_pos_right (by linarith) hden
    linarith only [hEX_le, hlt]
  exact ⟨ζ, ηScale, n₀, s₀, nW, mL, center, side, ηCut, pw, χ, Γ, hζ_lim, hev_all, hEX_lim⟩

end HubbardFerro.Total
