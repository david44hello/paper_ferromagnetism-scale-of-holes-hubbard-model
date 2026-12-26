-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import HubbardFerro.Excess.LatticeJ
public import HubbardFerro.Total.Section3
public import HubbardFerro.Total.RetainedExcess
public import HubbardFerro.Holes.TraceNorm
public import HubbardFerro.Holes.CARAndDPP
public import HubbardFerro.Spins.Section43
public import HubbardFerro.Hubbard.Section44
public import HubbardFerro.Sec45.EveryDistance
public import HubbardCoexistence.Phys.LocalGauge
public import HubbardCoexistence.Phys.Bridge
public import HubbardCoexistence.Phys.PhaseMeasure
public import HubbardCoexistence.Phys.PhaseMeasure.Abstract
public import HubbardCoexistence.Phys.PhaseMeasure.Hopping
public import HubbardCoexistence.Phys.PhaseMeasure.Cells
public import HubbardCoexistence.Phys.PhaseMeasure.Window
public import HubbardCoexistence.Phys.PhaseCells
public import HubbardCoexistence.Phys.OpenPlaquette
public import HubbardCoexistence.Phys.DropletKinetic
public import HubbardPlane.Main.States
public import HubbardPlane.Limit.PairTerm
public import HubbardTexture.Main.States
public import HubbardDoping.Main.Bridge
public import HubbardDoping.Main.Infinite

/-!
# Section 4.1 Front Helpers (Torus Geometry, Gauge, and Coupled Measurement)
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Assembly

open Filter Topology MeasureTheory HubbardCoexistence HubbardDoping
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ENNReal

private lemma torusCoord_cast {L : ℕ} [NeZero L] (a : ZMod L) :
    ((torusCoord a : ℤ) : ZMod L) = a := by
  unfold torusCoord
  split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, sub_zero]

private lemma torusCoord_min {L : ℕ} [NeZero L] {a : ZMod L} {n : ℤ} (h : (n : ZMod L) = a) :
    |torusCoord a| ≤ |n| := by
  have hv := ZMod.val_lt a
  have habs : ((min a.val (L - a.val) : ℕ) : ℤ) = |torusCoord a| := by
    unfold torusCoord
    split_ifs with h2
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  rw [← habs]
  have h1 : ((a.val : ℤ) : ZMod L) = (n : ZMod L) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, h]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mp h1
  rcases le_or_gt 0 k with h0 | h0
  · have h3 : 0 ≤ (L : ℤ) * k := mul_nonneg (by omega) h0
    have h4 := le_abs_self n
    omega
  · have h3 : (L : ℤ) * k ≤ -(L : ℤ) := by nlinarith [Int.natCast_nonneg L]
    have h4 := neg_le_abs n
    omega

private lemma windowBox_card_eq_zero (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (x : Site d.toNat L) :
    (windowBox d L R ℓ x).card = (windowBox d L R ℓ 0).card := by
  refine Finset.card_nbij' (fun y => y - x) (fun y => y + x) (fun y hy => ?_) (fun y hy => ?_)
    (fun y _ => sub_add_cancel y x) (fun y _ => add_sub_cancel_right y x)
  · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩)
    have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2 j
    simpa [Pi.sub_apply] using h
  · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩)
    have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2 j
    simpa [Pi.add_apply] using h

private lemma windowBox_zero_card_pow (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) :
    (windowBox d L R ℓ 0).card =
      (Finset.univ.filter fun a : ZMod L => |(torusCoord a : ℝ)| ≤ ℓ * R / 2).card ^ d.toNat := by
  have hEq : windowBox d L R ℓ 0 =
      Fintype.piFinset (fun _ : Fin d.toNat =>
        Finset.univ.filter fun a : ZMod L => |(torusCoord a : ℝ)| ≤ ℓ * R / 2) := by
    ext y
    simp [windowBox, Fintype.mem_piFinset]
  rw [hEq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma ivl_card_bounds {L : ℕ} [NeZero L] {s : ℝ} (hs : 0 ≤ s) :
    ((Finset.univ.filter fun a : ZMod L => |(torusCoord a : ℝ)| ≤ s).card : ℝ) ≤ 2 * s + 1 ∧
    (2 * s + 1 ≤ (L : ℝ) → 2 * s - 1 ≤
      ((Finset.univ.filter fun a : ZMod L => |(torusCoord a : ℝ)| ≤ s).card : ℝ)) := by
  let I : Finset (ZMod L) := Finset.univ.filter fun a : ZMod L => |(torusCoord a : ℝ)| ≤ s
  have h0 : 0 ≤ ⌊s⌋ := Int.floor_nonneg.mpr hs
  constructor
  · have h1 : I.card ≤ (Finset.Icc (-⌊s⌋) ⌊s⌋).card := by
      refine Finset.card_le_card_of_injOn (fun a => torusCoord a) (fun a ha => ?_)
        (fun a _ b _ hab => ?_)
      · have h2 := abs_le.mp (Finset.mem_filter.mp ha).2
        refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr h2.2⟩)
        have h3 : -torusCoord a ≤ ⌊s⌋ := Int.le_floor.mpr (by push_cast; linarith [h2.1])
        show -⌊s⌋ ≤ torusCoord a
        omega
      · rw [← torusCoord_cast a, ← torusCoord_cast b]
        exact congrArg _ hab
    rw [Int.card_Icc] at h1
    have h2 : (I.card : ℤ) ≤ 2 * ⌊s⌋ + 1 := by omega
    have h3 : (I.card : ℝ) ≤ 2 * (⌊s⌋ : ℝ) + 1 := by exact_mod_cast h2
    linarith [Int.floor_le s]
  · intro hL
    have h1 : (Finset.Icc (-⌊s⌋) ⌊s⌋).card ≤ I.card := by
      refine Finset.card_le_card_of_injOn (fun k : ℤ => (k : ZMod L)) (fun k hk => ?_)
        (fun a ha b hb hab => ?_)
      · have hk' := Finset.mem_Icc.mp (Finset.mem_coe.mp hk)
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have hm : |(torusCoord (k : ZMod L) : ℝ)| ≤ |(k : ℝ)| := by
          exact_mod_cast torusCoord_min (a := (k : ZMod L)) (n := k) rfl
        have hkabs : |(k : ℝ)| ≤ (⌊s⌋ : ℝ) := by
          rw [abs_le]
          exact ⟨by exact_mod_cast hk'.1, by exact_mod_cast hk'.2⟩
        exact hm.trans (hkabs.trans (Int.floor_le s))
      · have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
        have hb' := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
        obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b L).mp hab
        have hLgt : 2 * ⌊s⌋ < (L : ℤ) := by
          have : (2 * ⌊s⌋ : ℝ) + 1 ≤ (L : ℝ) := by linarith [Int.floor_le s]
          have : (2 * ⌊s⌋ + 1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast this
          omega
        have hdiff : |b - a| < (L : ℤ) := by
          rw [abs_lt]
          omega
        have hm0 : m = 0 := by
          by_contra hne
          have h1 : (L : ℤ) ≤ |(L : ℤ) * m| := by
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg L)]
            have : 1 ≤ |m| := Int.one_le_abs hne
            nlinarith [Int.natCast_nonneg L]
          rw [← hm] at h1
          omega
        rw [hm0, mul_zero] at hm
        omega
    rw [Int.card_Icc] at h1
    have h2 : 2 * ⌊s⌋ + 1 ≤ (I.card : ℤ) := by omega
    have h3 : 2 * (⌊s⌋ : ℝ) + 1 ≤ (I.card : ℝ) := by exact_mod_cast h2
    linarith [Int.lt_floor_add_one s]

private lemma windowBox_card_bounds (d : Dim) (L : ℕ) [NeZero L] {R ℓ : ℝ}
    (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) (x : Site d.toNat L) :
    ((windowBox d L R ℓ x).card : ℝ) ≤ (ℓ * R + 1) ^ d.toNat ∧
    (ℓ * R + 1 ≤ (L : ℝ) → 1 ≤ ℓ * R →
      (ℓ * R - 1) ^ d.toNat ≤ ((windowBox d L R ℓ x).card : ℝ)) := by
  rw [windowBox_card_eq_zero, windowBox_zero_card_pow, Nat.cast_pow]
  have hs : 0 ≤ ℓ * R / 2 := by positivity
  obtain ⟨hup, hlo⟩ := ivl_card_bounds (L := L) hs
  have h2s : 2 * (ℓ * R / 2) = ℓ * R := by ring
  rw [h2s] at hup hlo
  refine ⟨pow_le_pow_left₀ (Nat.cast_nonneg _) hup _, fun hL h1 => ?_⟩
  exact pow_le_pow_left₀ (by linarith) (hlo hL) _

private lemma windowBox_mono {d : Dim} {L : ℕ} [NeZero L] {R₁ ℓ₁ R₂ ℓ₂ : ℝ}
    (h : ℓ₁ * R₁ ≤ ℓ₂ * R₂) (x : Site d.toNat L) :
    windowBox d L R₁ ℓ₁ x ⊆ windowBox d L R₂ ℓ₂ x := by
  intro y hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
  exact ((Finset.mem_filter.mp hy).2 j).trans (by linarith)

private lemma rpow_polaronR_pow_d' (d : Dim) {U : ℝ} (hU : 0 < U) :
    polaronR d U ^ d.toReal = (U / 4) ^ (d.toReal / (d.toReal + 2)) := by
  unfold polaronR exchangeJ
  have h1 : (4 / U) ^ (-(1 : ℝ) / (d.toReal + 2)) = (U / 4) ^ ((1 : ℝ) / (d.toReal + 2)) := by
    rw [show -(1 : ℝ) / (d.toReal + 2) = -((1 : ℝ) / (d.toReal + 2)) by ring,
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  rw [h1, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private lemma exchangeJ_mul_polaronR (d : Dim) {U : ℝ} (hU : 0 < U) :
    exchangeJ U * polaronR d U ^ (d.toReal + 2) = 1 := by
  unfold polaronR exchangeJ
  have hpos : (0 : ℝ) < 4 / U := by positivity
  rw [← Real.rpow_mul hpos.le]
  have hd : d.toReal + 2 ≠ 0 := by cases d <;> norm_num [Dim.toReal]
  have hexp : -(1 : ℝ) / (d.toReal + 2) * (d.toReal + 2) = -1 := by field_simp [hd]
  rw [hexp, Real.rpow_neg_one, mul_inv_cancel₀ hpos.ne']

private lemma exchangeDensity_pos' (d : Dim) : 0 < exchangeDensity d.toNat :=
  (HubbardCoexistence.Phys.exchange_density_tendsto d.toNat (by cases d <;> norm_num [Dim.toNat])).2

private lemma rhoStarConst_pos' (d : Dim) : 0 < rhoStarConst d := by
  have ha := exchangeDensity_pos' d
  unfold rhoStarConst fermiDensity kappaConst fermiL1 unitBallVol
  cases d <;> (norm_num [Dim.toNat, Dim.toReal] at ha ⊢; positivity)

private lemma polaronR_tendsto_of_delta_zero (d : Dim)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (U : ℕ → ℝ) (hU : ∀ n, 0 < U n)
    (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (hδ : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0))
    (hc_ge : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop, c₀ ≤ holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) :
    Tendsto (fun n => polaronR d (U n)) atTop atTop ∧ Tendsto U atTop atTop := by
  have hd_pos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  obtain ⟨c₀, hc₀, hge⟩ := hc_ge
  have hδpos : ∀ n, 0 < holeDensity d (L n) (h n) := fun n => by
    unfold holeDensity torusSites
    exact div_pos (Nat.cast_pos.mpr (hh n).1) (by exact_mod_cast pow_pos (NeZero.pos (L n)) d.toNat)
  have hRpow : Tendsto (fun n => polaronR d (U n) ^ d.toReal) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    let M' : ℝ := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hsmall : ∀ᶠ n in atTop, holeDensity d (L n) (h n) < c₀ / M' :=
      (tendsto_order.1 hδ).2 (c₀ / M') (div_pos hc₀ hM')
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hge.and hsmall)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn
    have h3 : M' ≤ polaronR d (U n) ^ d.toReal := by
      have h4 : c₀ / M' * M' ≤ holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal := by
        rwa [div_mul_cancel₀ _ hM'.ne']
      have hRnn : 0 ≤ polaronR d (U n) ^ d.toReal := by
        have := hU n; unfold polaronR exchangeJ; positivity
      have h5 : holeDensity d (L n) (h n) * M' ≤ c₀ / M' * M' :=
        mul_le_mul_of_nonneg_right h2.le hM'.le
      have h6 : holeDensity d (L n) (h n) * M' ≤ holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal :=
        h5.trans h4
      exact le_of_mul_le_mul_left h6 (hδpos n)
    exact (le_max_left M 1).trans h3
  have hR : Tendsto (fun n => polaronR d (U n)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    let M' : ℝ := max M 1
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hRpow (M' ^ d.toReal)
    refine ⟨N, fun n hn => ?_⟩
    have hRnn : 0 ≤ polaronR d (U n) := by have := hU n; unfold polaronR exchangeJ; positivity
    have h1 : M' ^ d.toReal ≤ polaronR d (U n) ^ d.toReal := hN n hn
    have h2 : M' ≤ polaronR d (U n) := by
      have := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / d.toReal)
      rwa [← Real.rpow_mul (by positivity), ← Real.rpow_mul hRnn,
        mul_one_div_cancel hd_pos.ne', Real.rpow_one, Real.rpow_one] at this
    exact (le_max_left M 1).trans h2
  have hUtop : Tendsto U atTop atTop := by
    have hUeq : ∀ n, U n = 4 * polaronR d (U n) ^ (d.toReal + 2) := fun n => by
      have hJ := exchangeJ_mul_polaronR d (hU n)
      unfold exchangeJ at hJ
      have hUne : U n ≠ 0 := (hU n).ne'
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq hUne] at hJ
      exact hJ.symm
    refine Filter.tendsto_atTop_atTop.mpr fun M => ?_
    let M' : ℝ := max (M / 4) 1
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hR M'
    refine ⟨N, fun n hn => ?_⟩
    rw [hUeq n]
    have h1 : (1 : ℝ) ≤ polaronR d (U n) := (le_max_right _ _).trans (hN n hn)
    have h2 : M' ≤ polaronR d (U n) ^ (d.toReal + 2) := by
      have h3 : polaronR d (U n) ^ (1 : ℝ) ≤ polaronR d (U n) ^ (d.toReal + 2) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      rw [Real.rpow_one] at h3
      exact (hN n hn).trans h3
    have h4 : M / 4 ≤ M' := le_max_left _ _
    linarith
  exact ⟨hR, hUtop⟩

private lemma liminf_avgBoxSpinNorm_change_scale (d : Dim) (c ℓ : ℝ) (hc : 0 < c) (hℓ : 0 < ℓ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (U : ℕ → ℝ) (hU : ∀ n, 0 < U n)
    (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hpos : ∀ n, (ρ n).IsPositive) (htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
    (hR : Tendsto (fun n => polaronR d (U n)) atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop)
    (hc_lim : Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop (𝓝 c))
    (h12 : ∀ ℓ₁ : ℝ, 0 < ℓ₁ →
      (1 : ℝ) ≤ Filter.liminf (fun n => avgBoxSpinNorm d (L n) (polaronR d (U n)) ℓ₁ (ρ n)) atTop) :
    (1 : ℝ) ≤ Filter.liminf (fun n =>
      avgBoxSpinNorm d (L n) ((holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)) (6 * ℓ) (ρ n)) atTop := by
  have hd_pos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  let R' : ℕ → ℝ := fun n => (holeDensity d (L n) (h n)) ^ (-(1 : ℝ) / d.toReal)
  have hδpos : ∀ n, 0 < holeDensity d (L n) (h n) := fun n => by
    unfold holeDensity torusSites
    exact div_pos (Nat.cast_pos.mpr (hh n).1) (by exact_mod_cast pow_pos (NeZero.pos (L n)) d.toNat)
  have hRpos : ∀ n, 0 < polaronR d (U n) := fun n => by
    unfold polaronR exchangeJ; have := hU n; positivity
  have hratio : Tendsto (fun n => R' n / polaronR d (U n)) atTop (𝓝 (c ^ (-(1 : ℝ) / d.toReal))) := by
    have hcont : Tendsto (fun n => (holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) ^ (-(1 : ℝ) / d.toReal))
        atTop (𝓝 (c ^ (-(1 : ℝ) / d.toReal))) :=
      hc_lim.rpow_const (Or.inl hc.ne')
    refine hcont.congr fun n => ?_
    rw [Real.mul_rpow (hδpos n).le (Real.rpow_nonneg (hRpos n).le _),
      ← Real.rpow_mul (hRpos n).le]
    have hexp : d.toReal * (-(1 : ℝ) / d.toReal) = -1 := by field_simp [hd_pos.ne']
    rw [hexp, Real.rpow_neg_one, ← div_eq_mul_inv]
  -- Show `1 - ε ≤ liminf` for every `ε > 0`, hence `1 ≤ liminf`.
  have hge : ∀ ε : ℝ, 0 < ε →
      1 - ε ≤ Filter.liminf (fun n => avgBoxSpinNorm d (L n) (R' n) (6 * ℓ) (ρ n)) atTop := by
    intro ε hε
    -- Choose `t > 1` close enough to `1` so that `8 * t^(2d) * (1 - t^{-d}) < ε / 2`
    have hcont_t : Tendsto (fun t : ℝ => (8 : ℝ) * t ^ (2 * d.toNat) * (1 - t ^ (-(d.toNat : ℤ))))
        (𝓝 (1 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (8 : ℝ) * t ^ (2 * d.toNat) * (1 - t ^ (-(d.toNat : ℤ))))
          (𝓝 (1 : ℝ)) (𝓝 ((8 : ℝ) * (1 : ℝ) ^ (2 * d.toNat) * (1 - (1 : ℝ) ^ (-(d.toNat : ℤ))))) := by
        refine ((tendsto_const_nhds.mul (tendsto_id.pow _)).mul
          (tendsto_const_nhds.sub (tendsto_id.zpow₀ _ (Or.inl one_ne_zero))))
      simpa using h1
    obtain ⟨δt, hδt_pos, hδt⟩ := Metric.tendsto_nhds_nhds.mp hcont_t (ε / 4) (by positivity)
    let t : ℝ := 1 + min (δt / 2) (1 / 2)
    have ht1 : 1 < t := by
      have : 0 < min (δt / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
      linarith
    have ht_dist : dist t 1 < δt := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : min (δt / 2) (1 / 2) ≤ δt / 2 := min_le_left _ _
      linarith
    have herr_t : (8 : ℝ) * t ^ (2 * d.toNat) * (1 - t ^ (-(d.toNat : ℤ))) < ε / 4 := by
      have h0 := hδt ht_dist
      rw [Real.dist_eq, sub_zero] at h0
      exact (le_abs_self _).trans_lt h0
    let ℓ₁ : ℝ := t * (6 * ℓ * c ^ (-(1 : ℝ) / d.toReal))
    have hℓ₁_pos : 0 < ℓ₁ := by
      have : 0 < c ^ (-(1 : ℝ) / d.toReal) := Real.rpow_pos_of_pos hc _
      positivity
    have hlim1 : (1 : ℝ) ≤ Filter.liminf (fun n => avgBoxSpinNorm d (L n) (polaronR d (U n)) ℓ₁ (ρ n)) atTop :=
      h12 ℓ₁ hℓ₁_pos
    -- Extract eventual lower bound `1 - ε/4 < avgBoxSpinNorm ... ℓ₁`
    have hev_big : ∀ᶠ n in atTop, 1 - ε / 4 < avgBoxSpinNorm d (L n) (polaronR d (U n)) ℓ₁ (ρ n) := by
      rw [Filter.liminf_eq] at hlim1
      have hne : {a : ℝ | ∀ᶠ n in atTop, a ≤ avgBoxSpinNorm d (L n) (polaronR d (U n)) ℓ₁ (ρ n)}.Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro he
        rw [he, Real.sSup_empty] at hlim1
        linarith
      obtain ⟨a, ha, hlt⟩ := exists_lt_of_lt_csSup hne (show 1 - ε / 4 < _ by linarith)
      exact ha.mono fun n hn => lt_of_lt_of_le hlt hn
    -- Compare `W_small ⊆ W_big`
    have hratio_up : ∀ᶠ n in atTop, 6 * ℓ * R' n ≤ ℓ₁ * polaronR d (U n) := by
      have h1 : Tendsto (fun n => 6 * ℓ * (R' n / polaronR d (U n))) atTop (𝓝 (6 * ℓ * c ^ (-(1 : ℝ) / d.toReal))) :=
        tendsto_const_nhds.mul hratio
      have hlt : 6 * ℓ * c ^ (-(1 : ℝ) / d.toReal) < ℓ₁ := by
        dsimp only [ℓ₁]
        have : 0 < 6 * ℓ * c ^ (-(1 : ℝ) / d.toReal) := by
          have := Real.rpow_pos_of_pos hc (-(1 : ℝ) / d.toReal); positivity
        nlinarith
      exact ((tendsto_order.1 h1).2 ℓ₁ hlt).mono fun n hn => by
        have hRp := hRpos n
        have := mul_le_mul_of_nonneg_right hn.le hRp.le
        rwa [mul_assoc, div_mul_cancel₀ _ hRp.ne'] at this
    -- Ratio of box cardinalities tends to `t ^ d`
    have hcard_ratio : Tendsto (fun n =>
        ((windowBox d (L n) (polaronR d (U n)) ℓ₁ 0).card : ℝ) /
          ((windowBox d (L n) (R' n) (6 * ℓ) 0).card : ℝ)) atTop (𝓝 (t ^ d.toNat)) := by
      have hR'_top : Tendsto R' atTop atTop := by
        have h1 : Tendsto (fun n => (R' n / polaronR d (U n)) * polaronR d (U n)) atTop atTop :=
          hratio.pos_mul_atTop (Real.rpow_pos_of_pos hc _) hR
        exact h1.congr fun n => div_mul_cancel₀ _ (hRpos n).ne'
      have hLR'_top : Tendsto (fun n => (L n : ℝ) / R' n) atTop atTop := by
        have h1 : Tendsto (fun n => ((L n : ℝ) / polaronR d (U n)) * (R' n / polaronR d (U n))⁻¹) atTop atTop :=
          Filter.Tendsto.atTop_mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos hc _)) hLR
            (hratio.inv₀ (Real.rpow_pos_of_pos hc _).ne')
        exact h1.congr fun n => by
          have hRp := (hRpos n).ne'
          have hR'p := (Real.rpow_pos_of_pos (hδpos n) (-(1 : ℝ) / d.toReal)).ne'
          field_simp [hRp, hR'p]
      have hbox_lim : ∀ (S : ℕ → ℝ) (m : ℝ), 0 < m → Tendsto S atTop atTop →
          Tendsto (fun n => (L n : ℝ) / S n) atTop atTop →
          Tendsto (fun n => ((windowBox d (L n) (S n) m 0).card : ℝ) / (m * S n) ^ d.toNat) atTop (𝓝 1) := by
        intro S m hm hS hLS
        have hinv : Tendsto (fun n => (m * S n)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_const_nhds.pos_mul_atTop hm hS)
        have hlo_t : Tendsto (fun n => (1 - (m * S n)⁻¹) ^ d.toNat) atTop (𝓝 1) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow d.toNat
        have hhi_t : Tendsto (fun n => (1 + (m * S n)⁻¹) ^ d.toNat) atTop (𝓝 1) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow d.toNat
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
        · filter_upwards [hS.eventually (eventually_ge_atTop (1 / m)),
            hLS.eventually (eventually_ge_atTop (m + 1)),
            hS.eventually (eventually_ge_atTop (1 : ℝ))] with n h1 h2 h3
          have hSpos : 0 < S n := lt_of_lt_of_le one_pos h3
          have hmS1 : 1 ≤ m * S n := by rwa [div_le_iff₀ hm, mul_comm] at h1
          have hLge : m * S n + 1 ≤ (L n : ℝ) := by
            have := (le_div_iff₀ hSpos).mp h2
            nlinarith
          have hbd := (windowBox_card_bounds d (L n) hSpos.le hm.le 0).2 hLge hmS1
          rw [le_div_iff₀ (by positivity), ← mul_pow]
          convert hbd using 1
          congr 1
          field_simp [(show m * S n ≠ 0 by positivity)]
        · filter_upwards [hS.eventually (eventually_ge_atTop (1 : ℝ))] with n h3
          have hSpos : 0 < S n := lt_of_lt_of_le one_pos h3
          have hbd := (windowBox_card_bounds d (L n) hSpos.le hm.le 0).1
          rw [div_le_iff₀ (by positivity), ← mul_pow]
          convert hbd using 1
          congr 1
          field_simp [(show m * S n ≠ 0 by positivity)]
      have h1 := hbox_lim (fun n => polaronR d (U n)) ℓ₁ hℓ₁_pos hR hLR
      have h2 := hbox_lim R' (6 * ℓ) (by positivity) hR'_top hLR'_top
      have h3 : Tendsto (fun n => (ℓ₁ * polaronR d (U n)) ^ d.toNat / (6 * ℓ * R' n) ^ d.toNat)
          atTop (𝓝 (t ^ d.toNat)) := by
        have h4 : Tendsto (fun n => (ℓ₁ / (6 * ℓ)) * (R' n / polaronR d (U n))⁻¹) atTop (𝓝 t) := by
          have h5 := (tendsto_const_nhds (x := ℓ₁ / (6 * ℓ))).mul
            (hratio.inv₀ (Real.rpow_pos_of_pos hc _).ne')
          have hval : (ℓ₁ / (6 * ℓ)) * (c ^ (-(1 : ℝ) / d.toReal))⁻¹ = t := by
            dsimp only [ℓ₁]
            have hcp := (Real.rpow_pos_of_pos hc (-(1 : ℝ) / d.toReal)).ne'
            field_simp [hℓ.ne', hcp]
          rwa [hval] at h5
        refine (h4.pow d.toNat).congr' ?_
        filter_upwards with n
        rw [← div_pow]
        congr 1
        have hRp := (hRpos n).ne'
        have hR'p := (Real.rpow_pos_of_pos (hδpos n) (-(1 : ℝ) / d.toReal)).ne'
        field_simp [hRp, hR'p, hℓ.ne']
      have hprod := (h1.div h2 one_ne_zero).mul h3
      rw [div_one, one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [hR'_top.eventually (eventually_ge_atTop (1 / (6 * ℓ))),
        hLR'_top.eventually (eventually_ge_atTop (6 * ℓ + 1)),
        hR'_top.eventually (eventually_ge_atTop (1 : ℝ))] with n h1' h2' h3'
      have hR'pos : 0 < R' n := lt_of_lt_of_le one_pos h3'
      have hcard_pos : 0 < ((windowBox d (L n) (R' n) (6 * ℓ) 0).card : ℝ) := by
        have h0mem : (0 : Site d.toNat (L n)) ∈ windowBox d (L n) (R' n) (6 * ℓ) 0 := by
          simp only [windowBox, Finset.mem_filter, Finset.mem_univ, true_and, sub_self]
          intro j; simp [torusCoord]; positivity
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0mem⟩)
      have ha : (ℓ₁ * polaronR d (U n)) ^ d.toNat ≠ 0 := by
        have := hRpos n; positivity
      have hb : (6 * ℓ * R' n) ^ d.toNat ≠ 0 := by positivity
      simp only [Pi.div_apply]
      field_simp [ha, hb, hcard_pos.ne']
    -- Now bound `avgBoxSpinNorm(small)` from below eventually by `1 - ε`!
    have herr_lim : Tendsto (fun n =>
        let r := ((windowBox d (L n) (polaronR d (U n)) ℓ₁ 0).card : ℝ) /
          ((windowBox d (L n) (R' n) (6 * ℓ) 0).card : ℝ)
        (8 : ℝ) * r ^ 2 * (1 - r⁻¹)) atTop (𝓝 ((8 : ℝ) * t ^ (2 * d.toNat) * (1 - t ^ (-(d.toNat : ℤ))))) := by
      have htpow : (t ^ d.toNat) ≠ 0 := by positivity
      have h1 := (((tendsto_const_nhds (x := (8 : ℝ))).mul (hcard_ratio.pow 2)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hcard_ratio.inv₀ htpow)))
      convert h1 using 2
      rw [← pow_mul, mul_comm d.toNat 2, zpow_neg, zpow_natCast]
    have hev_err : ∀ᶠ n in atTop,
        let r := ((windowBox d (L n) (polaronR d (U n)) ℓ₁ 0).card : ℝ) /
          ((windowBox d (L n) (R' n) (6 * ℓ) 0).card : ℝ)
        (8 : ℝ) * r ^ 2 * (1 - r⁻¹) < ε / 2 :=
      (tendsto_order.1 herr_lim).2 (ε / 2) (by linarith)
    have hev_box : ∀ᶠ n in atTop, 1 - ε ≤ avgBoxSpinNorm d (L n) (R' n) (6 * ℓ) (ρ n) := by
      filter_upwards [hev_big, hratio_up, hev_err] with n hbig hle herr
      let Wbig (x : Site d.toNat (L n)) := windowBox d (L n) (polaronR d (U n)) ℓ₁ x
      let Wsm (x : Site d.toNat (L n)) := windowBox d (L n) (R' n) (6 * ℓ) x
      have hsub : ∀ x, Wsm x ⊆ Wbig x := fun x => windowBox_mono hle x
      have hcard_sm_pos : 0 < ((Wsm 0).card : ℝ) := by
        have h0mem : (0 : Site d.toNat (L n)) ∈ Wsm 0 := by
          simp only [Wsm, windowBox, Finset.mem_filter, Finset.mem_univ, true_and, sub_self]
          intro j; simp [torusCoord]
          have : 0 < R' n := Real.rpow_pos_of_pos (hδpos n) _
          positivity
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0mem⟩)
      have hcard_big_ge : ((Wsm 0).card : ℝ) ≤ ((Wbig 0).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (hsub 0)
      have hcard_big_pos : 0 < ((Wbig 0).card : ℝ) := lt_of_lt_of_le hcard_sm_pos hcard_big_ge
      let r : ℝ := ((Wbig 0).card : ℝ) / ((Wsm 0).card : ℝ)
      have hr1 : 1 ≤ r := (one_le_div hcard_sm_pos).mpr hcard_big_ge
      have hpt : ∀ x : Site d.toNat (L n),
          stateExpect (boxSpinSq (Wbig x)) (ρ n) / ((1 / 2 : ℝ) * ((Wbig x).card : ℝ)) ^ 2 -
            (8 : ℝ) * r ^ 2 * (1 - r⁻¹) ≤
          stateExpect (boxSpinSq (Wsm x)) (ρ n) / ((1 / 2 : ℝ) * ((Wsm x).card : ℝ)) ^ 2 := by
        intro x
        have hcb : ((Wbig x).card : ℝ) = ((Wbig 0).card : ℝ) := by
          exact_mod_cast windowBox_card_eq_zero d (L n) (polaronR d (U n)) ℓ₁ x
        have hcs : ((Wsm x).card : ℝ) = ((Wsm 0).card : ℝ) := by
          exact_mod_cast windowBox_card_eq_zero d (L n) (R' n) (6 * ℓ) x
        have hdiff := Spins.boxSpinSq_sub_subset_le (Wbig x) (Wsm x) (hsub x) (ρ n) (hpos n) (htr n)
        have hdiff_le := (abs_le.mp hdiff).2
        have hcard_sdiff : (((Wbig x \ Wsm x).card : ℝ)) = ((Wbig 0).card : ℝ) - ((Wsm 0).card : ℝ) := by
          have hnat := Finset.card_sdiff_of_subset (hsub x)
          have hcast : ((Wbig x \ Wsm x).card : ℝ) = ((Wbig x).card : ℝ) - ((Wsm x).card : ℝ) := by
            rw [hnat, Nat.cast_sub (Finset.card_le_card (hsub x))]
          rw [hcast, hcb, hcs]
        rw [hcb, hcard_sdiff] at hdiff_le
        rw [hcb, hcs]
        have hsm2_pos : 0 < ((1 / 2 : ℝ) * ((Wsm 0).card : ℝ)) ^ 2 := by positivity
        have hbig2_pos : 0 < ((1 / 2 : ℝ) * ((Wbig 0).card : ℝ)) ^ 2 := by positivity
        have hspin_nn : 0 ≤ stateExpect (boxSpinSq (Wbig x)) (ρ n) := by
          -- `boxSpinSq` is a sum of squares of symmetric operators, hence ≥ 0
          unfold boxSpinSq stateExpect
          have h1 : (LinearMap.trace ℂ _ ((∑ a : Fin 3, boxSpinComp (Wbig x) a * boxSpinComp (Wbig x) a) * ρ n)).re =
              ∑ a : Fin 3, (LinearMap.trace ℂ _ ((boxSpinComp (Wbig x) a * boxSpinComp (Wbig x) a) * ρ n)).re := by
            rw [Finset.sum_mul, map_sum, Complex.re_sum]
          rw [h1]
          refine Finset.sum_nonneg fun a _ => ?_
          -- Wait: use `ρ = ∑ ev_i |b_i⟩⟨b_i|` via `hpos n`
          let b := (hpos n).isSymmetric.eigenvectorBasis rfl
          let ev := (hpos n).isSymmetric.eigenvalues rfl
          rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
          refine Finset.sum_nonneg fun i _ => ?_
          rw [Module.End.mul_apply, (hpos n).isSymmetric.apply_eigenvectorBasis rfl i, map_smul,
            inner_smul_right]
          simp only [RCLike.ofReal_eq_complex_ofReal, Complex.re_ofReal_mul]
          refine mul_nonneg ((hpos n).nonneg_eigenvalues rfl i) ?_
          have hsym_comp : (boxSpinComp (Wbig x) a).IsSymmetric := by
            intro u v
            unfold boxSpinComp
            simp only [LinearMap.sum_apply, inner_sum, sum_inner]
            refine Finset.sum_congr rfl fun y _ => ?_
            unfold spinOp
            simp only [LinearMap.sum_apply, LinearMap.smul_apply,
              inner_sum, sum_inner, inner_smul_left, inner_smul_right]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
            have hpauli : starRingEnd ℂ (pauli a τ σ / 2) = pauli a σ τ / 2 := by
              fin_cases a <;> fin_cases σ <;> fin_cases τ <;> simp [pauli, map_ofNat]
            rw [hpauli]
            congr 1
            show ⟪create (y, τ) (annihilate (y, σ) u), v⟫_ℂ = ⟪u, create (y, σ) (annihilate (y, τ) v)⟫_ℂ
            unfold create
            rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
          rw [Module.End.mul_apply, ← hsym_comp (b i) (boxSpinComp (Wbig x) a (b i))]
          have hsq : (⟪boxSpinComp (Wbig x) a (b i), boxSpinComp (Wbig x) a (b i)⟫_ℂ).re =
              ‖boxSpinComp (Wbig x) a (b i)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
          rw [hsq]
          positivity
        have hstep1 : stateExpect (boxSpinSq (Wbig x)) (ρ n) / ((1 / 2 : ℝ) * ((Wbig 0).card : ℝ)) ^ 2 ≤
            stateExpect (boxSpinSq (Wbig x)) (ρ n) / ((1 / 2 : ℝ) * ((Wsm 0).card : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left hspin_nn hsm2_pos (by nlinarith)
        have hstep2 : (2 * ((Wbig 0).card : ℝ) * (((Wbig 0).card : ℝ) - ((Wsm 0).card : ℝ))) /
            ((1 / 2 : ℝ) * ((Wsm 0).card : ℝ)) ^ 2 = (8 : ℝ) * r ^ 2 * (1 - r⁻¹) := by
          dsimp only [r]
          field_simp [hcard_sm_pos.ne', hcard_big_pos.ne']
          ring
        have hstep3 : (stateExpect (boxSpinSq (Wbig x)) (ρ n) - stateExpect (boxSpinSq (Wsm x)) (ρ n)) /
            ((1 / 2 : ℝ) * ((Wsm 0).card : ℝ)) ^ 2 ≤ (8 : ℝ) * r ^ 2 * (1 - r⁻¹) := by
          rw [← hstep2]
          exact div_le_div_of_nonneg_right hdiff_le hsm2_pos.le
        rw [sub_div] at hstep3
        linarith
      -- Average `hpt` over `x : Site d.toNat (L n)`
      unfold avgBoxSpinNorm
      have hNpos : (0 : ℝ) < (torusSites d (L n) : ℝ) := by
        unfold torusSites; exact_mod_cast pow_pos (NeZero.pos (L n)) d.toNat
      have hcard_univ : (Fintype.card (Site d.toNat (L n)) : ℝ) = (torusSites d (L n) : ℝ) := by
        unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have havg := Finset.sum_le_sum fun (x : Site d.toNat (L n)) (_ : x ∈ Finset.univ) => hpt x
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_univ] at havg
      have havg' := mul_le_mul_of_nonneg_left havg (inv_nonneg.mpr hNpos.le)
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul] at havg'
      dsimp only [Wbig, Wsm] at havg'
      dsimp only [avgBoxSpinNorm] at hbig
      linarith
    -- From `∀ᶠ n, 1 - ε ≤ u n`, deduce `1 - ε ≤ liminf u`
    have hbdd_bot : Filter.IsCoboundedUnder (· ≥ ·) atTop
        (fun n => avgBoxSpinNorm d (L n) (R' n) (6 * ℓ) (ρ n)) := by
      refine Filter.isCoboundedUnder_ge_of_le atTop (x := 3) fun n => ?_
      unfold avgBoxSpinNorm
      have hNpos : (0 : ℝ) < (torusSites d (L n) : ℝ) := by
        unfold torusSites; exact_mod_cast pow_pos (NeZero.pos (L n)) d.toNat
      have hcard_univ : (Fintype.card (Site d.toNat (L n)) : ℝ) = (torusSites d (L n) : ℝ) := by
        unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have hle3 : ∀ x : Site d.toNat (L n),
          stateExpect (boxSpinSq (windowBox d (L n) (R' n) (6 * ℓ) x)) (ρ n) /
            ((1 / 2 : ℝ) * ((windowBox d (L n) (R' n) (6 * ℓ) x).card : ℝ)) ^ 2 ≤ 3 := by
        intro x
        have hup := (Spins.boxSpinSq_le_upper (windowBox d (L n) (R' n) (6 * ℓ) x) (ρ n) (hpos n) (htr n)).1
        have h0mem : x ∈ windowBox d (L n) (R' n) (6 * ℓ) x := by
          simp only [windowBox, Finset.mem_filter, Finset.mem_univ, true_and, sub_self]
          intro j; simp [torusCoord]
          have : 0 < R' n := Real.rpow_pos_of_pos (hδpos n) _
          positivity
        have hge1 : (1 : ℝ) ≤ ((windowBox d (L n) (R' n) (6 * ℓ) x).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨x, h0mem⟩
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hsum : ∑ x : Site d.toNat (L n),
          stateExpect (boxSpinSq (windowBox d (L n) (R' n) (6 * ℓ) x)) (ρ n) /
            ((1 / 2 : ℝ) * ((windowBox d (L n) (R' n) (6 * ℓ) x).card : ℝ)) ^ 2 ≤
          (torusSites d (L n) : ℝ) * 3 := by
        calc _ ≤ ∑ _x : Site d.toNat (L n), (3 : ℝ) := Finset.sum_le_sum fun x _ => hle3 x
          _ = (torusSites d (L n) : ℝ) * 3 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_univ]
      calc (torusSites d (L n) : ℝ)⁻¹ * ∑ x : Site d.toNat (L n), _
          ≤ (torusSites d (L n) : ℝ)⁻¹ * ((torusSites d (L n) : ℝ) * 3) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
        _ = 3 := by rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    exact Filter.le_liminf_of_le hbdd_bot hev_box
  -- Wait: let's fix `b := 3` above directly!
  by_contra hlt
  push_neg at hlt
  have h1 := hge ((1 - Filter.liminf (fun n => avgBoxSpinNorm d (L n) (R' n) (6 * ℓ) (ρ n)) atTop) / 2)
    (by linarith)
  linarith

private lemma liminf_shift_eq (u : ℕ → ℝ) (N₀ : ℕ) :
    Filter.liminf (fun n => u (n + N₀)) atTop = Filter.liminf u atTop := by
  simp only [Filter.liminf_eq]
  congr 1
  ext a
  simp only [Set.mem_setOf_eq, Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N + N₀, fun n hn => ?_⟩
    have := hN (n - N₀) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn => hN (n + N₀) (by omega)⟩

private lemma liminf_congr_sub_tendsto_zero {u v : ℕ → ℝ}
    (hdiff : Tendsto (fun n => |u n - v n|) atTop (𝓝 0))
    (hu_bd : ∃ C : ℝ, ∀ n, |u n| ≤ C) (hv_bd : ∃ C : ℝ, ∀ n, |v n| ≤ C) :
    Filter.liminf u atTop = Filter.liminf v atTop := by
  obtain ⟨Cu, hCu⟩ := hu_bd
  obtain ⟨Cv, hCv⟩ := hv_bd
  have hle : ∀ (a b : ℕ → ℝ), (∃ C, ∀ n, |a n| ≤ C) → (∃ C, ∀ n, |b n| ≤ C) →
      Tendsto (fun n => |a n - b n|) atTop (𝓝 0) →
      Filter.liminf a atTop ≤ Filter.liminf b atTop := by
    intro a b ⟨Ca, hCa⟩ ⟨Cb, hCb⟩ hd
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (Filter.liminf a atTop - Filter.liminf b atTop) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hev_a : ∀ᶠ n in atTop, Filter.liminf a atTop - ε < a n := by
      rw [Filter.liminf_eq]
      have hne : {r : ℝ | ∀ᶠ n in atTop, r ≤ a n}.Nonempty :=
        ⟨-Ca, Filter.Eventually.of_forall fun n => (abs_le.mp (hCa n)).1⟩
      obtain ⟨r, hr, hlt'⟩ := exists_lt_of_lt_csSup hne (show Filter.liminf a atTop - ε < Filter.liminf a atTop by linarith)
      exact hr.mono fun n hn => lt_of_lt_of_le hlt' hn
    have hev_d : ∀ᶠ n in atTop, |a n - b n| < ε := (tendsto_order.1 hd).2 ε hε
    have hev_b : ∀ᶠ n in atTop, Filter.liminf a atTop - 2 * ε ≤ b n := by
      filter_upwards [hev_a, hev_d] with n ha' hd'
      have := (abs_le.mp hd'.le).2
      linarith
    have hcob : Filter.IsCoboundedUnder (· ≥ ·) atTop b :=
      Filter.isCoboundedUnder_ge_of_le atTop (x := Cb) fun n => (abs_le.mp (hCb n)).2
    have hge := Filter.le_liminf_of_le hcob hev_b
    dsimp only [ε] at hge
    linarith
  exact le_antisymm (hle u v ⟨Cu, hCu⟩ ⟨Cv, hCv⟩ hdiff)
    (hle v u ⟨Cv, hCv⟩ ⟨Cu, hCu⟩ (hdiff.congr fun n => abs_sub_comm (u n) (v n)))

private lemma avgBoxSpinNorm_abs_le_three (d : Dim) (L : ℕ) [NeZero L] {R ℓ : ℝ}
    (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1) :
    |avgBoxSpinNorm d L R ℓ ρ| ≤ 3 := by
  have hNpos : (0 : ℝ) < (torusSites d L : ℝ) := by
    unfold torusSites; exact_mod_cast pow_pos (NeZero.pos L) d.toNat
  have hcard_univ : (Fintype.card (Site d.toNat L) : ℝ) = (torusSites d L : ℝ) := by
    unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hterm : ∀ x : Site d.toNat L,
      0 ≤ stateExpect (boxSpinSq (windowBox d L R ℓ x)) ρ /
        ((1 / 2 : ℝ) * ((windowBox d L R ℓ x).card : ℝ)) ^ 2 ∧
      stateExpect (boxSpinSq (windowBox d L R ℓ x)) ρ /
        ((1 / 2 : ℝ) * ((windowBox d L R ℓ x).card : ℝ)) ^ 2 ≤ 3 := by
    intro x
    have h0mem : x ∈ windowBox d L R ℓ x := by
      simp only [windowBox, Finset.mem_filter, Finset.mem_univ, true_and, sub_self]
      intro j; simp [torusCoord]; positivity
    have hge1 : (1 : ℝ) ≤ ((windowBox d L R ℓ x).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨x, h0mem⟩
    have hnn : 0 ≤ stateExpect (boxSpinSq (windowBox d L R ℓ x)) ρ := by
      unfold boxSpinSq stateExpect
      rw [Finset.sum_mul, map_sum, Complex.re_sum]
      refine Finset.sum_nonneg fun a _ => ?_
      let b := hpos.isSymmetric.eigenvectorBasis rfl
      rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Module.End.mul_apply, hpos.isSymmetric.apply_eigenvectorBasis rfl i, map_smul, inner_smul_right]
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.re_ofReal_mul]
      refine mul_nonneg (hpos.nonneg_eigenvalues rfl i) ?_
      have hsym : (boxSpinComp (windowBox d L R ℓ x) a).IsSymmetric := by
        intro u v
        unfold boxSpinComp
        simp only [LinearMap.sum_apply, inner_sum, sum_inner]
        refine Finset.sum_congr rfl fun y _ => ?_
        unfold spinOp
        simp only [LinearMap.sum_apply, LinearMap.smul_apply,
          inner_sum, sum_inner, inner_smul_left, inner_smul_right]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
        have hpauli : starRingEnd ℂ (pauli a τ σ / 2) = pauli a σ τ / 2 := by
          fin_cases a <;> fin_cases σ <;> fin_cases τ <;> simp [pauli, map_ofNat]
        rw [hpauli]
        congr 1
        show ⟪create (y, τ) (annihilate (y, σ) u), v⟫_ℂ = ⟪u, create (y, σ) (annihilate (y, τ) v)⟫_ℂ
        unfold create
        rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
      rw [Module.End.mul_apply, ← hsym (b i) (boxSpinComp (windowBox d L R ℓ x) a (b i))]
      have hsq : (⟪boxSpinComp (windowBox d L R ℓ x) a (b i), boxSpinComp (windowBox d L R ℓ x) a (b i)⟫_ℂ).re =
          ‖boxSpinComp (windowBox d L R ℓ x) a (b i)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [hsq]
      positivity
    have hup := (Spins.boxSpinSq_le_upper (windowBox d L R ℓ x) ρ hpos htr).1
    refine ⟨div_nonneg hnn (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  unfold avgBoxSpinNorm
  rw [abs_le]
  constructor
  · have hnn : 0 ≤ (torusSites d L : ℝ)⁻¹ * ∑ x : Site d.toNat L,
        stateExpect (boxSpinSq (windowBox d L R ℓ x)) ρ /
          ((1 / 2 : ℝ) * ((windowBox d L R ℓ x).card : ℝ)) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun x _ => (hterm x).1)
    linarith
  · have hsum : ∑ x : Site d.toNat L,
        stateExpect (boxSpinSq (windowBox d L R ℓ x)) ρ /
          ((1 / 2 : ℝ) * ((windowBox d L R ℓ x).card : ℝ)) ^ 2 ≤ (torusSites d L : ℝ) * 3 := by
      calc _ ≤ ∑ _x : Site d.toNat L, (3 : ℝ) := Finset.sum_le_sum fun x _ => (hterm x).2
        _ = (torusSites d L : ℝ) * 3 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_univ]
    calc (torusSites d L : ℝ)⁻¹ * ∑ x : Site d.toNat L, _
        ≤ (torusSites d L : ℝ)⁻¹ * ((torusSites d L : ℝ) * 3) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
      _ = 3 := by rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]

/-- Transferring all three conclusions of Theorem 1.2 across a sequence of states whose
observables differ by `err n → 0` (shifted by `N₀`). -/
private lemma transfer_theorem_1_2_conclusions (d : Dim) (ℓ p : ℝ) (N₀ : ℕ)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hpos : ∀ n, (ρ n).IsPositive) (htr : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
    (ρ' : ∀ n, Module.End ℂ (Fock (Site d.toNat (L (n + N₀)) × Fin 2)))
    (hpos' : ∀ n, (ρ' n).IsPositive) (htr' : ∀ n, LinearMap.trace ℂ _ (ρ' n) = 1)
    (err : ℕ → ℝ) (herr : Tendsto err atTop (𝓝 0))
    (hℓ : 0 < ℓ)
    (hclose : ∀ n,
      |avgBoxSpinNorm d (L (n + N₀)) (R (n + N₀)) ℓ (ρ (n + N₀)) -
        avgBoxSpinNorm d (L (n + N₀)) (R (n + N₀)) ℓ (ρ' n)| ≤ err n ∧
      |avgEventASpinNorm d (L (n + N₀)) (R (n + N₀)) ℓ (ρ (n + N₀)) -
        avgEventASpinNorm d (L (n + N₀)) (R (n + N₀)) ℓ (ρ' n)| ≤ err n ∧
      |avgEventAProb d (L (n + N₀)) (R (n + N₀)) ℓ (ρ (n + N₀)) -
        avgEventAProb d (L (n + N₀)) (R (n + N₀)) ℓ (ρ' n)| ≤ err n ∧
      ∀ (F : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ),
        |∫ ξ, F ξ ∂(holeProcessLaw d (L (n + N₀)) (R (n + N₀)) ℓ (hRpos (n + N₀))
            (ρ (n + N₀)) (hpos (n + N₀)) (htr (n + N₀)) : Measure _) -
          ∫ ξ, F ξ ∂(holeProcessLaw d (L (n + N₀)) (R (n + N₀)) ℓ (hRpos (n + N₀))
            (ρ' n) (hpos' n) (htr' n) : Measure _)| ≤ ‖F‖ * err n)
    (ν : ProbabilityMeasure (PointConfig d.toNat ℓ))
    (h1 : Tendsto (fun n => holeProcessLaw d (L (n + N₀)) (R (n + N₀)) ℓ (hRpos (n + N₀))
      (ρ' n) (hpos' n) (htr' n)) atTop (𝓝 ν))
    (h2 : p ≤ Filter.liminf (fun n => avgBoxSpinNorm d (L (n + N₀)) (R (n + N₀)) ℓ (ρ' n)) atTop)
    (h3 : Tendsto (fun n => avgEventASpinNorm d (L (n + N₀)) (R (n + N₀)) ℓ (ρ' n) -
      avgEventAProb d (L (n + N₀)) (R (n + N₀)) ℓ (ρ' n)) atTop (𝓝 0)) :
    Tendsto (fun n => holeProcessLaw d (L n) (R n) ℓ (hRpos n) (ρ n) (hpos n) (htr n)) atTop (𝓝 ν) ∧
    p ≤ Filter.liminf (fun n => avgBoxSpinNorm d (L n) (R n) ℓ (ρ n)) atTop ∧
    Tendsto (fun n => avgEventASpinNorm d (L n) (R n) ℓ (ρ n) -
      avgEventAProb d (L n) (R n) ℓ (ρ n)) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Weak convergence via `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h1 ⊢
    intro F
    rw [← Filter.tendsto_add_atTop_iff_nat N₀]
    have hF1 := h1 F
    have hdiff : Tendsto (fun n =>
        (∫ ξ, F ξ ∂(holeProcessLaw d (L (n + N₀)) (R (n + N₀)) ℓ (hRpos (n + N₀))
          (ρ (n + N₀)) (hpos (n + N₀)) (htr (n + N₀)) : Measure _)) -
        (∫ ξ, F ξ ∂(holeProcessLaw d (L (n + N₀)) (R (n + N₀)) ℓ (hRpos (n + N₀))
          (ρ' n) (hpos' n) (htr' n) : Measure _))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => ‖F‖ * err n) (fun n => ?_) (by simpa using herr.const_mul ‖F‖)
      simpa [Real.norm_eq_abs] using (hclose n).2.2.2 F
    simpa using hF1.add hdiff
  · -- `liminf avgBoxSpinNorm`
    rw [← liminf_shift_eq (fun n => avgBoxSpinNorm d (L n) (R n) ℓ (ρ n)) N₀]
    have hdiff : Tendsto (fun n =>
        |avgBoxSpinNorm d (L (n + N₀)) (R (n + N₀)) ℓ (ρ (n + N₀)) -
          avgBoxSpinNorm d (L (n + N₀)) (R (n + N₀)) ℓ (ρ' n)|) atTop (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _) (fun n => (hclose n).1) herr
    have heq := liminf_congr_sub_tendsto_zero hdiff
      ⟨3, fun n => avgBoxSpinNorm_abs_le_three d (L (n + N₀)) (hRpos (n + N₀)).le hℓ.le
        (ρ (n + N₀)) (hpos (n + N₀)) (htr (n + N₀))⟩
      ⟨3, fun n => avgBoxSpinNorm_abs_le_three d (L (n + N₀)) (hRpos (n + N₀)).le hℓ.le
        (ρ' n) (hpos' n) (htr' n)⟩
    linarith
  · -- `avgEventASpinNorm - avgEventAProb → 0`
    rw [← Filter.tendsto_add_atTop_iff_nat N₀]
    have hdiff : Tendsto (fun n =>
        (avgEventASpinNorm d (L (n + N₀)) (R (n + N₀)) ℓ (ρ (n + N₀)) -
          avgEventAProb d (L (n + N₀)) (R (n + N₀)) ℓ (ρ (n + N₀))) -
        (avgEventASpinNorm d (L (n + N₀)) (R (n + N₀)) ℓ (ρ' n) -
          avgEventAProb d (L (n + N₀)) (R (n + N₀)) ℓ (ρ' n))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => 2 * err n) (fun n => ?_) (by simpa using herr.const_mul 2)
      rw [Real.norm_eq_abs]
      have hre : (avgEventASpinNorm d (L (n + N₀)) (R (n + N₀)) ℓ (ρ (n + N₀)) -
            avgEventAProb d (L (n + N₀)) (R (n + N₀)) ℓ (ρ (n + N₀))) -
          (avgEventASpinNorm d (L (n + N₀)) (R (n + N₀)) ℓ (ρ' n) -
            avgEventAProb d (L (n + N₀)) (R (n + N₀)) ℓ (ρ' n)) =
          (avgEventASpinNorm d (L (n + N₀)) (R (n + N₀)) ℓ (ρ (n + N₀)) -
            avgEventASpinNorm d (L (n + N₀)) (R (n + N₀)) ℓ (ρ' n)) -
          (avgEventAProb d (L (n + N₀)) (R (n + N₀)) ℓ (ρ (n + N₀)) -
            avgEventAProb d (L (n + N₀)) (R (n + N₀)) ℓ (ρ' n)) := by ring
      rw [hre]
      exact (abs_sub _ _).trans (by linarith [(hclose n).2.1, (hclose n).2.2.1])
    simpa using h3.add hdiff

/-- Every `IsNearTJGround` state at `U > 0` on an even torus is also an `IsNearInfUGround` state
with additional energy slack `(2 * d * N) * exchangeJ U` (since `0 ≤ exchangeMat ≤ 2 * d * N`). -/
private lemma isNearInfUGround_of_isNearTJGround (d : Dim) (L : ℕ) [NeZero L]
    (hL : IsEvenTorusSize L) {U : ℝ} (hU : 0 < U)
    (h : ℕ) (hh : h ≤ torusSites d L) {η : ℝ}
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hρ : IsNearTJGround d L U h η ρ) :
    IsNearInfUGround d L h (η + (2 * d.toReal * (torusSites d L : ℝ)) * exchangeJ U) ρ := by
  have hJ : 0 < exchangeJ U := by unfold exchangeJ; positivity
  let G := torusGraph d.toNat L
  have hb : HubbardCoexistence.Phys.Bipartite G :=
    HubbardCoexistence.Phys.torus_bipartite_aux d.toNat L hL.2
  have hcard : Fintype.card (Site d.toNat L) = torusSites d L := by
    unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  obtain ⟨g, hg1, hg2, hg3⟩ := HubbardCoexistence.Phys.vacancy_gauge G hb (HubbardCoexistence.Phys.stdSign _)
    (HubbardCoexistence.Phys.stdSign _)
  have hg : HubbardCoexistence.Phys.IsVacancyGauge G g := ⟨hg1, hg2, hg3⟩
  -- For any `φ : TJConf (Site d.toNat L) → ℂ`, `0 ≤ qf (exchangeMat G) φ ≤ 2 * d * N * nsq φ`
  have hex_bounds : ∀ φ : HubbardCoexistence.Phys.TJConf (Site d.toNat L) → ℂ,
      0 ≤ HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.exchangeMat G) φ ∧
      HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.exchangeMat G) φ ≤
        2 * d.toReal * (torusSites d L : ℝ) * HubbardCoexistence.Phys.nsq φ := by
    intro φ
    have hcard_pos : (0 : ℝ) < (torusSites d L : ℝ) := by
      unfold torusSites; exact_mod_cast pow_pos (NeZero.pos L) d.toNat
    have hqf_eq : HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.exchangeMat G) φ =
        (1 / 2 : ℝ) * ∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
          if G.Adj x y then HubbardCoexistence.Phys.Crossover.sngl x y φ else 0 :=
      HubbardCoexistence.Phys.Crossover.qf_exchangeMat G φ
    have hsngl_bd : ∀ x y : Site d.toNat L,
        0 ≤ HubbardCoexistence.Phys.Crossover.sngl x y φ ∧
        HubbardCoexistence.Phys.Crossover.sngl x y φ ≤ HubbardCoexistence.Phys.nsq φ := by
      intro x y
      have h1 := HubbardCoexistence.Phys.Crossover.sngl_nonneg x y φ
      have h2 := HubbardCoexistence.Phys.Crossover.sngl_le_nsq x y φ
      exact ⟨h1, h2⟩
    rw [hqf_eq]
    constructor
    · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
      split_ifs
      · exact (hsngl_bd x y).1
      · exact le_rfl
    · have hdeg : ∀ x : Site d.toNat L,
          (Finset.univ.filter fun y : Site d.toNat L => G.Adj x y).card ≤ 2 * d.toNat := fun x => by
        have hsub : (Finset.univ.filter fun y : Site d.toNat L => G.Adj x y) ⊆
            (Finset.univ.image fun j : Fin d.toNat => x + Pi.single j 1) ∪
            (Finset.univ.image fun j : Fin d.toNat => x - Pi.single j 1) := by
          intro y hy
          have hadj := (Finset.mem_filter.mp hy).2
          rcases hadj.2 with ⟨j, h1 | h2⟩
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h1.symm⟩)
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
            rw [h2]; abel
        calc (Finset.univ.filter fun y : Site d.toNat L => G.Adj x y).card
            ≤ ((Finset.univ.image fun j : Fin d.toNat => x + Pi.single j 1) ∪
                (Finset.univ.image fun j : Fin d.toNat => x - Pi.single j 1)).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ.image fun j : Fin d.toNat => x + Pi.single j 1).card +
                (Finset.univ.image fun j : Fin d.toNat => x - Pi.single j 1).card := Finset.card_union_le _ _
          _ ≤ (Finset.univ : Finset (Fin d.toNat)).card + (Finset.univ : Finset (Fin d.toNat)).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * d.toNat := by simp [two_mul]
      have hsum_le : ∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
            (if G.Adj x y then HubbardCoexistence.Phys.Crossover.sngl x y φ else 0) ≤
          (torusSites d L : ℝ) * ((2 * d.toReal) * HubbardCoexistence.Phys.nsq φ) := by
        calc _ ≤ ∑ x : Site d.toNat L, ∑ y : Site d.toNat L,
                if G.Adj x y then HubbardCoexistence.Phys.nsq φ else 0 :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
                split_ifs
                · exact (hsngl_bd x y).2
                · exact le_rfl
          _ = ∑ x : Site d.toNat L,
                ((Finset.univ.filter fun y : Site d.toNat L => G.Adj x y).card : ℝ) *
                  HubbardCoexistence.Phys.nsq φ := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ _x : Site d.toNat L, (2 * d.toReal) * HubbardCoexistence.Phys.nsq φ := by
              refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              have hcast : ((Finset.univ.filter fun y : Site d.toNat L => G.Adj x y).card : ℝ) ≤
                  (2 * d.toNat : ℕ) := by exact_mod_cast hdeg x
              have hd_eq : ((2 * d.toNat : ℕ) : ℝ) = 2 * d.toReal := by
                cases d <;> norm_num [Dim.toNat, Dim.toReal]
              rwa [hd_eq] at hcast
          _ = (torusSites d L : ℝ) * ((2 * d.toReal) * HubbardCoexistence.Phys.nsq φ) := by
              rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      have hnsq_nn : 0 ≤ HubbardCoexistence.Phys.nsq φ := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hd_pos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
      have hprod_nn : 0 ≤ d.toReal * (torusSites d L : ℝ) * HubbardCoexistence.Phys.nsq φ :=
        mul_nonneg (mul_nonneg hd_pos.le hcard_pos.le) hnsq_nn
      linarith
  -- Step 1: `torusF d L U h ≤ tJEnergy G 0 (N - h)`
  have hF_le : torusF d L U h ≤ tJEnergy G 0 (torusSites d L - h) := by
    unfold torusF
    rw [← hcard]
    rw [HubbardCoexistence.Phys.tJEnergy_eq G hb (exchangeJ U) h (hcard.symm ▸ hh),
      HubbardCoexistence.Phys.tJEnergy_eq G hb 0 h (hcard.symm ▸ hh)]
    unfold HubbardCoexistence.Phys.eTJ
    have hne : ∃ η₀ : HubbardCoexistence.Phys.TJConf (Site d.toNat L),
        (HubbardCoexistence.Phys.holes η₀).card = h := by
      have hle : h ≤ (Finset.univ : Finset (Site d.toNat L)).card := by
        rw [Finset.card_univ, hcard]; exact hh
      obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq hle
      refine ⟨fun y => if y ∈ X then none else some 0, ?_⟩
      have heq : HubbardCoexistence.Phys.holes (fun y => if y ∈ X then none else some 0) = X := by
        ext y; simp [HubbardCoexistence.Phys.holes]
      rw [heq, hX]
    refine HubbardCoexistence.Phys.le_bot hne fun φ hsupp hnsq => ?_
    have hbot : HubbardCoexistence.Phys.bot (HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign _) G (exchangeJ U))
        (fun η => (HubbardCoexistence.Phys.holes η).card = h) ≤
        HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign _) G (exchangeJ U)) φ := by
      have h := HubbardCoexistence.Phys.bot_mul_nsq_le
        (HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign _) G (exchangeJ U))
        (fun η => (HubbardCoexistence.Phys.holes η).card = h) hsupp
      rwa [hnsq, mul_one] at h
    refine le_trans hbot ?_
    have h1 : HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign _) G (exchangeJ U)) φ =
        HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign _) G 0) φ -
        exchangeJ U * HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.exchangeMat G) φ := by
      unfold HubbardCoexistence.Phys.tjMat
      simp only [zero_mul, sub_zero]
      rw [HubbardCoexistence.Phys.qf_sub_mat, HubbardCoexistence.Phys.qf_mul_mat]
    have hex0 : 0 ≤ HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.exchangeMat G) φ := by
      have hC := (hex_bounds fun η => (φ η : ℂ)).1
      simpa [HubbardDoping.InfiniteVolume.qf_ofReal] using hC
    linarith [mul_nonneg hJ.le hex0]
  -- Step 2: `stateExpect (tJOp G 0) ρ ≤ stateExpect (tJOp G J) ρ + 2 * d * N * J`
  obtain ⟨m, w, ψ, hw0, hw1, hψ, hρeq⟩ :=
    HubbardPlane.state_mixture _ ρ hρ.1 hρ.2.1 hρ.2.2.1
  have hexp_diff : stateExpect (tJOp G 0) ρ - stateExpect (tJOp G (exchangeJ U)) ρ ≤
      (2 * d.toReal * (torusSites d L : ℝ)) * exchangeJ U := by
    have hlin : ∀ A : Module.End ℂ (Fock (Site d.toNat L × Fin 2)),
        stateExpect A ρ = ∑ k, w k * HubbardCoexistence.expect A (ψ k) := fun A => by
      rw [hρeq]
      unfold stateExpect HubbardCoexistence.expect
      rw [Finset.mul_sum, map_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, Complex.re_ofReal_mul]
      congr 1
      let b := (EuclideanSpace.basisFun (Finset (Site d.toNat L × Fin 2)) ℂ)
      rw [LinearMap.trace_eq_sum_inner _ b]
      have hterm : ∀ S, ⟪b S, (A * HubbardCoexistence.Phys.pureOp (ψ k)) (b S)⟫_ℂ =
          ⟪ψ k, b S⟫_ℂ * ⟪b S, A (ψ k)⟫_ℂ := fun S => by
        rw [Module.End.mul_apply]
        change ⟪b S, A (⟪ψ k, b S⟫_ℂ • ψ k)⟫_ℂ = _
        rw [map_smul, inner_smul_right]
      simp_rw [hterm]
      exact congrArg Complex.re (b.sum_inner_mul_inner (ψ k) (A (ψ k)))
    rw [hlin (tJOp G 0), hlin (tJOp G (exchangeJ U)), ← Finset.sum_sub_distrib]
    have hpt : ∀ k, w k * HubbardCoexistence.expect (tJOp G 0) (ψ k) -
        w k * HubbardCoexistence.expect (tJOp G (exchangeJ U)) (ψ k) ≤
        w k * ((2 * d.toReal * (torusSites d L : ℝ)) * exchangeJ U) := fun k => by
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (hw0 k)
      have hproj : ψ k ∈ projectedSpace (Site d.toNat L) := (Submodule.mem_inf.mp (hψ k).1).1
      rw [HubbardCoexistence.Phys.LocalGauge.expect_tJOp hg 0 hproj,
        HubbardCoexistence.Phys.LocalGauge.expect_tJOp hg (exchangeJ U) hproj]
      have h1 : HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign _) G (exchangeJ U))
            (HubbardCoexistence.Phys.LocalGauge.gauged g (ψ k)) =
          HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign _) G 0)
            (HubbardCoexistence.Phys.LocalGauge.gauged g (ψ k)) -
          exchangeJ U * HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.exchangeMat G)
            (HubbardCoexistence.Phys.LocalGauge.gauged g (ψ k)) := by
        unfold HubbardCoexistence.Phys.tjMat
        simp only [zero_mul, sub_zero]
        rw [HubbardCoexistence.Phys.qf_sub_mat, HubbardCoexistence.Phys.qf_mul_mat]
      have hnsq1 : HubbardCoexistence.Phys.nsq (HubbardCoexistence.Phys.LocalGauge.gauged g (ψ k)) = 1 := by
        have := HubbardCoexistence.Phys.LocalGauge.nsq_gauged hg.sq_one hproj
        rw [this, (hψ k).2, one_pow]
      have hbd := (hex_bounds (HubbardCoexistence.Phys.LocalGauge.gauged g (ψ k))).2
      rw [hnsq1, mul_one] at hbd
      have := mul_le_mul_of_nonneg_left hbd hJ.le
      linarith
    calc _ ≤ ∑ k, w k * ((2 * d.toReal * (torusSites d L : ℝ)) * exchangeJ U) :=
          Finset.sum_le_sum fun k _ => hpt k
      _ = (2 * d.toReal * (torusSites d L : ℝ)) * exchangeJ U := by
          rw [← Finset.sum_mul, hw1, one_mul]
  refine ⟨hρ.1, hρ.2.1, hρ.2.2.1, ?_⟩
  linarith [hρ.2.2.2]

/-! ## Module 3A: CAR Mode Operators, One-Particle Density Matrix, and Approximate Wick Bound -/

section CARModes

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma orbSign_sq' (k i : V) : orbSign k i * orbSign k i = 1 := by
  unfold orbSign; split_ifs <;> norm_num

private lemma orbSign_symm' {k i : V} (h : k ≠ i) : orbSign i k = -orbSign k i := by
  unfold orbSign
  have h0 : Fintype.equivFin V k ≠ Fintype.equivFin V i :=
    fun h' => h ((Fintype.equivFin V).injective h')
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · rw [if_pos h1, if_neg (not_lt.mpr h1.le)]; norm_num
  · rw [if_neg (not_lt.mpr h1.le), if_pos h1]

private lemma jwSign_sq' (i : V) (S : Finset V) : jwSign i S * jwSign i S = 1 := by
  unfold jwSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ => orbSign_sq' k i

private lemma jwSign_insert' {x y : V} {S : Finset V} (hy : y ∉ S) :
    jwSign x (insert y S) = orbSign y x * jwSign x S := by
  unfold jwSign
  exact Finset.prod_insert hy

private lemma annihilate_apply' (i : V) (ψ : Fock V) (S : Finset V) :
    (annihilate i ψ) S = if i ∈ S then 0 else (jwSign i S : ℂ) * ψ (insert i S) := rfl

private lemma end_adjoint_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A B : Module.End ℂ E) :
    LinearMap.adjoint (A * B) = LinearMap.adjoint B * LinearMap.adjoint A :=
  LinearMap.adjoint_comp A B

private lemma end_adjoint_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (c : ℂ) (A : Module.End ℂ E) :
    LinearMap.adjoint (c • A) = (star c) • LinearMap.adjoint A :=
  LinearMap.adjoint.map_smulₛₗ c A

private lemma create_apply' (i : V) (ψ : Fock V) (S : Finset V) :
    (create i ψ) S = if i ∈ S then (jwSign i (S.erase i) : ℂ) * ψ (S.erase i) else 0 := by
  have h : (create i ψ) S = ⟪EuclideanSpace.single S (1 : ℂ), create i ψ⟫_ℂ := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  have key : ∀ T : Finset V,
      ⟪(annihilate i (EuclideanSpace.single S (1 : ℂ))) T, ψ T⟫_ℂ =
        if i ∈ S ∧ T = S.erase i then (jwSign i T : ℂ) * ψ T else 0 := by
    intro T
    have hsi : (EuclideanSpace.single S (1 : ℂ) : Fock V) (insert i T) =
        if insert i T = S then (1 : ℂ) else 0 := by
      simp [PiLp.single_apply, eq_comm]
    rw [RCLike.inner_apply', annihilate_apply']
    by_cases hT : i ∈ T
    · rw [if_pos hT, map_zero, zero_mul, if_neg]
      rintro ⟨_, rfl⟩
      exact Finset.notMem_erase i S hT
    · rw [if_neg hT, hsi]
      by_cases hS : insert i T = S
      · subst hS
        rw [if_pos rfl, if_pos ⟨Finset.mem_insert_self i T, (Finset.erase_insert hT).symm⟩,
          mul_one, Complex.conj_ofReal]
      · rw [if_neg hS, mul_zero, map_zero, zero_mul, if_neg]
        rintro ⟨h1, rfl⟩
        exact hS (Finset.insert_erase h1)
  rw [h]
  unfold create
  rw [LinearMap.adjoint_inner_right, PiLp.inner_apply, Finset.sum_congr rfl fun T _ => key T]
  by_cases hi : i ∈ S <;> simp [hi]

private lemma site_ann_ann_anticomm (x y : V) :
    annihilate x * annihilate y + annihilate y * annihilate x = 0 := by
  ext ψ S
  change ((annihilate x (annihilate y ψ)) S + (annihilate y (annihilate x ψ)) S) = 0
  rw [annihilate_apply', annihilate_apply', annihilate_apply', annihilate_apply']
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x ∈ S <;> simp [hx]
  · by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · simp [hx, hy]
      · simp [hx, hy, Finset.mem_insert_of_mem hx]
    · by_cases hy : y ∈ S
      · simp [hx, hy, Finset.mem_insert_of_mem hy]
      · have hxy' : x ∉ insert y S := by simp [hx, hxy]
        have hyx' : y ∉ insert x S := by simp [hy, Ne.symm hxy]
        rw [if_neg hx, if_neg hy, if_neg hyx', if_neg hxy',
          Finset.insert_comm x y S, jwSign_insert' hy, jwSign_insert' hx, orbSign_symm' hxy]
        push_cast; ring

private lemma site_cre_cre_anticomm (x y : V) :
    create x * create y + create y * create x = 0 := by
  have h := congrArg LinearMap.adjoint (site_ann_ann_anticomm y x)
  simp only [map_add, end_adjoint_mul, map_zero] at h
  exact h

private lemma site_ann_cre_anticomm (x y : V) :
    annihilate x * create y + create y * annihilate x =
      (if x = y then (1 : ℂ) else 0) • (1 : Module.End ℂ (Fock V)) := by
  ext ψ S
  change ((annihilate x (create y ψ)) S + (create y (annihilate x ψ)) S) =
    (if x = y then (1 : ℂ) else 0) * ψ S
  rw [annihilate_apply', create_apply', create_apply', annihilate_apply']
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, one_mul]
    by_cases hx : x ∈ S
    · rw [if_pos hx, zero_add, if_pos hx, if_neg (Finset.notMem_erase x S),
        Finset.insert_erase hx, ← mul_assoc, ← Complex.ofReal_mul, jwSign_sq',
        Complex.ofReal_one, one_mul]
    · rw [if_neg hx, if_neg hx, add_zero, if_pos (Finset.mem_insert_self x S),
        Finset.erase_insert hx, ← mul_assoc, ← Complex.ofReal_mul, jwSign_sq',
        Complex.ofReal_one, one_mul]
  · rw [if_neg hxy, zero_mul]
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · have hx' : x ∈ S.erase y := Finset.mem_erase.mpr ⟨hxy, hx⟩
        simp [hx, hy, hx']
      · simp [hx, hy]
    · by_cases hy : y ∈ S
      · have hx' : x ∉ S.erase y := fun h => hx (Finset.mem_of_mem_erase h)
        have hy' : y ∈ insert x S := Finset.mem_insert_of_mem hy
        have hcomm : (insert x S).erase y = insert x (S.erase y) := by
          ext z; by_cases hz : z = y <;> by_cases hzx : z = x <;> simp [hz, hzx, hxy, Ne.symm hxy]
        rw [ite_eq_right hx, ite_eq_left hy', ite_eq_left hy, ite_eq_right hx', hcomm]
        have h1 : jwSign x S = orbSign y x * jwSign x (S.erase y) := by
          conv_lhs => rw [← Finset.insert_erase hy]
          exact jwSign_insert' (Finset.notMem_erase y S)
        have h2 : jwSign y (insert x (S.erase y)) = orbSign x y * jwSign y (S.erase y) :=
          jwSign_insert' hx'
        have h3 : (jwSign x S : ℂ) * ((jwSign y (insert x (S.erase y)) : ℂ) * ψ (insert x (S.erase y))) +
            (jwSign y (S.erase y) : ℂ) * ((jwSign x (S.erase y) : ℂ) * ψ (insert x (S.erase y))) = 0 := by
          have hsqC : (orbSign x y : ℂ) ^ 2 = 1 := by
            rw [sq, ← Complex.ofReal_mul, orbSign_sq', Complex.ofReal_one]
          rw [h1, h2, orbSign_symm' hxy]
          push_cast
          linear_combination -((jwSign x (S.erase y) : ℂ) * (jwSign y (S.erase y) : ℂ) * ψ (insert x (S.erase y))) * hsqC
        have h4 : (insert x (S.erase y)).erase y = insert x (S.erase y) :=
          Finset.erase_eq_of_notMem (by simp [Ne.symm hxy])
        rw [← hcomm] at h3
        simpa [hcomm] using h3
      · have hy' : y ∉ insert x S := by simp [hy, Ne.symm hxy]
        simp [hx, hy, hy']

/-- Mode annihilation operator `a(u) = ∑_x conj(u x) c_x`. -/
private def modeAnn (u : V → ℂ) : Module.End ℂ (Fock V) :=
  ∑ x : V, (star (u x)) • annihilate x

/-- Mode creation operator `a†(u) = ∑_x u x c_x†`. -/
private def modeCre (u : V → ℂ) : Module.End ℂ (Fock V) :=
  ∑ x : V, (u x) • create x

private lemma modeCre_eq_adjoint_modeAnn (u : V → ℂ) :
    LinearMap.adjoint (modeAnn u) = modeCre u := by
  unfold modeAnn modeCre
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [end_adjoint_smul, star_star]
  rfl

private lemma modeAnn_eq_adjoint_modeCre (u : V → ℂ) :
    LinearMap.adjoint (modeCre u) = modeAnn u := by
  rw [← modeCre_eq_adjoint_modeAnn, LinearMap.adjoint_adjoint]

private lemma modeAnn_anticomm (u v : V → ℂ) :
    modeAnn u * modeAnn v + modeAnn v * modeAnn u = 0 := by
  unfold modeAnn
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
  have hswap : ∑ y : V, ∑ x : V, (star (v y) * star (u x)) • (annihilate y * annihilate x) =
      ∑ x : V, ∑ y : V, (star (v y) * star (u x)) • (annihilate y * annihilate x) := Finset.sum_comm
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun y x => (star (v y) * star (u x)) • (annihilate x * annihilate y))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [mul_comm (star (v y)) (star (u x)), ← smul_add, site_ann_ann_anticomm, smul_zero]

private lemma modeCre_anticomm (u v : V → ℂ) :
    modeCre u * modeCre v + modeCre v * modeCre u = 0 := by
  have h := congrArg LinearMap.adjoint (modeAnn_anticomm v u)
  simp only [map_add, end_adjoint_mul, modeCre_eq_adjoint_modeAnn, map_zero] at h
  exact h

private lemma modeAnn_modeCre_anticomm (u v : V → ℂ) :
    modeAnn u * modeCre v + modeCre v * modeAnn u = (star u ⬝ᵥ v) • (1 : Module.End ℂ (Fock V)) := by
  unfold modeAnn modeCre
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun y x => (v y * star (u x)) • (annihilate x * create y))]
  rw [← Finset.sum_add_distrib]
  have hsum : ∑ x : V, ∑ y : V,
      ((v y * star (u x)) • (annihilate x * create y) +
        (star (u x) * v y) • (create y * annihilate x)) =
      ∑ x : V, (star (u x) * v x) • (1 : Module.End ℂ (Fock V)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · rw [mul_comm (v x) (star (u x)), ← smul_add, site_ann_cre_anticomm, ite_eq_left rfl, one_smul]
    · intro y _ hyx
      rw [mul_comm (v y) (star (u x)), ← smul_add, site_ann_cre_anticomm, ite_eq_right hyx.symm,
        zero_smul, smul_zero]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [Finset.sum_congr rfl fun x _ => (Finset.sum_add_distrib).symm, hsum, ← Finset.sum_smul]
  rfl

private lemma modeAnn_norm_sq_add_modeCre_norm_sq (u : V → ℂ) (ψ : Fock V) :
    ‖modeAnn u ψ‖ ^ 2 + ‖modeCre u ψ‖ ^ 2 = (∑ x : V, ‖u x‖ ^ 2) * ‖ψ‖ ^ 2 := by
  have h1 : ‖modeAnn u ψ‖ ^ 2 = (⟪ψ, (modeCre u * modeAnn u) ψ⟫_ℂ).re := by
    rw [Module.End.mul_apply, ← modeCre_eq_adjoint_modeAnn, LinearMap.adjoint_inner_right]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (modeAnn u ψ)).symm
  have h2 : ‖modeCre u ψ‖ ^ 2 = (⟪ψ, (modeAnn u * modeCre u) ψ⟫_ℂ).re := by
    rw [Module.End.mul_apply, ← modeAnn_eq_adjoint_modeCre, LinearMap.adjoint_inner_right]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (modeCre u ψ)).symm
  have hdot : star u ⬝ᵥ u = ((∑ x : V, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def]
    push_cast
    exact Finset.sum_congr rfl fun x _ => Complex.conj_mul' (u x)
  rw [h1, h2, ← Complex.add_re, ← inner_add_right, ← LinearMap.add_apply, add_comm,
    modeAnn_modeCre_anticomm, hdot, LinearMap.smul_apply, Module.End.one_apply,
    inner_smul_right, Complex.re_ofReal_mul]
  congr 1
  exact inner_self_eq_norm_sq (𝕜 := ℂ) ψ

private lemma modeAnn_norm_le (u : V → ℂ) (ψ : Fock V) :
    ‖modeAnn u ψ‖ ≤ Real.sqrt (∑ x : V, ‖u x‖ ^ 2) * ‖ψ‖ := by
  have h := modeAnn_norm_sq_add_modeCre_norm_sq u ψ
  have hle : ‖modeAnn u ψ‖ ^ 2 ≤ (Real.sqrt (∑ x : V, ‖u x‖ ^ 2) * ‖ψ‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    nlinarith [sq_nonneg ‖modeCre u ψ‖]
  have hnn : 0 ≤ Real.sqrt (∑ x : V, ‖u x‖ ^ 2) * ‖ψ‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (modeAnn u ψ), sq_nonneg (Real.sqrt (∑ x : V, ‖u x‖ ^ 2) * ‖ψ‖ - ‖modeAnn u ψ‖)]

private lemma modeCre_norm_le (u : V → ℂ) (ψ : Fock V) :
    ‖modeCre u ψ‖ ≤ Real.sqrt (∑ x : V, ‖u x‖ ^ 2) * ‖ψ‖ := by
  have h := modeAnn_norm_sq_add_modeCre_norm_sq u ψ
  have hle : ‖modeCre u ψ‖ ^ 2 ≤ (Real.sqrt (∑ x : V, ‖u x‖ ^ 2) * ‖ψ‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    nlinarith [sq_nonneg ‖modeAnn u ψ‖]
  have hnn : 0 ≤ Real.sqrt (∑ x : V, ‖u x‖ ^ 2) * ‖ψ‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (modeCre u ψ), sq_nonneg (Real.sqrt (∑ x : V, ‖u x‖ ^ 2) * ‖ψ‖ - ‖modeCre u ψ‖)]

/-- One-particle density matrix `γ_{xy} = Tr(c_y† c_x ρ)` of a state `ρ` on `Fock V`. -/
private def oneRDM (ρ : Module.End ℂ (Fock V)) : Matrix V V ℂ :=
  Matrix.of fun x y => LinearMap.trace ℂ (Fock V) (create y * annihilate x * ρ)

private lemma trace_modeCre_modeAnn (ρ : Module.End ℂ (Fock V)) (u v : V → ℂ) :
    LinearMap.trace ℂ (Fock V) (modeCre u * modeAnn v * ρ) = star v ⬝ᵥ (oneRDM ρ) *ᵥ u := by
  unfold modeCre modeAnn oneRDM
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul,
    map_sum, LinearMap.map_smul, smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    ring

private lemma trace_modeAnn_modeCre (ρ : Module.End ℂ (Fock V))
    (htr : LinearMap.trace ℂ (Fock V) ρ = 1) (u v : V → ℂ) :
    LinearMap.trace ℂ (Fock V) (modeAnn v * modeCre u * ρ) =
      star v ⬝ᵥ (1 - oneRDM ρ) *ᵥ u := by
  have h1 : modeAnn v * modeCre u = (star v ⬝ᵥ u) • (1 : Module.End ℂ (Fock V)) - modeCre u * modeAnn v := by
    have := modeAnn_modeCre_anticomm v u
    exact eq_sub_of_add_eq this
  rw [h1, sub_mul, smul_mul_assoc, one_mul, map_sub, LinearMap.map_smul, htr, smul_eq_mul, mul_one,
    trace_modeCre_modeAnn, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]

private lemma trace_cauchy_schwarz {ρ : Module.End ℂ (Fock V)} (hpos : ρ.IsPositive)
    (A B : Module.End ℂ (Fock V)) :
    ‖LinearMap.trace ℂ (Fock V) (A * B * ρ)‖ ≤
      Real.sqrt (LinearMap.trace ℂ (Fock V) (A * LinearMap.adjoint A * ρ)).re *
      Real.sqrt (LinearMap.trace ℂ (Fock V) (LinearMap.adjoint B * B * ρ)).re := by
  let b := hpos.isSymmetric.eigenvectorBasis rfl
  let ev := hpos.isSymmetric.eigenvalues rfl
  have hev : ∀ i, 0 ≤ ev i := hpos.nonneg_eigenvalues rfl
  have hform : ∀ X : Module.End ℂ (Fock V),
      LinearMap.trace ℂ (Fock V) (X * ρ) = ∑ i, (ev i : ℂ) * ⟪b i, X (b i)⟫_ℂ := fun X => by
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.End.mul_apply, hpos.isSymmetric.apply_eigenvectorBasis rfl i, map_smul, inner_smul_right]
    rfl
  have hAA : (LinearMap.trace ℂ (Fock V) (A * LinearMap.adjoint A * ρ)).re =
      ∑ i, ev i * ‖LinearMap.adjoint A (b i)‖ ^ 2 := by
    rw [hform, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul, Module.End.mul_apply, ← LinearMap.adjoint_inner_left]
    congr 1
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (LinearMap.adjoint A (b i))
  have hBB : (LinearMap.trace ℂ (Fock V) (LinearMap.adjoint B * B * ρ)).re =
      ∑ i, ev i * ‖B (b i)‖ ^ 2 := by
    rw [hform, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul, Module.End.mul_apply, LinearMap.adjoint_inner_right]
    congr 1
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (B (b i))
  rw [hform, hAA, hBB]
  have h1 : ‖∑ i, (ev i : ℂ) * ⟪b i, (A * B) (b i)⟫_ℂ‖ ≤
      ∑ i, (Real.sqrt (ev i) * ‖LinearMap.adjoint A (b i)‖) * (Real.sqrt (ev i) * ‖B (b i)‖) := by
    calc _ ≤ ∑ i, ‖(ev i : ℂ) * ⟪b i, (A * B) (b i)⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ i, ev i * (‖LinearMap.adjoint A (b i)‖ * ‖B (b i)‖) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hev i), Module.End.mul_apply,
            ← LinearMap.adjoint_inner_left]
          exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (hev i)
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsq : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i := Real.mul_self_sqrt (hev i)
          calc ev i * (‖LinearMap.adjoint A (b i)‖ * ‖B (b i)‖)
              = (Real.sqrt (ev i) * Real.sqrt (ev i)) * (‖LinearMap.adjoint A (b i)‖ * ‖B (b i)‖) := by rw [hsq]
            _ = _ := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (ev i) * ‖LinearMap.adjoint A (b i)‖)
    (fun i => Real.sqrt (ev i) * ‖B (b i)‖)
  have hsq1 : ∑ i, (Real.sqrt (ev i) * ‖LinearMap.adjoint A (b i)‖) ^ 2 =
      ∑ i, ev i * ‖LinearMap.adjoint A (b i)‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hev i)]
  have hsq2 : ∑ i, (Real.sqrt (ev i) * ‖B (b i)‖) ^ 2 = ∑ i, ev i * ‖B (b i)‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hev i)]
  rw [hsq1, hsq2] at hcs
  have h2 : ∑ i, (Real.sqrt (ev i) * ‖LinearMap.adjoint A (b i)‖) * (Real.sqrt (ev i) * ‖B (b i)‖) ≤
      Real.sqrt (∑ i, ev i * ‖LinearMap.adjoint A (b i)‖ ^ 2) *
      Real.sqrt (∑ i, ev i * ‖B (b i)‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => mul_nonneg (hev i) (sq_nonneg _))]
    exact Real.le_sqrt_of_sq_le hcs
  exact h1.trans h2

private lemma oneRDM_posSemidef {ρ : Module.End ℂ (Fock V)} (hpos : ρ.IsPositive) :
    (oneRDM ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u => ?_⟩
  · ext x y
    simp only [Matrix.conjTranspose_apply, oneRDM, Matrix.of_apply]
    let b := hpos.isSymmetric.eigenvectorBasis rfl
    let ev := hpos.isSymmetric.eigenvalues rfl
    rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hstep : ∀ a c : V,
        ⟪b i, (create a * annihilate c * ρ) (b i)⟫_ℂ =
        (ev i : ℂ) * ⟪annihilate a (b i), annihilate c (b i)⟫_ℂ := fun a c => by
      rw [Module.End.mul_apply, hpos.isSymmetric.apply_eigenvectorBasis rfl i, map_smul,
        inner_smul_right, Module.End.mul_apply]
      unfold create
      rw [LinearMap.adjoint_inner_right]
      rfl
    rw [hstep x y, hstep y x, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← inner_conj_symm]
    simp
  · rw [← trace_modeCre_modeAnn]
    let b := hpos.isSymmetric.eigenvectorBasis rfl
    let ev := hpos.isSymmetric.eigenvalues rfl
    rw [LinearMap.trace_eq_sum_inner _ b]
    have hval : ∑ i, ⟪b i, (modeCre u * modeAnn u * ρ) (b i)⟫_ℂ =
        ((∑ i, ev i * ‖modeAnn u (b i)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Module.End.mul_apply, hpos.isSymmetric.apply_eigenvectorBasis rfl i, map_smul,
        inner_smul_right, Module.End.mul_apply, ← modeCre_eq_adjoint_modeAnn,
        LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      rfl
    rw [hval, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hpos.nonneg_eigenvalues rfl i) (sq_nonneg _), rfl⟩

private lemma one_sub_oneRDM_posSemidef {ρ : Module.End ℂ (Fock V)} (hpos : ρ.IsPositive)
    (htr : LinearMap.trace ℂ (Fock V) ρ = 1) :
    (1 - oneRDM ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_one).sub (oneRDM_posSemidef hpos).isHermitian, fun u => ?_⟩
  rw [← trace_modeAnn_modeCre ρ htr]
  let b := hpos.isSymmetric.eigenvectorBasis rfl
  let ev := hpos.isSymmetric.eigenvalues rfl
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hval : ∑ i, ⟪b i, (modeAnn u * modeCre u * ρ) (b i)⟫_ℂ =
      ((∑ i, ev i * ‖modeCre u (b i)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.End.mul_apply, hpos.isSymmetric.apply_eigenvectorBasis rfl i, map_smul,
      inner_smul_right, Module.End.mul_apply, ← modeAnn_eq_adjoint_modeCre,
      LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    rfl
  rw [hval, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hpos.nonneg_eigenvalues rfl i) (sq_nonneg _), rfl⟩

/-- Normal-ordered product `a†(u 0) ⋯ a†(u (n-1))`. -/
private def modeCreProd : ∀ {n : ℕ}, (Fin n → (V → ℂ)) → Module.End ℂ (Fock V)
  | 0, _ => 1
  | _ + 1, u => modeCre (u 0) * modeCreProd (fun i => u i.succ)

/-- Reversed product `a(v (n-1)) ⋯ a(v 0)`. -/
private def modeAnnProdRev : ∀ {n : ℕ}, (Fin n → (V → ℂ)) → Module.End ℂ (Fock V)
  | 0, _ => 1
  | _ + 1, v => modeAnnProdRev (fun i => v i.succ) * modeAnn (v 0)

private lemma modeAnnProdRev_mul_modeAnn : ∀ {n : ℕ} (v : Fin n → (V → ℂ)) (w : V → ℂ),
    modeAnnProdRev v * modeAnn w = (-1 : ℂ) ^ n • (modeAnn w * modeAnnProdRev v)
  | 0, _, _ => by simp [modeAnnProdRev]
  | n + 1, v, w => by
    simp only [modeAnnProdRev, mul_assoc]
    have h1 : modeAnn (v 0) * modeAnn w = -(modeAnn w * modeAnn (v 0)) :=
      eq_neg_of_add_eq_zero_left (modeAnn_anticomm (v 0) w)
    rw [h1, mul_neg, ← mul_assoc, modeAnnProdRev_mul_modeAnn (fun i => v i.succ) w,
      smul_mul_assoc, ← neg_smul, pow_succ]
    congr 1; ring

private lemma modeCreProd_mul_modeAnn_succ : ∀ {m : ℕ} (u : Fin (m + 1) → (V → ℂ)) (w : V → ℂ),
    modeCreProd u * modeAnn w =
      (-1 : ℂ) ^ (m + 1) • (modeAnn w * modeCreProd u) +
      ∑ k : Fin (m + 1), ((-1 : ℂ) ^ (m - k.1) * (star w ⬝ᵥ u k)) •
        modeCreProd (fun i : Fin m => u (k.succAbove i)) := by
  intro m
  induction m with
  | zero =>
    intro u w
    have h0 : modeCre (u 0) * modeAnn w =
        (star w ⬝ᵥ u 0) • (1 : Module.End ℂ (Fock V)) - modeAnn w * modeCre (u 0) :=
      eq_sub_of_add_eq' (modeAnn_modeCre_anticomm w (u 0))
    rw [Fin.sum_univ_one]
    change (modeCre (u 0) * 1) * modeAnn w =
      (-1 : ℂ) ^ 1 • (modeAnn w * (modeCre (u 0) * 1)) +
      ((-1 : ℂ) ^ (0 - 0) * (star w ⬝ᵥ u 0)) • (1 : Module.End ℂ (Fock V))
    simp only [mul_one, pow_one, neg_smul, one_smul, Nat.sub_self, pow_zero, one_mul]
    rw [h0]
    abel
  | succ m' ih =>
    intro u w
    have h0 : modeCre (u 0) * modeAnn w =
        (star w ⬝ᵥ u 0) • (1 : Module.End ℂ (Fock V)) - modeAnn w * modeCre (u 0) :=
      eq_sub_of_add_eq' (modeAnn_modeCre_anticomm w (u 0))
    have hrec : modeCreProd u = modeCre (u 0) * modeCreProd (fun i : Fin (m' + 1) => u i.succ) := rfl
    rw [hrec, mul_assoc, ih (fun i => u i.succ) w, mul_add, mul_smul_comm, ← mul_assoc, h0, sub_mul,
      smul_mul_assoc, one_mul, smul_sub, Finset.mul_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.succAbove_zero]
    have htail :
        ∑ k : Fin (m' + 1), modeCre (u 0) * (((-1 : ℂ) ^ (m' - k.1) * (star w ⬝ᵥ u k.succ)) •
          modeCreProd (fun i : Fin m' => u (k.succAbove i).succ)) =
        ∑ k : Fin (m' + 1), ((-1 : ℂ) ^ (m' + 1 - (k.1 + 1)) * (star w ⬝ᵥ u k.succ)) •
          modeCreProd (fun i : Fin (m' + 1) => u (k.succ.succAbove i)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, Nat.add_sub_add_right]
      congr 1
      have h0' : k.succ.succAbove 0 = 0 := by simp [Fin.succAbove]
      have hs' : ∀ i : Fin m', k.succ.succAbove i.succ = (k.succAbove i).succ := fun i => by
        simp [Fin.succAbove]
        split_ifs <;> rfl
      change modeCre (u 0) * modeCreProd (fun i : Fin m' => u (k.succAbove i).succ) =
        modeCre (u (k.succ.succAbove 0)) * modeCreProd (fun i : Fin m' => u (k.succ.succAbove i.succ))
      rw [h0']
      congr 1
      congr 1
      funext i
      rw [hs']
    rw [htail]
    have hpow : (-1 : ℂ) ^ (m' + 2) = -((-1 : ℂ) ^ (m' + 1)) := by rw [pow_succ]; ring
    have hsum_eq : ∑ k : Fin (m' + 1), ((-1 : ℂ) ^ (m' + 1 - (k.1 + 1)) * (star w ⬝ᵥ u k.succ)) •
          modeCreProd (fun i : Fin (m' + 1) => u (k.succ.succAbove i)) =
        ∑ k : Fin (m' + 1), ((-1 : ℂ) ^ (m' + 1 - (k.succ : ℕ)) * (star w ⬝ᵥ u k.succ)) •
          modeCreProd (fun i : Fin (m' + 1) => u (k.succ.succAbove i)) := by
      refine Finset.sum_congr rfl fun k _ => by rw [Fin.val_succ]
    rw [hsum_eq, hpow, neg_smul, smul_smul, mul_assoc]
    abel

private lemma modeCreProd_norm_le : ∀ {n : ℕ} (u : Fin n → (V → ℂ)),
    (∀ a, ∑ x, ‖u a x‖ ^ 2 ≤ 1) → ∀ ψ : Fock V, ‖modeCreProd u ψ‖ ≤ ‖ψ‖
  | 0, _, _, ψ => by simp [modeCreProd]
  | _ + 1, u, hu, ψ => by
    simp only [modeCreProd, Module.End.mul_apply]
    have h1 := modeCre_norm_le (u 0) (modeCreProd (fun i => u i.succ) ψ)
    have h2 : Real.sqrt (∑ x, ‖u 0 x‖ ^ 2) ≤ 1 := by
      calc Real.sqrt (∑ x, ‖u 0 x‖ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (hu 0)
        _ = 1 := Real.sqrt_one
    have h3 := modeCreProd_norm_le (fun i => u i.succ) (fun i => hu i.succ) ψ
    calc ‖modeCre (u 0) (modeCreProd (fun i => u i.succ) ψ)‖
        ≤ 1 * ‖modeCreProd (fun i => u i.succ) ψ‖ :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ ≤ ‖ψ‖ := by linarith

private lemma modeAnnProdRev_norm_le : ∀ {n : ℕ} (v : Fin n → (V → ℂ)),
    (∀ b, ∑ x, ‖v b x‖ ^ 2 ≤ 1) → ∀ ψ : Fock V, ‖modeAnnProdRev v ψ‖ ≤ ‖ψ‖
  | 0, _, _, ψ => by simp [modeAnnProdRev]
  | _ + 1, v, hv, ψ => by
    simp only [modeAnnProdRev, Module.End.mul_apply]
    have h1 := modeAnnProdRev_norm_le (fun i => v i.succ) (fun i => hv i.succ) (modeAnn (v 0) ψ)
    have h2 := modeAnn_norm_le (v 0) ψ
    have h3 : Real.sqrt (∑ x, ‖v 0 x‖ ^ 2) ≤ 1 := by
      calc Real.sqrt (∑ x, ‖v 0 x‖ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (hv 0)
        _ = 1 := Real.sqrt_one
    calc ‖modeAnnProdRev (fun i => v i.succ) (modeAnn (v 0) ψ)‖
        ≤ ‖modeAnn (v 0) ψ‖ := h1
      _ ≤ 1 * ‖ψ‖ := h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
      _ = ‖ψ‖ := one_mul _

private lemma adjoint_modeCreProd : ∀ {n : ℕ} (u : Fin n → (V → ℂ)),
    LinearMap.adjoint (modeCreProd u) = modeAnnProdRev u
  | 0, _ => by simp [modeCreProd, modeAnnProdRev]
  | _ + 1, u => by
    simp only [modeCreProd, modeAnnProdRev, end_adjoint_mul,
      modeAnn_eq_adjoint_modeCre, adjoint_modeCreProd]

private lemma trace_op_norm_le {ρ : Module.End ℂ (Fock V)} (hpos : ρ.IsPositive)
    (htr : LinearMap.trace ℂ (Fock V) ρ = 1) (A : Module.End ℂ (Fock V))
    (hA : ∀ ψ : Fock V, ‖A ψ‖ ≤ ‖ψ‖) :
    (LinearMap.trace ℂ (Fock V) (LinearMap.adjoint A * A * ρ)).re ≤ 1 := by
  let b := hpos.isSymmetric.eigenvectorBasis rfl
  let ev := hpos.isSymmetric.eigenvalues rfl
  have hev_sum : ∑ i, ev i = 1 := by
    have h1 := LinearMap.trace_eq_sum_inner ρ b
    rw [htr] at h1
    have h2 : ∑ i, ⟪b i, ρ (b i)⟫_ℂ = ((∑ i, ev i : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpos.isSymmetric.apply_eigenvectorBasis rfl i, inner_smul_right,
        inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp [ev]
    rw [h2] at h1
    exact_mod_cast h1.symm
  rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
  calc ∑ i, (⟪b i, (LinearMap.adjoint A * A * ρ) (b i)⟫_ℂ).re
      = ∑ i, ev i * ‖A (b i)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Module.End.mul_apply, hpos.isSymmetric.apply_eigenvectorBasis rfl i, map_smul,
          inner_smul_right, Module.End.mul_apply, LinearMap.adjoint_inner_right]
        simp only [RCLike.ofReal_eq_complex_ofReal, Complex.re_ofReal_mul]
        congr 1
        exact inner_self_eq_norm_sq (𝕜 := ℂ) (A (b i))
    _ ≤ ∑ i, ev i * 1 := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hpos.nonneg_eigenvalues rfl i)
        have hbi : ‖A (b i)‖ ≤ 1 := (hA (b i)).trans (le_of_eq (b.orthonormal.1 i))
        nlinarith [norm_nonneg (A (b i))]
    _ = 1 := by simp [hev_sum]

private lemma quad_gamma_one_sub_gamma_bound {γ : Matrix V V ℂ}
    (hγ0 : γ.PosSemidef) (hγ1 : (1 - γ).PosSemidef) (v : V → ℂ) :
    (star ((1 - γ) *ᵥ v) ⬝ᵥ γ *ᵥ ((1 - γ) *ᵥ v)).re ≤ (star v ⬝ᵥ (γ - γ * γ) *ᵥ v).re ∧
    (star (γ *ᵥ v) ⬝ᵥ (1 - γ) *ᵥ (γ *ᵥ v)).re ≤ (star v ⬝ᵥ (γ - γ * γ) *ᵥ v).re := by
  have hγh : γᴴ = γ := hγ0.isHermitian.eq
  have h1γh : (1 - γ)ᴴ = 1 - γ := hγ1.isHermitian.eq
  have hdiff1 : (γ - γ * γ) - (1 - γ) * γ * (1 - γ) = γ * (1 - γ) * γ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, Matrix.mul_assoc]
    exact sub_sub_cancel _ _
  have hdiff2 : (γ - γ * γ) - γ * (1 - γ) * γ = (1 - γ) * γ * (1 - γ) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, Matrix.mul_assoc]
  have hpsd1 : (γ * (1 - γ) * γ).PosSemidef := by
    have h := hγ1.conjTranspose_mul_mul_same γ
    rwa [hγh] at h
  have hpsd2 : ((1 - γ) * γ * (1 - γ)).PosSemidef := by
    have h := hγ0.conjTranspose_mul_mul_same (1 - γ)
    rwa [h1γh] at h
  have hnn1 : 0 ≤ (star v ⬝ᵥ (γ * (1 - γ) * γ) *ᵥ v).re := by
    simpa using hpsd1.re_dotProduct_nonneg v
  have hnn2 : 0 ≤ (star v ⬝ᵥ ((1 - γ) * γ * (1 - γ)) *ᵥ v).re := by
    simpa using hpsd2.re_dotProduct_nonneg v
  have heq1 : star ((1 - γ) *ᵥ v) ⬝ᵥ γ *ᵥ ((1 - γ) *ᵥ v) =
      star v ⬝ᵥ ((1 - γ) * γ * (1 - γ)) *ᵥ v := by
    rw [Matrix.star_mulVec, h1γh, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
  have heq2 : star (γ *ᵥ v) ⬝ᵥ (1 - γ) *ᵥ (γ *ᵥ v) =
      star v ⬝ᵥ (γ * (1 - γ) * γ) *ᵥ v := by
    rw [Matrix.star_mulVec, hγh, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
  rw [heq1, heq2]
  constructor
  · rw [← hdiff1, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hnn1
    linarith
  · rw [← hdiff2, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hnn2
    linarith

/-- **Approximate Wick's Theorem for arbitrary states on `Fock V`:** -/
private lemma approx_wick_mode {ρ : Module.End ℂ (Fock V)} (hpos : ρ.IsPositive)
    (htr : LinearMap.trace ℂ (Fock V) ρ = 1) :
    ∀ {n : ℕ} (u v : Fin n → (V → ℂ)),
      (∀ a, ∑ x, ‖u a x‖ ^ 2 ≤ 1) → (∀ b, ∑ x, ‖v b x‖ ^ 2 ≤ 1) →
      ‖LinearMap.trace ℂ (Fock V) (modeCreProd u * modeAnnProdRev v * ρ) -
        (Matrix.of fun a b : Fin n => star (v b) ⬝ᵥ (oneRDM ρ) *ᵥ u a).det‖ ≤
        (2 * (Nat.factorial n : ℝ)) *
          ∑ b : Fin n, Real.sqrt (star (v b) ⬝ᵥ (oneRDM ρ - oneRDM ρ * oneRDM ρ) *ᵥ v b).re := by
  have hγ0 : (oneRDM ρ).PosSemidef := oneRDM_posSemidef hpos
  have hγ1 : (1 - oneRDM ρ).PosSemidef := one_sub_oneRDM_posSemidef hpos htr
  intro n
  induction n with
  | zero =>
    intro u v _ _
    simp [modeCreProd, modeAnnProdRev, htr]
  | succ m ih =>
    intro u v hu hv
    let γ := oneRDM ρ
    let v1 : V → ℂ := γ *ᵥ v 0
    let v0 : V → ℂ := (1 - γ) *ᵥ v 0
    have hv_split : v 0 = v1 + v0 := by
      dsimp only [v1, v0]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    have hmode_split : modeAnn (v 0) = modeAnn v1 + modeAnn v0 := by
      unfold modeAnn
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hv_split, Pi.add_apply, star_add, add_smul]
    let X : Module.End ℂ (Fock V) := modeCreProd u * modeAnnProdRev (fun i => v i.succ)
    have hX_norm : ∀ ψ, ‖X ψ‖ ≤ ‖ψ‖ := fun ψ => by
      dsimp only [X]
      rw [Module.End.mul_apply]
      exact (modeCreProd_norm_le u hu _).trans (modeAnnProdRev_norm_le _ (fun i => hv i.succ) ψ)
    have hXadj_norm : ∀ ψ, ‖LinearMap.adjoint X ψ‖ ≤ ‖ψ‖ := fun ψ => by
      dsimp only [X]
      rw [end_adjoint_mul, adjoint_modeCreProd]
      have hadj : LinearMap.adjoint (modeAnnProdRev (fun i : Fin m => v i.succ)) =
          modeCreProd (fun i : Fin m => v i.succ) := by
        rw [← adjoint_modeCreProd, LinearMap.adjoint_adjoint]
      rw [hadj, Module.End.mul_apply]
      exact (modeCreProd_norm_le _ (fun i => hv i.succ) _).trans (modeAnnProdRev_norm_le u hu ψ)
    have hmove : X * modeAnn v1 =
        (-1 : ℂ) ^ (2 * m + 1) • (modeAnn v1 * X) +
        ∑ k : Fin (m + 1), ((-1 : ℂ) ^ k.1 * (star v1 ⬝ᵥ u k)) •
          (modeCreProd (fun i : Fin m => u (k.succAbove i)) * modeAnnProdRev (fun i => v i.succ)) := by
      dsimp only [X]
      rw [mul_assoc, modeAnnProdRev_mul_modeAnn, mul_smul_comm, ← mul_assoc, modeCreProd_mul_modeAnn_succ,
        add_mul, smul_mul_assoc, Finset.sum_mul, smul_add, Finset.smul_sum]
      congr 1
      · rw [smul_smul, ← pow_add, mul_assoc]
        congr 2; omega
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_mul_assoc, smul_smul]
        congr 1
        have h1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - k.1) = (-1 : ℂ) ^ k.1 := by
          have hk : k.1 ≤ m := Nat.le_of_lt_succ k.2
          have h2 : (-1 : ℂ) ^ (m - k.1) * (-1 : ℂ) ^ k.1 = (-1 : ℂ) ^ m := by
            rw [← pow_add, Nat.sub_add_cancel hk]
          have h3 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          have hkk : (-1 : ℂ) ^ k.1 * (-1 : ℂ) ^ k.1 = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - k.1)
              = (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - k.1) * ((-1 : ℂ) ^ k.1 * (-1 : ℂ) ^ k.1) := by rw [hkk, mul_one]
            _ = ((-1 : ℂ) ^ m * ((-1 : ℂ) ^ (m - k.1) * (-1 : ℂ) ^ k.1)) * (-1 : ℂ) ^ k.1 := by ring
            _ = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (-1 : ℂ) ^ k.1 := by rw [h2]
            _ = (-1 : ℂ) ^ k.1 := by rw [h3, one_mul]
        rw [← mul_assoc, h1]
    have hv1_dot : ∀ k, star v1 ⬝ᵥ u k = star (v 0) ⬝ᵥ γ *ᵥ u k := fun k => by
      dsimp only [v1]
      rw [Matrix.star_mulVec, hγ0.isHermitian.eq, Matrix.dotProduct_mulVec]
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun a b => star (v b) ⬝ᵥ γ *ᵥ u a
    have hdet : M.det = ∑ k : Fin (m + 1), ((-1 : ℂ) ^ k.1 * (star (v 0) ⬝ᵥ γ *ᵥ u k)) *
        (Matrix.of fun a b : Fin m => star (v b.succ) ⬝ᵥ γ *ᵥ u (k.succAbove a)).det := by
      rw [Matrix.det_succ_column_zero M]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : M.submatrix k.succAbove Fin.succ =
          Matrix.of fun a b : Fin m => star (v b.succ) ⬝ᵥ γ *ᵥ u (k.succAbove a) := rfl
      rw [hsub]
      simp only [M, Matrix.of_apply]
    have htrace_split :
        LinearMap.trace ℂ (Fock V) (modeCreProd u * modeAnnProdRev v * ρ) - M.det =
        LinearMap.trace ℂ (Fock V) (X * modeAnn v0 * ρ) +
        (-1 : ℂ) ^ (2 * m + 1) * LinearMap.trace ℂ (Fock V) (modeAnn v1 * X * ρ) +
        ∑ k : Fin (m + 1), ((-1 : ℂ) ^ k.1 * (star (v 0) ⬝ᵥ γ *ᵥ u k)) *
          (LinearMap.trace ℂ (Fock V)
              (modeCreProd (fun i : Fin m => u (k.succAbove i)) *
                modeAnnProdRev (fun i => v i.succ) * ρ) -
            (Matrix.of fun a b : Fin m => star (v b.succ) ⬝ᵥ γ *ᵥ u (k.succAbove a)).det) := by
      have hlhs : modeCreProd u * modeAnnProdRev v = X * modeAnn v1 + X * modeAnn v0 := by
        dsimp only [X, modeAnnProdRev]
        rw [← mul_assoc, hmode_split, mul_add]
      rw [hlhs, hmove, add_mul, add_mul, map_add, map_add, smul_mul_assoc, LinearMap.map_smul,
        smul_eq_mul, Finset.sum_mul, map_sum, hdet]
      simp only [smul_mul_assoc, LinearMap.map_smul, smul_eq_mul, hv1_dot, mul_sub,
        Finset.sum_sub_distrib]
      ring
    have hqbd := quad_gamma_one_sub_gamma_bound hγ0 hγ1 (v 0)
    have hright : ‖LinearMap.trace ℂ (Fock V) (X * modeAnn v0 * ρ)‖ ≤
        Real.sqrt (star (v 0) ⬝ᵥ (γ - γ * γ) *ᵥ v 0).re := by
      have hcs := trace_cauchy_schwarz hpos X (modeAnn v0)
      have hX1 : (LinearMap.trace ℂ (Fock V) (X * LinearMap.adjoint X * ρ)).re ≤ 1 := by
        have h := trace_op_norm_le hpos htr (LinearMap.adjoint X) hXadj_norm
        rwa [LinearMap.adjoint_adjoint] at h
      have hv0_eq : (LinearMap.trace ℂ (Fock V) (LinearMap.adjoint (modeAnn v0) * modeAnn v0 * ρ)).re =
          (star v0 ⬝ᵥ γ *ᵥ v0).re := by
        rw [modeCre_eq_adjoint_modeAnn, trace_modeCre_modeAnn]
      rw [hv0_eq] at hcs
      calc _ ≤ Real.sqrt 1 * Real.sqrt (star v0 ⬝ᵥ γ *ᵥ v0).re :=
            hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hX1) (Real.sqrt_nonneg _))
        _ ≤ Real.sqrt (star (v 0) ⬝ᵥ (γ - γ * γ) *ᵥ v 0).re := by
            rw [Real.sqrt_one, one_mul]; exact Real.sqrt_le_sqrt hqbd.1
    have hleft : ‖(-1 : ℂ) ^ (2 * m + 1) * LinearMap.trace ℂ (Fock V) (modeAnn v1 * X * ρ)‖ ≤
        Real.sqrt (star (v 0) ⬝ᵥ (γ - γ * γ) *ᵥ v 0).re := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hcs := trace_cauchy_schwarz hpos (modeAnn v1) X
      have hX1 : (LinearMap.trace ℂ (Fock V) (LinearMap.adjoint X * X * ρ)).re ≤ 1 :=
        trace_op_norm_le hpos htr X hX_norm
      have hv1_eq : (LinearMap.trace ℂ (Fock V) (modeAnn v1 * LinearMap.adjoint (modeAnn v1) * ρ)).re =
          (star v1 ⬝ᵥ (1 - γ) *ᵥ v1).re := by
        rw [modeCre_eq_adjoint_modeAnn, trace_modeAnn_modeCre ρ htr]
      rw [hv1_eq] at hcs
      calc _ ≤ Real.sqrt (star v1 ⬝ᵥ (1 - γ) *ᵥ v1).re * Real.sqrt 1 :=
            hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hX1) (Real.sqrt_nonneg _))
        _ ≤ Real.sqrt (star (v 0) ⬝ᵥ (γ - γ * γ) *ᵥ v 0).re := by
            rw [Real.sqrt_one, mul_one]; exact Real.sqrt_le_sqrt hqbd.2
    have hcoeff : ∀ k : Fin (m + 1), ‖(-1 : ℂ) ^ k.1 * (star (v 0) ⬝ᵥ γ *ᵥ u k)‖ ≤ 1 := fun k => by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← trace_modeCre_modeAnn]
      have hcs := trace_cauchy_schwarz hpos (modeCre (u k)) (modeAnn (v 0))
      have h1 : (LinearMap.trace ℂ (Fock V) (modeCre (u k) * LinearMap.adjoint (modeCre (u k)) * ρ)).re ≤ 1 := by
        have h := trace_op_norm_le hpos htr (LinearMap.adjoint (modeCre (u k))) (fun ψ => by
          rw [modeAnn_eq_adjoint_modeCre]
          have := modeAnn_norm_le (u k) ψ
          have hsq : Real.sqrt (∑ x, ‖u k x‖ ^ 2) ≤ 1 := by
            calc Real.sqrt (∑ x, ‖u k x‖ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (hu k)
              _ = 1 := Real.sqrt_one
          exact this.trans (by nlinarith [norm_nonneg ψ]))
        rwa [LinearMap.adjoint_adjoint] at h
      have h2 : (LinearMap.trace ℂ (Fock V) (LinearMap.adjoint (modeAnn (v 0)) * modeAnn (v 0) * ρ)).re ≤ 1 :=
        trace_op_norm_le hpos htr (modeAnn (v 0)) (fun ψ => by
          have := modeAnn_norm_le (v 0) ψ
          have hsq : Real.sqrt (∑ x, ‖v 0 x‖ ^ 2) ≤ 1 := by
            calc Real.sqrt (∑ x, ‖v 0 x‖ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (hv 0)
              _ = 1 := Real.sqrt_one
          exact this.trans (by nlinarith [norm_nonneg ψ]))
      calc _ ≤ Real.sqrt 1 * Real.sqrt 1 :=
            hcs.trans (mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = 1 := by norm_num
    rw [htrace_split]
    have htri :
        ‖LinearMap.trace ℂ (Fock V) (X * modeAnn v0 * ρ) +
          (-1 : ℂ) ^ (2 * m + 1) * LinearMap.trace ℂ (Fock V) (modeAnn v1 * X * ρ) +
          ∑ k : Fin (m + 1), ((-1 : ℂ) ^ k.1 * (star (v 0) ⬝ᵥ γ *ᵥ u k)) *
            (LinearMap.trace ℂ (Fock V)
                (modeCreProd (fun i : Fin m => u (k.succAbove i)) *
                  modeAnnProdRev (fun i => v i.succ) * ρ) -
              (Matrix.of fun a b : Fin m => star (v b.succ) ⬝ᵥ γ *ᵥ u (k.succAbove a)).det)‖ ≤
        ‖LinearMap.trace ℂ (Fock V) (X * modeAnn v0 * ρ)‖ +
          ‖(-1 : ℂ) ^ (2 * m + 1) * LinearMap.trace ℂ (Fock V) (modeAnn v1 * X * ρ)‖ +
          ∑ k : Fin (m + 1), ‖((-1 : ℂ) ^ k.1 * (star (v 0) ⬝ᵥ γ *ᵥ u k)) *
            (LinearMap.trace ℂ (Fock V)
                (modeCreProd (fun i : Fin m => u (k.succAbove i)) *
                  modeAnnProdRev (fun i => v i.succ) * ρ) -
              (Matrix.of fun a b : Fin m => star (v b.succ) ⬝ᵥ γ *ᵥ u (k.succAbove a)).det)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sum_le Finset.univ _))
    have hsum_bd : ∑ k : Fin (m + 1),
        ‖((-1 : ℂ) ^ k.1 * (star (v 0) ⬝ᵥ γ *ᵥ u k)) *
          (LinearMap.trace ℂ (Fock V)
              (modeCreProd (fun i : Fin m => u (k.succAbove i)) *
                modeAnnProdRev (fun i => v i.succ) * ρ) -
            (Matrix.of fun a b : Fin m => star (v b.succ) ⬝ᵥ γ *ᵥ u (k.succAbove a)).det)‖ ≤
        ((m + 1 : ℕ) : ℝ) * ((2 * (Nat.factorial m : ℝ)) *
          ∑ b : Fin m, Real.sqrt (star (v b.succ) ⬝ᵥ (γ - γ * γ) *ᵥ v b.succ).re) := by
      calc _ ≤ ∑ k : Fin (m + 1), (2 * (Nat.factorial m : ℝ)) *
              ∑ b : Fin m, Real.sqrt (star (v b.succ) ⬝ᵥ (γ - γ * γ) *ᵥ v b.succ).re := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul]
            calc _ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right (hcoeff k) (norm_nonneg _)
              _ = ‖_‖ := one_mul _
              _ ≤ _ := ih (fun i => u (k.succAbove i)) (fun i => v i.succ)
                  (fun i => hu _) (fun i => hv _)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    conv_rhs => rw [Fin.sum_univ_succ, mul_add]
    have hfac : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h1le : (1 : ℝ) ≤ (Nat.factorial (m + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (m + 1)
    have hrt0 : 0 ≤ Real.sqrt (star (v 0) ⬝ᵥ (γ - γ * γ) *ᵥ v 0).re := Real.sqrt_nonneg _
    have hcoeff0 : 2 * Real.sqrt (star (v 0) ⬝ᵥ (γ - γ * γ) *ᵥ v 0).re ≤
        2 * (Nat.factorial (m + 1) : ℝ) * Real.sqrt (star (v 0) ⬝ᵥ (γ - γ * γ) *ᵥ v 0).re := by
      nlinarith
    rw [hfac] at hcoeff0 ⊢
    linarith

/-! ### Unitary Basis Change on `Fock V` and Quasi-Free Bernoulli State `qfState G` -/

/-- Column `k` of a unitary matrix `U : Matrix.unitaryGroup V ℂ`. -/
private def unitCol (U : Matrix.unitaryGroup V ℂ) (k : V) : V → ℂ :=
  fun x => (U : Matrix V V ℂ) x k

private lemma unitCol_orthonormal (U : Matrix.unitaryGroup V ℂ) (j k : V) :
    star (unitCol U j) ⬝ᵥ unitCol U k = if j = k then 1 else 0 := by
  have hU : (U : Matrix V V ℂ)ᴴ * (U : Matrix V V ℂ) = 1 := Unitary.coe_star_mul_self U
  have hjk := congrFun (congrFun hU j) k
  simpa [unitCol, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hjk

/-- Sorted list of elements of `S : Finset V` in `Fintype.equivFin V` order. -/
private def sortedList (S : Finset V) : List V :=
  (List.finRange (Fintype.card V)).filterMap fun i =>
    if (Fintype.equivFin V).symm i ∈ S then some ((Fintype.equivFin V).symm i) else none

private lemma mem_sortedList {S : Finset V} {x : V} : x ∈ sortedList S ↔ x ∈ S := by
  unfold sortedList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, _, hi⟩
    split_ifs at hi with hmem
    · cases hi; exact hmem
  · intro hx
    refine ⟨Fintype.equivFin V x, List.mem_finRange _, ?_⟩
    simp [hx]

private lemma sortedList_pairwise (S : Finset V) :
    (sortedList S).Pairwise fun a b => Fintype.equivFin V a < Fintype.equivFin V b := by
  unfold sortedList
  have hfr : (List.finRange (Fintype.card V)).Pairwise (· < ·) := List.pairwise_lt_finRange _
  have haux : ∀ l : List (Fin (Fintype.card V)), l.Pairwise (· < ·) →
      (l.filterMap fun i =>
        if (Fintype.equivFin V).symm i ∈ S then some ((Fintype.equivFin V).symm i) else none).Pairwise
        fun a b => Fintype.equivFin V a < Fintype.equivFin V b := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.pairwise_cons] at hl
      simp only [List.filterMap_cons]
      split_ifs with ha
      · rw [List.pairwise_cons]
        refine ⟨fun b hb => ?_, ih hl.2⟩
        rw [List.mem_filterMap] at hb
        rcases hb with ⟨j, hj, hjb⟩
        split_ifs at hjb with hjm
        · cases hjb
          simpa using hl.1 j hj
      · exact ih hl.2
  exact haux _ hfr

private lemma sortedList_nodup (S : Finset V) : (sortedList S).Nodup :=
  (sortedList_pairwise S).imp fun h => ne_of_lt h ∘ congrArg (Fintype.equivFin V)

private lemma sortedList_toFinset (S : Finset V) : (sortedList S).toFinset = S := by
  ext x; simp [mem_sortedList]

private lemma sortedList_eq_of_perm {l₁ l₂ : List V}
    (h₁ : l₁.Pairwise fun a b => Fintype.equivFin V a < Fintype.equivFin V b)
    (h₂ : l₂.Pairwise fun a b => Fintype.equivFin V a < Fintype.equivFin V b)
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t => exact absurd ((hmem b).mpr (List.mem_cons_self ..)) (by simp)
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (List.mem_cons_self ..)) (by simp)
    | cons b t₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        by_contra hne
        have ha2 : a ∈ t₂ := by
          have := (hmem a).mp (List.mem_cons_self ..)
          rcases List.mem_cons.mp this with rfl | h
          · exact absurd rfl hne
          · exact h
        have hb1 : b ∈ t₁ := by
          have := (hmem b).mpr (List.mem_cons_self ..)
          rcases List.mem_cons.mp this with rfl | h
          · exact absurd rfl hne
          · exact h
        exact lt_asymm (h₁.1 b hb1) (h₂.1 a ha2)
      subst hab
      congr 1
      refine ih h₁.2 h₂.2 fun x => ?_
      have ha1 : a ∉ t₁ := fun h => lt_irrefl _ (h₁.1 a h)
      have ha2 : a ∉ t₂ := fun h => lt_irrefl _ (h₂.1 a h)
      constructor
      · intro hx
        have hne : x ≠ a := fun h => ha1 (h ▸ hx)
        rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | h
        · exact absurd rfl hne
        · exact h
      · intro hx
        have hne : x ≠ a := fun h => ha2 (h ▸ hx)
        rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | h
        · exact absurd rfl hne
        · exact h

/-- Product of mode creation operators along a list of indices. -/
private def creList (U : Matrix.unitaryGroup V ℂ) : List V → Module.End ℂ (Fock V)
  | [] => 1
  | k :: ks => modeCre (unitCol U k) * creList U ks

private lemma modeCre_mul_self (u : V → ℂ) : modeCre u * modeCre u = 0 := by
  have h := modeCre_anticomm u u
  have h2 : (2 : ℂ) • (modeCre u * modeCre u) = 0 := by
    rw [two_smul]; exact h
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp h2).resolve_left h2ne

private lemma creList_mul_mem (U : Matrix.unitaryGroup V ℂ) (k : V) :
    ∀ l : List V, k ∈ l → modeCre (unitCol U k) * creList U l = 0
  | [], h => by simp at h
  | a :: t, h => by
    simp only [creList]
    rcases List.mem_cons.mp h with rfl | ht
    · rw [← mul_assoc, modeCre_mul_self, zero_mul]
    · have ha : modeCre (unitCol U k) * modeCre (unitCol U a) =
          -(modeCre (unitCol U a) * modeCre (unitCol U k)) :=
        eq_neg_of_add_eq_zero_left (modeCre_anticomm _ _)
      rw [← mul_assoc, ha, neg_mul, mul_assoc, creList_mul_mem U k t ht, mul_zero, neg_zero]

private def insertSorted (k : V) : List V → List V
  | [] => [k]
  | a :: t => if Fintype.equivFin V k < Fintype.equivFin V a then k :: a :: t else a :: insertSorted k t

private lemma mem_insertSorted (k x : V) : ∀ l : List V, x ∈ insertSorted k l ↔ x = k ∨ x ∈ l
  | [] => by simp [insertSorted]
  | a :: t => by
    unfold insertSorted
    split_ifs
    · simp
    · simp only [List.mem_cons, mem_insertSorted k x t]; tauto

private lemma insertSorted_pairwise (k : V) : ∀ {l : List V},
    (l.Pairwise fun a b => Fintype.equivFin V a < Fintype.equivFin V b) → k ∉ l →
    (insertSorted k l).Pairwise fun a b => Fintype.equivFin V a < Fintype.equivFin V b
  | [], _, _ => by simp [insertSorted]
  | a :: t, hl, hkn => by
    rw [List.pairwise_cons] at hl
    unfold insertSorted
    split_ifs with hlt
    · rw [List.pairwise_cons]
      refine ⟨fun b hb => ?_, List.pairwise_cons.mpr hl⟩
      rcases List.mem_cons.mp hb with rfl | hbt
      · exact hlt
      · exact lt_trans hlt (hl.1 b hbt)
    · have hne : k ≠ a := fun h => hkn (h ▸ List.mem_cons_self ..)
      have hgt : Fintype.equivFin V a < Fintype.equivFin V k :=
        lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne ((Fintype.equivFin V).injective h.symm))
      rw [List.pairwise_cons]
      refine ⟨fun b hb => ?_, insertSorted_pairwise k hl.2 (fun h => hkn (List.mem_cons_of_mem a h))⟩
      rcases (mem_insertSorted k b t).mp hb with rfl | hbt
      · exact hgt
      · exact hl.1 b hbt

private lemma creList_insertSorted (U : Matrix.unitaryGroup V ℂ) (k : V) :
    ∀ {l : List V}, (l.Pairwise fun a b => Fintype.equivFin V a < Fintype.equivFin V b) → k ∉ l →
      modeCre (unitCol U k) * creList U l =
        ((∏ j ∈ l.toFinset, orbSign j k : ℝ) : ℂ) • creList U (insertSorted k l)
  | [], _, _ => by simp [creList, insertSorted]
  | a :: t, hl, hkn => by
    rw [List.pairwise_cons] at hl
    have hat : a ∉ t := fun h => lt_irrefl _ (hl.1 a h)
    have hkt : k ∉ t := fun h => hkn (List.mem_cons_of_mem a h)
    have htoF : (a :: t).toFinset = insert a t.toFinset := by simp
    have haF : a ∉ t.toFinset := by simpa using hat
    rw [htoF, Finset.prod_insert haF, Complex.ofReal_mul]
    unfold insertSorted creList
    split_ifs with hlt
    · have horb : orbSign a k = 1 := by unfold orbSign; rw [ite_eq_right (not_lt.mpr hlt.le)]
      have ht_orb : ∀ j ∈ t.toFinset, orbSign j k = 1 := fun j hj => by
        have hjt : j ∈ t := List.mem_toFinset.mp hj
        unfold orbSign
        rw [ite_eq_right (not_lt.mpr (lt_trans hlt (hl.1 j hjt)).le)]
      rw [horb, Finset.prod_eq_one ht_orb, Complex.ofReal_one, one_mul, one_smul]
      rfl
    · have hne : k ≠ a := fun h => hkn (h ▸ List.mem_cons_self ..)
      have hgt : Fintype.equivFin V a < Fintype.equivFin V k :=
        lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne ((Fintype.equivFin V).injective h.symm))
      have horb : orbSign a k = -1 := by unfold orbSign; rw [ite_eq_left hgt]
      have ha_comm : modeCre (unitCol U k) * modeCre (unitCol U a) =
          -(modeCre (unitCol U a) * modeCre (unitCol U k)) :=
        eq_neg_of_add_eq_zero_left (modeCre_anticomm _ _)
      rw [← mul_assoc, ha_comm, neg_mul, mul_assoc, creList_insertSorted U k hl.2 hkt,
        mul_smul_comm, ← neg_smul, horb, Complex.ofReal_neg, Complex.ofReal_one]
      simp [creList]

private lemma modeAnn_vac (u : V → ℂ) : modeAnn u (EuclideanSpace.single ∅ (1 : ℂ)) = 0 := by
  unfold modeAnn
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [LinearMap.smul_apply]
  suffices annihilate x (EuclideanSpace.single ∅ (1 : ℂ)) = 0 by rw [this, smul_zero]
  ext S
  rw [annihilate_apply']
  split_ifs
  · rfl
  · have hne : insert x S ≠ ∅ := Finset.insert_ne_empty x S
    simp [PiLp.single_apply, hne]

private lemma modeAnn_creList_notMem (U : Matrix.unitaryGroup V ℂ) (k : V) :
    ∀ {l : List V}, k ∉ l →
      modeAnn (unitCol U k) (creList U l (EuclideanSpace.single ∅ (1 : ℂ))) = 0
  | [], _ => by simpa [creList] using modeAnn_vac (unitCol U k)
  | a :: t, hkn => by
    have hka : k ≠ a := fun h => hkn (h ▸ List.mem_cons_self ..)
    have hkt : k ∉ t := fun h => hkn (List.mem_cons_of_mem a h)
    have hcomm : modeAnn (unitCol U k) * modeCre (unitCol U a) =
        -(modeCre (unitCol U a) * modeAnn (unitCol U k)) := by
      have h := modeAnn_modeCre_anticomm (unitCol U k) (unitCol U a)
      rw [unitCol_orthonormal U k a, ite_eq_right hka, zero_smul] at h
      exact eq_neg_of_add_eq_zero_left h
    simp only [creList]
    rw [← Module.End.mul_apply, ← mul_assoc, hcomm, neg_mul, mul_assoc, LinearMap.neg_apply,
      Module.End.mul_apply, Module.End.mul_apply, modeAnn_creList_notMem U k hkt, map_zero, neg_zero]

private def basisUnitVec (U : Matrix.unitaryGroup V ℂ) (S : Finset V) : Fock V :=
  creList U (sortedList S) (EuclideanSpace.single ∅ (1 : ℂ))

private lemma modeCre_basisUnitVec (U : Matrix.unitaryGroup V ℂ) (k : V) (S : Finset V) :
    modeCre (unitCol U k) (basisUnitVec U S) =
      if k ∈ S then 0 else (jwSign k S : ℂ) • basisUnitVec U (insert k S) := by
  unfold basisUnitVec
  rw [← Module.End.mul_apply]
  by_cases hk : k ∈ S
  · rw [ite_eq_left hk, creList_mul_mem U k (sortedList S) (mem_sortedList.mpr hk), LinearMap.zero_apply]
  · rw [ite_eq_right hk, creList_insertSorted U k (sortedList_pairwise S) (by simpa [mem_sortedList] using hk),
      sortedList_toFinset]
    have hsort : insertSorted k (sortedList S) = sortedList (insert k S) :=
      sortedList_eq_of_perm
        (insertSorted_pairwise k (sortedList_pairwise S) (by simpa [mem_sortedList] using hk))
        (sortedList_pairwise (insert k S))
        (fun x => by simp [mem_insertSorted, mem_sortedList])
    rw [hsort]
    rfl

private lemma modeAnn_basisUnitVec (U : Matrix.unitaryGroup V ℂ) (k : V) (S : Finset V) :
    modeAnn (unitCol U k) (basisUnitVec U S) =
      if k ∈ S then (jwSign k (S.erase k) : ℂ) • basisUnitVec U (S.erase k) else 0 := by
  by_cases hk : k ∈ S
  · rw [ite_eq_left hk]
    have hnot : k ∉ S.erase k := Finset.notMem_erase k S
    have hins : insert k (S.erase k) = S := Finset.insert_erase hk
    have hcre := modeCre_basisUnitVec U k (S.erase k)
    rw [ite_eq_right hnot, hins] at hcre
    have hsq : (jwSign k (S.erase k) : ℂ) * (jwSign k (S.erase k) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, jwSign_sq', Complex.ofReal_one]
    have hS : basisUnitVec U S = (jwSign k (S.erase k) : ℂ) • modeCre (unitCol U k) (basisUnitVec U (S.erase k)) := by
      rw [hcre, smul_smul, hsq, one_smul]
    rw [hS, map_smul, ← Module.End.mul_apply]
    have hcomm : modeAnn (unitCol U k) * modeCre (unitCol U k) =
        (1 : Module.End ℂ (Fock V)) - modeCre (unitCol U k) * modeAnn (unitCol U k) := by
      have h := modeAnn_modeCre_anticomm (unitCol U k) (unitCol U k)
      rw [unitCol_orthonormal U k k, ite_eq_left rfl, one_smul] at h
      exact eq_sub_of_add_eq h
    rw [hcomm, LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply]
    have hzero : modeAnn (unitCol U k) (basisUnitVec U (S.erase k)) = 0 :=
      modeAnn_creList_notMem U k (by simpa [mem_sortedList] using hnot)
    rw [hzero, map_zero, sub_zero]
  · rw [ite_eq_right hk]
    exact modeAnn_creList_notMem U k (by simpa [mem_sortedList] using hk)

private lemma basisUnitVec_inner (U : Matrix.unitaryGroup V ℂ) :
    ∀ (S T : Finset V), ⟪basisUnitVec U S, basisUnitVec U T⟫_ℂ = if S = T then 1 else 0 := by
  intro S
  induction hn : S.card generalizing S with
  | zero =>
    intro T
    have hSe : S = ∅ := Finset.card_eq_zero.mp hn
    subst hSe
    by_cases hT : T = ∅
    · subst hT
      rw [ite_eq_left rfl]
      have h1 : basisUnitVec U ∅ = EuclideanSpace.single ∅ (1 : ℂ) := by
        unfold basisUnitVec
        have hnil : sortedList (∅ : Finset V) = [] := by
          unfold sortedList; simp
        rw [hnil]; simp [creList]
      rw [h1, EuclideanSpace.inner_single_left]; simp
    · rw [ite_eq_right (Ne.symm hT)]
      obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      have hcre := modeCre_basisUnitVec U k (T.erase k)
      rw [ite_eq_right (Finset.notMem_erase k T), Finset.insert_erase hk] at hcre
      have hsq : (jwSign k (T.erase k) : ℂ) * (jwSign k (T.erase k) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, jwSign_sq', Complex.ofReal_one]
      have hTeq : basisUnitVec U T = (jwSign k (T.erase k) : ℂ) • modeCre (unitCol U k) (basisUnitVec U (T.erase k)) := by
        rw [hcre, smul_smul, hsq, one_smul]
      rw [hTeq, inner_smul_right, ← modeCre_eq_adjoint_modeAnn, LinearMap.adjoint_inner_right,
        modeAnn_basisUnitVec U k ∅, ite_eq_right (Finset.notMem_empty k), inner_zero_left, mul_zero]
  | succ m ih =>
    intro T
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hcre := modeCre_basisUnitVec U k (S.erase k)
    rw [ite_eq_right (Finset.notMem_erase k S), Finset.insert_erase hk] at hcre
    have hsq : (jwSign k (S.erase k) : ℂ) * (jwSign k (S.erase k) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, jwSign_sq', Complex.ofReal_one]
    have hSeq : basisUnitVec U S = (jwSign k (S.erase k) : ℂ) • modeCre (unitCol U k) (basisUnitVec U (S.erase k)) := by
      rw [hcre, smul_smul, hsq, one_smul]
    rw [hSeq, inner_smul_left, ← modeCre_eq_adjoint_modeAnn, LinearMap.adjoint_inner_left,
      modeAnn_basisUnitVec U k T]
    by_cases hkT : k ∈ T
    · rw [ite_eq_left hkT, inner_smul_right, ih (S.erase k) (by rw [Finset.card_erase_of_mem hk]; omega) (T.erase k)]
      by_cases hST : S = T
      · subst hST
        rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, Complex.conj_ofReal, hsq]
      · have hne : S.erase k ≠ T.erase k := fun h => hST (by rw [← Finset.insert_erase hk, ← Finset.insert_erase hkT, h])
        rw [ite_eq_right hne, ite_eq_right hST, mul_zero, mul_zero]
    · have hST : S ≠ T := fun h => hkT (h ▸ hk)
      rw [ite_eq_right hkT, ite_eq_right hST, inner_zero_right, mul_zero]

/-- Unitary basis-change operator `Γ(U)` on `Fock V` mapping `|S⟩ ↦ basisUnitVec U S`. -/
private def basisUnit (U : Matrix.unitaryGroup V ℂ) : Module.End ℂ (Fock V) where
  toFun ψ := ∑ S : Finset V, (ψ S) • basisUnitVec U S
  map_add' ψ χ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => add_smul (ψ S) (χ S) (basisUnitVec U S)
  map_smul' c ψ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [smul_smul]

private lemma basisUnit_single (U : Matrix.unitaryGroup V ℂ) (S : Finset V) :
    basisUnit U (EuclideanSpace.single S (1 : ℂ)) = basisUnitVec U S := by
  change ∑ T : Finset V, ((EuclideanSpace.single S (1 : ℂ) : Fock V) T) • basisUnitVec U T = _
  rw [Finset.sum_eq_single S]
  · simp [PiLp.single_apply]
  · intro T _ hTS; simp [PiLp.single_apply, hTS]
  · intro h; exact absurd (Finset.mem_univ S) h

private lemma basisUnit_inner (U : Matrix.unitaryGroup V ℂ) (ψ χ : Fock V) :
    ⟪basisUnit U ψ, basisUnit U χ⟫_ℂ = ⟪ψ, χ⟫_ℂ := by
  change ⟪∑ S, (ψ S) • basisUnitVec U S, ∑ T, (χ T) • basisUnitVec U T⟫_ℂ = _
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, basisUnitVec_inner]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_eq_single S]
  · simp [mul_comm]
  · intro T _ hTS; simp [Ne.symm hTS]
  · intro h; exact absurd (Finset.mem_univ S) h

private lemma basisUnit_adjoint_mul (U : Matrix.unitaryGroup V ℂ) :
    LinearMap.adjoint (basisUnit U) * basisUnit U = 1 := by
  apply LinearMap.ext_iff.mpr; intro ψ
  apply ext_inner_left ℂ; intro χ
  rw [Module.End.mul_apply, LinearMap.adjoint_inner_right, basisUnit_inner, Module.End.one_apply]

private lemma basisUnit_mul_adjoint (U : Matrix.unitaryGroup V ℂ) :
    basisUnit U * LinearMap.adjoint (basisUnit U) = 1 := by
  have h1 := basisUnit_adjoint_mul U
  have hinj : Function.Injective (basisUnit U) := fun ψ χ h => by
    have h' := congrArg (LinearMap.adjoint (basisUnit U)) h
    simpa only [← Module.End.mul_apply, h1, Module.End.one_apply] using h'
  have hsurj : Function.Surjective (basisUnit U) :=
    LinearMap.injective_iff_surjective.mp hinj
  apply LinearMap.ext_iff.mpr; intro ψ
  obtain ⟨χ, rfl⟩ := hsurj ψ
  calc (basisUnit U * LinearMap.adjoint (basisUnit U)) (basisUnit U χ)
      = basisUnit U ((LinearMap.adjoint (basisUnit U) * basisUnit U) χ) := rfl
    _ = basisUnit U χ := by rw [h1, Module.End.one_apply]
    _ = (1 : Module.End ℂ (Fock V)) (basisUnit U χ) := rfl

private lemma basisUnit_mul_create (U : Matrix.unitaryGroup V ℂ) (k : V) :
    basisUnit U * create k = modeCre (unitCol U k) * basisUnit U := by
  apply LinearMap.ext_iff.mpr; intro ψ
  have hψ : ψ = ∑ S : Finset V, (ψ S) • EuclideanSpace.single S (1 : ℂ) := by
    ext S
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hTS; simp [hTS]
    · intro h; exact absurd (Finset.mem_univ S) h
  rw [hψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul, map_smul]
  congr 1
  rw [Module.End.mul_apply, Module.End.mul_apply, basisUnit_single, modeCre_basisUnitVec]
  have hcre : create k (EuclideanSpace.single S (1 : ℂ)) =
      if k ∈ S then 0 else (jwSign k S : ℂ) • EuclideanSpace.single (insert k S) (1 : ℂ) := by
    ext T
    rw [create_apply']
    by_cases hk : k ∈ S
    · rw [ite_eq_left hk]
      by_cases hkT : k ∈ T
      · rw [ite_eq_left hkT]
        have hne : T.erase k ≠ S := fun h => Finset.notMem_erase k T (h ▸ hk)
        simp [PiLp.single_apply, hne]
      · simp [hkT]
    · rw [ite_eq_right hk]
      by_cases hkT : k ∈ T
      · rw [ite_eq_left hkT]
        by_cases hTS : T = insert k S
        · subst hTS
          simp [Finset.erase_insert hk, PiLp.single_apply]
        · have hne : T.erase k ≠ S := fun h => hTS (by rw [← Finset.insert_erase hkT, h])
          simp [PiLp.single_apply, hne, hTS]
      · have hne : T ≠ insert k S := fun h => hkT (h ▸ Finset.mem_insert_self k S)
        simp [hkT, PiLp.single_apply, hne]
  rw [hcre]
  split_ifs
  · simp
  · rw [map_smul, basisUnit_single]

private lemma basisUnit_mul_annihilate (U : Matrix.unitaryGroup V ℂ) (k : V) :
    basisUnit U * annihilate k = modeAnn (unitCol U k) * basisUnit U := by
  have h := congrArg LinearMap.adjoint (basisUnit_mul_create U k)
  simp only [end_adjoint_mul, modeAnn_eq_adjoint_modeCre] at h
  have hcre_adj : LinearMap.adjoint (create k) = annihilate k := by
    unfold create; exact LinearMap.adjoint_adjoint _
  rw [hcre_adj] at h
  calc basisUnit U * annihilate k
      = basisUnit U * (annihilate k * LinearMap.adjoint (basisUnit U)) * basisUnit U := by
        rw [mul_assoc, mul_assoc, basisUnit_adjoint_mul, mul_one]
    _ = basisUnit U * (LinearMap.adjoint (basisUnit U) * modeAnn (unitCol U k)) * basisUnit U := by
        rw [h]
    _ = (basisUnit U * LinearMap.adjoint (basisUnit U)) * modeAnn (unitCol U k) * basisUnit U := by
        simp only [mul_assoc]
    _ = modeAnn (unitCol U k) * basisUnit U := by rw [basisUnit_mul_adjoint, one_mul]

private lemma basisUnit_conj_modeCre (U : Matrix.unitaryGroup V ℂ) (v : V → ℂ) :
    LinearMap.adjoint (basisUnit U) * modeCre v * basisUnit U =
      modeCre ((U : Matrix V V ℂ)ᴴ *ᵥ v) := by
  have hv : v = ∑ k : V, (((U : Matrix V V ℂ)ᴴ *ᵥ v) k) • unitCol U k := by
    funext x
    have hU : (U : Matrix V V ℂ) * (U : Matrix V V ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
    have h1 : ((U : Matrix V V ℂ) *ᵥ ((U : Matrix V V ℂ)ᴴ *ᵥ v)) x = v x := by
      rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    rw [← h1]
    simp [Matrix.mulVec, dotProduct, unitCol, Finset.sum_apply, mul_comm]
  have hmc : modeCre v = ∑ k : V, (((U : Matrix V V ℂ)ᴴ *ᵥ v) k) • modeCre (unitCol U k) := by
    unfold modeCre
    conv_lhs => rw [hv]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by rw [smul_smul]
  rw [hmc, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => unfold modeCre
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← basisUnit_mul_create, ← mul_assoc,
    basisUnit_adjoint_mul, one_mul]

private lemma basisUnit_conj_modeAnn (U : Matrix.unitaryGroup V ℂ) (v : V → ℂ) :
    LinearMap.adjoint (basisUnit U) * modeAnn v * basisUnit U =
      modeAnn ((U : Matrix V V ℂ)ᴴ *ᵥ v) := by
  have h := congrArg LinearMap.adjoint (basisUnit_conj_modeCre U v)
  simp only [end_adjoint_mul, LinearMap.adjoint_adjoint, modeAnn_eq_adjoint_modeCre, mul_assoc] at h
  exact h

/-- Diagonal Bernoulli density matrix `diag(∏_{k ∈ S} λ_k ∏_{k ∉ S} (1 - λ_k))` on `Fock V`. -/
private def diagBernoulli (lam : V → ℝ) : Module.End ℂ (Fock V) where
  toFun ψ := WithLp.toLp 2 fun S =>
    (((∏ k ∈ S, lam k) * (∏ k ∈ Sᶜ, (1 - lam k)) : ℝ) : ℂ) * ψ S
  map_add' ψ χ := by ext S; simp [mul_add]
  map_smul' c ψ := by ext S; simp [mul_left_comm]

private lemma diagBernoulli_apply (lam : V → ℝ) (ψ : Fock V) (S : Finset V) :
    (diagBernoulli lam ψ) S =
      (((∏ k ∈ S, lam k) * (∏ k ∈ Sᶜ, (1 - lam k)) : ℝ) : ℂ) * ψ S := rfl

private lemma sum_bernoulli_weights (lam : V → ℝ) :
    ∑ S : Finset V, (∏ k ∈ S, lam k) * (∏ k ∈ Sᶜ, (1 - lam k)) = 1 := by
  have h := Fintype.prod_add (f := lam) (g := fun k => 1 - lam k)
  have h1 : ∏ k : V, (lam k + (1 - lam k)) = 1 :=
    Finset.prod_eq_one fun k _ => by ring
  rw [h1] at h
  exact h.symm

private lemma sum_bernoulli_weights_mem (lam : V → ℝ) (A : Finset V) :
    ∑ S : Finset V, (if A ⊆ S then (∏ k ∈ S, lam k) * (∏ k ∈ Sᶜ, (1 - lam k)) else 0) =
      ∏ k ∈ A, lam k := by
  have hsplit : ∀ S : Finset V, A ⊆ S →
      (∏ k ∈ S, lam k) * (∏ k ∈ Sᶜ, (1 - lam k)) =
        (∏ k ∈ A, lam k) * ((∏ k ∈ S \ A, lam k) * (∏ k ∈ Sᶜ, (1 - lam k))) := by
    intro S hAS
    rw [← Finset.prod_sdiff hAS]; ring
  rw [← Finset.sum_filter]
  have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset V => A ⊆ S),
        (∏ k ∈ S, lam k) * (∏ k ∈ Sᶜ, (1 - lam k)) =
      (∏ k ∈ A, lam k) * ∑ T ∈ Aᶜ.powerset,
        (∏ k ∈ T, lam k) * (∏ k ∈ Aᶜ \ T, (1 - lam k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun S => S \ A) (fun T => A ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      refine Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun x hx => ?_)
      simp [(Finset.mem_sdiff.mp hx).2]
    · intro T hT
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
    · intro S hS
      exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).2
    · intro T hT
      have hdisj : Disjoint A T := Finset.disjoint_left.mpr fun x hxA hxT =>
        (Finset.mem_compl.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp hT) hxT)) hxA
      exact Finset.union_sdiff_cancel_left hdisj
    · intro S hS
      have hAS := (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).2
      rw [hsplit S hAS]
      congr 2
      have hcompl : Sᶜ = Aᶜ \ (S \ A) := by
        ext x; simp only [Finset.mem_compl, Finset.mem_sdiff]; tauto
      rw [hcompl]
  rw [hbij]
  have hprod := Finset.prod_add (s := Aᶜ) (f := lam) (g := fun k => 1 - lam k)
  have h1 : ∏ k ∈ Aᶜ, (lam k + (1 - lam k)) = 1 := Finset.prod_eq_one fun k _ => by ring
  rw [h1] at hprod
  rw [← hprod, mul_one]

/-- Quasi-free Bernoulli state `qfState G` on `Fock V` with 1-RDM `G` (`0 ≤ G ≤ 1`). -/
private def qfState (G : Matrix V V ℂ) (hG0 : G.PosSemidef) : Module.End ℂ (Fock V) :=
  let U := hG0.isHermitian.eigenvectorUnitary
  let lam := hG0.isHermitian.eigenvalues
  basisUnit U * diagBernoulli lam * LinearMap.adjoint (basisUnit U)

private lemma qfState_isPositive (G : Matrix V V ℂ) (hG0 : G.PosSemidef) (hG1 : (1 - G).PosSemidef) :
    (qfState G hG0).IsPositive := by
  let U := hG0.isHermitian.eigenvectorUnitary
  let lam := hG0.isHermitian.eigenvalues
  have hlam0 : ∀ k, 0 ≤ lam k := hG0.eigenvalues_nonneg
  have hlam1 : ∀ k, lam k ≤ 1 := fun k => by
    let u : V → ℂ := fun x => (U : Matrix V V ℂ) x k
    have hu1 : (star u ⬝ᵥ u).re = 1 := by
      have h := unitCol_orthonormal U k k
      rw [ite_eq_left rfl] at h
      exact congrArg Complex.re h
    have huG : (star u ⬝ᵥ G *ᵥ u).re = lam k := by
      have hspec := hG0.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
      have hdiag : (U : Matrix V V ℂ)ᴴ * G * (U : Matrix V V ℂ) = Matrix.diagonal (RCLike.ofReal ∘ lam) := by
        simpa [U, lam, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using hspec
      have heq : star u ⬝ᵥ G *ᵥ u = ((U : Matrix V V ℂ)ᴴ * G * (U : Matrix V V ℂ)) k k := by
        simp only [u, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [heq, hdiag, Matrix.diagonal_apply_eq]; simp
    have hnn := hG1.re_dotProduct_nonneg u
    simp only [RCLike.re_to_complex, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      Complex.sub_re] at hnn
    linarith
  have hdiag_pos : (diagBernoulli lam).IsPositive := by
    constructor
    · intro ψ χ
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [diagBernoulli_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      ring
    · intro ψ
      rw [PiLp.inner_apply, RCLike.re_to_complex, Complex.re_sum]
      refine Finset.sum_nonneg fun S _ => ?_
      simp only [diagBernoulli_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      have hre : (ψ S * ((((∏ k ∈ S, lam k) * (∏ k ∈ Sᶜ, (1 - lam k)) : ℝ) : ℂ) * starRingEnd ℂ (ψ S))).re =
          ((∏ k ∈ S, lam k) * (∏ k ∈ Sᶜ, (1 - lam k))) * ‖ψ S‖ ^ 2 := by
        have h1 : ψ S * ((((∏ k ∈ S, lam k) * (∏ k ∈ Sᶜ, (1 - lam k)) : ℝ) : ℂ) * starRingEnd ℂ (ψ S)) =
            (((∏ k ∈ S, lam k) * (∏ k ∈ Sᶜ, (1 - lam k)) : ℝ) : ℂ) * (starRingEnd ℂ (ψ S) * ψ S) := by ring
        rw [h1, Complex.re_ofReal_mul, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hre]
      refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun k _ => hlam0 k)
        (Finset.prod_nonneg fun k _ => sub_nonneg.mpr (hlam1 k))) (sq_nonneg _)
  unfold qfState
  constructor
  · intro ψ χ
    simp only [Module.End.mul_apply]
    rw [← LinearMap.adjoint_inner_right, hdiag_pos.isSymmetric, LinearMap.adjoint_inner_left]
  · intro ψ
    simp only [Module.End.mul_apply]
    rw [← LinearMap.adjoint_inner_right]
    exact hdiag_pos.re_inner_nonneg_left (LinearMap.adjoint (basisUnit U) ψ)

private lemma qfState_trace (G : Matrix V V ℂ) (hG0 : G.PosSemidef) :
    LinearMap.trace ℂ (Fock V) (qfState G hG0) = 1 := by
  let U := hG0.isHermitian.eigenvectorUnitary
  let lam := hG0.isHermitian.eigenvalues
  unfold qfState
  rw [LinearMap.trace_mul_comm, ← mul_assoc, basisUnit_adjoint_mul, one_mul]
  let b := EuclideanSpace.basisFun (Finset V) ℂ
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ S : Finset V, ⟪b S, diagBernoulli lam (b S)⟫_ℂ =
      (((∏ k ∈ S, lam k) * (∏ k ∈ Sᶜ, (1 - lam k)) : ℝ) : ℂ) := fun S => by
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
      diagBernoulli_apply]
    have h1 : (EuclideanSpace.single S (1 : ℂ) : Fock V) S = 1 := by
      change (PiLp.single 2 S (1 : ℂ) : Fock V) S = 1
      simp [PiLp.single_apply]
    rw [h1, mul_one]
  rw [Finset.sum_congr rfl fun S _ => hterm S]
  rw [← Complex.ofReal_sum, sum_bernoulli_weights, Complex.ofReal_one]

/-- KMS commutation identity for `diagBernoulli lam`:
`(1 - λ_k) (c_k * ρ_λ) = λ_k (ρ_λ * c_k)`. -/
private lemma annihilate_mul_diagBernoulli (lam : V → ℝ) (k : V) :
    ((1 - lam k : ℝ) : ℂ) • (annihilate k * diagBernoulli lam) =
      (lam k : ℂ) • (diagBernoulli lam * annihilate k) := by
  ext ψ S
  change ((1 - lam k : ℝ) : ℂ) * (annihilate k (diagBernoulli lam ψ)) S =
    (lam k : ℂ) * (diagBernoulli lam (annihilate k ψ)) S
  rw [annihilate_apply', diagBernoulli_apply, diagBernoulli_apply, annihilate_apply']
  by_cases hk : k ∈ S
  · simp [hk]
  · rw [ite_eq_right hk, ite_eq_right hk]
    have hprod1 : ∏ j ∈ insert k S, lam j = lam k * ∏ j ∈ S, lam j := Finset.prod_insert hk
    have hcompl : Sᶜ = insert k (insert k S)ᶜ := by
      ext j; simp only [Finset.mem_compl, Finset.mem_insert]; by_cases hjk : j = k <;> simp [hjk, hk]
    have hk_not_c : k ∉ (insert k S)ᶜ := by simp
    have hprod2 : ∏ j ∈ Sᶜ, (1 - lam j) = (1 - lam k) * ∏ j ∈ (insert k S)ᶜ, (1 - lam j) := by
      rw [hcompl, Finset.prod_insert hk_not_c]
    rw [hprod1, hprod2]
    push_cast; ring

/-- Exact Wick determinant identity for `diagBernoulli lam`. -/
private lemma diagBernoulli_exact_wick (lam : V → ℝ) :
    ∀ {n : ℕ} (u v : Fin n → (V → ℂ)),
      LinearMap.trace ℂ (Fock V) (modeCreProd u * modeAnnProdRev v * diagBernoulli lam) =
      (Matrix.of fun a b : Fin n => star (v b) ⬝ᵥ (Matrix.diagonal fun k => (lam k : ℂ)) *ᵥ u a).det := by
  intro n
  induction n with
  | zero =>
    intro u v
    simp only [modeCreProd, modeAnnProdRev, one_mul, Matrix.det_fin_zero]
    let b := EuclideanSpace.basisFun (Finset V) ℂ
    rw [LinearMap.trace_eq_sum_inner _ b]
    have hterm : ∀ S : Finset V, ⟪b S, diagBernoulli lam (b S)⟫_ℂ =
        (((∏ k ∈ S, lam k) * (∏ k ∈ Sᶜ, (1 - lam k)) : ℝ) : ℂ) := fun S => by
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
        diagBernoulli_apply]
      simp
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, sum_bernoulli_weights, Complex.ofReal_one]
  | succ m ih =>
    intro u v
    let X : Module.End ℂ (Fock V) := modeCreProd u * modeAnnProdRev (fun i => v i.succ)
    have hkms : ∀ k : V,
        LinearMap.trace ℂ (Fock V) (X * annihilate k * diagBernoulli lam) =
        (lam k : ℂ) * LinearMap.trace ℂ (Fock V) ((X * annihilate k + annihilate k * X) * diagBernoulli lam) := by
      intro k
      have h1 : ((1 - lam k : ℝ) : ℂ) * LinearMap.trace ℂ (Fock V) (X * annihilate k * diagBernoulli lam) =
          (lam k : ℂ) * LinearMap.trace ℂ (Fock V) (annihilate k * X * diagBernoulli lam) := by
        calc ((1 - lam k : ℝ) : ℂ) * LinearMap.trace ℂ (Fock V) (X * annihilate k * diagBernoulli lam)
            = LinearMap.trace ℂ (Fock V) (X * (((1 - lam k : ℝ) : ℂ) • (annihilate k * diagBernoulli lam))) := by
              rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, mul_assoc]
          _ = LinearMap.trace ℂ (Fock V) (X * ((lam k : ℂ) • (diagBernoulli lam * annihilate k))) := by
              rw [annihilate_mul_diagBernoulli]
          _ = (lam k : ℂ) * LinearMap.trace ℂ (Fock V) (X * diagBernoulli lam * annihilate k) := by
              rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul]; simp only [mul_assoc]
          _ = (lam k : ℂ) * LinearMap.trace ℂ (Fock V) (annihilate k * (X * diagBernoulli lam)) := by
              rw [LinearMap.trace_mul_comm]
          _ = (lam k : ℂ) * LinearMap.trace ℂ (Fock V) (annihilate k * X * diagBernoulli lam) := by
              simp only [mul_assoc]
      rw [add_mul, map_add, mul_add]
      push_cast at h1
      linear_combination h1
    have hanticomm : ∀ k : V, X * annihilate k + annihilate k * X =
        ∑ r : Fin (m + 1), ((-1 : ℂ) ^ r.1 * u r k) •
          (modeCreProd (fun i : Fin m => u (r.succAbove i)) * modeAnnProdRev (fun i => v i.succ)) := by
      intro k
      have hann_eq : annihilate k = modeAnn (Pi.single k (1 : ℂ)) := by
        unfold modeAnn
        rw [Finset.sum_eq_single k]
        · simp
        · intro y _ hyk; simp [Pi.single_eq_of_ne hyk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hdot : ∀ r, star (Pi.single k (1 : ℂ)) ⬝ᵥ u r = u r k := fun r => by
        rw [dotProduct, Finset.sum_eq_single k]
        · simp
        · intro y _ hyk; simp [Pi.single_eq_of_ne hyk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hann_eq]
      dsimp only [X]
      rw [mul_assoc, modeAnnProdRev_mul_modeAnn, mul_smul_comm, ← mul_assoc, modeCreProd_mul_modeAnn_succ,
        add_mul, smul_mul_assoc, Finset.sum_mul, smul_add, Finset.smul_sum]
      have hodd : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m + 1) = -1 := by
        rw [← pow_add, show m + (m + 1) = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [smul_smul, hodd, neg_smul, one_smul, mul_assoc]
      have hsum_r : ∑ r : Fin (m + 1),
          (-1 : ℂ) ^ m • (((-1 : ℂ) ^ (m - r.1) * (star (Pi.single k (1 : ℂ)) ⬝ᵥ u r)) •
            modeCreProd (fun i : Fin m => u (r.succAbove i)) * modeAnnProdRev (fun i => v i.succ)) =
          ∑ r : Fin (m + 1), ((-1 : ℂ) ^ r.1 * u r k) •
            (modeCreProd (fun i : Fin m => u (r.succAbove i)) * modeAnnProdRev (fun i => v i.succ)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [smul_mul_assoc, smul_smul, hdot r]
        congr 1
        have h1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - r.1) = (-1 : ℂ) ^ r.1 := by
          have hr : r.1 ≤ m := Nat.le_of_lt_succ r.2
          have h2 : (-1 : ℂ) ^ (m - r.1) * (-1 : ℂ) ^ r.1 = (-1 : ℂ) ^ m := by
            rw [← pow_add, Nat.sub_add_cancel hr]
          have h3 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          have hrr : (-1 : ℂ) ^ r.1 * (-1 : ℂ) ^ r.1 = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - r.1)
              = (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - r.1) * ((-1 : ℂ) ^ r.1 * (-1 : ℂ) ^ r.1) := by rw [hrr, mul_one]
            _ = ((-1 : ℂ) ^ m * ((-1 : ℂ) ^ (m - r.1) * (-1 : ℂ) ^ r.1)) * (-1 : ℂ) ^ r.1 := by ring
            _ = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (-1 : ℂ) ^ r.1 := by rw [h2]
            _ = (-1 : ℂ) ^ r.1 := by rw [h3, one_mul]
        rw [← mul_assoc, h1]
      rw [hsum_r]
      abel
    have hstep : LinearMap.trace ℂ (Fock V) (modeCreProd u * modeAnnProdRev v * diagBernoulli lam) =
        ∑ r : Fin (m + 1), ((-1 : ℂ) ^ r.1 *
          (star (v 0) ⬝ᵥ (Matrix.diagonal fun k => (lam k : ℂ)) *ᵥ u r)) *
          LinearMap.trace ℂ (Fock V)
            (modeCreProd (fun i : Fin m => u (r.succAbove i)) *
              modeAnnProdRev (fun i => v i.succ) * diagBernoulli lam) := by
      have h1 : modeCreProd u * modeAnnProdRev v = ∑ k : V, (star (v 0 k)) • (X * annihilate k) := by
        change modeCreProd u * (modeAnnProdRev (fun i => v i.succ) * modeAnn (v 0)) = _
        rw [← mul_assoc]
        unfold modeAnn
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm]
      rw [h1, Finset.sum_mul, map_sum]
      simp_rw [smul_mul_assoc, LinearMap.map_smul, smul_eq_mul, hkms, hanticomm,
        Finset.sum_mul, map_sum, smul_mul_assoc, LinearMap.map_smul, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hstep]
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of fun a b => star (v b) ⬝ᵥ (Matrix.diagonal fun k => (lam k : ℂ)) *ᵥ u a
    rw [Matrix.det_succ_column_zero M]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ih (fun i => u (r.succAbove i)) (fun i => v i.succ)]
    have hsub : M.submatrix r.succAbove Fin.succ =
        Matrix.of fun a b : Fin m =>
          star (v b.succ) ⬝ᵥ (Matrix.diagonal fun k => (lam k : ℂ)) *ᵥ u (r.succAbove a) := rfl
    rw [hsub]
    simp only [M, Matrix.of_apply]

/-- **Exact Wick determinant identity for `qfState G`** (`0 ≤ G ≤ 1`). -/
private lemma qfState_exact_wick (G : Matrix V V ℂ) (hG0 : G.PosSemidef) :
    ∀ {n : ℕ} (u v : Fin n → (V → ℂ)),
      LinearMap.trace ℂ (Fock V) (modeCreProd u * modeAnnProdRev v * qfState G hG0) =
      (Matrix.of fun a b : Fin n => star (v b) ⬝ᵥ G *ᵥ u a).det := by
  let U := hG0.isHermitian.eigenvectorUnitary
  let lam := hG0.isHermitian.eigenvalues
  have hconjCre : ∀ {n : ℕ} (u : Fin n → (V → ℂ)),
      LinearMap.adjoint (basisUnit U) * modeCreProd u * basisUnit U =
        modeCreProd (fun a => (U : Matrix V V ℂ)ᴴ *ᵥ u a) := by
    intro n; induction n with
    | zero => intro _; simp [modeCreProd, basisUnit_adjoint_mul]
    | succ m ih =>
      intro u
      change LinearMap.adjoint (basisUnit U) * (modeCre (u 0) * modeCreProd (fun i => u i.succ)) * basisUnit U =
        modeCre ((U : Matrix V V ℂ)ᴴ *ᵥ u 0) * modeCreProd (fun i => (U : Matrix V V ℂ)ᴴ *ᵥ u i.succ)
      rw [← basisUnit_conj_modeCre U (u 0), ← ih (fun i => u i.succ)]
      simp only [mul_assoc]
      congr 1; congr 1
      rw [← mul_assoc (basisUnit U), basisUnit_mul_adjoint, one_mul]
  have hconjAnn : ∀ {n : ℕ} (v : Fin n → (V → ℂ)),
      LinearMap.adjoint (basisUnit U) * modeAnnProdRev v * basisUnit U =
        modeAnnProdRev (fun b => (U : Matrix V V ℂ)ᴴ *ᵥ v b) := by
    intro n; induction n with
    | zero => intro _; simp [modeAnnProdRev, basisUnit_adjoint_mul]
    | succ m ih =>
      intro v
      change LinearMap.adjoint (basisUnit U) * (modeAnnProdRev (fun i => v i.succ) * modeAnn (v 0)) * basisUnit U =
        modeAnnProdRev (fun i => (U : Matrix V V ℂ)ᴴ *ᵥ v i.succ) * modeAnn ((U : Matrix V V ℂ)ᴴ *ᵥ v 0)
      rw [← ih (fun i => v i.succ), ← basisUnit_conj_modeAnn U (v 0)]
      simp only [mul_assoc]
      congr 1; congr 1
      rw [← mul_assoc (basisUnit U), basisUnit_mul_adjoint, one_mul]
  intro n u v
  unfold qfState
  have hcyc : LinearMap.trace ℂ (Fock V)
      (modeCreProd u * modeAnnProdRev v * (basisUnit U * diagBernoulli lam * LinearMap.adjoint (basisUnit U))) =
      LinearMap.trace ℂ (Fock V)
        ((LinearMap.adjoint (basisUnit U) * modeCreProd u * basisUnit U) *
          (LinearMap.adjoint (basisUnit U) * modeAnnProdRev v * basisUnit U) * diagBernoulli lam) := by
    have h1 : LinearMap.trace ℂ (Fock V)
        (modeCreProd u * modeAnnProdRev v * (basisUnit U * diagBernoulli lam * LinearMap.adjoint (basisUnit U))) =
        LinearMap.trace ℂ (Fock V)
          (LinearMap.adjoint (basisUnit U) * (modeCreProd u * modeAnnProdRev v * basisUnit U * diagBernoulli lam)) := by
      rw [← mul_assoc (modeCreProd u * modeAnnProdRev v) (basisUnit U * diagBernoulli lam),
        LinearMap.trace_mul_comm, ← mul_assoc (modeCreProd u * modeAnnProdRev v)]
    rw [h1]
    congr 1
    simp only [mul_assoc]
    congr 1; congr 1
    rw [← mul_assoc (basisUnit U), basisUnit_mul_adjoint, one_mul]
  rw [hcyc, hconjCre, hconjAnn, diagBernoulli_exact_wick]
  congr 1
  ext a b
  simp only [Matrix.of_apply]
  have hspec : G = (U : Matrix V V ℂ) * Matrix.diagonal (fun k => (lam k : ℂ)) * (U : Matrix V V ℂ)ᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hG0.isHermitian.spectral_theorem
  rw [hspec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]

/-- Particle-number conservation for `qfState G`: if `p ≠ q`, expectation of `p` creators and `q` annihilators is `0`. -/
private lemma qfState_number_conserving (G : Matrix V V ℂ) (hG0 : G.PosSemidef)
    {p q : ℕ} (hpq : p ≠ q) (u : Fin p → (V → ℂ)) (v : Fin q → (V → ℂ)) :
    LinearMap.trace ℂ (Fock V) (modeCreProd u * modeAnnProdRev v * qfState G hG0) = 0 := by
  let U := hG0.isHermitian.eigenvectorUnitary
  let lam := hG0.isHermitian.eigenvalues
  have hcard_cre : ∀ {m : ℕ} (f : Fin m → (V → ℂ)) (S T : Finset V),
      (modeCreProd f (EuclideanSpace.single S (1 : ℂ))) T ≠ 0 → T.card = S.card + m := by
    intro m; induction m with
    | zero =>
      intro f S T hT
      simp only [modeCreProd, Module.End.one_apply] at hT
      have hTS : T = S := by
        by_contra hne; exact hT (by simp [hne])
      subst hTS; omega
    | succ m' ih =>
      intro f S T hT
      change (modeCre (f 0) (modeCreProd (fun i => f i.succ) (EuclideanSpace.single S (1 : ℂ)))) T ≠ 0 at hT
      unfold modeCre at hT
      rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply] at hT
      obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
      rw [LinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, create_apply'] at hx
      by_cases hxT : x ∈ T
      · rw [ite_eq_left hxT] at hx
        have hne : (modeCreProd (fun i => f i.succ) (EuclideanSpace.single S (1 : ℂ))) (T.erase x) ≠ 0 :=
          fun h0 => hx (by rw [h0, mul_zero, mul_zero])
        have h1 := ih (fun i => f i.succ) S (T.erase x) hne
        have h2 := Finset.card_erase_add_one hxT
        omega
      · rw [ite_eq_right hxT, mul_zero] at hx; exact absurd rfl hx
  have hcard_ann : ∀ {m : ℕ} (g : Fin m → (V → ℂ)) (S T : Finset V),
      (modeAnnProdRev g (EuclideanSpace.single S (1 : ℂ))) T ≠ 0 → T.card + m = S.card := by
    intro m g S T hT
    have h1 : ⟪EuclideanSpace.single T (1 : ℂ), modeAnnProdRev g (EuclideanSpace.single S (1 : ℂ))⟫_ℂ ≠ 0 := by
      rwa [EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [← adjoint_modeCreProd, LinearMap.adjoint_inner_right, EuclideanSpace.inner_single_right,
      one_mul] at h1
    have h2 : (modeCreProd g (EuclideanSpace.single T (1 : ℂ))) S ≠ 0 :=
      fun h0 => h1 (by rw [h0, map_zero])
    have := hcard_cre g T S h2
    omega
  -- Conjugate to `diagBernoulli lam`
  have hconjCre : ∀ {m : ℕ} (f : Fin m → (V → ℂ)),
      LinearMap.adjoint (basisUnit U) * modeCreProd f * basisUnit U =
        modeCreProd (fun a => (U : Matrix V V ℂ)ᴴ *ᵥ f a) := by
    intro m; induction m with
    | zero => intro _; simp [modeCreProd, basisUnit_adjoint_mul]
    | succ m' ih =>
      intro f
      change LinearMap.adjoint (basisUnit U) * (modeCre (f 0) * modeCreProd (fun i => f i.succ)) * basisUnit U =
        modeCre ((U : Matrix V V ℂ)ᴴ *ᵥ f 0) * modeCreProd (fun i => (U : Matrix V V ℂ)ᴴ *ᵥ f i.succ)
      rw [← basisUnit_conj_modeCre U (f 0), ← ih (fun i => f i.succ)]
      simp only [mul_assoc]; congr 1; congr 1
      rw [← mul_assoc (basisUnit U), basisUnit_mul_adjoint, one_mul]
  have hconjAnn : ∀ {m : ℕ} (g : Fin m → (V → ℂ)),
      LinearMap.adjoint (basisUnit U) * modeAnnProdRev g * basisUnit U =
        modeAnnProdRev (fun b => (U : Matrix V V ℂ)ᴴ *ᵥ g b) := by
    intro m; induction m with
    | zero => intro _; simp [modeAnnProdRev, basisUnit_adjoint_mul]
    | succ m' ih =>
      intro g
      change LinearMap.adjoint (basisUnit U) * (modeAnnProdRev (fun i => g i.succ) * modeAnn (g 0)) * basisUnit U =
        modeAnnProdRev (fun i => (U : Matrix V V ℂ)ᴴ *ᵥ g i.succ) * modeAnn ((U : Matrix V V ℂ)ᴴ *ᵥ g 0)
      rw [← ih (fun i => g i.succ), ← basisUnit_conj_modeAnn U (g 0)]
      simp only [mul_assoc]; congr 1; congr 1
      rw [← mul_assoc (basisUnit U), basisUnit_mul_adjoint, one_mul]
  unfold qfState
  have hcyc : LinearMap.trace ℂ (Fock V)
      (modeCreProd u * modeAnnProdRev v * (basisUnit U * diagBernoulli lam * LinearMap.adjoint (basisUnit U))) =
      LinearMap.trace ℂ (Fock V)
        ((LinearMap.adjoint (basisUnit U) * modeCreProd u * basisUnit U) *
          (LinearMap.adjoint (basisUnit U) * modeAnnProdRev v * basisUnit U) * diagBernoulli lam) := by
    rw [← mul_assoc (modeCreProd u * modeAnnProdRev v) (basisUnit U * diagBernoulli lam),
      LinearMap.trace_mul_comm]
    congr 1; simp only [mul_assoc]; congr 1; congr 1
    rw [← mul_assoc (basisUnit U), basisUnit_mul_adjoint, one_mul]
  rw [hcyc, hconjCre, hconjAnn]
  let b := EuclideanSpace.basisFun (Finset V) ℂ
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [EuclideanSpace.basisFun_apply, Module.End.mul_apply, Module.End.mul_apply]
  have hd : diagBernoulli lam (EuclideanSpace.single S (1 : ℂ)) =
      (((∏ k ∈ S, lam k) * (∏ k ∈ Sᶜ, (1 - lam k)) : ℝ) : ℂ) • EuclideanSpace.single S (1 : ℂ) := by
    ext T; rw [diagBernoulli_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hTS : T = S
    · subst hTS; simp
    · simp [hTS]
  rw [hd, map_smul, map_smul, inner_smul_right, ← LinearMap.adjoint_inner_left, adjoint_modeCreProd]
  rw [PiLp.inner_apply]
  have hzero : ∑ T : Finset V,
      ⟪(modeAnnProdRev (fun a => (U : Matrix V V ℂ)ᴴ *ᵥ u a) (EuclideanSpace.single S (1 : ℂ))) T,
        (modeAnnProdRev (fun b => (U : Matrix V V ℂ)ᴴ *ᵥ v b) (EuclideanSpace.single S (1 : ℂ))) T⟫_ℂ = 0 := by
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases h1 : (modeAnnProdRev (fun a => (U : Matrix V V ℂ)ᴴ *ᵥ u a) (EuclideanSpace.single S (1 : ℂ))) T = 0
    · rw [h1, inner_zero_left]
    · by_cases h2 : (modeAnnProdRev (fun b => (U : Matrix V V ℂ)ᴴ *ᵥ v b) (EuclideanSpace.single S (1 : ℂ))) T = 0
      · rw [h2, inner_zero_right]
      · exfalso
        have hp := hcard_ann _ S T h1
        have hq := hcard_ann _ S T h2
        omega
  rw [hzero, mul_zero]

/-- Exact site-occupation correlation determinant for `qfState G` (`x : Fin n ↪ V`). -/
private lemma qfState_site_det (G : Matrix V V ℂ) (hG0 : G.PosSemidef)
    {n : ℕ} (x : Fin n ↪ V) :
    ∑ S : Finset V, (if ∀ a : Fin n, x a ∈ S then basisProb (qfState G hG0) S else 0) =
      ((Matrix.of fun a b : Fin n => G (x a) (x b)).det).re := by
  let u : Fin n → (V → ℂ) := fun a => Pi.single (x a) (1 : ℂ)
  have hu_cre : ∀ a, modeCre (u a) = create (x a) := fun a => by
    unfold modeCre u
    rw [Finset.sum_eq_single (x a)]
    · simp
    · intro y _ hy; simp [Pi.single_eq_of_ne hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hu_ann : ∀ a, modeAnn (u a) = annihilate (x a) := fun a => by
    unfold modeAnn u
    rw [Finset.sum_eq_single (x a)]
    · simp
    · intro y _ hy; simp [Pi.single_eq_of_ne hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hop : ∀ {m : ℕ} (y : Fin m ↪ V) (S : Finset V),
      (modeCreProd (fun a => Pi.single (y a) (1 : ℂ)) * modeAnnProdRev (fun a => Pi.single (y a) (1 : ℂ)))
        (EuclideanSpace.single S (1 : ℂ)) =
      if ∀ a : Fin m, y a ∈ S then EuclideanSpace.single S (1 : ℂ) else 0 := by
    intro m; induction m with
    | zero => intro y S; simp [modeCreProd, modeAnnProdRev]
    | succ m' ih =>
      intro y S
      have hmc : modeCre (Pi.single (y 0) (1 : ℂ)) = create (y 0) := by
        unfold modeCre; rw [Finset.sum_eq_single (y 0)]
        · simp
        · intro z _ hz; simp [Pi.single_eq_of_ne hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hma : modeAnn (Pi.single (y 0) (1 : ℂ)) = annihilate (y 0) := by
        unfold modeAnn; rw [Finset.sum_eq_single (y 0)]
        · simp
        · intro z _ hz; simp [Pi.single_eq_of_ne hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      change (modeCre (Pi.single (y 0) (1 : ℂ)) *
        (modeCreProd (fun i : Fin m' => Pi.single (y i.succ) (1 : ℂ)) *
          modeAnnProdRev (fun i : Fin m' => Pi.single (y i.succ) (1 : ℂ))) *
        modeAnn (Pi.single (y 0) (1 : ℂ))) (EuclideanSpace.single S (1 : ℂ)) = _
      rw [hmc, hma, Module.End.mul_apply, Module.End.mul_apply]
      by_cases h0 : y 0 ∈ S
      · have hannS : annihilate (y 0) (EuclideanSpace.single S (1 : ℂ)) =
            (jwSign (y 0) (S.erase (y 0)) : ℂ) • EuclideanSpace.single (S.erase (y 0)) (1 : ℂ) := by
          ext T
          rw [annihilate_apply', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          by_cases hT0 : y 0 ∈ T
          · have hne : T ≠ S.erase (y 0) := fun h => Finset.notMem_erase (y 0) S (h ▸ hT0)
            simp [hT0, hne]
          · rw [ite_eq_right hT0]
            by_cases hTe : T = S.erase (y 0)
            · subst hTe; simp [Finset.insert_erase h0]
            · have hne : insert (y 0) T ≠ S := fun h => hTe (by rw [← h, Finset.erase_insert hT0])
              simp [hTe, hne]
        let y' : Fin m' ↪ V := ⟨fun i => y i.succ, fun i j h => Fin.succ_injective _ (y.injective h)⟩
        have hy' : (fun i : Fin m' => (Pi.single (y i.succ) (1 : ℂ) : V → ℂ)) =
            (fun i : Fin m' => (Pi.single (y' i) (1 : ℂ) : V → ℂ)) := rfl
        rw [hannS, map_smul, hy', ih y' (S.erase (y 0))]
        have hiff : (∀ i : Fin m', y' i ∈ S.erase (y 0)) ↔ (∀ a : Fin (m' + 1), y a ∈ S) := by
          constructor
          · intro hall a
            refine Fin.cases h0 (fun i => Finset.mem_of_mem_erase (hall i)) a
          · intro hall i
            exact Finset.mem_erase.mpr ⟨fun h => Fin.succ_ne_zero i (y.injective h), hall i.succ⟩
        by_cases hall : ∀ a : Fin (m' + 1), y a ∈ S
        · rw [ite_eq_left (hiff.mpr hall), ite_eq_left hall, map_smul]
          have hcreS : create (y 0) (EuclideanSpace.single (S.erase (y 0)) (1 : ℂ)) =
              (jwSign (y 0) (S.erase (y 0)) : ℂ) • EuclideanSpace.single S (1 : ℂ) := by
            ext T; rw [create_apply', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
            by_cases hT0 : y 0 ∈ T
            · rw [ite_eq_left hT0]
              by_cases hTS : T = S
              · subst hTS; simp
              · have hne : T.erase (y 0) ≠ S.erase (y 0) := fun h => hTS (by
                  rw [← Finset.insert_erase hT0, ← Finset.insert_erase h0, h])
                simp [hTS, hne]
            · have hne : T ≠ S := fun h => hT0 (h ▸ h0)
              simp [hT0, hne]
          rw [hcreS, smul_smul, ← Complex.ofReal_mul, jwSign_sq', Complex.ofReal_one, one_smul]
        · rw [ite_eq_right (mt hiff.mp hall), ite_eq_right hall, smul_zero, map_zero]
      · have hann0 : annihilate (y 0) (EuclideanSpace.single S (1 : ℂ)) = 0 := by
          ext T; rw [annihilate_apply']
          by_cases hT0 : y 0 ∈ T
          · simp [hT0]
          · have hne : insert (y 0) T ≠ S := fun h => h0 (h ▸ Finset.mem_insert_self _ _)
            simp [hT0, hne]
        have hnotall : ¬∀ a : Fin (m' + 1), y a ∈ S := fun hall => h0 (hall 0)
        rw [hann0, LinearMap.map_zero, LinearMap.map_zero, ite_eq_right hnotall]
  have hwick := qfState_exact_wick G hG0 u u
  have hmat : (Matrix.of fun a b : Fin n => star (u b) ⬝ᵥ G *ᵥ u a) =
      (Matrix.of fun a b : Fin n => G (x a) (x b))ᵀ := by
    ext a b
    simp only [Matrix.of_apply, Matrix.transpose_apply, u, dotProduct, Matrix.mulVec]
    rw [Finset.sum_eq_single (x b)]
    · rw [Finset.sum_eq_single (x a)]
      · simp
      · intro z _ hza; simp [Pi.single_eq_of_ne hza]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hzb; simp [Pi.single_eq_of_ne hzb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmat, Matrix.det_transpose] at hwick
  rw [← hwick]
  let b := EuclideanSpace.basisFun (Finset V) ℂ
  rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [EuclideanSpace.basisFun_apply, Module.End.mul_apply]
  have hsym : LinearMap.adjoint (modeCreProd u * modeAnnProdRev u) = modeCreProd u * modeAnnProdRev u := by
    rw [end_adjoint_mul, adjoint_modeCreProd, ← adjoint_modeCreProd, LinearMap.adjoint_adjoint]
  rw [← LinearMap.adjoint_inner_left, hsym, hop x S]
  by_cases hall : ∀ a : Fin n, x a ∈ S
  · rw [ite_eq_left hall, ite_eq_left hall]; rfl
  · rw [ite_eq_right hall, ite_eq_right hall, inner_zero_left, Complex.zero_re]

/-! ### Finite-`K` Mode Truncation Comparison (`state_expect_sub_qfState_le`) -/

private lemma qfState_oneRDM (G : Matrix V V ℂ) (hG0 : G.PosSemidef) :
    oneRDM (qfState G hG0) = G := by
  ext x y
  unfold oneRDM
  simp only [Matrix.of_apply]
  let u : Fin 1 → (V → ℂ) := fun _ => Pi.single y (1 : ℂ)
  let v : Fin 1 → (V → ℂ) := fun _ => Pi.single x (1 : ℂ)
  have h1 : modeCreProd u * modeAnnProdRev v = create y * annihilate x := by
    simp only [modeCreProd, modeAnnProdRev, mul_one, one_mul]
    have hc : modeCre (u 0) = create y := by
      unfold modeCre u; rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hz; simp [Pi.single_eq_of_ne hz]
      · intro h; exact absurd (Finset.mem_univ y) h
    have ha : modeAnn (v 0) = annihilate x := by
      unfold modeAnn v; rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hz; simp [Pi.single_eq_of_ne hz]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hc, ha]
  rw [← h1, qfState_exact_wick, Matrix.det_fin_one]
  simp only [Matrix.of_apply, u, v, dotProduct, Matrix.mulVec]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hz; simp [Pi.single_eq_of_ne hz]
    · intro h; exact absurd (Finset.mem_univ y) h
  · intro z _ hz; simp [Pi.single_eq_of_ne hz]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma det_sub_det_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) (ε : ℝ) (hε : 0 ≤ ε)
    (hdiff : ∀ i j, ‖A i j - B i j‖ ≤ ε) :
    ‖A.det - B.det‖ ≤ (Nat.factorial n : ℝ) * (n : ℝ) * ε := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ‖Equiv.Perm.sign σ • (∏ i : Fin n, A (σ i) i) -
        Equiv.Perm.sign σ • (∏ i : Fin n, B (σ i) i)‖ ≤ (n : ℝ) * ε := by
    intro σ
    rw [← smul_sub, Units.smul_def, zsmul_eq_mul, norm_mul]
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul]
    have hprod : ∀ (m : ℕ) (a b : Fin m → ℂ), (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) →
        (∀ i, ‖a i - b i‖ ≤ ε) → ‖(∏ i : Fin m, a i) - (∏ i : Fin m, b i)‖ ≤ (m : ℝ) * ε := by
      intro m; induction m with
      | zero => intro _ _ _ _ _; simp
      | succ m' ih =>
        intro a b ha hb hd
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        have hsplit : a 0 * (∏ i : Fin m', a i.succ) - b 0 * (∏ i : Fin m', b i.succ) =
            (a 0 - b 0) * (∏ i : Fin m', a i.succ) +
            b 0 * ((∏ i : Fin m', a i.succ) - (∏ i : Fin m', b i.succ)) := by ring
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have hpa : ‖∏ i : Fin m', a i.succ‖ ≤ 1 := by
          have haux : ∀ {k : ℕ} (c : Fin k → ℂ), (∀ i, ‖c i‖ ≤ 1) → ‖∏ i, c i‖ ≤ 1 := by
            intro k; induction k with
            | zero => intro _ _; simp
            | succ k' ihk =>
              intro c hc
              rw [Fin.prod_univ_succ, norm_mul]
              exact mul_le_one₀ (hc 0) (norm_nonneg _) (ihk (fun i => c i.succ) (fun i => hc i.succ))
          exact haux (fun i => a i.succ) (fun i => ha i.succ)
        have h1 : ‖a 0 - b 0‖ * ‖∏ i : Fin m', a i.succ‖ ≤ ε :=
          (mul_le_mul (hd 0) hpa (norm_nonneg _) hε).trans (by rw [mul_one])
        have h2 : ‖b 0‖ * ‖(∏ i : Fin m', a i.succ) - (∏ i : Fin m', b i.succ)‖ ≤ (m' : ℝ) * ε :=
          (mul_le_mul (hb 0) (ih _ _ (fun i => ha i.succ) (fun i => hb i.succ) (fun i => hd i.succ))
            (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
        push_cast; linarith
    exact hprod n (fun i => A (σ i) i) (fun i => B (σ i) i)
      (fun i => hA (σ i) i) (fun i => hB (σ i) i) (fun i => hdiff (σ i) i)
  calc _ ≤ ∑ _σ : Equiv.Perm (Fin n), ((n : ℝ) * ε) := Finset.sum_le_sum fun σ _ => hterm σ
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ((n : ℝ) * ε) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Nat.factorial n : ℝ) * (n : ℝ) * ε := by rw [Fintype.card_perm, Fintype.card_fin]; ring

private lemma norm_quad_le_matTraceNorm (A : Matrix V V ℂ) (u v : V → ℂ)
    (hu : ∑ x, ‖u x‖ ^ 2 ≤ 1) (hv : ∑ x, ‖v x‖ ^ 2 ≤ 1) :
    ‖star v ⬝ᵥ A *ᵥ u‖ ≤ Holes.matTraceNorm A := by
  let hAA := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  let W := hAA.eigenvectorUnitary
  let Wm : Matrix V V ℂ := (W : Matrix V V ℂ)
  let lam := hAA.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := (Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg
  have hcs : ‖star v ⬝ᵥ A *ᵥ u‖ ≤ Real.sqrt (∑ x, ‖v x‖ ^ 2) * Real.sqrt (∑ x, ‖(A *ᵥ u) x‖ ^ 2) := by
    have h1 : ‖star v ⬝ᵥ A *ᵥ u‖ ≤ ∑ x, ‖v x‖ * ‖(A *ᵥ u) x‖ := by
      calc ‖∑ x, star (v x) * (A *ᵥ u) x‖ ≤ ∑ x, ‖star (v x) * (A *ᵥ u) x‖ := norm_sum_le _ _
        _ = ∑ x, ‖v x‖ * ‖(A *ᵥ u) x‖ := Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖v x‖) (fun x => ‖(A *ᵥ u) x‖)
    refine h1.trans ?_
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le h2
  have hAu : ∑ x, ‖(A *ᵥ u) x‖ ^ 2 = (star u ⬝ᵥ (Aᴴ * A) *ᵥ u).re := by
    have h1 : (star (A *ᵥ u) ⬝ᵥ (A *ᵥ u)).re = ∑ x, ‖(A *ᵥ u) x‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← h1]
    congr 1
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
  let w : V → ℂ := Wmᴴ *ᵥ u
  have hw_norm : ∑ i, ‖w i‖ ^ 2 = ∑ x, ‖u x‖ ^ 2 := by
    have h1 : ∀ z : V → ℂ, ∑ x, ‖z x‖ ^ 2 = (star z ⬝ᵥ z).re := fun z => by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1 w, h1 u]
    congr 1
    dsimp only [w, Wm]
    have hWW : (W : Matrix V V ℂ) * (W : Matrix V V ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self W
    calc star ((W : Matrix V V ℂ)ᴴ *ᵥ u) ⬝ᵥ (W : Matrix V V ℂ)ᴴ *ᵥ u
        = (star u ᵥ* (W : Matrix V V ℂ)) ⬝ᵥ (W : Matrix V V ℂ)ᴴ *ᵥ u := by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      _ = (star u ᵥ* (W : Matrix V V ℂ) ᵥ* (W : Matrix V V ℂ)ᴴ) ⬝ᵥ u := by
          rw [Matrix.dotProduct_mulVec]
      _ = (star u ᵥ* ((W : Matrix V V ℂ) * (W : Matrix V V ℂ)ᴴ)) ⬝ᵥ u := by
          rw [Matrix.vecMul_vecMul]
      _ = star u ⬝ᵥ u := by rw [hWW, Matrix.vecMul_one]
  have hspec : Aᴴ * A = Wm * Matrix.diagonal (fun i => (lam i : ℂ)) * Wmᴴ := by
    simpa [Wm, W, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hAA.spectral_theorem
  have hAu_eq : (star u ⬝ᵥ (Aᴴ * A) *ᵥ u).re = ∑ i, lam i * ‖w i‖ ^ 2 := by
    have h1 : star u ⬝ᵥ (Aᴴ * A) *ᵥ u = star w ⬝ᵥ (Matrix.diagonal fun i => (lam i : ℂ)) *ᵥ w := by
      dsimp only [w]
      calc star u ⬝ᵥ (Aᴴ * A) *ᵥ u
          = star u ⬝ᵥ (Wm * (Matrix.diagonal (fun i => (lam i : ℂ)) * Wmᴴ)) *ᵥ u := by
            rw [hspec, Matrix.mul_assoc]
        _ = star u ⬝ᵥ Wm *ᵥ (Matrix.diagonal (fun i => (lam i : ℂ)) *ᵥ (Wmᴴ *ᵥ u)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (star u ᵥ* Wm) ⬝ᵥ (Matrix.diagonal (fun i => (lam i : ℂ)) *ᵥ (Wmᴴ *ᵥ u)) := by
            rw [Matrix.dotProduct_mulVec]
        _ = star (Wmᴴ *ᵥ u) ⬝ᵥ (Matrix.diagonal (fun i => (lam i : ℂ)) *ᵥ (Wmᴴ *ᵥ u)) := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [h1, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_diagonal, Pi.star_apply]
    have h2 : star (w i) * ((lam i : ℂ) * w i) = (lam i : ℂ) * (star (w i) * w i) := by ring
    rw [h2, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hAu_le : ∑ x, ‖(A *ᵥ u) x‖ ^ 2 ≤ (Holes.matTraceNorm A) ^ 2 := by
    rw [hAu, hAu_eq]
    have hsq : ∀ i, lam i ≤ (Holes.matTraceNorm A) ^ 2 := fun i => by
      have hle : Real.sqrt (lam i) ≤ Holes.matTraceNorm A :=
        Finset.single_le_sum (f := fun j => Real.sqrt (lam j))
          (fun j _ => Real.sqrt_nonneg _) (Finset.mem_univ i)
      calc lam i = (Real.sqrt (lam i)) ^ 2 := (Real.sq_sqrt (hlam i)).symm
        _ ≤ (Holes.matTraceNorm A) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    calc ∑ i, lam i * ‖w i‖ ^ 2
        ≤ ∑ i, (Holes.matTraceNorm A) ^ 2 * ‖w i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hsq i) (sq_nonneg _)
      _ = (Holes.matTraceNorm A) ^ 2 * ∑ i, ‖w i‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (Holes.matTraceNorm A) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (by rw [hw_norm]; exact hu) (sq_nonneg _)
      _ = (Holes.matTraceNorm A) ^ 2 := mul_one _
  have htr_nn : 0 ≤ Holes.matTraceNorm A :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  calc ‖star v ⬝ᵥ A *ᵥ u‖
      ≤ Real.sqrt (∑ x, ‖v x‖ ^ 2) * Real.sqrt (∑ x, ‖(A *ᵥ u) x‖ ^ 2) := hcs
    _ ≤ Real.sqrt 1 * Real.sqrt ((Holes.matTraceNorm A) ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hv) (Real.sqrt_le_sqrt hAu_le)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Holes.matTraceNorm A := by rw [Real.sqrt_one, one_mul, Real.sqrt_sq htr_nn]

/-- Cauchy-Schwarz truncation bound for any self-adjoint projection `E` and bounded operator `O`. -/
private lemma stateExpect_sub_proj_le {ρ : Module.End ℂ (Fock V)} (hpos : ρ.IsPositive)
    (htr : LinearMap.trace ℂ (Fock V) ρ = 1) (E O : Module.End ℂ (Fock V))
    (hEsym : LinearMap.adjoint E = E) (hEsq : E * E = E)
    {M : ℝ} (hM : 0 ≤ M) (hO : ∀ ψ, ‖O ψ‖ ≤ M * ‖ψ‖) (hOadj : ∀ ψ, ‖LinearMap.adjoint O ψ‖ ≤ M * ‖ψ‖) :
    |stateExpect O ρ - stateExpect (E * O * E) ρ| ≤
      2 * M * Real.sqrt (stateExpect (1 - E) ρ) := by
  have hsplit : O - E * O * E = (1 - E) * O + E * O * (1 - E) := by
    rw [sub_mul, one_mul, mul_sub, mul_one]; abel
  have h1E_sym : LinearMap.adjoint (1 - E) = 1 - E := by
    rw [map_sub, LinearMap.adjoint_one, hEsym]
  have h1E_sq : (1 - E) * (1 - E) = 1 - E := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hEsq]; abel
  have hEnorm : ∀ ψ, ‖E ψ‖ ≤ ‖ψ‖ := fun ψ => by
    have h1 : ‖E ψ‖ ^ 2 + ‖(1 - E) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      have ha : ‖E ψ‖ ^ 2 = (⟪ψ, E ψ⟫_ℂ).re := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← LinearMap.adjoint_inner_right, hEsym,
          ← Module.End.mul_apply, hEsq]; rfl
      have hb : ‖(1 - E) ψ‖ ^ 2 = (⟪ψ, (1 - E) ψ⟫_ℂ).re := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← LinearMap.adjoint_inner_right, h1E_sym,
          ← Module.End.mul_apply, h1E_sq]; rfl
      rw [ha, hb, ← Complex.add_re, ← inner_add_right, ← LinearMap.add_apply]
      have : E + (1 - E) = 1 := by abel
      rw [this, Module.End.one_apply]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) ψ
    nlinarith [norm_nonneg (E ψ), norm_nonneg ψ, sq_nonneg ‖(1 - E) ψ‖]
  have hM_tr : ∀ A : Module.End ℂ (Fock V), (∀ ψ, ‖A ψ‖ ≤ M * ‖ψ‖) →
      (LinearMap.trace ℂ (Fock V) (LinearMap.adjoint A * A * ρ)).re ≤ M ^ 2 := fun A hA => by
    by_cases hM0 : M = 0
    · subst hM0
      have hA0 : A = 0 := LinearMap.ext fun ψ => norm_eq_zero.mp (le_antisymm (by simpa using hA ψ) (norm_nonneg _))
      simp [hA0]
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      have h1 := trace_op_norm_le hpos htr ((M⁻¹ : ℂ) • A) fun ψ => by
        rw [LinearMap.smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM]
        calc M⁻¹ * ‖A ψ‖ ≤ M⁻¹ * (M * ‖ψ‖) := mul_le_mul_of_nonneg_left (hA ψ) (inv_nonneg.mpr hM)
          _ = ‖ψ‖ := by rw [← mul_assoc, inv_mul_cancel₀ hM0, one_mul]
      rw [end_adjoint_smul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc,
        LinearMap.map_smul, smul_eq_mul] at h1
      have hinv : star (M⁻¹ : ℂ) * (M⁻¹ : ℂ) = (((M ^ 2)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← sq]; push_cast; rfl
      rw [hinv, Complex.re_ofReal_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg M)
      rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hM0), one_mul, mul_one] at h2
  have ht1 : ‖LinearMap.trace ℂ (Fock V) ((1 - E) * O * ρ)‖ ≤ M * Real.sqrt (stateExpect (1 - E) ρ) := by
    have hcs := trace_cauchy_schwarz hpos (1 - E) O
    rw [h1E_sym, h1E_sq] at hcs
    have h2 := hM_tr O hO
    calc _ ≤ Real.sqrt (stateExpect (1 - E) ρ) * Real.sqrt (M ^ 2) :=
          hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _))
      _ = M * Real.sqrt (stateExpect (1 - E) ρ) := by rw [Real.sqrt_sq hM, mul_comm]
  have ht2 : ‖LinearMap.trace ℂ (Fock V) (E * O * (1 - E) * ρ)‖ ≤ M * Real.sqrt (stateExpect (1 - E) ρ) := by
    have hcs := trace_cauchy_schwarz hpos (E * O) (1 - E)
    rw [h1E_sym, h1E_sq] at hcs
    have hEOadj : ∀ ψ, ‖LinearMap.adjoint (E * O) ψ‖ ≤ M * ‖ψ‖ := fun ψ => by
      rw [end_adjoint_mul, hEsym, Module.End.mul_apply]
      exact (hOadj (E ψ)).trans (mul_le_mul_of_nonneg_left (hEnorm ψ) hM)
    have h2 : (LinearMap.trace ℂ (Fock V) (E * O * LinearMap.adjoint (E * O) * ρ)).re ≤ M ^ 2 := by
      have h := hM_tr (LinearMap.adjoint (E * O)) hEOadj
      rwa [LinearMap.adjoint_adjoint] at h
    calc _ ≤ Real.sqrt (M ^ 2) * Real.sqrt (stateExpect (1 - E) ρ) :=
          hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _))
      _ = M * Real.sqrt (stateExpect (1 - E) ρ) := by rw [Real.sqrt_sq hM]
  unfold stateExpect
  rw [← Complex.sub_re, ← map_sub, ← sub_mul, hsplit, add_mul, map_add]
  calc |(LinearMap.trace ℂ (Fock V) ((1 - E) * O * ρ) + LinearMap.trace ℂ (Fock V) (E * O * (1 - E) * ρ)).re|
      ≤ ‖LinearMap.trace ℂ (Fock V) ((1 - E) * O * ρ) + LinearMap.trace ℂ (Fock V) (E * O * (1 - E) * ρ)‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖LinearMap.trace ℂ (Fock V) ((1 - E) * O * ρ)‖ + ‖LinearMap.trace ℂ (Fock V) (E * O * (1 - E) * ρ)‖ :=
        norm_add_le _ _
    _ ≤ 2 * M * Real.sqrt (stateExpect (1 - E) ρ) := by linarith

/-- Extending an orthonormal family `u : Fin K → (W → ℂ)` to a unitary `U : unitaryGroup W ℂ`. -/
private lemma exists_unitary_extending {W : Type*} [Fintype W] [DecidableEq W]
    {K : ℕ} (u : Fin K → (W → ℂ))
    (hu : ∀ r s : Fin K, star (u r) ⬝ᵥ u s = if r = s then 1 else 0) :
    ∃ (U : Matrix.unitaryGroup W ℂ) (idx : Fin K ↪ W), ∀ r : Fin K, unitCol U (idx r) = u r := by
  let E := EuclideanSpace ℂ W
  let v : Fin K → E := fun r => WithLp.toLp 2 (u r)
  have hv_on : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro r s
    have h := hu r s
    rw [PiLp.inner_apply]
    have heq : ∑ x : W, ⟪v r x, v s x⟫_ℂ = star (u r) ⬝ᵥ u s := by
      unfold dotProduct
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [RCLike.inner_apply, mul_comm]; rfl
    rw [heq, h]
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range v)
  let bP := stdOrthonormalBasis ℂ Sᗮ
  let eSum : (Fin K ⊕ Fin (Module.finrank ℂ Sᗮ)) ≃ W := by
    have hcard : Fintype.card (Fin K ⊕ Fin (Module.finrank ℂ Sᗮ)) = Fintype.card W := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      have h1 : Module.finrank ℂ S = K := by
        rw [finrank_span_eq_card hv_on.linearIndependent, Fintype.card_fin]
      have h2 := Submodule.finrank_add_finrank_orthogonal S
      have h3 : Module.finrank ℂ E = Fintype.card W := finrank_euclideanSpace
      omega
    exact Fintype.equivOfCardEq hcard
  let bAll : W → E := fun k => match eSum.symm k with
    | Sum.inl r => v r
    | Sum.inr j => (bP j : E)
  have hbAll_on : Orthonormal ℂ bAll := by
    rw [orthonormal_iff_ite]
    intro k l
    dsimp only [bAll]
    cases hk : eSum.symm k with
    | inl r =>
      cases hl : eSum.symm l with
      | inl s =>
        have hiff : k = l ↔ r = s := by
          constructor
          · intro h; subst h; rw [hk] at hl; exact Sum.inl.inj hl
          · intro h; subst h; exact eSum.symm.injective (hk.trans hl.symm)
        rw [orthonormal_iff_ite.mp hv_on r s]
        by_cases hkl : k = l
        · rw [ite_eq_left (hiff.mp hkl), ite_eq_left hkl]
        · rw [ite_eq_right (mt hiff.mpr hkl), ite_eq_right hkl]
      | inr j =>
        have hne : k ≠ l := fun h => by subst h; rw [hk] at hl; cases hl
        rw [ite_eq_right hne]
        exact (bP j).2 (v r) (Submodule.subset_span ⟨r, rfl⟩)
    | inr i =>
      cases hl : eSum.symm l with
      | inl s =>
        have hne : k ≠ l := fun h => by subst h; rw [hk] at hl; cases hl
        rw [ite_eq_right hne, ← inner_conj_symm, (bP i).2 (v s) (Submodule.subset_span ⟨s, rfl⟩), map_zero]
      | inr j =>
        have hiff : k = l ↔ i = j := by
          constructor
          · intro h; subst h; rw [hk] at hl; exact Sum.inr.inj hl
          · intro h; subst h; exact eSum.symm.injective (hk.trans hl.symm)
        have hbp := (orthonormal_iff_ite.mp bP.orthonormal) i j
        change ⟪(bP i : E), (bP j : E)⟫_ℂ = _
        rw [show ⟪(bP i : E), (bP j : E)⟫_ℂ = ⟪bP i, bP j⟫_ℂ from rfl, hbp]
        by_cases hkl : k = l
        · rw [ite_eq_left (hiff.mp hkl), ite_eq_left hkl]
        · rw [ite_eq_right (mt hiff.mpr hkl), ite_eq_right hkl]
  let Um : Matrix W W ℂ := Matrix.of fun x k => (bAll k) x
  have hUm_star : Umᴴ * Um = 1 := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Um, Matrix.of_apply, Matrix.one_apply]
    have h := (orthonormal_iff_ite.mp hbAll_on) k l
    rw [PiLp.inner_apply] at h
    convert h using 1
    refine Finset.sum_congr rfl fun x _ => by simp [RCLike.inner_apply', Complex.star_def, mul_comm]
  have hUm_unit : Um ∈ Matrix.unitaryGroup W ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    exact hUm_star
  refine ⟨⟨Um, hUm_unit⟩, ⟨fun r => eSum (Sum.inl r), fun r s h => Sum.inl.inj (eSum.injective h)⟩, fun r => ?_⟩
  funext x
  change (bAll (eSum (Sum.inl r))) x = u r x
  dsimp only [bAll]
  rw [eSum.symm_apply_apply]

/-! ### Exact Fock Tensor Factorization `ι_{S_out} : Fock ↥W → Fock Λ` and `state_expect_sub_qfState_le` -/

private def extW {Λ : Type*} [DecidableEq Λ] (W : Finset Λ) (v : ↥W → ℂ) : Λ → ℂ :=
  fun x => if hx : x ∈ W then v ⟨x, hx⟩ else 0

private lemma sum_extW_eq {Λ M : Type*} [Fintype Λ] [DecidableEq Λ] [AddCommMonoid M]
    (W : Finset Λ) (f : ↥W → M) :
    (∑ x : Λ, if hx : x ∈ W then f ⟨x, hx⟩ else 0) = ∑ x : ↥W, f x := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Λ => x ∈ W)]
  have h0 : ∑ x ∈ Finset.univ.filter (fun x : Λ => x ∉ W), (if hx : x ∈ W then f ⟨x, hx⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
  rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_attach W]
  exact Finset.sum_congr rfl fun x _ => by simp [x.2]

private lemma extW_quad_eq {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (W : Finset Λ)
    (A : Matrix Λ Λ ℂ) (u v : ↥W → ℂ) :
    star (extW W v) ⬝ᵥ A *ᵥ extW W u =
      star v ⬝ᵥ (Matrix.of fun x y : ↥W => A x.1 y.1) *ᵥ u := by
  have hinner : ∀ x : Λ, (A *ᵥ extW W u) x = ∑ y : ↥W, A x y.1 * u y := fun x => by
    rw [Matrix.mulVec, dotProduct, ← sum_extW_eq W (fun y : ↥W => A x y.1 * u y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold extW
    by_cases hy : y ∈ W
    · rw [dite_eq_left hy, dite_eq_left hy]
    · rw [dite_eq_right hy, dite_eq_right hy, mul_zero]
  have hL : star (extW W v) ⬝ᵥ A *ᵥ extW W u =
      ∑ x : ↥W, star (v x) * ∑ y : ↥W, A x.1 y.1 * u y := by
    rw [dotProduct, ← sum_extW_eq W (fun x : ↥W => star (v x) * ∑ y : ↥W, A x.1 y.1 * u y)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, hinner x]
    unfold extW
    by_cases hx : x ∈ W
    · rw [dite_eq_left hx, dite_eq_left hx]
    · rw [dite_eq_right hx, dite_eq_right hx, star_zero, zero_mul]
  rw [hL]
  rfl

private lemma modeCre_extW {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (W : Finset Λ) (v : ↥W → ℂ) :
    modeCre (extW W v) = ∑ x : ↥W, (v x) • create x.1 := by
  unfold modeCre extW
  have h := sum_extW_eq W (fun x : ↥W => (v x) • create x.1)
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

private lemma modeAnn_extW {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (W : Finset Λ) (v : ↥W → ℂ) :
    modeAnn (extW W v) = ∑ x : ↥W, (star (v x)) • annihilate x.1 := by
  have h := congrArg LinearMap.adjoint (modeCre_extW W v)
  rw [modeAnn_eq_adjoint_modeCre, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [end_adjoint_smul]
  unfold create
  rw [LinearMap.adjoint_adjoint]

/-- Creation product along a list of sites of `W`, acting on `Fock Λ`. -/
private def creSiteLift {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {W : Finset Λ} :
    List ↥W → Module.End ℂ (Fock Λ)
  | [] => 1
  | x :: xs => create x.1 * creSiteLift xs

private lemma creSiteLift_mul_mem {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {W : Finset Λ}
    (x : ↥W) : ∀ l : List ↥W, x ∈ l → create x.1 * creSiteLift l = 0
  | [], h => by simp at h
  | a :: t, h => by
    simp only [creSiteLift]
    rcases List.mem_cons.mp h with rfl | ht
    · have hsq : create x.1 * create x.1 = 0 := by
        have h2 : (2 : ℂ) • (create x.1 * create x.1) = 0 := by
          rw [two_smul]; exact site_cre_cre_anticomm x.1 x.1
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [← mul_assoc, hsq, zero_mul]
    · have hcomm : create x.1 * create a.1 = -(create a.1 * create x.1) :=
        eq_neg_of_add_eq_zero_left (site_cre_cre_anticomm x.1 a.1)
      rw [← mul_assoc, hcomm, neg_mul, mul_assoc, creSiteLift_mul_mem x t ht, mul_zero, neg_zero]

private lemma creSiteLift_insertSorted {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {W : Finset Λ}
    (x : ↥W) : ∀ {l : List ↥W},
      (l.Pairwise fun a b => Fintype.equivFin ↥W a < Fintype.equivFin ↥W b) → x ∉ l →
      create x.1 * creSiteLift l =
        ((∏ j ∈ l.toFinset, orbSign j x : ℝ) : ℂ) • creSiteLift (insertSorted x l)
  | [], _, _ => by simp [creSiteLift, insertSorted]
  | a :: t, hl, hxn => by
    rw [List.pairwise_cons] at hl
    have hat : a ∉ t := fun h => lt_irrefl _ (hl.1 a h)
    have hxt : x ∉ t := fun h => hxn (List.mem_cons_of_mem a h)
    have htoF : (a :: t).toFinset = insert a t.toFinset := by simp
    have haF : a ∉ t.toFinset := by simpa using hat
    rw [htoF, Finset.prod_insert haF, Complex.ofReal_mul]
    unfold insertSorted creSiteLift
    split_ifs with hlt
    · have horb : orbSign a x = 1 := by unfold orbSign; rw [ite_eq_right (not_lt.mpr hlt.le)]
      have ht_orb : ∀ j ∈ t.toFinset, orbSign j x = 1 := fun j hj => by
        have hjt : j ∈ t := List.mem_toFinset.mp hj
        unfold orbSign
        rw [ite_eq_right (not_lt.mpr (lt_trans hlt (hl.1 j hjt)).le)]
      rw [horb, Finset.prod_eq_one ht_orb, Complex.ofReal_one, one_mul, one_smul]
      rfl
    · have hne : x ≠ a := fun h => hxn (h ▸ List.mem_cons_self ..)
      have hgt : Fintype.equivFin ↥W a < Fintype.equivFin ↥W x :=
        lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne ((Fintype.equivFin ↥W).injective h.symm))
      have horb : orbSign a x = -1 := by unfold orbSign; rw [ite_eq_left hgt]
      have hcomm : create x.1 * create a.1 = -(create a.1 * create x.1) :=
        eq_neg_of_add_eq_zero_left (site_cre_cre_anticomm x.1 a.1)
      rw [← mul_assoc, hcomm, neg_mul, mul_assoc, creSiteLift_insertSorted x hl.2 hxt,
        mul_smul_comm, ← neg_smul, horb, Complex.ofReal_neg, Complex.ofReal_one]
      simp [creSiteLift]

private lemma creSiteLift_single_support {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {W : Finset Λ}
    (S_out : Finset Λ) (hSout : Disjoint S_out W) :
    ∀ (l : List ↥W), l.Nodup →
      ∃ c : ℝ, c * c = 1 ∧
        creSiteLift l (EuclideanSpace.single S_out (1 : ℂ)) =
          (c : ℂ) • EuclideanSpace.single ((l.toFinset.image Subtype.val) ∪ S_out) (1 : ℂ)
  | [], _ => ⟨1, one_mul 1, by simp [creSiteLift]⟩
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨c, hc, hrec⟩ := creSiteLift_single_support S_out hSout t hnd.2
    simp only [creSiteLift, Module.End.mul_apply, hrec, map_smul]
    set U : Finset Λ := (t.toFinset.image Subtype.val) ∪ S_out with hU
    have haU : a.1 ∉ U := by
      rw [hU, Finset.mem_union, Finset.mem_image]
      rintro (⟨b, hb, hba⟩ | haS)
      · exact hnd.1 (List.mem_toFinset.mp (Subtype.ext hba ▸ hb))
      · exact Finset.disjoint_left.mp hSout haS a.2
    have hcreU : create a.1 (EuclideanSpace.single U (1 : ℂ)) =
        (jwSign a.1 U : ℂ) • EuclideanSpace.single (insert a.1 U) (1 : ℂ) := by
      ext T
      rw [create_apply', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      by_cases haT : a.1 ∈ T
      · rw [ite_eq_left haT]
        by_cases hTU : T = insert a.1 U
        · subst hTU; simp [Finset.erase_insert haU]
        · have hne : T.erase a.1 ≠ U := fun h => hTU (by rw [← Finset.insert_erase haT, h])
          simp [hTU, hne]
      · have hne : T ≠ insert a.1 U := fun h => haT (h ▸ Finset.mem_insert_self _ _)
        simp [haT, hne]
    rw [hcreU, smul_smul, ← Complex.ofReal_mul]
    refine ⟨c * jwSign a.1 U, by
      calc (c * jwSign a.1 U) * (c * jwSign a.1 U) = (c * c) * (jwSign a.1 U * jwSign a.1 U) := by ring
        _ = 1 := by rw [hc, jwSign_sq', one_mul], ?_⟩
    congr 2
    ext z; simp [hU]

/-- Isometric embedding `ι_{S_out} : Fock ↥W →ₗ[ℂ] Fock Λ` for `S_out ⊆ Wᶜ`. -/
private def fockEmbed {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (W : Finset Λ) (S_out : Finset Λ) :
    Fock ↥W →ₗ[ℂ] Fock Λ where
  toFun ψ := ∑ T : Finset ↥W, (ψ T) • creSiteLift (sortedList T) (EuclideanSpace.single S_out (1 : ℂ))
  map_add' ψ χ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun T _ => add_smul (ψ T) (χ T) _
  map_smul' c ψ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun T _ => by simp [smul_smul]

private lemma fockEmbed_single {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (W : Finset Λ) (S_out : Finset Λ)
    (T : Finset ↥W) :
    fockEmbed W S_out (EuclideanSpace.single T (1 : ℂ)) =
      creSiteLift (sortedList T) (EuclideanSpace.single S_out (1 : ℂ)) := by
  change ∑ T' : Finset ↥W, ((EuclideanSpace.single T (1 : ℂ) : Fock ↥W) T') • _ = _
  rw [Finset.sum_eq_single T]
  · simp
  · intro T' _ hT'; simp [hT']
  · intro h; exact absurd (Finset.mem_univ T) h

private lemma fockEmbed_comp_create {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (W : Finset Λ)
    (S_out : Finset Λ) (x : ↥W) :
    fockEmbed W S_out ∘ₗ create x = create x.1 ∘ₗ fockEmbed W S_out := by
  apply LinearMap.ext; intro ψ
  have hψ : ψ = ∑ T : Finset ↥W, (ψ T) • EuclideanSpace.single T (1 : ℂ) := by
    ext T
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single T]
    · simp
    · intro T' _ hT'; simp [hT']
    · intro h; exact absurd (Finset.mem_univ T) h
  rw [hψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [map_smul, map_smul]; congr 1
  simp only [LinearMap.comp_apply, fockEmbed_single]
  have hcre : create x (EuclideanSpace.single T (1 : ℂ)) =
      if x ∈ T then 0 else (jwSign x T : ℂ) • EuclideanSpace.single (insert x T) (1 : ℂ) := by
    ext T'; rw [create_apply']
    by_cases hx : x ∈ T
    · rw [ite_eq_left hx]
      by_cases hxT' : x ∈ T'
      · have hne : T'.erase x ≠ T := fun h => Finset.notMem_erase x T' (h ▸ hx)
        simp [hxT', hne]
      · simp [hxT']
    · rw [ite_eq_right hx]
      by_cases hxT' : x ∈ T'
      · rw [ite_eq_left hxT']
        by_cases hTT' : T' = insert x T
        · subst hTT'; simp [Finset.erase_insert hx]
        · have hne : T'.erase x ≠ T := fun h => hTT' (by rw [← Finset.insert_erase hxT', h])
          simp [hTT', hne]
      · have hne : T' ≠ insert x T := fun h => hxT' (h ▸ Finset.mem_insert_self x T)
        simp [hxT', hne]
  rw [hcre, ← Module.End.mul_apply]
  by_cases hx : x ∈ T
  · rw [ite_eq_left hx, map_zero, creSiteLift_mul_mem x (sortedList T) (mem_sortedList.mpr hx),
      LinearMap.zero_apply]
  · rw [ite_eq_right hx, map_smul, fockEmbed_single,
      creSiteLift_insertSorted x (sortedList_pairwise T) (by simpa [mem_sortedList] using hx),
      sortedList_toFinset]
    have hsort : insertSorted x (sortedList T) = sortedList (insert x T) :=
      sortedList_eq_of_perm
        (insertSorted_pairwise x (sortedList_pairwise T) (by simpa [mem_sortedList] using hx))
        (sortedList_pairwise (insert x T))
        (fun z => by simp [mem_insertSorted, mem_sortedList])
    rw [hsort]; rfl

private lemma fockEmbed_inner {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (W : Finset Λ)
    {S₁ S₂ : Finset Λ} (hS₁ : Disjoint S₁ W) (hS₂ : Disjoint S₂ W) (ψ χ : Fock ↥W) :
    ⟪fockEmbed W S₁ ψ, fockEmbed W S₂ χ⟫_ℂ = if S₁ = S₂ then ⟪ψ, χ⟫_ℂ else 0 := by
  have hsingle : ∀ T₁ T₂ : Finset ↥W,
      ⟪fockEmbed W S₁ (EuclideanSpace.single T₁ (1 : ℂ)),
        fockEmbed W S₂ (EuclideanSpace.single T₂ (1 : ℂ))⟫_ℂ =
      if S₁ = S₂ ∧ T₁ = T₂ then 1 else 0 := by
    intro T₁ T₂
    rw [fockEmbed_single, fockEmbed_single]
    obtain ⟨c₁, hc₁, h1⟩ := creSiteLift_single_support S₁ hS₁ (sortedList T₁) (sortedList_nodup T₁)
    obtain ⟨c₂, hc₂, h2⟩ := creSiteLift_single_support S₂ hS₂ (sortedList T₂) (sortedList_nodup T₂)
    rw [h1, h2, sortedList_toFinset, sortedList_toFinset, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left, map_one, one_mul]
    have hEq : (T₁.image Subtype.val ∪ S₁ = T₂.image Subtype.val ∪ S₂) ↔ (S₁ = S₂ ∧ T₁ = T₂) := by
      constructor
      · intro hU
        have hS : S₁ = S₂ := by
          ext z; constructor <;> intro hz
          · have hzW : z ∉ W := Finset.disjoint_left.mp hS₁ hz
            have hzU : z ∈ T₂.image Subtype.val ∪ S₂ := hU ▸ Finset.mem_union_right _ hz
            rcases Finset.mem_union.mp hzU with himg | hz2
            · rcases Finset.mem_image.mp himg with ⟨b, _, rfl⟩; exact absurd b.2 hzW
            · exact hz2
          · have hzW : z ∉ W := Finset.disjoint_left.mp hS₂ hz
            have hzU : z ∈ T₁.image Subtype.val ∪ S₁ := hU.symm ▸ Finset.mem_union_right _ hz
            rcases Finset.mem_union.mp hzU with himg | hz1
            · rcases Finset.mem_image.mp himg with ⟨b, _, rfl⟩; exact absurd b.2 hzW
            · exact hz1
        refine ⟨hS, ?_⟩
        ext x; constructor <;> intro hx
        · have hxU : x.1 ∈ T₂.image Subtype.val ∪ S₂ :=
            hU ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
          rcases Finset.mem_union.mp hxU with himg | hxS
          · rcases Finset.mem_image.mp himg with ⟨b, hb, hbx⟩; exact Subtype.ext hbx ▸ hb
          · exact absurd hxS (Finset.disjoint_right.mp hS₂ x.2)
        · have hxU : x.1 ∈ T₁.image Subtype.val ∪ S₁ :=
            hU.symm ▸ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
          rcases Finset.mem_union.mp hxU with himg | hxS
          · rcases Finset.mem_image.mp himg with ⟨b, hb, hbx⟩; exact Subtype.ext hbx ▸ hb
          · exact absurd hxS (Finset.disjoint_right.mp hS₁ x.2)
      · rintro ⟨rfl, rfl⟩; rfl
    by_cases hcond : S₁ = S₂ ∧ T₁ = T₂
    · rcases hcond with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩]
      have hsingle_self : (EuclideanSpace.single (T₁.image Subtype.val ∪ S₁) (1 : ℂ) : Fock Λ)
          (T₁.image Subtype.val ∪ S₁) = 1 := by
        change (PiLp.single 2 (T₁.image Subtype.val ∪ S₁) (1 : ℂ) : Fock Λ) (T₁.image Subtype.val ∪ S₁) = 1
        simp [PiLp.single_apply]
      have hc : c₁ = c₂ := by
        have h12 : (c₁ : ℂ) • EuclideanSpace.single (T₁.image Subtype.val ∪ S₁) (1 : ℂ) =
            (c₂ : ℂ) • EuclideanSpace.single (T₁.image Subtype.val ∪ S₁) (1 : ℂ) := by
          rw [← sortedList_toFinset T₁, ← h1, h2]
        have hval := congrArg (fun v : Fock Λ => v (T₁.image Subtype.val ∪ S₁)) h12
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hsingle_self, mul_one] at hval
        exact Complex.ofReal_injective hval
      subst hc
      rw [hsingle_self, mul_one, Complex.conj_ofReal, ← Complex.ofReal_mul, hc₁, Complex.ofReal_one]
    · have hne : T₂.image Subtype.val ∪ S₂ ≠ T₁.image Subtype.val ∪ S₁ :=
        fun h => hcond (hEq.mp h.symm)
      have hsingle_ne : (EuclideanSpace.single (T₂.image Subtype.val ∪ S₂) (1 : ℂ) : Fock Λ)
          (T₁.image Subtype.val ∪ S₁) = 0 := by
        change (PiLp.single 2 (T₂.image Subtype.val ∪ S₂) (1 : ℂ) : Fock Λ) (T₁.image Subtype.val ∪ S₁) = 0
        simp [PiLp.single_apply, hne.symm]
      rw [ite_eq_right hcond, hsingle_ne, mul_zero, mul_zero]
  have h1 : fockEmbed W S₁ ψ = ∑ T₁, (ψ T₁) • fockEmbed W S₁ (EuclideanSpace.single T₁ 1) := by
    simp_rw [fockEmbed_single]; rfl
  have h2 : fockEmbed W S₂ χ = ∑ T₂, (χ T₂) • fockEmbed W S₂ (EuclideanSpace.single T₂ 1) := by
    simp_rw [fockEmbed_single]; rfl
  rw [h1, h2]
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, hsingle]
  by_cases hS : S₁ = S₂
  · subst hS
    rw [ite_eq_left rfl, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun T₁ _ => ?_
    rw [Finset.sum_eq_single T₁]
    · simp [mul_comm]
    · intro T₂ _ hT₂; simp [Ne.symm hT₂]
    · intro h; exact absurd (Finset.mem_univ T₁) h
  · rw [ite_eq_right hS]
    refine Finset.sum_eq_zero fun T₁ _ => Finset.sum_eq_zero fun T₂ _ => by simp [hS]

private lemma fockEmbed_comp_annihilate {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (W : Finset Λ)
    {S_out : Finset Λ} (hSout : Disjoint S_out W) (x : ↥W) :
    fockEmbed W S_out ∘ₗ annihilate x = annihilate x.1 ∘ₗ fockEmbed W S_out := by
  have hann_out : annihilate x.1 (EuclideanSpace.single S_out (1 : ℂ)) = 0 := by
    ext T; rw [annihilate_apply']
    by_cases hxT : x.1 ∈ T
    · simp [hxT]
    · have hne : insert x.1 T ≠ S_out := fun h =>
        Finset.disjoint_left.mp hSout (h ▸ Finset.mem_insert_self x.1 T) x.2
      simp [hxT, hne]
  have hann_lift : ∀ (l : List ↥W), x ∉ l →
      annihilate x.1 (creSiteLift l (EuclideanSpace.single S_out (1 : ℂ))) = 0 := by
    intro l; induction l with
    | nil => intro _; simpa [creSiteLift] using hann_out
    | cons a t ih =>
      intro hxn
      have hxa : x.1 ≠ a.1 := fun h => hxn (Subtype.ext h ▸ List.mem_cons_self ..)
      have hxt : x ∉ t := fun h => hxn (List.mem_cons_of_mem a h)
      have hcomm : annihilate x.1 * create a.1 = -(create a.1 * annihilate x.1) := by
        have h := site_ann_cre_anticomm x.1 a.1
        rw [ite_eq_right hxa, zero_smul] at h
        exact eq_neg_of_add_eq_zero_left h
      simp only [creSiteLift]
      rw [← Module.End.mul_apply, ← mul_assoc, hcomm, neg_mul, mul_assoc, LinearMap.neg_apply,
        Module.End.mul_apply, Module.End.mul_apply, ih hxt, LinearMap.map_zero, neg_zero]
  apply LinearMap.ext; intro ψ
  have hψ : ψ = ∑ T : Finset ↥W, (ψ T) • EuclideanSpace.single T (1 : ℂ) := by
    ext T
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single T]
    · simp
    · intro T' _ hT'; simp [hT']
    · intro h; exact absurd (Finset.mem_univ T) h
  rw [hψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [map_smul, map_smul]; congr 1
  simp only [LinearMap.comp_apply, fockEmbed_single]
  by_cases hx : x ∈ T
  · have hannT : annihilate x (EuclideanSpace.single T (1 : ℂ)) =
        (jwSign x (T.erase x) : ℂ) • EuclideanSpace.single (T.erase x) (1 : ℂ) := by
      ext T'; rw [annihilate_apply', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hxT' : x ∈ T'
      · have hne : T' ≠ T.erase x := fun h => Finset.notMem_erase x T (h ▸ hxT')
        simp [hxT', hne]
      · rw [ite_eq_right hxT']
        by_cases hTe : T' = T.erase x
        · subst hTe; simp [Finset.insert_erase hx]
        · have hne : insert x T' ≠ T := fun h => hTe (by rw [← h, Finset.erase_insert hxT'])
          simp [hTe, hne]
    rw [hannT, map_smul, fockEmbed_single]
    have hcre := congrArg (fun f => f (EuclideanSpace.single (T.erase x) (1 : ℂ)))
      (fockEmbed_comp_create W S_out x)
    simp only [LinearMap.comp_apply, fockEmbed_single] at hcre
    have hcreT : create x (EuclideanSpace.single (T.erase x) (1 : ℂ)) =
        (jwSign x (T.erase x) : ℂ) • EuclideanSpace.single T (1 : ℂ) := by
      ext T'; rw [create_apply', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hxT' : x ∈ T'
      · rw [ite_eq_left hxT']
        by_cases hTT' : T' = T
        · subst hTT'; simp
        · have hne : T'.erase x ≠ T.erase x := fun h => hTT' (by
            rw [← Finset.insert_erase hxT', ← Finset.insert_erase hx, h])
          simp [hTT', hne]
      · have hne : T' ≠ T := fun h => hxT' (h ▸ hx)
        simp [hxT', hne]
    rw [hcreT, map_smul, fockEmbed_single] at hcre
    have hsq : (jwSign x (T.erase x) : ℂ) * (jwSign x (T.erase x) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, jwSign_sq', Complex.ofReal_one]
    have hT_eq : creSiteLift (sortedList T) (EuclideanSpace.single S_out (1 : ℂ)) =
        (jwSign x (T.erase x) : ℂ) • create x.1 (creSiteLift (sortedList (T.erase x)) (EuclideanSpace.single S_out (1 : ℂ))) := by
      rw [← hcre, smul_smul, hsq, one_smul]
    rw [hT_eq, map_smul, ← Module.End.mul_apply]
    have hcomm : annihilate x.1 * create x.1 = (1 : Module.End ℂ (Fock Λ)) - create x.1 * annihilate x.1 := by
      have h := site_ann_cre_anticomm x.1 x.1
      rw [ite_eq_left rfl, one_smul] at h
      exact eq_sub_of_add_eq h
    rw [hcomm, LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply,
      hann_lift (sortedList (T.erase x)) (by simp [mem_sortedList]), LinearMap.map_zero, sub_zero]
  · have hann0 : annihilate x (EuclideanSpace.single T (1 : ℂ)) = 0 := by
      ext T'; rw [annihilate_apply']
      by_cases hxT' : x ∈ T'
      · simp [hxT']
      · have hne : insert x T' ≠ T := fun h => hx (h ▸ Finset.mem_insert_self x T')
        simp [hxT', hne]
    rw [hann0, LinearMap.map_zero, hann_lift (sortedList T) (by simpa [mem_sortedList] using hx)]

private lemma fockEmbed_comp_modeCre {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (W : Finset Λ)
    (S_out : Finset Λ) (v : ↥W → ℂ) :
    fockEmbed W S_out ∘ₗ modeCre v = modeCre (extW W v) ∘ₗ fockEmbed W S_out := by
  apply LinearMap.ext; intro ψ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, modeCre_extW]
  unfold modeCre
  simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
  refine Finset.sum_congr rfl fun x _ => congrArg ((v x) • ·) ?_
  exact congrArg (fun g => g ψ) (fockEmbed_comp_create W S_out x)

private lemma fockEmbed_comp_modeAnn {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (W : Finset Λ)
    {S_out : Finset Λ} (hSout : Disjoint S_out W) (v : ↥W → ℂ) :
    fockEmbed W S_out ∘ₗ modeAnn v = modeAnn (extW W v) ∘ₗ fockEmbed W S_out := by
  apply LinearMap.ext; intro ψ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, modeAnn_extW]
  unfold modeAnn
  simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
  refine Finset.sum_congr rfl fun x _ => congrArg ((star (v x)) • ·) ?_
  exact congrArg (fun g => g ψ) (fockEmbed_comp_annihilate W hSout x)

private lemma fockEmbed_decomp {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (W : Finset Λ)
    (ψ : Fock Λ) :
    ψ = ∑ S_out ∈ Wᶜ.powerset, fockEmbed W S_out (LinearMap.adjoint (fockEmbed W S_out) ψ) := by
  apply ext_inner_right ℂ; intro χ
  -- Both sides agree on every basis vector `EuclideanSpace.single U 1`
  suffices hbasis : ∀ U : Finset Λ,
      EuclideanSpace.single U (1 : ℂ) =
      ∑ S_out ∈ Wᶜ.powerset, fockEmbed W S_out (LinearMap.adjoint (fockEmbed W S_out) (EuclideanSpace.single U (1 : ℂ))) by
    have hψ : ψ = ∑ U : Finset Λ, (ψ U) • EuclideanSpace.single U (1 : ℂ) := by
      ext U
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single U]
      · simp
      · intro U' _ hU'; simp [hU']
      · intro h; exact absurd (Finset.mem_univ U) h
    conv_lhs => rw [hψ]
    conv_rhs => rw [hψ]
    simp only [map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [← Finset.smul_sum, ← hbasis U]
  intro U
  let S₀ : Finset Λ := U \ W
  let T₀ : Finset ↥W := Finset.univ.filter fun x : ↥W => x.1 ∈ U
  have hS₀_mem : S₀ ∈ Wᶜ.powerset := Finset.mem_powerset.mpr fun z hz =>
    Finset.mem_compl.mpr (Finset.mem_sdiff.mp hz).2
  have hS₀_disj : Disjoint S₀ W := Finset.disjoint_left.mpr fun z hz => (Finset.mem_sdiff.mp hz).2
  have hU_eq : T₀.image Subtype.val ∪ S₀ = U := by
    ext z; simp only [T₀, S₀, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff]
    by_cases hz : z ∈ W
    · constructor
      · rintro (⟨b, hb, rfl⟩ | ⟨_, h2⟩)
        · exact hb
        · exact absurd hz h2
      · intro hzu; exact Or.inl ⟨⟨z, hz⟩, hzu, rfl⟩
    · constructor
      · rintro (⟨b, _, rfl⟩ | ⟨h1, _⟩)
        · exact absurd b.2 hz
        · exact h1
      · intro hzu; exact Or.inr ⟨hzu, hz⟩
  obtain ⟨c, hc, hlift⟩ := creSiteLift_single_support S₀ hS₀_disj (sortedList T₀) (sortedList_nodup T₀)
  rw [sortedList_toFinset, hU_eq] at hlift
  have hsqC : (c : ℂ) * (c : ℂ) = 1 := by rw [← Complex.ofReal_mul, hc, Complex.ofReal_one]
  have hsingleU : EuclideanSpace.single U (1 : ℂ) =
      fockEmbed W S₀ ((c : ℂ) • EuclideanSpace.single T₀ (1 : ℂ)) := by
    rw [map_smul, fockEmbed_single, hlift, smul_smul, hsqC, one_smul]
  rw [Finset.sum_eq_single S₀]
  · conv_rhs => rw [hsingleU]
    have hadj : LinearMap.adjoint (fockEmbed W S₀) (fockEmbed W S₀ ((c : ℂ) • EuclideanSpace.single T₀ (1 : ℂ))) =
        (c : ℂ) • EuclideanSpace.single T₀ (1 : ℂ) := by
      apply ext_inner_left ℂ; intro φ
      rw [LinearMap.adjoint_inner_right, fockEmbed_inner W hS₀_disj hS₀_disj, ite_eq_left rfl]
    rw [hadj, ← hsingleU]
  · intro S₁ hS₁ hne
    have hS₁_disj : Disjoint S₁ W := Finset.disjoint_left.mpr fun z hz =>
      Finset.mem_compl.mp (Finset.mem_powerset.mp hS₁ hz)
    have hzero : LinearMap.adjoint (fockEmbed W S₁) (EuclideanSpace.single U (1 : ℂ)) = 0 := by
      apply ext_inner_left ℂ; intro φ
      rw [hsingleU, LinearMap.adjoint_inner_right, fockEmbed_inner W hS₁_disj hS₀_disj,
        ite_eq_right hne, inner_zero_right]
    rw [hzero, map_zero]
  · intro h; exact absurd hS₀_mem h

/-- Lifting ANY operator `A_W` on `Fock ↥W` block-diagonally across `S_out ⊆ Wᶜ` onto `Fock Λ`. -/
private def liftOpW {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (W : Finset Λ)
    (A_W : Module.End ℂ (Fock ↥W)) : Module.End ℂ (Fock Λ) :=
  ∑ S_out ∈ Wᶜ.powerset, fockEmbed W S_out ∘ₗ A_W ∘ₗ LinearMap.adjoint (fockEmbed W S_out)

private lemma liftOpW_apply_fockEmbed {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (W : Finset Λ)
    (A_W : Module.End ℂ (Fock ↥W)) {S_out : Finset Λ} (hSout : Disjoint S_out W) (ψ : Fock ↥W) :
    liftOpW W A_W (fockEmbed W S_out ψ) = fockEmbed W S_out (A_W ψ) := by
  have hmem : S_out ∈ Wᶜ.powerset := Finset.mem_powerset.mpr fun z hz =>
    Finset.mem_compl.mpr (Finset.disjoint_left.mp hSout hz)
  unfold liftOpW
  rw [LinearMap.sum_apply, Finset.sum_eq_single S_out]
  · simp only [LinearMap.comp_apply]
    congr 1; congr 1
    apply ext_inner_left ℂ; intro φ
    rw [LinearMap.adjoint_inner_right, fockEmbed_inner W hSout hSout, ite_eq_left rfl]
  · intro S₁ hS₁ hne
    have hS₁_disj : Disjoint S₁ W := Finset.disjoint_left.mpr fun z hz =>
      Finset.mem_compl.mp (Finset.mem_powerset.mp hS₁ hz)
    simp only [LinearMap.comp_apply]
    have h0 : LinearMap.adjoint (fockEmbed W S₁) (fockEmbed W S_out ψ) = 0 := by
      apply ext_inner_left ℂ; intro φ
      rw [LinearMap.adjoint_inner_right, fockEmbed_inner W hS₁_disj hSout, ite_eq_right hne, inner_zero_right]
    rw [h0, map_zero, map_zero]
  · intro h; exact absurd hmem h

private lemma liftOpW_norm_le {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (W : Finset Λ)
    (A_W : Module.End ℂ (Fock ↥W)) {M : ℝ} (hM : 0 ≤ M) (hA : ∀ ψ : Fock ↥W, ‖A_W ψ‖ ≤ M * ‖ψ‖)
    (χ : Fock Λ) : ‖liftOpW W A_W χ‖ ≤ M * ‖χ‖ := by
  have hpyth : ∀ (g : Finset Λ → Fock ↥W),
      ‖∑ S_out ∈ Wᶜ.powerset, fockEmbed W S_out (g S_out)‖ ^ 2 =
      ∑ S_out ∈ Wᶜ.powerset, ‖g S_out‖ ^ 2 := fun g => by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    simp_rw [inner_sum]
    rw [RCLike.re_to_complex, Complex.re_sum]
    refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
    have hS₁_disj : Disjoint S₁ W := Finset.disjoint_left.mpr fun z hz =>
      Finset.mem_compl.mp (Finset.mem_powerset.mp hS₁ hz)
    rw [Finset.sum_eq_single S₁]
    · rw [fockEmbed_inner W hS₁_disj hS₁_disj, ite_eq_left rfl, ← RCLike.re_to_complex,
        inner_self_eq_norm_sq (𝕜 := ℂ)]
    · intro S₂ hS₂ hne
      have hS₂_disj : Disjoint S₂ W := Finset.disjoint_left.mpr fun z hz =>
        Finset.mem_compl.mp (Finset.mem_powerset.mp hS₂ hz)
      rw [fockEmbed_inner W hS₁_disj hS₂_disj, ite_eq_right hne.symm]
    · intro h; exact absurd hS₁ h
  have hχ : χ = ∑ S_out ∈ Wᶜ.powerset, fockEmbed W S_out (LinearMap.adjoint (fockEmbed W S_out) χ) :=
    fockEmbed_decomp W χ
  have hL : liftOpW W A_W χ =
      ∑ S_out ∈ Wᶜ.powerset, fockEmbed W S_out (A_W (LinearMap.adjoint (fockEmbed W S_out) χ)) := by
    conv_lhs => rw [hχ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun S_out hSout => ?_
    have hd : Disjoint S_out W := Finset.disjoint_left.mpr fun z hz =>
      Finset.mem_compl.mp (Finset.mem_powerset.mp hSout hz)
    exact liftOpW_apply_fockEmbed W A_W hd _
  have hsq : ‖liftOpW W A_W χ‖ ^ 2 ≤ (M * ‖χ‖) ^ 2 := by
    rw [hL, hpyth, mul_pow]
    conv_rhs => rw [hχ, hpyth, Finset.mul_sum]
    refine Finset.sum_le_sum fun S_out _ => ?_
    calc ‖A_W (LinearMap.adjoint (fockEmbed W S_out) χ)‖ ^ 2
        ≤ (M * ‖LinearMap.adjoint (fockEmbed W S_out) χ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hA _) 2
      _ = M ^ 2 * ‖LinearMap.adjoint (fockEmbed W S_out) χ‖ ^ 2 := mul_pow _ _ 2
  nlinarith [norm_nonneg (liftOpW W A_W χ), mul_nonneg hM (norm_nonneg χ)]

private lemma liftOpW_mul {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (W : Finset Λ)
    (A B : Module.End ℂ (Fock ↥W)) :
    liftOpW W (A * B) = liftOpW W A * liftOpW W B := by
  apply LinearMap.ext; intro χ
  rw [fockEmbed_decomp W χ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S_out hSout => ?_
  have hd : Disjoint S_out W := Finset.disjoint_left.mpr fun z hz =>
    Finset.mem_compl.mp (Finset.mem_powerset.mp hSout hz)
  rw [Module.End.mul_apply, liftOpW_apply_fockEmbed W B hd, liftOpW_apply_fockEmbed W A hd,
    liftOpW_apply_fockEmbed W (A * B) hd, Module.End.mul_apply]

private lemma liftOpW_adjoint {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (W : Finset Λ)
    (A : Module.End ℂ (Fock ↥W)) :
    LinearMap.adjoint (liftOpW W A) = liftOpW W (LinearMap.adjoint A) := by
  unfold liftOpW
  rw [map_sum]
  refine Finset.sum_congr rfl fun S_out _ => ?_
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, LinearMap.comp_assoc]

private lemma liftOpW_eq_of_intertwine {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (W : Finset Λ)
    (A_W : Module.End ℂ (Fock ↥W)) (A_Λ : Module.End ℂ (Fock Λ))
    (h : ∀ S_out ∈ Wᶜ.powerset, fockEmbed W S_out ∘ₗ A_W = A_Λ ∘ₗ fockEmbed W S_out) :
    liftOpW W A_W = A_Λ := by
  apply LinearMap.ext; intro χ
  conv_lhs => rw [fockEmbed_decomp W χ]
  conv_rhs => rw [fockEmbed_decomp W χ]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun S_out hSout => ?_
  have hd : Disjoint S_out W := Finset.disjoint_left.mpr fun z hz =>
    Finset.mem_compl.mp (Finset.mem_powerset.mp hSout hz)
  rw [liftOpW_apply_fockEmbed W A_W hd]
  exact congrArg (fun (g : Fock ↥W →ₗ[ℂ] Fock Λ) => g (LinearMap.adjoint (fockEmbed W S_out) χ)) (h S_out hSout)

private def creK {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (w : Fin K → (ι → ℂ)) (A : Finset (Fin K)) : Module.End ℂ (Fock ι) :=
  modeCreProd (fun i : Fin A.card => w (A.orderEmbOfFin rfl i))

private def vacK {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (w : Fin K → (ι → ℂ)) : Module.End ℂ (Fock ι) :=
  ∑ D : Finset (Fin K), ((-1 : ℂ) ^ D.card) • (creK w D * LinearMap.adjoint (creK w D))

private lemma modeCreProd_cast {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    (h : m = n) (v : Fin m → (ι → ℂ)) :
    modeCreProd v = modeCreProd (fun i : Fin n => v (Fin.cast h.symm i)) := by
  subst h; rfl

private lemma modeCreProd_append {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ℕ}
    (f : Fin a → (ι → ℂ)) (g : Fin b → (ι → ℂ)) :
    modeCreProd f * modeCreProd g = modeCreProd (Fin.append f g) := by
  induction a with
  | zero =>
    simp only [modeCreProd, one_mul]
    refine (modeCreProd_cast (Nat.zero_add b).symm g).trans (congrArg modeCreProd (funext fun i => ?_))
    have hi : i = Fin.natAdd 0 (Fin.cast (Nat.zero_add b) i) := by ext; simp
    conv_rhs => rw [hi, Fin.append_right]
  | succ a' ih =>
    have h1 : modeCreProd f = modeCre (f 0) * modeCreProd (fun i => f i.succ) := rfl
    rw [h1, mul_assoc, ih (fun i => f i.succ)]
    let cvec : Fin (a' + b + 1) → (ι → ℂ) := Fin.cons (α := fun _ => ι → ℂ) (f 0) (Fin.append (fun i => f i.succ) g)
    have hcons : modeCre (f 0) * modeCreProd (Fin.append (fun i => f i.succ) g) =
        modeCreProd cvec := by
      change modeCre (f 0) * modeCreProd (Fin.append (fun i => f i.succ) g) =
        modeCre (cvec 0) * modeCreProd (fun i => cvec i.succ)
      simp [cvec]
    rw [hcons]
    refine (modeCreProd_cast (Nat.succ_add a' b).symm cvec).trans (congrArg modeCreProd (funext fun i => ?_))
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · have h0 : Fin.cast (Nat.succ_add a' b) (Fin.castAdd b (0 : Fin (a' + 1))) = 0 := by ext; simp
        rw [h0, Fin.append_left]; simp [cvec]
      · have hs : Fin.cast (Nat.succ_add a' b) (Fin.castAdd b j'.succ) = (Fin.castAdd b j').succ := by
          ext; simp
        rw [hs, Fin.append_left]; simp [cvec, Fin.append_left]
    · have hn : Fin.cast (Nat.succ_add a' b) (Fin.natAdd (a' + 1) j) = (Fin.natAdd a' j).succ := by
        ext; simp; omega
      rw [hn, Fin.append_right]; simp [cvec, Fin.append_right]

private lemma modeAnnProdRev_append {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ℕ}
    (f : Fin a → (ι → ℂ)) (g : Fin b → (ι → ℂ)) :
    modeAnnProdRev g * modeAnnProdRev f = modeAnnProdRev (Fin.append f g) := by
  have h := congrArg LinearMap.adjoint (modeCreProd_append f g)
  rwa [end_adjoint_mul, adjoint_modeCreProd, adjoint_modeCreProd, adjoint_modeCreProd] at h

private lemma modeCreProd_dup_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ℕ}
    (f : Fin a → (ι → ℂ)) (g : Fin b → (ι → ℂ)) (hdup : ∃ i j, f i = g j) :
    modeCreProd f * modeCreProd g = 0 := by
  have hmem_mul : ∀ {m : ℕ} (h : Fin m → (ι → ℂ)) (v : ι → ℂ), (∃ j, h j = v) →
      modeCre v * modeCreProd h = 0 := by
    intro m; induction m with
    | zero => intro _ _ ⟨j, _⟩; exact Fin.elim0 j
    | succ m' ih =>
      intro h v ⟨j, hj⟩
      change modeCre v * (modeCre (h 0) * modeCreProd (fun i => h i.succ)) = 0
      refine Fin.cases ?_ (fun i => ?_) j hj
      · intro h0; rw [← h0, ← mul_assoc, modeCre_mul_self, zero_mul]
      · intro hi
        have hcomm : modeCre v * modeCre (h 0) = -(modeCre (h 0) * modeCre v) :=
          eq_neg_of_add_eq_zero_left (modeCre_anticomm _ _)
        rw [← mul_assoc, hcomm, neg_mul, mul_assoc, ih (fun k => h k.succ) v ⟨i, hi⟩,
          mul_zero, neg_zero]
  have hmove : ∀ {m : ℕ} (h : Fin m → (ι → ℂ)) (v : ι → ℂ),
      modeCre v * modeCreProd h = ((-1 : ℂ) ^ m) • (modeCreProd h * modeCre v) := by
    intro m; induction m with
    | zero => intro _ _; simp [modeCreProd]
    | succ m' ihm =>
      intro h v
      change modeCre v * (modeCre (h 0) * modeCreProd (fun k => h k.succ)) =
        ((-1 : ℂ) ^ (m' + 1)) • ((modeCre (h 0) * modeCreProd (fun k => h k.succ)) * modeCre v)
      have hc : modeCre v * modeCre (h 0) = -(modeCre (h 0) * modeCre v) :=
        eq_neg_of_add_eq_zero_left (modeCre_anticomm _ _)
      rw [← mul_assoc, hc, neg_mul, mul_assoc, ihm (fun k => h k.succ) v, mul_smul_comm,
        ← neg_smul, ← mul_assoc, pow_succ]
      congr 1; ring
  have hmul_zero : ∀ {m : ℕ} (h : Fin m → (ι → ℂ)) (T : Module.End ℂ (Fock ι)),
      (∃ i, modeCre (h i) * T = 0) → modeCreProd h * T = 0 := by
    intro m; induction m with
    | zero => intro _ _ ⟨i, _⟩; exact Fin.elim0 i
    | succ m' ih =>
      intro h T ⟨i, hi⟩
      change modeCre (h 0) * modeCreProd (fun k => h k.succ) * T = 0
      refine Fin.cases ?_ (fun k => ?_) i hi
      · intro h0
        rw [hmove (fun k => h k.succ) (h 0), smul_mul_assoc, mul_assoc, h0, mul_zero, smul_zero]
      · intro hk
        rw [mul_assoc, ih (fun j => h j.succ) T ⟨k, hk⟩, mul_zero]
  rcases hdup with ⟨i, j, hij⟩
  exact hmul_zero f (modeCreProd g) ⟨i, hmem_mul g (f i) ⟨j, hij.symm⟩⟩

set_option maxHeartbeats 1200000 in
/-- **Finite-`K` Mode Truncation Comparison (`state_expect_sub_qfState_le`):**
For any finite `Λ`, window `W ⊆ Λ`, orthonormal family `u : Fin K → (↥W → ℂ)` with projection
`P_K = ∑ r, |u r⟩⟨u r|`, particle-number-conserving state `ρ` on `Fock Λ` with 1-RDM `γ`,
matrix `0 ≤ G ≤ 1` on `↥W`, and bounded function `f : Finset ↥W → ℝ` with `|f| ≤ M`,
comparing the expectation of `f(S ∩ W)` in `ρ` and in `qfState G` yields an explicit bound
depending only on `K`, `M`, `Tr((1 - P_K) γ_W)`, `Tr((1 - P_K) G)`, `Tr(1_W (γ - γ^2))`,
and `‖γ_W - G‖₁`! -/
private lemma state_expect_sub_qfState_le {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (W : Finset Λ) {K : ℕ} (u : Fin K → (↥W → ℂ))
    (hu : ∀ r s : Fin K, star (u r) ⬝ᵥ u s = if r = s then 1 else 0)
    (ρ : Module.End ℂ (Fock Λ)) (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ (Fock Λ) ρ = 1)
    (hρ_num : ∀ {p q : ℕ}, p ≠ q → ∀ (a : Fin p → (Λ → ℂ)) (b : Fin q → (Λ → ℂ)),
      LinearMap.trace ℂ (Fock Λ) (modeCreProd a * modeAnnProdRev b * ρ) = 0)
    (G : Matrix ↥W ↥W ℂ) (hG0 : G.PosSemidef) (hG1 : (1 - G).PosSemidef)
    (f : Finset ↥W → ℝ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ T, |f T| ≤ M) :
    let γ := oneRDM ρ
    let γ_W : Matrix ↥W ↥W ℂ := Matrix.of fun x y => γ x.1 y.1
    let P_K : Matrix ↥W ↥W ℂ := ∑ r : Fin K, Matrix.vecMulVec (u r) (star (u r))
    let imp_W : ℝ := ∑ x : ↥W, ((γ - γ * γ) x.1 x.1).re
    |∑ S : Finset Λ, basisProb ρ S * f (Finset.univ.filter fun x : ↥W => x.1 ∈ S) -
      ∑ T : Finset ↥W, basisProb (qfState G hG0) T * f T| ≤
      4 * M * (Real.sqrt (((1 - P_K) * γ_W).trace.re) + Real.sqrt (((1 - P_K) * G).trace.re)) +
      ((8 : ℝ) ^ K * (2 * (Nat.factorial K : ℝ) * (K : ℝ) + 1) * M) *
        (Real.sqrt imp_W + Holes.matTraceNorm (γ_W - G)) := by
  intro γ γ_W P_K imp_W
  -- Step 1: Extend `u` to a unitary `U_W` on `↥W`
  obtain ⟨U_W, idx, hidx⟩ := exists_unitary_extending u hu
  let S_K : Finset ↥W := Finset.univ.image idx
  -- Diagonal operators `O_W` on `Fock ↥W` and `O_Λ = liftOpW W O_W` on `Fock Λ`
  let O_W : Module.End ℂ (Fock ↥W) :=
    { toFun := fun ψ => WithLp.toLp 2 fun T => (f T : ℂ) * ψ T
      map_add' := fun ψ χ => by ext T; simp [mul_add]
      map_smul' := fun c ψ => by ext T; simp [mul_left_comm] }
  have hO_W_sym : LinearMap.adjoint O_W = O_W := by
    apply LinearMap.ext; intro ψ; apply ext_inner_left ℂ; intro χ
    rw [LinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun T _ => ?_
    change ⟪(f T : ℂ) * χ T, ψ T⟫_ℂ = ⟪χ T, (f T : ℂ) * ψ T⟫_ℂ
    simp [RCLike.inner_apply', Complex.conj_ofReal]; ring
  have hO_W_norm : ∀ ψ : Fock ↥W, ‖O_W ψ‖ ≤ M * ‖ψ‖ := fun ψ => by
    have hsq : ‖O_W ψ‖ ^ 2 ≤ (M * ‖ψ‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun T _ => ?_
      change ‖(f T : ℂ) * ψ T‖ ^ 2 ≤ M ^ 2 * ‖ψ T‖ ^ 2
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hf T) 2) (sq_nonneg _)
    nlinarith [norm_nonneg (O_W ψ), mul_nonneg hM (norm_nonneg ψ)]
  let O_Λ : Module.End ℂ (Fock Λ) := liftOpW W O_W
  have hO_Λ_sym : LinearMap.adjoint O_Λ = O_Λ := by
    dsimp only [O_Λ]; rw [liftOpW_adjoint, hO_W_sym]
  have hO_Λ_norm : ∀ χ : Fock Λ, ‖O_Λ χ‖ ≤ M * ‖χ‖ := liftOpW_norm_le W O_W hM hO_W_norm
  -- Check `stateExpect O_W (qfState G)` and `stateExpect O_Λ ρ` match the two sums on LHS!
  have hExp_W : stateExpect O_W (qfState G hG0) = ∑ T : Finset ↥W, basisProb (qfState G hG0) T * f T := by
    unfold stateExpect basisProb
    let b := EuclideanSpace.basisFun (Finset ↥W) ℂ
    rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [EuclideanSpace.basisFun_apply, Module.End.mul_apply, ← LinearMap.adjoint_inner_left, hO_W_sym]
    have hOT : O_W (EuclideanSpace.single T (1 : ℂ)) = (f T : ℂ) • EuclideanSpace.single T (1 : ℂ) := by
      ext T'; change (f T' : ℂ) * (EuclideanSpace.single T (1 : ℂ) : Fock ↥W) T' = _
      by_cases h : T' = T
      · subst h; simp
      · simp [h]
    rw [hOT, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, mul_comm]
  have hExp_Λ : stateExpect O_Λ ρ =
      ∑ S : Finset Λ, basisProb ρ S * f (Finset.univ.filter fun x : ↥W => x.1 ∈ S) := by
    unfold stateExpect basisProb
    let b := EuclideanSpace.basisFun (Finset Λ) ℂ
    rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [EuclideanSpace.basisFun_apply, Module.End.mul_apply, ← LinearMap.adjoint_inner_left, hO_Λ_sym]
    have hOS : O_Λ (EuclideanSpace.single S (1 : ℂ)) =
        (f (Finset.univ.filter fun x : ↥W => x.1 ∈ S) : ℂ) • EuclideanSpace.single S (1 : ℂ) := by
      let S₀ := S \ W
      let T₀ : Finset ↥W := Finset.univ.filter fun x : ↥W => x.1 ∈ S
      have hS₀_disj : Disjoint S₀ W := Finset.disjoint_left.mpr fun z hz => (Finset.mem_sdiff.mp hz).2
      have hU_eq : T₀.image Subtype.val ∪ S₀ = S := by
        ext z; simp only [T₀, S₀, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_sdiff]
        by_cases hz : z ∈ W
        · constructor
          · rintro (⟨b, hb, rfl⟩ | ⟨_, h2⟩)
            · exact hb
            · exact absurd hz h2
          · intro hzs; exact Or.inl ⟨⟨z, hz⟩, hzs, rfl⟩
        · constructor
          · rintro (⟨b, _, rfl⟩ | ⟨h1, _⟩)
            · exact absurd b.2 hz
            · exact h1
          · intro hzs; exact Or.inr ⟨hzs, hz⟩
      obtain ⟨c, hc, hlift⟩ := creSiteLift_single_support S₀ hS₀_disj (sortedList T₀) (sortedList_nodup T₀)
      rw [sortedList_toFinset, hU_eq] at hlift
      have hsqC : (c : ℂ) * (c : ℂ) = 1 := by rw [← Complex.ofReal_mul, hc, Complex.ofReal_one]
      have hsingleS : EuclideanSpace.single S (1 : ℂ) =
          fockEmbed W S₀ ((c : ℂ) • EuclideanSpace.single T₀ (1 : ℂ)) := by
        rw [map_smul, fockEmbed_single, hlift, smul_smul, hsqC, one_smul]
      have hOT₀ : O_W (EuclideanSpace.single T₀ (1 : ℂ)) = (f T₀ : ℂ) • EuclideanSpace.single T₀ (1 : ℂ) := by
        ext T'; change (f T' : ℂ) * (EuclideanSpace.single T₀ (1 : ℂ) : Fock ↥W) T' = _
        by_cases h : T' = T₀
        · subst h; simp
        · simp [h]
      conv_lhs => rw [hsingleS]
      dsimp only [O_Λ]
      rw [liftOpW_apply_fockEmbed W O_W hS₀_disj, map_smul, hOT₀, map_smul, map_smul, smul_comm,
        ← map_smul, ← hsingleS]
    rw [hOS, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, mul_comm]
  -- Step 2: Mode projection `E_W` on `Fock ↥W` (no particles in `S_Kᶜ` in `U_W`-basis) and `E_Λ = liftOpW W E_W`
  let diagSub : Module.End ℂ (Fock ↥W) :=
    { toFun := fun ψ => WithLp.toLp 2 fun T => if T ⊆ S_K then ψ T else 0
      map_add' := fun ψ χ => by ext T; by_cases h : T ⊆ S_K <;> simp [h]
      map_smul' := fun c ψ => by ext T; by_cases h : T ⊆ S_K <;> simp [h] }
  let E_W : Module.End ℂ (Fock ↥W) := basisUnit U_W * diagSub * LinearMap.adjoint (basisUnit U_W)
  let E_Λ : Module.End ℂ (Fock Λ) := liftOpW W E_W
  have hdiagSub_sym : LinearMap.adjoint diagSub = diagSub := by
    apply LinearMap.ext; intro ψ; apply ext_inner_left ℂ; intro χ
    rw [LinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun T _ => ?_
    change ⟪if T ⊆ S_K then χ T else 0, ψ T⟫_ℂ = ⟪χ T, if T ⊆ S_K then ψ T else 0⟫_ℂ
    split_ifs <;> simp
  have hdiagSub_sq : diagSub * diagSub = diagSub := by
    apply LinearMap.ext; intro ψ; ext T
    change (if T ⊆ S_K then (if T ⊆ S_K then ψ T else 0) else 0) = if T ⊆ S_K then ψ T else 0
    split_ifs <;> rfl
  have hE_W_sym : LinearMap.adjoint E_W = E_W := by
    dsimp only [E_W]
    rw [end_adjoint_mul, end_adjoint_mul, LinearMap.adjoint_adjoint, hdiagSub_sym, mul_assoc]
  have hE_W_sq : E_W * E_W = E_W := by
    dsimp only [E_W]
    calc basisUnit U_W * diagSub * LinearMap.adjoint (basisUnit U_W) *
          (basisUnit U_W * diagSub * LinearMap.adjoint (basisUnit U_W))
        = basisUnit U_W * diagSub * (LinearMap.adjoint (basisUnit U_W) * basisUnit U_W) *
          diagSub * LinearMap.adjoint (basisUnit U_W) := by simp only [mul_assoc]
      _ = basisUnit U_W * (diagSub * diagSub) * LinearMap.adjoint (basisUnit U_W) := by
          rw [basisUnit_adjoint_mul, mul_one]; simp only [mul_assoc]
      _ = _ := by rw [hdiagSub_sq]
  have hE_Λ_sym : LinearMap.adjoint E_Λ = E_Λ := by dsimp only [E_Λ]; rw [liftOpW_adjoint, hE_W_sym]
  have hE_Λ_sq : E_Λ * E_Λ = E_Λ := by dsimp only [E_Λ]; rw [← liftOpW_mul, hE_W_sq]
  -- Step 3: Bound `stateExpect (1 - E_W) (qfState G)` and `stateExpect (1 - E_Λ) ρ`
  have h1E_le_num : ∀ ψ : Fock ↥W,
      (⟪ψ, (1 - E_W) ψ⟫_ℂ).re ≤
        (⟪ψ, (∑ k ∈ S_Kᶜ, modeCre (unitCol U_W k) * modeAnn (unitCol U_W k)) ψ⟫_ℂ).re := by
    intro ψ
    let χ : Fock ↥W := LinearMap.adjoint (basisUnit U_W) ψ
    have hψ : ψ = basisUnit U_W χ := by
      dsimp only [χ]; rw [← Module.End.mul_apply, basisUnit_mul_adjoint, Module.End.one_apply]
    have hL : (⟪ψ, (1 - E_W) ψ⟫_ℂ).re = ∑ T : Finset ↥W, if ¬T ⊆ S_K then ‖χ T‖ ^ 2 else 0 := by
      conv_lhs => rw [hψ]
      rw [LinearMap.sub_apply, Module.End.one_apply, inner_sub_right, basisUnit_inner]
      have h2 : ⟪basisUnit U_W χ, E_W (basisUnit U_W χ)⟫_ℂ = ⟪χ, diagSub χ⟫_ℂ := by
        dsimp only [E_W]
        have h3 : (LinearMap.adjoint (basisUnit U_W)) ((basisUnit U_W) χ) = χ := by
          rw [← Module.End.mul_apply, basisUnit_adjoint_mul, Module.End.one_apply]
        rw [Module.End.mul_apply, Module.End.mul_apply, h3, basisUnit_inner]
      rw [h2, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib, Complex.re_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      change (⟪χ T, χ T⟫_ℂ - ⟪χ T, if T ⊆ S_K then χ T else 0⟫_ℂ).re = _
      by_cases hT : T ⊆ S_K
      · simp [hT]
      · simp only [hT, ite_false, inner_zero_right, sub_zero, ite_true]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) (χ T)
    have hR : (⟪ψ, (∑ k ∈ S_Kᶜ, modeCre (unitCol U_W k) * modeAnn (unitCol U_W k)) ψ⟫_ℂ).re =
        ∑ T : Finset ↥W, ((T ∩ S_Kᶜ).card : ℝ) * ‖χ T‖ ^ 2 := by
      have hconj : LinearMap.adjoint (basisUnit U_W) *
          (∑ k ∈ S_Kᶜ, modeCre (unitCol U_W k) * modeAnn (unitCol U_W k)) * basisUnit U_W =
          ∑ k ∈ S_Kᶜ, create k * annihilate k := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        calc LinearMap.adjoint (basisUnit U_W) * (modeCre (unitCol U_W k) * modeAnn (unitCol U_W k)) * basisUnit U_W
            = (LinearMap.adjoint (basisUnit U_W) * (modeCre (unitCol U_W k) * basisUnit U_W)) *
              (LinearMap.adjoint (basisUnit U_W) * (modeAnn (unitCol U_W k) * basisUnit U_W)) := by
                simp only [mul_assoc]
                congr 1; congr 1
                rw [← mul_assoc (basisUnit U_W), basisUnit_mul_adjoint, one_mul]
          _ = create k * annihilate k := by
                rw [← basisUnit_mul_create, ← basisUnit_mul_annihilate]
                simp only [← mul_assoc]
                rw [basisUnit_adjoint_mul, one_mul, mul_assoc (create k), basisUnit_adjoint_mul, mul_one]
      have h1 : ⟪ψ, (∑ k ∈ S_Kᶜ, modeCre (unitCol U_W k) * modeAnn (unitCol U_W k)) ψ⟫_ℂ =
          ⟪χ, (∑ k ∈ S_Kᶜ, create k * annihilate k) χ⟫_ℂ := by
        rw [← hconj]
        conv_lhs => rw [hψ]
        rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.adjoint_inner_right]
      rw [h1, PiLp.inner_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hnum : ((∑ k ∈ S_Kᶜ, create k * annihilate k) χ) T = (((T ∩ S_Kᶜ).card : ℝ) : ℂ) * χ T := by
        rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
        have hpt : ∀ k : ↥W, ((create k * annihilate k) χ) T = if k ∈ T then χ T else 0 := fun k => by
          rw [Module.End.mul_apply, create_apply']
          by_cases hk : k ∈ T
          · rw [ite_eq_left hk, ite_eq_left hk, annihilate_apply', ite_eq_right (Finset.notMem_erase k T),
              Finset.insert_erase hk, ← mul_assoc, ← Complex.ofReal_mul, jwSign_sq',
              Complex.ofReal_one, one_mul]
          · simp [hk]
        simp_rw [hpt]
        have hfilt : ∑ k ∈ S_Kᶜ, (if k ∈ T then χ T else 0) =
            ∑ _k ∈ T ∩ S_Kᶜ, χ T := by
          rw [← Finset.sum_filter]
          congr 1; ext k; simp [and_comm]
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]; simp
      rw [hnum, show (((T ∩ S_Kᶜ).card : ℝ) : ℂ) * χ T = (((T ∩ S_Kᶜ).card : ℝ) : ℂ) • χ T from rfl,
        inner_smul_right, Complex.re_ofReal_mul]
      exact congrArg _ (inner_self_eq_norm_sq (𝕜 := ℂ) (χ T))
    rw [hL, hR]
    refine Finset.sum_le_sum fun T _ => ?_
    by_cases hT : T ⊆ S_K
    · rw [ite_eq_right (not_not.mpr hT)]
      exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    · rw [ite_eq_left hT]
      have hne : (T ∩ S_Kᶜ).Nonempty := by
        obtain ⟨x, hxT, hxK⟩ := Finset.not_subset.mp hT
        exact ⟨x, Finset.mem_inter.mpr ⟨hxT, Finset.mem_compl.mpr hxK⟩⟩
      have h1 : (1 : ℝ) ≤ ((T ∩ S_Kᶜ).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
      nlinarith [sq_nonneg ‖χ T‖]
  have h1PK_trace : ∀ (A : Matrix ↥W ↥W ℂ),
      ∑ k ∈ S_Kᶜ, (star (unitCol U_W k) ⬝ᵥ A *ᵥ unitCol U_W k).re = ((1 - P_K) * A).trace.re := by
    intro A
    have hP_sum : ∑ k : ↥W, Matrix.vecMulVec (unitCol U_W k) (star (unitCol U_W k)) = 1 := by
      have hUU : (U_W : Matrix ↥W ↥W ℂ) * (U_W : Matrix ↥W ↥W ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U_W
      rw [← hUU]
      ext x y
      simp [Matrix.sum_apply, Matrix.vecMulVec_apply, unitCol, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hPK_eq : P_K = ∑ k ∈ S_K, Matrix.vecMulVec (unitCol U_W k) (star (unitCol U_W k)) := by
      dsimp only [P_K, S_K]
      rw [Finset.sum_image (fun r _ s _ h => idx.injective h)]
      exact Finset.sum_congr rfl fun r _ => by rw [hidx r]
    have h1PK : 1 - P_K = ∑ k ∈ S_Kᶜ, Matrix.vecMulVec (unitCol U_W k) (star (unitCol U_W k)) := by
      rw [← hP_sum, hPK_eq, ← Finset.sum_add_sum_compl S_K]; abel
    rw [h1PK, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hTail_W : stateExpect (1 - E_W) (qfState G hG0) ≤ ((1 - P_K) * G).trace.re := by
    have hposG := qfState_isPositive G hG0 hG1
    let b := hposG.isSymmetric.eigenvectorBasis rfl
    let ev := hposG.isSymmetric.eigenvalues rfl
    have hle : stateExpect (1 - E_W) (qfState G hG0) ≤
        stateExpect (∑ k ∈ S_Kᶜ, modeCre (unitCol U_W k) * modeAnn (unitCol U_W k)) (qfState G hG0) := by
      unfold stateExpect
      rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b, Complex.re_sum, Complex.re_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Module.End.mul_apply, Module.End.mul_apply, hposG.isSymmetric.apply_eigenvectorBasis rfl i,
        map_smul, map_smul, inner_smul_right, inner_smul_right]
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left (h1E_le_num (b i)) (hposG.nonneg_eigenvalues rfl i)
    refine hle.trans (le_of_eq ?_)
    unfold stateExpect
    rw [Finset.sum_mul, map_sum, Complex.re_sum]
    have hterm : ∀ k, (LinearMap.trace ℂ (Fock ↥W) (modeCre (unitCol U_W k) * modeAnn (unitCol U_W k) * qfState G hG0)).re =
        (star (unitCol U_W k) ⬝ᵥ G *ᵥ unitCol U_W k).re := fun k => by
      rw [trace_modeCre_modeAnn, qfState_oneRDM]
    simp_rw [hterm]
    exact h1PK_trace G
  have hTail_Λ : stateExpect (1 - E_Λ) ρ ≤ ((1 - P_K) * γ_W).trace.re := by
    have h1Λ : (1 : Module.End ℂ (Fock Λ)) - E_Λ = liftOpW W (1 - E_W) := by
      have h1 : liftOpW W (1 : Module.End ℂ (Fock ↥W)) = 1 :=
        liftOpW_eq_of_intertwine W 1 1 fun _ _ => rfl
      have hsub : liftOpW W (1 - E_W) = liftOpW W 1 - liftOpW W E_W := by
        unfold liftOpW; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun S_out _ => by
          ext χ; simp [LinearMap.comp_apply]
      rw [hsub, h1]
    have hnum_Λ : liftOpW W (∑ k ∈ S_Kᶜ, modeCre (unitCol U_W k) * modeAnn (unitCol U_W k)) =
        ∑ k ∈ S_Kᶜ, modeCre (extW W (unitCol U_W k)) * modeAnn (extW W (unitCol U_W k)) := by
      refine liftOpW_eq_of_intertwine W _ _ fun S_out hSout => ?_
      have hd : Disjoint S_out W := Finset.disjoint_left.mpr fun z hz =>
        Finset.mem_compl.mp (Finset.mem_powerset.mp hSout hz)
      apply LinearMap.ext; intro ψ
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 := congrArg (fun g => g (modeAnn (unitCol U_W k) ψ)) (fockEmbed_comp_modeCre W S_out (unitCol U_W k))
      have h2 := congrArg (fun g => g ψ) (fockEmbed_comp_modeAnn W hd (unitCol U_W k))
      change fockEmbed W S_out ((modeCre (unitCol U_W k)) ((modeAnn (unitCol U_W k)) ψ)) =
        (modeCre (extW W (unitCol U_W k))) ((modeAnn (extW W (unitCol U_W k))) (fockEmbed W S_out ψ))
      exact h1.trans (congrArg (modeCre (extW W (unitCol U_W k))) h2)
    have hquad_Λ : ∀ χ : Fock Λ, (⟪χ, (1 - E_Λ) χ⟫_ℂ).re ≤
        (⟪χ, (∑ k ∈ S_Kᶜ, modeCre (extW W (unitCol U_W k)) * modeAnn (extW W (unitCol U_W k))) χ⟫_ℂ).re := by
      intro χ
      rw [h1Λ, ← hnum_Λ]
      have hdecomp : ∀ (A : Module.End ℂ (Fock ↥W)),
          (⟪χ, liftOpW W A χ⟫_ℂ).re =
          ∑ S_out ∈ Wᶜ.powerset, (⟪LinearMap.adjoint (fockEmbed W S_out) χ, A (LinearMap.adjoint (fockEmbed W S_out) χ)⟫_ℂ).re := by
        intro A
        unfold liftOpW
        rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun S_out _ => ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.adjoint_inner_left]
      rw [hdecomp, hdecomp]
      exact Finset.sum_le_sum fun S_out _ => h1E_le_num _
    let b := hpos.isSymmetric.eigenvectorBasis rfl
    have hle : stateExpect (1 - E_Λ) ρ ≤
        stateExpect (∑ k ∈ S_Kᶜ, modeCre (extW W (unitCol U_W k)) * modeAnn (extW W (unitCol U_W k))) ρ := by
      unfold stateExpect
      rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b, Complex.re_sum, Complex.re_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Module.End.mul_apply, Module.End.mul_apply, hpos.isSymmetric.apply_eigenvectorBasis rfl i,
        map_smul, map_smul, inner_smul_right, inner_smul_right]
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left (hquad_Λ (b i)) (hpos.nonneg_eigenvalues rfl i)
    refine hle.trans (le_of_eq ?_)
    unfold stateExpect
    rw [Finset.sum_mul, map_sum, Complex.re_sum]
    have hterm : ∀ k, (LinearMap.trace ℂ (Fock Λ)
        (modeCre (extW W (unitCol U_W k)) * modeAnn (extW W (unitCol U_W k)) * ρ)).re =
        (star (unitCol U_W k) ⬝ᵥ γ_W *ᵥ unitCol U_W k).re := fun k => by
      rw [trace_modeCre_modeAnn]
      exact congrArg Complex.re (extW_quad_eq W γ (unitCol U_W k) (unitCol U_W k))
    simp_rw [hterm]
    exact h1PK_trace γ_W
  -- Step 4: Construct the `K`-mode operator `opK_W` and its lift `opK_Λ = liftOpW W opK_W`
  let cMat (A B : Finset (Fin K)) : ℂ :=
    ⟪creK u A (EuclideanSpace.single ∅ (1 : ℂ)), O_W (creK u B (EuclideanSpace.single ∅ (1 : ℂ)))⟫_ℂ
  let opK_W : Module.End ℂ (Fock ↥W) :=
    ∑ A : Finset (Fin K), ∑ B : Finset (Fin K),
      cMat A B • (creK u A * vacK u * LinearMap.adjoint (creK u B))
  let opK_Λ : Module.End ℂ (Fock Λ) :=
    ∑ A : Finset (Fin K), ∑ B : Finset (Fin K),
      cMat A B • (creK (fun r => extW W (u r)) A * vacK (fun r => extW W (u r)) *
        LinearMap.adjoint (creK (fun r => extW W (u r)) B))
  have hopK_lift : liftOpW W opK_W = opK_Λ := by
    refine liftOpW_eq_of_intertwine W opK_W opK_Λ fun S_out hSout => ?_
    have hd : Disjoint S_out W := Finset.disjoint_left.mpr fun z hz =>
      Finset.mem_compl.mp (Finset.mem_powerset.mp hSout hz)
    have hcre_int : ∀ {m : ℕ} (f : Fin m → (↥W → ℂ)),
        fockEmbed W S_out ∘ₗ modeCreProd f = modeCreProd (fun i => extW W (f i)) ∘ₗ fockEmbed W S_out := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m' ih =>
        intro f
        change fockEmbed W S_out ∘ₗ (modeCre (f 0) ∘ₗ modeCreProd (fun i => f i.succ)) =
          (modeCre (extW W (f 0)) ∘ₗ modeCreProd (fun i => extW W (f i.succ))) ∘ₗ fockEmbed W S_out
        rw [← LinearMap.comp_assoc, fockEmbed_comp_modeCre, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]
    have hann_int : ∀ {m : ℕ} (g : Fin m → (↥W → ℂ)),
        fockEmbed W S_out ∘ₗ modeAnnProdRev g = modeAnnProdRev (fun i => extW W (g i)) ∘ₗ fockEmbed W S_out := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m' ih =>
        intro g
        change fockEmbed W S_out ∘ₗ (modeAnnProdRev (fun i => g i.succ) ∘ₗ modeAnn (g 0)) =
          (modeAnnProdRev (fun i => extW W (g i.succ)) ∘ₗ modeAnn (extW W (g 0))) ∘ₗ fockEmbed W S_out
        rw [← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, fockEmbed_comp_modeAnn W hd,
          ← LinearMap.comp_assoc]
    have hvac_int : fockEmbed W S_out ∘ₗ vacK u = vacK (fun r => extW W (u r)) ∘ₗ fockEmbed W S_out := by
      apply LinearMap.ext; intro ψ
      dsimp only [vacK, creK]
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul,
        adjoint_modeCreProd]
      refine Finset.sum_congr rfl fun D _ => congrArg (((-1 : ℂ) ^ D.card) • ·) ?_
      have h1 := congrArg (fun g => g (modeAnnProdRev (fun i : Fin D.card => u (D.orderEmbOfFin rfl i)) ψ))
        (hcre_int (fun i : Fin D.card => u (D.orderEmbOfFin rfl i)))
      have h2 := congrArg (fun g => g ψ) (hann_int (fun i : Fin D.card => u (D.orderEmbOfFin rfl i)))
      change fockEmbed W S_out ((modeCreProd (fun i : Fin D.card => u (D.orderEmbOfFin rfl i)))
          ((modeAnnProdRev (fun i : Fin D.card => u (D.orderEmbOfFin rfl i))) ψ)) =
        (modeCreProd (fun i : Fin D.card => extW W (u (D.orderEmbOfFin rfl i))))
          ((modeAnnProdRev (fun i : Fin D.card => extW W (u (D.orderEmbOfFin rfl i)))) (fockEmbed W S_out ψ))
      exact h1.trans (congrArg _ h2)
    apply LinearMap.ext; intro ψ
    dsimp only [opK_W, opK_Λ]
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => congrArg ((cMat A B) • ·) ?_
    dsimp only [creK]
    simp only [adjoint_modeCreProd, Module.End.mul_apply]
    have h1 : fockEmbed W S_out ((modeAnnProdRev (fun i : Fin B.card => u (B.orderEmbOfFin rfl i))) ψ) =
        (modeAnnProdRev (fun i : Fin B.card => extW W (u (B.orderEmbOfFin rfl i)))) (fockEmbed W S_out ψ) :=
      congrArg (fun g => g ψ) (hann_int (fun i : Fin B.card => u (B.orderEmbOfFin rfl i)))
    have h2 : fockEmbed W S_out ((vacK u) ((modeAnnProdRev (fun i : Fin B.card => u (B.orderEmbOfFin rfl i))) ψ)) =
        (vacK (fun r => extW W (u r))) (fockEmbed W S_out ((modeAnnProdRev (fun i : Fin B.card => u (B.orderEmbOfFin rfl i))) ψ)) :=
      congrArg (fun g => g (modeAnnProdRev (fun i : Fin B.card => u (B.orderEmbOfFin rfl i)) ψ)) hvac_int
    have h3 : fockEmbed W S_out ((modeCreProd (fun i : Fin A.card => u (A.orderEmbOfFin rfl i)))
          ((vacK u) ((modeAnnProdRev (fun i : Fin B.card => u (B.orderEmbOfFin rfl i))) ψ))) =
        (modeCreProd (fun i : Fin A.card => extW W (u (A.orderEmbOfFin rfl i))))
          (fockEmbed W S_out ((vacK u) ((modeAnnProdRev (fun i : Fin B.card => u (B.orderEmbOfFin rfl i))) ψ))) :=
      congrArg (fun g => g (vacK u (modeAnnProdRev (fun i : Fin B.card => u (B.orderEmbOfFin rfl i)) ψ)))
        (hcre_int (fun i : Fin A.card => u (A.orderEmbOfFin rfl i)))
    exact h3.trans (congrArg _ (h2.trans (congrArg _ h1)))
  -- Check `opK_W` in the `U_W` basis: `U_W† opK_W U_W` acts ONLY on `S_K` coordinates as `cMat`!
  -- Specifically: for `A, B : Finset (Fin K)` and `T_out ⊆ S_Kᶜ`,
  -- `creK u A * vacK u * (creK u B)†` maps `|B_W ∪ T_out⟩` to `± |A_W ∪ T_out⟩` (with exact same sign!).
  -- Wait: let's verify `E_W * opK_W * E_W = E_W * O_W * E_W` and `‖opK_W ψ‖ ≤ M * ‖ψ‖`!
  -- First compute `LinearMap.adjoint (basisUnit U_W) * creK u A * basisUnit U_W` = `creK (fun r => Pi.single (idx r) 1) A`!
  have hconj_creK : ∀ A : Finset (Fin K),
      LinearMap.adjoint (basisUnit U_W) * creK u A * basisUnit U_W =
        modeCreProd (fun i : Fin A.card => (Pi.single (idx (A.orderEmbOfFin rfl i)) (1 : ℂ) : ↥W → ℂ)) := by
    intro A
    have hconj : ∀ {m : ℕ} (f : Fin m → (↥W → ℂ)),
        LinearMap.adjoint (basisUnit U_W) * modeCreProd f * basisUnit U_W =
          modeCreProd (fun i => (U_W : Matrix ↥W ↥W ℂ)ᴴ *ᵥ f i) := by
      intro m; induction m with
      | zero => intro _; simp [modeCreProd, basisUnit_adjoint_mul]
      | succ m' ih =>
        intro f
        change LinearMap.adjoint (basisUnit U_W) * (modeCre (f 0) * modeCreProd (fun i => f i.succ)) * basisUnit U_W =
          modeCre ((U_W : Matrix ↥W ↥W ℂ)ᴴ *ᵥ f 0) * modeCreProd (fun i => (U_W : Matrix ↥W ↥W ℂ)ᴴ *ᵥ f i.succ)
        rw [← basisUnit_conj_modeCre U_W (f 0), ← ih (fun i => f i.succ)]
        simp only [mul_assoc]; congr 1; congr 1
        rw [← mul_assoc (basisUnit U_W), basisUnit_mul_adjoint, one_mul]
    dsimp only [creK]
    rw [hconj]
    congr 1; funext i; ext k
    rw [← hidx, Matrix.mulVec, dotProduct]
    have h1 := unitCol_orthonormal U_W k (idx (A.orderEmbOfFin rfl i))
    have h2 : ∑ j : ↥W, (U_W : Matrix ↥W ↥W ℂ)ᴴ k j * unitCol U_W (idx (A.orderEmbOfFin rfl i)) j =
        star (unitCol U_W k) ⬝ᵥ unitCol U_W (idx (A.orderEmbOfFin rfl i)) := rfl
    rw [h2, h1, Pi.single_apply]
  have hconj_annK : ∀ B : Finset (Fin K),
      LinearMap.adjoint (basisUnit U_W) * LinearMap.adjoint (creK u B) * basisUnit U_W =
        modeAnnProdRev (fun i : Fin B.card => (Pi.single (idx (B.orderEmbOfFin rfl i)) (1 : ℂ) : ↥W → ℂ)) := by
    intro B
    have h := congrArg LinearMap.adjoint (hconj_creK B)
    rw [end_adjoint_mul, end_adjoint_mul, LinearMap.adjoint_adjoint, ← mul_assoc, adjoint_modeCreProd] at h
    exact h
  -- Action of `creSiteK A := modeCreProd (Pi.single (idx (A_i)) 1)` and `vacSiteK` on `|T⟩`!
  let creSiteK (A : Finset (Fin K)) : Module.End ℂ (Fock ↥W) :=
    modeCreProd (fun i : Fin A.card => (Pi.single (idx (A.orderEmbOfFin rfl i)) (1 : ℂ) : ↥W → ℂ))
  have hvacSiteK_apply : ∀ T : Finset ↥W,
      (LinearMap.adjoint (basisUnit U_W) * vacK u * basisUnit U_W) (EuclideanSpace.single T (1 : ℂ)) =
        if Disjoint T S_K then EuclideanSpace.single T (1 : ℂ) else 0 := by
    intro T
    have hconj_vac : LinearMap.adjoint (basisUnit U_W) * vacK u * basisUnit U_W =
        ∑ D : Finset (Fin K), ((-1 : ℂ) ^ D.card) • (creSiteK D * LinearMap.adjoint (creSiteK D)) := by
      dsimp only [vacK]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [mul_smul_comm, smul_mul_assoc]
      congr 1
      calc LinearMap.adjoint (basisUnit U_W) * (creK u D * LinearMap.adjoint (creK u D)) * basisUnit U_W
          = (LinearMap.adjoint (basisUnit U_W) * creK u D * basisUnit U_W) *
            (LinearMap.adjoint (basisUnit U_W) * LinearMap.adjoint (creK u D) * basisUnit U_W) := by
              simp only [mul_assoc]; congr 1; congr 1
              rw [← mul_assoc (basisUnit U_W), basisUnit_mul_adjoint, one_mul]
        _ = creSiteK D * LinearMap.adjoint (creSiteK D) := by
              rw [hconj_creK D, hconj_annK D, adjoint_modeCreProd]
    rw [hconj_vac, LinearMap.sum_apply]
    have hterm : ∀ D : Finset (Fin K),
        (creSiteK D * LinearMap.adjoint (creSiteK D)) (EuclideanSpace.single T (1 : ℂ)) =
        if D.image idx ⊆ T then EuclideanSpace.single T (1 : ℂ) else 0 := by
      intro D
      dsimp only [creSiteK]
      rw [adjoint_modeCreProd]
      let embD : Fin D.card ↪ ↥W := (D.orderEmbOfFin rfl).toEmbedding.trans idx
      -- Same induction as in `qfState_site_det`!
      have hop : ∀ {m : ℕ} (y : Fin m ↪ ↥W) (S : Finset ↥W),
          (modeCreProd (fun a => (Pi.single (y a) (1 : ℂ) : ↥W → ℂ)) *
            modeAnnProdRev (fun a => (Pi.single (y a) (1 : ℂ) : ↥W → ℂ)))
            (EuclideanSpace.single S (1 : ℂ)) =
          if ∀ a : Fin m, y a ∈ S then EuclideanSpace.single S (1 : ℂ) else 0 := by
        intro m; induction m with
        | zero => intro _ _; simp [modeCreProd, modeAnnProdRev]
        | succ m' ih =>
          intro y S
          have hmc : modeCre (Pi.single (y 0) (1 : ℂ)) = create (y 0) := by
            unfold modeCre; rw [Finset.sum_eq_single (y 0)]
            · simp
            · intro z _ hz; simp [Pi.single_eq_of_ne hz]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hma : modeAnn (Pi.single (y 0) (1 : ℂ)) = annihilate (y 0) := by
            unfold modeAnn; rw [Finset.sum_eq_single (y 0)]
            · simp
            · intro z _ hz; simp [Pi.single_eq_of_ne hz]
            · intro h; exact absurd (Finset.mem_univ _) h
          change (modeCre (Pi.single (y 0) (1 : ℂ)) *
            (modeCreProd (fun i : Fin m' => (Pi.single (y i.succ) (1 : ℂ) : ↥W → ℂ)) *
              modeAnnProdRev (fun i : Fin m' => (Pi.single (y i.succ) (1 : ℂ) : ↥W → ℂ))) *
            modeAnn (Pi.single (y 0) (1 : ℂ))) (EuclideanSpace.single S (1 : ℂ)) = _
          rw [hmc, hma, Module.End.mul_apply, Module.End.mul_apply]
          by_cases h0 : y 0 ∈ S
          · have hannS : annihilate (y 0) (EuclideanSpace.single S (1 : ℂ)) =
                (jwSign (y 0) (S.erase (y 0)) : ℂ) • EuclideanSpace.single (S.erase (y 0)) (1 : ℂ) := by
              ext S'; rw [annihilate_apply', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
              by_cases hT0 : y 0 ∈ S'
              · have hne : S' ≠ S.erase (y 0) := fun h => Finset.notMem_erase (y 0) S (h ▸ hT0)
                simp [hT0, hne]
              · rw [ite_eq_right hT0]
                by_cases hTe : S' = S.erase (y 0)
                · subst hTe; simp [Finset.insert_erase h0]
                · have hne : insert (y 0) S' ≠ S := fun h => hTe (by rw [← h, Finset.erase_insert hT0])
                  simp [hTe, hne]
            let y' : Fin m' ↪ ↥W := ⟨fun i => y i.succ, fun i j h => Fin.succ_injective _ (y.injective h)⟩
            have hy' : (fun i : Fin m' => (Pi.single (y i.succ) (1 : ℂ) : ↥W → ℂ)) =
                (fun i : Fin m' => (Pi.single (y' i) (1 : ℂ) : ↥W → ℂ)) := rfl
            rw [hannS, map_smul, hy', ih y' (S.erase (y 0))]
            have hiff : (∀ i : Fin m', y' i ∈ S.erase (y 0)) ↔ (∀ a : Fin (m' + 1), y a ∈ S) := by
              constructor
              · intro hall a; refine Fin.cases h0 (fun i => Finset.mem_of_mem_erase (hall i)) a
              · intro hall i; exact Finset.mem_erase.mpr ⟨fun h => Fin.succ_ne_zero i (y.injective h), hall i.succ⟩
            by_cases hall : ∀ a : Fin (m' + 1), y a ∈ S
            · rw [ite_eq_left (hiff.mpr hall), ite_eq_left hall, map_smul]
              have hcreS : create (y 0) (EuclideanSpace.single (S.erase (y 0)) (1 : ℂ)) =
                  (jwSign (y 0) (S.erase (y 0)) : ℂ) • EuclideanSpace.single S (1 : ℂ) := by
                ext S'; rw [create_apply', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
                by_cases hT0 : y 0 ∈ S'
                · rw [ite_eq_left hT0]
                  by_cases hTS : S' = S
                  · subst hTS; simp
                  · have hne : S'.erase (y 0) ≠ S.erase (y 0) := fun h => hTS (by
                      rw [← Finset.insert_erase hT0, ← Finset.insert_erase h0, h])
                    simp [hTS, hne]
                · have hne : S' ≠ S := fun h => hT0 (h ▸ h0)
                  simp [hT0, hne]
              rw [hcreS, smul_smul, ← Complex.ofReal_mul, jwSign_sq', Complex.ofReal_one, one_smul]
            · rw [ite_eq_right (mt hiff.mp hall), ite_eq_right hall, smul_zero, LinearMap.map_zero]
          · have hann0 : annihilate (y 0) (EuclideanSpace.single S (1 : ℂ)) = 0 := by
              ext S'; rw [annihilate_apply']
              by_cases hT0 : y 0 ∈ S'
              · simp [hT0]
              · have hne : insert (y 0) S' ≠ S := fun h => h0 (h ▸ Finset.mem_insert_self _ _)
                simp [hT0, hne]
            have hnotall : ¬∀ a : Fin (m' + 1), y a ∈ S := fun hall => h0 (hall 0)
            rw [hann0, LinearMap.map_zero, LinearMap.map_zero, ite_eq_right hnotall]
      have hemb : (fun i : Fin D.card => (Pi.single (idx (D.orderEmbOfFin rfl i)) (1 : ℂ) : ↥W → ℂ)) =
          (fun i : Fin D.card => (Pi.single (embD i) (1 : ℂ) : ↥W → ℂ)) := rfl
      rw [hemb, hop embD T]
      have hiff : (∀ i : Fin D.card, embD i ∈ T) ↔ D.image idx ⊆ T := by
        constructor
        · intro h z hz
          rcases Finset.mem_image.mp hz with ⟨r, hrD, rfl⟩
          have hr_mem : r ∈ Set.range (D.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact hrD
          rcases hr_mem with ⟨i, rfl⟩
          exact h i
        · intro h i
          exact h (Finset.mem_image.mpr ⟨D.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem D rfl i, rfl⟩)
      by_cases hD : D.image idx ⊆ T
      · rw [ite_eq_left (hiff.mpr hD), ite_eq_left hD]
      · rw [ite_eq_right (mt hiff.mp hD), ite_eq_right hD]
    have hsum : ∑ D : Finset (Fin K), ((-1 : ℂ) ^ D.card) •
          ((creSiteK D * LinearMap.adjoint (creSiteK D)) (EuclideanSpace.single T (1 : ℂ))) =
        (∑ D ∈ (Finset.univ.filter fun r : Fin K => idx r ∈ T).powerset, (-1 : ℂ) ^ D.card) •
          EuclideanSpace.single T (1 : ℂ) := by
      simp_rw [hterm]
      rw [Finset.sum_smul]
      symm
      calc ∑ D ∈ (Finset.univ.filter fun r : Fin K => idx r ∈ T).powerset,
              ((-1 : ℂ) ^ D.card) • EuclideanSpace.single T (1 : ℂ)
          = ∑ D ∈ (Finset.univ.filter fun r : Fin K => idx r ∈ T).powerset,
              ((-1 : ℂ) ^ D.card) • (if D.image idx ⊆ T then EuclideanSpace.single T (1 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun D hD => ?_
            have hsub : D.image idx ⊆ T := by
              intro z hz; rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
              exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hD hr)).2
            rw [ite_eq_left hsub]
        _ = ∑ D : Finset (Fin K),
              ((-1 : ℂ) ^ D.card) • (if D.image idx ⊆ T then EuclideanSpace.single T (1 : ℂ) else 0) := by
            refine Finset.sum_subset (Finset.subset_univ _) fun D _ hD => ?_
            have hnot : ¬D.image idx ⊆ T := fun hsub => hD (Finset.mem_powerset.mpr fun r hr =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ r, hsub (Finset.mem_image_of_mem idx hr)⟩)
            rw [ite_eq_right hnot, smul_zero]
    simp only [LinearMap.smul_apply]
    rw [hsum]
    set A_T : Finset (Fin K) := Finset.univ.filter fun r : Fin K => idx r ∈ T
    have hpow_sum : ∑ D ∈ A_T.powerset, (-1 : ℂ) ^ D.card = if A_T = ∅ then 1 else 0 := by
      have h1 := Finset.prod_add (s := A_T) (f := fun _ : Fin K => (-1 : ℂ)) (g := fun _ : Fin K => (1 : ℂ))
      simp only [Finset.prod_const, one_pow, mul_one] at h1
      have h0 : ((-1 : ℂ) + 1) ^ A_T.card = if A_T = ∅ then 1 else 0 := by
        by_cases hA : A_T = ∅
        · simp [hA]
        · rw [ite_eq_right hA, neg_add_cancel, zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hA))]
      rw [h0] at h1
      exact h1.symm
    have hiff_disj : A_T = ∅ ↔ Disjoint T S_K := by
      rw [Finset.eq_empty_iff_forall_notMem, Finset.disjoint_left]
      constructor
      · intro h z hzT hzK
        rcases Finset.mem_image.mp hzK with ⟨r, _, rfl⟩
        exact h r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hzT⟩)
      · intro h r hr
        exact h (Finset.mem_filter.mp hr).2 (Finset.mem_image_of_mem idx (Finset.mem_univ r))
    rw [hpow_sum]
    by_cases hdisj : Disjoint T S_K
    · rw [ite_eq_left (hiff_disj.mpr hdisj), ite_eq_left hdisj, one_smul]
    · rw [ite_eq_right (mt hiff_disj.mp hdisj), ite_eq_right hdisj, zero_smul]
  -- Properties of `creSiteK A (single T_out 1)` for `Disjoint T_out S_K`
  have hcreSiteK_inner : ∀ (A B : Finset (Fin K)) (T₁ T₂ : Finset ↥W),
      Disjoint T₁ S_K → Disjoint T₂ S_K →
      ⟪creSiteK A (EuclideanSpace.single T₁ (1 : ℂ)), creSiteK B (EuclideanSpace.single T₂ (1 : ℂ))⟫_ℂ =
        if A = B ∧ T₁ = T₂ then 1 else 0 := by
    intro A B T₁ T₂ hT₁ hT₂
    have hcre_one : ∀ (D : Finset (Fin K)) (T_out : Finset ↥W), Disjoint T_out S_K →
        ∃ c : ℝ, c * c = 1 ∧
          creSiteK D (EuclideanSpace.single T_out (1 : ℂ)) =
            (c : ℂ) • EuclideanSpace.single (D.image idx ∪ T_out) (1 : ℂ) := by
      intro D T_out hTout
      have haux : ∀ {m : ℕ} (y : Fin m ↪ ↥W) (S₀ : Finset ↥W),
          (∀ i, y i ∉ S₀) →
          ∃ c : ℝ, c * c = 1 ∧
            modeCreProd (fun i => (Pi.single (y i) (1 : ℂ) : ↥W → ℂ)) (EuclideanSpace.single S₀ (1 : ℂ)) =
              (c : ℂ) • EuclideanSpace.single ((Finset.univ.image y) ∪ S₀) (1 : ℂ) := by
        intro m; induction m with
        | zero => intro y S₀ _; exact ⟨1, one_mul 1, by simp [modeCreProd]⟩
        | succ m' ih =>
          intro y S₀ hS₀
          let y' : Fin m' ↪ ↥W := ⟨fun i => y i.succ, fun i j h => Fin.succ_injective _ (y.injective h)⟩
          obtain ⟨c, hc, hrec⟩ := ih y' S₀ (fun i => hS₀ i.succ)
          have hmc : modeCre (Pi.single (y 0) (1 : ℂ)) = create (y 0) := by
            unfold modeCre; rw [Finset.sum_eq_single (y 0)]
            · simp
            · intro z _ hz; simp [Pi.single_eq_of_ne hz]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hstep : modeCreProd (fun i => (Pi.single (y i) (1 : ℂ) : ↥W → ℂ)) (EuclideanSpace.single S₀ (1 : ℂ)) =
              (modeCre (Pi.single (y 0) (1 : ℂ)) *
                modeCreProd (fun i : Fin m' => (Pi.single (y' i) (1 : ℂ) : ↥W → ℂ)))
                (EuclideanSpace.single S₀ (1 : ℂ)) := rfl
          rw [hstep, Module.End.mul_apply, hmc, hrec, map_smul]
          set U := Finset.univ.image y' ∪ S₀ with hU
          have hy0U : y 0 ∉ U := by
            rw [hU, Finset.mem_union, Finset.mem_image]
            rintro (⟨i, _, hi⟩ | h0S)
            · exact Fin.succ_ne_zero i (y.injective hi)
            · exact hS₀ 0 h0S
          have hcreU : create (y 0) (EuclideanSpace.single U (1 : ℂ)) =
              (jwSign (y 0) U : ℂ) • EuclideanSpace.single (insert (y 0) U) (1 : ℂ) := by
            ext S'; rw [create_apply', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
            by_cases h0S' : y 0 ∈ S'
            · rw [ite_eq_left h0S']
              by_cases hSU : S' = insert (y 0) U
              · subst hSU; simp [Finset.erase_insert hy0U]
              · have hne : S'.erase (y 0) ≠ U := fun h => hSU (by rw [← Finset.insert_erase h0S', h])
                simp [hSU, hne]
            · have hne : S' ≠ insert (y 0) U := fun h => h0S' (h ▸ Finset.mem_insert_self _ _)
              simp [h0S', hne]
          rw [hcreU, smul_smul, ← Complex.ofReal_mul]
          refine ⟨c * jwSign (y 0) U, by
            calc (c * jwSign (y 0) U) * (c * jwSign (y 0) U) = (c * c) * (jwSign (y 0) U * jwSign (y 0) U) := by ring
              _ = 1 := by rw [hc, jwSign_sq', one_mul], ?_⟩
          congr 2
          ext z; simp only [hU, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | ⟨i, rfl⟩ | hzS)
            · exact Or.inl ⟨0, rfl⟩
            · exact Or.inl ⟨i.succ, rfl⟩
            · exact Or.inr hzS
          · rintro (⟨a, rfl⟩ | hzS)
            · exact Fin.cases (Or.inl rfl) (fun i => Or.inr (Or.inl ⟨i, rfl⟩)) a
            · exact Or.inr (Or.inr hzS)
      let embD : Fin D.card ↪ ↥W := (D.orderEmbOfFin rfl).toEmbedding.trans idx
      obtain ⟨c, hc, hval⟩ := haux embD T_out (fun i hmem =>
        Finset.disjoint_left.mp hTout hmem (Finset.mem_image_of_mem idx (Finset.mem_univ _)))
      have himg : Finset.univ.image embD = D.image idx := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, embD, Function.Embedding.trans_apply,
          RelEmbedding.coe_toEmbedding]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨D.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem D rfl i, rfl⟩
        · rintro ⟨r, hrD, rfl⟩
          have hr_mem : r ∈ Set.range (D.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hrD
          rcases hr_mem with ⟨i, rfl⟩; exact ⟨i, rfl⟩
      rw [himg] at hval
      exact ⟨c, hc, hval⟩
    obtain ⟨c₁, hc₁, h1⟩ := hcre_one A T₁ hT₁
    obtain ⟨c₂, hc₂, h2⟩ := hcre_one B T₂ hT₂
    rw [h1, h2, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, map_one, one_mul]
    have hEq : (A.image idx ∪ T₁ = B.image idx ∪ T₂) ↔ (A = B ∧ T₁ = T₂) := by
      constructor
      · intro hU
        have hT : T₁ = T₂ := by
          ext z; constructor <;> intro hz
          · have hzK : z ∉ S_K := Finset.disjoint_left.mp hT₁ hz
            rcases Finset.mem_union.mp (hU ▸ Finset.mem_union_right _ hz) with hB | h2
            · rcases Finset.mem_image.mp hB with ⟨r, _, rfl⟩
              exact absurd (Finset.mem_image_of_mem idx (Finset.mem_univ r)) hzK
            · exact h2
          · have hzK : z ∉ S_K := Finset.disjoint_left.mp hT₂ hz
            rcases Finset.mem_union.mp (hU.symm ▸ Finset.mem_union_right _ hz) with hA | h1
            · rcases Finset.mem_image.mp hA with ⟨r, _, rfl⟩
              exact absurd (Finset.mem_image_of_mem idx (Finset.mem_univ r)) hzK
            · exact h1
        refine ⟨?_, hT⟩
        ext r; constructor <;> intro hr
        · rcases Finset.mem_union.mp (hU ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem idx hr)) with hB | h2
          · rcases Finset.mem_image.mp hB with ⟨s, hs, hrs⟩; exact idx.injective hrs ▸ hs
          · exact absurd h2 (Finset.disjoint_right.mp hT₂ (Finset.mem_image_of_mem idx (Finset.mem_univ r)))
        · rcases Finset.mem_union.mp (hU.symm ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem idx hr)) with hA | h1
          · rcases Finset.mem_image.mp hA with ⟨s, hs, hrs⟩; exact idx.injective hrs ▸ hs
          · exact absurd h1 (Finset.disjoint_right.mp hT₁ (Finset.mem_image_of_mem idx (Finset.mem_univ r)))
      · rintro ⟨rfl, rfl⟩; rfl
    by_cases hcond : A = B ∧ T₁ = T₂
    · rcases hcond with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩]
      have hsingle_self : (EuclideanSpace.single (A.image idx ∪ T₁) (1 : ℂ) : Fock ↥W) (A.image idx ∪ T₁) = 1 := by
        change (PiLp.single 2 (A.image idx ∪ T₁) (1 : ℂ) : Fock ↥W) (A.image idx ∪ T₁) = 1
        simp [PiLp.single_apply]
      have hc : c₁ = c₂ := by
        have h12 : (c₁ : ℂ) • EuclideanSpace.single (A.image idx ∪ T₁) (1 : ℂ) =
            (c₂ : ℂ) • EuclideanSpace.single (A.image idx ∪ T₁) (1 : ℂ) := by rw [← h1, h2]
        have hval := congrArg (fun v : Fock ↥W => v (A.image idx ∪ T₁)) h12
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hsingle_self, mul_one] at hval
        exact Complex.ofReal_injective hval
      subst hc
      rw [hsingle_self, mul_one, Complex.conj_ofReal, ← Complex.ofReal_mul, hc₁, Complex.ofReal_one]
    · have hne : B.image idx ∪ T₂ ≠ A.image idx ∪ T₁ := fun h => hcond (hEq.mp h.symm)
      have hsingle_ne : (EuclideanSpace.single (B.image idx ∪ T₂) (1 : ℂ) : Fock ↥W) (A.image idx ∪ T₁) = 0 := by
        change (PiLp.single 2 (B.image idx ∪ T₂) (1 : ℂ) : Fock ↥W) (A.image idx ∪ T₁) = 0
        simp [PiLp.single_apply, hne.symm]
      rw [ite_eq_right hcond, hsingle_ne, mul_zero, mul_zero]
  -- Action of `opK_site := U_W† opK_W U_W` on `creSiteK B (single T_out 1)` for `Disjoint T_out S_K`!
  let vacSiteK : Module.End ℂ (Fock ↥W) := LinearMap.adjoint (basisUnit U_W) * vacK u * basisUnit U_W
  let opK_site : Module.End ℂ (Fock ↥W) := LinearMap.adjoint (basisUnit U_W) * opK_W * basisUnit U_W
  have hopK_site_eq : opK_site =
      ∑ A : Finset (Fin K), ∑ B : Finset (Fin K), cMat A B • (creSiteK A * vacSiteK * LinearMap.adjoint (creSiteK B)) := by
    dsimp only [opK_site, opK_W]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc LinearMap.adjoint (basisUnit U_W) * (creK u A * vacK u * LinearMap.adjoint (creK u B)) * basisUnit U_W
        = (LinearMap.adjoint (basisUnit U_W) * creK u A * basisUnit U_W) *
          (LinearMap.adjoint (basisUnit U_W) * vacK u * basisUnit U_W) *
          (LinearMap.adjoint (basisUnit U_W) * LinearMap.adjoint (creK u B) * basisUnit U_W) := by
            simp only [mul_assoc]
            symm
            rw [← mul_assoc (basisUnit U_W) (LinearMap.adjoint (basisUnit U_W)), basisUnit_mul_adjoint, one_mul,
              ← mul_assoc (basisUnit U_W) (LinearMap.adjoint (basisUnit U_W)), basisUnit_mul_adjoint, one_mul]
      _ = creSiteK A * vacSiteK * LinearMap.adjoint (creSiteK B) := by
            rw [hconj_creK A, hconj_annK B, adjoint_modeCreProd]
  have hopK_site_apply : ∀ (B : Finset (Fin K)) (T_out : Finset ↥W), Disjoint T_out S_K →
      opK_site (creSiteK B (EuclideanSpace.single T_out (1 : ℂ))) =
        ∑ A : Finset (Fin K), cMat A B • creSiteK A (EuclideanSpace.single T_out (1 : ℂ)) := by
    intro B T_out hTout
    have hvac_ann : ∀ (B' : Finset (Fin K)),
        (vacSiteK * LinearMap.adjoint (creSiteK B')) (creSiteK B (EuclideanSpace.single T_out (1 : ℂ))) =
          if B' = B then EuclideanSpace.single T_out (1 : ℂ) else 0 := by
      intro B'
      apply ext_inner_left ℂ; intro φ
      -- Test against every basis vector `single S 1`
      have hφ : φ = ∑ S : Finset ↥W, (φ S) • EuclideanSpace.single S (1 : ℂ) := by
        ext S
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single S]
        · simp
        · intro S' _ hS'; simp [hS']
        · intro h; exact absurd (Finset.mem_univ S) h
      rw [hφ, sum_inner, sum_inner]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [inner_smul_left, inner_smul_left]; congr 1
      have hvac_sym : LinearMap.adjoint vacSiteK = vacSiteK := by
        dsimp only [vacSiteK, vacK]
        rw [end_adjoint_mul, end_adjoint_mul, LinearMap.adjoint_adjoint, map_sum, mul_assoc]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [end_adjoint_smul, end_adjoint_mul, LinearMap.adjoint_adjoint]
        have hsign : star ((-1 : ℂ) ^ D.card) = (-1 : ℂ) ^ D.card := by simp
        rw [hsign]
      rw [Module.End.mul_apply, ← LinearMap.adjoint_inner_left, hvac_sym, hvacSiteK_apply S]
      by_cases hS : Disjoint S S_K
      · rw [ite_eq_left hS, LinearMap.adjoint_inner_right, hcreSiteK_inner B' B S T_out hS hTout]
        by_cases hBB : B' = B
        · subst hBB
          rw [ite_eq_left rfl, EuclideanSpace.inner_single_left, map_one, one_mul]
          by_cases hST : S = T_out
          · subst hST; simp
          · simp [hST]
        · rw [ite_eq_right hBB, inner_zero_right, ite_eq_right (fun h => hBB h.1)]
      · rw [ite_eq_right hS, inner_zero_left]
        by_cases hBB : B' = B
        · subst hBB
          rw [ite_eq_left rfl, EuclideanSpace.inner_single_left, map_one, one_mul]
          have hne : S ≠ T_out := fun h => hS (h ▸ hTout)
          simp [hne]
        · rw [ite_eq_right hBB, inner_zero_right]
    rw [hopK_site_eq, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [LinearMap.sum_apply, Finset.sum_eq_single B]
    · rw [LinearMap.smul_apply, mul_assoc, Module.End.mul_apply, hvac_ann B, ite_eq_left rfl]
    · intro B' _ hBB'
      rw [LinearMap.smul_apply, mul_assoc, Module.End.mul_apply, hvac_ann B', ite_eq_right hBB',
        LinearMap.map_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_univ B) h
  -- Verify `opK_W` is self-adjoint, has `‖opK_W ψ‖ ≤ M * ‖ψ‖`, and `E_W * opK_W * E_W = E_W * O_W * E_W`!
  have hcMat_sym : ∀ A B : Finset (Fin K), star (cMat A B) = cMat B A := fun A B => by
    dsimp only [cMat]
    rw [← inner_conj_symm, ← LinearMap.adjoint_inner_right, hO_W_sym, Complex.star_def, starRingEnd_self_apply]
  have hopK_W_sym : LinearMap.adjoint opK_W = opK_W := by
    dsimp only [opK_W]
    rw [map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [end_adjoint_smul, hcMat_sym, end_adjoint_mul, end_adjoint_mul, LinearMap.adjoint_adjoint, ← mul_assoc]
    have hvac_sym : LinearMap.adjoint (vacK u) = vacK u := by
      dsimp only [vacK]; rw [map_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [end_adjoint_smul, end_adjoint_mul, LinearMap.adjoint_adjoint]
      have hsign : star ((-1 : ℂ) ^ D.card) = (-1 : ℂ) ^ D.card := by simp
      rw [hsign]
    rw [hvac_sym]
  have hopK_Λ_sym : LinearMap.adjoint opK_Λ = opK_Λ := by
    rw [← hopK_lift, liftOpW_adjoint, hopK_W_sym]
  have hEW_opK : E_W * opK_W * E_W = E_W * O_W * E_W := by
    -- Conjugate by `basisUnit U_W`: show `diagSub * opK_site * diagSub = diagSub * (U_W† O_W U_W) * diagSub`!
    have hsite_eq : diagSub * opK_site * diagSub =
        diagSub * (LinearMap.adjoint (basisUnit U_W) * O_W * basisUnit U_W) * diagSub := by
      -- Check on the orthonormal basis `{creSiteK B |∅⟩ : B : Finset (Fin K)}` of `Ran(diagSub)`
      -- and `single S 1` for `¬S ⊆ S_K` (where `diagSub` vanishes)!
      have hspan_diag : ∀ ψ : Fock ↥W,
          diagSub ψ = ∑ B : Finset (Fin K),
            ⟪creSiteK B (EuclideanSpace.single ∅ (1 : ℂ)), ψ⟫_ℂ • creSiteK B (EuclideanSpace.single ∅ (1 : ℂ)) := by
        intro ψ
        apply ext_inner_left ℂ; intro χ
        have hbasis : ∀ S : Finset ↥W,
            ⟪EuclideanSpace.single S (1 : ℂ), diagSub ψ⟫_ℂ =
            ⟪EuclideanSpace.single S (1 : ℂ), ∑ B : Finset (Fin K),
              ⟪creSiteK B (EuclideanSpace.single ∅ (1 : ℂ)), ψ⟫_ℂ • creSiteK B (EuclideanSpace.single ∅ (1 : ℂ))⟫_ℂ := by
          intro S
          by_cases hS : S ⊆ S_K
          · let B₀ : Finset (Fin K) := Finset.univ.filter fun r : Fin K => idx r ∈ S
            have hB₀_img : B₀.image idx = S := by
              ext z; simp only [B₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨r, hr, rfl⟩; exact hr
              · intro hzS; rcases Finset.mem_image.mp (hS hzS) with ⟨r, _, rfl⟩; exact ⟨r, hzS, rfl⟩
            -- `creSiteK B₀ |∅⟩ = c • |S⟩` for `c = ±1`
            have hcre_B₀ : ∃ c : ℝ, c * c = 1 ∧
                creSiteK B₀ (EuclideanSpace.single ∅ (1 : ℂ)) = (c : ℂ) • EuclideanSpace.single S (1 : ℂ) := by
              have haux : ∀ {m : ℕ} (y : Fin m ↪ ↥W),
                  ∃ c : ℝ, c * c = 1 ∧
                    modeCreProd (fun i => (Pi.single (y i) (1 : ℂ) : ↥W → ℂ)) (EuclideanSpace.single ∅ (1 : ℂ)) =
                      (c : ℂ) • EuclideanSpace.single (Finset.univ.image y) (1 : ℂ) := by
                intro m; induction m with
                | zero => intro _; exact ⟨1, one_mul 1, by simp [modeCreProd]⟩
                | succ m' ih =>
                  intro y
                  let y' : Fin m' ↪ ↥W := ⟨fun i => y i.succ, fun i j h => Fin.succ_injective _ (y.injective h)⟩
                  obtain ⟨c, hc, hrec⟩ := ih y'
                  have hmc : modeCre (Pi.single (y 0) (1 : ℂ)) = create (y 0) := by
                    unfold modeCre; rw [Finset.sum_eq_single (y 0)]
                    · simp
                    · intro z _ hz; simp [Pi.single_eq_of_ne hz]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  have hstep : modeCreProd (fun i => (Pi.single (y i) (1 : ℂ) : ↥W → ℂ)) (EuclideanSpace.single ∅ (1 : ℂ)) =
                      (modeCre (Pi.single (y 0) (1 : ℂ)) *
                        modeCreProd (fun i : Fin m' => (Pi.single (y' i) (1 : ℂ) : ↥W → ℂ)))
                        (EuclideanSpace.single ∅ (1 : ℂ)) := rfl
                  rw [hstep, Module.End.mul_apply, hmc, hrec, map_smul]
                  set U := Finset.univ.image y'
                  have hy0U : y 0 ∉ U := by
                    simp only [U, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
                    intro i hi; exact Fin.succ_ne_zero i (y.injective hi)
                  have hcreU : create (y 0) (EuclideanSpace.single U (1 : ℂ)) =
                      (jwSign (y 0) U : ℂ) • EuclideanSpace.single (insert (y 0) U) (1 : ℂ) := by
                    ext S'; rw [create_apply', WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
                    by_cases h0S' : y 0 ∈ S'
                    · rw [ite_eq_left h0S']
                      by_cases hSU : S' = insert (y 0) U
                      · subst hSU; simp [Finset.erase_insert hy0U]
                      · have hne : S'.erase (y 0) ≠ U := fun h => hSU (by rw [← Finset.insert_erase h0S', h])
                        simp [hSU, hne]
                    · have hne : S' ≠ insert (y 0) U := fun h => h0S' (h ▸ Finset.mem_insert_self _ _)
                      simp [h0S', hne]
                  rw [hcreU, smul_smul, ← Complex.ofReal_mul]
                  refine ⟨c * jwSign (y 0) U, by
                    calc (c * jwSign (y 0) U) * (c * jwSign (y 0) U) = (c * c) * (jwSign (y 0) U * jwSign (y 0) U) := by ring
                      _ = 1 := by rw [hc, jwSign_sq', one_mul], ?_⟩
                  congr 2; ext z; simp only [U, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
                  constructor
                  · rintro (rfl | ⟨i, rfl⟩); exact ⟨0, rfl⟩; exact ⟨i.succ, rfl⟩
                  · rintro ⟨a, rfl⟩; exact Fin.cases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) a
              let emb : Fin B₀.card ↪ ↥W := (B₀.orderEmbOfFin rfl).toEmbedding.trans idx
              obtain ⟨c, hc, hval⟩ := haux emb
              have himg : Finset.univ.image emb = S := by
                rw [← hB₀_img]; ext z
                simp only [Finset.mem_image, Finset.mem_univ, true_and, emb, Function.Embedding.trans_apply,
                  RelEmbedding.coe_toEmbedding]
                constructor
                · rintro ⟨i, rfl⟩; exact ⟨B₀.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem B₀ rfl i, rfl⟩
                · rintro ⟨r, hr, rfl⟩
                  have : r ∈ Set.range (B₀.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hr
                  rcases this with ⟨i, rfl⟩; exact ⟨i, rfl⟩
              rw [himg] at hval; exact ⟨c, hc, hval⟩
            obtain ⟨c, hc, hcB₀⟩ := hcre_B₀
            have hsqC : (c : ℂ) * (c : ℂ) = 1 := by rw [← Complex.ofReal_mul, hc, Complex.ofReal_one]
            have hsingleS : EuclideanSpace.single S (1 : ℂ) = (c : ℂ) • creSiteK B₀ (EuclideanSpace.single ∅ (1 : ℂ)) := by
              rw [hcB₀, smul_smul, hsqC, one_smul]
            rw [inner_sum, Finset.sum_eq_single B₀]
            · rw [inner_smul_right]
              calc ⟪EuclideanSpace.single S (1 : ℂ), diagSub ψ⟫_ℂ
                  = (if S ⊆ S_K then ψ S else 0) := by
                    rw [EuclideanSpace.inner_single_left, map_one, one_mul]; rfl
                _ = ψ S := ite_eq_left hS
                _ = ⟪EuclideanSpace.single S (1 : ℂ), ψ⟫_ℂ := by
                    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
                _ = ⟪(c : ℂ) • creSiteK B₀ (EuclideanSpace.single ∅ (1 : ℂ)), ψ⟫_ℂ := by rw [hsingleS]
                _ = (c : ℂ) * ⟪creSiteK B₀ (EuclideanSpace.single ∅ (1 : ℂ)), ψ⟫_ℂ := by
                    rw [inner_smul_left, Complex.conj_ofReal]
                _ = ⟪creSiteK B₀ (EuclideanSpace.single ∅ (1 : ℂ)), ψ⟫_ℂ *
                    ((c : ℂ) * ⟪creSiteK B₀ (EuclideanSpace.single ∅ (1 : ℂ)), creSiteK B₀ (EuclideanSpace.single ∅ (1 : ℂ))⟫_ℂ) := by
                    rw [hcreSiteK_inner B₀ B₀ ∅ ∅ (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _),
                      ite_eq_left ⟨rfl, rfl⟩, mul_one, mul_comm]
                _ = ⟪creSiteK B₀ (EuclideanSpace.single ∅ (1 : ℂ)), ψ⟫_ℂ *
                    ⟪EuclideanSpace.single S (1 : ℂ), creSiteK B₀ (EuclideanSpace.single ∅ (1 : ℂ))⟫_ℂ := by
                    rw [hsingleS, inner_smul_left, Complex.conj_ofReal]
            · intro B _ hBB₀
              rw [inner_smul_right, hsingleS, inner_smul_left, hcreSiteK_inner B₀ B ∅ ∅
                (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _),
                ite_eq_right (fun h => hBB₀ h.1.symm), mul_zero, mul_zero]
            · intro h; exact absurd (Finset.mem_univ B₀) h
          · rw [EuclideanSpace.inner_single_left, map_one, one_mul]
            change (if S ⊆ S_K then ψ S else 0) = _
            rw [ite_eq_right hS, inner_sum]
            symm; refine Finset.sum_eq_zero fun B _ => ?_
            rw [inner_smul_right]
            have h0 : ⟪EuclideanSpace.single S (1 : ℂ), creSiteK B (EuclideanSpace.single ∅ (1 : ℂ))⟫_ℂ = 0 := by
              -- `creSiteK B |∅⟩` is supported on `B.image idx ⊆ S_K`, whereas `¬S ⊆ S_K`
              let T_out := S \ S_K
              let B_in : Finset (Fin K) := Finset.univ.filter fun r => idx r ∈ S
              have hTout_ne : T_out ≠ ∅ := by
                obtain ⟨z, hzS, hzK⟩ := Finset.not_subset.mp hS
                exact Finset.nonempty_iff_ne_empty.mp ⟨z, Finset.mem_sdiff.mpr ⟨hzS, hzK⟩⟩
              have hTout_disj : Disjoint T_out S_K := Finset.disjoint_left.mpr fun z hz => (Finset.mem_sdiff.mp hz).2
              have h1 := hcreSiteK_inner B_in B T_out ∅ hTout_disj (Finset.disjoint_empty_left _)
              rw [ite_eq_right (fun h => hTout_ne h.2)] at h1
              -- `creSiteK B_in |T_out⟩ = ± |S⟩`
              have hU_eq : B_in.image idx ∪ T_out = S := by
                ext z; simp only [B_in, T_out, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
                  Finset.mem_univ, true_and, Finset.mem_sdiff]
                by_cases hzK : z ∈ S_K
                · rcases Finset.mem_image.mp hzK with ⟨r, _, rfl⟩
                  constructor
                  · rintro (⟨s, hs, hrs⟩ | ⟨_, h2⟩); exact idx.injective hrs ▸ hs; exact absurd hzK h2
                  · intro hzr; exact Or.inl ⟨r, hzr, rfl⟩
                · constructor
                  · rintro (⟨r, _, rfl⟩ | ⟨hzS, _⟩)
                    · exact absurd (Finset.mem_image_of_mem idx (Finset.mem_univ r)) hzK
                    · exact hzS
                  · intro hzS; exact Or.inr ⟨hzS, hzK⟩
              have hB_img_ne : B.image idx ≠ S := fun h => hS (h ▸ Finset.image_subset_image (Finset.subset_univ B))
              have hB_sub : ⟪EuclideanSpace.single S (1 : ℂ), creSiteK B (EuclideanSpace.single ∅ (1 : ℂ))⟫_ℂ = 0 := by
                have hzero_ent : (creSiteK B (EuclideanSpace.single ∅ (1 : ℂ))) S = 0 := by
                  have hsupp : ∀ {m : ℕ} (y : Fin m ↪ ↥W) (S' : Finset ↥W),
                      S' ≠ Finset.univ.image y →
                      (modeCreProd (fun i => (Pi.single (y i) (1 : ℂ) : ↥W → ℂ)) (EuclideanSpace.single ∅ (1 : ℂ))) S' = 0 := by
                    intro m; induction m with
                    | zero =>
                      intro y S' hne
                      change (PiLp.single 2 (∅ : Finset ↥W) (1 : ℂ) : Fock ↥W) S' = 0
                      have hne0 : S' ≠ ∅ := by simpa using hne
                      simp [PiLp.single_apply, hne0]
                    | succ m' ih =>
                      intro y S' hne
                      have hmc : modeCre (Pi.single (y 0) (1 : ℂ)) = create (y 0) := by
                        unfold modeCre; rw [Finset.sum_eq_single (y 0)]
                        · simp
                        · intro z _ hz; simp [Pi.single_eq_of_ne hz]
                        · intro h; exact absurd (Finset.mem_univ _) h
                      let y' : Fin m' ↪ ↥W := ⟨fun i => y i.succ, fun i j h => Fin.succ_injective _ (y.injective h)⟩
                      have hstep : (modeCreProd (fun i => (Pi.single (y i) (1 : ℂ) : ↥W → ℂ))
                          (EuclideanSpace.single ∅ (1 : ℂ))) =
                          (create (y 0) (modeCreProd (fun i : Fin m' => (Pi.single (y' i) (1 : ℂ) : ↥W → ℂ))
                            (EuclideanSpace.single ∅ (1 : ℂ)))) := by
                        rw [← hmc]; rfl
                      rw [hstep, create_apply']
                      by_cases h0 : y 0 ∈ S'
                      · rw [ite_eq_left h0]
                        have hne' : S'.erase (y 0) ≠ Finset.univ.image y' := by
                          intro heq; apply hne
                          ext z; rw [← Finset.insert_erase h0, Finset.mem_insert, heq,
                            Finset.mem_image, Finset.mem_image]
                          constructor
                          · rintro (rfl | ⟨i, _, rfl⟩); exact ⟨0, Finset.mem_univ _, rfl⟩
                            exact ⟨i.succ, Finset.mem_univ _, rfl⟩
                          · rintro ⟨a, _, rfl⟩
                            exact Fin.cases (Or.inl rfl) (fun i => Or.inr ⟨i, Finset.mem_univ _, rfl⟩) a
                        rw [ih y' (S'.erase (y 0)) hne', mul_zero]
                      · rw [ite_eq_right h0]
                  let embB : Fin B.card ↪ ↥W := (B.orderEmbOfFin rfl).toEmbedding.trans idx
                  have himgB : Finset.univ.image embB = B.image idx := by
                    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, embB,
                      Function.Embedding.trans_apply, RelEmbedding.coe_toEmbedding]
                    constructor
                    · rintro ⟨i, rfl⟩; exact ⟨B.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem B rfl i, rfl⟩
                    · rintro ⟨r, hr, rfl⟩
                      have : r ∈ Set.range (B.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hr
                      rcases this with ⟨i, rfl⟩; exact ⟨i, rfl⟩
                  exact hsupp embB S (by rw [himgB]; exact hB_img_ne.symm)
                rw [EuclideanSpace.inner_single_left, map_one, one_mul, hzero_ent]
              exact hB_sub
            rw [h0, mul_zero]
        have hχ : χ = ∑ S : Finset ↥W, (χ S) • EuclideanSpace.single S (1 : ℂ) := by
          ext S
          simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single S]
          · simp
          · intro S' _ hS'; simp [hS']
          · intro h; exact absurd (Finset.mem_univ S) h
        conv_lhs => rw [hχ]
        conv_rhs => rw [hχ]
        rw [sum_inner, sum_inner]
        refine Finset.sum_congr rfl fun S _ => by rw [inner_smul_left, inner_smul_left, hbasis S]
      apply LinearMap.ext; intro ψ
      simp only [Module.End.mul_apply]
      rw [hspan_diag ψ]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun B _ => congrArg _ ?_
      rw [hopK_site_apply B ∅ (Finset.disjoint_empty_left _), map_sum]
      rw [hspan_diag (LinearMap.adjoint (basisUnit U_W) (O_W (basisUnit U_W (creSiteK B (EuclideanSpace.single ∅ (1 : ℂ))))))]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [map_smul]
      have hdiagA : diagSub (creSiteK A (EuclideanSpace.single ∅ (1 : ℂ))) =
          creSiteK A (EuclideanSpace.single ∅ (1 : ℂ)) := by
        rw [hspan_diag, Finset.sum_eq_single A]
        · rw [hcreSiteK_inner A A ∅ ∅ (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _),
            ite_eq_left ⟨rfl, rfl⟩, one_smul]
        · intro B' _ hBA
          rw [hcreSiteK_inner B' A ∅ ∅ (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _),
            ite_eq_right (fun h => hBA h.1), zero_smul]
        · intro h; exact absurd (Finset.mem_univ A) h
      rw [hdiagA]
      congr 1
      -- Show `cMat A B = ⟪creSiteK A |∅⟩, (U_W† O_W U_W) (creSiteK B |∅⟩)⟫`
      have hvac0 : basisUnit U_W (EuclideanSpace.single ∅ (1 : ℂ)) = EuclideanSpace.single ∅ (1 : ℂ) := by
        rw [basisUnit_single]; unfold basisUnitVec
        have hnil : sortedList (∅ : Finset ↥W) = [] := by unfold sortedList; simp
        rw [hnil]; simp [creList]
      have hcreU : ∀ D : Finset (Fin K),
          basisUnit U_W (creSiteK D (EuclideanSpace.single ∅ (1 : ℂ))) =
            creK u D (EuclideanSpace.single ∅ (1 : ℂ)) := fun D => by
        dsimp only [creSiteK]
        rw [← hconj_creK D, ← Module.End.mul_apply, ← mul_assoc, ← mul_assoc, basisUnit_mul_adjoint,
          one_mul, Module.End.mul_apply, hvac0]
      dsimp only [cMat]
      rw [LinearMap.adjoint_inner_right, hcreU A, hcreU B]
    -- Conjugate `hsite_eq` back by `basisUnit U_W`
    calc E_W * opK_W * E_W
        = basisUnit U_W * (diagSub * opK_site * diagSub) * LinearMap.adjoint (basisUnit U_W) := by
          dsimp only [E_W, opK_site]
          simp only [mul_assoc]
      _ = basisUnit U_W * (diagSub * (LinearMap.adjoint (basisUnit U_W) * O_W * basisUnit U_W) * diagSub) *
            LinearMap.adjoint (basisUnit U_W) := by rw [hsite_eq]
      _ = E_W * O_W * E_W := by
          dsimp only [E_W]
          simp only [mul_assoc]
  have hEΛ_opK : E_Λ * opK_Λ * E_Λ = E_Λ * O_Λ * E_Λ := by
    dsimp only [E_Λ, O_Λ]
    rw [← hopK_lift, ← liftOpW_mul, ← liftOpW_mul, ← liftOpW_mul, ← liftOpW_mul, hEW_opK]
  -- Norm bound `‖opK_W ψ‖ ≤ M * ‖ψ‖` via orthogonal decomposition into blocks `T_out ⊆ S_Kᶜ`!
  have hopK_W_norm : ∀ ψ : Fock ↥W, ‖opK_W ψ‖ ≤ M * ‖ψ‖ := by
    -- First show `‖opK_site χ‖ ≤ M * ‖χ‖` on every `χ : Fock ↥W`
    have hsite_norm : ∀ χ : Fock ↥W, ‖opK_site χ‖ ≤ M * ‖χ‖ := by
      -- On the `T_out = ∅` block, `‖∑ A, (∑ B, cMat A B * α B) • creSiteK A |∅⟩‖ ≤ M * ‖∑ B, α B • creSiteK B |∅⟩‖`
      have hblock_norm : ∀ α : Finset (Fin K) → ℂ,
          ∑ A : Finset (Fin K), ‖∑ B : Finset (Fin K), cMat A B * α B‖ ^ 2 ≤
            M ^ 2 * ∑ B : Finset (Fin K), ‖α B‖ ^ 2 := by
        intro α
        let φ : Fock ↥W := ∑ B : Finset (Fin K), α B • creK u B (EuclideanSpace.single ∅ (1 : ℂ))
        have hcre_inner : ∀ A B : Finset (Fin K),
            ⟪creK u A (EuclideanSpace.single ∅ (1 : ℂ)), creK u B (EuclideanSpace.single ∅ (1 : ℂ))⟫_ℂ =
            if A = B then 1 else 0 := fun A B => by
          have hvac0 : basisUnit U_W (EuclideanSpace.single ∅ (1 : ℂ)) = EuclideanSpace.single ∅ (1 : ℂ) := by
            rw [basisUnit_single]; unfold basisUnitVec
            have hnil : sortedList (∅ : Finset ↥W) = [] := by unfold sortedList; simp
            rw [hnil]; simp [creList]
          have hcreU : ∀ D : Finset (Fin K),
              creK u D (EuclideanSpace.single ∅ (1 : ℂ)) =
                basisUnit U_W (creSiteK D (EuclideanSpace.single ∅ (1 : ℂ))) := fun D => by
            dsimp only [creSiteK]
            rw [← hconj_creK D, ← Module.End.mul_apply, ← mul_assoc, ← mul_assoc, basisUnit_mul_adjoint,
              one_mul, Module.End.mul_apply, hvac0]
          rw [hcreU A, hcreU B, basisUnit_inner,
            hcreSiteK_inner A B ∅ ∅ (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)]
          by_cases hAB : A = B <;> simp [hAB]
        have hφ_norm : ‖φ‖ ^ 2 = ∑ B : Finset (Fin K), ‖α B‖ ^ 2 := by
          rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
          dsimp only [φ]
          rw [sum_inner]; simp_rw [inner_sum, inner_smul_left, inner_smul_right, hcre_inner]
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [Finset.sum_eq_single B]
          · simp only [ite_true, mul_one, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          · intro B' _ hBB'; simp [Ne.symm hBB']
          · intro h; exact absurd (Finset.mem_univ B) h
        -- Bessel's inequality for the orthonormal family `creK u A |∅⟩` applied to `O_W φ`!
        have hbessel : ∑ A : Finset (Fin K), ‖⟪creK u A (EuclideanSpace.single ∅ (1 : ℂ)), O_W φ⟫_ℂ‖ ^ 2 ≤
            ‖O_W φ‖ ^ 2 := by
          let proj : Fock ↥W := ∑ A : Finset (Fin K),
            ⟪creK u A (EuclideanSpace.single ∅ (1 : ℂ)), O_W φ⟫_ℂ • creK u A (EuclideanSpace.single ∅ (1 : ℂ))
          have hdiff_nn : 0 ≤ ‖O_W φ - proj‖ ^ 2 := sq_nonneg _
          have hexp : ‖O_W φ - proj‖ ^ 2 = ‖O_W φ‖ ^ 2 -
              ∑ A : Finset (Fin K), ‖⟪creK u A (EuclideanSpace.single ∅ (1 : ℂ)), O_W φ⟫_ℂ‖ ^ 2 := by
            rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_sub_left, inner_sub_right, inner_sub_right]
            have hpO : ⟪proj, O_W φ⟫_ℂ =
                ((∑ A : Finset (Fin K), ‖⟪creK u A (EuclideanSpace.single ∅ (1 : ℂ)), O_W φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
              dsimp only [proj]; rw [sum_inner]; push_cast
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [inner_smul_left, Complex.conj_mul']
            have hOp : ⟪O_W φ, proj⟫_ℂ =
                ((∑ A : Finset (Fin K), ‖⟪creK u A (EuclideanSpace.single ∅ (1 : ℂ)), O_W φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
              rw [← inner_conj_symm, hpO, Complex.conj_ofReal]
            have hpp : ⟪proj, proj⟫_ℂ =
                ((∑ A : Finset (Fin K), ‖⟪creK u A (EuclideanSpace.single ∅ (1 : ℂ)), O_W φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
              dsimp only [proj]; rw [sum_inner]; simp_rw [inner_sum, inner_smul_left, inner_smul_right, hcre_inner]
              push_cast
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [Finset.sum_eq_single A]
              · simp only [ite_true, mul_one, Complex.conj_mul', Complex.ofReal_pow]
              · intro B _ hBA; simp [Ne.symm hBA]
              · intro h; exact absurd (Finset.mem_univ A) h
            rw [hpO, hOp, hpp]
            simp only [Complex.sub_re, Complex.ofReal_re]
            have hnormO : (⟪O_W φ, O_W φ⟫_ℂ).re = ‖O_W φ‖ ^ 2 := by
              rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
            rw [hnormO]; ring
          linarith
        have hent : ∀ A : Finset (Fin K),
            ⟪creK u A (EuclideanSpace.single ∅ (1 : ℂ)), O_W φ⟫_ℂ = ∑ B : Finset (Fin K), cMat A B * α B := by
          intro A; dsimp only [φ, cMat]
          rw [map_sum, inner_sum]
          refine Finset.sum_congr rfl fun B _ => by rw [map_smul, inner_smul_right, mul_comm]
        simp_rw [← hent]
        calc ∑ A, ‖⟪creK u A (EuclideanSpace.single ∅ (1 : ℂ)), O_W φ⟫_ℂ‖ ^ 2
            ≤ ‖O_W φ‖ ^ 2 := hbessel
          _ ≤ (M * ‖φ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hO_W_norm φ) 2
          _ = M ^ 2 * ∑ B, ‖α B‖ ^ 2 := by rw [mul_pow, hφ_norm]
      -- Expand `χ` in the orthonormal basis `{creSiteK B |T_out⟩ : B ⊆ Fin K, T_out ⊆ S_Kᶜ}`!
      intro χ
      let bT : (Finset (Fin K) × ↥(S_Kᶜ.powerset)) → Fock ↥W :=
        fun p => creSiteK p.1 (EuclideanSpace.single p.2.1 (1 : ℂ))
      have hbT_on : ∀ p q, ⟪bT p, bT q⟫_ℂ = if p = q then 1 else 0 := fun p q => by
        have hp : Disjoint p.2.1 S_K := Finset.disjoint_left.mpr fun z hz =>
          Finset.mem_compl.mp (Finset.mem_powerset.mp p.2.2 hz)
        have hq : Disjoint q.2.1 S_K := Finset.disjoint_left.mpr fun z hz =>
          Finset.mem_compl.mp (Finset.mem_powerset.mp q.2.2 hz)
        rw [hcreSiteK_inner p.1 q.1 p.2.1 q.2.1 hp hq]
        have hiff : (p.1 = q.1 ∧ p.2.1 = q.2.1) ↔ p = q :=
          ⟨fun h => Prod.ext h.1 (Subtype.ext h.2), fun h => ⟨congrArg Prod.fst h, congrArg (fun x => x.2.1) h⟩⟩
        by_cases h : p = q
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      have hcard_eq : Fintype.card (Finset (Fin K) × ↥(S_Kᶜ.powerset)) = Module.finrank ℂ (Fock ↥W) := by
        rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powerset, Fintype.card_finset, Fintype.card_fin,
          finrank_euclideanSpace, Fintype.card_finset, ← pow_add]
        congr 1
        have hSK_card : S_K.card = K := by
          dsimp only [S_K]; rw [Finset.card_image_of_injective _ idx.injective, Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_compl, hSK_card]
        have hle : K ≤ Fintype.card ↥W := by
          rw [← hSK_card]; exact Finset.card_le_univ S_K
        omega
      have hχ_exp : χ = ∑ T_out : ↥(S_Kᶜ.powerset), ∑ B : Finset (Fin K),
          ⟪bT (B, T_out), χ⟫_ℂ • bT (B, T_out) := by
        let S_sp := Submodule.span ℂ (Set.range bT)
        have hli : LinearIndependent ℂ bT := (orthonormal_iff_ite.mpr hbT_on).linearIndependent
        have hfr : Module.finrank ℂ S_sp = Module.finrank ℂ (Fock ↥W) := by
          rw [finrank_span_eq_card hli, hcard_eq]
        have htop : S_sp = ⊤ := Submodule.eq_top_of_finrank_eq hfr
        have hmem : χ ∈ S_sp := by rw [htop]; trivial
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨c, hc⟩ := hmem
        have hc_eq : ∀ p, c p = ⟪bT p, χ⟫_ℂ := fun p => by
          rw [← hc, inner_sum, Finset.sum_eq_single p]
          · rw [inner_smul_right, hbT_on p p, ite_eq_left rfl, mul_one]
          · intro q _ hqp; rw [inner_smul_right, hbT_on p q, ite_eq_right hqp.symm, mul_zero]
          · intro h; exact absurd (Finset.mem_univ p) h
        calc χ = ∑ p : Finset (Fin K) × ↥(S_Kᶜ.powerset), c p • bT p := hc.symm
          _ = ∑ p : Finset (Fin K) × ↥(S_Kᶜ.powerset), ⟪bT p, χ⟫_ℂ • bT p :=
              Finset.sum_congr rfl fun p _ => by rw [hc_eq p]
          _ = ∑ T_out : ↥(S_Kᶜ.powerset), ∑ B : Finset (Fin K), ⟪bT (B, T_out), χ⟫_ℂ • bT (B, T_out) :=
              Fintype.sum_prod_type_right _
      have hopK_χ : opK_site χ = ∑ T_out : ↥(S_Kᶜ.powerset), ∑ A : Finset (Fin K),
          (∑ B : Finset (Fin K), cMat A B * ⟪bT (B, T_out), χ⟫_ℂ) • bT (A, T_out) := by
        conv_lhs => rw [hχ_exp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun T_out _ => ?_
        have hTout : Disjoint T_out.1 S_K := Finset.disjoint_left.mpr fun z hz =>
          Finset.mem_compl.mp (Finset.mem_powerset.mp T_out.2 hz)
        rw [map_sum]
        simp_rw [map_smul]
        have hstep : ∀ B : Finset (Fin K), opK_site (bT (B, T_out)) =
            ∑ A : Finset (Fin K), cMat A B • bT (A, T_out) := fun B =>
          hopK_site_apply B T_out.1 hTout
        simp_rw [hstep, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun B _ => by rw [mul_comm]
      have hnorm_sum : ∀ (g : (Finset (Fin K) × ↥(S_Kᶜ.powerset)) → ℂ),
          ‖∑ T_out : ↥(S_Kᶜ.powerset), ∑ A : Finset (Fin K), g (A, T_out) • bT (A, T_out)‖ ^ 2 =
            ∑ T_out : ↥(S_Kᶜ.powerset), ∑ A : Finset (Fin K), ‖g (A, T_out)‖ ^ 2 := fun g => by
        have hs1 : ∑ T_out : ↥(S_Kᶜ.powerset), ∑ A : Finset (Fin K), g (A, T_out) • bT (A, T_out) =
            ∑ p : Finset (Fin K) × ↥(S_Kᶜ.powerset), g p • bT p :=
          (Fintype.sum_prod_type_right (fun p : Finset (Fin K) × ↥(S_Kᶜ.powerset) => g p • bT p)).symm
        have hs2 : ∑ T_out : ↥(S_Kᶜ.powerset), ∑ A : Finset (Fin K), ‖g (A, T_out)‖ ^ 2 =
            ∑ p : Finset (Fin K) × ↥(S_Kᶜ.powerset), ‖g p‖ ^ 2 :=
          (Fintype.sum_prod_type_right (fun p : Finset (Fin K) × ↥(S_Kᶜ.powerset) => ‖g p‖ ^ 2)).symm
        rw [hs1, hs2, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right, hbT_on]
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]
        · simp only [ite_true, mul_one, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        · intro q _ hqp; simp [Ne.symm hqp]
        · intro h; exact absurd (Finset.mem_univ p) h
      have hsq : ‖opK_site χ‖ ^ 2 ≤ (M * ‖χ‖) ^ 2 := by
        rw [hopK_χ, hnorm_sum (fun p => ∑ B, cMat p.1 B * ⟪bT (B, p.2), χ⟫_ℂ), mul_pow]
        conv_rhs => rw [hχ_exp, hnorm_sum (fun p => ⟪bT p, χ⟫_ℂ), Finset.mul_sum]
        exact Finset.sum_le_sum fun T_out _ => hblock_norm (fun B => ⟪bT (B, T_out), χ⟫_ℂ)
      nlinarith [norm_nonneg (opK_site χ), mul_nonneg hM (norm_nonneg χ)]
    intro ψ
    have h1 : opK_W ψ = basisUnit U_W (opK_site (LinearMap.adjoint (basisUnit U_W) ψ)) := by
      dsimp only [opK_site]
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← mul_assoc, ← mul_assoc,
        basisUnit_mul_adjoint, one_mul, mul_assoc, basisUnit_mul_adjoint, mul_one]
    have hunit_norm : ∀ φ : Fock ↥W, ‖basisUnit U_W φ‖ = ‖φ‖ := fun φ => by
      have hsq : ‖basisUnit U_W φ‖ ^ 2 = ‖φ‖ ^ 2 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), basisUnit_inner]
      nlinarith [norm_nonneg (basisUnit U_W φ), norm_nonneg φ]
    have hadj_norm : ∀ φ : Fock ↥W, ‖LinearMap.adjoint (basisUnit U_W) φ‖ = ‖φ‖ := fun φ => by
      have := hunit_norm (LinearMap.adjoint (basisUnit U_W) φ)
      rw [← Module.End.mul_apply, basisUnit_mul_adjoint, Module.End.one_apply] at this
      exact this.symm
    rw [h1, hunit_norm]
    exact (hsite_norm _).trans (by rw [hadj_norm])
  have hopK_Λ_norm : ∀ χ : Fock Λ, ‖opK_Λ χ‖ ≤ M * ‖χ‖ := by
    rw [← hopK_lift]; exact liftOpW_norm_le W opK_W hM hopK_W_norm
  -- Step 5: Apply `stateExpect_sub_proj_le` to replace `(O_Λ, O_W)` by `(opK_Λ, opK_W)`!
  have htrunc_Λ : |stateExpect O_Λ ρ - stateExpect opK_Λ ρ| ≤
      4 * M * Real.sqrt (((1 - P_K) * γ_W).trace.re) := by
    have h1 := stateExpect_sub_proj_le hpos htr E_Λ O_Λ hE_Λ_sym hE_Λ_sq hM hO_Λ_norm (by rwa [hO_Λ_sym])
    have h2 := stateExpect_sub_proj_le hpos htr E_Λ opK_Λ hE_Λ_sym hE_Λ_sq hM hopK_Λ_norm (by rwa [hopK_Λ_sym])
    rw [hEΛ_opK] at h2
    have htri : |stateExpect O_Λ ρ - stateExpect opK_Λ ρ| ≤
        |stateExpect O_Λ ρ - stateExpect (E_Λ * O_Λ * E_Λ) ρ| +
        |stateExpect opK_Λ ρ - stateExpect (E_Λ * O_Λ * E_Λ) ρ| := by
      have : stateExpect O_Λ ρ - stateExpect opK_Λ ρ =
          (stateExpect O_Λ ρ - stateExpect (E_Λ * O_Λ * E_Λ) ρ) -
          (stateExpect opK_Λ ρ - stateExpect (E_Λ * O_Λ * E_Λ) ρ) := by ring
      rw [this]; exact abs_sub _ _
    have hrt : Real.sqrt (stateExpect (1 - E_Λ) ρ) ≤ Real.sqrt (((1 - P_K) * γ_W).trace.re) :=
      Real.sqrt_le_sqrt hTail_Λ
    nlinarith
  have htrunc_W : |stateExpect O_W (qfState G hG0) - stateExpect opK_W (qfState G hG0)| ≤
      4 * M * Real.sqrt (((1 - P_K) * G).trace.re) := by
    have hposG := qfState_isPositive G hG0 hG1
    have htrG := qfState_trace G hG0
    have h1 := stateExpect_sub_proj_le hposG htrG E_W O_W hE_W_sym hE_W_sq hM hO_W_norm (by rwa [hO_W_sym])
    have h2 := stateExpect_sub_proj_le hposG htrG E_W opK_W hE_W_sym hE_W_sq hM hopK_W_norm (by rwa [hopK_W_sym])
    rw [hEW_opK] at h2
    have htri : |stateExpect O_W (qfState G hG0) - stateExpect opK_W (qfState G hG0)| ≤
        |stateExpect O_W (qfState G hG0) - stateExpect (E_W * O_W * E_W) (qfState G hG0)| +
        |stateExpect opK_W (qfState G hG0) - stateExpect (E_W * O_W * E_W) (qfState G hG0)| := by
      have : stateExpect O_W (qfState G hG0) - stateExpect opK_W (qfState G hG0) =
          (stateExpect O_W (qfState G hG0) - stateExpect (E_W * O_W * E_W) (qfState G hG0)) -
          (stateExpect opK_W (qfState G hG0) - stateExpect (E_W * O_W * E_W) (qfState G hG0)) := by ring
      rw [this]; exact abs_sub _ _
    have hrt : Real.sqrt (stateExpect (1 - E_W) (qfState G hG0)) ≤ Real.sqrt (((1 - P_K) * G).trace.re) :=
      Real.sqrt_le_sqrt hTail_W
    nlinarith
  -- Step 6: Compare `stateExpect opK_Λ ρ` with `stateExpect opK_W (qfState G hG0)` via `approx_wick_mode`!
  have hcMat_le : ∀ A B : Finset (Fin K), ‖cMat A B‖ ≤ M := fun A B => by
    dsimp only [cMat]
    have hnorm1 : ∀ D : Finset (Fin K), ‖creK u D (EuclideanSpace.single ∅ (1 : ℂ))‖ = 1 := fun D => by
      have hvac0 : basisUnit U_W (EuclideanSpace.single ∅ (1 : ℂ)) = EuclideanSpace.single ∅ (1 : ℂ) := by
        rw [basisUnit_single]; unfold basisUnitVec
        have hnil : sortedList (∅ : Finset ↥W) = [] := by unfold sortedList; simp
        rw [hnil]; simp [creList]
      have hcreU : creK u D (EuclideanSpace.single ∅ (1 : ℂ)) =
          basisUnit U_W (creSiteK D (EuclideanSpace.single ∅ (1 : ℂ))) := by
        dsimp only [creSiteK]
        rw [← hconj_creK D, ← Module.End.mul_apply, ← mul_assoc, ← mul_assoc, basisUnit_mul_adjoint,
          one_mul, Module.End.mul_apply, hvac0]
      have hsq : ‖creK u D (EuclideanSpace.single ∅ (1 : ℂ))‖ ^ 2 = 1 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, hcreU, basisUnit_inner,
          hcreSiteK_inner D D ∅ ∅ (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _),
          ite_eq_left ⟨rfl, rfl⟩, Complex.one_re]
      nlinarith [norm_nonneg (creK u D (EuclideanSpace.single ∅ (1 : ℂ)))]
    calc ‖⟪creK u A (EuclideanSpace.single ∅ (1 : ℂ)), O_W (creK u B (EuclideanSpace.single ∅ (1 : ℂ)))⟫_ℂ‖
        ≤ ‖creK u A (EuclideanSpace.single ∅ (1 : ℂ))‖ * ‖O_W (creK u B (EuclideanSpace.single ∅ (1 : ℂ)))‖ :=
          norm_inner_le_norm _ _
      _ ≤ 1 * (M * 1) := by
          rw [hnorm1 A]
          exact mul_le_mul_of_nonneg_left ((hO_W_norm _).trans (by rw [hnorm1 B])) zero_le_one
      _ = M := by ring
  -- Bound each `(A, B, D)` term!
  have hunit_u : ∀ r : Fin K, ∑ x : ↥W, ‖u r x‖ ^ 2 = 1 := fun r => by
    have h := congrArg Complex.re (hu r r)
    rw [ite_eq_left rfl, Complex.one_re, dotProduct, Complex.re_sum] at h
    convert h using 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hunit_extu : ∀ r : Fin K, ∑ x : Λ, ‖extW W (u r) x‖ ^ 2 = 1 := fun r => by
    rw [← hunit_u r, ← sum_extW_eq W (fun x : ↥W => ‖u r x‖ ^ 2)]
    refine Finset.sum_congr rfl fun x _ => by
      unfold extW
      by_cases hx : x ∈ W
      · rw [dif_pos hx, dif_pos hx]
      · rw [dif_neg hx, dif_neg hx, norm_zero, zero_pow two_ne_zero]
  have himp_u : ∀ r : Fin K, (star (extW W (u r)) ⬝ᵥ (γ - γ * γ) *ᵥ extW W (u r)).re ≤ imp_W := fun r => by
    have hγ0 : γ.PosSemidef := oneRDM_posSemidef hpos
    have hγ1 : (1 - γ).PosSemidef := one_sub_oneRDM_posSemidef hpos htr
    have hgg_psd : (γ - γ * γ).PosSemidef := by
      have heq : γ - γ * γ = γ * (1 - γ) * γ + (1 - γ) * γ * (1 - γ) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
        abel
      rw [heq]
      have h1 : (γ * (1 - γ) * γ).PosSemidef := by
        have h := hγ1.conjTranspose_mul_mul_same γ; rwa [hγ0.isHermitian.eq] at h
      have h2 : ((1 - γ) * γ * (1 - γ)).PosSemidef := by
        have h := hγ0.conjTranspose_mul_mul_same (1 - γ); rwa [hγ1.isHermitian.eq] at h
      exact h1.add h2
    -- Restriction of `γ - γ * γ` to `W` has trace `imp_W` and is PSD!
    let Q_W : Matrix ↥W ↥W ℂ := Matrix.of fun x y => (γ - γ * γ) x.1 y.1
    have hQ_eq : ∀ v : ↥W → ℂ, star (extW W v) ⬝ᵥ (γ - γ * γ) *ᵥ extW W v = star v ⬝ᵥ Q_W *ᵥ v := fun v =>
      extW_quad_eq W (γ - γ * γ) v v
    have hQ_psd : Q_W.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => by
        rw [← hQ_eq]
        exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hgg_psd).2 (extW W v)⟩
      ext x y
      have hh := congrFun (congrFun hgg_psd.isHermitian.eq x.1) y.1
      simpa [Q_W, Matrix.conjTranspose_apply] using hh
    rw [hQ_eq, ← hidx r]
    have hsum_Q : ∑ k : ↥W, (star (unitCol U_W k) ⬝ᵥ Q_W *ᵥ unitCol U_W k).re = imp_W := by
      have htr1 : ∑ k : ↥W, (star (unitCol U_W k) ⬝ᵥ Q_W *ᵥ unitCol U_W k).re =
          ((U_W : Matrix ↥W ↥W ℂ)ᴴ * Q_W * (U_W : Matrix ↥W ↥W ℂ)).trace.re := by
        rw [Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, unitCol,
          dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      have hUU : (U_W : Matrix ↥W ↥W ℂ) * (U_W : Matrix ↥W ↥W ℂ)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U_W
      rw [htr1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU,
        Matrix.one_mul, Matrix.trace, Complex.re_sum]
      rfl
    rw [← hsum_Q]
    exact Finset.single_le_sum (fun k _ => by simpa using hQ_psd.re_dotProduct_nonneg (unitCol U_W k))
      (Finset.mem_univ (idx r))
  have hopK_diff : |stateExpect opK_Λ ρ - stateExpect opK_W (qfState G hG0)| ≤
      ((8 : ℝ) ^ K * (2 * (Nat.factorial K : ℝ) * (K : ℝ) + 1) * M) *
        (Real.sqrt imp_W + Holes.matTraceNorm (γ_W - G)) := by
    have htr_diff :
        LinearMap.trace ℂ (Fock Λ) (opK_Λ * ρ) - LinearMap.trace ℂ (Fock ↥W) (opK_W * qfState G hG0) =
        ∑ A : Finset (Fin K), ∑ B : Finset (Fin K), ∑ D : Finset (Fin K),
          (cMat A B * (-1 : ℂ) ^ D.card) *
            (LinearMap.trace ℂ (Fock Λ)
                (modeCreProd (Fin.append (fun i : Fin A.card => extW W (u (A.orderEmbOfFin rfl i)))
                    (fun i : Fin D.card => extW W (u (D.orderEmbOfFin rfl i)))) *
                  modeAnnProdRev (Fin.append (fun i : Fin B.card => extW W (u (B.orderEmbOfFin rfl i)))
                    (fun i : Fin D.card => extW W (u (D.orderEmbOfFin rfl i)))) * ρ) -
              LinearMap.trace ℂ (Fock ↥W)
                (modeCreProd (Fin.append (fun i : Fin A.card => u (A.orderEmbOfFin rfl i))
                    (fun i : Fin D.card => u (D.orderEmbOfFin rfl i))) *
                  modeAnnProdRev (Fin.append (fun i : Fin B.card => u (B.orderEmbOfFin rfl i))
                    (fun i : Fin D.card => u (D.orderEmbOfFin rfl i))) * qfState G hG0)) := by
      dsimp only [opK_Λ, opK_W, vacK, creK]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        map_sum, LinearMap.map_smul, smul_eq_mul, adjoint_modeCreProd,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun D _ => ?_
      have h1 : ∀ {ι : Type _} [Fintype ι] [DecidableEq ι] (w : Fin K → (ι → ℂ)),
          modeCreProd (fun i : Fin A.card => w (A.orderEmbOfFin rfl i)) *
            modeCreProd (fun i : Fin D.card => w (D.orderEmbOfFin rfl i)) *
            modeAnnProdRev (fun i : Fin D.card => w (D.orderEmbOfFin rfl i)) *
            modeAnnProdRev (fun i : Fin B.card => w (B.orderEmbOfFin rfl i)) =
          modeCreProd (Fin.append (fun i : Fin A.card => w (A.orderEmbOfFin rfl i))
              (fun i : Fin D.card => w (D.orderEmbOfFin rfl i))) *
            modeAnnProdRev (Fin.append (fun i : Fin B.card => w (B.orderEmbOfFin rfl i))
              (fun i : Fin D.card => w (D.orderEmbOfFin rfl i))) := fun w => by
        rw [← modeCreProd_append, ← modeAnnProdRev_append, mul_assoc]
      have hL1 := h1 (ι := Λ) (fun r => extW W (u r))
      have hR1 := h1 (ι := ↥W) u
      have hL2 : modeCreProd (fun i : Fin A.card => extW W (u (A.orderEmbOfFin rfl i))) *
          (modeCreProd (fun i : Fin D.card => extW W (u (D.orderEmbOfFin rfl i))) *
            modeAnnProdRev (fun i : Fin D.card => extW W (u (D.orderEmbOfFin rfl i)))) *
          modeAnnProdRev (fun i : Fin B.card => extW W (u (B.orderEmbOfFin rfl i))) =
          modeCreProd (Fin.append (fun i : Fin A.card => extW W (u (A.orderEmbOfFin rfl i)))
              (fun i : Fin D.card => extW W (u (D.orderEmbOfFin rfl i)))) *
            modeAnnProdRev (Fin.append (fun i : Fin B.card => extW W (u (B.orderEmbOfFin rfl i)))
              (fun i : Fin D.card => extW W (u (D.orderEmbOfFin rfl i)))) := by
        rw [← hL1]; simp only [mul_assoc]
      have hR2 : modeCreProd (fun i : Fin A.card => u (A.orderEmbOfFin rfl i)) *
          (modeCreProd (fun i : Fin D.card => u (D.orderEmbOfFin rfl i)) *
            modeAnnProdRev (fun i : Fin D.card => u (D.orderEmbOfFin rfl i))) *
          modeAnnProdRev (fun i : Fin B.card => u (B.orderEmbOfFin rfl i)) =
          modeCreProd (Fin.append (fun i : Fin A.card => u (A.orderEmbOfFin rfl i))
              (fun i : Fin D.card => u (D.orderEmbOfFin rfl i))) *
            modeAnnProdRev (Fin.append (fun i : Fin B.card => u (B.orderEmbOfFin rfl i))
              (fun i : Fin D.card => u (D.orderEmbOfFin rfl i))) := by
        rw [← hR1]; simp only [mul_assoc]
      rw [hL2, hR2]; ring
    have hterm_bd : ∀ A B D : Finset (Fin K),
        ‖(cMat A B * (-1 : ℂ) ^ D.card) *
            (LinearMap.trace ℂ (Fock Λ)
                (modeCreProd (Fin.append (fun i : Fin A.card => extW W (u (A.orderEmbOfFin rfl i)))
                    (fun i : Fin D.card => extW W (u (D.orderEmbOfFin rfl i)))) *
                  modeAnnProdRev (Fin.append (fun i : Fin B.card => extW W (u (B.orderEmbOfFin rfl i)))
                    (fun i : Fin D.card => extW W (u (D.orderEmbOfFin rfl i)))) * ρ) -
              LinearMap.trace ℂ (Fock ↥W)
                (modeCreProd (Fin.append (fun i : Fin A.card => u (A.orderEmbOfFin rfl i))
                    (fun i : Fin D.card => u (D.orderEmbOfFin rfl i))) *
                  modeAnnProdRev (Fin.append (fun i : Fin B.card => u (B.orderEmbOfFin rfl i))
                    (fun i : Fin D.card => u (D.orderEmbOfFin rfl i))) * qfState G hG0))‖ ≤
          ((2 * (Nat.factorial K : ℝ) * (K : ℝ) + 1) * M) *
            (Real.sqrt imp_W + Holes.matTraceNorm (γ_W - G)) := by
      intro A B D
      have htr_nn : 0 ≤ Holes.matTraceNorm (γ_W - G) :=
        Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      have hrhs_nn : 0 ≤ ((2 * (Nat.factorial K : ℝ) * (K : ℝ) + 1) * M) *
          (Real.sqrt imp_W + Holes.matTraceNorm (γ_W - G)) := by positivity
      by_cases hcard : A.card = B.card
      · by_cases hdisjA : Disjoint A D
        · by_cases hdisjB : Disjoint B D
          · -- Genuine non-overlapping case with `n = A.card + D.card = B.card + D.card ≤ K`!
            have hn_le : A.card + D.card ≤ K := by
              rw [← Finset.card_union_of_disjoint hdisjA]
              calc (A ∪ D).card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_univ _
                _ = K := Finset.card_fin K
            let n := A.card + D.card
            let fIdx : Fin n → Fin K := Fin.append (fun i => A.orderEmbOfFin rfl i) (fun i => D.orderEmbOfFin rfl i)
            let gIdx : Fin n → Fin K := fun i =>
              (Fin.append (fun j => B.orderEmbOfFin rfl j) (fun j => D.orderEmbOfFin rfl j)) (Fin.cast (by omega) i)
            have hg_eq : modeAnnProdRev (Fin.append (fun j : Fin B.card => extW W (u (B.orderEmbOfFin rfl j)))
                  (fun j : Fin D.card => extW W (u (D.orderEmbOfFin rfl j)))) =
                modeAnnProdRev (fun i : Fin n => extW W (u (gIdx i))) := by
              have hcast : ∀ {a b : ℕ} (h : a = b) (v : Fin b → (Λ → ℂ)),
                  modeAnnProdRev v = modeAnnProdRev (fun i : Fin a => v (Fin.cast h i)) := by
                rintro a _ rfl v; rfl
              refine (hcast (show n = B.card + D.card by omega) _).trans
                (congrArg modeAnnProdRev (funext fun i => ?_))
              dsimp only [gIdx]
              refine Fin.addCases (fun j => ?_) (fun j => ?_) (Fin.cast (show n = B.card + D.card by omega) i) <;>
                simp [Fin.append]
            have hg_eqW : modeAnnProdRev (Fin.append (fun j : Fin B.card => u (B.orderEmbOfFin rfl j))
                  (fun j : Fin D.card => u (D.orderEmbOfFin rfl j))) =
                modeAnnProdRev (fun i : Fin n => u (gIdx i)) := by
              have hcast : ∀ {a b : ℕ} (h : a = b) (v : Fin b → (↥W → ℂ)),
                  modeAnnProdRev v = modeAnnProdRev (fun i : Fin a => v (Fin.cast h i)) := by
                rintro a _ rfl v; rfl
              refine (hcast (show n = B.card + D.card by omega) _).trans
                (congrArg modeAnnProdRev (funext fun i => ?_))
              dsimp only [gIdx]
              refine Fin.addCases (fun j => ?_) (fun j => ?_) (Fin.cast (show n = B.card + D.card by omega) i) <;>
                simp [Fin.append]
            have hf_eq : (Fin.append (fun i : Fin A.card => extW W (u (A.orderEmbOfFin rfl i)))
                  (fun i : Fin D.card => extW W (u (D.orderEmbOfFin rfl i)))) =
                fun i : Fin n => extW W (u (fIdx i)) := by
              funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [fIdx, Fin.append]
            have hf_eqW : (Fin.append (fun i : Fin A.card => u (A.orderEmbOfFin rfl i))
                  (fun i : Fin D.card => u (D.orderEmbOfFin rfl i))) =
                fun i : Fin n => u (fIdx i) := by
              funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [fIdx, Fin.append]
            rw [hg_eq, hg_eqW, hf_eq, hf_eqW, qfState_exact_wick]
            have hwick := approx_wick_mode hpos htr (fun i : Fin n => extW W (u (fIdx i)))
              (fun i : Fin n => extW W (u (gIdx i)))
              (fun i => (hunit_extu (fIdx i)).le) (fun i => (hunit_extu (gIdx i)).le)
            have hmat_eq : (Matrix.of fun a b : Fin n =>
                  star (extW W (u (gIdx b))) ⬝ᵥ γ *ᵥ extW W (u (fIdx a))) =
                Matrix.of fun a b : Fin n => star (u (gIdx b)) ⬝ᵥ γ_W *ᵥ u (fIdx a) := by
              ext a b
              exact extW_quad_eq W γ (u (fIdx a)) (u (gIdx b))
            rw [hmat_eq] at hwick
            have hA_le : ∀ a b : Fin n, ‖star (u (gIdx b)) ⬝ᵥ γ_W *ᵥ u (fIdx a)‖ ≤ 1 := fun a b => by
              have h1 : star (u (gIdx b)) ⬝ᵥ γ_W *ᵥ u (fIdx a) =
                  LinearMap.trace ℂ (Fock Λ) (modeCre (extW W (u (fIdx a))) * modeAnn (extW W (u (gIdx b))) * ρ) := by
                rw [trace_modeCre_modeAnn]
                exact (congrFun (congrFun hmat_eq a) b).symm
              rw [h1]
              have hcs := trace_cauchy_schwarz hpos (modeCre (extW W (u (fIdx a)))) (modeAnn (extW W (u (gIdx b))))
              have hb1 : (LinearMap.trace ℂ (Fock Λ) (modeCre (extW W (u (fIdx a))) *
                  LinearMap.adjoint (modeCre (extW W (u (fIdx a)))) * ρ)).re ≤ 1 := by
                have h := trace_op_norm_le hpos htr (LinearMap.adjoint (modeCre (extW W (u (fIdx a))))) fun ψ => by
                  rw [modeAnn_eq_adjoint_modeCre]
                  have := modeAnn_norm_le (extW W (u (fIdx a))) ψ
                  rw [hunit_extu, Real.sqrt_one, one_mul] at this; exact this
                rwa [LinearMap.adjoint_adjoint] at h
              have hb2 : (LinearMap.trace ℂ (Fock Λ) (LinearMap.adjoint (modeAnn (extW W (u (gIdx b)))) *
                  modeAnn (extW W (u (gIdx b))) * ρ)).re ≤ 1 :=
                trace_op_norm_le hpos htr (modeAnn (extW W (u (gIdx b)))) fun ψ => by
                  have := modeAnn_norm_le (extW W (u (gIdx b))) ψ
                  rw [hunit_extu, Real.sqrt_one, one_mul] at this; exact this
              calc _ ≤ Real.sqrt 1 * Real.sqrt 1 :=
                    hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hb1) (Real.sqrt_le_sqrt hb2)
                      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
                _ = 1 := by norm_num
            have hB_le : ∀ a b : Fin n, ‖star (u (gIdx b)) ⬝ᵥ G *ᵥ u (fIdx a)‖ ≤ 1 := fun a b => by
              have hposG := qfState_isPositive G hG0 hG1
              have htrG := qfState_trace G hG0
              have h1 : star (u (gIdx b)) ⬝ᵥ G *ᵥ u (fIdx a) =
                  LinearMap.trace ℂ (Fock ↥W) (modeCre (u (fIdx a)) * modeAnn (u (gIdx b)) * qfState G hG0) := by
                rw [trace_modeCre_modeAnn, qfState_oneRDM]
              rw [h1]
              have hcs := trace_cauchy_schwarz hposG (modeCre (u (fIdx a))) (modeAnn (u (gIdx b)))
              have hb1 : (LinearMap.trace ℂ (Fock ↥W) (modeCre (u (fIdx a)) *
                  LinearMap.adjoint (modeCre (u (fIdx a))) * qfState G hG0)).re ≤ 1 := by
                have h := trace_op_norm_le hposG htrG (LinearMap.adjoint (modeCre (u (fIdx a)))) fun ψ => by
                  rw [modeAnn_eq_adjoint_modeCre]
                  have := modeAnn_norm_le (u (fIdx a)) ψ
                  rw [hunit_u, Real.sqrt_one, one_mul] at this; exact this
                rwa [LinearMap.adjoint_adjoint] at h
              have hb2 : (LinearMap.trace ℂ (Fock ↥W) (LinearMap.adjoint (modeAnn (u (gIdx b))) *
                  modeAnn (u (gIdx b)) * qfState G hG0)).re ≤ 1 :=
                trace_op_norm_le hposG htrG (modeAnn (u (gIdx b))) fun ψ => by
                  have := modeAnn_norm_le (u (gIdx b)) ψ
                  rw [hunit_u, Real.sqrt_one, one_mul] at this; exact this
              calc _ ≤ Real.sqrt 1 * Real.sqrt 1 :=
                    hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hb1) (Real.sqrt_le_sqrt hb2)
                      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
                _ = 1 := by norm_num
            have hdet_diff := det_sub_det_le
              (Matrix.of fun a b : Fin n => star (u (gIdx b)) ⬝ᵥ γ_W *ᵥ u (fIdx a))
              (Matrix.of fun a b : Fin n => star (u (gIdx b)) ⬝ᵥ G *ᵥ u (fIdx a))
              hA_le hB_le (Holes.matTraceNorm (γ_W - G)) htr_nn fun a b => by
                simp only [Matrix.of_apply]
                have hsub : star (u (gIdx b)) ⬝ᵥ γ_W *ᵥ u (fIdx a) - star (u (gIdx b)) ⬝ᵥ G *ᵥ u (fIdx a) =
                    star (u (gIdx b)) ⬝ᵥ (γ_W - G) *ᵥ u (fIdx a) := by
                  rw [Matrix.sub_mulVec, dotProduct_sub]
                rw [hsub]
                exact norm_quad_le_matTraceNorm (γ_W - G) (u (fIdx a)) (u (gIdx b))
                  (hunit_u _).le (hunit_u _).le
            have hwick_imp : (2 * (Nat.factorial n : ℝ)) *
                ∑ b : Fin n, Real.sqrt (star (extW W (u (gIdx b))) ⬝ᵥ (γ - γ * γ) *ᵥ extW W (u (gIdx b))).re ≤
                (2 * (Nat.factorial K : ℝ) * (K : ℝ)) * Real.sqrt imp_W := by
              have hsum_le : ∑ b : Fin n, Real.sqrt (star (extW W (u (gIdx b))) ⬝ᵥ (γ - γ * γ) *ᵥ extW W (u (gIdx b))).re ≤
                  (n : ℝ) * Real.sqrt imp_W := by
                calc _ ≤ ∑ _b : Fin n, Real.sqrt imp_W :=
                      Finset.sum_le_sum fun b _ => Real.sqrt_le_sqrt (himp_u (gIdx b))
                  _ = (n : ℝ) * Real.sqrt imp_W := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hfac_le : (Nat.factorial n : ℝ) ≤ (Nat.factorial K : ℝ) := by
                exact_mod_cast Nat.factorial_le hn_le
              have hn_leR : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hn_le
              calc (2 * (Nat.factorial n : ℝ)) * ∑ b, _
                  ≤ (2 * (Nat.factorial n : ℝ)) * ((n : ℝ) * Real.sqrt imp_W) :=
                    mul_le_mul_of_nonneg_left hsum_le (by positivity)
                _ = (2 * (Nat.factorial n : ℝ) * (n : ℝ)) * Real.sqrt imp_W := by ring
                _ ≤ (2 * (Nat.factorial K : ℝ) * (K : ℝ)) * Real.sqrt imp_W :=
                    mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
            have hdet_K : (Nat.factorial n : ℝ) * (n : ℝ) * Holes.matTraceNorm (γ_W - G) ≤
                (2 * (Nat.factorial K : ℝ) * (K : ℝ)) * Holes.matTraceNorm (γ_W - G) := by
              have hfac_le : (Nat.factorial n : ℝ) ≤ (Nat.factorial K : ℝ) := by
                exact_mod_cast Nat.factorial_le hn_le
              have hn_leR : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hn_le
              refine mul_le_mul_of_nonneg_right ?_ htr_nn
              nlinarith
            have hcoeff_bd : ‖cMat A B * (-1 : ℂ) ^ D.card‖ ≤ M := by
              rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]; exact hcMat_le A B
            rw [norm_mul]
            refine (mul_le_mul_of_nonneg_right hcoeff_bd (norm_nonneg _)).trans ?_
            have htri_in : ‖LinearMap.trace ℂ (Fock Λ)
                    (modeCreProd (fun i : Fin n => extW W (u (fIdx i))) *
                      modeAnnProdRev (fun i : Fin n => extW W (u (gIdx i))) * ρ) -
                (Matrix.of fun a b : Fin n => star (u (gIdx b)) ⬝ᵥ G *ᵥ u (fIdx a)).det‖ ≤
                (2 * (Nat.factorial K : ℝ) * (K : ℝ) + 1) * (Real.sqrt imp_W + Holes.matTraceNorm (γ_W - G)) := by
              have hsplit : LinearMap.trace ℂ (Fock Λ)
                    (modeCreProd (fun i : Fin n => extW W (u (fIdx i))) *
                      modeAnnProdRev (fun i : Fin n => extW W (u (gIdx i))) * ρ) -
                  (Matrix.of fun a b : Fin n => star (u (gIdx b)) ⬝ᵥ G *ᵥ u (fIdx a)).det =
                (LinearMap.trace ℂ (Fock Λ)
                    (modeCreProd (fun i : Fin n => extW W (u (fIdx i))) *
                      modeAnnProdRev (fun i : Fin n => extW W (u (gIdx i))) * ρ) -
                  (Matrix.of fun a b : Fin n => star (u (gIdx b)) ⬝ᵥ γ_W *ᵥ u (fIdx a)).det) +
                ((Matrix.of fun a b : Fin n => star (u (gIdx b)) ⬝ᵥ γ_W *ᵥ u (fIdx a)).det -
                  (Matrix.of fun a b : Fin n => star (u (gIdx b)) ⬝ᵥ G *ᵥ u (fIdx a)).det) := by ring
              rw [hsplit]
              have h1 := (norm_add_le _ _).trans (add_le_add (hwick.trans hwick_imp) (hdet_diff.trans hdet_K))
              nlinarith [Real.sqrt_nonneg imp_W]
            calc M * ‖_‖ ≤ M * ((2 * (Nat.factorial K : ℝ) * (K : ℝ) + 1) *
                    (Real.sqrt imp_W + Holes.matTraceNorm (γ_W - G))) :=
                  mul_le_mul_of_nonneg_left htri_in hM
              _ = _ := by ring
          · -- `¬ Disjoint B D`: `modeAnnProdRev` has a duplicate mode, so both terms vanish!
            obtain ⟨r, hrB, hrD⟩ := Finset.not_disjoint_iff.mp hdisjB
            have hrB' : r ∈ Set.range (B.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hrB
            have hrD' : r ∈ Set.range (D.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hrD
            rcases hrB' with ⟨iB, hiB⟩
            rcases hrD' with ⟨iD, hiD⟩
            have hann_dup : ∀ {ι : Type _} [Fintype ι] [DecidableEq ι] (w : Fin K → (ι → ℂ)),
                modeAnnProdRev (Fin.append (fun j : Fin B.card => w (B.orderEmbOfFin rfl j))
                  (fun j : Fin D.card => w (D.orderEmbOfFin rfl j))) = 0 := by
              intro ι _ _ w
              rw [← modeAnnProdRev_append]
              have hcre0 := modeCreProd_dup_zero (fun j : Fin B.card => w (B.orderEmbOfFin rfl j))
                (fun j : Fin D.card => w (D.orderEmbOfFin rfl j)) ⟨iB, iD, by rw [hiB, hiD]⟩
              have h := congrArg LinearMap.adjoint hcre0
              rwa [end_adjoint_mul, adjoint_modeCreProd, adjoint_modeCreProd, map_zero] at h
            rw [hann_dup (ι := Λ) (fun r => extW W (u r)), hann_dup (ι := ↥W) u, mul_zero, zero_mul, map_zero,
              mul_zero, zero_mul, map_zero, sub_self, mul_zero, norm_zero]
            exact hrhs_nn
        · -- `¬ Disjoint A D`: `modeCreProd` has a duplicate mode, so both terms vanish!
          obtain ⟨r, hrA, hrD⟩ := Finset.not_disjoint_iff.mp hdisjA
          have hrA' : r ∈ Set.range (A.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hrA
          have hrD' : r ∈ Set.range (D.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hrD
          rcases hrA' with ⟨iA, hiA⟩
          rcases hrD' with ⟨iD, hiD⟩
          have hcre_dup : ∀ {ι : Type _} [Fintype ι] [DecidableEq ι] (w : Fin K → (ι → ℂ)),
              modeCreProd (Fin.append (fun i : Fin A.card => w (A.orderEmbOfFin rfl i))
                (fun i : Fin D.card => w (D.orderEmbOfFin rfl i))) = 0 := by
            intro ι _ _ w
            rw [← modeCreProd_append]
            exact modeCreProd_dup_zero (fun i : Fin A.card => w (A.orderEmbOfFin rfl i))
              (fun i : Fin D.card => w (D.orderEmbOfFin rfl i)) ⟨iA, iD, by rw [hiA, hiD]⟩
          rw [hcre_dup (ι := Λ) (fun r => extW W (u r)), hcre_dup (ι := ↥W) u, zero_mul, zero_mul, map_zero,
            zero_mul, zero_mul, map_zero, sub_self, mul_zero, norm_zero]
          exact hrhs_nn
      · -- `A.card ≠ B.card`: particle-number conservation gives `0 - 0 = 0`!
        have hne : A.card + D.card ≠ B.card + D.card := by omega
        rw [hρ_num hne, qfState_number_conserving G hG0 hne, sub_self, mul_zero, norm_zero]
        exact hrhs_nn
    unfold stateExpect
    rw [← Complex.sub_re]
    calc |(LinearMap.trace ℂ (Fock Λ) (opK_Λ * ρ) - LinearMap.trace ℂ (Fock ↥W) (opK_W * qfState G hG0)).re|
        ≤ ‖LinearMap.trace ℂ (Fock Λ) (opK_Λ * ρ) - LinearMap.trace ℂ (Fock ↥W) (opK_W * qfState G hG0)‖ :=
          Complex.abs_re_le_norm _
      _ = ‖∑ A : Finset (Fin K), ∑ B : Finset (Fin K), ∑ D : Finset (Fin K),
            (cMat A B * (-1 : ℂ) ^ D.card) *
              (LinearMap.trace ℂ (Fock Λ)
                  (modeCreProd (Fin.append (fun i : Fin A.card => extW W (u (A.orderEmbOfFin rfl i)))
                      (fun i : Fin D.card => extW W (u (D.orderEmbOfFin rfl i)))) *
                    modeAnnProdRev (Fin.append (fun i : Fin B.card => extW W (u (B.orderEmbOfFin rfl i)))
                      (fun i : Fin D.card => extW W (u (D.orderEmbOfFin rfl i)))) * ρ) -
                LinearMap.trace ℂ (Fock ↥W)
                  (modeCreProd (Fin.append (fun i : Fin A.card => u (A.orderEmbOfFin rfl i))
                      (fun i : Fin D.card => u (D.orderEmbOfFin rfl i))) *
                    modeAnnProdRev (Fin.append (fun i : Fin B.card => u (B.orderEmbOfFin rfl i))
                      (fun i : Fin D.card => u (D.orderEmbOfFin rfl i))) * qfState G hG0))‖ := by
          rw [htr_diff]
      _ ≤ ∑ A : Finset (Fin K), ∑ B : Finset (Fin K), ∑ D : Finset (Fin K), ‖_‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ => norm_sum_le _ _))
      _ ≤ ∑ _A : Finset (Fin K), ∑ _B : Finset (Fin K), ∑ _D : Finset (Fin K),
            ((2 * (Nat.factorial K : ℝ) * (K : ℝ) + 1) * M) *
              (Real.sqrt imp_W + Holes.matTraceNorm (γ_W - G)) :=
          Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => Finset.sum_le_sum fun D _ => hterm_bd A B D
      _ = ((8 : ℝ) ^ K * (2 * (Nat.factorial K : ℝ) * (K : ℝ) + 1) * M) *
            (Real.sqrt imp_W + Holes.matTraceNorm (γ_W - G)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
          have h8 : ((2 : ℝ) ^ K) * ((2 : ℝ) ^ K * (2 : ℝ) ^ K) = (8 : ℝ) ^ K := by
            rw [← mul_pow, ← mul_pow]; norm_num
          linear_combination (((2 * (Nat.factorial K : ℝ) * (K : ℝ) + 1) * M) *
            (Real.sqrt imp_W + Holes.matTraceNorm (γ_W - G))) * h8
  -- Combine Steps 5 and 6 by triangle inequality!
  rw [← hExp_Λ, ← hExp_W]
  have htri : |stateExpect O_Λ ρ - stateExpect O_W (qfState G hG0)| ≤
      |stateExpect O_Λ ρ - stateExpect opK_Λ ρ| +
      |stateExpect opK_Λ ρ - stateExpect opK_W (qfState G hG0)| +
      |stateExpect O_W (qfState G hG0) - stateExpect opK_W (qfState G hG0)| := by
    have heq : stateExpect O_Λ ρ - stateExpect O_W (qfState G hG0) =
        ((stateExpect O_Λ ρ - stateExpect opK_Λ ρ) +
          (stateExpect opK_Λ ρ - stateExpect opK_W (qfState G hG0))) -
        (stateExpect O_W (qfState G hG0) - stateExpect opK_W (qfState G hG0)) := by ring
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

end CARModes

/-! ### Module 3B: Lattice Fermi-Sea Matrix, Uniform Kernel Convergence, Subcube Projection, Hadamard, and DPP Convergence -/

section FermiDPP

open HubbardTexture (TorMom Mom)

private lemma mF_add_arg' {n : ℕ} (y : Fin n → ℤ) (p q : TorMom n) :
    (UnitAddTorus.mFourier y (p + q) : ℂ) =
      (UnitAddTorus.mFourier y p : ℂ) * (UnitAddTorus.mFourier y q : ℂ) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, fourier_apply, fourier_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul]

private lemma mF_norm' {n : ℕ} (y : Fin n → ℤ) (p : TorMom n) :
    ‖(UnitAddTorus.mFourier y p : ℂ)‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]

private lemma mF_zero' {n : ℕ} (p : TorMom n) :
    (UnitAddTorus.mFourier (0 : Fin n → ℤ) p : ℂ) = 1 := by
  simp [UnitAddTorus.mFourier]

private lemma mF_sub_eq' {n : ℕ} (a b : Fin n → ℤ) (p : TorMom n) :
    (UnitAddTorus.mFourier (fun j => a j - b j) p : ℂ) =
      star (UnitAddTorus.mFourier (fun j => -a j) p : ℂ) *
        (UnitAddTorus.mFourier (fun j => -b j) p : ℂ) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [fourier_apply, fourier_apply, fourier_apply, Complex.star_def, ← Circle.coe_inv_eq_conj,
    ← Circle.coe_mul, ← AddCircle.toCircle_neg, ← AddCircle.toCircle_add, ← neg_smul, ← add_smul]
  congr 2; ring

private lemma mF_int_ite {n : ℕ} (y : Fin n → ℤ) :
    ∫ p : TorMom n, (UnitAddTorus.mFourier y p : ℂ) = if y = 0 then 1 else 0 := by
  by_cases hy : y = 0
  · subst hy
    rw [ite_eq_left rfl]
    simp_rw [mF_zero']
    rw [integral_const, measureReal_def, volume_pi, Measure.pi_univ]
    simp
  · rw [ite_eq_right hy]
    obtain ⟨a, ha⟩ : ∃ a, y a ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hy (funext hcon)
    have ha' : (y a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
    refine integral_eq_zero_of_add_right_eq_neg
      (g := Pi.single a ((1 / (2 * (y a : ℝ)) : ℝ) : UnitAddCircle)) fun p => ?_
    rw [mF_add_arg']
    have hs : (UnitAddTorus.mFourier y (Pi.single a ((1 / (2 * (y a : ℝ)) : ℝ) : UnitAddCircle)) : ℂ) = -1 := by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
      rw [Finset.prod_eq_single a]
      · rw [Pi.single_eq_same, fourier_coe_apply]
        have he : (2 : ℂ) * Real.pi * Complex.I * (y a : ℂ) * ((1 / (2 * (y a : ℝ)) : ℝ) : ℂ) / (1 : ℝ) =
            Real.pi * Complex.I := by
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr ha']
        rw [he, Complex.exp_pi_mul_I]
      · intro b _ hb; rw [Pi.single_eq_of_ne hb, fourier_eval_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hs]; ring

/-- Lattice Fermi-sea one-particle density matrix `1_{W_ℓ(0)} F 1_{W_ℓ(0)}`. -/
private def fermiMat (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (n₀ s₀ : ℕ) (μ : ℝ) :
    Matrix ↥(windowBox d L R ℓ 0) ↥(windowBox d L R ℓ 0) ℂ :=
  Matrix.of fun x y =>
    ∫ p : TorMom d.toNat,
      (UnitAddTorus.mFourier (fun j => torusCoord (x.1 j) - torusCoord (y.1 j)) p : ℂ) *
        ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)

private lemma fermiInd_measurable (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) :
    Measurable (fermiInd d n₀ s₀ μ) := by
  unfold fermiInd
  have hcont : Continuous (multiW d n₀ s₀) := by
    unfold multiW scaleAvg
    refine continuous_finsetSum _ fun a _ => continuous_const.mul <|
      continuous_finsetSum _ fun i _ => continuous_const.mul <|
        continuous_finsetSum _ fun s _ => ?_
    exact (((UnitAddTorus.mFourier (Pi.single a (s : ℤ))).continuous.sub continuous_const).norm.pow 2).div_const _
  exact Measurable.ite (measurableSet_lt hcont.measurable measurable_const) measurable_const measurable_const

private lemma fermiInd_bounds (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (p : TorMom d.toNat) :
    0 ≤ fermiInd d n₀ s₀ μ p ∧ fermiInd d n₀ s₀ μ p ≤ 1 := by
  unfold fermiInd; split_ifs <;> constructor <;> norm_num

private lemma fermiMat_diag_eq (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (n₀ s₀ : ℕ) (μ : ℝ)
    (x : ↥(windowBox d L R ℓ 0)) :
    fermiMat d L R ℓ n₀ s₀ μ x x = (fermiRho d n₀ s₀ μ : ℂ) := by
  simp only [fermiMat, Matrix.of_apply, sub_self]
  have h0 : (fun _ : Fin d.toNat => (0 : ℤ)) = (0 : Fin d.toNat → ℤ) := rfl
  simp_rw [h0, mF_zero', one_mul]
  exact integral_ofReal

private lemma fermiMat_quad_eq (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (n₀ s₀ : ℕ) (μ : ℝ)
    (v : ↥(windowBox d L R ℓ 0) → ℂ) :
    star v ⬝ᵥ fermiMat d L R ℓ n₀ s₀ μ *ᵥ v =
      ∫ p : TorMom d.toNat, ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) *
        ((‖∑ x : ↥(windowBox d L R ℓ 0),
          (UnitAddTorus.mFourier (fun j => -torusCoord (x.1 j)) p : ℂ) * v x‖ ^ 2 : ℝ) : ℂ) := by
  have hint_ent : ∀ x y : ↥(windowBox d L R ℓ 0),
      Integrable (fun p : TorMom d.toNat =>
        star (v x) * ((UnitAddTorus.mFourier (fun j => torusCoord (x.1 j) - torusCoord (y.1 j)) p : ℂ) *
          ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)) * v y) := fun x y => by
    refine Integrable.mono' (integrable_const (‖v x‖ * ‖v y‖)) ?_ (Eventually.of_forall fun p => ?_)
    · have hm1 : Measurable fun p : TorMom d.toNat =>
          (UnitAddTorus.mFourier (fun j => torusCoord (x.1 j) - torusCoord (y.1 j)) p : ℂ) :=
        (UnitAddTorus.mFourier _).continuous.measurable
      have hm2 : Measurable fun p : TorMom d.toNat => ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) :=
        Complex.continuous_ofReal.measurable.comp (fermiInd_measurable d n₀ s₀ μ)
      exact ((measurable_const.mul (hm1.mul hm2)).mul measurable_const).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul, norm_star, mF_norm', one_mul, Complex.norm_real,
        Real.norm_of_nonneg (fermiInd_bounds d n₀ s₀ μ p).1]
      calc ‖v x‖ * fermiInd d n₀ s₀ μ p * ‖v y‖
          ≤ ‖v x‖ * 1 * ‖v y‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (fermiInd_bounds d n₀ s₀ μ p).2 (norm_nonneg _)) (norm_nonneg _)
        _ = ‖v x‖ * ‖v y‖ := by ring
  calc star v ⬝ᵥ fermiMat d L R ℓ n₀ s₀ μ *ᵥ v
      = ∑ x : ↥(windowBox d L R ℓ 0), ∑ y : ↥(windowBox d L R ℓ 0),
          ∫ p : TorMom d.toNat, star (v x) *
            ((UnitAddTorus.mFourier (fun j => torusCoord (x.1 j) - torusCoord (y.1 j)) p : ℂ) *
              ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)) * v y := by
        simp only [dotProduct, Matrix.mulVec, fermiMat, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← integral_mul_const, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun p => by ring)
    _ = ∫ p : TorMom d.toNat, ∑ x : ↥(windowBox d L R ℓ 0), ∑ y : ↥(windowBox d L R ℓ 0),
          star (v x) * ((UnitAddTorus.mFourier (fun j => torusCoord (x.1 j) - torusCoord (y.1 j)) p : ℂ) *
            ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ)) * v y := by
        symm
        rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint_ent x y]
        refine Finset.sum_congr rfl fun x _ => ?_
        exact integral_finsetSum _ fun y _ => hint_ent x y
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        dsimp only
        rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mF_sub_eq', map_mul, Complex.star_def]
        ring

private lemma fermiMat_posSemidef_and_le_one (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (n₀ s₀ : ℕ) (μ : ℝ) :
    (fermiMat d L R ℓ n₀ s₀ μ).PosSemidef ∧ (1 - fermiMat d L R ℓ n₀ s₀ μ).PosSemidef := by
  have hherm : (fermiMat d L R ℓ n₀ s₀ μ).IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, fermiMat, Matrix.of_apply]
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [fourier_apply, fourier_apply, ← Circle.coe_inv_eq_conj, ← AddCircle.toCircle_neg, ← neg_smul]
    congr 2; ring
  have hparseval : ∀ v : ↥(windowBox d L R ℓ 0) → ℂ,
      ∫ p : TorMom d.toNat, ((‖∑ x : ↥(windowBox d L R ℓ 0),
        (UnitAddTorus.mFourier (fun j => -torusCoord (x.1 j)) p : ℂ) * v x‖ ^ 2 : ℝ) : ℂ) =
      star v ⬝ᵥ v := fun v => by
    have hexp : ∀ p : TorMom d.toNat,
        ((‖∑ x : ↥(windowBox d L R ℓ 0),
          (UnitAddTorus.mFourier (fun j => -torusCoord (x.1 j)) p : ℂ) * v x‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : ↥(windowBox d L R ℓ 0), ∑ y : ↥(windowBox d L R ℓ 0),
          (star (v x) * v y) * (UnitAddTorus.mFourier (fun j => torusCoord (x.1 j) - torusCoord (y.1 j)) p : ℂ) := by
      intro p
      rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mF_sub_eq', map_mul, Complex.star_def]; ring
    simp_rw [hexp]
    have hint : ∀ x y : ↥(windowBox d L R ℓ 0),
        Integrable (fun p : TorMom d.toNat => (star (v x) * v y) *
          (UnitAddTorus.mFourier (fun j => torusCoord (x.1 j) - torusCoord (y.1 j)) p : ℂ)) := fun x y =>
      (continuous_const.mul (UnitAddTorus.mFourier _).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint x y]
    unfold dotProduct
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => hint x y]
    rw [Finset.sum_eq_single x]
    · rw [integral_const_mul, show (fun j : Fin d.toNat => torusCoord (x.1 j) - torusCoord (x.1 j)) = 0 by
        funext j; simp, mF_int_ite, ite_eq_left rfl, mul_one]; rfl
    · intro y _ hyx
      rw [integral_const_mul, mF_int_ite]
      have hne : (fun j => torusCoord (x.1 j) - torusCoord (y.1 j)) ≠ 0 := by
        intro h0; apply hyx; ext j
        have hj : torusCoord (x.1 j) = torusCoord (y.1 j) := sub_eq_zero.mp (congrFun h0 j)
        rw [← torusCoord_cast (x.1 j), ← torusCoord_cast (y.1 j), hj]
      rw [ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ x) h
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hherm, fun v => ?_⟩
    rw [fermiMat_quad_eq]
    have hre : ∫ p : TorMom d.toNat, ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) *
          ((‖∑ x : ↥(windowBox d L R ℓ 0),
            (UnitAddTorus.mFourier (fun j => -torusCoord (x.1 j)) p : ℂ) * v x‖ ^ 2 : ℝ) : ℂ) =
        ((∫ p : TorMom d.toNat, fermiInd d n₀ s₀ μ p *
          ‖∑ x : ↥(windowBox d L R ℓ 0),
            (UnitAddTorus.mFourier (fun j => -torusCoord (x.1 j)) p : ℂ) * v x‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [← Complex.ofReal_mul]; exact integral_ofReal
    rw [hre, Complex.le_def]
    exact ⟨integral_nonneg fun p => mul_nonneg (fermiInd_bounds d n₀ s₀ μ p).1 (sq_nonneg _), rfl⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.sub Matrix.isHermitian_one hherm, fun v => ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← hparseval v, fermiMat_quad_eq]
    have hc1 : Continuous (fun p : TorMom d.toNat => ((‖∑ x : ↥(windowBox d L R ℓ 0),
        (UnitAddTorus.mFourier (fun j => -torusCoord (x.1 j)) p : ℂ) * v x‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_finsetSum _ fun x _ =>
        (UnitAddTorus.mFourier _).continuous.mul continuous_const).norm.pow 2)
    have hint1 : Integrable (fun p : TorMom d.toNat => ((‖∑ x : ↥(windowBox d L R ℓ 0),
        (UnitAddTorus.mFourier (fun j => -torusCoord (x.1 j)) p : ℂ) * v x‖ ^ 2 : ℝ) : ℂ)) :=
      hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun p : TorMom d.toNat => ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) *
        ((‖∑ x : ↥(windowBox d L R ℓ 0),
          (UnitAddTorus.mFourier (fun j => -torusCoord (x.1 j)) p : ℂ) * v x‖ ^ 2 : ℝ) : ℂ)) := by
      refine hint1.norm.mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact ((Complex.continuous_ofReal.measurable.comp (fermiInd_measurable d n₀ s₀ μ)).mul
          hc1.measurable).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fermiInd_bounds d n₀ s₀ μ p).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (fermiInd_bounds d n₀ s₀ μ p).2
    rw [← integral_sub hint1 hint2]
    have hre : ∫ p : TorMom d.toNat, (((‖∑ x : ↥(windowBox d L R ℓ 0),
            (UnitAddTorus.mFourier (fun j => -torusCoord (x.1 j)) p : ℂ) * v x‖ ^ 2 : ℝ) : ℂ) -
          ((fermiInd d n₀ s₀ μ p : ℝ) : ℂ) *
            ((‖∑ x : ↥(windowBox d L R ℓ 0),
              (UnitAddTorus.mFourier (fun j => -torusCoord (x.1 j)) p : ℂ) * v x‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ p : TorMom d.toNat, (1 - fermiInd d n₀ s₀ μ p) *
          ‖∑ x : ↥(windowBox d L R ℓ 0),
            (UnitAddTorus.mFourier (fun j => -torusCoord (x.1 j)) p : ℂ) * v x‖ ^ 2 : ℝ) : ℂ) := by
      refine (integral_congr_ae (Eventually.of_forall fun p => ?_)).trans
        (integral_ofReal (f := fun p : TorMom d.toNat => (1 - fermiInd d n₀ s₀ μ p) *
          ‖∑ x : ↥(windowBox d L R ℓ 0),
            (UnitAddTorus.mFourier (fun j => -torusCoord (x.1 j)) p : ℂ) * v x‖ ^ 2))
      have hreal : ‖∑ x : ↥(windowBox d L R ℓ 0),
            (UnitAddTorus.mFourier (fun j => -torusCoord (x.1 j)) p : ℂ) * v x‖ ^ 2 -
          fermiInd d n₀ s₀ μ p * ‖∑ x : ↥(windowBox d L R ℓ 0),
            (UnitAddTorus.mFourier (fun j => -torusCoord (x.1 j)) p : ℂ) * v x‖ ^ 2 =
          (1 - fermiInd d n₀ s₀ μ p) * ‖∑ x : ↥(windowBox d L R ℓ 0),
            (UnitAddTorus.mFourier (fun j => -torusCoord (x.1 j)) p : ℂ) * v x‖ ^ 2 := by ring
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub]
      exact congrArg Complex.ofReal hreal
    rw [hre, Complex.le_def]
    exact ⟨integral_nonneg fun p => mul_nonneg (by linarith [(fermiInd_bounds d n₀ s₀ μ p).2]) (sq_nonneg _), rfl⟩

/-- Unified torus-to-momentum coordinate map `txD` (`d = 2` or `d = 3`) at scale `μ`. -/
private def txD (d : Dim) (μ : ℝ) : TorMom d.toNat → Mom d.toNat :=
  match d with
  | .d2 => HubbardPlane.tx μ
  | .d3 => HubbardTexture.tx μ

private def boxSD (d : Dim) (μ : ℝ) : Set (Mom d.toNat) :=
  match d with
  | .d2 => HubbardPlane.boxS μ
  | .d3 => HubbardTexture.boxS μ

private lemma measurable_txD (d : Dim) (μ : ℝ) : Measurable (txD d μ) := by
  cases d with
  | d2 => exact HubbardPlane.measurable_tx μ
  | d3 => exact HubbardTexture.measurable_tx μ

private lemma measurableSet_boxSD (d : Dim) (μ : ℝ) : MeasurableSet (boxSD d μ) := by
  cases d with
  | d2 => exact HubbardPlane.measurableSet_boxS μ
  | d3 => exact HubbardTexture.measurableSet_boxS μ

private lemma map_txD (d : Dim) {R : ℝ} (hR : 0 < R) :
    Measure.map (txD d (R ^ (-2 : ℤ))) (volume : Measure (TorMom d.toNat)) =
      ENNReal.ofReal ((R ^ d.toNat : ℝ)⁻¹) •
        (HubbardPlane.momMeasure d.toNat).restrict (boxSD d (R ^ (-2 : ℤ))) := by
  have hμ : 0 < R ^ (-2 : ℤ) := by positivity
  cases d with
  | d2 =>
    have h := HubbardPlane.map_tx hμ
    have he : R ^ (-2 : ℤ) = ((R ^ 2 : ℝ)⁻¹) := by rw [zpow_neg, zpow_two, ← sq]
    change Measure.map (HubbardPlane.tx (R ^ (-2 : ℤ))) volume =
      ENNReal.ofReal (R ^ 2)⁻¹ • (HubbardPlane.momMeasure 2).restrict (HubbardPlane.boxS (R ^ (-2 : ℤ)))
    rw [HubbardPlane.momMeasure, ← he]
    exact h
  | d3 =>
    have h := HubbardTexture.map_tx hμ
    have he : (R ^ (-2 : ℤ)) ^ (3 / 2 : ℝ) = ((R ^ 3 : ℝ)⁻¹) := by
      rw [zpow_neg, zpow_two, ← sq, Real.inv_rpow (sq_nonneg R), ← Real.rpow_natCast R 2,
        ← Real.rpow_mul hR.le]
      norm_num
    change Measure.map (HubbardTexture.tx (R ^ (-2 : ℤ))) volume =
      ENNReal.ofReal (R ^ 3)⁻¹ • (HubbardTexture.momMeasure 3).restrict (HubbardTexture.boxS (R ^ (-2 : ℤ)))
    rwa [← he]

private lemma mFourier_eq_exp_txD (d : Dim) {R : ℝ} (hR : 0 < R) (z : Fin d.toNat → ℤ)
    (t : TorMom d.toNat) :
    (UnitAddTorus.mFourier z t : ℂ) =
      Complex.exp (Complex.I * ((∑ j : Fin d.toNat, txD d (R ^ (-2 : ℤ)) t j * ((z j : ℝ) / R) : ℝ) : ℂ)) := by
  have hμ : 0 < R ^ (-2 : ℤ) := by positivity
  have hsq : Real.sqrt (R ^ (-2 : ℤ)) = R⁻¹ := by
    rw [zpow_neg, zpow_two, ← sq, Real.sqrt_inv, Real.sqrt_sq hR.le]
  have hcoe : ∀ j : Fin d.toNat,
      ((Real.sqrt (R ^ (-2 : ℤ)) / (2 * Real.pi) * txD d (R ^ (-2 : ℤ)) t j : ℝ) : UnitAddCircle) = t j := by
    cases d with
    | d2 => exact fun j => HubbardPlane.coe_tx hμ t j
    | d3 => exact fun j => HubbardTexture.coe_tx hμ t j
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← hcoe j, fourier_coe_apply, hsq]
  congr 1
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by positivity
  push_cast
  field_simp [h2pi, Complex.ofReal_ne_zero.mpr hR.ne']

private lemma multiW_le_txD_normSq (d : Dim) {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀)
    {R : ℝ} (hR : 0 < R) (t : TorMom d.toNat) :
    multiW d n₀ s₀ t ≤ R ^ (-2 : ℤ) * ‖txD d (R ^ (-2 : ℤ)) t‖ ^ 2 := by
  have hμ : 0 < R ^ (-2 : ℤ) := by positivity
  have hsq : Real.sqrt (R ^ (-2 : ℤ)) = R⁻¹ := by
    rw [zpow_neg, zpow_two, ← sq, Real.sqrt_inv, Real.sqrt_sq hR.le]
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  unfold multiW
  refine Finset.sum_le_sum fun a _ => ?_
  have hpt : ∀ s : ℕ, 1 ≤ s →
      ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2 ≤
        R ^ (-2 : ℤ) * (txD d (R ^ (-2 : ℤ)) t a) ^ 2 := fun s hs1 => by
    have hstep : (UnitAddTorus.mFourier (Pi.single a (s : ℤ)) t : ℂ) =
        Complex.exp (Complex.I * (((s : ℝ) / R * txD d (R ^ (-2 : ℤ)) t a : ℝ) : ℂ)) := by
      rw [mFourier_eq_exp_txD d hR]
      congr 2; congr 1
      rw [Finset.sum_eq_single a]
      · simp [Pi.single_eq_same]; ring
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hstep]
    set θ : ℝ := (s : ℝ) / R * txD d (R ^ (-2 : ℤ)) t a
    have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im,
        Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hnorm, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hs1) 2)]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := θ)
    have hθ2 : θ ^ 2 = R ^ (-2 : ℤ) * (txD d (R ^ (-2 : ℤ)) t a) ^ 2 * (s : ℝ) ^ 2 := by
      dsimp only [θ]; rw [zpow_neg, zpow_two]; field_simp [hR.ne']
    linarith
  have havg : scaleAvg n₀ s₀ (fun s => ‖(UnitAddTorus.mFourier (Pi.single a (s : ℤ)) t : ℂ) - 1‖ ^ 2 / (s : ℝ) ^ 2) ≤
      scaleAvg n₀ s₀ (fun _ => R ^ (-2 : ℤ) * (txD d (R ^ (-2 : ℤ)) t a) ^ 2) := by
    unfold scaleAvg
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hsm => ?_) (by positivity)) (by positivity)
    have h1 : 1 ≤ 2 ^ i * s₀ := Nat.mul_pos (by positivity) hs
    exact hpt s (h1.trans (Finset.mem_Ico.mp hsm).1)
  exact havg.trans (le_of_eq (HubbardTexture.scaleAvg_const hn hs _))

private lemma ball_subset_boxSD (d : Dim) {m R : ℝ} (hm : 0 < m) (hR : 0 < R) (hmR : m < (Real.pi * R) ^ 2) :
    {p : Mom d.toNat | ‖p‖ ^ 2 < m} ⊆ boxSD d (R ^ (-2 : ℤ)) := by
  intro p hp
  have hsq : Real.sqrt (R ^ (-2 : ℤ)) = R⁻¹ := by
    rw [zpow_neg, zpow_two, ← sq, Real.sqrt_inv, Real.sqrt_sq hR.le]
  have hpiR : Real.pi / Real.sqrt (R ^ (-2 : ℤ)) = Real.pi * R := by rw [hsq, div_inv_eq_mul]
  have hlt : ∀ j : Fin d.toNat, |p j| < Real.pi * R := fun j => by
    have hp' : ‖p‖ ^ 2 < m := hp
    have h1 : (p j) ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (p i)) (Finset.mem_univ j)
    have h2 : |p j| ^ 2 < (Real.pi * R) ^ 2 := by rw [sq_abs]; linarith
    have hpiR_pos : 0 < Real.pi * R := mul_pos Real.pi_pos hR
    nlinarith [abs_nonneg (p j)]
  cases d with
  | d2 =>
    dsimp only [boxSD, HubbardPlane.boxS]
    intro j; rw [hpiR]; exact ⟨by linarith [(abs_lt.mp (hlt j)).1], (abs_lt.mp (hlt j)).2.le⟩
  | d3 =>
    dsimp only [boxSD, HubbardTexture.boxS]
    intro j; rw [hpiR]; exact ⟨by linarith [(abs_lt.mp (hlt j)).1], (abs_lt.mp (hlt j)).2.le⟩

private lemma momMeasure_ball_eq_fermiDensity (d : Dim) {m : ℝ} (hm : 0 < m) :
    ∫ p : Mom d.toNat, (if ‖p‖ ^ 2 < m then (1 : ℝ) else 0) ∂(HubbardPlane.momMeasure d.toNat) =
      fermiDensity d m := by
  have hset : {p : Mom d.toNat | ‖p‖ ^ 2 < m} = Metric.ball (0 : Mom d.toNat) (Real.sqrt m) := by
    ext p; simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
    constructor
    · intro h; exact (Real.lt_sqrt (norm_nonneg p)).mpr h
    · intro h; calc ‖p‖ ^ 2 < (Real.sqrt m) ^ 2 := pow_lt_pow_left₀ h (norm_nonneg p) two_ne_zero
        _ = m := Real.sq_sqrt hm.le
  have hite : (fun p : Mom d.toNat => if ‖p‖ ^ 2 < m then (1 : ℝ) else 0) =
      (Metric.ball (0 : Mom d.toNat) (Real.sqrt m)).indicator (fun _ => (1 : ℝ)) := by
    funext p; rw [← hset]; by_cases h : ‖p‖ ^ 2 < m <;> simp [h]
  rw [hite, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
    HubbardPlane.momMeasure, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Measure.addHaar_ball_of_pos volume _ (Real.sqrt_pos.mpr hm),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (Real.sqrt_nonneg m) _),
    finrank_euclideanSpace_fin]
  have hvol : (volume (Metric.ball (0 : Mom d.toNat) 1)).toReal = unitBallVol d := by
    cases d with
    | d2 =>
      change (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal = Real.pi
      rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.toReal_ofReal Real.pi_pos.le]
    | d3 =>
      change (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal = 4 * Real.pi / 3
      rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
        ENNReal.toReal_ofReal (by positivity)]
      ring
  have hpow : (Real.sqrt m) ^ d.toNat = m ^ (d.toReal / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm.le]
    cases d <;> norm_num [Dim.toNat, Dim.toReal]
  rw [hvol, hpow, fermiDensity]
  ring

private lemma fermiMat_uniform_approx (d : Dim) {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀)
    {m R : ℝ} (hm : 0 < m) (hR : 0 < R) (hmR : m < (Real.pi * R) ^ 2) :
    0 ≤ R ^ d.toNat * fermiRho d n₀ s₀ (m * R ^ (-2 : ℤ)) - fermiDensity d m ∧
    ∀ z : Fin d.toNat → ℤ,
      ‖(R ^ d.toNat : ℂ) * (∫ p : TorMom d.toNat,
          (UnitAddTorus.mFourier z p : ℂ) * ((fermiInd d n₀ s₀ (m * R ^ (-2 : ℤ)) p : ℝ) : ℂ)) -
        fermiKernel d m (fun j => (z j : ℝ) / R)‖ ≤
      R ^ d.toNat * fermiRho d n₀ s₀ (m * R ^ (-2 : ℤ)) - fermiDensity d m := by
  have hμ : 0 < R ^ (-2 : ℤ) := by positivity
  -- Write `fermiInd` as a measurable function of `txD d (R^{-2}) t`:
  let toTor : Mom d.toNat → TorMom d.toNat := fun p j =>
    ((R⁻¹ / (2 * Real.pi) * p j : ℝ) : UnitAddCircle)
  have htoTor_tx : ∀ t : TorMom d.toNat, toTor (txD d (R ^ (-2 : ℤ)) t) = t := fun t => by
    funext j
    have hsq : Real.sqrt (R ^ (-2 : ℤ)) = R⁻¹ := by
      rw [zpow_neg, zpow_two, ← sq, Real.sqrt_inv, Real.sqrt_sq hR.le]
    dsimp only [toTor]; rw [← hsq]
    cases d with
    | d2 => exact HubbardPlane.coe_tx hμ t j
    | d3 => exact HubbardTexture.coe_tx hμ t j
  classical
  have htoTor_meas : Measurable toTor := by
    refine measurable_pi_iff.mpr fun j => ?_
    exact (QuotientAddGroup.continuous_mk.measurable).comp
      (measurable_const.mul (EuclideanSpace.proj j).continuous.measurable)
  let F_p : Mom d.toNat → ℝ := fun p =>
    if p ∈ boxSD d (R ^ (-2 : ℤ)) then fermiInd d n₀ s₀ (m * R ^ (-2 : ℤ)) (toTor p) else 0
  let B_p : Mom d.toNat → ℝ := fun p => if ‖p‖ ^ 2 < m then 1 else 0
  have hF_meas : Measurable F_p :=
    Measurable.ite (measurableSet_boxSD d _) ((fermiInd_measurable d n₀ s₀ _).comp htoTor_meas) measurable_const
  have hB_meas : Measurable B_p :=
    Measurable.ite (measurableSet_lt (continuous_norm.pow 2).measurable measurable_const) measurable_const measurable_const
  have hB_le_F : ∀ p : Mom d.toNat, B_p p ≤ F_p p := fun p => by
    dsimp only [B_p, F_p]
    by_cases hp : ‖p‖ ^ 2 < m
    · rw [ite_eq_left hp]
      have hbox : p ∈ boxSD d (R ^ (-2 : ℤ)) := ball_subset_boxSD d hm hR hmR hp
      rw [ite_eq_left hbox]
      -- `txD (toTor p) = p` since `p ∈ boxSD`!
      have htx_to : txD d (R ^ (-2 : ℤ)) (toTor p) = p := by
        have hsq : Real.sqrt (R ^ (-2 : ℤ)) = R⁻¹ := by
          rw [zpow_neg, zpow_two, ← sq, Real.sqrt_inv, Real.sqrt_sq hR.le]
        have hpiR : Real.pi / Real.sqrt (R ^ (-2 : ℤ)) = Real.pi * R := by rw [hsq, div_inv_eq_mul]
        ext j
        have hmem : p j ∈ Set.Ioc (-(Real.pi * R)) (Real.pi * R) := by
          have hmem0 : p j ∈ Set.Ioc (-(Real.pi / Real.sqrt (R ^ (-2 : ℤ)))) (Real.pi / Real.sqrt (R ^ (-2 : ℤ))) := by
            cases d with
            | d2 => exact hbox j
            | d3 => exact hbox j
          rwa [hpiR] at hmem0
        have hr_mem : R⁻¹ / (2 * Real.pi) * p j ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
          constructor
          · have h2 : 0 < 2 * Real.pi * R := by positivity
            have h1 := hmem.1
            rw [show R⁻¹ / (2 * Real.pi) * p j = p j / (2 * Real.pi * R) by field_simp [hR.ne', Real.pi_ne_zero]]
            rw [lt_div_iff₀ h2]; linarith
          · have h2 : 0 < 2 * Real.pi * R := by positivity
            have h1 := hmem.2
            rw [show R⁻¹ / (2 * Real.pi) * p j = p j / (2 * Real.pi * R) by field_simp [hR.ne', Real.pi_ne_zero]]
            rw [div_le_iff₀ h2]; linarith
        have hrep : (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (toTor p j)).1 = R⁻¹ / (2 * Real.pi) * p j := by
          dsimp only [toTor]
          exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hr_mem)
        cases d with
        | d2 =>
          change 2 * Real.pi / Real.sqrt (R ^ (-2 : ℤ)) *
            (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (toTor p j)).1 = p j
          rw [hrep, hsq]; field_simp [hR.ne', Real.pi_ne_zero]
        | d3 =>
          change 2 * Real.pi / Real.sqrt (R ^ (-2 : ℤ)) *
            (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (toTor p j)).1 = p j
          rw [hrep, hsq]; field_simp [hR.ne', Real.pi_ne_zero]
      have hw : multiW d n₀ s₀ (toTor p) < m * R ^ (-2 : ℤ) := by
        calc multiW d n₀ s₀ (toTor p)
            ≤ R ^ (-2 : ℤ) * ‖txD d (R ^ (-2 : ℤ)) (toTor p)‖ ^ 2 := multiW_le_txD_normSq d hn hs hR _
          _ = R ^ (-2 : ℤ) * ‖p‖ ^ 2 := by rw [htx_to]
          _ < R ^ (-2 : ℤ) * m := mul_lt_mul_of_pos_left hp hμ
          _ = m * R ^ (-2 : ℤ) := mul_comm _ _
      unfold fermiInd; rw [ite_eq_left hw]
    · rw [ite_eq_right hp]
      split_ifs
      · exact (fermiInd_bounds d n₀ s₀ _ _).1
      · exact le_rfl
  -- Pushforward integral identity for any measurable `g : Mom d.toNat → E`
  have hpush_R : ∀ (g : Mom d.toNat → ℝ), Measurable g →
      R ^ d.toNat * (∫ t : TorMom d.toNat, g (txD d (R ^ (-2 : ℤ)) t)) =
      ∫ p in boxSD d (R ^ (-2 : ℤ)), g p ∂(HubbardPlane.momMeasure d.toNat) := fun g hg => by
    have h1 : ∫ p, g p ∂(Measure.map (txD d (R ^ (-2 : ℤ))) (volume : Measure (TorMom d.toNat))) =
        ∫ t : TorMom d.toNat, g (txD d (R ^ (-2 : ℤ)) t) :=
      integral_map (measurable_txD d _).aemeasurable hg.aestronglyMeasurable
    rw [← h1, map_txD d hR, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]
  have hpush_C : ∀ (g : Mom d.toNat → ℂ), Measurable g →
      (R ^ d.toNat : ℂ) * (∫ t : TorMom d.toNat, g (txD d (R ^ (-2 : ℤ)) t)) =
      ∫ p in boxSD d (R ^ (-2 : ℤ)), g p ∂(HubbardPlane.momMeasure d.toNat) := fun g hg => by
    have h1 : ∫ p, g p ∂(Measure.map (txD d (R ^ (-2 : ℤ))) (volume : Measure (TorMom d.toNat))) =
        ∫ t : TorMom d.toNat, g (txD d (R ^ (-2 : ℤ)) t) :=
      integral_map (measurable_txD d _).aemeasurable hg.aestronglyMeasurable
    rw [← h1, map_txD d hR, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), Complex.ofReal_one, one_mul]
  have hbox_fin : HubbardPlane.momMeasure d.toNat (boxSD d (R ^ (-2 : ℤ))) < ⊤ := by
    have hsub : boxSD d (R ^ (-2 : ℤ)) ⊆ Metric.closedBall (0 : Mom d.toNat) (Real.sqrt d.toNat * (Real.pi * R)) := by
      intro p hp
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : Real.sqrt (R ^ (-2 : ℤ)) = R⁻¹ := by
        rw [zpow_neg, zpow_two, ← sq, Real.sqrt_inv, Real.sqrt_sq hR.le]
      have hpiR : Real.pi / Real.sqrt (R ^ (-2 : ℤ)) = Real.pi * R := by rw [hsq, div_inv_eq_mul]
      have hcoord : ∀ j : Fin d.toNat, (p j) ^ 2 ≤ (Real.pi * R) ^ 2 := fun j => by
        have hm' : -(Real.pi * R) < p j ∧ p j ≤ Real.pi * R := by
          have hmem : p j ∈ Set.Ioc (-(Real.pi / Real.sqrt (R ^ (-2 : ℤ)))) (Real.pi / Real.sqrt (R ^ (-2 : ℤ))) := by
            cases d with
            | d2 => exact hp j
            | d3 => exact hp j
          rwa [hpiR] at hmem
        nlinarith [Real.pi_pos]
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ j : Fin d.toNat, ‖p j‖ ^ 2 = ∑ j : Fin d.toNat, (p j) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ _j : Fin d.toNat, (Real.pi * R) ^ 2 := Finset.sum_le_sum fun j _ => hcoord j
        _ = (d.toNat : ℝ) * (Real.pi * R) ^ 2 := by simp
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [HubbardPlane.momMeasure, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
  have hF_int : Integrable F_p (HubbardPlane.momMeasure d.toNat) := by
    have h1 : F_p = (boxSD d (R ^ (-2 : ℤ))).indicator (fun p => fermiInd d n₀ s₀ (m * R ^ (-2 : ℤ)) (toTor p)) := by
      funext p; dsimp only [F_p]
      by_cases h : p ∈ boxSD d (R ^ (-2 : ℤ))
      · rw [ite_eq_left h, Set.indicator_of_mem h]
      · rw [ite_eq_right h, Set.indicator_of_notMem h]
    rw [h1, integrable_indicator_iff (measurableSet_boxSD d _)]
    refine (integrableOn_const hbox_fin.ne (C := (1 : ℝ))).mono'
      (((fermiInd_measurable d n₀ s₀ _).comp htoTor_meas).aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (fermiInd_bounds d n₀ s₀ _ _).1]
    exact (fermiInd_bounds d n₀ s₀ _ _).2
  have hB_int : Integrable B_p (HubbardPlane.momMeasure d.toNat) := by
    refine hF_int.mono' hB_meas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have hB0 : 0 ≤ B_p p := by dsimp only [B_p]; split_ifs <;> norm_num
    rw [Real.norm_of_nonneg hB0]
    exact hB_le_F p
  have hF_eq_rho : ∫ p : Mom d.toNat, F_p p ∂(HubbardPlane.momMeasure d.toNat) =
      R ^ d.toNat * fermiRho d n₀ s₀ (m * R ^ (-2 : ℤ)) := by
    have h1 : F_p = (boxSD d (R ^ (-2 : ℤ))).indicator (fun p => fermiInd d n₀ s₀ (m * R ^ (-2 : ℤ)) (toTor p)) := by
      funext p; dsimp only [F_p]
      by_cases h : p ∈ boxSD d (R ^ (-2 : ℤ))
      · rw [ite_eq_left h, Set.indicator_of_mem h]
      · rw [ite_eq_right h, Set.indicator_of_notMem h]
    rw [h1, integral_indicator (measurableSet_boxSD d _),
      ← hpush_R (fun p => fermiInd d n₀ s₀ (m * R ^ (-2 : ℤ)) (toTor p)) ((fermiInd_measurable d n₀ s₀ _).comp htoTor_meas)]
    unfold fermiRho; congr 1
    exact integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [htoTor_tx])
  have hdiff_eq : ∫ p : Mom d.toNat, (F_p p - B_p p) ∂(HubbardPlane.momMeasure d.toNat) =
      R ^ d.toNat * fermiRho d n₀ s₀ (m * R ^ (-2 : ℤ)) - fermiDensity d m := by
    rw [integral_sub hF_int hB_int, hF_eq_rho, momMeasure_ball_eq_fermiDensity d hm]
  constructor
  · rw [← hdiff_eq]
    exact integral_nonneg fun p => sub_nonneg.mpr (hB_le_F p)
  · intro z
    let e_z : Mom d.toNat → ℂ := fun p =>
      Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * ((z j : ℝ) / R) : ℝ) : ℂ))
    have he_meas : Measurable e_z :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_finsetSum _ fun j _ => (EuclideanSpace.proj j).continuous.mul continuous_const)))).measurable
    have he_norm : ∀ p, ‖e_z p‖ = 1 := fun p => by
      dsimp only [e_z]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hLHS : (R ^ d.toNat : ℂ) * (∫ t : TorMom d.toNat,
          (UnitAddTorus.mFourier z t : ℂ) * ((fermiInd d n₀ s₀ (m * R ^ (-2 : ℤ)) t : ℝ) : ℂ)) =
        ∫ p : Mom d.toNat, e_z p * (F_p p : ℂ) ∂(HubbardPlane.momMeasure d.toNat) := by
      have h1 : ∀ p, e_z p * (F_p p : ℂ) =
          (boxSD d (R ^ (-2 : ℤ))).indicator (fun q => e_z q * (fermiInd d n₀ s₀ (m * R ^ (-2 : ℤ)) (toTor q) : ℂ)) p := by
        intro p; dsimp only [F_p]
        by_cases h : p ∈ boxSD d (R ^ (-2 : ℤ))
        · rw [ite_eq_left h, Set.indicator_of_mem h]
        · rw [ite_eq_right h, Complex.ofReal_zero, mul_zero, Set.indicator_of_notMem h]
      simp_rw [h1]
      rw [integral_indicator (measurableSet_boxSD d _),
        ← hpush_C (fun q => e_z q * (fermiInd d n₀ s₀ (m * R ^ (-2 : ℤ)) (toTor q) : ℂ))
          (he_meas.mul (Complex.continuous_ofReal.measurable.comp ((fermiInd_measurable d n₀ s₀ _).comp htoTor_meas)))]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [htoTor_tx, mFourier_eq_exp_txD d hR z t]
    have hRHS : fermiKernel d m (fun j => (z j : ℝ) / R) =
        ∫ p : Mom d.toNat, e_z p * (B_p p : ℂ) ∂(HubbardPlane.momMeasure d.toNat) := by
      unfold fermiKernel
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only [e_z, B_p]; by_cases h : ‖p‖ ^ 2 < m <;> simp [h]
    have hF_nn : ∀ p, 0 ≤ F_p p := fun p => by
      dsimp only [F_p]; split_ifs
      · exact (fermiInd_bounds d n₀ s₀ _ _).1
      · exact le_rfl
    have hB_nn : ∀ p, 0 ≤ B_p p := fun p => by dsimp only [B_p]; split_ifs <;> norm_num
    have hintL : Integrable (fun p => e_z p * (F_p p : ℂ)) (HubbardPlane.momMeasure d.toNat) := by
      refine hF_int.mono' (he_meas.mul (Complex.continuous_ofReal.measurable.comp hF_meas)).aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      rw [norm_mul, he_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (hF_nn p)]
    have hintR : Integrable (fun p => e_z p * (B_p p : ℂ)) (HubbardPlane.momMeasure d.toNat) := by
      refine hB_int.mono' (he_meas.mul (Complex.continuous_ofReal.measurable.comp hB_meas)).aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      rw [norm_mul, he_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (hB_nn p)]
    rw [hLHS, hRHS, ← integral_sub hintL hintR]
    calc ‖∫ p, (e_z p * (F_p p : ℂ) - e_z p * (B_p p : ℂ)) ∂(HubbardPlane.momMeasure d.toNat)‖
        ≤ ∫ p, ‖e_z p * (F_p p : ℂ) - e_z p * (B_p p : ℂ)‖ ∂(HubbardPlane.momMeasure d.toNat) :=
          norm_integral_le_integral_norm _
      _ = ∫ p, (F_p p - B_p p) ∂(HubbardPlane.momMeasure d.toNat) := by
          refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          dsimp only
          rw [← mul_sub, norm_mul, he_norm, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr (hB_le_F p))]
      _ = R ^ d.toNat * fermiRho d n₀ s₀ (m * R ^ (-2 : ℤ)) - fermiDensity d m := hdiff_eq

/-- **Piecewise-constant subcube projection `P_K` (`K ≤ M^d`) tail bound for `fermiMat`:**
Using `M^d` equal subboxes of `W_ℓ(0)`, `Tr((1 - P_K) F) ≤ (|W|/R^d) * (½ m d (ℓ/M + 2/R)^2 ϱ(m) + 2(R^d ρ_F - ϱ(m)))`. -/
private lemma fermiMat_subcube_proj (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R) (hℓ : 0 < ℓ)
    {n₀ s₀ : ℕ} (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) {m : ℝ} (hm : 0 < m) (hmR : m < (Real.pi * R) ^ 2)
    (M : ℕ) (hM : 1 ≤ M) :
    ∃ (K : ℕ) (u : Fin K → (↥(windowBox d L R ℓ 0) → ℂ)),
      K ≤ M ^ d.toNat ∧
      (∀ r s : Fin K, star (u r) ⬝ᵥ u s = if r = s then 1 else 0) ∧
      ((1 - ∑ r : Fin K, Matrix.vecMulVec (u r) (star (u r))) *
          fermiMat d L R ℓ n₀ s₀ (m * R ^ (-2 : ℤ))).trace.re ≤
        ((windowBox d L R ℓ 0).card : ℝ) / R ^ d.toNat *
          ((1 / 2 : ℝ) * m * d.toReal * (ℓ / (M : ℝ) + 2 / R) ^ 2 * fermiDensity d m +
            2 * (R ^ d.toNat * fermiRho d n₀ s₀ (m * R ^ (-2 : ℤ)) - fermiDensity d m)) := by
  let W := windowBox d L R ℓ 0
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let step : ℝ := ℓ * R / (M : ℝ)
  have hstep_pos : 0 < step := by dsimp only [step]; positivity
  -- Map each site `x : ↥W` to its subcube bucket `bucket x : Fin d.toNat → Fin M`
  let bucketCoord (x : ↥W) (j : Fin d.toNat) : Fin M :=
    ⟨min (M - 1) ⌊((torusCoord (x.1 j) : ℝ) + ℓ * R / 2) / step⌋₊, by omega⟩
  let bucket (x : ↥W) : Fin d.toNat → Fin M := fun j => bucketCoord x j
  have hbucket_diam : ∀ (x y : ↥W), bucket x = bucket y → ∀ j : Fin d.toNat,
      |(torusCoord (x.1 j) : ℝ) - (torusCoord (y.1 j) : ℝ)| ≤ step := by
    intro x y hxy j
    have hxj : |(torusCoord (x.1 j) : ℝ)| ≤ ℓ * R / 2 := by
      have h := (Finset.mem_filter.mp x.2).2 j; simpa using h
    have hyj : |(torusCoord (y.1 j) : ℝ)| ≤ ℓ * R / 2 := by
      have h := (Finset.mem_filter.mp y.2).2 j; simpa using h
    have hx0 : 0 ≤ (torusCoord (x.1 j) : ℝ) + ℓ * R / 2 := by linarith [(abs_le.mp hxj).1]
    have hxM : ((torusCoord (x.1 j) : ℝ) + ℓ * R / 2) / step ≤ (M : ℝ) := by
      rw [div_le_iff₀ hstep_pos]; dsimp only [step]; field_simp [hMpos.ne']; linarith [(abs_le.mp hxj).2]
    have hy0 : 0 ≤ (torusCoord (y.1 j) : ℝ) + ℓ * R / 2 := by linarith [(abs_le.mp hyj).1]
    have hyM : ((torusCoord (y.1 j) : ℝ) + ℓ * R / 2) / step ≤ (M : ℝ) := by
      rw [div_le_iff₀ hstep_pos]; dsimp only [step]; field_simp [hMpos.ne']; linarith [(abs_le.mp hyj).2]
    set ax := ((torusCoord (x.1 j) : ℝ) + ℓ * R / 2) / step
    set ay := ((torusCoord (y.1 j) : ℝ) + ℓ * R / 2) / step
    have hEq : min (M - 1) ⌊ax⌋₊ = min (M - 1) ⌊ay⌋₊ := congrArg Fin.val (congrFun hxy j)
    have hbound : ∀ (a : ℝ), 0 ≤ a → a ≤ (M : ℝ) →
        ((min (M - 1) ⌊a⌋₊ : ℕ) : ℝ) ≤ a ∧ a ≤ ((min (M - 1) ⌊a⌋₊ : ℕ) : ℝ) + 1 := fun a ha0 haM => by
      by_cases hlt : ⌊a⌋₊ < M - 1
      · rw [min_eq_right hlt.le]
        exact ⟨Nat.floor_le ha0, (Nat.lt_floor_add_one a).le⟩
      · rw [min_eq_left (not_lt.mp hlt)]
        have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM, Nat.cast_one]
        rw [hM1]
        have hfl : (M : ℝ) - 1 ≤ (⌊a⌋₊ : ℝ) := by
          have : M - 1 ≤ ⌊a⌋₊ := not_lt.mp hlt
          have hcast : ((M - 1 : ℕ) : ℝ) ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast this
          linarith
        exact ⟨hfl.trans (Nat.floor_le ha0), by linarith⟩
    have hbx := hbound ax (div_nonneg hx0 hstep_pos.le) hxM
    have hby := hbound ay (div_nonneg hy0 hstep_pos.le) hyM
    rw [hEq] at hbx
    have hab : |ax - ay| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiff : (torusCoord (x.1 j) : ℝ) - (torusCoord (y.1 j) : ℝ) = (ax - ay) * step := by
      dsimp only [ax, ay]; field_simp [hstep_pos.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos hstep_pos]
    exact (mul_le_mul_of_nonneg_right hab hstep_pos.le).trans (by rw [one_mul])
  -- Nonempty buckets `B_r`
  let used : Finset (Fin d.toNat → Fin M) := Finset.univ.image bucket
  let K : ℕ := used.card
  let eUsed : Fin K ≃ ↥used := used.equivFin.symm
  let cell (r : Fin K) : Finset ↥W := Finset.univ.filter fun x => bucket x = (eUsed r).1
  have hcell_ne : ∀ r : Fin K, (cell r).Nonempty := fun r => by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (eUsed r).2
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  have hcell_pos : ∀ r : Fin K, (0 : ℝ) < ((cell r).card : ℝ) := fun r =>
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hcell_ne r))
  let u : Fin K → (↥W → ℂ) := fun r x =>
    if x ∈ cell r then (((Real.sqrt ((cell r).card : ℝ))⁻¹ : ℝ) : ℂ) else 0
  have hK_le : K ≤ M ^ d.toNat := by
    calc K = used.card := rfl
      _ ≤ (Finset.univ : Finset (Fin d.toNat → Fin M)).card := Finset.card_le_univ _
      _ = M ^ d.toNat := by simp
  have hu_on : ∀ r s : Fin K, star (u r) ⬝ᵥ u s = if r = s then 1 else 0 := fun r s => by
    by_cases hrs : r = s
    · subst hrs
      rw [ite_eq_left rfl, dotProduct]
      have hterm : ∀ x : ↥W, star (u r x) * u r x =
          if x ∈ cell r then ((((cell r).card : ℝ)⁻¹ : ℝ) : ℂ) else 0 := fun x => by
        dsimp only [u]
        by_cases hx : x ∈ cell r
        · rw [ite_eq_left hx, ite_eq_left hx, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        · simp [hx]
      simp_rw [Pi.star_apply, hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ (hcell_pos r).ne', Complex.ofReal_one]
    · rw [ite_eq_right hrs, dotProduct]
      refine Finset.sum_eq_zero fun x _ => ?_
      dsimp only [u]
      by_cases hx : x ∈ cell r
      · have hxs : x ∉ cell s := fun hxs => hrs (eUsed.injective (Subtype.ext
          ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hxs).2)))
        simp [hx, hxs]
      · simp [hx]
  -- Pointwise entry bound `(F(x, x) - F(x, y)).re` for `x, y` in the same cell
  let F := fermiMat d L R ℓ n₀ s₀ (m * R ^ (-2 : ℤ))
  have hent_bound : ∀ (x y : ↥W), bucket x = bucket y →
      (F x x - F x y).re ≤
        (1 / R ^ d.toNat) * ((1 / 2 : ℝ) * m * d.toReal * (ℓ / (M : ℝ) + 2 / R) ^ 2 * fermiDensity d m +
          2 * (R ^ d.toNat * fermiRho d n₀ s₀ (m * R ^ (-2 : ℤ)) - fermiDensity d m)) := by
    intro x y hxy
    let z : Fin d.toNat → ℤ := fun j => torusCoord (x.1 j) - torusCoord (y.1 j)
    have hF_diff : (F x x - F x y).re =
        (1 / R ^ d.toNat) *
          (((R ^ d.toNat : ℂ) * F x x - (fermiDensity d m : ℂ)) -
            ((R ^ d.toNat : ℂ) * F x y - fermiKernel d m (fun j => (z j : ℝ) / R)) +
            ((fermiDensity d m : ℂ) - fermiKernel d m (fun j => (z j : ℝ) / R))).re := by
      rw [Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.sub_re]
      have h1 : ((R ^ d.toNat : ℂ) * F x x).re = R ^ d.toNat * (F x x).re := by
        rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
      have h2 : ((R ^ d.toNat : ℂ) * F x y).re = R ^ d.toNat * (F x y).re := by
        rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
      simp only [Complex.sub_re, h1, h2]
      field_simp [pow_ne_zero _ hR.ne']; ring
    rw [hF_diff, Complex.add_re, Complex.sub_re]
    -- First bound `((R^d F x x - ϱ) - (R^d F x y - F_∞(z/R))).re ≤ 2 (R^d ρ_F - ϱ)`
    have happrox := fermiMat_uniform_approx d hn hs hm hR hmR
    have hxx_eq : ((R ^ d.toNat : ℂ) * F x x - (fermiDensity d m : ℂ)).re =
        R ^ d.toNat * fermiRho d n₀ s₀ (m * R ^ (-2 : ℤ)) - fermiDensity d m := by
      have hdiag : F x x = (fermiRho d n₀ s₀ (m * R ^ (-2 : ℤ)) : ℂ) := fermiMat_diag_eq d L R ℓ n₀ s₀ _ x
      rw [hdiag, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
    have hxy_le : |((R ^ d.toNat : ℂ) * F x y - fermiKernel d m (fun j => (z j : ℝ) / R)).re| ≤
        R ^ d.toNat * fermiRho d n₀ s₀ (m * R ^ (-2 : ℤ)) - fermiDensity d m :=
      (Complex.abs_re_le_norm _).trans (happrox.2 z)
    -- Next bound `(ϱ(m) - fermiKernel d m (z/R)).re ≤ (1/2) m d (ℓ/M)^2 ϱ(m)`!
    have hker_le : ((fermiDensity d m : ℂ) - fermiKernel d m (fun j => (z j : ℝ) / R)).re ≤
        (1 / 2 : ℝ) * m * d.toReal * (ℓ / (M : ℝ) + 2 / R) ^ 2 * fermiDensity d m := by
      have hsub_int : ((fermiDensity d m : ℂ) - fermiKernel d m (fun j => (z j : ℝ) / R)).re =
          ∫ p : Mom d.toNat,
            (if ‖p‖ ^ 2 < m then (1 - Real.cos (∑ j : Fin d.toNat, p j * ((z j : ℝ) / R))) else 0)
            ∂(HubbardPlane.momMeasure d.toNat) := by
        rw [Complex.sub_re, Complex.ofReal_re, ← momMeasure_ball_eq_fermiDensity d hm]
        have hre_ker : (fermiKernel d m (fun j => (z j : ℝ) / R)).re =
            ∫ p : Mom d.toNat,
              (if ‖p‖ ^ 2 < m then Real.cos (∑ j : Fin d.toNat, p j * ((z j : ℝ) / R)) else 0)
              ∂(HubbardPlane.momMeasure d.toNat) := by
          unfold fermiKernel
          have hint_ker : Integrable (fun p : Mom d.toNat =>
              if ‖p‖ ^ 2 < m then Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * ((z j : ℝ) / R) : ℝ) : ℂ)) else 0)
              (HubbardPlane.momMeasure d.toNat) := by
            have hball_int : Integrable (fun p : Mom d.toNat => if ‖p‖ ^ 2 < m then (1 : ℝ) else 0)
                (HubbardPlane.momMeasure d.toNat) := by
              have hset : {p : Mom d.toNat | ‖p‖ ^ 2 < m} = Metric.ball (0 : Mom d.toNat) (Real.sqrt m) := by
                ext p; simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
                exact ⟨fun h => (Real.lt_sqrt (norm_nonneg p)).mpr h, fun h => by
                  calc ‖p‖ ^ 2 < (Real.sqrt m) ^ 2 := pow_lt_pow_left₀ h (norm_nonneg p) two_ne_zero
                    _ = m := Real.sq_sqrt hm.le⟩
              have hite : (fun p : Mom d.toNat => if ‖p‖ ^ 2 < m then (1 : ℝ) else 0) =
                  (Metric.ball (0 : Mom d.toNat) (Real.sqrt m)).indicator (fun _ => (1 : ℝ)) := by
                funext p; rw [← hset]; by_cases h : ‖p‖ ^ 2 < m <;> simp [h]
              rw [hite, integrable_indicator_iff measurableSet_ball]
              refine integrableOn_const ?_
              rw [HubbardPlane.momMeasure, Measure.smul_apply, smul_eq_mul]
              exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top).ne
            refine hball_int.mono' ?_ (Eventually.of_forall fun p => ?_)
            · exact (Measurable.ite (measurableSet_lt (continuous_norm.pow 2).measurable measurable_const)
                (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_finsetSum _ fun j _ => (EuclideanSpace.proj j).continuous.mul continuous_const)))).measurable
                measurable_const).aestronglyMeasurable
            · by_cases h : ‖p‖ ^ 2 < m
              · rw [ite_eq_left h, ite_eq_left h, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
              · simp [h]
          rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_ker]
          refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          change (if ‖p‖ ^ 2 < m then Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * ((z j : ℝ) / R) : ℝ) : ℂ)) else 0).re =
            if ‖p‖ ^ 2 < m then Real.cos (∑ j : Fin d.toNat, p j * ((z j : ℝ) / R)) else 0
          by_cases h : ‖p‖ ^ 2 < m
          · rw [ite_eq_left h, ite_eq_left h, mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re,
              Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
              Complex.I_re, Complex.I_im]
            ring
          · simp [h]
        rw [hre_ker, ← integral_sub]
        · refine integral_congr_ae (Eventually.of_forall fun p => by by_cases h : ‖p‖ ^ 2 < m <;> simp [h])
        · have hset : {p : Mom d.toNat | ‖p‖ ^ 2 < m} = Metric.ball (0 : Mom d.toNat) (Real.sqrt m) := by
            ext p; simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
            exact ⟨fun h => (Real.lt_sqrt (norm_nonneg p)).mpr h, fun h => by
              calc ‖p‖ ^ 2 < (Real.sqrt m) ^ 2 := pow_lt_pow_left₀ h (norm_nonneg p) two_ne_zero
                _ = m := Real.sq_sqrt hm.le⟩
          have hite : (fun p : Mom d.toNat => if ‖p‖ ^ 2 < m then (1 : ℝ) else 0) =
              (Metric.ball (0 : Mom d.toNat) (Real.sqrt m)).indicator (fun _ => (1 : ℝ)) := by
            funext p; rw [← hset]; by_cases h : ‖p‖ ^ 2 < m <;> simp [h]
          rw [hite, integrable_indicator_iff measurableSet_ball]
          refine integrableOn_const ?_
          rw [HubbardPlane.momMeasure, Measure.smul_apply, smul_eq_mul]
          exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top).ne
        · have hball_int : Integrable (fun p : Mom d.toNat => if ‖p‖ ^ 2 < m then (1 : ℝ) else 0)
              (HubbardPlane.momMeasure d.toNat) := by
            have hset : {p : Mom d.toNat | ‖p‖ ^ 2 < m} = Metric.ball (0 : Mom d.toNat) (Real.sqrt m) := by
              ext p; simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
              exact ⟨fun h => (Real.lt_sqrt (norm_nonneg p)).mpr h, fun h => by
                calc ‖p‖ ^ 2 < (Real.sqrt m) ^ 2 := pow_lt_pow_left₀ h (norm_nonneg p) two_ne_zero
                  _ = m := Real.sq_sqrt hm.le⟩
            have hite : (fun p : Mom d.toNat => if ‖p‖ ^ 2 < m then (1 : ℝ) else 0) =
                (Metric.ball (0 : Mom d.toNat) (Real.sqrt m)).indicator (fun _ => (1 : ℝ)) := by
              funext p; rw [← hset]; by_cases h : ‖p‖ ^ 2 < m <;> simp [h]
            rw [hite, integrable_indicator_iff measurableSet_ball]
            refine integrableOn_const ?_
            rw [HubbardPlane.momMeasure, Measure.smul_apply, smul_eq_mul]
            exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top).ne
          refine hball_int.mono' ?_ (Eventually.of_forall fun p => ?_)
          · exact (Measurable.ite (measurableSet_lt (continuous_norm.pow 2).measurable measurable_const)
              (Real.continuous_cos.comp (continuous_finsetSum _ fun j _ =>
                (EuclideanSpace.proj j).continuous.mul continuous_const)).measurable measurable_const).aestronglyMeasurable
          · by_cases h : ‖p‖ ^ 2 < m
            · rw [ite_eq_left h, ite_eq_left h, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
            · simp [h]
      rw [hsub_int, ← momMeasure_ball_eq_fermiDensity d hm, ← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun p => by
        change (0 : ℝ) ≤ if ‖p‖ ^ 2 < m then 1 - Real.cos (∑ j : Fin d.toNat, p j * ((z j : ℝ) / R)) else 0
        by_cases h : ‖p‖ ^ 2 < m
        · rw [ite_eq_left h]; linarith [Real.cos_le_one (∑ j : Fin d.toNat, p j * ((z j : ℝ) / R))]
        · simp [h]) ?_ (Eventually.of_forall fun p => ?_)
      · refine Integrable.const_mul ?_ _
        have hset : {p : Mom d.toNat | ‖p‖ ^ 2 < m} = Metric.ball (0 : Mom d.toNat) (Real.sqrt m) := by
          ext p; simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
          exact ⟨fun h => (Real.lt_sqrt (norm_nonneg p)).mpr h, fun h => by
            calc ‖p‖ ^ 2 < (Real.sqrt m) ^ 2 := pow_lt_pow_left₀ h (norm_nonneg p) two_ne_zero
              _ = m := Real.sq_sqrt hm.le⟩
        have hite : (fun p : Mom d.toNat => if ‖p‖ ^ 2 < m then (1 : ℝ) else 0) =
            (Metric.ball (0 : Mom d.toNat) (Real.sqrt m)).indicator (fun _ => (1 : ℝ)) := by
          funext p; rw [← hset]; by_cases h : ‖p‖ ^ 2 < m <;> simp [h]
        rw [hite, integrable_indicator_iff measurableSet_ball]
        refine integrableOn_const ?_
        rw [HubbardPlane.momMeasure, Measure.smul_apply, smul_eq_mul]
        exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top).ne
      · dsimp only
        by_cases hp : ‖p‖ ^ 2 < m
        · rw [ite_eq_left hp, ite_eq_left hp, mul_one]
          have hcos := Real.one_sub_sq_div_two_le_cos (x := ∑ j : Fin d.toNat, p j * ((z j : ℝ) / R))
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin d.toNat => p j)
            (fun j : Fin d.toNat => (z j : ℝ) / R)
          have hp_sq : ∑ j : Fin d.toNat, (p j) ^ 2 ≤ m := by
            rw [← EuclideanSpace.real_norm_sq_eq]; exact hp.le
          have hz_sq : ∑ j : Fin d.toNat, ((z j : ℝ) / R) ^ 2 ≤ d.toReal * (ℓ / (M : ℝ) + 2 / R) ^ 2 := by
            have hterm : ∀ j : Fin d.toNat, ((z j : ℝ) / R) ^ 2 ≤ (ℓ / (M : ℝ) + 2 / R) ^ 2 := fun j => by
              have h1 : |(z j : ℝ) / R| ≤ ℓ / (M : ℝ) := by
                rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
                have h2 := hbucket_diam x y hxy j
                dsimp only [z, step] at h2 ⊢
                push_cast; linarith [show ℓ / (M : ℝ) * R = ℓ * R / (M : ℝ) by ring]
              have h2 : |(z j : ℝ) / R| ≤ ℓ / (M : ℝ) + 2 / R := h1.trans (by linarith [show (0 : ℝ) ≤ 2 / R by positivity])
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) h2 2
            calc ∑ j : Fin d.toNat, ((z j : ℝ) / R) ^ 2
                ≤ ∑ _j : Fin d.toNat, (ℓ / (M : ℝ) + 2 / R) ^ 2 := Finset.sum_le_sum fun j _ => hterm j
              _ = d.toReal * (ℓ / (M : ℝ) + 2 / R) ^ 2 := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  cases d <;> norm_num [Dim.toNat, Dim.toReal]
          have hprod : (∑ j : Fin d.toNat, p j * ((z j : ℝ) / R)) ^ 2 ≤
              m * (d.toReal * (ℓ / (M : ℝ) + 2 / R) ^ 2) :=
            hcs.trans (mul_le_mul hp_sq hz_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm.le)
          linarith
        · simp [hp]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [hxx_eq, (abs_le.mp hxy_le).1, hker_le]
  -- Compute `Tr((1 - P_K) F) = ∑_r |cell r|⁻¹ ∑_{x, y ∈ cell r} (F x x - F x y).re`
  refine ⟨K, u, hK_le, hu_on, ?_⟩
  have htr_eq : ((1 - ∑ r : Fin K, Matrix.vecMulVec (u r) (star (u r))) * F).trace.re =
      ∑ r : Fin K, ((cell r).card : ℝ)⁻¹ * ∑ x ∈ cell r, ∑ y ∈ cell r, (F x x - F x y).re := by
    have htr1 : (F).trace.re = ∑ r : Fin K, ∑ x ∈ cell r, (F x x).re := by
      rw [Matrix.trace, Complex.re_sum]
      simp only [Matrix.diag_apply]
      have hpart : ∀ x : ↥W, (F x x).re = ∑ r : Fin K, if x ∈ cell r then (F x x).re else 0 := fun x => by
        let r₀ : Fin K := eUsed.symm ⟨bucket x, Finset.mem_image_of_mem bucket (Finset.mem_univ x)⟩
        rw [Finset.sum_eq_single r₀]
        · have hx0 : x ∈ cell r₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [r₀]⟩
          rw [ite_eq_left hx0]
        · intro r _ hrr₀
          have hxr : x ∉ cell r := fun hxr => hrr₀ (by
            apply eUsed.injective
            have h1 : (eUsed r).1 = bucket x := (Finset.mem_filter.mp hxr).2.symm
            exact Subtype.ext (by simpa [r₀] using h1))
          rw [ite_eq_right hxr]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      conv_lhs => rw [Finset.sum_congr rfl fun x _ => hpart x]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
    have htr2 : ((∑ r : Fin K, Matrix.vecMulVec (u r) (star (u r))) * F).trace.re =
        ∑ r : Fin K, ((cell r).card : ℝ)⁻¹ * ∑ x ∈ cell r, ∑ y ∈ cell r, (F x y).re := by
      rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.trace, Complex.re_sum]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.re_sum]
      have hinner : ∀ x : ↥W, ∑ y : ↥W, (u r x * star (u r y) * F y x).re =
          if x ∈ cell r then ((cell r).card : ℝ)⁻¹ * ∑ y ∈ cell r, (F y x).re else 0 := fun x => by
        by_cases hx : x ∈ cell r
        · rw [ite_eq_left hx, Finset.mul_sum]
          have hterm : ∀ y : ↥W, (u r x * star (u r y) * F y x).re =
              if y ∈ cell r then ((cell r).card : ℝ)⁻¹ * (F y x).re else 0 := fun y => by
            dsimp only [u]; rw [ite_eq_left hx]
            by_cases hy : y ∈ cell r
            · rw [ite_eq_left hy, ite_eq_left hy, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
                ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.re_ofReal_mul]
            · simp [hy]
          simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
        · rw [ite_eq_right hx]
          exact Finset.sum_eq_zero fun y _ => by simp [u, hx]
      simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, htr1, htr2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hdiag : ∑ x ∈ cell r, (F x x).re =
        ((cell r).card : ℝ)⁻¹ * ∑ x ∈ cell r, ∑ _y ∈ cell r, (F x x).re := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [← mul_assoc, inv_mul_cancel₀ (hcell_pos r).ne', one_mul]
    rw [hdiag, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => (Complex.sub_re _ _).symm
  rw [htr_eq]
  set B := (1 / R ^ d.toNat) * ((1 / 2 : ℝ) * m * d.toReal * (ℓ / (M : ℝ) + 2 / R) ^ 2 * fermiDensity d m +
    2 * (R ^ d.toNat * fermiRho d n₀ s₀ (m * R ^ (-2 : ℤ)) - fermiDensity d m))
  have hsum_cells : ∑ r : Fin K, ((cell r).card : ℝ) = (W.card : ℝ) := by
    have hpart : ∀ x : ↥W, (1 : ℝ) = ∑ r : Fin K, if x ∈ cell r then 1 else 0 := fun x => by
      let r₀ : Fin K := eUsed.symm ⟨bucket x, Finset.mem_image_of_mem bucket (Finset.mem_univ x)⟩
      rw [Finset.sum_eq_single r₀]
      · rw [ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp [r₀]⟩)]
      · intro r _ hrr₀
        have hxr : x ∉ cell r := fun hxr => hrr₀ (by
          apply eUsed.injective
          exact Subtype.ext (by simpa [r₀] using (Finset.mem_filter.mp hxr).2.symm))
        rw [ite_eq_right hxr]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    calc ∑ r : Fin K, ((cell r).card : ℝ)
        = ∑ r : Fin K, ∑ x : ↥W, if x ∈ cell r then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ x : ↥W, ∑ r : Fin K, if x ∈ cell r then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ _x : ↥W, (1 : ℝ) := Finset.sum_congr rfl fun x _ => (hpart x).symm
      _ = (W.card : ℝ) := by simp
  calc ∑ r : Fin K, ((cell r).card : ℝ)⁻¹ * ∑ x ∈ cell r, ∑ y ∈ cell r, (F x x - F x y).re
      ≤ ∑ r : Fin K, ((cell r).card : ℝ)⁻¹ * ∑ _x ∈ cell r, ∑ _y ∈ cell r, B := by
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
            hent_bound x y ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ∑ r : Fin K, ((cell r).card : ℝ) * B := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp [(hcell_pos r).ne']
    _ = (W.card : ℝ) * B := by rw [← Finset.sum_mul, hsum_cells]
    _ = _ := by dsimp only [B, W]; ring

/-- **Hadamard's inequality for complex PSD matrices** (15-line AM-GM proof):
For any `A : Matrix (Fin n) (Fin n) ℂ` with `A.PosSemidef`, `A.det` is real with
`0 ≤ A.det.re ≤ ∏ i, (A i i).re`. -/
private lemma posSemidef_det_bounds {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    0 ≤ A.det.re ∧ A.det.im = 0 ∧ A.det.re ≤ ∏ i : Fin n, (A i i).re := by
  have hdiag_nn : ∀ i : Fin n, 0 ≤ (A i i).re := fun i => by
    have h := hA.re_dotProduct_nonneg (Pi.single i (1 : ℂ))
    have hv : star (Pi.single i (1 : ℂ)) ⬝ᵥ A *ᵥ Pi.single i (1 : ℂ) = A i i := by
      rw [Matrix.mulVec_single, dotProduct, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    simpa only [RCLike.re_to_complex, hv] using h
  have hdiag_im : ∀ i : Fin n, (A i i).im = 0 := fun i => by
    have hh := congrFun (congrFun hA.isHermitian.eq i) i
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hh
    exact Complex.conj_eq_iff_im.mp hh
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    by_cases hzero : ∃ i : Fin n, (A i i).re = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      have hrow0 : ∀ j : Fin n, A i₀ j = 0 := fun j => by
        by_contra hne
        let t : ℂ := -(((A j j).re + 1 : ℝ) : ℂ) * A i₀ j / ((‖A i₀ j‖ ^ 2 : ℝ) : ℂ)
        let v : Fin n → ℂ := t • Pi.single i₀ (1 : ℂ) + Pi.single j (1 : ℂ)
        have hpos := hA.re_dotProduct_nonneg v
        have hAi₀ : A i₀ i₀ = 0 := Complex.ext hi₀ (hdiag_im i₀)
        have hAji : A j i₀ = star (A i₀ j) := by
          have hh := congrFun (congrFun hA.isHermitian.eq j) i₀
          simpa [Matrix.conjTranspose_apply] using hh.symm
        have hval : (star v ⬝ᵥ A *ᵥ v).re = 2 * (star t * A i₀ j).re + (A j j).re := by
          have he : star v ⬝ᵥ A *ᵥ v =
              star t * t * A i₀ i₀ + star t * A i₀ j + t * A j i₀ + A j j := by
            have hmul : A *ᵥ v = fun k => t * A k i₀ + A k j := by
              funext k
              dsimp only [v]
              rw [Matrix.mulVec, dotProduct]
              have hsum_single : ∀ (a : Fin n) (w : Fin n → ℂ),
                  ∑ l : Fin n, w l * (Pi.single a (1 : ℂ) : Fin n → ℂ) l = w a := fun a w => by
                rw [Finset.sum_eq_single a]
                · simp
                · intro l _ hl; simp [Pi.single_eq_of_ne hl]
                · intro h; exact absurd (Finset.mem_univ a) h
              have hexp : ∀ l : Fin n, A k l * (t * (Pi.single i₀ (1 : ℂ) : Fin n → ℂ) l +
                  (Pi.single j (1 : ℂ) : Fin n → ℂ) l) =
                  t * (A k l * (Pi.single i₀ (1 : ℂ) : Fin n → ℂ) l) +
                  A k l * (Pi.single j (1 : ℂ) : Fin n → ℂ) l := fun l => by ring
              simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hexp, Finset.sum_add_distrib,
                ← Finset.mul_sum, hsum_single]
            rw [hmul, dotProduct]
            have hsum_single : ∀ (a : Fin n) (w : Fin n → ℂ),
                ∑ k : Fin n, star ((Pi.single a (1 : ℂ) : Fin n → ℂ) k) * w k = w a := fun a w => by
              rw [Finset.sum_eq_single a]
              · simp
              · intro k _ hk; simp [Pi.single_eq_of_ne hk]
              · intro h; exact absurd (Finset.mem_univ a) h
            have hexp : ∀ k : Fin n, star (v k) * (t * A k i₀ + A k j) =
                star t * (star ((Pi.single i₀ (1 : ℂ) : Fin n → ℂ) k) * (t * A k i₀ + A k j)) +
                star ((Pi.single j (1 : ℂ) : Fin n → ℂ) k) * (t * A k i₀ + A k j) := fun k => by
              dsimp only [v]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul']
              ring
            simp_rw [Pi.star_apply, hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_single]
            ring
          rw [he, hAi₀, mul_zero, zero_add, hAji]
          have hconj : (t * star (A i₀ j)).re = (star t * A i₀ j).re := by
            have := congrArg Complex.re (star_mul' (A i₀ j) (star t))
            simp [mul_comm]
          simp only [Complex.add_re, hconj]; ring
        have hre_t : (star t * A i₀ j).re = -((A j j).re + 1) := by
          have hnz : ((‖A i₀ j‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
          have hst : star t * A i₀ j = -(((A j j).re + 1 : ℝ) : ℂ) := by
            dsimp only [t]
            rw [star_div₀, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
            calc -(((A j j).re + 1 : ℝ) : ℂ) * (starRingEnd ℂ) (A i₀ j) / ((‖A i₀ j‖ ^ 2 : ℝ) : ℂ) * A i₀ j
                = -(((A j j).re + 1 : ℝ) : ℂ) * (((starRingEnd ℂ) (A i₀ j) * A i₀ j) / ((‖A i₀ j‖ ^ 2 : ℝ) : ℂ)) := by ring
              _ = -(((A j j).re + 1 : ℝ) : ℂ) * (((‖A i₀ j‖ ^ 2 : ℝ) : ℂ) / ((‖A i₀ j‖ ^ 2 : ℝ) : ℂ)) := by
                  rw [Complex.conj_mul', Complex.ofReal_pow]
              _ = -(((A j j).re + 1 : ℝ) : ℂ) := by rw [div_self hnz, mul_one]
          rw [hst, Complex.neg_re, Complex.ofReal_re]
        rw [RCLike.re_to_complex, hval, hre_t] at hpos
        linarith [hdiag_nn j]
      have hdet0 : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i₀ hrow0
      rw [hdet0]
      exact ⟨le_rfl, rfl, Finset.prod_nonneg fun i _ => hdiag_nn i⟩
    · push Not at hzero
      have hdiag_pos : ∀ i : Fin n, 0 < (A i i).re := fun i =>
        lt_of_le_of_ne (hdiag_nn i) (Ne.symm (hzero i))
      let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => (((Real.sqrt (A i i).re)⁻¹ : ℝ) : ℂ)
      let B : Matrix (Fin n) (Fin n) ℂ := D * A * D
      have hDh : Dᴴ = D := by
        ext i j; by_cases h : i = j <;> simp [D, Matrix.conjTranspose_apply, h, eq_comm]
      have hB_psd : B.PosSemidef := by
        have h := hA.conjTranspose_mul_mul_same D
        rwa [hDh] at h
      have hB_diag : ∀ i : Fin n, B i i = 1 := fun i => by
        set r : ℝ := (A i i).re
        have hAi : A i i = (r : ℂ) := Complex.ext rfl (hdiag_im i)
        change (D * A * D) i i = 1
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        change (((Real.sqrt r)⁻¹ : ℝ) : ℂ) * A i i * (((Real.sqrt r)⁻¹ : ℝ) : ℂ) = 1
        rw [hAi, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          mul_comm ((Real.sqrt r)⁻¹), mul_assoc, ← mul_inv, Real.mul_self_sqrt (hdiag_nn i),
          mul_inv_cancel₀ (hdiag_pos i).ne', Complex.ofReal_one]
      let lam := hB_psd.isHermitian.eigenvalues
      have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := hB_psd.eigenvalues_nonneg
      let hU := hB_psd.isHermitian.eigenvectorUnitary
      have hB_spec : B = (hU : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) *
          (hU : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        simpa [hU, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
          hB_psd.isHermitian.spectral_theorem
      have hU_mul : (hU : Matrix (Fin n) (Fin n) ℂ)ᴴ * (hU : Matrix (Fin n) (Fin n) ℂ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hU
      have hB_tr : ∑ i : Fin n, lam i = (n : ℝ) := by
        have h1 : B.trace = ∑ i : Fin n, (lam i : ℂ) := by
          rw [hB_spec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul, Matrix.trace_diagonal]
        have h2 : B.trace = (n : ℂ) := by
          rw [Matrix.trace]; simp [Matrix.diag_apply, hB_diag]
        have h3 := congrArg Complex.re (h1.symm.trans h2)
        simpa [Complex.re_sum] using h3
      have hB_det : B.det = ((∏ i : Fin n, lam i : ℝ) : ℂ) := by
        have hdetU : (hU : Matrix (Fin n) (Fin n) ℂ).det * (hU : Matrix (Fin n) (Fin n) ℂ)ᴴ.det = 1 := by
          rw [← Matrix.det_mul, show (hU : Matrix (Fin n) (Fin n) ℂ) * (hU : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 from by
            simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hU, Matrix.det_one]
        rw [hB_spec, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetU, one_mul, Matrix.det_diagonal,
          Complex.ofReal_prod]
      have hprod_le : ∏ i : Fin n, lam i ≤ 1 := by
        have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
          (fun _ : Fin n => (n : ℝ)⁻¹) lam (fun _ _ => inv_nonneg.mpr hn_pos.le)
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
          (fun i _ => hlam_nn i)
        rw [← Finset.mul_sum, hB_tr, inv_mul_cancel₀ hn_pos.ne'] at hamgm
        rw [Real.finsetProd_rpow Finset.univ lam (fun i _ => hlam_nn i) ((n : ℝ)⁻¹)] at hamgm
        have hp_nn : 0 ≤ ∏ i : Fin n, lam i := Finset.prod_nonneg fun i _ => hlam_nn i
        calc ∏ i : Fin n, lam i
            = ((∏ i : Fin n, lam i) ^ (n : ℝ)⁻¹) ^ n := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hp_nn, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
          _ ≤ 1 ^ n := pow_le_pow_left₀ (Real.rpow_nonneg hp_nn _) hamgm n
          _ = 1 := one_pow n
      have hD_det : D.det * D.det = (((∏ i : Fin n, (A i i).re)⁻¹ : ℝ) : ℂ) := by
        simp only [D, Matrix.det_diagonal, ← Finset.prod_mul_distrib, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (hdiag_nn _), ← Finset.prod_inv_distrib, Complex.ofReal_prod, Complex.ofReal_inv]
      have hA_det : A.det = (((∏ i : Fin n, lam i) * ∏ i : Fin n, (A i i).re : ℝ) : ℂ) := by
        have h1 : B.det = (D.det * D.det) * A.det := by
          change (D * A * D).det = (D.det * D.det) * A.det
          rw [Matrix.det_mul, Matrix.det_mul]; ring
        rw [hD_det, hB_det] at h1
        have hP_pos : 0 < ∏ i : Fin n, (A i i).re := Finset.prod_pos fun i _ => hdiag_pos i
        have h2 : ((∏ i : Fin n, (A i i).re : ℝ) : ℂ) * ((∏ i : Fin n, lam i : ℝ) : ℂ) =
            ((∏ i : Fin n, (A i i).re : ℝ) : ℂ) * ((((∏ i : Fin n, (A i i).re)⁻¹ : ℝ) : ℂ) * A.det) :=
          congrArg (fun z : ℂ => ((∏ i : Fin n, (A i i).re : ℝ) : ℂ) * z) h1
        rw [← mul_assoc, ← Complex.ofReal_mul (∏ i : Fin n, (A i i).re) ((∏ i : Fin n, (A i i).re)⁻¹),
          mul_inv_cancel₀ hP_pos.ne', Complex.ofReal_one, one_mul, ← Complex.ofReal_mul, mul_comm] at h2
        exact h2.symm
      rw [hA_det, Complex.ofReal_re, Complex.ofReal_im]
      refine ⟨mul_nonneg (Finset.prod_nonneg fun i _ => hlam_nn i) (Finset.prod_nonneg fun i _ => hdiag_nn i), rfl, ?_⟩
      exact (mul_le_mul_of_nonneg_right hprod_le (Finset.prod_nonneg fun i _ => hdiag_nn i)).trans (by rw [one_mul])

/-- Rescaled point configuration on `Cube d.toNat ℓ` corresponding to a subset `T ⊆ windowBox d L R ℓ 0`. -/
private def qfPoint (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R)
    (y : ↥(windowBox d L R ℓ 0)) : Cube d.toNat ℓ :=
  ⟨fun j => (torusCoord (y.1 j) : ℝ) / R, fun j => by
    have hbd := (Finset.mem_filter.mp y.2).2 j
    simp only [Pi.zero_apply, sub_zero] at hbd
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]
    linarith⟩

private def qfConfig (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R)
    (T : Finset ↥(windowBox d L R ℓ 0)) : PointConfig d.toNat ℓ :=
  let e := T.equivFin.symm
  ⟨T.card, Quotient.mk (symSetoid (Cube d.toNat ℓ) T.card) fun i => qfPoint d L R ℓ hR (e i).1⟩

private lemma finset_sum_measure_univ' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) : (∑ i ∈ s, μ i) Set.univ = ∑ i ∈ s, μ i Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Measure.add_apply, ih]

/-- Point process law of `qfState G` on `PointConfig d.toNat ℓ`. -/
private def qfPointLaw (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R)
    (G : Matrix ↥(windowBox d L R ℓ 0) ↥(windowBox d L R ℓ 0) ℂ)
    (hG0 : G.PosSemidef) (hG1 : (1 - G).PosSemidef) :
    ProbabilityMeasure (PointConfig d.toNat ℓ) :=
  ⟨∑ T : Finset ↥(windowBox d L R ℓ 0),
      ENNReal.ofReal (basisProb (qfState G hG0) T) • Measure.dirac (qfConfig d L R ℓ hR T), by
    constructor
    rw [finset_sum_measure_univ']
    simp_rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun T _ => basisProb_nonneg (qfState_isPositive G hG0 hG1) T,
      sum_basisProb_eq_one (qfState_trace G hG0), ENNReal.ofReal_one]⟩

private lemma integral_finset_sum_dirac {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (p : ι → α) (f : α → E) (hf : StronglyMeasurable f) :
    ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (p i)) =
      ∑ i ∈ s, w i • f (p i) := by
  classical
  have hint_dirac : ∀ y : α, Integrable f (Measure.dirac y) := fun y => by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_dirac' _ hf.enorm]
    exact ENNReal.coe_lt_top
  revert hw
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro hw
    have ha0 : 0 ≤ w a := hw a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (Finset.mem_insert_of_mem hi)
    have hint1 : Integrable f (ENNReal.ofReal (w a) • Measure.dirac (p a)) :=
      (hint_dirac (p a)).smul_measure ENNReal.ofReal_ne_top
    have hint2 : Integrable f (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (p i)) := by
      clear ha ha0 hint1 ih hw hs0
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        rw [Finset.sum_insert hb]
        exact ((hint_dirac (p b)).smul_measure ENNReal.ofReal_ne_top).add_measure iht
    rw [Finset.sum_insert ha, integral_add_measure hint1 hint2, integral_smul_measure,
      ENNReal.toReal_ofReal ha0, integral_dirac' f (p a) hf, ih hs0, Finset.sum_insert ha]

private lemma factorialSum_continuous {d n : ℕ} {ℓ : ℝ}
    (φ : (Fin n → Cube d ℓ) → ℂ) (hφ : Continuous φ) :
    Continuous (factorialSum φ) := by
  rw [continuous_sigma_iff]
  intro k
  have hcont : Continuous (fun x : Fin k → Cube d ℓ => ∑ f : Fin n ↪ Fin k, φ (x ∘ f)) :=
    continuous_finsetSum (Finset.univ : Finset (Fin n ↪ Fin k)) fun f _ =>
      hφ.comp (continuous_pi fun i => continuous_apply (f i))
  exact isQuotientMap_quotient_mk'.continuous_iff.mpr hcont

private lemma qfPointLaw_factorialMoment (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R)
    (G : Matrix ↥(windowBox d L R ℓ 0) ↥(windowBox d L R ℓ 0) ℂ)
    (hG0 : G.PosSemidef) (hG1 : (1 - G).PosSemidef)
    (n : ℕ) (φ : (Fin n → Cube d.toNat ℓ) → ℂ) (hφ : Continuous φ) :
    ∫ ξ, factorialSum φ ξ ∂(qfPointLaw d L R ℓ hR G hG0 hG1 : Measure (PointConfig d.toNat ℓ)) =
      ∑ x : Fin n ↪ ↥(windowBox d L R ℓ 0),
        φ (fun a => qfPoint d L R ℓ hR (x a)) * (Matrix.of fun a b : Fin n => G (x a) (x b)).det := by
  let W := windowBox d L R ℓ 0
  have h1 := integral_finset_sum_dirac Finset.univ (fun T : Finset ↥W => basisProb (qfState G hG0) T)
    (fun T _ => basisProb_nonneg (qfState_isPositive G hG0 hG1) T)
    (fun T => qfConfig d L R ℓ hR T) (factorialSum φ)
    (factorialSum_continuous φ hφ).stronglyMeasurable
  change ∫ ξ, factorialSum φ ξ ∂(∑ T : Finset ↥W, ENNReal.ofReal (basisProb (qfState G hG0) T) •
    Measure.dirac (qfConfig d L R ℓ hR T)) = _
  rw [h1]
  have hfac : ∀ T : Finset ↥W, factorialSum φ (qfConfig d L R ℓ hR T) =
      ∑ x : Fin n ↪ ↥W, if ∀ a : Fin n, x a ∈ T then φ (fun a => qfPoint d L R ℓ hR (x a)) else 0 := fun T => by
    unfold factorialSum qfConfig
    dsimp only
    let e := T.equivFin.symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij
      (fun f _ => ⟨fun a => (e (f a)).1, fun a b h => f.injective (e.injective (Subtype.ext h))⟩)
      (fun f _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => (e (f a)).2⟩)
      (fun f₁ _ f₂ _ h => Function.Embedding.ext fun a =>
        e.injective (Subtype.ext (congrArg (fun g : Fin n ↪ ↥W => g a) h)))
      (fun x hx => by
        have hxT : ∀ a, x a ∈ T := (Finset.mem_filter.mp hx).2
        refine ⟨⟨fun a => e.symm ⟨x a, hxT a⟩, fun a b h => x.injective (congrArg Subtype.val (e.symm.injective h))⟩,
          Finset.mem_univ _, ?_⟩
        ext a; simp [e])
      (fun f _ => rfl)
  simp_rw [hfac, Complex.real_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hterm : ∑ T : Finset ↥W, (basisProb (qfState G hG0) T : ℂ) *
        (if ∀ a : Fin n, x a ∈ T then φ (fun a => qfPoint d L R ℓ hR (x a)) else 0) =
      φ (fun a => qfPoint d L R ℓ hR (x a)) *
        ((∑ T : Finset ↥W, if ∀ a : Fin n, x a ∈ T then basisProb (qfState G hG0) T else 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : ∀ a : Fin n, x a ∈ T <;> simp [hT, mul_comm]
  rw [hterm]
  congr 1
  -- Directly apply `qfState_site_det` + `posSemidef_det_bounds` (real determinant)!
  have hdet := qfState_site_det G hG0 x
  have him : (Matrix.of fun a b : Fin n => G (x a) (x b)).det.im = 0 :=
    (posSemidef_det_bounds _ (hG0.submatrix x)).2.1
  rw [hdet]
  exact Complex.ext rfl him.symm

private lemma fermiKernel_continuous (d : Dim) {m : ℝ} (hm : 0 < m) :
    Continuous (fermiKernel d m) := by
  have hball_int : Integrable (fun p : Mom d.toNat => if ‖p‖ ^ 2 < m then (1 : ℝ) else 0)
      (HubbardPlane.momMeasure d.toNat) := by
    have hset : {p : Mom d.toNat | ‖p‖ ^ 2 < m} = Metric.ball (0 : Mom d.toNat) (Real.sqrt m) := by
      ext p; simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
      exact ⟨fun h => (Real.lt_sqrt (norm_nonneg p)).mpr h, fun h => by
        calc ‖p‖ ^ 2 < (Real.sqrt m) ^ 2 := pow_lt_pow_left₀ h (norm_nonneg p) two_ne_zero
          _ = m := Real.sq_sqrt hm.le⟩
    have hite : (fun p : Mom d.toNat => if ‖p‖ ^ 2 < m then (1 : ℝ) else 0) =
        (Metric.ball (0 : Mom d.toNat) (Real.sqrt m)).indicator (fun _ => (1 : ℝ)) := by
      funext p; rw [← hset]; by_cases h : ‖p‖ ^ 2 < m <;> simp [h]
    rw [hite, integrable_indicator_iff measurableSet_ball]
    refine integrableOn_const ?_
    rw [HubbardPlane.momMeasure, Measure.smul_apply, smul_eq_mul]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top).ne
  refine continuous_of_dominated
    (F := fun (z : Fin d.toNat → ℝ) (p : Mom d.toNat) =>
      if ‖p‖ ^ 2 < m then Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z j : ℝ) : ℂ)) else 0)
    (bound := fun p : Mom d.toNat => if ‖p‖ ^ 2 < m then (1 : ℝ) else 0) ?_ ?_ hball_int ?_
  · intro z
    exact (Measurable.ite (measurableSet_lt (continuous_norm.pow 2).measurable measurable_const)
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_finsetSum _ fun j _ => (EuclideanSpace.proj j).continuous.mul continuous_const)))).measurable
      measurable_const).aestronglyMeasurable
  · intro z; exact Eventually.of_forall fun p => by
      by_cases h : ‖p‖ ^ 2 < m
      · rw [ite_eq_left h, ite_eq_left h, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      · simp [h]
  · exact Eventually.of_forall fun p => by
      by_cases h : ‖p‖ ^ 2 < m
      · simp_rw [ite_eq_left h]
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))))
      · simp_rw [ite_eq_right h]; exact continuous_const

/-- Compactness of `Cube d ℓ`. -/
private lemma cube_compact (d : ℕ) (ℓ : ℝ) : CompactSpace (Cube d ℓ) := by
  have hS : IsCompact {y : Fin d → ℝ | ∀ j : Fin d, |y j| ≤ ℓ / 2} := by
    have heq : {y : Fin d → ℝ | ∀ j : Fin d, |y j| ≤ ℓ / 2} =
        Set.pi Set.univ fun _ : Fin d => Set.Icc (-(ℓ / 2)) (ℓ / 2) := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, abs_le]
    rw [heq]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  exact isCompact_iff_compactSpace.mp hS

private lemma cube_measurableEmbedding (d : ℕ) (ℓ : ℝ) :
    MeasurableEmbedding (Subtype.val : Cube d ℓ → (Fin d → ℝ)) := by
  have hms : MeasurableSet {y : Fin d → ℝ | ∀ j : Fin d, |y j| ≤ ℓ / 2} := by
    have heq : {y : Fin d → ℝ | ∀ j : Fin d, |y j| ≤ ℓ / 2} =
        Set.pi Set.univ fun _ : Fin d => Set.Icc (-(ℓ / 2)) (ℓ / 2) := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, abs_le]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
  exact MeasurableEmbedding.subtype_coe hms

private lemma cubeMeasure_apply (d : ℕ) (ℓ : ℝ) (s : Set (Cube d ℓ)) (hs : MeasurableSet s) :
    cubeMeasure d ℓ s = (volume : Measure (Fin d → ℝ)) ((Subtype.val : Cube d ℓ → (Fin d → ℝ)) '' s) := by
  unfold cubeMeasure
  have hme := cube_measurableEmbedding d ℓ
  exact Measure.comap_apply (Subtype.val : Cube d ℓ → (Fin d → ℝ)) Subtype.val_injective
    (fun t ht => hme.measurableSet_image.mpr ht) volume hs

private lemma cubeMeasure_univ (d : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    cubeMeasure d ℓ Set.univ = ENNReal.ofReal (ℓ ^ d) := by
  rw [cubeMeasure_apply d ℓ Set.univ MeasurableSet.univ]
  have himg : (Subtype.val : Cube d ℓ → (Fin d → ℝ)) '' (Set.univ : Set (Cube d ℓ)) =
      Set.pi Set.univ fun _ : Fin d => Set.Icc (-(ℓ / 2)) (ℓ / 2) := by
    ext y; simp only [Set.mem_image, Set.mem_pi, Set.mem_Icc]
    constructor
    · rintro ⟨⟨y', hy'⟩, _, rfl⟩ j _; exact abs_le.mp (hy' j)
    · intro h; exact ⟨⟨y, fun j => abs_le.mpr (h j (Set.mem_univ j))⟩, Set.mem_univ _, rfl⟩
  rw [himg, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show ℓ / 2 - -(ℓ / 2) = ℓ by ring, ENNReal.ofReal_pow hℓ.le]

/-- **Riemann sum convergence on `(Cube d ℓ)^n`:**
For continuous `ψ : (Fin n → Cube d ℓ) → ℂ`, as `R k → ∞` and `L k / R k → ∞`,
`R^{-d n} ∑_{x : Fin n → W_ℓ(0)} ψ(x / R) → ∫ ψ d(cubeMeasure^n)`. -/
private lemma riemann_sum_cube_tendsto (d : Dim) (n : ℕ) (hn : 1 ≤ n) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (L : ℕ → ℕ) [∀ k, NeZero (L k)] (R : ℕ → ℝ) (hRpos : ∀ k, 0 < R k)
    (hR : Tendsto R atTop atTop) (hLR : Tendsto (fun k => (L k : ℝ) / R k) atTop atTop)
    (ψ : (Fin n → Cube d.toNat ℓ) → ℂ) (hψ : Continuous ψ) :
    Tendsto (fun k => (((R k) ^ (d.toNat * n) : ℝ)⁻¹ : ℂ) *
        ∑ x : Fin n → ↥(windowBox d (L k) (R k) ℓ 0),
          ψ (fun a => qfPoint d (L k) (R k) ℓ (hRpos k) (x a)))
      atTop (𝓝 (∫ y : Fin n → Cube d.toNat ℓ, ψ y ∂(Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ))) := by
  letI : MetricSpace (Cube d.toNat ℓ) := inferInstanceAs (MetricSpace {y : Fin d.toNat → ℝ // ∀ j, |y j| ≤ ℓ / 2})
  letI : SecondCountableTopology (Cube d.toNat ℓ) :=
    inferInstanceAs (SecondCountableTopology {y : Fin d.toNat → ℝ // ∀ j, |y j| ≤ ℓ / 2})
  have : CompactSpace (Cube d.toNat ℓ) := cube_compact d.toNat ℓ
  have : CompactSpace (Fin n → Cube d.toNat ℓ) := Pi.compactSpace
  have : BorelSpace (Cube d.toNat ℓ) := Subtype.borelSpace _
  have : BorelSpace (Fin n → Cube d.toNat ℓ) := Pi.borelSpace
  have : IsFiniteMeasure (cubeMeasure d.toNat ℓ) :=
    ⟨by rw [cubeMeasure_univ d.toNat hℓ]; exact ENNReal.ofReal_lt_top⟩
  let μn : Measure (Fin n → Cube d.toNat ℓ) := Measure.pi fun _ : Fin n => cubeMeasure d.toNat ℓ
  have hμn_univ : μn Set.univ = ENNReal.ofReal (ℓ ^ (d.toNat * n)) := by
    dsimp only [μn]
    rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      cubeMeasure_univ d.toNat hℓ, ← ENNReal.ofReal_pow (pow_nonneg hℓ.le _), ← pow_mul]
  have hμn_fin : IsFiniteMeasure μn := ⟨by rw [hμn_univ]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hψ.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hψ_bd : ∀ y, ‖ψ y‖ ≤ M := fun y => (hM₀ y (Set.mem_univ y)).trans (le_max_left _ _)
  have hψ_int : Integrable ψ μn :=
    (integrable_const M).mono' hψ.aestronglyMeasurable (Eventually.of_forall hψ_bd)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hψ)
  let ε₁ : ℝ := ε / (3 * (ℓ ^ (d.toNat * n) + 1))
  have hε₁ : 0 < ε₁ := by dsimp only [ε₁]; positivity
  obtain ⟨δ, hδ, hδ_uc⟩ := huc ε₁ hε₁
  -- Choose `N` so that for all `k ≥ N`:
  -- (1) `1 / R k < δ`, (2) `4 / R k < ℓ`, (3) `ℓ * R k + 4 < L k`,
  -- (4) boundary volume error `M * (2 * ℓ ^ (d.toNat * n) * (1 - (1 - 4 / (ℓ * R k)) ^ (d.toNat * n)) + ...)` is small!
  have h_small : Tendsto (fun k => ((ℓ + 2 / R k) ^ (d.toNat * n) - (ℓ - 2 / R k) ^ (d.toNat * n))) atTop (𝓝 0) := by
    have h2R : Tendsto (fun k => 2 / R k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hR
    have h1 : Tendsto (fun k => (ℓ + 2 / R k) ^ (d.toNat * n)) atTop (𝓝 (ℓ ^ (d.toNat * n))) := by
      simpa using (tendsto_const_nhds.add h2R).pow (d.toNat * n)
    have h2 : Tendsto (fun k => (ℓ - 2 / R k) ^ (d.toNat * n)) atTop (𝓝 (ℓ ^ (d.toNat * n))) := by
      simpa using (tendsto_const_nhds.sub h2R).pow (d.toNat * n)
    simpa using h1.sub h2
  have h_ev : ∀ᶠ k in atTop,
      1 / R k < δ ∧ 4 / R k < ℓ ∧ ℓ + 4 / R k < (L k : ℝ) / R k ∧
      M * ((ℓ + 2 / R k) ^ (d.toNat * n) - (ℓ - 2 / R k) ^ (d.toNat * n)) < ε / 3 := by
    have h1 : ∀ᶠ k in atTop, 1 / R k < δ := (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop hR).eventually (gt_mem_nhds hδ)
    have h2 : ∀ᶠ k in atTop, 4 / R k < ℓ := (tendsto_const_nhds (x := (4 : ℝ)) |>.div_atTop hR).eventually (gt_mem_nhds hℓ)
    have h3 : ∀ᶠ k in atTop, ℓ + 1 < (L k : ℝ) / R k := hLR.eventually_gt_atTop (ℓ + 1)
    have h4 : ∀ᶠ k in atTop, 4 / R k < 1 := (tendsto_const_nhds (x := (4 : ℝ)) |>.div_atTop hR).eventually (gt_mem_nhds one_pos)
    have h5 : ∀ᶠ k in atTop, M * ((ℓ + 2 / R k) ^ (d.toNat * n) - (ℓ - 2 / R k) ^ (d.toNat * n)) < ε / 3 := by
      have hm0 : Tendsto (fun k => M * ((ℓ + 2 / R k) ^ (d.toNat * n) - (ℓ - 2 / R k) ^ (d.toNat * n))) atTop (𝓝 0) := by
        simpa using h_small.const_mul M
      exact hm0.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h1, h2, h3, h4, h5] with k a1 a2 a3 a4 a5
    exact ⟨a1, a2, by linarith, a5⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h_ev
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨hRδ, h4ℓ, hLRk, hMvol⟩ := hN k hk
  have hRk : 0 < R k := hRpos k
  have hℓRL : ℓ * R k + 4 < (L k : ℝ) := by
    have hmul := (lt_div_iff₀ hRk).mp hLRk
    have heq : (ℓ + 4 / R k) * R k = ℓ * R k + 4 := by field_simp [hRk.ne']
    linarith
  let W := windowBox d (L k) (R k) ℓ 0
  let box1 (x : ↥W) : Set (Fin d.toNat → ℝ) :=
    Set.pi Set.univ fun j : Fin d.toNat =>
      Set.Ico (((torusCoord (x.1 j) : ℝ) - 1 / 2) / R k) (((torusCoord (x.1 j) : ℝ) + 1 / 2) / R k)
  let cell1 (x : ↥W) : Set (Cube d.toNat ℓ) := Subtype.val ⁻¹' box1 x
  let cellN (x : Fin n → ↥W) : Set (Fin n → Cube d.toNat ℓ) := Set.pi Set.univ fun a => cell1 (x a)
  have hme := cube_measurableEmbedding d.toNat ℓ
  have hcell1_meas : ∀ x : ↥W, MeasurableSet (cell1 x) := fun x =>
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage measurable_subtype_coe
  have hcellN_meas : ∀ x : Fin n → ↥W, MeasurableSet (cellN x) := fun x =>
    MeasurableSet.univ_pi fun a => hcell1_meas (x a)
  have hcell1_disj : ∀ x₁ x₂ : ↥W, x₁ ≠ x₂ → Disjoint (cell1 x₁) (cell1 x₂) := fun x₁ x₂ hne => by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne; ext j
    have h1 := hy₁ j (Set.mem_univ j)
    have h2 := hy₂ j (Set.mem_univ j)
    rw [Set.mem_Ico] at h1 h2
    have h1a : (torusCoord (x₁.1 j) : ℝ) - 1 / 2 ≤ y.1 j * R k := by
      have := (div_le_iff₀ hRk).mp h1.1; linarith
    have h1b : y.1 j * R k < (torusCoord (x₁.1 j) : ℝ) + 1 / 2 := by
      have := (lt_div_iff₀ hRk).mp h1.2; linarith
    have h2a : (torusCoord (x₂.1 j) : ℝ) - 1 / 2 ≤ y.1 j * R k := by
      have := (div_le_iff₀ hRk).mp h2.1; linarith
    have h2b : y.1 j * R k < (torusCoord (x₂.1 j) : ℝ) + 1 / 2 := by
      have := (lt_div_iff₀ hRk).mp h2.2; linarith
    have hdiff : |(torusCoord (x₁.1 j) : ℝ) - (torusCoord (x₂.1 j) : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hint : torusCoord (x₁.1 j) = torusCoord (x₂.1 j) := by
      have hcast : ((torusCoord (x₁.1 j) - torusCoord (x₂.1 j) : ℤ) : ℝ) =
          (torusCoord (x₁.1 j) : ℝ) - (torusCoord (x₂.1 j) : ℝ) := by push_cast; rfl
      rw [← hcast, ← Int.cast_abs] at hdiff
      have hlt1 : |torusCoord (x₁.1 j) - torusCoord (x₂.1 j)| < 1 := by exact_mod_cast hdiff
      have hbd := abs_lt.mp hlt1
      omega
    rw [← torusCoord_cast (x₁.1 j), ← torusCoord_cast (x₂.1 j), hint]
  have hcellN_disj : Pairwise fun x₁ x₂ : Fin n → ↥W => Disjoint (cellN x₁) (cellN x₂) := fun x₁ x₂ hne => by
    dsimp only
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have hex : ∃ a, x₁ a ≠ x₂ a := by
      by_contra hcon; push Not at hcon; exact hne (funext hcon)
    obtain ⟨a, ha⟩ := hex
    exact Set.disjoint_left.mp (hcell1_disj (x₁ a) (x₂ a) ha) (hy₁ a (Set.mem_univ a)) (hy₂ a (Set.mem_univ a))
  have hcell1_vol_le : ∀ x : ↥W, cubeMeasure d.toNat ℓ (cell1 x) ≤ ENNReal.ofReal ((R k) ^ d.toNat)⁻¹ := fun x => by
    rw [cubeMeasure_apply d.toNat ℓ (cell1 x) (hcell1_meas x)]
    refine (measure_mono (Set.image_preimage_subset Subtype.val (box1 x))).trans (le_of_eq ?_)
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Ico]
    have hlen_all : ∀ j : Fin d.toNat,
        ((torusCoord (x.1 j) : ℝ) + 1 / 2) / R k - ((torusCoord (x.1 j) : ℝ) - 1 / 2) / R k = (R k)⁻¹ := fun j => by
      field_simp [hRk.ne']; ring
    simp_rw [hlen_all, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hRk.le), inv_pow]
  have hcellN_vol_le : ∀ x : Fin n → ↥W, μn (cellN x) ≤ ENNReal.ofReal ((R k) ^ (d.toNat * n))⁻¹ := fun x => by
    dsimp only [μn, cellN]
    rw [Measure.pi_pi]
    calc ∏ a : Fin n, cubeMeasure d.toNat ℓ (cell1 (x a))
        ≤ ∏ _a : Fin n, ENNReal.ofReal ((R k) ^ d.toNat)⁻¹ :=
          Finset.prod_le_prod' fun a _ => hcell1_vol_le (x a)
      _ = (ENNReal.ofReal ((R k) ^ d.toNat)⁻¹) ^ n := by simp
      _ = ENNReal.ofReal ((R k) ^ (d.toNat * n))⁻¹ := by
          rw [← ENNReal.ofReal_pow (by positivity), inv_pow, ← pow_mul, ← inv_pow]
  -- Measure of the union `U = ⋃ x, cellN x`: contains `[-ℓ/2 + 1/R, ℓ/2 - 1/R]^{dn}`!
  let U : Set (Fin n → Cube d.toNat ℓ) := ⋃ x : Fin n → ↥W, cellN x
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hcellN_meas
  have hU_cover : (Set.pi Set.univ fun _ : Fin n => {y : Cube d.toNat ℓ | ∀ j, |y.1 j| ≤ ℓ / 2 - 1 / R k}) ⊆ U := by
    intro y hy
    have hex1 : ∀ a : Fin n, ∃ x : ↥W, y a ∈ cell1 x := fun a => by
      have hya := hy a (Set.mem_univ a)
      let z : Fin d.toNat → ℤ := fun j => ⌊(y a).1 j * R k + 1 / 2⌋
      have hz_bd : ∀ j : Fin d.toNat, |(z j : ℝ)| ≤ ℓ * R k / 2 := fun j => by
        have h1 : (z j : ℝ) ≤ (y a).1 j * R k + 1 / 2 := Int.floor_le _
        have h2 : (y a).1 j * R k + 1 / 2 - 1 < (z j : ℝ) := by linarith [Int.lt_floor_add_one ((y a).1 j * R k + 1 / 2)]
        have h3 := abs_le.mp (hya j)
        have h4 : (y a).1 j * R k ≤ ℓ * R k / 2 - 1 := by
          have := mul_le_mul_of_nonneg_right h3.2 hRk.le
          have he : (ℓ / 2 - 1 / R k) * R k = ℓ * R k / 2 - 1 := by field_simp [hRk.ne']
          linarith
        have h5 : -(ℓ * R k / 2 - 1) ≤ (y a).1 j * R k := by
          have := mul_le_mul_of_nonneg_right h3.1 hRk.le
          have he : -(ℓ / 2 - 1 / R k) * R k = -(ℓ * R k / 2 - 1) := by field_simp [hRk.ne']
          linarith
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      let x₀ : Site d.toNat (L k) := fun j => (z j : ZMod (L k))
      have htc : ∀ j : Fin d.toNat, torusCoord (x₀ j) = z j := fun j => by
        have hsmall : |(z j : ℝ)| < (L k : ℝ) / 2 := by linarith [hz_bd j]
        have hcast : ((torusCoord (x₀ j) : ℤ) : ZMod (L k)) = (z j : ZMod (L k)) := torusCoord_cast (x₀ j)
        obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (L k)).mp hcast
        have htc_le : |(torusCoord (x₀ j) : ℝ)| ≤ |(z j : ℝ)| := by exact_mod_cast torusCoord_min rfl
        have hdiff_lt : |(torusCoord (x₀ j) : ℝ) - (z j : ℝ)| < (L k : ℝ) := by
          calc |(torusCoord (x₀ j) : ℝ) - (z j : ℝ)| ≤ |(torusCoord (x₀ j) : ℝ)| + |(z j : ℝ)| := abs_sub _ _
            _ < (L k : ℝ) / 2 + (L k : ℝ) / 2 := by linarith
            _ = (L k : ℝ) := by ring
        have hq0 : q = 0 := by
          by_contra hqne
          have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hqne
          have hLpos : (0 : ℝ) < (L k : ℝ) := Nat.cast_pos.mpr (NeZero.pos (L k))
          have heqR : (torusCoord (x₀ j) : ℝ) - (z j : ℝ) = -((L k : ℝ) * (q : ℝ)) := by
            have : (z j : ℝ) - (torusCoord (x₀ j) : ℝ) = (L k : ℝ) * (q : ℝ) := by exact_mod_cast hq
            linarith
          rw [heqR, abs_neg, abs_mul, abs_of_pos hLpos] at hdiff_lt
          nlinarith
        subst hq0; omega
      have hxW : x₀ ∈ W := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        simp only [Pi.zero_apply, sub_zero, htc j]; exact hz_bd j
      refine ⟨⟨x₀, hxW⟩, fun j _ => ?_⟩
      rw [Set.mem_Ico, htc j, div_le_iff₀ hRk, lt_div_iff₀ hRk]
      have h1 : (z j : ℝ) ≤ (y a).1 j * R k + 1 / 2 := Int.floor_le _
      have h2 : (y a).1 j * R k + 1 / 2 < (z j : ℝ) + 1 := Int.lt_floor_add_one _
      exact ⟨by linarith, by linarith⟩
    choose x hx using hex1
    exact Set.mem_iUnion.mpr ⟨x, fun a _ => hx a⟩
  -- Lower bound `μn U ≥ (ℓ - 2/R)^{dn}`!
  have h2R_le : 0 ≤ ℓ - 2 / R k := by
    have : 2 / R k ≤ 4 / R k := div_le_div_of_nonneg_right (by norm_num) hRk.le
    linarith
  have hU_vol_ge : ENNReal.ofReal ((ℓ - 2 / R k) ^ (d.toNat * n)) ≤ μn U := by
    refine le_trans ?_ (measure_mono hU_cover)
    dsimp only [μn]
    rw [Measure.pi_pi]
    have h1 : cubeMeasure d.toNat ℓ {y : Cube d.toNat ℓ | ∀ j, |y.1 j| ≤ ℓ / 2 - 1 / R k} =
        ENNReal.ofReal ((ℓ - 2 / R k) ^ d.toNat) := by
      have hset_meas : MeasurableSet {y : Cube d.toNat ℓ | ∀ j, |y.1 j| ≤ ℓ / 2 - 1 / R k} := by
        have heq : {y : Cube d.toNat ℓ | ∀ j, |y.1 j| ≤ ℓ / 2 - 1 / R k} =
            (Subtype.val : Cube d.toNat ℓ → (Fin d.toNat → ℝ)) ⁻¹'
              (Set.pi Set.univ fun _ : Fin d.toNat => Set.Icc (-(ℓ / 2 - 1 / R k)) (ℓ / 2 - 1 / R k)) := by
          ext y
          constructor
          · intro h j _; exact abs_le.mp (h j)
          · intro h j; exact abs_le.mpr (h j (Set.mem_univ j))
        exact heq ▸ (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage measurable_subtype_coe
      rw [cubeMeasure_apply d.toNat ℓ _ hset_meas]
      have himg : (Subtype.val : Cube d.toNat ℓ → (Fin d.toNat → ℝ)) ''
          {y : Cube d.toNat ℓ | ∀ j, |y.1 j| ≤ ℓ / 2 - 1 / R k} =
          Set.pi Set.univ fun _ : Fin d.toNat => Set.Icc (-(ℓ / 2 - 1 / R k)) (ℓ / 2 - 1 / R k) := by
        ext y; simp only [Set.mem_image, Set.mem_pi, Set.mem_Icc]
        constructor
        · rintro ⟨⟨y', hy'⟩, h', rfl⟩ j _; exact abs_le.mp (h' j)
        · intro h
          refine ⟨⟨y, fun j => (abs_le.mpr (h j (Set.mem_univ j))).trans ?_⟩,
            fun j => abs_le.mpr (h j (Set.mem_univ j)), rfl⟩
          linarith [show (0 : ℝ) < 1 / R k by positivity]
      change (volume : Measure (Fin d.toNat → ℝ)) ((Subtype.val : Cube d.toNat ℓ → (Fin d.toNat → ℝ)) ''
          {y : Cube d.toNat ℓ | ∀ j, |y.1 j| ≤ ℓ / 2 - 1 / R k}) = _
      rw [himg, volume_pi, Measure.pi_pi]
      simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show (ℓ / 2 - 1 / R k) - -(ℓ / 2 - 1 / R k) = ℓ - 2 / R k by ring,
        ENNReal.ofReal_pow h2R_le]
    simp_rw [h1]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (pow_nonneg h2R_le _), ← pow_mul]
  -- Upper bound `|W|^n / R^{dn} ≤ (ℓ + 2/R)^{dn}` via `windowBox_card_bounds`!
  have hW_card_le : (W.card : ℝ) ≤ (ℓ * R k + 2) ^ d.toNat := by
    have h := (windowBox_card_bounds d (L k) hRk.le hℓ.le 0).1
    have h1 : ℓ * R k + 1 ≤ ℓ * R k + 2 := by linarith
    exact h.trans (pow_le_pow_left₀ (by positivity) h1 d.toNat)
  have hsum_R_le : ((W.card : ℝ) ^ n) * ((R k) ^ (d.toNat * n))⁻¹ ≤ (ℓ + 2 / R k) ^ (d.toNat * n) := by
    calc ((W.card : ℝ) ^ n) * ((R k) ^ (d.toNat * n))⁻¹
        ≤ (((ℓ * R k + 2) ^ d.toNat) ^ n) * ((R k) ^ (d.toNat * n))⁻¹ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hW_card_le n) (by positivity)
      _ = ((ℓ * R k + 2) / R k) ^ (d.toNat * n) := by
          rw [← pow_mul, div_pow, div_eq_mul_inv]
      _ = (ℓ + 2 / R k) ^ (d.toNat * n) := by
          congr 1; field_simp [hRk.ne']
  -- Sum of `μn (cellN x)` equals `μn U`
  have hU_sum : ∑ x : Fin n → ↥W, (μn (cellN x)).toReal = (μn U).toReal := by
    have h1 : μn U = ∑ x : Fin n → ↥W, μn (cellN x) :=
      measure_iUnion hcellN_disj hcellN_meas ▸ tsum_fintype _
    rw [h1, ENNReal.toReal_sum fun x _ => measure_ne_top μn _]
  -- Decompose `∫ ψ dμn = ∑ x, ∫_{cellN x} ψ dμn + ∫_{Uᶜ} ψ dμn`
  have hint_decomp : ∫ y, ψ y ∂μn =
      (∑ x : Fin n → ↥W, ∫ y in cellN x, ψ y ∂μn) + ∫ y in Uᶜ, ψ y ∂μn := by
    rw [← integral_add_compl hU_meas hψ_int]
    congr 1
    have h1 : ∫ y in U, ψ y ∂μn = ∑' x : Fin n → ↥W, ∫ y in cellN x, ψ y ∂μn :=
      integral_iUnion hcellN_meas hcellN_disj hψ_int.integrableOn
    rw [h1, tsum_fintype]
  -- Bound the 3 error pieces:
  -- Integral outside the cells. `‖∫_{Uᶜ} ψ dμn‖ ≤ M * (μn Uᶜ).toReal ≤ M * (ℓ^{dn} - (ℓ - 2/R)^{dn})`
  have herr1 : ‖∫ y in Uᶜ, ψ y ∂μn‖ ≤ M * (ℓ ^ (d.toNat * n) - (ℓ - 2 / R k) ^ (d.toNat * n)) := by
    calc ‖∫ y in Uᶜ, ψ y ∂μn‖ ≤ ∫ y in Uᶜ, ‖ψ y‖ ∂μn := norm_integral_le_integral_norm _
      _ ≤ ∫ _y in Uᶜ, M ∂μn := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrableOn_const (measure_ne_top μn _)) (Eventually.of_forall hψ_bd)
      _ = (μn Uᶜ).toReal * M := by rw [setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ (ℓ ^ (d.toNat * n) - (ℓ - 2 / R k) ^ (d.toNat * n)) * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM_pos.le
          rw [measure_compl hU_meas (measure_ne_top μn _), ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _))
            (measure_ne_top μn _), hμn_univ, ENNReal.toReal_ofReal (pow_nonneg hℓ.le _)]
          have hge := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top μn _)).mpr hU_vol_ge
          rw [ENNReal.toReal_ofReal (pow_nonneg h2R_le _)] at hge
          linarith
      _ = M * (ℓ ^ (d.toNat * n) - (ℓ - 2 / R k) ^ (d.toNat * n)) := mul_comm _ _
  -- Variation inside each cell. `‖∑ x, (∫_{cellN x} ψ - (μn (cellN x)).toReal • ψ (qfPoint x))‖ ≤ ε₁ * ℓ^{dn} ≤ ε / 3`
  have herr2 : ‖∑ x : Fin n → ↥W,
      (∫ y in cellN x, ψ y ∂μn - ((μn (cellN x)).toReal : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a)))‖ ≤
      ε / 3 := by
    have hcell_err : ∀ x : Fin n → ↥W,
        ‖∫ y in cellN x, ψ y ∂μn - ((μn (cellN x)).toReal : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))‖ ≤
        ε₁ * (μn (cellN x)).toReal := fun x => by
      have hconst : ((μn (cellN x)).toReal : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a)) =
          ∫ _y in cellN x, ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a)) ∂μn := by
        rw [setIntegral_const, Complex.real_smul, measureReal_def]
      rw [hconst, ← integral_sub hψ_int.integrableOn (integrableOn_const (measure_ne_top μn _))]
      calc ‖∫ y in cellN x, (ψ y - ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))) ∂μn‖
          ≤ ∫ y in cellN x, ‖ψ y - ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))‖ ∂μn :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _y in cellN x, ε₁ ∂μn := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrableOn_const (measure_ne_top μn _)) ?_
            refine (ae_restrict_mem (hcellN_meas x)).mono fun y hy => ?_
            have hdist : dist y (fun a => qfPoint d (L k) (R k) ℓ hRk (x a)) < δ := by
              rw [dist_pi_lt_iff hδ]
              intro a
              change dist (y a).1 (qfPoint d (L k) (R k) ℓ hRk (x a)).1 < δ
              rw [dist_pi_lt_iff hδ]
              intro j
              have hmem := (hy a (Set.mem_univ a)) j (Set.mem_univ j)
              rw [Set.mem_Ico] at hmem
              rw [Real.dist_eq]
              have hbd : |(y a).1 j - (torusCoord ((x a).1 j) : ℝ) / R k| ≤ 1 / (2 * R k) := by
                have ha : ((torusCoord ((x a).1 j) : ℝ) - 1 / 2) / R k =
                    (torusCoord ((x a).1 j) : ℝ) / R k - 1 / (2 * R k) := by ring
                have hb : ((torusCoord ((x a).1 j) : ℝ) + 1 / 2) / R k =
                    (torusCoord ((x a).1 j) : ℝ) / R k + 1 / (2 * R k) := by ring
                rw [ha, hb] at hmem
                exact abs_le.mpr ⟨by linarith, by linarith⟩
              have hhalf : 1 / (2 * R k) ≤ 1 / R k := by
                rw [div_le_div_iff₀ (by positivity) hRk]; linarith
              exact hbd.trans_lt (by linarith)
            dsimp only
            rw [← dist_eq_norm]
            exact (hδ_uc hdist).le
        _ = ε₁ * (μn (cellN x)).toReal := by rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
    have hsum_norm :
        ‖∑ x : Fin n → ↥(windowBox d (L k) (R k) ℓ 0),
          (∫ y in cellN x, ψ y ∂μn -
            ((μn (cellN x)).toReal : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a)))‖ ≤
        ∑ x : Fin n → ↥(windowBox d (L k) (R k) ℓ 0),
          ‖∫ y in cellN x, ψ y ∂μn -
            ((μn (cellN x)).toReal : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))‖ :=
      norm_sum_le Finset.univ _
    calc ‖∑ x : Fin n → ↥(windowBox d (L k) (R k) ℓ 0),
            (∫ y in cellN x, ψ y ∂μn -
              ((μn (cellN x)).toReal : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a)))‖
        ≤ ∑ x : Fin n → ↥(windowBox d (L k) (R k) ℓ 0),
            ‖∫ y in cellN x, ψ y ∂μn -
              ((μn (cellN x)).toReal : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))‖ := hsum_norm
      _ ≤ ∑ x, ε₁ * (μn (cellN x)).toReal := Finset.sum_le_sum fun x _ => hcell_err x
      _ = ε₁ * (μn U).toReal := by rw [← Finset.mul_sum, hU_sum]
      _ ≤ ε₁ * ℓ ^ (d.toNat * n) := by
          refine mul_le_mul_of_nonneg_left ?_ hε₁.le
          have hle := (ENNReal.toReal_le_toReal (measure_ne_top μn _) (measure_ne_top μn _)).mpr
            (measure_mono (Set.subset_univ U))
          rwa [hμn_univ, ENNReal.toReal_ofReal (pow_nonneg hℓ.le _)] at hle
      _ ≤ ε / 3 := by
          dsimp only [ε₁]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [pow_nonneg hℓ.le (d.toNat * n)]
  -- Cell volume error. `‖∑ x, (((R k)^{dn})⁻¹ - (μn (cellN x)).toReal) * ψ (qfPoint x)‖ ≤ M * ((ℓ + 2/R)^{dn} - (ℓ - 2/R)^{dn})`
  have herr3 : ‖(((R k) ^ (d.toNat * n) : ℝ)⁻¹ : ℂ) *
        (∑ x : Fin n → ↥W, ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))) -
      ∑ x : Fin n → ↥W, ((μn (cellN x)).toReal : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))‖ ≤
      M * ((ℓ + 2 / R k) ^ (d.toNat * n) - (ℓ - 2 / R k) ^ (d.toNat * n)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hnn : ∀ x : Fin n → ↥W, 0 ≤ ((R k) ^ (d.toNat * n))⁻¹ - (μn (cellN x)).toReal := fun x => by
      have hle := (ENNReal.toReal_le_toReal (measure_ne_top μn _) ENNReal.ofReal_ne_top).mpr (hcellN_vol_le x)
      rw [ENNReal.toReal_ofReal (by positivity)] at hle
      linarith
    calc ‖∑ x, _‖ ≤ ∑ x : Fin n → ↥W,
          ‖(((R k) ^ (d.toNat * n) : ℝ)⁻¹ : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a)) -
            ((μn (cellN x)).toReal : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))‖ := norm_sum_le _ _
      _ ≤ ∑ x : Fin n → ↥W, (((R k) ^ (d.toNat * n))⁻¹ - (μn (cellN x)).toReal) * M := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← sub_mul, ← Complex.ofReal_inv, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn x)]
          exact mul_le_mul_of_nonneg_left (hψ_bd _) (hnn x)
      _ = ((((W.card : ℝ) ^ n) * ((R k) ^ (d.toNat * n))⁻¹) - (μn U).toReal) * M := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, hU_sum]
      _ ≤ ((ℓ + 2 / R k) ^ (d.toNat * n) - (ℓ - 2 / R k) ^ (d.toNat * n)) * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM_pos.le
          have hge := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top μn _)).mpr hU_vol_ge
          rw [ENNReal.toReal_ofReal (pow_nonneg h2R_le _)] at hge
          linarith
      _ = M * ((ℓ + 2 / R k) ^ (d.toNat * n) - (ℓ - 2 / R k) ^ (d.toNat * n)) := mul_comm _ _
  -- Combine Pieces 1, 2, 3!
  rw [dist_eq_norm, hint_decomp]
  have hsplit : (((R k) ^ (d.toNat * n) : ℝ)⁻¹ : ℂ) *
        (∑ x : Fin n → ↥W, ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))) -
      ((∑ x : Fin n → ↥W, ∫ y in cellN x, ψ y ∂μn) + ∫ y in Uᶜ, ψ y ∂μn) =
    ((((R k) ^ (d.toNat * n) : ℝ)⁻¹ : ℂ) *
        (∑ x : Fin n → ↥W, ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))) -
      ∑ x : Fin n → ↥W, ((μn (cellN x)).toReal : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))) -
    (∑ x : Fin n → ↥W,
      (∫ y in cellN x, ψ y ∂μn - ((μn (cellN x)).toReal : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a)))) -
    ∫ y in Uᶜ, ψ y ∂μn := by
    simp only [Finset.sum_sub_distrib]; ring
  rw [hsplit]
  have hℓ_le : ℓ ^ (d.toNat * n) ≤ (ℓ + 2 / R k) ^ (d.toNat * n) :=
    pow_le_pow_left₀ hℓ.le (by linarith [show (0 : ℝ) < 2 / R k by positivity]) _
  have herr1' : ‖∫ y in Uᶜ, ψ y ∂μn‖ ≤ M * ((ℓ + 2 / R k) ^ (d.toNat * n) - (ℓ - 2 / R k) ^ (d.toNat * n)) :=
    herr1.trans (mul_le_mul_of_nonneg_left (by linarith) hM_pos.le)
  calc ‖((((R k) ^ (d.toNat * n) : ℝ)⁻¹ : ℂ) *
            (∑ x : Fin n → ↥W, ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))) -
          ∑ x : Fin n → ↥W, ((μn (cellN x)).toReal : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))) -
        (∑ x : Fin n → ↥W,
          (∫ y in cellN x, ψ y ∂μn - ((μn (cellN x)).toReal : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a)))) -
        ∫ y in Uᶜ, ψ y ∂μn‖
      ≤ ‖((((R k) ^ (d.toNat * n) : ℝ)⁻¹ : ℂ) *
            (∑ x : Fin n → ↥W, ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))) -
          ∑ x : Fin n → ↥W, ((μn (cellN x)).toReal : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))) -
        (∑ x : Fin n → ↥W,
          (∫ y in cellN x, ψ y ∂μn - ((μn (cellN x)).toReal : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))))‖ +
        ‖∫ y in Uᶜ, ψ y ∂μn‖ := norm_sub_le _ _
    _ ≤ (‖(((R k) ^ (d.toNat * n) : ℝ)⁻¹ : ℂ) *
            (∑ x : Fin n → ↥W, ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))) -
          ∑ x : Fin n → ↥W, ((μn (cellN x)).toReal : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a))‖ +
        ‖∑ x : Fin n → ↥W,
          (∫ y in cellN x, ψ y ∂μn - ((μn (cellN x)).toReal : ℂ) * ψ (fun a => qfPoint d (L k) (R k) ℓ hRk (x a)))‖) +
        ‖∫ y in Uᶜ, ψ y ∂μn‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ < ε := by linarith

/-- **Weak convergence of the lattice Fermi-sea quasi-free state law to the continuum DPP `μ_dpp`:**
For any sequence `(L k, R k, n₀ k, s₀ k)` with `R k → ∞`, `L k / R k → ∞`, and
`R_k^d * ρ_F(n₀ k, s₀ k, m R_k^{-2}) → ϱ(m)`, the point process law `qfPointLaw` of
`fermiMat d (L k) (R k) ℓ (n₀ k) (s₀ k) (m * R_k^{-2})` converges weakly to `μ_dpp`! -/
private lemma qfPointLaw_fermi_tendsto_dpp (d : Dim) (m ℓ : ℝ) (hm : 0 < m) (hℓ : 0 < ℓ)
    (μ_dpp : ProbabilityMeasure (PointConfig d.toNat ℓ)) (hμ_dpp : IsDeterminantalProcess d m ℓ μ_dpp)
    (L : ℕ → ℕ) [∀ k, NeZero (L k)] (R : ℕ → ℝ) (hRpos : ∀ k, 0 < R k)
    (n₀ s₀ : ℕ → ℕ) (hn₀ : ∀ k, 1 ≤ n₀ k) (hs₀ : ∀ k, 1 ≤ s₀ k)
    (hR : Tendsto R atTop atTop) (hLR : Tendsto (fun k => (L k : ℝ) / R k) atTop atTop)
    (hrho : Tendsto (fun k => (R k) ^ d.toNat * fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)))
      atTop (𝓝 (fermiDensity d m))) :
    Tendsto (fun k => qfPointLaw d (L k) (R k) ℓ (hRpos k)
        (fermiMat d (L k) (R k) ℓ (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)))
        (fermiMat_posSemidef_and_le_one d (L k) (R k) ℓ (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ))).1
        (fermiMat_posSemidef_and_le_one d (L k) (R k) ℓ (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ))).2)
      atTop (𝓝 μ_dpp) := by
  let F : ∀ k, Matrix ↥(windowBox d (L k) (R k) ℓ 0) ↥(windowBox d (L k) (R k) ℓ 0) ℂ :=
    fun k => fermiMat d (L k) (R k) ℓ (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ))
  let μs : ℕ → ProbabilityMeasure (PointConfig d.toNat ℓ) := fun k =>
    qfPointLaw d (L k) (R k) ℓ (hRpos k) (F k)
      (fermiMat_posSemidef_and_le_one d (L k) (R k) ℓ (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ))).1
      (fermiMat_posSemidef_and_le_one d (L k) (R k) ℓ (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ))).2
  -- Show uniform factorial moment bound `∫ (ξ.1)_n d(μs k) ≤ C^n`
  have hbound_seq : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      ((windowBox d (L k) (R k) ℓ 0).card : ℝ) * fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)) ≤ C := by
    have hcard_tend : Tendsto (fun k => ((windowBox d (L k) (R k) ℓ 0).card : ℝ) / (R k) ^ d.toNat)
        atTop (𝓝 (ℓ ^ d.toNat)) := by
      have hlo : Tendsto (fun k => (ℓ - 1 / R k) ^ d.toNat) atTop (𝓝 (ℓ ^ d.toNat)) := by
        simpa using ((tendsto_const_nhds (x := ℓ)).sub (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop hR)).pow d.toNat
      have hhi : Tendsto (fun k => (ℓ + 1 / R k) ^ d.toNat) atTop (𝓝 (ℓ ^ d.toNat)) := by
        simpa using ((tendsto_const_nhds (x := ℓ)).add (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop hR)).pow d.toNat
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [hLR.eventually_gt_atTop (ℓ + 1), (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop hR).eventually (gt_mem_nhds hℓ),
          hR.eventually_gt_atTop (max 1 (1 / ℓ + 1))] with k h1 h2 h3
        have hRk := hRpos k
        have hRk1 : 1 < R k := lt_of_le_of_lt (le_max_left _ _) h3
        have hbd := (windowBox_card_bounds d (L k) hRk.le hℓ.le 0).2
          (by have := (lt_div_iff₀ hRk).mp h1; linarith)
          (by have : 1 / ℓ < R k := lt_of_le_of_lt (by linarith [le_max_right (1 : ℝ) (1 / ℓ + 1)]) h3
              have := (div_lt_iff₀ hℓ).mp this; linarith)
        rw [le_div_iff₀ (pow_pos hRk _), ← mul_pow, sub_mul, one_div_mul_cancel hRk.ne']
        exact hbd
      · filter_upwards [hLR.eventually_gt_atTop (ℓ + 1)] with k _
        have hRk := hRpos k
        have hbd := (windowBox_card_bounds d (L k) hRk.le hℓ.le 0).1
        rw [div_le_iff₀ (pow_pos hRk _), ← mul_pow, add_mul, one_div_mul_cancel hRk.ne']
        exact hbd
    have hprod_tend : Tendsto (fun k => ((windowBox d (L k) (R k) ℓ 0).card : ℝ) *
        fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ))) atTop (𝓝 (ℓ ^ d.toNat * fermiDensity d m)) := by
      refine (hcard_tend.mul hrho).congr fun k => ?_
      field_simp [(pow_pos (hRpos k) d.toNat).ne']
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hprod_tend.eventually (gt_mem_nhds (by linarith :
      ℓ ^ d.toNat * fermiDensity d m < ℓ ^ d.toNat * fermiDensity d m + 1)))
    let C' : ℝ := max (max 0 (ℓ ^ d.toNat * fermiDensity d m + 1))
      (∑ k ∈ Finset.range N, |((windowBox d (L k) (R k) ℓ 0).card : ℝ) *
        fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ))|)
    refine ⟨C', le_trans (le_max_left _ _) (le_max_left _ _), fun k => ?_⟩
    by_cases hk : N ≤ k
    · exact (hN k hk).le.trans ((le_max_right _ _).trans (le_max_left _ _))
    · refine (le_abs_self _).trans ?_
      exact (Finset.single_le_sum (f := fun j => |((windowBox d (L j) (R j) ℓ 0).card : ℝ) *
        fermiRho d (n₀ j) (s₀ j) (m * (R j) ^ (-2 : ℤ))|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (not_le.mp hk))).trans (le_max_right _ _)
  obtain ⟨C, hC0, hC⟩ := hbound_seq
  refine Holes.tendsto_pointConfig_of_factorialMoments d m ℓ hm hℓ μs μ_dpp hμ_dpp ⟨C, hC0, fun k n hn => ?_⟩ ?_
  · -- Uniform factorial-moment growth bound using Hadamard's inequality!
    have hdesc : ∀ ξ : PointConfig d.toNat ℓ,
        ((Nat.descFactorial ξ.1 n : ℝ) : ℂ) = factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ := fun ξ => by
      unfold factorialSum
      refine Quotient.inductionOn ξ.2 fun _ => ?_
      change ((Nat.descFactorial ξ.1 n : ℝ) : ℂ) = ∑ _f : Fin n ↪ Fin ξ.1, (1 : ℂ)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Complex.ofReal_natCast]
    have hre : ∫ ξ, (Nat.descFactorial ξ.1 n : ℝ) ∂(μs k : Measure (PointConfig d.toNat ℓ)) =
        (∫ ξ, factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ
          ∂(μs k : Measure (PointConfig d.toNat ℓ))).re := by
      have hfun : (fun ξ : PointConfig d.toNat ℓ => factorialSum (fun _ : Fin n → Cube d.toNat ℓ => (1 : ℂ)) ξ) =
          fun ξ => ((Nat.descFactorial ξ.1 n : ℝ) : ℂ) := funext fun ξ => (hdesc ξ).symm
      rw [hfun]
      exact (Complex.ofReal_re _).symm.trans
        (congrArg Complex.re (integral_ofReal
          (μ := (μs k : Measure (PointConfig d.toNat ℓ)))
          (f := fun ξ : PointConfig d.toNat ℓ => (Nat.descFactorial ξ.1 n : ℝ)))).symm
    rw [hre, qfPointLaw_factorialMoment d (L k) (R k) ℓ (hRpos k) (F k) _ _ n _ continuous_const, Complex.re_sum]
    have hpsd_sub : ∀ x : Fin n ↪ ↥(windowBox d (L k) (R k) ℓ 0),
        (Matrix.of fun a b : Fin n => F k (x a) (x b)).PosSemidef := fun x => by
      have hFk := (fermiMat_posSemidef_and_le_one d (L k) (R k) ℓ (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ))).1
      exact hFk.submatrix x
    calc ∑ x : Fin n ↪ ↥(windowBox d (L k) (R k) ℓ 0),
            (1 * (Matrix.of fun a b : Fin n => F k (x a) (x b)).det).re
        ≤ ∑ _x : Fin n ↪ ↥(windowBox d (L k) (R k) ℓ 0),
            (fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ))) ^ n := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [one_mul]
          refine (posSemidef_det_bounds _ (hpsd_sub x)).2.2.trans (le_of_eq ?_)
          have hdiag : ∀ a : Fin n, ((Matrix.of fun c b : Fin n => F k (x c) (x b)) a a).re =
              fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)) := fun a => by
            change (F k (x a) (x a)).re = _
            have h1 : F k (x a) (x a) = (fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)) : ℂ) :=
              fermiMat_diag_eq d (L k) (R k) ℓ (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)) (x a)
            rw [h1, Complex.ofReal_re]
          simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ((Fintype.card (Fin n ↪ ↥(windowBox d (L k) (R k) ℓ 0)) : ℝ)) *
            (fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ))) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((windowBox d (L k) (R k) ℓ 0).card : ℝ) ^ n *
            (fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ))) ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (integral_nonneg fun p => (fermiInd_bounds d _ _ _ p).1) n)
          rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
          exact_mod_cast Nat.descFactorial_le_pow _ n
      _ = (((windowBox d (L k) (R k) ℓ 0).card : ℝ) *
            fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ))) ^ n := (mul_pow _ _ _).symm
      _ ≤ C ^ n := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _)
            (integral_nonneg fun p => (fermiInd_bounds d _ _ _ p).1)) (hC k) n
  · -- Convergence of every continuous `n`-point factorial moment!
    intro n hn φ hφ
    rw [(hμ_dpp n hn φ hφ).2]
    -- Rewrite `∫ factorialSum φ d(μs k)` as a full sum over `Fin n → W` (since duplicate rows have `det = 0`)!
    have hfull_sum : ∀ k,
        ∫ ξ, factorialSum φ ξ ∂(μs k : Measure (PointConfig d.toNat ℓ)) =
        (((R k) ^ (d.toNat * n) : ℝ)⁻¹ : ℂ) *
          ∑ x : Fin n → ↥(windowBox d (L k) (R k) ℓ 0),
            φ (fun a => qfPoint d (L k) (R k) ℓ (hRpos k) (x a)) *
              (Matrix.of fun a b : Fin n => ((R k) ^ d.toNat : ℂ) * F k (x a) (x b)).det := fun k => by
      rw [qfPointLaw_factorialMoment d (L k) (R k) ℓ (hRpos k) (F k) _ _ n φ hφ]
      have hscale : ∀ x : Fin n → ↥(windowBox d (L k) (R k) ℓ 0),
          (Matrix.of fun a b : Fin n => ((R k) ^ d.toNat : ℂ) * F k (x a) (x b)).det =
          (((R k) ^ (d.toNat * n) : ℝ) : ℂ) * (Matrix.of fun a b : Fin n => F k (x a) (x b)).det := fun x => by
        have hsm : (Matrix.of fun a b : Fin n => ((R k) ^ d.toNat : ℂ) * F k (x a) (x b)) =
            (((R k) ^ d.toNat : ℂ) • Matrix.of fun a b : Fin n => F k (x a) (x b)) := rfl
        rw [hsm, Matrix.det_smul, Fintype.card_fin, ← pow_mul, Complex.ofReal_pow]
      have hsum_scale : (((R k) ^ (d.toNat * n) : ℝ)⁻¹ : ℂ) *
            ∑ x : Fin n → ↥(windowBox d (L k) (R k) ℓ 0),
              φ (fun a => qfPoint d (L k) (R k) ℓ (hRpos k) (x a)) *
                (Matrix.of fun a b : Fin n => ((R k) ^ d.toNat : ℂ) * F k (x a) (x b)).det =
          ∑ x : Fin n → ↥(windowBox d (L k) (R k) ℓ 0),
            φ (fun a => qfPoint d (L k) (R k) ℓ (hRpos k) (x a)) *
              (Matrix.of fun a b : Fin n => F k (x a) (x b)).det := by
        rw [Finset.sum_congr rfl fun x _ => by rw [hscale x, mul_left_comm], ← Finset.mul_sum, ← mul_assoc,
          ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero _ (hRpos k).ne'),
          Complex.ofReal_one, one_mul]
      rw [hsum_scale]
      -- Drop non-injective `x` since two equal rows give `det = 0`!
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → ↥(windowBox d (L k) (R k) ℓ 0) => Function.Injective x)]
      have hdup0 : ∑ x ∈ Finset.univ.filter (fun x : Fin n → ↥(windowBox d (L k) (R k) ℓ 0) => ¬Function.Injective x),
          φ (fun a => qfPoint d (L k) (R k) ℓ (hRpos k) (x a)) *
            (Matrix.of fun a b : Fin n => F k (x a) (x b)).det = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hni : ¬Function.Injective x := (Finset.mem_filter.mp hx).2
        unfold Function.Injective at hni; push Not at hni
        obtain ⟨a, b, hab, hne⟩ := hni
        have hdet0 : (Matrix.of fun i j : Fin n => F k (x i) (x j)).det = 0 :=
          Matrix.det_zero_of_row_eq hne (funext fun j => by
            change F k (x a) (x j) = F k (x b) (x j); rw [hab])
        rw [hdet0, mul_zero]
      rw [hdup0, add_zero]
      refine Finset.sum_bij (fun (e : Fin n ↪ _) _ => (e : Fin n → _))
        (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩)
        (fun e₁ _ e₂ _ h => Function.Embedding.ext (congrFun h))
        (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    simp_rw [hfull_sum]
    let ψ : (Fin n → Cube d.toNat ℓ) → ℂ := fun y =>
      φ y * (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det
    have hψ_cont : Continuous ψ := by
      refine hφ.mul ?_
      have hdet_eq : (fun y : Fin n → Cube d.toNat ℓ =>
          (Matrix.of fun a b : Fin n => fermiKernel d m (fun j => (y a).1 j - (y b).1 j)).det) =
          fun y => ∑ σ : Equiv.Perm (Fin n),
            (Equiv.Perm.sign σ : ℂ) * ∏ a : Fin n, fermiKernel d m (fun j => (y (σ a)).1 j - (y a).1 j) := by
        funext y; rw [Matrix.det_apply']; rfl
      rw [hdet_eq]
      refine continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_finsetProd _ fun a _ => ?_)
      have hval_cont : Continuous (Subtype.val : Cube d.toNat ℓ → (Fin d.toNat → ℝ)) := continuous_subtype_val
      have hsub_cont : Continuous (fun y : Fin n → Cube d.toNat ℓ =>
          fun j : Fin d.toNat => (y (σ a)).1 j - (y a).1 j) :=
        continuous_pi fun j =>
          ((continuous_apply j).comp (hval_cont.comp (continuous_apply (σ a)))).sub
          ((continuous_apply j).comp (hval_cont.comp (continuous_apply a)))
      exact (fermiKernel_continuous d hm).comp hsub_cont
    have hriem := riemann_sum_cube_tendsto d n hn ℓ hℓ L R hRpos hR hLR ψ hψ_cont
    -- Show the difference between the lattice-kernel sum and the continuum-kernel Riemann sum tends to `0`!
    have hdiff_zero : Tendsto (fun k =>
        (((R k) ^ (d.toNat * n) : ℝ)⁻¹ : ℂ) *
          ∑ x : Fin n → ↥(windowBox d (L k) (R k) ℓ 0),
            φ (fun a => qfPoint d (L k) (R k) ℓ (hRpos k) (x a)) *
              ((Matrix.of fun a b : Fin n => ((R k) ^ d.toNat : ℂ) * F k (x a) (x b)).det -
               (Matrix.of fun a b : Fin n => fermiKernel d m (fun j =>
                 (qfPoint d (L k) (R k) ℓ (hRpos k) (x a)).1 j -
                 (qfPoint d (L k) (R k) ℓ (hRpos k) (x b)).1 j)).det)) atTop (𝓝 0) := by
      haveI : CompactSpace (Cube d.toNat ℓ) := cube_compact d.toNat ℓ
      haveI : CompactSpace (Fin n → Cube d.toNat ℓ) := Pi.compactSpace
      obtain ⟨Mφ, hMφ⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
      let Mφ' : ℝ := max Mφ 0
      have hMφ_bd : ∀ y, ‖φ y‖ ≤ Mφ' := fun y => (hMφ y (Set.mem_univ y)).trans (le_max_left _ _)
      -- Entry bound `B_ker = max 1 (fermiDensity d m + 1)`
      let B_ker : ℝ := max 1 (fermiDensity d m + 1)
      have hB_pos : 0 < B_ker := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hker_le : ∀ z : Fin d.toNat → ℝ, ‖fermiKernel d m z‖ ≤ fermiDensity d m := fun z => by
        unfold fermiKernel
        calc ‖∫ p : Mom d.toNat, _ ∂(HubbardPlane.momMeasure d.toNat)‖
            ≤ ∫ p : Mom d.toNat, ‖if ‖p‖ ^ 2 < m then Complex.exp (Complex.I * ((∑ j : Fin d.toNat, p j * z j : ℝ) : ℂ)) else 0‖
                ∂(HubbardPlane.momMeasure d.toNat) := norm_integral_le_integral_norm _
          _ = ∫ p : Mom d.toNat, (if ‖p‖ ^ 2 < m then (1 : ℝ) else 0) ∂(HubbardPlane.momMeasure d.toNat) := by
              refine integral_congr_ae (Eventually.of_forall fun p => ?_)
              dsimp only
              by_cases hp : ‖p‖ ^ 2 < m
              · rw [ite_eq_left hp, ite_eq_left hp, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
              · simp [hp]
          _ = fermiDensity d m := momMeasure_ball_eq_fermiDensity d hm
      have hnorm_tend : Tendsto (fun k =>
          Mφ' * (ℓ + 1) ^ (d.toNat * n) * (B_ker ^ n * (Nat.factorial n : ℝ) * (n : ℝ)) *
            ((R k) ^ d.toNat * fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)) - fermiDensity d m))
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun k => (R k) ^ d.toNat * fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)) - fermiDensity d m)
            atTop (𝓝 0) := by
          simpa using hrho.sub (tendsto_const_nhds (x := fermiDensity d m))
        simpa using h0.const_mul (Mφ' * (ℓ + 1) ^ (d.toNat * n) * (B_ker ^ n * (Nat.factorial n : ℝ) * (n : ℝ)))
      refine squeeze_zero_norm' ?_ hnorm_tend
      filter_upwards [hR.eventually_gt_atTop (max 1 (Real.sqrt m / Real.pi + 1)),
        hLR.eventually_gt_atTop (ℓ + 2),
        hrho.eventually (gt_mem_nhds (by linarith : fermiDensity d m < fermiDensity d m + 1))] with k hRk_gt hLRk hrho_lt
      have hRk : 0 < R k := hRpos k
      have hRk1 : 1 < R k := lt_of_le_of_lt (le_max_left _ _) hRk_gt
      have hmR : m < (Real.pi * R k) ^ 2 := by
        have h1 : Real.sqrt m / Real.pi < R k := by
          have := lt_of_le_of_lt (le_max_right _ _) hRk_gt; linarith
        have h2 : Real.sqrt m < Real.pi * R k := by rwa [div_lt_iff₀ Real.pi_pos, mul_comm] at h1
        calc m = (Real.sqrt m) ^ 2 := (Real.sq_sqrt hm.le).symm
          _ < (Real.pi * R k) ^ 2 := pow_lt_pow_left₀ h2 (Real.sqrt_nonneg m) two_ne_zero
      have happrox := fermiMat_uniform_approx d (hn₀ k) (hs₀ k) hm hRk hmR
      have hF_le : ∀ x y : ↥(windowBox d (L k) (R k) ℓ 0), ‖((R k) ^ d.toNat : ℂ) * F k x y‖ ≤ B_ker := fun x y => by
        rw [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hRk.le]
        have hF_bd : ‖F k x y‖ ≤ fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)) := by
          unfold F fermiMat fermiRho
          simp only [Matrix.of_apply]
          calc ‖∫ p : TorMom d.toNat, _‖
              ≤ ∫ p : TorMom d.toNat, ‖(UnitAddTorus.mFourier _ p : ℂ) * ((fermiInd d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)) p : ℝ) : ℂ)‖ :=
                norm_integral_le_integral_norm _
            _ = ∫ p : TorMom d.toNat, fermiInd d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)) p := by
                refine integral_congr_ae (Eventually.of_forall fun p => ?_)
                dsimp only
                rw [norm_mul, mF_norm', one_mul, Complex.norm_real, Real.norm_of_nonneg (fermiInd_bounds d _ _ _ p).1]
        calc (R k) ^ d.toNat * ‖F k x y‖
            ≤ (R k) ^ d.toNat * fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)) :=
              mul_le_mul_of_nonneg_left hF_bd (pow_nonneg hRk.le _)
          _ ≤ fermiDensity d m + 1 := hrho_lt.le
          _ ≤ B_ker := le_max_right _ _
      have hK_le : ∀ z, ‖fermiKernel d m z‖ ≤ B_ker := fun z =>
        (hker_le z).trans (by linarith [le_max_right (1 : ℝ) (fermiDensity d m + 1)])
      -- Scale matrices by `B_ker⁻¹` to apply `det_sub_det_le`!
      have hdet_bd : ∀ x : Fin n → ↥(windowBox d (L k) (R k) ℓ 0),
          ‖(Matrix.of fun a b : Fin n => ((R k) ^ d.toNat : ℂ) * F k (x a) (x b)).det -
           (Matrix.of fun a b : Fin n => fermiKernel d m (fun j =>
             (qfPoint d (L k) (R k) ℓ hRk (x a)).1 j - (qfPoint d (L k) (R k) ℓ hRk (x b)).1 j)).det‖ ≤
          (B_ker ^ n * (Nat.factorial n : ℝ) * (n : ℝ)) *
            ((R k) ^ d.toNat * fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)) - fermiDensity d m) := fun x => by
        let A₁ : Matrix (Fin n) (Fin n) ℂ :=
          ((B_ker⁻¹ : ℝ) : ℂ) • Matrix.of fun a b => ((R k) ^ d.toNat : ℂ) * F k (x a) (x b)
        let B₁ : Matrix (Fin n) (Fin n) ℂ :=
          ((B_ker⁻¹ : ℝ) : ℂ) • Matrix.of fun a b => fermiKernel d m (fun j =>
            (qfPoint d (L k) (R k) ℓ hRk (x a)).1 j - (qfPoint d (L k) (R k) ℓ hRk (x b)).1 j)
        have hA₁ : ∀ a b, ‖A₁ a b‖ ≤ 1 := fun a b => by
          have h1 : A₁ a b = ((B_ker⁻¹ : ℝ) : ℂ) * (((R k) ^ d.toNat : ℂ) * F k (x a) (x b)) := rfl
          rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le)]
          calc B_ker⁻¹ * ‖((R k) ^ d.toNat : ℂ) * F k (x a) (x b)‖
              ≤ B_ker⁻¹ * B_ker := mul_le_mul_of_nonneg_left (hF_le (x a) (x b)) (inv_nonneg.mpr hB_pos.le)
            _ = 1 := inv_mul_cancel₀ hB_pos.ne'
        have hB₁ : ∀ a b, ‖B₁ a b‖ ≤ 1 := fun a b => by
          simp only [B₁, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le)]
          calc B_ker⁻¹ * ‖fermiKernel d m _‖
              ≤ B_ker⁻¹ * B_ker := mul_le_mul_of_nonneg_left (hK_le _) (inv_nonneg.mpr hB_pos.le)
            _ = 1 := inv_mul_cancel₀ hB_pos.ne'
        have hAB₁ := det_sub_det_le A₁ B₁ hA₁ hB₁
          (B_ker⁻¹ * ((R k) ^ d.toNat * fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)) - fermiDensity d m))
          (mul_nonneg (inv_nonneg.mpr hB_pos.le) happrox.1) fun a b => by
            simp only [A₁, B₁, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← mul_sub, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le)]
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hB_pos.le)
            have hz_eq : (fun j : Fin d.toNat => (qfPoint d (L k) (R k) ℓ hRk (x a)).1 j -
                (qfPoint d (L k) (R k) ℓ hRk (x b)).1 j) =
                (fun j : Fin d.toNat => ((torusCoord ((x a).1 j) - torusCoord ((x b).1 j) : ℤ) : ℝ) / R k) := by
              funext j; simp only [qfPoint, Int.cast_sub, sub_div]
            rw [hz_eq]
            exact happrox.2 (fun j => torusCoord ((x a).1 j) - torusCoord ((x b).1 j))
        have hdet_scale : (Matrix.of fun a b : Fin n => ((R k) ^ d.toNat : ℂ) * F k (x a) (x b)).det -
            (Matrix.of fun a b : Fin n => fermiKernel d m (fun j =>
              (qfPoint d (L k) (R k) ℓ hRk (x a)).1 j - (qfPoint d (L k) (R k) ℓ hRk (x b)).1 j)).det =
            ((B_ker ^ n : ℝ) : ℂ) * (A₁.det - B₁.det) := by
          dsimp only [A₁, B₁]
          rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, ← mul_sub, ← mul_assoc,
            ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← mul_pow,
            mul_inv_cancel₀ hB_pos.ne', one_pow, Complex.ofReal_one, one_mul]
        rw [hdet_scale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hB_pos.le n)]
        calc B_ker ^ n * ‖A₁.det - B₁.det‖
            ≤ B_ker ^ n * ((Nat.factorial n : ℝ) * (n : ℝ) *
                (B_ker⁻¹ * ((R k) ^ d.toNat * fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)) - fermiDensity d m))) :=
              mul_le_mul_of_nonneg_left hAB₁ (pow_nonneg hB_pos.le n)
          _ ≤ B_ker ^ n * ((Nat.factorial n : ℝ) * (n : ℝ) *
                (1 * ((R k) ^ d.toNat * fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)) - fermiDensity d m))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (le_max_left _ _)) happrox.1) (by positivity))
                (pow_nonneg hB_pos.le n)
          _ = _ := by ring
      have hcard_bd : (((windowBox d (L k) (R k) ℓ 0).card : ℝ) ^ n) * ((R k) ^ (d.toNat * n))⁻¹ ≤
          (ℓ + 1) ^ (d.toNat * n) := by
        have hbd := (windowBox_card_bounds d (L k) hRk.le hℓ.le 0).1
        calc (((windowBox d (L k) (R k) ℓ 0).card : ℝ) ^ n) * ((R k) ^ (d.toNat * n))⁻¹
            ≤ (((ℓ * R k + 1) ^ d.toNat) ^ n) * ((R k) ^ (d.toNat * n))⁻¹ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hbd n) (by positivity)
          _ = ((ℓ * R k + 1) / R k) ^ (d.toNat * n) := by rw [← pow_mul, div_pow, div_eq_mul_inv]
          _ ≤ (ℓ + 1) ^ (d.toNat * n) := by
              refine pow_le_pow_left₀ (by positivity) ?_ _
              rw [div_le_iff₀ hRk]; nlinarith
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hRk.le _)]
      calc ((R k) ^ (d.toNat * n))⁻¹ * ‖∑ x, _‖
          ≤ ((R k) ^ (d.toNat * n))⁻¹ * ∑ x : Fin n → ↥(windowBox d (L k) (R k) ℓ 0),
              Mφ' * ((B_ker ^ n * (Nat.factorial n : ℝ) * (n : ℝ)) *
                ((R k) ^ d.toNat * fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)) - fermiDensity d m)) := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)) (by positivity)
            rw [norm_mul]
            exact mul_le_mul (hMφ_bd _) (hdet_bd x) (norm_nonneg _) (le_max_right _ _)
        _ = ((((windowBox d (L k) (R k) ℓ 0).card : ℝ) ^ n) * ((R k) ^ (d.toNat * n))⁻¹) *
              (Mφ' * ((B_ker ^ n * (Nat.factorial n : ℝ) * (n : ℝ)) *
                ((R k) ^ d.toNat * fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)) - fermiDensity d m))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
              nsmul_eq_mul, Nat.cast_pow]; ring
        _ ≤ (ℓ + 1) ^ (d.toNat * n) *
              (Mφ' * ((B_ker ^ n * (Nat.factorial n : ℝ) * (n : ℝ)) *
                ((R k) ^ d.toNat * fermiRho d (n₀ k) (s₀ k) (m * (R k) ^ (-2 : ℤ)) - fermiDensity d m))) :=
            mul_le_mul_of_nonneg_right hcard_bd (mul_nonneg (le_max_right _ _) (mul_nonneg (by positivity) happrox.1))
        _ = _ := by ring
    -- Combine `hriem` and `hdiff_zero`!
    have hadd := hriem.add hdiff_zero
    rw [add_zero] at hadd
    refine hadd.congr fun k => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [ψ]; ring

end FermiDPP

/-! ### Module 4A: Coupled Torus Block Measurement (Preserving Holes, `S_x · S_y`, and `1_A S_x · S_y`) -/

section CoupledMeasurement

open HubbardCoexistence.Phys HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure

private lemma sing_comm_sing_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {x y u v : V} (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    Commute (sing x y : Amp V →L[ℂ] Amp V) (sing u v : Amp V →L[ℂ] Amp V) := by
  have hswap : ∀ η : TJConf V, swapAt x y (swapAt u v η) = swapAt u v (swapAt x y η) := fun η => by
    funext z
    by_cases hzx : z = x
    · subst hzx; rw [sw_left, sw_other hxu hxv, sw_left, sw_other hyu hyv]
    by_cases hzy : z = y
    · subst hzy; rw [sw_right, sw_other hyu hyv, sw_right, sw_other hxu hxv]
    by_cases hzu : z = u
    · subst hzu; rw [sw_other hzx hzy, sw_left, sw_left, sw_other hxv.symm hyv.symm]
    by_cases hzv : z = v
    · subst hzv; rw [sw_other hzx hzy, sw_right, sw_right, sw_other hxu.symm hyu.symm]
    rw [sw_other hzx hzy, sw_other hzu hzv, sw_other hzu hzv, sw_other hzx hzy]
  ext φ η
  change sing x y (sing u v φ) η = sing u v (sing x y φ) η
  rw [sing_apply, sing_apply, sing_apply, sing_apply]
  have h1 : swapAt u v η x = η x := sw_other hxu hxv η
  have h2 : swapAt u v η y = η y := sw_other hyu hyv η
  have h3 : swapAt x y η u = η u := sw_other hxu.symm hyu.symm η
  have h4 : swapAt x y η v = η v := sw_other hxv.symm hyv.symm η
  by_cases hxy : η x ≠ none ∧ η y ≠ none <;> by_cases huv : η u ≠ none ∧ η v ≠ none
  · rw [ite_eq_left hxy, ite_eq_left huv, sing_apply, sing_apply,
      h1, h2, h3, h4, ite_eq_left huv, ite_eq_left huv, ite_eq_left hxy, ite_eq_left hxy, hswap]
    ring
  · rw [ite_eq_left hxy, ite_eq_right huv, sing_apply, sing_apply, h3, h4, ite_eq_right huv, ite_eq_right huv]
    ring
  · rw [ite_eq_right hxy, ite_eq_left huv, sing_apply, sing_apply, h1, h2, ite_eq_right hxy, ite_eq_right hxy]
    ring
  · rw [ite_eq_right hxy, ite_eq_right huv]

private lemma sing_comm_away {d L : ℕ} [NeZero L] (x y : Site d L) (w : Site d L → Site d L → ℝ) :
    Commute (sing x y : Amp (Site d L) →L[ℂ] Amp (Site d L)) (exOp (awayWt {x, y} w)) := by
  refine Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ => ?_
  by_cases h : u ∈ ({x, y} : Finset (Site d L)) ∨ v ∈ ({x, y} : Finset (Site d L))
  · have e : (awayWt {x, y} w u v : ℂ) • (sing u v : Amp (Site d L) →L[ℂ] Amp (Site d L)) = 0 := by
      unfold awayWt; rw [ite_eq_left h, Complex.ofReal_zero]; ext φ η; exact zero_mul _
    rw [e]; exact Commute.zero_right _
  · push Not at h
    have h1 := Finset.mem_insert.not.mp h.1
    have h2 := Finset.mem_insert.not.mp h.2
    push Not at h1 h2
    exact (sing_comm_sing_of_disjoint (Ne.symm h1.1) (Ne.symm h2.1)
      (Ne.symm (Finset.mem_singleton.not.mp h1.2))
      (Ne.symm (Finset.mem_singleton.not.mp h2.2))).smul_right _

/-- **Coupled Torus Block Measurement (upgraded `torus_measurement`):**
Simultaneously preserves:
1. Exact hole-set distribution `∑ ω, ∑_{η : holes η = X} ‖Ψ ω η‖^2 = ∑_{η : holes η = X} ‖φ η‖^2`,
2. Kinetic energy, cell singlets, reading accuracy, and leak bound (identical to `torus_measurement`),
3. A uniform error bound for the singlet expectation after multiplying by any real function of the hole set bounded in absolute value by one. -/
private theorem coupled_torus_measurement (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (l q h : ℕ) (s : SignRule (Site d L)) (φ : TJConf (Site d L) → ℂ),
      1 ≤ l → 100 * l ≤ L → 1 ≤ q → SuppOn (fun η => (holes η).card = h) φ →
      ∃ (n : ℕ) (Ψ : Fin n → TJConf (Site d L) → ℂ) (r : Fin n → (Fin d → Fin (L + 1)) → ℝ),
        (∀ ω, SuppOn (fun η => (holes η).card = h) (Ψ ω)) ∧ (∀ ω i, 0 ≤ r ω i) ∧
        (∑ ω, nsq (Ψ ω)) = nsq φ ∧
        (∀ X : Finset (Site d L),
          ∑ ω, ∑ η : TJConf (Site d L), (if holes η = X then ‖Ψ ω η‖ ^ 2 else 0) =
            ∑ η : TJConf (Site d L), if holes η = X then ‖φ η‖ ^ 2 else 0) ∧
        (∑ ω, kin s (torusGraph d L) (Ψ ω)) ≤
          (Real.sqrt (kin s (torusGraph d L) φ) + C * q / (l : ℝ) ^ d * Real.sqrt (h * nsq φ)) ^ 2 ∧
        (∀ i, ∑ ω, cellSinglets l i (Ψ ω) = cellSinglets l i φ) ∧
        (∀ i, ∑ ω, |cellSinglets l i (Ψ ω) - r ω i * cellCard d L l i * nsq (Ψ ω)| ≤
          C / q * cellCard d L l i * nsq φ) ∧
        (∑ ω, ∑ x, vacProb x (Ψ ω) * r ω (torCell l x)) ≤
          C * (l : ℝ) ^ 2 * kin s (torusGraph d L) φ + C / q * (h * nsq φ) ∧
        (∀ (x y : Site d L) (c : Finset (Site d L) → ℝ), (∀ X, |c X| ≤ 1) →
          ‖∑ ω, ⟪sing x y (dia (fun η => c (holes η)) (WithLp.toLp 2 (Ψ ω))),
              dia (fun η => c (holes η)) (WithLp.toLp 2 (Ψ ω))⟫_ℂ -
            ⟪sing x y (dia (fun η => c (holes η)) (WithLp.toLp 2 φ)),
              dia (fun η => c (holes η)) (WithLp.toLp 2 φ)⟫_ℂ‖ ≤
            C * q / (l : ℝ) ^ d * nsq φ) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  obtain ⟨C₁, hC₁, hleak⟩ := sum_vac_torOp_le d hd
  refine ⟨16 * d + C₁, by positivity, fun L _ l q h s φ hl hlL hq hφ => ?_⟩
  set C : ℝ := 16 * d + C₁ with hC
  have hlL' : l ≤ L := by omega
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hN : 2 ≤ q + 1 := by omega
  have hNq : ((q + 1 : ℕ) : ℝ) ≤ 2 * q := by push_cast; linarith
  set A := torOp d L l with hA
  set Φ : Amp (Site d L) := WithLp.toLp 2 φ with hΦ
  have hnsq : nsq φ = ‖Φ‖ ^ 2 := (norm_sq_eq Φ).symm
  have hΦs : SuppOn (fun η => (holes η).card = h) fun η => Φ η := hφ
  have hsa : ∀ i, IsSelfAdjoint (A i) := torOp_selfAdjoint
  have hcm : ∀ i j, Commute (A i) (A j) := torOp_comm
  have hvA : ∀ (x : Site d L) i, Commute (vac x) (A i) := fun x i => vac_comm_exOp x _
  have h13 : (d : ℝ) * (13 / ((q + 1 : ℕ) : ℝ)) ≤ C / q := by
    have h1 : 13 / ((q + 1 : ℕ) : ℝ) ≤ 13 / q := by
      push_cast; exact div_le_div_of_nonneg_left (by norm_num) hq0 (by linarith)
    calc (d : ℝ) * (13 / ((q + 1 : ℕ) : ℝ)) ≤ d * (13 / q) := mul_le_mul_of_nonneg_left h1 hd0.le
      _ = 13 * d / q := by ring
      _ ≤ C / q := by gcongr; linarith
  let ε := (Fintype.equivFin ((Fin d → Fin (L + 1)) → ZMod (q + 1))).symm
  have hre : ∀ {M : Type} [AddCommMonoid M] (F : ((Fin d → Fin (L + 1)) → ZMod (q + 1)) → M),
      ∑ ω, F (ε ω) = ∑ ω, F ω := fun F => ε.sum_comp F
  have hcell : ∀ (i : Fin d → Fin (L + 1)) (χ : Amp (Site d L)),
      cellSinglets l i (fun η => χ η) = d * cellCard d L l i * (⟪χ, A i χ⟫_ℂ).re :=
    fun i χ => cellSinglets_eq hd1 i χ
  refine ⟨_, fun ω η => meas A (ε ω) Φ η, fun ω i => d * readAngle (ε ω i),
    fun ω => suppOn_meas (torWt d L l) (ε ω) hΦs, fun ω i => mul_nonneg hd0.le (readAngle_nonneg _),
    ?_, ?_, ?_, fun i => ?_, fun i => ?_, ?_, fun x y c hc => ?_⟩
  · rw [hre fun ω => nsq fun η => meas A ω Φ η, hnsq, ← sum_norm_meas (N := q + 1) hN hsa Φ]
    exact Finset.sum_congr rfl fun ω _ => (norm_sq_eq _).symm
  · intro X
    let P_X : Amp (Site d L) →L[ℂ] Amp (Site d L) := dia fun η => if holes η = X then 1 else 0
    have hcomm_X : ∀ i, Commute P_X (A i) := fun i =>
      dia_comm_exOp (holeFun_comp fun Y => if Y = X then 1 else 0) (torWt d L l i)
    have hnorm_PX : ∀ χ : Amp (Site d L),
        ∑ η : TJConf (Site d L), (if holes η = X then ‖χ η‖ ^ 2 else 0) = ‖P_X χ‖ ^ 2 := fun χ => by
      rw [norm_dia_sq]
      refine Finset.sum_congr rfl fun η _ => by by_cases hX : holes η = X <;> simp [hX]
    rw [hre fun ω => ∑ η, if holes η = X then ‖meas A ω Φ η‖ ^ 2 else 0]
    have h1 : ∀ ω : (Fin d → Fin (L + 1)) → ZMod (q + 1),
        ∑ η : TJConf (Site d L), (if holes η = X then ‖meas A ω Φ η‖ ^ 2 else 0) =
        ‖meas A ω (P_X Φ)‖ ^ 2 := fun ω => by
      rw [hnorm_PX (meas A ω Φ), commute_meas (N := q + 1) hcomm_X]
    simp_rw [h1, sum_norm_meas (N := q + 1) hN hsa (P_X Φ)]
    exact (hnorm_PX Φ).symm
  · rw [hre fun ω => kin s (torusGraph d L) fun η => meas A ω Φ η]
    refine (sum_kin_meas (s := s) (N := q + 1) (torus_degLe d L) hN (torWt d L l)
      (δ := 8 * ((q + 1 : ℕ) : ℝ) / (l : ℝ) ^ d) (by positivity)
      (fun a x y => gen_transport_le hd1 hl hlL' a x y) hΦs).trans ?_
    refine pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ?_) 2
    have e : (((2 * d : ℕ) : ℝ) / 2 * (h * ‖Φ‖ ^ 2)) = d * (h * nsq φ) := by
      rw [hnsq]; push_cast; ring
    have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hsq : Real.sqrt d ≤ d := by rw [Real.sqrt_le_left hd0.le]; nlinarith
    rw [e, Real.sqrt_mul hd0.le]
    calc 8 * ((q + 1 : ℕ) : ℝ) / (l : ℝ) ^ d * (Real.sqrt d * Real.sqrt (h * nsq φ))
        ≤ 8 * (2 * q) / (l : ℝ) ^ d * (d * Real.sqrt (h * nsq φ)) := by gcongr
      _ = 16 * d * q / (l : ℝ) ^ d * Real.sqrt (h * nsq φ) := by ring
      _ ≤ C * q / (l : ℝ) ^ d * Real.sqrt (h * nsq φ) := by gcongr; linarith
  · rw [hre fun ω => cellSinglets l i fun η => meas A ω Φ η]
    have h1 := congrArg Complex.re (sum_inner_meas_comm (N := q + 1) hN hsa (hcm i) Φ)
    rw [Complex.re_sum] at h1
    have h2 : ∀ χ : Amp (Site d L), (⟪A i χ, χ⟫_ℂ).re = (⟪χ, A i χ⟫_ℂ).re := fun χ => by
      rw [← inner_conj_symm, Complex.conj_re]
    simp_rw [h2] at h1
    change _ = cellSinglets l i fun η => Φ η
    simp_rw [hcell]; rw [← Finset.mul_sum, h1]
  · rw [hre fun ω => |cellSinglets l i (fun η => meas A ω Φ η) -
      d * readAngle (ω i) * cellCard d L l i * nsq (fun η => meas A ω Φ η)|]
    have h1 := sum_expect_err (N := q + 1) hN hsa hcm i (torOp_nonneg i) (torOp_le_one i) Φ
    have h2 : ∀ ω : (Fin d → Fin (L + 1)) → ZMod (q + 1),
        |cellSinglets l i (fun η => meas A ω Φ η) -
          d * readAngle (ω i) * cellCard d L l i * nsq (fun η => meas A ω Φ η)| =
        d * cellCard d L l i *
          |(⟪meas A ω Φ, A i (meas A ω Φ)⟫_ℂ).re - readAngle (ω i) * ‖meas A ω Φ‖ ^ 2| := fun ω => by
      have h3 : nsq (fun η => meas A ω Φ η) = ‖meas A ω Φ‖ ^ 2 := (norm_sq_eq _).symm
      rw [hcell, h3, ← abs_of_nonneg (by positivity : (0 : ℝ) ≤ d * cellCard d L l i), ← abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ d * cellCard d L l i)]
      congr 1; ring
    simp_rw [h2]; rw [← Finset.mul_sum, hnsq]
    calc _ ≤ d * cellCard d L l i * (13 / ((q + 1 : ℕ) : ℝ) * ‖Φ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (d * (13 / ((q + 1 : ℕ) : ℝ))) * (cellCard d L l i * ‖Φ‖ ^ 2) := by ring
      _ ≤ C / q * (cellCard d L l i * ‖Φ‖ ^ 2) := mul_le_mul_of_nonneg_right h13 (by positivity)
      _ = _ := by ring
  · rw [hre fun ω => ∑ x, vacProb x (fun η => meas A ω Φ η) * (d * readAngle (ω (torCell l x))),
      Finset.sum_comm]
    have h1 : ∀ x : Site d L, ∑ ω : (Fin d → Fin (L + 1)) → ZMod (q + 1),
        vacProb x (fun η => meas A ω Φ η) * (d * readAngle (ω (torCell l x))) ≤
        d * (⟪vac x Φ, A (torCell l x) (vac x Φ)⟫_ℂ).re + C / q * ‖vac x Φ‖ ^ 2 := fun x => by
      have e : ∀ ω : (Fin d → Fin (L + 1)) → ZMod (q + 1),
          vacProb x (fun η => meas A ω Φ η) * (d * readAngle (ω (torCell l x))) =
            d * (readAngle (ω (torCell l x)) * ‖meas A ω (vac x Φ)‖ ^ 2) := fun ω => by
        rw [vacProb_eq, commute_meas (hvA x)]; ring
      simp_rw [e]; rw [← Finset.mul_sum]
      have h2 := (abs_le.mp (reading_mean (N := q + 1) hN hsa hcm (torCell l x)
        (torOp_nonneg _) (torOp_le_one _) (vac x Φ))).2
      have h3 := mul_le_mul_of_nonneg_left h2 hd0.le
      have h4 := mul_le_mul_of_nonneg_right h13 (sq_nonneg ‖vac x Φ‖)
      linarith
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum (s := Finset.univ) (a := C / (q : ℝ)),
      sum_vac_card hΦs, hnsq]
    refine add_le_add ((hleak L l s Φ hl hlL).trans ?_) le_rfl
    have hk : 0 ≤ kin s (torusGraph d L) φ := Plaquette.kin_nonneg s φ
    change C₁ * (l : ℝ) ^ 2 * kin s (torusGraph d L) φ ≤ _
    gcongr; linarith
  · let P_c : Amp (Site d L) →L[ℂ] Amp (Site d L) := dia fun η => c (holes η)
    have hcomm_c : ∀ i, Commute P_c (A i) := fun i => dia_comm_exOp (holeFun_comp c) (torWt d L l i)
    have hPΦ_norm : ‖P_c Φ‖ ^ 2 ≤ nsq φ := by
      rw [norm_dia_sq]
      refine (Finset.sum_le_sum fun η _ => ?_).trans (le_of_eq rfl)
      have hc2 : (c (holes η)) ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hc (holes η)) 2
        rwa [sq_abs, one_pow] at this
      exact (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)).trans (by rw [one_mul])
    have hcomm_apply : ∀ ω : (Fin d → Fin (L + 1)) → ZMod (q + 1),
        P_c (WithLp.toLp 2 (fun η => meas A ω Φ η)) = meas A ω (P_c Φ) := fun ω =>
      commute_meas (N := q + 1) hcomm_c ω Φ
    rw [hre fun ω => ⟪sing x y (P_c (WithLp.toLp 2 (fun η => meas A ω Φ η))),
      P_c (WithLp.toLp 2 (fun η => meas A ω Φ η))⟫_ℂ]
    simp_rw [hcomm_apply]
    have hcard_le : (({x, y} : Finset (Site d L)).card : ℝ) ≤ 2 := by
      have : ({x, y} : Finset (Site d L)).card ≤ 2 := Finset.card_le_two
      exact_mod_cast this
    have hK : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (1 / (2 * d * (l : ℝ) ^ d)) := by positivity
    refine (norm_sum_inner_meas_sub_le (N := q + 1) hN hsa (norm_sing_le x y)
      (ε := 2 * (({x, y} : Finset (Site d L)).card : ℝ) *
        (((2 * d : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) * (1 / (2 * d * (l : ℝ) ^ d))))) (fun a => ?_)
      (P_c Φ)).trans ?_
    · refine ⟨_, exOp_selfAdjoint _, sing_comm_away x y (genWt l a), ?_⟩
      rw [hA, gen_eq]
      exact norm_sub_away_le (torusGraph d L) (torus_degLe d L) hK (genWt_nonneg a)
        (genWt_le hd1 hl hlL' a) (genWt_zero a) {x, y}
    · refine (mul_le_mul_of_nonneg_left hPΦ_norm (by positivity)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc 2 * (2 * (({x, y} : Finset (Site d L)).card : ℝ) *
            (((2 * d : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) * (1 / (2 * d * (l : ℝ) ^ d)))))
          = 4 * (({x, y} : Finset (Site d L)).card : ℝ) * ((q + 1 : ℕ) : ℝ) / (l : ℝ) ^ d := by
            push_cast; field_simp; ring
        _ ≤ 4 * 2 * (2 * q) / (l : ℝ) ^ d := by gcongr
        _ = 16 * q / (l : ℝ) ^ d := by ring
        _ ≤ C * q / (l : ℝ) ^ d := by
            have h16 : (16 : ℝ) ≤ C := by
              have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
              linarith
            gcongr

end CoupledMeasurement

end HubbardFerro.Assembly
