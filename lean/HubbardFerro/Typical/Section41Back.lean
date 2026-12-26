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

import all HubbardFerro.Typical.Section41Front
import all HubbardFerro.Typical.Section41Mid

/-!
# Section 4.1 Back Helpers (Single-Amplitude Assembly and Ensemble Bounds)
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Assembly

open Filter Topology MeasureTheory HubbardCoexistence HubbardDoping
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ENNReal

/-! ## Module 5B Part 2: Single-Amplitude Volume, Outside Holes, Hole Law, and Spin Lower Bound -/

section TypicalWindowsAssembly

open HubbardCoexistence.Phys HubbardCoexistence.Phys.Measurement HubbardDoping.Spin HubbardDoping.Body
  HubbardFerro.Excess HubbardTexture
open scoped Matrix ComplexConjugate

private lemma sqrt_mul_le_amgm {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    Real.sqrt a * Real.sqrt b ≤ t * a + b / (4 * t) := by
  have hsq : 0 ≤ (2 * t * Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  have h1 : 4 * t * (Real.sqrt a * Real.sqrt b) ≤ 4 * t ^ 2 * a + b := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have h4t : 0 < 4 * t := by positivity
  rw [show t * a + b / (4 * t) = (4 * t ^ 2 * a + b) / (4 * t) by field_simp]
  exact (le_div_iff₀ h4t).mpr (by linarith)

private lemma sqrt_le_amgm {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    Real.sqrt a ≤ t + a / (4 * t) := by
  have h := sqrt_mul_le_amgm zero_le_one ha ht
  simpa using h

private lemma sum_insert_eq_sum_mem {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (g : Finset V → ℝ) :
    (∑ Y : Finset V, if x ∈ Y then 0 else g (insert x Y)) =
      ∑ X : Finset V, if x ∈ X then g X else 0 := by
  have h1 : (∑ Y : Finset V, if x ∈ Y then 0 else g (insert x Y)) =
      ∑ Y ∈ Finset.univ.filter (fun Y : Finset V => x ∉ Y), g (insert x Y) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun Y _ => by by_cases h : x ∈ Y <;> simp [h]
  rw [h1, ← Finset.sum_filter (p := fun X => x ∈ X)]
  refine Finset.sum_nbij' (fun Y => insert x Y) (fun X => X.erase x) ?_ ?_ ?_ ?_ ?_
  · intro Y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self x Y⟩
  · intro X _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase x X⟩
  · intro Y hY; exact Finset.erase_insert (Finset.mem_filter.mp hY).2
  · intro X hX; exact Finset.insert_erase (Finset.mem_filter.mp hX).2
  · intro _ _; rfl

private lemma orbSign_isSignRule (d : Dim) (L : ℕ) [NeZero L] :
    IsSignRule (orbSign (ι := Site d.toNat L)) := by
  constructor
  · intro z x; unfold orbSign; split_ifs <;> norm_num
  · intro z x hzx
    unfold orbSign
    have hne : Fintype.equivFin (Site d.toNat L) z ≠ Fintype.equivFin (Site d.toNat L) x :=
      fun h => hzx ((Fintype.equivFin _).injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt]; norm_num
    · rw [ite_eq_left hgt, ite_eq_right (not_lt.mpr hgt.le)]

private lemma amp_orbSign_eq_annihilate {V : Type*} [Fintype V] [DecidableEq V]
    (ψ : Fock V) (Y : Finset V) (x : V) :
    amp orbSign (fun S => ψ S) Y x = annihilate x ψ Y := by
  unfold amp annihilate jwSign
  simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, smul_eq_mul]

private lemma trace_pureOp' {V : Type*} [Fintype V] [DecidableEq V]
    (A : Module.End ℂ (Fock V)) (ψ : Fock V) :
    LinearMap.trace ℂ (Fock V) (A * pureOp ψ) = ⟪ψ, A ψ⟫_ℂ := by
  let b := EuclideanSpace.basisFun (Finset V) ℂ
  rw [LinearMap.trace_eq_sum_inner _ b]
  have h : ∀ S : Finset V, ⟪b S, (A * pureOp ψ) (b S)⟫_ℂ = ⟪ψ, b S⟫_ℂ * ⟪b S, A ψ⟫_ℂ := fun S => by
    rw [Module.End.mul_apply]; change ⟪b S, A (⟪ψ, b S⟫_ℂ • ψ)⟫_ℂ = _; rw [map_smul, inner_smul_right]
  simp_rw [h]; exact b.sum_inner_mul_inner ψ (A ψ)

private lemma dummy_holeVec' {V : Type} [Fintype V] [DecidableEq V]
    (φ : TJConf V → ℂ) (X : Finset V) : Dummy X (holeVec φ X) := fun σ ⟨x, hxX, hσx⟩ => by
  rw [holeVec_eq]; exact ite_eq_right fun h => hσx (h x hxX)

private lemma sqn_holeVec_eq_sum' {V : Type} [Fintype V] [DecidableEq V]
    (φ : TJConf V → ℂ) (X : Finset V) :
    sqn (holeVec φ X) = ∑ η ∈ Finset.univ.filter (fun η : TJConf V => holes η = X), ‖φ η‖ ^ 2 := by
  unfold sqn
  have h1 : (∑ σ : Cfg V, ‖holeVec φ X σ‖ ^ 2) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Cfg V => ∀ z ∈ X, σ z = 0), ‖φ (mkConf X σ)‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [holeVec_eq]; split_ifs <;> simp
  rw [h1]
  refine Finset.sum_nbij' (fun σ => mkConf X σ) (fun η z => match η z with | none => 0 | some s => s) ?_ ?_ ?_ ?_ ?_
  · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, holes_mkConf X σ⟩
  · intro η hη; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => ?_⟩
    have hηz : η z = none := by
      have hX : holes η = X := (Finset.mem_filter.mp hη).2
      have : z ∈ holes η := hX.symm ▸ hz
      simpa [holes] using this
    simp [hηz]
  · intro σ hσ; funext z
    have h0 := (Finset.mem_filter.mp hσ).2
    by_cases hz : z ∈ X
    · simp [mkConf, hz, h0 z hz]
    · simp [mkConf, hz]
  · intro η hη; funext z
    have hX : holes η = X := (Finset.mem_filter.mp hη).2
    by_cases hz : z ∈ X
    · have hηz : η z = none := by
        have : z ∈ holes η := hX.symm ▸ hz; simpa [holes] using this
      simp [mkConf, hz, hηz]
    · have hηz : η z ≠ none := fun h => hz (hX ▸ by simp [holes, h])
      cases h : η z with
      | none => exact absurd h hηz
      | some s => simp [mkConf, hz, h]
  · intro _ _; rfl

private lemma oneRDM_pureOp_eq_amp {V : Type*} [Fintype V] [DecidableEq V]
    (ψ : Fock V) (x y : V) :
    oneRDM (pureOp ψ) x y =
      ∑ Y : Finset V, amp orbSign (fun S => ψ S) Y x * star (amp orbSign (fun S => ψ S) Y y) := by
  unfold oneRDM
  rw [Matrix.of_apply, trace_pureOp', Module.End.mul_apply, create, LinearMap.adjoint_inner_right,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [RCLike.inner_apply, Complex.star_def, amp_orbSign_eq_annihilate, amp_orbSign_eq_annihilate]

private lemma modeCreProd_card_shift {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℕ) (a : Fin p → (V → ℂ)) (k : ℕ) (φ : Fock V)
    (hφ : ∀ S : Finset V, S.card ≠ k → φ S = 0) :
    ∀ S : Finset V, S.card ≠ k + p → modeCreProd a φ S = 0 := by
  induction p generalizing k φ with
  | zero =>
    intro S hS
    change φ S = 0
    exact hφ S (by simpa using hS)
  | succ p ih =>
    intro S hS
    change modeCre (a 0) (modeCreProd (fun i => a i.succ) φ) S = 0
    have hprev := ih (fun i => a i.succ) k φ hφ
    unfold modeCre
    rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [LinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, create_apply']
    split_ifs with hxS
    · have hne : (S.erase x).card ≠ k + p := by
        rw [Finset.card_erase_of_mem hxS]
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hxS⟩
        omega
      rw [hprev _ hne, mul_zero, mul_zero]
    · rw [mul_zero]

private lemma modeAnnProdRev_card_shift {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (b : Fin q → (V → ℂ)) (k : ℕ) (φ : Fock V)
    (hφ : ∀ S : Finset V, S.card ≠ k → φ S = 0) :
    ∀ S : Finset V, S.card + q ≠ k → modeAnnProdRev b φ S = 0 := by
  induction q generalizing k φ with
  | zero =>
    intro S hS
    change φ S = 0
    exact hφ S (by simpa using hS)
  | succ q ih =>
    intro S hS
    change modeAnnProdRev (fun i => b i.succ) (modeAnn (b 0) φ) S = 0
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : modeAnn (b 0) φ = 0 := by
        ext T; unfold modeAnn
        rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [LinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        have hann : (annihilate x φ) T = 0 := by
          unfold annihilate; simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
          split_ifs with hxT
          · rfl
          · have hne : (insert x T).card ≠ 0 := by
              rw [Finset.card_insert_of_notMem hxT]; omega
            rw [hφ _ hne, mul_zero]
        rw [hann, mul_zero]
      rw [h0, map_zero]; rfl
    · have hann_supp : ∀ T : Finset V, T.card ≠ k - 1 → modeAnn (b 0) φ T = 0 := fun T hT => by
        unfold modeAnn
        rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [LinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        have hann : (annihilate x φ) T = 0 := by
          unfold annihilate; simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
          split_ifs with hxT
          · rfl
          · have hne : (insert x T).card ≠ k := by
              rw [Finset.card_insert_of_notMem hxT]; omega
            rw [hφ _ hne, mul_zero]
        rw [hann, mul_zero]
      exact ih (fun i => b i.succ) (k - 1) (modeAnn (b 0) φ) hann_supp S (by omega)

private lemma pureOp_numberConserving {V : Type*} [Fintype V] [DecidableEq V]
    (h : ℕ) (ψ : Fock V) (hψ : ∀ S : Finset V, S.card ≠ h → ψ S = 0) :
    ∀ {p q : ℕ}, p ≠ q → ∀ (a : Fin p → (V → ℂ)) (b : Fin q → (V → ℂ)),
      LinearMap.trace ℂ (Fock V) (modeCreProd a * modeAnnProdRev b * pureOp ψ) = 0 := by
  intro p q hpq a b
  rw [trace_pureOp', Module.End.mul_apply, PiLp.inner_apply]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : S.card = h
  · by_cases hq : q ≤ h
    · have h1 : ∀ T : Finset V, T.card ≠ h - q → modeAnnProdRev b ψ T = 0 := fun T hT =>
        modeAnnProdRev_card_shift q b h ψ hψ T (by omega)
      have h2 := modeCreProd_card_shift p a (h - q) (modeAnnProdRev b ψ) h1 S (by omega)
      rw [h2, inner_zero_right]
    · have h0 : modeAnnProdRev b ψ = 0 := by
        ext T; exact modeAnnProdRev_card_shift q b h ψ hψ T (by omega)
      rw [h0, map_zero]; simp
  · rw [hψ S hS, inner_zero_left]

private lemma gauge_phase_pureOp {V : Type*} [Fintype V] [DecidableEq V]
    (ψ : Fock V) (u : V → ℂ) (hu : ∀ x, ‖u x‖ = 1) :
    let ψ' : Fock V := WithLp.toLp 2 fun S => (∏ x ∈ S, u x) * ψ S
    (∀ S : Finset V, basisProb (pureOp ψ') S = basisProb (pureOp ψ) S) ∧
    (∀ h : ℕ, (∀ S : Finset V, S.card ≠ h → ψ S = 0) →
      ∀ S : Finset V, S.card ≠ h → ψ' S = 0) ∧
    (LinearMap.trace ℂ (Fock V) (pureOp ψ') = LinearMap.trace ℂ (Fock V) (pureOp ψ)) ∧
    (∀ x y : V, oneRDM (pureOp ψ') x y = u x * star (u y) * oneRDM (pureOp ψ) x y) := by
  intro ψ'
  have hprod_norm : ∀ S : Finset V, ‖∏ x ∈ S, u x‖ = 1 := fun S => by
    rw [norm_prod, Finset.prod_eq_one fun x _ => hu x]
  have hprod_mul_star : ∀ S : Finset V, (∏ x ∈ S, u x) * star (∏ x ∈ S, u x) = 1 := fun S => by
    rw [Complex.star_def, Complex.mul_conj', hprod_norm S]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S
    unfold basisProb pureOp
    simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_smul_right]
    have hinner : ∀ φ : Fock V, ⟪EuclideanSpace.single S (1 : ℂ), φ⟫_ℂ = φ S := fun φ => by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    have hinnerL : ∀ φ : Fock V, ⟪φ, EuclideanSpace.single S (1 : ℂ)⟫_ℂ = star (φ S) := fun φ => by
      rw [← inner_conj_symm, hinner, Complex.star_def]
    rw [hinner, hinner, hinnerL, hinnerL, mul_comm (star (ψ' S)), mul_comm (star (ψ S))]
    change (((∏ x ∈ S, u x) * ψ S) * star ((∏ x ∈ S, u x) * ψ S)).re = (ψ S * star (ψ S)).re
    rw [star_mul]
    have heq : (∏ x ∈ S, u x) * ψ S * (star (ψ S) * star (∏ x ∈ S, u x)) =
        ((∏ x ∈ S, u x) * star (∏ x ∈ S, u x)) * (ψ S * star (ψ S)) := by ring
    rw [heq, hprod_mul_star, one_mul]
  · intro h hsupp S hS
    change (∏ x ∈ S, u x) * ψ S = 0
    rw [hsupp S hS, mul_zero]
  · rw [← one_mul (pureOp ψ'), ← one_mul (pureOp ψ), trace_pureOp', trace_pureOp']
    simp only [Module.End.one_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    change ⟪((∏ x ∈ S, u x) * ψ S), ((∏ x ∈ S, u x) * ψ S)⟫_ℂ = ⟪ψ S, ψ S⟫_ℂ
    rw [RCLike.inner_apply, RCLike.inner_apply, map_mul, ← Complex.star_def]
    have heq : (∏ x ∈ S, u x) * ψ S * (star (∏ x ∈ S, u x) * star (ψ S)) =
        ((∏ x ∈ S, u x) * star (∏ x ∈ S, u x)) * (ψ S * star (ψ S)) := by ring
    rw [heq, hprod_mul_star, one_mul]
  · intro x y
    rw [oneRDM_pureOp_eq_amp, oneRDM_pureOp_eq_amp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    have hamp : ∀ a : V, amp orbSign (fun S => ψ' S) Y a =
        u a * (∏ z ∈ Y, u z) * amp orbSign (fun S => ψ S) Y a := fun a => by
      unfold amp; split_ifs with haY
      · ring
      · change ((∏ z ∈ Y, orbSign z a : ℝ) : ℂ) * ((∏ z ∈ insert a Y, u z) * ψ (insert a Y)) =
          u a * (∏ z ∈ Y, u z) * (((∏ z ∈ Y, orbSign z a : ℝ) : ℂ) * ψ (insert a Y))
        rw [Finset.prod_insert haY]; ring
    rw [hamp x, hamp y, star_mul', star_mul']
    linear_combination (u x * star (u y) *
      (amp orbSign (fun S => ψ S) Y x * star (amp orbSign (fun S => ψ S) Y y))) * hprod_mul_star Y

private lemma windowHoleConfig_eq_qfConfig (d : Dim) (L : ℕ) [NeZero L] (R ℓ : ℝ) (hR : 0 < R)
    (x : Site d.toNat L) (S : Finset (Site d.toNat L × Fin 2)) :
    let X : Finset (Site d.toNat L) := Finset.univ.filter fun y => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S
    windowHoleConfig d L R ℓ hR x S =
      qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥(windowBox d L R ℓ 0) => x + y.1 ∈ X) := by
  intro X
  let H := windowEmptySites d L R ℓ x S
  let T : Finset ↥(windowBox d L R ℓ 0) := Finset.univ.filter fun y => x + y.1 ∈ X
  have hmemT : ∀ z : ↥H, z.1 - x ∈ windowBox d L R ℓ 0 := fun z => by
    have hzW := (Finset.mem_filter.mp z.2).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    have hbd := (Finset.mem_filter.mp hzW).2 j
    simpa [Pi.sub_apply] using hbd
  have hmemH : ∀ y : ↥T, x + y.1.1 ∈ H := fun y => by
    have hyX := (Finset.mem_filter.mp y.2).2
    have h01 := (Finset.mem_filter.mp hyX).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, h01⟩
    have hbd := (Finset.mem_filter.mp y.1.2).2 j
    simpa [Pi.add_apply] using hbd
  let eHT : ↥H ≃ ↥T :=
    { toFun := fun z => ⟨⟨z.1 - x, hmemT z⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [add_sub_cancel] using (Finset.mem_filter.mp z.2).2⟩⟩⟩
      invFun := fun y => ⟨x + y.1.1, hmemH y⟩
      left_inv := fun z => Subtype.ext (add_sub_cancel x z.1)
      right_inv := fun y => Subtype.ext (Subtype.ext (add_sub_cancel_left x y.1.1)) }
  have hcard : H.card = T.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr eHT
  have hgen : ∀ (m : ℕ) (hm : H.card = m) (e : ↥H ≃ Fin m)
      (p : Fin m → Cube d.toNat ℓ) (q : Fin H.card → Cube d.toNat ℓ),
      (∀ i : Fin H.card, p (e (H.equivFin.symm i)) = q i) →
      (⟨H.card, Quotient.mk (symSetoid (Cube d.toNat ℓ) H.card) q⟩ : PointConfig d.toNat ℓ) =
        ⟨m, Quotient.mk (symSetoid (Cube d.toNat ℓ) m) p⟩ := by
    intro m hm; subst hm; intro e p q hp
    congr 1; refine Quotient.sound ⟨(H.equivFin.symm.trans e).symm, funext fun i => ?_⟩
    rw [Function.comp_apply, ← hp]
    congr 1
    exact (H.equivFin.symm.trans e).apply_symm_apply i
  refine hgen T.card hcard (eHT.trans T.equivFin)
    (fun i => qfPoint d L R ℓ hR (T.equivFin.symm i).1) _ fun i => ?_
  refine Subtype.ext (funext fun j => ?_)
  dsimp only [qfPoint, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]; rfl

private lemma integral_holeProcessLaw_eq_sum_holeSetProb (d : Dim) (L : ℕ) [NeZero L]
    (R ℓ : ℝ) (hR : 0 < R) (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ _ ρ = 1)
    (F : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ) :
    ∫ ξ, F ξ ∂(holeProcessLaw d L R ℓ hR ρ hpos htr : Measure (PointConfig d.toNat ℓ)) =
      (torusSites d L : ℝ)⁻¹ * ∑ x : Site d.toNat L, ∑ X : Finset (Site d.toNat L),
        holeSetProb ρ X * F (qfConfig d L R ℓ hR
          (Finset.univ.filter fun y : ↥(windowBox d L R ℓ 0) => x + y.1 ∈ X)) := by
  have hNpos : (0 : ℝ) < (torusSites d L : ℝ) := by
    unfold torusSites; exact_mod_cast pow_pos (NeZero.pos L) d.toNat
  have hmeas_eq : (holeProcessLaw d L R ℓ hR ρ hpos htr : Measure (PointConfig d.toNat ℓ)) =
      ∑ p : Site d.toNat L × Finset (Site d.toNat L × Fin 2),
        ENNReal.ofReal (basisProb ρ p.2 / (torusSites d L : ℝ)) •
          Measure.dirac (windowHoleConfig d L R ℓ hR p.1 p.2) := by
    change (∑ x : Site d.toNat L, ∑ S : Finset (Site d.toNat L × Fin 2),
        ENNReal.ofReal (basisProb ρ S / (torusSites d L : ℝ)) •
          Measure.dirac (windowHoleConfig d L R ℓ hR x S)) = _
    rw [Fintype.sum_prod_type]
  rw [hmeas_eq, integral_finset_sum_dirac Finset.univ
    (fun p : Site d.toNat L × Finset (Site d.toNat L × Fin 2) => basisProb ρ p.2 / (torusSites d L : ℝ))
    (fun p _ => div_nonneg (basisProb_nonneg hpos p.2) hNpos.le)
    (fun p => windowHoleConfig d L R ℓ hR p.1 p.2) F F.continuous.stronglyMeasurable,
    Fintype.sum_prod_type]
  simp only [smul_eq_mul, div_eq_inv_mul, mul_assoc]
  simp_rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  let holeOf (S : Finset (Site d.toNat L × Fin 2)) : Finset (Site d.toNat L) :=
    Finset.univ.filter fun y => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Site d.toNat L × Fin 2))))
    (t := (Finset.univ : Finset (Finset (Site d.toNat L)))) (g := holeOf)
    (fun _ _ => Finset.mem_univ _)
    (fun S => basisProb ρ S * F (windowHoleConfig d L R ℓ hR x S))
  rw [← hfib]
  refine Finset.sum_congr rfl fun X _ => ?_
  have hinner : ∑ S ∈ Finset.univ.filter (fun S => holeOf S = X),
        basisProb ρ S * F (windowHoleConfig d L R ℓ hR x S) =
      (∑ S ∈ Finset.univ.filter (fun S => holeOf S = X), basisProb ρ S) *
        F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥(windowBox d L R ℓ 0) => x + y.1 ∈ X)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSX : holeOf S = X := (Finset.mem_filter.mp hS).2
    rw [windowHoleConfig_eq_qfConfig d L R ℓ hR x S, ← hSX]
  rw [hinner]; congr 1
  unfold holeSetProb
  rw [Finset.sum_filter]

private lemma integral_mixEmpty_eq {d : ℕ} {ℓ : ℝ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : ProbabilityMeasure (PointConfig d ℓ))
    (F : BoundedContinuousFunction (PointConfig d ℓ) ℝ) :
    ∫ ξ, F ξ ∂(mixEmpty p hp0 hp1 μ : Measure (PointConfig d ℓ)) =
      (1 - p) * F (emptyConfig d ℓ) + p * ∫ ξ, F ξ ∂(μ : Measure (PointConfig d ℓ)) := by
  have hint_d : Integrable F (Measure.dirac (emptyConfig d ℓ)) :=
    F.integrable (Measure.dirac (emptyConfig d ℓ))
  have hint_μ : Integrable F (μ : Measure (PointConfig d ℓ)) :=
    F.integrable (μ : Measure (PointConfig d ℓ))
  change ∫ ξ, F ξ ∂(ENNReal.ofReal (1 - p) • Measure.dirac (emptyConfig d ℓ) +
      ENNReal.ofReal p • (μ : Measure (PointConfig d ℓ))) = _
  rw [integral_add_measure (hint_d.smul_measure ENNReal.ofReal_ne_top)
      (hint_μ.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp0,
    integral_dirac' F (emptyConfig d ℓ) F.continuous.stronglyMeasurable,
    smul_eq_mul, smul_eq_mul]

private lemma torusCoord_of_abs_lt_half {L : ℕ} [NeZero L] {k : ℤ} (hk : 2 * |k| < (L : ℤ)) :
    torusCoord ((k : ℤ) : ZMod L) = k := by
  unfold torusCoord
  have hLpos : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr (NeZero.pos L)
  by_cases hk0 : 0 ≤ k
  · rw [abs_of_nonneg hk0] at hk
    have hval : ((k : ℤ) : ZMod L).val = k.toNat := by
      have hk_eq : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk0).symm
      conv_lhs => rw [hk_eq]
      rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left (by omega), hval]; omega
  · push Not at hk0
    rw [abs_of_neg hk0] at hk
    have hkL : 0 ≤ k + (L : ℤ) ∧ k + (L : ℤ) < (L : ℤ) := by omega
    have hcast : ((k : ℤ) : ZMod L) = (((k + (L : ℤ)).toNat : ℕ) : ZMod L) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hkL.1, Int.cast_add, Int.cast_natCast,
        ZMod.natCast_self, add_zero]
    have hval : ((k : ℤ) : ZMod L).val = (k + (L : ℤ)).toNat := by
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_right (by omega), hval]; omega

private lemma sum_amp_sq_eq_vacProb {d L : ℕ} [NeZero L]
    (sg : Site d L → Site d L → ℝ) (hsg : IsSignRule sg)
    (φ : TJConf (Site d L) → ℂ) (x : Site d L) :
    ∑ Y : Finset (Site d L), sqn (amp sg (holeVec φ) Y x) = vacProb x φ := by
  have h1 : ∀ Y : Finset (Site d L), sqn (amp sg (holeVec φ) Y x) =
      if x ∈ Y then 0 else sqn (holeVec φ (insert x Y)) := fun Y => by
    unfold amp; split_ifs with hxY
    · simp [sqn]
    · have hprod : ‖((∏ z ∈ Y, sg z x : ℝ) : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
        refine Finset.prod_eq_one fun z _ => ?_
        have hsq := hsg.1 z x
        have h2 : |sg z x| ^ 2 = 1 := by rw [sq_abs, sq]; exact hsq
        nlinarith [abs_nonneg (sg z x)]
      unfold sqn; simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hprod, one_mul]
  simp_rw [h1]
  rw [sum_insert_eq_sum_mem x (fun X => sqn (holeVec φ X))]
  unfold vacProb
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (TJConf (Site d L))))
    (t := (Finset.univ : Finset (Finset (Site d L)))) (g := holes) (fun _ _ => Finset.mem_univ _)
    (fun η => if η x = none then ‖φ η‖ ^ 2 else 0)
  rw [← hfib]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases hxX : x ∈ X
  · rw [ite_eq_left hxX, sqn_holeVec_eq_sum']
    refine Finset.sum_congr rfl fun η hη => ?_
    have hηX : holes η = X := (Finset.mem_filter.mp hη).2
    have hnone : η x = none := by have : x ∈ holes η := hηX.symm ▸ hxX; simpa [holes] using this
    rw [ite_eq_left hnone]
  · rw [ite_eq_right hxX]
    symm; refine Finset.sum_eq_zero fun η hη => ?_
    have hηX : holes η = X := (Finset.mem_filter.mp hη).2
    have hne : η x ≠ none := fun h => hxX (hηX ▸ by simp [holes, h])
    rw [ite_eq_right hne]

private lemma sum_amp_sq_compl_eq_Hout {d L : ℕ} [NeZero L]
    (sg : Site d L → Site d L → ℝ) (hsg : IsSignRule sg)
    (φ : TJConf (Site d L) → ℂ) (Ω : Finset (Site d L)) :
    ∑ Y : Finset (Site d L), ∑ x ∈ Ωᶜ, sqn (amp sg (holeVec φ) Y x) =
      ∑ x ∈ Ωᶜ, vacProb x φ := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => sum_amp_sq_eq_vacProb sg hsg φ x

private lemma rawGamma_sum_trace_re (d : Dim) (L : ℕ) [NeZero L] (l : ℕ) (v : Site d.toNat L)
    (sg : Site d.toNat L → Site d.toNat L → ℝ) (hsg : IsSignRule sg)
    (f : Finset (Site d.toNat L) → Cfg (Site d.toNat L) → ℂ)
    (Ω : Finset (Site d.toNat L)) {nW : ℕ}
    (c : Fin nW → Site d.toNat L) (m : Fin nW → Fin d.toNat → ℕ)
    (hm : ∀ α j, m α j ≤ L) (z : Fin nW → Site d.toNat L → ℝ)
    (hsupp : ∀ α x, z α x ≠ 0 →
      ∃ u : Fin d.toNat → ℕ, (∀ j, 1 ≤ u j ∧ u j + 1 < m α j) ∧ x = torPt (c α) u)
    (hsq : ∀ x, ∑ α, z α x ^ 2 = 1)
    (ω : Site d.toNat L → Label (Site d.toNat L)) :
    let Fω : Finset (Site d.toNat L) → ℂ := fun X => ampl (cellIdx l v) X ω (f X)
    ∑ α : Fin nW, (rawGamma d L l v sg f Ω (c α) (m α) (z α) ω).trace.re =
      ∑ x ∈ Ω, ∑ X : Finset (Site d.toNat L), if x ∈ X then ‖Fω X‖ ^ 2 else 0 := by
  intro Fω
  have hamp_sum : ∀ x : Site d.toNat L,
      (∑ Y : Finset (Site d.toNat L), amp sg Fω Y x * star (amp sg Fω Y x)).re =
      ∑ X : Finset (Site d.toNat L), if x ∈ X then ‖Fω X‖ ^ 2 else 0 := fun x => by
    rw [Complex.re_sum]
    have h1 : ∀ Y : Finset (Site d.toNat L),
        (amp sg Fω Y x * star (amp sg Fω Y x)).re = if x ∈ Y then 0 else ‖Fω (insert x Y)‖ ^ 2 := fun Y => by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      unfold amp; split_ifs with hxY
      · simp
      · have hprod : ‖((∏ z ∈ Y, sg z x : ℝ) : ℂ)‖ = 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
          refine Finset.prod_eq_one fun z _ => ?_
          have h2 : |sg z x| ^ 2 = 1 := by rw [sq_abs, sq]; exact hsg.1 z x
          nlinarith [abs_nonneg (sg z x)]
        simp only [smul_eq_mul, norm_mul, hprod, one_mul]
    simp_rw [h1]
    exact sum_insert_eq_sum_mem x (fun X => ‖Fω X‖ ^ 2)
  have htr_α : ∀ α : Fin nW, (rawGamma d L l v sg f Ω (c α) (m α) (z α) ω).trace.re =
      ∑ x ∈ Ω, z α x ^ 2 * ∑ X : Finset (Site d.toNat L), if x ∈ X then ‖Fω X‖ ^ 2 else 0 := fun α => by
    rw [Matrix.trace, Fintype.sum_prod_type, Complex.re_sum]
    have hdiag : ∀ u : ↥(winOmega Ω (c α) (m α)),
        (∑ a : Fin 2, (rawGamma d L l v sg f Ω (c α) (m α) (z α) ω (u, a) (u, a))).re =
        z α (torChD (c α) u.1) ^ 2 *
          ∑ X : Finset (Site d.toNat L), if torChD (c α) u.1 ∈ X then ‖Fω X‖ ^ 2 else 0 := fun u => by
      simp only [rawGamma, Matrix.of_apply]
      have hfactor : (∑ a : Fin 2,
            (z α (torChD (c α) u.1) : ℂ) * (z α (torChD (c α) u.1) : ℂ) *
              cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u.1) a) *
              ∑ Y, amp sg Fω Y (torChD (c α) u.1) * star (amp sg Fω Y (torChD (c α) u.1))) =
          ((z α (torChD (c α) u.1) ^ 2 : ℝ) : ℂ) *
            (∑ a : Fin 2, cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u.1) a)) *
            ∑ Y, amp sg Fω Y (torChD (c α) u.1) * star (amp sg Fω Y (torChD (c α) u.1)) := by
        rw [← Finset.sum_mul]; congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by push_cast; ring
      have hunit : ∑ a : Fin 2, cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u.1) a) = 1 := by
        have h1 := cbarD_norm_sq l v ω (torChD (c α) u.1)
        have h2 : ∑ a : Fin 2, cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u.1) a) =
            ((∑ a : Fin 2, ‖cbarD l v ω (torChD (c α) u.1) a‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        rw [h2, h1, Complex.ofReal_one]
      rw [hfactor, hunit, mul_one, Complex.re_ofReal_mul, hamp_sum]
    have hdiag' : ∀ u : ↥(winOmega Ω (c α) (m α)),
        (∑ a : Fin 2, Matrix.diag (rawGamma d L l v sg f Ω (c α) (m α) (z α) ω) (u, a)).re =
        z α (torChD (c α) u.1) ^ 2 *
          ∑ X : Finset (Site d.toNat L), if torChD (c α) u.1 ∈ X then ‖Fω X‖ ^ 2 else 0 := hdiag
    simp_rw [hdiag']
    rw [Finset.sum_coe_sort (winOmega Ω (c α) (m α)) (fun u =>
      z α (torChD (c α) u) ^ 2 * ∑ X : Finset (Site d.toNat L), if torChD (c α) u ∈ X then ‖Fω X‖ ^ 2 else 0)]
    have hinj : Set.InjOn (torChD (c α)) (winOmega Ω (c α) (m α) : Set (Fin d.toNat → ℤ)) := fun u hu u' hu' heq =>
      torChD_inj (c α) (m α) (hm α) (mem_winOmega.mp hu).1 (mem_winOmega.mp hu').1 heq
    rw [← Finset.sum_image (f := fun x => z α x ^ 2 * ∑ X, if x ∈ X then ‖Fω X‖ ^ 2 else 0) hinj]
    refine Finset.sum_subset (fun x hx => ?_) (fun x hx hnot => ?_)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; exact (mem_winOmega.mp hu).2
    · have hz0 : z α x = 0 := by
        by_contra hne
        obtain ⟨u, hu, rfl⟩ := hsupp α x hne
        have huZ : (fun j => (u j : ℤ)) ∈ winOmega Ω (c α) (m α) :=
          mem_winOmega.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
            Finset.mem_Ico.mpr ⟨by positivity, by have := hu j; omega⟩, by
            have hpt : torChD (c α) (fun j => (u j : ℤ)) = torPt (c α) u := by funext j; simp [torChD, torPt]
            rwa [hpt]⟩
        exact hnot (Finset.mem_image.mpr ⟨fun j => (u j : ℤ), huZ, by funext j; simp [torChD, torPt]⟩)
      simp only [hz0, zero_pow two_ne_zero, zero_mul]
  simp_rw [htr_α]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, hsq x, one_mul]

private lemma sum_winOmega_ge_card (d : Dim) (L : ℕ) [NeZero L]
    (Ω : Finset (Site d.toNat L)) {nW : ℕ}
    (c : Fin nW → Site d.toNat L) (m : Fin nW → Fin d.toNat → ℕ)
    (z : Fin nW → Site d.toNat L → ℝ)
    (hsupp : ∀ α x, z α x ≠ 0 →
      ∃ u : Fin d.toNat → ℕ, (∀ j, 1 ≤ u j ∧ u j + 1 < m α j) ∧ x = torPt (c α) u)
    (hsq : ∀ x, ∑ α, z α x ^ 2 = 1) :
    (Ω.card : ℝ) ≤ ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ) := by
  have hcov : Ω ⊆ Finset.univ.biUnion fun α : Fin nW => (winOmega Ω (c α) (m α)).image (torChD (c α)) := by
    intro x hx
    have hex : ∃ α : Fin nW, z α x ≠ 0 := by
      by_contra h0; push Not at h0
      have := hsq x; simp [h0] at this
    obtain ⟨α, hα⟩ := hex
    obtain ⟨u, hu, rfl⟩ := hsupp α x hα
    refine Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _, Finset.mem_image.mpr ⟨fun j => (u j : ℤ), ?_, ?_⟩⟩
    · refine mem_winOmega.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
        Finset.mem_Ico.mpr ⟨by positivity, by have := hu j; omega⟩, ?_⟩
      have hpt : torChD (c α) (fun j => (u j : ℤ)) = torPt (c α) u := by funext j; simp [torChD, torPt]
      rwa [hpt]
    · funext j; simp [torChD, torPt]
  have hnat : Ω.card ≤ ∑ α : Fin nW, (winOmega Ω (c α) (m α)).card :=
    (Finset.card_le_card hcov).trans <| (Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun α _ => Finset.card_image_le)
  exact_mod_cast hnat

private lemma momTrace_one_eq_trace_re {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    momTrace (fun _ => (1 : ℝ)) Ω Γ = Γ.trace.re := by
  unfold momTrace
  have hpt : ∀ p : TorMom d, (1 : ℝ) * (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, i) (y, i)).re =
      (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, i) (y, i)).re := fun _ => one_mul _
  simp_rw [hpt]
  have hint : ∀ (x y : ↥Ω) (i : Fin 2), Integrable (fun p : TorMom d =>
      (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, i) (y, i)) volume := fun _ _ _ =>
    ((UnitAddTorus.mFourier _).continuous.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre := Complex.reCLM.integral_comp_comm (integrable_finsetSum (Finset.univ : Finset ↥Ω) fun x _ =>
    integrable_finsetSum (Finset.univ : Finset ↥Ω) fun y _ =>
    integrable_finsetSum (Finset.univ : Finset (Fin 2)) fun i _ => hint x y i)
  rw [show (∫ p : TorMom d, (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
      (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, i) (y, i)).re) =
      (∫ p : TorMom d, ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
      (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, i) (y, i)).re from hre]
  rw [integral_finsetSum (Finset.univ : Finset ↥Ω) fun x _ =>
      integrable_finsetSum (Finset.univ : Finset ↥Ω) fun y _ =>
      integrable_finsetSum (Finset.univ : Finset (Fin 2)) fun i _ => hint x y i,
    Matrix.trace, Fintype.sum_prod_type, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [integral_finsetSum (Finset.univ : Finset ↥Ω) fun y _ =>
      integrable_finsetSum (Finset.univ : Finset (Fin 2)) fun i _ => hint x y i,
    Finset.sum_eq_single x]
  · rw [integral_finsetSum (Finset.univ : Finset (Fin 2)) fun i _ => hint x x i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_self, integral_mul_const, mF_int_ite, ite_eq_left rfl, one_mul]; rfl
  · intro y _ hne
    rw [integral_finsetSum (Finset.univ : Finset (Fin 2)) fun i _ => hint x y i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_mul_const, mF_int_ite, ite_eq_right (fun h => hne (Subtype.ext (sub_eq_zero.mp h))), zero_mul]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma blochVec_norm_sq_eq_one {χ : Fin 2 → ℂ} (hχ : ∑ a : Fin 2, ‖χ a‖ ^ 2 = 1) :
    ∑ a : Fin 3, (blochVec χ a) ^ 2 = 1 := by
  have h0 : Complex.normSq (χ 0) + Complex.normSq (χ 1) = 1 := by
    simpa [Fin.sum_univ_two, Complex.sq_norm] using hχ
  rw [Fin.sum_univ_three]
  simp only [blochVec, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.head_cons, Matrix.tail_cons, Complex.star_def,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
  simp only [Complex.normSq_apply] at h0
  nlinarith [sq_nonneg ((χ 0).re ^ 2 + (χ 0).im ^ 2 + (χ 1).re ^ 2 + (χ 1).im ^ 2 - 1)]

private lemma integrable_ampl_sq {d L : ℕ} [NeZero L] (l : ℕ) (v : Site d L)
    (φ : TJConf (Site d L) → ℂ) (X : Finset (Site d L)) :
    Integrable (fun ω => ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2) (allMeasure (Site d L) (Site d L)) ∧
    (∫ ω, ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 ∂allMeasure (Site d L) (Site d L)) =
      sqn (holeVec φ X) :=
  HubbardDoping.Body.integral_ampl (cellIdx l v) X (holeVec φ X) (dummy_holeVec' φ X)

private lemma integrable_labelWeight_tj {d L : ℕ} [NeZero L] (l : ℕ) (v : Site d L)
    (φ : TJConf (Site d L) → ℂ) :
    Integrable (fun ω => labelWeight l v (holeVec φ) ω) (allMeasure (Site d L) (Site d L)) ∧
    (∫ ω, labelWeight l v (holeVec φ) ω ∂allMeasure (Site d L) (Site d L)) = nsq φ := by
  unfold labelWeight
  refine ⟨integrable_finset_sum _ fun X _ => (integrable_ampl_sq l v φ X).1, ?_⟩
  rw [integral_finset_sum _ fun X _ => (integrable_ampl_sq l v φ X).1]
  simp_rw [(integrable_ampl_sq l v φ _).2]
  exact sum_sqn_holeVec φ

private lemma sum_vacProb_eq_h_mul_nsq {d L : ℕ} [NeZero L] {h : ℕ}
    (φ : TJConf (Site d L) → ℂ) (hφ : SuppOn (fun η => (holes η).card = h) φ) :
    ∑ x : Site d L, vacProb x φ = (h : ℝ) * nsq φ := by
  unfold vacProb nsq
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h0 : φ η = 0
  · simp [h0]
  · have hcard : (holes η).card = h := by by_contra hne; exact h0 (hφ η hne)
    have hsum : (∑ x : Site d L, if η x = none then ‖φ η‖ ^ 2 else 0) =
        ((holes η).card : ℝ) * ‖φ η‖ ^ 2 := by
      have : (Finset.univ.filter fun x : Site d L => η x = none) = holes η := by
        ext x; simp [holes]
      rw [← Finset.sum_filter, this, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, hcard]

private lemma integrable_vacProb_sum {d L : ℕ} [NeZero L] (l : ℕ) (v : Site d L)
    (φ : TJConf (Site d L) → ℂ) (A : Finset (Site d L)) :
    Integrable (fun ω => ∑ x ∈ A, ∑ X : Finset (Site d L),
        if x ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0)
      (allMeasure (Site d L) (Site d L)) ∧
    (∫ ω, (∑ x ∈ A, ∑ X : Finset (Site d L),
        if x ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0)
      ∂allMeasure (Site d L) (Site d L)) = ∑ x ∈ A, vacProb x φ := by
  have hint_xX : ∀ (x : Site d L) (X : Finset (Site d L)),
      Integrable (fun ω => if x ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0)
        (allMeasure (Site d L) (Site d L)) := fun x X => by
    by_cases hx : x ∈ X
    · simp only [ite_eq_left hx]; exact (integrable_ampl_sq l v φ X).1
    · simp only [ite_eq_right hx]; exact integrable_zero _ _ _
  refine ⟨integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun X _ => hint_xX x X, ?_⟩
  rw [integral_finset_sum _ fun x _ => integrable_finset_sum _ fun X _ => hint_xX x X]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finset_sum _ fun X _ => hint_xX x X]
  have h1 : ∀ X : Finset (Site d L),
      (∫ ω, (if x ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0)
        ∂allMeasure (Site d L) (Site d L)) = if x ∈ X then sqn (holeVec φ X) else 0 := fun X => by
    by_cases hx : x ∈ X
    · simp only [ite_eq_left hx]; exact (integrable_ampl_sq l v φ X).2
    · simp only [ite_eq_right hx, integral_zero]
  simp_rw [h1]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (TJConf (Site d L))))
    (t := (Finset.univ : Finset (Finset (Site d L)))) (g := holes) (fun _ _ => Finset.mem_univ _)
    (fun η => if η x = none then ‖φ η‖ ^ 2 else 0)
  unfold vacProb; rw [← hfib]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases hx : x ∈ X
  · rw [ite_eq_left hx, sqn_holeVec_eq_sum']
    refine Finset.sum_congr rfl fun η hη => ?_
    have hnone : η x = none := by have : x ∈ holes η := (Finset.mem_filter.mp hη).2.symm ▸ hx; simpa [holes] using this
    rw [ite_eq_left hnone]
  · rw [ite_eq_right hx]; symm
    refine Finset.sum_eq_zero fun η hη => ?_
    rw [ite_eq_right (fun h => hx ((Finset.mem_filter.mp hη).2 ▸ by simp [holes, h]))]

private lemma isAdmissibleGamma_imp_psd {d : ℕ} (Ω : Finset (Fin d → ℤ))
    (χ : (Fin d → ℤ) → Fin 2 → ℂ) (hχ : ∀ u ∈ Ω, ∑ a : Fin 2, ‖χ u a‖ ^ 2 = 1)
    (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) (hΓ : IsAdmissibleGamma Ω χ Γ) :
    (Γ - Γ * Γ).PosSemidef := by
  have h1Γ : (1 - Γ).PosSemidef := by
    have hP1 : (1 - projMat Ω χ).PosSemidef := by
      have hPh : (projMat Ω χ)ᴴ = projMat Ω χ := by
        ext ⟨x, i⟩ ⟨y, j⟩
        simp only [Matrix.conjTranspose_apply, projMat, Matrix.of_apply, rankOneProj]
        by_cases h : y = x
        · subst h; simp [star_mul', mul_comm]
        · simp [h, Ne.symm h]
      have hP2 : projMat Ω χ * projMat Ω χ = projMat Ω χ := by
        ext ⟨x, i⟩ ⟨y, j⟩
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, projMat, Matrix.of_apply]
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte]
          by_cases hxy : x = y
          · subst hxy; simp only [↓reduceIte]
            have hp := (rankOneProj_isProj (hχ x.1 x.2)).1.2
            exact congrFun (congrFun hp i) j
          · simp [hxy]
        · intro z _ hzx; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hzx]
        · intro h; exact absurd (Finset.mem_univ x) h
      have heq : (1 - projMat Ω χ) = (1 - projMat Ω χ)ᴴ * (1 - projMat Ω χ) := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2]; abel
      rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have := hP1.add hΓ.2; rwa [show (1 - projMat Ω χ) + (projMat Ω χ - Γ) = 1 - Γ by abel] at this
  let U : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ := (hΓ.1.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
  let ev := hΓ.1.isHermitian.eigenvalues
  let Ds : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ := Matrix.diagonal fun i => (Real.sqrt (ev i) : ℂ)
  set R := U * Ds * Uᴴ with hR_def
  have hRh : Rᴴ = R := by
    have hDh : Dsᴴ = Ds := by ext i j; by_cases h : i = j <;> simp [Ds, Matrix.conjTranspose_apply, h, eq_comm]
    rw [hR_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDh, Matrix.mul_assoc]
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hΓ.1.isHermitian.eigenvectorUnitary
  have hRR : R * R = Γ := by
    have hDs2 : Ds * Ds = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
      simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hΓ.1.eigenvalues_nonneg i)]
    calc R * R = U * Ds * ((Uᴴ * U) * Ds) * Uᴴ := by rw [hR_def]; simp only [Matrix.mul_assoc]
      _ = U * (Ds * Ds) * Uᴴ := by rw [hU_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = Γ := by rw [hDs2]; simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hΓ.1.isHermitian.spectral_theorem.symm
  have hRΓ : R * Γ = Γ * R :=
    calc R * Γ = R * (R * R) := by rw [← hRR]
      _ = (R * R) * R := (Matrix.mul_assoc R R R).symm
      _ = Γ * R := by rw [hRR]
  have hfactor : Γ - Γ * Γ = R * (1 - Γ) * Rᴴ :=
    (calc R * (1 - Γ) * Rᴴ = R * (1 - Γ) * R := by rw [hRh]
      _ = (R - R * Γ) * R := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = R * R - R * Γ * R := by rw [Matrix.sub_mul]
      _ = Γ - Γ * Γ := by rw [hRR, hRΓ, Matrix.mul_assoc, hRR]).symm
  rw [hfactor]; exact h1Γ.mul_mul_conjTranspose_same R

set_option maxHeartbeats 800000 in
/-- **Lemma 5B-1 (`single_phi_volume_and_outside`):**
For a single `TJConf` amplitude `φ`, proves (1) `0 ≤ X_tot`, (2) the volume/density identity
`|((fermiRho * |Ω| - h) * nsq φ) + H_out| ≤ ...`, and (3) the Case 1 outside-hole bound
`∑ x ∈ Ωᶜ, tjEventAProb (W_ℓ(x)) φ ≤ ...`, all purely linear in `(nsq φ, H_out, X_tot)` via AM-GM! -/
private lemma single_phi_volume_and_outside (d : Dim) (L : ℕ) [NeZero L]
    (R ℓ : ℝ) (hR : 0 < R) (hℓ : 0 < ℓ)
    {h : ℕ} (φ : TJConf (Site d.toNat L) → ℂ) (hφ : SuppOn (fun η => (holes η).card = h) φ)
    (Ω : Finset (Site d.toNat L))
    (n₀ s₀ l : ℕ) (hn₀ : 1 ≤ n₀) (hs₀ : 1 ≤ s₀) (μ : ℝ) (hμ : 0 < μ) (v : Site d.toNat L)
    {nW M : ℕ} (c : Fin nW → Site d.toNat L) (m : Fin nW → Fin d.toNat → ℕ)
    (z : Fin nW → Site d.toNat L → ℝ) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hML : 2 * M + 2 ≤ L) (hm : ∀ α j, m α j ≤ M)
    (hsupp : ∀ α x, z α x ≠ 0 →
      ∃ u : Fin d.toNat → ℕ, (∀ j, 1 ≤ u j ∧ u j + 1 < m α j) ∧ x = torPt (c α) u)
    (hsq : ∀ x, ∑ α, z α x ^ 2 = 1)
    (hΩcov : (∑ α, (((boxPts (m α)).filter fun u => torPt (c α) u ∈ Ω).card : ℝ)) ≤
      (1 + ζ) * (Ω.card : ℝ))
    {c₁ C_21 : ℝ} (hc₁ : 0 < c₁) (hC21 : 0 < C_21)
    (hL21 : ∀ (ω : Site d.toNat L → Label (Site d.toNat L)) (α : Fin nW),
      let Ωz := winOmega Ω (c α) (m α)
      let χ := fun u => cbarD l v ω (torChD (c α) u)
      let Γ := normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω
      let X := excessX d n₀ s₀ μ Ωz χ Γ
      let B := C_21 * (μ ^ (d.toReal / 2) * (Ωz.card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X) ^ (1 / 2 : ℝ) +
        C_21 * (μ⁻¹ * X)
      c₁ * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ωz χ + c₁ * turnW d n₀ s₀ Ωz χ Γ ≤ X ∧
      hsDistSq d n₀ s₀ μ Ωz χ Γ ≤ B ∧
      0 ≤ fermiRho d n₀ s₀ μ * (Ωz.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ωz Γ ∧
      fermiRho d n₀ s₀ μ * (Ωz.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ωz Γ ≤ 3 * B ∧
      momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ωz Γ ≤ 3 * B ∧
      impurityTrace Γ ≤ 3 * B ∧
      0 ≤ X)
    (hL22a : ∀ (ω : Site d.toNat L → Label (Site d.toNat L)) (α : Fin nW) (y : Fin d.toNat → ℤ),
      let Ωz := winOmega Ω (c α) (m α)
      let χ := fun u => cbarD l v ω (torChD (c α) u)
      ∑' x : Fin d.toNat → ℤ, ∑ a : Fin 3, (magField Ωz χ (x + y) a - magField Ωz χ x a) ^ 2 ≤
        4 * (1 + μ * ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2) * boundaryB d μ Ωz χ)
    (hint_X : Integrable (fun ω => labelWeight l v (holeVec φ) ω *
      ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
        (fun u => cbarD l v ω (torChD (c α) u))
        (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))
      (allMeasure (Site d.toNat L) (Site d.toNat L)))
    {t : ℝ} (ht : 0 < t) :
    let μall := allMeasure (Site d.toNat L) (Site d.toNat L)
    let X_tot := ∫ ω, labelWeight l v (holeVec φ) ω *
      ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
        (fun u => cbarD l v ω (torChD (c α) u))
        (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) ∂μall
    let H_out := ∑ x ∈ Ωᶜ, vacProb x φ
    let B_lin := C_21 * (t * (2 * μ ^ (d.toReal / 2) * (Ω.card : ℝ) * nsq φ) +
      (1 / (4 * t) + 1) * (μ⁻¹ * X_tot))
    let W0 := windowBox d L R ℓ 0
    let rW : ℕ := ⌈ℓ * R / 2⌉₊
    0 ≤ X_tot ∧
    |(fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - (h : ℝ)) * nsq φ + H_out| ≤
      ζ * fermiRho d n₀ s₀ μ * (Ω.card : ℝ) * nsq φ + 3 * B_lin ∧
    ∑ x ∈ Ωᶜ, tjEventAProb (windowBox d L R ℓ x) φ ≤
      (W0.card : ℝ) * H_out + 5 * (W0.card : ℝ) * B_lin +
      8 * fermiRho d n₀ s₀ μ * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat *
        (1 + μ * d.toReal * (rW : ℝ) ^ 2) * (X_tot / (c₁ * μ ^ (1 + d.toReal / 2))) := by
  intro μall X_tot H_out B_lin W0 rW
  have hsg := orbSign_isSignRule d L
  have hmL : ∀ α j, m α j ≤ L := fun α j => by have := hm α j; omega
  have hz_le1 : ∀ α x, |z α x| ≤ 1 := fun α x => by
    have h1 : z α x ^ 2 ≤ 1 := by
      rw [← hsq x]; exact Finset.single_le_sum (fun β _ => sq_nonneg (z β x)) (Finset.mem_univ α)
    rw [← sq_abs] at h1; nlinarith [abs_nonneg (z α x)]
  have hS_nn : ∀ ω, 0 ≤ labelWeight l v (holeVec φ) ω := fun ω =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX_nn_pt : ∀ ω α, 0 ≤ excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
      (fun u => cbarD l v ω (torChD (c α) u))
      (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) := fun ω α => (hL21 ω α).2.2.2.2.2.2
  have hX_tot_nn : 0 ≤ X_tot := integral_nonneg fun ω =>
    mul_nonneg (hS_nn ω) (Finset.sum_nonneg fun α _ => hX_nn_pt ω α)
  have hΩ_ge := sum_winOmega_ge_card d L Ω c m z hsupp hsq
  have hΩ_le : ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ) ≤ (1 + ζ) * (Ω.card : ℝ) := by
    simp_rw [card_winOmega_eq_filter_boxPts]; exact hΩcov
  have hρ_nn : 0 ≤ fermiRho d n₀ s₀ μ := integral_nonneg fun p => (fermiInd_bounds d n₀ s₀ μ p).1
  have hnsq_nn : 0 ≤ nsq φ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- AM-GM linear bound on `B_{ω,α}`
  have hB_amgm : ∀ ω α,
      let Ωz := winOmega Ω (c α) (m α)
      let X := excessX d n₀ s₀ μ Ωz (fun u => cbarD l v ω (torChD (c α) u))
        (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)
      C_21 * (μ ^ (d.toReal / 2) * (Ωz.card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X) ^ (1 / 2 : ℝ) +
        C_21 * (μ⁻¹ * X) ≤
      C_21 * (t * (μ ^ (d.toReal / 2) * (Ωz.card : ℝ)) + (1 / (4 * t) + 1) * (μ⁻¹ * X)) := fun ω α => by
    dsimp only
    have ha : 0 ≤ μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hμ.le _) (Nat.cast_nonneg _)
    have hb : 0 ≤ μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
        (fun u => cbarD l v ω (torChD (c α) u))
        (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) :=
      mul_nonneg (inv_nonneg.mpr hμ.le) (hX_nn_pt ω α)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have h1 := sqrt_mul_le_amgm ha hb ht
    have h2 : C_21 * (Real.sqrt (μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ)) *
        Real.sqrt (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
          (fun u => cbarD l v ω (torChD (c α) u))
          (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) ≤
        C_21 * (t * (μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ)) +
          (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
            (fun u => cbarD l v ω (torChD (c α) u))
            (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) / (4 * t)) :=
      mul_le_mul_of_nonneg_left h1 hC21.le
    linarith [show C_21 * (t * (μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ)) +
        (1 / (4 * t) + 1) * (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
          (fun u => cbarD l v ω (torChD (c α) u))
          (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) =
      C_21 * (t * (μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ)) +
        (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
          (fun u => cbarD l v ω (torChD (c α) u))
          (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) / (4 * t)) +
      C_21 * (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
        (fun u => cbarD l v ω (torChD (c α) u))
        (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) by ring]
  -- Integrated linear bound on `B`
  have hB_sum_pt : ∀ ω, labelWeight l v (holeVec φ) ω *
      ∑ α : Fin nW, (C_21 * (μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ)) ^ (1 / 2 : ℝ) *
          (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
            (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) ^ (1 / 2 : ℝ) +
        C_21 * (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
          (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) ≤
      C_21 * t * (2 * μ ^ (d.toReal / 2) * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω +
      C_21 * (1 / (4 * t) + 1) * μ⁻¹ * (labelWeight l v (holeVec φ) ω *
        ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
          (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) := fun ω => by
    calc _ ≤ labelWeight l v (holeVec φ) ω * ∑ α : Fin nW,
            C_21 * (t * (μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ)) +
              (1 / (4 * t) + 1) * (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
                (fun u => cbarD l v ω (torChD (c α) u))
                (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => hB_amgm ω α) (hS_nn ω)
      _ = C_21 * t * (μ ^ (d.toReal / 2) * ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) *
            labelWeight l v (holeVec φ) ω +
          C_21 * (1 / (4 * t) + 1) * μ⁻¹ * (labelWeight l v (holeVec φ) ω *
            ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
              (fun u => cbarD l v ω (torChD (c α) u))
              (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ ≤ _ := by
          refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hS_nn ω)) le_rfl
          have h2 : ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ) ≤ 2 * (Ω.card : ℝ) := by
            linarith [hΩ_le, mul_le_mul_of_nonneg_right (show 1 + ζ ≤ 2 by linarith) (Nat.cast_nonneg Ω.card : (0 : ℝ) ≤ _)]
          calc μ ^ (d.toReal / 2) * ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)
              ≤ μ ^ (d.toReal / 2) * (2 * (Ω.card : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hμ.le _)
            _ = 2 * μ ^ (d.toReal / 2) * (Ω.card : ℝ) := by ring
  have hint_S := integrable_labelWeight_tj l v φ
  have hint_B_lin : Integrable (fun ω =>
      C_21 * t * (2 * μ ^ (d.toReal / 2) * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω +
      C_21 * (1 / (4 * t) + 1) * μ⁻¹ * (labelWeight l v (holeVec φ) ω *
        ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
          (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) μall :=
    (hint_S.1.const_mul _).add (hint_X.const_mul _)
  have hint_B_lin_eq : (∫ ω, (C_21 * t * (2 * μ ^ (d.toReal / 2) * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω +
      C_21 * (1 / (4 * t) + 1) * μ⁻¹ * (labelWeight l v (holeVec φ) ω *
        ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
          (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) ∂μall) = B_lin := by
    rw [integral_add (hint_S.1.const_mul _) (hint_X.const_mul _),
      integral_const_mul, integral_const_mul, hint_S.2]
    dsimp only [B_lin, X_tot]; ring
  -- Part (2): Volume/density identity
  have hpart2 : |(fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - (h : ℝ)) * nsq φ + H_out| ≤
      ζ * fermiRho d n₀ s₀ μ * (Ω.card : ℝ) * nsq φ + 3 * B_lin := by
    have hHΩ : ∑ x ∈ Ω, vacProb x φ = (h : ℝ) * nsq φ - H_out := by
      have htot := sum_vacProb_eq_h_mul_nsq φ hφ
      have hsplit : ∑ x : Site d.toNat L, vacProb x φ = ∑ x ∈ Ω, vacProb x φ + ∑ x ∈ Ωᶜ, vacProb x φ := by
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      linarith
    have htr_diff_pt : ∀ ω α,
        let Ωz := winOmega Ω (c α) (m α)
        let Γ := normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω
        let X := excessX d n₀ s₀ μ Ωz (fun u => cbarD l v ω (torChD (c α) u)) Γ
        let B := C_21 * (μ ^ (d.toReal / 2) * (Ωz.card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X) ^ (1 / 2 : ℝ) + C_21 * (μ⁻¹ * X)
        |fermiRho d n₀ s₀ μ * (Ωz.card : ℝ) - Γ.trace.re| ≤ 3 * B := fun ω α => by
      dsimp only
      set Ωz := winOmega Ω (c α) (m α)
      set Γ := normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω
      have hL := hL21 ω α
      have hsum_m : momTrace (fermiInd d n₀ s₀ μ) Ωz Γ + momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ωz Γ =
          Γ.trace.re := by
        rw [← momTrace_one_eq_trace_re Ωz Γ]; unfold momTrace
        have hint_f : ∀ (g : TorMom d.toNat → ℝ), Measurable g → (∀ p, |g p| ≤ 1) →
            Integrable (fun p : TorMom d.toNat => g p * (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
              (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, i) (y, i)).re) volume := fun g hgm hgb => by
          have hc : Continuous fun p : TorMom d.toNat => (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
              (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, i) (y, i)).re :=
            Complex.continuous_re.comp (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
              continuous_finsetSum _ fun _ _ => (UnitAddTorus.mFourier _).continuous.mul continuous_const)
          obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
          exact (integrable_const (max 0 C)).mono' (hgm.mul hc.measurable).aestronglyMeasurable
            (Eventually.of_forall fun p => by
              rw [norm_mul, Real.norm_eq_abs]
              exact (mul_le_mul (hgb p) ((hC p (Set.mem_univ p)).trans (le_max_right 0 C))
                (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
        have hadd := integral_add
          (hint_f _ (fermiInd_measurable d n₀ s₀ μ) fun p => by
            rw [abs_of_nonneg (fermiInd_bounds d n₀ s₀ μ p).1]; exact (fermiInd_bounds d n₀ s₀ μ p).2)
          (hint_f (fun p => 1 - fermiInd d n₀ s₀ μ p) (measurable_const.sub (fermiInd_measurable d n₀ s₀ μ)) fun p => by
            rw [abs_of_nonneg (by linarith [(fermiInd_bounds d n₀ s₀ μ p).2])]; linarith [(fermiInd_bounds d n₀ s₀ μ p).1])
        rw [← hadd]
        refine integral_congr_ae (Eventually.of_forall fun p => by dsimp only; ring)
      have h1m_nn : 0 ≤ momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ωz Γ := by
        have hΓadm := normGamma_admissible d L l v orbSign hsg (holeVec φ) Ω (c α) (m α) (hmL α) (z α) (hz_le1 α) ω
        unfold momTrace
        refine integral_nonneg fun p => mul_nonneg (by linarith [(fermiInd_bounds d n₀ s₀ μ p).2]) ?_
        -- `Γ` is PSD so quadratic form with `mFourier(-x)` is `≥ 0`
        let v_p : ↥Ωz × Fin 2 → ℂ := fun q => (UnitAddTorus.mFourier q.1.1 p : ℂ)
        have hsum_q : (∑ x : ↥Ωz, ∑ y : ↥Ωz, ∑ i : Fin 2,
              (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, i) (y, i)).re =
            ∑ i : Fin 2, (star (fun q : ↥Ωz × Fin 2 => if q.2 = i then (UnitAddTorus.mFourier q.1.1 p : ℂ) else 0) ⬝ᵥ
              Γ *ᵥ (fun q : ↥Ωz × Fin 2 => if q.2 = i then (UnitAddTorus.mFourier q.1.1 p : ℂ) else 0)).re := by
          rw [← Complex.re_sum]; congr 1
          trans ∑ i : Fin 2, ∑ x : ↥Ωz, ∑ y : ↥Ωz, (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, i) (y, i)
          · trans ∑ x : ↥Ωz, ∑ i : Fin 2, ∑ y : ↥Ωz, (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) * Γ (x, i) (y, i)
            · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
            · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single i]
            · simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_eq_single i]
              · simp only [↓reduceIte, star_mFourier,
                  show (UnitAddTorus.mFourier (y.1 - x.1) p : ℂ) =
                    (UnitAddTorus.mFourier (-x.1) p : ℂ) * (UnitAddTorus.mFourier y.1 p : ℂ) by
                    rw [← UnitAddTorus.mFourier_add]; congr 1; abel]
                ring
              · intro j _ hj; simp [hj]
              · intro h; exact absurd (Finset.mem_univ i) h
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ i) h
        rw [hsum_q]
        exact Finset.sum_nonneg fun i _ => by
          simpa only [RCLike.re_to_complex] using hΓadm.1.re_dotProduct_nonneg _
      rw [abs_le]; constructor <;> linarith [hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1]
    have hdiff_int : |fermiRho d n₀ s₀ μ * (∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) * nsq φ -
        ((h : ℝ) * nsq φ - H_out)| ≤ 3 * B_lin := by
      have hint_V := integrable_vacProb_sum l v φ Ω
      have hL_eq : fermiRho d n₀ s₀ μ * (∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) * nsq φ -
            ((h : ℝ) * nsq φ - H_out) =
          ∫ ω, (labelWeight l v (holeVec φ) ω * (fermiRho d n₀ s₀ μ * ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) -
            ∑ x ∈ Ω, ∑ X : Finset (Site d.toNat L), if x ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0) ∂μall := by
        rw [integral_sub (hint_S.1.mul_const _) hint_V.1, integral_mul_const, hint_S.2, hint_V.2, hHΩ]; ring
      rw [hL_eq]
      have hpt : ∀ ω, |labelWeight l v (holeVec φ) ω * (fermiRho d n₀ s₀ μ * ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) -
            ∑ x ∈ Ω, ∑ X : Finset (Site d.toNat L), if x ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0| ≤
          3 * (C_21 * t * (2 * μ ^ (d.toReal / 2) * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω +
            C_21 * (1 / (4 * t) + 1) * μ⁻¹ * (labelWeight l v (holeVec φ) ω *
              ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) := fun ω => by
        have hraw : ∑ x ∈ Ω, ∑ X : Finset (Site d.toNat L),
              (if x ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0) =
            labelWeight l v (holeVec φ) ω * ∑ α : Fin nW,
              (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω).trace.re := by
          rw [← rawGamma_sum_trace_re d L l v orbSign hsg (holeVec φ) Ω c m hmL z hsupp hsq ω, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [rawGamma_eq_smul_normGamma, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        rw [hraw, Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (hS_nn ω)]
        calc labelWeight l v (holeVec φ) ω * |∑ α : Fin nW, (fermiRho d n₀ s₀ μ * ((winOmega Ω (c α) (m α)).card : ℝ) -
                (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω).trace.re)|
            ≤ labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, |fermiRho d n₀ s₀ μ * ((winOmega Ω (c α) (m α)).card : ℝ) -
                (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω).trace.re| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hS_nn ω)
          _ ≤ labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, 3 * (C_21 *
                (μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ)) ^ (1 / 2 : ℝ) *
                  (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                    (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) ^ (1 / 2 : ℝ) +
                C_21 * (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                  (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => htr_diff_pt ω α) (hS_nn ω)
          _ = 3 * (labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, _) := by rw [← Finset.mul_sum]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hB_sum_pt ω) (by norm_num)
      calc |∫ ω, (labelWeight l v (holeVec φ) ω * (fermiRho d n₀ s₀ μ * ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) -
              ∑ x ∈ Ω, ∑ X : Finset (Site d.toNat L), if x ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0) ∂μall|
          ≤ ∫ ω, |labelWeight l v (holeVec φ) ω * (fermiRho d n₀ s₀ μ * ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) -
              ∑ x ∈ Ω, ∑ X : Finset (Site d.toNat L), if x ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0| ∂μall :=
            abs_integral_le_integral_abs
        _ ≤ ∫ ω, 3 * (C_21 * t * (2 * μ ^ (d.toReal / 2) * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω +
              C_21 * (1 / (4 * t) + 1) * μ⁻¹ * (labelWeight l v (holeVec φ) ω *
                ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                  (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) ∂μall :=
            integral_mono ((hint_S.1.mul_const _).sub hint_V.1).abs (hint_B_lin.const_mul 3) hpt
        _ = 3 * B_lin := by rw [integral_const_mul, hint_B_lin_eq]
    have hcov_err : |fermiRho d n₀ s₀ μ * (Ω.card : ℝ) * nsq φ -
        fermiRho d n₀ s₀ μ * (∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) * nsq φ| ≤
        ζ * fermiRho d n₀ s₀ μ * (Ω.card : ℝ) * nsq φ := by
      have heq : fermiRho d n₀ s₀ μ * (Ω.card : ℝ) * nsq φ -
            fermiRho d n₀ s₀ μ * (∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) * nsq φ =
          -(fermiRho d n₀ s₀ μ * nsq φ * ((∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) - (Ω.card : ℝ))) := by ring
      rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg hρ_nn hnsq_nn) (by linarith))]
      have h1 : (∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) - (Ω.card : ℝ) ≤ ζ * (Ω.card : ℝ) := by linarith
      calc fermiRho d n₀ s₀ μ * nsq φ * ((∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) - (Ω.card : ℝ))
          ≤ fermiRho d n₀ s₀ μ * nsq φ * (ζ * (Ω.card : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hρ_nn hnsq_nn)
        _ = ζ * fermiRho d n₀ s₀ μ * (Ω.card : ℝ) * nsq φ := by ring
    have htri := abs_add_le
      (fermiRho d n₀ s₀ μ * (Ω.card : ℝ) * nsq φ -
        fermiRho d n₀ s₀ μ * (∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) * nsq φ)
      (fermiRho d n₀ s₀ μ * (∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) * nsq φ -
        ((h : ℝ) * nsq φ - H_out))
    have hsum_id : (fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - (h : ℝ)) * nsq φ + H_out =
        (fermiRho d n₀ s₀ μ * (Ω.card : ℝ) * nsq φ -
          fermiRho d n₀ s₀ μ * (∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) * nsq φ) +
        (fermiRho d n₀ s₀ μ * (∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) * nsq φ -
          ((h : ℝ) * nsq φ - H_out)) := by ring
    rw [hsum_id]; linarith
  -- Part (3): Case 1 outside-hole bound
  have hpart3 : ∑ x ∈ Ωᶜ, tjEventAProb (windowBox d L R ℓ x) φ ≤
      (W0.card : ℝ) * H_out + 5 * (W0.card : ℝ) * B_lin +
      8 * fermiRho d n₀ s₀ μ * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat *
        (1 + μ * d.toReal * (rW : ℝ) ^ 2) * (X_tot / (c₁ * μ ^ (1 + d.toReal / 2))) := by
    -- Union bound `tjEventAProb W_x φ ≤ ∑ y ∈ W_x, vacProb y φ`
    have hunion : ∀ x : Site d.toNat L, tjEventAProb (windowBox d L R ℓ x) φ ≤
        ∑ y ∈ windowBox d L R ℓ x, vacProb y φ := fun x => by
      unfold tjEventAProb vacProb
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun η _ => ?_
      by_cases hne : (holes η ∩ windowBox d L R ℓ x).Nonempty
      · obtain ⟨y, hy⟩ := hne
        rw [ite_eq_left ⟨y, hy⟩]
        have hyW : y ∈ windowBox d L R ℓ x := (Finset.mem_inter.mp hy).2
        have hyn : η y = none := by have := (Finset.mem_inter.mp hy).1; simpa [holes] using this
        calc ‖φ η‖ ^ 2 = if η y = none then ‖φ η‖ ^ 2 else 0 := (ite_eq_left hyn).symm
          _ ≤ ∑ z ∈ windowBox d L R ℓ x, if η z = none then ‖φ η‖ ^ 2 else 0 :=
              Finset.single_le_sum (f := fun z => if η z = none then ‖φ η‖ ^ 2 else 0)
                (fun z _ => by split_ifs <;> positivity) hyW
      · rw [ite_eq_right hne]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    -- Split `y ∈ W_x` into `y ∈ Ωᶜ` and `y ∈ Ω`
    have hsplit_xy : ∑ x ∈ Ωᶜ, ∑ y ∈ windowBox d L R ℓ x, vacProb y φ =
        (∑ x ∈ Ωᶜ, ∑ y ∈ (windowBox d L R ℓ x).filter (· ∈ Ωᶜ), vacProb y φ) +
        (∑ x ∈ Ωᶜ, ∑ y ∈ (windowBox d L R ℓ x).filter (· ∈ Ω), vacProb y φ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsf := Finset.sum_filter_add_sum_filter_not (windowBox d L R ℓ x) (fun y => y ∈ Ω) (fun y => vacProb y φ)
      have hcompl : (windowBox d L R ℓ x).filter (fun y => y ∉ Ω) = (windowBox d L R ℓ x).filter (· ∈ Ωᶜ) := by
        ext y; simp
      rw [hcompl] at hsf; linarith
    -- For each `y`, the number of `x` with `y ∈ W_x` equals `|W0|`
    have hcnt_x : ∀ y : Site d.toNat L, (Finset.univ.filter fun x : Site d.toNat L => y ∈ windowBox d L R ℓ x).card = W0.card := fun y => by
      refine Finset.card_bij' (fun x _ => y - x) (fun z _ => y - z) ?_ ?_ ?_ ?_
      · intro x hx
        have hyx := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        simpa [Pi.sub_apply] using (Finset.mem_filter.mp hyx).2 j
      · intro z hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩⟩
        have hbd := (Finset.mem_filter.mp hz).2 j
        simpa [Pi.sub_apply, sub_sub_cancel] using hbd
      · intro x _; exact sub_sub_cancel y x
      · intro z _; exact sub_sub_cancel y z
    -- Term A: `y ∈ Ωᶜ` contributes `≤ |W0| * H_out`
    have htermA : ∑ x ∈ Ωᶜ, ∑ y ∈ (windowBox d L R ℓ x).filter (· ∈ Ωᶜ), vacProb y φ ≤ (W0.card : ℝ) * H_out := by
      have hswap : ∑ x ∈ Ωᶜ, ∑ y ∈ (windowBox d L R ℓ x).filter (· ∈ Ωᶜ), vacProb y φ =
          ∑ y ∈ Ωᶜ, ((Ωᶜ.filter fun x => y ∈ windowBox d L R ℓ x).card : ℝ) * vacProb y φ := by
        simp_rw [Finset.sum_filter]
        have h1 : ∀ x ∈ Ωᶜ, (∑ y ∈ windowBox d L R ℓ x, if y ∈ Ωᶜ then vacProb y φ else 0) =
            ∑ y ∈ Ωᶜ, if y ∈ windowBox d L R ℓ x then vacProb y φ else 0 := fun x _ => by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_congr (by ext y; simp [and_comm]) fun _ _ => rfl
        trans ∑ x ∈ Ωᶜ, ∑ y ∈ Ωᶜ, if y ∈ windowBox d L R ℓ x then vacProb y φ else 0
        · exact Finset.sum_congr rfl fun x hx => h1 x hx
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      rw [← hcnt_x y]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    -- Term B: `y ∈ Ω`, `x ∈ Ωᶜ`, `y ∈ W_x`
    let S_W : Finset (Fin d.toNat → ℤ) :=
      Fintype.piFinset fun _ : Fin d.toNat => Finset.Icc (-(rW : ℤ)) (rW : ℤ)
    have hSW_card : (S_W.card : ℝ) = ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat := by
      have h1 : S_W.card = (2 * rW + 1) ^ d.toNat := by
        rw [Fintype.card_piFinset]
        simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1; omega
      exact_mod_cast h1
    have hSW_sq : ∀ Δ ∈ S_W, ∑ j : Fin d.toNat, ((Δ j : ℤ) : ℝ) ^ 2 ≤ d.toReal * (rW : ℝ) ^ 2 := fun Δ hΔ => by
      have h1 : ∑ j : Fin d.toNat, ((Δ j : ℤ) : ℝ) ^ 2 ≤ ∑ _j : Fin d.toNat, (rW : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hΔ j)
        have habs : |(Δ j : ℝ)| ≤ (rW : ℝ) := abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hd_eq : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
      simpa [hd_eq] using h1
    have htermB : ∑ x ∈ Ωᶜ, ∑ y ∈ (windowBox d L R ℓ x).filter (· ∈ Ω), vacProb y φ ≤
        5 * (W0.card : ℝ) * B_lin +
        8 * fermiRho d n₀ s₀ μ * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat *
          (1 + μ * d.toReal * (rW : ℝ) ^ 2) * (X_tot / (c₁ * μ ^ (1 + d.toReal / 2))) := by
      -- Rewrite LHS as integral over `ω`
      have hswapB : ∑ x ∈ Ωᶜ, ∑ y ∈ (windowBox d L R ℓ x).filter (· ∈ Ω), vacProb y φ =
          ∑ y ∈ Ω, ((Ωᶜ.filter fun x => y ∈ windowBox d L R ℓ x).card : ℝ) * vacProb y φ := by
        have h1 : ∀ x ∈ Ωᶜ, ∑ y ∈ (windowBox d L R ℓ x).filter (· ∈ Ω), vacProb y φ =
            ∑ y ∈ Ω, if y ∈ windowBox d L R ℓ x then vacProb y φ else 0 := fun x _ => by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext y; simp [and_comm]) fun _ _ => rfl
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswapB]
      let wt (y : Site d.toNat L) : ℝ := ((Ωᶜ.filter fun x => y ∈ windowBox d L R ℓ x).card : ℝ)
      have hwt_le : ∀ y, wt y ≤ (W0.card : ℝ) := fun y => by
        dsimp only [wt]; rw [← hcnt_x y]; exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      have hint_lhs : Integrable (fun ω => ∑ y ∈ Ω, wt y * ∑ X : Finset (Site d.toNat L),
          if y ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0) μall :=
        integrable_finset_sum _ fun y _ => (integrable_finset_sum _ fun X _ => by
          by_cases hy : y ∈ X
          · simp only [ite_eq_left hy]; exact (integrable_ampl_sq l v φ X).1
          · simp only [ite_eq_right hy]; exact integrable_zero _ _ _).const_mul (wt y)
      have hlhs_int : ∑ y ∈ Ω, wt y * vacProb y φ =
          ∫ ω, (∑ y ∈ Ω, wt y * ∑ X : Finset (Site d.toNat L),
            if y ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0) ∂μall := by
        rw [integral_finset_sum _ fun y _ => (integrable_finset_sum _ fun X _ => by
          by_cases hy : y ∈ X
          · simp only [ite_eq_left hy]; exact (integrable_ampl_sq l v φ X).1
          · simp only [ite_eq_right hy]; exact integrable_zero _ _ _).const_mul (wt y)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [integral_const_mul]; congr 1
        have h1 := (integrable_vacProb_sum l v φ {y}).2
        simpa using h1.symm
      rw [hlhs_int]
      -- Pointwise bound in `ω`
      have hptB : ∀ ω, (∑ y ∈ Ω, wt y * ∑ X : Finset (Site d.toNat L),
            if y ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0) ≤
          5 * (W0.card : ℝ) * (C_21 * t * (2 * μ ^ (d.toReal / 2) * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω +
            C_21 * (1 / (4 * t) + 1) * μ⁻¹ * (labelWeight l v (holeVec φ) ω *
              ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) +
          8 * fermiRho d n₀ s₀ μ * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2) /
            (c₁ * μ ^ (1 + d.toReal / 2)) * (labelWeight l v (holeVec φ) ω *
              ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) := fun ω => by
        -- Expand `∑ y ∈ Ω, wt y * occ(y)` via `z α y ^ 2` and `rawGamma`
        have hexp_occ : ∀ y ∈ Ω, (∑ X : Finset (Site d.toNat L),
              if y ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0) =
            labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, ∑ u : ↥(winOmega Ω (c α) (m α)),
              if torChD (c α) u.1 = y then
                ∑ a : Fin 2, (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω (u, a) (u, a)).re
              else 0 := fun y hy => by
          have h1 : ∀ α : Fin nW, labelWeight l v (holeVec φ) ω *
                (∑ u : ↥(winOmega Ω (c α) (m α)), if torChD (c α) u.1 = y then
                  ∑ a : Fin 2, (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω (u, a) (u, a)).re
                else 0) =
              z α y ^ 2 * ∑ X : Finset (Site d.toNat L),
                if y ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 := fun α => by
            -- Reuse the exact diagonal formula for `rawGamma`
            have hdiag : ∀ u : ↥(winOmega Ω (c α) (m α)),
                labelWeight l v (holeVec φ) ω *
                  (∑ a : Fin 2, (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω (u, a) (u, a)).re) =
                z α (torChD (c α) u.1) ^ 2 * ∑ X : Finset (Site d.toNat L),
                  if torChD (c α) u.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 := fun u => by
              rw [Finset.mul_sum]
              have hraw_a : ∀ a : Fin 2, labelWeight l v (holeVec φ) ω *
                    (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω (u, a) (u, a)).re =
                  (rawGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω (u, a) (u, a)).re := fun a => by
                rw [rawGamma_eq_smul_normGamma, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
              simp_rw [hraw_a, ← Complex.re_sum, rawGamma, Matrix.of_apply]
              have hunit : ∑ a : Fin 2, cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u.1) a) = 1 := by
                have h2 : ∑ a : Fin 2, cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u.1) a) =
                    ((∑ a : Fin 2, ‖cbarD l v ω (torChD (c α) u.1) a‖ ^ 2 : ℝ) : ℂ) := by
                  rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun a _ => by
                    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
                rw [h2, cbarD_norm_sq, Complex.ofReal_one]
              have hfac : (∑ a : Fin 2, (z α (torChD (c α) u.1) : ℂ) * (z α (torChD (c α) u.1) : ℂ) *
                    cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u.1) a) *
                    ∑ Y, amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (torChD (c α) u.1) *
                      star (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (torChD (c α) u.1))) =
                  ((z α (torChD (c α) u.1) ^ 2 : ℝ) : ℂ) *
                    (∑ a : Fin 2, cbarD l v ω (torChD (c α) u.1) a * star (cbarD l v ω (torChD (c α) u.1) a)) *
                    ∑ Y, amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (torChD (c α) u.1) *
                      star (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (torChD (c α) u.1)) := by
                rw [← Finset.sum_mul]; congr 1
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
              rw [hfac, hunit, mul_one, Complex.re_ofReal_mul, Complex.re_sum]
              congr 1
              have hamp : ∀ Y : Finset (Site d.toNat L),
                  (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (torChD (c α) u.1) *
                    star (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (torChD (c α) u.1))).re =
                  if torChD (c α) u.1 ∈ Y then 0 else
                    ‖ampl (cellIdx l v) (insert (torChD (c α) u.1) Y) ω (holeVec φ (insert (torChD (c α) u.1) Y))‖ ^ 2 := fun Y => by
                rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
                unfold amp; split_ifs with hmem
                · simp
                · have hp : ‖((∏ z ∈ Y, orbSign z (torChD (c α) u.1) : ℝ) : ℂ)‖ = 1 := by
                    rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
                    exact Finset.prod_eq_one fun z _ => by unfold orbSign; split_ifs <;> norm_num
                  simp only [smul_eq_mul, norm_mul, hp, one_mul]
              simp_rw [hamp]
              exact sum_insert_eq_sum_mem (torChD (c α) u.1) (fun X => ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2)
            rw [Finset.mul_sum]
            have hite : ∀ u : ↥(winOmega Ω (c α) (m α)), labelWeight l v (holeVec φ) ω *
                  (if torChD (c α) u.1 = y then
                    ∑ a : Fin 2, (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω (u, a) (u, a)).re else 0) =
                if torChD (c α) u.1 = y then
                  z α y ^ 2 * ∑ X : Finset (Site d.toNat L), if y ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0 := fun u => by
              split_ifs with hu
              · rw [hdiag u, hu]
              · rw [mul_zero]
            simp_rw [hite]
            by_cases hzy : z α y = 0
            · simp [hzy]
            · obtain ⟨u0, hu0, rfl⟩ := hsupp α y hzy
              let u0Z : Fin d.toNat → ℤ := fun j => (u0 j : ℤ)
              have hu0_pt : torChD (c α) u0Z = torPt (c α) u0 := by funext j; simp [torChD, torPt, u0Z]
              have hu0_mem : u0Z ∈ winOmega Ω (c α) (m α) := mem_winOmega.mpr
                ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr ⟨by dsimp only [u0Z]; positivity,
                    by dsimp only [u0Z]; have := hu0 j; omega⟩,
                  hu0_pt ▸ hy⟩
              rw [Finset.sum_eq_single ⟨u0Z, hu0_mem⟩]
              · simp [hu0_pt]
              · intro u _ hne; refine ite_eq_right fun heq => hne (Subtype.ext ?_)
                exact torChD_inj (c α) (m α) (hmL α) (mem_winOmega.mp u.2).1 (mem_winOmega.mp hu0_mem).1 (heq.trans hu0_pt.symm)
              · intro h; exact absurd (Finset.mem_univ _) h
          rw [Finset.mul_sum]; simp_rw [h1, ← Finset.sum_mul, hsq y, one_mul]
        -- Substitute `hexp_occ` and apply `hsDistSq_parseval_bounds` part 4 on each `(α, u)`
        have hstep1 : (∑ y ∈ Ω, wt y * ∑ X : Finset (Site d.toNat L),
              if y ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0) =
            labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, ∑ u : ↥(winOmega Ω (c α) (m α)),
              wt (torChD (c α) u.1) *
                ∑ a : Fin 2, (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω (u, a) (u, a)).re := by
          trans ∑ y ∈ Ω, labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, ∑ u : ↥(winOmega Ω (c α) (m α)),
              if torChD (c α) u.1 = y then
                wt (torChD (c α) u.1) * ∑ a : Fin 2, (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω (u, a) (u, a)).re
              else 0
          · refine Finset.sum_congr rfl fun y hy => ?_
            rw [hexp_occ y hy, mul_left_comm, Finset.mul_sum]
            refine congrArg (labelWeight l v (holeVec φ) ω * ·) (Finset.sum_congr rfl fun α _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by split_ifs with h <;> simp [h]
          · rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single (torChD (c α) u.1)]
            · simp
            · intro y _ hne; exact ite_eq_right (Ne.symm hne)
            · intro h; exact absurd (mem_winOmega.mp u.2).2 h
        rw [hstep1]
        -- Bound each `α` term
        have hα_bd : ∀ α : Fin nW,
            let Ωz := winOmega Ω (c α) (m α)
            let χ := fun u => cbarD l v ω (torChD (c α) u)
            let Γ := normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω
            let X := excessX d n₀ s₀ μ Ωz χ Γ
            let B := C_21 * (μ ^ (d.toReal / 2) * (Ωz.card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X) ^ (1 / 2 : ℝ) + C_21 * (μ⁻¹ * X)
            ∑ u : ↥Ωz, wt (torChD (c α) u.1) * ∑ a : Fin 2, (Γ (u, a) (u, a)).re ≤
              5 * (W0.card : ℝ) * B +
              8 * fermiRho d n₀ s₀ μ * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2) /
                (c₁ * μ ^ (1 + d.toReal / 2)) * X := fun α => by
          dsimp only
          set Ωz := winOmega Ω (c α) (m α)
          set χ := fun u => cbarD l v ω (torChD (c α) u)
          set Γ := normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω
          have hΓadm := normGamma_admissible d L l v orbSign hsg (holeVec φ) Ω (c α) (m α) (hmL α) (z α) (hz_le1 α) ω
          have hpar := hsDistSq_parseval_bounds d n₀ s₀ μ Ωz χ (fun u _ => cbarD_norm_sq l v ω _) Γ hΓadm
          have hL := hL21 ω α
          -- Bound `∑ u, wt (torChD u) ≤ |S_W| * 4 * (1 + μ * d * rW^2) * boundaryB`
          have hwt_sum : ∑ u : ↥Ωz, wt (torChD (c α) u.1) ≤
              4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2) * boundaryB d μ Ωz χ := by
            have hwt_le_SW : ∀ u : ↥Ωz, wt (torChD (c α) u.1) ≤
                ∑ Δ ∈ S_W, ∑ a : Fin 3, (magField Ωz χ (u.1 + Δ) a - magField Ωz χ u.1 a) ^ 2 := fun u => by
              let y := torChD (c α) u.1
              let Sx := Ωᶜ.filter fun x => y ∈ windowBox d L R ℓ x
              let φΔ (x : Site d.toNat L) : Fin d.toNat → ℤ := fun j => torusCoord (x j - y j)
              have hmaps : ∀ x ∈ Sx, φΔ x ∈ S_W := fun x hx => by
                have hyx := (Finset.mem_filter.mp hx).2
                refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
                have hbd := (Finset.mem_filter.mp hyx).2 j
                have hmin := torusCoord_min (a := x j - y j) (n := -torusCoord (y j - x j)) (by
                  rw [Int.cast_neg, torusCoord_cast]; ring)
                rw [abs_neg] at hmin
                have habs : |(torusCoord (y j - x j) : ℝ)| ≤ ℓ * R / 2 := hbd
                have hrW : ℓ * R / 2 ≤ (rW : ℝ) := Nat.le_ceil _
                have hleR : |(φΔ x j : ℝ)| ≤ (rW : ℝ) := by
                  have hminR : |(φΔ x j : ℝ)| ≤ |(torusCoord (y j - x j) : ℝ)| := by exact_mod_cast hmin
                  linarith
                have hleZ : |φΔ x j| ≤ (rW : ℤ) := by exact_mod_cast hleR
                exact abs_le.mp hleZ
              have hinjΔ : Set.InjOn φΔ (Sx : Set (Site d.toNat L)) := fun x₁ _ x₂ _ heq => by
                funext j
                have h1 : x₁ j - y j = x₂ j - y j := by
                  rw [← torusCoord_cast (x₁ j - y j), ← torusCoord_cast (x₂ j - y j)]
                  exact congrArg (fun z : ℤ => (z : ZMod L)) (congrFun heq j)
                exact sub_left_inj.mp h1
              have hval1 : ∀ x ∈ Sx, ∑ a : Fin 3, (magField Ωz χ (u.1 + φΔ x) a - magField Ωz χ u.1 a) ^ 2 = 1 := fun x hx => by
                have hxout : x ∉ Ω := Finset.mem_compl.mp (Finset.mem_filter.mp hx).1
                have hpt : torChD (c α) (u.1 + φΔ x) = x := by
                  funext j; simp only [torChD, Pi.add_apply, φΔ, Int.cast_add, torusCoord_cast]
                  have : c α j + ((u.1 j : ℤ) : ZMod L) = y j := rfl
                  rw [← add_assoc, this]; ring
                have hnot : u.1 + φΔ x ∉ Ωz := fun hmem => hxout (hpt ▸ (mem_winOmega.mp hmem).2)
                have hmag : ∀ a : Fin 3, (magField Ωz χ (u.1 + φΔ x) a - magField Ωz χ u.1 a) ^ 2 =
                    (blochVec (χ u.1) a) ^ 2 := fun a => by simp [magField, hnot, u.2]
                simp_rw [hmag]
                exact blochVec_norm_sq_eq_one (cbarD_norm_sq l v ω _)
              calc wt y = (Sx.card : ℝ) := rfl
                _ = ∑ x ∈ Sx, (1 : ℝ) := by simp
                _ = ∑ x ∈ Sx, ∑ a : Fin 3, (magField Ωz χ (u.1 + φΔ x) a - magField Ωz χ u.1 a) ^ 2 :=
                    Finset.sum_congr rfl fun x hx => (hval1 x hx).symm
                _ = ∑ Δ ∈ Sx.image φΔ, ∑ a : Fin 3, (magField Ωz χ (u.1 + Δ) a - magField Ωz χ u.1 a) ^ 2 :=
                    (Finset.sum_image (f := fun Δ => ∑ a : Fin 3, (magField Ωz χ (u.1 + Δ) a - magField Ωz χ u.1 a) ^ 2) hinjΔ).symm
                _ ≤ ∑ Δ ∈ S_W, ∑ a : Fin 3, (magField Ωz χ (u.1 + Δ) a - magField Ωz χ u.1 a) ^ 2 :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
                      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            calc ∑ u : ↥Ωz, wt (torChD (c α) u.1)
                ≤ ∑ u : ↥Ωz, ∑ Δ ∈ S_W, ∑ a : Fin 3, (magField Ωz χ (u.1 + Δ) a - magField Ωz χ u.1 a) ^ 2 :=
                  Finset.sum_le_sum fun u _ => hwt_le_SW u
              _ = ∑ Δ ∈ S_W, ∑ u : ↥Ωz, ∑ a : Fin 3, (magField Ωz χ (u.1 + Δ) a - magField Ωz χ u.1 a) ^ 2 :=
                  Finset.sum_comm
              _ ≤ ∑ Δ ∈ S_W, ∑' x : Fin d.toNat → ℤ, ∑ a : Fin 3, (magField Ωz χ (x + Δ) a - magField Ωz χ x a) ^ 2 := by
                  refine Finset.sum_le_sum fun Δ _ => ?_
                  rw [Finset.sum_coe_sort Ωz (fun x => ∑ a : Fin 3, (magField Ωz χ (x + Δ) a - magField Ωz χ x a) ^ 2)]
                  have hsupp_fin : ∀ x : Fin d.toNat → ℤ, x ∉ Ωz ∪ Ωz.image (· - Δ) →
                      ∑ a : Fin 3, (magField Ωz χ (x + Δ) a - magField Ωz χ x a) ^ 2 = 0 := fun x hx => by
                    have h1 : x ∉ Ωz := fun h => hx (Finset.mem_union_left _ h)
                    have h2 : x + Δ ∉ Ωz := fun h => hx (Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨x + Δ, h, by abel⟩))
                    simp [magField, h1, h2]
                  rw [(hasSum_sum_of_ne_finset_zero hsupp_fin).tsum_eq]
                  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
              _ ≤ ∑ Δ ∈ S_W, 4 * (1 + μ * ∑ j : Fin d.toNat, ((Δ j : ℤ) : ℝ) ^ 2) * boundaryB d μ Ωz χ :=
                  Finset.sum_le_sum fun Δ _ => hL22a ω α Δ
              _ ≤ ∑ _Δ ∈ S_W, 4 * (1 + μ * d.toReal * (rW : ℝ) ^ 2) * boundaryB d μ Ωz χ := by
                  refine Finset.sum_le_sum fun Δ hΔ => ?_
                  have hB0 : 0 ≤ boundaryB d μ Ωz χ := by
                    unfold boundaryB; refine integral_nonneg fun K => mul_nonneg ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                    exact le_min (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hμ.le) zero_le_one
                  have hsq' := hSW_sq Δ hΔ
                  nlinarith [mul_le_mul_of_nonneg_left hsq' hμ.le]
              _ = 4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2) * boundaryB d μ Ωz χ := by
                  rw [Finset.sum_const, nsmul_eq_mul, hSW_card]; ring
          have hBbd : boundaryB d μ Ωz χ ≤ excessX d n₀ s₀ μ Ωz χ Γ / (c₁ * μ ^ (1 + d.toReal / 2)) := by
            have hW0 : 0 ≤ turnW d n₀ s₀ Ωz χ Γ :=
              (excessX_eq_pos_neg_sub_turnW d n₀ s₀ hn₀ hs₀ μ Ωz χ
                (fun u _ => cbarD_norm_sq l v ω _) Γ hΓadm).2
            rw [le_div_iff₀ (mul_pos hc₁ (Real.rpow_pos_of_pos hμ _))]
            nlinarith [hL.1, mul_nonneg hc₁.le hW0]
          have himp_nn : ∀ u : ↥Ωz, 0 ≤ ∑ a : Fin 2, ((Γ - Γ * Γ) (u, a) (u, a)).re := fun u => by
            have hsub := isAdmissibleGamma_imp_psd Ωz χ (fun u _ => cbarD_norm_sq l v ω _) Γ hΓadm
            refine Finset.sum_nonneg fun a _ => ?_
            have h := hsub.re_dotProduct_nonneg (Pi.single (u, a) (1 : ℂ))
            have hv : star (Pi.single (u, a) (1 : ℂ)) ⬝ᵥ (Γ - Γ * Γ) *ᵥ Pi.single (u, a) (1 : ℂ) = (Γ - Γ * Γ) (u, a) (u, a) := by
              rw [Matrix.mulVec_single, dotProduct, Finset.sum_eq_single (u, a)]
              · simp
              · intro j _ hj; simp [Pi.single_eq_of_ne hj]
              · intro h; exact absurd (Finset.mem_univ _) h
            simpa only [RCLike.re_to_complex, hv] using h
          have himp_eq : ∑ u : ↥Ωz, ∑ a : Fin 2, ((Γ - Γ * Γ) (u, a) (u, a)).re = impurityTrace Γ := by
            unfold impurityTrace; rw [Matrix.trace, Fintype.sum_prod_type, Complex.re_sum]
            exact Finset.sum_congr rfl fun u _ => by rw [Complex.re_sum]; rfl
          calc ∑ u : ↥Ωz, wt (torChD (c α) u.1) * ∑ a : Fin 2, (Γ (u, a) (u, a)).re
              ≤ ∑ u : ↥Ωz, wt (torChD (c α) u.1) *
                  (∑ a : Fin 2, ((Γ - Γ * Γ) (u, a) (u, a)).re + 2 * colErrSq d n₀ s₀ μ Ωz χ Γ u + 2 * fermiRho d n₀ s₀ μ) :=
                Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hpar.2.2.2 u) (Nat.cast_nonneg _)
            _ ≤ ∑ u : ↥Ωz, ((W0.card : ℝ) * (∑ a : Fin 2, ((Γ - Γ * Γ) (u, a) (u, a)).re + 2 * colErrSq d n₀ s₀ μ Ωz χ Γ u) +
                  2 * fermiRho d n₀ s₀ μ * wt (torChD (c α) u.1)) := by
                refine Finset.sum_le_sum fun u _ => ?_
                have h1 := mul_le_mul_of_nonneg_right (hwt_le (torChD (c α) u.1))
                  (add_nonneg (himp_nn u) (mul_nonneg zero_le_two (hpar.1 u)))
                linarith
            _ = (W0.card : ℝ) * (impurityTrace Γ + 2 * hsDistSq d n₀ s₀ μ Ωz χ Γ) +
                  2 * fermiRho d n₀ s₀ μ * ∑ u : ↥Ωz, wt (torChD (c α) u.1) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
                  ← Finset.mul_sum, himp_eq, hpar.2.1]
            _ ≤ 5 * (W0.card : ℝ) * _ +
                  8 * fermiRho d n₀ s₀ μ * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2) /
                    (c₁ * μ ^ (1 + d.toReal / 2)) * excessX d n₀ s₀ μ Ωz χ Γ := by
                refine add_le_add ?_ ?_
                · have h1 : impurityTrace Γ + 2 * hsDistSq d n₀ s₀ μ Ωz χ Γ ≤
                      5 * (C_21 * (μ ^ (d.toReal / 2) * (Ωz.card : ℝ)) ^ (1 / 2 : ℝ) *
                        (μ⁻¹ * excessX d n₀ s₀ μ Ωz χ Γ) ^ (1 / 2 : ℝ) +
                        C_21 * (μ⁻¹ * excessX d n₀ s₀ μ Ωz χ Γ)) := by linarith [hL.2.2.2.2.2.1, hL.2.1]
                  have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg W0.card : (0 : ℝ) ≤ _)
                  linarith
                · have hd_nn : 0 ≤ d.toReal := by cases d <;> norm_num [Dim.toReal]
                  have h2 := mul_le_mul_of_nonneg_left (hwt_sum.trans
                    (mul_le_mul_of_nonneg_left hBbd (by positivity))) (mul_nonneg zero_le_two hρ_nn)
                  linarith [show 2 * fermiRho d n₀ s₀ μ * (4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat *
                      (1 + μ * d.toReal * (rW : ℝ) ^ 2) * (excessX d n₀ s₀ μ Ωz χ Γ / (c₁ * μ ^ (1 + d.toReal / 2)))) =
                    8 * fermiRho d n₀ s₀ μ * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2) /
                      (c₁ * μ ^ (1 + d.toReal / 2)) * excessX d n₀ s₀ μ Ωz χ Γ by ring]
        calc labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, ∑ u : ↥(winOmega Ω (c α) (m α)),
                wt (torChD (c α) u.1) * ∑ a : Fin 2, (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω (u, a) (u, a)).re
            ≤ labelWeight l v (holeVec φ) ω * ∑ α : Fin nW,
                (5 * (W0.card : ℝ) * (C_21 * (μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ)) ^ (1 / 2 : ℝ) *
                    (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                      (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) ^ (1 / 2 : ℝ) +
                  C_21 * (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                    (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) +
                8 * fermiRho d n₀ s₀ μ * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2) /
                  (c₁ * μ ^ (1 + d.toReal / 2)) * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
                    (fun u => cbarD l v ω (torChD (c α) u))
                    (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => hα_bd α) (hS_nn ω)
          _ = 5 * (W0.card : ℝ) * (labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, _) +
              8 * fermiRho d n₀ s₀ μ * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2) /
                (c₁ * μ ^ (1 + d.toReal / 2)) * (labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, _) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hB_sum_pt ω) (by positivity)) le_rfl
      have hmono : (∫ ω, (∑ y ∈ Ω, wt y * ∑ X : Finset (Site d.toNat L),
            if y ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0) ∂μall) ≤
          ∫ ω, (5 * (W0.card : ℝ) * (C_21 * t * (2 * μ ^ (d.toReal / 2) * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω +
              C_21 * (1 / (4 * t) + 1) * μ⁻¹ * (labelWeight l v (holeVec φ) ω *
                ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                  (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) +
            8 * fermiRho d n₀ s₀ μ * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2) /
              (c₁ * μ ^ (1 + d.toReal / 2)) * (labelWeight l v (holeVec φ) ω *
                ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                  (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) ∂μall :=
        integral_mono hint_lhs ((hint_B_lin.const_mul (5 * (W0.card : ℝ))).add (hint_X.const_mul _)) hptB
      rw [integral_add (hint_B_lin.const_mul _) (hint_X.const_mul _),
        integral_const_mul, integral_const_mul, hint_B_lin_eq] at hmono
      calc _ ≤ 5 * (W0.card : ℝ) * B_lin +
              8 * fermiRho d n₀ s₀ μ * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2) /
                (c₁ * μ ^ (1 + d.toReal / 2)) * X_tot := hmono
        _ = _ := by ring
    calc ∑ x ∈ Ωᶜ, tjEventAProb (windowBox d L R ℓ x) φ
        ≤ ∑ x ∈ Ωᶜ, ∑ y ∈ windowBox d L R ℓ x, vacProb y φ := Finset.sum_le_sum fun x _ => hunion x
      _ = _ := hsplit_xy
      _ ≤ _ := by linarith [htermA, htermB]
  exact ⟨hX_tot_nn, hpart2, hpart3⟩

private lemma qfState_basisProb_reindex {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W)
    (G : Matrix V V ℂ) (hG0 : G.PosSemidef)
    (Ge : Matrix W W ℂ) (hGe0 : Ge.PosSemidef)
    (hGe : ∀ s s' : W, Ge s s' = G (e.symm s) (e.symm s'))
    (T : Finset W) :
    basisProb (qfState Ge hGe0) T = basisProb (qfState G hG0) (T.map e.symm.toEmbedding) := by
  have hsub_sum : ∀ A : Finset W,
      ∑ S : Finset W, (if A ⊆ S then basisProb (qfState Ge hGe0) S else 0) =
      ∑ S : Finset W, (if A ⊆ S then basisProb (qfState G hG0) (S.map e.symm.toEmbedding) else 0) := fun A => by
    let xA : Fin A.card ↪ W := A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
    let yA : Fin A.card ↪ V := xA.trans e.symm.toEmbedding
    have h1 := qfState_site_det Ge hGe0 xA
    have h2 := qfState_site_det G hG0 yA
    have hiff1 : ∀ S : Finset W, (∀ a : Fin A.card, xA a ∈ S) ↔ A ⊆ S := fun S => by
      constructor
      · intro h s hs; simpa [xA] using h (A.equivFin ⟨s, hs⟩)
      · intro h a; exact h (A.equivFin.symm a).2
    have hiff2 : ∀ U : Finset V, (∀ a : Fin A.card, yA a ∈ U) ↔ A.map e.symm.toEmbedding ⊆ U := fun U => by
      constructor
      · intro h v hv
        obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hv
        simpa [yA, xA] using h (A.equivFin ⟨s, hs⟩)
      · intro h a
        exact h (Finset.mem_map.mpr ⟨xA a, (A.equivFin.symm a).2, rfl⟩)
    have hdet : (Matrix.of fun a b : Fin A.card => Ge (xA a) (xA b)).det =
        (Matrix.of fun a b : Fin A.card => G (yA a) (yA b)).det := by
      congr 1; ext a b; exact hGe (xA a) (xA b)
    have hsum1 : ∑ S : Finset W, (if A ⊆ S then basisProb (qfState Ge hGe0) S else 0) =
        ((Matrix.of fun a b : Fin A.card => Ge (xA a) (xA b)).det).re := by
      rw [← h1]; exact Finset.sum_congr rfl fun S _ => by by_cases h : A ⊆ S <;> simp [h, hiff1]
    have hsum2 : ∑ U : Finset V, (if A.map e.symm.toEmbedding ⊆ U then basisProb (qfState G hG0) U else 0) =
        ((Matrix.of fun a b : Fin A.card => G (yA a) (yA b)).det).re := by
      rw [← h2]; exact Finset.sum_congr rfl fun U _ => by
        by_cases h : A.map e.symm.toEmbedding ⊆ U <;> simp [h, hiff2]
    rw [hsum1, hdet, ← hsum2]
    refine Finset.sum_nbij' (fun U => U.map e.toEmbedding) (fun S => S.map e.symm.toEmbedding)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun U _ => by ext v; simp) (fun S _ => by ext s; simp) fun U _ => ?_
    have hiff : A.map e.symm.toEmbedding ⊆ U ↔ A ⊆ U.map e.toEmbedding := by
      constructor
      · intro h s hs
        have := h (Finset.mem_map.mpr ⟨s, hs, rfl⟩)
        exact Finset.mem_map.mpr ⟨e.symm s, this, Equiv.apply_symm_apply e s⟩
      · intro h v hv
        obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hv
        obtain ⟨v', hv', heq⟩ := Finset.mem_map.mp (h hs)
        simp only [Equiv.toEmbedding_apply] at heq ⊢
        have : e.symm s = v' := by rw [← heq, Equiv.symm_apply_apply]
        rwa [this]
    have hmap : (U.map e.toEmbedding).map e.symm.toEmbedding = U := by ext v; simp
    rw [hmap]; by_cases h : A ⊆ U.map e.toEmbedding <;> simp [h, hiff]
  -- Strong induction on `Fintype.card W - T.card`
  suffices hstrong : ∀ k : ℕ, ∀ A : Finset W, Fintype.card W - A.card = k →
      basisProb (qfState Ge hGe0) A = basisProb (qfState G hG0) (A.map e.symm.toEmbedding) from
    hstrong (Fintype.card W - T.card) T rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hk
    have hsum := hsub_sum A
    have hsplit : ∀ (g : Finset W → ℝ),
        (∑ S : Finset W, if A ⊆ S then g S else 0) =
        g A + ∑ S ∈ Finset.univ.erase A, if A ⊆ S then g S else 0 := fun g => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ A), ite_eq_left (Finset.Subset.refl A)]
    rw [hsplit (fun S => basisProb (qfState Ge hGe0) S),
      hsplit (fun S => basisProb (qfState G hG0) (S.map e.symm.toEmbedding))] at hsum
    have hrest : ∑ S ∈ Finset.univ.erase A, (if A ⊆ S then basisProb (qfState Ge hGe0) S else 0) =
        ∑ S ∈ Finset.univ.erase A, (if A ⊆ S then basisProb (qfState G hG0) (S.map e.symm.toEmbedding) else 0) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      by_cases hAS : A ⊆ S
      · rw [ite_eq_left hAS, ite_eq_left hAS]
        have hlt : A.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hAS, (Finset.ne_of_mem_erase hS).symm⟩)
        have hScard : S.card ≤ Fintype.card W := Finset.card_le_univ S
        exact ih (Fintype.card W - S.card) (by omega) S rfl
      · rw [ite_eq_right hAS, ite_eq_right hAS]
    linarith

private lemma hermitian_sum_sqrt_eigenvalues_eq_of_charpoly {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {B₁ : Matrix β β ℂ} {B₂ : Matrix α α ℂ}
    (h₁ : B₁.IsHermitian) (h₂ : B₂.IsHermitian) (hcp : B₁.charpoly = B₂.charpoly) :
    ∑ i : β, Real.sqrt (h₁.eigenvalues i) = ∑ i : α, Real.sqrt (h₂.eigenvalues i) := by
  have hroots : Multiset.map (RCLike.ofReal (K := ℂ) ∘ h₁.eigenvalues) Finset.univ.val =
      Multiset.map (RCLike.ofReal (K := ℂ) ∘ h₂.eigenvalues) Finset.univ.val := by
    rw [← h₁.roots_charpoly_eq_eigenvalues, ← h₂.roots_charpoly_eq_eigenvalues]
    exact congrArg Polynomial.roots hcp
  have hmap1 : Multiset.map (Real.sqrt ∘ Complex.re)
      (Multiset.map (RCLike.ofReal (K := ℂ) ∘ h₁.eigenvalues) Finset.univ.val) =
      Multiset.map (fun i : β => Real.sqrt (h₁.eigenvalues i)) Finset.univ.val := by
    rw [Multiset.map_map]; rfl
  have hmap2 : Multiset.map (Real.sqrt ∘ Complex.re)
      (Multiset.map (RCLike.ofReal (K := ℂ) ∘ h₂.eigenvalues) Finset.univ.val) =
      Multiset.map (fun i : α => Real.sqrt (h₂.eigenvalues i)) Finset.univ.val := by
    rw [Multiset.map_map]; rfl
  calc ∑ i : β, Real.sqrt (h₁.eigenvalues i)
      = (Multiset.map (fun i : β => Real.sqrt (h₁.eigenvalues i)) Finset.univ.val).sum := rfl
    _ = (Multiset.map (Real.sqrt ∘ Complex.re)
          (Multiset.map (RCLike.ofReal (K := ℂ) ∘ h₁.eigenvalues) Finset.univ.val)).sum := by
        rw [hmap1]
    _ = (Multiset.map (Real.sqrt ∘ Complex.re)
          (Multiset.map (RCLike.ofReal (K := ℂ) ∘ h₂.eigenvalues) Finset.univ.val)).sum := by
        rw [hroots]
    _ = (Multiset.map (fun i : α => Real.sqrt (h₂.eigenvalues i)) Finset.univ.val).sum := by
        rw [hmap2]
    _ = ∑ i : α, Real.sqrt (h₂.eigenvalues i) := rfl

private lemma matTraceNorm_reindex {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (A : Matrix α α ℂ) :
    Holes.matTraceNorm (Matrix.reindex e e A) = Holes.matTraceNorm A := by
  unfold Holes.matTraceNorm
  have hB_eq : (Matrix.reindex e e A)ᴴ * Matrix.reindex e e A = Matrix.reindex e e (Aᴴ * A) := by
    ext s s'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun a _ => by simp
  exact hermitian_sum_sqrt_eigenvalues_eq_of_charpoly
    (Matrix.posSemidef_conjTranspose_mul_self (Matrix.reindex e e A)).isHermitian
    (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
    (by rw [hB_eq, Matrix.charpoly_reindex])

private def rowErrSq (d : Dim) (n₀ s₀ : ℕ) (μ : ℝ) (Ωz : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ) (Γ : Matrix (↥Ωz × Fin 2) (↥Ωz × Fin 2) ℂ) (v : ↥Ωz) : ℝ :=
  ∑ u : ↥Ωz, ∑ b : Fin 2, ∑ a : Fin 2,
    ‖Γ (v, b) (u, a) - fermiProjMat d n₀ s₀ μ Ωz χ (v, b) (u, a)‖ ^ 2

set_option maxHeartbeats 2400000 in
/-- Pointwise-in-`(ω, x)` window hole-law comparison for a good site `x ∈ Ω ∩ good` (Case 2).
Uses gauge-phase unitary rotation, `state_expect_sub_qfState_le`, `re_trace_proj_mul_le_matTraceNorm`,
`traceNorm_diag_mul_psd_sub`, `traceNorm_window_gamma_sub_fermiMat`, and AM-GM! -/
private lemma pointwise_good_window_hole_bound (d : Dim) (L : ℕ) [NeZero L]
    (R ℓ : ℝ) (hR : 0 < R) (hℓ : 0 < ℓ)
    {h : ℕ} (φ : TJConf (Site d.toNat L) → ℂ) (hφ : SuppOn (fun η => (holes η).card = h) φ)
    (Ω : Finset (Site d.toNat L))
    (n₀ s₀ l : ℕ) (μ : ℝ) (v : Site d.toNat L)
    {nW M : ℕ} (c : Fin nW → Site d.toNat L) (m : Fin nW → Fin d.toNat → ℕ)
    (z : Fin nW → Site d.toNat L → ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (hML : 2 * M + 2 ≤ L) (hm : ∀ α j, m α j ≤ M)
    (hsupp : ∀ α x, z α x ≠ 0 →
      ∃ u : Fin d.toNat → ℕ, (∀ j, 1 ≤ u j ∧ u j + 1 < m α j) ∧ x = torPt (c α) u)
    (hsq : ∀ x, ∑ α, z α x ^ 2 = 1)
    (hdiff : ∀ x a, ∑ α, (z α (x + Pi.single a 1) - z α x) ^ 2 ≤ ζ * (1 / R) ^ 2)
    (hQcov : (∑ α, ((boxPts (m α)).card : ℝ)) ≤ (1 + ζ) * (torusSites d L : ℝ))
    (hζ_small : d.toReal * (ℓ / 2) * Real.sqrt ζ ≤ 1 / 2)
    (F : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ) {M_F : ℝ} (hMF : 0 ≤ M_F)
    (hF_bd : ∀ ξ, |F ξ| ≤ M_F)
    {K : ℕ} (u_mode : Fin K → (↥(windowBox d L R ℓ 0) → ℂ))
    (hu_orth : ∀ r s : Fin K, star (u_mode r) ⬝ᵥ u_mode s = if r = s then 1 else 0)
    (r_cut : ℝ) (hr_cut : 0 ≤ r_cut)
    {t t₁ : ℝ} (ht : 0 < t) (ht₁ : 0 < t₁)
    (ω : Site d.toNat L → Label (Site d.toNat L))
    (x : Site d.toNat L) (hxΩ : x ∈ Ω)
    (α : Fin nW) (hα1 : z α x ^ 2 = 1) :
    let W0 := windowBox d L R ℓ 0
    let F_W := fermiMat d L R ℓ n₀ s₀ μ
    let hFW := fermiMat_posSemidef_and_le_one d L R ℓ n₀ s₀ μ
    let P_K : Matrix ↥W0 ↥W0 ℂ := ∑ r : Fin K, Matrix.vecMulVec (u_mode r) (star (u_mode r))
    let τ_K : ℝ := ((1 - P_K) * F_W).trace.re
    let C_K : ℝ := (8 : ℝ) ^ K * (2 * (Nat.factorial K : ℝ) * (K : ℝ) + 1)
    let Ωz := winOmega Ω (c α) (m α)
    let χ := fun u => cbarD l v ω (torChD (c α) u)
    let Γ := normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω
    let rN : ℕ := ⌈ℓ * R / 2 + r_cut⌉₊
    let S_near : Finset (Fin d.toNat → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(rN : ℤ)) (rN : ℤ)
    let tail_ε : ℝ := ∑' z : Fin d.toNat → ℤ,
      if r_cut ^ 2 ≤ ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 then ‖fermiHat d n₀ s₀ μ z‖ ^ 2 else 0
    let Sω := labelWeight l v (holeVec φ) ω
    ∃ u₀ : ↥Ωz, torChD (c α) u₀.1 = x ∧
      let pos (y : ↥W0) : Fin d.toNat → ℤ := fun j => u₀.1 j + torusCoord (y.1 j)
      let occ_out : ℝ := ∑ y : ↥W0, if x + y.1 ∉ Ω then
        ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0
      let occ_all : ℝ := ∑ y : ↥W0,
        ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0
      let loc_imp : ℝ := ∑ y : ↥W0, if h : pos y ∈ Ωz then
        ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, h⟩, a) (⟨pos y, h⟩, a)).re else 0
      let loc_col : ℝ := ∑ y : ↥W0, if h : pos y ∈ Ωz then
        colErrSq d n₀ s₀ μ Ωz χ Γ ⟨pos y, h⟩ else 0
      let loc_row : ℝ := ∑ y : ↥W0, if h : pos y ∈ Ωz then
        rowErrSq d n₀ s₀ μ Ωz χ Γ ⟨pos y, h⟩ else 0
      let loc_magW : ℝ := ∑ y : ↥W0, ∑ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2
      let loc_magN : ℝ := ∑ Δ ∈ S_near, ∑ a : Fin 3, (magField Ωz χ (u₀.1 + Δ) a - magField Ωz χ u₀.1 a) ^ 2
      let E_tr_lin : ℝ :=
        (3 * t₁) * occ_all +
        (3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ s₀ μ + (W0.card : ℝ) * tail_ε +
          (1 / (2 * t₁)) * (8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ))) * Sω +
        (1 / (2 * t₁)) * occ_out +
        ((1 + 2 / t₁) * loc_imp + (4 / t₁) * loc_col + (1 / (2 * t₁)) * loc_row +
          fermiRho d n₀ s₀ μ * ((9 / (2 * t₁) + 1) * loc_magW + loc_magN)) * Sω
      let E_imp_lin : ℝ := 4 * loc_imp * Sω + occ_out
      |∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
          F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) -
        Sω * ∫ ξ, F ξ ∂(qfPointLaw d L R ℓ hR F_W hFW.1 hFW.2 : Measure (PointConfig d.toNat ℓ))| ≤
      M_F * ((8 * Real.sqrt (max 0 τ_K) + (4 + C_K) * t) * Sω +
        (1 / t + C_K) * E_tr_lin + (C_K / (4 * t)) * E_imp_lin) := by
  intro W0 F_W hFW P_K τ_K C_K Ωz χ Γ rN S_near tail_ε Sω
  have hsg := orbSign_isSignRule d L
  have hmL : ∀ β j, m β j ≤ L := fun β j => by have := hm β j; omega
  have hz_le1 : ∀ β y, |z β y| ≤ 1 := fun β y => by
    have h1 : z β y ^ 2 ≤ 1 := by
      rw [← hsq y]; exact Finset.single_le_sum (fun γ _ => sq_nonneg (z γ y)) (Finset.mem_univ β)
    rw [← sq_abs] at h1; nlinarith [abs_nonneg (z β y)]
  have hS_nn : 0 ≤ Sω := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hρ_nn : 0 ≤ fermiRho d n₀ s₀ μ := integral_nonneg fun p => (fermiInd_bounds d n₀ s₀ μ p).1
  have hzα_ne : z α x ≠ 0 := fun h0 => by simp [h0] at hα1
  obtain ⟨u₀N, hu₀N, hxu₀⟩ := hsupp α x hzα_ne
  let u₀Z : Fin d.toNat → ℤ := fun j => (u₀N j : ℤ)
  have hu₀_pt : torChD (c α) u₀Z = x := by
    rw [hxu₀]; funext j; simp [torChD, torPt, u₀Z]
  have hu₀_mem : u₀Z ∈ Ωz := mem_winOmega.mpr
    ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr ⟨by positivity, by have := hu₀N j; dsimp only [u₀Z]; omega⟩,
      hu₀_pt ▸ hxΩ⟩
  let u₀ : ↥Ωz := ⟨u₀Z, hu₀_mem⟩
  refine ⟨u₀, hu₀_pt, ?_⟩
  dsimp only
  let pos (y : ↥W0) : Fin d.toNat → ℤ := fun j => u₀.1 j + torusCoord (y.1 j)
  have hpos_inj : Function.Injective pos := fun y₁ y₂ h => Subtype.ext <| funext fun j => by
    have hj := congrFun h j
    have htc : torusCoord (y₁.1 j) = torusCoord (y₂.1 j) := add_left_cancel hj
    rw [← torusCoord_cast (y₁.1 j), ← torusCoord_cast (y₂.1 j), htc]
  have hpos_ch : ∀ y : ↥W0, torChD (c α) (pos y) = x + y.1 := fun y => by
    funext j; simp only [torChD, pos, Pi.add_apply, Int.cast_add, torusCoord_cast]
    have h0 : c α j + ((u₀.1 j : ℤ) : ZMod L) = x j := congrFun hu₀_pt j
    rw [← add_assoc, h0]
  have hcov := good_sites_cover_props d L hζ (one_div_pos.mpr hR) c m z hsupp hsq hdiff hQcov
  have hz_var : ∀ y : ↥W0, |z α (x + y.1) - z α x| ≤ d.toReal * (ℓ / 2) * Real.sqrt ζ := fun y => by
    have h1 := hcov.2.2 α x (x + y.1) (ℓ * R / 2) (by positivity) fun j => by
      have hbd := (Finset.mem_filter.mp y.2).2 j
      simp only [Pi.zero_apply, sub_zero] at hbd
      simpa [add_sub_cancel_left] using hbd
    calc |z α (x + y.1) - z α x|
        ≤ d.toReal * (ℓ * R / 2) * (Real.sqrt ζ * (1 / R)) := h1
      _ = d.toReal * (ℓ / 2) * Real.sqrt ζ := by field_simp [hR.ne']
  have hpos_box : ∀ y : ↥W0, pos y ∈ boxZD (m α) := fun y => by
    have hne : z α (x + y.1) ≠ 0 := fun h0 => by
      have h1 := hz_var y; rw [h0, zero_sub, abs_neg] at h1
      have h2 : |z α x| = 1 := by nlinarith [sq_abs (z α x), abs_nonneg (z α x)]
      linarith
    obtain ⟨uN, huN, hxy⟩ := hsupp α (x + y.1) hne
    let uZ : Fin d.toNat → ℤ := fun j => (uN j : ℤ)
    have hu_eq : uZ = pos y := funext fun j => by
      have hdiff_mod : ((uZ j - u₀.1 j : ℤ) : ZMod L) = y.1 j := by
        have h1 : c α j + ((uZ j : ℤ) : ZMod L) = x j + y.1 j := by
          have := congrFun hxy j; simpa [torPt, uZ] using this.symm
        have h2 : c α j + ((u₀.1 j : ℤ) : ZMod L) = x j := congrFun hu₀_pt j
        rw [Int.cast_sub]; linear_combination h1 - h2
      have hbound : 2 * |uZ j - u₀.1 j| < (L : ℤ) := by
        have h1 := huN j; have h2 := hu₀N j; have h3 := hm α j
        have habs : |uZ j - u₀.1 j| < (M : ℤ) := abs_lt.mpr ⟨by dsimp [uZ, u₀, u₀Z]; omega, by dsimp [uZ, u₀, u₀Z]; omega⟩
        omega
      have htc : torusCoord (y.1 j) = uZ j - u₀.1 j := by
        rw [← hdiff_mod]; exact torusCoord_of_abs_lt_half hbound
      dsimp only [pos]; linarith
    rw [← hu_eq]
    exact Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr ⟨by positivity, by have := huN j; dsimp only [uZ]; omega⟩
  have hpos_mem_iff : ∀ y : ↥W0, pos y ∈ Ωz ↔ x + y.1 ∈ Ω := fun y => by
    rw [mem_winOmega, hpos_ch y]; exact ⟨fun h => h.2, fun h => ⟨hpos_box y, h⟩⟩
  by_cases hS0 : Sω = 0
  · have hF0 : ∀ X, ampl (cellIdx l v) X ω (holeVec φ X) = 0 := fun X => by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun X _ => sq_nonneg ‖ampl (cellIdx l v) X ω (holeVec φ X)‖)).1
        hS0 X (Finset.mem_univ X)
      simpa using h1
    have hlhs0 : ∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
        F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) = 0 :=
      Finset.sum_eq_zero fun X _ => by simp [hF0 X]
    have hocc0 : (∑ y : ↥W0, ∑ X : Finset (Site d.toNat L),
        if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun X _ => by split_ifs <;> simp [hF0 X]
    have hocc_out0 : (∑ y : ↥W0, if x + y.1 ∉ Ω then ∑ X : Finset (Site d.toNat L),
        if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0) = 0 :=
      Finset.sum_eq_zero fun y _ => by
        split_ifs
        · rfl
        · exact Finset.sum_eq_zero fun X _ => by split_ifs <;> simp [hF0 X]
    rw [hlhs0, hS0, zero_mul, sub_zero, abs_zero, hocc0, hocc_out0]
    simp only [mul_zero, add_zero]; exact le_rfl
  have hSpos : 0 < Sω := lt_of_le_of_ne hS_nn (Ne.symm hS0)
  let ψω : Fock (Site d.toNat L) :=
    WithLp.toLp 2 fun X => ((Real.sqrt Sω)⁻¹ : ℂ) * ampl (cellIdx l v) X ω (holeVec φ X)
  have hψω_supp : ∀ X : Finset (Site d.toNat L), X.card ≠ h → ψω X = 0 := fun X hX => by
    change ((Real.sqrt Sω)⁻¹ : ℂ) * ampl (cellIdx l v) X ω (holeVec φ X) = 0
    have hf0 : holeVec φ X = 0 := funext fun σ => by
      unfold holeVec; split_ifs with h0
      · have hcard : (holes (mkConf X σ)).card = X.card := by
          congr 1; ext y; simp [mkConf]
        exact hφ (mkConf X σ) (by dsimp only; rw [hcard]; exact hX)
      · rfl
    have ha0 : ampl (cellIdx l v) X ω (holeVec φ X) = 0 := by unfold ampl; rw [hf0]; simp
    rw [ha0, mul_zero]
  have hψω_bp : ∀ X : Finset (Site d.toNat L),
      basisProb (pureOp ψω) X = Sω⁻¹ * ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 := fun X => by
    unfold basisProb pureOp; simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_smul_right]
    have hinner : ∀ φ' : Fock (Site d.toNat L), ⟪EuclideanSpace.single X (1 : ℂ), φ'⟫_ℂ = φ' X := fun φ' => by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [hinner, ← inner_conj_symm, hinner]
    change ((starRingEnd ℂ) (ψω X) * ψω X).re = _
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    change ‖((Real.sqrt Sω)⁻¹ : ℂ) * ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 = _
    rw [norm_mul, mul_pow, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hS_nn]
  have hψω_tr : LinearMap.trace ℂ (Fock (Site d.toNat L)) (pureOp ψω) = 1 := by
    rw [← one_mul (pureOp ψω), trace_pureOp', Module.End.one_apply, PiLp.inner_apply]
    have h1 : ∀ X : Finset (Site d.toNat L), ⟪ψω X, ψω X⟫_ℂ =
        ((Sω⁻¹ * ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 : ℝ) : ℂ) := fun X => by
      rw [RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow]
      congr 1; change ‖((Real.sqrt Sω)⁻¹ : ℂ) * ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 = _
      rw [norm_mul, mul_pow, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hS_nn]
    simp_rw [h1, ← Complex.ofReal_sum, ← Finset.mul_sum]
    change ((Sω⁻¹ * Sω : ℝ) : ℂ) = 1
    rw [inv_mul_cancel₀ hS0, Complex.ofReal_one]
  have hphase_ex : ∀ y : ↥W0, ∃ (u : ℂ) (r : ℝ), ‖u‖ = 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧
      (pos y ∈ Ωz → star (χ u₀.1) ⬝ᵥ χ (pos y) = u * (r : ℂ) ∧
        1 - r ≤ (1 / 2 : ℝ) * ∑ a : Fin 3, (blochVec (χ (pos y)) a - blochVec (χ u₀.1) a) ^ 2) := fun y => by
    by_cases hy : pos y ∈ Ωz
    · obtain ⟨u, r, hu, hr0, hr1, hur, hbd⟩ := Holes.gauge_phase_bound (χ u₀.1) (χ (pos y))
        (cbarD_norm_sq l v ω _) (cbarD_norm_sq l v ω _)
      have hsu : star u * u = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hu]; norm_num
      have hur' : star (χ u₀.1) ⬝ᵥ χ (pos y) = star u * (r : ℂ) := by
        rw [← hur, ← mul_assoc, hsu, one_mul]
      have hsum_nn : 0 ≤ ∑ a : Fin 3, (blochVec (χ (pos y)) a - blochVec (χ u₀.1) a) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact ⟨star u, r, by simpa using hu, hr0, hr1, fun _ => ⟨hur', hbd.trans (by linarith)⟩⟩
    · exact ⟨1, 0, norm_one, le_rfl, zero_le_one, fun h => absurd h hy⟩
  choose u_ph r_ph hu_ph hr0_ph hr1_ph hph_spec using hphase_ex
  let W_x := windowBox d L R ℓ x
  let u_site (s : Site d.toNat L) : ℂ := if h : s - x ∈ W0 then u_ph ⟨s - x, h⟩ else 1
  have hu_site_norm : ∀ s, ‖u_site s‖ = 1 := fun s => by
    dsimp only [u_site]; split_ifs with hs
    · exact hu_ph ⟨s - x, hs⟩
    · exact norm_one
  have hu_site_W : ∀ y : ↥W0, u_site (x + y.1) = u_ph y := fun y => by
    dsimp only [u_site]
    have hsub : x + y.1 - x = y.1 := add_sub_cancel_left x y.1
    rw [dite_eq_left (hsub.symm ▸ y.2)]; congr 1; exact Subtype.ext hsub
  let ψ' : Fock (Site d.toNat L) := WithLp.toLp 2 fun S => (∏ s ∈ S, u_site s) * ψω S
  have hgp := gauge_phase_pureOp ψω u_site hu_site_norm
  let eWx : ↥W0 ≃ ↥W_x :=
    { toFun := fun y => ⟨x + y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
        simpa [Pi.add_apply] using (Finset.mem_filter.mp y.2).2 j⟩⟩
      invFun := fun s => ⟨s.1 - x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
        simpa [Pi.sub_apply] using (Finset.mem_filter.mp s.2).2 j⟩⟩
      left_inv := fun y => Subtype.ext (add_sub_cancel_left x y.1)
      right_inv := fun s => Subtype.ext (add_sub_cancel x s.1) }
  let u_Wx : Fin K → (↥W_x → ℂ) := fun r s => u_mode r (eWx.symm s)
  have hu_Wx_orth : ∀ r s : Fin K, star (u_Wx r) ⬝ᵥ u_Wx s = if r = s then 1 else 0 := fun r s => by
    simp only [dotProduct, u_Wx, Pi.star_apply]
    rw [eWx.symm.sum_comp (fun y => star (u_mode r y) * u_mode s y)]
    exact hu_orth r s
  let F_Wx : Matrix ↥W_x ↥W_x ℂ := Matrix.of fun s s' => F_W (eWx.symm s) (eWx.symm s')
  have hFWx_psd : F_Wx.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w => ?_⟩
    · ext s s'; simp only [Matrix.conjTranspose_apply, F_Wx, Matrix.of_apply]
      have := congrFun (congrFun hFW.1.isHermitian.eq (eWx.symm s)) (eWx.symm s')
      simpa [Matrix.conjTranspose_apply] using this
    · have hq : star w ⬝ᵥ F_Wx *ᵥ w = star (w ∘ eWx) ⬝ᵥ F_W *ᵥ (w ∘ eWx) := by
        simp only [dotProduct, Matrix.mulVec, F_Wx, Matrix.of_apply, Pi.star_apply, Function.comp_apply]
        rw [← eWx.sum_comp]
        refine Finset.sum_congr rfl fun y _ => by
          rw [Equiv.symm_apply_apply, ← eWx.sum_comp]
          exact congrArg _ (Finset.sum_congr rfl fun y' _ => by rw [Equiv.symm_apply_apply])
      rw [hq]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hFW.1).2 (w ∘ eWx)
  have h1FWx_psd : (1 - F_Wx).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.IsHermitian.sub Matrix.isHermitian_one hFWx_psd.isHermitian, fun w => ?_⟩
    have hq : star w ⬝ᵥ (1 - F_Wx) *ᵥ w = star (w ∘ eWx) ⬝ᵥ (1 - F_W) *ᵥ (w ∘ eWx) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      congr 1
      · simp only [dotProduct, Pi.star_apply, Function.comp_apply]
        exact (eWx.sum_comp (fun s => star (w s) * w s)).symm
      · simp only [dotProduct, Matrix.mulVec, F_Wx, Matrix.of_apply, Pi.star_apply, Function.comp_apply]
        rw [← eWx.sum_comp]; refine Finset.sum_congr rfl fun y _ => by
          rw [Equiv.symm_apply_apply, ← eWx.sum_comp]
          exact congrArg _ (Finset.sum_congr rfl fun y' _ => by rw [Equiv.symm_apply_apply])
    rw [hq]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hFW.2).2 (w ∘ eWx)
  let f_Wx : Finset ↥W_x → ℝ := fun T => F (qfConfig d L R ℓ hR (T.map eWx.symm.toEmbedding))
  have hf_Wx_bd : ∀ T, |f_Wx T| ≤ M_F := fun T => hF_bd _
  have hρ'_pos : (pureOp ψ').IsPositive := by
    refine ⟨fun u v => ?_, fun u => ?_⟩
    · simp only [pureOp, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_left, inner_smul_right]
      rw [inner_conj_symm u ψ']; ring
    · simp only [pureOp, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_left, RCLike.re_to_complex,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact sq_nonneg _
  have hρ'_tr : LinearMap.trace ℂ (Fock (Site d.toNat L)) (pureOp ψ') = 1 := hgp.2.2.1.trans hψω_tr
  have hmain := state_expect_sub_qfState_le W_x u_Wx hu_Wx_orth (pureOp ψ') hρ'_pos hρ'_tr
    (fun {p q} => pureOp_numberConserving h ψ' (hgp.2.1 h hψω_supp))
    F_Wx hFWx_psd h1FWx_psd f_Wx hMF hf_Wx_bd
  have hLHS_id : ∑ S : Finset (Site d.toNat L), basisProb (pureOp ψ') S *
        f_Wx (Finset.univ.filter fun s : ↥W_x => s.1 ∈ S) =
      Sω⁻¹ * ∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
        F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [hgp.1 X, hψω_bp X, mul_assoc]; congr 1
    dsimp only [f_Wx]
    refine congrArg (‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 * ·)
      (congrArg F (congrArg (qfConfig d L R ℓ hR) ?_))
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨s, hsX, rfl⟩
      have hxs : x + (eWx.symm s).1 = s.1 := add_sub_cancel x s.1
      rwa [hxs]
    · intro hyX; exact ⟨eWx y, hyX, Equiv.symm_apply_apply eWx y⟩
  have hRHS_id : ∑ T : Finset ↥W_x, basisProb (qfState F_Wx hFWx_psd) T * f_Wx T =
      ∫ ξ, F ξ ∂(qfPointLaw d L R ℓ hR F_W hFW.1 hFW.2 : Measure (PointConfig d.toNat ℓ)) := by
    have hint_qf : ∫ ξ, F ξ ∂(qfPointLaw d L R ℓ hR F_W hFW.1 hFW.2 : Measure (PointConfig d.toNat ℓ)) =
        ∑ T : Finset ↥W0, basisProb (qfState F_W hFW.1) T * F (qfConfig d L R ℓ hR T) := by
      change ∫ ξ, F ξ ∂(∑ T : Finset ↥W0,
          ENNReal.ofReal (basisProb (qfState F_W hFW.1) T) • Measure.dirac (qfConfig d L R ℓ hR T)) = _
      rw [integral_finset_sum_dirac Finset.univ (fun T : Finset ↥W0 => basisProb (qfState F_W hFW.1) T)
        (fun T _ => basisProb_nonneg (qfState_isPositive F_W hFW.1 hFW.2) T)
        (qfConfig d L R ℓ hR) F F.continuous.stronglyMeasurable]
      simp [smul_eq_mul]
    rw [hint_qf]
    refine Finset.sum_nbij' (fun T => T.map eWx.symm.toEmbedding) (fun T => T.map eWx.toEmbedding)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun T _ => by ext s; simp) (fun T _ => by ext y; simp) fun T _ => ?_
    exact congrArg (· * f_Wx T) (qfState_basisProb_reindex eWx F_W hFW.1 F_Wx hFWx_psd (fun _ _ => rfl) T)
  let γ'_W : Matrix ↥W0 ↥W0 ℂ := Matrix.of fun y y' => oneRDM (pureOp ψ') (x + y.1) (x + y'.1)
  let γ'_Wx : Matrix ↥W_x ↥W_x ℂ := Matrix.of fun s s' => oneRDM (pureOp ψ') s.1 s'.1
  have hγ'_Wx_reindex : γ'_Wx - F_Wx = Matrix.reindex eWx eWx (γ'_W - F_W) := by
    ext s s'; simp only [Matrix.sub_apply, γ'_Wx, F_Wx, γ'_W, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, eWx, Equiv.coe_fn_symm_mk, add_sub_cancel]
  have htn_relabel : Holes.matTraceNorm (γ'_Wx - F_Wx) = Holes.matTraceNorm (γ'_W - F_W) := by
    rw [hγ'_Wx_reindex, matTraceNorm_reindex]
  have htr_relabel : ∀ (A B : Matrix ↥W0 ↥W0 ℂ),
      ((Matrix.reindex eWx eWx A) * (Matrix.reindex eWx eWx B)).trace.re = (A * B).trace.re := fun A B => by
    rw [Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum, ← eWx.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    congr 1; rw [← eWx.sum_comp]; exact Finset.sum_congr rfl fun y' _ => by rw [Equiv.symm_apply_apply]
  have hPK_reindex : (1 - ∑ r : Fin K, Matrix.vecMulVec (u_Wx r) (star (u_Wx r))) =
      Matrix.reindex eWx eWx (1 - P_K) := by
    ext s s'
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      u_Wx, Matrix.reindex_apply, Matrix.submatrix_apply, P_K]
    have hiff : s = s' ↔ eWx.symm s = eWx.symm s' := eWx.symm.injective.eq_iff.symm
    by_cases h : s = s' <;> simp [h, hiff]
  have htr_FWx : ((1 - ∑ r : Fin K, Matrix.vecMulVec (u_Wx r) (star (u_Wx r))) * F_Wx).trace.re = τ_K := by
    have hFWx_eq : F_Wx = Matrix.reindex eWx eWx F_W := by ext s s'; rfl
    rw [hPK_reindex, hFWx_eq, htr_relabel]
  have htr_γWx : ((1 - ∑ r : Fin K, Matrix.vecMulVec (u_Wx r) (star (u_Wx r))) * γ'_Wx).trace.re =
      ((1 - P_K) * γ'_W).trace.re := by
    have hγWx_eq : γ'_Wx = Matrix.reindex eWx eWx γ'_W := by
      ext s s'; simp only [γ'_Wx, γ'_W, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        eWx, Equiv.coe_fn_symm_mk, add_sub_cancel]
    rw [hPK_reindex, hγWx_eq, htr_relabel]
  have hγ'_W_psd : γ'_W.PosSemidef := by
    have hfull := oneRDM_posSemidef hρ'_pos
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hfull ⊢
    refine ⟨?_, fun w => ?_⟩
    · ext y y'; simp only [Matrix.conjTranspose_apply, γ'_W, Matrix.of_apply]
      have := congrFun (congrFun hfull.1 (x + y.1)) (x + y'.1); simpa [Matrix.conjTranspose_apply] using this
    · let w_ext : Site d.toNat L → ℂ := fun s => if h : s - x ∈ W0 then w ⟨s - x, h⟩ else 0
      have hq : star w ⬝ᵥ γ'_W *ᵥ w = star w_ext ⬝ᵥ oneRDM (pureOp ψ') *ᵥ w_ext := by
        have hW_sum : ∀ (g : ↥W0 → ℂ), (∑ s : Site d.toNat L, if h : s - x ∈ W0 then g ⟨s - x, h⟩ else 0) =
            ∑ y : ↥W0, g y := fun g => by
          rw [← Finset.sum_subset (Finset.subset_univ W_x) (fun s _ hs => by
            have hnot : s - x ∉ W0 := fun hm => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
              simpa [Pi.sub_apply] using (Finset.mem_filter.mp hm).2 j⟩)
            exact dite_eq_right hnot)]
          rw [← Finset.sum_attach W_x, ← Finset.univ_eq_attach, ← eWx.sum_comp]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hsub : x + y.1 - x = y.1 := add_sub_cancel_left x y.1
          change (if h : x + y.1 - x ∈ W0 then g ⟨x + y.1 - x, h⟩ else 0) = g y
          rw [dite_eq_left (hsub.symm ▸ y.2)]
          exact congrArg g (Subtype.ext hsub)
        symm
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        have h1 : ∀ s : Site d.toNat L, star (w_ext s) * (∑ s' : Site d.toNat L, oneRDM (pureOp ψ') s s' * w_ext s') =
            if h : s - x ∈ W0 then star (w ⟨s - x, h⟩) *
              (∑ s' : Site d.toNat L, if h' : s' - x ∈ W0 then oneRDM (pureOp ψ') s s' * w ⟨s' - x, h'⟩ else 0)
            else 0 := fun s => by
          dsimp only [w_ext]; split_ifs with hs
          · congr 1; refine Finset.sum_congr rfl fun s' _ => by split_ifs <;> simp
          · simp
        simp_rw [h1]
        have h2 : (∑ s : Site d.toNat L, if h : s - x ∈ W0 then star (w ⟨s - x, h⟩) *
              (∑ s' : Site d.toNat L, if h' : s' - x ∈ W0 then oneRDM (pureOp ψ') s s' * w ⟨s' - x, h'⟩ else 0) else 0) =
            ∑ s : Site d.toNat L, if h : s - x ∈ W0 then
              (fun y : ↥W0 => star (w y) * (∑ s' : Site d.toNat L, if h' : s' - x ∈ W0 then
                oneRDM (pureOp ψ') (x + y.1) (x + (⟨s' - x, h'⟩ : ↥W0).1) * w ⟨s' - x, h'⟩ else 0)) ⟨s - x, h⟩ else 0 :=
          Finset.sum_congr rfl fun s _ => by
            split_ifs with hs
            · congr 1; refine Finset.sum_congr rfl fun s' _ => by
                split_ifs with hs' <;> simp [add_sub_cancel]
            · rfl
        rw [h2, hW_sum (fun y : ↥W0 => star (w y) * (∑ s' : Site d.toNat L, if h' : s' - x ∈ W0 then
          oneRDM (pureOp ψ') (x + y.1) (x + (⟨s' - x, h'⟩ : ↥W0).1) * w ⟨s' - x, h'⟩ else 0))]
        refine Finset.sum_congr rfl fun y _ => congrArg (star (w y) * ·) ?_
        exact hW_sum (fun y' => oneRDM (pureOp ψ') (x + y.1) (x + y'.1) * w y')
      rw [hq]; exact hfull.2 w_ext
  -- Bound `((1 - P_K) * γ'_W).trace.re ≤ τ_K + Holes.matTraceNorm (γ'_W - F_W)`
  have h1PK_proj : (1 - P_K)ᴴ = 1 - P_K ∧ (1 - P_K) * (1 - P_K) = 1 - P_K := by
    have hPh : P_Kᴴ = P_K := by
      ext y y'; simp only [Matrix.conjTranspose_apply, P_K, Matrix.sum_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, star_sum, star_mul', star_star, mul_comm]
    have hP2 : P_K * P_K = P_K := by
      ext y y'; simp only [Matrix.mul_apply, P_K, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      calc ∑ z : ↥W0, (∑ r : Fin K, u_mode r y * star (u_mode r z)) * (∑ s : Fin K, u_mode s z * star (u_mode s y'))
          = ∑ r : Fin K, ∑ s : Fin K, u_mode r y * star (u_mode s y') * (star (u_mode r) ⬝ᵥ u_mode s) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
        _ = ∑ r : Fin K, u_mode r y * star (u_mode r y') := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_eq_single r]
            · rw [hu_orth r r, ite_eq_left rfl, mul_one]
            · intro s _ hs; rw [hu_orth r s, ite_eq_right (Ne.symm hs), mul_zero]
            · intro h; exact absurd (Finset.mem_univ r) h
    refine ⟨by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh],
      by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP2]; abel⟩
  have htr_γW_le : ((1 - P_K) * γ'_W).trace.re ≤ max 0 τ_K + Holes.matTraceNorm (γ'_W - F_W) := by
    have hdiff_tr : ((1 - P_K) * γ'_W).trace.re - τ_K = ((1 - P_K) * (γ'_W - F_W)).trace.re := by
      dsimp only [τ_K]; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    have hbd := re_trace_proj_mul_le_matTraceNorm
      (hγ'_W_psd.isHermitian.sub hFW.1.isHermitian) h1PK_proj.1 h1PK_proj.2
    linarith [(abs_le.mp hbd).2, le_max_right 0 τ_K]
  -- Now bound `Holes.matTraceNorm (γ'_W - F_W)` via `P_W * Γ * P_Wᴴ`
  let P_W : Matrix ↥W0 (↥Ωz × Fin 2) ℂ :=
    Matrix.of fun y ⟨w, c'⟩ => if w.1 = pos y then star (χ u₀.1 c') else 0
  let FP := fermiProjMat d n₀ s₀ μ Ωz χ
  let Y := P_W * FP
  let b_y (y : ↥W0) : ℝ := if pos y ∈ Ωz then (z α x * z α (x + y.1)) * r_ph y else 0
  let d_y (y : ↥W0) : ℝ := 1 - b_y y
  have hz_prod : ∀ y : ↥W0, 1 / 2 ≤ z α x * z α (x + y.1) ∧ z α x * z α (x + y.1) ≤ 1 ∧
      1 - z α x * z α (x + y.1) ≤ d.toReal * (ℓ / 2) * Real.sqrt ζ := fun y => by
    have h1 := hz_var y
    have hprod : 1 - z α x * z α (x + y.1) = -(z α x * (z α (x + y.1) - z α x)) := by nlinarith [hα1]
    have habs_zx : |z α x| = 1 := by nlinarith [sq_abs (z α x), abs_nonneg (z α x)]
    have h2 : |1 - z α x * z α (x + y.1)| ≤ d.toReal * (ℓ / 2) * Real.sqrt ζ := by
      rw [hprod, abs_neg, abs_mul, habs_zx, one_mul]; exact h1
    have h3 : z α x * z α (x + y.1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (hz_le1 α (x + y.1)) (abs_nonneg (z α x))
      rw [← abs_mul, habs_zx, one_mul] at this; exact (le_abs_self _).trans this
    exact ⟨by linarith [(abs_le.mp h2).2], h3, (abs_le.mp h2).2⟩
  have hd_bd : ∀ y : ↥W0, 0 ≤ d_y y ∧ d_y y ≤ 1 := fun y => by
    dsimp only [d_y, b_y]; split_ifs with hy
    · have hp := hz_prod y; constructor <;> nlinarith [hr0_ph y, hr1_ph y]
    · norm_num
  have hd_le_mag : ∀ y : ↥W0, pos y ∈ Ωz →
      d_y y ≤ d.toReal * (ℓ / 2) * Real.sqrt ζ +
        ∑ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2 := fun y hy => by
    dsimp only [d_y, b_y]; rw [ite_eq_left hy]
    have hp := hz_prod y
    have hrm := (hph_spec y hy).2
    have hmag : ∀ a : Fin 3, magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a =
        blochVec (χ (pos y)) a - blochVec (χ u₀.1) a := fun a => by
      have hu0_mem : u₀.1 ∈ Ωz := u₀.2; simp [magField, hy, hu0_mem]
    simp_rw [hmag]
    have hnn : 0 ≤ ∑ a : Fin 3, (blochVec (χ (pos y)) a - blochVec (χ u₀.1) a) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [hr0_ph y, hr1_ph y]
  have hPWΓ_eq : P_W * Γ * P_Wᴴ =
      Matrix.diagonal (fun y : ↥W0 => ((1 - d_y y : ℝ) : ℂ)) * γ'_W *
        Matrix.diagonal (fun y : ↥W0 => ((1 - d_y y : ℝ) : ℂ)) := by
    ext y y'
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, d_y, sub_sub_cancel]
    have hPmul : (P_W * Γ * P_Wᴴ) y y' =
        if hy : pos y ∈ Ωz then if hy' : pos y' ∈ Ωz then
          ∑ c₁ : Fin 2, ∑ c₂ : Fin 2, star (χ u₀.1 c₁) * Γ (⟨pos y, hy⟩, c₁) (⟨pos y', hy'⟩, c₂) * χ u₀.1 c₂
        else 0 else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      by_cases hy' : pos y' ∈ Ωz
      · rw [Finset.sum_eq_single ⟨pos y', hy'⟩]
        · have hleft : ∀ c₂ : Fin 2, (P_W * Γ) y (⟨pos y', hy'⟩, c₂) =
              if hy : pos y ∈ Ωz then ∑ c₁ : Fin 2, star (χ u₀.1 c₁) * Γ (⟨pos y, hy⟩, c₁) (⟨pos y', hy'⟩, c₂)
              else 0 := fun c₂ => by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            by_cases hy : pos y ∈ Ωz
            · rw [dite_eq_left hy, Finset.sum_eq_single ⟨pos y, hy⟩]
              · exact Finset.sum_congr rfl fun c₁ _ => by simp only [P_W, Matrix.of_apply, ↓reduceIte]
              · intro w _ hne; refine Finset.sum_eq_zero fun c₁ _ => by
                  have : w.1 ≠ pos y := fun h => hne (Subtype.ext h); simp [P_W, this]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [dite_eq_right hy]; refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun c₁ _ => by
                have : w.1 ≠ pos y := fun h => hy (h ▸ w.2); simp [P_W, this]
          have hright : ∀ c₂ : Fin 2, P_Wᴴ (⟨pos y', hy'⟩, c₂) y' = χ u₀.1 c₂ := fun c₂ => by
            simp only [Matrix.conjTranspose_apply, P_W, Matrix.of_apply, ↓reduceIte, star_star]
          simp_rw [hleft, hright]
          by_cases hy : pos y ∈ Ωz
          · simp_rw [dite_eq_left hy]
            rw [dite_eq_left hy', Finset.sum_comm]
            refine Finset.sum_congr rfl fun c₁ _ => by rw [Finset.sum_mul]
          · simp [hy]
        · intro w _ hne; refine Finset.sum_eq_zero fun c₂ _ => by
            have : w.1 ≠ pos y' := fun h => hne (Subtype.ext h); simp [Matrix.conjTranspose_apply, P_W, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have h0 : ∀ (w : ↥Ωz) (c₂ : Fin 2), P_Wᴴ (w, c₂) y' = 0 := fun w c₂ => by
          have : w.1 ≠ pos y' := fun h => hy' (h ▸ w.2); simp [Matrix.conjTranspose_apply, P_W, this]
        simp_rw [h0, mul_zero, Finset.sum_const_zero]
        by_cases hy : pos y ∈ Ωz <;> simp [hy, hy']
    rw [hPmul]
    by_cases hy : pos y ∈ Ωz
    · by_cases hy' : pos y' ∈ Ωz
      · rw [dif_pos hy, dif_pos hy']
        dsimp only [b_y]; rw [ite_eq_left hy, ite_eq_left hy']
        have hΓ_ent : ∀ c₁ c₂ : Fin 2, Γ (⟨pos y, hy⟩, c₁) (⟨pos y', hy'⟩, c₂) =
            (z α (x + y.1) : ℂ) * (z α (x + y'.1) : ℂ) * χ (pos y) c₁ * star (χ (pos y') c₂) *
              oneRDM (pureOp ψω) (x + y.1) (x + y'.1) := fun c₁ c₂ => by
          dsimp only [Γ, normGamma]; rw [if_neg hS0]
          simp only [rawGamma, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hpos_ch]
          rw [oneRDM_pureOp_eq_amp]
          have hamp_sc : ∀ Y : Finset (Site d.toNat L),
              amp orbSign (fun S => ψω S) Y (x + y.1) * star (amp orbSign (fun S => ψω S) Y (x + y'.1)) =
              ((Sω⁻¹ : ℝ) : ℂ) * (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1) *
                star (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y'.1))) := fun Y => by
            have h1 : ∀ a : Site d.toNat L, amp orbSign (fun S => ψω S) Y a =
                ((Real.sqrt Sω)⁻¹ : ℂ) * amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y a := fun a => by
              unfold amp; split_ifs
              · ring
              · change ((∏ z ∈ Y, orbSign z a : ℝ) : ℂ) * (((Real.sqrt Sω)⁻¹ : ℂ) * _) = _; simp only [smul_eq_mul]; ring
            have hsc : star ((((Real.sqrt Sω)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt Sω)⁻¹ : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_ofReal]
            rw [h1, h1, star_mul', ← Complex.ofReal_inv, hsc]
            have hrr : (((Real.sqrt Sω)⁻¹ : ℝ) : ℂ) * (((Real.sqrt Sω)⁻¹ : ℝ) : ℂ) = ((Sω⁻¹ : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hS_nn]
            linear_combination
              (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1) *
                star (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y'.1))) * hrr
          simp_rw [hamp_sc, ← Finset.mul_sum]
          simp only [χ, hpos_ch]; push_cast; ring
        simp_rw [hΓ_ent]
        have hdot1 : ∑ c₁ : Fin 2, star (χ u₀.1 c₁) * χ (pos y) c₁ = u_ph y * (r_ph y : ℂ) :=
          (hph_spec y hy).1
        have hdot2 : ∑ c₂ : Fin 2, star (χ (pos y') c₂) * χ u₀.1 c₂ = star (u_ph y') * (r_ph y' : ℂ) := by
          have h := congrArg star ((hph_spec y' hy').1)
          dsimp only [dotProduct, Pi.star_apply] at h
          rw [star_sum, star_mul'] at h
          have hrc : star (r_ph y' : ℂ) = (r_ph y' : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
          rw [hrc] at h
          have h1 : ∑ c₂ : Fin 2, star (star (χ u₀.1 c₂) * χ (pos y') c₂) =
              ∑ c₂ : Fin 2, star (χ (pos y') c₂) * χ u₀.1 c₂ :=
            Finset.sum_congr rfl fun c₂ _ => by rw [star_mul', star_star, mul_comm]
          rw [← h1, h]
        have hfac : (∑ c₁ : Fin 2, ∑ c₂ : Fin 2, star (χ u₀.1 c₁) *
              ((z α (x + y.1) : ℂ) * (z α (x + y'.1) : ℂ) * χ (pos y) c₁ * star (χ (pos y') c₂) *
                oneRDM (pureOp ψω) (x + y.1) (x + y'.1)) * χ u₀.1 c₂) =
            (z α (x + y.1) : ℂ) * (z α (x + y'.1) : ℂ) *
              (∑ c₁ : Fin 2, star (χ u₀.1 c₁) * χ (pos y) c₁) *
              (∑ c₂ : Fin 2, star (χ (pos y') c₂) * χ u₀.1 c₂) *
              oneRDM (pureOp ψω) (x + y.1) (x + y'.1) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => by ring
        rw [hfac, hdot1, hdot2]
        dsimp only [γ'_W]; rw [Matrix.of_apply, hgp.2.2.2, hu_site_W y, hu_site_W y']
        have hzx2 : (z α x : ℂ) * (z α x : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← sq, hα1, Complex.ofReal_one]
        push_cast
        linear_combination -(r_ph y : ℂ) * (r_ph y' : ℂ) * (z α (x + y.1) : ℂ) * (z α (x + y'.1) : ℂ) *
          u_ph y * star (u_ph y') * oneRDM (pureOp ψω) (x + y.1) (x + y'.1) * hzx2
      · rw [dif_pos hy, dif_neg hy']; dsimp only [b_y]; rw [ite_eq_right hy']; simp
    · rw [dif_neg hy]; dsimp only [b_y]; rw [ite_eq_right hy]; simp
  -- Diagonal entries of `γ'_W` equal `Sω⁻¹ * occ(x + y.1)`
  have hγ'_diag : ∀ y : ↥W0, (γ'_W y y).re =
      Sω⁻¹ * ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 := fun y => by
    dsimp only [γ'_W]; rw [Matrix.of_apply, hgp.2.2.2, hu_site_W y]
    have hu1 : u_ph y * star (u_ph y) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hu_ph y, Complex.ofReal_one, one_pow]
    rw [hu1, one_mul, oneRDM_pureOp_eq_amp, Complex.re_sum]
    have h1 : ∀ Y : Finset (Site d.toNat L),
        (amp orbSign (fun S => ψω S) Y (x + y.1) * star (amp orbSign (fun S => ψω S) Y (x + y.1))).re =
        if x + y.1 ∈ Y then 0 else Sω⁻¹ * ‖ampl (cellIdx l v) (insert (x + y.1) Y) ω (holeVec φ (insert (x + y.1) Y))‖ ^ 2 := fun Y => by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      unfold amp; split_ifs with hmem
      · simp
      · have hp : ‖((∏ z ∈ Y, orbSign z (x + y.1) : ℝ) : ℂ)‖ = 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
          exact Finset.prod_eq_one fun z _ => by unfold orbSign; split_ifs <;> norm_num
        simp only [smul_eq_mul, norm_mul, hp, one_mul]
        change ‖((Real.sqrt Sω)⁻¹ : ℂ) * ampl (cellIdx l v) (insert (x + y.1) Y) ω (holeVec φ (insert (x + y.1) Y))‖ ^ 2 = _
        rw [norm_mul, mul_pow, ← Complex.ofReal_inv, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hS_nn]
    simp_rw [h1]
    rw [sum_insert_eq_sum_mem (x + y.1) (fun X => Sω⁻¹ * ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => by split_ifs <;> ring
  have hγ'_tr : γ'_W.trace.re = Sω⁻¹ * ∑ y : ↥W0,
      ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 := by
    rw [Matrix.trace, Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => hγ'_diag y
  have hPWΓ_tr_le : (P_W * Γ * P_Wᴴ).trace.re ≤ γ'_W.trace.re := by
    rw [hPWΓ_eq, Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hmul : (((1 - d_y y : ℝ) : ℂ) * γ'_W y y * ((1 - d_y y : ℝ) : ℂ)).re = (1 - d_y y) ^ 2 * (γ'_W y y).re := by
      have : ((1 - d_y y : ℝ) : ℂ) * γ'_W y y * ((1 - d_y y : ℝ) : ℂ) = (((1 - d_y y) ^ 2 : ℝ) : ℂ) * γ'_W y y := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [hmul]
    have hnn : 0 ≤ (γ'_W y y).re := by rw [hγ'_diag y]; exact mul_nonneg (inv_nonneg.mpr hS_nn) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    exact mul_le_of_le_one_left hnn (by nlinarith [hd_bd y])
  -- Bound `imp_W` of `pureOp ψ'` on `W_x`
  have himp_bd : (∑ s : ↥W_x, ((oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ')) s.1 s.1).re) ≤
      4 * (∑ y : ↥W0, if hy : pos y ∈ Ωz then ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re else 0) +
      Sω⁻¹ * ∑ y : ↥W0, if x + y.1 ∉ Ω then
        ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0 := by
    rw [← eWx.sum_comp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have hdiag_imp : ((oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ')) (x + y.1) (x + y.1)).re =
        (oneRDM (pureOp ψ') (x + y.1) (x + y.1)).re - ∑ s : Site d.toNat L, ‖oneRDM (pureOp ψ') (x + y.1) s‖ ^ 2 := by
      rw [Matrix.sub_apply, Complex.sub_re, Matrix.mul_apply, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun s _ => ?_
      have hsym : oneRDM (pureOp ψ') s (x + y.1) = star (oneRDM (pureOp ψ') (x + y.1) s) := by
        have := congrFun (congrFun (oneRDM_posSemidef hρ'_pos).isHermitian.eq s) (x + y.1)
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hsym, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    change ((oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ')) (x + y.1) (x + y.1)).re ≤ _
    rw [hdiag_imp]
    by_cases hy : pos y ∈ Ωz
    · have hyΩ : x + y.1 ∈ Ω := (hpos_mem_iff y).mp hy
      rw [dif_pos hy, ite_eq_right (not_not.mpr hyΩ), mul_zero, add_zero]
      have hz4 : (1 / 4 : ℝ) ≤ z α (x + y.1) ^ 2 := by
        have hp := (hz_prod y).1
        have h1 : |z α x| = 1 := by nlinarith [sq_abs (z α x), abs_nonneg (z α x)]
        have h2 : |z α (x + y.1)| ≥ 1 / 2 := by
          have h3 : |z α x * z α (x + y.1)| = |z α (x + y.1)| := by rw [abs_mul, h1, one_mul]
          linarith [le_abs_self (z α x * z α (x + y.1))]
        rw [← sq_abs]; nlinarith
      have hΓ_diag : ∑ a : Fin 2, (Γ (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re =
          z α (x + y.1) ^ 2 * (oneRDM (pureOp ψ') (x + y.1) (x + y.1)).re := by
        have hΓ_ent : ∀ a : Fin 2, (Γ (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re =
            z α (x + y.1) ^ 2 * ‖cbarD l v ω (x + y.1) a‖ ^ 2 * (oneRDM (pureOp ψ') (x + y.1) (x + y.1)).re := fun a => by
          dsimp only [Γ, normGamma]; rw [ite_eq_right hS0]
          simp only [rawGamma, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hpos_ch]
          have h1 : oneRDM (pureOp ψ') (x + y.1) (x + y.1) = oneRDM (pureOp ψω) (x + y.1) (x + y.1) := by
            rw [hgp.2.2.2, hu_site_W y, Complex.star_def, Complex.mul_conj', hu_ph y, Complex.ofReal_one, one_pow, one_mul]
          rw [h1, oneRDM_pureOp_eq_amp]
          have hamp_sc : (∑ Y : Finset (Site d.toNat L), amp orbSign (fun S => ψω S) Y (x + y.1) *
                star (amp orbSign (fun S => ψω S) Y (x + y.1))) =
              ((Sω⁻¹ : ℝ) : ℂ) * ∑ Y : Finset (Site d.toNat L),
                amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1) *
                  star (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Y _ => ?_
            have h2 : amp orbSign (fun S => ψω S) Y (x + y.1) =
                ((Real.sqrt Sω)⁻¹ : ℂ) * amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1) := by
              unfold amp; split_ifs
              · ring
              · change ((∏ z ∈ Y, orbSign z (x + y.1) : ℝ) : ℂ) * (((Real.sqrt Sω)⁻¹ : ℂ) * _) = _; simp only [smul_eq_mul]; ring
            have hsc : star ((((Real.sqrt Sω)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt Sω)⁻¹ : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_ofReal]
            rw [h2, star_mul', ← Complex.ofReal_inv, hsc]
            have hrr : (((Real.sqrt Sω)⁻¹ : ℝ) : ℂ) * (((Real.sqrt Sω)⁻¹ : ℝ) : ℂ) = ((Sω⁻¹ : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hS_nn]
            linear_combination
              (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1) *
                star (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1))) * hrr
          rw [hamp_sc]
          have heq : (((labelWeight l v (holeVec φ) ω : ℝ) : ℂ)⁻¹ * ((z α (x + y.1) : ℂ) * (z α (x + y.1) : ℂ) *
                cbarD l v ω (x + y.1) a * star (cbarD l v ω (x + y.1) a) *
                ∑ Y, amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1) *
                  star (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1)))) =
              ((z α (x + y.1) ^ 2 * ‖cbarD l v ω (x + y.1) a‖ ^ 2 : ℝ) : ℂ) *
                (((Sω⁻¹ : ℝ) : ℂ) * ∑ Y, amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1) *
                  star (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1))) := by
            dsimp only [Sω]
            rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]; ring
          rw [heq, Complex.re_ofReal_mul]
        simp_rw [hΓ_ent, ← Finset.sum_mul, ← Finset.mul_sum, cbarD_norm_sq, mul_one]
      have hΓ2_le : ∑ a : Fin 2, ((Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re ≤
          z α (x + y.1) ^ 2 * ∑ s : Site d.toNat L, ‖oneRDM (pureOp ψ') (x + y.1) s‖ ^ 2 := by
        have hΓadm := normGamma_admissible d L l v orbSign hsg (holeVec φ) Ω (c α) (m α) (hmL α) (z α) (hz_le1 α) ω
        have hΓh : Γᴴ = Γ := hΓadm.1.isHermitian.eq
        have hsq_eq : ∑ a : Fin 2, ((Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re =
            ∑ v' : ↥Ωz, ∑ a : Fin 2, ∑ b : Fin 2, ‖Γ (⟨pos y, hy⟩, a) (v', b)‖ ^ 2 := by
          trans ∑ a : Fin 2, ∑ v' : ↥Ωz, ∑ b : Fin 2, ‖Γ (⟨pos y, hy⟩, a) (v', b)‖ ^ 2
          · refine Finset.sum_congr rfl fun a _ => ?_
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Complex.re_sum]
            refine Finset.sum_congr rfl fun v' _ => ?_
            rw [Complex.re_sum]; refine Finset.sum_congr rfl fun b _ => ?_
            have hsym : Γ (v', b) (⟨pos y, hy⟩, a) = star (Γ (⟨pos y, hy⟩, a) (v', b)) := by
              have := congrFun (congrFun hΓh (v', b)) (⟨pos y, hy⟩, a)
              simpa [Matrix.conjTranspose_apply] using this.symm
            rw [hsym, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
          · exact Finset.sum_comm
        rw [hsq_eq]
        have hv_eq : ∀ v' : ↥Ωz, ∑ a : Fin 2, ∑ b : Fin 2, ‖Γ (⟨pos y, hy⟩, a) (v', b)‖ ^ 2 =
            z α (x + y.1) ^ 2 * z α (torChD (c α) v'.1) ^ 2 *
              ‖oneRDM (pureOp ψ') (x + y.1) (torChD (c α) v'.1)‖ ^ 2 := fun v' => by
          have hent : ∀ a b : Fin 2, ‖Γ (⟨pos y, hy⟩, a) (v', b)‖ ^ 2 =
              z α (x + y.1) ^ 2 * z α (torChD (c α) v'.1) ^ 2 * ‖cbarD l v ω (x + y.1) a‖ ^ 2 * ‖cbarD l v ω (torChD (c α) v'.1) b‖ ^ 2 *
                ‖oneRDM (pureOp ψ') (x + y.1) (torChD (c α) v'.1)‖ ^ 2 := fun a b => by
            dsimp only [Γ, normGamma]; rw [ite_eq_right hS0]
            simp only [rawGamma, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hpos_ch]
            have hnorm_rdm : ‖oneRDM (pureOp ψ') (x + y.1) (torChD (c α) v'.1)‖ =
                ‖oneRDM (pureOp ψω) (x + y.1) (torChD (c α) v'.1)‖ := by
              rw [hgp.2.2.2, norm_mul, norm_mul, norm_star, hu_site_norm, hu_site_norm, one_mul, one_mul]
            rw [hnorm_rdm, oneRDM_pureOp_eq_amp]
            have hamp_sc : (∑ Y : Finset (Site d.toNat L), amp orbSign (fun S => ψω S) Y (x + y.1) *
                  star (amp orbSign (fun S => ψω S) Y (torChD (c α) v'.1))) =
                ((Sω⁻¹ : ℝ) : ℂ) * ∑ Y : Finset (Site d.toNat L),
                  amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1) *
                    star (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (torChD (c α) v'.1)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Y _ => ?_
              have h2 : ∀ s, amp orbSign (fun S => ψω S) Y s =
                  ((Real.sqrt Sω)⁻¹ : ℂ) * amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y s := fun s => by
                unfold amp; split_ifs
                · ring
                · change ((∏ z ∈ Y, orbSign z s : ℝ) : ℂ) * (((Real.sqrt Sω)⁻¹ : ℂ) * _) = _; simp only [smul_eq_mul]; ring
              have hsc : star ((((Real.sqrt Sω)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt Sω)⁻¹ : ℝ) : ℂ) := by
                rw [Complex.star_def, Complex.conj_ofReal]
              rw [h2, h2, star_mul', ← Complex.ofReal_inv, hsc]
              have hrr : (((Real.sqrt Sω)⁻¹ : ℝ) : ℂ) * (((Real.sqrt Sω)⁻¹ : ℝ) : ℂ) = ((Sω⁻¹ : ℝ) : ℂ) := by
                rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hS_nn]
              linear_combination
                (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1) *
                  star (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (torChD (c α) v'.1))) * hrr
            rw [hamp_sc]
            dsimp only [Sω]
            rw [Complex.ofReal_inv]
            simp only [norm_mul, norm_star, norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
            ring
          simp_rw [hent, ← Finset.sum_mul, ← Finset.mul_sum, cbarD_norm_sq, mul_one]
          rw [← Finset.mul_sum, cbarD_norm_sq, mul_one]
        simp_rw [hv_eq]
        calc ∑ v' : ↥Ωz, z α (x + y.1) ^ 2 * z α (torChD (c α) v'.1) ^ 2 *
                ‖oneRDM (pureOp ψ') (x + y.1) (torChD (c α) v'.1)‖ ^ 2
            ≤ ∑ v' : ↥Ωz, z α (x + y.1) ^ 2 * ‖oneRDM (pureOp ψ') (x + y.1) (torChD (c α) v'.1)‖ ^ 2 := by
              refine Finset.sum_le_sum fun v' _ => ?_
              have hz1 : z α (torChD (c α) v'.1) ^ 2 ≤ 1 := by
                rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hz_le1 α _)
              have h1 := mul_le_mul_of_nonneg_left hz1 (sq_nonneg (z α (x + y.1)))
              rw [mul_one] at h1
              exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = z α (x + y.1) ^ 2 * ∑ v' : ↥Ωz, ‖oneRDM (pureOp ψ') (x + y.1) (torChD (c α) v'.1)‖ ^ 2 :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ z α (x + y.1) ^ 2 * ∑ s : Site d.toNat L, ‖oneRDM (pureOp ψ') (x + y.1) s‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              rw [Finset.sum_coe_sort Ωz (fun v' => ‖oneRDM (pureOp ψ') (x + y.1) (torChD (c α) v')‖ ^ 2)]
              have hinj : Set.InjOn (torChD (c α)) (Ωz : Set (Fin d.toNat → ℤ)) := fun u₁ hu₁ u₂ hu₂ heq =>
                torChD_inj (c α) (m α) (hmL α) (mem_winOmega.mp hu₁).1 (mem_winOmega.mp hu₂).1 heq
              rw [← Finset.sum_image (f := fun s => ‖oneRDM (pureOp ψ') (x + y.1) s‖ ^ 2) hinj]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      have himp_ge : z α (x + y.1) ^ 2 * ((oneRDM (pureOp ψ') (x + y.1) (x + y.1)).re -
            ∑ s : Site d.toNat L, ‖oneRDM (pureOp ψ') (x + y.1) s‖ ^ 2) ≤
          ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re := by
        have hsub : ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re =
            (∑ a : Fin 2, (Γ (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re) -
              ∑ a : Fin 2, ((Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by simp [Matrix.sub_apply]
        rw [hsub, hΓ_diag]; linarith
      have hnn : 0 ≤ (oneRDM (pureOp ψ') (x + y.1) (x + y.1)).re -
          ∑ s : Site d.toNat L, ‖oneRDM (pureOp ψ') (x + y.1) s‖ ^ 2 := by
        rw [← hdiag_imp]
        have hsub_psd : (oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ')).PosSemidef := by
          have h1 := oneRDM_posSemidef hρ'_pos
          have h2 := one_sub_oneRDM_posSemidef hρ'_pos hρ'_tr
          let U : Matrix (Site d.toNat L) (Site d.toNat L) ℂ := (h1.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
          let ev := h1.isHermitian.eigenvalues
          let Ds : Matrix (Site d.toNat L) (Site d.toNat L) ℂ := Matrix.diagonal fun i => (Real.sqrt (ev i) : ℂ)
          set R_op := U * Ds * Uᴴ with hR_op_def
          have hRh : R_opᴴ = R_op := by
            have hDh : Dsᴴ = Ds := by ext i j; by_cases h : i = j <;> simp [Ds, Matrix.conjTranspose_apply, h, eq_comm]
            rw [hR_op_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDh, Matrix.mul_assoc]
          have hUm : Uᴴ * U = 1 := by simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self h1.isHermitian.eigenvectorUnitary
          have hRR : R_op * R_op = oneRDM (pureOp ψ') := by
            have hDs2 : Ds * Ds = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
              rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
              simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h1.eigenvalues_nonneg i)]
            calc R_op * R_op = U * Ds * ((Uᴴ * U) * Ds) * Uᴴ := by rw [hR_op_def]; simp only [Matrix.mul_assoc]
              _ = U * (Ds * Ds) * Uᴴ := by rw [hUm, Matrix.one_mul]; simp only [Matrix.mul_assoc]
              _ = oneRDM (pureOp ψ') := by rw [hDs2]; simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h1.isHermitian.spectral_theorem.symm
          have hfac : oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ') = R_op * (1 - oneRDM (pureOp ψ')) * R_opᴴ := by
            have hcomm : R_op * oneRDM (pureOp ψ') = oneRDM (pureOp ψ') * R_op :=
              calc R_op * oneRDM (pureOp ψ') = R_op * (R_op * R_op) := by rw [← hRR]
                _ = (R_op * R_op) * R_op := (Matrix.mul_assoc R_op R_op R_op).symm
                _ = oneRDM (pureOp ψ') * R_op := by rw [hRR]
            exact (calc R_op * (1 - oneRDM (pureOp ψ')) * R_opᴴ
                = R_op * (1 - oneRDM (pureOp ψ')) * R_op := by rw [hRh]
              _ = (R_op - R_op * oneRDM (pureOp ψ')) * R_op := by rw [Matrix.mul_sub, Matrix.mul_one]
              _ = R_op * R_op - R_op * oneRDM (pureOp ψ') * R_op := by rw [Matrix.sub_mul]
              _ = oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ') := by
                  rw [hRR, hcomm, Matrix.mul_assoc, hRR]).symm
          rw [hfac]; exact h2.mul_mul_conjTranspose_same R_op
        have h := hsub_psd.re_dotProduct_nonneg (Pi.single (x + y.1) (1 : ℂ))
        have hv : star (Pi.single (x + y.1) (1 : ℂ)) ⬝ᵥ
            (oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ')) *ᵥ Pi.single (x + y.1) (1 : ℂ) =
            (oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ')) (x + y.1) (x + y.1) := by
          rw [Matrix.mulVec_single, dotProduct, Finset.sum_eq_single (x + y.1)]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        simpa only [RCLike.re_to_complex, hv] using h
      nlinarith
    · have hyOut : x + y.1 ∉ Ω := fun h => hy ((hpos_mem_iff y).mpr h)
      rw [dif_neg hy, mul_zero, zero_add, ite_eq_left hyOut]
      have hsub : (oneRDM (pureOp ψ') (x + y.1) (x + y.1)).re -
          ∑ s : Site d.toNat L, ‖oneRDM (pureOp ψ') (x + y.1) s‖ ^ 2 ≤ (γ'_W y y).re := by
        have hnn : 0 ≤ ∑ s : Site d.toNat L, ‖oneRDM (pureOp ψ') (x + y.1) s‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        change _ ≤ (oneRDM (pureOp ψ') (x + y.1) (x + y.1)).re; linarith
      rwa [hγ'_diag y] at hsub
  -- Bound `Holes.matTraceNorm (γ'_W - F_W)` by splitting at `P_W * Γ * P_Wᴴ` and `Y * Yᴴ`
  have hΓadm := normGamma_admissible d L l v orbSign hsg (holeVec φ) Ω (c α) (m α) (hmL α) (z α) (hz_le1 α) ω
  have hnear : ∀ (y : ↥W0) (v : Fin d.toNat → ℤ),
      (∑ j : Fin d.toNat, ((pos y j - v j : ℤ) : ℝ) ^ 2 < r_cut ^ 2) → v - u₀.1 ∈ S_near := fun y v hlt => by
    refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
    have hj_sq : ((pos y j - v j : ℤ) : ℝ) ^ 2 < r_cut ^ 2 :=
      lt_of_le_of_lt (Finset.single_le_sum (f := fun k : Fin d.toNat => ((pos y k - v k : ℤ) : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) hlt
    have hj_abs : |((pos y j - v j : ℤ) : ℝ)| < r_cut := by
      have h1 : |((pos y j - v j : ℤ) : ℝ)| ^ 2 < r_cut ^ 2 := by rwa [sq_abs]
      nlinarith [abs_nonneg ((pos y j - v j : ℤ) : ℝ)]
    have hy_bd := (Finset.mem_filter.mp y.2).2 j
    simp only [Pi.zero_apply, sub_zero] at hy_bd
    have hy_abs : |(torusCoord (y.1 j) : ℝ)| ≤ ℓ * R / 2 := hy_bd
    have hdiff_eq : ((v j - u₀.1 j : ℤ) : ℝ) = (torusCoord (y.1 j) : ℝ) - ((pos y j - v j : ℤ) : ℝ) := by
      dsimp only [pos]; push_cast; ring
    have htri : |((v j - u₀.1 j : ℤ) : ℝ)| ≤ (rN : ℝ) := by
      rw [hdiff_eq]
      have h1 := abs_sub (torusCoord (y.1 j) : ℝ) ((pos y j - v j : ℤ) : ℝ)
      have h2 : ℓ * R / 2 + r_cut ≤ (rN : ℝ) := Nat.le_ceil _
      linarith
    have htriZ : |v j - u₀.1 j| ≤ (rN : ℤ) := by exact_mod_cast htri
    exact abs_le.mp htriZ
  have htw := traceNorm_window_gamma_sub_fermiMat d n₀ s₀ μ Ωz χ (fun u _ => cbarD_norm_sq l v ω _) Γ hΓadm
    pos hpos_inj u₀ r_cut S_near hnear
  have hFW_match : Matrix.of (fun y y' : ↥W0 => fermiHat d n₀ s₀ μ (pos y - pos y')) = F_W := by
    ext y y'; simp only [Matrix.of_apply, F_W, fermiMat, fermiHat, pos]
    congr 1; funext p; congr 1
    have hsub : (fun j => u₀.1 j + torusCoord (y.1 j)) - (fun j => u₀.1 j + torusCoord (y'.1 j)) =
        fun j => torusCoord (y.1 j) - torusCoord (y'.1 j) := funext fun j => by simp
    rw [hsub]
  rw [hFW_match] at htw
  have hdiag_tn := traceNorm_diag_mul_psd_sub γ'_W hγ'_W_psd d_y hd_bd
  dsimp only at hdiag_tn
  rw [← hPWΓ_eq] at hdiag_tn
  have hpar := hsDistSq_parseval_bounds d n₀ s₀ μ Ωz χ (fun u _ => cbarD_norm_sq l v ω _) Γ hΓadm
  -- Bound the three parts of `Holes.matTraceNorm (γ'_W - F_W)` via AM-GM with parameter `t₁`
  have htn_le : Holes.matTraceNorm (γ'_W - F_W) ≤ Sω⁻¹ * (
      (3 * t₁) * (∑ y : ↥W0, ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0) +
      (3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ s₀ μ + (W0.card : ℝ) * tail_ε +
        (1 / (2 * t₁)) * (8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ))) * Sω +
      (1 / (2 * t₁)) * (∑ y : ↥W0, if x + y.1 ∉ Ω then
        ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0) +
      ((1 + 2 / t₁) * (∑ y : ↥W0, if hy : pos y ∈ Ωz then ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re else 0) +
        (4 / t₁) * (∑ y : ↥W0, if hy : pos y ∈ Ωz then colErrSq d n₀ s₀ μ Ωz χ Γ ⟨pos y, hy⟩ else 0) +
        (1 / (2 * t₁)) * (∑ y : ↥W0, if hy : pos y ∈ Ωz then
          ∑ u : ↥Ωz, ∑ c' : Fin 2, ∑ a : Fin 2, ‖Γ (⟨pos y, hy⟩, c') (u, a) - FP (⟨pos y, hy⟩, c') (u, a)‖ ^ 2 else 0) +
        fermiRho d n₀ s₀ μ * ((9 / (2 * t₁) + 1) * (∑ y : ↥W0, ∑ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2) +
          ∑ Δ ∈ S_near, ∑ a : Fin 3, (magField Ωz χ (u₀.1 + Δ) a - magField Ωz χ u₀.1 a) ^ 2)) * Sω) := by
    have htri : Holes.matTraceNorm (γ'_W - F_W) ≤
        Holes.matTraceNorm (γ'_W - P_W * Γ * P_Wᴴ) +
        Holes.matTraceNorm (P_W * Γ * P_Wᴴ - Y * Yᴴ) +
        Holes.matTraceNorm (F_W - Y * Yᴴ) := by
      have h1 : γ'_W - F_W = (γ'_W - P_W * Γ * P_Wᴴ) + ((P_W * Γ * P_Wᴴ - Y * Yᴴ) + (-(F_W - Y * Yᴴ))) := by abel
      have hneg : Holes.matTraceNorm (-(F_W - Y * Yᴴ)) = Holes.matTraceNorm (F_W - Y * Yᴴ) := by
        unfold Holes.matTraceNorm
        exact hermitian_sum_sqrt_eigenvalues_eq_of_charpoly _ _ (by rw [Matrix.conjTranspose_neg, neg_mul_neg])
      have ha1 := Holes.matTraceNorm_add_le (γ'_W - P_W * Γ * P_Wᴴ) ((P_W * Γ * P_Wᴴ - Y * Yᴴ) + (-(F_W - Y * Yᴴ)))
      have ha2 := Holes.matTraceNorm_add_le (P_W * Γ * P_Wᴴ - Y * Yᴴ) (-(F_W - Y * Yᴴ))
      rw [h1]; linarith [ha1, ha2, hneg]
    -- Term 1: `hdiag_tn` via AM-GM
    have hγtr_nn : 0 ≤ γ'_W.trace.re := by
      rw [hγ'_tr]; exact mul_nonneg (inv_nonneg.mpr hS_nn) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    have hD_nn : 0 ≤ ∑ y : ↥W0, d_y y ^ 2 * (γ'_W y y).re :=
      Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (by rw [hγ'_diag y]; exact mul_nonneg (inv_nonneg.mpr hS_nn) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
    have hD_le : ∑ y : ↥W0, d_y y ^ 2 * (γ'_W y y).re ≤
        4 * (∑ y : ↥W0, if hy : pos y ∈ Ωz then ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re else 0) +
        8 * (∑ y : ↥W0, if hy : pos y ∈ Ωz then colErrSq d n₀ s₀ μ Ωz χ Γ ⟨pos y, hy⟩ else 0) +
        8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ) +
        8 * fermiRho d n₀ s₀ μ * (∑ y : ↥W0, ∑ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2) +
        Sω⁻¹ * ∑ y : ↥W0, if x + y.1 ∉ Ω then
          ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0 := by
      have hterm : ∀ y : ↥W0, d_y y ^ 2 * (γ'_W y y).re ≤
          (4 * (if hy : pos y ∈ Ωz then ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re else 0) +
            8 * (if hy : pos y ∈ Ωz then colErrSq d n₀ s₀ μ Ωz χ Γ ⟨pos y, hy⟩ else 0) +
            8 * fermiRho d n₀ s₀ μ * (d.toReal * (ℓ / 2) * Real.sqrt ζ) +
            8 * fermiRho d n₀ s₀ μ * ∑ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2) +
          Sω⁻¹ * (if x + y.1 ∉ Ω then
            ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0) := fun y => by
        by_cases hy : pos y ∈ Ωz
        · have hyΩ : x + y.1 ∈ Ω := (hpos_mem_iff y).mp hy
          rw [dif_pos hy, dif_pos hy, ite_eq_right (not_not.mpr hyΩ), mul_zero, add_zero]
          have hγ_le_4Γ : (γ'_W y y).re ≤ 4 * ∑ a : Fin 2, (Γ (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re := by
            have hz4 : (1 / 4 : ℝ) ≤ z α (x + y.1) ^ 2 := by
              have hp := (hz_prod y).1; have h1 : |z α x| = 1 := by nlinarith [sq_abs (z α x), abs_nonneg (z α x)]
              have h3 : |z α x * z α (x + y.1)| = |z α (x + y.1)| := by rw [abs_mul, h1, one_mul]
              rw [← sq_abs]; nlinarith [le_abs_self (z α x * z α (x + y.1))]
            have hΓ_diag : ∑ a : Fin 2, (Γ (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re = z α (x + y.1) ^ 2 * (γ'_W y y).re := by
              have h1 : ∀ a : Fin 2, (Γ (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re =
                  z α (x + y.1) ^ 2 * ‖cbarD l v ω (x + y.1) a‖ ^ 2 * (γ'_W y y).re := fun a => by
                dsimp only [Γ, normGamma]; rw [ite_eq_right hS0]
                simp only [rawGamma, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hpos_ch]
                have h2 : γ'_W y y = oneRDM (pureOp ψω) (x + y.1) (x + y.1) := by
                  dsimp only [γ'_W]; rw [Matrix.of_apply, hgp.2.2.2, hu_site_W y, Complex.star_def,
                    Complex.mul_conj', hu_ph y, Complex.ofReal_one, one_pow, one_mul]
                rw [h2, oneRDM_pureOp_eq_amp]
                have hamp_sc : (∑ Y : Finset (Site d.toNat L), amp orbSign (fun S => ψω S) Y (x + y.1) *
                      star (amp orbSign (fun S => ψω S) Y (x + y.1))) =
                    ((Sω⁻¹ : ℝ) : ℂ) * ∑ Y : Finset (Site d.toNat L),
                      amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1) *
                        star (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1)) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Y _ => ?_
                  have h3 : amp orbSign (fun S => ψω S) Y (x + y.1) =
                      ((Real.sqrt Sω)⁻¹ : ℂ) * amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1) := by
                    unfold amp; split_ifs
                    · ring
                    · change ((∏ z ∈ Y, orbSign z (x + y.1) : ℝ) : ℂ) * (((Real.sqrt Sω)⁻¹ : ℂ) * _) = _; simp only [smul_eq_mul]; ring
                  have hsc : star ((((Real.sqrt Sω)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt Sω)⁻¹ : ℝ) : ℂ) := by
                    rw [Complex.star_def, Complex.conj_ofReal]
                  rw [h3, star_mul', ← Complex.ofReal_inv, hsc]
                  have hrr : (((Real.sqrt Sω)⁻¹ : ℝ) : ℂ) * (((Real.sqrt Sω)⁻¹ : ℝ) : ℂ) = ((Sω⁻¹ : ℝ) : ℂ) := by
                    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hS_nn]
                  linear_combination
                    (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1) *
                      star (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1))) * hrr
                rw [hamp_sc]
                have heq : (((labelWeight l v (holeVec φ) ω : ℝ) : ℂ)⁻¹ * ((z α (x + y.1) : ℂ) * (z α (x + y.1) : ℂ) *
                      cbarD l v ω (x + y.1) a * star (cbarD l v ω (x + y.1) a) *
                      ∑ Y, amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1) *
                        star (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1)))) =
                    ((z α (x + y.1) ^ 2 * ‖cbarD l v ω (x + y.1) a‖ ^ 2 : ℝ) : ℂ) *
                      (((Sω⁻¹ : ℝ) : ℂ) * ∑ Y, amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1) *
                        star (amp orbSign (fun X => ampl (cellIdx l v) X ω (holeVec φ X)) Y (x + y.1))) := by
                  dsimp only [Sω]
                  rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]; ring
                rw [heq, Complex.re_ofReal_mul]
              simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, cbarD_norm_sq, mul_one]
            have hnn : 0 ≤ (γ'_W y y).re := by
              rw [hγ'_diag y]; exact mul_nonneg (inv_nonneg.mpr hS_nn) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
            rw [hΓ_diag]; nlinarith
          have hdy_sq : d_y y ^ 2 ≤ d_y y := by nlinarith [hd_bd y]
          have hdy_le1 : d_y y ≤ 1 := (hd_bd y).2
          have hpar4 := hpar.2.2.2 ⟨pos y, hy⟩
          have himp_nn : 0 ≤ ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re := by
            have hsub := isAdmissibleGamma_imp_psd Ωz χ (fun u _ => cbarD_norm_sq l v ω _) Γ hΓadm
            refine Finset.sum_nonneg fun a _ => ?_
            have h := hsub.re_dotProduct_nonneg (Pi.single (⟨pos y, hy⟩, a) (1 : ℂ))
            have hv : star (Pi.single (⟨pos y, hy⟩, a) (1 : ℂ)) ⬝ᵥ (Γ - Γ * Γ) *ᵥ Pi.single (⟨pos y, hy⟩, a) (1 : ℂ) =
                (Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a) := by
              rw [Matrix.mulVec_single, dotProduct, Finset.sum_eq_single (⟨pos y, hy⟩, a)]
              · simp
              · intro j _ hj; simp [Pi.single_eq_of_ne hj]
              · intro h; exact absurd (Finset.mem_univ _) h
            simpa only [RCLike.re_to_complex, hv] using h
          have hcol_nn := hpar.1 ⟨pos y, hy⟩
          have hd_mag := hd_le_mag y hy
          have hnn : 0 ≤ (γ'_W y y).re := by
            rw [hγ'_diag y]; exact mul_nonneg (inv_nonneg.mpr hS_nn) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          calc d_y y ^ 2 * (γ'_W y y).re
              ≤ d_y y * (4 * (∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re +
                  2 * colErrSq d n₀ s₀ μ Ωz χ Γ ⟨pos y, hy⟩ + 2 * fermiRho d n₀ s₀ μ)) := by
                have h1 : d_y y ^ 2 * (γ'_W y y).re ≤ d_y y * (γ'_W y y).re := mul_le_mul_of_nonneg_right hdy_sq hnn
                have h2 : (γ'_W y y).re ≤ 4 * (∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re +
                    2 * colErrSq d n₀ s₀ μ Ωz χ Γ ⟨pos y, hy⟩ + 2 * fermiRho d n₀ s₀ μ) := by linarith
                exact h1.trans (mul_le_mul_of_nonneg_left h2 (hd_bd y).1)
            _ ≤ 4 * ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re +
                8 * colErrSq d n₀ s₀ μ Ωz χ Γ ⟨pos y, hy⟩ + 8 * fermiRho d n₀ s₀ μ * d_y y := by
                nlinarith [mul_le_of_le_one_left (add_nonneg himp_nn (mul_nonneg zero_le_two hcol_nn)) hdy_le1]
            _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hd_mag (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hρ_nn)]
        · have hyOut : x + y.1 ∉ Ω := fun h => hy ((hpos_mem_iff y).mpr h)
          rw [dif_neg hy, dif_neg hy, ite_eq_left hyOut]
          have hd_nn : 0 ≤ d.toReal := by cases d <;> norm_num [Dim.toReal]
          have hnn1 : 0 ≤ 8 * fermiRho d n₀ s₀ μ * (d.toReal * (ℓ / 2) * Real.sqrt ζ) +
              8 * fermiRho d n₀ s₀ μ * ∑ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2 :=
            add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρ_nn)
              (mul_nonneg (mul_nonneg hd_nn (div_nonneg hℓ.le zero_le_two)) (Real.sqrt_nonneg _)))
              (mul_nonneg (mul_nonneg (by norm_num) hρ_nn) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          have hdy1 : d_y y ^ 2 ≤ 1 := by nlinarith [hd_bd y]
          have hnn : 0 ≤ (γ'_W y y).re := by
            rw [hγ'_diag y]; exact mul_nonneg (inv_nonneg.mpr hS_nn) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          have h1 : d_y y ^ 2 * (γ'_W y y).re ≤
              Sω⁻¹ * ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 :=
            (mul_le_of_le_one_left hnn hdy1).trans_eq (hγ'_diag y)
          linarith
      calc ∑ y : ↥W0, d_y y ^ 2 * (γ'_W y y).re
          ≤ ∑ y : ↥W0, _ := Finset.sum_le_sum fun y _ => hterm y
        _ = _ := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_coe, nsmul_eq_mul]
            ring
    have hT1 : Holes.matTraceNorm (γ'_W - P_W * Γ * P_Wᴴ) ≤
        2 * t₁ * γ'_W.trace.re + (1 / (2 * t₁)) * ∑ y : ↥W0, d_y y ^ 2 * (γ'_W y y).re := by
      have h1 := sqrt_mul_le_amgm hγtr_nn hD_nn ht₁
      linarith [hdiag_tn, show 2 * (t₁ * γ'_W.trace.re + (∑ y : ↥W0, d_y y ^ 2 * (γ'_W y y).re) / (4 * t₁)) =
        2 * t₁ * γ'_W.trace.re + (1 / (2 * t₁)) * ∑ y : ↥W0, d_y y ^ 2 * (γ'_W y y).re by ring]
    -- Term 2: `htw.1` via AM-GM
    have hPWimp_le : (P_W * (Γ - Γ * Γ) * P_Wᴴ).trace.re ≤
        ∑ y : ↥W0, if hy : pos y ∈ Ωz then ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re else 0 := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have hsub := isAdmissibleGamma_imp_psd Ωz χ (fun u _ => cbarD_norm_sq l v ω _) Γ hΓadm
      by_cases hy : pos y ∈ Ωz
      · rw [dif_pos hy]
        let v_y : ↥Ωz × Fin 2 → ℂ := fun q => if q.1 = ⟨pos y, hy⟩ then χ u₀.1 q.2 else 0
        have hdiag_eq : ((P_W * (Γ - Γ * Γ) * P_Wᴴ).diag y).re = (star v_y ⬝ᵥ (Γ - Γ * Γ) *ᵥ v_y).re := by
          congr 1
          have hL : (P_W * (Γ - Γ * Γ) * P_Wᴴ).diag y =
              ∑ a : Fin 2, ∑ b : Fin 2, star (χ u₀.1 a) * ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, b) * χ u₀.1 b) := by
            simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, P_W, Matrix.of_apply,
              Fintype.sum_prod_type]
            rw [Finset.sum_eq_single (a := (⟨pos y, hy⟩ : ↥Ωz))]
            · simp only [↓reduceIte, star_star]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_eq_single (a := (⟨pos y, hy⟩ : ↥Ωz))]
              · simp only [↓reduceIte, Finset.sum_mul]
                exact Finset.sum_congr rfl fun a _ => by ring
              · intro w _ hne; exact Finset.sum_eq_zero fun a _ => by
                  have : w.1 ≠ pos y := fun h => hne (Subtype.ext h); simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro w _ hne; exact Finset.sum_eq_zero fun b _ => by
                have : w.1 ≠ pos y := fun h => hne (Subtype.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hR : star v_y ⬝ᵥ (Γ - Γ * Γ) *ᵥ v_y =
              ∑ a : Fin 2, ∑ b : Fin 2, star (χ u₀.1 a) * ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, b) * χ u₀.1 b) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v_y, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single (a := (⟨pos y, hy⟩ : ↥Ωz))]
            · simp only [↓reduceIte]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_eq_single (a := (⟨pos y, hy⟩ : ↥Ωz))]
              · simp only [↓reduceIte, Finset.mul_sum]
              · intro w _ hne; exact Finset.sum_eq_zero fun b _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro w _ hne; exact Finset.sum_eq_zero fun a _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hL, hR]
        rw [hdiag_eq]
        let A2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => (Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, b)
        have hA2_psd : A2.PosSemidef := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hsub ⊢
          refine ⟨by ext a b; have := congrFun (congrFun hsub.1 (⟨pos y, hy⟩, a)) (⟨pos y, hy⟩, b); simpa [A2, Matrix.conjTranspose_apply] using this,
            fun w => ?_⟩
          let w_ext : ↥Ωz × Fin 2 → ℂ := fun q => if q.1 = ⟨pos y, hy⟩ then w q.2 else 0
          have hq : star w ⬝ᵥ A2 *ᵥ w = star w_ext ⬝ᵥ (Γ - Γ * Γ) *ᵥ w_ext := by
            symm; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, w_ext, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single (a := (⟨pos y, hy⟩ : ↥Ωz))]
            · simp only [↓reduceIte]; refine Finset.sum_congr rfl fun a _ => ?_
              congr 1; rw [Finset.sum_eq_single (a := (⟨pos y, hy⟩ : ↥Ωz))]
              · simp only [↓reduceIte, A2, Matrix.of_apply]
              · intro w' _ hne; exact Finset.sum_eq_zero fun b _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro w' _ hne; exact Finset.sum_eq_zero fun a _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hq]; exact hsub.2 w_ext
        have hq2 : (star v_y ⬝ᵥ (Γ - Γ * Γ) *ᵥ v_y).re = (star (χ u₀.1) ⬝ᵥ A2 *ᵥ χ u₀.1).re := by
          congr 1; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v_y, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (a := (⟨pos y, hy⟩ : ↥Ωz))]
          · simp only [↓reduceIte]; refine Finset.sum_congr rfl fun a _ => ?_
            congr 1; rw [Finset.sum_eq_single (a := (⟨pos y, hy⟩ : ↥Ωz))]
            · simp only [↓reduceIte, A2, Matrix.of_apply]
            · intro w' _ hne; exact Finset.sum_eq_zero fun b _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro w' _ hne; exact Finset.sum_eq_zero fun a _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hq2]
        let χp : Fin 2 → ℂ := ![-(star (χ u₀.1 1)), star (χ u₀.1 0)]
        have htr_sum : star (χ u₀.1) ⬝ᵥ A2 *ᵥ χ u₀.1 + star χp ⬝ᵥ A2 *ᵥ χp = A2.trace := by
          have hunit : star (χ u₀.1 0) * χ u₀.1 0 + star (χ u₀.1 1) * χ u₀.1 1 = 1 := by
            have h1 := cbarD_norm_sq l v ω (torChD (c α) u₀.1)
            have h2 : star (χ u₀.1 0) * χ u₀.1 0 + star (χ u₀.1 1) * χ u₀.1 1 =
                ((‖χ u₀.1 0‖ ^ 2 + ‖χ u₀.1 1‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow, Complex.star_def,
                Complex.conj_mul', Complex.conj_mul']
            have h3 : ‖χ u₀.1 0‖ ^ 2 + ‖χ u₀.1 1‖ ^ 2 = 1 := by
              simpa [Fin.sum_univ_two, χ] using h1
            rw [h2, h3, Complex.ofReal_one]
          simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
            Pi.star_apply, χp, Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, star_star]
          linear_combination (A2 0 0 + A2 1 1) * hunit
        have hnn_p : 0 ≤ (star χp ⬝ᵥ A2 *ᵥ χp).re := by simpa using hA2_psd.re_dotProduct_nonneg χp
        have htr_re : (A2.trace).re = ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re := by
          rw [Matrix.trace, Complex.re_sum]; rfl
        have hre_sum := congrArg Complex.re htr_sum
        rw [Complex.add_re, htr_re] at hre_sum; linarith
      · rw [dif_neg hy]
        have h0 : (P_W * (Γ - Γ * Γ) * P_Wᴴ).diag y = 0 := by
          simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, P_W, Matrix.of_apply]
          refine Finset.sum_eq_zero fun q _ => by
            have hw : q.1.1 ≠ pos y := fun h => hy (h ▸ q.1.2); simp [hw]
        rw [h0, Complex.zero_re]
    have hH_eq : (∑ y : ↥W0, ∑ w : ↥Ωz, if w.1 = pos y then
          ∑ u : ↥Ωz, ∑ c' : Fin 2, ∑ a : Fin 2, ‖Γ (w, c') (u, a) - FP (w, c') (u, a)‖ ^ 2 else 0) =
        ∑ y : ↥W0, if hy : pos y ∈ Ωz then
          ∑ u : ↥Ωz, ∑ c' : Fin 2, ∑ a : Fin 2, ‖Γ (⟨pos y, hy⟩, c') (u, a) - FP (⟨pos y, hy⟩, c') (u, a)‖ ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : pos y ∈ Ωz
      · rw [dif_pos hy, Finset.sum_eq_single ⟨pos y, hy⟩]
        · exact ite_eq_left rfl
        · intro w _ hne; exact ite_eq_right fun h => hne (Subtype.ext h)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hy]; exact Finset.sum_eq_zero fun w _ => ite_eq_right fun (h : w.1 = pos y) => hy (h ▸ w.2)
    have hPWΓ_tr_nn : 0 ≤ (P_W * Γ * P_Wᴴ).trace.re := by
      have hpsd := hΓadm.1.mul_mul_conjTranspose_same P_W
      rw [← Holes.matTraceNorm_of_posSemidef hpsd]
      exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hH_nn : 0 ≤ ∑ y : ↥W0, if hy : pos y ∈ Ωz then
        ∑ u : ↥Ωz, ∑ c' : Fin 2, ∑ a : Fin 2, ‖Γ (⟨pos y, hy⟩, c') (u, a) - FP (⟨pos y, hy⟩, c') (u, a)‖ ^ 2 else 0 :=
      Finset.sum_nonneg fun y _ => by
        split_ifs
        · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        · exact le_rfl
    have hT2 : Holes.matTraceNorm (P_W * Γ * P_Wᴴ - Y * Yᴴ) ≤
        (∑ y : ↥W0, if hy : pos y ∈ Ωz then ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re else 0) +
        t₁ * (γ'_W.trace.re + (W0.card : ℝ) * fermiRho d n₀ s₀ μ) +
        (1 / (2 * t₁)) * (∑ y : ↥W0, if hy : pos y ∈ Ωz then
          ∑ u : ↥Ωz, ∑ c' : Fin 2, ∑ a : Fin 2, ‖Γ (⟨pos y, hy⟩, c') (u, a) - FP (⟨pos y, hy⟩, c') (u, a)‖ ^ 2 else 0) := by
      have h1 := sqrt_mul_le_amgm hPWΓ_tr_nn hH_nn ht₁
      have h2 := sqrt_mul_le_amgm (mul_nonneg (Nat.cast_nonneg W0.card) hρ_nn) hH_nn ht₁
      have htw1 := htw.1; rw [hH_eq, Fintype.card_coe] at htw1
      have hadd : (Real.sqrt (P_W * Γ * P_Wᴴ).trace.re + Real.sqrt ((W0.card : ℝ) * fermiRho d n₀ s₀ μ)) *
          Real.sqrt (∑ y : ↥W0, if hy : pos y ∈ Ωz then
            ∑ u : ↥Ωz, ∑ c' : Fin 2, ∑ a : Fin 2, ‖Γ (⟨pos y, hy⟩, c') (u, a) - FP (⟨pos y, hy⟩, c') (u, a)‖ ^ 2 else 0) ≤
          t₁ * ((P_W * Γ * P_Wᴴ).trace.re + (W0.card : ℝ) * fermiRho d n₀ s₀ μ) +
          (1 / (2 * t₁)) * (∑ y : ↥W0, if hy : pos y ∈ Ωz then
            ∑ u : ↥Ωz, ∑ c' : Fin 2, ∑ a : Fin 2, ‖Γ (⟨pos y, hy⟩, c') (u, a) - FP (⟨pos y, hy⟩, c') (u, a)‖ ^ 2 else 0) := by
        linarith [add_mul (Real.sqrt (P_W * Γ * P_Wᴴ).trace.re) (Real.sqrt ((W0.card : ℝ) * fermiRho d n₀ s₀ μ))
          (Real.sqrt (∑ y : ↥W0, if hy : pos y ∈ Ωz then
            ∑ u : ↥Ωz, ∑ c' : Fin 2, ∑ a : Fin 2, ‖Γ (⟨pos y, hy⟩, c') (u, a) - FP (⟨pos y, hy⟩, c') (u, a)‖ ^ 2 else 0)),
          show (∑ y : ↥W0, if hy : pos y ∈ Ωz then
            ∑ u : ↥Ωz, ∑ c' : Fin 2, ∑ a : Fin 2, ‖Γ (⟨pos y, hy⟩, c') (u, a) - FP (⟨pos y, hy⟩, c') (u, a)‖ ^ 2 else 0) / (4 * t₁) +
            (∑ y : ↥W0, if hy : pos y ∈ Ωz then
              ∑ u : ↥Ωz, ∑ c' : Fin 2, ∑ a : Fin 2, ‖Γ (⟨pos y, hy⟩, c') (u, a) - FP (⟨pos y, hy⟩, c') (u, a)‖ ^ 2 else 0) / (4 * t₁) =
            (1 / (2 * t₁)) * (∑ y : ↥W0, if hy : pos y ∈ Ωz then
              ∑ u : ↥Ωz, ∑ c' : Fin 2, ∑ a : Fin 2, ‖Γ (⟨pos y, hy⟩, c') (u, a) - FP (⟨pos y, hy⟩, c') (u, a)‖ ^ 2 else 0) by ring]
      have htr_le := mul_le_mul_of_nonneg_left hPWΓ_tr_le ht₁.le
      linarith
    -- Term 3: `htw.2` via AM-GM and `out_card ≤ loc_magW`
    have hout_le_mag : ((Finset.univ.filter fun y : ↥W0 => pos y ∉ Ωz).card : ℝ) ≤
        ∑ y : ↥W0, ∑ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2 := by
      have hcard_eq : ((Finset.univ.filter fun y : ↥W0 => pos y ∉ Ωz).card : ℝ) =
          ∑ y : ↥W0, if pos y ∉ Ωz then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard_eq]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : pos y ∉ Ωz
      · rw [ite_eq_left hy]
        have hmag : ∀ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2 = (blochVec (χ u₀.1) a) ^ 2 := fun a => by
          have hu0_mem : u₀.1 ∈ Ωz := u₀.2; simp [magField, hy, hu0_mem]
        simp_rw [hmag]
        rw [blochVec_norm_sq_eq_one (cbarD_norm_sq l v ω _)]
      · rw [ite_eq_right hy]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hT3 : Holes.matTraceNorm (F_W - Y * Yᴴ) ≤
        2 * t₁ * ((W0.card : ℝ) * fermiRho d n₀ s₀ μ) +
        (1 / (2 * t₁) + 1) * fermiRho d n₀ s₀ μ *
          (∑ y : ↥W0, ∑ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2) +
        (W0.card : ℝ) * tail_ε +
        fermiRho d n₀ s₀ μ * ∑ Δ ∈ S_near, ∑ a : Fin 3, (magField Ωz χ (u₀.1 + Δ) a - magField Ωz χ u₀.1 a) ^ 2 := by
      have htw2 := htw.2; rw [Fintype.card_coe] at htw2
      have h1 := sqrt_mul_le_amgm (mul_nonneg (Nat.cast_nonneg W0.card) hρ_nn)
        (mul_nonneg (Nat.cast_nonneg (Finset.univ.filter fun y : ↥W0 => pos y ∉ Ωz).card) hρ_nn) ht₁
      have h2 : ((Finset.univ.filter fun y : ↥W0 => pos y ∉ Ωz).card : ℝ) * fermiRho d n₀ s₀ μ ≤
          fermiRho d n₀ s₀ μ * (∑ y : ↥W0, ∑ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hout_le_mag hρ_nn
      have h3 : (1 / (2 * t₁) + 1) * (((Finset.univ.filter fun y : ↥W0 => pos y ∉ Ωz).card : ℝ) * fermiRho d n₀ s₀ μ) ≤
          (1 / (2 * t₁) + 1) * (fermiRho d n₀ s₀ μ *
            (∑ y : ↥W0, ∑ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith [show 2 * (t₁ * ((W0.card : ℝ) * fermiRho d n₀ s₀ μ) +
          (((Finset.univ.filter fun y : ↥W0 => pos y ∉ Ωz).card : ℝ) * fermiRho d n₀ s₀ μ) / (4 * t₁)) +
          ((Finset.univ.filter fun y : ↥W0 => pos y ∉ Ωz).card : ℝ) * fermiRho d n₀ s₀ μ =
        2 * t₁ * ((W0.card : ℝ) * fermiRho d n₀ s₀ μ) +
          (1 / (2 * t₁) + 1) * (((Finset.univ.filter fun y : ↥W0 => pos y ∉ Ωz).card : ℝ) * fermiRho d n₀ s₀ μ) by ring]
    -- Combine `hT1 + hT2 + hT3` and pull out `Sω⁻¹`
    have hD_scaled := mul_le_mul_of_nonneg_left hD_le (show 0 ≤ 1 / (2 * t₁) by positivity)
    have hsum123 : Holes.matTraceNorm (γ'_W - F_W) ≤
        3 * t₁ * γ'_W.trace.re +
        3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ s₀ μ + (W0.card : ℝ) * tail_ε +
        (1 / (2 * t₁)) * (8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ)) +
        (1 / (2 * t₁)) * (Sω⁻¹ * ∑ y : ↥W0, if x + y.1 ∉ Ω then
          ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0) +
        (1 + 2 / t₁) * (∑ y : ↥W0, if hy : pos y ∈ Ωz then ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re else 0) +
        (4 / t₁) * (∑ y : ↥W0, if hy : pos y ∈ Ωz then colErrSq d n₀ s₀ μ Ωz χ Γ ⟨pos y, hy⟩ else 0) +
        (1 / (2 * t₁)) * (∑ y : ↥W0, if hy : pos y ∈ Ωz then
          ∑ u : ↥Ωz, ∑ c' : Fin 2, ∑ a : Fin 2, ‖Γ (⟨pos y, hy⟩, c') (u, a) - FP (⟨pos y, hy⟩, c') (u, a)‖ ^ 2 else 0) +
        fermiRho d n₀ s₀ μ * ((9 / (2 * t₁) + 1) * (∑ y : ↥W0, ∑ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2) +
          ∑ Δ ∈ S_near, ∑ a : Fin 3, (magField Ωz χ (u₀.1 + Δ) a - magField Ωz χ u₀.1 a) ^ 2) := by
      have hcomb_eq : (2 * t₁ * γ'_W.trace.re + (1 / (2 * t₁)) *
            (4 * (∑ y : ↥W0, if hy : pos y ∈ Ωz then ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re else 0) +
              8 * (∑ y : ↥W0, if hy : pos y ∈ Ωz then colErrSq d n₀ s₀ μ Ωz χ Γ ⟨pos y, hy⟩ else 0) +
              8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ) +
              8 * fermiRho d n₀ s₀ μ * (∑ y : ↥W0, ∑ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2) +
              Sω⁻¹ * ∑ y : ↥W0, if x + y.1 ∉ Ω then
                ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0)) +
          ((∑ y : ↥W0, if hy : pos y ∈ Ωz then ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re else 0) +
            t₁ * (γ'_W.trace.re + (W0.card : ℝ) * fermiRho d n₀ s₀ μ) +
            (1 / (2 * t₁)) * (∑ y : ↥W0, if hy : pos y ∈ Ωz then
              ∑ u : ↥Ωz, ∑ c' : Fin 2, ∑ a : Fin 2, ‖Γ (⟨pos y, hy⟩, c') (u, a) - FP (⟨pos y, hy⟩, c') (u, a)‖ ^ 2 else 0)) +
          (2 * t₁ * ((W0.card : ℝ) * fermiRho d n₀ s₀ μ) +
            (1 / (2 * t₁) + 1) * fermiRho d n₀ s₀ μ *
              (∑ y : ↥W0, ∑ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2) +
            (W0.card : ℝ) * tail_ε +
            fermiRho d n₀ s₀ μ * ∑ Δ ∈ S_near, ∑ a : Fin 3, (magField Ωz χ (u₀.1 + Δ) a - magField Ωz χ u₀.1 a) ^ 2) =
          3 * t₁ * γ'_W.trace.re +
          3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ s₀ μ + (W0.card : ℝ) * tail_ε +
          (1 / (2 * t₁)) * (8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ)) +
          (1 / (2 * t₁)) * (Sω⁻¹ * ∑ y : ↥W0, if x + y.1 ∉ Ω then
            ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0) +
          (1 + 2 / t₁) * (∑ y : ↥W0, if hy : pos y ∈ Ωz then ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re else 0) +
          (4 / t₁) * (∑ y : ↥W0, if hy : pos y ∈ Ωz then colErrSq d n₀ s₀ μ Ωz χ Γ ⟨pos y, hy⟩ else 0) +
          (1 / (2 * t₁)) * (∑ y : ↥W0, if hy : pos y ∈ Ωz then
            ∑ u : ↥Ωz, ∑ c' : Fin 2, ∑ a : Fin 2, ‖Γ (⟨pos y, hy⟩, c') (u, a) - FP (⟨pos y, hy⟩, c') (u, a)‖ ^ 2 else 0) +
          fermiRho d n₀ s₀ μ * ((9 / (2 * t₁) + 1) * (∑ y : ↥W0, ∑ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2) +
            ∑ Δ ∈ S_near, ∑ a : Fin 3, (magField Ωz χ (u₀.1 + Δ) a - magField Ωz χ u₀.1 a) ^ 2) := by
        field_simp [ht₁.ne']; ring
      linarith [htri, hT1, hT2, hT3, hD_scaled, hcomb_eq]
    rw [hγ'_tr] at hsum123
    have hrewrite : ∀ a b : ℝ, a + b = Sω⁻¹ * (Sω * a + Sω * b) := fun a b => by
      rw [← mul_add, inv_mul_cancel_left₀ hS0]
    refine hsum123.trans (le_of_eq ?_)
    field_simp [hS0]; ring
  -- Final assembly from `hmain`!
  dsimp only at hmain
  rw [hLHS_id, hRHS_id, htr_FWx, htr_γWx, htn_relabel] at hmain
  have htn_nn : 0 ≤ Holes.matTraceNorm (γ'_W - F_W) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have himp_nn_W : 0 ≤ ∑ s : ↥W_x, ((oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ')) s.1 s.1).re := by
    have h1 := oneRDM_posSemidef hρ'_pos
    have h2 := one_sub_oneRDM_posSemidef hρ'_pos hρ'_tr
    let U : Matrix (Site d.toNat L) (Site d.toNat L) ℂ := (h1.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
    let ev := h1.isHermitian.eigenvalues
    let Ds : Matrix (Site d.toNat L) (Site d.toNat L) ℂ := Matrix.diagonal fun i => (Real.sqrt (ev i) : ℂ)
    set R_op := U * Ds * Uᴴ with hR_op_def
    have hRh : R_opᴴ = R_op := by
      have hDh : Dsᴴ = Ds := by ext i j; by_cases h : i = j <;> simp [Ds, Matrix.conjTranspose_apply, h, eq_comm]
      rw [hR_op_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDh, Matrix.mul_assoc]
    have hUm : Uᴴ * U = 1 := by simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self h1.isHermitian.eigenvectorUnitary
    have hRR : R_op * R_op = oneRDM (pureOp ψ') := by
      have hDs2 : Ds * Ds = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
        simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h1.eigenvalues_nonneg i)]
      calc R_op * R_op = U * Ds * ((Uᴴ * U) * Ds) * Uᴴ := by rw [hR_op_def]; simp only [Matrix.mul_assoc]
        _ = U * (Ds * Ds) * Uᴴ := by rw [hUm, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = oneRDM (pureOp ψ') := by rw [hDs2]; simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h1.isHermitian.spectral_theorem.symm
    have hfac : oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ') = R_op * (1 - oneRDM (pureOp ψ')) * R_opᴴ := by
      have hcomm : R_op * oneRDM (pureOp ψ') = oneRDM (pureOp ψ') * R_op :=
        calc R_op * oneRDM (pureOp ψ') = R_op * (R_op * R_op) := by rw [← hRR]
          _ = (R_op * R_op) * R_op := (Matrix.mul_assoc R_op R_op R_op).symm
          _ = oneRDM (pureOp ψ') * R_op := by rw [hRR]
      exact (calc R_op * (1 - oneRDM (pureOp ψ')) * R_opᴴ
          = R_op * (1 - oneRDM (pureOp ψ')) * R_op := by rw [hRh]
        _ = (R_op - R_op * oneRDM (pureOp ψ')) * R_op := by rw [Matrix.mul_sub, Matrix.mul_one]
        _ = R_op * R_op - R_op * oneRDM (pureOp ψ') * R_op := by rw [Matrix.sub_mul]
        _ = oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ') := by
            rw [hRR, hcomm, Matrix.mul_assoc, hRR]).symm
    have hpsd := hfac ▸ h2.mul_mul_conjTranspose_same R_op
    refine Finset.sum_nonneg fun s _ => ?_
    have h := hpsd.re_dotProduct_nonneg (Pi.single s.1 (1 : ℂ))
    have hv : star (Pi.single s.1 (1 : ℂ)) ⬝ᵥ
        (oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ')) *ᵥ Pi.single s.1 (1 : ℂ) =
        (oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ')) s.1 s.1 := by
      rw [Matrix.mulVec_single, dotProduct, Finset.sum_eq_single s.1]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    simpa only [RCLike.re_to_complex, hv] using h
  have hsqrt_γ : Real.sqrt (((1 - P_K) * γ'_W).trace.re) ≤ Real.sqrt (max 0 τ_K) + t + Holes.matTraceNorm (γ'_W - F_W) / (4 * t) := by
    have h1 := Real.sqrt_le_sqrt htr_γW_le
    have h2 : Real.sqrt (max 0 τ_K + Holes.matTraceNorm (γ'_W - F_W)) ≤
        Real.sqrt (max 0 τ_K) + Real.sqrt (Holes.matTraceNorm (γ'_W - F_W)) := by
      have hsq : max 0 τ_K + Holes.matTraceNorm (γ'_W - F_W) ≤
          (Real.sqrt (max 0 τ_K) + Real.sqrt (Holes.matTraceNorm (γ'_W - F_W))) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (le_max_left 0 τ_K), Real.sq_sqrt htn_nn]
        nlinarith [mul_nonneg (Real.sqrt_nonneg (max 0 τ_K)) (Real.sqrt_nonneg (Holes.matTraceNorm (γ'_W - F_W)))]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have h3 := sqrt_le_amgm htn_nn ht
    linarith
  have hsqrt_τ : Real.sqrt τ_K ≤ Real.sqrt (max 0 τ_K) := Real.sqrt_le_sqrt (le_max_right 0 τ_K)
  have hsqrt_imp := sqrt_le_amgm himp_nn_W ht
  have hCK_nn : 0 ≤ C_K := by dsimp only [C_K]; positivity
  have hscaled : Sω * |Sω⁻¹ * ∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
        F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) -
      ∫ ξ, F ξ ∂(qfPointLaw d L R ℓ hR F_W hFW.1 hFW.2 : Measure (PointConfig d.toNat ℓ))| =
      |∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
        F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) -
      Sω * ∫ ξ, F ξ ∂(qfPointLaw d L R ℓ hR F_W hFW.1 hFW.2 : Measure (PointConfig d.toNat ℓ))| := by
    calc Sω * |Sω⁻¹ * ∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
          F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) -
        ∫ ξ, F ξ ∂(qfPointLaw d L R ℓ hR F_W hFW.1 hFW.2 : Measure (PointConfig d.toNat ℓ))|
        = |Sω| * |Sω⁻¹ * ∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
          F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) -
        ∫ ξ, F ξ ∂(qfPointLaw d L R ℓ hR F_W hFW.1 hFW.2 : Measure (PointConfig d.toNat ℓ))| := by
            rw [abs_of_nonneg hS_nn]
      _ = |Sω * (Sω⁻¹ * ∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
          F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) -
        ∫ ξ, F ξ ∂(qfPointLaw d L R ℓ hR F_W hFW.1 hFW.2 : Measure (PointConfig d.toNat ℓ)))| := (abs_mul _ _).symm
      _ = _ := by rw [mul_sub, mul_inv_cancel_left₀ hS0]
  rw [← hscaled]
  have hcomb : |Sω⁻¹ * ∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
        F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) -
      ∫ ξ, F ξ ∂(qfPointLaw d L R ℓ hR F_W hFW.1 hFW.2 : Measure (PointConfig d.toNat ℓ))| ≤
      M_F * ((8 * Real.sqrt (max 0 τ_K) + (4 + C_K) * t) +
        (1 / t + C_K) * Holes.matTraceNorm (γ'_W - F_W) +
        (C_K / (4 * t)) * ∑ s : ↥W_x, ((oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ')) s.1 s.1).re) := by
    have h4M : 4 * M_F * (Real.sqrt (((1 - P_K) * γ'_W).trace.re) + Real.sqrt τ_K) ≤
        M_F * (8 * Real.sqrt (max 0 τ_K) + 4 * t + (1 / t) * Holes.matTraceNorm (γ'_W - F_W)) := by
      have hsum := add_le_add hsqrt_γ hsqrt_τ
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 4 * M_F)
      linarith [show 4 * M_F * (Real.sqrt (max 0 τ_K) + t + Holes.matTraceNorm (γ'_W - F_W) / (4 * t) + Real.sqrt (max 0 τ_K)) =
        M_F * (8 * Real.sqrt (max 0 τ_K) + 4 * t + (1 / t) * Holes.matTraceNorm (γ'_W - F_W)) by field_simp; ring]
    have hCKM : C_K * M_F * (Real.sqrt (∑ s : ↥W_x, ((oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ')) s.1 s.1).re) +
          Holes.matTraceNorm (γ'_W - F_W)) ≤
        M_F * (C_K * t + C_K * Holes.matTraceNorm (γ'_W - F_W) +
          (C_K / (4 * t)) * ∑ s : ↥W_x, ((oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ')) s.1 s.1).re) := by
      have hmul := mul_le_mul_of_nonneg_left (add_le_add hsqrt_imp (le_refl (Holes.matTraceNorm (γ'_W - F_W))))
        (mul_nonneg hCK_nn hMF)
      linarith [show C_K * M_F * (t + (∑ s : ↥W_x, ((oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ')) s.1 s.1).re) / (4 * t) +
          Holes.matTraceNorm (γ'_W - F_W)) =
        M_F * (C_K * t + C_K * Holes.matTraceNorm (γ'_W - F_W) +
          (C_K / (4 * t)) * ∑ s : ↥W_x, ((oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ')) s.1 s.1).re) by field_simp; ring]
    linarith [hmain, h4M, hCKM]
  have himp_scaled : Sω * ∑ s : ↥W_x, ((oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ')) s.1 s.1).re ≤
      4 * (∑ y : ↥W0, if hy : pos y ∈ Ωz then ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re else 0) * Sω +
      ∑ y : ↥W0, if x + y.1 ∉ Ω then
        ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0 := by
    have h1 := mul_le_mul_of_nonneg_left himp_bd hS_nn
    rw [mul_add, mul_inv_cancel_left₀ hS0] at h1
    linarith [mul_comm Sω (4 * ∑ y : ↥W0, if hy : pos y ∈ Ωz then ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re else 0)]
  have htn_scaled : Sω * Holes.matTraceNorm (γ'_W - F_W) ≤
      (3 * t₁) * (∑ y : ↥W0, ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0) +
      (3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ s₀ μ + (W0.card : ℝ) * tail_ε +
        (1 / (2 * t₁)) * (8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ))) * Sω +
      (1 / (2 * t₁)) * (∑ y : ↥W0, if x + y.1 ∉ Ω then
        ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0) +
      ((1 + 2 / t₁) * (∑ y : ↥W0, if hy : pos y ∈ Ωz then ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re else 0) +
        (4 / t₁) * (∑ y : ↥W0, if hy : pos y ∈ Ωz then colErrSq d n₀ s₀ μ Ωz χ Γ ⟨pos y, hy⟩ else 0) +
        (1 / (2 * t₁)) * (∑ y : ↥W0, if hy : pos y ∈ Ωz then
          ∑ u : ↥Ωz, ∑ c' : Fin 2, ∑ a : Fin 2, ‖Γ (⟨pos y, hy⟩, c') (u, a) - FP (⟨pos y, hy⟩, c') (u, a)‖ ^ 2 else 0) +
        fermiRho d n₀ s₀ μ * ((9 / (2 * t₁) + 1) * (∑ y : ↥W0, ∑ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2) +
          ∑ Δ ∈ S_near, ∑ a : Fin 3, (magField Ωz χ (u₀.1 + Δ) a - magField Ωz χ u₀.1 a) ^ 2)) * Sω := by
    have h1 := mul_le_mul_of_nonneg_left htn_le hS_nn
    rwa [mul_inv_cancel_left₀ hS0] at h1
  calc Sω * |Sω⁻¹ * ∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
          F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) -
        ∫ ξ, F ξ ∂(qfPointLaw d L R ℓ hR F_W hFW.1 hFW.2 : Measure (PointConfig d.toNat ℓ))|
      ≤ Sω * (M_F * ((8 * Real.sqrt (max 0 τ_K) + (4 + C_K) * t) +
          (1 / t + C_K) * Holes.matTraceNorm (γ'_W - F_W) +
          (C_K / (4 * t)) * ∑ s : ↥W_x, ((oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ')) s.1 s.1).re)) :=
        mul_le_mul_of_nonneg_left hcomb hS_nn
    _ = M_F * ((8 * Real.sqrt (max 0 τ_K) + (4 + C_K) * t) * Sω +
          (1 / t + C_K) * (Sω * Holes.matTraceNorm (γ'_W - F_W)) +
          (C_K / (4 * t)) * (Sω * ∑ s : ↥W_x, ((oneRDM (pureOp ψ') - oneRDM (pureOp ψ') * oneRDM (pureOp ψ')) s.1 s.1).re)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left htn_scaled (add_nonneg (div_nonneg zero_le_one ht.le) hCK_nn)))
        (mul_le_mul_of_nonneg_left himp_scaled (div_nonneg hCK_nn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ht.le)))) hMF

set_option maxHeartbeats 1600000 in
/-- **Lemma 5B-2 (`single_phi_hole_law_bound`):**
Aggregates Case 1 (`x ∈ Ωᶜ`), collar (`x ∈ Ω \ good`), and Case 2 (`x ∈ Ω ∩ good`) for a single
`TJConf` amplitude `φ`, yielding a purely linear bound in `(nsq φ, H_out, X_tot)` with free AM-GM
parameters `t, t₁, t₂ > 0`. -/
private lemma single_phi_hole_law_bound (d : Dim) (L : ℕ) [NeZero L]
    (R ℓ : ℝ) (hR : 0 < R) (hℓ : 0 < ℓ)
    {h : ℕ} (φ : TJConf (Site d.toNat L) → ℂ) (hφ : SuppOn (fun η => (holes η).card = h) φ)
    (Ω : Finset (Site d.toNat L))
    (n₀ s₀ l : ℕ) (hn₀ : 1 ≤ n₀) (hs₀ : 1 ≤ s₀) (μ : ℝ) (hμ : 0 < μ) (v : Site d.toNat L)
    {nW M : ℕ} (c : Fin nW → Site d.toNat L) (m : Fin nW → Fin d.toNat → ℕ)
    (z : Fin nW → Site d.toNat L → ℝ) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hML : 2 * M + 2 ≤ L) (hm : ∀ α j, m α j ≤ M)
    (hsupp : ∀ α x, z α x ≠ 0 →
      ∃ u : Fin d.toNat → ℕ, (∀ j, 1 ≤ u j ∧ u j + 1 < m α j) ∧ x = torPt (c α) u)
    (hsq : ∀ x, ∑ α, z α x ^ 2 = 1)
    (hdiff : ∀ x a, ∑ α, (z α (x + Pi.single a 1) - z α x) ^ 2 ≤ ζ * (1 / R) ^ 2)
    (hQcov : (∑ α, ((boxPts (m α)).card : ℝ)) ≤ (1 + ζ) * (torusSites d L : ℝ))
    (hΩcov : (∑ α, (((boxPts (m α)).filter fun u => torPt (c α) u ∈ Ω).card : ℝ)) ≤
      (1 + ζ) * (Ω.card : ℝ))
    (hζ_small : d.toReal * (ℓ / 2) * Real.sqrt ζ ≤ 1 / 2)
    {c₁ C_21 : ℝ} (hc₁ : 0 < c₁) (hC21 : 0 < C_21)
    (hL21 : ∀ (ω : Site d.toNat L → Label (Site d.toNat L)) (α : Fin nW),
      let Ωz := winOmega Ω (c α) (m α)
      let χ := fun u => cbarD l v ω (torChD (c α) u)
      let Γ := normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω
      let X := excessX d n₀ s₀ μ Ωz χ Γ
      let B := C_21 * (μ ^ (d.toReal / 2) * (Ωz.card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X) ^ (1 / 2 : ℝ) +
        C_21 * (μ⁻¹ * X)
      c₁ * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ωz χ + c₁ * turnW d n₀ s₀ Ωz χ Γ ≤ X ∧
      hsDistSq d n₀ s₀ μ Ωz χ Γ ≤ B ∧
      0 ≤ fermiRho d n₀ s₀ μ * (Ωz.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ωz Γ ∧
      fermiRho d n₀ s₀ μ * (Ωz.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ωz Γ ≤ 3 * B ∧
      momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ωz Γ ≤ 3 * B ∧
      impurityTrace Γ ≤ 3 * B ∧
      0 ≤ X)
    (hL22a : ∀ (ω : Site d.toNat L → Label (Site d.toNat L)) (α : Fin nW) (y : Fin d.toNat → ℤ),
      let Ωz := winOmega Ω (c α) (m α)
      let χ := fun u => cbarD l v ω (torChD (c α) u)
      ∑' x : Fin d.toNat → ℤ, ∑ a : Fin 3, (magField Ωz χ (x + y) a - magField Ωz χ x a) ^ 2 ≤
        4 * (1 + μ * ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2) * boundaryB d μ Ωz χ)
    (hint_X : Integrable (fun ω => labelWeight l v (holeVec φ) ω *
      ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
        (fun u => cbarD l v ω (torChD (c α) u))
        (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))
      (allMeasure (Site d.toNat L) (Site d.toNat L)))
    (F : BoundedContinuousFunction (PointConfig d.toNat ℓ) ℝ) {M_F : ℝ} (hMF : 0 ≤ M_F)
    (hF_bd : ∀ ξ, |F ξ| ≤ M_F)
    {K : ℕ} (u_mode : Fin K → (↥(windowBox d L R ℓ 0) → ℂ))
    (hu_orth : ∀ r s : Fin K, star (u_mode r) ⬝ᵥ u_mode s = if r = s then 1 else 0)
    (r_cut : ℝ) (hr_cut : 0 ≤ r_cut)
    {t t₁ t₂ : ℝ} (ht : 0 < t) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    let μall := allMeasure (Site d.toNat L) (Site d.toNat L)
    let X_tot := ∫ ω, labelWeight l v (holeVec φ) ω *
      ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
        (fun u => cbarD l v ω (torChD (c α) u))
        (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) ∂μall
    let H_out := ∑ x ∈ Ωᶜ, vacProb x φ
    let B_lin := C_21 * (t₂ * (2 * μ ^ (d.toReal / 2) * (Ω.card : ℝ) * nsq φ) +
      (1 / (4 * t₂) + 1) * (μ⁻¹ * X_tot))
    let W0 := windowBox d L R ℓ 0
    let F_W := fermiMat d L R ℓ n₀ s₀ μ
    let hFW := fermiMat_posSemidef_and_le_one d L R ℓ n₀ s₀ μ
    let P_K : Matrix ↥W0 ↥W0 ℂ := ∑ r : Fin K, Matrix.vecMulVec (u_mode r) (star (u_mode r))
    let τ_K : ℝ := ((1 - P_K) * F_W).trace.re
    let C_K : ℝ := (8 : ℝ) ^ K * (2 * (Nat.factorial K : ℝ) * (K : ℝ) + 1)
    let rW : ℕ := ⌈ℓ * R / 2⌉₊
    let rN : ℕ := ⌈ℓ * R / 2 + r_cut⌉₊
    let tail_ε : ℝ := ∑' z : Fin d.toNat → ℤ,
      if r_cut ^ 2 ≤ ∑ j : Fin d.toNat, ((z j : ℤ) : ℝ) ^ 2 then ‖fermiHat d n₀ s₀ μ z‖ ^ 2 else 0
    let E_tr_tot : ℝ :=
      (3 * t₁) * (W0.card : ℝ) * (h : ℝ) * nsq φ +
      (3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ s₀ μ + (W0.card : ℝ) * tail_ε +
        (1 / (2 * t₁)) * (8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ))) *
          (torusSites d L : ℝ) * nsq φ +
      (1 / (2 * t₁)) * (W0.card : ℝ) * H_out +
      (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) * (W0.card : ℝ) * B_lin +
      fermiRho d n₀ s₀ μ * ((9 / (2 * t₁) + 1) * (4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2)) +
        4 * ((2 * rN + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rN : ℝ) ^ 2)) *
        (X_tot / (c₁ * μ ^ (1 + d.toReal / 2)))
    let E_imp_tot : ℝ := 12 * (W0.card : ℝ) * B_lin + (W0.card : ℝ) * H_out
    |∑ x : Site d.toNat L, (∑ X : Finset (Site d.toNat L), sqn (holeVec φ X) *
        F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X))) -
      (Ωᶜ.card : ℝ) * nsq φ * F (emptyConfig d.toNat ℓ) -
      (Ω.card : ℝ) * nsq φ * ∫ ξ, F ξ ∂(qfPointLaw d L R ℓ hR F_W hFW.1 hFW.2 : Measure (PointConfig d.toNat ℓ))| ≤
    2 * M_F * (∑ x ∈ Ωᶜ, tjEventAProb (windowBox d L R ℓ x) φ) +
    2 * M_F * ζ * (torusSites d L : ℝ) * nsq φ +
    M_F * ((8 * Real.sqrt (max 0 τ_K) + (4 + C_K) * t) * (torusSites d L : ℝ) * nsq φ +
      (1 / t + C_K) * E_tr_tot + (C_K / (4 * t)) * E_imp_tot) := by
  intro μall X_tot H_out B_lin W0 F_W hFW P_K τ_K C_K rW rN tail_ε E_tr_tot E_imp_tot
  have hsg := orbSign_isSignRule d L
  have hmL : ∀ β j, m β j ≤ L := fun β j => by have := hm β j; omega
  have hz_le1 : ∀ β y, |z β y| ≤ 1 := fun β y => by
    have h1 : z β y ^ 2 ≤ 1 := by
      rw [← hsq y]; exact Finset.single_le_sum (fun γ _ => sq_nonneg (z γ y)) (Finset.mem_univ β)
    rw [← sq_abs] at h1; nlinarith [abs_nonneg (z β y)]
  have hS_nn : ∀ ω, 0 ≤ labelWeight l v (holeVec φ) ω := fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hρ_nn : 0 ≤ fermiRho d n₀ s₀ μ := integral_nonneg fun p => (fermiInd_bounds d n₀ s₀ μ p).1
  have hnsq_nn : 0 ≤ nsq φ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCK_nn : 0 ≤ C_K := by dsimp only [C_K]; positivity
  -- Split `∑ x` into `Ωᶜ`, `Ω \ good`, and `Ω ∩ good`
  let inBox (α : Fin nW) (x : Site d.toNat L) : Prop := ∃ u ∈ boxPts (m α), x = torPt (c α) u
  let good : Finset (Site d.toNat L) := Finset.univ.filter fun x => (Finset.univ.filter fun α => inBox α x).card = 1
  have hcov := good_sites_cover_props d L hζ (one_div_pos.mpr hR) c m z hsupp hsq hdiff hQcov
  let qfInt := ∫ ξ, F ξ ∂(qfPointLaw d L R ℓ hR F_W hFW.1 hFW.2 : Measure (PointConfig d.toNat ℓ))
  have hqf_bd : |qfInt| ≤ M_F := by
    calc |qfInt|
        ≤ ∫ ξ, |F ξ| ∂(qfPointLaw d L R ℓ hR F_W hFW.1 hFW.2 : Measure (PointConfig d.toNat ℓ)) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ξ, M_F ∂(qfPointLaw d L R ℓ hR F_W hFW.1 hFW.2 : Measure (PointConfig d.toNat ℓ)) :=
          integral_mono (F.integrable _).abs (integrable_const M_F) hF_bd
      _ = M_F := by simp
  let valX (x : Site d.toNat L) : ℝ :=
    ∑ X : Finset (Site d.toNat L), sqn (holeVec φ X) *
      F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X))
  have hvalX_bd : ∀ x, |valX x| ≤ M_F * nsq φ := fun x => by
    calc |valX x| ≤ ∑ X : Finset (Site d.toNat L), |sqn (holeVec φ X) * F _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ X : Finset (Site d.toNat L), sqn (holeVec φ X) * M_F := by
          refine Finset.sum_le_sum fun X _ => ?_
          have hnn : 0 ≤ sqn (holeVec φ X) := Finset.sum_nonneg fun _ _ => sq_nonneg _
          rw [abs_mul, abs_of_nonneg hnn]; exact mul_le_mul_of_nonneg_left (hF_bd _) hnn
      _ = M_F * nsq φ := by rw [← Finset.sum_mul, sum_sqn_holeVec φ, mul_comm]
  have hsplit_main : (∑ x : Site d.toNat L, valX x) - (Ωᶜ.card : ℝ) * nsq φ * F (emptyConfig d.toNat ℓ) -
        (Ω.card : ℝ) * nsq φ * qfInt =
      (∑ x ∈ Ωᶜ, (valX x - nsq φ * F (emptyConfig d.toNat ℓ))) +
      (∑ x ∈ Ω \ good, (valX x - nsq φ * qfInt)) +
      (∑ x ∈ Ω ∩ good, (valX x - nsq φ * qfInt)) := by
    have h1 : ∑ x : Site d.toNat L, valX x = (∑ x ∈ Ωᶜ, valX x) + (∑ x ∈ Ω, valX x) := by
      rw [← Finset.sum_union disjoint_compl_left, show Ωᶜ ∪ Ω = Finset.univ by ext x; by_cases h : x ∈ Ω <;> simp [h]]
    have h2 : ∑ x ∈ Ω, valX x = (∑ x ∈ Ω \ good, valX x) + (∑ x ∈ Ω ∩ good, valX x) := by
      have hdisj : Disjoint (Ω \ good) (Ω ∩ good) := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [← Finset.sum_union hdisj, Finset.sdiff_union_inter]
    have hcardΩ : (Ω.card : ℝ) = ((Ω \ good).card : ℝ) + ((Ω ∩ good).card : ℝ) := by
      have hdisj : Disjoint (Ω \ good) (Ω ∩ good) := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      have hnat : (Ω \ good).card + (Ω ∩ good).card = Ω.card := by
        rw [← Finset.card_union_of_disjoint hdisj, Finset.sdiff_union_inter]
      exact_mod_cast hnat.symm
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, hcardΩ]; ring
  rw [hsplit_main]
  -- Part 1: Case 1 (`x ∈ Ωᶜ`)
  have hcase1 : |∑ x ∈ Ωᶜ, (valX x - nsq φ * F (emptyConfig d.toNat ℓ))| ≤
      2 * M_F * ∑ x ∈ Ωᶜ, tjEventAProb (windowBox d L R ℓ x) φ := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    have hemp : qfConfig d L R ℓ hR ∅ = emptyConfig d.toNat ℓ := by
      unfold qfConfig emptyConfig
      refine Sigma.ext (by simp) ?_
      simp only [Finset.card_empty]
      exact heq_of_eq (Quotient.sound ⟨Equiv.refl _, funext fun i => i.elim0⟩)
    have hsub : valX x - nsq φ * F (emptyConfig d.toNat ℓ) =
        ∑ X : Finset (Site d.toNat L), if (X ∩ windowBox d L R ℓ x).Nonempty then
          sqn (holeVec φ X) * (F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) -
            F (emptyConfig d.toNat ℓ)) else 0 := by
      rw [← sum_sqn_holeVec φ, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun X _ => ?_
      by_cases hne : (X ∩ windowBox d L R ℓ x).Nonempty
      · rw [ite_eq_left hne]; ring
      · rw [ite_eq_right hne]
        have hT0 : (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
          have hyX : x + y.1 ∈ X := (Finset.mem_filter.mp hy).2
          have hyW : x + y.1 ∈ windowBox d L R ℓ x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
            simpa [Pi.add_apply] using (Finset.mem_filter.mp y.2).2 j⟩
          exact hne ⟨x + y.1, Finset.mem_inter.mpr ⟨hyX, hyW⟩⟩
        rw [hT0, hemp]; ring
    have hevA : tjEventAProb (windowBox d L R ℓ x) φ =
        ∑ X : Finset (Site d.toNat L), if (X ∩ windowBox d L R ℓ x).Nonempty then sqn (holeVec φ X) else 0 := by
      unfold tjEventAProb
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (TJConf (Site d.toNat L))))
        (t := (Finset.univ : Finset (Finset (Site d.toNat L)))) (g := holes) (fun _ _ => Finset.mem_univ _)
        (fun η => if (holes η ∩ windowBox d L R ℓ x).Nonempty then ‖φ η‖ ^ 2 else 0)
      rw [← hfib]; refine Finset.sum_congr rfl fun X _ => ?_
      by_cases hne : (X ∩ windowBox d L R ℓ x).Nonempty
      · rw [ite_eq_left hne, sqn_holeVec_eq_sum']
        exact Finset.sum_congr rfl fun η hη => ite_eq_left ((Finset.mem_filter.mp hη).2.symm ▸ hne)
      · rw [ite_eq_right hne]; exact Finset.sum_eq_zero fun η hη => ite_eq_right ((Finset.mem_filter.mp hη).2.symm ▸ hne)
    rw [hsub, hevA, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
    by_cases hne : (X ∩ windowBox d L R ℓ x).Nonempty
    · rw [ite_eq_left hne, ite_eq_left hne, abs_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hdiff : |F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) - F (emptyConfig d.toNat ℓ)| ≤ 2 * M_F := by
        linarith [abs_sub (F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X))) (F (emptyConfig d.toNat ℓ)),
          hF_bd (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)), hF_bd (emptyConfig d.toNat ℓ)]
      have hsq_nn : 0 ≤ sqn (holeVec φ X) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    · rw [ite_eq_right hne, ite_eq_right hne, abs_zero, mul_zero]
  -- Part 2: Collar (`x ∈ Ω \ good`)
  have hcollar : |∑ x ∈ Ω \ good, (valX x - nsq φ * qfInt)| ≤ 2 * M_F * ζ * (torusSites d L : ℝ) * nsq φ := by
    have hcard : ((Ω \ good).card : ℝ) ≤ ζ * (torusSites d L : ℝ) := by
      have hsub : Ω \ good ⊆ goodᶜ := fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hcov.1
    calc |∑ x ∈ Ω \ good, (valX x - nsq φ * qfInt)|
        ≤ ∑ x ∈ Ω \ good, |valX x - nsq φ * qfInt| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Ω \ good, (2 * M_F * nsq φ) := Finset.sum_le_sum fun x _ => by
          have h1 := abs_sub (valX x) (nsq φ * qfInt)
          have h2 : |nsq φ * qfInt| ≤ M_F * nsq φ := by
            rw [abs_mul, abs_of_nonneg hnsq_nn, mul_comm]; exact mul_le_mul_of_nonneg_right hqf_bd hnsq_nn
          linarith [hvalX_bd x]
      _ = ((Ω \ good).card : ℝ) * (2 * M_F * nsq φ) := by simp
      _ ≤ (ζ * (torusSites d L : ℝ)) * (2 * M_F * nsq φ) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * M_F * ζ * (torusSites d L : ℝ) * nsq φ := by ring
  -- Part 3: Good sites (`x ∈ Ω ∩ good`) via `pointwise_good_window_hole_bound`!
  have hgood_sum : |∑ x ∈ Ω ∩ good, (valX x - nsq φ * qfInt)| ≤
      M_F * ((8 * Real.sqrt (max 0 τ_K) + (4 + C_K) * t) * (torusSites d L : ℝ) * nsq φ +
        (1 / t + C_K) * E_tr_tot + (C_K / (4 * t)) * E_imp_tot) := by
    -- Rewrite LHS as an integral over `ω`
    have hint_S := integrable_labelWeight_tj l v φ
    have hint_val : ∀ x : Site d.toNat L, Integrable (fun ω =>
        ∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
          F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X))) μall := fun x =>
      integrable_finset_sum _ fun X _ => (integrable_ampl_sq l v φ X).1.mul_const _
    have hval_int : ∀ x : Site d.toNat L, valX x - nsq φ * qfInt =
        ∫ ω, (∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
          F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) -
          labelWeight l v (holeVec φ) ω * qfInt) ∂μall := fun x => by
      rw [integral_sub (hint_val x) (hint_S.1.mul_const _), integral_mul_const, hint_S.2]
      congr 1; rw [integral_finset_sum _ fun X _ => (integrable_ampl_sq l v φ X).1.mul_const _]
      refine Finset.sum_congr rfl fun X _ => by rw [integral_mul_const, (integrable_ampl_sq l v φ X).2]
    have hsum_int : ∑ x ∈ Ω ∩ good, (valX x - nsq φ * qfInt) =
        ∫ ω, (∑ x ∈ Ω ∩ good, (∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
          F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) -
          labelWeight l v (holeVec φ) ω * qfInt)) ∂μall := by
      simp_rw [hval_int]
      exact (integral_finset_sum _ fun x _ => (hint_val x).sub (hint_S.1.mul_const _)).symm
    rw [hsum_int]
    -- Choose unique `α_x` for each `x ∈ Ω ∩ good`
    have hα_ex : ∀ x ∈ Ω ∩ good, ∃ α : Fin nW, z α x ^ 2 = 1 ∧ (∀ β, β ≠ α → z β x = 0) := fun x hx =>
      hcov.2.1 x (Finset.mem_inter.mp hx).2
    -- For each `ω`, sum the pointwise bound over `x ∈ Ω ∩ good` and reduce to `Sω`, `H_out(ω)`, `X(ω)`!
    let S_W : Finset (Fin d.toNat → ℤ) := Fintype.piFinset fun _ : Fin d.toNat => Finset.Icc (-(rW : ℤ)) (rW : ℤ)
    let S_near : Finset (Fin d.toNat → ℤ) := Fintype.piFinset fun _ : Fin d.toNat => Finset.Icc (-(rN : ℤ)) (rN : ℤ)
    have hSW_card : (S_W.card : ℝ) = ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat := by
      have h1 : S_W.card = (2 * rW + 1) ^ d.toNat := by
        rw [Fintype.card_piFinset]; simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1; omega
      exact_mod_cast h1
    have hSN_card : (S_near.card : ℝ) = ((2 * rN + 1 : ℕ) : ℝ) ^ d.toNat := by
      have h1 : S_near.card = (2 * rN + 1) ^ d.toNat := by
        rw [Fintype.card_piFinset]; simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1; omega
      exact_mod_cast h1
    have hbox_sq : ∀ (r : ℕ) (Δ : Fin d.toNat → ℤ),
        Δ ∈ Fintype.piFinset (fun _ : Fin d.toNat => Finset.Icc (-(r : ℤ)) (r : ℤ)) →
        ∑ j : Fin d.toNat, ((Δ j : ℤ) : ℝ) ^ 2 ≤ d.toReal * (r : ℝ) ^ 2 := fun r Δ hΔ => by
      have h1 : ∑ j : Fin d.toNat, ((Δ j : ℤ) : ℝ) ^ 2 ≤ ∑ _j : Fin d.toNat, (r : ℝ) ^ 2 :=
        Finset.sum_le_sum fun j _ => by
          have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hΔ j)
          have habs : |(Δ j : ℝ)| ≤ (r : ℝ) := abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hd_eq : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
      simpa [hd_eq] using h1
    -- Define the linear integrable RHS function of `ω`
    let B_pt (ω : Site d.toNat L → Label (Site d.toNat L)) : ℝ :=
      C_21 * t₂ * (2 * μ ^ (d.toReal / 2) * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω +
      C_21 * (1 / (4 * t₂) + 1) * μ⁻¹ * (labelWeight l v (holeVec φ) ω *
        ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
          (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))
    let Hout_pt (ω : Site d.toNat L → Label (Site d.toNat L)) : ℝ :=
      ∑ s ∈ Ωᶜ, ∑ X : Finset (Site d.toNat L), if s ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0
    let X_pt (ω : Site d.toNat L → Label (Site d.toNat L)) : ℝ :=
      labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
        (fun u => cbarD l v ω (torChD (c α) u))
        (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)
    let Hall_pt (ω : Site d.toNat L → Label (Site d.toNat L)) : ℝ :=
      ∑ s : Site d.toNat L, ∑ X : Finset (Site d.toNat L), if s ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0
    let Etr_pt (ω : Site d.toNat L → Label (Site d.toNat L)) : ℝ :=
      (3 * t₁) * (W0.card : ℝ) * Hall_pt ω +
      (3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ s₀ μ + (W0.card : ℝ) * tail_ε +
        (1 / (2 * t₁)) * (8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ))) *
          (torusSites d L : ℝ) * labelWeight l v (holeVec φ) ω +
      (1 / (2 * t₁)) * (W0.card : ℝ) * Hout_pt ω +
      (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) * (W0.card : ℝ) * B_pt ω +
      fermiRho d n₀ s₀ μ * ((9 / (2 * t₁) + 1) * (4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2)) +
        4 * ((2 * rN + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rN : ℝ) ^ 2)) /
        (c₁ * μ ^ (1 + d.toReal / 2)) * X_pt ω
    let Eimp_pt (ω : Site d.toNat L → Label (Site d.toNat L)) : ℝ :=
      12 * (W0.card : ℝ) * B_pt ω + (W0.card : ℝ) * Hout_pt ω
    let RHS_pt (ω : Site d.toNat L → Label (Site d.toNat L)) : ℝ :=
      M_F * ((8 * Real.sqrt (max 0 τ_K) + (4 + C_K) * t) * (torusSites d L : ℝ) * labelWeight l v (holeVec φ) ω +
        (1 / t + C_K) * Etr_pt ω + (C_K / (4 * t)) * Eimp_pt ω)
    have hint_Hout := integrable_vacProb_sum l v φ Ωᶜ
    have hint_Hall := integrable_vacProb_sum l v φ Finset.univ
    have hint_B : Integrable B_pt μall ∧ ∫ ω, B_pt ω ∂μall = B_lin := by
      refine ⟨(hint_S.1.const_mul _).add (hint_X.const_mul _), ?_⟩
      dsimp only [B_pt, B_lin, X_tot]
      rw [integral_add (hint_S.1.const_mul _) (hint_X.const_mul _), integral_const_mul, integral_const_mul, hint_S.2]; ring
    have int_add : ∀ {f g : (Site d.toNat L → Label (Site d.toNat L)) → ℝ},
        Integrable f μall → Integrable g μall →
        (∫ ω, (f ω + g ω) ∂μall) = (∫ ω, f ω ∂μall) + (∫ ω, g ω ∂μall) := fun hf hg => integral_add hf hg
    have hint_Etr : Integrable Etr_pt μall ∧ ∫ ω, Etr_pt ω ∂μall = E_tr_tot := by
      have hi1 : Integrable (fun ω => (3 * t₁) * (W0.card : ℝ) * Hall_pt ω) μall := hint_Hall.1.const_mul _
      have hi2 : Integrable (fun ω => (3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ s₀ μ + (W0.card : ℝ) * tail_ε +
          (1 / (2 * t₁)) * (8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ))) *
            (torusSites d L : ℝ) * labelWeight l v (holeVec φ) ω) μall := hint_S.1.const_mul _
      have hi3 : Integrable (fun ω => (1 / (2 * t₁)) * (W0.card : ℝ) * Hout_pt ω) μall := hint_Hout.1.const_mul _
      have hi4 : Integrable (fun ω => (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) * (W0.card : ℝ) * B_pt ω) μall := hint_B.1.const_mul _
      have hi5 : Integrable (fun ω => fermiRho d n₀ s₀ μ * ((9 / (2 * t₁) + 1) * (4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2)) +
          4 * ((2 * rN + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rN : ℝ) ^ 2)) /
          (c₁ * μ ^ (1 + d.toReal / 2)) * X_pt ω) μall := hint_X.const_mul _
      have hi12 : Integrable (fun ω => (3 * t₁) * (W0.card : ℝ) * Hall_pt ω +
          (3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ s₀ μ + (W0.card : ℝ) * tail_ε +
            (1 / (2 * t₁)) * (8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ))) *
              (torusSites d L : ℝ) * labelWeight l v (holeVec φ) ω) μall := hi1.add hi2
      have hi123 : Integrable (fun ω => (3 * t₁) * (W0.card : ℝ) * Hall_pt ω +
          (3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ s₀ μ + (W0.card : ℝ) * tail_ε +
            (1 / (2 * t₁)) * (8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ))) *
              (torusSites d L : ℝ) * labelWeight l v (holeVec φ) ω +
          (1 / (2 * t₁)) * (W0.card : ℝ) * Hout_pt ω) μall := hi12.add hi3
      have hi1234 : Integrable (fun ω => (3 * t₁) * (W0.card : ℝ) * Hall_pt ω +
          (3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ s₀ μ + (W0.card : ℝ) * tail_ε +
            (1 / (2 * t₁)) * (8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ))) *
              (torusSites d L : ℝ) * labelWeight l v (holeVec φ) ω +
          (1 / (2 * t₁)) * (W0.card : ℝ) * Hout_pt ω +
          (3 * (1 + 2 / t₁) + 4 / t₁ + 1 / (2 * t₁)) * (W0.card : ℝ) * B_pt ω) μall := hi123.add hi4
      refine ⟨hi1234.add hi5, ?_⟩
      dsimp only [Etr_pt, E_tr_tot, H_out, X_tot]
      rw [int_add hi1234 hi5, int_add hi123 hi4, int_add hi12 hi3, int_add hi1 hi2]
      dsimp only [Hall_pt, Hout_pt, X_pt]
      rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        hint_B.2]
      dsimp only [μall]
      rw [hint_Hall.2, hint_S.2, hint_Hout.2, sum_vacProb_eq_h_mul_nsq φ hφ]
      ring
    have hint_Eimp : Integrable Eimp_pt μall ∧ ∫ ω, Eimp_pt ω ∂μall = E_imp_tot := by
      refine ⟨(hint_B.1.const_mul _).add (hint_Hout.1.const_mul _), ?_⟩
      dsimp only [Eimp_pt, E_imp_tot, H_out]
      rw [int_add (hint_B.1.const_mul _) (hint_Hout.1.const_mul _), integral_const_mul, integral_const_mul,
        hint_B.2, hint_Hout.2]
    have hint_RHS : Integrable RHS_pt μall ∧ ∫ ω, RHS_pt ω ∂μall =
        M_F * ((8 * Real.sqrt (max 0 τ_K) + (4 + C_K) * t) * (torusSites d L : ℝ) * nsq φ +
          (1 / t + C_K) * E_tr_tot + (C_K / (4 * t)) * E_imp_tot) := by
      have hj1 : Integrable (fun ω => (8 * Real.sqrt (max 0 τ_K) + (4 + C_K) * t) * (torusSites d L : ℝ) * labelWeight l v (holeVec φ) ω) μall :=
        hint_S.1.const_mul _
      have hj2 : Integrable (fun ω => (1 / t + C_K) * Etr_pt ω) μall := hint_Etr.1.const_mul _
      have hj3 : Integrable (fun ω => (C_K / (4 * t)) * Eimp_pt ω) μall := hint_Eimp.1.const_mul _
      have hj12 : Integrable (fun ω => (8 * Real.sqrt (max 0 τ_K) + (4 + C_K) * t) * (torusSites d L : ℝ) * labelWeight l v (holeVec φ) ω +
          (1 / t + C_K) * Etr_pt ω) μall := hj1.add hj2
      refine ⟨(hj12.add hj3).const_mul M_F, ?_⟩
      dsimp only [RHS_pt]
      rw [integral_const_mul, int_add hj12 hj3, int_add hj1 hj2,
        integral_const_mul, integral_const_mul, integral_const_mul, hint_S.2, hint_Etr.2, hint_Eimp.2]
    -- Pointwise bound in `ω`
    have hpt_ω : ∀ ω, |∑ x ∈ Ω ∩ good, (∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
          F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) -
          labelWeight l v (holeVec φ) ω * qfInt)| ≤ RHS_pt ω := fun ω => by
      -- For each `x ∈ Ω ∩ good`, pick `(α x, u₀ x)` from `pointwise_good_window_hole_bound`
      have hgood_pt : ∀ x ∈ Ω ∩ good, ∃ (α : Fin nW) (u₀ : ↥(winOmega Ω (c α) (m α))),
          z α x ^ 2 = 1 ∧ (∀ β, β ≠ α → z β x = 0) ∧ torChD (c α) u₀.1 = x ∧
          (let pos (y : ↥W0) : Fin d.toNat → ℤ := fun j => u₀.1 j + torusCoord (y.1 j)
           let Ωz := winOmega Ω (c α) (m α)
           let χ := fun u => cbarD l v ω (torChD (c α) u)
           let Γ := normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω
           let occ_out := ∑ y : ↥W0, if x + y.1 ∉ Ω then
             ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0
           let occ_all := ∑ y : ↥W0,
             ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0
           let loc_imp := ∑ y : ↥W0, if hy : pos y ∈ Ωz then
             ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re else 0
           let loc_col := ∑ y : ↥W0, if hy : pos y ∈ Ωz then colErrSq d n₀ s₀ μ Ωz χ Γ ⟨pos y, hy⟩ else 0
           let loc_row := ∑ y : ↥W0, if hy : pos y ∈ Ωz then
             ∑ u : ↥Ωz, ∑ c' : Fin 2, ∑ a : Fin 2,
               ‖Γ (⟨pos y, hy⟩, c') (u, a) - fermiProjMat d n₀ s₀ μ Ωz χ (⟨pos y, hy⟩, c') (u, a)‖ ^ 2 else 0
           let loc_magW := ∑ y : ↥W0, ∑ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2
           let loc_magN := ∑ Δ ∈ S_near, ∑ a : Fin 3, (magField Ωz χ (u₀.1 + Δ) a - magField Ωz χ u₀.1 a) ^ 2
           let Sω := labelWeight l v (holeVec φ) ω
           |∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
               F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) - Sω * qfInt| ≤
           M_F * ((8 * Real.sqrt (max 0 τ_K) + (4 + C_K) * t) * Sω +
             (1 / t + C_K) * ((3 * t₁) * occ_all +
               (3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ s₀ μ + (W0.card : ℝ) * tail_ε +
                 (1 / (2 * t₁)) * (8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ))) * Sω +
               (1 / (2 * t₁)) * occ_out +
               ((1 + 2 / t₁) * loc_imp + (4 / t₁) * loc_col + (1 / (2 * t₁)) * loc_row +
                 fermiRho d n₀ s₀ μ * ((9 / (2 * t₁) + 1) * loc_magW + loc_magN)) * Sω) +
             (C_K / (4 * t)) * (4 * loc_imp * Sω + occ_out))) := fun x hx => by
        obtain ⟨α, hα1, hα0⟩ := hα_ex x hx
        have hp : ∃ u₀ : ↥(winOmega Ω (c α) (m α)), torChD (c α) u₀.1 = x ∧
            (let pos (y : ↥W0) : Fin d.toNat → ℤ := fun j => u₀.1 j + torusCoord (y.1 j)
             let Ωz := winOmega Ω (c α) (m α)
             let χ := fun u => cbarD l v ω (torChD (c α) u)
             let Γ := normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω
             let occ_out := ∑ y : ↥W0, if x + y.1 ∉ Ω then
               ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0
             let occ_all := ∑ y : ↥W0,
               ∑ X : Finset (Site d.toNat L), if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0
             let loc_imp := ∑ y : ↥W0, if hy : pos y ∈ Ωz then
               ∑ a : Fin 2, ((Γ - Γ * Γ) (⟨pos y, hy⟩, a) (⟨pos y, hy⟩, a)).re else 0
             let loc_col := ∑ y : ↥W0, if hy : pos y ∈ Ωz then colErrSq d n₀ s₀ μ Ωz χ Γ ⟨pos y, hy⟩ else 0
             let loc_row := ∑ y : ↥W0, if hy : pos y ∈ Ωz then
               ∑ u : ↥Ωz, ∑ c' : Fin 2, ∑ a : Fin 2,
                 ‖Γ (⟨pos y, hy⟩, c') (u, a) - fermiProjMat d n₀ s₀ μ Ωz χ (⟨pos y, hy⟩, c') (u, a)‖ ^ 2 else 0
             let loc_magW := ∑ y : ↥W0, ∑ a : Fin 3, (magField Ωz χ (pos y) a - magField Ωz χ u₀.1 a) ^ 2
             let loc_magN := ∑ Δ ∈ S_near, ∑ a : Fin 3, (magField Ωz χ (u₀.1 + Δ) a - magField Ωz χ u₀.1 a) ^ 2
             let Sω := labelWeight l v (holeVec φ) ω
             |∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
                 F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) - Sω * qfInt| ≤
             M_F * ((8 * Real.sqrt (max 0 τ_K) + (4 + C_K) * t) * Sω +
               (1 / t + C_K) * ((3 * t₁) * occ_all +
                 (3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ s₀ μ + (W0.card : ℝ) * tail_ε +
                   (1 / (2 * t₁)) * (8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ))) * Sω +
                 (1 / (2 * t₁)) * occ_out +
                 ((1 + 2 / t₁) * loc_imp + (4 / t₁) * loc_col + (1 / (2 * t₁)) * loc_row +
                   fermiRho d n₀ s₀ μ * ((9 / (2 * t₁) + 1) * loc_magW + loc_magN)) * Sω) +
               (C_K / (4 * t)) * (4 * loc_imp * Sω + occ_out))) :=
          pointwise_good_window_hole_bound d L R ℓ hR hℓ φ hφ Ω n₀ s₀ l μ v
            c m z hζ hML hm hsupp hsq hdiff hQcov hζ_small F hMF hF_bd u_mode hu_orth r_cut hr_cut ht ht₁
            ω x (Finset.mem_inter.mp hx).1 α hα1
        obtain ⟨u₀, hu₀, hbd⟩ := hp
        exact ⟨α, u₀, hα1, hα0, hu₀, hbd⟩
      choose αOf u₀Of hα1Of hα0Of hu₀Of hbdOf using hgood_pt
      -- Injectivity of `x ↦ (αOf x, u₀Of x)` on `Ω ∩ good`!
      have hpair_inj : ∀ x₁ (h₁ : x₁ ∈ Ω ∩ good) x₂ (h₂ : x₂ ∈ Ω ∩ good),
          αOf x₁ h₁ = αOf x₂ h₂ → (u₀Of x₁ h₁).1 = (u₀Of x₂ h₂).1 → x₁ = x₂ := fun x₁ h₁ x₂ h₂ hαe hue =>
        calc x₁ = torChD (c (αOf x₁ h₁)) (u₀Of x₁ h₁).1 := (hu₀Of x₁ h₁).symm
          _ = torChD (c (αOf x₂ h₂)) (u₀Of x₂ h₂).1 := congrArg₂ (fun α u => torChD (c α) u) hαe hue
          _ = x₂ := hu₀Of x₂ h₂
      -- Generic multiplicity bound: for any nonnegative `g α u`, `∑_{x ∈ Ω ∩ good} ∑_{y : W0} (if pos_x y ∈ Ωz then g (α_x) (pos_x y) else 0) ≤ |W0| * ∑ α, ∑ u, g α u`
      have hmult_W0 : ∀ (g : ∀ α : Fin nW, ↥(winOmega Ω (c α) (m α)) → ℝ), (∀ α u, 0 ≤ g α u) →
          (∑ x ∈ (Ω ∩ good).attach, ∑ y : ↥W0,
            if hy : (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y.1 j)) ∈ winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2))
            then g (αOf x.1 x.2) ⟨_, hy⟩ else 0) ≤
          (W0.card : ℝ) * ∑ α : Fin nW, ∑ u : ↥(winOmega Ω (c α) (m α)), g α u := fun g hg => by
        rw [Finset.sum_comm]
        -- Fix `y : ↥W0`: map `x ↦ (αOf x, pos_x y)` is INJECTIVE because `torChD (c α) (pos_x y) = x + y.1` determines `x`!
        have hy_le : ∀ y : ↥W0, (∑ x ∈ (Ω ∩ good).attach,
              if hy : (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y.1 j)) ∈ winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2))
              then g (αOf x.1 x.2) ⟨_, hy⟩ else 0) ≤
            ∑ α : Fin nW, ∑ u : ↥(winOmega Ω (c α) (m α)), g α u := fun y => by
          have hinj_y : ∀ x₁ x₂ : ↥(Ω ∩ good),
              (h₁ : (fun j => (u₀Of x₁.1 x₁.2).1 j + torusCoord (y.1 j)) ∈ winOmega Ω (c (αOf x₁.1 x₁.2)) (m (αOf x₁.1 x₁.2))) →
              (h₂ : (fun j => (u₀Of x₂.1 x₂.2).1 j + torusCoord (y.1 j)) ∈ winOmega Ω (c (αOf x₂.1 x₂.2)) (m (αOf x₂.1 x₂.2))) →
              (⟨αOf x₁.1 x₁.2, ⟨_, h₁⟩⟩ : Σ α : Fin nW, ↥(winOmega Ω (c α) (m α))) = ⟨αOf x₂.1 x₂.2, ⟨_, h₂⟩⟩ →
              x₁ = x₂ := fun x₁ x₂ h₁ h₂ heq => by
            have hαe : αOf x₁.1 x₁.2 = αOf x₂.1 x₂.2 := congrArg Sigma.fst heq
            have hpos_eq : (fun j => (u₀Of x₁.1 x₁.2).1 j + torusCoord (y.1 j)) =
                (fun j => (u₀Of x₂.1 x₂.2).1 j + torusCoord (y.1 j)) :=
              congrArg (fun p : Σ α : Fin nW, ↥(winOmega Ω (c α) (m α)) => p.2.1) heq
            have hu_eq : (u₀Of x₁.1 x₁.2).1 = (u₀Of x₂.1 x₂.2).1 := funext fun j => add_right_cancel (congrFun hpos_eq j)
            exact Subtype.ext (hpair_inj x₁.1 x₁.2 x₂.1 x₂.2 hαe hu_eq)
          let dom := (Ω ∩ good).attach.filter fun x =>
            (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y.1 j)) ∈ winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2))
          rw [← Fintype.sum_sigma (fun p : Σ α : Fin nW, ↥(winOmega Ω (c α) (m α)) => g p.1 p.2)]
          have h1 : (∑ x ∈ (Ω ∩ good).attach,
                if hy : (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y.1 j)) ∈ winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2))
                then g (αOf x.1 x.2) ⟨_, hy⟩ else 0) =
              ∑ x ∈ dom.attach, g (αOf x.1.1 x.1.2) ⟨_, (Finset.mem_filter.mp x.2).2⟩ := by
            trans ∑ x ∈ dom, if hy : (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y.1 j)) ∈ winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2))
                then g (αOf x.1 x.2) ⟨_, hy⟩ else 0
            · exact (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot =>
                dif_neg fun hy => hnot (Finset.mem_filter.mpr ⟨hx, hy⟩)).symm
            · rw [← Finset.sum_attach dom]
              exact Finset.sum_congr rfl fun x _ => dif_pos (Finset.mem_filter.mp x.2).2
          rw [h1]
          let φ_map : ↥dom → Σ α : Fin nW, ↥(winOmega Ω (c α) (m α)) := fun x =>
            ⟨αOf x.1.1 x.1.2, ⟨_, (Finset.mem_filter.mp x.2).2⟩⟩
          have hφ_inj : Set.InjOn φ_map (dom.attach : Set ↥dom) := fun x₁ _ x₂ _ heq =>
            Subtype.ext (hinj_y x₁.1 x₂.1 (Finset.mem_filter.mp x₁.2).2 (Finset.mem_filter.mp x₂.2).2 heq)
          rw [← Finset.sum_image (f := fun p : Σ α : Fin nW, ↥(winOmega Ω (c α) (m α)) => g p.1 p.2) hφ_inj]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hg p.1 p.2
        calc ∑ y : ↥W0, _ ≤ ∑ _y : ↥W0, (∑ α : Fin nW, ∑ u : ↥(winOmega Ω (c α) (m α)), g α u) :=
              Finset.sum_le_sum fun y _ => hy_le y
          _ = (W0.card : ℝ) * ∑ α : Fin nW, ∑ u : ↥(winOmega Ω (c α) (m α)), g α u := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      -- Same multiplicity bound for `magField` shifts over any box `S_B`!
      have hmag_box : ∀ (r : ℕ),
          let S_B : Finset (Fin d.toNat → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) (r : ℤ)
          (∑ x ∈ (Ω ∩ good).attach, ∑ Δ ∈ S_B, ∑ a : Fin 3,
            (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
              (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) ((u₀Of x.1 x.2).1 + Δ) a -
             magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
              (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2) ≤
          4 * ((2 * r + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (r : ℝ) ^ 2) / (c₁ * μ ^ (1 + d.toReal / 2)) *
            ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
              (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) := fun r => by
        intro S_B
        have hSB_card : (S_B.card : ℝ) = ((2 * r + 1 : ℕ) : ℝ) ^ d.toNat := by
          have h1 : S_B.card = (2 * r + 1) ^ d.toNat := by
            rw [Fintype.card_piFinset]; simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1; omega
          exact_mod_cast h1
        rw [Finset.sum_comm]
        have hΔ_le : ∀ Δ ∈ S_B, (∑ x ∈ (Ω ∩ good).attach, ∑ a : Fin 3,
              (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) ((u₀Of x.1 x.2).1 + Δ) a -
               magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2) ≤
            4 * (1 + μ * d.toReal * (r : ℝ) ^ 2) / (c₁ * μ ^ (1 + d.toReal / 2)) *
              ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) := fun Δ hΔ => by
          let φ_map : ↥(Ω ∩ good) → Σ α : Fin nW, ↥(winOmega Ω (c α) (m α)) := fun x => ⟨αOf x.1 x.2, u₀Of x.1 x.2⟩
          have hφ_inj : Set.InjOn φ_map ((Ω ∩ good).attach : Set ↥(Ω ∩ good)) := fun x₁ _ x₂ _ heq => by
            have hαe : αOf x₁.1 x₁.2 = αOf x₂.1 x₂.2 := congrArg Sigma.fst heq
            have hue : (u₀Of x₁.1 x₁.2).1 = (u₀Of x₂.1 x₂.2).1 :=
              congrArg (fun p : Σ α : Fin nW, ↥(winOmega Ω (c α) (m α)) => p.2.1) heq
            exact Subtype.ext (hpair_inj x₁.1 x₁.2 x₂.1 x₂.2 hαe hue)
          have h1 : (∑ x ∈ (Ω ∩ good).attach, ∑ a : Fin 3,
                (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                  (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) ((u₀Of x.1 x.2).1 + Δ) a -
                 magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                  (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2) ≤
              ∑ α : Fin nW, ∑ u : ↥(winOmega Ω (c α) (m α)), ∑ a : Fin 3,
                (magField (winOmega Ω (c α) (m α)) (fun w => cbarD l v ω (torChD (c α) w)) (u.1 + Δ) a -
                 magField (winOmega Ω (c α) (m α)) (fun w => cbarD l v ω (torChD (c α) w)) u.1 a) ^ 2 := by
            rw [← Fintype.sum_sigma (fun p : Σ α : Fin nW, ↥(winOmega Ω (c α) (m α)) =>
              ∑ a : Fin 3, (magField (winOmega Ω (c p.1) (m p.1)) (fun w => cbarD l v ω (torChD (c p.1) w)) (p.2.1 + Δ) a -
                magField (winOmega Ω (c p.1) (m p.1)) (fun w => cbarD l v ω (torChD (c p.1) w)) p.2.1 a) ^ 2)]
            rw [← Finset.sum_image (f := fun p : Σ α : Fin nW, ↥(winOmega Ω (c α) (m α)) =>
              ∑ a : Fin 3, (magField (winOmega Ω (c p.1) (m p.1)) (fun w => cbarD l v ω (torChD (c p.1) w)) (p.2.1 + Δ) a -
                magField (winOmega Ω (c p.1) (m p.1)) (fun w => cbarD l v ω (torChD (c p.1) w)) p.2.1 a) ^ 2) hφ_inj]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          refine h1.trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun α _ => ?_
          set Ωz := winOmega Ω (c α) (m α)
          set χ := fun w => cbarD l v ω (torChD (c α) w)
          set Γ := normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω
          have htsum : ∑ u : ↥Ωz, ∑ a : Fin 3, (magField Ωz χ (u.1 + Δ) a - magField Ωz χ u.1 a) ^ 2 ≤
              ∑' u : Fin d.toNat → ℤ, ∑ a : Fin 3, (magField Ωz χ (u + Δ) a - magField Ωz χ u a) ^ 2 := by
            rw [Finset.sum_coe_sort Ωz (fun u => ∑ a : Fin 3, (magField Ωz χ (u + Δ) a - magField Ωz χ u a) ^ 2)]
            have hsupp_fin : ∀ u : Fin d.toNat → ℤ, u ∉ Ωz ∪ Ωz.image (· - Δ) →
                ∑ a : Fin 3, (magField Ωz χ (u + Δ) a - magField Ωz χ u a) ^ 2 = 0 := fun u hu => by
              have h1 : u ∉ Ωz := fun h => hu (Finset.mem_union_left _ h)
              have h2 : u + Δ ∉ Ωz := fun h => hu (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u + Δ, h, by abel⟩))
              simp [magField, h1, h2]
            rw [(hasSum_sum_of_ne_finset_zero hsupp_fin).tsum_eq]
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hB0 : 0 ≤ boundaryB d μ Ωz χ := by
            unfold boundaryB; refine integral_nonneg fun K => mul_nonneg ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            exact le_min (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hμ.le) zero_le_one
          have hBbd : boundaryB d μ Ωz χ ≤ excessX d n₀ s₀ μ Ωz χ Γ / (c₁ * μ ^ (1 + d.toReal / 2)) := by
            have hΓadm := normGamma_admissible d L l v orbSign hsg (holeVec φ) Ω (c α) (m α) (hmL α) (z α) (hz_le1 α) ω
            have hW0 := (excessX_eq_pos_neg_sub_turnW d n₀ s₀ hn₀ hs₀ μ Ωz χ (fun u _ => cbarD_norm_sq l v ω _) Γ hΓadm).2
            rw [le_div_iff₀ (mul_pos hc₁ (Real.rpow_pos_of_pos hμ _))]
            have h1 := (hL21 ω α).1
            have h2 : 0 ≤ c₁ * turnW d n₀ s₀ Ωz χ Γ := mul_nonneg hc₁.le hW0
            linarith
          have hd_nn : 0 ≤ d.toReal := by cases d <;> norm_num [Dim.toReal]
          calc _ ≤ 4 * (1 + μ * ∑ j : Fin d.toNat, ((Δ j : ℤ) : ℝ) ^ 2) * boundaryB d μ Ωz χ := htsum.trans (hL22a ω α Δ)
            _ ≤ 4 * (1 + μ * d.toReal * (r : ℝ) ^ 2) * boundaryB d μ Ωz χ := by
                have hsq1 : μ * ∑ j : Fin d.toNat, ((Δ j : ℤ) : ℝ) ^ 2 ≤ μ * d.toReal * (r : ℝ) ^ 2 := by
                  have := mul_le_mul_of_nonneg_left (hbox_sq r Δ hΔ) hμ.le; linarith
                exact mul_le_mul_of_nonneg_right (by linarith) hB0
            _ ≤ 4 * (1 + μ * d.toReal * (r : ℝ) ^ 2) * (excessX d n₀ s₀ μ Ωz χ Γ / (c₁ * μ ^ (1 + d.toReal / 2))) :=
                mul_le_mul_of_nonneg_left hBbd (by positivity)
            _ = _ := by ring
        calc ∑ Δ ∈ S_B, _ ≤ ∑ _Δ ∈ S_B, _ := Finset.sum_le_sum hΔ_le
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hSB_card]; ring
      -- Bound `∑ x ∈ Ω ∩ good, loc_magW(x)` via `hmag_box rW`
      have hmagW_le : (∑ x ∈ (Ω ∩ good).attach, ∑ y : ↥W0, ∑ a : Fin 3,
            (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
              (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y.1 j)) a -
             magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
              (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2) ≤
          4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2) / (c₁ * μ ^ (1 + d.toReal / 2)) *
            ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
              (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) := by
        refine (Finset.sum_le_sum fun x _ => ?_).trans (hmag_box rW)
        let φΔ (y : ↥W0) : Fin d.toNat → ℤ := fun j => torusCoord (y.1 j)
        have hinj : Set.InjOn φΔ ((Finset.univ : Finset ↥W0) : Set ↥W0) := fun y₁ _ y₂ _ heq => Subtype.ext <| funext fun j => by
          rw [← torusCoord_cast (y₁.1 j), ← torusCoord_cast (y₂.1 j)]; exact congrArg (fun z : ℤ => (z : ZMod L)) (congrFun heq j)
        have hmaps : ∀ y ∈ (Finset.univ : Finset ↥W0), φΔ y ∈ S_W := fun y _ => by
          refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
          have hbd := (Finset.mem_filter.mp y.2).2 j; simp only [Pi.zero_apply, sub_zero] at hbd
          have habs : |(φΔ y j : ℝ)| ≤ (rW : ℝ) := hbd.trans (Nat.le_ceil _)
          exact abs_le.mp (by exact_mod_cast habs : |φΔ y j| ≤ (rW : ℤ))
        have hsum_rew : (∑ y : ↥W0, ∑ a : Fin 3,
              (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y.1 j)) a -
               magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2) =
            ∑ y : ↥W0, ∑ a : Fin 3,
              (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) ((u₀Of x.1 x.2).1 + φΔ y) a -
               magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2 := rfl
        rw [hsum_rew, ← Finset.sum_image (f := fun Δ => ∑ a : Fin 3,
          (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
            (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) ((u₀Of x.1 x.2).1 + Δ) a -
           magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
            (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      -- Bound `∑ x ∈ Ω ∩ good` of `occ_all`, `occ_out`, `loc_imp`, `loc_col`, `loc_row`
      have hocc_all_le : (∑ x ∈ (Ω ∩ good).attach, ∑ y : ↥W0,
            ∑ X : Finset (Site d.toNat L), if x.1 + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0) ≤
          (W0.card : ℝ) * Hall_pt ω := by
        rw [Finset.sum_comm]
        calc ∑ y : ↥W0, ∑ x ∈ (Ω ∩ good).attach, ∑ X : Finset (Site d.toNat L),
                (if x.1 + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0)
            ≤ ∑ _y : ↥W0, Hall_pt ω := Finset.sum_le_sum fun y _ => by
              rw [Finset.sum_attach (Ω ∩ good) (fun x => ∑ X, if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0)]
              have hinj : Set.InjOn (fun x : Site d.toNat L => x + y.1) ((Ω ∩ good : Finset _) : Set _) :=
                fun x₁ _ x₂ _ h => add_right_cancel h
              rw [← Finset.sum_image (f := fun s => ∑ X, if s ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0) hinj]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          _ = (W0.card : ℝ) * Hall_pt ω := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hocc_out_le : (∑ x ∈ (Ω ∩ good).attach, ∑ y : ↥W0, if x.1 + y.1 ∉ Ω then
            ∑ X : Finset (Site d.toNat L), if x.1 + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0) ≤
          (W0.card : ℝ) * Hout_pt ω := by
        rw [Finset.sum_comm]
        calc ∑ y : ↥W0, ∑ x ∈ (Ω ∩ good).attach, (if x.1 + y.1 ∉ Ω then
                ∑ X : Finset (Site d.toNat L), if x.1 + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0)
            ≤ ∑ _y : ↥W0, Hout_pt ω := Finset.sum_le_sum fun y _ => by
              rw [Finset.sum_attach (Ω ∩ good) (fun x => if x + y.1 ∉ Ω then ∑ X, if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0)]
              have hinj : Set.InjOn (fun x : Site d.toNat L => x + y.1) ((Ω ∩ good : Finset _) : Set _) :=
                fun x₁ _ x₂ _ h => add_right_cancel h
              rw [← Finset.sum_image (f := fun s => if s ∉ Ω then ∑ X, if s ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0) hinj]
              calc _ ≤ ∑ s : Site d.toNat L, if s ∉ Ω then ∑ X, if s ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 else 0 :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ => by
                      by_cases hs : s ∉ Ω
                      · rw [ite_eq_left hs]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
                      · rw [ite_eq_right hs]
                _ = Hout_pt ω := by rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext s; simp) fun _ _ => rfl
          _ = (W0.card : ℝ) * Hout_pt ω := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      let B_α (α : Fin nW) : ℝ :=
        C_21 * (μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ)) ^ (1 / 2 : ℝ) *
          (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
            (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) ^ (1 / 2 : ℝ) +
        C_21 * (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
          (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))
      have hB_sum_ω : labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, B_α α ≤ B_pt ω := by
        have hΩ_le : ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ) ≤ 2 * (Ω.card : ℝ) := by
          have h1 : ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ) ≤ (1 + ζ) * (Ω.card : ℝ) := by
            simp_rw [card_winOmega_eq_filter_boxPts]; exact hΩcov
          linarith [mul_le_mul_of_nonneg_right (show 1 + ζ ≤ 2 by linarith) (Nat.cast_nonneg Ω.card : (0 : ℝ) ≤ _)]
        calc _ ≤ labelWeight l v (holeVec φ) ω * ∑ α : Fin nW,
                C_21 * (t₂ * (μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ)) +
                  (1 / (4 * t₂) + 1) * (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                    (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_) (hS_nn ω)
              have ha : 0 ≤ μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ) :=
                mul_nonneg (Real.rpow_nonneg hμ.le _) (Nat.cast_nonneg _)
              have hb : 0 ≤ μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                  (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) :=
                mul_nonneg (inv_nonneg.mpr hμ.le) (hL21 ω α).2.2.2.2.2.2
              dsimp only [B_α]
              rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
              have h1 := mul_le_mul_of_nonneg_left (sqrt_mul_le_amgm ha hb ht₂) hC21.le
              linarith [show C_21 * (t₂ * (μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ)) +
                  (1 / (4 * t₂) + 1) * (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                    (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) =
                C_21 * (t₂ * (μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ)) +
                  (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                    (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) / (4 * t₂)) +
                C_21 * (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                  (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) by ring]
          _ = C_21 * t₂ * (μ ^ (d.toReal / 2) * ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) * labelWeight l v (holeVec φ) ω +
              C_21 * (1 / (4 * t₂) + 1) * μ⁻¹ * X_pt ω := by
              dsimp only [X_pt]; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
          _ ≤ B_pt ω := by
              dsimp only [B_pt, X_pt]
              refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hS_nn ω)) le_rfl
              calc μ ^ (d.toReal / 2) * ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)
                  ≤ μ ^ (d.toReal / 2) * (2 * (Ω.card : ℝ)) := mul_le_mul_of_nonneg_left hΩ_le (Real.rpow_nonneg hμ.le _)
                _ = 2 * μ ^ (d.toReal / 2) * (Ω.card : ℝ) := by ring
      have himp_tot_le : labelWeight l v (holeVec φ) ω * (∑ x ∈ (Ω ∩ good).attach, ∑ y : ↥W0,
            if hy : (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y.1 j)) ∈ winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2))
            then ∑ a : Fin 2, ((normGamma d L l v orbSign (holeVec φ) Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)) (z (αOf x.1 x.2)) ω -
              normGamma d L l v orbSign (holeVec φ) Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)) (z (αOf x.1 x.2)) ω *
              normGamma d L l v orbSign (holeVec φ) Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)) (z (αOf x.1 x.2)) ω) (⟨_, hy⟩, a) (⟨_, hy⟩, a)).re else 0) ≤
          3 * (W0.card : ℝ) * B_pt ω := by
        have h1 := hmult_W0 (fun α u => ∑ a : Fin 2, ((normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω -
            normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω *
            normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) (u, a) (u, a)).re) fun α u => by
          set Γα := normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω
          have hΓadm := normGamma_admissible d L l v orbSign hsg (holeVec φ) Ω (c α) (m α) (hmL α) (z α) (hz_le1 α) ω
          have hsub := isAdmissibleGamma_imp_psd _ _ (fun _ _ => cbarD_norm_sq l v ω _) Γα hΓadm
          refine Finset.sum_nonneg fun a _ => ?_
          have h := hsub.re_dotProduct_nonneg (Pi.single (u, a) (1 : ℂ))
          have hv : star (Pi.single (u, a) (1 : ℂ)) ⬝ᵥ (Γα - Γα * Γα) *ᵥ Pi.single (u, a) (1 : ℂ) = (Γα - Γα * Γα) (u, a) (u, a) := by
            rw [Matrix.mulVec_single, dotProduct, Finset.sum_eq_single (u, a)]
            · simp
            · intro j _ hj; simp [Pi.single_eq_of_ne hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          simpa only [RCLike.re_to_complex, hv] using h
        have htr : ∀ α : Fin nW, (∑ u : ↥(winOmega Ω (c α) (m α)), ∑ a : Fin 2,
              ((normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω -
                normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω *
                normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) (u, a) (u, a)).re) =
            impurityTrace (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) := fun α => by
          unfold impurityTrace; rw [Matrix.trace, Fintype.sum_prod_type, Complex.re_sum]
          exact Finset.sum_congr rfl fun u _ => by rw [Complex.re_sum]; rfl
        simp_rw [htr] at h1
        calc _ ≤ labelWeight l v (holeVec φ) ω * ((W0.card : ℝ) * ∑ α : Fin nW, impurityTrace (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) :=
              mul_le_mul_of_nonneg_left h1 (hS_nn ω)
          _ ≤ labelWeight l v (holeVec φ) ω * ((W0.card : ℝ) * ∑ α : Fin nW, 3 * B_α α) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => (hL21 ω α).2.2.2.2.2.1) (Nat.cast_nonneg _)) (hS_nn ω)
          _ = 3 * (W0.card : ℝ) * (labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, B_α α) := by rw [← Finset.mul_sum]; ring
          _ ≤ 3 * (W0.card : ℝ) * B_pt ω := mul_le_mul_of_nonneg_left hB_sum_ω (by positivity)
      have hcol_tot_le : labelWeight l v (holeVec φ) ω * (∑ x ∈ (Ω ∩ good).attach, ∑ y : ↥W0,
            if hy : (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y.1 j)) ∈ winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2))
            then colErrSq d n₀ s₀ μ (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
              (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u))
              (normGamma d L l v orbSign (holeVec φ) Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)) (z (αOf x.1 x.2)) ω) ⟨_, hy⟩ else 0) ≤
          (W0.card : ℝ) * B_pt ω := by
        have h1 := hmult_W0 (fun α u => colErrSq d n₀ s₀ μ (winOmega Ω (c α) (m α))
            (fun w => cbarD l v ω (torChD (c α) w)) (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) u) fun α u => by
          have hΓadm := normGamma_admissible d L l v orbSign hsg (holeVec φ) Ω (c α) (m α) (hmL α) (z α) (hz_le1 α) ω
          exact (hsDistSq_parseval_bounds d n₀ s₀ μ _ _ (fun _ _ => cbarD_norm_sq l v ω _) _ hΓadm).1 u
        have hsum_col : ∀ α : Fin nW, (∑ u : ↥(winOmega Ω (c α) (m α)), colErrSq d n₀ s₀ μ _ _ _ u) =
            hsDistSq d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun w => cbarD l v ω (torChD (c α) w))
              (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) := fun α => by
          have hΓadm := normGamma_admissible d L l v orbSign hsg (holeVec φ) Ω (c α) (m α) (hmL α) (z α) (hz_le1 α) ω
          exact (hsDistSq_parseval_bounds d n₀ s₀ μ _ _ (fun _ _ => cbarD_norm_sq l v ω _) _ hΓadm).2.1
        simp_rw [hsum_col] at h1
        calc _ ≤ labelWeight l v (holeVec φ) ω * ((W0.card : ℝ) * ∑ α : Fin nW, hsDistSq d n₀ s₀ μ (winOmega Ω (c α) (m α))
              (fun w => cbarD l v ω (torChD (c α) w)) (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) :=
              mul_le_mul_of_nonneg_left h1 (hS_nn ω)
          _ ≤ labelWeight l v (holeVec φ) ω * ((W0.card : ℝ) * ∑ α : Fin nW, B_α α) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => (hL21 ω α).2.1) (Nat.cast_nonneg W0.card))
                (hS_nn ω)
          _ = (W0.card : ℝ) * (labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, B_α α) := by ring
          _ ≤ (W0.card : ℝ) * B_pt ω := mul_le_mul_of_nonneg_left hB_sum_ω (Nat.cast_nonneg _)
      have hrow_tot_le : labelWeight l v (holeVec φ) ω * (∑ x ∈ (Ω ∩ good).attach, ∑ y : ↥W0,
            if hy : (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y.1 j)) ∈ winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2))
            then ∑ u : ↥(winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2))), ∑ c' : Fin 2, ∑ a : Fin 2,
              ‖normGamma d L l v orbSign (holeVec φ) Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)) (z (αOf x.1 x.2)) ω (⟨_, hy⟩, c') (u, a) -
               fermiProjMat d n₀ s₀ μ (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                (fun w => cbarD l v ω (torChD (c (αOf x.1 x.2)) w)) (⟨_, hy⟩, c') (u, a)‖ ^ 2 else 0) ≤
          (W0.card : ℝ) * B_pt ω := by
        have h1 := hmult_W0 (fun α w => ∑ u : ↥(winOmega Ω (c α) (m α)), ∑ c' : Fin 2, ∑ a : Fin 2,
            ‖normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω (w, c') (u, a) -
             fermiProjMat d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun v' => cbarD l v ω (torChD (c α) v')) (w, c') (u, a)‖ ^ 2)
          fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hsum_row : ∀ α : Fin nW, (∑ w : ↥(winOmega Ω (c α) (m α)), ∑ u : ↥(winOmega Ω (c α) (m α)),
              ∑ c' : Fin 2, ∑ a : Fin 2,
                ‖normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω (w, c') (u, a) -
                 fermiProjMat d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun v' => cbarD l v ω (torChD (c α) v')) (w, c') (u, a)‖ ^ 2) ≤
            hsDistSq d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun v' => cbarD l v ω (torChD (c α) v'))
              (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) := fun α => by
          have hΓadm := normGamma_admissible d L l v orbSign hsg (holeVec φ) Ω (c α) (m α) (hmL α) (z α) (hz_le1 α) ω
          have hpar := hsDistSq_parseval_bounds d n₀ s₀ μ _ _ (fun _ _ => cbarD_norm_sq l v ω _) _ hΓadm
          rw [Finset.sum_comm, ← hpar.2.1]
          exact Finset.sum_le_sum fun u _ => hpar.2.2.1 u
        calc _ ≤ labelWeight l v (holeVec φ) ω * ((W0.card : ℝ) * ∑ α : Fin nW, hsDistSq d n₀ s₀ μ (winOmega Ω (c α) (m α))
              (fun v' => cbarD l v ω (torChD (c α) v')) (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => hsum_row α) (Nat.cast_nonneg _))) (hS_nn ω)
          _ ≤ labelWeight l v (holeVec φ) ω * ((W0.card : ℝ) * ∑ α : Fin nW, B_α α) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => (hL21 ω α).2.1) (Nat.cast_nonneg W0.card))
                (hS_nn ω)
          _ = (W0.card : ℝ) * (labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, B_α α) := by ring
          _ ≤ (W0.card : ℝ) * B_pt ω := mul_le_mul_of_nonneg_left hB_sum_ω (Nat.cast_nonneg _)
      -- Sum `hbdOf` over `(Ω ∩ good).attach` and combine all bounds!
      have hcard_le_N : ((Ω ∩ good).card : ℝ) ≤ (torusSites d L : ℝ) := by
        have h1 : (Ω ∩ good).card ≤ Fintype.card (Site d.toNat L) := Finset.card_le_univ _
        have h2 : Fintype.card (Site d.toNat L) = torusSites d L := by
          unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
        exact_mod_cast (h2 ▸ h1)
      have htail_nn : 0 ≤ tail_ε := tsum_nonneg fun _ => by split_ifs <;> positivity
      calc |∑ x ∈ Ω ∩ good, (∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
              F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) -
              labelWeight l v (holeVec φ) ω * qfInt)|
          ≤ ∑ x ∈ Ω ∩ good, |∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
              F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) -
              labelWeight l v (holeVec φ) ω * qfInt| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x ∈ (Ω ∩ good).attach, |∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
              F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x.1 + y.1 ∈ X)) -
              labelWeight l v (holeVec φ) ω * qfInt| := (Finset.sum_attach _ _).symm
        _ ≤ ∑ x ∈ (Ω ∩ good).attach, _ := Finset.sum_le_sum fun x _ => hbdOf x.1 x.2
        _ ≤ RHS_pt ω := by
            simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
              Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
            dsimp only [RHS_pt, Etr_pt, Eimp_pt]
            refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) hMF
            · have hc0 : 0 ≤ 8 * Real.sqrt (max 0 τ_K) + (4 + C_K) * t :=
                add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
                  (mul_nonneg (by linarith) ht.le)
              have h1 := mul_le_mul_of_nonneg_right hcard_le_N (mul_nonneg hc0 (hS_nn ω))
              linarith
            · refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (div_nonneg zero_le_one ht.le) hCK_nn)
              have hS_const_le : ((Ω ∩ good).card : ℝ) * (3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ s₀ μ +
                    (W0.card : ℝ) * tail_ε +
                    (1 / (2 * t₁)) * (8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ))) *
                  labelWeight l v (holeVec φ) ω ≤
                  (3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ s₀ μ + (W0.card : ℝ) * tail_ε +
                    (1 / (2 * t₁)) * (8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ))) *
                  (torusSites d L : ℝ) * labelWeight l v (holeVec φ) ω := by
                have hd_nn : 0 ≤ d.toReal := by cases d <;> norm_num [Dim.toReal]
                have hc0 : 0 ≤ 3 * t₁ * (W0.card : ℝ) * fermiRho d n₀ s₀ μ + (W0.card : ℝ) * tail_ε +
                    (1 / (2 * t₁)) * (8 * fermiRho d n₀ s₀ μ * (W0.card : ℝ) * (d.toReal * (ℓ / 2) * Real.sqrt ζ)) :=
                  add_nonneg (add_nonneg
                    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht₁.le) (Nat.cast_nonneg _)) hρ_nn)
                    (mul_nonneg (Nat.cast_nonneg _) htail_nn))
                    (mul_nonneg (div_nonneg zero_le_one (mul_nonneg zero_le_two ht₁.le))
                      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρ_nn) (Nat.cast_nonneg _))
                        (mul_nonneg (mul_nonneg hd_nn (div_nonneg hℓ.le zero_le_two)) (Real.sqrt_nonneg _))))
                have h1 := mul_le_mul_of_nonneg_right hcard_le_N (mul_nonneg hc0 (hS_nn ω))
                linarith
              have hmagN_scaled := mul_le_mul_of_nonneg_left (hmag_box rN) (hS_nn ω)
              have hmagW_scaled := mul_le_mul_of_nonneg_left hmagW_le (hS_nn ω)
              set MW_sum := ∑ x ∈ (Ω ∩ good).attach, ∑ y : ↥W0, ∑ a : Fin 3,
                (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                  (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y.1 j)) a -
                 magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                  (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2
              set MN_sum := ∑ x ∈ (Ω ∩ good).attach, ∑ Δ ∈ S_near, ∑ a : Fin 3,
                (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                  (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) ((u₀Of x.1 x.2).1 + Δ) a -
                 magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                  (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2
              have hmag_comb : fermiRho d n₀ s₀ μ * ((9 / (2 * t₁) + 1) * (MW_sum * labelWeight l v (holeVec φ) ω) +
                    MN_sum * labelWeight l v (holeVec φ) ω) ≤
                  fermiRho d n₀ s₀ μ * ((9 / (2 * t₁) + 1) * (4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2)) +
                    4 * ((2 * rN + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rN : ℝ) ^ 2)) /
                    (c₁ * μ ^ (1 + d.toReal / 2)) * X_pt ω := by
                have h1 : (9 / (2 * t₁) + 1) * (MW_sum * labelWeight l v (holeVec φ) ω) + MN_sum * labelWeight l v (holeVec φ) ω ≤
                    ((9 / (2 * t₁) + 1) * (4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2)) +
                      4 * ((2 * rN + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rN : ℝ) ^ 2)) /
                      (c₁ * μ ^ (1 + d.toReal / 2)) * X_pt ω := by
                  have hW' := mul_le_mul_of_nonneg_left hmagW_scaled (add_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 9) (mul_nonneg zero_le_two ht₁.le)) zero_le_one)
                  rw [mul_comm MW_sum, mul_comm MN_sum]
                  refine (add_le_add hW' hmagN_scaled).trans_eq ?_
                  dsimp only [X_pt]; ring
                have h2 := mul_le_mul_of_nonneg_left h1 hρ_nn
                linarith [show fermiRho d n₀ s₀ μ * (((9 / (2 * t₁) + 1) * (4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2)) +
                    4 * ((2 * rN + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rN : ℝ) ^ 2)) / (c₁ * μ ^ (1 + d.toReal / 2)) * X_pt ω) =
                  fermiRho d n₀ s₀ μ * ((9 / (2 * t₁) + 1) * (4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2)) +
                    4 * ((2 * rN + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rN : ℝ) ^ 2)) / (c₁ * μ ^ (1 + d.toReal / 2)) * X_pt ω by ring]
              have h1 := mul_le_mul_of_nonneg_left hocc_all_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) ht₁.le)
              have h2 := mul_le_mul_of_nonneg_left hocc_out_le (div_nonneg zero_le_one (mul_nonneg zero_le_two ht₁.le))
              have h3 := mul_le_mul_of_nonneg_left himp_tot_le (add_nonneg zero_le_one (div_nonneg zero_le_two ht₁.le))
              have h4 := mul_le_mul_of_nonneg_left hcol_tot_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) ht₁.le)
              have h5 := mul_le_mul_of_nonneg_left hrow_tot_le (div_nonneg zero_le_one (mul_nonneg zero_le_two ht₁.le))
              linarith
            · refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hCK_nn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ht.le))
              linarith [mul_le_mul_of_nonneg_left himp_tot_le (by norm_num : (0 : ℝ) ≤ 4), hocc_out_le]
    calc |∫ ω, (∑ x ∈ Ω ∩ good, (∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
            F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) -
            labelWeight l v (holeVec φ) ω * qfInt)) ∂μall|
        ≤ ∫ ω, |∑ x ∈ Ω ∩ good, (∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
            F (qfConfig d L R ℓ hR (Finset.univ.filter fun y : ↥W0 => x + y.1 ∈ X)) -
            labelWeight l v (holeVec φ) ω * qfInt)| ∂μall := abs_integral_le_integral_abs
      _ ≤ ∫ ω, RHS_pt ω ∂μall :=
          integral_mono (integrable_finset_sum _ fun x _ => (hint_val x).sub (hint_S.1.mul_const _)).abs hint_RHS.1 hpt_ω
      _ = _ := hint_RHS.2
  have htri := (abs_add_le
      ((∑ x ∈ Ωᶜ, (valX x - nsq φ * F (emptyConfig d.toNat ℓ))) + (∑ x ∈ Ω \ good, (valX x - nsq φ * qfInt)))
      (∑ x ∈ Ω ∩ good, (valX x - nsq φ * qfInt))).trans
    (add_le_add (abs_add_le (∑ x ∈ Ωᶜ, (valX x - nsq φ * F (emptyConfig d.toNat ℓ)))
      (∑ x ∈ Ω \ good, (valX x - nsq φ * qfInt))) le_rfl)
  linarith [htri, hcase1, hcollar, hgood_sum]


end TypicalWindowsAssembly

end HubbardFerro.Assembly
