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
import all HubbardFerro.Typical.Section41Back

/-!
# Section 4.1 Ensemble Helpers (Spin Lower Bound and Ensemble Assembly)
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Assembly

open Filter Topology MeasureTheory HubbardCoexistence HubbardDoping
open scoped BigOperators InnerProductSpace Matrix ComplexOrder ENNReal

section TypicalWindowsEnsemble

open HubbardCoexistence.Phys HubbardCoexistence.Phys.Measurement HubbardDoping.Spin HubbardDoping.Body
  HubbardFerro.Excess HubbardTexture
open scoped Matrix ComplexConjugate

set_option maxHeartbeats 2400000 in
/-- **Lemma 5B-3 (`single_phi_spin_lower_bound`):**
Lower bound on `∑ x ∈ Ω, tjBoxSpinSq (W_ℓ(x)) φ` (and hence `avgBoxSpinNorm` and `avgEventASpinNorm - avgEventAProb`)
via `Spins.cell_sum_spinSq_lower`, `tjBoxSpinSq_sub_subset_le`, `normGamma_vanishes_flipped`, and Lemma 2.2(a),(b)! -/
private lemma single_phi_spin_lower_bound (d : Dim) (L : ℕ) [NeZero L]
    (R ℓ : ℝ) (hR : 0 < R) (hℓ : 0 < ℓ) (hℓRL : ℓ * R < (L : ℝ))
    {h : ℕ} (φ : TJConf (Site d.toNat L) → ℂ) (hφ : SuppOn (fun η => (holes η).card = h) φ)
    (Ω : Finset (Site d.toNat L))
    (n₀ s₀ l : ℕ) (hn₀ : 1 ≤ n₀) (hs₀ : 1 ≤ s₀) (hl1 : 1 ≤ l) (hlL : l ≤ L)
    (μ : ℝ) (hμ : 0 < μ) (v : Site d.toNat L)
    {nW M : ℕ} (c : Fin nW → Site d.toNat L) (m : Fin nW → Fin d.toNat → ℕ)
    (z : Fin nW → Site d.toNat L → ℝ) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hlζ : (l : ℝ) * (1 / R) ≤ ζ) (h4ζ : 4 * ζ < ℓ)
    (hML : 2 * M + 2 ≤ L) (hm : ∀ α j, m α j ≤ M)
    (hsupp : ∀ α x, z α x ≠ 0 →
      ∃ u : Fin d.toNat → ℕ, (∀ j, 1 ≤ u j ∧ u j + 1 < m α j) ∧ x = torPt (c α) u)
    (hsq : ∀ x, ∑ α, z α x ^ 2 = 1)
    (hdiff : ∀ x a, ∑ α, (z α (x + Pi.single a 1) - z α x) ^ 2 ≤ ζ * (1 / R) ^ 2)
    (hQcov : (∑ α, ((boxPts (m α)).card : ℝ)) ≤ (1 + ζ) * (torusSites d L : ℝ))
    (hΩcov : (∑ α, (((boxPts (m α)).filter fun u => torPt (c α) u ∈ Ω).card : ℝ)) ≤
      (1 + ζ) * (Ω.card : ℝ))
    (hζ_small : d.toReal * (ℓ / 2) * Real.sqrt ζ ≤ 1 / 2)
    {c₁ C_21 C_22 : ℝ} (hc₁ : 0 < c₁) (hC21 : 0 < C_21) (hC22 : 0 < C_22)
    (hρ_pos : 0 < fermiRho d n₀ s₀ μ)
    (hL21 : ∀ (ω : Site d.toNat L → Label (Site d.toNat L)) (α : Fin nW),
      let Ωz := winOmega Ω (c α) (m α)
      let χ := fun u => cbarD l v ω (torChD (c α) u)
      let Γ := normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω
      let X := excessX d n₀ s₀ μ Ωz χ Γ
      let B := C_21 * (μ ^ (d.toReal / 2) * (Ωz.card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X) ^ (1 / 2 : ℝ) +
        C_21 * (μ⁻¹ * X)
      c₁ * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ωz χ + c₁ * turnW d n₀ s₀ Ωz χ Γ ≤ X ∧
      hsDistSq d n₀ s₀ μ Ωz χ Γ ≤ B ∧
      0 ≤ X)
    (hL22 : ∀ (ω : Site d.toNat L → Label (Site d.toNat L)) (α : Fin nW),
      let Ωz := winOmega Ω (c α) (m α)
      let χ := fun u => cbarD l v ω (torChD (c α) u)
      let Γ := normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω
      (∀ y : Fin d.toNat → ℤ,
        ∑' x : Fin d.toNat → ℤ, ∑ a : Fin 3, (magField Ωz χ (x + y) a - magField Ωz χ x a) ^ 2 ≤
          4 * (1 + μ * ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2) * boundaryB d μ Ωz χ) ∧
      (∀ B : Finset (Fin d.toNat → ℤ), B ⊆ Ωz → VanishesOn B Γ →
        fermiRho d n₀ s₀ μ * (B.card : ℝ) ≤
          hsDistSq d n₀ s₀ μ Ωz χ Γ +
            C_22 * fermiRho d n₀ s₀ μ * ((Ωz.card : ℝ) * boundaryB d μ Ωz χ) ^ (1 / 2 : ℝ)))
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
    let B_lin := C_21 * (t * (2 * μ ^ (d.toReal / 2) * (Ω.card : ℝ) * nsq φ) +
      (1 / (4 * t) + 1) * (μ⁻¹ * X_tot))
    let W0 := windowBox d L R ℓ 0
    let Win := windowBox d L R (ℓ - 4 * ζ) 0
    let rW : ℕ := ⌈ℓ * R / 2⌉₊
    ((Win.card : ℝ) / 2) ^ 2 * ((Ω.card : ℝ) - ζ * (torusSites d L : ℝ)) * nsq φ -
      2 * (W0.card : ℝ) * ((W0.card : ℝ) - (Win.card : ℝ)) * (torusSites d L : ℝ) * nsq φ -
      2 * ((2 * l : ℕ) : ℝ) ^ d.toNat * (W0.card : ℝ) * (torusSites d L : ℝ) * nsq φ -
      (W0.card : ℝ) * (
        (1 / 2 : ℝ) * (W0.card : ℝ) * (h : ℝ) * nsq φ +
        (W0.card : ℝ) * ((fermiRho d n₀ s₀ μ)⁻¹ * B_lin +
          C_22 * (t * (2 * (Ω.card : ℝ) * nsq φ) + (1 / (4 * t)) * (X_tot / (c₁ * μ ^ (1 + d.toReal / 2))))) +
        5 * (4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2)) *
          (X_tot / (c₁ * μ ^ (1 + d.toReal / 2)))) ≤
    ∑ x ∈ Ω, tjBoxSpinSq (windowBox d L R ℓ x) φ := by
  intro μall X_tot B_lin W0 Win rW
  have hsg := orbSign_isSignRule d L
  have hmL : ∀ β j, m β j ≤ L := fun β j => by have := hm β j; omega
  have hz_le1 : ∀ β y, |z β y| ≤ 1 := fun β y => by
    have h1 : z β y ^ 2 ≤ 1 := by
      rw [← hsq y]; exact Finset.single_le_sum (fun γ _ => sq_nonneg (z γ y)) (Finset.mem_univ β)
    rw [← sq_abs] at h1; nlinarith [abs_nonneg (z β y)]
  have hS_nn : ∀ ω, 0 ≤ labelWeight l v (holeVec φ) ω := fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnsq_nn : 0 ≤ nsq φ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let inBox (α : Fin nW) (x : Site d.toNat L) : Prop := ∃ u ∈ boxPts (m α), x = torPt (c α) u
  let good : Finset (Site d.toNat L) := Finset.univ.filter fun x => (Finset.univ.filter fun α => inBox α x).card = 1
  have hcov := good_sites_cover_props d L hζ (one_div_pos.mpr hR) c m z hsupp hsq hdiff hQcov
  have hgood_card : (Ω.card : ℝ) - ζ * (torusSites d L : ℝ) ≤ ((Ω ∩ good).card : ℝ) := by
    have hsub : Ω \ good ⊆ goodᶜ := fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
    have hdisj : Disjoint (Ω \ good) (Ω ∩ good) := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hnat : (Ω \ good).card + (Ω ∩ good).card = Ω.card := by
      rw [← Finset.card_union_of_disjoint hdisj, Finset.sdiff_union_inter]
    have hcast : ((Ω \ good).card : ℝ) + ((Ω ∩ good).card : ℝ) = (Ω.card : ℝ) := by exact_mod_cast hnat
    have hle : ((Ω \ good).card : ℝ) ≤ ζ * (torusSites d L : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hcov.1
    linarith
  have hcard_le_N : ((Ω ∩ good).card : ℝ) ≤ (torusSites d L : ℝ) := by
    have h1 : (Ω ∩ good).card ≤ Fintype.card (Site d.toNat L) := Finset.card_le_univ _
    have h2 : Fintype.card (Site d.toNat L) = torusSites d L := by
      unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact_mod_cast (h2 ▸ h1)
  -- Drop `Ω \ good` using nonnegativity of `tjBoxSpinSq`
  have hdrop_bad : ∑ x ∈ Ω ∩ good, tjBoxSpinSq (windowBox d L R ℓ x) φ ≤ ∑ x ∈ Ω, tjBoxSpinSq (windowBox d L R ℓ x) φ :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun x _ _ => (tjBoxSpinSq_bounds _ φ).1
  -- For each `x`, define `I_W x` and `W' x`, and prove `windowBox (ℓ - 4 ζ) x ⊆ W' x ⊆ W_x`
  let I_W (x : Site d.toNat L) : Finset (Site d.toNat L) :=
    Finset.univ.filter fun i : Site d.toNat L => (fullCell l v i).Nonempty ∧ fullCell l v i ⊆ windowBox d L R ℓ x
  let W' (x : Site d.toNat L) : Finset (Site d.toNat L) :=
    Finset.univ.filter fun y : Site d.toNat L => cellIdx l v y ∈ I_W x
  have hW'_sub : ∀ x, W' x ⊆ windowBox d L R ℓ x := fun x y hy => by
    have hi : fullCell l v (cellIdx l v y) ⊆ windowBox d L R ℓ x :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2.2
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  have hWin_sub : ∀ x, windowBox d L R (ℓ - 4 * ζ) x ⊆ W' x := fun x y hy => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, fun y' hy' => ?_⟩⟩
    have hsame : cellIdx l v y = cellIdx l v y' := (Finset.mem_filter.mp hy').2.symm
    obtain ⟨u, hu_bd, hy'eq⟩ := HubbardDoping.Body.near_of_same_cell l hl1 hlL v y y' hsame
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    have hyj := (Finset.mem_filter.mp hy).2 j
    have h2l : (2 * l : ℝ) ≤ 2 * ζ * R := by
      have h1 := mul_le_mul_of_nonneg_right hlζ hR.le
      rw [mul_one_div, div_mul_cancel₀ _ hR.ne'] at h1; linarith
    have huj : |(u j : ℝ)| ≤ 2 * ζ * R := by
      have h1 : |(u j : ℝ)| ≤ (2 * l : ℝ) := by exact_mod_cast hu_bd j
      linarith
    have hsum_abs : |(torusCoord (y j - x j) : ℝ) + (u j : ℝ)| ≤ ℓ * R / 2 := by
      have htri := abs_add_le (torusCoord (y j - x j) : ℝ) (u j : ℝ)
      linarith
    have hcast_eq : ((torusCoord (y j - x j) + u j : ℤ) : ZMod L) = y' j - x j := by
      rw [hy'eq]; simp only [Pi.add_apply, Int.cast_add, torusCoord_cast]; ring
    have habs_lt : 2 * |torusCoord (y j - x j) + u j| < (L : ℤ) := by
      have hR_lt : 2 * |(torusCoord (y j - x j) : ℝ) + (u j : ℝ)| < (L : ℝ) := by linarith
      exact_mod_cast (by simpa only [Int.cast_add] using hR_lt : (2 : ℝ) * |((torusCoord (y j - x j) + u j : ℤ) : ℝ)| < (L : ℝ))
    have htc : torusCoord (y' j - x j) = torusCoord (y j - x j) + u j := by
      rw [← hcast_eq]; exact torusCoord_of_abs_lt_half habs_lt
    rw [htc, Int.cast_add]; exact hsum_abs
  have hWx_card : ∀ x, (windowBox d L R ℓ x).card = W0.card := fun x => windowBox_card_eq_zero d L R ℓ x
  have hWin_card : ∀ x, (windowBox d L R (ℓ - 4 * ζ) x).card = Win.card := fun x => windowBox_card_eq_zero d L R (ℓ - 4 * ζ) x
  have hW'_diff : ∀ x, ((windowBox d L R ℓ x \ W' x).card : ℝ) ≤ (W0.card : ℝ) - (Win.card : ℝ) := fun x => by
    have hle : Win.card ≤ (W' x).card := by rw [← hWin_card x]; exact Finset.card_le_card (hWin_sub x)
    have hle2 : (W' x).card ≤ W0.card := by rw [← hWx_card x]; exact Finset.card_le_card (hW'_sub x)
    rw [Finset.card_sdiff_of_subset (hW'_sub x), hWx_card x, Nat.cast_sub hle2]
    have : (Win.card : ℝ) ≤ ((W' x).card : ℝ) := by exact_mod_cast hle
    linarith
  have hW'_ge : ∀ x, (Win.card : ℝ) ≤ ((W' x).card : ℝ) := fun x => by
    rw [← hWin_card x]; exact_mod_cast Finset.card_le_card (hWin_sub x)
  have hW'_le : ∀ x, ((W' x).card : ℝ) ≤ (W0.card : ℝ) := fun x => by
    rw [← hWx_card x]; exact_mod_cast Finset.card_le_card (hW'_sub x)
  -- Compare `tjBoxSpinSq W_x φ` with `tjBoxSpinSq (W' x) φ` via `tjBoxSpinSq_sub_subset_le`
  have hsub_step : ∑ x ∈ Ω ∩ good, tjBoxSpinSq (W' x) φ -
        2 * (W0.card : ℝ) * ((W0.card : ℝ) - (Win.card : ℝ)) * (torusSites d L : ℝ) * nsq φ ≤
      ∑ x ∈ Ω ∩ good, tjBoxSpinSq (windowBox d L R ℓ x) φ := by
    have h1 : ∀ x ∈ Ω ∩ good, tjBoxSpinSq (W' x) φ - 2 * (W0.card : ℝ) * ((W0.card : ℝ) - (Win.card : ℝ)) * nsq φ ≤
        tjBoxSpinSq (windowBox d L R ℓ x) φ := fun x _ => by
      have hbd := tjBoxSpinSq_sub_subset_le (hW'_sub x) φ
      rw [hWx_card x] at hbd
      have h2 := (abs_le.mp hbd).1
      have h3 : 2 * (W0.card : ℝ) * ((windowBox d L R ℓ x \ W' x).card : ℝ) * nsq φ ≤
          2 * (W0.card : ℝ) * ((W0.card : ℝ) - (Win.card : ℝ)) * nsq φ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hW'_diff x) (by positivity)) hnsq_nn
      linarith
    have hsum := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have hdiff_nn : 0 ≤ (W0.card : ℝ) - (Win.card : ℝ) := by
      have := hW'_ge 0; have := hW'_le 0; linarith
    have hleN := mul_le_mul_of_nonneg_right hcard_le_N
      (show 0 ≤ 2 * (W0.card : ℝ) * ((W0.card : ℝ) - (Win.card : ℝ)) * nsq φ by positivity)
    linarith
  -- Apply `Spins.cell_sum_spinSq_lower` to every `x ∈ Ω ∩ good` and every `X`
  have hcell_lo : ∀ x ∈ Ω ∩ good,
      (∫ ω, ∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
        (∑ a : Fin 3, (∑ i ∈ I_W x, ((((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
          nvec (dirVec (ω i).1) a) ^ 2) ∂μall) -
      2 * ((2 * l : ℕ) : ℝ) ^ d.toNat * (W0.card : ℝ) * nsq φ ≤
      tjBoxSpinSq (W' x) φ := fun x _ => by
    -- Integrability of each `X` summand
    have hint_X_term : ∀ X : Finset (Site d.toNat L), Integrable (fun ω =>
        ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
          (∑ a : Fin 3, (∑ i ∈ I_W x, ((((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
            nvec (dirVec (ω i).1) a) ^ 2)) μall := fun X => by
      have hmeas_n : ∀ (i : Site d.toNat L) (a : Fin 3),
          Measurable (fun ω : Site d.toNat L → Label (Site d.toNat L) => nvec (dirVec (ω i).1) a) := fun i a => by
        -- `nvec (dirVec (ω i).1) a = blochVec (fun k => conj (cbarD l v ω y k)) a` for any `y` in cell `i`, or directly via `measurable_dirVec`!
        -- Actually use `nvec (dirVec (ω i).1) a = (star (dirVec (ω i).1) ⬝ᵥ sigma a *ᵥ dirVec (ω i).1).re`!
        have hm_d : ∀ k : Fin 2, Measurable (fun ω : Site d.toNat L → Label (Site d.toNat L) => dirVec (ω i).1 k) := fun k =>
          ((measurable_pi_apply k).comp (HubbardDoping.Spin.measurable_dirVec.comp measurable_fst)).comp
            (measurable_pi_apply i)
        unfold nvec; refine Complex.continuous_re.measurable.comp ?_
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        exact Finset.measurable_sum _ fun k _ => (Complex.continuous_conj.measurable.comp (hm_d k)).mul
          (Finset.measurable_sum _ fun k' _ => measurable_const.mul (hm_d k'))
      have hmeas_card : ∀ i : Site d.toNat L,
          Measurable (fun ω : Site d.toNat L → Label (Site d.toNat L) =>
            ((((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1)) := fun i => by
        have h1 : Measurable (fun p : Label (Site d.toNat L) =>
            ((((cellSites (cellIdx l v) X i).card - 2 * p.2.card : ℕ) : ℝ) / 2 + 1)) :=
          measurable_of_countable (f := fun B : Finset (Site d.toNat L) =>
            ((((cellSites (cellIdx l v) X i).card - 2 * B.card : ℕ) : ℝ) / 2 + 1)) |>.comp measurable_snd
        exact h1.comp (measurable_pi_apply i)
      have hmeas_g : Measurable (fun ω : Site d.toNat L → Label (Site d.toNat L) =>
          ∑ a : Fin 3, (∑ i ∈ I_W x, ((((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
            nvec (dirVec (ω i).1) a) ^ 2) :=
        Finset.measurable_sum _ fun a _ => (Finset.measurable_sum _ fun i _ =>
          (hmeas_card i).mul (hmeas_n i a)).pow_const 2
      have hbd_g : ∀ ω : Site d.toNat L → Label (Site d.toNat L),
          ‖∑ a : Fin 3, (∑ i ∈ I_W x, ((((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
            nvec (dirVec (ω i).1) a) ^ 2‖ ≤ 3 * ((Fintype.card (Site d.toNat L) : ℝ) * ((Fintype.card (Site d.toNat L) : ℝ) / 2 + 1)) ^ 2 := fun ω => by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have hn1 : ∀ i a, |nvec (dirVec (ω i).1) a| ≤ 1 := fun i a => by
          have hsq1 : (nvec (dirVec (ω i).1) a) ^ 2 ≤ 1 := by
            have h1 := blochVec_norm_sq_eq_one (show ∑ k : Fin 2, ‖dirVec (ω i).1 k‖ ^ 2 = 1 by
              have := HubbardDoping.Spin.dirVec_unit (ω i).1
              have h2 : ∑ k : Fin 2, ‖dirVec (ω i).1 k‖ ^ 2 = (ip (dirVec (ω i).1) (dirVec (ω i).1)).re := by
                simp only [ip, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
                  ← Complex.ofReal_pow, Complex.ofReal_re]
              rw [h2, this, Complex.one_re])
            calc (nvec (dirVec (ω i).1) a) ^ 2 ≤ ∑ b : Fin 3, (blochVec (dirVec (ω i).1) b) ^ 2 :=
                  Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
              _ = 1 := h1
          rw [← sq_abs] at hsq1; nlinarith [abs_nonneg (nvec (dirVec (ω i).1) a)]
        calc ∑ a : Fin 3, (∑ i ∈ I_W x, _) ^ 2
            ≤ ∑ _a : Fin 3, ((Fintype.card (Site d.toNat L) : ℝ) * ((Fintype.card (Site d.toNat L) : ℝ) / 2 + 1)) ^ 2 := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
              calc |∑ i ∈ I_W x, _| ≤ ∑ i ∈ I_W x, |((((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) * nvec (dirVec (ω i).1) a| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _i ∈ I_W x, ((Fintype.card (Site d.toNat L) : ℝ) / 2 + 1) := by
                    refine Finset.sum_le_sum fun i _ => ?_
                    rw [abs_mul, abs_of_nonneg (by positivity)]
                    refine (mul_le_of_le_one_right (by positivity) (hn1 i a)).trans ?_
                    have hle : (cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card ≤ Fintype.card (Site d.toNat L) :=
                      (Nat.sub_le _ _).trans (Finset.card_le_univ _)
                    have hleR : (((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) ≤ (Fintype.card (Site d.toNat L) : ℝ) := by
                      exact_mod_cast hle
                    linarith
                _ ≤ (Fintype.card (Site d.toNat L) : ℝ) * ((Fintype.card (Site d.toNat L) : ℝ) / 2 + 1) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ (I_W x)) (by positivity)
          _ = _ := by simp
      refine ((integrable_ampl_sq l v φ X).1.norm.const_mul (3 * ((Fintype.card (Site d.toNat L) : ℝ) *
          ((Fintype.card (Site d.toNat L) : ℝ) / 2 + 1)) ^ 2)).mono'
        ((integrable_ampl_sq l v φ X).1.aestronglyMeasurable.mul hmeas_g.aestronglyMeasurable)
        (Eventually.of_forall fun ω => by rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hbd_g ω) (norm_nonneg _))
    rw [integral_finset_sum _ fun X _ => hint_X_term X]
    unfold tjBoxSpinSq
    rw [← sum_sqn_holeVec φ, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun X _ => ?_
    have hlow := Spins.cell_sum_spinSq_lower (cellIdx l v) X (I_W x) (holeVec φ X) (dummy_holeVec' φ X)
    dsimp only at hlow
    have hamp_eq : ∀ ω, ‖∑ σ : Cfg (Site d.toNat L), (∏ k : Site d.toNat L, conj (cellVec (Finset.univ.filter fun y => cellIdx l v y = k ∧ y ∉ X) (ω k) σ)) * holeVec φ X σ‖ ^ 2 =
        ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 := fun ω => by
      unfold ampl HubbardDoping.Body.cellSites; congr 2; refine Finset.sum_congr rfl fun σ _ => by rw [map_prod]
    simp_rw [hamp_eq] at hlow
    have hS'_eq : ∀ a : Fin 3, (∑ i ∈ I_W x, spinA (Finset.univ.filter fun y => cellIdx l v y = i ∧ y ∉ X) a) = spinA (W' x \ X) a := fun a => by
      unfold spinA
      have hdisj : Set.PairwiseDisjoint (I_W x : Set (Site d.toNat L)) (fun i => Finset.univ.filter fun y => cellIdx l v y = i ∧ y ∉ X) := fun i _ j _ hij =>
        Finset.disjoint_left.mpr fun y h1 h2 => hij ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      rw [← Finset.sum_biUnion hdisj]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp only [Finset.mem_biUnion, Finset.mem_sdiff, W', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl, hyX⟩; exact ⟨hi, hyX⟩
      · rintro ⟨hyI, hyX⟩; exact ⟨cellIdx l v y, hyI, rfl, hyX⟩
    simp_rw [hS'_eq] at hlow
    -- Bound the diagonal sum `∑ i ∈ I_W x, (|D_X i|/2 + 1)^2 ≤ 2 * (2 l)^d * |W0|`
    have hdiag_le : ∑ i ∈ I_W x, (((cellSites (cellIdx l v) X i).card : ℝ) / 2 + 1) ^ 2 ≤
        2 * ((2 * l : ℕ) : ℝ) ^ d.toNat * (W0.card : ℝ) := by
      have hterm : ∀ i ∈ I_W x, (((cellSites (cellIdx l v) X i).card : ℝ) / 2 + 1) ^ 2 ≤
          2 * ((2 * l : ℕ) : ℝ) ^ d.toNat * ((fullCell l v i).card : ℝ) := fun i hi => by
        obtain ⟨y₀, hy₀⟩ := (Finset.mem_filter.mp hi).2.1
        have hi_eq : i = cellIdx l v y₀ := (Finset.mem_filter.mp hy₀).2.symm
        have hcard_bd := HubbardDoping.Body.card_fullCell l hl1 hlL v y₀
        rw [← hi_eq] at hcard_bd
        have hle_full : (cellSites (cellIdx l v) X i).card ≤ (fullCell l v i).card :=
          Finset.card_le_card fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩
        have h1 : (1 : ℝ) ≤ ((fullCell l v i).card : ℝ) := by
          have : 1 ≤ (fullCell l v i).card := Finset.card_pos.mpr ⟨y₀, hy₀⟩
          exact_mod_cast this
        have h2 : ((fullCell l v i).card : ℝ) ≤ ((2 * l : ℕ) : ℝ) ^ d.toNat := by exact_mod_cast hcard_bd.2
        have h3 : ((cellSites (cellIdx l v) X i).card : ℝ) ≤ ((fullCell l v i).card : ℝ) := by exact_mod_cast hle_full
        have h4 : (4 : ℝ) ≤ ((2 * l : ℕ) : ℝ) ^ d.toNat := by
          have h4n : 4 ≤ (2 * l) ^ d.toNat := by
            have h2l : 2 ≤ 2 * l := by omega
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ (2 * l) ^ 2 := Nat.pow_le_pow_left h2l 2
              _ ≤ (2 * l) ^ d.toNat := Nat.pow_le_pow_right (by omega) (by cases d <;> decide)
          exact_mod_cast h4n
        have hcsq : (((cellSites (cellIdx l v) X i).card : ℝ) / 2 + 1) ^ 2 ≤ (((fullCell l v i).card : ℝ) / 2 + 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        nlinarith [h1, h2, h4, hcsq]
      calc ∑ i ∈ I_W x, (((cellSites (cellIdx l v) X i).card : ℝ) / 2 + 1) ^ 2
          ≤ ∑ i ∈ I_W x, 2 * ((2 * l : ℕ) : ℝ) ^ d.toNat * ((fullCell l v i).card : ℝ) := Finset.sum_le_sum hterm
        _ = 2 * ((2 * l : ℕ) : ℝ) ^ d.toNat * ∑ i ∈ I_W x, ((fullCell l v i).card : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ((2 * l : ℕ) : ℝ) ^ d.toNat * (W0.card : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hdisj : Set.PairwiseDisjoint (I_W x : Set (Site d.toNat L)) (fun i => fullCell l v i) := fun i _ j _ hij =>
              Finset.disjoint_left.mpr fun y h1 h2 => hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            have hbiU : (I_W x).biUnion (fun i => fullCell l v i) = W' x := by
              ext y; simp only [Finset.mem_biUnion, fullCell, W', Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨i, hi, hyi⟩ => hyi ▸ hi, fun hy => ⟨cellIdx l v y, hy, rfl⟩⟩
            have hsum_card : ∑ i ∈ I_W x, (fullCell l v i).card = (W' x).card := by
              rw [← Finset.card_biUnion hdisj, hbiU]
            have hcast : ∑ i ∈ I_W x, ((fullCell l v i).card : ℝ) = ((W' x).card : ℝ) := by exact_mod_cast hsum_card
            rw [hcast]; exact hW'_le x
    have hsqn_nn : 0 ≤ sqn (holeVec φ X) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    change (∫ ω, ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
        (∑ a : Fin 3, (∑ i ∈ I_W x, ((((HubbardDoping.Body.cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
          nvec (dirVec (ω i).1) a) ^ 2) ∂μall) -
      (∑ i ∈ I_W x, (((HubbardDoping.Body.cellSites (cellIdx l v) X i).card : ℝ) / 2 + 1) ^ 2) * sqn (holeVec φ X) ≤
      ∑ a : Fin 3, quad (spinA (W' x \ X) a * spinA (W' x \ X) a) (holeVec φ X) at hlow
    linarith [hlow, mul_le_mul_of_nonneg_right hdiag_le hsqn_nn]
  -- Now lower-bound `∑ x ∈ Ω ∩ good, ∫ ω, ∑ X, ‖ampl X ω (f X)‖^2 * (∑ a, (...)^2)`!
  -- Define integrability of the combined integrand (same bound as in `hcell_lo`)
  have hcell_int_sum : ∀ x : Site d.toNat L, Integrable (fun ω =>
      ∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
        (∑ a : Fin 3, (∑ i ∈ I_W x, ((((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
          nvec (dirVec (ω i).1) a) ^ 2)) μall := fun x => by
    refine integrable_finset_sum _ fun X _ => ?_
    have hmeas_n : ∀ (i : Site d.toNat L) (a : Fin 3),
        Measurable (fun ω : Site d.toNat L → Label (Site d.toNat L) => nvec (dirVec (ω i).1) a) := fun i a => by
      have hm_d : ∀ k : Fin 2, Measurable (fun ω : Site d.toNat L → Label (Site d.toNat L) => dirVec (ω i).1 k) := fun k =>
        ((measurable_pi_apply k).comp (HubbardDoping.Spin.measurable_dirVec.comp measurable_fst)).comp
          (measurable_pi_apply i)
      unfold nvec; refine Complex.continuous_re.measurable.comp ?_
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      exact Finset.measurable_sum _ fun k _ => (Complex.continuous_conj.measurable.comp (hm_d k)).mul
        (Finset.measurable_sum _ fun k' _ => measurable_const.mul (hm_d k'))
    have hmeas_card : ∀ i : Site d.toNat L,
        Measurable (fun ω : Site d.toNat L → Label (Site d.toNat L) =>
          ((((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1)) := fun i =>
      ((measurable_of_countable (f := fun B : Finset (Site d.toNat L) =>
        ((((cellSites (cellIdx l v) X i).card - 2 * B.card : ℕ) : ℝ) / 2 + 1))).comp measurable_snd).comp
        (measurable_pi_apply i)
    have hmeas_g : Measurable (fun ω : Site d.toNat L → Label (Site d.toNat L) =>
        ∑ a : Fin 3, (∑ i ∈ I_W x, ((((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
          nvec (dirVec (ω i).1) a) ^ 2) :=
      Finset.measurable_sum _ fun a _ => (Finset.measurable_sum _ fun i _ =>
        (hmeas_card i).mul (hmeas_n i a)).pow_const 2
    have hbd_g : ∀ ω : Site d.toNat L → Label (Site d.toNat L),
        ‖∑ a : Fin 3, (∑ i ∈ I_W x, ((((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
          nvec (dirVec (ω i).1) a) ^ 2‖ ≤ 3 * ((Fintype.card (Site d.toNat L) : ℝ) * ((Fintype.card (Site d.toNat L) : ℝ) / 2 + 1)) ^ 2 := fun ω => by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hn1 : ∀ i a, |nvec (dirVec (ω i).1) a| ≤ 1 := fun i a => by
        have hsq1 : (nvec (dirVec (ω i).1) a) ^ 2 ≤ 1 := by
          have h1 := blochVec_norm_sq_eq_one (show ∑ k : Fin 2, ‖dirVec (ω i).1 k‖ ^ 2 = 1 by
            have := HubbardDoping.Spin.dirVec_unit (ω i).1
            have h2 : ∑ k : Fin 2, ‖dirVec (ω i).1 k‖ ^ 2 = (ip (dirVec (ω i).1) (dirVec (ω i).1)).re := by
              simp only [ip, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
                ← Complex.ofReal_pow, Complex.ofReal_re]
            rw [h2, this, Complex.one_re])
          calc (nvec (dirVec (ω i).1) a) ^ 2 ≤ ∑ b : Fin 3, (blochVec (dirVec (ω i).1) b) ^ 2 :=
                Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
            _ = 1 := h1
        rw [← sq_abs] at hsq1; nlinarith [abs_nonneg (nvec (dirVec (ω i).1) a)]
      calc ∑ a : Fin 3, (∑ i ∈ I_W x, _) ^ 2
          ≤ ∑ _a : Fin 3, ((Fintype.card (Site d.toNat L) : ℝ) * ((Fintype.card (Site d.toNat L) : ℝ) / 2 + 1)) ^ 2 := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            calc |∑ i ∈ I_W x, _| ≤ ∑ i ∈ I_W x, |((((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) * nvec (dirVec (ω i).1) a| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _i ∈ I_W x, ((Fintype.card (Site d.toNat L) : ℝ) / 2 + 1) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  rw [abs_mul, abs_of_nonneg (by positivity)]
                  refine (mul_le_of_le_one_right (by positivity) (hn1 i a)).trans ?_
                  have hle : (((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) ≤ (Fintype.card (Site d.toNat L) : ℝ) := by
                    exact_mod_cast (Nat.sub_le _ _).trans (Finset.card_le_univ _)
                  linarith
              _ ≤ (Fintype.card (Site d.toNat L) : ℝ) * ((Fintype.card (Site d.toNat L) : ℝ) / 2 + 1) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ (I_W x)) (by positivity)
        _ = _ := by simp
    exact ((integrable_ampl_sq l v φ X).1.norm.const_mul (3 * ((Fintype.card (Site d.toNat L) : ℝ) *
        ((Fintype.card (Site d.toNat L) : ℝ) / 2 + 1)) ^ 2)).mono'
      ((integrable_ampl_sq l v φ X).1.aestronglyMeasurable.mul hmeas_g.aestronglyMeasurable)
      (Eventually.of_forall fun ω => by rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hbd_g ω) (norm_nonneg _))
  -- Build the linear integrable lower-bound function of `ω`
  let B_pt (ω : Site d.toNat L → Label (Site d.toNat L)) : ℝ :=
    C_21 * t * (2 * μ ^ (d.toReal / 2) * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω +
    C_21 * (1 / (4 * t) + 1) * μ⁻¹ * (labelWeight l v (holeVec φ) ω *
      ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
        (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))
  let X_pt (ω : Site d.toNat L → Label (Site d.toNat L)) : ℝ :=
    labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
      (fun u => cbarD l v ω (torChD (c α) u))
      (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)
  let Hall_pt (ω : Site d.toNat L → Label (Site d.toNat L)) : ℝ :=
    ∑ s : Site d.toNat L, ∑ X : Finset (Site d.toNat L), if s ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0
  let LB_pt (ω : Site d.toNat L → Label (Site d.toNat L)) : ℝ :=
    ((Win.card : ℝ) / 2) ^ 2 * ((Ω ∩ good).card : ℝ) * labelWeight l v (holeVec φ) ω -
    (W0.card : ℝ) * (
      (1 / 2 : ℝ) * (W0.card : ℝ) * Hall_pt ω +
      (W0.card : ℝ) * ((fermiRho d n₀ s₀ μ)⁻¹ * B_pt ω +
        C_22 * (t * (2 * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω +
          (1 / (4 * t)) * (X_pt ω / (c₁ * μ ^ (1 + d.toReal / 2))))) +
      5 * (4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2)) *
        (X_pt ω / (c₁ * μ ^ (1 + d.toReal / 2))))
  have hint_S := integrable_labelWeight_tj l v φ
  have hint_Hall := integrable_vacProb_sum l v φ Finset.univ
  have hint_B : Integrable B_pt μall ∧ ∫ ω, B_pt ω ∂μall = B_lin := by
    refine ⟨(hint_S.1.const_mul _).add (hint_X.const_mul _), ?_⟩
    dsimp only [B_pt, B_lin, X_tot]
    rw [integral_add (hint_S.1.const_mul _) (hint_X.const_mul _), integral_const_mul, integral_const_mul, hint_S.2]; ring
  have hint_LB : Integrable LB_pt μall ∧ ∫ ω, LB_pt ω ∂μall =
      ((Win.card : ℝ) / 2) ^ 2 * ((Ω ∩ good).card : ℝ) * nsq φ -
      (W0.card : ℝ) * (
        (1 / 2 : ℝ) * (W0.card : ℝ) * (h : ℝ) * nsq φ +
        (W0.card : ℝ) * ((fermiRho d n₀ s₀ μ)⁻¹ * B_lin +
          C_22 * (t * (2 * (Ω.card : ℝ) * nsq φ) + (1 / (4 * t)) * (X_tot / (c₁ * μ ^ (1 + d.toReal / 2))))) +
        5 * (4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2)) *
          (X_tot / (c₁ * μ ^ (1 + d.toReal / 2)))) := by
    have int_add : ∀ {f g : (Site d.toNat L → Label (Site d.toNat L)) → ℝ},
        Integrable f μall → Integrable g μall →
        (∫ ω, (f ω + g ω) ∂μall) = (∫ ω, f ω ∂μall) + (∫ ω, g ω ∂μall) := fun hf hg => integral_add hf hg
    have ha1 : Integrable (fun ω => (1 / 2 : ℝ) * (W0.card : ℝ) * Hall_pt ω) μall := hint_Hall.1.const_mul _
    have ha2 : Integrable (fun ω => (fermiRho d n₀ s₀ μ)⁻¹ * B_pt ω) μall := hint_B.1.const_mul _
    have ha3a : Integrable (fun ω => t * (2 * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω) μall := hint_S.1.const_mul _
    have ha3b : Integrable (fun ω => (1 / (4 * t)) * (X_pt ω / (c₁ * μ ^ (1 + d.toReal / 2)))) μall := (hint_X.div_const _).const_mul _
    have ha3 : Integrable (fun ω => C_22 * (t * (2 * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω +
        (1 / (4 * t)) * (X_pt ω / (c₁ * μ ^ (1 + d.toReal / 2))))) μall := (ha3a.add ha3b).const_mul _
    have ha23 : Integrable (fun ω => (W0.card : ℝ) * ((fermiRho d n₀ s₀ μ)⁻¹ * B_pt ω +
        C_22 * (t * (2 * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω +
          (1 / (4 * t)) * (X_pt ω / (c₁ * μ ^ (1 + d.toReal / 2)))))) μall := (ha2.add ha3).const_mul _
    have ha123 : Integrable (fun ω => (1 / 2 : ℝ) * (W0.card : ℝ) * Hall_pt ω +
        (W0.card : ℝ) * ((fermiRho d n₀ s₀ μ)⁻¹ * B_pt ω +
          C_22 * (t * (2 * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω +
            (1 / (4 * t)) * (X_pt ω / (c₁ * μ ^ (1 + d.toReal / 2)))))) μall := ha1.add ha23
    have ha4 : Integrable (fun ω => 5 * (4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2)) *
        (X_pt ω / (c₁ * μ ^ (1 + d.toReal / 2)))) μall := (hint_X.div_const _).const_mul _
    have h1 : Integrable (fun ω => (1 / 2 : ℝ) * (W0.card : ℝ) * Hall_pt ω +
        (W0.card : ℝ) * ((fermiRho d n₀ s₀ μ)⁻¹ * B_pt ω +
          C_22 * (t * (2 * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω +
            (1 / (4 * t)) * (X_pt ω / (c₁ * μ ^ (1 + d.toReal / 2))))) +
        5 * (4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2)) *
          (X_pt ω / (c₁ * μ ^ (1 + d.toReal / 2)))) μall := ha123.add ha4
    refine ⟨(hint_S.1.const_mul _).sub (h1.const_mul _), ?_⟩
    dsimp only [LB_pt, X_tot]
    rw [integral_sub (hint_S.1.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul,
      int_add ha123 ha4, int_add ha1 ha23, integral_const_mul, integral_const_mul,
      int_add ha2 ha3, integral_const_mul, integral_const_mul, int_add ha3a ha3b,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_div,
      hint_S.2, hint_Hall.2, hint_B.2, sum_vacProb_eq_h_mul_nsq φ hφ]
    ring
  -- Pointwise lower bound in `ω`: `LB_pt ω ≤ ∑ x ∈ Ω ∩ good, ∑ X, ‖ampl X ω (f X)‖^2 * (∑ a, (...)^2)`
  have hpt_LB : ∀ ω, LB_pt ω ≤ ∑ x ∈ Ω ∩ good, ∑ X : Finset (Site d.toNat L),
      ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
        (∑ a : Fin 3, (∑ i ∈ I_W x, ((((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
          nvec (dirVec (ω i).1) a) ^ 2) := fun ω => by
    -- Pick `(αOf x, u₀Of x)` for each `x ∈ Ω ∩ good`
    have hα_ex : ∀ x ∈ Ω ∩ good, ∃ (α : Fin nW) (u₀ : ↥(winOmega Ω (c α) (m α))),
        z α x ^ 2 = 1 ∧ torChD (c α) u₀.1 = x := fun x hx => by
      obtain ⟨α, hα1, _⟩ := hcov.2.1 x (Finset.mem_inter.mp hx).2
      have hne : z α x ≠ 0 := fun h0 => by simp [h0] at hα1
      obtain ⟨u₀N, hu₀N, hxu₀⟩ := hsupp α x hne
      let u₀Z : Fin d.toNat → ℤ := fun j => (u₀N j : ℤ)
      have hpt : torChD (c α) u₀Z = x := by rw [hxu₀]; funext j; simp [torChD, torPt, u₀Z]
      have hmem : u₀Z ∈ winOmega Ω (c α) (m α) := mem_winOmega.mpr
        ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr ⟨by dsimp only [u₀Z]; positivity, by dsimp only [u₀Z]; have := hu₀N j; omega⟩,
          hpt ▸ (Finset.mem_inter.mp hx).1⟩
      exact ⟨α, ⟨u₀Z, hmem⟩, hα1, hpt⟩
    choose αOf u₀Of hα1Of hu₀Of using hα_ex
    have hpair_inj : ∀ x₁ (h₁ : x₁ ∈ Ω ∩ good) x₂ (h₂ : x₂ ∈ Ω ∩ good),
        αOf x₁ h₁ = αOf x₂ h₂ → (u₀Of x₁ h₁).1 = (u₀Of x₂ h₂).1 → x₁ = x₂ := fun x₁ h₁ x₂ h₂ hαe hue =>
      calc x₁ = torChD (c (αOf x₁ h₁)) (u₀Of x₁ h₁).1 := (hu₀Of x₁ h₁).symm
        _ = torChD (c (αOf x₂ h₂)) (u₀Of x₂ h₂).1 := congrArg₂ (fun α u => torChD (c α) u) hαe hue
        _ = x₂ := hu₀Of x₂ h₂
    -- For each `x ∈ Ω ∩ good` and `y ∈ W_x`, `pos_x y := u₀ + torusCoord(y - x)` lies in `boxZD (m α)` and `pos_x y ∈ Ωz ↔ y ∈ Ω`
    have hpos_mem : ∀ x (hx : x ∈ Ω ∩ good) (y : Site d.toNat L), y ∈ windowBox d L R ℓ x →
        let α := αOf x hx
        let u₀ := u₀Of x hx
        let p : Fin d.toNat → ℤ := fun j => u₀.1 j + torusCoord (y j - x j)
        torChD (c α) p = y ∧ (p ∈ winOmega Ω (c α) (m α) ↔ y ∈ Ω) := fun x hx y hyW => by
      intro α u₀ p
      have hch : torChD (c α) p = y := funext fun j => by
        simp only [torChD, p, Int.cast_add, torusCoord_cast]
        have h0 : c α j + ((u₀.1 j : ℤ) : ZMod L) = x j := congrFun (hu₀Of x hx) j
        rw [← add_assoc, h0]; ring
      refine ⟨hch, ⟨fun h => hch ▸ (mem_winOmega.mp h).2, fun hyΩ => mem_winOmega.mpr ⟨?_, hch.symm ▸ hyΩ⟩⟩⟩
      -- Same box-containment argument as in `pointwise_good_window_hole_bound`
      have hvar : |z α y - z α x| ≤ d.toReal * (ℓ / 2) * Real.sqrt ζ := by
        have h1 := hcov.2.2 α x y (ℓ * R / 2) (by positivity) fun j => (Finset.mem_filter.mp hyW).2 j
        calc |z α y - z α x| ≤ d.toReal * (ℓ * R / 2) * (Real.sqrt ζ * (1 / R)) := h1
          _ = d.toReal * (ℓ / 2) * Real.sqrt ζ := by field_simp [hR.ne']
      have hne : z α y ≠ 0 := fun h0 => by
        rw [h0, zero_sub, abs_neg] at hvar
        have h2 : |z α x| = 1 := by nlinarith [sq_abs (z α x), abs_nonneg (z α x), hα1Of x hx]
        linarith
      obtain ⟨uN, huN, hyu⟩ := hsupp α y hne
      let uZ : Fin d.toNat → ℤ := fun j => (uN j : ℤ)
      have hu_eq : uZ = p := funext fun j => by
        have hdiff_mod : ((uZ j - u₀.1 j : ℤ) : ZMod L) = y j - x j := by
          have h1 : c α j + ((uZ j : ℤ) : ZMod L) = y j := by
            have := congrFun hyu j; simpa [torPt, uZ] using this.symm
          have h2 : c α j + ((u₀.1 j : ℤ) : ZMod L) = x j := congrFun (hu₀Of x hx) j
          rw [Int.cast_sub]; linear_combination h1 - h2
        have hbound : 2 * |uZ j - u₀.1 j| < (L : ℤ) := by
          have h1 := huN j
          have h2 : 0 ≤ u₀.1 j ∧ u₀.1 j < (m α j : ℤ) :=
            Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (mem_winOmega.mp u₀.2).1 j)
          have h3 := hm α j
          have habs : |uZ j - u₀.1 j| < (M : ℤ) := abs_lt.mpr ⟨by dsimp only [uZ]; omega, by dsimp only [uZ]; omega⟩
          omega
        have htc : torusCoord (y j - x j) = uZ j - u₀.1 j := by
          rw [← hdiff_mod]; exact torusCoord_of_abs_lt_half hbound
        dsimp only [p]; linarith
      rw [← hu_eq]
      exact Fintype.mem_piFinset.mpr fun j => Finset.mem_Ico.mpr ⟨by dsimp only [uZ]; positivity, by dsimp only [uZ]; have := huN j; omega⟩
    -- Pointwise lower bound for each `(x ∈ Ω ∩ good, X)` with `ampl (cellIdx l v) X ω (holeVec φ X) ≠ 0`
    have hpt_xX : ∀ (x : ↥(Ω ∩ good)) (X : Finset (Site d.toNat L)),
        ampl (cellIdx l v) X ω (holeVec φ X) ≠ 0 →
        let α := αOf x.1 x.2
        let u₀ := u₀Of x.1 x.2
        let Ωz := winOmega Ω (c α) (m α)
        let χ := fun u => cbarD l v ω (torChD (c α) u)
        ((Win.card : ℝ) / 2) ^ 2 - (W0.card : ℝ) * (
          (1 / 2 : ℝ) * (∑ y ∈ windowBox d L R ℓ x.1, if y ∈ X then (1 : ℝ) else 0) +
          (∑ y ∈ windowBox d L R ℓ x.1, if (fun j => u₀.1 j + torusCoord (y j - x.1 j)) ∈ Ωz ∧
            y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0) +
          5 * ∑ y ∈ windowBox d L R ℓ x.1, ∑ a : Fin 3,
            (magField Ωz χ (fun j => u₀.1 j + torusCoord (y j - x.1 j)) a - magField Ωz χ u₀.1 a) ^ 2) ≤
        ∑ a : Fin 3, (∑ i ∈ I_W x.1, ((((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
          nvec (dirVec (ω i).1) a) ^ 2 := fun x X hampl => by
      intro α u₀ Ωz χ
      have hsub_fl_all : ∀ i : Site d.toNat L, (ω i).2 ⊆ fullCell l v i := fun i => by
        by_contra hnot
        apply hampl
        unfold ampl
        refine Finset.sum_eq_zero fun σ _ => ?_
        have hbad : ¬ (ω i).2 ⊆ cellSites (cellIdx l v) X i := fun hsub =>
          hnot (hsub.trans fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩)
        have hvec : cellVec (cellSites (cellIdx l v) X i) (ω i) σ = 0 := by simp [cellVec, hbad]
        have hprod : (∏ j, cellVec (cellSites (cellIdx l v) X j) (ω j) σ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hvec
        simp [hprod]
      let n₀ : Fin 3 → ℝ := nvec (dirVec (ω (cellIdx l v x.1)).1)
      have hn0_unit : ∑ a : Fin 3, (n₀ a) ^ 2 = 1 :=
        blochVec_norm_sq_eq_one (show ∑ k : Fin 2, ‖dirVec (ω (cellIdx l v x.1)).1 k‖ ^ 2 = 1 by
          have := HubbardDoping.Spin.dirVec_unit (ω (cellIdx l v x.1)).1
          have h2 : ∑ k : Fin 2, ‖dirVec (ω (cellIdx l v x.1)).1 k‖ ^ 2 =
              (ip (dirVec (ω (cellIdx l v x.1)).1) (dirVec (ω (cellIdx l v x.1)).1)).re := by
            simp only [ip, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
              ← Complex.ofReal_pow, Complex.ofReal_re]
          rw [h2, this, Complex.one_re])
      let m_i (i : Site d.toNat L) : ℝ := ((((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1)
      let V (a : Fin 3) : ℝ := ∑ i ∈ I_W x.1, m_i i * nvec (dirVec (ω i).1) a
      have hcs : (∑ a : Fin 3, n₀ a * V a) ^ 2 ≤ ∑ a : Fin 3, (V a) ^ 2 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) n₀ V
        rwa [hn0_unit, one_mul] at h1
      -- `a^2 ≥ (|W' x|/2)^2 - |W' x| * (|W' x|/2 - a)`
      have hsq_lin : (((W' x.1).card : ℝ) / 2) ^ 2 - ((W' x.1).card : ℝ) * (((W' x.1).card : ℝ) / 2 - ∑ a : Fin 3, n₀ a * V a) ≤
          (∑ a : Fin 3, n₀ a * V a) ^ 2 := by
        nlinarith [sq_nonneg (((W' x.1).card : ℝ) / 2 - ∑ a : Fin 3, n₀ a * V a)]
      -- Rewrite `∑ a, n₀ a * V a = ∑ i ∈ I_W x.1, m_i i * (1 - (1/2) * |n_i - n₀|^2)`
      have hdot_eq : ∑ a : Fin 3, n₀ a * V a = ∑ i ∈ I_W x.1, m_i i *
          (1 - (1 / 2 : ℝ) * ∑ a : Fin 3, (nvec (dirVec (ω i).1) a - n₀ a) ^ 2) := by
        simp only [V, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hni_unit : ∑ a : Fin 3, (nvec (dirVec (ω i).1) a) ^ 2 = 1 :=
          blochVec_norm_sq_eq_one (show ∑ k : Fin 2, ‖dirVec (ω i).1 k‖ ^ 2 = 1 by
            have := HubbardDoping.Spin.dirVec_unit (ω i).1
            have h2 : ∑ k : Fin 2, ‖dirVec (ω i).1 k‖ ^ 2 = (ip (dirVec (ω i).1) (dirVec (ω i).1)).re := by
              simp only [ip, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
                ← Complex.ofReal_pow, Complex.ofReal_re]
            rw [h2, this, Complex.one_re])
        have hdist : ∑ a : Fin 3, (nvec (dirVec (ω i).1) a - n₀ a) ^ 2 =
            2 - 2 * ∑ a : Fin 3, n₀ a * nvec (dirVec (ω i).1) a := by
          have hexp : ∀ a : Fin 3, (nvec (dirVec (ω i).1) a - n₀ a) ^ 2 =
              (nvec (dirVec (ω i).1) a) ^ 2 + (n₀ a) ^ 2 - 2 * (n₀ a * nvec (dirVec (ω i).1) a) := fun a => by ring
          simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hni_unit, hn0_unit]; ring
        rw [← Finset.mul_sum, hdist]
        have hpull : ∑ a : Fin 3, n₀ a * (m_i i * nvec (dirVec (ω i).1) a) =
            m_i i * ∑ a : Fin 3, n₀ a * nvec (dirVec (ω i).1) a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        rw [hpull]; ring
      -- Bound `|W' x|/2 - ∑ a, n₀ a * V a` cell by cell!
      have hdisj : Set.PairwiseDisjoint (I_W x.1 : Set (Site d.toNat L)) (fun i => fullCell l v i) := fun i _ j _ hij =>
        Finset.disjoint_left.mpr fun y h1 h2 => hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hbiU : (I_W x.1).biUnion (fun i => fullCell l v i) = W' x.1 := by
        ext y; simp only [Finset.mem_biUnion, fullCell, W', Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hyi⟩ => hyi ▸ hi, fun hy => ⟨cellIdx l v y, hy, rfl⟩⟩
      have hcardW' : ((W' x.1).card : ℝ) = ∑ i ∈ I_W x.1, ((fullCell l v i).card : ℝ) := by
        rw [← hbiU, Finset.card_biUnion hdisj, Nat.cast_sum]
      have hgap_le : ((W' x.1).card : ℝ) / 2 - ∑ a : Fin 3, n₀ a * V a ≤
          (1 / 2 : ℝ) * (∑ y ∈ windowBox d L R ℓ x.1, if y ∈ X then (1 : ℝ) else 0) +
          (∑ y ∈ windowBox d L R ℓ x.1, if (fun j => u₀.1 j + torusCoord (y j - x.1 j)) ∈ Ωz ∧
            y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0) +
          5 * ∑ y ∈ windowBox d L R ℓ x.1, ∑ a : Fin 3,
            (magField Ωz χ (fun j => u₀.1 j + torusCoord (y j - x.1 j)) a - magField Ωz χ u₀.1 a) ^ 2 := by
        rw [hdot_eq, hcardW', Finset.sum_div, ← Finset.sum_sub_distrib]
        -- Each cell `i ∈ I_W x.1` is bounded by sum over `y ∈ fullCell l v i`!
        have hcell_gap : ∀ i ∈ I_W x.1,
            ((fullCell l v i).card : ℝ) / 2 - m_i i * (1 - (1 / 2 : ℝ) * ∑ a : Fin 3, (nvec (dirVec (ω i).1) a - n₀ a) ^ 2) ≤
            ∑ y ∈ fullCell l v i, ((1 / 2 : ℝ) * (if y ∈ X then (1 : ℝ) else 0) +
              (if (fun j => u₀.1 j + torusCoord (y j - x.1 j)) ∈ Ωz ∧ y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0) +
              5 * ∑ a : Fin 3, (magField Ωz χ (fun j => u₀.1 j + torusCoord (y j - x.1 j)) a - magField Ωz χ u₀.1 a) ^ 2) := fun i hi => by
          have hi_sub : fullCell l v i ⊆ windowBox d L R ℓ x.1 := (Finset.mem_filter.mp hi).2.2
          have hi_ne : 1 ≤ (fullCell l v i).card := Finset.card_pos.mpr (Finset.mem_filter.mp hi).2.1
          -- 1. `((fullCell l v i).card : ℝ) / 2 - m_i i ≤ (1/2) * (fullCell ∩ X).card + (ω i).2.card`
          have hcell_split : (fullCell l v i).card = (cellSites (cellIdx l v) X i).card +
              ((fullCell l v i).filter (· ∈ X)).card := by
            have hd : Disjoint (cellSites (cellIdx l v) X i) ((fullCell l v i).filter (· ∈ X)) :=
              Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
            have hu : cellSites (cellIdx l v) X i ∪ (fullCell l v i).filter (· ∈ X) = fullCell l v i := by
              ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                fullCell, HubbardDoping.Body.cellSites]
              by_cases hyX : y ∈ X <;> tauto
            exact (congrArg Finset.card hu.symm).trans (Finset.card_union_of_disjoint hd)
          have hmi_lo : ((fullCell l v i).card : ℝ) / 2 - m_i i ≤
              (1 / 2 : ℝ) * (((fullCell l v i).filter (· ∈ X)).card : ℝ) + ((ω i).2.card : ℝ) := by
            dsimp only [m_i]
            have hsub_nat : (cellSites (cellIdx l v) X i).card ≤
                ((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card) + 2 * (ω i).2.card := by omega
            have hsub_R : ((cellSites (cellIdx l v) X i).card : ℝ) ≤
                (((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) + 2 * ((ω i).2.card : ℝ) := by
              exact_mod_cast hsub_nat
            have hcast : ((fullCell l v i).card : ℝ) = ((cellSites (cellIdx l v) X i).card : ℝ) +
                (((fullCell l v i).filter (· ∈ X)).card : ℝ) := by exact_mod_cast hcell_split
            linarith
          have hfl_sum : ((ω i).2.card : ℝ) = ∑ y ∈ fullCell l v i, if y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0 := by
            have hfilt : (fullCell l v i).filter (fun y => y ∈ (ω (cellIdx l v y)).2) = (ω i).2 := by
              ext y; simp only [Finset.mem_filter]
              constructor
              · intro ⟨hy1, hy2⟩; rwa [(Finset.mem_filter.mp hy1).2] at hy2
              · intro hy; have hy1 := hsub_fl_all i hy; exact ⟨hy1, by rwa [(Finset.mem_filter.mp hy1).2]⟩
            rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hmi_hi : m_i i ≤ 2 * ((fullCell l v i).card : ℝ) := by
            dsimp only [m_i]
            have h1 : (cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card ≤ (fullCell l v i).card :=
              (Nat.sub_le _ _).trans (Finset.card_le_card fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩)
            have h1R : (((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) ≤ ((fullCell l v i).card : ℝ) := by exact_mod_cast h1
            have hneR : (1 : ℝ) ≤ ((fullCell l v i).card : ℝ) := by exact_mod_cast hi_ne
            linarith
          have hdist_y : ∀ y ∈ fullCell l v i,
              (if y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0) +
              ∑ a : Fin 3, (nvec (dirVec (ω i).1) a - n₀ a) ^ 2 ≤
              (if (fun j => u₀.1 j + torusCoord (y j - x.1 j)) ∈ Ωz ∧ y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0) +
              5 * ∑ a : Fin 3, (magField Ωz χ (fun j => u₀.1 j + torusCoord (y j - x.1 j)) a - magField Ωz χ u₀.1 a) ^ 2 := fun y hy => by
            have hyi : cellIdx l v y = i := (Finset.mem_filter.mp hy).2
            have hyW : y ∈ windowBox d L R ℓ x.1 := hi_sub hy
            have hpm := hpos_mem x.1 x.2 y hyW
            dsimp only at hpm
            set py : Fin d.toNat → ℤ := fun j => u₀.1 j + torusCoord (y j - x.1 j)
            by_cases hpy : py ∈ Ωz
            · have heq_bloch : ∑ a : Fin 3, (nvec (dirVec (ω i).1) a - n₀ a) ^ 2 =
                  ∑ a : Fin 3, (magField Ωz χ py a - magField Ωz χ u₀.1 a) ^ 2 := by
                have hmag : ∀ a : Fin 3, magField Ωz χ py a - magField Ωz χ u₀.1 a =
                    blochVec (fun k => conj (dirVec (ω i).1 k)) a -
                    blochVec (fun k => conj (dirVec (ω (cellIdx l v x.1)).1 k)) a := fun a => by
                  have hu0_mem : u₀.1 ∈ Ωz := u₀.2
                  simp only [magField, ite_eq_left hpy, ite_eq_left hu0_mem, χ]
                  rw [hpm.1, hu₀Of x.1 x.2]
                  unfold cbarD
                  rw [hyi]
                simp_rw [hmag]
                exact (Spins.blochVec_conj_dist_eq (dirVec (ω i).1) (dirVec (ω (cellIdx l v x.1)).1)).symm
              rw [heq_bloch]
              have hnn : 0 ≤ ∑ a : Fin 3, (magField Ωz χ py a - magField Ωz χ u₀.1 a) ^ 2 :=
                Finset.sum_nonneg fun _ _ => sq_nonneg _
              by_cases hfl : y ∈ (ω (cellIdx l v y)).2
              · rw [ite_eq_left hfl, ite_eq_left ⟨hpy, hfl⟩]; linarith
              · rw [ite_eq_right hfl, ite_eq_right (fun h => hfl h.2)]; linarith
            · have hmag1 : ∑ a : Fin 3, (magField Ωz χ py a - magField Ωz χ u₀.1 a) ^ 2 = 1 := by
                have hmag : ∀ a : Fin 3, (magField Ωz χ py a - magField Ωz χ u₀.1 a) ^ 2 = (blochVec (χ u₀.1) a) ^ 2 := fun a => by
                  have hu0_mem : u₀.1 ∈ Ωz := u₀.2
                  simp [magField, hpy, hu0_mem]
                simp_rw [hmag]; exact blochVec_norm_sq_eq_one (cbarD_norm_sq l v ω _)
              have hdist_le4 : ∑ a : Fin 3, (nvec (dirVec (ω i).1) a - n₀ a) ^ 2 ≤ 4 := by
                have hni_unit : ∑ a : Fin 3, (nvec (dirVec (ω i).1) a) ^ 2 = 1 :=
                  blochVec_norm_sq_eq_one (show ∑ k : Fin 2, ‖dirVec (ω i).1 k‖ ^ 2 = 1 by
                    have := HubbardDoping.Spin.dirVec_unit (ω i).1
                    have h2 : ∑ k : Fin 2, ‖dirVec (ω i).1 k‖ ^ 2 = (ip (dirVec (ω i).1) (dirVec (ω i).1)).re := by
                      simp only [ip, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
                        ← Complex.ofReal_pow, Complex.ofReal_re]
                    rw [h2, this, Complex.one_re])
                have hpt : ∀ a : Fin 3, (nvec (dirVec (ω i).1) a - n₀ a) ^ 2 ≤
                    2 * (nvec (dirVec (ω i).1) a) ^ 2 + 2 * (n₀ a) ^ 2 := fun a => by
                  nlinarith [sq_nonneg (nvec (dirVec (ω i).1) a + n₀ a)]
                calc ∑ a : Fin 3, (nvec (dirVec (ω i).1) a - n₀ a) ^ 2
                    ≤ ∑ a : Fin 3, (2 * (nvec (dirVec (ω i).1) a) ^ 2 + 2 * (n₀ a) ^ 2) := Finset.sum_le_sum fun a _ => hpt a
                  _ = 2 * ∑ a : Fin 3, (nvec (dirVec (ω i).1) a) ^ 2 + 2 * ∑ a : Fin 3, (n₀ a) ^ 2 := by
                      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                  _ = 4 := by rw [hni_unit, hn0_unit]; norm_num
              have hfl1 : (if y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
              have hnn_ite : (0 : ℝ) ≤ if py ∈ Ωz ∧ y ∈ (ω (cellIdx l v y)).2 then 1 else 0 := by split_ifs <;> norm_num
              rw [hmag1]; linarith
          have hdist_nn : 0 ≤ ∑ a : Fin 3, (nvec (dirVec (ω i).1) a - n₀ a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hsum_y : (∑ y ∈ fullCell l v i, if y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0) +
                ((fullCell l v i).card : ℝ) * ∑ a : Fin 3, (nvec (dirVec (ω i).1) a - n₀ a) ^ 2 ≤
              ∑ y ∈ fullCell l v i, ((if (fun j => u₀.1 j + torusCoord (y j - x.1 j)) ∈ Ωz ∧ y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0) +
                5 * ∑ a : Fin 3, (magField Ωz χ (fun j => u₀.1 j + torusCoord (y j - x.1 j)) a - magField Ωz χ u₀.1 a) ^ 2) := by
            have h1 := Finset.sum_le_sum hdist_y
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
            exact h1
          have hX_sum : (((fullCell l v i).filter (· ∈ X)).card : ℝ) = ∑ y ∈ fullCell l v i, if y ∈ X then (1 : ℝ) else 0 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_y
          have h1 : (1 / 2 : ℝ) * m_i i * ∑ a : Fin 3, (nvec (dirVec (ω i).1) a - n₀ a) ^ 2 ≤
              ((fullCell l v i).card : ℝ) * ∑ a : Fin 3, (nvec (dirVec (ω i).1) a - n₀ a) ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_right hmi_hi hdist_nn]
          linarith [hmi_lo, hX_sum, hfl_sum]
        calc ∑ i ∈ I_W x.1, (((fullCell l v i).card : ℝ) / 2 - m_i i * (1 - (1 / 2 : ℝ) * ∑ a : Fin 3, (nvec (dirVec (ω i).1) a - n₀ a) ^ 2))
            ≤ ∑ i ∈ I_W x.1, ∑ y ∈ fullCell l v i, _ := Finset.sum_le_sum hcell_gap
          _ = ∑ y ∈ W' x.1, _ := by rw [← hbiU, Finset.sum_biUnion hdisj]
          _ ≤ ∑ y ∈ windowBox d L R ℓ x.1, _ := Finset.sum_le_sum_of_subset_of_nonneg (hW'_sub x.1) fun y _ _ =>
              add_nonneg (add_nonneg (mul_nonneg (by norm_num) (by split_ifs <;> norm_num))
                (by split_ifs <;> norm_num)) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hW'_sq_ge : ((Win.card : ℝ) / 2) ^ 2 ≤ (((W' x.1).card : ℝ) / 2) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) zero_le_two) (div_le_div_of_nonneg_right (hW'_ge x.1) zero_le_two) 2
      have hgap_nn : 0 ≤ (1 / 2 : ℝ) * (∑ y ∈ windowBox d L R ℓ x.1, if y ∈ X then (1 : ℝ) else 0) +
          (∑ y ∈ windowBox d L R ℓ x.1, if (fun j => u₀.1 j + torusCoord (y j - x.1 j)) ∈ Ωz ∧ y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0) +
          5 * ∑ y ∈ windowBox d L R ℓ x.1, ∑ a : Fin 3,
            (magField Ωz χ (fun j => u₀.1 j + torusCoord (y j - x.1 j)) a - magField Ωz χ u₀.1 a) ^ 2 :=
        add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
          (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hW'mul : ((W' x.1).card : ℝ) * (((W' x.1).card : ℝ) / 2 - ∑ a : Fin 3, n₀ a * V a) ≤
          (W0.card : ℝ) * ((1 / 2 : ℝ) * (∑ y ∈ windowBox d L R ℓ x.1, if y ∈ X then (1 : ℝ) else 0) +
            (∑ y ∈ windowBox d L R ℓ x.1, if (fun j => u₀.1 j + torusCoord (y j - x.1 j)) ∈ Ωz ∧ y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0) +
            5 * ∑ y ∈ windowBox d L R ℓ x.1, ∑ a : Fin 3,
              (magField Ωz χ (fun j => u₀.1 j + torusCoord (y j - x.1 j)) a - magField Ωz χ u₀.1 a) ^ 2) := by
        calc ((W' x.1).card : ℝ) * (((W' x.1).card : ℝ) / 2 - ∑ a : Fin 3, n₀ a * V a)
            ≤ ((W' x.1).card : ℝ) * _ := mul_le_mul_of_nonneg_left hgap_le (Nat.cast_nonneg _)
          _ ≤ (W0.card : ℝ) * _ := mul_le_mul_of_nonneg_right (hW'_le x.1) hgap_nn
      linarith [hcs, hsq_lin, hW'_sq_ge, hW'mul]
    -- Sum `hpt_xX` over `x ∈ Ω ∩ good` and `X` weighted by `‖ampl X ω (f X)‖^2`!
    -- Bound each of the three sums: holes (`Hall_pt`), flipped pairs (`Lemma 2.2(b)`), and magnetization (`Lemma 2.2(a)`)
    have hΩ_le2 : ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ) ≤ 2 * (Ω.card : ℝ) := by
      have h1 : ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ) ≤ (1 + ζ) * (Ω.card : ℝ) := by
        simp_rw [card_winOmega_eq_filter_boxPts]; exact hΩcov
      linarith [mul_le_mul_of_nonneg_right (show 1 + ζ ≤ 2 by linarith) (Nat.cast_nonneg Ω.card : (0 : ℝ) ≤ _)]
    have hB_sum_ω : labelWeight l v (holeVec φ) ω * ∑ α : Fin nW,
          (C_21 * (μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ)) ^ (1 / 2 : ℝ) *
            (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
              (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) ^ (1 / 2 : ℝ) +
          C_21 * (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
            (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) ≤ B_pt ω := by
      calc _ ≤ labelWeight l v (holeVec φ) ω * ∑ α : Fin nW,
              C_21 * (t * (μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ)) +
                (1 / (4 * t) + 1) * (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                  (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_) (hS_nn ω)
            have ha : 0 ≤ μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ) :=
              mul_nonneg (Real.rpow_nonneg hμ.le _) (Nat.cast_nonneg _)
            have hb : 0 ≤ μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) :=
              mul_nonneg (inv_nonneg.mpr hμ.le) (hL21 ω α).2.2
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
            have h1 := mul_le_mul_of_nonneg_left (sqrt_mul_le_amgm ha hb ht) hC21.le
            linarith [show C_21 * (t * (μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ)) +
                (1 / (4 * t) + 1) * (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                  (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) =
              C_21 * (t * (μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ)) +
                (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                  (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) / (4 * t)) +
              C_21 * (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) by ring]
        _ = C_21 * t * (μ ^ (d.toReal / 2) * ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) * labelWeight l v (holeVec φ) ω +
            C_21 * (1 / (4 * t) + 1) * μ⁻¹ * X_pt ω := by
            dsimp only [X_pt]; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        _ ≤ B_pt ω := by
            dsimp only [B_pt, X_pt]
            refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hS_nn ω)) le_rfl
            calc μ ^ (d.toReal / 2) * ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)
                ≤ μ ^ (d.toReal / 2) * (2 * (Ω.card : ℝ)) := mul_le_mul_of_nonneg_left hΩ_le2 (Real.rpow_nonneg hμ.le _)
              _ = 2 * μ ^ (d.toReal / 2) * (Ω.card : ℝ) := by ring
    have hBbd_α : ∀ α : Fin nW, boundaryB d μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u)) ≤
        excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
          (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) / (c₁ * μ ^ (1 + d.toReal / 2)) := fun α => by
      have hΓadm := normGamma_admissible d L l v orbSign hsg (holeVec φ) Ω (c α) (m α) (hmL α) (z α) (hz_le1 α) ω
      have hW0 := (excessX_eq_pos_neg_sub_turnW d n₀ s₀ hn₀ hs₀ μ _ _ (fun u _ => cbarD_norm_sq l v ω _) _ hΓadm).2
      rw [le_div_iff₀ (mul_pos hc₁ (Real.rpow_pos_of_pos hμ _))]
      nlinarith [(hL21 ω α).1, mul_nonneg hc₁.le hW0]
    -- 1. Holes sum `≤ |W0| * Hall_pt ω`
    have hholes_sum : ∑ x ∈ (Ω ∩ good).attach, ∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
          (∑ y ∈ windowBox d L R ℓ x.1, if y ∈ X then (1 : ℝ) else 0) ≤
        (W0.card : ℝ) * Hall_pt ω := by
      have hrew' : ∀ (x : ↥(Ω ∩ good)) (X : Finset (Site d.toNat L)),
          ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 * (∑ y ∈ windowBox d L R ℓ x.1, if y ∈ X then (1 : ℝ) else 0) =
          ∑ y : ↥W0, if x.1 + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 := fun x X => by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun (y : ↥W0) _ => x.1 + y.1) ?_ ?_ ?_ ?_
        · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
            simpa [Pi.add_apply] using (Finset.mem_filter.mp y.2).2 j⟩
        · intro y₁ _ y₂ _ h; exact Subtype.ext (add_left_cancel h)
        · intro s hs
          refine ⟨⟨s - x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
            simpa [Pi.sub_apply] using (Finset.mem_filter.mp hs).2 j⟩⟩, Finset.mem_univ _, add_sub_cancel x.1 s⟩
        · intro y _; split_ifs <;> ring
      simp_rw [hrew']
      have hswap : (∑ x ∈ (Ω ∩ good).attach, ∑ X : Finset (Site d.toNat L), ∑ y : ↥W0,
            if x.1 + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0) =
          ∑ y : ↥W0, ∑ x ∈ (Ω ∩ good).attach, ∑ X : Finset (Site d.toNat L),
            if x.1 + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0 := by
        trans ∑ x ∈ (Ω ∩ good).attach, ∑ y : ↥W0, ∑ X : Finset (Site d.toNat L),
            if x.1 + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0
        · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        · exact Finset.sum_comm
      rw [hswap]
      calc ∑ y : ↥W0, _ ≤ ∑ _y : ↥W0, Hall_pt ω := Finset.sum_le_sum fun y _ => by
            rw [Finset.sum_attach (Ω ∩ good) (fun x => ∑ X, if x + y.1 ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0)]
            have hinj : Set.InjOn (fun x : Site d.toNat L => x + y.1) ((Ω ∩ good : Finset _) : Set _) :=
              fun x₁ _ x₂ _ h => add_right_cancel h
            rw [← Finset.sum_image (f := fun s => ∑ X, if s ∈ X then ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 else 0) hinj]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        _ = (W0.card : ℝ) * Hall_pt ω := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    -- 2. Flipped sites sum via `normGamma_vanishes_flipped` + Lemma 2.2(b)!
    have hflip_sum : labelWeight l v (holeVec φ) ω * (∑ x ∈ (Ω ∩ good).attach, ∑ y ∈ windowBox d L R ℓ x.1,
          if (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y j - x.1 j)) ∈ winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)) ∧
            y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0) ≤
        (W0.card : ℝ) * ((fermiRho d n₀ s₀ μ)⁻¹ * B_pt ω +
          C_22 * (t * (2 * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω +
            (1 / (4 * t)) * (X_pt ω / (c₁ * μ ^ (1 + d.toReal / 2))))) := by
      let Bflip (α : Fin nW) : Finset (Fin d.toNat → ℤ) :=
        (winOmega Ω (c α) (m α)).filter fun u => torChD (c α) u ∈ (ω (cellIdx l v (torChD (c α) u))).2
      have hflip_mult : (∑ x ∈ (Ω ∩ good).attach, ∑ y ∈ windowBox d L R ℓ x.1,
            if (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y j - x.1 j)) ∈ winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)) ∧
              y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0) ≤
          (W0.card : ℝ) * ∑ α : Fin nW, ((Bflip α).card : ℝ) := by
        -- Reindex `y ∈ W_x` as `y0 ∈ W0` (`y = x + y0`)
        have hrew : ∀ x : ↥(Ω ∩ good), (∑ y ∈ windowBox d L R ℓ x.1,
              if (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y j - x.1 j)) ∈ winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)) ∧
                y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0) =
            ∑ y0 : ↥W0, if (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y0.1 j)) ∈ Bflip (αOf x.1 x.2) then (1 : ℝ) else 0 := fun x => by
          symm; refine Finset.sum_bij (fun (y0 : ↥W0) _ => x.1 + y0.1) ?_ ?_ ?_ ?_
          · intro y0 _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
              simpa [Pi.add_apply] using (Finset.mem_filter.mp y0.2).2 j⟩
          · intro y₁ _ y₂ _ h; exact Subtype.ext (add_left_cancel h)
          · intro s hs
            exact ⟨⟨s - x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
              simpa [Pi.sub_apply] using (Finset.mem_filter.mp hs).2 j⟩⟩, Finset.mem_univ _, add_sub_cancel x.1 s⟩
          · intro y0 _
            have hsub : (fun j => (u₀Of x.1 x.2).1 j + torusCoord ((x.1 + y0.1) j - x.1 j)) =
                (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y0.1 j)) := by funext j; simp
            have hch : torChD (c (αOf x.1 x.2)) (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y0.1 j)) = x.1 + y0.1 := by
              funext j; simp only [torChD, Pi.add_apply, Int.cast_add, torusCoord_cast]
              have h0 : c (αOf x.1 x.2) j + ((u₀Of x.1 x.2).1 j : ZMod L) = x.1 j := congrFun (hu₀Of x.1 x.2) j
              rw [← add_assoc, h0]
            rw [hsub]; simp only [Bflip, Finset.mem_filter, hch]
        simp_rw [hrew]; rw [Finset.sum_comm]
        calc ∑ y0 : ↥W0, ∑ x ∈ (Ω ∩ good).attach,
                (if (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y0.1 j)) ∈ Bflip (αOf x.1 x.2) then (1 : ℝ) else 0)
            ≤ ∑ _y0 : ↥W0, ∑ α : Fin nW, ((Bflip α).card : ℝ) := Finset.sum_le_sum fun y0 _ => by
              let dom := (Ω ∩ good).attach.filter fun x => (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y0.1 j)) ∈ Bflip (αOf x.1 x.2)
              have h1 : (∑ x ∈ (Ω ∩ good).attach,
                    if (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y0.1 j)) ∈ Bflip (αOf x.1 x.2) then (1 : ℝ) else 0) =
                  (dom.card : ℝ) := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [h1]
              let φ_m : ↥dom → Σ α : Fin nW, ↥(Bflip α) := fun x => ⟨αOf x.1.1 x.1.2, ⟨_, (Finset.mem_filter.mp x.2).2⟩⟩
              have hinj : Function.Injective φ_m := fun x₁ x₂ heq => by
                have hval : (⟨αOf x₁.1.1 x₁.1.2, (fun j => (u₀Of x₁.1.1 x₁.1.2).1 j + torusCoord (y0.1 j))⟩ :
                    Fin nW × (Fin d.toNat → ℤ)) =
                    ⟨αOf x₂.1.1 x₂.1.2, (fun j => (u₀Of x₂.1.1 x₂.1.2).1 j + torusCoord (y0.1 j))⟩ :=
                  congrArg (fun p : Σ α : Fin nW, ↥(Bflip α) => (p.1, p.2.1)) heq
                have hαe : αOf x₁.1.1 x₁.1.2 = αOf x₂.1.1 x₂.1.2 := congrArg Prod.fst hval
                have hpe : (fun j => (u₀Of x₁.1.1 x₁.1.2).1 j + torusCoord (y0.1 j)) =
                    (fun j => (u₀Of x₂.1.1 x₂.1.2).1 j + torusCoord (y0.1 j)) := congrArg Prod.snd hval
                have hue : (u₀Of x₁.1.1 x₁.1.2).1 = (u₀Of x₂.1.1 x₂.1.2).1 := funext fun j => add_right_cancel (congrFun hpe j)
                exact Subtype.ext (Subtype.ext (hpair_inj x₁.1.1 x₁.1.2 x₂.1.1 x₂.1.2 hαe hue))
              have hnat : dom.card ≤ ∑ α : Fin nW, (Bflip α).card := by
                have hc := Fintype.card_le_of_injective φ_m hinj
                simpa only [Fintype.card_coe, Fintype.card_sigma] using hc
              exact_mod_cast hnat
          _ = (W0.card : ℝ) * ∑ α : Fin nW, ((Bflip α).card : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      -- Bound each `(Bflip α).card` by Lemma 2.2(b)!
      have hBflip_le : ∀ α : Fin nW, ((Bflip α).card : ℝ) ≤
          (fermiRho d n₀ s₀ μ)⁻¹ * (C_21 * (μ ^ (d.toReal / 2) * ((winOmega Ω (c α) (m α)).card : ℝ)) ^ (1 / 2 : ℝ) *
              (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) ^ (1 / 2 : ℝ) +
            C_21 * (μ⁻¹ * excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
              (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω))) +
          C_22 * (t * ((winOmega Ω (c α) (m α)).card : ℝ) +
            (1 / (4 * t)) * (excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
              (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) / (c₁ * μ ^ (1 + d.toReal / 2)))) := fun α => by
        have hvan : VanishesOn (Bflip α) (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) := fun p hp q i j => by
          classical
          exact normGamma_vanishes_flipped d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω p
            (Finset.mem_filter.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩) q i j
        have h22b := (hL22 ω α).2 (Bflip α) (Finset.filter_subset _ _) hvan
        have hdiv : ((Bflip α).card : ℝ) ≤ (fermiRho d n₀ s₀ μ)⁻¹ * hsDistSq d n₀ s₀ μ (winOmega Ω (c α) (m α))
              (fun u => cbarD l v ω (torChD (c α) u)) (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) +
            C_22 * (((winOmega Ω (c α) (m α)).card : ℝ) * boundaryB d μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))) ^ (1 / 2 : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left h22b (inv_nonneg.mpr hρ_pos.le)
          rw [inv_mul_cancel_left₀ hρ_pos.ne', mul_add] at h1
          have h2 : (fermiRho d n₀ s₀ μ)⁻¹ * (C_22 * fermiRho d n₀ s₀ μ *
              (((winOmega Ω (c α) (m α)).card : ℝ) * boundaryB d μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))) ^ (1 / 2 : ℝ)) =
              C_22 * (((winOmega Ω (c α) (m α)).card : ℝ) * boundaryB d μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))) ^ (1 / 2 : ℝ) := by
            rw [← mul_assoc, mul_left_comm (fermiRho d n₀ s₀ μ)⁻¹, inv_mul_cancel₀ hρ_pos.ne', mul_one]
          linarith
        have hB0 : 0 ≤ boundaryB d μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u)) := by
          unfold boundaryB; refine integral_nonneg fun K => mul_nonneg ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          exact le_min (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hμ.le) zero_le_one
        have hsqrt : (((winOmega Ω (c α) (m α)).card : ℝ) * boundaryB d μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))) ^ (1 / 2 : ℝ) ≤
            t * ((winOmega Ω (c α) (m α)).card : ℝ) +
            (1 / (4 * t)) * (excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
              (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) / (c₁ * μ ^ (1 + d.toReal / 2))) := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (Nat.cast_nonneg _)]
          have h1 := sqrt_mul_le_amgm (Nat.cast_nonneg ((winOmega Ω (c α) (m α)).card)) hB0 ht
          have h2 := mul_le_mul_of_nonneg_left (hBbd_α α) (show 0 ≤ 1 / (4 * t) by positivity)
          linarith [show boundaryB d μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u)) / (4 * t) =
            (1 / (4 * t)) * boundaryB d μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u)) by ring]
        have hhs := mul_le_mul_of_nonneg_left (hL21 ω α).2.1 (inv_nonneg.mpr hρ_pos.le)
        have hC := mul_le_mul_of_nonneg_left hsqrt hC22.le
        linarith
      have hsum_flip : labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, ((Bflip α).card : ℝ) ≤
          (fermiRho d n₀ s₀ μ)⁻¹ * B_pt ω +
          C_22 * (t * (2 * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω +
            (1 / (4 * t)) * (X_pt ω / (c₁ * μ ^ (1 + d.toReal / 2)))) := by
        have hsum0 := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hBflip_le α
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum0
        have hsum_C22 : (∑ α : Fin nW, (t * ((winOmega Ω (c α) (m α)).card : ℝ) +
              (1 / (4 * t)) * (excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω) / (c₁ * μ ^ (1 + d.toReal / 2))))) =
            t * (∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ)) +
            (1 / (4 * t)) * ((∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
              (fun u => cbarD l v ω (torChD (c α) u))
              (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) / (c₁ * μ ^ (1 + d.toReal / 2))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
        rw [hsum_C22] at hsum0
        have hsum_sc := mul_le_mul_of_nonneg_left hsum0 (hS_nn ω)
        rw [mul_add, mul_left_comm (labelWeight l v (holeVec φ) ω) (fermiRho d n₀ s₀ μ)⁻¹] at hsum_sc
        have h1 := mul_le_mul_of_nonneg_left hB_sum_ω (inv_nonneg.mpr hρ_pos.le)
        have h2 : labelWeight l v (holeVec φ) ω * (C_22 * (t * ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ) +
              (1 / (4 * t)) * ((∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
                (fun u => cbarD l v ω (torChD (c α) u))
                (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) / (c₁ * μ ^ (1 + d.toReal / 2))))) ≤
            C_22 * (t * (2 * (Ω.card : ℝ)) * labelWeight l v (holeVec φ) ω +
              (1 / (4 * t)) * (X_pt ω / (c₁ * μ ^ (1 + d.toReal / 2)))) := by
          have hΩt := mul_le_mul_of_nonneg_left hΩ_le2 ht.le
          have hS' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΩt hC22.le) (hS_nn ω)
          dsimp only [X_pt]; linarith [show labelWeight l v (holeVec φ) ω * (C_22 * (t * ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ) +
              (1 / (4 * t)) * ((∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
                (fun u => cbarD l v ω (torChD (c α) u))
                (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) / (c₁ * μ ^ (1 + d.toReal / 2))))) =
            labelWeight l v (holeVec φ) ω * (C_22 * (t * ∑ α : Fin nW, ((winOmega Ω (c α) (m α)).card : ℝ))) +
            C_22 * ((1 / (4 * t)) * ((labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
              (fun u => cbarD l v ω (torChD (c α) u))
              (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) / (c₁ * μ ^ (1 + d.toReal / 2)))) by ring]
        linarith
      calc _ ≤ labelWeight l v (holeVec φ) ω * ((W0.card : ℝ) * ∑ α : Fin nW, ((Bflip α).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hflip_mult (hS_nn ω)
        _ = (W0.card : ℝ) * (labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, ((Bflip α).card : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_flip (Nat.cast_nonneg _)
    -- 3. Magnetization sum via Lemma 2.2(a)
    let S_W : Finset (Fin d.toNat → ℤ) := Fintype.piFinset fun _ : Fin d.toNat => Finset.Icc (-(rW : ℤ)) (rW : ℤ)
    have hSW_card : (S_W.card : ℝ) = ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat := by
      have h1 : S_W.card = (2 * rW + 1) ^ d.toNat := by
        rw [Fintype.card_piFinset]; simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1; omega
      exact_mod_cast h1
    have hmag_sum : labelWeight l v (holeVec φ) ω * (∑ x ∈ (Ω ∩ good).attach, ∑ y ∈ windowBox d L R ℓ x.1, ∑ a : Fin 3,
          (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
            (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y j - x.1 j)) a -
           magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
            (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2) ≤
        4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2) * (X_pt ω / (c₁ * μ ^ (1 + d.toReal / 2))) := by
      have h1 : (∑ x ∈ (Ω ∩ good).attach, ∑ y ∈ windowBox d L R ℓ x.1, ∑ a : Fin 3,
            (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
              (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y j - x.1 j)) a -
             magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
              (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2) ≤
          4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2) *
            ((∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
              (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) / (c₁ * μ ^ (1 + d.toReal / 2))) := by
        have hstep1 : ∀ x : ↥(Ω ∩ good), (∑ y ∈ windowBox d L R ℓ x.1, ∑ a : Fin 3,
              (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y j - x.1 j)) a -
               magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2) ≤
            ∑ Δ ∈ S_W, ∑ a : Fin 3,
              (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) ((u₀Of x.1 x.2).1 + Δ) a -
               magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2 := fun x => by
          let φΔ (y : Site d.toNat L) : Fin d.toNat → ℤ := fun j => torusCoord (y j - x.1 j)
          have hinj : Set.InjOn φΔ ((windowBox d L R ℓ x.1 : Finset _) : Set _) := fun y₁ _ y₂ _ heq => funext fun j => by
            have h1 : y₁ j - x.1 j = y₂ j - x.1 j := by
              rw [← torusCoord_cast (y₁ j - x.1 j), ← torusCoord_cast (y₂ j - x.1 j)]
              exact congrArg (fun z : ℤ => (z : ZMod L)) (congrFun heq j)
            exact sub_left_inj.mp h1
          have hmaps : ∀ y ∈ windowBox d L R ℓ x.1, φΔ y ∈ S_W := fun y hy => by
            refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
            have hbd := (Finset.mem_filter.mp hy).2 j
            have habs : |(φΔ y j : ℝ)| ≤ (rW : ℝ) := hbd.trans (Nat.le_ceil _)
            exact abs_le.mp (by exact_mod_cast habs : |φΔ y j| ≤ (rW : ℤ))
          have heta : ∀ y : Site d.toNat L, (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y j - x.1 j)) = (u₀Of x.1 x.2).1 + φΔ y := fun _ => rfl
          simp_rw [heta]
          rw [← Finset.sum_image (f := fun Δ => ∑ a : Fin 3,
            (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
              (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) ((u₀Of x.1 x.2).1 + Δ) a -
             magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
              (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2) hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        refine (Finset.sum_le_sum fun x _ => hstep1 x).trans ?_
        rw [Finset.sum_comm]
        have hΔ_le : ∀ Δ ∈ S_W, (∑ x ∈ (Ω ∩ good).attach, ∑ a : Fin 3,
              (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) ((u₀Of x.1 x.2).1 + Δ) a -
               magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2) ≤
            4 * (1 + μ * d.toReal * (rW : ℝ) ^ 2) *
              ((∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α)) (fun u => cbarD l v ω (torChD (c α) u))
                (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) / (c₁ * μ ^ (1 + d.toReal / 2))) := fun Δ hΔ => by
          let φ_m : ↥(Ω ∩ good) → Σ α : Fin nW, ↥(winOmega Ω (c α) (m α)) := fun x => ⟨αOf x.1 x.2, u₀Of x.1 x.2⟩
          have hφ_inj : Set.InjOn φ_m ((Ω ∩ good).attach : Set ↥(Ω ∩ good)) := fun x₁ _ x₂ _ heq => by
            have hval : (⟨αOf x₁.1 x₁.2, (u₀Of x₁.1 x₁.2).1⟩ : Fin nW × (Fin d.toNat → ℤ)) =
                ⟨αOf x₂.1 x₂.2, (u₀Of x₂.1 x₂.2).1⟩ :=
              congrArg (fun p : Σ α : Fin nW, ↥(winOmega Ω (c α) (m α)) => (p.1, p.2.1)) heq
            exact Subtype.ext (hpair_inj x₁.1 x₁.2 x₂.1 x₂.2 (congrArg Prod.fst hval) (congrArg Prod.snd hval))
          have h2 : (∑ x ∈ (Ω ∩ good).attach, ∑ a : Fin 3,
                (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                  (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) ((u₀Of x.1 x.2).1 + Δ) a -
                 magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                  (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2) ≤
              ∑ α : Fin nW, ∑ u : ↥(winOmega Ω (c α) (m α)), ∑ a : Fin 3,
              (magField (winOmega Ω (c α) (m α)) (fun w => cbarD l v ω (torChD (c α) w)) (u.1 + Δ) a -
               magField (winOmega Ω (c α) (m α)) (fun w => cbarD l v ω (torChD (c α) w)) u.1 a) ^ 2 := by
            have hsig : ∑ α : Fin nW, ∑ u : ↥(winOmega Ω (c α) (m α)), ∑ a : Fin 3,
                  (magField (winOmega Ω (c α) (m α)) (fun w => cbarD l v ω (torChD (c α) w)) (u.1 + Δ) a -
                   magField (winOmega Ω (c α) (m α)) (fun w => cbarD l v ω (torChD (c α) w)) u.1 a) ^ 2 =
                ∑ p : Σ α : Fin nW, ↥(winOmega Ω (c α) (m α)), ∑ a : Fin 3,
                  (magField (winOmega Ω (c p.1) (m p.1)) (fun w => cbarD l v ω (torChD (c p.1) w)) (p.2.1 + Δ) a -
                   magField (winOmega Ω (c p.1) (m p.1)) (fun w => cbarD l v ω (torChD (c p.1) w)) p.2.1 a) ^ 2 :=
              (Fintype.sum_sigma (fun p : Σ α : Fin nW, ↥(winOmega Ω (c α) (m α)) => ∑ a : Fin 3,
                (magField (winOmega Ω (c p.1) (m p.1)) (fun w => cbarD l v ω (torChD (c p.1) w)) (p.2.1 + Δ) a -
                 magField (winOmega Ω (c p.1) (m p.1)) (fun w => cbarD l v ω (torChD (c p.1) w)) p.2.1 a) ^ 2)).symm
            rw [hsig, ← Finset.sum_image (f := fun p : Σ α : Fin nW, ↥(winOmega Ω (c α) (m α)) =>
              ∑ a : Fin 3, (magField (winOmega Ω (c p.1) (m p.1)) (fun w => cbarD l v ω (torChD (c p.1) w)) (p.2.1 + Δ) a -
                magField (winOmega Ω (c p.1) (m p.1)) (fun w => cbarD l v ω (torChD (c p.1) w)) p.2.1 a) ^ 2) hφ_inj]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          refine h2.trans ?_
          rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_le_sum fun α _ => ?_
          set Ωz := winOmega Ω (c α) (m α); set χ := fun w => cbarD l v ω (torChD (c α) w)
          have htsum : ∑ u : ↥Ωz, ∑ a : Fin 3, (magField Ωz χ (u.1 + Δ) a - magField Ωz χ u.1 a) ^ 2 ≤
              ∑' u : Fin d.toNat → ℤ, ∑ a : Fin 3, (magField Ωz χ (u + Δ) a - magField Ωz χ u a) ^ 2 := by
            rw [Finset.sum_coe_sort Ωz (fun u => ∑ a : Fin 3, (magField Ωz χ (u + Δ) a - magField Ωz χ u a) ^ 2)]
            rw [tsum_eq_sum (s := Ωz ∪ Ωz.image (· - Δ)) (fun u hu => by
              have h1' : u ∉ Ωz := fun h => hu (Finset.mem_union_left _ h)
              have h2' : u + Δ ∉ Ωz := fun h => hu (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u + Δ, h, by abel⟩))
              simp [magField, h1', h2'])]
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hsqΔ : ∑ j : Fin d.toNat, ((Δ j : ℤ) : ℝ) ^ 2 ≤ d.toReal * (rW : ℝ) ^ 2 := by
            have h1' : ∑ j : Fin d.toNat, ((Δ j : ℤ) : ℝ) ^ 2 ≤ ∑ _j : Fin d.toNat, (rW : ℝ) ^ 2 :=
              Finset.sum_le_sum fun j _ => by
                have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hΔ j)
                have habs : |(Δ j : ℝ)| ≤ (rW : ℝ) := abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
            have hd_eq : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
            simpa [hd_eq] using h1'
          have hB0 : 0 ≤ boundaryB d μ Ωz χ := by
            unfold boundaryB; refine integral_nonneg fun K => mul_nonneg ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            exact le_min (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hμ.le) zero_le_one
          calc _ ≤ 4 * (1 + μ * ∑ j : Fin d.toNat, ((Δ j : ℤ) : ℝ) ^ 2) * boundaryB d μ Ωz χ := htsum.trans ((hL22 ω α).1 Δ)
            _ ≤ 4 * (1 + μ * d.toReal * (rW : ℝ) ^ 2) * boundaryB d μ Ωz χ := by
                nlinarith [mul_le_mul_of_nonneg_left hsqΔ hμ.le]
            _ ≤ _ := mul_le_mul_of_nonneg_left (hBbd_α α)
                (mul_nonneg (by norm_num) (add_nonneg zero_le_one
                  (mul_nonneg (mul_nonneg hμ.le (by cases d <;> norm_num [Dim.toReal])) (sq_nonneg _))))
        calc ∑ Δ ∈ S_W, _ ≤ ∑ _Δ ∈ S_W, _ := Finset.sum_le_sum hΔ_le
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hSW_card]; ring
      have hmul := mul_le_mul_of_nonneg_left h1 (hS_nn ω)
      dsimp only [X_pt]; linarith [show labelWeight l v (holeVec φ) ω * (4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat *
          (1 + μ * d.toReal * (rW : ℝ) ^ 2) * ((∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
            (fun u => cbarD l v ω (torChD (c α) u))
            (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) / (c₁ * μ ^ (1 + d.toReal / 2)))) =
        4 * ((2 * rW + 1 : ℕ) : ℝ) ^ d.toNat * (1 + μ * d.toReal * (rW : ℝ) ^ 2) *
          ((labelWeight l v (holeVec φ) ω * ∑ α : Fin nW, excessX d n₀ s₀ μ (winOmega Ω (c α) (m α))
            (fun u => cbarD l v ω (torChD (c α) u))
            (normGamma d L l v orbSign (holeVec φ) Ω (c α) (m α) (z α) ω)) / (c₁ * μ ^ (1 + d.toReal / 2))) by ring]
    -- Combine `hpt_xX`, `hholes_sum`, `hflip_sum`, `hmag_sum`!
    have hsum_xX : ∑ x ∈ (Ω ∩ good).attach, ∑ X : Finset (Site d.toNat L),
          ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
            (((Win.card : ℝ) / 2) ^ 2 - (W0.card : ℝ) * (
              (1 / 2 : ℝ) * (∑ y ∈ windowBox d L R ℓ x.1, if y ∈ X then (1 : ℝ) else 0) +
              (∑ y ∈ windowBox d L R ℓ x.1, if (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y j - x.1 j)) ∈ winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)) ∧
                y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0) +
              5 * ∑ y ∈ windowBox d L R ℓ x.1, ∑ a : Fin 3,
                (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                  (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y j - x.1 j)) a -
                 magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                  (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2)) ≤
        ∑ x ∈ Ω ∩ good, ∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
          (∑ a : Fin 3, (∑ i ∈ I_W x, ((((cellSites (cellIdx l v) X i).card - 2 * (ω i).2.card : ℕ) : ℝ) / 2 + 1) *
            nvec (dirVec (ω i).1) a) ^ 2) := by
      rw [← Finset.sum_attach (Ω ∩ good)]
      exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun X _ => by
        by_cases hampl : ampl (cellIdx l v) X ω (holeVec φ X) = 0
        · simp [hampl]
        · exact mul_le_mul_of_nonneg_left (hpt_xX x X hampl) (sq_nonneg _)
    have hexp_lhs : (∑ x ∈ (Ω ∩ good).attach, ∑ X : Finset (Site d.toNat L),
          ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
            (((Win.card : ℝ) / 2) ^ 2 - (W0.card : ℝ) * (
              (1 / 2 : ℝ) * (∑ y ∈ windowBox d L R ℓ x.1, if y ∈ X then (1 : ℝ) else 0) +
              (∑ y ∈ windowBox d L R ℓ x.1, if (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y j - x.1 j)) ∈ winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)) ∧
                y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0) +
              5 * ∑ y ∈ windowBox d L R ℓ x.1, ∑ a : Fin 3,
                (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                  (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y j - x.1 j)) a -
                 magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                  (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2))) =
        ((Win.card : ℝ) / 2) ^ 2 * ((Ω ∩ good).card : ℝ) * labelWeight l v (holeVec φ) ω -
        (W0.card : ℝ) * (
          (1 / 2 : ℝ) * (∑ x ∈ (Ω ∩ good).attach, ∑ X : Finset (Site d.toNat L), ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 *
            (∑ y ∈ windowBox d L R ℓ x.1, if y ∈ X then (1 : ℝ) else 0)) +
          labelWeight l v (holeVec φ) ω * (∑ x ∈ (Ω ∩ good).attach, ∑ y ∈ windowBox d L R ℓ x.1,
            if (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y j - x.1 j)) ∈ winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)) ∧
              y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0) +
          5 * (labelWeight l v (holeVec φ) ω * (∑ x ∈ (Ω ∩ good).attach, ∑ y ∈ windowBox d L R ℓ x.1, ∑ a : Fin 3,
            (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
              (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y j - x.1 j)) a -
             magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
              (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2))) := by
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hterm0 : (∑ x ∈ (Ω ∩ good).attach, ∑ X : Finset (Site d.toNat L),
            ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 * ((Win.card : ℝ) / 2) ^ 2) =
          ((Win.card : ℝ) / 2) ^ 2 * ((Ω ∩ good).card : ℝ) * labelWeight l v (holeVec φ) ω := by
        simp_rw [← Finset.sum_mul, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; unfold labelWeight; ring
      have hterm1 : (∑ x ∈ (Ω ∩ good).attach, ∑ X : Finset (Site d.toNat L),
            ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 * ((W0.card : ℝ) * ((1 / 2 : ℝ) *
              ∑ y ∈ windowBox d L R ℓ x.1, if y ∈ X then (1 : ℝ) else 0))) =
          (W0.card : ℝ) * ((1 / 2 : ℝ) * ∑ x ∈ (Ω ∩ good).attach, ∑ X : Finset (Site d.toNat L),
            ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 * ∑ y ∈ windowBox d L R ℓ x.1, if y ∈ X then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun X _ => by ring
      have hterm2 : (∑ x ∈ (Ω ∩ good).attach, ∑ X : Finset (Site d.toNat L),
            ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 * ((W0.card : ℝ) *
              ∑ y ∈ windowBox d L R ℓ x.1, if (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y j - x.1 j)) ∈ winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)) ∧
                y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0)) =
          (W0.card : ℝ) * (labelWeight l v (holeVec φ) ω * ∑ x ∈ (Ω ∩ good).attach,
            ∑ y ∈ windowBox d L R ℓ x.1, if (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y j - x.1 j)) ∈ winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)) ∧
              y ∈ (ω (cellIdx l v y)).2 then (1 : ℝ) else 0) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; unfold labelWeight; ring
      have hterm3 : (∑ x ∈ (Ω ∩ good).attach, ∑ X : Finset (Site d.toNat L),
            ‖ampl (cellIdx l v) X ω (holeVec φ X)‖ ^ 2 * ((W0.card : ℝ) * (5 *
              ∑ y ∈ windowBox d L R ℓ x.1, ∑ a : Fin 3,
                (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                  (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y j - x.1 j)) a -
                 magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                  (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2))) =
          (W0.card : ℝ) * (5 * (labelWeight l v (holeVec φ) ω * ∑ x ∈ (Ω ∩ good).attach,
            ∑ y ∈ windowBox d L R ℓ x.1, ∑ a : Fin 3,
              (magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (fun j => (u₀Of x.1 x.2).1 j + torusCoord (y j - x.1 j)) a -
               magField (winOmega Ω (c (αOf x.1 x.2)) (m (αOf x.1 x.2)))
                (fun u => cbarD l v ω (torChD (c (αOf x.1 x.2)) u)) (u₀Of x.1 x.2).1 a) ^ 2)) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; unfold labelWeight; ring
      rw [hterm0, hterm1, hterm2, hterm3]
    rw [hexp_lhs] at hsum_xX
    have hW0_err := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hholes_sum (by norm_num : (0 : ℝ) ≤ 1 / 2)) hflip_sum)
        (mul_le_mul_of_nonneg_left hmag_sum (by norm_num : (0 : ℝ) ≤ 5))) (Nat.cast_nonneg W0.card)
    dsimp only [LB_pt]; linarith
  -- Integrate `hpt_LB` and chain with `hcell_lo`, `hsub_step`, `hdrop_bad`!
  have hint_mono := integral_mono hint_LB.1 (integrable_finset_sum _ fun x _ => hcell_int_sum x) hpt_LB
  rw [hint_LB.2, integral_finset_sum _ fun x _ => hcell_int_sum x] at hint_mono
  have hcell_sum := Finset.sum_le_sum hcell_lo
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hcell_sum
  have hdiag_leN := mul_le_mul_of_nonneg_right hcard_le_N
    (show 0 ≤ 2 * ((2 * l : ℕ) : ℝ) ^ d.toNat * (W0.card : ℝ) * nsq φ by positivity)
  have hgood_mul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hgood_card (sq_nonneg ((Win.card : ℝ) / 2))) hnsq_nn
  linarith [hdrop_bad, hsub_step, hcell_sum, hint_mono, hdiag_leN, hgood_mul]

/-- **3-line Event-A corollary (`single_phi_eventA_diff_bound`):**
Bounds `∑ x, (tjEventASpinSq (W_ℓ(x)) φ / ((1/2)|W_0|)^2 - tjEventAProb (W_ℓ(x)) φ)` from BOTH
above and below in terms of `((Ω.card : ℝ) * nsq φ - ∑ x ∈ Ω, tjBoxSpinSq (W_ℓ(x)) φ / ((1/2)|W_0|)^2)`
and `∑ x ∈ Ωᶜ, tjEventAProb (W_ℓ(x)) φ`! -/
private lemma single_phi_eventA_diff_bound (d : Dim) (L : ℕ) [NeZero L]
    (R ℓ : ℝ) (hW0_pos : 0 < (windowBox d L R ℓ 0).card)
    (φ : TJConf (Site d.toNat L) → ℂ) (Ω : Finset (Site d.toNat L)) :
    let W0 := windowBox d L R ℓ 0
    let mW : ℝ := (1 / 2 : ℝ) * (W0.card : ℝ)
    (∑ x : Site d.toNat L, (tjEventASpinSq (windowBox d L R ℓ x) φ / mW ^ 2 -
        tjEventAProb (windowBox d L R ℓ x) φ)) ≤
      ((torusSites d L : ℝ) / mW) * nsq φ ∧
    (∑ x : Site d.toNat L, (tjEventAProb (windowBox d L R ℓ x) φ -
        tjEventASpinSq (windowBox d L R ℓ x) φ / mW ^ 2)) ≤
      ((Ω.card : ℝ) * nsq φ - ∑ x ∈ Ω, tjBoxSpinSq (windowBox d L R ℓ x) φ / mW ^ 2) +
      ((torusSites d L : ℝ) / mW) * nsq φ +
      ∑ x ∈ Ωᶜ, tjEventAProb (windowBox d L R ℓ x) φ := by
  intro W0 mW
  have hmW_pos : 0 < mW := by dsimp only [mW]; positivity
  have hmW2_pos : 0 < mW ^ 2 := pow_pos hmW_pos 2
  have hWx_card : ∀ x, (windowBox d L R ℓ x).card = W0.card := fun x => windowBox_card_eq_zero d L R ℓ x
  have hcardN : (Fintype.card (Site d.toNat L) : ℝ) = (torusSites d L : ℝ) := by
    unfold Site torusSites; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hnsq_evA : ∀ x : Site d.toNat L,
      nsq (fun η => if (holes η ∩ windowBox d L R ℓ x).Nonempty then φ η else 0) =
        tjEventAProb (windowBox d L R ℓ x) φ := fun x => by
    unfold nsq tjEventAProb
    exact Finset.sum_congr rfl fun η _ => by
      by_cases h : (holes η ∩ windowBox d L R ℓ x).Nonempty <;> simp [h]
  have hnsq_noA : ∀ x : Site d.toNat L,
      nsq (fun η => if (holes η ∩ windowBox d L R ℓ x).Nonempty then 0 else φ η) =
        nsq φ - tjEventAProb (windowBox d L R ℓ x) φ := fun x => by
    unfold nsq tjEventAProb
    have hadd : ∑ η : TJConf (Site d.toNat L), (if (holes η ∩ windowBox d L R ℓ x).Nonempty then ‖φ η‖ ^ 2 else 0) +
        ∑ η : TJConf (Site d.toNat L), ‖if (holes η ∩ windowBox d L R ℓ x).Nonempty then 0 else φ η‖ ^ 2 =
        ∑ η : TJConf (Site d.toNat L), ‖φ η‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun η _ => by
        by_cases h : (holes η ∩ windowBox d L R ℓ x).Nonempty <;> simp [h]
    linarith
  have hevA_bd : ∀ x : Site d.toNat L, 0 ≤ tjEventAProb (windowBox d L R ℓ x) φ ∧
      tjEventAProb (windowBox d L R ℓ x) φ ≤ nsq φ := fun x => by
    unfold tjEventAProb nsq
    exact ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity,
      Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]⟩
  refine ⟨?_, ?_⟩
  · calc ∑ x : Site d.toNat L, (tjEventASpinSq (windowBox d L R ℓ x) φ / mW ^ 2 -
            tjEventAProb (windowBox d L R ℓ x) φ)
        ≤ ∑ _x : Site d.toNat L, (nsq φ / mW) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hb := (tjBoxSpinSq_bounds (windowBox d L R ℓ x)
            (fun η => if (holes η ∩ windowBox d L R ℓ x).Nonempty then φ η else 0)).2
          rw [hWx_card x, hnsq_evA x] at hb
          have h1 : tjEventASpinSq (windowBox d L R ℓ x) φ / mW ^ 2 ≤
              (1 + 1 / mW) * tjEventAProb (windowBox d L R ℓ x) φ := by
            rw [div_le_iff₀ hmW2_pos]
            have : (1 + 1 / mW) * tjEventAProb (windowBox d L R ℓ x) φ * mW ^ 2 =
                ((W0.card : ℝ) / 2) * ((W0.card : ℝ) / 2 + 1) * tjEventAProb (windowBox d L R ℓ x) φ := by
              have hW0_ne : (W0.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hW0_pos).ne'
              dsimp only [mW]; field_simp [hW0_ne]
            rw [this]; exact hb
          have h2 : tjEventAProb (windowBox d L R ℓ x) φ / mW ≤ nsq φ / mW :=
            div_le_div_of_nonneg_right (hevA_bd x).2 hmW_pos.le
          linarith [show (1 + 1 / mW) * tjEventAProb (windowBox d L R ℓ x) φ - tjEventAProb (windowBox d L R ℓ x) φ =
            tjEventAProb (windowBox d L R ℓ x) φ / mW by ring]
      _ = ((torusSites d L : ℝ) / mW) * nsq φ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardN]; ring
  · have hsplit : ∑ x : Site d.toNat L, (tjEventAProb (windowBox d L R ℓ x) φ -
          tjEventASpinSq (windowBox d L R ℓ x) φ / mW ^ 2) =
        (∑ x ∈ Ω, (tjEventAProb (windowBox d L R ℓ x) φ - tjEventASpinSq (windowBox d L R ℓ x) φ / mW ^ 2)) +
        (∑ x ∈ Ωᶜ, (tjEventAProb (windowBox d L R ℓ x) φ - tjEventASpinSq (windowBox d L R ℓ x) φ / mW ^ 2)) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    rw [hsplit]
    have hΩ_le : ∑ x ∈ Ω, (tjEventAProb (windowBox d L R ℓ x) φ - tjEventASpinSq (windowBox d L R ℓ x) φ / mW ^ 2) ≤
        ((Ω.card : ℝ) * nsq φ - ∑ x ∈ Ω, tjBoxSpinSq (windowBox d L R ℓ x) φ / mW ^ 2) +
        ((torusSites d L : ℝ) / mW) * nsq φ := by
      have hterm : ∀ x ∈ Ω, tjEventAProb (windowBox d L R ℓ x) φ - tjEventASpinSq (windowBox d L R ℓ x) φ / mW ^ 2 ≤
          (nsq φ - tjBoxSpinSq (windowBox d L R ℓ x) φ / mW ^ 2) + nsq φ / mW := fun x _ => by
        have hsp := tjBoxSpinSq_split_eventA (windowBox d L R ℓ x) φ
        have hb := (tjBoxSpinSq_bounds (windowBox d L R ℓ x)
          (fun η => if (holes η ∩ windowBox d L R ℓ x).Nonempty then 0 else φ η)).2
        rw [hWx_card x, hnsq_noA x] at hb
        have h1 : (tjBoxSpinSq (windowBox d L R ℓ x) φ - tjEventASpinSq (windowBox d L R ℓ x) φ) / mW ^ 2 ≤
            (1 + 1 / mW) * (nsq φ - tjEventAProb (windowBox d L R ℓ x) φ) := by
          rw [div_le_iff₀ hmW2_pos]
          have : (1 + 1 / mW) * (nsq φ - tjEventAProb (windowBox d L R ℓ x) φ) * mW ^ 2 =
              ((W0.card : ℝ) / 2) * ((W0.card : ℝ) / 2 + 1) * (nsq φ - tjEventAProb (windowBox d L R ℓ x) φ) := by
            have hW0_ne : (W0.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hW0_pos).ne'
            dsimp only [mW]; field_simp [hW0_ne]
          rw [this]; linarith
        have h2 : (nsq φ - tjEventAProb (windowBox d L R ℓ x) φ) / mW ≤ nsq φ / mW :=
          div_le_div_of_nonneg_right (by linarith [(hevA_bd x).1]) hmW_pos.le
        rw [sub_div] at h1
        linarith [show (1 + 1 / mW) * (nsq φ - tjEventAProb (windowBox d L R ℓ x) φ) =
          nsq φ - tjEventAProb (windowBox d L R ℓ x) φ + (nsq φ - tjEventAProb (windowBox d L R ℓ x) φ) / mW by ring]
      calc ∑ x ∈ Ω, _ ≤ ∑ x ∈ Ω, ((nsq φ - tjBoxSpinSq (windowBox d L R ℓ x) φ / mW ^ 2) + nsq φ / mW) :=
            Finset.sum_le_sum hterm
        _ = ((Ω.card : ℝ) * nsq φ - ∑ x ∈ Ω, tjBoxSpinSq (windowBox d L R ℓ x) φ / mW ^ 2) +
            ((Ω.card : ℝ) / mW) * nsq φ := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := by
            have hΩN : (Ω.card : ℝ) ≤ (torusSites d L : ℝ) := by
              rw [← hcardN]; exact_mod_cast Finset.card_le_univ Ω
            have hnsq_nn : 0 ≤ nsq φ := Finset.sum_nonneg fun _ _ => sq_nonneg _
            nlinarith [div_le_div_of_nonneg_right hΩN hmW_pos.le]
    have hΩc_le : ∑ x ∈ Ωᶜ, (tjEventAProb (windowBox d L R ℓ x) φ - tjEventASpinSq (windowBox d L R ℓ x) φ / mW ^ 2) ≤
        ∑ x ∈ Ωᶜ, tjEventAProb (windowBox d L R ℓ x) φ := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hnn : 0 ≤ tjEventASpinSq (windowBox d L R ℓ x) φ / mW ^ 2 :=
        div_nonneg (tjBoxSpinSq_bounds _ _).1 hmW2_pos.le
      linarith
    linarith

private lemma windowBox_card_ratio_tendsto (d : Dim) (s : ℝ) (hs : 0 < s)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / R n) atTop atTop) :
    Tendsto (fun n => ((windowBox d (L n) (R n) s 0).card : ℝ) / (s * R n) ^ d.toNat) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n => (s * R n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.pos_mul_atTop hs hR)
  have hlo : Tendsto (fun n => (1 - (s * R n)⁻¹) ^ d.toNat) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow d.toNat
  have hhi : Tendsto (fun n => (1 + (s * R n)⁻¹) ^ d.toNat) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow d.toNat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hR.eventually (eventually_ge_atTop (1 / s)),
      hLR.eventually (eventually_ge_atTop (s + 1)),
      hR.eventually (eventually_ge_atTop (1 : ℝ))] with n h1 h2 h3
    have hRpos : 0 < R n := lt_of_lt_of_le one_pos h3
    have hsR1 : 1 ≤ s * R n := by rwa [div_le_iff₀ hs, mul_comm] at h1
    have hLge : s * R n + 1 ≤ (L n : ℝ) := by have := (le_div_iff₀ hRpos).mp h2; nlinarith
    have hbd := (windowBox_card_bounds d (L n) hRpos.le hs.le 0).2 hLge hsR1
    rw [le_div_iff₀ (by positivity), ← mul_pow]
    convert hbd using 1; congr 1; field_simp [(show s * R n ≠ 0 by positivity)]
  · filter_upwards [hR.eventually (eventually_ge_atTop (1 : ℝ))] with n h3
    have hRpos : 0 < R n := lt_of_lt_of_le one_pos h3
    have hbd := (windowBox_card_bounds d (L n) hRpos.le hs.le 0).1
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    convert hbd using 1; congr 1; field_simp [(show s * R n ≠ 0 by positivity)]

/-- Shared Lemma 2.1 / 2.2 / Fermi-density / kernel-tail bounds helper for ensemble assembly. -/
private lemma ensemble_lemma2_bounds (d : Dim) (m_F : ℝ) (hm_F : 0 < m_F)
    (c₁ C_21 C_22 : ℝ) (hc₁ : 0 < c₁)
    (hL21_raw : ∀ k : ℕ, 1 ≤ k → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ r : ℝ, 0 < r → r ≤ η₀ →
      ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
        r / 2 ≤ Real.sqrt μ * (2 ^ k * (s₀ : ℝ)) → Real.sqrt μ * (2 ^ k * (s₀ : ℝ)) ≤ r →
        ∀ (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
          (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
          (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) → IsAdmissibleGamma Ω χ Γ →
          let X := excessX d k s₀ μ Ω χ Γ
          let B := C_21 * (μ ^ (d.toReal / 2) * (Ω.card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X) ^ (1 / 2 : ℝ) + C_21 * (μ⁻¹ * X)
          c₁ * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ + c₁ * turnW d k s₀ Ω χ Γ ≤ X ∧
          momTrace (posPartE d k s₀ μ) Ω Γ + momTrace (negPartE d k s₀ μ) Ω (projMat Ω χ - Γ) ≤ C_21 * X ∧
          hsDistSq d k s₀ μ Ω χ Γ ≤ B ∧
          0 ≤ fermiRho d k s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d k s₀ μ) Ω Γ ∧
          fermiRho d k s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d k s₀ μ) Ω Γ ≤ 3 * B ∧
          momTrace (fun p => 1 - fermiInd d k s₀ μ p) Ω Γ ≤ 3 * B ∧
          impurityTrace Γ ≤ 3 * B)
    (hL22_raw : ∀ k : ℕ, 1 ≤ k → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ r : ℝ, 0 < r → r ≤ η₀ →
      ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
        r / 2 ≤ Real.sqrt μ * (2 ^ k * (s₀ : ℝ)) → Real.sqrt μ * (2 ^ k * (s₀ : ℝ)) ≤ r →
        ∀ (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
          (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
          (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) → IsAdmissibleGamma Ω χ Γ →
          (∀ y : Fin d.toNat → ℤ,
            ∑' x : Fin d.toNat → ℤ, ∑ a : Fin 3, (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2 ≤
              4 * (1 + μ * ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2) * boundaryB d μ Ω χ) ∧
          (∀ B : Finset (Fin d.toNat → ℤ), B ⊆ Ω → VanishesOn B Γ →
            fermiRho d k s₀ μ * (B.card : ℝ) ≤
              hsDistSq d k s₀ μ Ω χ Γ + C_22 * fermiRho d k s₀ μ * ((Ω.card : ℝ) * boundaryB d μ Ω χ) ^ (1 / 2 : ℝ)))
    (δ_rho : ℝ) (hδr : 0 < δ_rho) (ℓ' ε_tail : ℝ) (hεt : 0 < ε_tail) :
    ∃ (ℓ'_act : ℝ), ℓ' ≤ ℓ'_act ∧ 0 < ℓ'_act ∧
    ∃ (η_b : ℕ → ℝ) (μ_b : ℕ → ℝ → ℝ),
      (∀ k, 0 < η_b k) ∧ (∀ k r, 0 < r → 0 < μ_b k r) ∧
      ∀ (n₀ : ℕ) (η_sc : ℝ), 1 ≤ n₀ → 0 < η_sc → η_sc ≤ η_b n₀ →
        ∀ (r : ℝ) (s₀ : ℕ), 0 < r → m_F * r ^ (-2 : ℤ) ≤ μ_b n₀ η_sc → 1 ≤ s₀ →
          let μ := m_F * r ^ (-2 : ℤ)
          η_sc / 2 ≤ Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) → Real.sqrt μ * (2 ^ n₀ * (s₀ : ℝ)) ≤ η_sc →
          |r ^ d.toNat * fermiRho d n₀ s₀ μ - fermiDensity d m_F| ≤ δ_rho ∧
          r ^ d.toNat * (∑' y : Fin d.toNat → ℤ,
            if (ℓ'_act * r / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2 then
              ‖fermiHat d n₀ s₀ μ y‖ ^ 2 else 0) ≤ ε_tail ∧
          (∀ (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
            (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
            (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) → IsAdmissibleGamma Ω χ Γ →
            let X := excessX d n₀ s₀ μ Ω χ Γ
            let B := C_21 * (μ ^ (d.toReal / 2) * (Ω.card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X) ^ (1 / 2 : ℝ) + C_21 * (μ⁻¹ * X)
            (c₁ * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ + c₁ * turnW d n₀ s₀ Ω χ Γ ≤ X ∧
              hsDistSq d n₀ s₀ μ Ω χ Γ ≤ B ∧
              0 ≤ fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ∧
              fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ≤ 3 * B ∧
              momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ω Γ ≤ 3 * B ∧
              impurityTrace Γ ≤ 3 * B ∧ 0 ≤ X) ∧
            ((∀ y : Fin d.toNat → ℤ,
              ∑' x : Fin d.toNat → ℤ, ∑ a : Fin 3, (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2 ≤
                4 * (1 + μ * ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2) * boundaryB d μ Ω χ) ∧
             (∀ B : Finset (Fin d.toNat → ℤ), B ⊆ Ω → VanishesOn B Γ →
              fermiRho d n₀ s₀ μ * (B.card : ℝ) ≤
                hsDistSq d n₀ s₀ μ Ω χ Γ + C_22 * fermiRho d n₀ s₀ μ * ((Ω.card : ℝ) * boundaryB d μ Ω χ) ^ (1 / 2 : ℝ)))) := by
  have hd_eq : (d.toNat : ℝ) = d.toReal := by cases d <;> norm_num [Dim.toNat, Dim.toReal]
  have hρ_mF_pos : 0 < fermiDensity d m_F := by unfold fermiDensity unitBallVol; cases d <;> positivity
  have hμ_dens : ∀ r : ℝ, 0 < r → fermiDensity d (m_F * r ^ (-2 : ℤ)) = fermiDensity d m_F * (r ^ d.toNat)⁻¹ := fun r hr => by
    unfold fermiDensity
    rw [Real.mul_rpow hm_F.le (by positivity), ← Real.rpow_intCast r (-2 : ℤ), ← Real.rpow_mul hr.le,
      show ((-2 : ℤ) : ℝ) * (d.toReal / 2) = -d.toReal by push_cast; ring,
      Real.rpow_neg hr.le, ← hd_eq, Real.rpow_natCast]; ring
  obtain ⟨ℓ'₀, hℓ'₀, htail_raw⟩ := Excess.fermi_kernel_tail_small d m_F ε_tail hm_F hεt
  let ℓ'_act := max ℓ' ℓ'₀
  have hℓ'_act_pos : 0 < ℓ'_act := lt_of_lt_of_le hℓ'₀ (le_max_right _ _)
  have hchoose : ∀ k : ℕ, ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ r : ℝ, 0 < r → ∃ μ₀ : ℝ, 0 < μ₀ ∧
        (1 ≤ k → r ≤ η₀ → ∀ (R_v : ℝ) (s₀ : ℕ), 0 < R_v → m_F * R_v ^ (-2 : ℤ) ≤ μ₀ → 1 ≤ s₀ →
          let μ := m_F * R_v ^ (-2 : ℤ)
          r / 2 ≤ Real.sqrt μ * (2 ^ k * (s₀ : ℝ)) → Real.sqrt μ * (2 ^ k * (s₀ : ℝ)) ≤ r →
          |R_v ^ d.toNat * fermiRho d k s₀ μ - fermiDensity d m_F| ≤ δ_rho ∧
          R_v ^ d.toNat * (∑' y : Fin d.toNat → ℤ,
            if (ℓ'_act * R_v / 4) ^ 2 ≤ ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2 then
              ‖fermiHat d k s₀ μ y‖ ^ 2 else 0) ≤ ε_tail ∧
          (∀ (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
            (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
            (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) → IsAdmissibleGamma Ω χ Γ →
            let X := excessX d k s₀ μ Ω χ Γ
            let B := C_21 * (μ ^ (d.toReal / 2) * (Ω.card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X) ^ (1 / 2 : ℝ) + C_21 * (μ⁻¹ * X)
            (c₁ * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ + c₁ * turnW d k s₀ Ω χ Γ ≤ X ∧
              hsDistSq d k s₀ μ Ω χ Γ ≤ B ∧
              0 ≤ fermiRho d k s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d k s₀ μ) Ω Γ ∧
              fermiRho d k s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d k s₀ μ) Ω Γ ≤ 3 * B ∧
              momTrace (fun p => 1 - fermiInd d k s₀ μ p) Ω Γ ≤ 3 * B ∧
              impurityTrace Γ ≤ 3 * B ∧ 0 ≤ X) ∧
            ((∀ y : Fin d.toNat → ℤ,
              ∑' x : Fin d.toNat → ℤ, ∑ a : Fin 3, (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2 ≤
                4 * (1 + μ * ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2) * boundaryB d μ Ω χ) ∧
             (∀ B : Finset (Fin d.toNat → ℤ), B ⊆ Ω → VanishesOn B Γ →
              fermiRho d k s₀ μ * (B.card : ℝ) ≤
                hsDistSq d k s₀ μ Ω χ Γ + C_22 * fermiRho d k s₀ μ * ((Ω.card : ℝ) * boundaryB d μ Ω χ) ^ (1 / 2 : ℝ))))) := fun k => by
    by_cases hk : 1 ≤ k
    · obtain ⟨η₁, hη₁, h1⟩ := hL21_raw k hk
      obtain ⟨η₂, hη₂, h2⟩ := hL22_raw k hk
      obtain ⟨η₃, hη₃, h3⟩ := Excess.fermi_rho_and_negE_asymp d k hk (div_pos hδr hρ_mF_pos)
      obtain ⟨η₄, hη₄, h4⟩ := htail_raw ℓ'_act (le_max_right _ _) k hk
      refine ⟨min η₁ (min η₂ (min η₃ η₄)), lt_min hη₁ (lt_min hη₂ (lt_min hη₃ hη₄)), fun r hr => ?_⟩
      by_cases hrle : r ≤ min η₁ (min η₂ (min η₃ η₄))
      · obtain ⟨μ₁, hμ₁, hm1⟩ := h1 r hr (hrle.trans (min_le_left _ _))
        obtain ⟨μ₂, hμ₂, hm2⟩ := h2 r hr (hrle.trans ((min_le_right _ _).trans (min_le_left _ _)))
        obtain ⟨μ₃, hμ₃, hm3⟩ := h3 r hr (hrle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        obtain ⟨R₄, hR₄, hm4⟩ := h4 r hr (hrle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        refine ⟨min μ₁ (min μ₂ (min μ₃ (m_F * R₄ ^ (-2 : ℤ)))),
          lt_min hμ₁ (lt_min hμ₂ (lt_min hμ₃ (by positivity))), fun _ _ R_v s₀ hRv hμle hs₀ hlo hhi => ?_⟩
        have hμpos : 0 < m_F * R_v ^ (-2 : ℤ) := by positivity
        have hμ1 : m_F * R_v ^ (-2 : ℤ) ≤ μ₁ := hμle.trans (min_le_left _ _)
        have hμ2 : m_F * R_v ^ (-2 : ℤ) ≤ μ₂ := hμle.trans ((min_le_right _ _).trans (min_le_left _ _))
        have hμ3 : m_F * R_v ^ (-2 : ℤ) ≤ μ₃ := hμle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have hR4le : R₄ ≤ R_v := by
          have h4' : m_F * R_v ^ (-2 : ℤ) ≤ m_F * R₄ ^ (-2 : ℤ) :=
            hμle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          have hinv : (R_v ^ 2)⁻¹ ≤ (R₄ ^ 2)⁻¹ := by
            have h := le_of_mul_le_mul_left h4' hm_F
            rw [zpow_neg, zpow_neg, zpow_two, zpow_two, ← sq, ← sq] at h; exact h
          have hsq : R₄ ^ 2 ≤ R_v ^ 2 := (inv_le_inv₀ (pow_pos hRv 2) (pow_pos hR₄ 2)).mp hinv
          nlinarith [hR₄, hRv]
        refine ⟨?_, hm4 R_v s₀ hR4le hs₀ hlo hhi, fun Ω χ Γ hχ hΓ => ?_⟩
        · have hrho := (hm3 (m_F * R_v ^ (-2 : ℤ)) s₀ hμpos hμ3 hs₀ hlo hhi).1
          rw [hμ_dens R_v hRv] at hrho
          have hRd_pos : 0 < R_v ^ d.toNat := pow_pos hRv d.toNat
          calc |R_v ^ d.toNat * fermiRho d k s₀ (m_F * R_v ^ (-2 : ℤ)) - fermiDensity d m_F|
              = |R_v ^ d.toNat * (fermiRho d k s₀ (m_F * R_v ^ (-2 : ℤ)) - fermiDensity d m_F * (R_v ^ d.toNat)⁻¹)| := by
                congr 1; field_simp [hRd_pos.ne']
            _ = R_v ^ d.toNat * |fermiRho d k s₀ (m_F * R_v ^ (-2 : ℤ)) - fermiDensity d m_F * (R_v ^ d.toNat)⁻¹| := by
                rw [abs_mul, abs_of_pos hRd_pos]
            _ ≤ R_v ^ d.toNat * (δ_rho / fermiDensity d m_F * (fermiDensity d m_F * (R_v ^ d.toNat)⁻¹)) :=
                mul_le_mul_of_nonneg_left hrho hRd_pos.le
            _ = δ_rho := by field_simp [hρ_mF_pos.ne', hRd_pos.ne']
        · have h21 := hm1 (m_F * R_v ^ (-2 : ℤ)) s₀ hμpos hμ1 hs₀ hlo hhi Ω χ Γ hχ hΓ
          have h22 := hm2 (m_F * R_v ^ (-2 : ℤ)) s₀ hμpos hμ2 hs₀ hlo hhi Ω χ Γ hχ hΓ
          have hX0 : 0 ≤ excessX d k s₀ (m_F * R_v ^ (-2 : ℤ)) Ω χ Γ := by
            have hW0 := (excessX_eq_pos_neg_sub_turnW d k s₀ hk hs₀ (m_F * R_v ^ (-2 : ℤ)) Ω χ hχ Γ hΓ).2
            have hB0 : 0 ≤ boundaryB d (m_F * R_v ^ (-2 : ℤ)) Ω χ := by
              unfold boundaryB; refine integral_nonneg fun K => mul_nonneg ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              exact le_min (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hμpos.le) zero_le_one
            linarith [h21.1, mul_nonneg (mul_nonneg hc₁.le (Real.rpow_nonneg hμpos.le (1 + d.toReal / 2))) hB0, mul_nonneg hc₁.le hW0]
          exact ⟨⟨h21.1, h21.2.2.1, h21.2.2.2.1, h21.2.2.2.2.1, h21.2.2.2.2.2.1, h21.2.2.2.2.2.2, hX0⟩, h22⟩
      · exact ⟨1, one_pos, fun _ hle => absurd hle hrle⟩
    · exact ⟨1, one_pos, fun _ _ => ⟨1, one_pos, fun h1 => absurd h1 hk⟩⟩
  choose η_b hη_b hrest using hchoose
  have hμ_ex : ∀ (k : ℕ) (r : ℝ), ∃ μ₀ : ℝ, (0 < r → 0 < μ₀ ∧ _) := fun k r => by
    by_cases hr : 0 < r
    · obtain ⟨μ₀, hμ₀, hspec⟩ := hrest k r hr; exact ⟨μ₀, fun _ => ⟨hμ₀, hspec⟩⟩
    · exact ⟨1, fun h => absurd h hr⟩
  choose μ_b hμ_spec using hμ_ex
  exact ⟨ℓ'_act, le_max_left _ _, hℓ'_act_pos, η_b, μ_b, hη_b, fun k r hr => (hμ_spec k r hr).1,
    fun n₀ η_sc hn₀ hη hηle R_v s₀ hRv hμle hs₀ hlo hhi =>
      (hμ_spec n₀ η_sc hη).2 hn₀ hηle R_v s₀ hRv hμle hs₀ hlo hhi⟩


end TypicalWindowsEnsemble

end HubbardFerro.Assembly
