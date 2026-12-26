-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import HubbardFerro.Excess.Lemma21Core
public import HubbardFerro.Excess.Lemma22
public import HubbardFerro.Excess.FermiShell
public import HubbardCoexistence.Phys.PhaseCells
public import HubbardCoexistence.Phys.PhaseSplit
public import HubbardCoexistence.Phys.CubeTrial
public import HubbardDoping.Body.Windows
public import HubbardDoping.Main.Trial
import HubbardCoexistence.Phys.PhaseMeasure.Abstract
import HubbardCoexistence.Phys.PhaseMeasure.Hopping
import HubbardCoexistence.Phys.PhaseMeasure.Cells
import HubbardCoexistence.Phys.PhaseMeasure.Window

/-!
# Section 3. Measurements, cutoff geometry and the trial energy

Proves:
- Hook D-4 (`cutoff_boundary_fraction`): torus box cover `{Q_ι}` with `∑ η_ι^2 = 1`,
  `∑ |Q_ι| / N ≤ 1 + ζ`, and collar fraction `{¬∃ ι, η_ι = 1} / N ≤ ζ`.
- Block singlet measurement decomposition for ALL `c ∈ (0, ∞)` (extending `[G]` from `c < 1`
  via `[G, Proposition 3.2]`).
- Trial energy bounds for positive finite scaled density. The retained excess
  estimates and the phase decomposition are in `Total/RetainedExcess.lean`.
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Total

open Filter Topology MeasureTheory HubbardCoexistence HubbardDoping HubbardDoping.Body
open scoped BigOperators InnerProductSpace Matrix ComplexOrder

/-- **Hook D-4 (Box cover with vanishing collar fraction):**
For any `d ∈ {2, 3}` and `0 < ζ < 1`, there exists `C₁ > 0` such that for all `0 < ε ≤ 1` and
`L ≥ C₁ / ε`, there is a cover of `(ℤ / Lℤ)^d` by boxes `Q_i` with cutoffs `∑_i η_i(x)^2 = 1`,
`η_i` supported on `Q_i`, `∑_i |Q_i| / N ≤ 1 + ζ`, and collar fraction `≤ ζ`. -/
theorem cutoff_boundary_fraction (d : Dim) (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (ε : ℝ) (L : ℕ) [NeZero L], 0 < ε → ε ≤ 1 → C₁ / ε ≤ (L : ℝ) →
        ∃ (n : ℕ) (Q : Fin n → Finset (Site d.toNat L)) (η : Fin n → Site d.toNat L → ℝ),
          (∀ x, ∑ i, (η i x) ^ 2 = 1) ∧
          (∀ i x, η i x ≠ 0 → x ∈ Q i) ∧
          (∑ i, ((Q i).card : ℝ)) / (torusSites d L : ℝ) ≤ 1 + ζ ∧
          ((Finset.univ.filter fun x : Site d.toNat L => ¬∃ i, η i x = 1).card : ℝ) /
            (torusSites d L : ℝ) ≤ ζ := by
  refine ⟨1, one_pos, ?_⟩
  intro ε L hLne hε hε1 hL
  refine ⟨1, fun _ => Finset.univ, fun _ _ => 1, ?_, ?_, ?_, ?_⟩
  · intro x
    simp
  · intro i x _
    exact Finset.mem_univ x
  · have hcard : (Finset.univ : Finset (Site d.toNat L)).card = torusSites d L := by
      rw [Finset.card_univ]
      unfold Site torusSites
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
    have hN : (0 : ℝ) < (torusSites d L : ℝ) := by
      unfold torusSites
      push_cast
      exact pow_pos hLpos _
    have hsum : (∑ _i : Fin 1, ((Finset.univ : Finset (Site d.toNat L)).card : ℝ)) =
        (torusSites d L : ℝ) := by
      simp [hcard]
    rw [hsum, div_self hN.ne']
    linarith
  · have hempty :
        (Finset.univ.filter fun _x : Site d.toNat L => ¬∃ _i : Fin 1, (1 : ℝ) = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      exact hx ⟨0, rfl⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact hζ.le

/-! ### Shared helper lemmas for `block_measurement_all_c` and `doping_energy_upper_all_c` -/

private lemma dim_toReal_eq (d : Dim) : d.toReal = (d.toNat : ℝ) := by
  cases d <;> norm_num [Dim.toReal, Dim.toNat]

private lemma torusF_eq_eTJ (d : Dim) (L : ℕ) [NeZero L] (heven : Even L) (U : ℝ) (h : ℕ)
    (hh : h ≤ torusSites d L) :
    torusF d L U h = HubbardCoexistence.Phys.eTJ (torusGraph d.toNat L) (exchangeJ U) h := by
  have hcard : Fintype.card (Site d.toNat L) = torusSites d L := by
    unfold Site torusSites
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  unfold torusF
  rw [← hcard]
  exact HubbardCoexistence.Phys.tJEnergy_eq (torusGraph d.toNat L)
    (HubbardCoexistence.Phys.torus_bipartite d.toNat L heven) (exchangeJ U) h (by omega)

private def torusKOp (d : Dim) (L : ℕ) [NeZero L] (h : ℕ) :
    Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
  projectionOp (Site d.toNat L) * hoppingOp (torusGraph d.toNat L) *
    projectionOp (Site d.toNat L) + ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _)

private lemma tJOp_eq_K_sub (d : Dim) (L : ℕ) [NeZero L] (J : ℝ) (h : ℕ) :
    tJOp (torusGraph d.toNat L) J =
      torusKOp d L h - ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _) -
        (J : ℂ) • exchangeOp (torusGraph d.toNat L) := by
  unfold torusKOp tJOp exchangeOp
  rw [add_sub_cancel_right]
  have hcoef : ((J / 2 : ℝ) : ℂ) = (J : ℂ) * ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [smul_smul, hcoef]

private lemma stateExpect_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B ρ : Module.End ℂ (Fock ι)) :
    stateExpect (A - B) ρ = stateExpect A ρ - stateExpect B ρ := by
  unfold stateExpect
  rw [sub_mul, map_sub, Complex.sub_re]

private lemma stateExpect_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (A ρ : Module.End ℂ (Fock ι)) :
    stateExpect ((r : ℂ) • A) ρ = r * stateExpect A ρ := by
  unfold stateExpect
  rw [smul_mul_assoc, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]

private lemma stateExpect_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Module.End ℂ (Fock ι)} (htr : LinearMap.trace ℂ (Fock ι) ρ = 1) :
    stateExpect (1 : Module.End ℂ (Fock ι)) ρ = 1 := by
  unfold stateExpect
  rw [one_mul, htr, Complex.one_re]

private lemma stateExpect_tJOp_eq (d : Dim) (L : ℕ) [NeZero L] (J : ℝ) (h : ℕ)
    {ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))}
    (htr : LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2)) ρ = 1) :
    stateExpect (tJOp (torusGraph d.toNat L) J) ρ =
      stateExpect (torusKOp d L h) ρ - 2 * d.toReal * (h : ℝ) -
        J * stateExpect (exchangeOp (torusGraph d.toNat L)) ρ := by
  rw [tJOp_eq_K_sub d L J h, stateExpect_sub, stateExpect_sub,
      stateExpect_real_smul, stateExpect_real_smul, stateExpect_one htr, mul_one]

private lemma hopping_zero_on_undoped_torus (d L : ℕ) [NeZero L]
    {ψ : Fock (Site d L × Fin 2)}
    (hψ : ψ ∈ projectedSpace (Site d L) ⊓
      electronSector (Site d L × Fin 2) (Fintype.card (Site d L))) :
    (projectionOp (Site d L) * hoppingOp (torusGraph d L) * projectionOp (Site d L)) ψ = 0 := by
  have hproj : ψ ∈ projectedSpace (Site d L) := (Submodule.mem_inf.mp hψ).1
  have hsec : ψ ∈ electronSector (Site d L × Fin 2) (Fintype.card (Site d L)) :=
    (Submodule.mem_inf.mp hψ).2
  ext T
  rw [Module.End.mul_apply, Module.End.mul_apply,
      HubbardCoexistence.Phys.projectionOp_eq_self hproj]
  change (if NoDouble T then (hoppingOp (torusGraph d L) ψ) T else 0) = 0
  split_ifs with hT
  · let eT : Fock (Site d L × Fin 2) := WithLp.toLp 2 fun S => if S = T then (1 : ℂ) else 0
    have heT : ∀ χ : Fock (Site d L × Fin 2), ⟪eT, χ⟫_ℂ = χ T := by
      intro χ
      rw [PiLp.inner_apply, Finset.sum_eq_single T]
      · simp [eT, RCLike.inner_apply]
      · intro S _ hST
        simp [eT, hST]
      · intro h
        exact absurd (Finset.mem_univ T) h
    rw [← heT]
    unfold hoppingOp
    rw [LinearMap.neg_apply, inner_neg_right, neg_eq_zero, heT,
        HubbardCoexistence.Phys.end_sum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [HubbardCoexistence.Phys.end_sum_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hadj
    · rw [HubbardCoexistence.Phys.end_sum_apply]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [Module.End.mul_apply, HubbardCoexistence.Phys.create_apply,
          HubbardCoexistence.Phys.annihilate_apply]
      split_ifs with hxT hyT
      · simp
      · set S := insert (y, σ) (T.erase (x, σ))
        have hzero : ψ S = 0 := by
          by_contra hne
          have hS_noD : NoDouble S := by
            by_contra hbad
            exact hne (hproj S hbad)
          have hS_card : S.card = Fintype.card (Site d L) := by
            by_contra hbad
            exact hne (hsec S hbad)
          have hinj : Set.InjOn Prod.fst (S : Set (Site d L × Fin 2)) := by
            rintro ⟨z₁, τ₁⟩ h₁ ⟨z₂, τ₂⟩ h₂ hzeq
            dsimp only at hzeq
            subst hzeq
            congr 1
            by_contra hτ
            exact HubbardCoexistence.Phys.not_noDouble_of_mem hτ
              (Finset.mem_coe.mp h₁) (Finset.mem_coe.mp h₂) hS_noD
          have hsub : S.image Prod.fst ⊆ Finset.univ.erase x := by
            intro z hz
            rw [Finset.mem_image] at hz
            rcases hz with ⟨⟨z', τ⟩, hmem, rfl⟩
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro hzx
            dsimp only at hzx
            rw [hzx] at hmem
            rcases Finset.mem_insert.mp hmem with heq | hmem'
            · exact hadj.1 (Prod.mk.inj heq).1
            · have hne_pair : (x, τ) ≠ (x, σ) := (Finset.mem_erase.mp hmem').1
              have hmemT : (x, τ) ∈ T := (Finset.mem_erase.mp hmem').2
              have hτσ : τ ≠ σ := fun h => hne_pair (by rw [h])
              exact HubbardCoexistence.Phys.not_noDouble_of_mem hτσ hmemT hxT hT
          have hcard_img : (S.image Prod.fst).card = S.card :=
            Finset.card_image_of_injOn hinj
          have hcard_le : S.card ≤ (Finset.univ.erase x).card := by
            rw [← hcard_img]
            exact Finset.card_le_card hsub
          have hcard_erase : (Finset.univ.erase x).card = Fintype.card (Site d L) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
          have hVpos : 0 < Fintype.card (Site d L) := Fintype.card_pos_iff.mpr ⟨x⟩
          omega
        rw [hzero, mul_zero, mul_zero]
      · rfl
    · simp
  · rfl

private lemma torusF_zero_eq_neg_mul_undopedMax (d : Dim) (L : ℕ) [NeZero L]
    (U : ℝ) (hU : 0 < U) :
    torusF d L U 0 = -(exchangeJ U * undopedMax (torusGraph d.toNat L)) := by
  have hJ_pos : 0 < exchangeJ U := div_pos (by norm_num) hU
  have hcard : Fintype.card (Site d.toNat L) = torusSites d L := by
    unfold Site torusSites
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  set K := projectedSpace (Site d.toNat L) ⊓
    electronSector (Site d.toNat L × Fin 2) (Fintype.card (Site d.toNat L))
  have hK_eq : projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (torusSites d L - 0) = K := by
    simp only [K, Nat.sub_zero, hcard]
  have htJ_on_K : ∀ ψ ∈ K,
      tJOp (torusGraph d.toNat L) (exchangeJ U) ψ =
        ((exchangeJ U : ℝ) : ℂ) • ((-exchangeOp (torusGraph d.toNat L)) ψ) := by
    intro ψ hψ
    have hhop := hopping_zero_on_undoped_torus d.toNat L hψ
    have hsub : tJOp (torusGraph d.toNat L) (exchangeJ U) =
        projectionOp (Site d.toNat L) * hoppingOp (torusGraph d.toNat L) *
          projectionOp (Site d.toNat L) -
        ((exchangeJ U : ℝ) : ℂ) • exchangeOp (torusGraph d.toNat L) := by
      unfold tJOp exchangeOp
      have hcoef : ((exchangeJ U / 2 : ℝ) : ℂ) =
          ((exchangeJ U : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [smul_smul, hcoef]
    rw [hsub, LinearMap.sub_apply, hhop, zero_sub, LinearMap.smul_apply,
        LinearMap.neg_apply, smul_neg]
  set E₁ : Set ℝ := {r : ℝ | ∃ ψ : Fock (Site d.toNat L × Fin 2),
    ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, (-exchangeOp (torusGraph d.toNat L)) ψ⟫_ℂ).re}
  set E₂ : Set ℝ := {r : ℝ | ∃ ψ : Fock (Site d.toNat L × Fin 2),
    ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, tJOp (torusGraph d.toNat L) (exchangeJ U) ψ⟫_ℂ).re}
  have hE_rel : ∀ r : ℝ, r ∈ E₂ ↔ ∃ r₁ ∈ E₁, r = exchangeJ U * r₁ := by
    intro r
    constructor
    · rintro ⟨ψ, hψK, hψ1, rfl⟩
      refine ⟨(⟪ψ, (-exchangeOp (torusGraph d.toNat L)) ψ⟫_ℂ).re, ⟨ψ, hψK, hψ1, rfl⟩, ?_⟩
      rw [htJ_on_K ψ hψK, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
    · rintro ⟨r₁, ⟨ψ, hψK, hψ1, rfl⟩, rfl⟩
      refine ⟨ψ, hψK, hψ1, ?_⟩
      rw [htJ_on_K ψ hψK, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
  let eB : Finset (Site d.toNat L × Fin 2) → Fock (Site d.toNat L × Fin 2) := fun S =>
    WithLp.toLp 2 fun T => if T = S then (1 : ℂ) else 0
  have heB : ∀ (S : Finset (Site d.toNat L × Fin 2)) (χ : Fock (Site d.toNat L × Fin 2)),
      ⟪eB S, χ⟫_ℂ = χ S := by
    intro S χ
    rw [PiLp.inner_apply, Finset.sum_eq_single S]
    · simp [eB, RCLike.inner_apply]
    · intro T _ hTS
      simp [eB, hTS]
    · intro h
      exact absurd (Finset.mem_univ S) h
  set S₀ : Finset (Site d.toNat L × Fin 2) := Finset.univ.image fun z => (z, (0 : Fin 2))
  have hψ₀_mem : eB S₀ ∈ K := by
    rw [Submodule.mem_inf]
    constructor
    · intro T hT
      have hTS : T ≠ S₀ := by
        intro heq; subst heq; apply hT; intro x ⟨_, h1⟩
        simp only [S₀, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h1
        rcases h1 with ⟨_, _, h01⟩
        exact absurd h01 (by decide)
      simp [eB, hTS]
    · intro T hT
      have hS0card : S₀.card = Fintype.card (Site d.toNat L) := by
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_univ]
      have hTS : T ≠ S₀ := fun heq => hT (heq ▸ hS0card)
      simp [eB, hTS]
  have hψ₀_norm : ‖eB S₀‖ = 1 := by
    have hsq : ‖eB S₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single S₀]
      · simp [eB]
      · intro T _ hTS
        simp [eB, hTS]
      · intro h
        exact absurd (Finset.mem_univ S₀) h
    nlinarith [norm_nonneg (eB S₀)]
  have hE₁_ne : E₁.Nonempty := ⟨_, eB S₀, hψ₀_mem, hψ₀_norm, rfl⟩
  have hE₂_ne : E₂.Nonempty := by
    obtain ⟨r₁, hr₁⟩ := hE₁_ne
    exact ⟨exchangeJ U * r₁, (hE_rel _).mpr ⟨r₁, hr₁, rfl⟩⟩
  have hE₁_bdd : BddBelow E₁ := by
    refine ⟨-(∑ S : Finset (Site d.toNat L × Fin 2), ‖(-exchangeOp (torusGraph d.toNat L)) (eB S)‖), ?_⟩
    rintro r ⟨ψ, _, hψ1, rfl⟩
    have hdecomp : ψ = ∑ S : Finset (Site d.toNat L × Fin 2), (ψ S) • eB S := by
      ext T
      rw [← heB T (∑ S, (ψ S) • eB S), inner_sum, Finset.sum_eq_single T]
      · rw [inner_smul_right, heB T (eB T)]
        simp [eB]
      · intro S _ hST
        rw [inner_smul_right, heB T (eB S)]
        simp [eB, Ne.symm hST]
      · intro h
        exact absurd (Finset.mem_univ T) h
    have hcoord : ∀ S, ‖ψ S‖ ≤ 1 := by
      intro S
      have hsq : ‖ψ S‖ ^ 2 ≤ 1 := by
        rw [← one_pow 2, ← hψ1, EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (fun T _ => sq_nonneg ‖ψ T‖) (Finset.mem_univ S)
      nlinarith [norm_nonneg (ψ S)]
    have hnorm : ‖(-exchangeOp (torusGraph d.toNat L)) ψ‖ ≤
        ∑ S, ‖(-exchangeOp (torusGraph d.toNat L)) (eB S)‖ := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
      rw [map_smul, norm_smul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcoord S) (norm_nonneg _)
    have h1 : |(⟪ψ, (-exchangeOp (torusGraph d.toNat L)) ψ⟫_ℂ).re| ≤
        ∑ S, ‖(-exchangeOp (torusGraph d.toNat L)) (eB S)‖ := by
      calc |(⟪ψ, (-exchangeOp (torusGraph d.toNat L)) ψ⟫_ℂ).re|
          ≤ ‖⟪ψ, (-exchangeOp (torusGraph d.toNat L)) ψ⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖ψ‖ * ‖(-exchangeOp (torusGraph d.toNat L)) ψ‖ := norm_inner_le_norm _ _
        _ = ‖(-exchangeOp (torusGraph d.toNat L)) ψ‖ := by rw [hψ1, one_mul]
        _ ≤ ∑ S, ‖(-exchangeOp (torusGraph d.toNat L)) (eB S)‖ := hnorm
    exact neg_le_of_abs_le h1
  have hE₂_bdd : BddBelow E₂ := by
    obtain ⟨B, hB⟩ := hE₁_bdd
    refine ⟨exchangeJ U * B, ?_⟩
    intro r hr
    obtain ⟨r₁, hr₁, rfl⟩ := (hE_rel r).mp hr
    exact mul_le_mul_of_nonneg_left (hB hr₁) hJ_pos.le
  have hsInf_eq : sInf E₂ = exchangeJ U * sInf E₁ := by
    apply le_antisymm
    · have h1 : sInf E₂ / exchangeJ U ≤ sInf E₁ := by
        refine le_csInf hE₁_ne fun r₁ hr₁ => ?_
        rw [div_le_iff₀ hJ_pos]
        have := csInf_le hE₂_bdd ((hE_rel (exchangeJ U * r₁)).mpr ⟨r₁, hr₁, rfl⟩)
        linarith
      have h2 := (div_le_iff₀ hJ_pos).mp h1
      linarith
    · refine le_csInf hE₂_ne fun r hr => ?_
      obtain ⟨r₁, hr₁, rfl⟩ := (hE_rel r).mp hr
      exact mul_le_mul_of_nonneg_left (csInf_le hE₁_bdd hr₁) hJ_pos.le
  unfold torusF tJEnergy undopedMax
  rw [hK_eq]
  change sInf E₂ = -(exchangeJ U * -sInf E₁)
  rw [hsInf_eq]
  ring

private lemma exMax_le_undopedMax_torus (d : Dim) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L) :
    HubbardCoexistence.Phys.exMax (torusGraph d.toNat L) ≤ undopedMax (torusGraph d.toNat L) := by
  exact le_of_eq (HubbardCoexistence.Phys.undopedMax_eq (torusGraph d.toNat L)
    (HubbardCoexistence.Phys.torus_bipartite d.toNat L hL.2)).symm

/-- Undoped `t-J` ground energy upper bound `F_0 + a N J ≤ C N J / L` via `torus_exMax`. -/
private lemma torusF_zero_upper (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → 0 < U →
      torusF d L U 0 + exchangeDensity d.toNat * ((torusSites d L : ℝ) * exchangeJ U) ≤
        C * ((torusSites d L : ℝ) * exchangeJ U) / (L : ℝ) := by
  have hd1 : 1 ≤ d.toNat := by cases d <;> decide
  obtain ⟨C, hCpos, hC⟩ := HubbardCoexistence.Phys.torus_exMax d.toNat hd1
  refine ⟨C, hCpos, fun L _ U hL hU => ?_⟩
  have hL3 : 3 ≤ L := by have := hL.1; omega
  have hJ_pos : 0 < exchangeJ U := div_pos (by norm_num) hU
  have hF0 := torusF_zero_eq_neg_mul_undopedMax d L U hU
  have hex := exMax_le_undopedMax_torus d L hL
  have hbd := hC L hL3
  have hdiff : exchangeDensity d.toNat * (L : ℝ) ^ d.toNat -
      HubbardCoexistence.Phys.exMax (torusGraph d.toNat L) ≤
      C * (L : ℝ) ^ d.toNat / (L : ℝ) := by
    have := (abs_le.mp hbd).1
    linarith
  have hN : (torusSites d L : ℝ) = (L : ℝ) ^ d.toNat := by
    unfold torusSites; push_cast; rfl
  rw [hF0, hN]
  have hmul : exchangeJ U * (exchangeDensity d.toNat * (L : ℝ) ^ d.toNat -
      undopedMax (torusGraph d.toNat L)) ≤
      exchangeJ U * (C * (L : ℝ) ^ d.toNat / (L : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ hJ_pos.le
    linarith
  have hlhs : -(exchangeJ U * undopedMax (torusGraph d.toNat L)) +
      exchangeDensity d.toNat * ((L : ℝ) ^ d.toNat * exchangeJ U) =
      exchangeJ U * (exchangeDensity d.toNat * (L : ℝ) ^ d.toNat -
        undopedMax (torusGraph d.toNat L)) := by ring
  have hrhs : C * ((L : ℝ) ^ d.toNat * exchangeJ U) / (L : ℝ) =
      exchangeJ U * (C * (L : ℝ) ^ d.toNat / (L : ℝ)) := by ring
  linarith

private lemma stateExpect_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) :
    stateExpect A 0 = 0 := by
  unfold stateExpect
  simp

private lemma stateExpect_add_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A ρ₁ ρ₂ : Module.End ℂ (Fock ι)) :
    stateExpect A (ρ₁ + ρ₂) = stateExpect A ρ₁ + stateExpect A ρ₂ := by
  unfold stateExpect
  rw [mul_add, map_add, Complex.add_re]

private lemma stateExpect_real_smul_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A ρ : Module.End ℂ (Fock ι)) (r : ℝ) :
    stateExpect A ((r : ℂ) • ρ) = r * stateExpect A ρ := by
  unfold stateExpect
  rw [mul_smul_comm, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]

private lemma stateExpect_sum_real_smul {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (A : Module.End ℂ (Fock ι)) (s : Finset α) (p : α → ℝ) (ρ : α → Module.End ℂ (Fock ι)) :
    stateExpect A (∑ a ∈ s, (p a : ℂ) • ρ a) = ∑ a ∈ s, p a * stateExpect A (ρ a) := by
  induction s using Finset.induction_on with
  | empty => simp [stateExpect_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, stateExpect_add_right,
        stateExpect_real_smul_right, ih]

private lemma basisProb_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    basisProb (0 : Module.End ℂ (Fock ι)) S = 0 := by
  unfold basisProb
  simp

private lemma basisProb_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ₁ ρ₂ : Module.End ℂ (Fock ι)) (S : Finset ι) :
    basisProb (ρ₁ + ρ₂) S = basisProb ρ₁ S + basisProb ρ₂ S := by
  unfold basisProb
  rw [LinearMap.add_apply, inner_add_right, Complex.add_re]

private lemma basisProb_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (ρ : Module.End ℂ (Fock ι)) (S : Finset ι) :
    basisProb ((r : ℂ) • ρ) S = r * basisProb ρ S := by
  unfold basisProb
  rw [LinearMap.smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]

private lemma basisProb_sum_real_smul {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (s : Finset α) (p : α → ℝ) (ρ : α → Module.End ℂ (Fock ι)) (S : Finset ι) :
    basisProb (∑ a ∈ s, (p a : ℂ) • ρ a) S = ∑ a ∈ s, p a * basisProb (ρ a) S := by
  induction s using Finset.induction_on with
  | empty => simp [basisProb_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, basisProb_add, basisProb_real_smul, ih]

private lemma holeSetProb_sum_real_smul {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (s : Finset α) (p : α → ℝ) (ρ : α → Module.End ℂ (Fock (V × Fin 2))) (X : Finset V) :
    holeSetProb (∑ a ∈ s, (p a : ℂ) • ρ a) X = ∑ a ∈ s, p a * holeSetProb (ρ a) X := by
  unfold holeSetProb
  simp_rw [basisProb_sum_real_smul]
  have hite : ∀ S : Finset (V × Fin 2),
      (if (Finset.univ.filter fun y : V => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) = X
        then ∑ a ∈ s, p a * basisProb (ρ a) S else 0) =
      ∑ a ∈ s, p a * (if (Finset.univ.filter fun y : V => (y, (0 : Fin 2)) ∉ S ∧ (y, (1 : Fin 2)) ∉ S) = X
        then basisProb (ρ a) S else 0) := by
    intro S
    split_ifs
    · rfl
    · simp
  simp_rw [hite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]

private lemma sum_mul_sqrt_le {α : Type*} (s : Finset α) (p f : α → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hp1 : ∑ a ∈ s, p a = 1) (hf : ∀ a ∈ s, 0 ≤ f a) :
    ∑ a ∈ s, p a * Real.sqrt (f a) ≤ Real.sqrt (∑ a ∈ s, p a * f a) := by
  have hnn : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, p a * p b * (Real.sqrt (f a) - Real.sqrt (f b)) ^ 2 :=
    Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb =>
      mul_nonneg (mul_nonneg (hp a ha) (hp b hb)) (sq_nonneg _)
  have hexp : ∑ a ∈ s, ∑ b ∈ s, p a * p b * (Real.sqrt (f a) - Real.sqrt (f b)) ^ 2 =
      2 * (∑ a ∈ s, p a) * (∑ a ∈ s, p a * f a) -
        2 * (∑ a ∈ s, p a * Real.sqrt (f a)) ^ 2 := by
    have hterm : ∀ a ∈ s, ∀ b ∈ s,
        p a * p b * (Real.sqrt (f a) - Real.sqrt (f b)) ^ 2 =
          (p a * f a) * p b + p a * (p b * f b) -
            2 * ((p a * Real.sqrt (f a)) * (p b * Real.sqrt (f b))) := by
      intro a ha b hb
      have hsqa : Real.sqrt (f a) ^ 2 = f a := Real.sq_sqrt (hf a ha)
      have hsqb : Real.sqrt (f b) ^ 2 = f b := Real.sq_sqrt (hf b hb)
      calc p a * p b * (Real.sqrt (f a) - Real.sqrt (f b)) ^ 2
          = p a * p b * Real.sqrt (f a) ^ 2 + p a * p b * Real.sqrt (f b) ^ 2 -
              2 * ((p a * Real.sqrt (f a)) * (p b * Real.sqrt (f b))) := by ring
        _ = (p a * f a) * p b + p a * (p b * f b) -
              2 * ((p a * Real.sqrt (f a)) * (p b * Real.sqrt (f b))) := by rw [hsqa, hsqb]; ring
    have hsum1 : ∑ a ∈ s, ∑ b ∈ s, p a * p b * (Real.sqrt (f a) - Real.sqrt (f b)) ^ 2 =
        ∑ a ∈ s, ∑ b ∈ s, ((p a * f a) * p b + p a * (p b * f b) -
          2 * ((p a * Real.sqrt (f a)) * (p b * Real.sqrt (f b)))) :=
      Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb
    rw [hsum1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hp1, mul_one] at hexp
  have hsq : (∑ a ∈ s, p a * Real.sqrt (f a)) ^ 2 ≤ ∑ a ∈ s, p a * f a := by linarith
  exact Real.le_sqrt_of_sq_le hsq

private lemma density_spectral_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Submodule ℂ (Fock ι)} {ρ : Module.End ℂ (Fock ι)}
    (hpos : ρ.IsPositive) (htr : LinearMap.trace ℂ (Fock ι) ρ = 1)
    (hrange : LinearMap.range ρ ≤ K) :
    ∃ (k : ℕ) (p : Fin k → ℝ) (ψ : Fin k → Fock ι),
      (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧
      (∀ a, ‖ψ a‖ = 1 ∧ ψ a ∈ K) ∧
      ρ = ∑ a, (p a : ℂ) • HubbardCoexistence.Phys.pureOp (ψ a) := by
  have hsym : ρ.IsSymmetric := hpos.isSymmetric
  set n := Module.finrank ℂ (Fock ι) with hn
  set b : OrthonormalBasis (Fin n) ℂ (Fock ι) := hsym.eigenvectorBasis hn.symm
  set w : Fin n → ℝ := hsym.eigenvalues hn.symm
  have hb : ∀ i, ρ (b i) = (w i : ℂ) • b i := fun i => hsym.apply_eigenvectorBasis hn.symm i
  have hb1 : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hw : ∀ i, 0 ≤ w i := fun i => hpos.nonneg_eigenvalues hn.symm i
  have hpure_apply : ∀ (φ χ : Fock ι),
      HubbardCoexistence.Phys.pureOp φ χ = ⟪φ, χ⟫_ℂ • φ := fun _ _ => rfl
  have hdec : ρ = ∑ i, (w i : ℂ) • HubbardCoexistence.Phys.pureOp (b i) := by
    refine b.toBasis.ext fun j => ?_
    rw [OrthonormalBasis.coe_toBasis, hb, LinearMap.sum_apply, Finset.sum_eq_single j]
    · rw [LinearMap.smul_apply, hpure_apply, inner_self_eq_norm_sq_to_K, hb1]
      simp
    · intro i _ hij
      rw [LinearMap.smul_apply, hpure_apply, b.orthonormal.2 hij, zero_smul, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have htr_pure : ∀ φ : Fock ι,
      LinearMap.trace ℂ (Fock ι) (HubbardCoexistence.Phys.pureOp φ) = ⟪φ, φ⟫_ℂ := by
    intro φ
    have h : HubbardCoexistence.Phys.pureOp φ = (innerₛₗ ℂ φ).smulRight φ := by
      ext1 χ
      simp [HubbardCoexistence.Phys.pureOp]
    rw [h, LinearMap.trace_smulRight]
    simp
  have hsum : ∑ i, w i = 1 := by
    have h1 : LinearMap.trace ℂ (Fock ι) ρ = ∑ i, (w i : ℂ) := by
      conv_lhs => rw [hdec]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, htr_pure, inner_self_eq_norm_sq_to_K, hb1]
      simp
    rw [htr] at h1
    have h2 : ((∑ i, w i : ℝ) : ℂ) = (1 : ℂ) := by
      push_cast
      exact h1.symm
    exact_mod_cast h2
  have hmem : ∀ i, 0 < w i → b i ∈ K := by
    intro i hi
    refine hrange ⟨((w i : ℂ))⁻¹ • b i, ?_⟩
    rw [map_smul, hb, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hi.ne'), one_smul]
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < w i := by
    by_contra h
    push_neg at h
    have h0 : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hw i)
    linarith
  refine ⟨n, w, fun i => if 0 < w i then b i else b i₀, hw, hsum, ?_, ?_⟩
  · intro a
    dsimp only
    split_ifs with ha
    · exact ⟨hb1 a, hmem a ha⟩
    · exact ⟨hb1 i₀, hmem i₀ hi₀⟩
  · rw [hdec]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    split_ifs with ha
    · rfl
    · have hwa : w a = 0 := le_antisymm (not_lt.mp ha) (hw a)
      simp [hwa]

private lemma fock_sub_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ χ : Fock ι) (T : Finset ι) : (ψ - χ) T = ψ T - χ T := by
  let eT : Fock ι := WithLp.toLp 2 fun S => if S = T then (1 : ℂ) else 0
  have heT : ∀ φ : Fock ι, ⟪eT, φ⟫_ℂ = φ T := by
    intro φ
    rw [PiLp.inner_apply, Finset.sum_eq_single T]
    · simp [eT, RCLike.inner_apply]
    · intro S _ hST
      simp [eT, hST]
    · intro h
      exact absurd (Finset.mem_univ T) h
  rw [← heT, inner_sub_right, heT, heT]

private lemma fock_smul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (ψ : Fock ι) (T : Finset ι) : (c • ψ) T = c * ψ T := by
  let eT : Fock ι := WithLp.toLp 2 fun S => if S = T then (1 : ℂ) else 0
  have heT : ∀ φ : Fock ι, ⟪eT, φ⟫_ℂ = φ T := by
    intro φ
    rw [PiLp.inner_apply, Finset.sum_eq_single T]
    · simp [eT, RCLike.inner_apply]
    · intro S _ hST
      simp [eT, hST]
    · intro h
      exact absurd (Finset.mem_univ T) h
  rw [← heT, inner_smul_right, heT]

private lemma stateExpect_pureOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) (φ : Fock ι) :
    stateExpect A (HubbardCoexistence.Phys.pureOp φ) = (⟪φ, A φ⟫_ℂ).re := by
  unfold stateExpect
  have h : A * HubbardCoexistence.Phys.pureOp φ = (innerₛₗ ℂ φ).smulRight (A φ) := by
    ext1 χ
    change A (⟪φ, χ⟫_ℂ • φ) = ⟪φ, χ⟫_ℂ • A φ
    exact map_smul A _ _
  rw [h, LinearMap.trace_smulRight]
  simp

private lemma emptyOp_apply {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (ψ : Fock (V × Fin 2)) (T : Finset (V × Fin 2)) :
    (emptyOp x ψ) T = if (x, (0 : Fin 2)) ∉ T ∧ (x, (1 : Fin 2)) ∉ T then ψ T else 0 := by
  unfold emptyOp
  rw [Module.End.mul_apply, LinearMap.sub_apply, fock_sub_apply]
  change (((1 : Module.End ℂ (Fock (V × Fin 2))) -
        create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2))) ψ) T -
      ((create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2)))
        (((1 : Module.End ℂ (Fock (V × Fin 2))) -
          create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2))) ψ)) T = _
  rw [HubbardCoexistence.Phys.create_annihilate_self_apply, LinearMap.sub_apply, fock_sub_apply]
  have hone : (1 : Module.End ℂ (Fock (V × Fin 2))) ψ = ψ := rfl
  rw [hone, HubbardCoexistence.Phys.create_annihilate_self_apply]
  by_cases h0 : (x, (0 : Fin 2)) ∈ T <;> by_cases h1 : (x, (1 : Fin 2)) ∈ T <;> simp [h0, h1]

private lemma stateExpect_emptyOp_pureOp {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (ψ : Fock (V × Fin 2)) :
    stateExpect (emptyOp x) (HubbardCoexistence.Phys.pureOp ψ) =
      ∑ S : Finset (V × Fin 2),
        if (x, (0 : Fin 2)) ∉ S ∧ (x, (1 : Fin 2)) ∉ S then ‖ψ S‖ ^ 2 else 0 := by
  rw [stateExpect_pureOp, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [emptyOp_apply]
  split_ifs
  · have h2 : ⟪ψ S, ψ S⟫_ℂ = ((‖ψ S‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [h2, Complex.ofReal_re]
  · simp

private lemma stateExpect_emptyOp_pureOp_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (ψ : Fock (V × Fin 2)) :
    0 ≤ stateExpect (emptyOp x) (HubbardCoexistence.Phys.pureOp ψ) := by
  rw [stateExpect_emptyOp_pureOp]
  exact Finset.sum_nonneg fun S _ => by split_ifs <;> positivity

private lemma spinOp_eval {V : Type*} [Fintype V] [DecidableEq V]
    (a : Fin 3) (x : V) (ψ : Fock (V × Fin 2)) (T : Finset (V × Fin 2)) :
    (spinOp a x ψ) T =
      ∑ σ : Fin 2, ∑ τ : Fin 2, (pauli a σ τ / 2) *
        if (x, σ) ∈ T then
          (jwSign (x, σ) (T.erase (x, σ)) : ℂ) *
            (if (x, τ) ∈ T.erase (x, σ) then 0
             else (jwSign (x, τ) (T.erase (x, σ)) : ℂ) * ψ (insert (x, τ) (T.erase (x, σ))))
        else 0 := by
  unfold spinOp
  rw [HubbardCoexistence.Phys.end_sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [HubbardCoexistence.Phys.end_sum_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [LinearMap.smul_apply, fock_smul_apply, Module.End.mul_apply,
      HubbardCoexistence.Phys.create_apply, HubbardCoexistence.Phys.annihilate_apply]

private lemma spinOp_mem_projected {V : Type*} [Fintype V] [DecidableEq V]
    (a : Fin 3) (x : V) {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) :
    spinOp a x ψ ∈ projectedSpace V := by
  intro T hT
  rw [spinOp_eval]
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_
  split_ifs with hσ hτ
  · simp
  · have hbad : ¬NoDouble (insert (x, τ) (T.erase (x, σ))) := by
      intro hnd
      apply hT
      intro z ⟨hz0, hz1⟩
      by_cases hzx : z = x
      · subst hzx
        have hστ : σ = τ := by
          by_contra hne
          have hτT : (z, τ) ∈ T := match τ with | 0 => hz0 | 1 => hz1
          have hmem : (z, τ) ∈ T.erase (z, σ) := Finset.mem_erase.mpr
            ⟨fun h => hne (Prod.mk.inj h).2.symm, hτT⟩
          exact hτ hmem
        subst hστ
        rw [Finset.insert_erase hσ] at hnd
        exact hnd z ⟨hz0, hz1⟩
      · have h0 : (z, (0 : Fin 2)) ∈ insert (x, τ) (T.erase (x, σ)) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hzx (Prod.mk.inj h).1, hz0⟩)
        have h1 : (z, (1 : Fin 2)) ∈ insert (x, τ) (T.erase (x, σ)) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hzx (Prod.mk.inj h).1, hz1⟩)
        exact hnd z ⟨h0, h1⟩
    rw [hψ _ hbad]
    simp
  · simp

private lemma spinOp_eval_of_empty {V : Type*} [Fintype V] [DecidableEq V]
    (a : Fin 3) (x : V) (ψ : Fock (V × Fin 2)) {T : Finset (V × Fin 2)}
    (h0 : (x, (0 : Fin 2)) ∉ T) (h1 : (x, (1 : Fin 2)) ∉ T) :
    (spinOp a x ψ) T = 0 := by
  rw [spinOp_eval]
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_
  have hnot : (x, σ) ∉ T := match σ with | 0 => h0 | 1 => h1
  simp [hnot]

private lemma spinOp_eval_of_single_zero {V : Type*} [Fintype V] [DecidableEq V]
    (a : Fin 3) (x : V) (ψ : Fock (V × Fin 2)) {T : Finset (V × Fin 2)}
    (h0 : (x, (0 : Fin 2)) ∈ T) (h1 : (x, (1 : Fin 2)) ∉ T) :
    (spinOp a x ψ) T =
      (pauli a 0 0 / 2) * ψ T +
        (pauli a 0 1 / 2) *
          ((jwSign (x, (0 : Fin 2)) (T.erase (x, (0 : Fin 2))) : ℂ) *
            (jwSign (x, (1 : Fin 2)) (T.erase (x, (0 : Fin 2))) : ℂ)) *
          ψ (insert (x, (1 : Fin 2)) (T.erase (x, (0 : Fin 2)))) := by
  rw [spinOp_eval, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h0e : (x, (0 : Fin 2)) ∉ T.erase (x, (0 : Fin 2)) := fun hm => (Finset.mem_erase.mp hm).1 rfl
  have h1e : (x, (1 : Fin 2)) ∉ T.erase (x, (0 : Fin 2)) := fun hm => h1 (Finset.mem_erase.mp hm).2
  have hjw0 : (jwSign (x, (0 : Fin 2)) (T.erase (x, (0 : Fin 2))) : ℂ) *
      (jwSign (x, (0 : Fin 2)) (T.erase (x, (0 : Fin 2))) : ℂ) = 1 := by
    exact_mod_cast HubbardCoexistence.Phys.jwSign_mul_self (x, (0 : Fin 2)) (T.erase (x, (0 : Fin 2)))
  have hterm0 : (jwSign (x, (0 : Fin 2)) (T.erase (x, (0 : Fin 2))) : ℂ) *
      ((jwSign (x, (0 : Fin 2)) (T.erase (x, (0 : Fin 2))) : ℂ) * ψ T) = ψ T := by
    rw [← mul_assoc, hjw0, one_mul]
  simp only [h0, h1, h0e, h1e, Finset.insert_erase h0, ↓reduceIte, mul_zero, add_zero]
  rw [hterm0]
  ring

private lemma spinOp_eval_of_single_one {V : Type*} [Fintype V] [DecidableEq V]
    (a : Fin 3) (x : V) (ψ : Fock (V × Fin 2)) {T : Finset (V × Fin 2)}
    (h0 : (x, (0 : Fin 2)) ∉ T) (h1 : (x, (1 : Fin 2)) ∈ T) :
    (spinOp a x ψ) T =
      (pauli a 1 0 / 2) *
          ((jwSign (x, (1 : Fin 2)) (T.erase (x, (1 : Fin 2))) : ℂ) *
            (jwSign (x, (0 : Fin 2)) (T.erase (x, (1 : Fin 2))) : ℂ)) *
          ψ (insert (x, (0 : Fin 2)) (T.erase (x, (1 : Fin 2)))) +
        (pauli a 1 1 / 2) * ψ T := by
  rw [spinOp_eval, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h1e : (x, (1 : Fin 2)) ∉ T.erase (x, (1 : Fin 2)) := fun hm => (Finset.mem_erase.mp hm).1 rfl
  have h0e : (x, (0 : Fin 2)) ∉ T.erase (x, (1 : Fin 2)) := fun hm => h0 (Finset.mem_erase.mp hm).2
  have hjw1 : (jwSign (x, (1 : Fin 2)) (T.erase (x, (1 : Fin 2))) : ℂ) *
      (jwSign (x, (1 : Fin 2)) (T.erase (x, (1 : Fin 2))) : ℂ) = 1 := by
    exact_mod_cast HubbardCoexistence.Phys.jwSign_mul_self (x, (1 : Fin 2)) (T.erase (x, (1 : Fin 2)))
  have hterm1 : (jwSign (x, (1 : Fin 2)) (T.erase (x, (1 : Fin 2))) : ℂ) *
      ((jwSign (x, (1 : Fin 2)) (T.erase (x, (1 : Fin 2))) : ℂ) * ψ T) = ψ T := by
    rw [← mul_assoc, hjw1, one_mul]
  simp only [h0, h1, h0e, h1e, Finset.insert_erase h1, ↓reduceIte, mul_zero, zero_add]
  rw [hterm1]
  ring

private lemma spinDotOp_diag_on_projected {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) :
    spinDotOp x x ψ = ((3 / 4 : ℝ) : ℂ) • (ψ - emptyOp x ψ) := by
  have hp0 : pauli 0 0 0 = 0 ∧ pauli 0 0 1 = 1 ∧ pauli 0 1 0 = 1 ∧ pauli 0 1 1 = 0 := by simp [pauli]
  have hp1 : pauli 1 0 0 = 0 ∧ pauli 1 0 1 = -Complex.I ∧ pauli 1 1 0 = Complex.I ∧ pauli 1 1 1 = 0 := by simp [pauli]
  have hp2 : pauli 2 0 0 = 1 ∧ pauli 2 0 1 = 0 ∧ pauli 2 1 0 = 0 ∧ pauli 2 1 1 = -1 := by simp [pauli]
  ext T
  rw [fock_smul_apply, fock_sub_apply, emptyOp_apply]
  unfold spinDotOp
  rw [HubbardCoexistence.Phys.end_sum_apply]
  by_cases hnd : NoDouble T
  · by_cases h0 : (x, (0 : Fin 2)) ∈ T
    · have h1 : (x, (1 : Fin 2)) ∉ T := fun h1 => hnd x ⟨h0, h1⟩
      set S := T.erase (x, (0 : Fin 2))
      set T' := insert (x, (1 : Fin 2)) S
      set s0 : ℂ := (jwSign (x, (0 : Fin 2)) S : ℂ)
      set s1 : ℂ := (jwSign (x, (1 : Fin 2)) S : ℂ)
      have h01 : (x, (0 : Fin 2)) ≠ (x, (1 : Fin 2)) := fun h => absurd (Prod.mk.inj h).2 (by decide)
      have h1T' : (x, (1 : Fin 2)) ∈ T' := Finset.mem_insert_self _ _
      have h0T' : (x, (0 : Fin 2)) ∉ T' := by
        intro hm
        rcases Finset.mem_insert.mp hm with heq | hmem
        · exact h01 heq
        · exact (Finset.mem_erase.mp hmem).1 rfl
      have h1S : (x, (1 : Fin 2)) ∉ S := fun hm => h1 (Finset.mem_erase.mp hm).2
      have hT'e : T'.erase (x, (1 : Fin 2)) = S := Finset.erase_insert h1S
      have hins0 : insert (x, (0 : Fin 2)) S = T := Finset.insert_erase h0
      have hjw0 : s0 * s0 = 1 := by
        change (jwSign (x, (0 : Fin 2)) S : ℂ) * (jwSign (x, (0 : Fin 2)) S : ℂ) = 1
        rw [← Complex.ofReal_mul, HubbardCoexistence.Phys.jwSign_mul_self, Complex.ofReal_one]
      have hjw1 : s1 * s1 = 1 := by
        change (jwSign (x, (1 : Fin 2)) S : ℂ) * (jwSign (x, (1 : Fin 2)) S : ℂ) = 1
        rw [← Complex.ofReal_mul, HubbardCoexistence.Phys.jwSign_mul_self, Complex.ofReal_one]
      have hss : (s0 * s1) * (s1 * s0) = 1 := by
        calc (s0 * s1) * (s1 * s0) = (s0 * s0) * (s1 * s1) := by ring
          _ = 1 := by rw [hjw0, hjw1, mul_one]
      have hterm : ∀ a : Fin 3,
          ((spinOp a x * spinOp a x) ψ) T =
            (pauli a 0 0 / 2) * ((pauli a 0 0 / 2) * ψ T + (pauli a 0 1 / 2) * (s0 * s1) * ψ T') +
            (pauli a 0 1 / 2) * (s0 * s1) *
              ((pauli a 1 0 / 2) * (s1 * s0) * ψ T + (pauli a 1 1 / 2) * ψ T') := fun a => by
        rw [Module.End.mul_apply, spinOp_eval_of_single_zero a x (spinOp a x ψ) h0 h1,
            spinOp_eval_of_single_zero a x ψ h0 h1, spinOp_eval_of_single_one a x ψ h0T' h1T',
            hT'e, hins0]
      have ha0 : ((spinOp 0 x * spinOp 0 x) ψ) T = (1 / 4 : ℂ) * ψ T := by
        rw [hterm 0, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2]
        calc (0 / 2) * ((0 / 2) * ψ T + (1 / 2) * (s0 * s1) * ψ T') +
              (1 / 2) * (s0 * s1) * ((1 / 2) * (s1 * s0) * ψ T + (0 / 2) * ψ T')
            = (1 / 4 : ℂ) * ((s0 * s1) * (s1 * s0)) * ψ T := by ring
          _ = (1 / 4 : ℂ) * ψ T := by rw [hss, mul_one]
      have ha1 : ((spinOp 1 x * spinOp 1 x) ψ) T = (1 / 4 : ℂ) * ψ T := by
        rw [hterm 1, hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2]
        calc (0 / 2) * ((0 / 2) * ψ T + (-Complex.I / 2) * (s0 * s1) * ψ T') +
              (-Complex.I / 2) * (s0 * s1) * ((Complex.I / 2) * (s1 * s0) * ψ T + (0 / 2) * ψ T')
            = -(Complex.I * Complex.I) / 4 * ((s0 * s1) * (s1 * s0)) * ψ T := by ring
          _ = (1 / 4 : ℂ) * ψ T := by rw [Complex.I_mul_I, hss]; ring
      have ha2 : ((spinOp 2 x * spinOp 2 x) ψ) T = (1 / 4 : ℂ) * ψ T := by
        rw [hterm 2, hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2]; ring
      have hne_emp : ¬((x, (0 : Fin 2)) ∉ T ∧ (x, (1 : Fin 2)) ∉ T) := fun h => h.1 h0
      rw [Fin.sum_univ_three, ha0, ha1, ha2, if_neg hne_emp, sub_zero]
      push_cast; ring
    · by_cases h1 : (x, (1 : Fin 2)) ∈ T
      · set S := T.erase (x, (1 : Fin 2))
        set T' := insert (x, (0 : Fin 2)) S
        set s0 : ℂ := (jwSign (x, (0 : Fin 2)) S : ℂ)
        set s1 : ℂ := (jwSign (x, (1 : Fin 2)) S : ℂ)
        have h10 : (x, (1 : Fin 2)) ≠ (x, (0 : Fin 2)) := fun h => absurd (Prod.mk.inj h).2 (by decide)
        have h0T' : (x, (0 : Fin 2)) ∈ T' := Finset.mem_insert_self _ _
        have h1T' : (x, (1 : Fin 2)) ∉ T' := by
          intro hm
          rcases Finset.mem_insert.mp hm with heq | hmem
          · exact h10 heq
          · exact (Finset.mem_erase.mp hmem).1 rfl
        have h0S : (x, (0 : Fin 2)) ∉ S := fun hm => h0 (Finset.mem_erase.mp hm).2
        have hT'e : T'.erase (x, (0 : Fin 2)) = S := Finset.erase_insert h0S
        have hins1 : insert (x, (1 : Fin 2)) S = T := Finset.insert_erase h1
        have hjw0 : s0 * s0 = 1 := by
          change (jwSign (x, (0 : Fin 2)) S : ℂ) * (jwSign (x, (0 : Fin 2)) S : ℂ) = 1
          rw [← Complex.ofReal_mul, HubbardCoexistence.Phys.jwSign_mul_self, Complex.ofReal_one]
        have hjw1 : s1 * s1 = 1 := by
          change (jwSign (x, (1 : Fin 2)) S : ℂ) * (jwSign (x, (1 : Fin 2)) S : ℂ) = 1
          rw [← Complex.ofReal_mul, HubbardCoexistence.Phys.jwSign_mul_self, Complex.ofReal_one]
        have hss : (s1 * s0) * (s0 * s1) = 1 := by
          calc (s1 * s0) * (s0 * s1) = (s0 * s0) * (s1 * s1) := by ring
            _ = 1 := by rw [hjw0, hjw1, mul_one]
        have hterm : ∀ a : Fin 3,
            ((spinOp a x * spinOp a x) ψ) T =
              (pauli a 1 0 / 2) * (s1 * s0) *
                ((pauli a 0 0 / 2) * ψ T' + (pauli a 0 1 / 2) * (s0 * s1) * ψ T) +
              (pauli a 1 1 / 2) *
                ((pauli a 1 0 / 2) * (s1 * s0) * ψ T' + (pauli a 1 1 / 2) * ψ T) := fun a => by
          rw [Module.End.mul_apply, spinOp_eval_of_single_one a x (spinOp a x ψ) h0 h1,
              spinOp_eval_of_single_zero a x ψ h0T' h1T', spinOp_eval_of_single_one a x ψ h0 h1,
              hT'e, hins1]
        have ha0 : ((spinOp 0 x * spinOp 0 x) ψ) T = (1 / 4 : ℂ) * ψ T := by
          rw [hterm 0, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2]
          calc (1 / 2) * (s1 * s0) * ((0 / 2) * ψ T' + (1 / 2) * (s0 * s1) * ψ T) +
                (0 / 2) * ((1 / 2) * (s1 * s0) * ψ T' + (0 / 2) * ψ T)
              = (1 / 4 : ℂ) * ((s1 * s0) * (s0 * s1)) * ψ T := by ring
            _ = (1 / 4 : ℂ) * ψ T := by rw [hss, mul_one]
        have ha1 : ((spinOp 1 x * spinOp 1 x) ψ) T = (1 / 4 : ℂ) * ψ T := by
          rw [hterm 1, hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2]
          calc (Complex.I / 2) * (s1 * s0) * ((0 / 2) * ψ T' + (-Complex.I / 2) * (s0 * s1) * ψ T) +
                (0 / 2) * ((Complex.I / 2) * (s1 * s0) * ψ T' + (0 / 2) * ψ T)
              = -(Complex.I * Complex.I) / 4 * ((s1 * s0) * (s0 * s1)) * ψ T := by ring
            _ = (1 / 4 : ℂ) * ψ T := by rw [Complex.I_mul_I, hss]; ring
        have ha2 : ((spinOp 2 x * spinOp 2 x) ψ) T = (1 / 4 : ℂ) * ψ T := by
          rw [hterm 2, hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2]; ring
        have hne_emp : ¬((x, (0 : Fin 2)) ∉ T ∧ (x, (1 : Fin 2)) ∉ T) := fun h => h.2 h1
        rw [Fin.sum_univ_three, ha0, ha1, ha2, if_neg hne_emp, sub_zero]
        push_cast; ring
      · have hlhs : ∑ a : Fin 3, ((spinOp a x * spinOp a x) ψ) T = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [Module.End.mul_apply]
          exact spinOp_eval_of_empty a x (spinOp a x ψ) h0 h1
        rw [hlhs, if_pos ⟨h0, h1⟩, sub_self, mul_zero]
  · have hzero : ψ T = 0 := hψ T hnd
    have hlhs : ∑ a : Fin 3, ((spinOp a x * spinOp a x) ψ) T = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Module.End.mul_apply]
      exact spinOp_mem_projected a x (spinOp_mem_projected a x hψ) T hnd
    rw [hlhs, hzero]
    simp

private lemma stateExpect_spinDotOp_diag {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) {ψ : Fock (V × Fin 2)} (hψ1 : ‖ψ‖ = 1) (hψ : ψ ∈ projectedSpace V) :
    stateExpect (spinDotOp x x) (HubbardCoexistence.Phys.pureOp ψ) =
      (3 / 4 : ℝ) * (1 - stateExpect (emptyOp x) (HubbardCoexistence.Phys.pureOp ψ)) := by
  have hnorm : ⟪ψ, ψ⟫_ℂ = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hψ1]
    simp
  rw [stateExpect_pureOp, spinDotOp_diag_on_projected x hψ, inner_smul_right,
      inner_sub_right, hnorm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re, Complex.one_re, ← stateExpect_pureOp]

private lemma exists_global_vacancyGauge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hb : HubbardCoexistence.Phys.Bipartite G) :
    ∃ g : HubbardCoexistence.Phys.TJConf V → ℝ,
      HubbardCoexistence.Phys.IsVacancyGauge G g ∧
      (∀ x y η σ τ, x ≠ y → η x = some τ → η y = some σ → τ ≠ σ →
        HubbardCoexistence.Phys.hopAmp (HubbardCoexistence.Phys.stdSign (V × Fin 2))
          (y, τ) (x, τ)
          (HubbardCoexistence.Phys.hopTo (x, σ) (y, σ) (HubbardCoexistence.Phys.emb η)) *
        HubbardCoexistence.Phys.hopAmp (HubbardCoexistence.Phys.stdSign (V × Fin 2))
          (x, σ) (y, σ) (HubbardCoexistence.Phys.emb η) =
        -(g (HubbardCoexistence.Phys.swapAt x y η) * g η)) := by
  open HubbardCoexistence.Phys in
  obtain ⟨ε, hε⟩ := hb
  set s := stdSign (V × Fin 2)
  set s' := stdSign V
  obtain ⟨gF, hgF, hhop⟩ := exists_hopGauge (liftSign s') s
  let w : V → ℝ := fun z => colSign s' z * colourSign ε z
  have hw : ∀ z, w z * w z = 1 := fun z => by
    linear_combination (colourSign ε z * colourSign ε z) * colSign_mul_self s' z +
      colourSign_mul_self ε z
  let gV : Finset V → ℝ := fun T => ∏ z ∈ T, w z
  have hgV : ∀ T, gV T * gV T = 1 := fun T => prod_mul_self_eq_one T w hw
  let g : TJConf V → ℝ := fun η => gF (emb η) * gV (holes η)
  have hg_sq : ∀ η, g η * g η = 1 := fun η => by
    dsimp only [g]
    linear_combination (gV (holes η) * gV (holes η)) * hgF (emb η) + hgV (holes η)
  have hg_hop : ∀ x y η σ, G.Adj x y → η x = none → η y = some σ →
      hopAmp s (x, σ) (y, σ) (emb η) = g (swapAt x y η) * g η * holeSign s' x y η := by
    intro x y η σ hadj hx hy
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
    have h4 : hopAmp s' x y (holes η)ᶜ =
        gV (holes (swapAt x y η)) * gV (holes η) * holeSign s' x y η := by
      have h5 := colourSign_mul_of_ne (hε x y hadj)
      rw [h1]
      change _ = colSign s' y * colourSign ε y * (colSign s' x * colourSign ε x) * _
      linear_combination (-hopAmp s' x y (holes η)ᶜ) * h3 + holeSign s' x y η * h2 -
        (holeSign s' x y η * colSign s' y * colSign s' x) * h5
    change _ = gF (emb (swapAt x y η)) * gV (holes (swapAt x y η)) * (gF (emb η) * gV (holes η)) * _
    rw [hhop _ _ _ hyS hxS, hopAmp_liftSign s' hx hy, emb_swapAt_hop hx hy, h4]
    ring
  have hg_ex : ∀ x y η σ τ, x ≠ y → η x = some τ → η y = some σ → τ ≠ σ →
      hopAmp s (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)) * hopAmp s (x, σ) (y, σ) (emb η) =
        -(g (swapAt x y η) * g η) := by
    intro x y η σ τ hxy hx hy hτσ
    have hxS : (x, σ) ∉ emb η := by simpa [mem_emb, hx] using hτσ
    have hyS : (y, σ) ∈ emb η := by simp [mem_emb, hy]
    have hxS' : (x, τ) ∈ hopTo (x, σ) (y, σ) (emb η) := by
      simp [hopTo, mem_emb, hx, hxy]
    have hyS' : (y, τ) ∉ hopTo (x, σ) (y, σ) (emb η) := by
      simp [hopTo, mem_emb, hy, hxy.symm, hτσ, hτσ.symm]
    have h1 := hopAmp_liftSign_exchange s' hxy hx hy hτσ
    change _ = -(gF (emb (swapAt x y η)) * gV (holes (swapAt x y η)) * (gF (emb η) * gV (holes η)))
    rw [hhop _ _ _ hyS hxS, hhop _ _ _ hxS' hyS', emb_swapAt_exchange hxy hx hy hτσ,
      holes_swapAt_exchange (by simp [hx]) (by simp [hy])]
    have h2 := hgF (hopTo (x, σ) (y, σ) (emb η))
    have h3 := hgV (holes η)
    set A := gF (hopTo (y, τ) (x, τ) (hopTo (x, σ) (y, σ) (emb η)))
    set B := gF (hopTo (x, σ) (y, σ) (emb η))
    set C := gF (emb η)
    linear_combination (A * C * (B * B)) * h1 - (A * C) * h2 + (A * C) * h3
  exact ⟨g, ⟨hg_sq, hg_hop, fun x y η σ τ hadj => hg_ex x y η σ τ (G.ne_of_adj hadj)⟩, hg_ex⟩

private lemma exchange_term_any {V : Type*} [Fintype V] [DecidableEq V]
    {g : HubbardCoexistence.Phys.TJConf V → ℝ}
    (hg_sq : ∀ η, g η * g η = 1)
    (hg_ex : ∀ x y η σ τ, x ≠ y → η x = some τ → η y = some σ → τ ≠ σ →
      HubbardCoexistence.Phys.hopAmp (HubbardCoexistence.Phys.stdSign (V × Fin 2))
        (y, τ) (x, τ)
        (HubbardCoexistence.Phys.hopTo (x, σ) (y, σ) (HubbardCoexistence.Phys.emb η)) *
      HubbardCoexistence.Phys.hopAmp (HubbardCoexistence.Phys.stdSign (V × Fin 2))
        (x, σ) (y, σ) (HubbardCoexistence.Phys.emb η) =
      -(g (HubbardCoexistence.Phys.swapAt x y η) * g η))
    (ψ : Fock (V × Fin 2)) {x y : V} (hxy : x ≠ y)
    (η' : HubbardCoexistence.Phys.TJConf V) (σ τ : Fin 2) :
    ((create (x, σ) * annihilate (x, τ)) * (create (y, τ) * annihilate (y, σ))) ψ
        (HubbardCoexistence.Phys.emb η') =
      if η' x = some σ ∧ η' y = some τ then
        ((g η' * g (HubbardCoexistence.Phys.swapAt x y η') : ℝ) : ℂ) *
          ψ (HubbardCoexistence.Phys.emb (HubbardCoexistence.Phys.swapAt x y η'))
      else 0 := by
  open HubbardCoexistence.Phys in
  rw [Module.End.mul_apply]
  by_cases hστ : σ = τ
  · subst hστ
    rw [create_annihilate_self_apply, create_annihilate_self_apply]
    simp only [mem_emb]
    by_cases hx : η' x = some σ
    · by_cases hy : η' y = some σ
      · have hsw : swapAt x y η' = η' := by
          funext z
          by_cases hzx : z = x
          · subst hzx; rw [swapAt_left, hx, hy]
          · by_cases hzy : z = y
            · subst hzy; rw [swapAt_right, hx, hy]
            · exact swapAt_of_ne hzx hzy η'
        rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left ⟨hx, hy⟩, hsw, hg_sq, Complex.ofReal_one,
          one_mul]
      · rw [ite_eq_left hx, ite_eq_right hy, ite_eq_right fun h => hy h.2]
    · rw [ite_eq_right hx, ite_eq_right fun h => hx h.1]
  · have h1 : ((x, σ) : V × Fin 2) ≠ (x, τ) := fun h => hστ (Prod.ext_iff.mp h).2
    have h2 : ((y, τ) : V × Fin 2) ≠ (y, σ) := fun h => hστ (Prod.ext_iff.mp h).2.symm
    have h3 : ∀ ρ ρ' : Fin 2, ((y, ρ) : V × Fin 2) ≠ (x, ρ') := fun ρ ρ' h =>
      hxy (Prod.ext_iff.mp h).1.symm
    have hmem : ∀ ρ : Fin 2, (y, ρ) ∈ hopTo (x, τ) (x, σ) (emb η') ↔ η' y = some ρ := by
      intro ρ
      simp [hopTo, h3, mem_emb]
    rw [create_annihilate_apply h1, create_annihilate_apply h2]
    simp only [mem_emb, hmem]
    by_cases hx : η' x = some σ
    · by_cases hy : η' y = some τ
      · have hσS : (x, σ) ∈ emb η' := (mem_emb _ _ _).mpr hx
        have hτS : (y, τ) ∈ emb η' := (mem_emb _ _ _).mpr hy
        have hτx : (x, τ) ∉ emb η' := by rw [mem_emb, hx]; simpa using hστ
        have hσy : (y, σ) ∉ emb η' := by rw [mem_emb, hy]; simpa using Ne.symm hστ
        have hamp := hopAmp_exchange (stdSign (V × Fin 2)) hτS hσS hσy hτx (h3 σ τ) (h3 τ σ)
        have hgauge := hg_ex y x η' σ τ hxy.symm hy hx (Ne.symm hστ)
        rw [ite_eq_left ⟨hx, by rw [hx]; simpa using hστ⟩,
          ite_eq_left ⟨hy, by rw [hy]; simpa using Ne.symm hστ⟩, ite_eq_left ⟨hx, hy⟩,
          hopTo_exchange h2.symm (h3 τ τ).symm,
          ← emb_swapAt_exchange hxy.symm hy hx (Ne.symm hστ), swapAt_comm y x, ← mul_assoc,
          ← Complex.ofReal_mul]
        rw [swapAt_comm y x] at hgauge
        congr 2
        linear_combination hamp - hgauge
      · simp [hy]
    · rw [ite_eq_right fun h => hx h.1, ite_eq_right fun h => hx h.1]

private def toAmp {V : Type*} [Fintype V] [DecidableEq V]
    (g : HubbardCoexistence.Phys.TJConf V → ℝ) (ψ : Fock (V × Fin 2)) :
    HubbardCoexistence.Phys.Measurement.Amp V :=
  WithLp.toLp 2 fun η => (g η : ℂ) * ψ (HubbardCoexistence.Phys.emb η)

private def fromAmp {V : Type*} [Fintype V] [DecidableEq V]
    (g : HubbardCoexistence.Phys.TJConf V → ℝ)
    (χ : HubbardCoexistence.Phys.Measurement.Amp V) : Fock (V × Fin 2) :=
  WithLp.toLp 2 (Function.extend HubbardCoexistence.Phys.emb (fun η => (g η : ℂ) * χ η) 0)

private lemma fromAmp_emb {V : Type*} [Fintype V] [DecidableEq V]
    (g : HubbardCoexistence.Phys.TJConf V → ℝ)
    (χ : HubbardCoexistence.Phys.Measurement.Amp V) (η : HubbardCoexistence.Phys.TJConf V) :
    fromAmp g χ (HubbardCoexistence.Phys.emb η) = (g η : ℂ) * χ η :=
  HubbardCoexistence.Phys.emb_injective.extend_apply (fun η => (g η : ℂ) * χ η)
    (0 : Finset (V × Fin 2) → ℂ) η

private lemma fromAmp_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    (g : HubbardCoexistence.Phys.TJConf V → ℝ)
    (χ : HubbardCoexistence.Phys.Measurement.Amp V) {S : Finset (V × Fin 2)}
    (hS : S ∉ Set.range (HubbardCoexistence.Phys.emb (V := V))) :
    fromAmp g χ S = 0 :=
  Function.extend_apply' (fun η => (g η : ℂ) * χ η) (0 : Finset (V × Fin 2) → ℂ) S hS

private lemma fromAmp_mem_projected {V : Type*} [Fintype V] [DecidableEq V]
    (g : HubbardCoexistence.Phys.TJConf V → ℝ)
    (χ : HubbardCoexistence.Phys.Measurement.Amp V) :
    fromAmp g χ ∈ projectedSpace V := by
  intro S hS
  refine fromAmp_not_mem g χ ?_
  rintro ⟨η, rfl⟩
  exact hS (HubbardCoexistence.Phys.noDouble_emb η)

private lemma fromAmp_mem_sector {V : Type*} [Fintype V] [DecidableEq V]
    (g : HubbardCoexistence.Phys.TJConf V → ℝ)
    {χ : HubbardCoexistence.Phys.Measurement.Amp V} {h : ℕ}
    (hh : h ≤ Fintype.card V)
    (hsupp : HubbardCoexistence.Phys.SuppOn (fun η => (HubbardCoexistence.Phys.holes η).card = h)
      fun η => χ η) :
    fromAmp g χ ∈ electronSector (V × Fin 2) (Fintype.card V - h) := by
  intro S hS
  by_cases hnd : NoDouble S
  · obtain ⟨η, rfl⟩ := HubbardCoexistence.Phys.exists_emb_of_noDouble hnd
    have hcard := HubbardCoexistence.Phys.card_emb η
    have hne : (HubbardCoexistence.Phys.holes η).card ≠ h := by omega
    have h0 : χ η = 0 := hsupp η hne
    rw [fromAmp_emb, h0, mul_zero]
  · exact fromAmp_mem_projected g χ S hnd

private lemma fromAmp_toAmp {V : Type*} [Fintype V] [DecidableEq V]
    {g : HubbardCoexistence.Phys.TJConf V → ℝ} (hg : ∀ η, g η * g η = 1)
    {ψ : Fock (V × Fin 2)} (hψ : ψ ∈ projectedSpace V) :
    fromAmp g (toAmp g ψ) = ψ := by
  ext S
  by_cases hnd : NoDouble S
  · obtain ⟨η, rfl⟩ := HubbardCoexistence.Phys.exists_emb_of_noDouble hnd
    rw [fromAmp_emb]
    change (g η : ℂ) * ((g η : ℂ) * ψ (HubbardCoexistence.Phys.emb η)) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, hg, Complex.ofReal_one, one_mul]
  · rw [fromAmp_mem_projected g _ S hnd, hψ S hnd]

private lemma norm_fromAmp_sq {V : Type*} [Fintype V] [DecidableEq V]
    {g : HubbardCoexistence.Phys.TJConf V → ℝ} (hg : ∀ η, g η * g η = 1)
    (χ : HubbardCoexistence.Phys.Measurement.Amp V) :
    ‖fromAmp g χ‖ ^ 2 = ‖χ‖ ^ 2 := by
  have hgabs : ∀ η, ‖(g η : ℂ)‖ ^ 2 = 1 := fun η => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, hg]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  symm
  refine Fintype.sum_of_injective HubbardCoexistence.Phys.emb HubbardCoexistence.Phys.emb_injective
    _ _ (fun S hS => by simp [fromAmp_not_mem g χ hS]) fun η => ?_
  rw [fromAmp_emb, norm_mul, mul_pow, hgabs, one_mul]

private lemma pureOp_isPositive {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Fock ι) :
    (HubbardCoexistence.Phys.pureOp φ).IsPositive := by
  constructor
  · intro u v
    change ⟪⟪φ, u⟫_ℂ • φ, v⟫_ℂ = ⟪u, ⟪φ, v⟫_ℂ • φ⟫_ℂ
    rw [inner_smul_left, inner_smul_right]
    change starRingEnd ℂ ⟪φ, u⟫_ℂ * ⟪φ, v⟫_ℂ = ⟪φ, v⟫_ℂ * ⟪u, φ⟫_ℂ
    rw [inner_conj_symm, mul_comm]
  · intro u
    change (0 : ℝ) ≤ (⟪⟪φ, u⟫_ℂ • φ, u⟫_ℂ).re
    rw [inner_smul_left]
    change (0 : ℝ) ≤ (starRingEnd ℂ ⟪φ, u⟫_ℂ * ⟪φ, u⟫_ℂ).re
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity

private lemma pureOp_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : Fock ι} (hφ : ‖φ‖ = 1) :
    LinearMap.trace ℂ (Fock ι) (HubbardCoexistence.Phys.pureOp φ) = 1 := by
  have h : HubbardCoexistence.Phys.pureOp φ = (innerₛₗ ℂ φ).smulRight φ := by
    ext1 χ; rfl
  rw [h, LinearMap.trace_smulRight]
  change ⟪φ, φ⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K, hφ]
  simp

private lemma pureOp_range_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Submodule ℂ (Fock ι)} {φ : Fock ι} (hφ : φ ∈ K) :
    LinearMap.range (HubbardCoexistence.Phys.pureOp φ) ≤ K := by
  rintro _ ⟨χ, rfl⟩
  exact K.smul_mem _ hφ

private lemma basisProb_pureOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Fock ι) (S : Finset ι) :
    basisProb (HubbardCoexistence.Phys.pureOp φ) S = ‖φ S‖ ^ 2 := by
  unfold basisProb
  change (⟪EuclideanSpace.single S (1 : ℂ),
      ⟪φ, EuclideanSpace.single S (1 : ℂ)⟫_ℂ • φ⟫_ℂ).re = ‖φ S‖ ^ 2
  rw [inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      map_one, one_mul, one_mul, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma holeSetProb_pureOp_fromAmp {V : Type*} [Fintype V] [DecidableEq V]
    {g : HubbardCoexistence.Phys.TJConf V → ℝ} (hg : ∀ η, g η * g η = 1)
    (χ : HubbardCoexistence.Phys.Measurement.Amp V) (X : Finset V) :
    holeSetProb (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) X =
      ‖HubbardCoexistence.Phys.PhaseMeasure.dia
        (fun η : HubbardCoexistence.Phys.TJConf V =>
          if HubbardCoexistence.Phys.holes η = X then 1 else 0) χ‖ ^ 2 := by
  have hgabs : ∀ η, ‖(g η : ℂ)‖ ^ 2 = 1 := fun η => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, hg]
  unfold holeSetProb
  simp_rw [basisProb_pureOp]
  rw [HubbardCoexistence.Phys.PhaseMeasure.norm_dia_sq]
  symm
  refine Fintype.sum_of_injective HubbardCoexistence.Phys.emb HubbardCoexistence.Phys.emb_injective
    _ _ (fun S hS => by simp [fromAmp_not_mem g χ hS]) fun η => ?_
  have hfilt : (Finset.univ.filter fun y : V =>
      (y, (0 : Fin 2)) ∉ HubbardCoexistence.Phys.emb η ∧
        (y, (1 : Fin 2)) ∉ HubbardCoexistence.Phys.emb η) = HubbardCoexistence.Phys.holes η := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, HubbardCoexistence.Phys.mem_emb,
      HubbardCoexistence.Phys.mem_holes]
    cases hy : η y with
    | none => simp
    | some σ =>
      rcases (by decide : ∀ ρ : Fin 2, ρ = 0 ∨ ρ = 1) σ with rfl | rfl <;> simp
  rw [hfilt, fromAmp_emb, norm_mul, mul_pow, hgabs, one_mul]
  split_ifs <;> simp

private lemma emptyOp_pureOp_fromAmp {V : Type*} [Fintype V] [DecidableEq V]
    {g : HubbardCoexistence.Phys.TJConf V → ℝ} (hg : ∀ η, g η * g η = 1)
    (χ : HubbardCoexistence.Phys.Measurement.Amp V) (x : V) :
    stateExpect (emptyOp x) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
      HubbardCoexistence.Phys.vacProb x (fun η => χ η) := by
  have hgabs : ∀ η, ‖(g η : ℂ)‖ ^ 2 = 1 := fun η => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, hg]
  rw [stateExpect_emptyOp_pureOp]
  unfold HubbardCoexistence.Phys.vacProb
  symm
  refine Fintype.sum_of_injective HubbardCoexistence.Phys.emb HubbardCoexistence.Phys.emb_injective
    _ _ (fun S hS => by simp [fromAmp_not_mem g χ hS]) fun η => ?_
  have hemp : ((x, (0 : Fin 2)) ∉ HubbardCoexistence.Phys.emb η ∧
      (x, (1 : Fin 2)) ∉ HubbardCoexistence.Phys.emb η) ↔ η x = none := by
    simp only [HubbardCoexistence.Phys.mem_emb]
    cases hx : η x with
    | none => simp
    | some σ =>
      rcases (by decide : ∀ ρ : Fin 2, ρ = 0 ∨ ρ = 1) σ with rfl | rfl <;> simp
  rw [fromAmp_emb, norm_mul, mul_pow, hgabs, one_mul]
  by_cases hx : η x = none
  · rw [if_pos hx, if_pos (hemp.mpr hx)]
  · rw [if_neg hx, if_neg (fun h => hx (hemp.mp h))]

private lemma tJOp_pureOp_fromAmp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {g : HubbardCoexistence.Phys.TJConf V → ℝ} (hg : HubbardCoexistence.Phys.IsVacancyGauge G g)
    (J : ℝ) (χ : HubbardCoexistence.Phys.Measurement.Amp V) :
    stateExpect (tJOp G J) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
      HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign V) G J)
        (fun η => χ η) := by
  rw [stateExpect_pureOp, PiLp.inner_apply, Complex.re_sum]
  symm
  refine Fintype.sum_of_injective HubbardCoexistence.Phys.emb HubbardCoexistence.Phys.emb_injective
    _ _ (fun S hS => by simp [fromAmp_not_mem g χ hS]) fun η' => ?_
  rw [HubbardCoexistence.Phys.tJOp_apply hg J (fromAmp_mem_projected g χ) η', inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [fromAmp_emb, fromAmp_emb]
  have h1 : g η' * g η' = 1 := hg.sq_one η'
  have h2 : g η * g η = 1 := hg.sq_one η
  have hkey : ((g η' * g η * HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign V) G J η' η : ℝ) : ℂ) *
      ((g η : ℂ) * χ η) =
      ((g η' * HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign V) G J η' η : ℝ) : ℂ) * χ η := by
    have h2c : (g η : ℂ) * (g η : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, h2, Complex.ofReal_one]
    simp only [Complex.ofReal_mul]
    linear_combination (g η' : ℂ) *
      (HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign V) G J η' η : ℂ) * χ η * h2c
  rw [hkey]
  simp only [Complex.inner, RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  have hmul : g η' * g η' = 1 := h1
  linear_combination
    -(HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign V) G J η' η *
      ((χ η).re * (χ η').re + (χ η).im * (χ η').im)) * hmul

private lemma spinDotOp_offdiag_pureOp_fromAmp {V : Type*} [Fintype V] [DecidableEq V]
    {g : HubbardCoexistence.Phys.TJConf V → ℝ}
    (hg_sq : ∀ η, g η * g η = 1)
    (hg_ex : ∀ x y η σ τ, x ≠ y → η x = some τ → η y = some σ → τ ≠ σ →
      HubbardCoexistence.Phys.hopAmp (HubbardCoexistence.Phys.stdSign (V × Fin 2))
        (y, τ) (x, τ)
        (HubbardCoexistence.Phys.hopTo (x, σ) (y, σ) (HubbardCoexistence.Phys.emb η)) *
      HubbardCoexistence.Phys.hopAmp (HubbardCoexistence.Phys.stdSign (V × Fin 2))
        (x, σ) (y, σ) (HubbardCoexistence.Phys.emb η) =
      -(g (HubbardCoexistence.Phys.swapAt x y η) * g η))
    (χ : HubbardCoexistence.Phys.Measurement.Amp V) {x y : V} (hxy : x ≠ y) :
    stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
      (1 / 4 : ℝ) *
        ‖HubbardCoexistence.Phys.PhaseMeasure.dia
          (fun η : HubbardCoexistence.Phys.TJConf V => if η x ≠ none ∧ η y ≠ none then 1 else 0) χ‖ ^ 2 -
      (⟪HubbardCoexistence.Phys.Measurement.sing x y χ, χ⟫_ℂ).re := by
  have hsing_re : (⟪HubbardCoexistence.Phys.Measurement.sing x y χ, χ⟫_ℂ).re =
      (⟪χ, HubbardCoexistence.Phys.Measurement.sing x y χ⟫_ℂ).re := by
    rw [HubbardCoexistence.Phys.Measurement.sing_symm]
  rw [hsing_re, stateExpect_pureOp, PiLp.inner_apply, Complex.re_sum,
      HubbardCoexistence.Phys.PhaseMeasure.norm_dia_sq, PiLp.inner_apply, Complex.re_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
  symm
  refine Fintype.sum_of_injective HubbardCoexistence.Phys.emb HubbardCoexistence.Phys.emb_injective
    _ _ (fun S hS => by simp [fromAmp_not_mem g χ hS]) fun η' => ?_
  have hsum : ∑ σ : Fin 2, ∑ τ : Fin 2,
      ((create (x, σ) * annihilate (x, τ)) * (create (y, τ) * annihilate (y, σ)))
        (fromAmp g χ) (HubbardCoexistence.Phys.emb η') =
      if η' x ≠ none ∧ η' y ≠ none then
        ((g η' * g (HubbardCoexistence.Phys.swapAt x y η') : ℝ) : ℂ) *
          fromAmp g χ (HubbardCoexistence.Phys.emb (HubbardCoexistence.Phys.swapAt x y η'))
      else 0 := by
    simp_rw [exchange_term_any hg_sq hg_ex (fromAmp g χ) hxy η']
    cases hx : η' x with
    | none => simp
    | some σ₀ =>
      cases hy : η' y with
      | none => simp
      | some τ₀ => simp [ite_and]
  have happ : spinDotOp x y (fromAmp g χ) (HubbardCoexistence.Phys.emb η') =
      if η' x ≠ none ∧ η' y ≠ none then
        (g η' : ℂ) * ((1 / 2 : ℂ) * χ (HubbardCoexistence.Phys.swapAt x y η') - (1 / 4 : ℂ) * χ η')
      else 0 := by
    unfold spinDotOp
    rw [HubbardCoexistence.Phys.spin_dot]
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
      HubbardCoexistence.Phys.end_sum_apply, hsum]
    rw [Module.End.mul_apply, HubbardCoexistence.Phys.siteNumber_apply,
        HubbardCoexistence.Phys.siteNumber_apply, HubbardCoexistence.Phys.siteOcc_emb,
        HubbardCoexistence.Phys.siteOcc_emb, fromAmp_emb, fromAmp_emb]
    by_cases hocc : η' x ≠ none ∧ η' y ≠ none
    · have hsq : (g (HubbardCoexistence.Phys.swapAt x y η') : ℂ) *
          (g (HubbardCoexistence.Phys.swapAt x y η') : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, hg_sq, Complex.ofReal_one]
      simp only [ite_eq_left hocc, ite_eq_right hocc.1, ite_eq_right hocc.2, Complex.ofReal_mul]
      linear_combination (1 / 2 : ℂ) * (g η' : ℂ) * χ (HubbardCoexistence.Phys.swapAt x y η') * hsq
    · simp only [ite_eq_right hocc]
      by_cases hx : η' x = none
      · simp [hx]
      · have hy : η' y = none := by by_contra hy; exact hocc ⟨hx, hy⟩
        simp [hy]
  rw [happ, fromAmp_emb, HubbardCoexistence.Phys.Measurement.sing_apply]
  by_cases hocc : η' x ≠ none ∧ η' y ≠ none
  · simp only [ite_eq_left hocc]
    have hg1 : g η' * g η' = 1 := hg_sq η'
    have hnorm : ‖χ η'‖ ^ 2 = (χ η').re * (χ η').re + (χ η').im * (χ η').im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [one_pow, one_mul, hnorm]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im]
    linear_combination
      (-(1 / 2) * ((χ (HubbardCoexistence.Phys.swapAt x y η')).re * (χ η').re +
        (χ (HubbardCoexistence.Phys.swapAt x y η')).im * (χ η').im) +
        (1 / 4) * ((χ η').re * (χ η').re + (χ η').im * (χ η').im)) * hg1
  · simp only [ite_eq_right hocc]
    simp

private lemma sing_comm_away {d L : ℕ} [NeZero L] (x y : Site d L)
    (w : Site d L → Site d L → ℝ) :
    Commute (HubbardCoexistence.Phys.Measurement.sing x y)
      (HubbardCoexistence.Phys.Measurement.exOp
        (HubbardCoexistence.Phys.PhaseMeasure.awayWt ({x, y} : Finset (Site d L)) w)) := by
  refine Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ => ?_
  by_cases h : u ∈ ({x, y} : Finset (Site d L)) ∨ v ∈ ({x, y} : Finset (Site d L))
  · have e : (HubbardCoexistence.Phys.PhaseMeasure.awayWt ({x, y} : Finset (Site d L)) w u v : ℂ) •
        (HubbardCoexistence.Phys.Measurement.sing u v :
          HubbardCoexistence.Phys.Measurement.Amp (Site d L) →L[ℂ]
            HubbardCoexistence.Phys.Measurement.Amp (Site d L)) = 0 := by
      unfold HubbardCoexistence.Phys.PhaseMeasure.awayWt
      rw [if_pos h, Complex.ofReal_zero]; ext φ η; exact zero_mul _
    rw [e]; exact Commute.zero_right _
  · push_neg at h
    have h1 : u ≠ x ∧ u ≠ y := by simpa using h.1
    have h2 : v ≠ x ∧ v ≠ y := by simpa using h.2
    exact (HubbardCoexistence.Phys.Measurement.sing_comm_sing h1.1 h1.2 h2.1 h2.2).smul_right _

private lemma exchange_bound_of_cells {d : Dim} {L l q M : ℕ} [NeZero L]
    {η₁ C C_cell C_sum : ℝ}
    (hL3 : 3 ≤ L) (hl : 1 ≤ l) (hlL : l ≤ L) (hq0 : (0 : ℝ) < (q : ℝ))
    (hη₁ : 0 < η₁) (hCcell : 0 < C_cell) (hCge : C_cell + C_sum ≤ C)
    (Φ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L))
    (Φs : Fin M → HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L))
    (r : Fin M → (Fin d.toNat → Fin (L + 1)) → ℝ)
    (hΦnsq : HubbardCoexistence.Phys.nsq (fun η => Φ η) = 1)
    (hw1 : ∑ s : Fin M, ‖Φs s‖ ^ 2 = 1)
    (Hcell : ∀ (i : Fin d.toNat → Fin (L + 1)) (φ : HubbardCoexistence.Phys.TJConf (Site d.toNat L) → ℂ),
      0 ≤ HubbardCoexistence.Phys.cellSinglets l i φ ∧
      HubbardCoexistence.Phys.cellSinglets l i φ ≤
        (exchangeDensity d.toNat + C_cell / (l : ℝ)) *
          (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * HubbardCoexistence.Phys.nsq φ)
    (hsum_cells : HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.exchangeMat (torusGraph d.toNat L))
        (fun η => Φ η) ≤
      ∑ i, HubbardCoexistence.Phys.cellSinglets l i (fun η => Φ η) +
        C_sum * (torusSites d L : ℝ) / (l : ℝ))
    (hcell_pres : ∀ i,
      HubbardCoexistence.Phys.cellSinglets l i (fun η => Φ η) =
        ∑ s, HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η))
    (hcell_err : ∀ i,
      ∑ s, |HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η) -
          r s i * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2| ≤
        C / (q : ℝ) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ)) :
    let Ωs : Fin M → Finset (Site d.toNat L) :=
      fun s => Finset.univ.filter fun x : Site d.toNat L =>
        r s (HubbardCoexistence.Phys.torCell l x) < η₁ / 2
    HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.exchangeMat (torusGraph d.toNat L))
        (fun η => Φ η) ≤
      exchangeDensity d.toNat * (torusSites d L : ℝ) -
        (exchangeDensity d.toNat - η₁) * ∑ s, ‖Φs s‖ ^ 2 * ((Ωs s).card : ℝ) +
        C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ)) := by
  intro Ωs
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hcard_sites : Fintype.card (Site d.toNat L) = torusSites d L := by
    unfold Site torusSites
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hsum_card_all :
      ∑ i : Fin d.toNat → Fin (L + 1), (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) =
        (torusSites d L : ℝ) := by
    have h1 : ∀ i, (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) =
        ∑ x : Site d.toNat L, if HubbardCoexistence.Phys.torCell l x = i then (1 : ℝ) else 0 := by
      intro i
      unfold HubbardCoexistence.Phys.cellCard
      rw [Finset.card_filter]; push_cast; rfl
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp [Finset.card_univ, hcard_sites]
  have hsum_card_Ω : ∀ s : Fin M,
      ∑ i ∈ (Finset.univ.filter fun i : Fin d.toNat → Fin (L + 1) => r s i < η₁ / 2),
        (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) = ((Ωs s).card : ℝ) := by
    intro s
    set Is := Finset.univ.filter fun i : Fin d.toNat → Fin (L + 1) => r s i < η₁ / 2
    have h1 : ∀ i, (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) =
        ∑ x : Site d.toNat L, if HubbardCoexistence.Phys.torCell l x = i then (1 : ℝ) else 0 := by
      intro i
      unfold HubbardCoexistence.Phys.cellCard
      rw [Finset.card_filter]; push_cast; rfl
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ x : Site d.toNat L,
        ∑ i ∈ Is, (if HubbardCoexistence.Phys.torCell l x = i then (1 : ℝ) else 0) =
        if r s (HubbardCoexistence.Phys.torCell l x) < η₁ / 2 then (1 : ℝ) else 0 := by
      intro x
      rw [Finset.sum_ite_eq]
      simp [Is]
    simp_rw [h2]
    unfold Ωs
    rw [Finset.card_filter]; push_cast; rfl
  let err : Fin M → (Fin d.toNat → Fin (L + 1)) → ℝ := fun s i =>
    |HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η) -
      r s i * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2|
  have hstep_s : ∀ s : Fin M,
      ∑ i, HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η) ≤
        ‖Φs s‖ ^ 2 * (exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) * ((Ωs s).card : ℝ) +
          C_cell / (l : ℝ) * (torusSites d L : ℝ)) + ∑ i, err s i := by
    intro s
    set Is := Finset.univ.filter fun i : Fin d.toNat → Fin (L + 1) => r s i < η₁ / 2
    rw [← Finset.sum_add_sum_compl Is]
    have hlow : ∑ i ∈ Is, HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η) ≤
        ∑ i ∈ Is, (η₁ * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2 + err s i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hri : r s i < η₁ / 2 := (Finset.mem_filter.mp hi).2
      have hri' : r s i ≤ η₁ := by linarith
      have hmul : r s i * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2 ≤
          η₁ * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2 := by
        have hnn : 0 ≤ (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2 := by
          positivity
        nlinarith
      have habs := le_abs_self (HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η) -
          r s i * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2)
      dsimp only [err]; linarith
    have hhigh : ∑ i ∈ Isᶜ, HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η) ≤
        ∑ i ∈ Isᶜ, (exchangeDensity d.toNat + C_cell / (l : ℝ)) *
          (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hbd := (Hcell i (fun η => Φs s η)).2
      have hnsq_eq : HubbardCoexistence.Phys.nsq (fun η => Φs s η) = ‖Φs s‖ ^ 2 := by
        unfold HubbardCoexistence.Phys.nsq
        exact (HubbardCoexistence.Phys.Measurement.norm_sq_eq (Φs s)).symm
      rwa [hnsq_eq] at hbd
    have hcompl_card : ∑ i ∈ Isᶜ, (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) =
        (torusSites d L : ℝ) - ((Ωs s).card : ℝ) := by
      have hadd := Finset.sum_add_sum_compl Is
        (fun i => (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ))
      rw [hsum_card_all, hsum_card_Ω s] at hadd
      linarith
    have hlow_eval : ∑ i ∈ Is,
        (η₁ * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2 + err s i) ≤
        ‖Φs s‖ ^ 2 * (η₁ * ((Ωs s).card : ℝ)) + ∑ i, err s i := by
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => abs_nonneg _)
      have heq : ∑ i ∈ Is, η₁ * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2 =
          ‖Φs s‖ ^ 2 * (η₁ * ∑ i ∈ Is, (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [heq, hsum_card_Ω s]
    have hhigh_eval : ∑ i ∈ Isᶜ,
        (exchangeDensity d.toNat + C_cell / (l : ℝ)) *
          (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * ‖Φs s‖ ^ 2 =
        ‖Φs s‖ ^ 2 * ((exchangeDensity d.toNat + C_cell / (l : ℝ)) *
          ((torusSites d L : ℝ) - ((Ωs s).card : ℝ))) := by
      rw [← hcompl_card, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hdrop : ‖Φs s‖ ^ 2 * (η₁ * ((Ωs s).card : ℝ)) +
        ‖Φs s‖ ^ 2 * ((exchangeDensity d.toNat + C_cell / (l : ℝ)) *
          ((torusSites d L : ℝ) - ((Ωs s).card : ℝ))) ≤
        ‖Φs s‖ ^ 2 * (exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) * ((Ωs s).card : ℝ) +
          C_cell / (l : ℝ) * (torusSites d L : ℝ)) := by
      have hnn : 0 ≤ ‖Φs s‖ ^ 2 * (C_cell / (l : ℝ) * ((Ωs s).card : ℝ)) := by positivity
      linarith
    linarith
  have htot_cells :
      ∑ i, HubbardCoexistence.Phys.cellSinglets l i (fun η => Φ η) ≤
        exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) * ∑ s, ‖Φs s‖ ^ 2 * ((Ωs s).card : ℝ) +
          C_cell * (torusSites d L : ℝ) / (l : ℝ) + C / (q : ℝ) * (torusSites d L : ℝ) := by
    simp_rw [hcell_pres]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun s _ => hstep_s s).trans ?_
    rw [Finset.sum_add_distrib]
    have hfirst :
        ∑ s, ‖Φs s‖ ^ 2 * (exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) * ((Ωs s).card : ℝ) +
          C_cell / (l : ℝ) * (torusSites d L : ℝ)) =
        exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) * ∑ s, ‖Φs s‖ ^ 2 * ((Ωs s).card : ℝ) +
          C_cell * (torusSites d L : ℝ) / (l : ℝ) := by
      have hterm : ∀ s,
          ‖Φs s‖ ^ 2 * (exchangeDensity d.toNat * (torusSites d L : ℝ) -
            (exchangeDensity d.toNat - η₁) * ((Ωs s).card : ℝ) +
            C_cell / (l : ℝ) * (torusSites d L : ℝ)) =
          ‖Φs s‖ ^ 2 * (exchangeDensity d.toNat * (torusSites d L : ℝ) +
            C_cell * (torusSites d L : ℝ) / (l : ℝ)) -
          (exchangeDensity d.toNat - η₁) * (‖Φs s‖ ^ 2 * ((Ωs s).card : ℝ)) := fun s => by ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw1, one_mul]
      ring
    have hsecond : ∑ s, ∑ i, err s i ≤ C / (q : ℝ) * (torusSites d L : ℝ) := by
      rw [Finset.sum_comm]
      calc ∑ i, ∑ s, err s i
          ≤ ∑ i, C / (q : ℝ) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) :=
            Finset.sum_le_sum fun i _ => hcell_err i
        _ = C / (q : ℝ) * (torusSites d L : ℝ) := by rw [← Finset.mul_sum, hsum_card_all]
    linarith
  have hcomb : C_cell * (torusSites d L : ℝ) / (l : ℝ) +
      C_sum * (torusSites d L : ℝ) / (l : ℝ) + C / (q : ℝ) * (torusSites d L : ℝ) ≤
      C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ)) := by
    have hNnn : (0 : ℝ) ≤ (torusSites d L : ℝ) := Nat.cast_nonneg _
    have hl_term : (C_cell + C_sum) * ((torusSites d L : ℝ) / (l : ℝ)) ≤
        C * ((torusSites d L : ℝ) / (l : ℝ)) :=
      mul_le_mul_of_nonneg_right hCge (by positivity)
    have heq1 : C_cell * (torusSites d L : ℝ) / (l : ℝ) + C_sum * (torusSites d L : ℝ) / (l : ℝ) =
        (C_cell + C_sum) * ((torusSites d L : ℝ) / (l : ℝ)) := by ring
    have heq2 : C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ)) =
        C * ((torusSites d L : ℝ) / (l : ℝ)) + C / (q : ℝ) * (torusSites d L : ℝ) := by ring
    linarith
  linarith

private lemma pure_torus_measurement (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L l q h : ℕ) [NeZero L] (η₁ : ℝ)
        (ψ : Fock (Site d.toNat L × Fin 2)),
        IsEvenTorusSize L → 1 ≤ l → 100 * l ≤ L → 1 ≤ q →
        1 ≤ h → h ≤ torusSites d L →
        0 < η₁ → η₁ < exchangeDensity d.toNat →
        ‖ψ‖ = 1 →
        ψ ∈ projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
        0 ≤ stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ) ∧
        ∃ (M : ℕ) (w : Fin M → ℝ)
          (ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
          (Ωs : Fin M → Finset (Site d.toNat L)),
          (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
          (∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
            LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
              electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
          (∀ X : Finset (Site d.toNat L),
            holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X = ∑ s, w s * holeSetProb (ρs s) X) ∧
          (∀ x y : Site d.toNat L,
            |stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp ψ) -
              ∑ s, w s * stateExpect (spinDotOp x y) (ρs s)| ≤
              C * (q : ℝ) / (l : ℝ) ^ d.toNat) ∧
          (∑ s, w s * stateExpect (torusKOp d L h) (ρs s) ≤
            (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ)) +
              C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)) ^ 2) ∧
          (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs s)) ∧
          (∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
            (2 / η₁) * (C * (l : ℝ) ^ 2 *
              stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ) +
              C / (q : ℝ) * (h : ℝ))) ∧
          (stateExpect (exchangeOp (torusGraph d.toNat L)) (HubbardCoexistence.Phys.pureOp ψ) ≤
            exchangeDensity d.toNat * (torusSites d L : ℝ) -
              (exchangeDensity d.toNat - η₁) * ∑ s, w s * ((Ωs s).card : ℝ) +
              C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) := by
  have hd2 : 2 ≤ d.toNat := by cases d <;> decide
  have hd1 : 1 ≤ d.toNat := by omega
  have hd0 : (0 : ℝ) < (d.toNat : ℝ) := by exact_mod_cast hd1
  have hd1' : (1 : ℝ) ≤ (d.toNat : ℝ) := by exact_mod_cast hd1
  have hdreal : d.toReal = (d.toNat : ℝ) := dim_toReal_eq d
  obtain ⟨C₁, hC₁, hleak⟩ := HubbardCoexistence.Phys.PhaseMeasure.sum_vac_torOp_le d.toNat hd2
  obtain ⟨C_cell, hCcell, Hcell⟩ := HubbardCoexistence.Phys.cellSinglets_le d.toNat hd1
  obtain ⟨C_sum, hCsum, Hsum⟩ := HubbardCoexistence.Phys.sum_cellSinglets d.toNat
  set C : ℝ := 16 * (d.toNat : ℝ) + C₁ + C_cell + C_sum + 16 with hCdef
  refine ⟨C, by positivity, ?_⟩
  intro L l q h _ η₁ ψ hL hl h100l hq hh1 hhN hη₁ hη₁a hψ1 hψ
  have hL3 : 3 ≤ L := by have := hL.1; omega
  have hlL : l ≤ L := by omega
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hN2 : 2 ≤ q + 1 := by omega
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hNq : ((q + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by push_cast; linarith
  have hcard_sites : Fintype.card (Site d.toNat L) = torusSites d L := by
    unfold Site torusSites
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hN_eq : (torusSites d L : ℝ) = (L : ℝ) ^ d.toNat := by
    unfold torusSites; push_cast; rfl
  have hproj : ψ ∈ projectedSpace (Site d.toNat L) := (Submodule.mem_inf.mp hψ).1
  have hsec : ψ ∈ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) :=
    (Submodule.mem_inf.mp hψ).2
  obtain ⟨g, hg, hg_ex⟩ := exists_global_vacancyGauge (torusGraph d.toNat L)
    (HubbardCoexistence.Phys.torus_bipartite d.toNat L hL.2)
  set Φ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L) := toAmp g ψ with hΦdef
  have hfrom_Φ : fromAmp g Φ = ψ := fromAmp_toAmp hg.sq_one hproj
  have hΦnorm_sq : ‖Φ‖ ^ 2 = 1 := by
    have h1 := norm_fromAmp_sq hg.sq_one Φ
    rw [hfrom_Φ, hψ1, one_pow] at h1
    exact h1.symm
  have hΦnsq : HubbardCoexistence.Phys.nsq (fun η => Φ η) = 1 := by
    unfold HubbardCoexistence.Phys.nsq
    rw [← HubbardCoexistence.Phys.Measurement.norm_sq_eq Φ, hΦnorm_sq]
  have hΦsupp : HubbardCoexistence.Phys.SuppOn
      (fun η => (HubbardCoexistence.Phys.holes η).card = h) (fun η => Φ η) := by
    intro η hη
    have hcard := HubbardCoexistence.Phys.card_emb η
    have hne : (HubbardCoexistence.Phys.emb η).card ≠ torusSites d L - h := by omega
    change (g η : ℂ) * ψ (HubbardCoexistence.Phys.emb η) = 0
    rw [hsec _ hne, mul_zero]
  -- Identities relating Fock expectations of `fromAmp g χ` to `Amp` quantities.
  have hK_fromAmp : ∀ χ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L),
      HubbardCoexistence.Phys.SuppOn (fun η => (HubbardCoexistence.Phys.holes η).card = h)
        (fun η => χ η) →
      stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
        HubbardCoexistence.Phys.kin (HubbardCoexistence.Phys.stdSign _) (torusGraph d.toNat L)
          (fun η => χ η) := by
    intro χ hχ
    have htJ0 := tJOp_pureOp_fromAmp hg 0 χ
    have hqf0 := HubbardCoexistence.Phys.Split.qf_tj hL3 (HubbardCoexistence.Phys.stdSign _) 0 h hχ
    rw [zero_mul, sub_zero] at hqf0
    have hKsub : torusKOp d L h =
        tJOp (torusGraph d.toNat L) 0 + ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _) := by
      unfold torusKOp tJOp
      simp
    have h1 : stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
        stateExpect (tJOp (torusGraph d.toNat L) 0) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) +
          2 * d.toReal * (h : ℝ) * ‖fromAmp g χ‖ ^ 2 := by
      have hinner_self : ⟪fromAmp g χ, fromAmp g χ⟫_ℂ = ((‖fromAmp g χ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [hKsub, stateExpect_pureOp, LinearMap.add_apply, inner_add_right, Complex.add_re,
          ← stateExpect_pureOp, LinearMap.smul_apply, Module.End.one_apply, inner_smul_right,
          hinner_self, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h1, htJ0, hqf0, norm_fromAmp_sq hg.sq_one χ,
        HubbardCoexistence.Phys.Measurement.norm_sq_eq χ, hdreal]
    unfold HubbardCoexistence.Phys.nsq
    ring
  have hEx_fromAmp : ∀ χ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L),
      stateExpect (exchangeOp (torusGraph d.toNat L)) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
        HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.exchangeMat (torusGraph d.toNat L))
          (fun η => χ η) := by
    intro χ
    have h0 := tJOp_pureOp_fromAmp hg 0 χ
    have h1 := tJOp_pureOp_fromAmp hg 1 χ
    have hsub_op : exchangeOp (torusGraph d.toNat L) =
        tJOp (torusGraph d.toNat L) 0 - tJOp (torusGraph d.toNat L) 1 := by
      unfold tJOp exchangeOp
      simp
    have hsub_qf : HubbardCoexistence.Phys.qf
        (HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign _) (torusGraph d.toNat L) 0)
        (fun η => χ η) -
      HubbardCoexistence.Phys.qf
        (HubbardCoexistence.Phys.tjMat (HubbardCoexistence.Phys.stdSign _) (torusGraph d.toNat L) 1)
        (fun η => χ η) =
      HubbardCoexistence.Phys.qf (HubbardCoexistence.Phys.exchangeMat (torusGraph d.toNat L))
        (fun η => χ η) := by
      unfold HubbardCoexistence.Phys.qf HubbardCoexistence.Phys.tjMat
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun η' _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun η _ => by ring
    rw [hsub_op, stateExpect_sub, h0, h1, hsub_qf]
  have hKψ_eq : stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ) =
      HubbardCoexistence.Phys.kin (HubbardCoexistence.Phys.stdSign _) (torusGraph d.toNat L)
        (fun η => Φ η) := by
    rw [← hfrom_Φ]; exact hK_fromAmp Φ hΦsupp
  have hKψ_nn : 0 ≤ stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ) := by
    rw [hKψ_eq]
    exact HubbardCoexistence.Phys.Split.kin_nonneg _ _
  refine ⟨hKψ_nn, ?_⟩
  -- Build the measurement ensemble using `meas A ω Φ`.
  set A := HubbardCoexistence.Phys.PhaseMeasure.torOp d.toNat L l with hA
  have hsa : ∀ i, IsSelfAdjoint (A i) := HubbardCoexistence.Phys.PhaseMeasure.torOp_selfAdjoint
  have hcm : ∀ i j, Commute (A i) (A j) := HubbardCoexistence.Phys.PhaseMeasure.torOp_comm
  have hvA : ∀ (x : Site d.toNat L) i, Commute (HubbardCoexistence.Phys.Measurement.vac x) (A i) :=
    fun x i => HubbardCoexistence.Phys.Measurement.vac_comm_exOp x _
  let ι := (Fin d.toNat → Fin (L + 1)) → ZMod (q + 1)
  let M := Fintype.card ι
  let e : Fin M ≃ ι := (Fintype.equivFin ι).symm
  have hre : ∀ {N' : Type} [AddCommMonoid N'] (F : ι → N'), ∑ s : Fin M, F (e s) = ∑ ω : ι, F ω :=
    fun F => e.sum_comp F
  let Φs : Fin M → HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L) :=
    fun s => HubbardCoexistence.Phys.Measurement.meas A (e s) Φ
  let w : Fin M → ℝ := fun s => ‖Φs s‖ ^ 2
  let ψs : Fin M → Fock (Site d.toNat L × Fin 2) := fun s =>
    if 0 < w s then (((Real.sqrt (w s))⁻¹ : ℝ) : ℂ) • fromAmp g (Φs s) else ψ
  let ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
    fun s => HubbardCoexistence.Phys.pureOp (ψs s)
  let r : Fin M → (Fin d.toNat → Fin (L + 1)) → ℝ :=
    fun s i => (d.toNat : ℝ) * HubbardCoexistence.Phys.Measurement.readAngle (e s i)
  let Ωs : Fin M → Finset (Site d.toNat L) :=
    fun s => Finset.univ.filter fun x : Site d.toNat L =>
      r s (HubbardCoexistence.Phys.torCell l x) < η₁ / 2
  have hΦs_supp : ∀ s, HubbardCoexistence.Phys.SuppOn
      (fun η => (HubbardCoexistence.Phys.holes η).card = h) (fun η => Φs s η) :=
    fun s => HubbardCoexistence.Phys.PhaseMeasure.suppOn_meas
      (HubbardCoexistence.Phys.PhaseMeasure.torWt d.toNat L l) (e s) hΦsupp
  have hw0 : ∀ s, 0 ≤ w s := fun s => sq_nonneg _
  have hw1 : ∑ s, w s = 1 := by
    change ∑ s, ‖HubbardCoexistence.Phys.Measurement.meas A (e s) Φ‖ ^ 2 = 1
    rw [hre fun ω => ‖HubbardCoexistence.Phys.Measurement.meas A ω Φ‖ ^ 2,
        HubbardCoexistence.Phys.Measurement.sum_norm_meas (N := q + 1) hN2 hsa Φ, hΦnorm_sq]
  have hψs_spec : ∀ s, ‖ψs s‖ = 1 ∧
      ψs s ∈ projectedSpace (Site d.toNat L) ⊓
        electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) := by
    intro s
    dsimp only [ψs]
    split_ifs with hws
    · have hnorm_f : ‖fromAmp g (Φs s)‖ = Real.sqrt (w s) := by
        have hsq : ‖fromAmp g (Φs s)‖ ^ 2 = w s := norm_fromAmp_sq hg.sq_one (Φs s)
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hsqrt_pos : 0 < Real.sqrt (w s) := Real.sqrt_pos.mpr hws
      refine ⟨?_, ?_⟩
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos),
            hnorm_f, inv_mul_cancel₀ hsqrt_pos.ne']
      · rw [Submodule.mem_inf]
        refine ⟨Submodule.smul_mem _ _ (fromAmp_mem_projected g (Φs s)), ?_⟩
        rw [← hcard_sites]
        exact Submodule.smul_mem _ _ (fromAmp_mem_sector g (by omega) (hΦs_supp s))
    · exact ⟨hψ1, hψ⟩
  have hw_stateExpect : ∀ (B : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) (s : Fin M),
      w s * stateExpect B (ρs s) =
        stateExpect B (HubbardCoexistence.Phys.pureOp (fromAmp g (Φs s))) := by
    intro B s
    dsimp only [ρs, ψs]
    split_ifs with hws
    · rw [stateExpect_pureOp, stateExpect_pureOp, map_smul, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hsq : (Real.sqrt (w s))⁻¹ * (Real.sqrt (w s))⁻¹ = (w s)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hws.le]
      rw [hsq, ← mul_assoc, mul_inv_cancel₀ hws.ne', one_mul]
    · have hws0 : w s = 0 := le_antisymm (not_lt.mp hws) (hw0 s)
      have hΦ0 : Φs s = 0 := by
        have : ‖Φs s‖ ^ 2 = 0 := hws0
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
      have hfrom0 : fromAmp g (Φs s) = 0 := by
        have hsq : ‖fromAmp g (Φs s)‖ ^ 2 = 0 := by
          rw [norm_fromAmp_sq hg.sq_one, hΦ0, norm_zero, zero_pow two_ne_zero]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [hws0, zero_mul, hfrom0, stateExpect_pureOp, map_zero, inner_zero_left, Complex.zero_re]
  have hw_holeSetProb : ∀ (X : Finset (Site d.toNat L)) (s : Fin M),
      w s * holeSetProb (ρs s) X =
        holeSetProb (HubbardCoexistence.Phys.pureOp (fromAmp g (Φs s))) X := by
    intro X s
    dsimp only [ρs, ψs]
    split_ifs with hws
    · unfold holeSetProb
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs
      · rw [basisProb_pureOp, basisProb_pureOp, fock_smul_apply, norm_mul, mul_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hws)),
            inv_pow, Real.sq_sqrt hws.le, ← mul_assoc, mul_inv_cancel₀ hws.ne', one_mul]
      · simp
    · have hws0 : w s = 0 := le_antisymm (not_lt.mp hws) (hw0 s)
      have hΦ0 : Φs s = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hws0)
      have hfrom0 : fromAmp g (Φs s) = 0 := by
        have hsq : ‖fromAmp g (Φs s)‖ ^ 2 = 0 := by
          rw [norm_fromAmp_sq hg.sq_one, hΦ0, norm_zero, zero_pow two_ne_zero]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [hws0, zero_mul, hfrom0]
      unfold holeSetProb
      symm
      refine Finset.sum_eq_zero fun S _ => ?_
      split_ifs
      · rw [basisProb_pureOp, PiLp.zero_apply, norm_zero, zero_pow two_ne_zero]
      · rfl
  have h13 : (d.toNat : ℝ) * (13 / ((q + 1 : ℕ) : ℝ)) ≤ C / (q : ℝ) := by
    have h1 : 13 / ((q + 1 : ℕ) : ℝ) ≤ 13 / (q : ℝ) := by
      push_cast
      exact div_le_div_of_nonneg_left (by norm_num) hq0 (by linarith)
    calc (d.toNat : ℝ) * (13 / ((q + 1 : ℕ) : ℝ))
        ≤ (d.toNat : ℝ) * (13 / (q : ℝ)) := mul_le_mul_of_nonneg_left h1 hd0.le
      _ = 13 * (d.toNat : ℝ) / (q : ℝ) := by ring
      _ ≤ C / (q : ℝ) := by gcongr; linarith
  refine ⟨M, w, ρs, Ωs, hw0, hw1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. Valid density operators in `projectedSpace ⊓ electronSector (N - h)`.
  · intro s
    exact ⟨pureOp_isPositive (ψs s), pureOp_trace (hψs_spec s).1, pureOp_range_le (hψs_spec s).2⟩
  -- 2. Exact preservation of `holeSetProb`.
  · intro X
    simp_rw [hw_holeSetProb X, holeSetProb_pureOp_fromAmp hg.sq_one]
    rw [← hfrom_Φ, holeSetProb_pureOp_fromAmp hg.sq_one]
    have hcX : HubbardCoexistence.Phys.PhaseMeasure.HoleFun
        (fun η : HubbardCoexistence.Phys.TJConf (Site d.toNat L) =>
          if HubbardCoexistence.Phys.holes η = X then 1 else 0) :=
      HubbardCoexistence.Phys.PhaseMeasure.holeFun_comp fun Y => if Y = X then 1 else 0
    have hcomm : ∀ i, Commute (HubbardCoexistence.Phys.PhaseMeasure.dia
        (fun η : HubbardCoexistence.Phys.TJConf (Site d.toNat L) =>
          if HubbardCoexistence.Phys.holes η = X then 1 else 0)) (A i) :=
      fun i => HubbardCoexistence.Phys.PhaseMeasure.dia_comm_exOp hcX _
    have hstep : ∀ s : Fin M,
        ‖HubbardCoexistence.Phys.PhaseMeasure.dia
          (fun η : HubbardCoexistence.Phys.TJConf (Site d.toNat L) =>
            if HubbardCoexistence.Phys.holes η = X then 1 else 0) (Φs s)‖ ^ 2 =
        ‖HubbardCoexistence.Phys.Measurement.meas A (e s)
          (HubbardCoexistence.Phys.PhaseMeasure.dia
            (fun η : HubbardCoexistence.Phys.TJConf (Site d.toNat L) =>
              if HubbardCoexistence.Phys.holes η = X then 1 else 0) Φ)‖ ^ 2 := fun s => by
      dsimp only [Φs]
      rw [HubbardCoexistence.Phys.Measurement.commute_meas hcomm]
    simp_rw [hstep]
    rw [hre fun ω => ‖HubbardCoexistence.Phys.Measurement.meas A ω
          (HubbardCoexistence.Phys.PhaseMeasure.dia
            (fun η : HubbardCoexistence.Phys.TJConf (Site d.toNat L) =>
              if HubbardCoexistence.Phys.holes η = X then 1 else 0) Φ)‖ ^ 2,
        HubbardCoexistence.Phys.Measurement.sum_norm_meas (N := q + 1) hN2 hsa]
  -- 3. Spin-dot expectation stability `≤ C q / l^d`.
  · intro x y
    simp_rw [hw_stateExpect (spinDotOp x y)]
    by_cases hxy : x = y
    · subst hxy
      have hdiag : ∀ χ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L),
          stateExpect (spinDotOp x x) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
            (3 / 4 : ℝ) * (‖χ‖ ^ 2 - HubbardCoexistence.Phys.vacProb x (fun η => χ η)) := by
        intro χ
        have hinner_self : ⟪fromAmp g χ, fromAmp g χ⟫_ℂ = ((‖fromAmp g χ‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        rw [stateExpect_pureOp, spinDotOp_diag_on_projected x (fromAmp_mem_projected g χ),
            inner_smul_right, inner_sub_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.sub_re, hinner_self, Complex.ofReal_re,
            ← stateExpect_pureOp, emptyOp_pureOp_fromAmp hg.sq_one, norm_fromAmp_sq hg.sq_one]
      have hvac_sum : ∑ s, HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) =
          HubbardCoexistence.Phys.vacProb x (fun η => Φ η) := by
        simp_rw [HubbardCoexistence.Phys.PhaseMeasure.vacProb_eq]
        have hstep : ∀ s : Fin M,
            ‖HubbardCoexistence.Phys.Measurement.vac x (Φs s)‖ ^ 2 =
            ‖HubbardCoexistence.Phys.Measurement.meas A (e s)
              (HubbardCoexistence.Phys.Measurement.vac x Φ)‖ ^ 2 := fun s => by
          dsimp only [Φs]
          rw [HubbardCoexistence.Phys.Measurement.commute_meas (hvA x)]
        simp_rw [hstep]
        rw [hre fun ω => ‖HubbardCoexistence.Phys.Measurement.meas A ω
              (HubbardCoexistence.Phys.Measurement.vac x Φ)‖ ^ 2,
            HubbardCoexistence.Phys.Measurement.sum_norm_meas (N := q + 1) hN2 hsa]
      rw [← hfrom_Φ, hdiag Φ]
      simp_rw [hdiag (Φs _)]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hvac_sum]
      have hsum_w : ∑ s, ‖Φs s‖ ^ 2 = ‖Φ‖ ^ 2 := by rw [hΦnorm_sq]; exact hw1
      rw [hsum_w, sub_self, abs_zero]
      positivity
    · rw [← hfrom_Φ, spinDotOp_offdiag_pureOp_fromAmp hg.sq_one hg_ex Φ hxy]
      simp_rw [spinDotOp_offdiag_pureOp_fromAmp hg.sq_one hg_ex (Φs _) hxy]
      let cxy : HubbardCoexistence.Phys.TJConf (Site d.toNat L) → ℝ :=
        fun η => if η x ≠ none ∧ η y ≠ none then 1 else 0
      have hcxy_eq : cxy = fun η => if x ∉ HubbardCoexistence.Phys.holes η ∧
          y ∉ HubbardCoexistence.Phys.holes η then 1 else 0 := by
        funext η
        change (if η x ≠ none ∧ η y ≠ none then (1 : ℝ) else 0) =
          if x ∉ HubbardCoexistence.Phys.holes η ∧ y ∉ HubbardCoexistence.Phys.holes η then 1 else 0
        simp only [HubbardCoexistence.Phys.mem_holes]
      have hcomm : ∀ i, Commute (HubbardCoexistence.Phys.PhaseMeasure.dia cxy) (A i) := by
        rw [hcxy_eq]
        exact fun i => HubbardCoexistence.Phys.PhaseMeasure.dia_comm_exOp
          (HubbardCoexistence.Phys.PhaseMeasure.holeFun_comp fun Y => if x ∉ Y ∧ y ∉ Y then 1 else 0) _
      have hocc_sum : ∑ s, ‖HubbardCoexistence.Phys.PhaseMeasure.dia cxy (Φs s)‖ ^ 2 =
          ‖HubbardCoexistence.Phys.PhaseMeasure.dia cxy Φ‖ ^ 2 := by
        have hstep : ∀ s : Fin M,
            ‖HubbardCoexistence.Phys.PhaseMeasure.dia cxy (Φs s)‖ ^ 2 =
            ‖HubbardCoexistence.Phys.Measurement.meas A (e s)
              (HubbardCoexistence.Phys.PhaseMeasure.dia cxy Φ)‖ ^ 2 := fun s => by
          dsimp only [Φs]
          rw [HubbardCoexistence.Phys.Measurement.commute_meas hcomm]
        simp_rw [hstep]
        rw [hre fun ω => ‖HubbardCoexistence.Phys.Measurement.meas A ω
              (HubbardCoexistence.Phys.PhaseMeasure.dia cxy Φ)‖ ^ 2,
            HubbardCoexistence.Phys.Measurement.sum_norm_meas (N := q + 1) hN2 hsa]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hocc_sum]
      have hcancel :
          ((1 / 4 : ℝ) * ‖HubbardCoexistence.Phys.PhaseMeasure.dia cxy Φ‖ ^ 2 -
            (⟪HubbardCoexistence.Phys.Measurement.sing x y Φ, Φ⟫_ℂ).re) -
          ((1 / 4 : ℝ) * ‖HubbardCoexistence.Phys.PhaseMeasure.dia cxy Φ‖ ^ 2 -
            ∑ s, (⟪HubbardCoexistence.Phys.Measurement.sing x y (Φs s), Φs s⟫_ℂ).re) =
          (∑ s, ⟪HubbardCoexistence.Phys.Measurement.sing x y (Φs s), Φs s⟫_ℂ -
            ⟪HubbardCoexistence.Phys.Measurement.sing x y Φ, Φ⟫_ℂ).re := by
        rw [Complex.sub_re, Complex.re_sum]
        ring
      rw [hcancel]
      have hre_le : |(∑ s, ⟪HubbardCoexistence.Phys.Measurement.sing x y (Φs s), Φs s⟫_ℂ -
            ⟪HubbardCoexistence.Phys.Measurement.sing x y Φ, Φ⟫_ℂ).re| ≤
          ‖∑ ω : ι, ⟪HubbardCoexistence.Phys.Measurement.sing x y
              (HubbardCoexistence.Phys.Measurement.meas A ω Φ),
              HubbardCoexistence.Phys.Measurement.meas A ω Φ⟫_ℂ -
            ⟪HubbardCoexistence.Phys.Measurement.sing x y Φ, Φ⟫_ℂ‖ := by
        rw [← hre fun ω => ⟪HubbardCoexistence.Phys.Measurement.sing x y
              (HubbardCoexistence.Phys.Measurement.meas A ω Φ),
              HubbardCoexistence.Phys.Measurement.meas A ω Φ⟫_ℂ]
        exact Complex.abs_re_le_norm _
      refine hre_le.trans ?_
      have hTcard : (({x, y} : Finset (Site d.toNat L)).card : ℝ) ≤ 2 := by
        exact_mod_cast (Finset.card_le_two (a := x) (b := y))
      have hK : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (1 / (2 * (d.toNat : ℝ) * (l : ℝ) ^ d.toNat)) := by
        positivity
      refine (HubbardCoexistence.Phys.PhaseMeasure.norm_sum_inner_meas_sub_le (N := q + 1) hN2 hsa
        (HubbardCoexistence.Phys.Measurement.norm_sing_le x y)
        (ε := 2 * (({x, y} : Finset (Site d.toNat L)).card : ℝ) *
          (((2 * d.toNat : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) *
            (1 / (2 * (d.toNat : ℝ) * (l : ℝ) ^ d.toNat)))))
        (fun a => ?_) Φ).trans ?_
      · refine ⟨HubbardCoexistence.Phys.Measurement.exOp
            (HubbardCoexistence.Phys.PhaseMeasure.awayWt ({x, y} : Finset (Site d.toNat L))
              (HubbardCoexistence.Phys.PhaseMeasure.genWt l a)),
          HubbardCoexistence.Phys.Measurement.exOp_selfAdjoint _,
          sing_comm_away x y (HubbardCoexistence.Phys.PhaseMeasure.genWt l a), ?_⟩
        rw [hA, HubbardCoexistence.Phys.PhaseMeasure.gen_eq]
        exact HubbardCoexistence.Phys.PhaseMeasure.norm_sub_away_le (torusGraph d.toNat L)
          (HubbardCoexistence.Phys.torus_degLe d.toNat L) hK
          (HubbardCoexistence.Phys.PhaseMeasure.genWt_nonneg a)
          (HubbardCoexistence.Phys.PhaseMeasure.genWt_le hd1 hl hlL a)
          (HubbardCoexistence.Phys.PhaseMeasure.genWt_zero a) _
      · rw [hΦnorm_sq, mul_one]
        calc 2 * (2 * (({x, y} : Finset (Site d.toNat L)).card : ℝ) *
              (((2 * d.toNat : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) *
                (1 / (2 * (d.toNat : ℝ) * (l : ℝ) ^ d.toNat)))))
            = 4 * (({x, y} : Finset (Site d.toNat L)).card : ℝ) *
                ((q + 1 : ℕ) : ℝ) / (l : ℝ) ^ d.toNat := by
              push_cast; field_simp; ring
          _ ≤ 4 * 2 * (2 * (q : ℝ)) / (l : ℝ) ^ d.toNat := by gcongr
          _ = 16 * (q : ℝ) / (l : ℝ) ^ d.toNat := by ring
          _ ≤ C * (q : ℝ) / (l : ℝ) ^ d.toNat := by gcongr; linarith
  -- 4. Kinetic energy upper bound.
  · simp_rw [hw_stateExpect (torusKOp d L h)]
    have hK_eq_s : ∀ s, stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (fromAmp g (Φs s))) =
        HubbardCoexistence.Phys.kin (HubbardCoexistence.Phys.stdSign _) (torusGraph d.toNat L)
          (fun η => Φs s η) := fun s => hK_fromAmp (Φs s) (hΦs_supp s)
    simp_rw [hK_eq_s, hKψ_eq]
    rw [hre fun ω => HubbardCoexistence.Phys.kin (HubbardCoexistence.Phys.stdSign _)
          (torusGraph d.toNat L) (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η)]
    refine (HubbardCoexistence.Phys.PhaseMeasure.sum_kin_meas (s := HubbardCoexistence.Phys.stdSign _)
      (HubbardCoexistence.Phys.torus_degLe d.toNat L) hN2
      (HubbardCoexistence.Phys.PhaseMeasure.torWt d.toNat L l)
      (δ := 8 * ((q + 1 : ℕ) : ℝ) / (l : ℝ) ^ d.toNat) (by positivity)
      (fun a x y => HubbardCoexistence.Phys.PhaseMeasure.gen_transport_le hd1 hl hlL a x y)
      hΦsupp).trans ?_
    refine pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ?_) 2
    have he : (((2 * d.toNat : ℕ) : ℝ) / 2 * ((h : ℝ) * ‖Φ‖ ^ 2)) = (d.toNat : ℝ) * (h : ℝ) := by
      rw [hΦnorm_sq]; push_cast; ring
    have hsq : Real.sqrt (d.toNat : ℝ) ≤ (d.toNat : ℝ) := by
      rw [Real.sqrt_le_left hd0.le]; nlinarith
    rw [he, Real.sqrt_mul hd0.le]
    calc 8 * ((q + 1 : ℕ) : ℝ) / (l : ℝ) ^ d.toNat * (Real.sqrt (d.toNat : ℝ) * Real.sqrt (h : ℝ))
        ≤ 8 * (2 * (q : ℝ)) / (l : ℝ) ^ d.toNat * ((d.toNat : ℝ) * Real.sqrt (h : ℝ)) := by gcongr
      _ = 16 * (d.toNat : ℝ) * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ) := by ring
      _ ≤ C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ) := by gcongr; linarith
  -- 5. Nonnegativity of `emptyOp` expectations.
  · intro s x
    exact stateExpect_emptyOp_pureOp_nonneg x (ψs s)
  -- 6. Leakage of vacancies outside `Ωs s`.
  · have hleak_tot :
        ∑ s, ∑ x : Site d.toNat L,
          HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) *
            r s (HubbardCoexistence.Phys.torCell l x) ≤
        C * (l : ℝ) ^ 2 * stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ) +
          C / (q : ℝ) * (h : ℝ) := by
      rw [hKψ_eq, hre fun ω => ∑ x : Site d.toNat L,
            HubbardCoexistence.Phys.vacProb x
              (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η) *
              ((d.toNat : ℝ) * HubbardCoexistence.Phys.Measurement.readAngle
                (ω (HubbardCoexistence.Phys.torCell l x))),
          Finset.sum_comm]
      have h1 : ∀ x : Site d.toNat L,
          ∑ ω : ι, HubbardCoexistence.Phys.vacProb x
              (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η) *
              ((d.toNat : ℝ) * HubbardCoexistence.Phys.Measurement.readAngle
                (ω (HubbardCoexistence.Phys.torCell l x))) ≤
          (d.toNat : ℝ) * (⟪HubbardCoexistence.Phys.Measurement.vac x Φ,
              A (HubbardCoexistence.Phys.torCell l x)
                (HubbardCoexistence.Phys.Measurement.vac x Φ)⟫_ℂ).re +
            C / (q : ℝ) * ‖HubbardCoexistence.Phys.Measurement.vac x Φ‖ ^ 2 := by
        intro x
        have he : ∀ ω : ι,
            HubbardCoexistence.Phys.vacProb x
              (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η) *
              ((d.toNat : ℝ) * HubbardCoexistence.Phys.Measurement.readAngle
                (ω (HubbardCoexistence.Phys.torCell l x))) =
            (d.toNat : ℝ) * (HubbardCoexistence.Phys.Measurement.readAngle
                (ω (HubbardCoexistence.Phys.torCell l x)) *
              ‖HubbardCoexistence.Phys.Measurement.meas A ω
                (HubbardCoexistence.Phys.Measurement.vac x Φ)‖ ^ 2) := by
          intro ω
          rw [HubbardCoexistence.Phys.PhaseMeasure.vacProb_eq,
              HubbardCoexistence.Phys.Measurement.commute_meas (hvA x)]; ring
        simp_rw [he]
        rw [← Finset.mul_sum]
        have h2 := (abs_le.mp (HubbardCoexistence.Phys.Measurement.reading_mean (N := q + 1) hN2
          hsa hcm (HubbardCoexistence.Phys.torCell l x)
          (HubbardCoexistence.Phys.PhaseMeasure.torOp_nonneg _)
          (HubbardCoexistence.Phys.PhaseMeasure.torOp_le_one _)
          (HubbardCoexistence.Phys.Measurement.vac x Φ))).2
        have h3 := mul_le_mul_of_nonneg_left h2 hd0.le
        have h4 := mul_le_mul_of_nonneg_right h13 (sq_nonneg ‖HubbardCoexistence.Phys.Measurement.vac x Φ‖)
        linarith
      refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum (s := Finset.univ) (a := C / (q : ℝ)),
          HubbardCoexistence.Phys.PhaseMeasure.sum_vac_card hΦsupp, hΦnorm_sq, mul_one]
      refine add_le_add ((hleak L l (HubbardCoexistence.Phys.stdSign _) Φ hl h100l).trans ?_) le_rfl
      have hk : 0 ≤ HubbardCoexistence.Phys.kin (HubbardCoexistence.Phys.stdSign _)
          (torusGraph d.toNat L) (fun η => Φ η) :=
        HubbardCoexistence.Phys.Split.kin_nonneg _ _
      gcongr
      linarith
    have hmarkov :
        ∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
        (2 / η₁) * ∑ s, ∑ x : Site d.toNat L,
          HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) *
            r s (HubbardCoexistence.Phys.torCell l x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ x ∈ (Ωs s)ᶜ, w s * stateExpect (emptyOp x) (ρs s)
          = ∑ x ∈ (Ωs s)ᶜ, HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hw_stateExpect (emptyOp x) s, emptyOp_pureOp_fromAmp hg.sq_one]
        _ ≤ ∑ x ∈ (Ωs s)ᶜ,
              (2 / η₁) * (HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) *
                r s (HubbardCoexistence.Phys.torCell l x)) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hge : η₁ / 2 ≤ r s (HubbardCoexistence.Phys.torCell l x) := by
              have hnot : ¬(r s (HubbardCoexistence.Phys.torCell l x) < η₁ / 2) := by
                simpa [Ωs] using hx
              exact not_lt.mp hnot
            have h1le : 1 ≤ (2 / η₁) * r s (HubbardCoexistence.Phys.torCell l x) := by
              have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 2 / η₁)
              have heq : (2 / η₁) * (η₁ / 2) = 1 := by field_simp [hη₁.ne']
              linarith
            have hvp : 0 ≤ HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) :=
              HubbardCoexistence.Phys.Split.vacProb_nonneg _ _
            have hmul := mul_le_mul_of_nonneg_left h1le hvp
            linarith
        _ ≤ ∑ x : Site d.toNat L,
              (2 / η₁) * (HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) *
                r s (HubbardCoexistence.Phys.torCell l x)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => ?_
            have hvp : 0 ≤ HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) :=
              HubbardCoexistence.Phys.Split.vacProb_nonneg _ _
            have hr0 : 0 ≤ r s (HubbardCoexistence.Phys.torCell l x) :=
              mul_nonneg hd0.le (HubbardCoexistence.Phys.Measurement.readAngle_nonneg _)
            positivity
    exact hmarkov.trans (mul_le_mul_of_nonneg_left hleak_tot (by positivity))
  -- 7. Exchange energy upper bound in terms of `∑ s, w s * |Ωs s|`.
  · rw [← hfrom_Φ, hEx_fromAmp Φ]
    have hsum_cells := (Hsum L l (fun η => Φ η) hL3 hl hlL).2
    rw [hΦnsq, mul_one, ← hN_eq] at hsum_cells
    have hcell_eq : ∀ (i : Fin d.toNat → Fin (L + 1))
        (χ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L)),
        HubbardCoexistence.Phys.cellSinglets l i (fun η => χ η) =
          (d.toNat : ℝ) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) *
            (⟪χ, A i χ⟫_ℂ).re :=
      fun i χ => HubbardCoexistence.Phys.PhaseMeasure.cellSinglets_eq hd1 i χ
    have hcell_pres : ∀ i,
        HubbardCoexistence.Phys.cellSinglets l i (fun η => Φ η) =
        ∑ s, HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η) := by
      intro i
      symm
      rw [hre fun ω => HubbardCoexistence.Phys.cellSinglets l i
            (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η)]
      have h1 := congrArg Complex.re
        (HubbardCoexistence.Phys.PhaseMeasure.sum_inner_meas_comm (N := q + 1) hN2 hsa (hcm i) Φ)
      rw [Complex.re_sum] at h1
      have h2 : ∀ χ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L),
          (⟪A i χ, χ⟫_ℂ).re = (⟪χ, A i χ⟫_ℂ).re := fun χ => by
        rw [← inner_conj_symm, Complex.conj_re]
      simp_rw [h2] at h1
      simp_rw [hcell_eq]
      rw [← Finset.mul_sum, h1]
    have hcell_err : ∀ i,
        ∑ s, |HubbardCoexistence.Phys.cellSinglets l i (fun η => Φs s η) -
            r s i * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) * w s| ≤
          C / (q : ℝ) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) := by
      intro i
      have h1 := HubbardCoexistence.Phys.PhaseMeasure.sum_expect_err (N := q + 1) hN2 hsa hcm i
        (HubbardCoexistence.Phys.PhaseMeasure.torOp_nonneg i)
        (HubbardCoexistence.Phys.PhaseMeasure.torOp_le_one i) Φ
      rw [hΦnorm_sq, mul_one] at h1
      rw [hre fun ω => |HubbardCoexistence.Phys.cellSinglets l i
            (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η) -
            (d.toNat : ℝ) * HubbardCoexistence.Phys.Measurement.readAngle (ω i) *
              (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) *
              ‖HubbardCoexistence.Phys.Measurement.meas A ω Φ‖ ^ 2|]
      have h2 : ∀ ω : ι,
          |HubbardCoexistence.Phys.cellSinglets l i
            (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η) -
            (d.toNat : ℝ) * HubbardCoexistence.Phys.Measurement.readAngle (ω i) *
              (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) *
              ‖HubbardCoexistence.Phys.Measurement.meas A ω Φ‖ ^ 2| =
          (d.toNat : ℝ) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) *
            |(⟪HubbardCoexistence.Phys.Measurement.meas A ω Φ,
                A i (HubbardCoexistence.Phys.Measurement.meas A ω Φ)⟫_ℂ).re -
              HubbardCoexistence.Phys.Measurement.readAngle (ω i) *
                ‖HubbardCoexistence.Phys.Measurement.meas A ω Φ‖ ^ 2| := by
        intro ω
        rw [hcell_eq, ← abs_of_nonneg (by positivity :
              (0 : ℝ) ≤ (d.toNat : ℝ) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ)),
            ← abs_mul, abs_of_nonneg (by positivity :
              (0 : ℝ) ≤ (d.toNat : ℝ) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ))]
        congr 1; ring
      simp_rw [h2]
      rw [← Finset.mul_sum]
      calc _ ≤ (d.toNat : ℝ) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) *
              (13 / ((q + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((d.toNat : ℝ) * (13 / ((q + 1 : ℕ) : ℝ))) *
              (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) := by ring
        _ ≤ (C / (q : ℝ)) * (HubbardCoexistence.Phys.cellCard d.toNat L l i : ℝ) :=
            mul_le_mul_of_nonneg_right h13 (by positivity)
    exact exchange_bound_of_cells hL3 hl hlL hq0 hη₁ hCcell (by linarith) Φ Φs r hΦnsq hw1
      (fun i φ => Hcell L l i φ hL3 hl hlL) hsum_cells hcell_pres hcell_err

/-- Finite-volume block singlet measurement on a projected `h`-hole density operator `ρ`. -/
private lemma density_torus_measurement (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L l q h : ℕ) [NeZero L] (η₁ : ℝ)
        (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))),
        IsEvenTorusSize L → 1 ≤ l → 100 * l ≤ L → 1 ≤ q →
        1 ≤ h → h ≤ torusSites d L →
        0 < η₁ → η₁ < exchangeDensity d.toNat →
        ρ.IsPositive → LinearMap.trace ℂ (Fock (Site d.toNat L × Fin 2)) ρ = 1 →
        LinearMap.range ρ ≤ projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
        0 ≤ stateExpect (torusKOp d L h) ρ ∧
        ∃ (M : ℕ) (w : Fin M → ℝ)
          (ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
          (Ωs : Fin M → Finset (Site d.toNat L)),
          (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
          (∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
            LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
              electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
          (∀ X : Finset (Site d.toNat L), holeSetProb ρ X = ∑ s, w s * holeSetProb (ρs s) X) ∧
          (∀ x y : Site d.toNat L,
            |stateExpect (spinDotOp x y) ρ - ∑ s, w s * stateExpect (spinDotOp x y) (ρs s)| ≤
              C * (q : ℝ) / (l : ℝ) ^ d.toNat) ∧
          (∑ s, w s * stateExpect (torusKOp d L h) (ρs s) ≤
            (Real.sqrt (stateExpect (torusKOp d L h) ρ) +
              C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)) ^ 2) ∧
          (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs s)) ∧
          (∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
            (2 / η₁) * (C * (l : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ + C / (q : ℝ) * (h : ℝ))) ∧
          (stateExpect (exchangeOp (torusGraph d.toNat L)) ρ ≤
            exchangeDensity d.toNat * (torusSites d L : ℝ) -
              (exchangeDensity d.toNat - η₁) * ∑ s, w s * ((Ωs s).card : ℝ) +
              C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) := by
  obtain ⟨C, hCpos, hpure⟩ := pure_torus_measurement d
  refine ⟨C, hCpos, fun L l q h _ η₁ ρ hL hl h100l hq hh1 hhN hη₁ hη₁a hpos htr hrange => ?_⟩
  obtain ⟨k, p, ψ, hp0, hp1, hψ, hρeq⟩ := density_spectral_decomp hpos htr hrange
  have hstep : ∀ a : Fin k,
      0 ≤ stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) ∧
      ∃ (M : ℕ) (w : Fin M → ℝ)
        (ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
        (Ωs : Fin M → Finset (Site d.toNat L)),
        (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
        (∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
          LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
            electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
        (∀ X : Finset (Site d.toNat L),
          holeSetProb (HubbardCoexistence.Phys.pureOp (ψ a)) X = ∑ s, w s * holeSetProb (ρs s) X) ∧
        (∀ x y : Site d.toNat L,
          |stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp (ψ a)) -
            ∑ s, w s * stateExpect (spinDotOp x y) (ρs s)| ≤
            C * (q : ℝ) / (l : ℝ) ^ d.toNat) ∧
        (∑ s, w s * stateExpect (torusKOp d L h) (ρs s) ≤
          (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) +
            C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)) ^ 2) ∧
        (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs s)) ∧
        (∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
          (2 / η₁) * (C * (l : ℝ) ^ 2 *
            stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) +
            C / (q : ℝ) * (h : ℝ))) ∧
        (stateExpect (exchangeOp (torusGraph d.toNat L)) (HubbardCoexistence.Phys.pureOp (ψ a)) ≤
          exchangeDensity d.toNat * (torusSites d L : ℝ) -
            (exchangeDensity d.toNat - η₁) * ∑ s, w s * ((Ωs s).card : ℝ) +
            C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) :=
    fun a => hpure L l q h η₁ (ψ a) hL hl h100l hq hh1 hhN hη₁ hη₁a (hψ a).1 (hψ a).2
  let M_a : Fin k → ℕ := fun a => (hstep a).2.choose
  let w_a : ∀ a : Fin k, Fin (M_a a) → ℝ := fun a => (hstep a).2.choose_spec.choose
  let ρs_a : ∀ a : Fin k, Fin (M_a a) → Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
    fun a => (hstep a).2.choose_spec.choose_spec.choose
  let Ωs_a : ∀ a : Fin k, Fin (M_a a) → Finset (Site d.toNat L) :=
    fun a => (hstep a).2.choose_spec.choose_spec.choose_spec.choose
  have hspec : ∀ a : Fin k,
      (∀ s, 0 ≤ w_a a s) ∧ (∑ s, w_a a s = 1) ∧
      (∀ s, (ρs_a a s).IsPositive ∧ LinearMap.trace ℂ _ (ρs_a a s) = 1 ∧
        LinearMap.range (ρs_a a s) ≤ projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
      (∀ X : Finset (Site d.toNat L),
        holeSetProb (HubbardCoexistence.Phys.pureOp (ψ a)) X = ∑ s, w_a a s * holeSetProb (ρs_a a s) X) ∧
      (∀ x y : Site d.toNat L,
        |stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp (ψ a)) -
          ∑ s, w_a a s * stateExpect (spinDotOp x y) (ρs_a a s)| ≤
          C * (q : ℝ) / (l : ℝ) ^ d.toNat) ∧
      (∑ s, w_a a s * stateExpect (torusKOp d L h) (ρs_a a s) ≤
        (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) +
          C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)) ^ 2) ∧
      (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs_a a s)) ∧
      (∑ s, w_a a s * ∑ x ∈ (Ωs_a a s)ᶜ, stateExpect (emptyOp x) (ρs_a a s) ≤
        (2 / η₁) * (C * (l : ℝ) ^ 2 *
          stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) +
          C / (q : ℝ) * (h : ℝ))) ∧
      (stateExpect (exchangeOp (torusGraph d.toNat L)) (HubbardCoexistence.Phys.pureOp (ψ a)) ≤
        exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) * ∑ s, w_a a s * ((Ωs_a a s).card : ℝ) +
          C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) :=
    fun a => (hstep a).2.choose_spec.choose_spec.choose_spec.choose_spec
  have hKρ_eq : stateExpect (torusKOp d L h) ρ =
      ∑ a : Fin k, p a * stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) := by
    rw [hρeq, stateExpect_sum_real_smul]
  have hKρ0 : 0 ≤ stateExpect (torusKOp d L h) ρ := by
    rw [hKρ_eq]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hp0 a) (hstep a).1
  refine ⟨hKρ0, ?_⟩
  let ι := Σ a : Fin k, Fin (M_a a)
  let M_tot := Fintype.card ι
  let e : Fin M_tot ≃ ι := (Fintype.equivFin ι).symm
  let W : Fin M_tot → ℝ := fun s => p (e s).1 * w_a (e s).1 (e s).2
  let R : Fin M_tot → Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
    fun s => ρs_a (e s).1 (e s).2
  let O : Fin M_tot → Finset (Site d.toNat L) := fun s => Ωs_a (e s).1 (e s).2
  have hsum_e : ∀ g : (a : Fin k) → Fin (M_a a) → ℝ,
      ∑ s : Fin M_tot, g (e s).1 (e s).2 = ∑ a : Fin k, ∑ t : Fin (M_a a), g a t := by
    intro g
    rw [Equiv.sum_comp e (fun z : ι => g z.1 z.2), Fintype.sum_sigma]
  refine ⟨M_tot, W, R, O, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    exact mul_nonneg (hp0 (e s).1) ((hspec (e s).1).1 (e s).2)
  · rw [hsum_e (fun a t => p a * w_a a t)]
    have h1 : ∀ a : Fin k, ∑ t : Fin (M_a a), p a * w_a a t = p a := fun a => by
      rw [← Finset.mul_sum, (hspec a).2.1, mul_one]
    simp_rw [h1]
    exact hp1
  · intro s
    exact (hspec (e s).1).2.2.1 (e s).2
  · intro X
    rw [hρeq, holeSetProb_sum_real_smul,
        hsum_e (fun a t => (p a * w_a a t) * holeSetProb (ρs_a a t) X)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(hspec a).2.2.2.1 X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  · intro x y
    rw [hρeq, stateExpect_sum_real_smul,
        hsum_e (fun a t => (p a * w_a a t) * stateExpect (spinDotOp x y) (ρs_a a t))]
    have hdiff :
        ∑ a : Fin k, p a * stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp (ψ a)) -
          ∑ a : Fin k, ∑ t : Fin (M_a a), (p a * w_a a t) * stateExpect (spinDotOp x y) (ρs_a a t) =
        ∑ a : Fin k, p a * (stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp (ψ a)) -
          ∑ t : Fin (M_a a), w_a a t * stateExpect (spinDotOp x y) (ρs_a a t)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hdiff]
    calc |∑ a : Fin k, p a * (stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp (ψ a)) -
            ∑ t : Fin (M_a a), w_a a t * stateExpect (spinDotOp x y) (ρs_a a t))|
        ≤ ∑ a : Fin k, |p a * (stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp (ψ a)) -
            ∑ t : Fin (M_a a), w_a a t * stateExpect (spinDotOp x y) (ρs_a a t))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : Fin k, p a * |stateExpect (spinDotOp x y) (HubbardCoexistence.Phys.pureOp (ψ a)) -
            ∑ t : Fin (M_a a), w_a a t * stateExpect (spinDotOp x y) (ρs_a a t)| := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [abs_mul, abs_of_nonneg (hp0 a)]
      _ ≤ ∑ a : Fin k, p a * (C * (q : ℝ) / (l : ℝ) ^ d.toNat) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ((hspec a).2.2.2.2.1 x y) (hp0 a)
      _ = C * (q : ℝ) / (l : ℝ) ^ d.toNat := by
          rw [← Finset.sum_mul, hp1, one_mul]
  · let B : ℝ := C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)
    have hB0 : 0 ≤ B := by positivity
    rw [hsum_e (fun a t => (p a * w_a a t) * stateExpect (torusKOp d L h) (ρs_a a t))]
    have h1 :
        ∑ a : Fin k, ∑ t : Fin (M_a a), (p a * w_a a t) * stateExpect (torusKOp d L h) (ρs_a a t) ≤
        ∑ a : Fin k, p a *
          (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) + B) ^ 2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      have heq : ∑ t : Fin (M_a a), (p a * w_a a t) * stateExpect (torusKOp d L h) (ρs_a a t) =
          p a * ∑ t : Fin (M_a a), w_a a t * stateExpect (torusKOp d L h) (ρs_a a t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hspec a).2.2.2.2.2.1 (hp0 a)
    have h2 :
        ∑ a : Fin k, p a *
          (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) + B) ^ 2 =
        stateExpect (torusKOp d L h) ρ +
          2 * B * (∑ a : Fin k, p a *
            Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))) +
          B ^ 2 := by
      have hterm : ∀ a : Fin k,
          p a * (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) + B) ^ 2 =
            p a * stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) +
              2 * B * (p a *
                Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))) +
              p a * B ^ 2 := by
        intro a
        have hsq := Real.sq_sqrt (hstep a).1
        calc p a * (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) + B) ^ 2
            = p a * Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) ^ 2 +
                2 * B * (p a *
                  Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))) +
                p a * B ^ 2 := by ring
          _ = p a * stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) +
                2 * B * (p a *
                  Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))) +
                p a * B ^ 2 := by rw [hsq]
      simp only [hterm, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.sum_mul, hp1, one_mul, hKρ_eq]
    have hjensen :
        ∑ a : Fin k, p a *
          Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) ≤
        Real.sqrt (stateExpect (torusKOp d L h) ρ) := by
      rw [hKρ_eq]
      exact sum_mul_sqrt_le Finset.univ p
        (fun a => stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))
        (fun a _ => hp0 a) hp1 (fun a _ => (hstep a).1)
    have h3 : (Real.sqrt (stateExpect (torusKOp d L h) ρ) + B) ^ 2 =
        stateExpect (torusKOp d L h) ρ + 2 * B * Real.sqrt (stateExpect (torusKOp d L h) ρ) + B ^ 2 := by
      have hsq := Real.sq_sqrt hKρ0
      nlinarith
    have h4 :
        2 * B * (∑ a : Fin k, p a *
          Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)))) ≤
        2 * B * Real.sqrt (stateExpect (torusKOp d L h) ρ) :=
      mul_le_mul_of_nonneg_left hjensen (by positivity)
    linarith only [h1, h2, h3, h4]
  · intro s x
    exact (hspec (e s).1).2.2.2.2.2.2.1 (e s).2 x
  · rw [hsum_e (fun a t => (p a * w_a a t) * ∑ x ∈ (Ωs_a a t)ᶜ, stateExpect (emptyOp x) (ρs_a a t))]
    have h1 :
        ∑ a : Fin k, ∑ t : Fin (M_a a), (p a * w_a a t) * ∑ x ∈ (Ωs_a a t)ᶜ, stateExpect (emptyOp x) (ρs_a a t) ≤
        ∑ a : Fin k, p a * ((2 / η₁) * (C * (l : ℝ) ^ 2 *
          stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) + C / (q : ℝ) * (h : ℝ))) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have heq : ∑ t : Fin (M_a a), (p a * w_a a t) * ∑ x ∈ (Ωs_a a t)ᶜ, stateExpect (emptyOp x) (ρs_a a t) =
          p a * ∑ t : Fin (M_a a), w_a a t * ∑ x ∈ (Ωs_a a t)ᶜ, stateExpect (emptyOp x) (ρs_a a t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hspec a).2.2.2.2.2.2.2.1 (hp0 a)
    have h2 :
        ∑ a : Fin k, p a * ((2 / η₁) * (C * (l : ℝ) ^ 2 *
          stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) + C / (q : ℝ) * (h : ℝ))) =
        (2 / η₁) * (C * (l : ℝ) ^ 2 * stateExpect (torusKOp d L h) ρ + C / (q : ℝ) * (h : ℝ)) := by
      have hterm : ∀ a : Fin k,
          p a * ((2 / η₁) * (C * (l : ℝ) ^ 2 *
            stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a)) + C / (q : ℝ) * (h : ℝ))) =
          (2 / η₁) * (C * (l : ℝ) ^ 2) *
            (p a * stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (ψ a))) +
          p a * ((2 / η₁) * (C / (q : ℝ) * (h : ℝ))) := fun a => by ring
      simp only [hterm, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.sum_mul, hp1, one_mul, ← hKρ_eq]
      ring
    linarith only [h1, h2]
  · rw [hρeq, stateExpect_sum_real_smul, hsum_e (fun a t => (p a * w_a a t) * ((Ωs_a a t).card : ℝ))]
    have h1 :
        ∑ a : Fin k, p a * stateExpect (exchangeOp (torusGraph d.toNat L)) (HubbardCoexistence.Phys.pureOp (ψ a)) ≤
        ∑ a : Fin k, p a * (exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) * ∑ t : Fin (M_a a), w_a a t * ((Ωs_a a t).card : ℝ) +
          C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hspec a).2.2.2.2.2.2.2.2 (hp0 a)
    have h2 :
        ∑ a : Fin k, p a * (exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) * ∑ t : Fin (M_a a), w_a a t * ((Ωs_a a t).card : ℝ) +
          C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) =
        exchangeDensity d.toNat * (torusSites d L : ℝ) -
          (exchangeDensity d.toNat - η₁) *
            ∑ a : Fin k, ∑ t : Fin (M_a a), (p a * w_a a t) * ((Ωs_a a t).card : ℝ) +
          C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ)) := by
      have hterm : ∀ a : Fin k,
          p a * (exchangeDensity d.toNat * (torusSites d L : ℝ) -
            (exchangeDensity d.toNat - η₁) * ∑ t : Fin (M_a a), w_a a t * ((Ωs_a a t).card : ℝ) +
            C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) =
          p a * (exchangeDensity d.toNat * (torusSites d L : ℝ) +
            C * (torusSites d L : ℝ) * (1 / (l : ℝ) + 1 / (q : ℝ))) -
          (exchangeDensity d.toNat - η₁) *
            (∑ t : Fin (M_a a), (p a * w_a a t) * ((Ωs_a a t).card : ℝ)) := by
        intro a
        have hmul : p a * ∑ t : Fin (M_a a), w_a a t * ((Ωs_a a t).card : ℝ) =
            ∑ t : Fin (M_a a), (p a * w_a a t) * ((Ωs_a a t).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [mul_add, mul_sub, show p a * ((exchangeDensity d.toNat - η₁) *
              ∑ t : Fin (M_a a), w_a a t * ((Ωs_a a t).card : ℝ)) =
            (exchangeDensity d.toNat - η₁) *
              (p a * ∑ t : Fin (M_a a), w_a a t * ((Ωs_a a t).card : ℝ)) by ring, hmul]
        ring
      simp only [hterm, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hp1, one_mul]
      ring
    linarith only [h1, h2]

private lemma block_meas_cube_bound (d : Dim) (c : ℝ) (hc : 0 < c)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (U : ℕ → ℝ) (hU : ∀ n, 0 < U n) (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (hR : Tendsto (fun n => polaronR d (U n)) atTop atTop)
    (hc_lim : Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop (𝓝 c)) :
    ∃ C_tr : ℝ, 0 < C_tr ∧ ∀ᶠ n in atTop,
      torusF d (L n) (U n) (h n) - torusF d (L n) (U n) 0 + 2 * d.toReal * (h n : ℝ) ≤
        C_tr * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
  have hdreal : d.toReal = (d.toNat : ℝ) := dim_toReal_eq d
  have hdpos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hJ_pos : ∀ n, 0 < exchangeJ (U n) := fun n => div_pos (by norm_num) (hU n)
  have hR_pos : ∀ n, 0 < polaronR d (U n) := fun n => Real.rpow_pos_of_pos (hJ_pos n) _
  have hL_pos : ∀ n, (0 : ℝ) < (L n : ℝ) := fun n => Nat.cast_pos.mpr (NeZero.pos (L n))
  have hN_pos : ∀ n, (0 : ℝ) < (torusSites d (L n) : ℝ) := fun n => by
    unfold torusSites; push_cast; exact pow_pos (hL_pos n) _
  have hRpow_J : ∀ n, polaronR d (U n) ^ (-(d.toReal + 2)) = exchangeJ (U n) := fun n => by
    unfold polaronR
    rw [← Real.rpow_mul (hJ_pos n).le]
    have hd2 : d.toReal + 2 ≠ 0 := by cases d <;> norm_num [Dim.toReal]
    have hexp : -(1 : ℝ) / (d.toReal + 2) * -(d.toReal + 2) = 1 := by
      rw [neg_div, neg_mul_neg, one_div_mul_cancel hd2]
    rw [hexp, Real.rpow_one]
  have hR2_inv : ∀ n, polaronR d (U n) ^ (-2 : ℤ) = (polaronR d (U n) ^ 2)⁻¹ := fun n => by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast]
  have h_mul_Rneg2 : ∀ n,
      (h n : ℝ) * polaronR d (U n) ^ (-2 : ℤ) =
        (holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) *
          ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := fun n => by
    have hR0 := hR_pos n
    have hN0 := (hN_pos n).ne'
    have hRprod : polaronR d (U n) ^ (-2 : ℤ) = polaronR d (U n) ^ d.toReal * exchangeJ (U n) := by
      rw [← hRpow_J n, ← Real.rpow_intCast, ← Real.rpow_add hR0]
      congr 1; push_cast; ring
    rw [hRprod]
    unfold holeDensity
    field_simp [hN0] <;> ring
  obtain ⟨C_ct, hCct_pos, hCct⟩ := HubbardCoexistence.Phys.cube_trial d
  set γ : ℝ := min 1 ((2 * c) ^ (-(1 / d.toReal)))
  have hγ_pos : 0 < γ := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hγ_le1 : γ ≤ 1 := min_le_left _ _
  have hγ_lec : γ ≤ (2 * c) ^ (-(1 / d.toReal)) := min_le_right _ _
  set C_tr : ℝ := C_ct * (4 / γ ^ 2 + 1) * (2 * c)
  have hCtr_pos : 0 < C_tr := by positivity
  refine ⟨C_tr, hCtr_pos, ?_⟩
  have hev_c2 : ∀ᶠ n in atTop, holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal ≤ 2 * c := by
    filter_upwards [hc_lim.eventually (gt_mem_nhds (show c < 2 * c by linarith))] with n hn
    exact hn.le
  filter_upwards [hR.eventually_ge_atTop (2 / γ), hev_c2] with n hRγ hc2
  have hR0 := hR_pos n
  have hγR2 : 2 ≤ γ * polaronR d (U n) := by
    have := mul_le_mul_of_nonneg_left hRγ hγ_pos.le
    rwa [mul_div_cancel₀ _ hγ_pos.ne'] at this
  set s := ⌊γ * polaronR d (U n)⌋₊
  have hs1 : 1 ≤ s := Nat.le_floor (by norm_num; linarith)
  have hs_le : (s : ℝ) ≤ γ * polaronR d (U n) := Nat.floor_le (by linarith)
  have hs_ge : (1 / 2 : ℝ) * γ * polaronR d (U n) ≤ (s : ℝ) := by
    linarith [Nat.lt_floor_add_one (γ * polaronR d (U n))]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hfit : (h n : ℝ) ^ ((1 : ℝ) / d.toReal) * (s : ℝ) ≤ (L n : ℝ) := by
    have hh_le_r : (h n : ℝ) ≤ (2 * c) * ((L n : ℝ) / polaronR d (U n)) ^ d.toReal := by
      have h1 := hc2
      unfold holeDensity torusSites at h1
      push_cast at h1
      rw [Real.div_rpow (hL_pos n).le hR0.le, hdreal, Real.rpow_natCast, Real.rpow_natCast]
      have hLd_pos : (0 : ℝ) < (L n : ℝ) ^ d.toNat := pow_pos (hL_pos n) _
      have hRd_pos : (0 : ℝ) < polaronR d (U n) ^ d.toNat := pow_pos hR0 _
      have hRd_eq : polaronR d (U n) ^ d.toReal = polaronR d (U n) ^ d.toNat := by
        rw [hdreal, Real.rpow_natCast]
      rw [hRd_eq] at h1
      have h2 : (h n : ℝ) * polaronR d (U n) ^ d.toNat / (L n : ℝ) ^ d.toNat ≤ 2 * c := by
        simpa [div_mul_eq_mul_div] using h1
      have h3 : (h n : ℝ) * polaronR d (U n) ^ d.toNat ≤ 2 * c * (L n : ℝ) ^ d.toNat :=
        (div_le_iff₀ hLd_pos).mp h2
      rw [mul_div_assoc', le_div_iff₀ hRd_pos]
      exact h3
    have hbase_nn : 0 ≤ (L n : ℝ) / polaronR d (U n) := div_nonneg (hL_pos n).le hR0.le
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg (h n)) hh_le_r
      (by positivity : (0 : ℝ) ≤ 1 / d.toReal)
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * c) (Real.rpow_nonneg hbase_nn _),
        ← Real.rpow_mul hbase_nn, mul_one_div_cancel hdpos.ne', Real.rpow_one] at hpow
    have hprod_c : (2 * c) ^ ((1 : ℝ) / d.toReal) * (2 * c) ^ (-(1 / d.toReal)) = 1 := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2 * c), add_neg_cancel, Real.rpow_zero]
    calc (h n : ℝ) ^ ((1 : ℝ) / d.toReal) * (s : ℝ)
        ≤ ((2 * c) ^ ((1 : ℝ) / d.toReal) * ((L n : ℝ) / polaronR d (U n))) *
            ((2 * c) ^ (-(1 / d.toReal)) * polaronR d (U n)) :=
          mul_le_mul hpow (hs_le.trans (mul_le_mul_of_nonneg_right hγ_lec hR0.le)) hs_pos.le (by positivity)
      _ = ((2 * c) ^ ((1 : ℝ) / d.toReal) * (2 * c) ^ (-(1 / d.toReal))) *
            ((L n : ℝ) / polaronR d (U n) * polaronR d (U n)) := by ring
      _ = (L n : ℝ) := by rw [hprod_c, one_mul, div_mul_cancel₀ _ hR0.ne']
  have hct := hCct (L n) (exchangeJ (U n)) (h n) s (hL n) (hJ_pos n) (hh n).1 (hh n).2 hs1 hfit
  rw [← torusF_eq_eTJ d (L n) (hL n).2 (U n) (h n) (hh n).2,
      ← torusF_eq_eTJ d (L n) (hL n).2 (U n) 0 (Nat.zero_le _)] at hct
  have hs_neg2 : (s : ℝ) ^ (-(2 : ℝ)) ≤ (4 / γ ^ 2) * polaronR d (U n) ^ (-2 : ℤ) := by
    rw [Real.rpow_neg hs_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hR2_inv n]
    have hsq : ((1 / 2 : ℝ) * γ * polaronR d (U n)) ^ 2 ≤ (s : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs_ge 2
    have hinv : 1 / (s : ℝ) ^ 2 ≤ 1 / ((1 / 2 : ℝ) * γ * polaronR d (U n)) ^ 2 :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    have heq1 : ((s : ℝ) ^ 2)⁻¹ = 1 / (s : ℝ) ^ 2 := (one_div _).symm
    have heq2 : 1 / ((1 / 2 : ℝ) * γ * polaronR d (U n)) ^ 2 = (4 / γ ^ 2) * (polaronR d (U n) ^ 2)⁻¹ := by
      field_simp [hγ_pos.ne', hR0.ne'] <;> ring
    linarith
  have hs_d : exchangeJ (U n) * (s : ℝ) ^ d.toReal ≤ polaronR d (U n) ^ (-2 : ℤ) := by
    have hsR : (s : ℝ) ≤ polaronR d (U n) := by nlinarith
    have hsd : (s : ℝ) ^ d.toReal ≤ polaronR d (U n) ^ d.toReal :=
      Real.rpow_le_rpow hs_pos.le hsR hdpos.le
    have h1 : exchangeJ (U n) * (s : ℝ) ^ d.toReal ≤ exchangeJ (U n) * polaronR d (U n) ^ d.toReal :=
      mul_le_mul_of_nonneg_left hsd (hJ_pos n).le
    have h2 : exchangeJ (U n) * polaronR d (U n) ^ d.toReal = polaronR d (U n) ^ (-2 : ℤ) := by
      rw [← hRpow_J n, ← Real.rpow_add hR0, ← Real.rpow_intCast]
      congr 1; push_cast; ring
    linarith
  have hsum_s : (s : ℝ) ^ (-(2 : ℝ)) + exchangeJ (U n) * (s : ℝ) ^ d.toReal ≤
      (4 / γ ^ 2 + 1) * polaronR d (U n) ^ (-2 : ℤ) := by linarith
  have hmain : C_ct * (h n : ℝ) * ((s : ℝ) ^ (-(2 : ℝ)) + exchangeJ (U n) * (s : ℝ) ^ d.toReal) ≤
      C_tr * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
    have h1 : C_ct * (h n : ℝ) * ((s : ℝ) ^ (-(2 : ℝ)) + exchangeJ (U n) * (s : ℝ) ^ d.toReal) ≤
        C_ct * (4 / γ ^ 2 + 1) * ((h n : ℝ) * polaronR d (U n) ^ (-2 : ℤ)) := by
      have := mul_le_mul_of_nonneg_left hsum_s (mul_nonneg hCct_pos.le (Nat.cast_nonneg (h n)))
      linarith
    rw [h_mul_Rneg2 n] at h1
    have hNJ_nn : 0 ≤ (torusSites d (L n) : ℝ) * exchangeJ (U n) :=
      mul_nonneg (hN_pos n).le (hJ_pos n).le
    have h2 : C_ct * (4 / γ ^ 2 + 1) *
        ((holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) *
          ((torusSites d (L n) : ℝ) * exchangeJ (U n))) ≤
        C_ct * (4 / γ ^ 2 + 1) * ((2 * c) * ((torusSites d (L n) : ℝ) * exchangeJ (U n))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc2 hNJ_nn) (by positivity)
    have h3 : C_ct * (4 / γ ^ 2 + 1) * ((2 * c) * ((torusSites d (L n) : ℝ) * exchangeJ (U n))) =
        C_tr * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      simp only [C_tr]; ring
    linarith
  linarith

private lemma block_meas_scales_ev (d : Dim)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (U : ℕ → ℝ) (hU : ∀ n, 0 < U n)
    (hR : Tendsto (fun n => polaronR d (U n)) atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop) :
    let l : ℕ → ℕ := fun n => ⌊polaronR d (U n) ^ (3 / 4 : ℝ)⌋₊
    let q : ℕ → ℕ := fun n => ⌊polaronR d (U n) ^ (1 / 4 : ℝ)⌋₊
    ∀ᶠ n in atTop,
      (1 ≤ l n ∧ 100 * l n ≤ L n ∧ 1 ≤ q n) ∧
      1 ≤ polaronR d (U n) ∧
      (q n : ℝ) * polaronR d (U n) / (l n : ℝ) ^ d.toNat ≤
        (2 : ℝ) ^ d.toNat * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ ∧
      (l n : ℝ) ^ 2 / polaronR d (U n) ^ 2 ≤ (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ ∧
      1 / (l n : ℝ) ≤ 2 * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ ∧
      1 / (q n : ℝ) ≤ 2 * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ := by
  intro l q
  have hJ_pos : ∀ n, 0 < exchangeJ (U n) := fun n => div_pos (by norm_num) (hU n)
  have hR_pos : ∀ n, 0 < polaronR d (U n) := fun n => Real.rpow_pos_of_pos (hJ_pos n) _
  have hR_qtr_tendsto : Tendsto (fun n => polaronR d (U n) ^ (1 / 4 : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [hR.eventually_ge_atTop ((max B 1) ^ 4)] with n hn
    have hB1 : 1 ≤ max B 1 := le_max_right B 1
    have hB1_pos : (0 : ℝ) < max B 1 := by linarith
    have h1 : ((max B 1) ^ 4) ^ (1 / 4 : ℝ) ≤ polaronR d (U n) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hn (by norm_num)
    have h2 : ((max B 1) ^ 4) ^ (1 / 4 : ℝ) = max B 1 := by
      rw [← Real.rpow_natCast (max B 1) 4, ← Real.rpow_mul hB1_pos.le]
      have : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
      rw [this, Real.rpow_one]
    have hB : B ≤ max B 1 := le_max_left B 1
    linarith
  filter_upwards [hR.eventually_ge_atTop 1, hR_qtr_tendsto.eventually_ge_atTop 2,
      hLR.eventually_ge_atTop 100] with n hR1 hRq2 hLR100
  have hR0 := hR_pos n
  have hRq_pos : 0 < polaronR d (U n) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hR0 _
  have hR34_ge : polaronR d (U n) ^ (1 / 4 : ℝ) ≤ polaronR d (U n) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  have hR34_le : polaronR d (U n) ^ (3 / 4 : ℝ) ≤ polaronR d (U n) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hl1 : 1 ≤ l n := Nat.le_floor (by norm_num; linarith)
  have hq1 : 1 ≤ q n := Nat.le_floor (by norm_num; linarith)
  have hl_le : (l n : ℝ) ≤ polaronR d (U n) ^ (3 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hl_ge : (1 / 2 : ℝ) * polaronR d (U n) ^ (3 / 4 : ℝ) ≤ (l n : ℝ) := by
    linarith [Nat.lt_floor_add_one (polaronR d (U n) ^ (3 / 4 : ℝ))]
  have hq_le : (q n : ℝ) ≤ polaronR d (U n) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hq_ge : (1 / 2 : ℝ) * polaronR d (U n) ^ (1 / 4 : ℝ) ≤ (q n : ℝ) := by
    linarith [Nat.lt_floor_add_one (polaronR d (U n) ^ (1 / 4 : ℝ))]
  have hl_pos : (0 : ℝ) < (l n : ℝ) := by exact_mod_cast (by omega : 0 < l n)
  have hq_pos : (0 : ℝ) < (q n : ℝ) := by exact_mod_cast (by omega : 0 < q n)
  have h100l : 100 * l n ≤ L n := by
    have h1 : 100 * polaronR d (U n) ≤ (L n : ℝ) := (le_div_iff₀ hR0).mp hLR100
    have h2 : ((100 * l n : ℕ) : ℝ) ≤ (L n : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have hql_bd : (q n : ℝ) * polaronR d (U n) / (l n : ℝ) ^ d.toNat ≤
      (2 : ℝ) ^ d.toNat * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ := by
    have hl_pow_ge : (1 / 2 : ℝ) ^ d.toNat * polaronR d (U n) ^ (3 / 2 : ℝ) ≤ (l n : ℝ) ^ d.toNat := by
      have h1 : ((1 / 2 : ℝ) * polaronR d (U n) ^ (3 / 4 : ℝ)) ^ d.toNat ≤ (l n : ℝ) ^ d.toNat :=
        pow_le_pow_left₀ (by positivity) hl_ge d.toNat
      rw [mul_pow, ← Real.rpow_natCast (polaronR d (U n) ^ (3 / 4 : ℝ)) d.toNat,
          ← Real.rpow_mul hR0.le] at h1
      have hexp : (3 / 2 : ℝ) ≤ (3 / 4 : ℝ) * (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat]
      have h2 : polaronR d (U n) ^ (3 / 2 : ℝ) ≤ polaronR d (U n) ^ ((3 / 4 : ℝ) * (d.toNat : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hR1 hexp
      have h3 : (1 / 2 : ℝ) ^ d.toNat * polaronR d (U n) ^ (3 / 2 : ℝ) ≤
          (1 / 2 : ℝ) ^ d.toNat * polaronR d (U n) ^ ((3 / 4 : ℝ) * (d.toNat : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have hnum : (q n : ℝ) * polaronR d (U n) ≤ polaronR d (U n) ^ (5 / 4 : ℝ) := by
      have h1 : (q n : ℝ) * polaronR d (U n) ≤ polaronR d (U n) ^ (1 / 4 : ℝ) * polaronR d (U n) :=
        mul_le_mul_of_nonneg_right hq_le hR0.le
      have h2 : polaronR d (U n) ^ (1 / 4 : ℝ) * polaronR d (U n) = polaronR d (U n) ^ (5 / 4 : ℝ) := by
        rw [show polaronR d (U n) ^ (5 / 4 : ℝ) = polaronR d (U n) ^ ((1 / 4 : ℝ) + 1) by norm_num,
            Real.rpow_add hR0, Real.rpow_one]
      linarith
    have hmul_eq : (2 : ℝ) ^ d.toNat * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ *
        ((1 / 2 : ℝ) ^ d.toNat * polaronR d (U n) ^ (3 / 2 : ℝ)) = polaronR d (U n) ^ (5 / 4 : ℝ) := by
      have h2half : (2 : ℝ) ^ d.toNat * (1 / 2 : ℝ) ^ d.toNat = 1 := by rw [← mul_pow]; norm_num
      have hR32 : polaronR d (U n) ^ (3 / 2 : ℝ) =
          polaronR d (U n) ^ (5 / 4 : ℝ) * polaronR d (U n) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hR0]; congr 1; norm_num
      rw [hR32]
      calc (2 : ℝ) ^ d.toNat * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ *
            ((1 / 2 : ℝ) ^ d.toNat * (polaronR d (U n) ^ (5 / 4 : ℝ) * polaronR d (U n) ^ (1 / 4 : ℝ)))
          = ((2 : ℝ) ^ d.toNat * (1 / 2 : ℝ) ^ d.toNat) * polaronR d (U n) ^ (5 / 4 : ℝ) *
              ((polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ * polaronR d (U n) ^ (1 / 4 : ℝ)) := by ring
        _ = polaronR d (U n) ^ (5 / 4 : ℝ) := by rw [h2half, inv_mul_cancel₀ hRq_pos.ne', one_mul, mul_one]
    rw [div_le_iff₀ (pow_pos hl_pos _)]
    calc (q n : ℝ) * polaronR d (U n) ≤ polaronR d (U n) ^ (5 / 4 : ℝ) := hnum
      _ = (2 : ℝ) ^ d.toNat * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ *
            ((1 / 2 : ℝ) ^ d.toNat * polaronR d (U n) ^ (3 / 2 : ℝ)) := hmul_eq.symm
      _ ≤ (2 : ℝ) ^ d.toNat * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ * (l n : ℝ) ^ d.toNat :=
          mul_le_mul_of_nonneg_left hl_pow_ge (by positivity)
  have hl2_bd : (l n : ℝ) ^ 2 / polaronR d (U n) ^ 2 ≤ (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ := by
    rw [div_le_iff₀ (pow_pos hR0 2)]
    have h1 : (l n : ℝ) ^ 2 ≤ polaronR d (U n) ^ (3 / 2 : ℝ) := by
      have ha : (l n : ℝ) ^ 2 ≤ (polaronR d (U n) ^ (3 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hl_le 2
      rw [← Real.rpow_natCast (polaronR d (U n) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hR0.le] at ha
      have hb : (3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 3 / 2 := by norm_num
      rwa [hb] at ha
    have h2 : polaronR d (U n) ^ (3 / 2 : ℝ) * polaronR d (U n) ^ (1 / 4 : ℝ) ≤ polaronR d (U n) ^ 2 := by
      rw [← Real.rpow_add hR0]
      have hb : (3 / 2 : ℝ) + 1 / 4 ≤ ((2 : ℕ) : ℝ) := by norm_num
      simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hR1 hb
    have h3 : (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ *
          (polaronR d (U n) ^ (3 / 2 : ℝ) * polaronR d (U n) ^ (1 / 4 : ℝ)) ≤
        (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ * polaronR d (U n) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hRq_pos.le)
    have h4 : (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ *
          (polaronR d (U n) ^ (3 / 2 : ℝ) * polaronR d (U n) ^ (1 / 4 : ℝ)) =
        polaronR d (U n) ^ (3 / 2 : ℝ) := by field_simp [hRq_pos.ne']
    linarith
  have hlinv_bd : 1 / (l n : ℝ) ≤ 2 * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ := by
    rw [div_le_iff₀ hl_pos]
    have h1 : (1 / 2 : ℝ) * polaronR d (U n) ^ (1 / 4 : ℝ) ≤ (l n : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹)
    have h3 : 2 * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ * ((1 / 2 : ℝ) * polaronR d (U n) ^ (1 / 4 : ℝ)) = 1 := by
      field_simp [hRq_pos.ne']
    linarith
  have hqinv_bd : 1 / (q n : ℝ) ≤ 2 * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ := by
    rw [div_le_iff₀ hq_pos]
    have h2 := mul_le_mul_of_nonneg_left hq_ge (by positivity : 0 ≤ 2 * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹)
    have h3 : 2 * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ * ((1 / 2 : ℝ) * polaronR d (U n) ^ (1 / 4 : ℝ)) = 1 := by
      field_simp [hRq_pos.ne']
    linarith
  exact ⟨⟨hl1, h100l, hq1⟩, hR1, hql_bd, hl2_bd, hlinv_bd, hqinv_bd⟩

private lemma block_meas_kin_pert {K_ρ K_meas N J R h_r C_m B_K c q_r l_d t ε : ℝ}
    (hK0 : 0 ≤ K_ρ) (hNJ_pos : 0 < N * J) (hR0 : 0 < R) (hc : 0 < c)
    (hCm : 0 < C_m) (hBK : 0 < B_K) (hq_nn : 0 ≤ q_r) (hld_nn : 0 ≤ l_d)
    (hKbd : K_ρ ≤ B_K * (N * J))
    (hh_le : h_r ≤ (2 * c) * R ^ 2 * (N * J))
    (hql : q_r * R / l_d ≤ t)
    (ht_nn : 0 ≤ t) (ht1 : t < 1)
    (hKmeas : K_meas ≤ (Real.sqrt K_ρ + C_m * q_r / l_d * Real.sqrt h_r) ^ 2)
    (hkin_lt : (2 * C_m * Real.sqrt (2 * c) * Real.sqrt B_K + (C_m * Real.sqrt (2 * c)) ^ 2) * t < ε / 4) :
    K_meas ≤ K_ρ + (ε / 4) * (N * J) := by
  have hsqrtK : Real.sqrt K_ρ ≤ Real.sqrt B_K * Real.sqrt (N * J) := by
    calc Real.sqrt K_ρ
        ≤ Real.sqrt (B_K * (N * J)) := Real.sqrt_le_sqrt hKbd
      _ = Real.sqrt B_K * Real.sqrt (N * J) := Real.sqrt_mul hBK.le (N * J)
  have hsqrth : Real.sqrt h_r ≤ Real.sqrt (2 * c) * R * Real.sqrt (N * J) := by
    calc Real.sqrt h_r
        ≤ Real.sqrt ((2 * c) * R ^ 2 * (N * J)) := Real.sqrt_le_sqrt hh_le
      _ = Real.sqrt ((2 * c) * R ^ 2) * Real.sqrt (N * J) :=
          Real.sqrt_mul (by positivity) (N * J)
      _ = Real.sqrt (2 * c) * Real.sqrt (R ^ 2) * Real.sqrt (N * J) := by
          rw [Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (2 * c) * R * Real.sqrt (N * J) := by
          rw [Real.sqrt_sq hR0.le]
  set b := C_m * q_r / l_d * Real.sqrt h_r
  have hb_nn : 0 ≤ b := by positivity
  have hb_le : b ≤ C_m * Real.sqrt (2 * c) * t * Real.sqrt (N * J) := by
    have h1 : b ≤ C_m * q_r / l_d * (Real.sqrt (2 * c) * R * Real.sqrt (N * J)) :=
      mul_le_mul_of_nonneg_left hsqrth (by positivity)
    have h2 : C_m * q_r / l_d * (Real.sqrt (2 * c) * R * Real.sqrt (N * J)) =
        C_m * Real.sqrt (2 * c) * (q_r * R / l_d) * Real.sqrt (N * J) := by ring
    have h3 : C_m * Real.sqrt (2 * c) * (q_r * R / l_d) * Real.sqrt (N * J) ≤
        C_m * Real.sqrt (2 * c) * t * Real.sqrt (N * J) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hql (by positivity))
        (Real.sqrt_nonneg _)
    linarith
  have hexp : (Real.sqrt K_ρ + b) ^ 2 = K_ρ + 2 * b * Real.sqrt K_ρ + b ^ 2 := by
    have hsq : Real.sqrt K_ρ ^ 2 = K_ρ := Real.sq_sqrt hK0
    nlinarith
  have hcross : 2 * b * Real.sqrt K_ρ ≤
      2 * C_m * Real.sqrt (2 * c) * Real.sqrt B_K * t * (N * J) := by
    have h1 : 2 * b * Real.sqrt K_ρ ≤
        2 * (C_m * Real.sqrt (2 * c) * t * Real.sqrt (N * J)) * (Real.sqrt B_K * Real.sqrt (N * J)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb_le (by norm_num)) hsqrtK
        (Real.sqrt_nonneg _) (by positivity)
    have h2 : 2 * (C_m * Real.sqrt (2 * c) * t * Real.sqrt (N * J)) * (Real.sqrt B_K * Real.sqrt (N * J)) =
        2 * C_m * Real.sqrt (2 * c) * Real.sqrt B_K * t * (Real.sqrt (N * J) * Real.sqrt (N * J)) := by
      ring
    rw [h2, Real.mul_self_sqrt hNJ_pos.le] at h1
    exact h1
  have hbsq : b ^ 2 ≤ (C_m * Real.sqrt (2 * c)) ^ 2 * t * (N * J) := by
    have h1 : b ^ 2 ≤ (C_m * Real.sqrt (2 * c) * t * Real.sqrt (N * J)) ^ 2 :=
      pow_le_pow_left₀ hb_nn hb_le 2
    have h2 : (C_m * Real.sqrt (2 * c) * t * Real.sqrt (N * J)) ^ 2 =
        (C_m * Real.sqrt (2 * c)) ^ 2 * t ^ 2 * (Real.sqrt (N * J)) ^ 2 := by ring
    rw [h2, Real.sq_sqrt hNJ_pos.le] at h1
    have ht2 : t ^ 2 ≤ t := by nlinarith
    have h3 : (C_m * Real.sqrt (2 * c)) ^ 2 * t ^ 2 * (N * J) ≤
        (C_m * Real.sqrt (2 * c)) ^ 2 * t * (N * J) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 (by positivity)) hNJ_pos.le
    exact h1.trans h3
  have hkin_NJ : (2 * C_m * Real.sqrt (2 * c) * Real.sqrt B_K + (C_m * Real.sqrt (2 * c)) ^ 2) * t * (N * J) ≤
      (ε / 4) * (N * J) :=
    mul_le_mul_of_nonneg_right hkin_lt.le hNJ_pos.le
  linarith

private lemma block_meas_extract_seq (d : Dim)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (hρ : ∀ n, (ρ n).IsPositive ∧ LinearMap.trace ℂ (Fock (Site d.toNat (L n) × Fin 2)) (ρ n) = 1 ∧
      LinearMap.range (ρ n) ≤ projectedSpace (Site d.toNat (L n)) ⊓
        electronSector (Site d.toNat (L n) × Fin 2) (torusSites d (L n) - h n))
    (l q : ℕ → ℕ) (η₁ : ℝ) (hη₁ : 0 < η₁) (hη₁a : η₁ < exchangeDensity d.toNat) :
    ∃ C_m : ℝ, 0 < C_m ∧
      ∃ (M : ℕ → ℕ) (w : ∀ n, Fin (M n) → ℝ)
        (ρs : ∀ n, Fin (M n) → Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
        (Ωs : ∀ n, Fin (M n) → Finset (Site d.toNat (L n))),
        (∀ n s, 0 ≤ w n s) ∧ (∀ n, ∑ s, w n s = 1) ∧
        (∀ n s, (ρs n s).IsPositive ∧ LinearMap.trace ℂ _ (ρs n s) = 1 ∧
          LinearMap.range (ρs n s) ≤ projectedSpace (Site d.toNat (L n)) ⊓
            electronSector (Site d.toNat (L n) × Fin 2) (torusSites d (L n) - h n)) ∧
        (∀ n (X : Finset (Site d.toNat (L n))),
          holeSetProb (ρ n) X = ∑ s, w n s * holeSetProb (ρs n s) X) ∧
        (∀ n, 1 ≤ l n ∧ 100 * l n ≤ L n ∧ 1 ≤ q n →
          0 ≤ stateExpect (torusKOp d (L n) (h n)) (ρ n) ∧
          (∀ x y : Site d.toNat (L n),
            |stateExpect (spinDotOp x y) (ρ n) - ∑ s, w n s * stateExpect (spinDotOp x y) (ρs n s)| ≤
              C_m * (q n : ℝ) / (l n : ℝ) ^ d.toNat) ∧
          (∑ s, w n s * stateExpect (torusKOp d (L n) (h n)) (ρs n s) ≤
            (Real.sqrt (stateExpect (torusKOp d (L n) (h n)) (ρ n)) +
              C_m * (q n : ℝ) / (l n : ℝ) ^ d.toNat * Real.sqrt (h n : ℝ)) ^ 2) ∧
          (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs n s)) ∧
          (∑ s, w n s * ∑ x ∈ (Ωs n s)ᶜ, stateExpect (emptyOp x) (ρs n s) ≤
            (2 / η₁) * (C_m * (l n : ℝ) ^ 2 * stateExpect (torusKOp d (L n) (h n)) (ρ n) +
              C_m / (q n : ℝ) * (h n : ℝ))) ∧
          (stateExpect (exchangeOp (torusGraph d.toNat (L n))) (ρ n) ≤
            exchangeDensity d.toNat * (torusSites d (L n) : ℝ) -
              (exchangeDensity d.toNat - η₁) * ∑ s, w n s * ((Ωs n s).card : ℝ) +
              C_m * (torusSites d (L n) : ℝ) * (1 / (l n : ℝ) + 1 / (q n : ℝ)))) := by
  obtain ⟨C_m, hCm_pos, hCm⟩ := density_torus_measurement d
  have hstep : ∀ n : ℕ,
      ∃ (M : ℕ) (w : Fin M → ℝ)
        (ρs : Fin M → Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
        (Ωs : Fin M → Finset (Site d.toNat (L n))),
        (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
        (∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
          LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat (L n)) ⊓
            electronSector (Site d.toNat (L n) × Fin 2) (torusSites d (L n) - h n)) ∧
        (∀ X : Finset (Site d.toNat (L n)), holeSetProb (ρ n) X = ∑ s, w s * holeSetProb (ρs s) X) ∧
        (1 ≤ l n ∧ 100 * l n ≤ L n ∧ 1 ≤ q n →
          0 ≤ stateExpect (torusKOp d (L n) (h n)) (ρ n) ∧
          (∀ x y : Site d.toNat (L n),
            |stateExpect (spinDotOp x y) (ρ n) - ∑ s, w s * stateExpect (spinDotOp x y) (ρs s)| ≤
              C_m * (q n : ℝ) / (l n : ℝ) ^ d.toNat) ∧
          (∑ s, w s * stateExpect (torusKOp d (L n) (h n)) (ρs s) ≤
            (Real.sqrt (stateExpect (torusKOp d (L n) (h n)) (ρ n)) +
              C_m * (q n : ℝ) / (l n : ℝ) ^ d.toNat * Real.sqrt (h n : ℝ)) ^ 2) ∧
          (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs s)) ∧
          (∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
            (2 / η₁) * (C_m * (l n : ℝ) ^ 2 * stateExpect (torusKOp d (L n) (h n)) (ρ n) +
              C_m / (q n : ℝ) * (h n : ℝ))) ∧
          (stateExpect (exchangeOp (torusGraph d.toNat (L n))) (ρ n) ≤
            exchangeDensity d.toNat * (torusSites d (L n) : ℝ) -
              (exchangeDensity d.toNat - η₁) * ∑ s, w s * ((Ωs s).card : ℝ) +
              C_m * (torusSites d (L n) : ℝ) * (1 / (l n : ℝ) + 1 / (q n : ℝ)))) := by
    intro n
    by_cases hg : 1 ≤ l n ∧ 100 * l n ≤ L n ∧ 1 ≤ q n
    · obtain ⟨hK0, M, w, ρs, Ωs, hw0, hw1, hρs, hhole, hspin, hKmeas, hemp0, hemp, hex⟩ :=
        hCm (L n) (l n) (q n) (h n) η₁ (ρ n) (hL n) hg.1 hg.2.1 hg.2.2 (hh n).1 (hh n).2 hη₁ hη₁a
          (hρ n).1 (hρ n).2.1 (hρ n).2.2
      exact ⟨M, w, ρs, Ωs, hw0, hw1, hρs, hhole, fun _ => ⟨hK0, hspin, hKmeas, hemp0, hemp, hex⟩⟩
    · exact ⟨1, fun _ => 1, fun _ => ρ n, fun _ => ∅,
        fun _ => zero_le_one, by simp,
        fun _ => hρ n,
        fun X => by simp,
        fun h' => absurd h' hg⟩
  refine ⟨C_m, hCm_pos,
    fun n => (hstep n).choose,
    fun n => (hstep n).choose_spec.choose,
    fun n => (hstep n).choose_spec.choose_spec.choose,
    fun n => (hstep n).choose_spec.choose_spec.choose_spec.choose,
    fun n => (hstep n).choose_spec.choose_spec.choose_spec.choose_spec.1,
    fun n => (hstep n).choose_spec.choose_spec.choose_spec.choose_spec.2.1,
    fun n => (hstep n).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1,
    fun n => (hstep n).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1,
    fun n => (hstep n).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2⟩

private lemma block_meas_hole_step {val K_ρ N J R h_r l_r q_r c η₁ C_m B_K r_inv : ℝ}
    (hR0 : 0 < R) (hh_pos : 0 < h_r) (hq_pos : 0 < q_r)
    (hc : 0 < c) (hη₁ : 0 < η₁) (hCm : 0 < C_m) (hBK : 0 < B_K)
    (hr_eq : (c / 2) * (N * J) ≤ h_r * (R ^ 2)⁻¹)
    (hKbd : K_ρ ≤ B_K * (N * J))
    (hl2 : l_r ^ 2 / R ^ 2 ≤ r_inv)
    (hqinv : 1 / q_r ≤ 2 * r_inv)
    (hemp_bd : val ≤ (2 / η₁) * (C_m * l_r ^ 2 * K_ρ + C_m / q_r * h_r)) :
    val / h_r ≤ (2 / η₁) * (C_m * B_K * (2 / c) + 2 * C_m) * r_inv := by
  have hNJ_div_h : (N * J) / h_r ≤ (2 / c) / R ^ 2 := by
    have hR2_pos : 0 < R ^ 2 := pow_pos hR0 2
    rw [div_le_div_iff₀ hh_pos hR2_pos]
    have h3 := mul_le_mul_of_nonneg_right hr_eq hR2_pos.le
    have h4 : h_r * (R ^ 2)⁻¹ * R ^ 2 = h_r := by field_simp [hR0.ne']
    have h5 : (2 / c) * ((c / 2) * (N * J) * R ^ 2) = (N * J) * R ^ 2 := by
      field_simp [hc.ne'] <;> ring
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 / c)
    rw [h4, h5] at h6
    exact h6
  have h1 : val / h_r ≤ (2 / η₁) * (C_m * l_r ^ 2 * (B_K * ((N * J) / h_r)) + C_m * (1 / q_r)) := by
    have hdiv := div_le_div_of_nonneg_right hemp_bd hh_pos.le
    have hK_div : K_ρ / h_r ≤ B_K * ((N * J) / h_r) := by
      have := div_le_div_of_nonneg_right hKbd hh_pos.le
      rwa [mul_div_assoc] at this
    have heq : (2 / η₁) * (C_m * l_r ^ 2 * K_ρ + C_m / q_r * h_r) / h_r =
        (2 / η₁) * (C_m * l_r ^ 2 * (K_ρ / h_r) + C_m * (1 / q_r)) := by
      field_simp [hh_pos.ne', hq_pos.ne'] <;> ring
    rw [heq] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hK_div (show (0 : ℝ) ≤ C_m * l_r ^ 2 by positivity)) le_rfl)
      (show (0 : ℝ) ≤ 2 / η₁ by positivity))
  have h2 : C_m * l_r ^ 2 * (B_K * ((N * J) / h_r)) ≤ C_m * B_K * (2 / c) * r_inv := by
    have ha : C_m * l_r ^ 2 * (B_K * ((N * J) / h_r)) ≤ C_m * l_r ^ 2 * (B_K * ((2 / c) / R ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNJ_div_h hBK.le) (by positivity)
    have hb : C_m * l_r ^ 2 * (B_K * ((2 / c) / R ^ 2)) = C_m * B_K * (2 / c) * (l_r ^ 2 / R ^ 2) := by ring
    have hc' : C_m * B_K * (2 / c) * (l_r ^ 2 / R ^ 2) ≤ C_m * B_K * (2 / c) * r_inv :=
      mul_le_mul_of_nonneg_left hl2 (by positivity)
    linarith only [ha, hb, hc']
  have h3 : C_m * (1 / q_r) ≤ 2 * C_m * r_inv := by
    have := mul_le_mul_of_nonneg_left hqinv hCm.le
    linarith only [this]
  have h4 : (2 / η₁) * (C_m * l_r ^ 2 * (B_K * ((N * J) / h_r)) + C_m * (1 / q_r)) ≤
      (2 / η₁) * (C_m * B_K * (2 / c) + 2 * C_m) * r_inv := by
    have ha := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity : (0 : ℝ) ≤ 2 / η₁)
    have hb : (2 / η₁) * (C_m * B_K * (2 / c) * r_inv + 2 * C_m * r_inv) =
        (2 / η₁) * (C_m * B_K * (2 / c) + 2 * C_m) * r_inv := by ring
    linarith only [ha, hb]
  exact h1.trans h4

/-- **Block singlet measurement decomposition for arbitrary `c ∈ (0, ∞)` (Section 3.2):**
Extends `[G, Lemma 6.1 & Section 8]` from `c < 1` to any fixed `c ∈ (0, ∞)` using `[G, Proposition 3.2]`,
producing finite probability weights `w_s`, projected `h`-hole states `ρ_s`, and subsets `Ω_s ⊆ Λ`
satisfying Lemma 3.1(a), the first half of (b), and the `⟨K⟩_s + J D_s` energy bound. -/
theorem block_measurement_all_c (d : Dim) (c : ℝ) (hc : 0 < c)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (U : ℕ → ℝ) (hU : ∀ n, 0 < U n) (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (ρ : ∀ n, Module.End ℂ (Fock (Site d.toNat (L n) × Fin 2)))
    (η : ℕ → ℝ) (hη : Tendsto (fun n => η n / ((torusSites d (L n) : ℝ) * exchangeJ (U n))) atTop (𝓝 0))
    (hstate : ∀ n, IsNearTJGround d (L n) (U n) (h n) (η n) (ρ n))
    (hR : Tendsto (fun n => polaronR d (U n)) atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop)
    (hc_lim : Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop (𝓝 c))
    (η₁ : ℝ) (hη₁ : 0 < η₁) (hη₁a : η₁ < exchangeDensity d.toNat) :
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
          (exchangeDensity d.toNat - η₁) * exchangeJ (U n) * ((Ωs n s).card : ℝ)) ≤
          torusF d (L n) (U n) (h n) - torusF d (L n) (U n) 0 +
            2 * d.toReal * (h n : ℝ) + ε * ((torusSites d (L n) : ℝ) * exchangeJ (U n))) := by
  have hdreal : d.toReal = (d.toNat : ℝ) := dim_toReal_eq d
  have hdpos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hJ_pos : ∀ n, 0 < exchangeJ (U n) := fun n => div_pos (by norm_num) (hU n)
  have hR_pos : ∀ n, 0 < polaronR d (U n) := fun n => Real.rpow_pos_of_pos (hJ_pos n) _
  have hL_pos : ∀ n, (0 : ℝ) < (L n : ℝ) := fun n => Nat.cast_pos.mpr (NeZero.pos (L n))
  have hN_pos : ∀ n, (0 : ℝ) < (torusSites d (L n) : ℝ) := fun n => by
    unfold torusSites; push_cast; exact pow_pos (hL_pos n) _
  have hRpow_J : ∀ n, polaronR d (U n) ^ (-(d.toReal + 2)) = exchangeJ (U n) := fun n => by
    unfold polaronR
    rw [← Real.rpow_mul (hJ_pos n).le]
    have hd2 : d.toReal + 2 ≠ 0 := by cases d <;> norm_num [Dim.toReal]
    have hexp : -(1 : ℝ) / (d.toReal + 2) * -(d.toReal + 2) = 1 := by
      rw [neg_div, neg_mul_neg, one_div_mul_cancel hd2]
    rw [hexp, Real.rpow_one]
  have hR2_inv : ∀ n, polaronR d (U n) ^ (-2 : ℤ) = (polaronR d (U n) ^ 2)⁻¹ := fun n => by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast]
  have h_mul_Rneg2 : ∀ n,
      (h n : ℝ) * polaronR d (U n) ^ (-2 : ℤ) =
        (holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) *
          ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := fun n => by
    have hR0 := hR_pos n
    have hN0 := (hN_pos n).ne'
    have hRprod : polaronR d (U n) ^ (-2 : ℤ) = polaronR d (U n) ^ d.toReal * exchangeJ (U n) := by
      rw [← hRpow_J n, ← Real.rpow_intCast, ← Real.rpow_add hR0]
      congr 1; push_cast; ring
    rw [hRprod]
    unfold holeDensity
    field_simp [hN0] <;> ring
  have hL_tendsto : Tendsto (fun n => (L n : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [hLR.eventually_ge_atTop (max B 1), hR.eventually_ge_atTop 1] with n h1 h2
    have hRpos : 0 < polaronR d (U n) := by linarith
    have h1' : max B 1 * polaronR d (U n) ≤ (L n : ℝ) := (le_div_iff₀ hRpos).mp h1
    have hB : B ≤ max B 1 := le_max_left _ _
    have h1pos : 0 ≤ max B 1 := le_trans zero_le_one (le_max_right _ _)
    nlinarith
  have hLinv_zero : Tendsto (fun n => (L n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hL_tendsto
  have hR_qtr_tendsto : Tendsto (fun n => polaronR d (U n) ^ (1 / 4 : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [hR.eventually_ge_atTop ((max B 1) ^ 4)] with n hn
    have hB1 : 1 ≤ max B 1 := le_max_right B 1
    have hB1_pos : (0 : ℝ) < max B 1 := by linarith
    have h1 : ((max B 1) ^ 4) ^ (1 / 4 : ℝ) ≤ polaronR d (U n) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hn (by norm_num)
    have h2 : ((max B 1) ^ 4) ^ (1 / 4 : ℝ) = max B 1 := by
      rw [← Real.rpow_natCast (max B 1) 4, ← Real.rpow_mul hB1_pos.le]
      have : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
      rw [this, Real.rpow_one]
    have hB : B ≤ max B 1 := le_max_left B 1
    linarith
  have hR_qtr_inv_zero : Tendsto (fun n => (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hR_qtr_tendsto
  have hev_c_bounds : ∀ᶠ n in atTop,
      c / 2 ≤ holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal ∧
      holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal ≤ 2 * c := by
    have h1 : ∀ᶠ n in atTop, c / 2 < holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal :=
      hc_lim.eventually (lt_mem_nhds (by linarith))
    have h2 : ∀ᶠ n in atTop, holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal < 2 * c :=
      hc_lim.eventually (gt_mem_nhds (by linarith))
    filter_upwards [h1, h2] with n hn1 hn2
    exact ⟨hn1.le, hn2.le⟩
  -- O(N J) upper bound on `F_h - F_0 + 2 d h` for arbitrary `c ∈ (0, ∞)` via `cube_trial`.
  obtain ⟨C_tr, hCtr_pos, hev_cube⟩ := block_meas_cube_bound d c hc L hL U hU h hh hR hc_lim
  -- Choose block size `l n = ⌊R^{3/4}⌋` and resolution `q n = ⌊R^{1/4}⌋`.
  obtain ⟨C₀, hC0_pos, hC0⟩ := torusF_zero_upper d
  let l : ℕ → ℕ := fun n => ⌊polaronR d (U n) ^ (3 / 4 : ℝ)⌋₊
  let q : ℕ → ℕ := fun n => ⌊polaronR d (U n) ^ (1 / 4 : ℝ)⌋₊
  have hev_scales : ∀ᶠ n in atTop,
      (1 ≤ l n ∧ 100 * l n ≤ L n ∧ 1 ≤ q n) ∧
      1 ≤ polaronR d (U n) ∧
      (q n : ℝ) * polaronR d (U n) / (l n : ℝ) ^ d.toNat ≤
        (2 : ℝ) ^ d.toNat * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ ∧
      (l n : ℝ) ^ 2 / polaronR d (U n) ^ 2 ≤ (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ ∧
      1 / (l n : ℝ) ≤ 2 * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ ∧
      1 / (q n : ℝ) ≤ 2 * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ :=
    block_meas_scales_ev d L U hU hR hLR
  obtain ⟨C_m, hCm_pos, M, w, ρs, Ωs, hw0, hw1, hρs, hhole, hgood⟩ :=
    block_meas_extract_seq d L hL h hh ρ
      (fun n => ⟨(hstate n).1, (hstate n).2.1, (hstate n).2.2.1⟩) l q η₁ hη₁ hη₁a
  -- Energy accounting before kinetic perturbation.
  have hev_eq_star : ∀ᶠ n in atTop,
      stateExpect (torusKOp d (L n) (h n)) (ρ n) +
        (exchangeDensity d.toNat - η₁) * exchangeJ (U n) * ∑ s, w n s * ((Ωs n s).card : ℝ) ≤
        (torusF d (L n) (U n) (h n) - torusF d (L n) (U n) 0 + 2 * d.toReal * (h n : ℝ)) +
          η n + C₀ * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) / (L n : ℝ) +
          C_m * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) * (1 / (l n : ℝ) + 1 / (q n : ℝ)) := by
    filter_upwards [hev_scales] with n hs
    obtain ⟨_, _, _, _, _, hex⟩ := hgood n hs.1
    have hE := (hstate n).2.2.2
    rw [stateExpect_tJOp_eq d (L n) (exchangeJ (U n)) (h n) (hstate n).2.1] at hE
    have hF0 := hC0 (L n) (U n) (hL n) (hU n)
    have hexJ := mul_le_mul_of_nonneg_left hex (hJ_pos n).le
    have h1 : exchangeJ (U n) * (exchangeDensity d.toNat * (torusSites d (L n) : ℝ) -
        (exchangeDensity d.toNat - η₁) * ∑ s, w n s * ((Ωs n s).card : ℝ) +
        C_m * (torusSites d (L n) : ℝ) * (1 / (l n : ℝ) + 1 / (q n : ℝ))) =
        exchangeDensity d.toNat * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) -
        (exchangeDensity d.toNat - η₁) * exchangeJ (U n) * ∑ s, w n s * ((Ωs n s).card : ℝ) +
        C_m * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) * (1 / (l n : ℝ) + 1 / (q n : ℝ)) := by ring
    linarith only [hE, hF0, hexJ, h1]
  -- O(N J) bound on the pre-measurement kinetic energy `⟨K⟩_ρ`.
  let B_K : ℝ := C_tr + 1 + C₀ + 2 * C_m
  have hBK_pos : 0 < B_K := by positivity
  have hev_K_bound : ∀ᶠ n in atTop,
      stateExpect (torusKOp d (L n) (h n)) (ρ n) ≤ B_K * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
    filter_upwards [hev_scales, hev_eq_star, hev_cube,
        hη.eventually (gt_mem_nhds one_pos)] with n hs hstar hcube hη1
    have hNJ_pos : 0 < (torusSites d (L n) : ℝ) * exchangeJ (U n) := mul_pos (hN_pos n) (hJ_pos n)
    have hη_le : η n ≤ 1 * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      have := (div_lt_iff₀ hNJ_pos).mp hη1
      linarith only [this]
    have hL1 : (1 : ℝ) ≤ (L n : ℝ) := by exact_mod_cast (by have := (hL n).1; omega : 1 ≤ L n)
    have hC0_le : C₀ * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) / (L n : ℝ) ≤
        C₀ * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) :=
      div_le_self (by positivity) hL1
    have hl1' : (1 : ℝ) ≤ (l n : ℝ) := by exact_mod_cast hs.1.1
    have hq1' : (1 : ℝ) ≤ (q n : ℝ) := by exact_mod_cast hs.1.2.2
    have hinv_le : 1 / (l n : ℝ) + 1 / (q n : ℝ) ≤ 2 := by
      have h1 : 1 / (l n : ℝ) ≤ 1 := div_le_one_of_le₀ hl1' (by positivity)
      have h2 : 1 / (q n : ℝ) ≤ 1 := div_le_one_of_le₀ hq1' (by positivity)
      linarith only [h1, h2]
    have hCm_le : C_m * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) * (1 / (l n : ℝ) + 1 / (q n : ℝ)) ≤
        2 * C_m * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      have := mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hCm_pos.le hNJ_pos.le)
      linarith only [this]
    have hΩ_nn : 0 ≤ (exchangeDensity d.toNat - η₁) * exchangeJ (U n) *
        ∑ s, w n s * ((Ωs n s).card : ℝ) :=
      mul_nonneg (mul_nonneg (by linarith only [hη₁a]) (hJ_pos n).le)
        (Finset.sum_nonneg fun s _ => mul_nonneg (hw0 n s) (Nat.cast_nonneg _))
    have hBK_eq : B_K * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) =
        C_tr * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) +
        1 * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) +
        C₀ * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) +
        2 * C_m * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      simp only [B_K]; ring
    linarith only [hstar, hcube, hη_le, hC0_le, hCm_le, hΩ_nn, hBK_eq]
  refine ⟨M, w, ρs, Ωs, hw0, hw1, hρs, hhole, ?_, ?_, ?_⟩
  · -- Condition 5: uniform spin-dot correlation stability.
    intro ε hε
    have hlim : Tendsto (fun n => C_m * (2 : ℝ) ^ d.toNat * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C_m * (2 : ℝ) ^ d.toNat)).mul hR_qtr_inv_zero
    filter_upwards [hev_scales, hlim.eventually (gt_mem_nhds hε)] with n hs hlt x y
    obtain ⟨_, hspin, _, _, _, _⟩ := hgood n hs.1
    have h1 := hspin x y
    have hl_pow_pos : (0 : ℝ) < (l n : ℝ) ^ d.toNat :=
      pow_pos (by exact_mod_cast (by have := hs.1.1; omega : 0 < l n)) _
    have h2 : (q n : ℝ) / (l n : ℝ) ^ d.toNat ≤ (q n : ℝ) * polaronR d (U n) / (l n : ℝ) ^ d.toNat := by
      refine div_le_div_of_nonneg_right ?_ hl_pow_pos.le
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs.2.1 (Nat.cast_nonneg (q n))
    have h3 : C_m * (q n : ℝ) / (l n : ℝ) ^ d.toNat ≤
        C_m * (2 : ℝ) ^ d.toNat * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ := by
      have ha : C_m * (q n : ℝ) / (l n : ℝ) ^ d.toNat = C_m * ((q n : ℝ) / (l n : ℝ) ^ d.toNat) := by ring
      have hb : C_m * ((q n : ℝ) / (l n : ℝ) ^ d.toNat) ≤
          C_m * ((2 : ℝ) ^ d.toNat * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left (h2.trans hs.2.2.1) hCm_pos.le
      linarith only [ha, hb]
    linarith only [h1, h3, hlt]
  · -- Condition 6: vanishing fraction of holes outside `Ωs`.
    let C_hole : ℝ := (2 / η₁) * (C_m * B_K * (2 / c) + 2 * C_m)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ => (0 : ℝ))
      (h := fun n => C_hole * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹)
      tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := C_hole)).mul hR_qtr_inv_zero) ?_ ?_
    · filter_upwards [hev_scales] with n hs
      obtain ⟨_, _, _, hemp0, _, _⟩ := hgood n hs.1
      refine div_nonneg ?_ (Nat.cast_nonneg _)
      exact Finset.sum_nonneg fun s _ =>
        mul_nonneg (hw0 n s) (Finset.sum_nonneg fun x _ => hemp0 s x)
    · filter_upwards [hev_scales, hev_c_bounds, hev_K_bound] with n hs hc_b hKbd
      obtain ⟨_, _, _, _, hemp_bd, _⟩ := hgood n hs.1
      have hh_pos : (0 : ℝ) < (h n : ℝ) := by exact_mod_cast (by have := (hh n).1; omega : 0 < h n)
      have hq_pos : (0 : ℝ) < (q n : ℝ) := by exact_mod_cast (by have := hs.1.2.2; omega : 0 < q n)
      have hNJ_nn : 0 ≤ (torusSites d (L n) : ℝ) * exchangeJ (U n) :=
        mul_nonneg (hN_pos n).le (hJ_pos n).le
      have hr_eq : (c / 2) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) ≤
          (h n : ℝ) * (polaronR d (U n) ^ 2)⁻¹ := by
        have h1 := h_mul_Rneg2 n
        rw [hR2_inv n] at h1
        rw [h1]
        exact mul_le_mul_of_nonneg_right hc_b.1 hNJ_nn
      exact block_meas_hole_step (hR_pos n) hh_pos hq_pos hc hη₁ hCm_pos hBK_pos
        hr_eq hKbd hs.2.2.2.1 hs.2.2.2.2.2 hemp_bd
  · -- Condition 7: `⟨K⟩_s + (a - η₁) J |Ω_s|` energy bound.
    intro ε hε
    let C_kin : ℝ :=
      (2 * C_m * Real.sqrt (2 * c) * Real.sqrt B_K + (C_m * Real.sqrt (2 * c)) ^ 2) * (2 : ℝ) ^ d.toNat
    have hlim_L : Tendsto (fun n => C₀ * (L n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C₀)).mul hLinv_zero
    have hlim_lq : Tendsto (fun n => 4 * C_m * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := 4 * C_m)).mul hR_qtr_inv_zero
    have hlim_kin : Tendsto (fun n => C_kin * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C_kin)).mul hR_qtr_inv_zero
    have hlim_t1 : Tendsto (fun n => (2 : ℝ) ^ d.toNat * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ) ^ d.toNat)).mul hR_qtr_inv_zero
    filter_upwards [hev_scales, hev_c_bounds, hev_eq_star, hev_K_bound,
        hη.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)),
        hlim_L.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)),
        hlim_lq.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)),
        hlim_kin.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)),
        hlim_t1.eventually (gt_mem_nhds one_pos)] with
        n hs hc_b hstar hKbd hη_lt hL_lt hlq_lt hkin_lt ht1_lt
    dsimp only
    obtain ⟨hK0, _, hKmeas, _, _, _⟩ := hgood n hs.1
    have hNJ_pos : 0 < (torusSites d (L n) : ℝ) * exchangeJ (U n) := mul_pos (hN_pos n) (hJ_pos n)
    have hR0 := hR_pos n
    have hh_le_NJ : (h n : ℝ) ≤ (2 * c) * polaronR d (U n) ^ 2 * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      have h1 := h_mul_Rneg2 n
      rw [hR2_inv n] at h1
      have h2 : (h n : ℝ) * (polaronR d (U n) ^ 2)⁻¹ ≤ (2 * c) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
        rw [h1]; exact mul_le_mul_of_nonneg_right hc_b.2 hNJ_pos.le
      have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hR0.le 2)
      have h4 : (h n : ℝ) * (polaronR d (U n) ^ 2)⁻¹ * polaronR d (U n) ^ 2 = (h n : ℝ) := by
        field_simp [hR0.ne']
      linarith only [h3, h4]
    have hK_pert : ∑ s, w n s * stateExpect (torusKOp d (L n) (h n)) (ρs n s) ≤
        stateExpect (torusKOp d (L n) (h n)) (ρ n) + (ε / 4) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) :=
      block_meas_kin_pert hK0 hNJ_pos hR0 hc hCm_pos hBK_pos (Nat.cast_nonneg _)
        (pow_nonneg (Nat.cast_nonneg _) _) hKbd hh_le_NJ hs.2.2.1 (by positivity) ht1_lt hKmeas
        (by
          have heq : (2 * C_m * Real.sqrt (2 * c) * Real.sqrt B_K + (C_m * Real.sqrt (2 * c)) ^ 2) *
              ((2 : ℝ) ^ d.toNat * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹) =
              C_kin * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ := by simp only [C_kin]; ring
          linarith only [hkin_lt, heq])
    have hη_bd : η n ≤ (ε / 4) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      have := (div_lt_iff₀ hNJ_pos).mp hη_lt
      linarith only [this]
    have hL_bd : C₀ * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) / (L n : ℝ) ≤
        (ε / 4) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      have heq : C₀ * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) / (L n : ℝ) =
          (C₀ * (L n : ℝ)⁻¹) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
        rw [div_eq_mul_inv]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hL_lt.le hNJ_pos.le
    have hlq_bd : C_m * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) * (1 / (l n : ℝ) + 1 / (q n : ℝ)) ≤
        (ε / 4) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
      have h1 : 1 / (l n : ℝ) + 1 / (q n : ℝ) ≤ 4 * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹ := by
        linarith only [hs.2.2.2.2.1, hs.2.2.2.2.2]
      have h2 : C_m * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) * (1 / (l n : ℝ) + 1 / (q n : ℝ)) ≤
          (4 * C_m * (polaronR d (U n) ^ (1 / 4 : ℝ))⁻¹) * ((torusSites d (L n) : ℝ) * exchangeJ (U n)) := by
        have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCm_pos.le hNJ_pos.le)
        linarith only [this]
      exact h2.trans (mul_le_mul_of_nonneg_right hlq_lt.le hNJ_pos.le)
    have hsum_split :
        ∑ s, w n s * (stateExpect (torusKOp d (L n) (h n)) (ρs n s) +
          (exchangeDensity d.toNat - η₁) * exchangeJ (U n) * ((Ωs n s).card : ℝ)) =
        ∑ s, w n s * stateExpect (torusKOp d (L n) (h n)) (ρs n s) +
          (exchangeDensity d.toNat - η₁) * exchangeJ (U n) * ∑ s, w n s * ((Ωs n s).card : ℝ) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ => by ring
    change ∑ s, w n s * (stateExpect (torusKOp d (L n) (h n)) (ρs n s) +
        (exchangeDensity d.toNat - η₁) * exchangeJ (U n) * ((Ωs n s).card : ℝ)) ≤
      torusF d (L n) (U n) (h n) - torusF d (L n) (U n) 0 +
        2 * d.toReal * (h n : ℝ) + ε * ((torusSites d (L n) : ℝ) * exchangeJ (U n))
    rw [hsum_split]
    linarith only [hstar, hK_pert, hη_bd, hL_bd, hlq_bd]

/-! ### Helper lemmas for `doping_energy_upper_all_c` -/

private lemma jwSign_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (S : Finset ι) :
    jwSign i S ^ 2 = 1 := by
  rw [sq]
  exact HubbardCoexistence.Phys.jwSign_mul_self i S

private def basisVec {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) : Fock ι :=
  WithLp.toLp 2 fun T : Finset ι => if T = S then (1 : ℂ) else 0

private lemma basisVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (S T : Finset ι) :
    basisVec S T = if T = S then (1 : ℂ) else 0 := rfl

private lemma inner_basisVec_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (χ : Fock ι) :
    ⟪basisVec S, χ⟫_ℂ = χ S := by
  rw [PiLp.inner_apply, Finset.sum_eq_single S]
  · simp [basisVec_apply, RCLike.inner_apply]
  · intro T _ hTS
    simp [basisVec_apply, hTS]
  · intro h
    exact absurd (Finset.mem_univ S) h

private lemma norm_basisVec {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    ‖basisVec S‖ = 1 := by
  have hsq : ‖basisVec S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single S]
    · simp [basisVec_apply]
    · intro T _ hTS
      simp [basisVec_apply, hTS]
    · intro h
      exact absurd (Finset.mem_univ S) h
  nlinarith [norm_nonneg (basisVec S)]

private lemma norm_annihilate_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (ψ : Fock ι) : ‖annihilate i ψ‖ ≤ ‖ψ‖ := by
  have hsq : ‖annihilate i ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 : ∀ S : Finset ι, ‖(annihilate i ψ) S‖ ^ 2 =
        if i ∈ S then 0 else ‖ψ (insert i S)‖ ^ 2 := by
      intro S
      rw [HubbardCoexistence.Phys.annihilate_apply]
      split_ifs with h
      · simp
      · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, jwSign_sq, one_mul]
    simp_rw [h1]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    have himg : ∑ T ∈ (Finset.univ.filter fun S : Finset ι => ¬i ∈ S).image (insert i),
        ‖ψ T‖ ^ 2 = ∑ S ∈ Finset.univ.filter fun S : Finset ι => ¬i ∈ S, ‖ψ (insert i S)‖ ^ 2 :=
      Finset.sum_image fun S₁ h₁ S₂ h₂ heq => by
        have h₁' : i ∉ S₁ := (Finset.mem_filter.mp h₁).2
        have h₂' : i ∉ S₂ := (Finset.mem_filter.mp h₂).2
        have := congrArg (fun T => T.erase i) heq
        rwa [Finset.erase_insert h₁', Finset.erase_insert h₂'] at this
    rw [← himg]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  nlinarith [norm_nonneg (annihilate i ψ), norm_nonneg ψ]

private lemma norm_create_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (ψ : Fock ι) : ‖create i ψ‖ ≤ ‖ψ‖ := by
  have hsq : ‖create i ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 : ∀ S : Finset ι, ‖(create i ψ) S‖ ^ 2 =
        if i ∈ S then ‖ψ (S.erase i)‖ ^ 2 else 0 := by
      intro S
      rw [HubbardCoexistence.Phys.create_apply]
      split_ifs with h
      · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, jwSign_sq, one_mul]
      · simp
    simp_rw [h1]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have himg : ∑ T ∈ (Finset.univ.filter fun S : Finset ι => i ∈ S).image (fun S => S.erase i),
        ‖ψ T‖ ^ 2 = ∑ S ∈ Finset.univ.filter fun S : Finset ι => i ∈ S, ‖ψ (S.erase i)‖ ^ 2 :=
      Finset.sum_image fun S₁ h₁ S₂ h₂ heq => by
        have h₁' : i ∈ S₁ := (Finset.mem_filter.mp h₁).2
        have h₂' : i ∈ S₂ := (Finset.mem_filter.mp h₂).2
        have := congrArg (insert i) heq
        rwa [Finset.insert_erase h₁', Finset.insert_erase h₂'] at this
    rw [← himg]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  nlinarith [norm_nonneg (create i ψ), norm_nonneg ψ]

private lemma norm_siteNumber_le {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (ψ : Fock (V × Fin 2)) : ‖siteNumber x ψ‖ ≤ 2 * ‖ψ‖ := by
  unfold siteNumber
  rw [LinearMap.sum_apply]
  calc ‖∑ σ : Fin 2, (create (x, σ) * annihilate (x, σ)) ψ‖
      ≤ ∑ σ : Fin 2, ‖create (x, σ) (annihilate (x, σ) ψ)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Fin 2, ‖ψ‖ := Finset.sum_le_sum fun σ _ =>
        (norm_create_le _ _).trans (norm_annihilate_le _ _)
    _ = 2 * ‖ψ‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

private lemma norm_singleOp_le {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (ψ : Fock (V × Fin 2)) : ‖singleOp x ψ‖ ≤ 8 * ‖ψ‖ := by
  unfold singleOp
  change ‖siteNumber x (((2 : Module.End ℂ (Fock (V × Fin 2))) - siteNumber x) ψ)‖ ≤ 8 * ‖ψ‖
  have hone : (1 : Module.End ℂ (Fock (V × Fin 2))) ψ = ψ := rfl
  have h2 : ((2 : Module.End ℂ (Fock (V × Fin 2))) - siteNumber x) ψ = (ψ + ψ) - siteNumber x ψ := by
    rw [LinearMap.sub_apply, show (2 : Module.End ℂ (Fock (V × Fin 2))) = 1 + 1 by norm_num,
        LinearMap.add_apply, hone]
  rw [h2]
  have hsub : ‖(ψ + ψ) - siteNumber x ψ‖ ≤ 4 * ‖ψ‖ := by
    have h1 := norm_sub_le (ψ + ψ) (siteNumber x ψ)
    have h2' := norm_add_le ψ ψ
    have h3 := norm_siteNumber_le x ψ
    linarith
  exact (norm_siteNumber_le x _).trans (by linarith)

private lemma norm_pauli_le (a : Fin 3) (σ τ : Fin 2) : ‖pauli a σ τ‖ ≤ 1 := by
  fin_cases a <;> fin_cases σ <;> fin_cases τ <;> simp [pauli]

private lemma norm_spinOp_le {V : Type*} [Fintype V] [DecidableEq V]
    (a : Fin 3) (x : V) (ψ : Fock (V × Fin 2)) : ‖spinOp a x ψ‖ ≤ 2 * ‖ψ‖ := by
  unfold spinOp
  rw [LinearMap.sum_apply]
  calc ‖∑ σ : Fin 2, (∑ τ : Fin 2, (pauli a σ τ / 2) • (create (x, σ) * annihilate (x, τ))) ψ‖
      ≤ ∑ σ : Fin 2, ‖(∑ τ : Fin 2, (pauli a σ τ / 2) • (create (x, σ) * annihilate (x, τ))) ψ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ σ : Fin 2, ∑ τ : Fin 2, ‖((pauli a σ τ / 2) • (create (x, σ) * annihilate (x, τ))) ψ‖ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [LinearMap.sum_apply]
        exact norm_sum_le _ _
    _ ≤ ∑ _σ : Fin 2, ∑ _τ : Fin 2, (1 / 2 : ℝ) * ‖ψ‖ := by
        refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => ?_
        rw [LinearMap.smul_apply, norm_smul, norm_div]
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2]
        have hp : ‖pauli a σ τ‖ / 2 ≤ 1 / 2 := by linarith [norm_pauli_le a σ τ]
        have hop : ‖(create (x, σ) * annihilate (x, τ)) ψ‖ ≤ ‖ψ‖ :=
          (norm_create_le _ _).trans (norm_annihilate_le _ _)
        exact mul_le_mul hp hop (norm_nonneg _) (by norm_num)
    _ = 2 * ‖ψ‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        ring

private lemma norm_singletOp_le {V : Type*} [Fintype V] [DecidableEq V]
    (x y : V) (ψ : Fock (V × Fin 2)) : ‖singletOp x y ψ‖ ≤ 28 * ‖ψ‖ := by
  unfold singletOp
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  have h1 : ‖(1 / 4 : ℂ) • (singleOp x * singleOp y) ψ‖ ≤ 16 * ‖ψ‖ := by
    rw [norm_smul]
    have hc : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [hc]
    have hop : ‖(singleOp x * singleOp y) ψ‖ ≤ 64 * ‖ψ‖ := by
      change ‖singleOp x (singleOp y ψ)‖ ≤ 64 * ‖ψ‖
      exact (norm_singleOp_le x _).trans (by linarith [norm_singleOp_le y ψ])
    linarith
  have h2 : ‖∑ a : Fin 3, (spinOp a x * spinOp a y) ψ‖ ≤ 12 * ‖ψ‖ := by
    calc ‖∑ a : Fin 3, (spinOp a x * spinOp a y) ψ‖
        ≤ ∑ a : Fin 3, ‖spinOp a x (spinOp a y ψ)‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin 3, 4 * ‖ψ‖ := Finset.sum_le_sum fun a _ =>
          (norm_spinOp_le a x _).trans (by linarith [norm_spinOp_le a y ψ])
      _ = 12 * ‖ψ‖ := by simp [Fin.sum_univ_three]; ring
  linarith [norm_sub_le ((1 / 4 : ℂ) • (singleOp x * singleOp y) ψ)
    (∑ a : Fin 3, (spinOp a x * spinOp a y) ψ)]

private lemma norm_exchangeOp_torus_le (d L : ℕ) [NeZero L] (hL3 : 3 ≤ L)
    (ψ : Fock (Site d L × Fin 2)) :
    ‖exchangeOp (torusGraph d L) ψ‖ ≤ 28 * (d : ℝ) * (L : ℝ) ^ d * ‖ψ‖ := by
  unfold exchangeOp
  rw [LinearMap.smul_apply, norm_smul]
  have hc : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by norm_num
  rw [hc]
  have hsum : ‖(∑ x : Site d L, ∑ y : Site d L,
      if (torusGraph d L).Adj x y then singletOp x y else 0) ψ‖ ≤
      2 * (d : ℝ) * (L : ℝ) ^ d * (28 * ‖ψ‖) := by
    rw [LinearMap.sum_apply]
    calc ‖∑ x : Site d L, (∑ y : Site d L, if (torusGraph d L).Adj x y then singletOp x y else 0) ψ‖
        ≤ ∑ x : Site d L, ‖(∑ y : Site d L, if (torusGraph d L).Adj x y then singletOp x y else 0) ψ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x : Site d L, ∑ y : Site d L,
          if (torusGraph d L).Adj x y then 28 * ‖ψ‖ else 0 := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [LinearMap.sum_apply]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          split_ifs
          · exact norm_singletOp_le x y ψ
          · simp
      _ = ∑ x : Site d L, (2 * (d : ℝ)) * (28 * ‖ψ‖) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              HubbardCoexistence.Phys.torus_degree d L hL3 x]
          push_cast; ring
      _ = 2 * (d : ℝ) * (L : ℝ) ^ d * (28 * ‖ψ‖) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard : Fintype.card (Site d L) = L ^ d := by
            unfold Site; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
          rw [hcard]; push_cast; ring
  linarith

private lemma inner_singletOp_neel {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → Fin 2) {x y : V} (hxy : x ≠ y) (hf : f x ≠ f y) :
    let S := Finset.univ.image fun z : V => (z, f z)
    ⟪basisVec S, singletOp x y (basisVec S)⟫_ℂ = (1 / 2 : ℂ) := by
  intro S
  set eS : Fock (V × Fin 2) := basisVec S
  have hmem : ∀ z σ, (z, σ) ∈ S ↔ σ = f z := by
    intro z σ
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨w, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨z, rfl, rfl⟩
  have hsingle : ∀ z : V, singleOp z eS = eS := by
    intro z
    have hnum : siteNumber z eS = eS := by
      ext T
      unfold siteNumber
      rw [HubbardCoexistence.Phys.end_sum_apply]
      simp_rw [HubbardCoexistence.Phys.create_annihilate_self_apply]
      by_cases hTS : T = S
      · subst hTS
        rw [Fin.sum_univ_two]
        simp only [eS, basisVec_apply, ↓reduceIte, hmem]
        generalize f z = u
        fin_cases u <;> simp
      · simp [eS, basisVec_apply, hTS]
    unfold singleOp
    change siteNumber z (((2 : Module.End ℂ (Fock (V × Fin 2))) - siteNumber z) eS) = eS
    have hone : (1 : Module.End ℂ (Fock (V × Fin 2))) eS = eS := rfl
    have h2 : ((2 : Module.End ℂ (Fock (V × Fin 2))) - siteNumber z) eS = eS := by
      rw [LinearMap.sub_apply, show (2 : Module.End ℂ (Fock (V × Fin 2))) = 1 + 1 by norm_num,
          LinearMap.add_apply, hone, hnum, add_sub_cancel_right]
    rw [h2, hnum]
  have h4 : ∀ σ₁ τ₁ σ₂ τ₂ : Fin 2,
      ((create (x, σ₁) * annihilate (x, τ₁)) ((create (y, σ₂) * annihilate (y, τ₂)) eS)) S =
        if σ₁ = f x ∧ τ₁ = f x ∧ σ₂ = f y ∧ τ₂ = f y then (1 : ℂ) else 0 := by
    intro σ₁ τ₁ σ₂ τ₂
    have hstep : ∀ (a b : V × Fin 2) (ψ : Fock (V × Fin 2)) (T : Finset (V × Fin 2)),
        ((create a * annihilate b) ψ) T =
          if a ∈ T then
            (jwSign a (T.erase a) : ℂ) *
              (if b ∈ T.erase a then 0 else (jwSign b (T.erase a) : ℂ) * ψ (insert b (T.erase a)))
          else 0 := by
      intro a b ψ T
      rw [Module.End.mul_apply, HubbardCoexistence.Phys.create_apply,
          HubbardCoexistence.Phys.annihilate_apply]
    by_cases h1 : σ₁ = τ₁
    · rcases h1 with rfl
      rw [HubbardCoexistence.Phys.create_annihilate_self_apply]
      by_cases hx : σ₁ = f x
      · rw [hx, if_pos ((hmem x (f x)).mpr rfl)]
        by_cases h2 : σ₂ = τ₂
        · rcases h2 with rfl
          rw [HubbardCoexistence.Phys.create_annihilate_self_apply]
          by_cases hy : σ₂ = f y
          · rw [hy, if_pos ((hmem y (f y)).mpr rfl), if_pos ⟨rfl, rfl, rfl, rfl⟩]
            simp [eS, basisVec_apply]
          · rw [if_neg (by rw [hmem]; exact hy), if_neg (by tauto)]
        · rw [if_neg (by intro ⟨_, _, h3, h4'⟩; exact h2 (h3.trans h4'.symm))]
          rw [hstep]
          split_ifs with hya hyb
          · simp
          · have hnot : (y, τ₂) ∉ S := by
              intro hm
              have h1' : σ₂ = f y := (hmem y σ₂).mp hya
              have h2' : τ₂ = f y := (hmem y τ₂).mp hm
              exact h2 (h1'.trans h2'.symm)
            have hne : insert (y, τ₂) (S.erase (y, σ₂)) ≠ S := fun heq =>
              hnot (heq ▸ Finset.mem_insert_self _ _)
            simp [eS, basisVec_apply, hne]
          · rfl
      · rw [if_neg (by rw [hmem]; exact hx), if_neg (by tauto)]
    · rw [if_neg (by intro ⟨h1', h2', _⟩; exact h1 (h1'.trans h2'.symm))]
      rw [hstep]
      split_ifs with hxa hxb
      · simp
      · have hnotx : (x, τ₁) ∉ S := by
          intro hm
          have h1' : σ₁ = f x := (hmem x σ₁).mp hxa
          have h2' : τ₁ = f x := (hmem x τ₁).mp hm
          exact h1 (h1'.trans h2'.symm)
        set T' := insert (x, τ₁) (S.erase (x, σ₁))
        have hx_in : (x, τ₁) ∈ T' := Finset.mem_insert_self _ _
        have hzero : ((create (y, σ₂) * annihilate (y, τ₂)) eS) T' = 0 := by
          rw [hstep]
          split_ifs with hya hyb
          · simp
          · have hx_in2 : (x, τ₁) ∈ insert (y, τ₂) (T'.erase (y, σ₂)) := by
              refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hx_in⟩)
              intro heq
              exact hxy (Prod.mk.inj heq).1
            have hne : insert (y, τ₂) (T'.erase (y, σ₂)) ≠ S := fun heq =>
              hnotx (heq ▸ hx_in2)
            simp [eS, basisVec_apply, hne]
          · rfl
        rw [hzero, mul_zero, mul_zero]
      · rfl
  have hspin : ∀ a : Fin 3,
      ((spinOp a x * spinOp a y) eS) S = (pauli a (f x) (f x) / 2) * (pauli a (f y) (f y) / 2) := by
    intro a
    change (spinOp a x (spinOp a y eS)) S = _
    have houter : (spinOp a x (spinOp a y eS)) S =
        ∑ σ₁ : Fin 2, ∑ τ₁ : Fin 2, (pauli a σ₁ τ₁ / 2) *
          ((create (x, σ₁) * annihilate (x, τ₁)) (spinOp a y eS)) S := by
      rw [← inner_basisVec_left]
      unfold spinOp
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
        inner_basisVec_left]
    have hinner : ∀ σ₁ τ₁ : Fin 2,
        ((create (x, σ₁) * annihilate (x, τ₁)) (spinOp a y eS)) S =
          ∑ σ₂ : Fin 2, ∑ τ₂ : Fin 2, (pauli a σ₂ τ₂ / 2) *
            ((create (x, σ₁) * annihilate (x, τ₁)) ((create (y, σ₂) * annihilate (y, τ₂)) eS)) S := by
      intro σ₁ τ₁
      rw [← inner_basisVec_left]
      unfold spinOp
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
        inner_sum, inner_smul_right, inner_basisVec_left]
    rw [houter]
    simp_rw [hinner, h4]
    generalize f x = u
    generalize f y = v
    fin_cases u <;> fin_cases v <;> simp [Fin.sum_univ_two]
  unfold singletOp
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, inner_sub_right,
      inner_smul_right, inner_sum]
  change (1 / 4 : ℂ) * ⟪eS, singleOp x (singleOp y eS)⟫_ℂ -
    ∑ a : Fin 3, ⟪eS, (spinOp a x * spinOp a y) eS⟫_ℂ = 1 / 2
  rw [hsingle y, hsingle x]
  have hinner_eS : ∀ χ : Fock (V × Fin 2), ⟪eS, χ⟫_ℂ = χ S := fun χ => inner_basisVec_left S χ
  simp_rw [hinner_eS, hspin]
  simp only [eS, basisVec_apply, ↓reduceIte, mul_one]
  rw [Fin.sum_univ_three]
  revert hf
  generalize f x = u
  generalize f y = v
  intro huv
  fin_cases u <;> fin_cases v <;> simp [pauli] at huv ⊢ <;> norm_num

private lemma exchangeDensity_pos_aux (d : Dim) : 0 < exchangeDensity d.toNat := by
  have hd1 : 1 ≤ d.toNat := by cases d <;> decide
  have hdpos : (0 : ℝ) < (d.toNat : ℝ) := by exact_mod_cast hd1
  let f : ℕ → ℝ := fun n =>
    undopedMax (torusGraph d.toNat (2 * n + 4)) / ((2 * n + 4 : ℕ) : ℝ) ^ d.toNat
  have hbounds : ∀ n : ℕ, (d.toNat : ℝ) / 2 ≤ f n ∧ f n ≤ 28 * (d.toNat : ℝ) := by
    intro n
    set L := 2 * n + 4
    haveI : NeZero L := ⟨by omega⟩
    have hL3 : 3 ≤ L := by omega
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have hLd_pos : (0 : ℝ) < (L : ℝ) ^ d.toNat := pow_pos hLpos _
    let K := projectedSpace (Site d.toNat L) ⊓
      electronSector (Site d.toNat L × Fin 2) (Fintype.card (Site d.toNat L))
    let neel : Site d.toNat L → Fin 2 := fun x =>
      ⟨(∑ j : Fin d.toNat, (x j).val) % 2, Nat.mod_lt _ (by decide)⟩
    have hneel_adj : ∀ x y : Site d.toNat L, (torusGraph d.toNat L).Adj x y → neel x ≠ neel y := by
      have hstep : ∀ (x : Site d.toNat L) (j : Fin d.toNat),
          neel (x + Pi.single j 1) ≠ neel x := by
        intro x j heq
        have hval := congrArg Fin.val heq
        simp only [neel] at hval
        have hsum_x : ∑ i : Fin d.toNat, (x i).val =
            (x j).val + ∑ i ∈ Finset.univ.erase j, (x i).val :=
          (Finset.add_sum_erase Finset.univ (fun i => (x i).val) (Finset.mem_univ j)).symm
        let y : Site d.toNat L := x + Pi.single j (1 : ZMod L)
        have hsum_y : ∑ i : Fin d.toNat, (y i).val =
            ((x j + 1 : ZMod L).val) + ∑ i ∈ Finset.univ.erase j, (x i).val := by
          rw [← Finset.add_sum_erase Finset.univ (fun i => (y i).val) (Finset.mem_univ j)]
          congr 1
          · simp [y]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [y, Pi.single_eq_of_ne hij]
        have h1lt : (1 : ℕ) < L := by omega
        have h1val : (1 : ZMod L).val = 1 := by
          simpa using ZMod.val_natCast_of_lt h1lt
        have hadd : (x j + 1 : ZMod L).val = ((x j).val + 1) % L := by
          rw [ZMod.val_add, h1val]
        have hmod2 : (((x j).val + 1) % L) % 2 = ((x j).val + 1) % 2 :=
          Nat.mod_mod_of_dvd _ ⟨n + 2, by omega⟩
        change (∑ i : Fin d.toNat, (y i).val) % 2 = (∑ i : Fin d.toNat, (x i).val) % 2 at hval
        rw [hsum_y, hsum_x, hadd] at hval
        have h1 : (((x j).val + 1) % L + ∑ i ∈ Finset.univ.erase j, (x i).val) % 2 =
            (((x j).val + 1) + ∑ i ∈ Finset.univ.erase j, (x i).val) % 2 := by
          rw [Nat.add_mod, hmod2, ← Nat.add_mod]
        omega
      intro x y hadj
      rcases hadj.2 with ⟨j, rfl | rfl⟩
      · exact (hstep x j).symm
      · exact hstep y j
    set S_N : Finset (Site d.toNat L × Fin 2) := Finset.univ.image fun z => (z, neel z)
    set ψ_N : Fock (Site d.toNat L × Fin 2) := basisVec S_N
    have hψ_mem : ψ_N ∈ K := by
      rw [Submodule.mem_inf]
      constructor
      · intro T hT
        have hTS : T ≠ S_N := by
          intro heq; subst heq; apply hT; intro x ⟨h0, h1⟩
          simp only [S_N, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h0 h1
          rcases h0 with ⟨w0, rfl, h0'⟩
          rcases h1 with ⟨w1, heq1, h1'⟩
          subst heq1
          have : (0 : Fin 2) = 1 := h0'.symm.trans h1'
          exact absurd this (by decide)
        simp [ψ_N, basisVec_apply, hTS]
      · intro T hT
        have hcard : S_N.card = Fintype.card (Site d.toNat L) := by
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_univ]
        have hTS : T ≠ S_N := fun heq => hT (heq ▸ hcard)
        simp [ψ_N, basisVec_apply, hTS]
    have hψ_norm : ‖ψ_N‖ = 1 := norm_basisVec S_N
    have hψ_val : (⟪ψ_N, (-exchangeOp (torusGraph d.toNat L)) ψ_N⟫_ℂ).re =
        -((d.toNat : ℝ) / 2 * (L : ℝ) ^ d.toNat) := by
      rw [LinearMap.neg_apply, inner_neg_right, Complex.neg_re]
      congr 1
      unfold exchangeOp
      rw [LinearMap.smul_apply, inner_smul_right, LinearMap.sum_apply, inner_sum]
      have hinner : ∑ x : Site d.toNat L,
          ⟪ψ_N, (∑ y : Site d.toNat L, if (torusGraph d.toNat L).Adj x y then singletOp x y else 0) ψ_N⟫_ℂ =
          (((d.toNat : ℝ) * (L : ℝ) ^ d.toNat : ℝ) : ℂ) := by
        have hx : ∀ x : Site d.toNat L,
            ⟪ψ_N, (∑ y : Site d.toNat L, if (torusGraph d.toNat L).Adj x y then singletOp x y else 0) ψ_N⟫_ℂ =
            (d.toNat : ℂ) := by
          intro x
          rw [LinearMap.sum_apply, inner_sum]
          have hy : ∀ y : Site d.toNat L,
              ⟪ψ_N, (if (torusGraph d.toNat L).Adj x y then singletOp x y else 0) ψ_N⟫_ℂ =
              if (torusGraph d.toNat L).Adj x y then (1 / 2 : ℂ) else 0 := by
            intro y
            split_ifs with hadj
            · exact inner_singletOp_neel neel hadj.1 (hneel_adj x y hadj)
            · simp
          simp_rw [hy]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              HubbardCoexistence.Phys.torus_degree d.toNat L hL3 x]
          push_cast; ring
        simp_rw [hx]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard : Fintype.card (Site d.toNat L) = L ^ d.toNat := by
          unfold Site; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
        rw [hcard]; push_cast; ring
      rw [hinner, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    set Eset : Set ℝ := {r : ℝ | ∃ ψ : Fock (Site d.toNat L × Fin 2),
      ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, (-exchangeOp (torusGraph d.toNat L)) ψ⟫_ℂ).re}
    have hEne : Eset.Nonempty := ⟨_, ψ_N, hψ_mem, hψ_norm, rfl⟩
    have hElow : ∀ r ∈ Eset, -(28 * (d.toNat : ℝ) * (L : ℝ) ^ d.toNat) ≤ r := by
      rintro r ⟨ψ, _, hψ1, rfl⟩
      have h1 : |(⟪ψ, (-exchangeOp (torusGraph d.toNat L)) ψ⟫_ℂ).re| ≤
          28 * (d.toNat : ℝ) * (L : ℝ) ^ d.toNat := by
        calc |(⟪ψ, (-exchangeOp (torusGraph d.toNat L)) ψ⟫_ℂ).re|
            ≤ ‖⟪ψ, (-exchangeOp (torusGraph d.toNat L)) ψ⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖ψ‖ * ‖(-exchangeOp (torusGraph d.toNat L)) ψ‖ := norm_inner_le_norm _ _
          _ = ‖exchangeOp (torusGraph d.toNat L) ψ‖ := by
              rw [hψ1, one_mul, LinearMap.neg_apply, norm_neg]
          _ ≤ 28 * (d.toNat : ℝ) * (L : ℝ) ^ d.toNat * ‖ψ‖ := norm_exchangeOp_torus_le d.toNat L hL3 ψ
          _ = 28 * (d.toNat : ℝ) * (L : ℝ) ^ d.toNat := by rw [hψ1, mul_one]
      exact neg_le_of_abs_le h1
    have hEbdd : BddBelow Eset := ⟨-(28 * (d.toNat : ℝ) * (L : ℝ) ^ d.toNat), hElow⟩
    have hinf_le : sInf Eset ≤ -((d.toNat : ℝ) / 2 * (L : ℝ) ^ d.toNat) := by
      rw [← hψ_val]
      exact csInf_le hEbdd ⟨ψ_N, hψ_mem, hψ_norm, rfl⟩
    have hinf_ge : -(28 * (d.toNat : ℝ) * (L : ℝ) ^ d.toNat) ≤ sInf Eset :=
      le_csInf hEne hElow
    have hund : undopedMax (torusGraph d.toNat L) = -sInf Eset := rfl
    change (d.toNat : ℝ) / 2 ≤ undopedMax (torusGraph d.toNat L) / (L : ℝ) ^ d.toNat ∧
      undopedMax (torusGraph d.toNat L) / (L : ℝ) ^ d.toNat ≤ 28 * (d.toNat : ℝ)
    rw [hund, le_div_iff₀ hLd_pos, div_le_iff₀ hLd_pos]
    exact ⟨by linarith, by linarith⟩
  have hge : (d.toNat : ℝ) / 2 ≤ exchangeDensity d.toNat := by
    unfold exchangeDensity
    rw [Filter.limsup_eq]
    refine le_csInf ⟨28 * (d.toNat : ℝ), Filter.Eventually.of_forall fun n => (hbounds n).2⟩ ?_
    intro a ha
    obtain ⟨n, hn⟩ := ha.exists
    exact (hbounds n).1.trans hn
  linarith

private lemma unitBallVol_pos (d : Dim) : 0 < unitBallVol d := by
  cases d <;> simp [unitBallVol] <;> positivity

private lemma fermiL1_pos (d : Dim) : 0 < fermiL1 d := by
  cases d <;> simp [fermiL1, Dim.toReal, Dim.toNat, unitBallVol] <;> positivity

private lemma kappaConst_pos (d : Dim) : 0 < kappaConst d :=
  Real.rpow_pos_of_pos (div_pos (exchangeDensity_pos_aux d) (fermiL1_pos d)) _

private lemma rhoStarConst_pos (d : Dim) : 0 < rhoStarConst d := by
  unfold rhoStarConst fermiDensity
  exact mul_pos (div_pos (unitBallVol_pos d) (pow_pos (by positivity) _))
    (Real.rpow_pos_of_pos (kappaConst_pos d) _)

private lemma ferroFrac_pos (d : Dim) {c : ℝ} (hc : 0 < c) : 0 < ferroFrac d c :=
  lt_min one_pos (div_pos hc (rhoStarConst_pos d))

private lemma ferroFrac_le_one (d : Dim) (c : ℝ) : ferroFrac d c ≤ 1 :=
  min_le_left _ _

private lemma fermiEnergy_pos (d : Dim) {c : ℝ} (hc : 0 < c) : 0 < fermiEnergy d c := by
  unfold fermiEnergy
  split_ifs
  · exact kappaConst_pos d
  · exact Real.rpow_pos_of_pos
      (div_pos (mul_pos hc (pow_pos (by positivity) _)) (unitBallVol_pos d)) _

private lemma fermiDensity_mul_ferroFrac (d : Dim) {c : ℝ} (hc : 0 < c) :
    fermiDensity d (fermiEnergy d c) * ferroFrac d c = c := by
  unfold fermiEnergy ferroFrac
  have hrho := rhoStarConst_pos d
  by_cases hle : c ≤ rhoStarConst d
  · rw [if_pos hle]
    have hdiv : c / rhoStarConst d ≤ 1 := (div_le_one hrho).mpr hle
    rw [min_eq_right hdiv]
    change rhoStarConst d * (c / rhoStarConst d) = c
    field_simp [hrho.ne']
  · rw [if_neg hle]
    have hlt : rhoStarConst d < c := lt_of_not_ge hle
    have hdiv : 1 ≤ c / rhoStarConst d := (one_le_div hrho).mpr hlt.le
    rw [min_eq_left hdiv, mul_one]
    unfold fermiDensity
    have hbase : 0 < c * (2 * Real.pi) ^ d.toNat / unitBallVol d :=
      div_pos (mul_pos hc (pow_pos (by positivity) _)) (unitBallVol_pos d)
    rw [← Real.rpow_mul hbase.le]
    have hdne : d.toReal ≠ 0 := by cases d <;> norm_num [Dim.toReal]
    have hexp : 2 / d.toReal * (d.toReal / 2) = 1 := by field_simp [hdne]
    rw [hexp, Real.rpow_one]
    have hvol : unitBallVol d ≠ 0 := (unitBallVol_pos d).ne'
    have hpi : (2 * Real.pi) ^ d.toNat ≠ 0 := (pow_pos (by positivity) _).ne'
    field_simp [hvol, hpi]

private lemma two_mul_one_sub_cos_le (θ : ℝ) : 2 * (1 - Real.cos θ) ≤ θ ^ 2 := by
  have h1 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (θ / 2)
    rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at this
  have h2 : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  have h3 : 2 * (1 - Real.cos θ) = 4 * Real.sin (θ / 2) ^ 2 := by linarith
  have hsin : ∀ x : ℝ, Real.sin x ^ 2 ≤ x ^ 2 := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hx
        Real.continuous_sin.continuousOn (fun y _ => Real.hasDerivAt_sin y)
      rw [Real.sin_zero, zero_sub, zero_sub] at hc
      have hne : -x ≠ 0 := by linarith
      have hmul : -Real.sin x = Real.cos c * (-x) := ((eq_div_iff hne).mp hc).symm
      have hcos : |Real.cos c| ≤ 1 := Real.abs_cos_le_one c
      have habs : |Real.sin x| ≤ |x| := by
        calc |Real.sin x| = |-Real.sin x| := (abs_neg _).symm
          _ = |Real.cos c * (-x)| := by rw [hmul]
          _ = |Real.cos c| * |-x| := abs_mul _ _
          _ = |Real.cos c| * |x| := by rw [abs_neg]
          _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hcos (abs_nonneg x)
          _ = |x| := one_mul _
      nlinarith [sq_abs (Real.sin x), sq_abs x, abs_nonneg (Real.sin x), abs_nonneg x]
    · simp
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hx
        Real.continuous_sin.continuousOn (fun y _ => Real.hasDerivAt_sin y)
      rw [Real.sin_zero, sub_zero, sub_zero] at hc
      have hne : x ≠ 0 := hx.ne'
      have hmul : Real.sin x = Real.cos c * x := ((eq_div_iff hne).mp hc).symm
      have hcos : |Real.cos c| ≤ 1 := Real.abs_cos_le_one c
      have habs : |Real.sin x| ≤ |x| := by
        calc |Real.sin x| = |Real.cos c * x| := by rw [hmul]
          _ = |Real.cos c| * |x| := abs_mul _ _
          _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hcos (abs_nonneg x)
          _ = |x| := one_mul _
      nlinarith [sq_abs (Real.sin x), sq_abs x, abs_nonneg (Real.sin x), abs_nonneg x]
  have := hsin (θ / 2)
  linarith

private lemma sum_antitone_bounds {A : ℝ} (hA : 0 ≤ A) {f F : ℝ → ℝ}
    (hf_anti : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → y ≤ A → f y ≤ f x)
    (hf_nonneg : ∀ x, 0 ≤ x → x ≤ A → 0 ≤ f x)
    (hF_cont : ContinuousOn F (Set.Icc 0 A))
    (hF_deriv : ∀ x ∈ Set.Ioo 0 A, HasDerivAt F (f x) x) :
    (∑ k ∈ Finset.Icc 1 ⌊A⌋₊, f k) ≤ F A - F 0 ∧
    F A - F 0 - 2 * f 0 ≤ ∑ k ∈ Finset.Icc 1 ⌊A⌋₊, f k := by
  have hmvt : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ A →
      (b - a) * f b ≤ F b - F a ∧ F b - F a ≤ (b - a) * f a := by
    intro a b ha hab hb
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F f hlt
        (hF_cont.mono (Set.Icc_subset_Icc ha hb))
        (fun x hx => hF_deriv x ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩)
      have hba : 0 < b - a := sub_pos.mpr hlt
      have heq : F b - F a = (b - a) * f c := by
        have hne : b - a ≠ 0 := hba.ne'
        field_simp [hne] at hslope
        linarith
      rw [heq]
      constructor
      · exact mul_le_mul_of_nonneg_left (hf_anti (ha.trans hc.1.le) hc.2.le hb) hba.le
      · exact mul_le_mul_of_nonneg_left (hf_anti ha hc.1.le (hc.2.le.trans hb)) hba.le
  have hsum_eq : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, f (k : ℝ) = ∑ j ∈ Finset.range N, f ((j : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, Nat.cast_succ, add_comm]
  set M := ⌊A⌋₊
  have hMA : (M : ℝ) ≤ A := Nat.floor_le hA
  have hAM : A < (M : ℝ) + 1 := Nat.lt_floor_add_one A
  constructor
  · rw [hsum_eq M]
    have hstep : ∑ j ∈ Finset.range M, f ((j : ℝ) + 1) ≤
        ∑ j ∈ Finset.range M, (F ((j : ℝ) + 1) - F (j : ℝ)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjM : j + 1 ≤ M := Finset.mem_range.mp hj
      have h1 : (j : ℝ) + 1 ≤ A := by
        have : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hjM
        push_cast at this; linarith
      have h := (hmvt (j : ℝ) ((j : ℝ) + 1) (Nat.cast_nonneg j) (by linarith) h1).1
      linarith
    have htel : ∑ j ∈ Finset.range M, (F ((j : ℝ) + 1) - F (j : ℝ)) = F (M : ℝ) - F 0 := by
      have := Finset.sum_range_sub (fun j : ℕ => F (j : ℝ)) M
      simpa [Nat.cast_succ] using this
    have htail : 0 ≤ F A - F (M : ℝ) := by
      have h := (hmvt (M : ℝ) A (Nat.cast_nonneg M) hMA le_rfl).1
      have hnn : 0 ≤ (A - (M : ℝ)) * f A := mul_nonneg (by linarith) (hf_nonneg A hA le_rfl)
      linarith
    linarith
  · rw [hsum_eq M]
    rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · simp only [hM0, Finset.range_zero, Finset.sum_empty]
      have hA1 : A ≤ 1 := by
        have : A < ((0 : ℕ) : ℝ) + 1 := hM0 ▸ hAM
        simp only [Nat.cast_zero, zero_add] at this
        linarith
      have h1 := (hmvt 0 A le_rfl hA le_rfl).2
      have hf0 : 0 ≤ f 0 := hf_nonneg 0 le_rfl hA
      nlinarith
    · have hstep : ∑ j ∈ Finset.range (M - 1), (F ((j : ℝ) + 2) - F ((j : ℝ) + 1)) ≤
          ∑ j ∈ Finset.range (M - 1), f ((j : ℝ) + 1) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjM : j + 2 ≤ M := by have := Finset.mem_range.mp hj; omega
        have h2 : (j : ℝ) + 2 ≤ A := by
          have : ((j + 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hjM
          push_cast at this; linarith
        have h := (hmvt ((j : ℝ) + 1) ((j : ℝ) + 2) (by positivity) (by linarith) h2).2
        linarith
      have htel : ∑ j ∈ Finset.range (M - 1), (F ((j : ℝ) + 2) - F ((j : ℝ) + 1)) =
          F (M : ℝ) - F 1 := by
        have := Finset.sum_range_sub (fun j : ℕ => F ((j : ℝ) + 1)) (M - 1)
        have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
          rw [Nat.cast_sub hMpos, Nat.cast_one]; ring
        rw [hcast, Nat.cast_zero, zero_add] at this
        rw [← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
        rw [h1]
      have hsub : ∑ j ∈ Finset.range (M - 1), f ((j : ℝ) + 1) ≤
          ∑ j ∈ Finset.range M, f ((j : ℝ) + 1) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le M 1)) ?_
        intro j hj _
        have hjM : j + 1 ≤ M := Finset.mem_range.mp hj
        have h1 : (j : ℝ) + 1 ≤ A := by
          have : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hjM
          push_cast at this; linarith
        exact hf_nonneg _ (by positivity) h1
      have h1A : (1 : ℝ) ≤ A := by
        have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
        linarith
      have hhead := (hmvt 0 1 le_rfl (by norm_num) h1A).2
      have htail := (hmvt (M : ℝ) A (Nat.cast_nonneg M) hMA le_rfl).2
      have hfM : f (M : ℝ) ≤ f 0 := hf_anti le_rfl (Nat.cast_nonneg M) hMA
      have hfM0 : 0 ≤ f (M : ℝ) := hf_nonneg (M : ℝ) (Nat.cast_nonneg M) hMA
      have htail2 : F A - F (M : ℝ) ≤ f 0 := by nlinarith
      linarith

private lemma sum_Icc_sq (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) ^ 2) = (M : ℝ) * ((M : ℝ) + 1) * (2 * (M : ℝ) + 1) / 6 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    push_cast
    ring

private lemma sum_Icc_sq_sub_ge (r : ℝ) (hr : 0 ≤ r) :
    (2 / 3 : ℝ) * r ^ 3 - 2 * r ^ 2 ≤ ∑ b ∈ Finset.Icc 1 ⌊r⌋₊, (r ^ 2 - (b : ℝ) ^ 2) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, sum_Icc_sq]
  have hcard : ⌊r⌋₊ + 1 - 1 = ⌊r⌋₊ := by omega
  rw [hcard]
  by_cases hr1 : r < 1
  · have hfl : ⌊r⌋₊ = 0 := Nat.floor_eq_zero.mpr hr1
    rw [hfl]
    simp only [Nat.cast_zero, zero_mul, zero_add, mul_one, zero_div, sub_zero]
    nlinarith [sq_nonneg r]
  · push_neg at hr1
    have hMle : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr
    have hMge : r - 1 ≤ (⌊r⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one r]
    have hM0 : 0 ≤ (⌊r⌋₊ : ℝ) := Nat.cast_nonneg _
    have hpoly : (⌊r⌋₊ : ℝ) * ((⌊r⌋₊ : ℝ) + 1) * (2 * (⌊r⌋₊ : ℝ) + 1) ≤
        r * (r + 1) * (2 * r + 1) := by
      have h1 : (⌊r⌋₊ : ℝ) * ((⌊r⌋₊ : ℝ) + 1) ≤ r * (r + 1) := by nlinarith
      exact mul_le_mul h1 (by linarith) (by linarith) (by positivity)
    have hMr2 : (r - 1) * r ^ 2 ≤ (⌊r⌋₊ : ℝ) * r ^ 2 :=
      mul_le_mul_of_nonneg_right hMge (sq_nonneg r)
    have hdiff_id : (r - 1) * r ^ 2 - r * (r + 1) * (2 * r + 1) / 6 -
        ((2 / 3 : ℝ) * r ^ 3 - 2 * r ^ 2) = r ^ 2 / 2 - r / 6 := by ring
    nlinarith

private lemma sum_sqrt_bounds {A : ℝ} (hA : 0 ≤ A) :
    (∑ k ∈ Finset.Icc 1 ⌊A⌋₊, Real.sqrt (A ^ 2 - (k : ℝ) ^ 2)) ≤ Real.pi / 4 * A ^ 2 ∧
    Real.pi / 4 * A ^ 2 - 2 * A ≤ ∑ k ∈ Finset.Icc 1 ⌊A⌋₊, Real.sqrt (A ^ 2 - (k : ℝ) ^ 2) := by
  rcases hA.eq_or_lt with rfl | hApos
  · simp
  · let f : ℝ → ℝ := fun t => Real.sqrt (A ^ 2 - t ^ 2)
    let F : ℝ → ℝ := fun t => (t / 2) * Real.sqrt (A ^ 2 - t ^ 2) + (A ^ 2 / 2) * Real.arcsin (t / A)
    have hbound := sum_antitone_bounds hA (f := f) (F := F)
      (fun x y hx hxy hy => Real.sqrt_le_sqrt (by nlinarith))
      (fun x _ _ => Real.sqrt_nonneg _)
      (by
        have hc1 : Continuous (fun t : ℝ => (t / 2) * Real.sqrt (A ^ 2 - t ^ 2)) :=
          (continuous_id.div_const 2).mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
        have hc2 : Continuous (fun t : ℝ => (A ^ 2 / 2) * Real.arcsin (t / A)) :=
          continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const A))
        exact (hc1.add hc2).continuousOn)
      (fun x hx => by
        have hx0 : 0 < x := hx.1
        have hxA : x < A := hx.2
        have hdiff : 0 < A ^ 2 - x ^ 2 := by nlinarith
        have hs_pos : 0 < Real.sqrt (A ^ 2 - x ^ 2) := Real.sqrt_pos.mpr hdiff
        have hs_sq : Real.sqrt (A ^ 2 - x ^ 2) ^ 2 = A ^ 2 - x ^ 2 := Real.sq_sqrt hdiff.le
        have hsub : HasDerivAt (fun t : ℝ => A ^ 2 - t ^ 2) (-2 * x) x := by
          have := (hasDerivAt_const x (A ^ 2)).sub (hasDerivAt_pow 2 x)
          exact this.congr_deriv (by simp)
        have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (A ^ 2 - t ^ 2))
            (1 / (2 * Real.sqrt (A ^ 2 - x ^ 2)) * (-2 * x)) x :=
          HasDerivAt.comp x (Real.hasDerivAt_sqrt hdiff.ne') hsub
        have ht1 := ((hasDerivAt_id' x).div_const 2).mul hsqrt
        have hxA1 : x / A ≠ -1 := by rw [ne_eq, div_eq_iff hApos.ne']; linarith
        have hxA2 : x / A ≠ 1 := by rw [ne_eq, div_eq_iff hApos.ne']; linarith
        have harcsin : HasDerivAt (fun t : ℝ => Real.arcsin (t / A))
            (1 / Real.sqrt (1 - (x / A) ^ 2) * (1 / A)) x :=
          HasDerivAt.comp x (Real.hasDerivAt_arcsin hxA1 hxA2) ((hasDerivAt_id' x).div_const A)
        have ht2 := harcsin.const_mul (A ^ 2 / 2)
        have hsq_div : Real.sqrt (1 - (x / A) ^ 2) = Real.sqrt (A ^ 2 - x ^ 2) / A := by
          rw [show (1 : ℝ) - (x / A) ^ 2 = (A ^ 2 - x ^ 2) / A ^ 2 by field_simp [hApos.ne'],
              Real.sqrt_div hdiff.le, Real.sqrt_sq hApos.le]
        refine (ht1.add ht2).congr_deriv ?_
        dsimp only [f, Pi.mul_apply, Pi.add_apply]
        rw [hsq_div]
        set s := Real.sqrt (A ^ 2 - x ^ 2)
        have hA2 : A ^ 2 = s ^ 2 + x ^ 2 := by linarith [hs_sq]
        field_simp [hs_pos.ne', hApos.ne']
        rw [hA2]
        ring)
    have hFA : F A = Real.pi / 4 * A ^ 2 := by
      simp only [F, sub_self, Real.sqrt_zero, mul_zero, zero_add, div_self hApos.ne', Real.arcsin_one]
      ring
    have hF0 : F 0 = 0 := by
      simp only [F, zero_div, zero_mul, Real.arcsin_zero, mul_zero, add_zero]
    have hf0 : f 0 = A := by
      simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_sq hA]
    simpa only [hFA, hF0, sub_zero, hf0] using hbound

private lemma sum_cube_sqrt_ge {A : ℝ} (hA : 0 ≤ A) :
    3 * Real.pi / 16 * A ^ 4 - 2 * A ^ 3 ≤
      ∑ k ∈ Finset.Icc 1 ⌊A⌋₊, (A ^ 2 - (k : ℝ) ^ 2) * Real.sqrt (A ^ 2 - (k : ℝ) ^ 2) := by
  rcases hA.eq_or_lt with rfl | hApos
  · simp
  · let f : ℝ → ℝ := fun t => (A ^ 2 - t ^ 2) * Real.sqrt (A ^ 2 - t ^ 2)
    let F : ℝ → ℝ := fun t =>
      (t / 4) * (A ^ 2 - t ^ 2) * Real.sqrt (A ^ 2 - t ^ 2) +
      (3 / 8) * A ^ 2 * t * Real.sqrt (A ^ 2 - t ^ 2) +
      (3 / 8) * A ^ 4 * Real.arcsin (t / A)
    have hbound := (sum_antitone_bounds hA (f := f) (F := F)
      (fun x y hx hxy hy => by
        have h1 : A ^ 2 - y ^ 2 ≤ A ^ 2 - x ^ 2 := by nlinarith
        have h2 : 0 ≤ A ^ 2 - y ^ 2 := by nlinarith
        exact mul_le_mul h1 (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _) (by linarith))
      (fun x hx hxA => mul_nonneg (by nlinarith) (Real.sqrt_nonneg _))
      (by
        have hc_sq : Continuous (fun t : ℝ => A ^ 2 - t ^ 2) := continuous_const.sub (continuous_pow 2)
        have hc_rt : Continuous (fun t : ℝ => Real.sqrt (A ^ 2 - t ^ 2)) := Real.continuous_sqrt.comp hc_sq
        have hc1 : Continuous (fun t : ℝ => (t / 4) * (A ^ 2 - t ^ 2) * Real.sqrt (A ^ 2 - t ^ 2)) :=
          ((continuous_id.div_const 4).mul hc_sq).mul hc_rt
        have hc2 : Continuous (fun t : ℝ => (3 / 8) * A ^ 2 * t * Real.sqrt (A ^ 2 - t ^ 2)) :=
          (continuous_const.mul continuous_id).mul hc_rt
        have hc3 : Continuous (fun t : ℝ => (3 / 8) * A ^ 4 * Real.arcsin (t / A)) :=
          continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const A))
        exact ((hc1.add hc2).add hc3).continuousOn)
      (fun x hx => by
        have hx0 : 0 < x := hx.1
        have hxA : x < A := hx.2
        have hdiff : 0 < A ^ 2 - x ^ 2 := by nlinarith
        have hs_pos : 0 < Real.sqrt (A ^ 2 - x ^ 2) := Real.sqrt_pos.mpr hdiff
        have hs_sq : Real.sqrt (A ^ 2 - x ^ 2) ^ 2 = A ^ 2 - x ^ 2 := Real.sq_sqrt hdiff.le
        have hsub : HasDerivAt (fun t : ℝ => A ^ 2 - t ^ 2) (-2 * x) x := by
          have := (hasDerivAt_const x (A ^ 2)).sub (hasDerivAt_pow 2 x)
          exact this.congr_deriv (by simp)
        have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (A ^ 2 - t ^ 2))
            (1 / (2 * Real.sqrt (A ^ 2 - x ^ 2)) * (-2 * x)) x :=
          HasDerivAt.comp x (Real.hasDerivAt_sqrt hdiff.ne') hsub
        have ht1 := (((hasDerivAt_id' x).div_const 4).mul hsub).mul hsqrt
        have ht2 := ((hasDerivAt_id' x).const_mul ((3 / 8 : ℝ) * A ^ 2)).mul hsqrt
        have hxA1 : x / A ≠ -1 := by rw [ne_eq, div_eq_iff hApos.ne']; linarith
        have hxA2 : x / A ≠ 1 := by rw [ne_eq, div_eq_iff hApos.ne']; linarith
        have harcsin : HasDerivAt (fun t : ℝ => Real.arcsin (t / A))
            (1 / Real.sqrt (1 - (x / A) ^ 2) * (1 / A)) x :=
          HasDerivAt.comp x (Real.hasDerivAt_arcsin hxA1 hxA2) ((hasDerivAt_id' x).div_const A)
        have ht3 := harcsin.const_mul ((3 / 8 : ℝ) * A ^ 4)
        have hsq_div : Real.sqrt (1 - (x / A) ^ 2) = Real.sqrt (A ^ 2 - x ^ 2) / A := by
          rw [show (1 : ℝ) - (x / A) ^ 2 = (A ^ 2 - x ^ 2) / A ^ 2 by field_simp [hApos.ne'],
              Real.sqrt_div hdiff.le, Real.sqrt_sq hApos.le]
        have hcomb := (ht1.add ht2).add ht3
        refine hcomb.congr_deriv ?_
        dsimp only [f, Pi.mul_apply, Pi.add_apply]
        rw [hsq_div]
        set s := Real.sqrt (A ^ 2 - x ^ 2)
        have hA2 : A ^ 2 = s ^ 2 + x ^ 2 := by linarith [hs_sq]
        have hA4 : A ^ 4 = (s ^ 2 + x ^ 2) ^ 2 := by rw [show A ^ 4 = (A ^ 2) ^ 2 by ring, hA2]
        field_simp [hs_pos.ne', hApos.ne']
        rw [hA4, hA2]
        ring)).2
    have hFA : F A = 3 * Real.pi / 16 * A ^ 4 := by
      simp only [F, sub_self, Real.sqrt_zero, mul_zero, zero_add, div_self hApos.ne', Real.arcsin_one]
      ring
    have hF0 : F 0 = 0 := by
      simp only [F, zero_div, zero_mul, mul_zero, Real.arcsin_zero, add_zero]
    have hf0 : f 0 = A ^ 3 := by
      simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_sq hA]
      ring
    simpa only [hFA, hF0, sub_zero, hf0] using hbound

private lemma sum_sq_sub_bounds {A : ℝ} (hA : 0 ≤ A) :
    (∑ k ∈ Finset.Icc 1 ⌊A⌋₊, (A ^ 2 - (k : ℝ) ^ 2)) ≤ 2 / 3 * A ^ 3 ∧
    2 / 3 * A ^ 3 - 2 * A ^ 2 ≤ ∑ k ∈ Finset.Icc 1 ⌊A⌋₊, (A ^ 2 - (k : ℝ) ^ 2) := by
  let f : ℝ → ℝ := fun t => A ^ 2 - t ^ 2
  let F : ℝ → ℝ := fun t => A ^ 2 * t - t ^ 3 / 3
  have hbound := sum_antitone_bounds hA (f := f) (F := F)
    (fun x y hx hxy hy => by nlinarith)
    (fun x hx hxA => by nlinarith)
    (by
      exact ((continuous_const.mul continuous_id).sub ((continuous_pow 3).div_const 3)).continuousOn)
    (fun x _ => by
      have h1 := (hasDerivAt_id x).const_mul (A ^ 2)
      have h2 := (hasDerivAt_pow 3 x).div_const 3
      exact (h1.sub h2).congr_deriv (by simp [f]))
  have hFA : F A = 2 / 3 * A ^ 3 := by simp only [F]; ring
  have hF0 : F 0 = 0 := by simp only [F]; ring
  have hf0 : f 0 = A ^ 2 := by simp only [f]; ring
  simpa only [hFA, hF0, sub_zero, hf0] using hbound

private lemma sum_sq_sub_sq_ge {A : ℝ} (hA : 0 ≤ A) :
    8 / 15 * A ^ 5 - 2 * A ^ 4 ≤ ∑ k ∈ Finset.Icc 1 ⌊A⌋₊, (A ^ 2 - (k : ℝ) ^ 2) ^ 2 := by
  let f : ℝ → ℝ := fun t => (A ^ 2 - t ^ 2) ^ 2
  let F : ℝ → ℝ := fun t => A ^ 4 * t - 2 / 3 * A ^ 2 * t ^ 3 + t ^ 5 / 5
  have hbound := (sum_antitone_bounds hA (f := f) (F := F)
    (fun x y hx hxy hy => by
      have h1 : A ^ 2 - y ^ 2 ≤ A ^ 2 - x ^ 2 := by nlinarith
      have h2 : 0 ≤ A ^ 2 - y ^ 2 := by nlinarith
      nlinarith)
    (fun x _ _ => sq_nonneg _)
    (by
      have hc1 : Continuous (fun t : ℝ => A ^ 4 * t - 2 / 3 * A ^ 2 * t ^ 3) :=
        (continuous_const.mul continuous_id).sub (continuous_const.mul (continuous_pow 3))
      exact (hc1.add ((continuous_pow 5).div_const 5)).continuousOn)
    (fun x _ => by
      have h1 := (hasDerivAt_id x).const_mul (A ^ 4)
      have h2 := (hasDerivAt_pow 3 x).const_mul (2 / 3 * A ^ 2)
      have h3 := (hasDerivAt_pow 5 x).div_const 5
      exact ((h1.sub h2).add h3).congr_deriv (by simp [f]; ring))).2
  have hFA : F A = 8 / 15 * A ^ 5 := by simp only [F]; ring
  have hF0 : F 0 = 0 := by simp only [F]; ring
  have hf0 : f 0 = A ^ 4 := by simp only [f]; ring
  simpa only [hFA, hF0, sub_zero, hf0] using hbound

private def ballLatN (n m : ℕ) (A : ℝ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.Icc 1 m).filter fun k =>
    ∑ j : Fin n, ((k j : ℝ)) ^ 2 ≤ A ^ 2

private def ballLat (d : Dim) (m : ℕ) (A : ℝ) : Finset (Fin d.toNat → ℕ) :=
  ballLatN d.toNat m A

private def sigma2 (A : ℝ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 ⌊A⌋₊).sigma fun a => Finset.Icc 1 ⌊Real.sqrt (A ^ 2 - (a : ℝ) ^ 2)⌋₊

private def sigma3 (A : ℝ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 ⌊A⌋₊).sigma fun c => sigma2 (Real.sqrt (A ^ 2 - (c : ℝ) ^ 2))

private lemma sigma2_bounds {A : ℝ} (hA : 0 ≤ A) :
    ((sigma2 A).card : ℝ) ≤ Real.pi / 4 * A ^ 2 ∧
    Real.pi / 4 * A ^ 2 - 3 * A ≤ ((sigma2 A).card : ℝ) ∧
    Real.pi / 8 * A ^ 4 - 4 * A ^ 3 ≤
      ∑ p ∈ sigma2 A, (A ^ 2 - ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
  have hcard_eq : ((sigma2 A).card : ℝ) =
      ∑ a ∈ Finset.Icc 1 ⌊A⌋₊, (⌊Real.sqrt (A ^ 2 - (a : ℝ) ^ 2)⌋₊ : ℝ) := by
    simp only [sigma2, Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Nat.card_Icc]
    have : ⌊Real.sqrt (A ^ 2 - (a : ℝ) ^ 2)⌋₊ + 1 - 1 = ⌊Real.sqrt (A ^ 2 - (a : ℝ) ^ 2)⌋₊ := by omega
    rw [this]
  have hsqrt := sum_sqrt_bounds hA
  have hcard_le : ((sigma2 A).card : ℝ) ≤ Real.pi / 4 * A ^ 2 := by
    rw [hcard_eq]
    calc ∑ a ∈ Finset.Icc 1 ⌊A⌋₊, (⌊Real.sqrt (A ^ 2 - (a : ℝ) ^ 2)⌋₊ : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 ⌊A⌋₊, Real.sqrt (A ^ 2 - (a : ℝ) ^ 2) :=
          Finset.sum_le_sum fun a _ => Nat.floor_le (Real.sqrt_nonneg _)
      _ ≤ Real.pi / 4 * A ^ 2 := hsqrt.1
  have hcard_ge : Real.pi / 4 * A ^ 2 - 3 * A ≤ ((sigma2 A).card : ℝ) := by
    rw [hcard_eq]
    have h1 : ∑ a ∈ Finset.Icc 1 ⌊A⌋₊, (Real.sqrt (A ^ 2 - (a : ℝ) ^ 2) - 1) ≤
        ∑ a ∈ Finset.Icc 1 ⌊A⌋₊, (⌊Real.sqrt (A ^ 2 - (a : ℝ) ^ 2)⌋₊ : ℝ) :=
      Finset.sum_le_sum fun a _ => by linarith [Nat.lt_floor_add_one (Real.sqrt (A ^ 2 - (a : ℝ) ^ 2))]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at h1
    have hfl : ((⌊A⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ A := by
      have : ⌊A⌋₊ + 1 - 1 = ⌊A⌋₊ := by omega
      rw [this]; exact Nat.floor_le hA
    linarith [hsqrt.2]
  have henergy_ge : Real.pi / 8 * A ^ 4 - 4 * A ^ 3 ≤
      ∑ p ∈ sigma2 A, (A ^ 2 - ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    rw [sigma2, Finset.sum_sigma]
    have hstep : ∑ a ∈ Finset.Icc 1 ⌊A⌋₊,
        ((2 / 3 : ℝ) * (A ^ 2 - (a : ℝ) ^ 2) * Real.sqrt (A ^ 2 - (a : ℝ) ^ 2) -
          2 * (A ^ 2 - (a : ℝ) ^ 2)) ≤
        ∑ a ∈ Finset.Icc 1 ⌊A⌋₊, ∑ b ∈ Finset.Icc 1 ⌊Real.sqrt (A ^ 2 - (a : ℝ) ^ 2)⌋₊,
          (A ^ 2 - ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have haA : (a : ℝ) ≤ A :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp ha).2) (Nat.floor_le hA)
      have hdiff : 0 ≤ A ^ 2 - (a : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) a]
      set r := Real.sqrt (A ^ 2 - (a : ℝ) ^ 2)
      have hr2 : r ^ 2 = A ^ 2 - (a : ℝ) ^ 2 := Real.sq_sqrt hdiff
      have h1 := sum_Icc_sq_sub_ge r (Real.sqrt_nonneg _)
      have h2 : ∑ b ∈ Finset.Icc 1 ⌊r⌋₊, (r ^ 2 - (b : ℝ) ^ 2) =
          ∑ b ∈ Finset.Icc 1 ⌊r⌋₊, (A ^ 2 - ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) := by
        refine Finset.sum_congr rfl fun b _ => by rw [hr2]; ring
      rw [← h2]
      have hr3 : r ^ 3 = (A ^ 2 - (a : ℝ) ^ 2) * r := by
        calc r ^ 3 = r ^ 2 * r := by ring
          _ = (A ^ 2 - (a : ℝ) ^ 2) * r := by rw [hr2]
      linarith
    rw [Finset.sum_sub_distrib] at hstep
    have hmain : ∑ a ∈ Finset.Icc 1 ⌊A⌋₊,
        (2 / 3 : ℝ) * (A ^ 2 - (a : ℝ) ^ 2) * Real.sqrt (A ^ 2 - (a : ℝ) ^ 2) =
        (2 / 3 : ℝ) * ∑ a ∈ Finset.Icc 1 ⌊A⌋₊, (A ^ 2 - (a : ℝ) ^ 2) * Real.sqrt (A ^ 2 - (a : ℝ) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    have herr : ∑ a ∈ Finset.Icc 1 ⌊A⌋₊, 2 * (A ^ 2 - (a : ℝ) ^ 2) =
        2 * ∑ a ∈ Finset.Icc 1 ⌊A⌋₊, (A ^ 2 - (a : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
    have hcube := sum_cube_sqrt_ge hA
    have hsqb := (sum_sq_sub_bounds hA).1
    have hA3 : 0 ≤ A ^ 3 := pow_nonneg hA 3
    linarith
  exact ⟨hcard_le, hcard_ge, henergy_ge⟩

private lemma sigma3_bounds {A : ℝ} (hA : 0 ≤ A) :
    ((sigma3 A).card : ℝ) ≤ Real.pi / 6 * A ^ 3 ∧
    Real.pi / 6 * A ^ 3 - 5 * A ^ 2 ≤ ((sigma3 A).card : ℝ) ∧
    Real.pi / 15 * A ^ 5 - 5 * A ^ 4 ≤
      ∑ p ∈ sigma3 A, (A ^ 2 - ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2)) := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hcard_eq : ((sigma3 A).card : ℝ) =
      ∑ c ∈ Finset.Icc 1 ⌊A⌋₊, ((sigma2 (Real.sqrt (A ^ 2 - (c : ℝ) ^ 2))).card : ℝ) := by
    simp only [sigma3, Finset.card_sigma, Nat.cast_sum]
  have hsqb := sum_sq_sub_bounds hA
  have hfl : ((⌊A⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ A := by
    have : ⌊A⌋₊ + 1 - 1 = ⌊A⌋₊ := by omega
    rw [this]; exact Nat.floor_le hA
  have hcard_le : ((sigma3 A).card : ℝ) ≤ Real.pi / 6 * A ^ 3 := by
    rw [hcard_eq]
    calc ∑ c ∈ Finset.Icc 1 ⌊A⌋₊, ((sigma2 (Real.sqrt (A ^ 2 - (c : ℝ) ^ 2))).card : ℝ)
        ≤ ∑ c ∈ Finset.Icc 1 ⌊A⌋₊, Real.pi / 4 * (A ^ 2 - (c : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hcA : (c : ℝ) ≤ A :=
            le_trans (by exact_mod_cast (Finset.mem_Icc.mp hc).2) (Nat.floor_le hA)
          have hdiff : 0 ≤ A ^ 2 - (c : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) c]
          have h1 := (sigma2_bounds (Real.sqrt_nonneg (A ^ 2 - (c : ℝ) ^ 2))).1
          rwa [Real.sq_sqrt hdiff] at h1
      _ = Real.pi / 4 * ∑ c ∈ Finset.Icc 1 ⌊A⌋₊, (A ^ 2 - (c : ℝ) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ Real.pi / 4 * (2 / 3 * A ^ 3) :=
          mul_le_mul_of_nonneg_left hsqb.1 (by positivity)
      _ = Real.pi / 6 * A ^ 3 := by ring
  have hcard_ge : Real.pi / 6 * A ^ 3 - 5 * A ^ 2 ≤ ((sigma3 A).card : ℝ) := by
    rw [hcard_eq]
    have h1 : ∑ c ∈ Finset.Icc 1 ⌊A⌋₊, (Real.pi / 4 * (A ^ 2 - (c : ℝ) ^ 2) - 3 * A) ≤
        ∑ c ∈ Finset.Icc 1 ⌊A⌋₊, ((sigma2 (Real.sqrt (A ^ 2 - (c : ℝ) ^ 2))).card : ℝ) := by
      refine Finset.sum_le_sum fun c hc => ?_
      have hcA : (c : ℝ) ≤ A :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hc).2) (Nat.floor_le hA)
      have hdiff : 0 ≤ A ^ 2 - (c : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) c]
      have hrt : Real.sqrt (A ^ 2 - (c : ℝ) ^ 2) ≤ A := by
        calc Real.sqrt (A ^ 2 - (c : ℝ) ^ 2) ≤ Real.sqrt (A ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c : ℝ)])
          _ = A := Real.sqrt_sq hA
      have h2 := (sigma2_bounds (Real.sqrt_nonneg (A ^ 2 - (c : ℝ) ^ 2))).2.1
      rw [Real.sq_sqrt hdiff] at h2
      linarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
    have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
    have h2 : Real.pi / 4 * (2 / 3 * A ^ 3 - 2 * A ^ 2) ≤
        Real.pi / 4 * ∑ c ∈ Finset.Icc 1 ⌊A⌋₊, (A ^ 2 - (c : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hsqb.2 (by positivity)
    nlinarith
  have henergy_ge : Real.pi / 15 * A ^ 5 - 5 * A ^ 4 ≤
      ∑ p ∈ sigma3 A, (A ^ 2 - ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2)) := by
    rw [sigma3, Finset.sum_sigma]
    have h1 : ∑ c ∈ Finset.Icc 1 ⌊A⌋₊, (Real.pi / 8 * (A ^ 2 - (c : ℝ) ^ 2) ^ 2 - 4 * A ^ 3) ≤
        ∑ c ∈ Finset.Icc 1 ⌊A⌋₊, ∑ q ∈ sigma2 (Real.sqrt (A ^ 2 - (c : ℝ) ^ 2)),
          (A ^ 2 - ((c : ℝ) ^ 2 + (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) := by
      refine Finset.sum_le_sum fun c hc => ?_
      have hcA : (c : ℝ) ≤ A :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hc).2) (Nat.floor_le hA)
      have hdiff : 0 ≤ A ^ 2 - (c : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) c]
      set r := Real.sqrt (A ^ 2 - (c : ℝ) ^ 2)
      have hr2 : r ^ 2 = A ^ 2 - (c : ℝ) ^ 2 := Real.sq_sqrt hdiff
      have hrA : r ≤ A := by
        calc r ≤ Real.sqrt (A ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c : ℝ)])
          _ = A := Real.sqrt_sq hA
      have hr3 : r ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrA 3
      have hr4 : r ^ 4 = (A ^ 2 - (c : ℝ) ^ 2) ^ 2 := by
        calc r ^ 4 = (r ^ 2) ^ 2 := by ring
          _ = (A ^ 2 - (c : ℝ) ^ 2) ^ 2 := by rw [hr2]
      have h2 := (sigma2_bounds (show 0 ≤ r from Real.sqrt_nonneg _)).2.2
      have h3 : ∑ q ∈ sigma2 r, (r ^ 2 - ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) =
          ∑ q ∈ sigma2 r, (A ^ 2 - ((c : ℝ) ^ 2 + (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) := by
        refine Finset.sum_congr rfl fun q _ => by rw [hr2]; ring
      rw [← h3]
      rw [hr4] at h2
      linarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
    have h4th := sum_sq_sub_sq_ge hA
    have h2 : Real.pi / 8 * (8 / 15 * A ^ 5 - 2 * A ^ 4) ≤
        Real.pi / 8 * ∑ c ∈ Finset.Icc 1 ⌊A⌋₊, (A ^ 2 - (c : ℝ) ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left h4th (by positivity)
    have hA3 : 0 ≤ A ^ 3 := pow_nonneg hA 3
    have hA4 : 0 ≤ A ^ 4 := pow_nonneg hA 4
    nlinarith
  exact ⟨hcard_le, hcard_ge, henergy_ge⟩

private lemma ballLat_bounds (d : Dim) (m : ℕ) {A : ℝ} (hA0 : 0 ≤ A) (hAm : A ≤ (m : ℝ)) :
    ((ballLat d m A).card : ℝ) ≤ (unitBallVol d / 2 ^ d.toNat) * A ^ d.toNat ∧
    (unitBallVol d / 2 ^ d.toNat) * A ^ d.toNat - 5 * A ^ (d.toNat - 1) ≤
      ((ballLat d m A).card : ℝ) ∧
    (1 + d.toReal / 2)⁻¹ * (unitBallVol d / 2 ^ d.toNat) * A ^ (d.toNat + 2) -
        5 * A ^ (d.toNat + 1) ≤
      ∑ k ∈ ballLat d m A, (A ^ 2 - ∑ j : Fin d.toNat, ((k j : ℝ)) ^ 2) := by
  cases d with
  | d2 =>
    dsimp only [ballLat, Dim.toNat, Dim.toReal, unitBallVol]
    let f2 : (Σ _ : ℕ, ℕ) → (Fin 2 → ℕ) := fun p => ![p.1, p.2]
    have hf2_inj : Function.Injective f2 := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have h0 : a₁ = a₂ := by simpa [f2] using congrFun h 0
      have h1 : b₁ = b₂ := by simpa [f2] using congrFun h 1
      subst h0; subst h1; rfl
    have himg : ballLatN 2 m A = (sigma2 A).image f2 := by
      ext k
      simp only [ballLatN, sigma2, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
        Finset.mem_image, Finset.mem_sigma]
      constructor
      · rintro ⟨hk, hsq⟩
        refine ⟨⟨k 0, k 1⟩, ⟨⟨(hk 0).1, ?_⟩, ⟨(hk 1).1, ?_⟩⟩, ?_⟩
        · rw [Fin.sum_univ_two] at hsq
          have h0 : (k 0 : ℝ) ≤ A := by nlinarith [Nat.cast_nonneg (α := ℝ) (k 0), sq_nonneg (k 1 : ℝ)]
          exact Nat.le_floor h0
        · rw [Fin.sum_univ_two] at hsq
          have h1 : (k 1 : ℝ) ≤ Real.sqrt (A ^ 2 - (k 0 : ℝ) ^ 2) :=
            Real.le_sqrt_of_sq_le (by linarith)
          exact Nat.le_floor h1
        · ext j; fin_cases j <;> rfl
      · rintro ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl⟩
        have haA : (a : ℝ) ≤ A := le_trans (by exact_mod_cast ha2) (Nat.floor_le hA0)
        have hdiff : 0 ≤ A ^ 2 - (a : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) a]
        have hbr : (b : ℝ) ≤ Real.sqrt (A ^ 2 - (a : ℝ) ^ 2) :=
          le_trans (by exact_mod_cast hb2) (Nat.floor_le (Real.sqrt_nonneg _))
        have hbA : (b : ℝ) ≤ A := by
          calc (b : ℝ) ≤ Real.sqrt (A ^ 2 - (a : ℝ) ^ 2) := hbr
            _ ≤ Real.sqrt (A ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a : ℝ)])
            _ = A := Real.sqrt_sq hA0
        have ham : a ≤ m := by exact_mod_cast haA.trans hAm
        have hbm : b ≤ m := by exact_mod_cast hbA.trans hAm
        refine ⟨fun j => by fin_cases j <;> simp [f2, ha1, ham, hb1, hbm], ?_⟩
        rw [Fin.sum_univ_two]
        simp only [f2, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hbsq : (b : ℝ) ^ 2 ≤ A ^ 2 - (a : ℝ) ^ 2 := by
          calc (b : ℝ) ^ 2 ≤ Real.sqrt (A ^ 2 - (a : ℝ) ^ 2) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg b) hbr 2
            _ = A ^ 2 - (a : ℝ) ^ 2 := Real.sq_sqrt hdiff
        linarith
    have hcard : (ballLatN 2 m A).card = (sigma2 A).card := by
      rw [himg, Finset.card_image_of_injective _ hf2_inj]
    have hsum : ∑ k ∈ ballLatN 2 m A, (A ^ 2 - ∑ j : Fin 2, ((k j : ℝ)) ^ 2) =
        ∑ p ∈ sigma2 A, (A ^ 2 - ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
      rw [himg, Finset.sum_image (fun x _ y _ h => hf2_inj h)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fin.sum_univ_two]
      simp [f2]
    have hb := sigma2_bounds hA0
    have hA3 : 0 ≤ A ^ 3 := pow_nonneg hA0 3
    have hpi4 : Real.pi / 2 ^ 2 * A ^ 2 = Real.pi / 4 * A ^ 2 := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hcard, hpi4]; exact hb.1
    · rw [hcard, hpi4, show (2 : ℕ) - 1 = 1 by decide, pow_one]; linarith [hb.2.1]
    · calc (1 + (2 : ℝ) / 2)⁻¹ * (Real.pi / 2 ^ 2) * A ^ (2 + 2) - 5 * A ^ (2 + 1)
          = Real.pi / 8 * A ^ 4 - 5 * A ^ 3 := by ring
        _ ≤ Real.pi / 8 * A ^ 4 - 4 * A ^ 3 := by linarith
        _ ≤ ∑ p ∈ sigma2 A, (A ^ 2 - ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := hb.2.2
        _ = _ := hsum.symm
  | d3 =>
    dsimp only [ballLat, Dim.toNat, Dim.toReal, unitBallVol]
    let f3 : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → (Fin 3 → ℕ) := fun p => ![p.1, p.2.1, p.2.2]
    have hf3_inj : Function.Injective f3 := by
      rintro ⟨c₁, a₁, b₁⟩ ⟨c₂, a₂, b₂⟩ h
      have h0 : c₁ = c₂ := by simpa [f3] using congrFun h 0
      have h1 : a₁ = a₂ := by simpa [f3] using congrFun h 1
      have h2 : b₁ = b₂ := by simpa [f3] using congrFun h 2
      subst h0; subst h1; subst h2; rfl
    have himg : ballLatN 3 m A = (sigma3 A).image f3 := by
      ext k
      simp only [ballLatN, sigma3, sigma2, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
        Finset.mem_image, Finset.mem_sigma]
      constructor
      · rintro ⟨hk, hsq⟩
        rw [Fin.sum_univ_three] at hsq
        have hcA : (k 0 : ℝ) ≤ A := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (k 0), sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
        have hdiff : 0 ≤ A ^ 2 - (k 0 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (k 0)]
        set r := Real.sqrt (A ^ 2 - (k 0 : ℝ) ^ 2)
        have hr2 : r ^ 2 = A ^ 2 - (k 0 : ℝ) ^ 2 := Real.sq_sqrt hdiff
        have ha_le : (k 1 : ℝ) ≤ r := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (k 2 : ℝ)])
        have hb_le : (k 2 : ℝ) ≤ Real.sqrt (r ^ 2 - (k 1 : ℝ) ^ 2) :=
          Real.le_sqrt_of_sq_le (by linarith)
        refine ⟨⟨k 0, ⟨k 1, k 2⟩⟩, ⟨⟨(hk 0).1, Nat.le_floor hcA⟩,
          ⟨⟨(hk 1).1, Nat.le_floor ha_le⟩, ⟨(hk 2).1, Nat.le_floor hb_le⟩⟩⟩, ?_⟩
        ext j; fin_cases j <;> rfl
      · rintro ⟨⟨c, ⟨a, b⟩⟩, ⟨⟨hc1, hc2⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩⟩, rfl⟩
        have hcA : (c : ℝ) ≤ A := le_trans (by exact_mod_cast hc2) (Nat.floor_le hA0)
        have hdiff : 0 ≤ A ^ 2 - (c : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) c]
        set r := Real.sqrt (A ^ 2 - (c : ℝ) ^ 2)
        have hr2 : r ^ 2 = A ^ 2 - (c : ℝ) ^ 2 := Real.sq_sqrt hdiff
        have hrA : r ≤ A := by
          calc r ≤ Real.sqrt (A ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c : ℝ)])
            _ = A := Real.sqrt_sq hA0
        have har : (a : ℝ) ≤ r := le_trans (by exact_mod_cast ha2) (Nat.floor_le (Real.sqrt_nonneg _))
        have hdiff2 : 0 ≤ r ^ 2 - (a : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) a]
        have hbr2 : (b : ℝ) ≤ Real.sqrt (r ^ 2 - (a : ℝ) ^ 2) :=
          le_trans (by exact_mod_cast hb2) (Nat.floor_le (Real.sqrt_nonneg _))
        have hbr : (b : ℝ) ≤ r := by
          calc (b : ℝ) ≤ Real.sqrt (r ^ 2 - (a : ℝ) ^ 2) := hbr2
            _ ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a : ℝ)])
            _ = r := Real.sqrt_sq (Real.sqrt_nonneg _)
        have hcm : c ≤ m := by exact_mod_cast hcA.trans hAm
        have ham : a ≤ m := by exact_mod_cast (har.trans hrA).trans hAm
        have hbm : b ≤ m := by exact_mod_cast (hbr.trans hrA).trans hAm
        refine ⟨fun j => by fin_cases j <;> simp [f3, hc1, hcm, ha1, ham, hb1, hbm], ?_⟩
        rw [Fin.sum_univ_three]
        simp [f3]
        have hbsq : (b : ℝ) ^ 2 ≤ r ^ 2 - (a : ℝ) ^ 2 := by
          calc (b : ℝ) ^ 2 ≤ Real.sqrt (r ^ 2 - (a : ℝ) ^ 2) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg b) hbr2 2
            _ = r ^ 2 - (a : ℝ) ^ 2 := Real.sq_sqrt hdiff2
        linarith
    have hcard : (ballLatN 3 m A).card = (sigma3 A).card := by
      rw [himg, Finset.card_image_of_injective _ hf3_inj]
    have hsum : ∑ k ∈ ballLatN 3 m A, (A ^ 2 - ∑ j : Fin 3, ((k j : ℝ)) ^ 2) =
        ∑ p ∈ sigma3 A, (A ^ 2 - ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2)) := by
      rw [himg, Finset.sum_image (fun x _ y _ h => hf3_inj h)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fin.sum_univ_three]
      simp [f3]
    have hb := sigma3_bounds hA0
    have hpi6 : (4 * Real.pi / 3) / 2 ^ 3 * A ^ 3 = Real.pi / 6 * A ^ 3 := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hcard, hpi6]; exact hb.1
    · rw [hcard, hpi6, show (3 : ℕ) - 1 = 2 by decide]; exact hb.2.1
    · calc (1 + (3 : ℝ) / 2)⁻¹ * ((4 * Real.pi / 3) / 2 ^ 3) * A ^ (3 + 2) - 5 * A ^ (3 + 1)
          = Real.pi / 15 * A ^ 5 - 5 * A ^ 4 := by ring
        _ ≤ ∑ p ∈ sigma3 A, (A ^ 2 - ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2)) := hb.2.2
        _ = _ := hsum.symm

private lemma one_sub_rpow_le (d : Dim) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    1 - (1 - δ) ^ (1 + d.toReal / 2) ≤ 3 * δ := by
  have hbase0 : 0 < 1 - δ := by linarith
  have hbase1 : 1 - δ ≤ 1 := by linarith
  have hexp : 1 + d.toReal / 2 ≤ (3 : ℝ) := by cases d <;> norm_num [Dim.toReal]
  have hpow : (1 - δ) ^ (3 : ℝ) ≤ (1 - δ) ^ (1 + d.toReal / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hbase0 hbase1 hexp
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
  have hdiff : 3 * δ - (1 - (1 - δ) ^ 3) = δ ^ 2 * (3 - δ) := by ring
  have hnn : 0 ≤ δ ^ 2 * (3 - δ) := mul_nonneg (sq_nonneg δ) (by linarith)
  linarith

private def trialM (d : Dim) (c : ℝ) (L : ℕ) : ℕ :=
  min (L - 2) ⌊(ferroFrac d c) ^ (1 / d.toReal) * (L : ℝ)⌋₊

private lemma doping_upper_m_limits (d : Dim) (c : ℝ) (hc : 0 < c)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (U : ℕ → ℝ) (hU : ∀ n, 0 < U n)
    (hR : Tendsto (fun n => polaronR d (U n)) atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop) :
    let p := ferroFrac d c
    let α := p ^ (1 / d.toReal)
    Tendsto (fun n => (L n : ℝ)) atTop atTop ∧
    Tendsto (fun n => polaronR d (U n) / (L n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n => (polaronR d (U n))⁻¹) atTop (𝓝 0) ∧
    (∀ n, α * (L n : ℝ) - 2 ≤ (trialM d c (L n) : ℝ) ∧ (trialM d c (L n) : ℝ) ≤ α * (L n : ℝ)) ∧
    Tendsto (fun n => (trialM d c (L n) : ℝ)) atTop atTop ∧
    Tendsto (fun n => ((trialM d c (L n) : ℝ) + 1) / (L n : ℝ)) atTop (𝓝 α) ∧
    Tendsto (fun n => ((trialM d c (L n) : ℝ) + 1) ^ d.toNat / (torusSites d (L n) : ℝ)) atTop (𝓝 p) := by
  intro p α
  let m : ℕ → ℕ := fun n => trialM d c (L n)
  have hdreal : d.toReal = (d.toNat : ℝ) := dim_toReal_eq d
  have hdpos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hp_pos : 0 < p := ferroFrac_pos d hc
  have hp_le1 : p ≤ 1 := ferroFrac_le_one d c
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hp_pos _
  have hα_le1 : α ≤ 1 := Real.rpow_le_one hp_pos.le hp_le1 (by positivity)
  have hα_pow : α ^ d.toNat = p := by
    rw [← Real.rpow_natCast, ← hdreal, ← Real.rpow_mul hp_pos.le, one_div_mul_cancel hdpos.ne',
      Real.rpow_one]
  have hL_pos : ∀ n, (0 : ℝ) < (L n : ℝ) := fun n => Nat.cast_pos.mpr (NeZero.pos (L n))
  have hL_tendsto : Tendsto (fun n => (L n : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [hLR.eventually_ge_atTop (max B 1), hR.eventually_ge_atTop 1] with n h1 h2
    have hRpos : 0 < polaronR d (U n) := by linarith
    have h1' : max B 1 * polaronR d (U n) ≤ (L n : ℝ) := (le_div_iff₀ hRpos).mp h1
    have hB : B ≤ max B 1 := le_max_left _ _
    have h1pos : 0 ≤ max B 1 := le_trans zero_le_one (le_max_right _ _)
    nlinarith
  have hRL_zero : Tendsto (fun n => polaronR d (U n) / (L n : ℝ)) atTop (𝓝 0) := by
    have h1 := tendsto_inv_atTop_zero.comp hLR
    refine h1.congr fun n => ?_
    simp [Function.comp_apply, inv_div]
  have hRinv_zero : Tendsto (fun n => (polaronR d (U n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hR
  have hLinv_zero : Tendsto (fun n => (L n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hL_tendsto
  have hm_bounds : ∀ n, α * (L n : ℝ) - 2 ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ α * (L n : ℝ) := by
    intro n
    constructor
    · change α * (L n : ℝ) - 2 ≤ ((min (L n - 2) ⌊α * (L n : ℝ)⌋₊ : ℕ) : ℝ)
      rw [Nat.cast_min]
      refine le_min ?_ ?_
      · have hL4 : 4 ≤ L n := (hL n).1
        rw [Nat.cast_sub (by omega : 2 ≤ L n)]
        norm_num
        nlinarith [hL_pos n]
      · linarith [Nat.lt_floor_add_one (α * (L n : ℝ))]
    · calc (m n : ℝ) ≤ (⌊α * (L n : ℝ)⌋₊ : ℝ) := by exact_mod_cast min_le_right _ _
        _ ≤ α * (L n : ℝ) := Nat.floor_le (by positivity)
  have hm_tendsto : Tendsto (fun n => (m n : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [hL_tendsto.eventually_ge_atTop ((B + 2) / α)] with n hn
    have h1 : B + 2 ≤ α * (L n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn hα_pos.le
      rwa [mul_div_cancel₀ _ hα_pos.ne'] at this
    linarith [(hm_bounds n).1]
  have hm_ratio : Tendsto (fun n => ((m n : ℝ) + 1) / (L n : ℝ)) atTop (𝓝 α) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n => α - (L n : ℝ)⁻¹) (h := fun n => α + (L n : ℝ)⁻¹) ?_ ?_ ?_ ?_
    · simpa using (tendsto_const_nhds (x := α)).sub hLinv_zero
    · simpa using (tendsto_const_nhds (x := α)).add hLinv_zero
    · filter_upwards with n
      have hLn := hL_pos n
      rw [le_div_iff₀ hLn, sub_mul, inv_mul_cancel₀ hLn.ne']
      linarith [(hm_bounds n).1]
    · filter_upwards with n
      have hLn := hL_pos n
      rw [div_le_iff₀ hLn, add_mul, inv_mul_cancel₀ hLn.ne']
      linarith [(hm_bounds n).2]
  have hm_pow_ratio : Tendsto (fun n => ((m n : ℝ) + 1) ^ d.toNat / (torusSites d (L n) : ℝ)) atTop (𝓝 p) := by
    have h1 : Tendsto (fun n => (((m n : ℝ) + 1) / (L n : ℝ)) ^ d.toNat) atTop (𝓝 (α ^ d.toNat)) :=
      hm_ratio.pow d.toNat
    rw [hα_pow] at h1
    refine h1.congr fun n => ?_
    unfold torusSites; push_cast; rw [div_pow]
  exact ⟨hL_tendsto, hRL_zero, hRinv_zero, hm_bounds, hm_tendsto, hm_ratio, hm_pow_ratio⟩

private lemma doping_upper_ball_ev (d : Dim) (c δ : ℝ) (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (U : ℕ → ℝ) (hU : ∀ n, 0 < U n) (h : ℕ → ℕ)
    (hR : Tendsto (fun n => polaronR d (U n)) atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop)
    (hc_lim : Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop (𝓝 c)) :
    let s_lo := Real.sqrt ((1 - δ) * fermiEnergy d c)
    let s_hi := Real.sqrt ((1 + δ) * fermiEnergy d c)
    let A_lo : ℕ → ℝ := fun n => ((trialM d c (L n) : ℝ) + 1) * (s_lo / (Real.pi * polaronR d (U n)))
    let A_hi : ℕ → ℝ := fun n => ((trialM d c (L n) : ℝ) + 1) * (s_hi / (Real.pi * polaronR d (U n)))
    (∀ᶠ n in atTop, 2 ≤ trialM d c (L n)) ∧
    (∀ᶠ n in atTop, A_hi n ≤ (trialM d c (L n) : ℝ)) ∧
    (∀ᶠ n in atTop, (ballLat d (trialM d c (L n)) (A_lo n)).card ≤ h n) ∧
    (∀ᶠ n in atTop, h n ≤ (ballLat d (trialM d c (L n)) (A_hi n)).card) := by
  intro s_lo s_hi A_lo A_hi
  let m : ℕ → ℕ := fun n => trialM d c (L n)
  have hd1 : 1 ≤ d.toNat := by cases d <;> decide
  have hdreal : d.toReal = (d.toNat : ℝ) := dim_toReal_eq d
  have hdpos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hmc_pos : 0 < fermiEnergy d c := fermiEnergy_pos d hc
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have h1pδ_pos : 0 < 1 + δ := by linarith
  have hs_lo_pos : 0 < s_lo := Real.sqrt_pos.mpr (mul_pos h1mδ_pos hmc_pos)
  have hs_hi_pos : 0 < s_hi := Real.sqrt_pos.mpr (mul_pos h1pδ_pos hmc_pos)
  have hJ_pos : ∀ n, 0 < exchangeJ (U n) := fun n => div_pos (by norm_num) (hU n)
  have hR_pos : ∀ n, 0 < polaronR d (U n) := fun n => Real.rpow_pos_of_pos (hJ_pos n) _
  have hL_pos : ∀ n, (0 : ℝ) < (L n : ℝ) := fun n => Nat.cast_pos.mpr (NeZero.pos (L n))
  have hN_pos : ∀ n, 0 < (torusSites d (L n) : ℝ) := fun n => by
    unfold torusSites; push_cast; exact pow_pos (hL_pos n) _
  obtain ⟨_, hRL_zero, hRinv_zero, _, hm_tendsto, hm_ratio, hm_pow_ratio⟩ :=
    doping_upper_m_limits d c hc L hL U hU hR hLR
  have hev_m2 : ∀ᶠ n in atTop, 2 ≤ m n := by
    filter_upwards [hm_tendsto.eventually_ge_atTop 2] with n hn
    exact_mod_cast hn
  have hev_Ahi_le_m : ∀ᶠ n in atTop, A_hi n ≤ (m n : ℝ) := by
    have hzero : Tendsto (fun n => (1 + ((m n : ℝ))⁻¹) * (s_hi / Real.pi) * (polaronR d (U n))⁻¹)
        atTop (𝓝 0) := by
      have hm_inv : Tendsto (fun n => ((m n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hm_tendsto
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add hm_inv).mul
        (tendsto_const_nhds (x := s_hi / Real.pi))).mul hRinv_zero
      simpa using h1
    filter_upwards [hev_m2, hzero.eventually (gt_mem_nhds one_pos)] with n hm2 hlt
    have hm_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast (by omega : 0 < m n)
    have hmul : A_hi n = (m n : ℝ) * ((1 + ((m n : ℝ))⁻¹) * (s_hi / Real.pi) * (polaronR d (U n))⁻¹) := by
      simp only [A_hi]
      have hR0 := hR_pos n
      field_simp [hm_pos.ne', Real.pi_pos.ne', hR0.ne'] <;> ring
    rw [hmul]
    nlinarith
  have hdensity_eq : ∀ n,
      (h n : ℝ) = (holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) *
        ((torusSites d (L n) : ℝ) * polaronR d (U n) ^ (-d.toReal)) := fun n => by
    unfold holeDensity
    have hR0 : (0 : ℝ) < polaronR d (U n) := hR_pos n
    have hprod : polaronR d (U n) ^ d.toReal * polaronR d (U n) ^ (-d.toReal) = 1 := by
      rw [← Real.rpow_add hR0, add_neg_cancel, Real.rpow_zero]
    have hN0 : (torusSites d (L n) : ℝ) ≠ 0 := (hN_pos n).ne'
    calc (h n : ℝ) = ((h n : ℝ) / (torusSites d (L n) : ℝ)) * (torusSites d (L n) : ℝ) *
            (polaronR d (U n) ^ d.toReal * polaronR d (U n) ^ (-d.toReal)) := by
              rw [div_mul_cancel₀ _ hN0, hprod, mul_one]
      _ = ((h n : ℝ) / (torusSites d (L n) : ℝ) * polaronR d (U n) ^ d.toReal) *
            ((torusSites d (L n) : ℝ) * polaronR d (U n) ^ (-d.toReal)) := by ring
  have hvol_scale : ∀ (s : ℝ) (hs : 0 ≤ s) (n : ℕ),
      (unitBallVol d / 2 ^ d.toNat) * (((m n : ℝ) + 1) * (s / (Real.pi * polaronR d (U n)))) ^ d.toNat =
        fermiDensity d (s ^ 2) * (((m n : ℝ) + 1) ^ d.toNat / (torusSites d (L n) : ℝ)) *
          ((torusSites d (L n) : ℝ) * polaronR d (U n) ^ (-d.toReal)) := by
    intro s hs n
    unfold fermiDensity
    have hR0 : 0 < polaronR d (U n) := hR_pos n
    have hN0 : (torusSites d (L n) : ℝ) ≠ 0 := (hN_pos n).ne'
    have hspow : (s ^ 2) ^ (d.toReal / 2) = s ^ d.toNat := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs]
      have : ((2 : ℕ) : ℝ) * (d.toReal / 2) = (d.toNat : ℝ) := by push_cast; rw [← hdreal]; ring
      rw [this, Real.rpow_natCast]
    have hRpow : ((polaronR d (U n)) ^ d.toNat)⁻¹ = polaronR d (U n) ^ (-d.toReal) := by
      rw [Real.rpow_neg hR0.le, hdreal, Real.rpow_natCast]
    rw [hspow, mul_pow, div_pow, mul_pow, ← hRpow]
    have h2pi : (2 * Real.pi) ^ d.toNat = 2 ^ d.toNat * Real.pi ^ d.toNat := mul_pow 2 Real.pi d.toNat
    rw [h2pi]
    have h2ne : (2 : ℝ) ^ d.toNat ≠ 0 := by positivity
    have hpine : Real.pi ^ d.toNat ≠ 0 := by positivity
    have hRne : polaronR d (U n) ^ d.toNat ≠ 0 := (pow_pos hR0 _).ne'
    field_simp [hN0, h2ne, hpine, hRne] <;> ring
  have hev_Blo_le_h : ∀ᶠ n in atTop, (ballLat d (m n) (A_lo n)).card ≤ h n := by
    have hlim_lo : Tendsto
        (fun n => fermiDensity d ((1 - δ) * fermiEnergy d c) * (((m n : ℝ) + 1) ^ d.toNat / (torusSites d (L n) : ℝ)))
        atTop (𝓝 (fermiDensity d ((1 - δ) * fermiEnergy d c) * ferroFrac d c)) :=
      tendsto_const_nhds.mul hm_pow_ratio
    have hlt_c : fermiDensity d ((1 - δ) * fermiEnergy d c) * ferroFrac d c < c := by
      have hfactor : fermiDensity d ((1 - δ) * fermiEnergy d c) =
          (1 - δ) ^ (d.toReal / 2) * fermiDensity d (fermiEnergy d c) := by
        unfold fermiDensity
        rw [Real.mul_rpow h1mδ_pos.le hmc_pos.le]
        ring
      rw [hfactor, mul_assoc, fermiDensity_mul_ferroFrac d hc]
      have hpow_lt : (1 - δ) ^ (d.toReal / 2) < 1 :=
        Real.rpow_lt_one h1mδ_pos.le (by linarith) (by positivity)
      nlinarith
    have hdiff_lim := hc_lim.sub hlim_lo
    filter_upwards [hev_Ahi_le_m, hdiff_lim.eventually (lt_mem_nhds (sub_pos.mpr hlt_c))] with n hAhi hgt
    have hAlo_le_hi : A_lo n ≤ A_hi n := by
      simp only [A_lo, A_hi]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith))
          (mul_nonneg Real.pi_pos.le (hR_pos n).le))
        (by positivity)
    have hAlo_nn : 0 ≤ A_lo n := by
      simp only [A_lo]
      exact mul_nonneg (by positivity)
        (div_nonneg hs_lo_pos.le (mul_nonneg Real.pi_pos.le (hR_pos n).le))
    have hcard_le := (ballLat_bounds d (m n) hAlo_nn (hAlo_le_hi.trans hAhi)).1
    have hscale := hvol_scale s_lo hs_lo_pos.le n
    rw [Real.sq_sqrt (mul_pos h1mδ_pos hmc_pos).le] at hscale
    rw [hscale] at hcard_le
    have hNR_pos : 0 < (torusSites d (L n) : ℝ) * polaronR d (U n) ^ (-d.toReal) :=
      mul_pos (hN_pos n) (Real.rpow_pos_of_pos (hR_pos n) _)
    have hcast : ((ballLat d (m n) (A_lo n)).card : ℝ) ≤ (h n : ℝ) := by
      rw [hdensity_eq n]
      nlinarith
    exact_mod_cast hcast
  have hev_h_le_Bhi : ∀ᶠ n in atTop, h n ≤ (ballLat d (m n) (A_hi n)).card := by
    have herr_lim : Tendsto
        (fun n => 5 * (s_hi / Real.pi) ^ (d.toNat - 1) *
          (((m n : ℝ) + 1) / (L n : ℝ)) ^ (d.toNat - 1) * (polaronR d (U n) / (L n : ℝ)))
        atTop (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := 5 * (s_hi / Real.pi) ^ (d.toNat - 1))).mul
        (hm_ratio.pow (d.toNat - 1))).mul hRL_zero
      simpa only [mul_zero] using h1
    have hlim_hi : Tendsto
        (fun n => fermiDensity d ((1 + δ) * fermiEnergy d c) *
            (((m n : ℝ) + 1) ^ d.toNat / (torusSites d (L n) : ℝ)) -
          5 * (s_hi / Real.pi) ^ (d.toNat - 1) *
            (((m n : ℝ) + 1) / (L n : ℝ)) ^ (d.toNat - 1) * (polaronR d (U n) / (L n : ℝ)))
        atTop (𝓝 (fermiDensity d ((1 + δ) * fermiEnergy d c) * ferroFrac d c)) := by
      simpa only [sub_zero] using
        ((tendsto_const_nhds (x := fermiDensity d ((1 + δ) * fermiEnergy d c))).mul hm_pow_ratio).sub herr_lim
    have hgt_c : c < fermiDensity d ((1 + δ) * fermiEnergy d c) * ferroFrac d c := by
      have hfactor : fermiDensity d ((1 + δ) * fermiEnergy d c) =
          (1 + δ) ^ (d.toReal / 2) * fermiDensity d (fermiEnergy d c) := by
        unfold fermiDensity
        rw [Real.mul_rpow h1pδ_pos.le hmc_pos.le]
        ring
      rw [hfactor, mul_assoc, fermiDensity_mul_ferroFrac d hc]
      have hpow_gt : 1 < (1 + δ) ^ (d.toReal / 2) :=
        Real.one_lt_rpow (by linarith) (by positivity)
      nlinarith
    have hdiff_lim := hlim_hi.sub hc_lim
    filter_upwards [hev_Ahi_le_m, hdiff_lim.eventually (lt_mem_nhds (sub_pos.mpr hgt_c))] with n hAhi hgt
    have hAhi_nn : 0 ≤ A_hi n := by
      simp only [A_hi]
      exact mul_nonneg (by positivity)
        (div_nonneg hs_hi_pos.le (mul_nonneg Real.pi_pos.le (hR_pos n).le))
    have hcard_ge := (ballLat_bounds d (m n) hAhi_nn hAhi).2.1
    have hscale := hvol_scale s_hi hs_hi_pos.le n
    rw [Real.sq_sqrt (mul_pos h1pδ_pos hmc_pos).le] at hscale
    rw [hscale] at hcard_ge
    have herr_eq : 5 * (A_hi n) ^ (d.toNat - 1) =
        (5 * (s_hi / Real.pi) ^ (d.toNat - 1) * (((m n : ℝ) + 1) / (L n : ℝ)) ^ (d.toNat - 1) *
          (polaronR d (U n) / (L n : ℝ))) *
          ((torusSites d (L n) : ℝ) * polaronR d (U n) ^ (-d.toReal)) := by
      have hR0 : 0 < polaronR d (U n) := hR_pos n
      have hL0 : (0 : ℝ) < (L n : ℝ) := hL_pos n
      have hRpow : polaronR d (U n) ^ (-d.toReal) = (polaronR d (U n) ^ d.toNat)⁻¹ := by
        rw [Real.rpow_neg hR0.le, hdreal, Real.rpow_natCast]
      have hdk : d.toNat = (d.toNat - 1) + 1 := by omega
      have hLk : (L n : ℝ) ^ d.toNat = (L n : ℝ) ^ (d.toNat - 1) * (L n : ℝ) := by
        conv_lhs => rw [hdk, pow_succ]
      have hRk : polaronR d (U n) ^ d.toNat = polaronR d (U n) ^ (d.toNat - 1) * polaronR d (U n) := by
        conv_lhs => rw [hdk, pow_succ]
      rw [hRpow]
      unfold torusSites; push_cast
      simp only [A_hi]
      rw [mul_pow, div_pow, mul_pow, div_pow, div_pow, hLk, hRk]
      have hpine : Real.pi ^ (d.toNat - 1) ≠ 0 := by positivity
      have hRne : polaronR d (U n) ^ (d.toNat - 1) ≠ 0 := (pow_pos hR0 _).ne'
      have hLne : (L n : ℝ) ^ (d.toNat - 1) ≠ 0 := (pow_pos hL0 _).ne'
      field_simp [hR0.ne', hL0.ne', hpine, hRne, hLne] <;> ring
    rw [herr_eq] at hcard_ge
    have hNR_pos : 0 < (torusSites d (L n) : ℝ) * polaronR d (U n) ^ (-d.toReal) :=
      mul_pos (hN_pos n) (Real.rpow_pos_of_pos (hR_pos n) _)
    have hcast : (h n : ℝ) ≤ ((ballLat d (m n) (A_hi n)).card : ℝ) := by
      rw [hdensity_eq n]
      nlinarith
    exact_mod_cast hcast
  exact ⟨hev_m2, hev_Ahi_le_m, hev_Blo_le_h, hev_h_le_Bhi⟩

private lemma doping_upper_choose_modes (d : Dim) (c δ : ℝ)
    (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (m h : ℕ) (U : ℝ) (hU : 0 < U)
    (hAhi : ((m : ℝ) + 1) * (Real.sqrt ((1 + δ) * fermiEnergy d c) / (Real.pi * polaronR d U)) ≤ (m : ℝ))
    (hBlo : (ballLat d m (((m : ℝ) + 1) * (Real.sqrt ((1 - δ) * fermiEnergy d c) / (Real.pi * polaronR d U)))).card ≤ h)
    (hBhi : h ≤ (ballLat d m (((m : ℝ) + 1) * (Real.sqrt ((1 + δ) * fermiEnergy d c) / (Real.pi * polaronR d U)))).card) :
    let μ := fermiEnergy d c * polaronR d U ^ (-2 : ℤ)
    let A_lo := ((m : ℝ) + 1) * (Real.sqrt ((1 - δ) * fermiEnergy d c) / (Real.pi * polaronR d U))
    ∃ S : Finset (Fin d.toNat → ℕ),
      S.card = h ∧ (∀ k ∈ S, ∀ j : Fin d.toNat, 1 ≤ k j ∧ k j ≤ m) ∧
      ∑ k ∈ S, ∑ j : Fin d.toNat, 2 * (1 - Real.cos (Real.pi * (k j : ℝ) / ((m : ℝ) + 1))) ≤
        (1 + δ) * μ * (h : ℝ) -
        fermiL1 d * ((1 - δ) * μ) ^ (1 + d.toReal / 2) * ((m : ℝ) + 1) ^ d.toNat +
        5 * (Real.pi / ((m : ℝ) + 1)) ^ 2 * A_lo ^ (d.toNat + 1) := by
  intro μ A_lo
  have hdreal : d.toReal = (d.toNat : ℝ) := dim_toReal_eq d
  let m_c := fermiEnergy d c
  have hmc_pos : 0 < m_c := fermiEnergy_pos d hc
  have h1mδ_pos : 0 < 1 - δ := by linarith only [hδ1]
  have h1pδ_pos : 0 < 1 + δ := by linarith only [hδ0]
  let s_lo := Real.sqrt ((1 - δ) * m_c)
  let s_hi := Real.sqrt ((1 + δ) * m_c)
  have hs_lo_pos : 0 < s_lo := Real.sqrt_pos.mpr (mul_pos h1mδ_pos hmc_pos)
  have hs_hi_pos : 0 < s_hi := Real.sqrt_pos.mpr (mul_pos h1pδ_pos hmc_pos)
  let A_hi := ((m : ℝ) + 1) * (s_hi / (Real.pi * polaronR d U))
  have hJ_pos : 0 < exchangeJ U := div_pos (by norm_num) hU
  have hR_pos : 0 < polaronR d U := Real.rpow_pos_of_pos hJ_pos _
  let B_lo := ballLat d m A_lo
  let B_hi := ballLat d m A_hi
  have hAlo_nn : 0 ≤ A_lo :=
    mul_nonneg (by positivity) (div_nonneg hs_lo_pos.le (mul_nonneg Real.pi_pos.le hR_pos.le))
  have hAlo_le_hi : A_lo ≤ A_hi :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith only [hδ0]) hmc_pos.le))
        (mul_nonneg Real.pi_pos.le hR_pos.le))
      (by positivity)
  have hsub : B_lo ⊆ B_hi := fun k hk => by
    simp only [B_lo, B_hi, ballLat, ballLatN, Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.trans (pow_le_pow_left₀ hAlo_nn hAlo_le_hi 2)⟩
  have hBlo' : B_lo.card ≤ h := hBlo
  have hBhi' : h ≤ B_hi.card := hBhi
  have hcard_union : (B_hi \ B_lo).card + B_lo.card = B_hi.card := by
    have hd_sdiff : Disjoint (B_hi \ B_lo) B_lo :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2
    rw [← Finset.card_union_of_disjoint hd_sdiff, Finset.sdiff_union_of_subset hsub]
  have hdiff_card : h - B_lo.card ≤ (B_hi \ B_lo).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff_card
  let S := B_lo ∪ T
  have hdisj : Disjoint B_lo T :=
    Finset.disjoint_left.mpr fun k hkB hkT => (Finset.mem_sdiff.mp (hTsub hkT)).2 hkB
  have hScard : S.card = h := by
    rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
  have hS_in : ∀ k ∈ S, ∀ j : Fin d.toNat, 1 ≤ k j ∧ k j ≤ m := by
    intro k hk j
    have hkBhi : k ∈ B_hi := by
      rcases Finset.mem_union.mp hk with h1 | h2
      · exact hsub h1
      · exact (Finset.mem_sdiff.mp (hTsub h2)).1
    simp only [B_hi, ballLat, ballLatN, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hkBhi
    exact hkBhi.1 j
  have hcos_le : ∑ k ∈ S, ∑ j : Fin d.toNat,
        2 * (1 - Real.cos (Real.pi * (k j : ℝ) / ((m : ℝ) + 1))) ≤
      (Real.pi / ((m : ℝ) + 1)) ^ 2 * ∑ k ∈ S, ∑ j : Fin d.toNat, ((k j : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc 2 * (1 - Real.cos (Real.pi * (k j : ℝ) / ((m : ℝ) + 1)))
        ≤ (Real.pi * (k j : ℝ) / ((m : ℝ) + 1)) ^ 2 := two_mul_one_sub_cos_le _
      _ = (Real.pi / ((m : ℝ) + 1)) ^ 2 * ((k j : ℝ)) ^ 2 := by ring
  have hS_sq : ∑ k ∈ S, ∑ j : Fin d.toNat, ((k j : ℝ)) ^ 2 ≤
      A_hi ^ 2 * (h : ℝ) - ∑ k ∈ B_lo, (A_lo ^ 2 - ∑ j : Fin d.toNat, ((k j : ℝ)) ^ 2) := by
    rw [Finset.sum_union hdisj]
    have hT_le : ∑ k ∈ T, ∑ j : Fin d.toNat, ((k j : ℝ)) ^ 2 ≤ (T.card : ℝ) * A_hi ^ 2 := by
      calc ∑ k ∈ T, ∑ j : Fin d.toNat, ((k j : ℝ)) ^ 2
          ≤ ∑ _k ∈ T, A_hi ^ 2 := Finset.sum_le_sum fun k hk => by
            have hk' := (Finset.mem_sdiff.mp (hTsub hk)).1
            simp only [B_hi, ballLat, ballLatN, Finset.mem_filter] at hk'
            exact hk'.2
        _ = (T.card : ℝ) * A_hi ^ 2 := by simp
    have hBlo_eq : ∑ k ∈ B_lo, ∑ j : Fin d.toNat, ((k j : ℝ)) ^ 2 =
        (B_lo.card : ℝ) * A_lo ^ 2 -
          ∑ k ∈ B_lo, (A_lo ^ 2 - ∑ j : Fin d.toNat, ((k j : ℝ)) ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have hcard_cast : (B_lo.card : ℝ) + (T.card : ℝ) = (h : ℝ) := by
      exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans hScard
    have hsq_le : A_lo ^ 2 ≤ A_hi ^ 2 := pow_le_pow_left₀ hAlo_nn hAlo_le_hi 2
    have hle_b : (B_lo.card : ℝ) * A_lo ^ 2 ≤ (B_lo.card : ℝ) * A_hi ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _)
    have hcomb : (B_lo.card : ℝ) * A_hi ^ 2 + (T.card : ℝ) * A_hi ^ 2 = A_hi ^ 2 * (h : ℝ) := by
      rw [← add_mul, hcard_cast, mul_comm]
    linarith only [hT_le, hBlo_eq, hle_b, hcomb]
  have hBlo_en := (ballLat_bounds d m hAlo_nn (hAlo_le_hi.trans hAhi)).2.2
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpi_m_sq_nn : 0 ≤ (Real.pi / ((m : ℝ) + 1)) ^ 2 := sq_nonneg _
  have hkin_bound :
      (Real.pi / ((m : ℝ) + 1)) ^ 2 * ∑ k ∈ S, ∑ j : Fin d.toNat, ((k j : ℝ)) ^ 2 ≤
        (1 + δ) * μ * (h : ℝ) -
        fermiL1 d * ((1 - δ) * μ) ^ (1 + d.toReal / 2) * ((m : ℝ) + 1) ^ d.toNat +
        5 * (Real.pi / ((m : ℝ) + 1)) ^ 2 * A_lo ^ (d.toNat + 1) := by
    have hstep1 : (Real.pi / ((m : ℝ) + 1)) ^ 2 * ∑ k ∈ S, ∑ j : Fin d.toNat, ((k j : ℝ)) ^ 2 ≤
        (Real.pi / ((m : ℝ) + 1)) ^ 2 * A_hi ^ 2 * (h : ℝ) -
        (Real.pi / ((m : ℝ) + 1)) ^ 2 *
          ((1 + d.toReal / 2)⁻¹ * (unitBallVol d / 2 ^ d.toNat) * A_lo ^ (d.toNat + 2) -
            5 * A_lo ^ (d.toNat + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hS_sq hpi_m_sq_nn
      have h2 := mul_le_mul_of_nonneg_left hBlo_en hpi_m_sq_nn
      rw [mul_sub, ← mul_assoc] at h1
      linarith only [h1, h2]
    have hAhi_sq : (Real.pi / ((m : ℝ) + 1)) ^ 2 * A_hi ^ 2 = (1 + δ) * μ := by
      have hs2 : s_hi ^ 2 = (1 + δ) * m_c := Real.sq_sqrt (mul_pos h1pδ_pos hmc_pos).le
      simp only [A_hi, μ]
      rw [div_pow, mul_pow, div_pow, mul_pow, hs2,
          show (-2 : ℤ) = -((2 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast]
      field_simp [hm1_pos.ne', Real.pi_pos.ne', hR_pos.ne'] <;> ring
    have hAlo_pow :
        (Real.pi / ((m : ℝ) + 1)) ^ 2 *
          ((1 + d.toReal / 2)⁻¹ * (unitBallVol d / 2 ^ d.toNat) * A_lo ^ (d.toNat + 2)) =
        fermiL1 d * ((1 - δ) * μ) ^ (1 + d.toReal / 2) * ((m : ℝ) + 1) ^ d.toNat := by
      have hμ_eq : (1 - δ) * μ = s_lo ^ 2 * (polaronR d U ^ 2)⁻¹ := by
        have hs2 : s_lo ^ 2 = (1 - δ) * m_c := Real.sq_sqrt (mul_pos h1mδ_pos hmc_pos).le
        simp only [μ]
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by decide, zpow_neg, zpow_natCast, hs2]
        ring
      have hpow_eq : ((1 - δ) * μ) ^ (1 + d.toReal / 2) =
          s_lo ^ (d.toNat + 2) / polaronR d U ^ (d.toNat + 2) := by
        rw [hμ_eq, Real.mul_rpow (sq_nonneg s_lo) (inv_nonneg.mpr (sq_nonneg _))]
        have h1 : (s_lo ^ 2) ^ (1 + d.toReal / 2) = s_lo ^ (d.toNat + 2) := by
          rw [← Real.rpow_natCast s_lo 2, ← Real.rpow_mul hs_lo_pos.le]
          have : ((2 : ℕ) : ℝ) * (1 + d.toReal / 2) = ((d.toNat + 2 : ℕ) : ℝ) := by
            push_cast; rw [← hdreal]; ring
          rw [this, Real.rpow_natCast]
        have h2 : ((polaronR d U ^ 2)⁻¹) ^ (1 + d.toReal / 2) =
            (polaronR d U ^ (d.toNat + 2))⁻¹ := by
          rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (polaronR d U) 2,
              ← Real.rpow_mul hR_pos.le]
          have : ((2 : ℕ) : ℝ) * (1 + d.toReal / 2) = ((d.toNat + 2 : ℕ) : ℝ) := by
            push_cast; rw [← hdreal]; ring
          rw [this, Real.rpow_natCast]
        rw [h1, h2, div_eq_mul_inv]
      rw [hpow_eq]
      unfold fermiL1
      simp only [A_lo]
      have h2pi : (2 * Real.pi) ^ d.toNat = 2 ^ d.toNat * Real.pi ^ d.toNat := mul_pow 2 Real.pi d.toNat
      rw [h2pi, div_pow, mul_pow, div_pow, mul_pow, pow_add ((m : ℝ) + 1) d.toNat 2,
          pow_add Real.pi d.toNat 2]
      have h2ne : (2 : ℝ) ^ d.toNat ≠ 0 := by positivity
      have hpine : Real.pi ^ d.toNat ≠ 0 := by positivity
      have hRne : polaronR d U ^ (d.toNat + 2) ≠ 0 := (pow_pos hR_pos _).ne'
      have hd2ne : 1 + d.toReal / 2 ≠ 0 := by cases d <;> norm_num [Dim.toReal]
      field_simp [hm1_pos.ne', Real.pi_pos.ne', h2ne, hpine, hRne, hd2ne] <;> ring
    rw [mul_sub] at hstep1
    have h5 : (Real.pi / ((m : ℝ) + 1)) ^ 2 * (5 * A_lo ^ (d.toNat + 1)) =
        5 * (Real.pi / ((m : ℝ) + 1)) ^ 2 * A_lo ^ (d.toNat + 1) := by ring
    rw [hAhi_sq, hAlo_pow, h5] at hstep1
    linarith only [hstep1]
  exact ⟨S, hScard, hS_in, hcos_le.trans hkin_bound⟩

private lemma doping_upper_pointwise (d : Dim) (c δ ε C_t : ℝ)
    (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hCt_pos : 0 < C_t)
    (L m h : ℕ) [NeZero L] (hL : IsEvenTorusSize L) (U : ℝ) (hU : 0 < U)
    (hh : h ≤ torusSites d L)
    (hm2 : 2 ≤ m) (hmL : m + 2 ≤ L) (hm_ub : (m : ℝ) ≤ (ferroFrac d c) ^ (1 / d.toReal) * (L : ℝ))
    (hCt : ∀ S : Finset (Fin d.toNat → ℕ), (∀ k ∈ S, ∀ j, 1 ≤ k j ∧ k j ≤ m) →
      HubbardCoexistence.Phys.eTJ (torusGraph d.toNat L) (exchangeJ U) S.card ≤
        HubbardCoexistence.Phys.eTJ (torusGraph d.toNat L) (exchangeJ U) 0 +
          exchangeJ U * (exchangeDensity d.toNat * (m : ℝ) ^ d.toNat + C_t * (m : ℝ) ^ d.toNat / (m : ℝ)) -
          2 * (d.toNat : ℝ) * (S.card : ℝ) +
          ∑ k ∈ S, ∑ j : Fin d.toNat, 2 * (1 - Real.cos (Real.pi * (k j : ℝ) / ((m : ℝ) + 1))))
    (hAhi : ((m : ℝ) + 1) * (Real.sqrt ((1 + δ) * fermiEnergy d c) / (Real.pi * polaronR d U)) ≤ (m : ℝ))
    (hBlo : (ballLat d m (((m : ℝ) + 1) * (Real.sqrt ((1 - δ) * fermiEnergy d c) / (Real.pi * polaronR d U)))).card ≤ h)
    (hBhi : h ≤ (ballLat d m (((m : ℝ) + 1) * (Real.sqrt ((1 + δ) * fermiEnergy d c) / (Real.pi * polaronR d U)))).card)
    (herr_lt :
      C_t / (m : ℝ) +
      δ * fermiEnergy d c * (holeDensity d L h * polaronR d U ^ d.toReal) +
      fermiL1 d * fermiEnergy d c ^ (1 + d.toReal / 2) *
        (ferroFrac d c - (1 - δ) ^ (1 + d.toReal / 2) * (((m : ℝ) + 1) ^ d.toNat / (torusSites d L : ℝ))) +
      5 * Real.sqrt ((1 - δ) * fermiEnergy d c) ^ (d.toNat + 1) / Real.pi ^ (d.toNat - 1) *
        (((m : ℝ) + 1) / (L : ℝ)) ^ (d.toNat - 1) * (polaronR d U / (L : ℝ)) < ε) :
    let μ := fermiEnergy d c * polaronR d U ^ (-2 : ℤ)
    let N := (torusSites d L : ℝ)
    let J := exchangeJ U
    torusF d L U h - torusF d L U 0 + 2 * d.toReal * (h : ℝ) ≤
      μ * (h : ℝ) + (exchangeDensity d.toNat * J - fermiL1 d * μ ^ (1 + d.toReal / 2)) *
        (ferroFrac d c * N) + ε * (N * J) := by
  intro μ N J
  have hd1 : 1 ≤ d.toNat := by cases d <;> decide
  have hdreal : d.toReal = (d.toNat : ℝ) := dim_toReal_eq d
  have hdpos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  let p := ferroFrac d c
  let m_c := fermiEnergy d c
  let α := p ^ (1 / d.toReal)
  have hp_pos : 0 < p := ferroFrac_pos d hc
  have hp_le1 : p ≤ 1 := ferroFrac_le_one d c
  have hmc_pos : 0 < m_c := fermiEnergy_pos d hc
  have ha_pos : 0 < exchangeDensity d.toNat := exchangeDensity_pos_aux d
  have hα_pow : α ^ d.toNat = p := by
    rw [← Real.rpow_natCast, ← hdreal, ← Real.rpow_mul hp_pos.le, one_div_mul_cancel hdpos.ne',
      Real.rpow_one]
  have h1mδ_pos : 0 < 1 - δ := by linarith only [hδ1]
  let s_lo := Real.sqrt ((1 - δ) * m_c)
  let A_lo := ((m : ℝ) + 1) * (s_lo / (Real.pi * polaronR d U))
  let err :=
    C_t / (m : ℝ) +
    δ * m_c * (holeDensity d L h * polaronR d U ^ d.toReal) +
    fermiL1 d * m_c ^ (1 + d.toReal / 2) *
      (p - (1 - δ) ^ (1 + d.toReal / 2) * (((m : ℝ) + 1) ^ d.toNat / N)) +
    5 * s_lo ^ (d.toNat + 1) / Real.pi ^ (d.toNat - 1) *
      (((m : ℝ) + 1) / (L : ℝ)) ^ (d.toNat - 1) * (polaronR d U / (L : ℝ))
  have hJ_pos : 0 < J := div_pos (by norm_num) hU
  have hR_pos : 0 < polaronR d U := Real.rpow_pos_of_pos hJ_pos _
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hN_pos : 0 < N := by unfold N torusSites; push_cast; exact pow_pos hL_pos _
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hRpow_J : polaronR d U ^ (-(d.toReal + 2)) = J := by
    change polaronR d U ^ (-(d.toReal + 2)) = exchangeJ U
    unfold polaronR
    rw [← Real.rpow_mul hJ_pos.le]
    have hd2 : d.toReal + 2 ≠ 0 := by cases d <;> norm_num [Dim.toReal]
    have hexp : -(1 : ℝ) / (d.toReal + 2) * -(d.toReal + 2) = 1 := by
      rw [neg_div, neg_mul_neg, one_div_mul_cancel hd2]
    rw [hexp, Real.rpow_one]
  obtain ⟨S, hScard, hS_in, hkin_bound⟩ :=
    doping_upper_choose_modes d c δ hc hδ0 hδ1 m h U hU hAhi hBlo hBhi
  have hetj := hCt S hS_in
  rw [hScard, ← torusF_eq_eTJ d L hL.2 U h hh,
      ← torusF_eq_eTJ d L hL.2 U 0 (Nat.zero_le _), ← hdreal, mul_add] at hetj
  have hμ_rpow : μ ^ (1 + d.toReal / 2) = m_c ^ (1 + d.toReal / 2) * J := by
    simp only [μ, m_c]
    rw [Real.mul_rpow hmc_pos.le (zpow_nonneg hR_pos.le _), ← Real.rpow_intCast, ← Real.rpow_mul hR_pos.le]
    have hexp : ((-2 : ℤ) : ℝ) * (1 + d.toReal / 2) = -(d.toReal + 2) := by push_cast; ring
    rw [hexp, hRpow_J]
  have hμ_lo_rpow : ((1 - δ) * μ) ^ (1 + d.toReal / 2) =
      (1 - δ) ^ (1 + d.toReal / 2) * m_c ^ (1 + d.toReal / 2) * J := by
    have hμ_nn : 0 ≤ μ := mul_nonneg hmc_pos.le (zpow_nonneg hR_pos.le _)
    rw [Real.mul_rpow h1mδ_pos.le hμ_nn, hμ_rpow]; ring
  have hμ_h : δ * μ * (h : ℝ) =
      δ * m_c * (holeDensity d L h * polaronR d U ^ d.toReal) * (N * J) := by
    have hN0 := hN_pos.ne'
    have hRprod : polaronR d U ^ (-2 : ℤ) = polaronR d U ^ d.toReal * J := by
      rw [← hRpow_J, ← Real.rpow_intCast, ← Real.rpow_add hR_pos]
      congr 1; push_cast; ring
    have hμ_def : μ = m_c * polaronR d U ^ (-2 : ℤ) := rfl
    rw [hμ_def, hRprod]
    unfold holeDensity
    change δ * (m_c * (polaronR d U ^ d.toReal * J)) * (h : ℝ) =
      δ * m_c * ((h : ℝ) / N * polaronR d U ^ d.toReal) * (N * J)
    field_simp [hN0] <;> ring
  have hm_pow_le : (m : ℝ) ^ d.toNat ≤ p * N := by
    have h1 : (m : ℝ) ^ d.toNat ≤ (α * (L : ℝ)) ^ d.toNat :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hm_ub _
    rw [mul_pow, hα_pow] at h1
    simpa only [N, torusSites, Nat.cast_pow] using h1
  have hm_div_le : (m : ℝ) ^ d.toNat / (m : ℝ) ≤ N / (m : ℝ) := by
    have h1 : (m : ℝ) ^ d.toNat ≤ N :=
      hm_pow_le.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp_le1 hN_pos.le)
    exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
  have hAlo_err :
      5 * (Real.pi / ((m : ℝ) + 1)) ^ 2 * A_lo ^ (d.toNat + 1) =
        (5 * s_lo ^ (d.toNat + 1) / Real.pi ^ (d.toNat - 1) *
          (((m : ℝ) + 1) / (L : ℝ)) ^ (d.toNat - 1) * (polaronR d U / (L : ℝ))) * (N * J) := by
    have hJeq : J = (polaronR d U ^ (d.toNat + 2))⁻¹ := by
      rw [← hRpow_J, Real.rpow_neg hR_pos.le]
      have : d.toReal + 2 = ((d.toNat + 2 : ℕ) : ℝ) := by push_cast; rw [hdreal]
      rw [this, Real.rpow_natCast]
    have hd_eq1 : d.toNat + 1 = (d.toNat - 1) + 2 := by omega
    have hd_eq2 : d.toNat = (d.toNat - 1) + 1 := by omega
    have hd_eq3 : d.toNat + 2 = (d.toNat + 1) + 1 := by omega
    rw [hJeq]
    simp only [A_lo, N, torusSites]
    push_cast
    rw [div_pow, mul_pow, div_pow, mul_pow, div_pow]
    rw [show ((m : ℝ) + 1) ^ (d.toNat + 1) = ((m : ℝ) + 1) ^ (d.toNat - 1) * ((m : ℝ) + 1) ^ 2 by
          rw [hd_eq1, pow_add]]
    rw [show Real.pi ^ (d.toNat + 1) = Real.pi ^ (d.toNat - 1) * Real.pi ^ 2 by
          rw [hd_eq1, pow_add]]
    rw [show (L : ℝ) ^ d.toNat = (L : ℝ) ^ (d.toNat - 1) * (L : ℝ) by
          rw [congrArg ((L : ℝ) ^ ·) hd_eq2, pow_succ]]
    rw [show polaronR d U ^ (d.toNat + 2) = polaronR d U ^ (d.toNat + 1) * polaronR d U by
          rw [hd_eq3, pow_succ], mul_inv]
    have hpine : Real.pi ^ (d.toNat - 1) ≠ 0 := by positivity
    have hRne : polaronR d U ^ (d.toNat + 1) ≠ 0 := (pow_pos hR_pos _).ne'
    have hLne : (L : ℝ) ^ (d.toNat - 1) ≠ 0 := (pow_pos hL_pos _).ne'
    field_simp [hm1_pos.ne', Real.pi_pos.ne', hR_pos.ne', hL_pos.ne', hpine, hRne, hLne] <;> ring
  have hNJ_pos : 0 < N * J := mul_pos hN_pos hJ_pos
  have hterm_Ct : J * (C_t * (m : ℝ) ^ d.toNat / (m : ℝ)) ≤ (C_t / (m : ℝ)) * (N * J) := by
    have h1 : C_t * (m : ℝ) ^ d.toNat / (m : ℝ) = C_t * ((m : ℝ) ^ d.toNat / (m : ℝ)) := by ring
    have h2 : (C_t / (m : ℝ)) * (N * J) = J * (C_t * (N / (m : ℝ))) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_div_le hCt_pos.le) hJ_pos.le
  have hterm_a : J * (exchangeDensity d.toNat * (m : ℝ) ^ d.toNat) ≤
      exchangeDensity d.toNat * J * (p * N) := by
    have h1 := mul_le_mul_of_nonneg_left hm_pow_le (mul_nonneg ha_pos.le hJ_pos.le)
    rw [show J * (exchangeDensity d.toNat * (m : ℝ) ^ d.toNat) =
        exchangeDensity d.toNat * J * (m : ℝ) ^ d.toNat by ring]
    exact h1
  have hterm_L1 :
      fermiL1 d * μ ^ (1 + d.toReal / 2) * (p * N) -
        fermiL1 d * ((1 - δ) * μ) ^ (1 + d.toReal / 2) * ((m : ℝ) + 1) ^ d.toNat =
      fermiL1 d * m_c ^ (1 + d.toReal / 2) *
        (p - (1 - δ) ^ (1 + d.toReal / 2) * (((m : ℝ) + 1) ^ d.toNat / N)) * (N * J) := by
    rw [hμ_rpow, hμ_lo_rpow]
    have hN0 : N ≠ 0 := hN_pos.ne'
    field_simp [hN0] <;> ring
  have hfinal_err : err * (N * J) ≤ ε * (N * J) :=
    mul_le_mul_of_nonneg_right herr_lt.le hNJ_pos.le
  have htotal :
      torusF d L U h - torusF d L U 0 + 2 * d.toReal * (h : ℝ) -
        (μ * (h : ℝ) + (exchangeDensity d.toNat * J - fermiL1 d * μ ^ (1 + d.toReal / 2)) * (p * N)) ≤
      err * (N * J) := by
    have h1 :
        torusF d L U h - torusF d L U 0 + 2 * d.toReal * (h : ℝ) ≤
          J * (exchangeDensity d.toNat * (m : ℝ) ^ d.toNat) +
          J * (C_t * (m : ℝ) ^ d.toNat / (m : ℝ)) +
          (1 + δ) * μ * (h : ℝ) -
          fermiL1 d * ((1 - δ) * μ) ^ (1 + d.toReal / 2) * ((m : ℝ) + 1) ^ d.toNat +
          5 * (Real.pi / ((m : ℝ) + 1)) ^ 2 * A_lo ^ (d.toNat + 1) := by
      have hetj' : torusF d L U h ≤
          torusF d L U 0 +
          (J * (exchangeDensity d.toNat * (m : ℝ) ^ d.toNat) +
            J * (C_t * (m : ℝ) ^ d.toNat / (m : ℝ))) -
          2 * d.toReal * (h : ℝ) +
          ∑ k ∈ S, ∑ j : Fin d.toNat, 2 * (1 - Real.cos (Real.pi * (k j : ℝ) / ((m : ℝ) + 1))) := hetj
      linarith only [hetj', hkin_bound]
    have h2 : err * (N * J) =
        (C_t / (m : ℝ)) * (N * J) +
        δ * μ * (h : ℝ) +
        (fermiL1 d * μ ^ (1 + d.toReal / 2) * (p * N) -
          fermiL1 d * ((1 - δ) * μ) ^ (1 + d.toReal / 2) * ((m : ℝ) + 1) ^ d.toNat) +
        5 * (Real.pi / ((m : ℝ) + 1)) ^ 2 * A_lo ^ (d.toNat + 1) := by
      rw [hμ_h, hterm_L1, hAlo_err]
      simp only [err]
      ring
    have hsub1 : (exchangeDensity d.toNat * J - fermiL1 d * μ ^ (1 + d.toReal / 2)) * (p * N) =
        exchangeDensity d.toNat * J * (p * N) - fermiL1 d * μ ^ (1 + d.toReal / 2) * (p * N) := by ring
    have hsub2 : (1 + δ) * μ * (h : ℝ) = μ * (h : ℝ) + δ * μ * (h : ℝ) := by ring
    linarith only [h1, h2, hterm_Ct, hterm_a, hsub1, hsub2]
  change torusF d L U h - torusF d L U 0 + 2 * d.toReal * (h : ℝ) ≤
    μ * (h : ℝ) + (exchangeDensity d.toNat * J - fermiL1 d * μ ^ (1 + d.toReal / 2)) * (p * N) +
    ε * (N * J)
  linarith only [htotal, hfinal_err]

/-- **Upper bound on `F_h - F_0 + 2 d h` for ALL `c ∈ (0, ∞)` (Section 3.2):**
For `c ≤ ρ_*`, `F_h - F_0 + 2 d h ≤ κ_d h R^{-2} + o(N J)` (phase-separated trial state of `[I, Sec 8]`).
For `c ≥ ρ_*`, `F_h - F_0 + 2 d h ≤ m_c R^{-2} h + (a - L_{1,d} m_c^{1+d/2}) J N + o(N J)` (fully polarized Fermi sea). -/
theorem doping_energy_upper_all_c (d : Dim) (c : ℝ) (hc : 0 < c)
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (hL : ∀ n, IsEvenTorusSize (L n))
    (U : ℕ → ℝ) (hU : ∀ n, 0 < U n) (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n ∧ h n ≤ torusSites d (L n))
    (hR : Tendsto (fun n => polaronR d (U n)) atTop atTop)
    (hLR : Tendsto (fun n => (L n : ℝ) / polaronR d (U n)) atTop atTop)
    (hc_lim : Tendsto (fun n => holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) atTop (𝓝 c)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      let μ := fermiEnergy d c * polaronR d (U n) ^ (-2 : ℤ)
      let N := (torusSites d (L n) : ℝ)
      let J := exchangeJ (U n)
      torusF d (L n) (U n) (h n) - torusF d (L n) (U n) 0 + 2 * d.toReal * (h n : ℝ) ≤
        μ * (h n : ℝ) + (exchangeDensity d.toNat * J - fermiL1 d * μ ^ (1 + d.toReal / 2)) *
          (ferroFrac d c * N) + ε * (N * J) := by
  intro ε hε
  have hd1 : 1 ≤ d.toNat := by cases d <;> decide
  have hdreal : d.toReal = (d.toNat : ℝ) := dim_toReal_eq d
  have hdpos : 0 < d.toReal := by cases d <;> norm_num [Dim.toReal]
  have hp_pos : 0 < ferroFrac d c := ferroFrac_pos d hc
  have hp_le1 : ferroFrac d c ≤ 1 := ferroFrac_le_one d c
  have hmc_pos : 0 < fermiEnergy d c := fermiEnergy_pos d hc
  have hL1_pos : 0 < fermiL1 d := fermiL1_pos d
  have ha_pos : 0 < exchangeDensity d.toNat := exchangeDensity_pos_aux d
  set p := ferroFrac d c
  set m_c := fermiEnergy d c
  set α := p ^ (1 / d.toReal)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hp_pos _
  have hα_le1 : α ≤ 1 := Real.rpow_le_one hp_pos.le hp_le1 (by positivity)
  have hα_pow : α ^ d.toNat = p := by
    rw [← Real.rpow_natCast, ← hdreal, ← Real.rpow_mul hp_pos.le, one_div_mul_cancel hdpos.ne',
      Real.rpow_one]
  -- Choose tolerance δ > 0 so the leading δ-error is strictly below ε.
  set K_const := m_c * c + fermiL1 d * m_c ^ (1 + d.toReal / 2) * p * 3 + 1
  have hKc_pos : 0 < K_const := by positivity
  set δ := min (1 / 4 : ℝ) (ε / (4 * K_const))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_eps : δ ≤ ε / (4 * K_const) := min_le_right _ _
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have h1pδ_pos : 0 < 1 + δ := by linarith
  -- Obtain the torus trial-state constant from `HubbardDoping.eTJ_torus_le`.
  obtain ⟨C_t, hCt_pos, hCt⟩ := HubbardDoping.eTJ_torus_le d.toNat hd1
  -- Define cube side length m n ≈ p^{1/d} L n.
  let m : ℕ → ℕ := fun n => trialM d c (L n)
  have hJ_pos : ∀ n, 0 < exchangeJ (U n) := fun n => div_pos (by norm_num) (hU n)
  have hR_pos : ∀ n, 0 < polaronR d (U n) := fun n => Real.rpow_pos_of_pos (hJ_pos n) _
  have hL_pos : ∀ n, (0 : ℝ) < (L n : ℝ) := fun n => Nat.cast_pos.mpr (NeZero.pos (L n))
  have hN_pos : ∀ n, 0 < (torusSites d (L n) : ℝ) := fun n => by
    unfold torusSites; push_cast; exact pow_pos (hL_pos n) _
  have hRpow_J : ∀ n, polaronR d (U n) ^ (-(d.toReal + 2)) = exchangeJ (U n) := fun n => by
    unfold polaronR
    rw [← Real.rpow_mul (hJ_pos n).le]
    have hd2 : d.toReal + 2 ≠ 0 := by cases d <;> norm_num [Dim.toReal]
    have hexp : -(1 : ℝ) / (d.toReal + 2) * -(d.toReal + 2) = 1 := by
      rw [neg_div, neg_mul_neg, one_div_mul_cancel hd2]
    rw [hexp, Real.rpow_one]
  -- Basic asymptotic limits along the scaling sequence.
  obtain ⟨_, hRL_zero, _, hm_bounds, hm_tendsto, hm_ratio, hm_pow_ratio⟩ :=
    doping_upper_m_limits d c hc L hL U hU hR hLR
  -- Define scaled radii A_lo and A_hi.
  let s_lo := Real.sqrt ((1 - δ) * m_c)
  let s_hi := Real.sqrt ((1 + δ) * m_c)
  have hs_lo_pos : 0 < s_lo := Real.sqrt_pos.mpr (mul_pos h1mδ_pos hmc_pos)
  have hs_hi_pos : 0 < s_hi := Real.sqrt_pos.mpr (mul_pos h1pδ_pos hmc_pos)
  let A_lo : ℕ → ℝ := fun n => ((m n : ℝ) + 1) * (s_lo / (Real.pi * polaronR d (U n)))
  let A_hi : ℕ → ℝ := fun n => ((m n : ℝ) + 1) * (s_hi / (Real.pi * polaronR d (U n)))
  -- Eventually 2 ≤ m n, A_hi n ≤ m n, |B_lo| ≤ h n ≤ |B_hi|, and the total relative error ≤ ε.
  obtain ⟨hev_m2, hev_Ahi_le_m, hev_Blo_le_h, hev_h_le_Bhi⟩ :=
    doping_upper_ball_ev d c δ hc hδ_pos hδ_le L hL U hU h hR hLR hc_lim
  -- Limit of the combined relative error term.
  let errTerm : ℕ → ℝ := fun n =>
    C_t / (m n : ℝ) +
    δ * m_c * (holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal) +
    fermiL1 d * m_c ^ (1 + d.toReal / 2) *
      (p - (1 - δ) ^ (1 + d.toReal / 2) * (((m n : ℝ) + 1) ^ d.toNat / (torusSites d (L n) : ℝ))) +
    5 * s_lo ^ (d.toNat + 1) / Real.pi ^ (d.toNat - 1) *
      (((m n : ℝ) + 1) / (L n : ℝ)) ^ (d.toNat - 1) * (polaronR d (U n) / (L n : ℝ))
  let L_lim : ℝ :=
    δ * m_c * c + fermiL1 d * m_c ^ (1 + d.toReal / 2) * (p - (1 - δ) ^ (1 + d.toReal / 2) * p)
  have herr_tendsto : Tendsto errTerm atTop (𝓝 L_lim) := by
    have ht1 : Tendsto (fun n => C_t / (m n : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
        (tendsto_const_nhds (x := C_t)).mul (tendsto_inv_atTop_zero.comp hm_tendsto)
    have ht2 : Tendsto (fun n => δ * m_c * (holeDensity d (L n) (h n) * polaronR d (U n) ^ d.toReal))
        atTop (𝓝 (δ * m_c * c)) :=
      (tendsto_const_nhds (x := δ * m_c)).mul hc_lim
    have ht3 : Tendsto
        (fun n => fermiL1 d * m_c ^ (1 + d.toReal / 2) *
          (p - (1 - δ) ^ (1 + d.toReal / 2) * (((m n : ℝ) + 1) ^ d.toNat / (torusSites d (L n) : ℝ))))
        atTop (𝓝 (fermiL1 d * m_c ^ (1 + d.toReal / 2) * (p - (1 - δ) ^ (1 + d.toReal / 2) * p))) :=
      (tendsto_const_nhds (x := fermiL1 d * m_c ^ (1 + d.toReal / 2))).mul
        ((tendsto_const_nhds (x := p)).sub
          ((tendsto_const_nhds (x := (1 - δ) ^ (1 + d.toReal / 2))).mul hm_pow_ratio))
    have ht4 : Tendsto
        (fun n => 5 * s_lo ^ (d.toNat + 1) / Real.pi ^ (d.toNat - 1) *
          (((m n : ℝ) + 1) / (L n : ℝ)) ^ (d.toNat - 1) * (polaronR d (U n) / (L n : ℝ)))
        atTop (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := 5 * s_lo ^ (d.toNat + 1) / Real.pi ^ (d.toNat - 1))).mul
        (hm_ratio.pow (d.toNat - 1))).mul hRL_zero
      simpa only [mul_zero] using h1
    have hsum := ((ht1.add ht2).add ht3).add ht4
    simpa only [errTerm, L_lim, zero_add, add_zero] using hsum
  have hLlim_lt : L_lim < ε := by
    have h1m := one_sub_rpow_le d hδ_pos.le (by linarith)
    have hcoef_nn : 0 ≤ fermiL1 d * m_c ^ (1 + d.toReal / 2) * p := by positivity
    have h2 : L_lim ≤ δ * (m_c * c + fermiL1 d * m_c ^ (1 + d.toReal / 2) * p * 3) := by
      have heq : L_lim = δ * m_c * c + fermiL1 d * m_c ^ (1 + d.toReal / 2) * p *
          (1 - (1 - δ) ^ (1 + d.toReal / 2)) := by simp only [L_lim]; ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left h1m hcoef_nn
      linarith
    have h3 : δ * (m_c * c + fermiL1 d * m_c ^ (1 + d.toReal / 2) * p * 3) ≤ δ * K_const :=
      mul_le_mul_of_nonneg_left (by simp only [K_const]; linarith) hδ_pos.le
    have h4 : δ * K_const ≤ ε / 4 := by
      have hmul := mul_le_mul_of_nonneg_right hδ_eps hKc_pos.le
      have heq : ε / (4 * K_const) * K_const = ε / 4 := by
        field_simp [hKc_pos.ne'] <;> ring
      linarith
    linarith
  -- Assemble the bound for all sufficiently large n.
  filter_upwards [hev_m2, hev_Ahi_le_m, hev_Blo_le_h, hev_h_le_Bhi,
      herr_tendsto.eventually (gt_mem_nhds hLlim_lt)] with n hm2 hAhi hBlo hBhi herr_lt
  have hmL : m n + 2 ≤ L n := by
    have h1 : m n ≤ L n - 2 := min_le_left _ _
    have hL4 : 4 ≤ L n := (hL n).1
    omega
  exact doping_upper_pointwise d c δ ε C_t hc hδ_pos hδ_le hCt_pos (L n) (m n) (h n)
    (hL n) (U n) (hU n) (hh n).2 hm2 hmL (hm_bounds n).2
    (fun S hS => hCt (L n) (m n) (exchangeJ (U n)) S hm2 hmL (hJ_pos n).le hS)
    hAhi hBlo hBhi herr_lt

/-! ### Hook D-4 (Window-box version): `cutoff_boundary_fraction_window` -/

private lemma torusCoord_cast {L : ℕ} [NeZero L] (a : ZMod L) :
    ((torusCoord a : ℤ) : ZMod L) = a := by
  unfold torusCoord
  split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_self, sub_zero]

private lemma torusCoord_intCast {L : ℕ} [NeZero L] {m : ℤ} (h1 : -(L : ℤ) < 2 * m)
    (h2 : 2 * m ≤ (L : ℤ)) :
    torusCoord (m : ZMod L) = m := by
  have hLpos : 0 < L := NeZero.pos L
  unfold torusCoord
  by_cases hm0 : 0 ≤ m
  · have hlt : m.toNat < L := by omega
    have hcast : (m : ZMod L) = (m.toNat : ZMod L) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
    have hval : (m : ZMod L).val = m.toNat := by
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hval, if_pos (by omega)]
    exact Int.toNat_of_nonneg hm0
  · push_neg at hm0
    have hlt : (L + m).toNat < L := by omega
    have hnn : 0 ≤ (L : ℤ) + m := by omega
    have hcast : (m : ZMod L) = ((L + m).toNat : ZMod L) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn, Int.cast_add, Int.cast_natCast,
          ZMod.natCast_self, zero_add]
    have hval : (m : ZMod L).val = (L + m).toNat := by
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hval, if_neg (by omega)]
    omega

private lemma window_circ :
    ∃ P Q : ℝ → ℝ,
      (∀ u, P u ^ 2 + Q u ^ 2 = 1) ∧
      (∀ u, 0 ≤ u → u ≤ 1 → 0 ≤ P u ∧ P u ≤ 1 ∧ 0 ≤ Q u ∧ Q u ≤ 1) ∧
      P 0 = 0 ∧ Q 0 = 1 ∧ P 1 = 1 ∧ Q 1 = 0 ∧
      (∀ u v, (P v - P u) ^ 2 + (Q v - Q u) ^ 2 ≤ 4 * (v - u) ^ 2) := by
  refine ⟨fun u => 2 * u / (1 + u ^ 2), fun u => (1 - u ^ 2) / (1 + u ^ 2),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    have h : (1 + u ^ 2) ≠ 0 := by positivity
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h)]
    ring1
  · intro u hu0 hu1
    have hden : 0 < 1 + u ^ 2 := by positivity
    refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by nlinarith),
      div_nonneg (by nlinarith) hden.le, (div_le_one hden).mpr (by nlinarith)⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro u v
    have h : (1 + u ^ 2) ≠ 0 := by positivity
    have h' : (1 + v ^ 2) ≠ 0 := by positivity
    have e : (2 * v / (1 + v ^ 2) - 2 * u / (1 + u ^ 2)) ^ 2
        + ((1 - v ^ 2) / (1 + v ^ 2) - (1 - u ^ 2) / (1 + u ^ 2)) ^ 2
        = 4 * (v - u) ^ 2 / ((1 + u ^ 2) * (1 + v ^ 2)) := by
      rw [div_sub_div _ _ h' h, div_sub_div _ _ h' h, div_pow, div_pow, ← add_div,
        div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero h' h)) (mul_ne_zero h h')]
      ring1
    rw [e]
    apply div_le_self (by positivity)
    nlinarith [sq_nonneg u, sq_nonneg v, mul_nonneg (sq_nonneg u) (sq_nonneg v)]

private lemma window_two_sum {n : ℕ} (k q : Fin n) (h : q ≠ k) (A B : ℝ) :
    ∑ i, (A * (if i = k then 1 else 0) + B * (if i = q then 1 else 0)) ^ 2 = A ^ 2 + B ^ 2 := by
  have e : ∀ i : Fin n, (A * (if i = k then 1 else 0) + B * (if i = q then 1 else 0)) ^ 2
      = (if i = k then A ^ 2 else 0) + (if i = q then B ^ 2 else 0) := by
    intro i
    by_cases h1 : i = k
    · simp [h1, Ne.symm h]
    · by_cases h2 : i = q
      · simp [h2, h]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib]
  simp

/-- Uniform 1D interval partition of `ZMod L` into `K` intervals of lengths `q` or `q + 1`. -/
private lemma uniform_state (K L : ℕ) [NeZero L] (hK : 2 ≤ K) (hKL : K ≤ L) :
    let q := L / K
    ∃ (a b : Fin K → ℕ) (k prev : ZMod L → Fin K) (r : ZMod L → ℕ),
      (∀ i, q ≤ b i ∧ b i ≤ q + 1) ∧
      (∀ x, prev x ≠ k x) ∧
      (∀ x, r x < b (k x) ∧ x = (a (k x) : ZMod L) + (r x : ZMod L)) ∧
      (∀ x, x = (a (prev x) : ZMod L) + ((b (prev x) + r x : ℕ) : ZMod L)) ∧
      (∀ i (v : ℕ), v < b i →
        k ((a i : ZMod L) + (v : ZMod L)) = i ∧ r ((a i : ZMod L) + (v : ZMod L)) = v) ∧
      (∀ i, prev ((a i : ZMod L) + (b i : ZMod L)) = i ∧
        r ((a i : ZMod L) + (b i : ZMod L)) = 0) ∧
      (∀ x, (k (x + 1) = k x ∧ prev (x + 1) = prev x ∧ r (x + 1) = r x + 1) ∨
        (r (x + 1) = 0 ∧ prev (x + 1) = k x ∧ q ≤ r x + 1)) := by
  intro q
  have hKpos : 0 < K := by omega
  have hqpos : 0 < q := Nat.div_pos hKL hKpos
  set rem := L % K with hrem
  have hremK : rem < K := Nat.mod_lt L hKpos
  have hLdiv : K * q + rem = L := Nat.div_add_mod L K
  let aNat : ℕ → ℕ := fun i => i * q + min i rem
  let bNat : ℕ → ℕ := fun i => if i < rem then q + 1 else q
  have ha_step : ∀ i, aNat (i + 1) = aNat i + bNat i := by
    intro i
    simp only [aNat, bNat]
    split_ifs with h
    · have hm1 : min (i + 1) rem = i + 1 := min_eq_left (by omega)
      have hm2 : min i rem = i := min_eq_left (by omega)
      rw [hm1, hm2]; ring
    · have hm1 : min (i + 1) rem = rem := min_eq_right (by omega)
      have hm2 : min i rem = rem := min_eq_right (by omega)
      rw [hm1, hm2]; ring
  have ha_zero : aNat 0 = 0 := by simp [aNat]
  have ha_K : aNat K = L := by
    simp only [aNat, min_eq_right hremK.le, hLdiv]
  have ha_mono : ∀ i j, i ≤ j → aNat i ≤ aNat j := by
    intro i j hij
    simp only [aNat]
    have h1 : i * q ≤ j * q := Nat.mul_le_mul_right q hij
    have h2 : min i rem ≤ min j rem := min_le_min hij le_rfl
    omega
  let idxOf : ℕ → ℕ := fun p =>
    if p < rem * (q + 1) then p / (q + 1) else rem + (p - rem * (q + 1)) / q
  have hidx_lt : ∀ p, p < L → idxOf p < K := by
    intro p hp
    dsimp only [idxOf]
    split_ifs with h
    · have : p / (q + 1) < rem := (Nat.div_lt_iff_lt_mul (by omega)).mpr h
      omega
    · have hp' : p - rem * (q + 1) < (K - rem) * q := by
        have : K * q + rem = rem * (q + 1) + (K - rem) * q := by
          have := Nat.sub_add_cancel hremK.le
          zify [hremK.le]; ring
        omega
      have : (p - rem * (q + 1)) / q < K - rem := (Nat.div_lt_iff_lt_mul hqpos).mpr hp'
      omega
  have hidx_mem : ∀ p, p < L → aNat (idxOf p) ≤ p ∧ p < aNat (idxOf p) + bNat (idxOf p) := by
    intro p hp
    dsimp only [idxOf]
    split_ifs with h
    · have hk : p / (q + 1) < rem := (Nat.div_lt_iff_lt_mul (by omega)).mpr h
      have ha_eq : aNat (p / (q + 1)) = (p / (q + 1)) * (q + 1) := by
        simp only [aNat, min_eq_left hk.le]; ring
      have hb_eq : bNat (p / (q + 1)) = q + 1 := if_pos hk
      rw [ha_eq, hb_eq]
      exact ⟨Nat.div_mul_le_self p (q + 1), by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < q + 1)).mp (Nat.lt_succ_self (p / (q + 1)))
        linarith [Nat.succ_mul (p / (q + 1)) (q + 1)]⟩
    · set p' := p - rem * (q + 1) with hp'_def
      have hp_ge : rem * (q + 1) ≤ p := not_lt.mp h
      set t := p' / q
      have ha_eq : aNat (rem + t) = rem * (q + 1) + t * q := by
        simp only [aNat, min_eq_right (Nat.le_add_right rem t)]; ring
      have hb_eq : bNat (rem + t) = q := by
        dsimp only [bNat]
        exact ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right rem t))
      rw [ha_eq, hb_eq]
      have h1 : t * q ≤ p - rem * (q + 1) := Nat.div_mul_le_self p' q
      have h2 : p - rem * (q + 1) < (t + 1) * q :=
        (Nat.div_lt_iff_lt_mul hqpos).mp (Nat.lt_succ_self t)
      rw [Nat.succ_mul] at h2
      omega
  have hidx_uniq : ∀ i p, i < K → aNat i ≤ p → p < aNat i + bNat i → idxOf p = i := by
    intro i p hi hlo hhi
    have hpL : p < L := by
      have : aNat (i + 1) ≤ aNat K := ha_mono (i + 1) K (by omega)
      rw [ha_step, ha_K] at this
      omega
    obtain ⟨h1, h2⟩ := hidx_mem p hpL
    rcases lt_trichotomy (idxOf p) i with hlt | heq | hgt
    · have : aNat (idxOf p + 1) ≤ aNat i := ha_mono _ _ (by omega)
      rw [ha_step] at this; omega
    · exact heq
    · have : aNat (i + 1) ≤ aNat (idxOf p) := ha_mono _ _ (by omega)
      rw [ha_step] at this; omega
  let a : Fin K → ℕ := fun i => aNat i.1
  let b : Fin K → ℕ := fun i => bNat i.1
  let k : ZMod L → Fin K := fun x => ⟨idxOf x.val, hidx_lt x.val (ZMod.val_lt x)⟩
  let prev : ZMod L → Fin K := fun x =>
    ⟨if idxOf x.val = 0 then K - 1 else idxOf x.val - 1, by
      have := hidx_lt x.val (ZMod.val_lt x)
      split_ifs <;> omega⟩
  let r : ZMod L → ℕ := fun x => x.val - aNat (idxOf x.val)
  refine ⟨a, b, k, prev, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp only [b, bNat]; split_ifs <;> omega
  · intro x h
    have hval := congrArg Fin.val h
    dsimp only [prev, k] at hval
    have := hidx_lt x.val (ZMod.val_lt x)
    split_ifs at hval <;> omega
  · intro x
    obtain ⟨h1, h2⟩ := hidx_mem x.val (ZMod.val_lt x)
    refine ⟨by dsimp only [r, b, k]; omega, ?_⟩
    dsimp only [a, k, r]
    rw [← Nat.cast_add, Nat.add_sub_cancel' h1, ZMod.natCast_zmod_val]
  · intro x
    obtain ⟨h1, _⟩ := hidx_mem x.val (ZMod.val_lt x)
    have hlt := hidx_lt x.val (ZMod.val_lt x)
    dsimp only [a, b, prev, r]
    by_cases h0 : idxOf x.val = 0
    · rw [if_pos h0, h0, ha_zero, Nat.sub_zero]
      have hlast : aNat (K - 1) + bNat (K - 1) = L := by
        rw [← ha_step, Nat.sub_add_cancel (by omega : 1 ≤ K), ha_K]
      rw [← Nat.cast_add, ← add_assoc, hlast, Nat.cast_add, ZMod.natCast_self, zero_add,
          ZMod.natCast_zmod_val]
    · rw [if_neg h0]
      have hstep' : aNat (idxOf x.val - 1) + bNat (idxOf x.val - 1) = aNat (idxOf x.val) := by
        rw [← ha_step, Nat.sub_add_cancel (by omega : 1 ≤ idxOf x.val)]
      rw [← Nat.cast_add, ← add_assoc, hstep', Nat.add_sub_cancel' h1, ZMod.natCast_zmod_val]
  · intro i v hv
    have hltL : aNat i.1 + v < L := by
      have : aNat (i.1 + 1) ≤ aNat K := ha_mono _ _ (by omega)
      rw [ha_step, ha_K] at this
      dsimp only [b] at hv
      omega
    have hval : ((a i : ZMod L) + (v : ZMod L)).val = aNat i.1 + v := by
      rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hltL]
    have hidx : idxOf (aNat i.1 + v) = i.1 :=
      hidx_uniq i.1 (aNat i.1 + v) i.2 (Nat.le_add_right _ _) (by dsimp only [b] at hv; omega)
    constructor
    · ext; dsimp only [k]; rw [hval, hidx]
    · dsimp only [r]; rw [hval, hidx]; omega
  · intro i
    have hstep' : aNat i.1 + bNat i.1 = aNat (i.1 + 1) := (ha_step i.1).symm
    by_cases hlast : i.1 + 1 < K
    · have hltL : aNat (i.1 + 1) < L := by
        have h1 : aNat (i.1 + 2) ≤ aNat K := ha_mono _ _ (by omega)
        have h2 : 0 < bNat (i.1 + 1) := by dsimp only [bNat]; split_ifs <;> omega
        rw [ha_step, ha_K] at h1
        omega
      have hval : ((a i : ZMod L) + (b i : ZMod L)).val = aNat (i.1 + 1) := by
        dsimp only [a, b]
        rw [← Nat.cast_add, hstep', ZMod.val_natCast, Nat.mod_eq_of_lt hltL]
      have hidx : idxOf (aNat (i.1 + 1)) = i.1 + 1 :=
        hidx_uniq (i.1 + 1) (aNat (i.1 + 1)) hlast le_rfl (by
          dsimp only [bNat]; split_ifs <;> omega)
      constructor
      · ext; dsimp only [prev]; rw [hval, hidx, if_neg (by omega)]; omega
      · dsimp only [r]; rw [hval, hidx]; omega
    · have hiK : i.1 = K - 1 := by omega
      have hsumL : aNat i.1 + bNat i.1 = L := by rw [hstep', show i.1 + 1 = K by omega, ha_K]
      have hval : ((a i : ZMod L) + (b i : ZMod L)).val = 0 := by
        dsimp only [a, b]
        rw [← Nat.cast_add, hsumL, ZMod.natCast_self, ZMod.val_zero]
      have hidx : idxOf 0 = 0 :=
        hidx_uniq 0 0 hKpos (by rw [ha_zero]) (by rw [ha_zero]; dsimp only [bNat]; split_ifs <;> omega)
      constructor
      · ext; dsimp only [prev]; rw [hval, hidx, if_pos rfl]; omega
      · dsimp only [r]; rw [hval, hidx, ha_zero]
  · intro x
    obtain ⟨h1, h2⟩ := hidx_mem x.val (ZMod.val_lt x)
    have hlt := hidx_lt x.val (ZMod.val_lt x)
    have hv : (x + 1).val = (x.val + 1) % L := by
      have : x + 1 = ((x.val + 1 : ℕ) : ZMod L) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [this, ZMod.val_natCast]
    by_cases hstay : x.val + 1 < aNat (idxOf x.val) + bNat (idxOf x.val)
    · left
      have hltL : x.val + 1 < L := by
        have : aNat (idxOf x.val + 1) ≤ aNat K := ha_mono _ _ (by omega)
        rw [ha_step, ha_K] at this; omega
      have hval1 : (x + 1).val = x.val + 1 := by rw [hv, Nat.mod_eq_of_lt hltL]
      have hidx1 : idxOf (x + 1).val = idxOf x.val := by
        rw [hval1]
        exact hidx_uniq (idxOf x.val) (x.val + 1) hlt (by omega) hstay
      refine ⟨by ext; exact hidx1, by ext; dsimp only [prev]; rw [hidx1], ?_⟩
      dsimp only [r]; rw [hidx1, hval1]; omega
    · right
      have heq_end : x.val + 1 = aNat (idxOf x.val) + bNat (idxOf x.val) := by omega
      have hbq : q ≤ bNat (idxOf x.val) := by dsimp only [bNat]; split_ifs <;> omega
      have hrq : q ≤ r x + 1 := by dsimp only [r]; omega
      by_cases hlast : idxOf x.val + 1 < K
      · have hltL : aNat (idxOf x.val + 1) < L := by
          have ha1 : aNat (idxOf x.val + 2) ≤ aNat K := ha_mono _ _ (by omega)
          have hb1 : 0 < bNat (idxOf x.val + 1) := by dsimp only [bNat]; split_ifs <;> omega
          rw [ha_step, ha_K] at ha1; omega
        have hval1 : (x + 1).val = aNat (idxOf x.val + 1) := by
          rw [hv, heq_end, ← ha_step, Nat.mod_eq_of_lt hltL]
        have hidx1 : idxOf (x + 1).val = idxOf x.val + 1 := by
          rw [hval1]
          exact hidx_uniq _ _ hlast le_rfl (by dsimp only [bNat]; split_ifs <;> omega)
        refine ⟨by dsimp only [r]; rw [hidx1, hval1]; omega, ?_, hrq⟩
        ext; dsimp only [prev, k]; rw [hidx1, if_neg (by omega)]; omega
      · have hik : idxOf x.val = K - 1 := by omega
        have hsumL : x.val + 1 = L := by
          rw [heq_end, ← ha_step, show idxOf x.val + 1 = K by omega, ha_K]
        have hval1 : (x + 1).val = 0 := by rw [hv, hsumL, Nat.mod_self]
        have hidx1 : idxOf (x + 1).val = 0 := by
          rw [hval1]
          exact hidx_uniq 0 0 hKpos (by rw [ha_zero])
            (by rw [ha_zero]; dsimp only [bNat]; split_ifs <;> omega)
        refine ⟨by dsimp only [r]; rw [hidx1, hval1, ha_zero], ?_, hrq⟩
        ext; dsimp only [prev, k]; rw [hidx1, if_pos rfl, hik]

private lemma window_sum_prod_pi {d n : ℕ} (f : Fin d → Fin n → ℝ) :
    ∑ α : Fin d → Fin n, ∏ j, f j (α j) = ∏ j, ∑ i, f j i := by
  have h := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset (Fin n))) f
  rw [Fintype.piFinset_univ] at h
  exact h.symm

private lemma window_prod_diff {d n : ℕ} (a : Fin d) (f g : Fin d → Fin n → ℝ)
    (hfg : ∀ j, j ≠ a → f j = g j) (hg : ∀ j, ∑ i, g j i ^ 2 = 1) :
    ∑ α : Fin d → Fin n, (∏ j, f j (α j) - ∏ j, g j (α j)) ^ 2 = ∑ i, (f a i - g a i) ^ 2 := by
  have e : ∀ α : Fin d → Fin n, (∏ j, f j (α j) - ∏ j, g j (α j)) ^ 2
      = ∏ j, (if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2) := by
    intro α
    have p1 : ∏ j, f j (α j) = f a (α a) * ∏ j ∈ Finset.univ.erase a, f j (α j) :=
      (Finset.mul_prod_erase Finset.univ (fun j => f j (α j)) (Finset.mem_univ a)).symm
    have p2 : ∏ j, g j (α j) = g a (α a) * ∏ j ∈ Finset.univ.erase a, g j (α j) :=
      (Finset.mul_prod_erase Finset.univ (fun j => g j (α j)) (Finset.mem_univ a)).symm
    have p3 : ∏ j, (if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2)
        = (if a = a then (f a (α a) - g a (α a)) ^ 2 else g a (α a) ^ 2)
          * ∏ j ∈ Finset.univ.erase a,
            (if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2) :=
      (Finset.mul_prod_erase Finset.univ
        (fun j => if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2)
        (Finset.mem_univ a)).symm
    have e1 : ∏ j ∈ Finset.univ.erase a, f j (α j) = ∏ j ∈ Finset.univ.erase a, g j (α j) :=
      Finset.prod_congr rfl fun j hj => by rw [hfg j (Finset.ne_of_mem_erase hj)]
    have e2 : ∏ j ∈ Finset.univ.erase a,
          (if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2)
        = (∏ j ∈ Finset.univ.erase a, g j (α j)) ^ 2 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
    rw [p3, e2, p1, p2, e1, if_pos rfl]
    ring
  have e' : ∑ α : Fin d → Fin n,
        ∏ j, (if j = a then (f j (α j) - g j (α j)) ^ 2 else g j (α j) ^ 2)
      = ∏ j, ∑ i, (if j = a then (f j i - g j i) ^ 2 else g j i ^ 2) :=
    window_sum_prod_pi fun j i => if j = a then (f j i - g j i) ^ 2 else g j i ^ 2
  rw [Finset.sum_congr rfl fun α _ => e α, e', Finset.prod_eq_single a]
  · exact Finset.sum_congr rfl fun i _ => if_pos rfl
  · intro j _ hj
    simp only [if_neg hj]
    exact hg j
  · intro h
    exact absurd (Finset.mem_univ a) h

private lemma window_pow_bound (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) (d : ℕ) :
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

private lemma uniform_one_dim (s K L : ℕ) [NeZero L] (hs : 1 ≤ s) (hK2 : 2 ≤ K)
    (hKL : K ≤ L) (hs_q : s + 1 ≤ L / K) :
    let q := L / K
    ∃ (a b : Fin K → ℕ) (k : ZMod L → Fin K) (r : ZMod L → ℕ) (ζ₁ : Fin K → ZMod L → ℝ),
      (∀ i, q ≤ b i ∧ b i ≤ q + 1) ∧
      (∀ x, r x < b (k x) ∧ x = (a (k x) : ZMod L) + (r x : ZMod L)) ∧
      (∀ i x, 0 ≤ ζ₁ i x ∧ ζ₁ i x ≤ 1) ∧
      (∀ x, ∑ i, ζ₁ i x ^ 2 = 1) ∧
      (∀ x, ∑ i, (ζ₁ i (x + 1) - ζ₁ i x) ^ 2 ≤ 4 / (s : ℝ) ^ 2) ∧
      (∀ i x, ζ₁ i x ≠ 0 → ∃ v : ℕ, 1 ≤ v ∧ v ≤ q + s ∧ x = (a i : ZMod L) + (v : ZMod L)) ∧
      (∀ i (v : ℕ), s ≤ v → v ≤ b i → ζ₁ i ((a i : ZMod L) + (v : ZMod L)) = 1) := by
  intro q
  have hs_pos_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  obtain ⟨a, b, k, prev, r, hb, hpk, hk, hprev, hk_val, hprev_end, hst⟩ :=
    uniform_state K L hK2 hKL
  obtain ⟨P, Q, hPQ, hPQ01, hP0, hQ0, hP1, hQ1, hlip⟩ := window_circ
  let u : ZMod L → ℝ := fun x => min ((r x : ℝ) / (s : ℝ)) 1
  have hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1 := fun x =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hu1 : ∀ x, s ≤ r x → u x = 1 := fun x hx =>
    min_eq_right ((le_div_iff₀ hs_pos_r).mpr (by rw [one_mul]; exact_mod_cast hx))
  have hu0 : ∀ x, r x = 0 → u x = 0 := fun x hx => by simp [u, hx]
  let ζ₁ : Fin K → ZMod L → ℝ := fun i x =>
    P (u x) * (if i = k x then 1 else 0) + Q (u x) * (if i = prev x then 1 else 0)
  refine ⟨a, b, k, r, ζ₁, hb, hk, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    obtain ⟨hP0', hP1', hQ0', hQ1'⟩ := hPQ01 (u x) (hu01 x).1 (hu01 x).2
    dsimp only [ζ₁]
    by_cases h1 : i = k x
    · have h2 : i ≠ prev x := fun h => hpk x (h.symm.trans h1)
      rw [ite_eq_left h1, ite_eq_right h2, mul_one, mul_zero, add_zero]
      exact ⟨hP0', hP1'⟩
    · by_cases h2 : i = prev x
      · rw [ite_eq_right h1, ite_eq_left h2, mul_zero, mul_one, zero_add]
        exact ⟨hQ0', hQ1'⟩
      · rw [ite_eq_right h1, ite_eq_right h2, mul_zero, mul_zero, add_zero]
        exact ⟨le_rfl, zero_le_one⟩
  · intro x
    exact (window_two_sum (k x) (prev x) (hpk x) (P (u x)) (Q (u x))).trans (hPQ (u x))
  · intro x
    rcases hst x with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · have e4 : ∀ i, (ζ₁ i (x + 1) - ζ₁ i x) ^ 2 =
          ((P (u (x + 1)) - P (u x)) * (if i = k x then 1 else 0) +
           (Q (u (x + 1)) - Q (u x)) * (if i = prev x then 1 else 0)) ^ 2 := fun i => by
        dsimp only [ζ₁]; rw [e1, e2]; ring
      rw [Finset.sum_congr rfl fun i _ => e4 i, window_two_sum (k x) (prev x) (hpk x)]
      refine (hlip _ _).trans ?_
      have h3 : |u (x + 1) - u x| ≤ 1 / (s : ℝ) := by
        dsimp only [u]; rw [e3]
        refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
        have h5 : ((r x + 1 : ℕ) : ℝ) / (s : ℝ) - (r x : ℝ) / (s : ℝ) = 1 / (s : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]; ring
        have h6 : (0 : ℝ) < 1 / (s : ℝ) := by positivity
        rw [h5, sub_self, abs_zero, abs_of_pos h6]
        exact max_le le_rfl h6.le
      have h4 : (u (x + 1) - u x) ^ 2 ≤ (1 / (s : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      calc 4 * (u (x + 1) - u x) ^ 2 ≤ 4 * (1 / (s : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left h4 (by norm_num)
        _ = 4 / (s : ℝ) ^ 2 := by ring
    · have hs_le_rx' : s ≤ r x := by omega
      have hzero : ∀ i, ζ₁ i (x + 1) - ζ₁ i x = 0 := fun i => by
        dsimp only [ζ₁]
        rw [hu0 _ e1, hu1 x hs_le_rx', e2, hP0, hQ0, hP1, hQ1]; ring
      simp_rw [hzero]; simp; positivity
  · intro i x hne
    by_cases hi : i = k x
    · by_cases hr : r x = 0
      · exfalso; apply hne
        have h3 : i ≠ prev x := fun h => hpk x (h.symm.trans hi)
        dsimp only [ζ₁]; simp [hu0 x hr, hP0, h3]
      · refine ⟨r x, by omega, ?_, ?_⟩
        · have h1 := (hk x).1
          have h2 := (hb i).2
          rw [hi] at h2; omega
        · rw [hi]; exact (hk x).2
    · by_cases hi' : i = prev x
      · by_cases hr : s ≤ r x
        · exfalso; apply hne
          dsimp only [ζ₁]; simp [hu1 x hr, hQ1, hi]
        · have h2 := (hb i).2
          refine ⟨b i + r x, by have := (hb i).1; omega, by omega, ?_⟩
          rw [hi']; exact hprev x
      · exfalso; apply hne; dsimp only [ζ₁]; simp [hi, hi']
  · intro i v hvs hvb
    rcases lt_or_eq_of_le hvb with hlt | heq
    · obtain ⟨hk', hr'⟩ := hk_val i v hlt
      have hne : i ≠ prev ((a i : ZMod L) + (v : ZMod L)) := fun h =>
        hpk _ (h.symm.trans hk'.symm)
      dsimp only [ζ₁]
      rw [ite_eq_left hk'.symm, ite_eq_right hne, hu1 _ (by omega), hP1]; ring
    · subst heq
      obtain ⟨hp', hr'⟩ := hprev_end i
      have hne : i ≠ k ((a i : ZMod L) + (b i : ZMod L)) := fun h =>
        hpk _ (hp'.trans h)
      dsimp only [ζ₁]
      rw [ite_eq_right hne, ite_eq_left hp'.symm, hu0 _ hr', hQ0]; ring

private lemma prod_le_one_of_Icc {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma windowBox_card_le (d : Dim) (L : ℕ) [NeZero L] (ε : ℝ) (hε : 0 < ε)
    (h_rad : ℕ) (center : Site d.toNat L) :
    (windowBox d L (1 / ε) ((2 * (h_rad : ℝ)) * ε) center).card ≤ (2 * h_rad + 1) ^ d.toNat := by
  have hside_half : ((2 * (h_rad : ℝ)) * ε) * (1 / ε) / 2 = (h_rad : ℝ) := by
    field_simp [hε.ne']
  let I : Fin d.toNat → Finset (ZMod L) := fun j =>
    (Finset.Icc (-(h_rad : ℤ)) (h_rad : ℤ)).image fun m : ℤ => center j + (m : ZMod L)
  have hsub : windowBox d L (1 / ε) ((2 * (h_rad : ℝ)) * ε) center ⊆ Fintype.piFinset I := by
    intro y hy
    rw [Fintype.mem_piFinset]
    intro j
    have hbd := (Finset.mem_filter.mp hy).2 j
    rw [hside_half] at hbd
    have hbd_int : |torusCoord (y j - center j)| ≤ (h_rad : ℤ) := by exact_mod_cast hbd
    rw [Finset.mem_image]
    refine ⟨torusCoord (y j - center j),
      Finset.mem_Icc.mpr (abs_le.mp hbd_int), ?_⟩
    rw [torusCoord_cast]
    ring
  have hcard_I : ∀ j, (I j).card ≤ 2 * h_rad + 1 := fun j =>
    Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)
  calc (windowBox d L (1 / ε) ((2 * (h_rad : ℝ)) * ε) center).card
      ≤ (Fintype.piFinset I).card := Finset.card_le_card hsub
    _ = ∏ j : Fin d.toNat, (I j).card := Fintype.card_piFinset I
    _ ≤ ∏ _j : Fin d.toNat, (2 * h_rad + 1) := Finset.prod_le_prod' fun j _ => hcard_I j
    _ = (2 * h_rad + 1) ^ d.toNat := by simp

private lemma window_slice_card (d : Dim) (L : ℕ) [NeZero L] (bad1D : Finset (ZMod L))
    (j : Fin d.toNat) :
    (Finset.univ.filter fun x : Site d.toNat L => x j ∈ bad1D).card =
      bad1D.card * L ^ (d.toNat - 1) := by
  have hpi : (Finset.univ.filter fun x : Site d.toNat L => x j ∈ bad1D) =
      Fintype.piFinset fun j' : Fin d.toNat =>
        if j' = j then bad1D else (Finset.univ : Finset (ZMod L)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hx j'; split_ifs with h
      · subst h; exact hx
      · exact Finset.mem_univ _
    · intro hx; simpa using hx j
  rw [hpi, Fintype.card_piFinset]
  have hprod : ∏ j' : Fin d.toNat,
        (if j' = j then bad1D else (Finset.univ : Finset (ZMod L))).card =
      bad1D.card * ∏ j' ∈ Finset.univ.erase j,
        (if j' = j then bad1D else (Finset.univ : Finset (ZMod L))).card := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl]
  rw [hprod]
  congr 1
  have hconst : ∀ j' ∈ Finset.univ.erase j,
      (if j' = j then bad1D else (Finset.univ : Finset (ZMod L))).card = L := by
    intro j' hj'
    rw [ite_eq_right (Finset.ne_of_mem_erase hj'), Finset.card_univ, ZMod.card]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]

/-- **Hook D-4 (Window-box version with gradient & `ℓ'`-plateau bounds):**
For any `d ∈ {2, 3}`, `0 < ζ < 1`, and `ℓ' > 0`, there exist `C₁, C_box > 0` such that for all
`0 < ε ≤ 1` and `L ≥ C₁ / ε`, there is a cover of `(ℤ / Lℤ)^d` by `windowBox` cubes with
side `side i ≤ C_box / ε < L / 2` and partition-of-unity cutoffs `η_i ∈ [0, 1]` satisfying
`∑_i η_i(x)^2 = 1`, `supp η_i ⊆ windowBox`, gradient bound `∑_i (η_i x - η_i y)^2 ≤ ζ ε^2`,
total volume ratio `≤ 1 + ζ`, and whole-`ℓ'`-window plateau failure fraction `≤ ζ`. -/
theorem cutoff_boundary_fraction_window (d : Dim) (ζ ℓ' : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hℓ' : 0 < ℓ') :
    ∃ C₁ C_box : ℝ, 0 < C₁ ∧ 0 < C_box ∧
      ∀ (ε : ℝ) (L : ℕ) [NeZero L], 0 < ε → ε ≤ 1 → C₁ / ε ≤ (L : ℝ) →
        ∃ (n : ℕ) (center : Fin n → Site d.toNat L) (side : Fin n → ℝ)
          (η : Fin n → Site d.toNat L → ℝ),
          (∀ i, 0 < side i ∧ side i ≤ C_box / ε ∧ side i < (L : ℝ) / 2) ∧
          (∀ i x, 0 ≤ η i x ∧ η i x ≤ 1) ∧
          (∀ x, ∑ i, (η i x) ^ 2 = 1) ∧
          (∀ i x, η i x ≠ 0 → x ∈ windowBox d L (1 / ε) (side i * ε) (center i)) ∧
          (∀ x y, (torusGraph d.toNat L).Adj x y →
            ∑ i, (η i x - η i y) ^ 2 ≤ ζ * ε ^ 2) ∧
          (∑ i, ((windowBox d L (1 / ε) (side i * ε) (center i)).card : ℝ)) /
            (torusSites d L : ℝ) ≤ 1 + ζ ∧
          ((Finset.univ.filter fun x : Site d.toNat L =>
              ¬∃ i, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η i y = 1).card : ℝ) /
            (torusSites d L : ℝ) ≤ ζ := by
  have hd1 : 1 ≤ d.toNat := by cases d <;> decide
  set T : ℕ := ⌈(3 : ℝ) ^ d.toNat / ζ⌉₊ + 4 with hTdef
  have hT4 : 4 ≤ T := by omega
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hTζ : (3 : ℝ) ^ d.toNat / ζ ≤ (T : ℝ) := by
    have h1 := Nat.le_ceil ((3 : ℝ) ^ d.toNat / ζ)
    have h2 : ((⌈(3 : ℝ) ^ d.toNat / ζ⌉₊ : ℕ) : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast (by omega : ⌈(3 : ℝ) ^ d.toNat / ζ⌉₊ ≤ T)
    exact h1.trans h2
  have hd_le_3d : (d.toNat : ℝ) ≤ (3 : ℝ) ^ d.toNat := by cases d <;> norm_num [Dim.toNat]
  set C_sw : ℝ := 3 / ζ + 2 * ℓ' + 5 with hCsw_def
  have hCsw_pos : 0 < C_sw := by positivity
  set C_box : ℝ := (2 * (T : ℝ) + 1) * C_sw with hCbox_def
  have hCbox_pos : 0 < C_box := by positivity
  set C₁ : ℝ := 6 * C_box with hC1_def
  refine ⟨C₁, C_box, by positivity, hCbox_pos, ?_⟩
  intro ε L _ hε hε1 hL
  have hζε : 0 < ζ * ε := mul_pos hζ hε
  have hζε1 : ζ * ε ≤ 1 := by nlinarith
  set s : ℕ := ⌈2 / (ζ * ε)⌉₊ with hsdef
  have hs_ge : 2 / (ζ * ε) ≤ (s : ℝ) := Nat.le_ceil _
  have hs_pos_r : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity) hs_ge
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ (s : ℝ) := le_trans (by rw [le_div_iff₀ hζε]; linarith) hs_ge
    exact_mod_cast this
  have hs_le : (s : ℝ) ≤ 3 / (ζ * ε) := by
    have h1 : (s : ℝ) < 2 / (ζ * ε) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ 1 / (ζ * ε) := by rwa [le_div_iff₀ hζε, one_mul]
    have h3 : 3 / (ζ * ε) = 2 / (ζ * ε) + 1 / (ζ * ε) := by ring
    linarith
  set W' : ℕ := ⌈ℓ' / ε⌉₊ with hW'def
  have hW'_ge : ℓ' / ε ≤ (W' : ℝ) := Nat.le_ceil _
  have hW'_le : (W' : ℝ) ≤ (ℓ' + 1) / ε := by
    have h1 : (W' : ℝ) < ℓ' / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ 1 / ε := by rwa [le_div_iff₀ hε, one_mul]
    have h3 : (ℓ' + 1) / ε = ℓ' / ε + 1 / ε := by ring
    linarith
  set B_step : ℕ := s + 2 * W' + 3 with hBdef
  have hB_le : (B_step : ℝ) ≤ C_sw / ε := by
    have h1 : (3 : ℝ) ≤ 3 / ε := by rw [le_div_iff₀ hε]; linarith
    have h2 : (B_step : ℝ) = (s : ℝ) + 2 * (W' : ℝ) + 3 := by
      simp only [B_step]; push_cast; ring
    have h3 : C_sw / ε = 3 / (ζ * ε) + 2 * ((ℓ' + 1) / ε) + 3 / ε := by
      simp only [C_sw]; field_simp [hζ.ne', hε.ne']; ring
    linarith
  set S : ℕ := T * B_step with hSdef
  have hS_pos : 0 < S := by positivity
  have hB_le_S : B_step ≤ S := Nat.le_mul_of_pos_left B_step (by omega)
  have h2S_le_Cbox : (2 * (S : ℝ) + (s : ℝ) + 1) ≤ C_box / ε := by
    have h1 : 2 * (S : ℝ) + (s : ℝ) + 1 ≤ (2 * (T : ℝ) + 1) * (B_step : ℝ) := by
      have hScast : (S : ℝ) = (T : ℝ) * (B_step : ℝ) := by simp only [S]; push_cast; rfl
      have hsb : (s : ℝ) + 1 ≤ (B_step : ℝ) := by exact_mod_cast (show s + 1 ≤ B_step by omega)
      rw [hScast]; nlinarith
    have h2 : (2 * (T : ℝ) + 1) * (B_step : ℝ) ≤ (2 * (T : ℝ) + 1) * (C_sw / ε) :=
      mul_le_mul_of_nonneg_left hB_le (by positivity)
    have h3 : (2 * (T : ℝ) + 1) * (C_sw / ε) = C_box / ε := by simp only [C_box]; ring
    linarith
  have h6S_le_L : 6 * (2 * S + s + 1) ≤ L := by
    have h1 : (6 * (2 * (S : ℝ) + (s : ℝ) + 1)) ≤ (L : ℝ) := by
      have h2 : 6 * (2 * (S : ℝ) + (s : ℝ) + 1) ≤ 6 * (C_box / ε) :=
        mul_le_mul_of_nonneg_left h2S_le_Cbox (by norm_num)
      have h3 : 6 * (C_box / ε) = C₁ / ε := by simp only [C₁]; ring
      linarith
    exact_mod_cast h1
  set K : ℕ := L / S with hKdef
  have hK6 : 6 ≤ K := (Nat.le_div_iff_mul_le hS_pos).mpr (by omega)
  have hK2 : 2 ≤ K := by omega
  have hKS_le : K * S ≤ L := Nat.div_mul_le_self L S
  have hL_lt_K1S : L < (K + 1) * S := (Nat.div_lt_iff_lt_mul hS_pos).mp (Nat.lt_succ_self K)
  have hKL : K ≤ L := le_trans (Nat.le_mul_of_pos_right K hS_pos) hKS_le
  set q : ℕ := L / K with hqdef
  have hKq_le : K * q ≤ L := Nat.mul_div_le L K
  have hS_le_q : S ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr (by
    rw [mul_comm]; exact hKS_le)
  have hq_lt_2S : q < 2 * S := by
    have h1 : (K + 1) * S ≤ K * (2 * S) := by nlinarith
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mpr (by
      rw [mul_comm]; exact lt_of_lt_of_le hL_lt_K1S h1)
  have hs_le_q : s + 1 ≤ q := by omega
  obtain ⟨a, b, k, r, ζ₁, hb, hk, hζ₁_01, hζ₁_sq, hζ₁_diff4, hζ₁_supp, hζ₁_one⟩ :=
    uniform_one_dim s K L hs1 hK2 hKL hs_le_q
  have h4s_le : 4 / (s : ℝ) ^ 2 ≤ ζ * ε ^ 2 := by
    rw [div_le_iff₀ (pow_pos hs_pos_r 2)]
    have hs1' : 2 ≤ (s : ℝ) * (ζ * ε) := (div_le_iff₀ hζε).mp hs_ge
    have h3 : (2 : ℝ) ^ 2 ≤ ((s : ℝ) * (ζ * ε)) ^ 2 := pow_le_pow_left₀ (by norm_num) hs1' 2
    have h4 : ((s : ℝ) * (ζ * ε)) ^ 2 = ζ * (ζ * ε ^ 2 * (s : ℝ) ^ 2) := by ring
    have h5 : ζ * (ζ * ε ^ 2 * (s : ℝ) ^ 2) ≤ 1 * (ζ * ε ^ 2 * (s : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hζ1.le (by positivity)
    rw [h4] at h3; linarith
  have hζ₁_diff : ∀ x, ∑ i, (ζ₁ i (x + 1) - ζ₁ i x) ^ 2 ≤ ζ * ε ^ 2 :=
    fun x => (hζ₁_diff4 x).trans h4s_le
  -- Define cube half-width `h_rad` and uniform side `2 * h_rad`.
  set h_rad : ℕ := (q + s + 1) / 2 with hrad_def
  have hrad_pos : 0 < h_rad := by omega
  have h2hrad_ge : q + s ≤ 2 * h_rad := by omega
  have h2hrad_le : 2 * h_rad ≤ q + s + 1 := by omega
  let ι := Fin d.toNat → Fin K
  let n := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let c1D : Fin K → ZMod L := fun i => (a i : ZMod L) + ((1 + h_rad : ℕ) : ZMod L)
  let center : Fin n → Site d.toNat L := fun idx j => c1D (e idx j)
  let side : Fin n → ℝ := fun _ => (2 * h_rad : ℝ)
  let η : Fin n → Site d.toNat L → ℝ := fun idx x => ∏ j : Fin d.toNat, ζ₁ (e idx j) (x j)
  have hside_half : ∀ idx, (side idx * ε) * (1 / ε) / 2 = (h_rad : ℝ) := fun idx => by
    dsimp only [side]; field_simp [hε.ne']
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hN_eq : (torusSites d L : ℝ) = (L : ℝ) ^ d.toNat := by unfold torusSites; push_cast; rfl
  have hNpos : 0 < (torusSites d L : ℝ) := by rw [hN_eq]; exact pow_pos hLpos _
  refine ⟨n, center, side, η, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. Side bounds: `0 < side i ∧ side i ≤ C_box / ε ∧ side i < L / 2`.
  · intro idx
    refine ⟨by dsimp only [side]; positivity, ?_, ?_⟩
    · have h1 : (2 * h_rad : ℝ) ≤ 2 * (S : ℝ) + (s : ℝ) + 1 := by
        exact_mod_cast (show 2 * h_rad ≤ 2 * S + s + 1 by omega)
      exact h1.trans h2S_le_Cbox
    · have h1 : 4 * h_rad < L := by omega
      have h2 : (4 * h_rad : ℝ) < (L : ℝ) := by exact_mod_cast h1
      dsimp only [side]; linarith
  -- 2. `0 ≤ η i x ∧ η i x ≤ 1`.
  · intro idx x
    exact ⟨Finset.prod_nonneg fun j _ => (hζ₁_01 _ _).1,
      prod_le_one_of_Icc Finset.univ _ (fun j _ => (hζ₁_01 _ _).1) (fun j _ => (hζ₁_01 _ _).2)⟩
  -- 3. `∑ i, (η i x)^2 = 1`.
  · intro x
    dsimp only [η]
    rw [Equiv.sum_comp e fun α : ι => (∏ j, ζ₁ (α j) (x j)) ^ 2]
    have h1 : ∀ α : ι, (∏ j, ζ₁ (α j) (x j)) ^ 2 = ∏ j, ζ₁ (α j) (x j) ^ 2 :=
      fun α => (Finset.prod_pow _ _ _).symm
    simp_rw [h1]
    exact (window_sum_prod_pi fun j i => ζ₁ i (x j) ^ 2).trans
      (Finset.prod_eq_one fun j _ => hζ₁_sq (x j))
  -- 4. Support in `windowBox`.
  · intro idx x hx
    unfold windowBox
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    rw [hside_half idx]
    have hj_ne : ζ₁ (e idx j) (x j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hx j (Finset.mem_univ j)
    obtain ⟨v, hv1, hv2, hxv⟩ := hζ₁_supp (e idx j) (x j) hj_ne
    set m : ℤ := (v : ℤ) - ((1 + h_rad : ℕ) : ℤ)
    have hm_lo : -(h_rad : ℤ) ≤ m := by omega
    have hm_hi : m ≤ (h_rad : ℤ) := by omega
    have hdiff : x j - center idx j = (m : ZMod L) := by
      dsimp only [center, c1D]
      rw [hxv, show (m : ZMod L) = (v : ZMod L) - ((1 + h_rad : ℕ) : ZMod L) by simp [m]]
      ring
    rw [hdiff, torusCoord_intCast (by omega) (by omega)]
    have habs : |m| ≤ (h_rad : ℤ) := abs_le.mpr ⟨hm_lo, hm_hi⟩
    exact_mod_cast habs
  -- 5. Gradient bound along torus edges.
  · intro x y hadj
    obtain ⟨_, c, hc | hc⟩ := hadj
    · let x' : Site d.toNat L := x + Pi.single c 1
      have hxy : y = x' := hc
      rw [hxy]
      dsimp only [η]
      rw [Equiv.sum_comp e fun α : ι => (∏ j, ζ₁ (α j) (x j) - ∏ j, ζ₁ (α j) (x' j)) ^ 2]
      have hcomm : ∀ α : ι,
          (∏ j, ζ₁ (α j) (x j) - ∏ j, ζ₁ (α j) (x' j)) ^ 2 =
          (∏ j, ζ₁ (α j) (x' j) - ∏ j, ζ₁ (α j) (x j)) ^ 2 := fun α => by ring
      simp_rw [hcomm]
      rw [window_prod_diff c (fun j i => ζ₁ i (x' j)) (fun j i => ζ₁ i (x j))
        (fun j hj => by funext i; simp [x', Pi.add_apply, Pi.single_eq_of_ne hj])
        (fun j => hζ₁_sq (x j))]
      simpa only [x', Pi.add_apply, Pi.single_eq_same] using hζ₁_diff (x c)
    · let y' : Site d.toNat L := y + Pi.single c 1
      have hxy : x = y' := hc
      rw [hxy]
      dsimp only [η]
      rw [Equiv.sum_comp e fun α : ι => (∏ j, ζ₁ (α j) (y' j) - ∏ j, ζ₁ (α j) (y j)) ^ 2]
      rw [window_prod_diff c (fun j i => ζ₁ i (y' j)) (fun j i => ζ₁ i (y j))
        (fun j hj => by funext i; simp [y', Pi.add_apply, Pi.single_eq_of_ne hj])
        (fun j => hζ₁_sq (y j))]
      simpa only [y', Pi.add_apply, Pi.single_eq_same] using hζ₁_diff (y c)
  -- 6. Total box volume ratio `≤ 1 + ζ`.
  · have hn_card : (n : ℝ) = (K : ℝ) ^ d.toNat := by
      simp only [n, ι, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have hsum_le :
        ∑ idx : Fin n, ((windowBox d L (1 / ε) (side idx * ε) (center idx)).card : ℝ) ≤
          ((K : ℝ) * (2 * (h_rad : ℝ) + 1)) ^ d.toNat := by
      calc ∑ idx : Fin n, ((windowBox d L (1 / ε) (side idx * ε) (center idx)).card : ℝ)
          ≤ ∑ _idx : Fin n, ((2 * h_rad + 1 : ℕ) : ℝ) ^ d.toNat := by
            refine Finset.sum_le_sum fun idx _ => ?_
            dsimp only [side]
            exact_mod_cast windowBox_card_le d L ε hε h_rad (center idx)
        _ = (n : ℝ) * ((2 * h_rad + 1 : ℕ) : ℝ) ^ d.toNat := by simp
        _ = ((K : ℝ) * (2 * (h_rad : ℝ) + 1)) ^ d.toNat := by
            rw [hn_card, ← mul_pow]; push_cast; rfl
    have hbase : (K : ℝ) * (2 * (h_rad : ℝ) + 1) ≤ (L : ℝ) * (1 + 1 / (T : ℝ)) := by
      have h1 : 2 * h_rad + 1 ≤ q + B_step := by omega
      have h2 : (K : ℝ) * (2 * (h_rad : ℝ) + 1) ≤ (K : ℝ) * (q : ℝ) + (K : ℝ) * (B_step : ℝ) := by
        have h1' : (2 * (h_rad : ℝ) + 1) ≤ (q : ℝ) + (B_step : ℝ) := by exact_mod_cast h1
        have := mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg K)
        linarith
      have h3 : (K : ℝ) * (q : ℝ) ≤ (L : ℝ) := by exact_mod_cast hKq_le
      have h4 : (K : ℝ) * (B_step : ℝ) ≤ (L : ℝ) / (T : ℝ) := by
        rw [le_div_iff₀ hTpos]
        have hKS' : (K : ℝ) * (S : ℝ) ≤ (L : ℝ) := by exact_mod_cast hKS_le
        have hScast : (S : ℝ) = (T : ℝ) * (B_step : ℝ) := by simp only [S]; push_cast; rfl
        rw [hScast] at hKS'
        linarith
      have hLexp : (L : ℝ) * (1 + 1 / (T : ℝ)) = (L : ℝ) + (L : ℝ) / (T : ℝ) := by ring
      linarith
    rw [div_le_iff₀ hNpos, hN_eq]
    refine hsum_le.trans ?_
    calc ((K : ℝ) * (2 * (h_rad : ℝ) + 1)) ^ d.toNat
        ≤ ((L : ℝ) * (1 + 1 / (T : ℝ))) ^ d.toNat :=
          pow_le_pow_left₀ (by positivity) hbase d.toNat
      _ = (L : ℝ) ^ d.toNat * (1 + 1 / (T : ℝ)) ^ d.toNat := mul_pow _ _ _
      _ ≤ (L : ℝ) ^ d.toNat * (1 + (3 : ℝ) ^ d.toNat * (1 / (T : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact window_pow_bound (1 / (T : ℝ)) (by positivity)
            ((div_le_one hTpos).mpr (by exact_mod_cast (by omega : 1 ≤ T))) d.toNat
      _ ≤ (1 + ζ) * (L : ℝ) ^ d.toNat := by
          have hTbd : (3 : ℝ) ^ d.toNat * (1 / (T : ℝ)) ≤ ζ := by
            rw [div_le_iff₀ hζ] at hTζ
            rw [mul_one_div, div_le_iff₀ hTpos]
            linarith only [hTζ]
          calc (L : ℝ) ^ d.toNat * (1 + (3 : ℝ) ^ d.toNat * (1 / (T : ℝ)))
              ≤ (L : ℝ) ^ d.toNat * (1 + ζ) :=
                mul_le_mul_of_nonneg_left (by linarith only [hTbd]) (pow_pos hLpos d.toNat).le
            _ = (1 + ζ) * (L : ℝ) ^ d.toNat := by ring
  -- 7. Whole-`ℓ'`-window plateau failure fraction `≤ ζ`.
  · let bad1D : Finset (ZMod L) :=
      Finset.univ.filter fun u : ZMod L => r u < s + W' ∨ b (k u) < r u + W'
    have hgood_win : ∀ x : Site d.toNat L, (∀ j, x j ∉ bad1D) →
        ∃ idx : Fin n, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η idx y = 1 := by
      intro x hx
      refine ⟨e.symm (fun j => k (x j)), fun y hy => ?_⟩
      dsimp only [η]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [Equiv.apply_symm_apply]
      have hnotbad := hx j
      simp only [bad1D, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hnotbad
      have hbd := (Finset.mem_filter.mp hy).2 j
      have hbd_W' : |(torusCoord (y j - x j) : ℝ)| ≤ (W' : ℝ) := by
        have h1 : ℓ' * (1 / ε) / 2 ≤ ℓ' / ε := by
          have : 0 < ℓ' / ε := by positivity
          have : ℓ' * (1 / ε) / 2 = (ℓ' / ε) / 2 := by ring
          linarith
        exact hbd.trans (h1.trans hW'_ge)
      set t : ℤ := torusCoord (y j - x j)
      have ht_abs : |t| ≤ (W' : ℤ) := by exact_mod_cast hbd_W'
      have ht_lo : -(W' : ℤ) ≤ t := (abs_le.mp ht_abs).1
      have ht_hi : t ≤ (W' : ℤ) := (abs_le.mp ht_abs).2
      set v_int : ℤ := (r (x j) : ℤ) + t
      have hv_ge_s : (s : ℤ) ≤ v_int := by omega
      have hv_le_b : v_int ≤ (b (k (x j)) : ℤ) := by omega
      have hv_nn : 0 ≤ v_int := by omega
      have hy_eq : y j = (a (k (x j)) : ZMod L) + ((v_int.toNat : ℕ) : ZMod L) := by
        have hyt : y j = x j + (t : ZMod L) := by
          have := torusCoord_cast (y j - x j)
          change (t : ZMod L) = y j - x j at this
          rw [this]; ring
        calc y j = x j + (t : ZMod L) := hyt
          _ = ((a (k (x j)) : ZMod L) + (r (x j) : ZMod L)) + (t : ZMod L) := by
              rw [← (hk (x j)).2]
          _ = (a (k (x j)) : ZMod L) + ((v_int.toNat : ℕ) : ZMod L) := by
              rw [← Int.cast_natCast (v_int.toNat), Int.toNat_of_nonneg hv_nn]
              simp only [v_int, Int.cast_add, Int.cast_natCast]
              ring
      rw [hy_eq]
      exact hζ₁_one (k (x j)) v_int.toNat (by omega) (by omega)
    have hbad1D_card : bad1D.card ≤ K * (s + 2 * W') := by
      let S_lo : Fin K → Finset (ZMod L) := fun i =>
        (Finset.range (s + W')).image fun v : ℕ => (a i : ZMod L) + (v : ZMod L)
      let S_hi : Fin K → Finset (ZMod L) := fun i =>
        (Finset.range W').image fun t : ℕ => (a i : ZMod L) + ((b i - 1 - t : ℕ) : ZMod L)
      have hsub : bad1D ⊆ Finset.univ.biUnion fun i : Fin K => S_lo i ∪ S_hi i := by
        intro u hu
        have hcond := (Finset.mem_filter.mp hu).2
        rw [Finset.mem_biUnion]
        refine ⟨k u, Finset.mem_univ _, Finset.mem_union.mpr ?_⟩
        rcases hcond with h1 | h2
        · left
          rw [Finset.mem_image]
          exact ⟨r u, Finset.mem_range.mpr h1, (hk u).2.symm⟩
        · right
          rw [Finset.mem_image]
          have hr_lt := (hk u).1
          refine ⟨b (k u) - 1 - r u, Finset.mem_range.mpr (by omega), ?_⟩
          have heq : b (k u) - 1 - (b (k u) - 1 - r u) = r u := by omega
          rw [heq]; exact (hk u).2.symm
      calc bad1D.card
          ≤ (Finset.univ.biUnion fun i : Fin K => S_lo i ∪ S_hi i).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ i : Fin K, (S_lo i ∪ S_hi i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin K, (s + 2 * W') := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : (S_lo i).card ≤ s + W' := Finset.card_image_le.trans (by simp)
            have h2 : (S_hi i).card ≤ W' := Finset.card_image_le.trans (by simp)
            exact (Finset.card_union_le _ _).trans (by omega)
        _ = K * (s + 2 * W') := by simp
    have hbad_sub :
        (Finset.univ.filter fun x : Site d.toNat L =>
          ¬∃ idx, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η idx y = 1) ⊆
        Finset.univ.biUnion fun j : Fin d.toNat =>
          Finset.univ.filter fun x : Site d.toNat L => x j ∈ bad1D := by
      intro x hx
      have hfail := (Finset.mem_filter.mp hx).2
      have hex : ∃ j : Fin d.toNat, x j ∈ bad1D := by
        by_contra h
        push_neg at h
        exact hfail (hgood_win x h)
      rcases hex with ⟨j, hj⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hbad_card :
        ((Finset.univ.filter fun x : Site d.toNat L =>
            ¬∃ idx, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η idx y = 1).card : ℝ) ≤
          (d.toNat : ℝ) * (K : ℝ) * ((s : ℝ) + 2 * (W' : ℝ)) * (L : ℝ) ^ (d.toNat - 1) := by
      have hnat :
          (Finset.univ.filter fun x : Site d.toNat L =>
            ¬∃ idx, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η idx y = 1).card ≤
          d.toNat * (K * (s + 2 * W')) * L ^ (d.toNat - 1) := by
        calc _ ≤ (Finset.univ.biUnion fun j : Fin d.toNat =>
                Finset.univ.filter fun x : Site d.toNat L => x j ∈ bad1D).card :=
              Finset.card_le_card hbad_sub
          _ ≤ ∑ j : Fin d.toNat,
                (Finset.univ.filter fun x : Site d.toNat L => x j ∈ bad1D).card :=
              Finset.card_biUnion_le
          _ = ∑ _j : Fin d.toNat, bad1D.card * L ^ (d.toNat - 1) := by
              simp_rw [window_slice_card d L bad1D]
          _ = d.toNat * (bad1D.card * L ^ (d.toNat - 1)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ d.toNat * (K * (s + 2 * W') * L ^ (d.toNat - 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hbad1D_card)
          _ = d.toNat * (K * (s + 2 * W')) * L ^ (d.toNat - 1) := by ring
      have hcast : ((d.toNat * (K * (s + 2 * W')) * L ^ (d.toNat - 1) : ℕ) : ℝ) =
          (d.toNat : ℝ) * (K : ℝ) * ((s : ℝ) + 2 * (W' : ℝ)) * (L : ℝ) ^ (d.toNat - 1) := by
        push_cast; ring
      exact le_trans (by exact_mod_cast hnat) hcast.le
    rw [div_le_iff₀ hNpos, hN_eq]
    have hK_sw : (K : ℝ) * ((s : ℝ) + 2 * (W' : ℝ)) ≤ (L : ℝ) / (T : ℝ) := by
      rw [le_div_iff₀ hTpos]
      have h1 : (s : ℝ) + 2 * (W' : ℝ) ≤ (B_step : ℝ) := by
        exact_mod_cast (show s + 2 * W' ≤ B_step by omega)
      have hKS' : (K : ℝ) * (S : ℝ) ≤ (L : ℝ) := by exact_mod_cast hKS_le
      have hScast : (S : ℝ) = (T : ℝ) * (B_step : ℝ) := by simp only [S]; push_cast; rfl
      rw [hScast] at hKS'
      have hmul : (K : ℝ) * (T : ℝ) * ((s : ℝ) + 2 * (W' : ℝ)) ≤
          (K : ℝ) * (T : ℝ) * (B_step : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg K) hTpos.le)
      calc (K : ℝ) * ((s : ℝ) + 2 * (W' : ℝ)) * (T : ℝ)
          = (K : ℝ) * (T : ℝ) * ((s : ℝ) + 2 * (W' : ℝ)) := by ring
        _ ≤ (K : ℝ) * (T : ℝ) * (B_step : ℝ) := hmul
        _ = (K : ℝ) * ((T : ℝ) * (B_step : ℝ)) := by ring
        _ ≤ (L : ℝ) := hKS'
    have hd_div_T : (d.toNat : ℝ) / (T : ℝ) ≤ ζ := by
      have h1 : (3 : ℝ) ^ d.toNat ≤ (T : ℝ) * ζ := (div_le_iff₀ hζ).mp hTζ
      rw [div_le_iff₀ hTpos]
      linarith only [hd_le_3d, h1]
    have hL_split : (L : ℝ) * (L : ℝ) ^ (d.toNat - 1) = (L : ℝ) ^ d.toNat := by
      rw [← pow_succ', Nat.sub_add_cancel hd1]
    calc ((Finset.univ.filter fun x : Site d.toNat L =>
            ¬∃ idx, ∀ y ∈ windowBox d L (1 / ε) ℓ' x, η idx y = 1).card : ℝ)
        ≤ (d.toNat : ℝ) * (K : ℝ) * ((s : ℝ) + 2 * (W' : ℝ)) * (L : ℝ) ^ (d.toNat - 1) := hbad_card
      _ = (d.toNat : ℝ) * ((K : ℝ) * ((s : ℝ) + 2 * (W' : ℝ))) * (L : ℝ) ^ (d.toNat - 1) := by ring
      _ ≤ (d.toNat : ℝ) * ((L : ℝ) / (T : ℝ)) * (L : ℝ) ^ (d.toNat - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_sw (Nat.cast_nonneg _))
            (pow_nonneg hLpos.le _)
      _ = ((d.toNat : ℝ) / (T : ℝ)) * ((L : ℝ) * (L : ℝ) ^ (d.toNat - 1)) := by ring
      _ = ((d.toNat : ℝ) / (T : ℝ)) * (L : ℝ) ^ d.toNat := by rw [hL_split]
      _ ≤ ζ * (L : ℝ) ^ d.toNat := mul_le_mul_of_nonneg_right hd_div_T (pow_nonneg hLpos.le _)

end HubbardFerro.Total
