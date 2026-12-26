-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Flip.Gamma
public import HubbardTexture.Flip.Defs

/-! # The energy of a dipole (Lemma 4.1) -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open Classical MeasureTheory
open scoped ComplexConjugate

/-- `e_a` in `ℤ³`. -/
abbrev ez (a : Fin 3) : Z3 := stepZ 1 a

private def dipoleFullEnergy (u : Z3 → ℂ) : ℝ :=
  ∑' x, ∑ a, ‖u (x + ez a) - u x‖ ^ 2

private def dipoleFreeEnergy (u : Z3 → ℂ) : ℝ :=
  ∑' x, ∑ a,
    if x ≠ 0 ∧ x + ez a ≠ 0 then ‖u (x + ez a) - u x‖ ^ 2 else 0

private def dipoleSize (u : Z3 → ℂ) : ℝ :=
  ∑ a, ‖u (ez a) - u (-ez a)‖ ^ 2

private lemma dipoleFreeEnergy_nonneg (u : Z3 → ℂ) :
    0 ≤ dipoleFreeEnergy u := by
  apply tsum_nonneg
  intro x
  apply Finset.sum_nonneg
  intro a ha
  split_ifs <;> positivity

private lemma dipoleSize_nonneg (u : Z3 → ℂ) :
    0 ≤ dipoleSize u := by
  exact Finset.sum_nonneg fun a ha => sq_nonneg _

private lemma dipole_symbol_nonneg (t : TorMom 3) :
    0 ≤ latSymbol t := by
  unfold latSymbol
  exact Finset.sum_nonneg fun a ha => sq_nonneg _

private lemma dipole_gam_nonneg : 0 ≤ gam := by
  unfold gam
  apply integral_nonneg
  intro t
  exact div_nonneg (by positivity) (dipole_symbol_nonneg t)

private lemma dipole_energy_summable (u : Z3 → ℂ)
    (hu : u.support.Finite) :
    Summable (fun x => ∑ a, ‖u (x + ez a) - u x‖ ^ 2) ∧
      Summable (fun x => ∑ a,
        if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0) := by
  let s : Finset Z3 :=
    hu.toFinset ∪
      Finset.univ.biUnion
        (fun a : Fin 3 => hu.toFinset.image (fun y => y - ez a))
  have hzero : ∀ x, x ∉ s →
      u x = 0 ∧ ∀ a, u (x + ez a) = 0 := by
    intro x hx
    constructor
    · by_contra hux
      apply hx
      change x ∈ hu.toFinset ∪ _
      apply Finset.mem_union.mpr
      left
      simpa only [Set.Finite.mem_toFinset, Function.mem_support] using hux
    · intro a
      by_contra hux
      apply hx
      change x ∈ hu.toFinset ∪ _
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_biUnion.mpr
      refine ⟨a, Finset.mem_univ _, ?_⟩
      apply Finset.mem_image.mpr
      refine ⟨x + ez a, ?_, by abel⟩
      simpa only [Set.Finite.mem_toFinset, Function.mem_support] using hux
  constructor
  · apply summable_of_ne_finset_zero (s := s)
    intro x hx
    obtain ⟨hx₀, hstep⟩ := hzero x hx
    simp [hx₀, hstep]
  · apply summable_of_ne_finset_zero (s := s)
    intro x hx
    obtain ⟨hx₀, hstep⟩ := hzero x hx
    apply Finset.sum_eq_zero
    intro a ha
    simp [hx₀, hstep a]

private lemma dipole_bond_le (u : Z3 → ℂ)
    (hu : u.support.Finite) (x : Z3) (a : Fin 3)
    (hx : x ≠ 0) (hxa : x + ez a ≠ 0) :
    ‖u (x + ez a) - u x‖ ^ 2 ≤ dipoleFreeEnergy u := by
  have hsum := (dipole_energy_summable u hu).2
  have hnonneg : ∀ y : Z3,
      0 ≤ ∑ b, if y ≠ 0 ∧ y + ez b ≠ 0 then
        ‖u (y + ez b) - u y‖ ^ 2 else 0 := by
    intro y
    apply Finset.sum_nonneg
    intro b hb
    split_ifs <;> positivity
  unfold dipoleFreeEnergy
  calc
    ‖u (x + ez a) - u x‖ ^ 2 =
        (if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0) := (if_pos ⟨hx, hxa⟩).symm
    _ ≤ ∑ b, if x ≠ 0 ∧ x + ez b ≠ 0 then
        ‖u (x + ez b) - u x‖ ^ 2 else 0 := by
      exact Finset.single_le_sum
        (f := fun b : Fin 3 =>
          if x ≠ 0 ∧ x + ez b ≠ 0 then
            ‖u (x + ez b) - u x‖ ^ 2 else 0)
        (s := Finset.univ)
        (fun b hb => by split_ifs <;> positivity)
        (Finset.mem_univ a)
    _ ≤ ∑' y, ∑ b, if y ≠ 0 ∧ y + ez b ≠ 0 then
        ‖u (y + ez b) - u y‖ ^ 2 else 0 := by
      first
      | exact le_tsum hnonneg hsum x
      | exact hsum.le_tsum x (fun y _ => hnonneg y)
      | exact hsum.le_tsum x hnonneg

private lemma dipole_ez_ne_zero (a : Fin 3) :
    ez a ≠ 0 := by
  intro h
  have hc := congrFun h a
  simpa [ez, stepZ] using hc

private lemma dipole_ez_add_ne_zero (a b : Fin 3) :
    ez a + ez b ≠ 0 := by
  intro h
  have hc := congrFun h a
  by_cases hba : b = a
  · subst b
    norm_num [ez, stepZ] at hc
  · simp [ez, stepZ, hba] at hc

private lemma dipole_neg_ez_add_ne_zero (a b : Fin 3)
    (hab : a ≠ b) :
    -ez a + ez b ≠ 0 := by
  intro h
  have hc := congrFun h a
  have hba : b ≠ a := Ne.symm hab
  simpa [ez, stepZ, hba, hab] using hc

private lemma dipole_triangle_sq (z w v : ℂ) :
    ‖z - v‖ ^ 2 ≤ 2 * ‖z - w‖ ^ 2 + 2 * ‖w - v‖ ^ 2 := by
  calc
    ‖z - v‖ ^ 2 = ‖(z - w) + (w - v)‖ ^ 2 := by
      rw [sub_add_sub_cancel]
    _ ≤ (‖z - w‖ + ‖w - v‖) ^ 2 := by
      gcongr
      exact norm_add_le _ _
    _ ≤ 2 * ‖z - w‖ ^ 2 + 2 * ‖w - v‖ ^ 2 := by
      nlinarith [sq_nonneg (‖z - w‖ - ‖w - v‖)]

private lemma dipole_positive_pair (u : Z3 → ℂ)
    (hu : u.support.Finite) (a b : Fin 3) :
    ‖u (ez a) - u (ez b)‖ ^ 2 ≤ 4 * dipoleFreeEnergy u := by
  have h₁ := dipole_bond_le u hu (ez a) b
    (dipole_ez_ne_zero a) (dipole_ez_add_ne_zero a b)
  have h₂ := dipole_bond_le u hu (ez b) a
    (dipole_ez_ne_zero b) (dipole_ez_add_ne_zero b a)
  have h₁' : ‖u (ez a) - u (ez a + ez b)‖ ^ 2 ≤
      dipoleFreeEnergy u := by
    rw [norm_sub_rev]
    exact h₁
  have h₂' : ‖u (ez a + ez b) - u (ez b)‖ ^ 2 ≤
      dipoleFreeEnergy u := by
    simpa only [add_comm (ez b) (ez a)] using h₂
  have ht := dipole_triangle_sq
    (u (ez a)) (u (ez a + ez b)) (u (ez b))
  linarith

private lemma dipole_cross_pair (u : Z3 → ℂ)
    (hu : u.support.Finite) (a b : Fin 3) (hab : a ≠ b) :
    ‖u (-ez a) - u (ez b)‖ ^ 2 ≤ 4 * dipoleFreeEnergy u := by
  have hn : -ez a ≠ 0 := neg_ne_zero.mpr (dipole_ez_ne_zero a)
  have hbridge := dipole_neg_ez_add_ne_zero a b hab
  have hcancel : -ez a + ez b + ez a = ez b := by abel
  have h₁ := dipole_bond_le u hu (-ez a) b hn hbridge
  have h₂ := dipole_bond_le u hu (-ez a + ez b) a hbridge
    (by rw [hcancel]; exact dipole_ez_ne_zero b)
  rw [hcancel] at h₂
  have h₁' : ‖u (-ez a) - u (-ez a + ez b)‖ ^ 2 ≤
      dipoleFreeEnergy u := by
    rw [norm_sub_rev]
    exact h₁
  have h₂' : ‖u (-ez a + ez b) - u (ez b)‖ ^ 2 ≤
      dipoleFreeEnergy u := by
    rw [norm_sub_rev]
    exact h₂
  have ht := dipole_triangle_sq
    (u (-ez a)) (u (-ez a + ez b)) (u (ez b))
  linarith

private lemma dipole_neighbour_distance (u : Z3 → ℂ)
    (hu : u.support.Finite) (a : Fin 3) :
    ‖u (ez a) - u (ez 0)‖ ^ 2 ≤ 16 * dipoleFreeEnergy u ∧
      ‖u (-ez a) - u (ez 0)‖ ^ 2 ≤ 16 * dipoleFreeEnergy u := by
  have he := dipoleFreeEnergy_nonneg u
  constructor
  · have hp := dipole_positive_pair u hu a 0
    linarith
  · by_cases ha : a = 0
    · subst a
      have hm := dipole_cross_pair u hu 0 1 (by decide)
      have hp := dipole_positive_pair u hu 1 0
      have ht := dipole_triangle_sq
        (u (-ez 0)) (u (ez 1)) (u (ez 0))
      linarith
    · have hm := dipole_cross_pair u hu a 0 ha
      linarith

private def dipoleExtension (u : Z3 → ℂ) : Z3 → ℂ :=
  Function.update u 0 (u (ez 0))

private lemma dipoleExtension_eq (u : Z3 → ℂ) (x : Z3)
    (hx : x ≠ 0) :
    dipoleExtension u x = u x := by
  simp [dipoleExtension, hx]

private lemma dipoleExtension_support (u : Z3 → ℂ)
    (hu : u.support.Finite) :
    (dipoleExtension u).support.Finite := by
  refine (hu.insert 0).subset ?_
  intro x hx
  simp only [Set.mem_insert_iff]
  by_cases hx₀ : x = 0
  · exact Or.inl hx₀
  · right
    change u x ≠ 0
    change dipoleExtension u x ≠ 0 at hx
    simpa [dipoleExtension, hx₀] using hx

private def dipoleZeroSites : Finset Z3 :=
  insert 0 (Finset.univ.image (fun a : Fin 3 => -ez a))

private def dipoleExtensionFactor : ℝ :=
  1 + 48 * (dipoleZeroSites.card : ℝ)

private lemma dipoleExtensionFactor_pos :
    0 < dipoleExtensionFactor := by
  unfold dipoleExtensionFactor
  positivity

private lemma dipoleExtension_energy (u : Z3 → ℂ)
    (hu : u.support.Finite) :
    dipoleFullEnergy (dipoleExtension u) ≤
      dipoleExtensionFactor * dipoleFreeEnergy u := by
  let e : ℝ := dipoleFreeEnergy u
  let s : Finset Z3 := dipoleZeroSites
  let f : Z3 → ℝ := fun x => if x ∈ s then 48 * e else 0
  have he : 0 ≤ e := dipoleFreeEnergy_nonneg u
  have hnear := dipole_neighbour_distance u hu
  have hf : Summable f := by
    apply summable_of_ne_finset_zero (s := s)
    intro x hx
    simp [f, hx]
  have hfsum : (∑' x, f x) = (s.card : ℝ) * (48 * e) := by
    rw [tsum_eq_sum (s := s) (fun x hx => by simp [f, hx])]
    simp [f]
  have hpoint : ∀ x,
      (∑ a, ‖dipoleExtension u (x + ez a) - dipoleExtension u x‖ ^ 2) ≤
        (∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0) + f x := by
    intro x
    calc
      (∑ a, ‖dipoleExtension u (x + ez a) - dipoleExtension u x‖ ^ 2) ≤
          ∑ a, ((if x ≠ 0 ∧ x + ez a ≠ 0 then
            ‖u (x + ez a) - u x‖ ^ 2 else 0) +
              (if x ∈ s then 16 * e else 0)) := by
        apply Finset.sum_le_sum
        intro a ha
        by_cases h : x ≠ 0 ∧ x + ez a ≠ 0
        · rw [dipoleExtension_eq u (x + ez a) h.2,
            dipoleExtension_eq u x h.1, if_pos h]
          have hn : 0 ≤ if x ∈ s then 16 * e else 0 := by
            split_ifs <;> positivity
          linarith
        · have hor : x = 0 ∨ x + ez a = 0 := by tauto
          have hmem : x ∈ s := by
            rcases hor with hx | hx
            · simp [s, dipoleZeroSites, hx]
            · have hx' : x = -ez a := by
                calc
                  x = (x + ez a) - ez a := by abel
                  _ = -ez a := by rw [hx]; simp
              change x ∈ insert 0
                (Finset.univ.image (fun b : Fin 3 => -ez b))
              apply Finset.mem_insert.mpr
              right
              exact Finset.mem_image.mpr
                ⟨a, Finset.mem_univ _, hx'.symm⟩
          rw [if_neg h, if_pos hmem]
          simp only [zero_add]
          by_cases hx₀ : x = 0
          · subst x
            simpa [dipoleExtension, dipole_ez_ne_zero a, e] using
              (hnear a).1
          · have hxa : x + ez a = 0 := hor.resolve_left hx₀
            have hx' : x = -ez a := by
              calc
                x = (x + ez a) - ez a := by abel
                _ = -ez a := by rw [hxa]; simp
            rw [hx']
            have hn : -ez a ≠ 0 :=
              neg_ne_zero.mpr (dipole_ez_ne_zero a)
            have hrev := (hnear a).2
            rw [norm_sub_rev] at hrev
            simpa [dipoleExtension, hn, e] using hrev
      _ = (∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0) + f x := by
        rw [Finset.sum_add_distrib]
        by_cases hx : x ∈ s <;> simp [f, hx] <;> ring
  have hw := dipoleExtension_support u hu
  have hfull := (dipole_energy_summable (dipoleExtension u) hw).1
  have hfree := (dipole_energy_summable u hu).2
  calc
    dipoleFullEnergy (dipoleExtension u) ≤
        ∑' x, ((∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0) + f x) := by
      have hh : 0 ≤ ∑' x : Z3,
          (((∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then
            ‖u (x + ez a) - u x‖ ^ 2 else 0) + f x) -
              (∑ a, ‖dipoleExtension u (x + ez a) -
                dipoleExtension u x‖ ^ 2)) :=
        tsum_nonneg (fun x => sub_nonneg.mpr (hpoint x))
      rw [(hfree.add hf).tsum_sub hfull] at hh
      exact sub_nonneg.mp hh
    _ = dipoleFreeEnergy u + (s.card : ℝ) * (48 * e) := by
      rw [hfree.tsum_add hf, hfsum]
      rfl
    _ = dipoleExtensionFactor * dipoleFreeEnergy u := by
      dsimp [s, e, dipoleExtensionFactor]
      ring

private lemma dipole_hat_eq_sum (u : Z3 → ℂ)
    (hu : u.support.Finite) (t : TorMom 3) :
    latHat u t =
      ∑ x ∈ hu.toFinset, UnitAddTorus.mFourier (-x) t * u x := by
  unfold latHat
  apply tsum_eq_sum
  intro x hx
  have hux : u x = 0 := by
    by_contra h
    apply hx
    simpa only [Set.Finite.mem_toFinset, Function.mem_support] using h
  simp [hux]

lemma dipole_hat_continuous (u : Z3 → ℂ)
    (hu : u.support.Finite) :
    Continuous (latHat u) := by
  have h : latHat u = fun t : TorMom 3 =>
      ∑ x ∈ hu.toFinset, UnitAddTorus.mFourier (-x) t * u x := by
    funext t
    exact dipole_hat_eq_sum u hu t
  rw [h]
  fun_prop

lemma dipole_continuous_integrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : TorMom 3 → E) (hf : Continuous f) :
    Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  exact isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)

private lemma dipole_vanishes_off (u : Z3 → ℂ)
    (hu : u.support.Finite) {x : Z3} (hx : x ∉ hu.toFinset) :
    u x = 0 := by
  by_contra h
  apply hx
  simpa only [Set.Finite.mem_toFinset, Function.mem_support] using h

private lemma dipole_weighted_summable (u : Z3 → ℂ)
    (hu : u.support.Finite) (F : Z3 → ℂ) :
    Summable (fun x => F x * u x) := by
  apply summable_of_ne_finset_zero (s := hu.toFinset)
  intro x hx
  simp [dipole_vanishes_off u hu hx]

private lemma dipole_norm_summable (u : Z3 → ℂ)
    (hu : u.support.Finite) :
    Summable (fun x => ‖u x‖ ^ 2) := by
  apply summable_of_ne_finset_zero (s := hu.toFinset)
  intro x hx
  simp [dipole_vanishes_off u hu hx]

private lemma dipole_mFourier_pair (x y : Z3) :
    (∫ t : TorMom 3,
      UnitAddTorus.mFourier x t * UnitAddTorus.mFourier (-y) t) =
        if x = y then (1 : ℂ) else 0 := by
  have h := (orthonormal_iff_ite.mp
    (UnitAddTorus.orthonormal_mFourier (d := Fin 3))) y x
  simp only [ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg] at h
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  have htvol : (volume : Measure (TorMom 3)) =
      Measure.pi (fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    change Measure.pi (fun _ : Fin 3 => (volume : Measure UnitAddCircle)) = _
    rw [hvol]
  rw [htvol]
  refine Eq.trans h ?_
  by_cases hxy : x = y
  · subst y
    simp
  · rw [if_neg hxy, if_neg (Ne.symm hxy)]

lemma dipole_fourier_inversion (u : Z3 → ℂ)
    (hu : u.support.Finite) (x : Z3) :
    (∫ t : TorMom 3, UnitAddTorus.mFourier x t * latHat u t) = u x := by
  have hterm (y : Z3) :
      Integrable (fun t : TorMom 3 =>
        (UnitAddTorus.mFourier x t * UnitAddTorus.mFourier (-y) t) * u y) :=
    dipole_continuous_integrable _ (by fun_prop)
  calc
    (∫ t : TorMom 3, UnitAddTorus.mFourier x t * latHat u t) =
        ∫ t : TorMom 3, ∑ y ∈ hu.toFinset,
          (UnitAddTorus.mFourier x t * UnitAddTorus.mFourier (-y) t) * u y := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [dipole_hat_eq_sum u hu t, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = ∑ y ∈ hu.toFinset, ∫ t : TorMom 3,
          (UnitAddTorus.mFourier x t * UnitAddTorus.mFourier (-y) t) * u y :=
      integral_finset_sum _ (fun y hy => hterm y)
    _ = ∑ y ∈ hu.toFinset, (if x = y then (1 : ℂ) else 0) * u y := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [integral_mul_const, dipole_mFourier_pair]
    _ = u x := by
      by_cases hx : x ∈ hu.toFinset
      · simp [hx, eq_comm]
      · have hux := dipole_vanishes_off u hu hx
        simp [hx, hux, eq_comm]

private lemma dipole_conj_mul_re (z : ℂ) :
    (conj z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

lemma dipole_scalar_parseval (u : Z3 → ℂ)
    (hu : u.support.Finite) :
    (∫ t : TorMom 3, ‖latHat u t‖ ^ 2) = ∑' x, ‖u x‖ ^ 2 := by
  have hc := dipole_hat_continuous u hu
  have hconj (t : TorMom 3) :
      conj (latHat u t) =
        ∑ y ∈ hu.toFinset, conj (u y) * UnitAddTorus.mFourier y t := by
    rw [dipole_hat_eq_sum u hu t]
    simp [UnitAddTorus.mFourier_neg, mul_comm]
  have hprod :
      Integrable (fun t : TorMom 3 => conj (latHat u t) * latHat u t) :=
    dipole_continuous_integrable _ (by fun_prop)
  have hterm (y : Z3) :
      Integrable (fun t : TorMom 3 =>
        conj (u y) * (UnitAddTorus.mFourier y t * latHat u t)) :=
    dipole_continuous_integrable _ (by fun_prop)
  have hcomplex :
      (∫ t : TorMom 3, conj (latHat u t) * latHat u t) =
        ∑ y ∈ hu.toFinset, conj (u y) * u y := by
    calc
      (∫ t : TorMom 3, conj (latHat u t) * latHat u t) =
          ∫ t : TorMom 3, ∑ y ∈ hu.toFinset,
            conj (u y) * (UnitAddTorus.mFourier y t * latHat u t) := by
        apply integral_congr_ae
        filter_upwards [] with t
        rw [hconj, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y hy
        ring
      _ = ∑ y ∈ hu.toFinset, ∫ t : TorMom 3,
            conj (u y) * (UnitAddTorus.mFourier y t * latHat u t) :=
        integral_finset_sum _ (fun y hy => hterm y)
      _ = ∑ y ∈ hu.toFinset, conj (u y) * u y := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [integral_const_mul, dipole_fourier_inversion u hu y]
  calc
    (∫ t : TorMom 3, ‖latHat u t‖ ^ 2) =
        ∫ t : TorMom 3, (conj (latHat u t) * latHat u t).re := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact (dipole_conj_mul_re _).symm
    _ = (∫ t : TorMom 3, conj (latHat u t) * latHat u t).re := by
      first
      | exact integral_re hprod
      | exact (integral_re hprod).symm
    _ = (∑ y ∈ hu.toFinset, conj (u y) * u y).re :=
      congrArg Complex.re hcomplex
    _ = ∑ y ∈ hu.toFinset, ‖u y‖ ^ 2 := by
      change Complex.reCLM (∑ y ∈ hu.toFinset, conj (u y) * u y) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro y hy
      exact dipole_conj_mul_re _
    _ = ∑' y, ‖u y‖ ^ 2 := by
      symm
      apply tsum_eq_sum
      intro y hy
      simp [dipole_vanishes_off u hu hy]

private lemma dipole_translate_support (u : Z3 → ℂ)
    (hu : u.support.Finite) (z : Z3) :
    (fun x => u (x + z)).support.Finite := by
  refine (hu.image (fun y : Z3 => y - z)).subset ?_
  intro x hx
  refine ⟨x + z, hx, ?_⟩
  abel

private lemma dipole_difference_support (u : Z3 → ℂ)
    (hu : u.support.Finite) (a : Fin 3) :
    (fun x => u (x + ez a) - u x).support.Finite := by
  refine ((dipole_translate_support u hu (ez a)).union hu).subset ?_
  intro x hx
  change u (x + ez a) - u x ≠ 0 at hx
  change u (x + ez a) ≠ 0 ∨ u x ≠ 0
  by_cases hstep : u (x + ez a) = 0
  · right
    intro hux
    exact hx (by simp [hstep, hux])
  · exact Or.inl hstep

private lemma dipole_hat_translate (u : Z3 → ℂ)
    (hu : u.support.Finite) (z : Z3) (t : TorMom 3) :
    latHat (fun x => u (x + z)) t =
      UnitAddTorus.mFourier z t * latHat u t := by
  unfold latHat
  calc
    (∑' x, UnitAddTorus.mFourier (-x) t * u (x + z)) =
        ∑' y, UnitAddTorus.mFourier (-(y - z)) t * u y := by
      have h := (Equiv.addRight z).tsum_eq
        (fun y : Z3 => UnitAddTorus.mFourier (-(y - z)) t * u y)
      change (∑' x : Z3,
        UnitAddTorus.mFourier (-((x + z) - z)) t * u (x + z)) =
          (∑' y : Z3, UnitAddTorus.mFourier (-(y - z)) t * u y) at h
      simpa only [add_sub_cancel_right] using h
    _ = ∑' y, UnitAddTorus.mFourier z t *
          (UnitAddTorus.mFourier (-y) t * u y) := by
      apply tsum_congr
      intro y
      rw [show -(y - z) = z + -y by abel, UnitAddTorus.mFourier_add]
      ring
    _ = UnitAddTorus.mFourier z t *
          ∑' y, UnitAddTorus.mFourier (-y) t * u y := by
      rw [tsum_mul_left]

private lemma dipole_hat_difference (u : Z3 → ℂ)
    (hu : u.support.Finite) (a : Fin 3) (t : TorMom 3) :
    latHat (fun x => u (x + ez a) - u x) t =
      (UnitAddTorus.mFourier (ez a) t - 1) * latHat u t := by
  calc
    latHat (fun x => u (x + ez a) - u x) t =
        latHat (fun x => u (x + ez a)) t - latHat u t := by
      unfold latHat
      simp_rw [mul_sub]
      exact (dipole_weighted_summable
        (fun x => u (x + ez a)) (dipole_translate_support u hu (ez a))
        (fun x => UnitAddTorus.mFourier (-x) t)).tsum_sub
          (dipole_weighted_summable u hu
            (fun x => UnitAddTorus.mFourier (-x) t))
    _ = (UnitAddTorus.mFourier (ez a) t - 1) * latHat u t := by
      rw [dipole_hat_translate u hu (ez a) t]
      ring

private lemma dipole_full_parseval (u : Z3 → ℂ)
    (hu : u.support.Finite) :
    (∫ t : TorMom 3, ‖latHat u t‖ ^ 2 * latSymbol t) =
      dipoleFullEnergy u := by
  let d : Fin 3 → Z3 → ℂ := fun a x => u (x + ez a) - u x
  have hd : ∀ a, (d a).support.Finite :=
    fun a => dipole_difference_support u hu a
  have hs : ∀ a, Summable (fun x => ‖d a x‖ ^ 2) :=
    fun a => dipole_norm_summable (d a) (hd a)
  have hthree (f : Fin 3 → ℝ) :
      (∑ a, f a) = f 0 + f 1 + f 2 := by
    simp [Fin.sum_univ_succ, add_assoc]
  have hswap :
      dipoleFullEnergy u = ∑ a, ∑' x, ‖d a x‖ ^ 2 := by
    change (∑' x, ∑ a, ‖d a x‖ ^ 2) = _
    simp_rw [hthree]
    rw [((hs 0).add (hs 1)).tsum_add (hs 2),
      (hs 0).tsum_add (hs 1)]
  calc
    (∫ t : TorMom 3, ‖latHat u t‖ ^ 2 * latSymbol t) =
        ∫ t : TorMom 3, ∑ a, ‖latHat (d a) t‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [] with t
      dsimp only [latSymbol]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      change ‖latHat u t‖ ^ 2 *
          ‖UnitAddTorus.mFourier (ez a) t - 1‖ ^ 2 =
        ‖latHat (fun x => u (x + ez a) - u x) t‖ ^ 2
      rw [dipole_hat_difference u hu a t, norm_mul, mul_pow]
      ring
    _ = ∑ a, ∫ t : TorMom 3, ‖latHat (d a) t‖ ^ 2 := by
      apply integral_finset_sum
      intro a ha
      exact dipole_continuous_integrable _
        ((dipole_hat_continuous (d a) (hd a)).norm.pow 2)
    _ = ∑ a, ∑' x, ‖d a x‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro a ha
      exact dipole_scalar_parseval (d a) (hd a)
    _ = dipoleFullEnergy u := hswap.symm

private lemma dipole_symbol_continuous : Continuous latSymbol := by
  unfold latSymbol
  fun_prop

/-- The symbol vanishes only at `t = 0`, a null set. -/
private lemma dipole_symbol_pos_ae : ∀ᵐ t : TorMom 3, 0 < latSymbol t := by
  have hnull : (volume : Measure (TorMom 3)) {t : TorMom 3 | t 0 = 0} = 0 := by
    have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
    have h1 : (volume : Measure UnitAddCircle) {0} = 0 := by
      have h := AddCircle.volume_closedBall (T := (1 : ℝ)) (x := (0 : AddCircle (1 : ℝ))) 0
      simpa using h
    have hs : {t : TorMom 3 | t 0 = 0} =
        Set.univ.pi (fun j : Fin 3 => if j = 0 then ({0} : Set UnitAddCircle) else Set.univ) := by
      ext t
      simp [Set.mem_pi, Fin.forall_fin_succ]
    rw [hs]
    change Measure.pi (fun _ : Fin 3 => (volume : Measure UnitAddCircle)) _ = 0
    rw [Measure.pi_pi]
    apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3))
    simpa using h1
  have hae : ∀ᵐ t : TorMom 3, t 0 ≠ 0 := by
    rw [ae_iff]
    simpa using hnull
  filter_upwards [hae] with t ht
  refine lt_of_le_of_ne (dipole_symbol_nonneg t) (fun h0 => ht ?_)
  have h1 : ‖(UnitAddTorus.mFourier (stepZ 1 0) t : ℂ) - 1‖ ^ 2 ≤ latSymbol t := by
    unfold latSymbol
    exact Finset.single_le_sum
      (f := fun b : Fin 3 => ‖(UnitAddTorus.mFourier (stepZ 1 b) t : ℂ) - 1‖ ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ 0)
  rw [← h0] at h1
  have h2 : (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ) = 1 := by
    have h3 : ‖(UnitAddTorus.mFourier (stepZ 1 0) t : ℂ) - 1‖ = 0 := by
      nlinarith [norm_nonneg ((UnitAddTorus.mFourier (stepZ 1 0) t : ℂ) - 1)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  have h4 : (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ) = fourier 1 (t 0) := by
    simp only [stepZ, Nat.cast_one]
    exact UnitAddTorus.mFourier_single t 0
  rw [h4, fourier_one] at h2
  exact AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
    (Circle.ext (by simpa using h2))

/-- Cauchy–Schwarz with the weight `latSymbol`. -/
private lemma dipole_weighted_cs (m f : TorMom 3 → ℂ) (hm : Continuous m) (hf : Continuous f)
    (hgreen : Integrable (fun t : TorMom 3 => 1 / latSymbol t)) :
    ‖∫ t : TorMom 3, m t * f t‖ ^ 2 ≤
      (∫ t : TorMom 3, ‖m t‖ ^ 2 / latSymbol t) *
        ∫ t : TorMom 3, ‖f t‖ ^ 2 * latSymbol t := by
  have hA : Integrable (fun t : TorMom 3 => ‖m t‖ ^ 2 / latSymbol t) := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := TorMom 3)).exists_bound_of_continuousOn
      (hm.norm.pow 2).continuousOn
    have h := hgreen.bdd_mul (c := C) (hm.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => hC t (Set.mem_univ t))
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    change ‖m t‖ ^ 2 * (1 / latSymbol t) = _
    rw [mul_one_div]
  have hB : Integrable (fun t : TorMom 3 => ‖f t‖ ^ 2 * latSymbol t) :=
    dipole_continuous_integrable _ ((hf.norm.pow 2).mul dipole_symbol_continuous)
  have hI : Integrable (fun t : TorMom 3 => ‖m t * f t‖) :=
    dipole_continuous_integrable _ (hm.mul hf).norm
  have hquad : ∀ x : ℝ,
      0 ≤ (∫ t : TorMom 3, ‖m t‖ ^ 2 / latSymbol t) * (x * x) +
        (-2 * ∫ t : TorMom 3, ‖m t * f t‖) * x +
          ∫ t : TorMom 3, ‖f t‖ ^ 2 * latSymbol t := by
    intro x
    have hpoint : 0 ≤ ∫ t : TorMom 3, ((x * x) * (‖m t‖ ^ 2 / latSymbol t) +
        (-2 * x) * ‖m t * f t‖ + ‖f t‖ ^ 2 * latSymbol t) := by
      apply integral_nonneg_of_ae
      filter_upwards [dipole_symbol_pos_ae] with t ht
      have hne := ne_of_gt ht
      have hid : (x * x) * (‖m t‖ ^ 2 / latSymbol t) + (-2 * x) * ‖m t * f t‖ +
          ‖f t‖ ^ 2 * latSymbol t = (x * ‖m t‖ - ‖f t‖ * latSymbol t) ^ 2 / latSymbol t := by
        rw [norm_mul]
        field_simp
        ring
      change 0 ≤ (x * x) * (‖m t‖ ^ 2 / latSymbol t) + (-2 * x) * ‖m t * f t‖ +
          ‖f t‖ ^ 2 * latSymbol t
      rw [hid]
      positivity
    have h12 : Integrable (fun t : TorMom 3 => (x * x) * (‖m t‖ ^ 2 / latSymbol t) +
        (-2 * x) * ‖m t * f t‖) := (hA.const_mul _).add (hI.const_mul _)
    rw [integral_add h12 hB, integral_add (hA.const_mul _) (hI.const_mul _),
      integral_const_mul, integral_const_mul] at hpoint
    linarith
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  have hnorm : ‖∫ t : TorMom 3, m t * f t‖ ≤ ∫ t : TorMom 3, ‖m t * f t‖ :=
    norm_integral_le_integral_norm _
  have hsq : ‖∫ t : TorMom 3, m t * f t‖ ^ 2 ≤ (∫ t : TorMom 3, ‖m t * f t‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith

lemma dipole_mFourier_norm (x : Z3) (t : TorMom 3) :
    ‖(UnitAddTorus.mFourier x t : ℂ)‖ = 1 := by
  simp [UnitAddTorus.mFourier, norm_prod]

private lemma dipole_mFourier_ez (a : Fin 3) (t : TorMom 3) :
    (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ) = fourier 1 (t a) := by
  simp only [stepZ, Nat.cast_one]
  exact UnitAddTorus.mFourier_single t a

/-- The three directions give the same number `γ`. -/
private lemma dipole_gam_direction (a : Fin 3) :
    (∫ t : TorMom 3, 2 * (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ).im ^ 2 / latSymbol t) = gam := by
  let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 a
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => UnitAddCircle) e
  have hval : ∀ (t : TorMom 3) (j : Fin 3),
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => UnitAddCircle) e t) j = t (e.symm j) := by
    intro t j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, e.symm_apply_apply]
  have h := hmp.integral_comp' (g := fun t : TorMom 3 =>
    2 * (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ).im ^ 2 / latSymbol t)
  rw [← h]
  unfold gam
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  have hsym : latSymbol (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => UnitAddCircle) e t) =
      latSymbol t := by
    unfold latSymbol
    simp_rw [dipole_mFourier_ez, hval]
    exact Equiv.sum_comp e.symm (fun j => ‖(fourier 1 (t j) : ℂ) - 1‖ ^ 2)
  have ha : e.symm a = 0 := by simp [e]
  change 2 * (UnitAddTorus.mFourier (stepZ 1 a)
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => UnitAddCircle) e t) : ℂ).im ^ 2 /
        latSymbol (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => UnitAddCircle) e t) =
    2 * (UnitAddTorus.mFourier (stepZ 1 0) t : ℂ).im ^ 2 / latSymbol t
  rw [hsym, dipole_mFourier_ez, dipole_mFourier_ez, hval, ha]

/-- Cauchy–Schwarz for continuous functions on the torus. -/
lemma dipole_cauchy_schwarz (m f : TorMom 3 → ℂ) (hm : Continuous m) (hf : Continuous f) :
    ‖∫ t : TorMom 3, m t * f t‖ ^ 2 ≤
      (∫ t : TorMom 3, ‖m t‖ ^ 2) * ∫ t : TorMom 3, ‖f t‖ ^ 2 := by
  have hA : Integrable (fun t : TorMom 3 => ‖m t‖ ^ 2) :=
    dipole_continuous_integrable _ (hm.norm.pow 2)
  have hB : Integrable (fun t : TorMom 3 => ‖f t‖ ^ 2) :=
    dipole_continuous_integrable _ (hf.norm.pow 2)
  have hI : Integrable (fun t : TorMom 3 => ‖m t * f t‖) :=
    dipole_continuous_integrable _ (hm.mul hf).norm
  have hquad : ∀ x : ℝ,
      0 ≤ (∫ t : TorMom 3, ‖m t‖ ^ 2) * (x * x) +
        (-2 * ∫ t : TorMom 3, ‖m t * f t‖) * x + ∫ t : TorMom 3, ‖f t‖ ^ 2 := by
    intro x
    have hpoint : 0 ≤ ∫ t : TorMom 3, ((x * x) * ‖m t‖ ^ 2 +
        (-2 * x) * ‖m t * f t‖ + ‖f t‖ ^ 2) := by
      apply integral_nonneg
      intro t
      change 0 ≤ (x * x) * ‖m t‖ ^ 2 + (-2 * x) * ‖m t * f t‖ + ‖f t‖ ^ 2
      rw [norm_mul]
      nlinarith [sq_nonneg (x * ‖m t‖ - ‖f t‖)]
    have h12 : Integrable (fun t : TorMom 3 => (x * x) * ‖m t‖ ^ 2 +
        (-2 * x) * ‖m t * f t‖) := (hA.const_mul _).add (hI.const_mul _)
    rw [integral_add h12 hB, integral_add (hA.const_mul _) (hI.const_mul _),
      integral_const_mul, integral_const_mul] at hpoint
    linarith
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  have hsq : ‖∫ t : TorMom 3, m t * f t‖ ^ 2 ≤ (∫ t : TorMom 3, ‖m t * f t‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
  nlinarith

private lemma dipole_weighted_fourier_bounds
    (f : TorMom 3 → ℂ) (hf : Continuous f)
    (hgreen : Integrable (fun t : TorMom 3 => 1 / latSymbol t)) :
    (∀ x : Z3,
      ‖∫ t : TorMom 3, UnitAddTorus.mFourier x t * f t‖ ^ 2 ≤
        (∫ t : TorMom 3, 1 / latSymbol t) *
          ∫ t : TorMom 3, ‖f t‖ ^ 2 * latSymbol t) ∧
    (∀ a : Fin 3,
      ‖∫ t : TorMom 3,
        (UnitAddTorus.mFourier (ez a) t -
          UnitAddTorus.mFourier (-ez a) t) * f t‖ ^ 2 ≤
        (2 * gam) * ∫ t : TorMom 3, ‖f t‖ ^ 2 * latSymbol t) := by
  constructor
  · intro x
    have h := dipole_weighted_cs (fun t => UnitAddTorus.mFourier x t) f (by fun_prop) hf hgreen
    simpa only [dipole_mFourier_norm, one_pow] using h
  · intro a
    have h := dipole_weighted_cs (fun t => UnitAddTorus.mFourier (ez a) t -
      UnitAddTorus.mFourier (-ez a) t) f (by fun_prop) hf hgreen
    have hm : ∀ t : TorMom 3, ‖(UnitAddTorus.mFourier (ez a) t : ℂ) -
        UnitAddTorus.mFourier (-ez a) t‖ ^ 2 / latSymbol t =
          2 * (2 * (UnitAddTorus.mFourier (stepZ 1 a) t : ℂ).im ^ 2 / latSymbol t) := by
      intro t
      rw [UnitAddTorus.mFourier_neg, Complex.sub_conj, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [hm] at h
    rw [integral_const_mul, dipole_gam_direction a] at h
    exact h

private lemma dipole_fourier_estimates (u : Z3 → ℂ)
    (hu : u.support.Finite)
    (hgreen : Integrable (fun t : TorMom 3 => 1 / latSymbol t)) :
    (∀ x, ‖u x‖ ^ 2 ≤
      (∫ t : TorMom 3, 1 / latSymbol t) * dipoleFullEnergy u) ∧
      (∀ a, ‖u (ez a) - u (-ez a)‖ ^ 2 ≤
        (2 * gam) * dipoleFullEnergy u) := by
  have hc := dipole_hat_continuous u hu
  obtain ⟨hp, hd⟩ :=
    dipole_weighted_fourier_bounds (latHat u) hc hgreen
  constructor
  · intro x
    have h := hp x
    rw [dipole_fourier_inversion u hu x, dipole_full_parseval u hu] at h
    exact h
  · intro a
    have hpos : Integrable (fun t : TorMom 3 =>
        UnitAddTorus.mFourier (ez a) t * latHat u t) :=
      dipole_continuous_integrable _ (by fun_prop)
    have hneg : Integrable (fun t : TorMom 3 =>
        UnitAddTorus.mFourier (-ez a) t * latHat u t) :=
      dipole_continuous_integrable _ (by fun_prop)
    have hD :
        (∫ t : TorMom 3,
          (UnitAddTorus.mFourier (ez a) t -
            UnitAddTorus.mFourier (-ez a) t) * latHat u t) =
          u (ez a) - u (-ez a) := by
      simp_rw [sub_mul]
      rw [integral_sub hpos hneg, dipole_fourier_inversion u hu,
        dipole_fourier_inversion u hu]
    have h := hd a
    rw [hD, dipole_full_parseval u hu] at h
    exact h

private def dipoleReflect (a : Fin 3) (x : Z3) : Z3 :=
  fun j => if j = a then -x j else x j

private lemma dipoleReflect_involutive (a : Fin 3) (x : Z3) :
    dipoleReflect a (dipoleReflect a x) = x := by
  funext j
  by_cases h : j = a <;> simp [dipoleReflect, h]

private lemma dipoleReflect_neg (a : Fin 3) (x : Z3) :
    dipoleReflect a (-x) = -dipoleReflect a x := by
  funext j
  by_cases h : j = a <;> simp [dipoleReflect, h]

private lemma dipoleReflect_ez (a : Fin 3) :
    dipoleReflect a (ez a) = -ez a := by
  funext j
  by_cases h : j = a
  · subst j
    simp [dipoleReflect, ez, stepZ]
  · simp [dipoleReflect, ez, stepZ, h, Ne.symm h]

private lemma dipoleReflect_ez_of_ne (a b : Fin 3)
    (hab : a ≠ b) :
    dipoleReflect b (ez a) = ez a := by
  funext j
  by_cases h : j = b
  · subst j
    simp [dipoleReflect, ez, stepZ, hab, Ne.symm hab]
  · simp [dipoleReflect, h]

private lemma dipole_reflected_support (u : Z3 → ℂ)
    (hu : u.support.Finite) (a : Fin 3) :
    (fun x => u (dipoleReflect a x)).support.Finite := by
  refine (hu.image (dipoleReflect a)).subset ?_
  intro x hx
  exact ⟨dipoleReflect a x, hx, dipoleReflect_involutive a x⟩

private lemma dipole_half_sum_support (u v : Z3 → ℂ)
    (hu : u.support.Finite) (hv : v.support.Finite) (c : ℂ) :
    (fun x => (u x + c * v x) / 2).support.Finite := by
  refine (hu.union hv).subset ?_
  intro x hx
  change (u x + c * v x) / 2 ≠ 0 at hx
  change u x ≠ 0 ∨ v x ≠ 0
  by_cases hux : u x = 0
  · right
    intro hvx
    exact hx (by simp [hux, hvx])
  · exact Or.inl hux

private def dipoleEvenPart (a : Fin 3) (u : Z3 → ℂ) : Z3 → ℂ :=
  fun x => (u x + u (dipoleReflect a x)) / 2

private def dipoleOddPart (a : Fin 3) (u : Z3 → ℂ) : Z3 → ℂ :=
  fun x => (u x - u (dipoleReflect a x)) / 2

private lemma dipoleEvenPart_support (a : Fin 3) (u : Z3 → ℂ)
    (hu : u.support.Finite) :
    (dipoleEvenPart a u).support.Finite := by
  change (fun x => (u x + u (dipoleReflect a x)) / 2).support.Finite
  simpa only [one_mul] using
    dipole_half_sum_support u (fun x => u (dipoleReflect a x))
      hu (dipole_reflected_support u hu a) (1 : ℂ)

private lemma dipoleOddPart_support (a : Fin 3) (u : Z3 → ℂ)
    (hu : u.support.Finite) :
    (dipoleOddPart a u).support.Finite := by
  change (fun x => (u x - u (dipoleReflect a x)) / 2).support.Finite
  simpa only [neg_one_mul, sub_eq_add_neg] using
    dipole_half_sum_support u (fun x => u (dipoleReflect a x))
      hu (dipole_reflected_support u hu a) (-1 : ℂ)

private lemma dipoleEvenPart_ez (u : Z3 → ℂ) (a b : Fin 3)
    (hab : a ≠ b) :
    dipoleEvenPart b u (ez a) = u (ez a) := by
  unfold dipoleEvenPart
  rw [dipoleReflect_ez_of_ne a b hab]
  ring

private lemma dipoleEvenPart_neg_ez (u : Z3 → ℂ) (a b : Fin 3)
    (hab : a ≠ b) :
    dipoleEvenPart b u (-ez a) = u (-ez a) := by
  unfold dipoleEvenPart
  rw [dipoleReflect_neg, dipoleReflect_ez_of_ne a b hab]
  ring

private def dipoleParityPart (u : Z3 → ℂ) (a : Fin 3) : Z3 → ℂ :=
  dipoleOddPart a
    (dipoleEvenPart (a + 1) (dipoleEvenPart (a + 2) u))

private lemma dipoleParityPart_support (u : Z3 → ℂ)
    (hu : u.support.Finite) (a : Fin 3) :
    (dipoleParityPart u a).support.Finite := by
  unfold dipoleParityPart
  apply dipoleOddPart_support
  apply dipoleEvenPart_support
  exact dipoleEvenPart_support _ u hu

private lemma dipoleParityPart_difference (u : Z3 → ℂ) (a : Fin 3) :
    dipoleParityPart u a (ez a) - dipoleParityPart u a (-ez a) =
      u (ez a) - u (-ez a) := by
  have h₁ : a ≠ a + 1 := by
    fin_cases a <;> decide
  have h₂ : a ≠ a + 2 := by
    fin_cases a <;> decide
  let w : Z3 → ℂ :=
    dipoleEvenPart (a + 1) (dipoleEvenPart (a + 2) u)
  have hp : w (ez a) = u (ez a) := by
    dsimp only [w]
    rw [dipoleEvenPart_ez _ a (a + 1) h₁,
      dipoleEvenPart_ez _ a (a + 2) h₂]
  have hm : w (-ez a) = u (-ez a) := by
    dsimp only [w]
    rw [dipoleEvenPart_neg_ez _ a (a + 1) h₁,
      dipoleEvenPart_neg_ez _ a (a + 2) h₂]
  have hrm : dipoleReflect a (-ez a) = ez a := by
    rw [dipoleReflect_neg, dipoleReflect_ez, neg_neg]
  change (w (ez a) - w (dipoleReflect a (ez a))) / 2 -
      (w (-ez a) - w (dipoleReflect a (-ez a))) / 2 =
        u (ez a) - u (-ez a)
  rw [dipoleReflect_ez, hrm, hp, hm]
  ring

private lemma dipole_sum_three (f : Fin 3 → ℝ) :
    (∑ a, f a) = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma dipole_tsum_three (f : Fin 3 → Z3 → ℝ)
    (hf : ∀ a, Summable (f a)) :
    (∑' x, ∑ a, f a x) = ∑ a, ∑' x, f a x := by
  simp_rw [dipole_sum_three]
  rw [((hf 0).add (hf 1)).tsum_add (hf 2),
    (hf 0).tsum_add (hf 1)]

private lemma dipole_full_free_energy (u : Z3 → ℂ)
    (hu : u.support.Finite) :
    dipoleFullEnergy u = dipoleFreeEnergy u +
      ∑ a, (‖u (ez a) - u 0‖ ^ 2 + ‖u 0 - u (-ez a)‖ ^ 2) := by
  let p : Fin 3 → Z3 → ℝ := fun a x =>
    if x = 0 then ‖u (ez a) - u 0‖ ^ 2 else 0
  let n : Fin 3 → Z3 → ℝ := fun a x =>
    if x = -ez a then ‖u 0 - u (-ez a)‖ ^ 2 else 0
  let b : Fin 3 → Z3 → ℝ := fun a x => p a x + n a x
  have hp : ∀ a, Summable (p a) := by
    intro a
    apply summable_of_ne_finset_zero (s := {0})
    intro x hx
    have hx' : x ≠ 0 := by simpa using hx
    simp [p, hx']
  have hn : ∀ a, Summable (n a) := by
    intro a
    apply summable_of_ne_finset_zero (s := {-ez a})
    intro x hx
    have hx' : x ≠ -ez a := by simpa using hx
    simp [n, hx']
  have hb : ∀ a, Summable (b a) :=
    fun a => (hp a).add (hn a)
  have hbtotal : Summable (fun x => ∑ a, b a x) := by
    simpa only [dipole_sum_three] using
      ((hb 0).add (hb 1)).add (hb 2)
  have hbsum :
      (∑' x, ∑ a, b a x) =
        ∑ a, (‖u (ez a) - u 0‖ ^ 2 + ‖u 0 - u (-ez a)‖ ^ 2) := by
    rw [dipole_tsum_three b hb]
    apply Finset.sum_congr rfl
    intro a ha
    change (∑' x, (p a x + n a x)) = _
    rw [(hp a).tsum_add (hn a)]
    simp [p, n]
  have hbond (x : Z3) (a : Fin 3) :
      ‖u (x + ez a) - u x‖ ^ 2 =
        (if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0) + b a x := by
    by_cases hx : x = 0
    · have hneg : (0 : Z3) ≠ -ez a :=
        Ne.symm (neg_ne_zero.mpr (dipole_ez_ne_zero a))
      simp [b, p, n, hx, hneg]
    · by_cases hxa : x + ez a = 0
      · have hx' : x = -ez a := by
          calc
            x = (x + ez a) - ez a := by abel
            _ = -ez a := by rw [hxa]; simp
        simp [b, p, n, hx', dipole_ez_ne_zero a]
      · have hx' : x ≠ -ez a := by
          intro h
          apply hxa
          rw [h]
          simp
        simp [b, p, n, hx, hxa, hx']
  have hpoint (x : Z3) :
      (∑ a, ‖u (x + ez a) - u x‖ ^ 2) =
        (∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0) + ∑ a, b a x := by
    calc
      _ = ∑ a, ((if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0) + b a x) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact hbond x a
      _ = _ := Finset.sum_add_distrib
  have hfree := (dipole_energy_summable u hu).2
  calc
    dipoleFullEnergy u =
        ∑' x, ((∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0) + ∑ a, b a x) := by
      exact tsum_congr hpoint
    _ = (∑' x, ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0) +
        ∑' x, ∑ a, b a x := hfree.tsum_add hbtotal
    _ = _ := by
      rw [hbsum]
      rfl

private lemma dipoleReflect_zero (a : Fin 3) :
    dipoleReflect a 0 = 0 := by
  funext j
  simp [dipoleReflect]

private lemma dipoleReflect_comm (a b : Fin 3) (x : Z3) :
    dipoleReflect a (dipoleReflect b x) =
      dipoleReflect b (dipoleReflect a x) := by
  funext j
  dsimp only [dipoleReflect]
  split_ifs <;> simp_all

private lemma dipoleEvenPart_comm (a b : Fin 3) (u : Z3 → ℂ) :
    dipoleEvenPart a (dipoleEvenPart b u) =
      dipoleEvenPart b (dipoleEvenPart a u) := by
  funext x
  dsimp only [dipoleEvenPart]
  rw [dipoleReflect_comm b a x]
  ring

private lemma dipoleOddPart_even_comm (a b : Fin 3) (u : Z3 → ℂ) :
    dipoleOddPart a (dipoleEvenPart b u) =
      dipoleEvenPart b (dipoleOddPart a u) := by
  funext x
  dsimp only [dipoleOddPart, dipoleEvenPart]
  rw [dipoleReflect_comm b a x]
  ring

private lemma dipoleReflect_add (a : Fin 3) (x y : Z3) :
    dipoleReflect a (x + y) =
      dipoleReflect a x + dipoleReflect a y := by
  funext j
  by_cases h : j = a
  · simp only [dipoleReflect, h, Pi.add_apply, if_true]
    ring
  · simp [dipoleReflect, h]

private lemma dipole_free_reflection (a : Fin 3) (u : Z3 → ℂ)
    (hu : u.support.Finite) :
    dipoleFreeEnergy (fun x => u (dipoleReflect a x)) =
      dipoleFreeEnergy u := by
  let r : Z3 → ℂ := fun x => u (dipoleReflect a x)
  let B : (Z3 → ℂ) → Fin 3 → Z3 → ℝ := fun v b x =>
    if x ≠ 0 ∧ x + ez b ≠ 0 then ‖v (x + ez b) - v x‖ ^ 2 else 0
  have hs (v : Z3 → ℂ) (hv : v.support.Finite) (b : Fin 3) :
      Summable (B v b) := by
    have hvd := dipole_difference_support v hv b
    apply summable_of_ne_finset_zero (s := hvd.toFinset)
    intro x hx
    have hz := dipole_vanishes_off
      (fun y => v (y + ez b) - v y) hvd hx
    dsimp only [B]
    rw [hz]
    simp
  have hr : r.support.Finite := dipole_reflected_support u hu a
  have hR (x : Z3) : dipoleReflect a x = 0 ↔ x = 0 := by
    constructor
    · intro h
      have hh := congrArg (dipoleReflect a) h
      simpa only [dipoleReflect_involutive, dipoleReflect_zero] using hh
    · rintro rfl
      exact dipoleReflect_zero a
  let R : Z3 ≃ Z3 :=
    { toFun := dipoleReflect a
      invFun := dipoleReflect a
      left_inv := dipoleReflect_involutive a
      right_inv := dipoleReflect_involutive a }
  change (∑' x, ∑ b, B r b x) = ∑' x, ∑ b, B u b x
  rw [dipole_tsum_three (B r) (hs r hr),
    dipole_tsum_three (B u) (hs u hu)]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hba : b = a
  · subst b
    have hstep (x : Z3) :
        dipoleReflect a (x + ez a) = dipoleReflect a x - ez a := by
      rw [dipoleReflect_add, dipoleReflect_ez, sub_eq_add_neg]
    have hsub (x : Z3) :
        dipoleReflect a (x - ez a) = dipoleReflect a x + ez a := by
      rw [sub_eq_add_neg, dipoleReflect_add, dipoleReflect_neg,
        dipoleReflect_ez, neg_neg]
    have ht (x : Z3) :
        dipoleReflect a (dipoleReflect a x - ez a) - ez a = x := by
      rw [hsub, dipoleReflect_involutive, add_sub_cancel_right]
    let T : Z3 ≃ Z3 :=
      { toFun := fun x => dipoleReflect a x - ez a
        invFun := fun x => dipoleReflect a x - ez a
        left_inv := ht
        right_inv := ht }
    have hB (x : Z3) :
        B r a x = B u a (dipoleReflect a x - ez a) := by
      have hz₀ :
          dipoleReflect a x - ez a ≠ 0 ↔ x + ez a ≠ 0 := by
        rw [← hstep x]
        exact not_congr (hR (x + ez a))
      have hz₁ :
          dipoleReflect a x - ez a + ez a ≠ 0 ↔ x ≠ 0 := by
        rw [sub_add_cancel]
        exact not_congr (hR x)
      have hi :
          (x ≠ 0 ∧ x + ez a ≠ 0) ↔
            (dipoleReflect a x - ez a ≠ 0 ∧
              dipoleReflect a x - ez a + ez a ≠ 0) := by
        rw [hz₀, hz₁]
        tauto
      dsimp only [B, r]
      by_cases hx : x ≠ 0 ∧ x + ez a ≠ 0
      · rw [if_pos hx, if_pos (hi.mp hx), hstep x,
          sub_add_cancel, norm_sub_rev]
      · rw [if_neg hx, if_neg (fun h => hx (hi.mpr h))]
    calc
      (∑' x, B r a x) =
          ∑' x, B u a (dipoleReflect a x - ez a) := tsum_congr hB
      _ = ∑' x, B u a x := T.tsum_eq (B u a)
  · have hstep (x : Z3) :
        dipoleReflect a (x + ez b) = dipoleReflect a x + ez b := by
      rw [dipoleReflect_add, dipoleReflect_ez_of_ne b a hba]
    have hB (x : Z3) :
        B r b x = B u b (dipoleReflect a x) := by
      have hz₀ : dipoleReflect a x ≠ 0 ↔ x ≠ 0 :=
        not_congr (hR x)
      have hz₁ :
          dipoleReflect a x + ez b ≠ 0 ↔ x + ez b ≠ 0 := by
        rw [← hstep x]
        exact not_congr (hR (x + ez b))
      dsimp only [B, r]
      rw [hstep x]
      simp only [hz₀, hz₁]
    calc
      (∑' x, B r b x) =
          ∑' x, B u b (dipoleReflect a x) := tsum_congr hB
      _ = ∑' x, B u b x := R.tsum_eq (B u b)

private lemma dipole_half_parallelogram (z w : ℂ) :
    ‖(z + w) / 2‖ ^ 2 + ‖(z - w) / 2‖ ^ 2 =
      (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  have hp :
      ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 =
        2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
    first
    | exact parallelogram_law_with_norm ℂ z w
    | exact parallelogram_law_with_norm z w
  norm_num [norm_div] <;> nlinarith [hp]

private lemma dipole_free_even_odd (a : Fin 3) (u : Z3 → ℂ)
    (hu : u.support.Finite) :
    dipoleFreeEnergy (dipoleEvenPart a u) +
      dipoleFreeEnergy (dipoleOddPart a u) =
        dipoleFreeEnergy u := by
  let r : Z3 → ℂ := fun x => u (dipoleReflect a x)
  let B : (Z3 → ℂ) → Z3 → ℝ := fun v x =>
    ∑ b, if x ≠ 0 ∧ x + ez b ≠ 0 then
      ‖v (x + ez b) - v x‖ ^ 2 else 0
  have he := (dipole_energy_summable (dipoleEvenPart a u)
    (dipoleEvenPart_support a u hu)).2
  have ho := (dipole_energy_summable (dipoleOddPart a u)
    (dipoleOddPart_support a u hu)).2
  have hu' := (dipole_energy_summable u hu).2
  have hr' := (dipole_energy_summable r
    (dipole_reflected_support u hu a)).2
  have hpoint (x : Z3) :
      B (dipoleEvenPart a u) x + B (dipoleOddPart a u) x =
        (B u x + B r x) / 2 := by
    dsimp only [B]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases hx : x ≠ 0 ∧ x + ez b ≠ 0
    · simp only [if_pos hx]
      have heq :
          dipoleEvenPart a u (x + ez b) - dipoleEvenPart a u x =
            ((u (x + ez b) - u x) + (r (x + ez b) - r x)) / 2 := by
        dsimp only [dipoleEvenPart, r]
        ring
      have hoq :
          dipoleOddPart a u (x + ez b) - dipoleOddPart a u x =
            ((u (x + ez b) - u x) - (r (x + ez b) - r x)) / 2 := by
        dsimp only [dipoleOddPart, r]
        ring
      rw [heq, hoq]
      exact dipole_half_parallelogram _ _
    · simp only [if_neg hx, zero_add, zero_div]
  change (∑' x, B (dipoleEvenPart a u) x) +
      (∑' x, B (dipoleOddPart a u) x) = ∑' x, B u x
  calc
    _ = ∑' x, (B u x + B r x) / 2 := by
      rw [← he.tsum_add ho]
      exact tsum_congr hpoint
    _ = ((∑' x, B u x) + ∑' x, B r x) / 2 := by
      rw [tsum_div_const, hu'.tsum_add hr']
    _ = ∑' x, B u x := by
      have hi : (∑' x, B r x) = ∑' x, B u x :=
        dipole_free_reflection a u hu
      rw [hi]
      ring

private lemma dipole_even_energy_le (a : Fin 3) (u : Z3 → ℂ)
    (hu : u.support.Finite) :
    dipoleFreeEnergy (dipoleEvenPart a u) ≤ dipoleFreeEnergy u := by
  have h := dipole_free_even_odd a u hu
  have hn := dipoleFreeEnergy_nonneg (dipoleOddPart a u)
  linarith

private lemma dipole_parity_free_energy (u : Z3 → ℂ)
    (hu : u.support.Finite) :
    (∑ a, dipoleFreeEnergy (dipoleParityPart u a)) ≤
      dipoleFreeEnergy u := by
  have hp₀ : dipoleParityPart u 0 =
      dipoleEvenPart 2 (dipoleEvenPart 1 (dipoleOddPart 0 u)) := by
    change dipoleOddPart 0 (dipoleEvenPart 1 (dipoleEvenPart 2 u)) = _
    rw [dipoleOddPart_even_comm, dipoleOddPart_even_comm,
      dipoleEvenPart_comm 1 2]
  have hp₁ : dipoleParityPart u 1 =
      dipoleEvenPart 2 (dipoleOddPart 1 (dipoleEvenPart 0 u)) := by
    change dipoleOddPart 1 (dipoleEvenPart 2 (dipoleEvenPart 0 u)) = _
    rw [dipoleOddPart_even_comm]
  have hp₂ : dipoleParityPart u 2 =
      dipoleOddPart 2 (dipoleEvenPart 1 (dipoleEvenPart 0 u)) := by
    change dipoleOddPart 2 (dipoleEvenPart 0 (dipoleEvenPart 1 u)) = _
    rw [dipoleEvenPart_comm 0 1]
  have he₀ := dipoleEvenPart_support 0 u hu
  have he₁ := dipoleEvenPart_support 1 (dipoleEvenPart 0 u) he₀
  have ho₀ := dipoleOddPart_support 0 u hu
  have heo₀ := dipoleEvenPart_support 1 (dipoleOddPart 0 u) ho₀
  have ho₁ := dipoleOddPart_support 1 (dipoleEvenPart 0 u) he₀
  have hs₀ := dipole_free_even_odd 0 u hu
  have hs₁ := dipole_free_even_odd 1 (dipoleEvenPart 0 u) he₀
  have hs₂ := dipole_free_even_odd 2
    (dipoleEvenPart 1 (dipoleEvenPart 0 u)) he₁
  have h₀ := dipole_even_energy_le 1 (dipoleOddPart 0 u) ho₀
  have h₀' := dipole_even_energy_le 2
    (dipoleEvenPart 1 (dipoleOddPart 0 u)) heo₀
  have h₁ := dipole_even_energy_le 2
    (dipoleOddPart 1 (dipoleEvenPart 0 u)) ho₁
  have hn := dipoleFreeEnergy_nonneg
    (dipoleEvenPart 2 (dipoleEvenPart 1 (dipoleEvenPart 0 u)))
  rw [dipole_sum_three, hp₀, hp₁, hp₂]
  linarith

private lemma dipoleParityPart_zero (u : Z3 → ℂ) (a : Fin 3) :
    dipoleParityPart u a 0 = 0 := by
  let w : Z3 → ℂ :=
    dipoleEvenPart (a + 1) (dipoleEvenPart (a + 2) u)
  change (w 0 - w (dipoleReflect a 0)) / 2 = 0
  rw [dipoleReflect_zero]
  simp

private lemma dipoleParityPart_values (u : Z3 → ℂ) (a : Fin 3) :
    dipoleParityPart u a (ez a) = (u (ez a) - u (-ez a)) / 2 ∧
      dipoleParityPart u a (-ez a) = -((u (ez a) - u (-ez a)) / 2) := by
  have h₁ : a ≠ a + 1 := by
    fin_cases a <;> decide
  have h₂ : a ≠ a + 2 := by
    fin_cases a <;> decide
  let w : Z3 → ℂ :=
    dipoleEvenPart (a + 1) (dipoleEvenPart (a + 2) u)
  have hp : w (ez a) = u (ez a) := by
    dsimp only [w]
    rw [dipoleEvenPart_ez _ a (a + 1) h₁,
      dipoleEvenPart_ez _ a (a + 2) h₂]
  have hm : w (-ez a) = u (-ez a) := by
    dsimp only [w]
    rw [dipoleEvenPart_neg_ez _ a (a + 1) h₁,
      dipoleEvenPart_neg_ez _ a (a + 2) h₂]
  constructor
  · change (w (ez a) - w (dipoleReflect a (ez a))) / 2 = _
    rw [dipoleReflect_ez, hp, hm]
  · change (w (-ez a) - w (dipoleReflect a (-ez a))) / 2 = _
    rw [dipoleReflect_neg, dipoleReflect_ez, neg_neg, hp, hm]
    ring

private lemma dipoleParityPart_other (u : Z3 → ℂ) (a b : Fin 3)
    (hba : b ≠ a) :
    dipoleParityPart u a (ez b) = 0 ∧
      dipoleParityPart u a (-ez b) = 0 := by
  let w : Z3 → ℂ :=
    dipoleEvenPart (a + 1) (dipoleEvenPart (a + 2) u)
  constructor
  · change (w (ez b) - w (dipoleReflect a (ez b))) / 2 = 0
    rw [dipoleReflect_ez_of_ne b a hba]
    simp
  · change (w (-ez b) - w (dipoleReflect a (-ez b))) / 2 = 0
    rw [dipoleReflect_neg, dipoleReflect_ez_of_ne b a hba]
    simp

private lemma dipole_parity_full_free (u : Z3 → ℂ)
    (hu : u.support.Finite) (a : Fin 3) :
    dipoleFullEnergy (dipoleParityPart u a) =
      dipoleFreeEnergy (dipoleParityPart u a) +
        ‖u (ez a) - u (-ez a)‖ ^ 2 / 2 := by
  obtain ⟨hp, hm⟩ := dipoleParityPart_values u a
  have hz := dipoleParityPart_zero u a
  have hboundary :
      (∑ b, (‖dipoleParityPart u a (ez b) - dipoleParityPart u a 0‖ ^ 2 +
        ‖dipoleParityPart u a 0 - dipoleParityPart u a (-ez b)‖ ^ 2)) =
          ‖u (ez a) - u (-ez a)‖ ^ 2 / 2 := by
    calc
      _ = ∑ b : Fin 3,
          if b = a then ‖u (ez a) - u (-ez a)‖ ^ 2 / 2 else 0 := by
        apply Finset.sum_congr rfl
        intro b hb
        by_cases hba : b = a
        · subst b
          rw [if_pos rfl, hz, hp, hm]
          norm_num [norm_div] <;> ring
        · obtain ⟨hpb, hmb⟩ := dipoleParityPart_other u a b hba
          simp [hba, hz, hpb, hmb]
      _ = _ := by simp
  rw [dipole_full_free_energy (dipoleParityPart u a)
    (dipoleParityPart_support u hu a), hboundary]

private lemma dipole_parity_energy (u : Z3 → ℂ)
    (hu : u.support.Finite) :
    (∑ a, dipoleFullEnergy (dipoleParityPart u a)) ≤
      dipoleFreeEnergy u + dipoleSize u / 2 := by
  have hsum :
      (∑ a, ‖u (ez a) - u (-ez a)‖ ^ 2 / 2) =
        dipoleSize u / 2 := by
    simp only [dipoleSize, div_eq_mul_inv, Finset.sum_mul]
  calc
    (∑ a, dipoleFullEnergy (dipoleParityPart u a)) =
        (∑ a, dipoleFreeEnergy (dipoleParityPart u a)) +
          dipoleSize u / 2 := by
      simp_rw [dipole_parity_full_free u hu]
      rw [Finset.sum_add_distrib, hsum]
    _ ≤ dipoleFreeEnergy u + dipoleSize u / 2 := by
      linarith [dipole_parity_free_energy u hu]

private lemma dipole_parity_decomposition (u : Z3 → ℂ)
    (hu : u.support.Finite) :
    ∃ v : Fin 3 → Z3 → ℂ,
      (∀ a, (v a).support.Finite) ∧
      (∀ a, ‖v a (ez a) - v a (-ez a)‖ ^ 2 =
        ‖u (ez a) - u (-ez a)‖ ^ 2) ∧
      (∑ a, dipoleFullEnergy (v a)) ≤
        dipoleFreeEnergy u + dipoleSize u / 2 := by
  refine ⟨dipoleParityPart u, ?_, ?_, dipole_parity_energy u hu⟩
  · intro a
    exact dipoleParityPart_support u hu a
  · intro a
    rw [dipoleParityPart_difference u a]

open Classical in
/-- **Lemma 4.1**, with `γ < 0.2099` inserted: for functions of finite support on `ℤ³` the energy of the bonds that do not
touch `0` is at least `κ₀ ∑_a |u(e_a) - u(-e_a)|²`. -/
theorem lemma_4_1 (u : Z3 → ℂ) (hu : u.support.Finite) :
    kap0 * ∑ a, ‖u (ez a) - u (-ez a)‖ ^ 2 ≤
      ∑' x, ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then ‖u (x + ez a) - u x‖ ^ 2 else 0 := by
  obtain ⟨v, hv, hvD, hvE⟩ := dipole_parity_decomposition u hu
  have hsum : dipoleSize u ≤ (2 * gam) * ∑ a, dipoleFullEnergy (v a) := by
    calc
      dipoleSize u = ∑ a, ‖v a (ez a) - v a (-ez a)‖ ^ 2 := by
        unfold dipoleSize
        apply Finset.sum_congr rfl
        intro a ha
        exact (hvD a).symm
      _ ≤ ∑ a, (2 * gam) * dipoleFullEnergy (v a) := by
        apply Finset.sum_le_sum
        intro a ha
        exact (dipole_fourier_estimates (v a) (hv a) green_integrable).2 a
      _ = (2 * gam) * ∑ a, dipoleFullEnergy (v a) := by
        rw [Finset.mul_sum]
  have hcoef : 0 ≤ 2 * gam := by
    positivity [dipole_gam_nonneg]
  have hbound : dipoleSize u ≤
      (2 * gam) * (dipoleFreeEnergy u + dipoleSize u / 2) :=
    hsum.trans (mul_le_mul_of_nonneg_left hvE hcoef)
  have hnonneg : 0 ≤ dipoleFreeEnergy u + dipoleSize u / 2 :=
    add_nonneg (dipoleFreeEnergy_nonneg u)
      (div_nonneg (dipoleSize_nonneg u) (by norm_num))
  have hg : 2 * gam ≤ (0.4198 : ℝ) := by
    linarith [gamma_lt]
  have hfinal : dipoleSize u ≤
      0.4198 * (dipoleFreeEnergy u + dipoleSize u / 2) :=
    hbound.trans (mul_le_mul_of_nonneg_right hg hnonneg)
  change kap0 * dipoleSize u ≤ dipoleFreeEnergy u
  dsimp only [kap0]
  nlinarith [hfinal]

open Classical in
/-- Sobolev's inequality at the six neighbours of `0`. -/
theorem neighbour_bound : ∃ C : ℝ, 0 < C ∧ ∀ u : Z3 → ℂ, u.support.Finite → ∀ a,
    ‖u (ez a)‖ ^ 2 + ‖u (-ez a)‖ ^ 2 ≤ C * ∑' x, ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then ‖u (x + ez a) - u x‖ ^ 2 else 0 := by
  let G : ℝ := ∫ t : TorMom 3, 1 / latSymbol t
  let K : ℝ := dipoleExtensionFactor
  have hG : 0 ≤ G := by
    apply integral_nonneg
    intro t
    exact div_nonneg (by norm_num) (dipole_symbol_nonneg t)
  have hK : 0 < K := dipoleExtensionFactor_pos
  refine ⟨2 * (G + 1) * K, by positivity, ?_⟩
  intro u hu a
  let w : Z3 → ℂ := dipoleExtension u
  have hw : w.support.Finite := dipoleExtension_support u hu
  have hfourier := dipole_fourier_estimates w hw green_integrable
  have hpos := hfourier.1 (ez a)
  have hneg := hfourier.1 (-ez a)
  have hwp : w (ez a) = u (ez a) :=
    dipoleExtension_eq u (ez a) (dipole_ez_ne_zero a)
  have hwm : w (-ez a) = u (-ez a) :=
    dipoleExtension_eq u (-ez a)
      (neg_ne_zero.mpr (dipole_ez_ne_zero a))
  rw [hwp] at hpos
  rw [hwm] at hneg
  change ‖u (ez a)‖ ^ 2 ≤ G * dipoleFullEnergy w at hpos
  change ‖u (-ez a)‖ ^ 2 ≤ G * dipoleFullEnergy w at hneg
  have hfull : dipoleFullEnergy w ≤ K * dipoleFreeEnergy u :=
    dipoleExtension_energy u hu
  have hweighted : G * dipoleFullEnergy w ≤
      G * (K * dipoleFreeEnergy u) :=
    mul_le_mul_of_nonneg_left hfull hG
  have he : 0 ≤ dipoleFreeEnergy u := dipoleFreeEnergy_nonneg u
  change ‖u (ez a)‖ ^ 2 + ‖u (-ez a)‖ ^ 2 ≤
    (2 * (G + 1) * K) * dipoleFreeEnergy u
  calc
    ‖u (ez a)‖ ^ 2 + ‖u (-ez a)‖ ^ 2 ≤
        2 * (G * dipoleFullEnergy w) := by
      linarith
    _ ≤ 2 * (G * (K * dipoleFreeEnergy u)) :=
      mul_le_mul_of_nonneg_left hweighted (by norm_num)
    _ ≤ (2 * (G + 1) * K) * dipoleFreeEnergy u := by
      nlinarith [mul_nonneg (le_of_lt hK) he]

end HubbardTexture
