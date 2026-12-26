-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Flip.Gamma
public import HubbardPlane.Flip.Defs

/-! # Lemma 4.1: the energy of a function on `ℤ²` without the bonds at the origin -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open MeasureTheory
open HubbardTexture (TorMom latHat)
open UnitAddTorus (mFourier)
open scoped ComplexConjugate

/-- The unit vector `e_a` of `ℤ²`. -/
abbrev ez (a : Fin 2) : Z2 := Pi.single a 1

private lemma dp_stepZ_one (a : Fin 2) : stepZ 1 a = ez a := by
  simp [stepZ]

private def fullEn (u : Z2 → ℂ) : ℝ := ∑' x, ∑ a, ‖u (x + ez a) - u x‖ ^ 2

private def freeEn (u : Z2 → ℂ) : ℝ := ∑' x, ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then ‖u (x + ez a) - u x‖ ^ 2 else 0

private def dipSz (u : Z2 → ℂ) : ℝ := ∑ a, ‖u (ez a) - u (-ez a)‖ ^ 2

private lemma freeEn_nonneg (u : Z2 → ℂ) : 0 ≤ freeEn u := by
  apply tsum_nonneg
  intro x
  apply Finset.sum_nonneg
  intro a ha
  split_ifs <;> positivity

private lemma dipSz_nonneg (u : Z2 → ℂ) : 0 ≤ dipSz u := by
  exact Finset.sum_nonneg fun a ha => sq_nonneg _

private lemma dp_symbol_nonneg (t : TorMom 2) : 0 ≤ latSymbol t := by
  unfold latSymbol
  exact Finset.sum_nonneg fun a ha => sq_nonneg _

private lemma dp_off (u : Z2 → ℂ) (hu : u.support.Finite) {x : Z2} (hx : x ∉ hu.toFinset) : u x = 0 := by
  by_contra h
  apply hx
  simpa only [Set.Finite.mem_toFinset, Function.mem_support] using h

private lemma dp_shift_supp (u : Z2 → ℂ) (hu : u.support.Finite) (z : Z2) :
    (fun x => u (x + z)).support.Finite := by
  refine (hu.image (fun y : Z2 => y - z)).subset ?_
  intro x hx
  exact ⟨x + z, hx, add_sub_cancel_right x z⟩

private lemma dp_diff_supp (u : Z2 → ℂ) (hu : u.support.Finite) (a : Fin 2) :
    (fun x => u (x + ez a) - u x).support.Finite := by
  refine ((dp_shift_supp u hu (ez a)).union hu).subset ?_
  intro x hx
  change u (x + ez a) - u x ≠ 0 at hx
  change u (x + ez a) ≠ 0 ∨ u x ≠ 0
  by_cases hstep : u (x + ez a) = 0
  · right
    intro hux
    exact hx (by simp [hstep, hux])
  · exact Or.inl hstep

private lemma dp_summable (u : Z2 → ℂ) (hu : u.support.Finite) :
    Summable (fun x => ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then ‖u (x + ez a) - u x‖ ^ 2 else 0) := by
  have h (a : Fin 2) := dp_diff_supp u hu a
  apply summable_of_ne_finset_zero (s := (h 0).toFinset ∪ (h 1).toFinset)
  intro x hx
  have h₀ := dp_off _ (h 0) (fun hh => hx (Finset.mem_union_left _ hh))
  have h₁ := dp_off _ (h 1) (fun hh => hx (Finset.mem_union_right _ hh))
  rw [Fin.sum_univ_two, h₀, h₁]
  simp

private lemma dp_ez_ne_zero (a : Fin 2) : ez a ≠ 0 := by
  intro h
  have hc := congrFun h a
  simp [ez] at hc

private lemma dp_hat_eq_sum (u : Z2 → ℂ) (hu : u.support.Finite) (t : TorMom 2) :
    latHat u t = ∑ x ∈ hu.toFinset, mFourier (-x) t * u x := by
  unfold latHat
  apply tsum_eq_sum
  intro x hx
  simp [dp_off u hu hx]

private lemma dp_hat_cont (u : Z2 → ℂ) (hu : u.support.Finite) : Continuous (latHat u) := by
  have h : latHat u = fun t : TorMom 2 => ∑ x ∈ hu.toFinset, mFourier (-x) t * u x := by
    funext t
    exact dp_hat_eq_sum u hu t
  rw [h]
  fun_prop

private lemma dp_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : TorMom 2 → E) (hf : Continuous f) :
    Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  exact isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)

private lemma dp_wsum (u : Z2 → ℂ) (hu : u.support.Finite) (F : Z2 → ℂ) :
    Summable (fun x => F x * u x) := by
  apply summable_of_ne_finset_zero (s := hu.toFinset)
  intro x hx
  simp [dp_off u hu hx]

private lemma dp_nsum (u : Z2 → ℂ) (hu : u.support.Finite) : Summable (fun x => ‖u x‖ ^ 2) := by
  apply summable_of_ne_finset_zero (s := hu.toFinset)
  intro x hx
  simp [dp_off u hu hx]

private lemma dp_mFourier_pair (x y : Z2) :
    (∫ t : TorMom 2, mFourier x t * mFourier (-y) t) = if x = y then (1 : ℂ) else 0 := by
  have h := (orthonormal_iff_ite.mp
    (UnitAddTorus.orthonormal_mFourier (d := Fin 2))) y x
  simp only [ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg] at h
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  have htvol : (volume : Measure (TorMom 2)) =
      Measure.pi (fun _ : Fin 2 => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    change Measure.pi (fun _ : Fin 2 => (volume : Measure UnitAddCircle)) = _
    rw [hvol]
  rw [htvol]
  refine Eq.trans h ?_
  by_cases hxy : x = y
  · subst y
    simp
  · rw [if_neg hxy, if_neg (Ne.symm hxy)]

private lemma dp_inversion (u : Z2 → ℂ) (hu : u.support.Finite) (x : Z2) :
    (∫ t : TorMom 2, mFourier x t * latHat u t) = u x := by
  have hterm (y : Z2) : Integrable (fun t : TorMom 2 =>
        (mFourier x t * mFourier (-y) t) * u y) := dp_int _ (by fun_prop)
  calc
    (∫ t : TorMom 2, mFourier x t * latHat u t) = ∫ t : TorMom 2, ∑ y ∈ hu.toFinset,
          (mFourier x t * mFourier (-y) t) * u y := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [dp_hat_eq_sum u hu t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    _ = ∑ y ∈ hu.toFinset, ∫ t : TorMom 2, (mFourier x t * mFourier (-y) t) * u y :=
      integral_finsetSum _ (fun y hy => hterm y)
    _ = ∑ y ∈ hu.toFinset, (if x = y then (1 : ℂ) else 0) * u y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_mul_const, dp_mFourier_pair]
    _ = u x := by
      by_cases hx : x ∈ hu.toFinset
      · simp [hx, eq_comm]
      · have hux := dp_off u hu hx
        simp [hx, hux, eq_comm]

private lemma dp_conj_mul_re (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma dp_parseval (u : Z2 → ℂ) (hu : u.support.Finite) :
    (∫ t : TorMom 2, ‖latHat u t‖ ^ 2) = ∑' x, ‖u x‖ ^ 2 := by
  have hc := dp_hat_cont u hu
  have hconj (t : TorMom 2) : conj (latHat u t) = ∑ y ∈ hu.toFinset, conj (u y) * mFourier y t := by
    rw [dp_hat_eq_sum u hu t]
    simp [UnitAddTorus.mFourier_neg, mul_comm]
  have hprod : Integrable (fun t : TorMom 2 => conj (latHat u t) * latHat u t) := dp_int _ (by fun_prop)
  have hterm (y : Z2) : Integrable (fun t : TorMom 2 =>
        conj (u y) * (mFourier y t * latHat u t)) := dp_int _ (by fun_prop)
  have hcomplex : (∫ t : TorMom 2, conj (latHat u t) * latHat u t) = ∑ y ∈ hu.toFinset, conj (u y) * u y := by
    calc
      (∫ t : TorMom 2, conj (latHat u t) * latHat u t) = ∫ t : TorMom 2, ∑ y ∈ hu.toFinset,
            conj (u y) * (mFourier y t * latHat u t) := by
        apply integral_congr_ae
        filter_upwards [] with t
        rw [hconj, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      _ = ∑ y ∈ hu.toFinset, ∫ t : TorMom 2, conj (u y) * (mFourier y t * latHat u t) :=
        integral_finsetSum _ (fun y hy => hterm y)
      _ = ∑ y ∈ hu.toFinset, conj (u y) * u y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [integral_const_mul, dp_inversion u hu y]
  calc
    (∫ t : TorMom 2, ‖latHat u t‖ ^ 2) = ∫ t : TorMom 2, (conj (latHat u t) * latHat u t).re := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact (dp_conj_mul_re _).symm
    _ = (∫ t : TorMom 2, conj (latHat u t) * latHat u t).re := by
      first
      | exact integral_re hprod
      | exact (integral_re hprod).symm
    _ = (∑ y ∈ hu.toFinset, conj (u y) * u y).re := congrArg Complex.re hcomplex
    _ = ∑ y ∈ hu.toFinset, ‖u y‖ ^ 2 := by
      change Complex.reCLM (∑ y ∈ hu.toFinset, conj (u y) * u y) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      exact dp_conj_mul_re _
    _ = ∑' y, ‖u y‖ ^ 2 := by
      symm
      apply tsum_eq_sum
      intro y hy
      simp [dp_off u hu hy]

private lemma dp_hat_translate (u : Z2 → ℂ) (hu : u.support.Finite) (z : Z2) (t : TorMom 2) :
    latHat (fun x => u (x + z)) t = mFourier z t * latHat u t := by
  unfold latHat
  calc
    (∑' x, mFourier (-x) t * u (x + z)) = ∑' y, mFourier (-(y - z)) t * u y := by
      have h := (Equiv.addRight z).tsum_eq
        (fun y : Z2 => mFourier (-(y - z)) t * u y)
      change (∑' x : Z2, mFourier (-((x + z) - z)) t * u (x + z)) = (∑' y : Z2, mFourier (-(y - z)) t * u y) at h
      simpa only [add_sub_cancel_right] using h
    _ = ∑' y, mFourier z t * (mFourier (-y) t * u y) := by
      apply tsum_congr
      intro y
      rw [show -(y - z) = z + -y by abel, UnitAddTorus.mFourier_add]
      ring
    _ = mFourier z t * ∑' y, mFourier (-y) t * u y := by
      rw [tsum_mul_left]

private lemma dp_hat_diff (u : Z2 → ℂ) (hu : u.support.Finite) (a : Fin 2) (t : TorMom 2) :
    latHat (fun x => u (x + ez a) - u x) t = (mFourier (ez a) t - 1) * latHat u t := by
  calc
    latHat (fun x => u (x + ez a) - u x) t = latHat (fun x => u (x + ez a)) t - latHat u t := by
      unfold latHat
      simp_rw [mul_sub]
      exact (dp_wsum
        (fun x => u (x + ez a)) (dp_shift_supp u hu (ez a))
        (fun x => mFourier (-x) t)).tsum_sub
          (dp_wsum u hu
            (fun x => mFourier (-x) t))
    _ = (mFourier (ez a) t - 1) * latHat u t := by
      rw [dp_hat_translate u hu (ez a) t]
      ring

private lemma dp_sum_two (f : Fin 2 → ℝ) : (∑ a, f a) = f 0 + f 1 := Fin.sum_univ_two f

private lemma dp_tsum_two (f : Fin 2 → Z2 → ℝ) (hf : ∀ a, Summable (f a)) :
    (∑' x, ∑ a, f a x) = ∑ a, ∑' x, f a x := by
  simp_rw [dp_sum_two]
  rw [(hf 0).tsum_add (hf 1)]

private lemma dp_full_parseval (u : Z2 → ℂ) (hu : u.support.Finite) :
    (∫ t : TorMom 2, ‖latHat u t‖ ^ 2 * latSymbol t) = fullEn u := by
  let d : Fin 2 → Z2 → ℂ := fun a x => u (x + ez a) - u x
  have hd : ∀ a, (d a).support.Finite := fun a => dp_diff_supp u hu a
  have hs : ∀ a, Summable (fun x => ‖d a x‖ ^ 2) := fun a => dp_nsum (d a) (hd a)
  have hswap : fullEn u = ∑ a, ∑' x, ‖d a x‖ ^ 2 := by
    change (∑' x, ∑ a, ‖d a x‖ ^ 2) = _
    exact dp_tsum_two (fun a x => ‖d a x‖ ^ 2) hs
  calc
    (∫ t : TorMom 2, ‖latHat u t‖ ^ 2 * latSymbol t) = ∫ t : TorMom 2, ∑ a, ‖latHat (d a) t‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [] with t
      dsimp only [latSymbol]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change ‖latHat u t‖ ^ 2 * ‖(mFourier (stepZ 1 a) t : ℂ) - 1‖ ^ 2 = ‖latHat (fun x => u (x + ez a) - u x) t‖ ^ 2
      rw [dp_stepZ_one a, dp_hat_diff u hu a t, norm_mul, mul_pow]
      ring
    _ = ∑ a, ∫ t : TorMom 2, ‖latHat (d a) t‖ ^ 2 := by
      apply integral_finsetSum
      intro a ha
      exact dp_int _
        ((dp_hat_cont (d a) (hd a)).norm.pow 2)
    _ = ∑ a, ∑' x, ‖d a x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      exact dp_parseval (d a) (hd a)
    _ = fullEn u := hswap.symm

private lemma dp_symbol_cont : Continuous latSymbol := by
  unfold latSymbol
  fun_prop

private lemma dp_symbol_pos_ae : ∀ᵐ t : TorMom 2, 0 < latSymbol t := by
  have hnull : (volume : Measure (TorMom 2)) {t : TorMom 2 | t 0 = 0} = 0 := by
    have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
    have h1 : (volume : Measure UnitAddCircle) {0} = 0 := by
      have h := AddCircle.volume_closedBall (T := (1 : ℝ)) (x := (0 : AddCircle (1 : ℝ))) 0
      simpa using h
    have hs : {t : TorMom 2 | t 0 = 0} =
        Set.univ.pi (fun j : Fin 2 => if j = 0 then ({0} : Set UnitAddCircle) else Set.univ) := by
      ext t
      first
      | (simp [Set.mem_pi, Fin.forall_fin_succ]; done)
      | (simp only [Set.mem_setOf_eq, Set.mem_pi]
         constructor
         · intro h j _
           by_cases hj : j = 0
           · subst j
             simpa using h
           · simp [hj]
         · intro h
           simpa using h 0 (Set.mem_univ _))
    rw [hs]
    change Measure.pi (fun _ : Fin 2 => (volume : Measure UnitAddCircle)) _ = 0
    rw [Measure.pi_pi]
    apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2))
    simpa using h1
  have hae : ∀ᵐ t : TorMom 2, t 0 ≠ 0 := by
    rw [ae_iff]
    simpa using hnull
  filter_upwards [hae] with t ht
  refine lt_of_le_of_ne (dp_symbol_nonneg t) (fun h0 => ht ?_)
  have h1 : ‖(mFourier (stepZ 1 0) t : ℂ) - 1‖ ^ 2 ≤ latSymbol t := by
    unfold latSymbol
    exact Finset.single_le_sum
      (f := fun b : Fin 2 => ‖(mFourier (stepZ 1 b) t : ℂ) - 1‖ ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ 0)
  rw [← h0] at h1
  have h2 : (mFourier (stepZ 1 0) t : ℂ) = 1 := by
    have h3 : ‖(mFourier (stepZ 1 0) t : ℂ) - 1‖ = 0 := by
      nlinarith [norm_nonneg ((mFourier (stepZ 1 0) t : ℂ) - 1)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  have h4 : (mFourier (stepZ 1 0) t : ℂ) = fourier 1 (t 0) := by
    simp only [stepZ, Nat.cast_one]
    exact UnitAddTorus.mFourier_single t 0
  rw [h4, fourier_one] at h2
  exact AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
    (Circle.ext (by simpa using h2))

private lemma dp_weighted_cs (m f : TorMom 2 → ℂ) (hm : Continuous m) (hf : Continuous f)
    (hA : Integrable (fun t : TorMom 2 => ‖m t‖ ^ 2 / latSymbol t)) :
    ‖∫ t : TorMom 2, m t * f t‖ ^ 2 ≤ (∫ t : TorMom 2, ‖m t‖ ^ 2 / latSymbol t) *
        ∫ t : TorMom 2, ‖f t‖ ^ 2 * latSymbol t := by
  have hB : Integrable (fun t : TorMom 2 => ‖f t‖ ^ 2 * latSymbol t) :=
    dp_int _ ((hf.norm.pow 2).mul dp_symbol_cont)
  have hI : Integrable (fun t : TorMom 2 => ‖m t * f t‖) := dp_int _ (hm.mul hf).norm
  have hquad : ∀ x : ℝ, 0 ≤ (∫ t : TorMom 2, ‖m t‖ ^ 2 / latSymbol t) * (x * x) +
        (-2 * ∫ t : TorMom 2, ‖m t * f t‖) * x + ∫ t : TorMom 2, ‖f t‖ ^ 2 * latSymbol t := by
    intro x
    have hpoint : 0 ≤ ∫ t : TorMom 2, ((x * x) * (‖m t‖ ^ 2 / latSymbol t) +
        (-2 * x) * ‖m t * f t‖ + ‖f t‖ ^ 2 * latSymbol t) := by
      apply integral_nonneg_of_ae
      filter_upwards [dp_symbol_pos_ae] with t ht
      have hne := ne_of_gt ht
      have hid : (x * x) * (‖m t‖ ^ 2 / latSymbol t) + (-2 * x) * ‖m t * f t‖ +
          ‖f t‖ ^ 2 * latSymbol t = (x * ‖m t‖ - ‖f t‖ * latSymbol t) ^ 2 / latSymbol t := by
        rw [norm_mul]
        field_simp
        ring
      change 0 ≤ (x * x) * (‖m t‖ ^ 2 / latSymbol t) + (-2 * x) * ‖m t * f t‖ + ‖f t‖ ^ 2 * latSymbol t
      rw [hid]
      positivity
    have h12 : Integrable (fun t : TorMom 2 => (x * x) * (‖m t‖ ^ 2 / latSymbol t) +
        (-2 * x) * ‖m t * f t‖) := (hA.const_mul _).add (hI.const_mul _)
    rw [integral_add h12 hB, integral_add (hA.const_mul _) (hI.const_mul _),
      integral_const_mul, integral_const_mul] at hpoint
    linarith
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  have hnorm : ‖∫ t : TorMom 2, m t * f t‖ ≤ ∫ t : TorMom 2, ‖m t * f t‖ := norm_integral_le_integral_norm _
  have hsq : ‖∫ t : TorMom 2, m t * f t‖ ^ 2 ≤ (∫ t : TorMom 2, ‖m t * f t‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith

/-- `|u(e_a) - u(-e_a)|² ≤ 2 γ ·` (the energy of `u` on all bonds), for functions of finite support. -/
theorem dipole_full (u : Z2 → ℂ) (hu : u.support.Finite) (a : Fin 2) :
    ‖u (ez a) - u (-ez a)‖ ^ 2 ≤ (2 - 4 / Real.pi) * ∑' x, ∑ b, ‖u (x + ez b) - u x‖ ^ 2 := by
  have hc := dp_hat_cont u hu
  have hdip : ∀ t : TorMom 2, dipSymbol a t = ‖(mFourier (ez a) t : ℂ) - mFourier (-ez a) t‖ ^ 2 := by
    intro t
    unfold dipSymbol
    rw [dp_stepZ_one a]
  obtain ⟨hint, hval⟩ := dipole_energy a
  simp only [hdip] at hint hval
  have h := dp_weighted_cs
    (fun t : TorMom 2 => (mFourier (ez a) t : ℂ) - mFourier (-ez a) t)
    (latHat u) (by fun_prop) hc hint
  have hpos : Integrable (fun t : TorMom 2 => mFourier (ez a) t * latHat u t) := dp_int _ (by fun_prop)
  have hneg : Integrable (fun t : TorMom 2 => mFourier (-ez a) t * latHat u t) := dp_int _ (by fun_prop)
  have hD : (∫ t : TorMom 2, ((mFourier (ez a) t : ℂ) - mFourier (-ez a) t) * latHat u t) = u (ez a) - u (-ez a) := by
    simp_rw [sub_mul]
    rw [integral_sub hpos hneg, dp_inversion u hu, dp_inversion u hu]
  rw [hD, hval, dp_full_parseval u hu] at h
  exact h

/-! ### The parts of a function with given parities -/

private def rfx (a : Fin 2) (x : Z2) : Z2 := fun j => if j = a then -x j else x j

private lemma rfx_inv (a : Fin 2) (x : Z2) : rfx a (rfx a x) = x := by
  funext j
  by_cases h : j = a <;> simp [rfx, h]

private lemma rfx_neg (a : Fin 2) (x : Z2) : rfx a (-x) = -rfx a x := by
  funext j
  by_cases h : j = a <;> simp [rfx, h]

private lemma rfx_ez (a : Fin 2) : rfx a (ez a) = -ez a := by
  funext j
  by_cases h : j = a
  · subst j
    simp [rfx, ez]
  · simp [rfx, ez, h, Ne.symm h]

private lemma rfx_ez_of_ne (a b : Fin 2) (hab : a ≠ b) : rfx b (ez a) = ez a := by
  funext j
  by_cases h : j = b
  · subst j
    simp [rfx, ez, hab, Ne.symm hab]
  · simp [rfx, h]

private lemma dp_rfx_supp (u : Z2 → ℂ) (hu : u.support.Finite) (a : Fin 2) :
    (fun x => u (rfx a x)).support.Finite := by
  refine (hu.image (rfx a)).subset ?_
  intro x hx
  exact ⟨rfx a x, hx, rfx_inv a x⟩

private def evenP (a : Fin 2) (u : Z2 → ℂ) : Z2 → ℂ := fun x => (u x + u (rfx a x)) / 2

private def oddP (a : Fin 2) (u : Z2 → ℂ) : Z2 → ℂ := fun x => (u x - u (rfx a x)) / 2

private lemma evenP_support (a : Fin 2) (u : Z2 → ℂ) (hu : u.support.Finite) :
    (evenP a u).support.Finite := by
  refine (hu.union (dp_rfx_supp u hu a)).subset fun x hx => ?_
  by_contra h
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
  exact hx (by simp [evenP, h.1, h.2])

private lemma oddP_support (a : Fin 2) (u : Z2 → ℂ) (hu : u.support.Finite) :
    (oddP a u).support.Finite := by
  refine (hu.union (dp_rfx_supp u hu a)).subset fun x hx => ?_
  by_contra h
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
  exact hx (by simp [oddP, h.1, h.2])

private lemma evenP_ez (u : Z2 → ℂ) (a b : Fin 2) (hab : a ≠ b) : evenP b u (ez a) = u (ez a) := by
  unfold evenP
  rw [rfx_ez_of_ne a b hab]
  ring

private lemma evenP_neg_ez (u : Z2 → ℂ) (a b : Fin 2) (hab : a ≠ b) : evenP b u (-ez a) = u (-ez a) := by
  unfold evenP
  rw [rfx_neg, rfx_ez_of_ne a b hab]
  ring

/-- The part that is odd in `x_a` and even in the other coordinate. -/
private def parP (u : Z2 → ℂ) (a : Fin 2) : Z2 → ℂ := oddP a (evenP (a + 1) u)

private lemma parP_support (u : Z2 → ℂ) (hu : u.support.Finite) (a : Fin 2) :
    (parP u a).support.Finite := oddP_support _ _ (evenP_support _ u hu)

private lemma dp_full_free (u : Z2 → ℂ) (hu : u.support.Finite) :
    fullEn u = freeEn u + ∑ a, (‖u (ez a) - u 0‖ ^ 2 + ‖u 0 - u (-ez a)‖ ^ 2) := by
  let p : Fin 2 → Z2 → ℝ := fun a x => if x = 0 then ‖u (ez a) - u 0‖ ^ 2 else 0
  let n : Fin 2 → Z2 → ℝ := fun a x => if x = -ez a then ‖u 0 - u (-ez a)‖ ^ 2 else 0
  let b : Fin 2 → Z2 → ℝ := fun a x => p a x + n a x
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
  have hb : ∀ a, Summable (b a) := fun a => (hp a).add (hn a)
  have hbtotal : Summable (fun x => ∑ a, b a x) := by
    simpa only [dp_sum_two] using
      (hb 0).add (hb 1)
  have hbsum : (∑' x, ∑ a, b a x) = ∑ a, (‖u (ez a) - u 0‖ ^ 2 + ‖u 0 - u (-ez a)‖ ^ 2) := by
    rw [dp_tsum_two b hb]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (∑' x, (p a x + n a x)) = _
    rw [(hp a).tsum_add (hn a)]
    simp [p, n]
  have hbond (x : Z2) (a : Fin 2) : ‖u (x + ez a) - u x‖ ^ 2 = (if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0) + b a x := by
    by_cases hx : x = 0
    · have hneg : (0 : Z2) ≠ -ez a := Ne.symm (neg_ne_zero.mpr (dp_ez_ne_zero a))
      simp [b, p, n, hx, hneg]
    · by_cases hxa : x + ez a = 0
      · have hx' : x = -ez a := by
          calc
            x = (x + ez a) - ez a := by abel
            _ = -ez a := by rw [hxa]; simp
        simp [b, p, n, hx', dp_ez_ne_zero a]
      · have hx' : x ≠ -ez a := by
          intro h
          apply hxa
          rw [h]
          simp
        simp [b, p, n, hx, hxa, hx']
  have hpoint (x : Z2) : (∑ a, ‖u (x + ez a) - u x‖ ^ 2) =
      (∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then ‖u (x + ez a) - u x‖ ^ 2 else 0) + ∑ a, b a x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => hbond x a
  have hfree := dp_summable u hu
  calc
    fullEn u = ∑' x, ((∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0) + ∑ a, b a x) := by
      exact tsum_congr hpoint
    _ = (∑' x, ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0) + ∑' x, ∑ a, b a x := hfree.tsum_add hbtotal
    _ = _ := by
      rw [hbsum]
      rfl

private lemma rfx_zero (a : Fin 2) : rfx a 0 = 0 := by
  funext j
  simp [rfx]

private lemma rfx_comm (a b : Fin 2) (x : Z2) : rfx a (rfx b x) = rfx b (rfx a x) := by
  funext j
  dsimp only [rfx]
  split_ifs <;> simp_all

private lemma oddP_even_comm (a b : Fin 2) (u : Z2 → ℂ) : oddP a (evenP b u) = evenP b (oddP a u) := by
  funext x
  dsimp only [oddP, evenP]
  rw [rfx_comm b a x]
  ring

private lemma rfx_add (a : Fin 2) (x y : Z2) : rfx a (x + y) = rfx a x + rfx a y := by
  funext j
  by_cases h : j = a
  · simp only [rfx, h, Pi.add_apply, ite_true]
    ring
  · simp [rfx, h]

private lemma dp_free_rfx (a : Fin 2) (u : Z2 → ℂ) (hu : u.support.Finite) :
    freeEn (fun x => u (rfx a x)) = freeEn u := by
  let r : Z2 → ℂ := fun x => u (rfx a x)
  let B : (Z2 → ℂ) → Fin 2 → Z2 → ℝ := fun v b x => if x ≠ 0 ∧ x + ez b ≠ 0 then ‖v (x + ez b) - v x‖ ^ 2 else 0
  have hs (v : Z2 → ℂ) (hv : v.support.Finite) (b : Fin 2) : Summable (B v b) := by
    have hvd := dp_diff_supp v hv b
    apply summable_of_ne_finset_zero (s := hvd.toFinset)
    intro x hx
    have hz := dp_off
      (fun y => v (y + ez b) - v y) hvd hx
    dsimp only [B]
    rw [hz]
    simp
  have hr : r.support.Finite := dp_rfx_supp u hu a
  have hR (x : Z2) : rfx a x = 0 ↔ x = 0 := by
    constructor
    · intro h
      have hh := congrArg (rfx a) h
      simpa only [rfx_inv, rfx_zero] using hh
    · rintro rfl
      exact rfx_zero a
  let R : Z2 ≃ Z2 := ⟨rfx a, rfx a, rfx_inv a, rfx_inv a⟩
  change (∑' x, ∑ b, B r b x) = ∑' x, ∑ b, B u b x
  rw [dp_tsum_two (B r) (hs r hr), dp_tsum_two (B u) (hs u hu)]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hba : b = a
  · subst b
    have hstep (x : Z2) : rfx a (x + ez a) = rfx a x - ez a := by
      rw [rfx_add, rfx_ez, sub_eq_add_neg]
    have hsub (x : Z2) : rfx a (x - ez a) = rfx a x + ez a := by
      rw [sub_eq_add_neg, rfx_add, rfx_neg, rfx_ez, neg_neg]
    have ht (x : Z2) : rfx a (rfx a x - ez a) - ez a = x := by
      rw [hsub, rfx_inv, add_sub_cancel_right]
    let T : Z2 ≃ Z2 := ⟨fun x => rfx a x - ez a, fun x => rfx a x - ez a, ht, ht⟩
    have hB (x : Z2) : B r a x = B u a (rfx a x - ez a) := by
      have hz₀ : rfx a x - ez a ≠ 0 ↔ x + ez a ≠ 0 := by
        rw [← hstep x]
        exact not_congr (hR (x + ez a))
      have hz₁ : rfx a x - ez a + ez a ≠ 0 ↔ x ≠ 0 := by
        rw [sub_add_cancel]
        exact not_congr (hR x)
      have hi : (x ≠ 0 ∧ x + ez a ≠ 0) ↔ (rfx a x - ez a ≠ 0 ∧ rfx a x - ez a + ez a ≠ 0) := by
        rw [hz₀, hz₁]
        tauto
      dsimp only [B, r]
      by_cases hx : x ≠ 0 ∧ x + ez a ≠ 0
      · rw [if_pos hx, if_pos (hi.mp hx), hstep x, sub_add_cancel, norm_sub_rev]
      · rw [if_neg hx, if_neg (fun h => hx (hi.mpr h))]
    calc
      (∑' x, B r a x) = ∑' x, B u a (rfx a x - ez a) := tsum_congr hB
      _ = ∑' x, B u a x := T.tsum_eq (B u a)
  · have hstep (x : Z2) :
        rfx a (x + ez b) = rfx a x + ez b := by
      rw [rfx_add, rfx_ez_of_ne b a hba]
    have hB (x : Z2) : B r b x = B u b (rfx a x) := by
      have hz₀ : rfx a x ≠ 0 ↔ x ≠ 0 := not_congr (hR x)
      have hz₁ : rfx a x + ez b ≠ 0 ↔ x + ez b ≠ 0 := by
        rw [← hstep x]
        exact not_congr (hR (x + ez b))
      dsimp only [B, r]
      by_cases hx : x ≠ 0 ∧ x + ez b ≠ 0
      · rw [if_pos hx, if_pos ⟨hz₀.mpr hx.1, hz₁.mpr hx.2⟩, hstep x]
      · rw [if_neg hx, if_neg (fun h => hx ⟨hz₀.mp h.1, hz₁.mp h.2⟩)]
    calc
      (∑' x, B r b x) = ∑' x, B u b (rfx a x) := tsum_congr hB
      _ = ∑' x, B u b x := R.tsum_eq (B u b)

private lemma dp_half_para (z w : ℂ) : ‖(z + w) / 2‖ ^ 2 + ‖(z - w) / 2‖ ^ 2 = (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  have hp : ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
    first
    | exact parallelogram_law_with_norm ℂ z w
    | exact parallelogram_law_with_norm z w
  norm_num [norm_div] <;> nlinarith [hp]

private lemma dp_free_even_odd (a : Fin 2) (u : Z2 → ℂ) (hu : u.support.Finite) :
    freeEn (evenP a u) + freeEn (oddP a u) = freeEn u := by
  let r : Z2 → ℂ := fun x => u (rfx a x)
  let B : (Z2 → ℂ) → Z2 → ℝ := fun v x => ∑ b, if x ≠ 0 ∧ x + ez b ≠ 0 then
      ‖v (x + ez b) - v x‖ ^ 2 else 0
  have he := dp_summable (evenP a u) (evenP_support a u hu)
  have ho := dp_summable (oddP a u) (oddP_support a u hu)
  have hu' := dp_summable u hu
  have hr' := dp_summable r (dp_rfx_supp u hu a)
  have hpoint (x : Z2) : B (evenP a u) x + B (oddP a u) x = (B u x + B r x) / 2 := by
    dsimp only [B]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hx : x ≠ 0 ∧ x + ez b ≠ 0
    · simp only [if_pos hx]
      have heq : evenP a u (x + ez b) - evenP a u x = ((u (x + ez b) - u x) + (r (x + ez b) - r x)) / 2 := by
        dsimp only [evenP, r]
        ring
      have hoq : oddP a u (x + ez b) - oddP a u x = ((u (x + ez b) - u x) - (r (x + ez b) - r x)) / 2 := by
        dsimp only [oddP, r]
        ring
      rw [heq, hoq]
      exact dp_half_para _ _
    · simp only [if_neg hx, zero_add, zero_div]
  change (∑' x, B (evenP a u) x) + (∑' x, B (oddP a u) x) = ∑' x, B u x
  calc
    _ = ∑' x, (B u x + B r x) / 2 := by
      rw [← he.tsum_add ho]
      exact tsum_congr hpoint
    _ = ((∑' x, B u x) + ∑' x, B r x) / 2 := by
      rw [tsum_div_const, hu'.tsum_add hr']
    _ = ∑' x, B u x := by
      have hi : (∑' x, B r x) = ∑' x, B u x := dp_free_rfx a u hu
      rw [hi]
      ring

private lemma dp_par_free (u : Z2 → ℂ) (hu : u.support.Finite) : (∑ a, freeEn (parP u a)) ≤ freeEn u := by
  have hp₀ : parP u 0 = evenP 1 (oddP 0 u) := by
    have h : (0 + 1 : Fin 2) = 1 := by decide
    unfold parP
    rw [h, oddP_even_comm]
  have hp₁ : parP u 1 = oddP 1 (evenP 0 u) := by
    have h : (1 + 1 : Fin 2) = 0 := by decide
    unfold parP
    rw [h]
  have hs₀ := dp_free_even_odd 0 u hu
  have hs₁ := dp_free_even_odd 1 (oddP 0 u) (oddP_support 0 u hu)
  have hs₂ := dp_free_even_odd 1 (evenP 0 u) (evenP_support 0 u hu)
  have hn₁ := freeEn_nonneg (oddP 1 (oddP 0 u))
  have hn₂ := freeEn_nonneg (evenP 1 (evenP 0 u))
  rw [dp_sum_two, hp₀, hp₁]
  linarith

private lemma parP_zero (u : Z2 → ℂ) (a : Fin 2) : parP u a 0 = 0 := by
  let w : Z2 → ℂ := evenP (a + 1) u
  change (w 0 - w (rfx a 0)) / 2 = 0
  rw [rfx_zero]
  simp

private lemma parP_values (u : Z2 → ℂ) (a : Fin 2) :
    parP u a (ez a) = (u (ez a) - u (-ez a)) / 2 ∧ parP u a (-ez a) = -((u (ez a) - u (-ez a)) / 2) := by
  have h₁ : a ≠ a + 1 := by
    fin_cases a <;> decide
  let w : Z2 → ℂ := evenP (a + 1) u
  have hp : w (ez a) = u (ez a) := by
    dsimp only [w]
    rw [evenP_ez _ a (a + 1) h₁]
  have hm : w (-ez a) = u (-ez a) := by
    dsimp only [w]
    rw [evenP_neg_ez _ a (a + 1) h₁]
  constructor
  · change (w (ez a) - w (rfx a (ez a))) / 2 = _
    rw [rfx_ez, hp, hm]
  · change (w (-ez a) - w (rfx a (-ez a))) / 2 = _
    rw [rfx_neg, rfx_ez, neg_neg, hp, hm]
    ring

private lemma parP_other (u : Z2 → ℂ) (a b : Fin 2) (hba : b ≠ a) : parP u a (ez b) = 0 ∧ parP u a (-ez b) = 0 := by
  let w : Z2 → ℂ := evenP (a + 1) u
  constructor
  · change (w (ez b) - w (rfx a (ez b))) / 2 = 0
    rw [rfx_ez_of_ne b a hba]
    simp
  · change (w (-ez b) - w (rfx a (-ez b))) / 2 = 0
    rw [rfx_neg, rfx_ez_of_ne b a hba]
    simp

private lemma dp_par_full (u : Z2 → ℂ) (hu : u.support.Finite) (a : Fin 2) :
    fullEn (parP u a) = freeEn (parP u a) + ‖u (ez a) - u (-ez a)‖ ^ 2 / 2 := by
  obtain ⟨hp, hm⟩ := parP_values u a
  have hz := parP_zero u a
  have hboundary : (∑ b, (‖parP u a (ez b) - parP u a 0‖ ^ 2 + ‖parP u a 0 - parP u a (-ez b)‖ ^ 2)) =
          ‖u (ez a) - u (-ez a)‖ ^ 2 / 2 := by
    calc
      _ = ∑ b : Fin 2, if b = a then ‖u (ez a) - u (-ez a)‖ ^ 2 / 2 else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hba : b = a
        · subst b
          rw [if_pos rfl, hz, hp, hm]
          norm_num [norm_div] <;> ring
        · obtain ⟨hpb, hmb⟩ := parP_other u a b hba
          simp [hba, hz, hpb, hmb]
      _ = _ := by simp
  rw [dp_full_free (parP u a)
    (parP_support u hu a), hboundary]

private lemma dp_par_en (u : Z2 → ℂ) (hu : u.support.Finite) :
    (∑ a, fullEn (parP u a)) ≤ freeEn u + dipSz u / 2 := by
  have hsum : (∑ a, ‖u (ez a) - u (-ez a)‖ ^ 2 / 2) = dipSz u / 2 := by
    simp only [dipSz, div_eq_mul_inv, Finset.sum_mul]
  calc
    (∑ a, fullEn (parP u a)) = (∑ a, freeEn (parP u a)) + dipSz u / 2 := by
      simp_rw [dp_par_full u hu]
      rw [Finset.sum_add_distrib, hsum]
    _ ≤ freeEn u + dipSz u / 2 := by
      linarith [dp_par_free u hu]

/-- **Lemma 4.1**, with the lower bound `0.875` for `κ₀ = 1 / (π - 2)`: for functions of finite support on `ℤ²` the energy of the bonds that
do not touch `0` is at least `κ₀ ∑_a |u(e_a) - u(-e_a)|²`. -/
theorem lemma_4_1 (u : Z2 → ℂ) (hu : u.support.Finite) :
    kap0 * ∑ a, ‖u (ez a) - u (-ez a)‖ ^ 2 ≤
      ∑' x, ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then ‖u (x + ez a) - u x‖ ^ 2 else 0 := by
  have hpi : (1.2732 : ℝ) ≤ 4 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d4]
  have hpi' : 4 / Real.pi ≤ 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hcoef : 0 ≤ 2 - 4 / Real.pi := by linarith
  have hg : 2 - 4 / Real.pi ≤ (0.7268 : ℝ) := by linarith
  have hsum : dipSz u ≤ (2 - 4 / Real.pi) * ∑ a, fullEn (parP u a) := by
    unfold dipSz
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    have h := dipole_full (parP u a) (parP_support u hu a) a
    obtain ⟨hp, hm⟩ := parP_values u a
    have hv : parP u a (ez a) - parP u a (-ez a) = u (ez a) - u (-ez a) := by
      rw [hp, hm]
      ring
    rw [hv] at h
    exact h
  have hbound : dipSz u ≤ (2 - 4 / Real.pi) * (freeEn u + dipSz u / 2) :=
    hsum.trans (mul_le_mul_of_nonneg_left (dp_par_en u hu) hcoef)
  have hE := freeEn_nonneg u
  have hS := dipSz_nonneg u
  have hnonneg : 0 ≤ freeEn u + dipSz u / 2 := by linarith
  have hfinal : dipSz u ≤ 0.7268 * (freeEn u + dipSz u / 2) := hbound.trans (mul_le_mul_of_nonneg_right hg hnonneg)
  change kap0 * dipSz u ≤ freeEn u
  dsimp only [kap0]
  linarith

end HubbardPlane
