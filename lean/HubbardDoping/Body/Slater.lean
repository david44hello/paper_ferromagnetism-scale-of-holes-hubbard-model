-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Body.Pauli

/-! # Free fermions: a state with a given one-particle density matrix -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Body

open scoped BigOperators ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V]

private def slaterVacuum : Finset V → ℂ :=
  fun X => if X = ∅ then 1 else 0

private lemma slaterVacuum_support (X : Finset V) (hX : X.card ≠ 0) :
    slaterVacuum X = 0 := by
  have hne : X ≠ ∅ := by
    intro he
    apply hX
    simp [he]
  simp [slaterVacuum, hne]

private lemma slaterVacuum_norm :
    ∑ X : Finset V, ‖slaterVacuum X‖ ^ 2 = 1 := by
  classical
  calc
    ∑ X : Finset V, ‖slaterVacuum X‖ ^ 2 =
        ‖slaterVacuum (∅ : Finset V)‖ ^ 2 := by
      apply Finset.sum_eq_single (∅ : Finset V)
      · intro X _ hX
        simp [slaterVacuum, hX]
      · simp
    _ = 1 := by simp [slaterVacuum]

private lemma slaterVacuum_amp (sg : V → V → ℝ) (Y : Finset V) (x : V) :
    amp sg slaterVacuum Y x = 0 := by
  simp [amp, slaterVacuum]

private def slaterCreate (sg : V → V → ℝ) (ψ : V → ℂ)
    (F : Finset V → ℂ) : Finset V → ℂ :=
  fun X => ∑ x ∈ X,
    ψ x * (((∏ z ∈ X.erase x, sg z x : ℝ) : ℂ) * F (X.erase x))

private lemma slaterCreate_support (sg : V → V → ℝ) (ψ : V → ℂ)
    {h : ℕ} {F : Finset V → ℂ}
    (hF : ∀ X, X.card ≠ h → F X = 0) :
    ∀ X, X.card ≠ h + 1 → slaterCreate sg ψ F X = 0 := by
  intro X hX
  unfold slaterCreate
  apply Finset.sum_eq_zero
  intro x hx
  have herase : (X.erase x).card ≠ h := by
    intro he
    have hc : (X.erase x).card + 1 = X.card :=
      Finset.card_erase_add_one hx
    apply hX
    omega
  simp [hF (X.erase x) herase]

private lemma slater_sign_sq (sg : V → V → ℝ)
    (hsq : ∀ z x, sg z x * sg z x = 1) (Y : Finset V) (x : V) :
    ((∏ z ∈ Y, sg z x : ℝ) : ℂ) *
      ((∏ z ∈ Y, sg z x : ℝ) : ℂ) = 1 := by
  have hr :
      (∏ z ∈ Y, sg z x : ℝ) * (∏ z ∈ Y, sg z x : ℝ) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp [hsq]
  exact_mod_cast hr

private lemma slater_sign_swap (sg : V → V → ℝ)
    (hsq : ∀ z x, sg z x * sg z x = 1)
    (hanti : ∀ z x, z ≠ x → sg x z = -sg z x)
    {Y : Finset V} {x z : V} (hx : x ∉ Y) (hz : z ∈ Y) :
    ((∏ w ∈ Y, sg w x : ℝ) : ℂ) *
        ((∏ w ∈ (insert x Y).erase z, sg w z : ℝ) : ℂ) =
      -(((∏ w ∈ Y.erase z, sg w z : ℝ) : ℂ) *
        ((∏ w ∈ Y.erase z, sg w x : ℝ) : ℂ)) := by
  have hzx : z ≠ x := by
    intro he
    subst z
    exact hx hz
  have he : (insert x Y).erase z = insert x (Y.erase z) := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_insert]
    aesop
  have hxe : x ∉ Y.erase z := by
    intro hm
    exact hx (Finset.mem_of_mem_erase hm)
  have hp :
      (∏ w ∈ Y, sg w x : ℝ) =
        sg z x * ∏ w ∈ Y.erase z, sg w x := by
    calc
      (∏ w ∈ Y, sg w x : ℝ) =
          ∏ w ∈ insert z (Y.erase z), sg w x := by
        rw [Finset.insert_erase hz]
      _ = _ := Finset.prod_insert (by simp)
  have hr :
      (∏ w ∈ Y, sg w x : ℝ) *
          (∏ w ∈ (insert x Y).erase z, sg w z : ℝ) =
        -((∏ w ∈ Y.erase z, sg w z : ℝ) *
          (∏ w ∈ Y.erase z, sg w x : ℝ)) := by
    rw [he, Finset.prod_insert hxe, hp, hanti z x hzx]
    calc
      _ = -((∏ w ∈ Y.erase z, sg w z : ℝ) *
          (∏ w ∈ Y.erase z, sg w x : ℝ)) *
            (sg z x * sg z x) := by ring
      _ = _ := by rw [hsq z x, mul_one]
  exact_mod_cast hr

private lemma slater_amp_sum (sg : V → V → ℝ) (c : V → ℂ)
    (F : V → Finset V → ℂ) (Y : Finset V) (y : V) :
    amp sg (fun X => ∑ x, c x * F x X) Y y =
      ∑ x, c x * amp sg (F x) Y y := by
  by_cases hy : y ∈ Y
  · simp [amp, hy]
  · simp only [amp, if_neg hy, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring

private lemma slater_amp_amp (sg : V → V → ℝ)
    (hanti : ∀ z x, z ≠ x → sg x z = -sg z x)
    (F : Finset V → ℂ) (Y : Finset V) (x y : V) :
    amp sg (fun X => amp sg F X y) Y x =
      -amp sg (fun X => amp sg F X x) Y y := by
  by_cases hx : x ∈ Y
  · simp [amp, hx]
  by_cases hy : y ∈ Y
  · simp [amp, hy]
  by_cases hxy : x = y
  · subst y
    simp [amp, hx]
  simp [amp, hx, hy, hxy, Ne.symm hxy, Finset.prod_insert,
    Finset.insert_comm, hanti x y hxy, smul_eq_mul] <;> ring

private lemma slater_amp_create (sg : V → V → ℝ)
    (hsq : ∀ z x, sg z x * sg z x = 1)
    (hanti : ∀ z x, z ≠ x → sg x z = -sg z x)
    (ψ : V → ℂ) (F : Finset V → ℂ) (Y : Finset V) (x : V) :
    amp sg (slaterCreate sg ψ F) Y x =
      ψ x * F Y - slaterCreate sg ψ (fun X => amp sg F X x) Y := by
  by_cases hx : x ∈ Y
  · have hc :
        slaterCreate sg ψ (fun X => amp sg F X x) Y = ψ x * F Y := by
      unfold slaterCreate
      calc
        (∑ z ∈ Y,
            ψ z * (((∏ w ∈ Y.erase z, sg w z : ℝ) : ℂ) *
              amp sg F (Y.erase z) x)) =
            ψ x * (((∏ w ∈ Y.erase x, sg w x : ℝ) : ℂ) *
              amp sg F (Y.erase x) x) := by
          apply Finset.sum_eq_single x
          · intro z hz hzx
            have hm : x ∈ Y.erase z :=
              Finset.mem_erase.mpr ⟨Ne.symm hzx, hx⟩
            simp [amp, hm]
          · intro hn
            exact (hn hx).elim
        _ = ψ x * F Y := by
          rw [amp, if_neg (show x ∉ Y.erase x from by simp), smul_eq_mul,
            Finset.insert_erase hx]
          calc
            _ = ψ x *
                (((∏ w ∈ Y.erase x, sg w x : ℝ) : ℂ) *
                  ((∏ w ∈ Y.erase x, sg w x : ℝ) : ℂ)) * F Y := by ring
            _ = _ := by
              rw [slater_sign_sq sg hsq]
              ring
    rw [amp, if_pos hx, hc]
    ring
  · have hterm : ∀ z ∈ Y,
        ((∏ w ∈ Y, sg w x : ℝ) : ℂ) *
            (ψ z * (((∏ w ∈ (insert x Y).erase z, sg w z : ℝ) : ℂ) *
              F ((insert x Y).erase z))) =
          -(ψ z * (((∏ w ∈ Y.erase z, sg w z : ℝ) : ℂ) *
            amp sg F (Y.erase z) x)) := by
      intro z hz
      have hxe : x ∉ Y.erase z := by
        intro hm
        exact hx (Finset.mem_of_mem_erase hm)
      have he : (insert x Y).erase z = insert x (Y.erase z) := by
        have hzx : z ≠ x := by
          intro h
          subst z
          exact hx hz
        ext w
        simp only [Finset.mem_erase, Finset.mem_insert]
        aesop
      rw [amp, if_neg hxe, smul_eq_mul]
      calc
        _ = ψ z *
            (((∏ w ∈ Y, sg w x : ℝ) : ℂ) *
              ((∏ w ∈ (insert x Y).erase z, sg w z : ℝ) : ℂ)) *
                F ((insert x Y).erase z) := by ring
        _ = _ := by
          rw [slater_sign_swap sg hsq hanti hx hz, he]
          ring
    have hself : (insert x Y).erase x = Y := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert]
      aesop
    rw [amp, if_neg hx, smul_eq_mul, slaterCreate, Finset.sum_insert hx,
      mul_add, Finset.mul_sum, hself]
    have hd :
        ((∏ w ∈ Y, sg w x : ℝ) : ℂ) *
            (ψ x * (((∏ w ∈ Y, sg w x : ℝ) : ℂ) * F Y)) =
          ψ x * F Y := by
      calc
        _ = ψ x *
            (((∏ w ∈ Y, sg w x : ℝ) : ℂ) *
              ((∏ w ∈ Y, sg w x : ℝ) : ℂ)) * F Y := by ring
        _ = _ := by
          rw [slater_sign_sq sg hsq]
          ring
    rw [hd]
    have hs :
        (∑ z ∈ Y,
          ((∏ w ∈ Y, sg w x : ℝ) : ℂ) *
            (ψ z * (((∏ w ∈ (insert x Y).erase z, sg w z : ℝ) : ℂ) *
              F ((insert x Y).erase z)))) =
          -slaterCreate sg ψ (fun X => amp sg F X x) Y := by
      rw [slaterCreate, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      exact hterm z hz
    rw [hs]
    ring

private def slaterAnnihilate (sg : V → V → ℝ) (ψ : V → ℂ)
    (F : Finset V → ℂ) : Finset V → ℂ :=
  fun Y => ∑ x, conj (ψ x) * amp sg F Y x

private def slaterInner (F G : Finset V → ℂ) : ℂ :=
  ∑ X, conj (F X) * G X

private lemma slater_sum_erase (f : Finset V → V → ℂ) :
    (∑ X : Finset V, ∑ x ∈ X, f (X.erase x) x) =
      ∑ Y : Finset V, ∑ x, if x ∈ Y then 0 else f Y x := by
  classical
  let t : Finset V × V → Finset V × V :=
    fun p => (if p.2 ∈ p.1 then p.1.erase p.2 else insert p.2 p.1, p.2)
  have ht : Function.Involutive t := by
    rintro ⟨X, x⟩
    by_cases hx : x ∈ X
    · simp [t, hx, Finset.insert_erase hx]
    · have he : (insert x X).erase x = X := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_insert]
        aesop
      simp [t, hx, he]
  let e : (Finset V × V) ≃ (Finset V × V) :=
    { toFun := t
      invFun := t
      left_inv := ht
      right_inv := ht }
  calc
    (∑ X : Finset V, ∑ x ∈ X, f (X.erase x) x) =
        ∑ p : Finset V × V,
          if p.2 ∈ p.1 then f (p.1.erase p.2) p.2 else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro X _
      calc
        (∑ x ∈ X, f (X.erase x) x) =
            ∑ x ∈ X, if x ∈ X then f (X.erase x) x else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          simp [hx]
        _ = ∑ x, if x ∈ X then f (X.erase x) x else 0 := by
          apply Finset.sum_subset (Finset.subset_univ X)
          intro x _ hx
          simp [hx]
    _ = ∑ p : Finset V × V,
        if (t p).2 ∈ (t p).1 then 0 else f (t p).1 (t p).2 := by
      apply Finset.sum_congr rfl
      rintro ⟨X, x⟩ _
      by_cases hx : x ∈ X <;> simp [t, hx]
    _ = ∑ p : Finset V × V, if p.2 ∈ p.1 then 0 else f p.1 p.2 := by
      exact Equiv.sum_comp e (fun p => if p.2 ∈ p.1 then 0 else f p.1 p.2)
    _ = ∑ Y : Finset V, ∑ x, if x ∈ Y then 0 else f Y x := by
      rw [Fintype.sum_prod_type]

private lemma slaterCreate_adjoint (sg : V → V → ℝ) (ψ : V → ℂ)
    (F G : Finset V → ℂ) :
    slaterInner (slaterCreate sg ψ F) G =
      slaterInner F (slaterAnnihilate sg ψ G) := by
  unfold slaterInner
  calc
    (∑ X, conj (slaterCreate sg ψ F X) * G X) =
        ∑ X, ∑ x ∈ X,
          conj (ψ x) * ((∏ z ∈ X.erase x, sg z x : ℝ) : ℂ) *
            conj (F (X.erase x)) * G (insert x (X.erase x)) := by
      apply Finset.sum_congr rfl
      intro X _
      simp only [slaterCreate, map_sum, map_mul, Complex.conj_ofReal,
        Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.insert_erase hx]
      ring
    _ = ∑ Y, ∑ x, if x ∈ Y then 0 else
        conj (ψ x) * ((∏ z ∈ Y, sg z x : ℝ) : ℂ) *
          conj (F Y) * G (insert x Y) := by
      exact slater_sum_erase (fun Y x =>
        conj (ψ x) * ((∏ z ∈ Y, sg z x : ℝ) : ℂ) *
          conj (F Y) * G (insert x Y))
    _ = ∑ Y, conj (F Y) * slaterAnnihilate sg ψ G Y := by
      apply Finset.sum_congr rfl
      intro Y _
      unfold slaterAnnihilate
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ Y <;> simp [amp, hx, smul_eq_mul] <;> ring

private lemma slaterInner_conj (F G : Finset V → ℂ) :
    conj (slaterInner F G) = slaterInner G F := by
  unfold slaterInner
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro X _
  simp [mul_comm]

private lemma slaterCreate_adjoint_right (sg : V → V → ℝ) (ψ : V → ℂ)
    (F G : Finset V → ℂ) :
    slaterInner F (slaterCreate sg ψ G) =
      slaterInner (slaterAnnihilate sg ψ F) G := by
  have h := congrArg (fun z : ℂ => conj z)
    (slaterCreate_adjoint sg ψ G F)
  simpa only [slaterInner_conj] using h

private lemma slaterInner_self (F : Finset V → ℂ) :
    slaterInner F F = ((∑ X, ‖F X‖ ^ 2 : ℝ) : ℂ) := by
  unfold slaterInner
  calc
    (∑ X, conj (F X) * F X) =
        ∑ X, ((‖F X‖ ^ 2 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro X _
      rw [← Complex.normSq_eq_norm_sq, mul_comm, Complex.mul_conj]
    _ = _ := by norm_cast

private lemma slaterInner_sub_left (F G H : Finset V → ℂ) :
    slaterInner (fun X => F X - G X) H =
      slaterInner F H - slaterInner G H := by
  simp only [slaterInner, map_sub, sub_mul, Finset.sum_sub_distrib]

private lemma slaterInner_sub_right (F G H : Finset V → ℂ) :
    slaterInner F (fun X => G X - H X) =
      slaterInner F G - slaterInner F H := by
  simp only [slaterInner, mul_sub, Finset.sum_sub_distrib]

private lemma slaterInner_mul_left (a : ℂ) (F G : Finset V → ℂ) :
    slaterInner (fun X => a * F X) G = conj a * slaterInner F G := by
  simp only [slaterInner, map_mul, mul_assoc, Finset.mul_sum]

private lemma slaterInner_mul_right (a : ℂ) (F G : Finset V → ℂ) :
    slaterInner F (fun X => a * G X) = a * slaterInner F G := by
  unfold slaterInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X _
  ring

private lemma slaterAnnihilate_create (sg : V → V → ℝ)
    (hsq : ∀ z x, sg z x * sg z x = 1)
    (hanti : ∀ z x, z ≠ x → sg x z = -sg z x)
    (ψ χ : V → ℂ) (F : Finset V → ℂ) (Y : Finset V) :
    slaterAnnihilate sg χ (slaterCreate sg ψ F) Y =
      (∑ x, conj (χ x) * ψ x) * F Y -
        slaterCreate sg ψ (slaterAnnihilate sg χ F) Y := by
  change (∑ x, conj (χ x) * amp sg (slaterCreate sg ψ F) Y x) = _
  simp_rw [slater_amp_create sg hsq hanti ψ F, mul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  · simp only [slaterCreate, slaterAnnihilate, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z hz
    apply Finset.sum_congr rfl
    intro x _
    ring

private lemma slaterCreate_annihilate (sg : V → V → ℝ)
    (hsq : ∀ z x, sg z x * sg z x = 1)
    (hanti : ∀ z x, z ≠ x → sg x z = -sg z x)
    (ψ : V → ℂ) (F : Finset V → ℂ) (χ : V → ℂ)
    (hχψ : ∑ x, conj (χ x) * ψ x = 0)
    (hχF : ∀ Y, ∑ x, conj (χ x) * amp sg F Y x = 0) :
    ∀ Y, ∑ x, conj (χ x) * amp sg (slaterCreate sg ψ F) Y x = 0 := by
  have hz : slaterAnnihilate sg χ F = (fun _ => 0) := by
    funext Y
    exact hχF Y
  intro Y
  change slaterAnnihilate sg χ (slaterCreate sg ψ F) Y = 0
  rw [slaterAnnihilate_create sg hsq hanti ψ χ F Y, hχψ, hz]
  simp [slaterCreate]

private lemma slaterAnnihilate_create_of_zero (sg : V → V → ℝ)
    (hsq : ∀ z x, sg z x * sg z x = 1)
    (hanti : ∀ z x, z ≠ x → sg x z = -sg z x)
    (ψ : V → ℂ) (F : Finset V → ℂ)
    (hψ : ∑ x, conj (ψ x) * ψ x = 1)
    (hann : ∀ Y, ∑ x, conj (ψ x) * amp sg F Y x = 0) :
    slaterAnnihilate sg ψ (slaterCreate sg ψ F) = F := by
  have hz : slaterAnnihilate sg ψ F = (fun _ => 0) := by
    funext Y
    exact hann Y
  funext Y
  rw [slaterAnnihilate_create sg hsq hanti ψ ψ F Y, hψ, hz]
  simp [slaterCreate]

private lemma slaterAnnihilate_amp (sg : V → V → ℝ)
    (hanti : ∀ z x, z ≠ x → sg x z = -sg z x)
    (ψ : V → ℂ) (F : Finset V → ℂ)
    (hann : ∀ Y, ∑ x, conj (ψ x) * amp sg F Y x = 0) (y : V) :
    slaterAnnihilate sg ψ (fun X => amp sg F X y) = (fun _ => 0) := by
  have hz : slaterAnnihilate sg ψ F = (fun _ => 0) := by
    funext Y
    exact hann Y
  funext Y
  change (∑ x, conj (ψ x) * amp sg (fun X => amp sg F X y) Y x) = 0
  calc
    (∑ x, conj (ψ x) * amp sg (fun X => amp sg F X y) Y x) =
        ∑ x, conj (ψ x) * (-amp sg (fun X => amp sg F X x) Y y) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [slater_amp_amp sg hanti F Y x y]
    _ = -(∑ x, conj (ψ x) * amp sg (fun X => amp sg F X x) Y y) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = -amp sg (slaterAnnihilate sg ψ F) Y y := by
      congr 1
      exact (slater_amp_sum sg (fun x => conj (ψ x))
        (fun x X => amp sg F X x) Y y).symm
    _ = 0 := by
      rw [hz]
      simp [amp]

private lemma slaterCreate_metric (sg : V → V → ℝ)
    (hsq : ∀ z x, sg z x * sg z x = 1)
    (hanti : ∀ z x, z ≠ x → sg x z = -sg z x)
    (ψ : V → ℂ) (F : Finset V → ℂ)
    (hψ : ∑ x, conj (ψ x) * ψ x = 1)
    (hann : ∀ Y, ∑ x, conj (ψ x) * amp sg F Y x = 0)
    (hnorm : ∑ X, ‖F X‖ ^ 2 = 1) :
    (∑ X, ‖slaterCreate sg ψ F X‖ ^ 2 = 1) ∧
      ∀ x y,
        ∑ Y : Finset V,
            conj (amp sg (slaterCreate sg ψ F) Y x) *
              amp sg (slaterCreate sg ψ F) Y y =
          (∑ Y : Finset V, conj (amp sg F Y x) * amp sg F Y y) +
            conj (ψ x) * ψ y := by
  have hz : slaterAnnihilate sg ψ F = (fun _ => 0) := by
    funext Y
    exact hann Y
  have hAC :
      slaterAnnihilate sg ψ (slaterCreate sg ψ F) = F :=
    slaterAnnihilate_create_of_zero sg hsq hanti ψ F hψ hann
  have hinner : slaterInner F F = 1 := by
    simp [slaterInner_self, hnorm]
  have hcreated :
      slaterInner (slaterCreate sg ψ F) (slaterCreate sg ψ F) = 1 := by
    rw [slaterCreate_adjoint, hAC, hinner]
  have hnorm' : ∑ X, ‖slaterCreate sg ψ F X‖ ^ 2 = 1 := by
    have hc :
        ((∑ X, ‖slaterCreate sg ψ F X‖ ^ 2 : ℝ) : ℂ) = 1 := by
      simpa only [slaterInner_self] using hcreated
    exact_mod_cast hc
  refine ⟨hnorm', ?_⟩
  intro x y
  have hAy :
      slaterAnnihilate sg ψ (fun X => amp sg F X y) = (fun _ => 0) :=
    slaterAnnihilate_amp sg hanti ψ F hann y
  have hACy :
      slaterAnnihilate sg ψ
          (slaterCreate sg ψ (fun X => amp sg F X y)) =
        (fun X => amp sg F X y) :=
    slaterAnnihilate_create_of_zero sg hsq hanti ψ
      (fun X => amp sg F X y) hψ (fun Y => congrFun hAy Y)
  have hcrossR :
      slaterInner F (slaterCreate sg ψ (fun X => amp sg F X y)) = 0 := by
    rw [slaterCreate_adjoint_right, hz]
    simp [slaterInner]
  have hcrossL :
      slaterInner (slaterCreate sg ψ (fun X => amp sg F X x)) F = 0 := by
    rw [slaterCreate_adjoint, hz]
    simp [slaterInner]
  have hboth :
      slaterInner
          (slaterCreate sg ψ (fun X => amp sg F X x))
          (slaterCreate sg ψ (fun X => amp sg F X y)) =
        slaterInner (fun X => amp sg F X x) (fun X => amp sg F X y) := by
    rw [slaterCreate_adjoint, hACy]
  have hax :
      (fun Y => amp sg (slaterCreate sg ψ F) Y x) =
        (fun Y => ψ x * F Y -
          slaterCreate sg ψ (fun X => amp sg F X x) Y) := by
    funext Y
    exact slater_amp_create sg hsq hanti ψ F Y x
  have hay :
      (fun Y => amp sg (slaterCreate sg ψ F) Y y) =
        (fun Y => ψ y * F Y -
          slaterCreate sg ψ (fun X => amp sg F X y) Y) := by
    funext Y
    exact slater_amp_create sg hsq hanti ψ F Y y
  change
    slaterInner (fun Y => amp sg (slaterCreate sg ψ F) Y x)
        (fun Y => amp sg (slaterCreate sg ψ F) Y y) =
      slaterInner (fun Y => amp sg F Y x) (fun Y => amp sg F Y y) +
        conj (ψ x) * ψ y
  rw [hax, hay]
  simp only [slaterInner_sub_left, slaterInner_sub_right,
    slaterInner_mul_left, slaterInner_mul_right,
    hinner, hcrossR, hcrossL, hboth]
  ring

private theorem exists_slater_aux (sg : V → V → ℝ)
    (hsq : ∀ z x, sg z x * sg z x = 1)
    (hanti : ∀ z x, z ≠ x → sg x z = -sg z x) :
    ∀ (h : ℕ) (φ : Fin h → V → ℂ),
      (∀ i j, ∑ x, conj (φ i x) * φ j x = if i = j then 1 else 0) →
      ∃ F : Finset V → ℂ,
        (∀ X, X.card ≠ h → F X = 0) ∧
        (∑ X, ‖F X‖ ^ 2 = 1) ∧
        (∀ χ : V → ℂ,
          (∀ i, ∑ x, conj (χ x) * φ i x = 0) →
          ∀ Y, ∑ x, conj (χ x) * amp sg F Y x = 0) ∧
        ∀ x y,
          ∑ Y : Finset V, conj (amp sg F Y x) * amp sg F Y y =
            ∑ i, conj (φ i x) * φ i y := by
  intro h
  induction h with
  | zero =>
      intro φ hφ
      refine ⟨slaterVacuum, ?_, ?_, ?_, ?_⟩
      · intro X hX
        exact slaterVacuum_support X hX
      · exact slaterVacuum_norm
      · intro χ hχ Y
        simp [slaterVacuum_amp]
      · intro x y
        simp [slaterVacuum_amp]
  | succ h ih =>
      intro φ hφ
      let φ₀ : Fin h → V → ℂ := fun i => φ i.castSucc
      let ψ : V → ℂ := φ (Fin.last h)
      have hφ₀ :
          ∀ i j, ∑ x, conj (φ₀ i x) * φ₀ j x =
            if i = j then 1 else 0 := by
        intro i j
        have hinj : i.castSucc = j.castSucc ↔ i = j := by
          constructor
          · intro hij
            apply Fin.ext
            exact congrArg (fun k : Fin (h + 1) => k.val) hij
          · rintro rfl
            rfl
        simpa only [φ₀, hinj] using hφ i.castSucc j.castSucc
      obtain ⟨F, hsupp, hnorm, hann, hdens⟩ := ih φ₀ hφ₀
      have hψ : ∑ x, conj (ψ x) * ψ x = 1 := by
        simpa [ψ] using hφ (Fin.last h) (Fin.last h)
      have hψorth : ∀ i : Fin h, ∑ x, conj (ψ x) * φ₀ i x = 0 := by
        intro i
        have hne : (Fin.last h : Fin (h + 1)) ≠ i.castSucc := by
          intro he
          have hv : h = i.val :=
            congrArg (fun k : Fin (h + 1) => k.val) he
          exact (ne_of_lt i.isLt) hv.symm
        simpa only [ψ, φ₀, if_neg hne] using hφ (Fin.last h) i.castSucc
      obtain ⟨hnorm', hdens'⟩ :=
        slaterCreate_metric sg hsq hanti ψ F hψ (hann ψ hψorth) hnorm
      refine ⟨slaterCreate sg ψ F,
        slaterCreate_support sg ψ hsupp, hnorm', ?_, ?_⟩
      · intro χ hχ Y
        exact slaterCreate_annihilate sg hsq hanti ψ F χ
          (hχ (Fin.last h)) (hann χ (fun i => hχ i.castSucc)) Y
      · intro x y
        rw [hdens' x y, hdens x y]
        simpa only [φ₀, ψ] using
          (Fin.sum_univ_castSucc
            (fun i : Fin (h + 1) => conj (φ i x) * φ i y)).symm

/-- For orthonormal functions `φ i` there is a normalized antisymmetric function of `h` points whose one-particle density
matrix is the projection onto their span (a Slater determinant). -/
theorem exists_slater (sg : V → V → ℝ) (hsq : ∀ z x, sg z x * sg z x = 1) (hanti : ∀ z x, z ≠ x → sg x z = -sg z x)
    (h : ℕ) (φ : Fin h → V → ℂ) (hφ : ∀ i j, ∑ x, conj (φ i x) * φ j x = if i = j then 1 else 0) :
    ∃ F : Finset V → ℂ, (∀ X, X.card ≠ h → F X = 0) ∧ ∑ X, ‖F X‖ ^ 2 = 1 ∧
      ∀ x y, ∑ Y : Finset V, conj (amp sg F Y x) * amp sg F Y y = ∑ i, conj (φ i x) * φ i y := by
  obtain ⟨F, hsupp, hnorm, _, hdens⟩ :=
    exists_slater_aux sg hsq hanti h φ hφ
  exact ⟨F, hsupp, hnorm, hdens⟩

end HubbardDoping.Body
