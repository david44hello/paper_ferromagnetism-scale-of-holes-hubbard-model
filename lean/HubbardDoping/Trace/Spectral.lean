-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Trace.Defs
public import HubbardDoping.Trace.HilbertSchmidt

/-! # Operators with a negative part of finite rank -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Trace

open scoped BigOperators InnerProductSpace ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma complex_inner_self {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] (x : G) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp [inner_self_eq_norm_sq_to_K]

private lemma negPow_one_isPositive
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    (negPow 1 A).IsPositive := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mp
  simp only [negPow, Real.rpow_one]
  refine (cfc_nonneg_iff _ A (by fun_prop) hA).mpr ?_
  intro t ht
  exact le_max_left 0 (-t)

private lemma negative_part_quadratic_identity
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    A * negPow 1 A + negPow 1 A * negPow 1 A = 0 := by
  let b : ℝ → ℝ := fun t => max 0 (-t)
  have hb : Continuous b := by
    dsimp [b]
    fun_prop
  have hid : cfc (fun t : ℝ => t) A = A := by
    exact cfc_id ℝ A
  have hfun :
      (fun t : ℝ => t * b t + b t * b t) = fun _ => 0 := by
    funext t
    dsimp only [b]
    by_cases ht : 0 ≤ t
    · simp only [max_eq_left (neg_nonpos.mpr ht), mul_zero, zero_mul, add_zero]
    · have ht' : 0 ≤ -t := by linarith
      simp only [max_eq_right ht']
      ring
  have hadd :
      cfc (fun t : ℝ => t * b t + b t * b t) A =
        A * cfc b A + cfc b A * cfc b A := by
    rw [cfc_add A (fun t : ℝ => t * b t) (fun t : ℝ => b t * b t)
      (by fun_prop) (by fun_prop)]
    rw [cfc_mul (fun t : ℝ => t) b A (by fun_prop) (by fun_prop)]
    rw [cfc_mul b b A (by fun_prop) (by fun_prop)]
    rw [hid]
  have hzero : cfc (fun t : ℝ => t * b t + b t * b t) A = 0 := by
    rw [hfun]
    simp
  have hresult : A * cfc b A + cfc b A * cfc b A = 0 :=
    hadd.symm.trans hzero
  simpa only [negPow, Real.rpow_one] using hresult

private lemma positive_apply_eq_zero_of_re_inner_eq_zero
    (B : H →L[ℂ] H) (hB : B.IsPositive) (g : H)
    (hg : (⟪g, B g⟫_ℂ).re = 0) :
    B g = 0 := by
  let y : H := B g
  let a : ℝ := ‖y‖ ^ 2
  let c : ℝ := (⟪y, B y⟫_ℂ).re
  have ha : 0 ≤ a := sq_nonneg _
  have hc : 0 ≤ c := hB.re_inner_nonneg_right y
  have hcdef : (⟪y, B y⟫_ℂ).re = c := rfl
  have hcross₁ : (⟪g, B y⟫_ℂ).re = a := by
    rw [← hB.inner_left_eq_inner_right g y]
    change (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2
    rw [complex_inner_self, Complex.ofReal_re]
  have hcross₂ : (⟪y, B g⟫_ℂ).re = a := by
    change (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2
    rw [complex_inner_self, Complex.ofReal_re]
  have hright (u v : H) (t : ℝ) :
      (⟪u, (t : ℂ) • v⟫_ℂ).re = t * (⟪u, v⟫_ℂ).re := by
    simp [inner_smul_right, Complex.mul_re]
  have hleft (u v : H) (t : ℝ) :
      (⟪(t : ℂ) • u, v⟫_ℂ).re = t * (⟪u, v⟫_ℂ).re := by
    simp [inner_smul_left, Complex.mul_re]
  have hpoly (t : ℝ) : 0 ≤ 2 * t * a + t ^ 2 * c := by
    have ht := hB.re_inner_nonneg_right (g + (t : ℂ) • y)
    change 0 ≤ (⟪g + (t : ℂ) • y, B (g + (t : ℂ) • y)⟫_ℂ).re at ht
    simp only [map_add, map_smul, RingHom.id_apply, inner_add_left,
      inner_add_right, Complex.add_re, hright, hleft, hg, hcross₁,
      hcross₂, hcdef] at ht
    nlinarith only [ht]
  have hd : 0 < c + 1 := by linarith
  let s : ℝ := a / (c + 1)
  have hs_nonneg : 0 ≤ s := div_nonneg ha hd.le
  have hs : s * (c + 1) = a := by
    dsimp only [s]
    exact div_mul_cancel₀ a hd.ne'
  have hs_sq : s ^ 2 = 0 := by
    apply le_antisymm
    · have hm := congrArg (fun z : ℝ => s * z) hs
      have hp := hpoly (-s)
      have hn := mul_nonneg ha hs_nonneg
      nlinarith only [hm, hp, hn]
    · exact sq_nonneg s
  have hs0 : s = 0 := (sq_eq_zero_iff).mp hs_sq
  have ha0 : a = 0 := by
    simpa only [hs0, zero_mul] using hs.symm
  change ‖B g‖ ^ 2 = 0 at ha0
  exact norm_eq_zero.mp ((sq_eq_zero_iff).mp ha0)

private lemma negative_part_range_nonneg_form_eq_zero
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (g : H)
    (hg : g ∈ LinearMap.range (negPow 1 A).toLinearMap)
    (hform : 0 ≤ (⟪g, A g⟫_ℂ).re) :
    g = 0 := by
  rcases hg with ⟨x, rfl⟩
  let B : H →L[ℂ] H := negPow 1 A
  have hB : B.IsPositive := negPow_one_isPositive A hA
  change 0 ≤ (⟪B x, A (B x)⟫_ℂ).re at hform
  have hEq : A (B x) + B (B x) = 0 := by
    have he := congrArg (fun T : H →L[ℂ] H => T x)
      (negative_part_quadratic_identity A hA)
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.zero_apply] using he
  have hsum :
      (⟪B x, A (B x)⟫_ℂ).re + (⟪B x, B (B x)⟫_ℂ).re = 0 := by
    rw [← Complex.add_re, ← inner_add_right, hEq]
    simp
  have hbform : (⟪B x, B (B x)⟫_ℂ).re = 0 := by
    apply le_antisymm
    · linarith only [hform, hsum]
    · exact hB.re_inner_nonneg_right (B x)
  have hBB : B (B x) = 0 :=
    positive_apply_eq_zero_of_re_inner_eq_zero B hB (B x) hbform
  have hi := hB.inner_left_eq_inner_right x (B x)
  rw [hBB, inner_zero_right] at hi
  have hn : ‖B x‖ ^ 2 = 0 := by
    simpa only [complex_inner_self, Complex.ofReal_re, Complex.zero_re]
      using congrArg Complex.re hi
  change B x = 0
  exact norm_eq_zero.mp ((sq_eq_zero_iff).mp hn)

private lemma finiteDimensional_negative_part_range
    (A K : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hK : FiniteDimensional ℂ (LinearMap.range K.toLinearMap))
    (hAK : (A + K).IsPositive) :
    FiniteDimensional ℂ (LinearMap.range (negPow 1 A).toLinearMap) := by
  let E : Submodule ℂ H := LinearMap.range (negPow 1 A).toLinearMap
  let L : E →ₗ[ℂ] LinearMap.range K.toLinearMap :=
    { toFun := fun g => ⟨K (g : H), ⟨(g : H), rfl⟩⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact K.map_add (x : H) (y : H)
      map_smul' := by
        intro z x
        apply Subtype.ext
        exact K.map_smul z (x : H) }
  have hker : ∀ g : E, L g = 0 → g = 0 := by
    intro g hg
    have hKg : K (g : H) = 0 :=
      congrArg (fun z : LinearMap.range K.toLinearMap => (z : H)) hg
    have hform : 0 ≤ (⟪(g : H), A (g : H)⟫_ℂ).re := by
      have hp := hAK.re_inner_nonneg_right (g : H)
      change 0 ≤ (⟪(g : H), (A + K) (g : H)⟫_ℂ).re at hp
      simpa only [ContinuousLinearMap.add_apply, hKg, add_zero] using hp
    apply Subtype.ext
    exact negative_part_range_nonneg_form_eq_zero A hA (g : H) g.property hform
  have hinj : Function.Injective L := by
    intro x y hxy
    have hz : L (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hker (x - y) hz)
  letI : FiniteDimensional ℂ (LinearMap.range K.toLinearMap) := hK
  exact FiniteDimensional.of_injective L hinj

/-- The continuous functional calculus acts on an eigenvector by the value at the eigenvalue. -/
private lemma cfcHom_apply_eigenvector
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (nu : spectrum ℝ A) (f : H)
    (hf : A f = ((nu : ℝ) : ℂ) • f) (φ : C(spectrum ℝ A, ℝ)) :
    cfcHom hA φ f = ((φ nu : ℝ) : ℂ) • f := by
  have hidc : cfcHom hA (.restrict (spectrum ℝ A) (.id ℝ)) = A := cfcHom_id hA
  induction φ using ContinuousMap.induction_on_of_compact with
  | const r =>
    have h : cfcHom hA (.const (spectrum ℝ A) r) = algebraMap ℝ (H →L[ℂ] H) r :=
      AlgHomClass.commutes (cfcHom hA) r
    rw [h, Algebra.algebraMap_eq_smul_one]
    simp
  | id =>
    rw [hidc, hf]
    rfl
  | star_id =>
    rw [map_star, hidc, hA.star_eq, hf]
    rfl
  | add g h hg hh =>
    rw [map_add, add_apply, hg, hh, ← add_smul]
    simp
  | mul g h hg hh =>
    rw [map_mul, ContinuousLinearMap.mul_apply, hh, map_smul, hg, smul_smul]
    simp [mul_comm]
  | frequently g hg =>
    have hcl : IsClosed {φ : C(spectrum ℝ A, ℝ) |
        cfcHom hA φ f = ((φ nu : ℝ) : ℂ) • f} := by
      apply isClosed_eq
      · exact (ContinuousLinearMap.apply ℂ H f).continuous.comp (cfcHom_continuous hA)
      · exact (Complex.continuous_ofReal.comp (continuous_eval_const nu)).smul continuous_const
    exact hcl.closure_subset (mem_closure_iff_frequently.mpr hg)

private lemma cfc_apply_eigenvector
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (nu : ℝ) (f : H) (hf0 : f ≠ 0)
    (hf : A f = (nu : ℂ) • f) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    cfc φ A f = ((φ nu : ℝ) : ℂ) • f := by
  have hnu : nu ∈ spectrum ℝ A := by
    rw [spectrum.mem_iff]
    intro hu
    obtain ⟨u, hu⟩ := hu
    have hz : (algebraMap ℝ (H →L[ℂ] H) nu - A) f = 0 := by
      simp [Algebra.algebraMap_eq_smul_one, hf]
    apply hf0
    have h1 : ((↑u⁻¹ : H →L[ℂ] H) * (u : H →L[ℂ] H)) f = f := by
      rw [Units.inv_mul]
      rfl
    rw [← h1, ContinuousLinearMap.mul_apply, hu, hz, map_zero]
  rw [cfc_apply φ A hA hφ.continuousOn]
  exact cfcHom_apply_eigenvector A hA ⟨nu, hnu⟩ f hf _

private lemma continuous_negPow_fun (p : ℝ) (hp : 0 ≤ p) :
    Continuous (fun t : ℝ => (max 0 (-t)) ^ p) :=
  (continuous_const.max continuous_neg).rpow_const fun _ => Or.inr hp

private lemma negPow_isPositive
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (p : ℝ) (hp : 0 ≤ p) :
    (negPow p A).IsPositive := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mp
  refine (cfc_nonneg_iff _ A (continuous_negPow_fun p hp).continuousOn hA).mpr ?_
  intro t ht
  exact Real.rpow_nonneg (le_max_left 0 (-t)) p

private lemma negPow_add
    (A : H →L[ℂ] H) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    negPow (p + q) A = negPow p A * negPow q A := by
  unfold negPow
  rw [← cfc_mul _ _ A (continuous_negPow_fun p hp).continuousOn
    (continuous_negPow_fun q hq).continuousOn]
  congr 1
  funext t
  exact Real.rpow_add_of_nonneg (le_max_left 0 (-t)) hp hq

/-- A vector that is annihilated by the negative part is annihilated by all its positive powers. -/
private lemma negPow_apply_eq_zero
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (g : H) (hg : negPow 1 A g = 0) (n : ℕ) :
    ∀ p : ℝ, 0 < p → 1 ≤ 2 ^ n * p → negPow p A g = 0 := by
  induction n with
  | zero =>
    intro p hp h1
    rw [pow_zero, one_mul] at h1
    have h := negPow_add A (p - 1) 1 (by linarith) zero_le_one
    rw [sub_add_cancel] at h
    rw [h, ContinuousLinearMap.mul_apply, hg, map_zero]
  | succ n ih =>
    intro p hp h1
    have h2 : negPow (p + p) A g = 0 := by
      apply ih (p + p) (by linarith)
      rw [pow_succ] at h1
      linarith
    rw [negPow_add A p p hp.le hp.le, ContinuousLinearMap.mul_apply] at h2
    have hi := (negPow_isPositive A hA p hp.le).inner_left_eq_inner_right g (negPow p A g)
    rw [h2, inner_zero_right, complex_inner_self] at hi
    have hn : ‖negPow p A g‖ ^ 2 = 0 := by exact_mod_cast hi
    exact norm_eq_zero.mp ((sq_eq_zero_iff).mp hn)

private lemma negPow_eq_sum_of_negative_range_eigenbasis
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) {r : ℕ}
    (b : OrthonormalBasis (Fin r) ℂ (LinearMap.range (negPow 1 A).toLinearMap))
    (lam : Fin r → ℝ) (hlam : ∀ k, 0 < lam k)
    (hb : ∀ k, A (b k : H) = -((lam k : ℝ) : ℂ) • (b k : H)) :
    ∀ p : ℝ, 0 < p → ∀ g,
      negPow p A g =
        ∑ k, ((lam k ^ p : ℝ) : ℂ) • ⟪(b k : H), g⟫_ℂ • (b k : H) := by
  classical
  intro p hp g
  have hB : (negPow 1 A).IsPositive := negPow_one_isPositive A hA
  have hbo (i j : Fin r) : ⟪(b i : H), (b j : H)⟫_ℂ = if i = j then 1 else 0 :=
    (orthonormal_iff_ite.mp b.orthonormal) i j
  have heig (k : Fin r) : negPow p A (b k : H) = ((lam k ^ p : ℝ) : ℂ) • (b k : H) := by
    have hne : (b k : H) ≠ 0 := by
      intro h0
      have h1 := hbo k k
      rw [h0, inner_zero_left, if_pos rfl] at h1
      exact zero_ne_one h1
    have h := cfc_apply_eigenvector A hA (-lam k) (b k : H) hne
      (by rw [hb k, Complex.ofReal_neg]) _ (continuous_negPow_fun p hp.le)
    rw [neg_neg, max_eq_right (hlam k).le] at h
    exact h
  let P : H := ∑ k, ⟪(b k : H), g⟫_ℂ • (b k : H)
  -- the rest is orthogonal to the range of the negative part
  have hbP (k : Fin r) : ⟪(b k : H), g - P⟫_ℂ = 0 := by
    have h : ⟪(b k : H), P⟫_ℂ = ⟪(b k : H), g⟫_ℂ := by
      simp only [P, inner_sum, inner_smul_right, hbo, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [inner_sub_right, h, sub_self]
  have horth (e : LinearMap.range (negPow 1 A).toLinearMap) : ⟪(e : H), g - P⟫_ℂ = 0 := by
    have he : (e : H) = ∑ k, b.repr e k • (b k : H) := by
      have h := congrArg (fun z : LinearMap.range (negPow 1 A).toLinearMap => (z : H))
        (b.sum_repr e)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      exact h.symm
    rw [he, sum_inner]
    apply Finset.sum_eq_zero
    intro k _
    rw [inner_smul_left, hbP k, mul_zero]
  have hz : negPow 1 A (g - P) = 0 := by
    have h := horth ⟨negPow 1 A (negPow 1 A (g - P)), ⟨negPow 1 A (g - P), rfl⟩⟩
    change ⟪negPow 1 A (negPow 1 A (g - P)), g - P⟫_ℂ = 0 at h
    rw [hB.inner_left_eq_inner_right, complex_inner_self] at h
    have hn : ‖negPow 1 A (g - P)‖ ^ 2 = 0 := by exact_mod_cast h
    exact norm_eq_zero.mp ((sq_eq_zero_iff).mp hn)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / p) (one_lt_two : (1 : ℝ) < 2)
  have hpz : negPow p A (g - P) = 0 :=
    negPow_apply_eq_zero A hA (g - P) hz n p hp ((div_le_iff₀ hp).mp hn.le)
  rw [map_sub, sub_eq_zero] at hpz
  rw [hpz]
  simp only [P, map_sum, map_smul, heig]
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

private lemma finite_negative_spectral_resolution_of_finite_range
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hfin : FiniteDimensional ℂ (LinearMap.range (negPow 1 A).toLinearMap)) :
    ∃ (r : ℕ) (f : Fin r → H) (lam : Fin r → ℝ), Orthonormal ℂ f ∧ (∀ k, 0 < lam k) ∧
      (∀ k, A (f k) = -((lam k : ℝ) : ℂ) • f k) ∧
      ∀ p : ℝ, 0 < p → ∀ g, negPow p A g = ∑ k, ((lam k ^ p : ℝ) : ℂ) • ⟪f k, g⟫_ℂ • f k := by
  let E : Submodule ℂ H := LinearMap.range (negPow 1 A).toLinearMap
  letI : FiniteDimensional ℂ E := hfin
  have hInv : ∀ g ∈ E, A.toLinearMap g ∈ E := by
    intro g hg
    rcases hg with ⟨x, rfl⟩
    have heq :
        A (negPow 1 A x) + negPow 1 A (negPow 1 A x) = 0 := by
      have he := congrArg (fun S : H →L[ℂ] H => S x)
        (negative_part_quadratic_identity A hA)
      simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.zero_apply] using he
    refine ⟨-(negPow 1 A x), ?_⟩
    change negPow 1 A (-(negPow 1 A x)) = A (negPow 1 A x)
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left heq).symm
  let T : E →ₗ[ℂ] E := A.toLinearMap.restrict hInv
  have hAs : A.toLinearMap.IsSymmetric := by
    first
    | exact hA
    | exact hA.isSymmetric
    | exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp hA
    | simpa only [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] using hA
  have hT : T.IsSymmetric := hAs.restrict_invariant hInv
  let r : ℕ := Module.finrank ℂ E
  let b : OrthonormalBasis (Fin r) ℂ E := hT.eigenvectorBasis rfl
  let nu : Fin r → ℝ := hT.eigenvalues rfl
  have hf : Orthonormal ℂ (fun k : Fin r => (b k : H)) := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (orthonormal_iff_ite.mp b.orthonormal) i j
  have heig (k : Fin r) :
      A (b k : H) = (nu k : ℂ) • (b k : H) := by
    exact congrArg (fun z : E => (z : H))
      (hT.apply_eigenvectorBasis (rfl : Module.finrank ℂ E = r) k)
  have hquad (k : Fin r) :
      (⟪(b k : H), A (b k : H)⟫_ℂ).re = nu k := by
    rw [heig k, inner_smul_right, complex_inner_self]
    simp only [hf.norm_eq_one k, one_pow, Complex.ofReal_one, mul_one,
      Complex.ofReal_re]
  have hnu (k : Fin r) : nu k < 0 := by
    by_contra hk
    have hnonneg : 0 ≤ (⟪(b k : H), A (b k : H)⟫_ℂ).re := by
      rw [hquad k]
      exact le_of_not_gt hk
    have hz : (b k : H) = 0 :=
      negative_part_range_nonneg_form_eq_zero A hA (b k : H) (b k).property hnonneg
    have hone : ‖(b k : H)‖ = 1 := hf.norm_eq_one k
    rw [hz, norm_zero] at hone
    exact zero_ne_one hone
  have hlam (k : Fin r) : 0 < -nu k := neg_pos.mpr (hnu k)
  have heig' (k : Fin r) :
      A (b k : H) = -(((-nu k : ℝ) : ℂ)) • (b k : H) := by
    simpa only [Complex.ofReal_neg, neg_neg] using heig k
  refine ⟨r, (fun k => (b k : H)), (fun k => -nu k), hf, hlam, heig', ?_⟩
  exact negPow_eq_sum_of_negative_range_eigenbasis A hA b
    (fun k => -nu k) hlam heig'

private lemma finite_negative_spectral_resolution
    (A K : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hK : FiniteDimensional ℂ (LinearMap.range K.toLinearMap))
    (hKs : IsSelfAdjoint K) (hAK : (A + K).IsPositive) :
    ∃ (r : ℕ) (f : Fin r → H) (lam : Fin r → ℝ), Orthonormal ℂ f ∧ (∀ k, 0 < lam k) ∧
      (∀ k, A (f k) = -((lam k : ℝ) : ℂ) • f k) ∧
      ∀ p : ℝ, 0 < p → ∀ g, negPow p A g = ∑ k, ((lam k ^ p : ℝ) : ℂ) • ⟪f k, g⟫_ℂ • f k := by
  exact finite_negative_spectral_resolution_of_finite_range A hA
    (finiteDimensional_negative_part_range A K hA hK hAK)

/-- A bounded self-adjoint operator `A ≥ -K` with `K` of finite rank has finitely many negative eigenvalues `-lam k`,
and the powers of its negative part are given by its eigenvectors. -/
theorem negative_part_finite (A K : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hK : FiniteDimensional ℂ (LinearMap.range K.toLinearMap))
    (hKs : IsSelfAdjoint K) (hAK : (A + K).IsPositive) :
    ∃ (r : ℕ) (f : Fin r → H) (lam : Fin r → ℝ), Orthonormal ℂ f ∧ (∀ k, 0 < lam k) ∧
      (∀ k, A (f k) = -((lam k : ℝ) : ℂ) • f k) ∧
      ∀ p : ℝ, 0 < p → ∀ g, negPow p A g = ∑ k, ((lam k ^ p : ℝ) : ℂ) • ⟪f k, g⟫_ℂ • f k := by
  exact finite_negative_spectral_resolution A K hA hK hKs hAK

private lemma negative_part_form_bound
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (g : H) :
    -(⟪g, negPow 1 A g⟫_ℂ).re ≤ (⟪g, A g⟫_ℂ).re := by
  have hpos : 0 ≤ cfc (fun t : ℝ => t + max 0 (-t)) A := by
    refine (cfc_nonneg_iff _ A (by fun_prop) hA).mpr ?_
    intro t ht
    change 0 ≤ t + max 0 (-t)
    have hh : -t ≤ max 0 (-t) := le_max_right _ _
    linarith
  have hsum :
      cfc (fun t : ℝ => t + max 0 (-t)) A = A + negPow 1 A := by
    rw [cfc_add A (fun t : ℝ => t) (fun t : ℝ => max 0 (-t))
      (by fun_prop) (by fun_prop)]
    change cfc (id : ℝ → ℝ) A + cfc (fun t : ℝ => max 0 (-t)) A =
      A + negPow 1 A
    rw [cfc_id ℝ A]
    simp only [negPow, Real.rpow_one]
  rw [hsum] at hpos
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos).re_inner_nonneg_left g
  have hform : 0 ≤ (⟪g, (A + negPow 1 A) g⟫_ℂ).re := by
    change 0 ≤ RCLike.re ⟪g, (A + negPow 1 A) g⟫_ℂ
    rw [inner_re_symm]
    exact hp
  simp only [ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re] at hform
  linarith

/-- `A ≥ -A_-`. -/
theorem neg_part_le (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (g : H) :
    -(⟪g, negPow 1 A g⟫_ℂ).re ≤ (⟪g, A g⟫_ℂ).re := by
  exact negative_part_form_bound A hA g

private lemma spectral_lower_bound_of_form
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (q : ℝ)
    (h : ∀ g, -(q * ‖g‖ ^ 2) ≤ (⟪g, A g⟫_ℂ).re) :
    ∀ t ∈ spectrum ℝ A, -q ≤ t := by
  have hs : IsSelfAdjoint (A - algebraMap ℝ (H →L[ℂ] H) (-q)) := by
    exact hA.sub (by simp [IsSelfAdjoint, Algebra.algebraMap_eq_smul_one])
  have hform (g : H) :
      0 ≤ (⟪g, (A - algebraMap ℝ (H →L[ℂ] H) (-q)) g⟫_ℂ).re := by
    have hg : 0 ≤ (⟪g, A g⟫_ℂ).re + q * ‖g‖ ^ 2 := by
      linarith [h g]
    simpa [Algebra.algebraMap_eq_smul_one, inner_sub_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K, pow_two, Complex.mul_re] using hg
  have hpos : (A - algebraMap ℝ (H →L[ℂ] H) (-q)).IsPositive := by
    constructor
    · first
      | exact hs
      | exact hs.isSymmetric
      | exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp hs
      | simpa only [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] using hs
    · intro g
      first
      | exact hform g
      | change 0 ≤ RCLike.re ⟪(A - algebraMap ℝ (H →L[ℂ] H) (-q)) g, g⟫_ℂ
        rw [inner_re_symm]
        exact hform g
  apply (algebraMap_le_iff_le_spectrum hA).mp
  exact sub_nonneg.mp (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos)

private lemma negative_part_positive_and_bounded
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ g, -(q * ‖g‖ ^ 2) ≤ (⟪g, A g⟫_ℂ).re) :
    (negPow 1 A).IsPositive ∧ ‖negPow 1 A‖ ≤ q := by
  have hnp : negPow 1 A = cfc (fun t : ℝ => max 0 (-t)) A := by
    simp only [negPow, Real.rpow_one]
  rw [hnp]
  constructor
  · apply ContinuousLinearMap.nonneg_iff_isPositive.mp
    refine (cfc_nonneg_iff _ A (by fun_prop) hA).mpr ?_
    intro t ht
    exact le_max_left 0 (-t)
  · refine norm_cfc_le hq ?_
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 (-t))]
    apply max_le hq
    have ht' := spectral_lower_bound_of_form A hA q h t ht
    linarith

/-- `A_- ≤ q` if `A ≥ -q`, and `A_- ≥ 0`. -/
theorem neg_part_bounds (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ g, -(q * ‖g‖ ^ 2) ≤ (⟪g, A g⟫_ℂ).re) : (negPow 1 A).IsPositive ∧ ‖negPow 1 A‖ ≤ q := by
  exact negative_part_positive_and_bounded A hA q hq h

private lemma complex_star_mul_self_eq_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have hz := complex_inner_self z
  first
  | exact hz
  | calc
      star z * z = z * star z := mul_comm _ _
      _ = _ := hz

private lemma norm_sq_finite_orthonormal_sum
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {r : ℕ}
    (f : Fin r → G) (hf : Orthonormal ℂ f) (c : Fin r → ℂ) :
    ‖∑ k, c k • f k‖ ^ 2 = ∑ k, ‖c k‖ ^ 2 := by
  classical
  have hff : ∀ i j : Fin r, ⟪f i, f j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp hf
  have hi :
      ⟪∑ k, c k • f k, ∑ k, c k • f k⟫_ℂ =
        ∑ k, star (c k) * c k := by
    calc
      _ = ∑ i, ∑ j, star (c i) * (c j * ⟪f i, f j⟫_ℂ) := by
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        have hstar (z : ℂ) : (starRingEnd ℂ) z = star z := rfl
        simp only [hstar]
        ring
      _ = ∑ k, star (c k) * c k := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [hff, mul_ite]
  have hc :
      ((‖∑ k, c k • f k‖ ^ 2 : ℝ) : ℂ) =
        ((∑ k, ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    calc
      _ = ⟪∑ k, c k • f k, ∑ k, c k • f k⟫_ℂ :=
        (complex_inner_self _).symm
      _ = ∑ k, star (c k) * c k := hi
      _ = ∑ k, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact complex_star_mul_self_eq_norm_sq (c k)
      _ = _ := by simp
  simpa only [Complex.ofReal_re] using congrArg Complex.re hc

private lemma finite_orthonormal_bessel
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {r : ℕ}
    (f : Fin r → G) (hf : Orthonormal ℂ f) (x : G) :
    (∑ k, ‖⟪f k, x⟫_ℂ‖ ^ 2) ≤ ‖x‖ ^ 2 := by
  classical
  let y : G := ∑ k, ⟪f k, x⟫_ℂ • f k
  let s : ℝ := ∑ k, ‖⟪f k, x⟫_ℂ‖ ^ 2
  have hy : ‖y‖ ^ 2 = s :=
    norm_sq_finite_orthonormal_sum f hf (fun k => ⟪f k, x⟫_ℂ)
  have hyx : ⟪y, x⟫_ℂ = (s : ℂ) := by
    calc
      ⟪y, x⟫_ℂ = ∑ k, star ⟪f k, x⟫_ℂ * ⟪f k, x⟫_ℂ := by
        simp [y, sum_inner, inner_smul_left, mul_comm]
      _ = ∑ k, ((‖⟪f k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact complex_star_mul_self_eq_norm_sq _
      _ = (s : ℂ) := by simp [s]
  have hyx_re : (⟪y, x⟫_ℂ).re = s := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re hyx
  have hxy_re : (⟪x, y⟫_ℂ).re = s := by
    change RCLike.re ⟪x, y⟫_ℂ = s
    rw [inner_re_symm]
    exact hyx_re
  have hsub :
      ‖x - y‖ ^ 2 =
        ‖x‖ ^ 2 - (⟪x, y⟫_ℂ).re - (⟪y, x⟫_ℂ).re + ‖y‖ ^ 2 := by
    have hi :
        ⟪x - y, x - y⟫_ℂ =
          ⟪x, x⟫_ℂ - ⟪x, y⟫_ℂ - ⟪y, x⟫_ℂ + ⟪y, y⟫_ℂ := by
      simp only [inner_sub_left, inner_sub_right]
      abel
    simpa only [complex_inner_self, Complex.sub_re, Complex.add_re,
      Complex.ofReal_re] using congrArg Complex.re hi
  change s ≤ ‖x‖ ^ 2
  linarith only [hsub, hy, hyx_re, hxy_re, sq_nonneg ‖x - y‖]

/-- The Hilbert--Schmidt norm of an operator that is given by finitely many eigenvectors. -/
theorem hsNormSq_finite {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (A : G →L[ℂ] G) {r : ℕ}
    (f : Fin r → G) (lam : Fin r → ℝ) (hf : Orthonormal ℂ f)
    (hA : ∀ g, A g = ∑ k, ((lam k : ℝ) : ℂ) • ⟪f k, g⟫_ℂ • f k) :
    hsNormSq A ≤ ENNReal.ofReal (∑ k, lam k ^ 2) := by
  classical
  unfold hsNormSq
  refine iSup_le fun n => iSup_le fun e => iSup_le fun he => ?_
  have hsum :
      (∑ i : Fin n, ‖A (e i)‖ ^ 2) ≤ ∑ k : Fin r, lam k ^ 2 := by
    calc
      (∑ i : Fin n, ‖A (e i)‖ ^ 2) =
          ∑ i : Fin n, ∑ k : Fin r,
            lam k ^ 2 * ‖⟪f k, e i⟫_ℂ‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hA (e i)]
        simpa only [mul_smul, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs] using
          (norm_sq_finite_orthonormal_sum f hf
            (fun k => (lam k : ℂ) * ⟪f k, e i⟫_ℂ))
      _ = ∑ k : Fin r,
          lam k ^ 2 * ∑ i : Fin n, ‖⟪f k, e i⟫_ℂ‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ k : Fin r, lam k ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        have hb : (∑ i : Fin n, ‖⟪f k, e i⟫_ℂ‖ ^ 2) ≤ 1 := by
          calc
            (∑ i : Fin n, ‖⟪f k, e i⟫_ℂ‖ ^ 2) =
                ∑ i : Fin n, ‖⟪e i, f k⟫_ℂ‖ ^ 2 := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [norm_inner_symm]
            _ ≤ ‖f k‖ ^ 2 := finite_orthonormal_bessel e he (f k)
            _ = 1 := by simp only [hf.norm_eq_one k, one_pow]
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left hb (sq_nonneg (lam k)))
  calc
    (∑ i : Fin n, ENNReal.ofReal (‖A (e i)‖ ^ 2)) =
        ENNReal.ofReal (∑ i : Fin n, ‖A (e i)‖ ^ 2) := by
      symm
      apply ENNReal.ofReal_sum_of_nonneg
      intro i hi
      exact sq_nonneg _
    _ ≤ ENNReal.ofReal (∑ k, lam k ^ 2) :=
      ENNReal.ofReal_le_ofReal hsum

private lemma latDelta_parseval {d : ℕ} (g : LatSpace d) :
    (∑' x : Fin d → ℤ, ENNReal.ofReal (‖⟪g, latDelta x⟫_ℂ‖ ^ 2)) =
      ENNReal.ofReal (‖g‖ ^ 2) := by
  classical
  have hi (x : Fin d → ℤ) : ‖⟪g, latDelta x⟫_ℂ‖ = ‖g x‖ := by
    change ‖⟪g, lp.single 2 x (1 : ℂ)⟫_ℂ‖ = ‖g x‖
    rw [lp.inner_single_right]
    first
    | change ‖star (g x) * (1 : ℂ)‖ = ‖g x‖
      simp
    | change ‖(1 : ℂ) * star (g x)‖ = ‖g x‖
      simp
  have hs : HasSum (fun x : Fin d → ℤ => ‖g x‖ ^ 2) (‖g‖ ^ 2) := by
    simpa using
      (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g)
  simp_rw [hi]
  have ht := ENNReal.ofReal_tsum_of_nonneg
    (fun x : Fin d → ℤ => sq_nonneg ‖g x‖) hs.summable
  first
  | simpa only [hs.tsum_eq] using ht
  | simpa only [hs.tsum_eq] using ht.symm

private lemma finite_spectral_latTrace
    {d : ℕ} (A : LatSpace d →L[ℂ] LatSpace d) {r : ℕ}
    (f : Fin r → LatSpace d) (lam : Fin r → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (hf : Orthonormal ℂ f)
    (hA : ∀ g, A g = ∑ k, ((lam k : ℝ) : ℂ) • ⟪f k, g⟫_ℂ • f k) :
    latTrace A = ENNReal.ofReal (∑ k, lam k) := by
  classical
  have hdiag (x : Fin d → ℤ) :
      (⟪latDelta x, A (latDelta x)⟫_ℂ).re =
        ∑ k, lam k * ‖⟪f k, latDelta x⟫_ℂ‖ ^ 2 := by
    have hc :
        ⟪latDelta x, A (latDelta x)⟫_ℂ =
          ((∑ k, lam k * ‖⟪f k, latDelta x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      calc
        _ = ∑ k, (lam k : ℂ) *
            (⟪f k, latDelta x⟫_ℂ * ⟪latDelta x, f k⟫_ℂ) := by
          rw [hA]
          simp only [inner_sum, inner_smul_right]
        _ = ∑ k, ((lam k * ‖⟪f k, latDelta x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hs :
              star ⟪f k, latDelta x⟫_ℂ = ⟪latDelta x, f k⟫_ℂ := by
            simp
          have hp :
              ⟪f k, latDelta x⟫_ℂ * ⟪latDelta x, f k⟫_ℂ =
                ((‖⟪f k, latDelta x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
            calc
              _ = star ⟪f k, latDelta x⟫_ℂ * ⟪f k, latDelta x⟫_ℂ := by
                rw [hs]
                exact mul_comm _ _
              _ = _ := complex_star_mul_self_eq_norm_sq _
          rw [hp, Complex.ofReal_mul]
        _ = _ := by simp
    simpa only [Complex.ofReal_re] using congrArg Complex.re hc
  unfold latTrace
  simp_rw [hdiag]
  calc
    (∑' x : Fin d → ℤ,
        ENNReal.ofReal (∑ k, lam k * ‖⟪f k, latDelta x⟫_ℂ‖ ^ 2)) =
        ∑' x : Fin d → ℤ,
          ∑ k, ENNReal.ofReal (lam k * ‖⟪f k, latDelta x⟫_ℂ‖ ^ 2) := by
      apply tsum_congr
      intro x
      apply ENNReal.ofReal_sum_of_nonneg
      intro k hk
      exact mul_nonneg (hlam k) (sq_nonneg _)
    _ = ∑ k, ∑' x : Fin d → ℤ,
        ENNReal.ofReal (lam k * ‖⟪f k, latDelta x⟫_ℂ‖ ^ 2) := by
      simpa only [tsum_fintype] using
        (ENNReal.tsum_comm (f := fun (x : Fin d → ℤ) (k : Fin r) =>
          ENNReal.ofReal (lam k * ‖⟪f k, latDelta x⟫_ℂ‖ ^ 2)))
    _ = ∑ k, ENNReal.ofReal (lam k) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp_rw [ENNReal.ofReal_mul (hlam k)]
      rw [ENNReal.tsum_mul_left, latDelta_parseval]
      simp only [hf.norm_eq_one k, one_pow, ENNReal.ofReal_one, mul_one]
    _ = ENNReal.ofReal (∑ k, lam k) := by
      symm
      apply ENNReal.ofReal_sum_of_nonneg
      intro k hk
      exact hlam k

/-- The trace on `ℓ²(ℤ^d)` of an operator that is given by finitely many eigenvectors. -/
theorem latTrace_finite {d : ℕ} (A : LatSpace d →L[ℂ] LatSpace d) {r : ℕ} (f : Fin r → LatSpace d) (lam : Fin r → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (hf : Orthonormal ℂ f)
    (hA : ∀ g, A g = ∑ k, ((lam k : ℝ) : ℂ) • ⟪f k, g⟫_ℂ • f k) :
    latTrace A = ENNReal.ofReal (∑ k, lam k) := by
  exact finite_spectral_latTrace A f lam hlam hf hA

end HubbardDoping.Trace
