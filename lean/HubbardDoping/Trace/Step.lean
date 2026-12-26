-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Trace.OneDim
public import HubbardDoping.Trace.Spectral

/-! # Induction over the dimension -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Trace

open scoped InnerProductSpace ENNReal
open MeasureTheory

/-- The trace inequality in dimension `d`, tested on finite orthonormal families. -/
def TraceBound (d : ℕ) : Prop := ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (δ Λ₀ q : ℝ) (π : Fin d → (Fin d → ℤ) → Circle) (V : (Fin d → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B),
      0 < δ → δ < 1 / 8 → 0 < Λ₀ → 0 < q → q ≤ c * δ ^ 2 → q ≤ c * δ ^ 2 * Λ₀ → (∀ x, V x ≤ q) →
      ∀ hs : {x | 0 < V x}.Finite, ∀ (m : ℕ) (u : Fin m → LatSpace d), Orthonormal ℂ u →
      ∑ i, (max 0 (-(⟪u i, (cappedKinetic Λ₀ π - potential V hV) (u i)⟫_ℂ).re)) ^ (3 / 2 : ℝ) ≤
        (1 + C * δ) * ltConst (3 / 2) d * ∑ x ∈ hs.toFinset, V x ^ (((3 : ℝ) + d) / 2)

private lemma zero_dim_card_le_one {m : ℕ} (u : Fin m → LatSpace 0)
    (hu : Orthonormal ℂ u) : m ≤ 1 := by
  classical
  by_contra hm
  have hm₂ : 2 ≤ m := by omega
  let x₀ : Fin 0 → ℤ := fun a => Fin.elim0 a
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hh := congrArg Fin.val h
    change (0 : ℕ) = 1 at hh
    omega
  have hzero (g : LatSpace 0) (hg : g x₀ = 0) : g = 0 := by
    ext x
    change g x = 0
    simpa only [Subsingleton.elim x x₀] using hg
  have hii : ⟪u i, u i⟫_ℂ = 1 := by
    simpa using (orthonormal_iff_ite.mp hu) i i
  have hix : u i x₀ ≠ 0 := by
    intro hx
    have hzi := hzero (u i) hx
    simpa [hzi] using hii
  have hlinear : u j = (u j x₀ / u i x₀) • u i := by
    ext x
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [Subsingleton.elim x x₀]
    exact (div_mul_cancel₀ _ hix).symm
  have hinner : ⟪u i, u j⟫_ℂ = 0 := by
    simpa [hij] using (orthonormal_iff_ite.mp hu) i j
  rw [hlinear, inner_smul_right, hii, mul_one] at hinner
  have hjx : u j x₀ = 0 := by
    have hh := congrArg (fun z : ℂ => z * u i x₀) hinner
    simpa only [div_mul_cancel₀ _ hix, zero_mul] using hh
  have hzj := hzero (u j) hjx
  have hjj : ⟪u j, u j⟫_ℂ = 1 := by
    simpa using (orthonormal_iff_ite.mp hu) j j
  simpa [hzj] using hjj

private lemma ltConst_three_halves_zero : ltConst (3 / 2) 0 = 1 := by
  simp only [ltConst, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul, add_zero]
  exact div_self (ne_of_gt (Real.Gamma_pos_of_pos (by norm_num)))

theorem traceBound_zero : TraceBound 0 := by
  classical
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro δ Λ₀ q π V hV hδ hδ' hΛ hq hqδ hqΛ hVq hs m u hu
  let x₀ : Fin 0 → ℤ := fun a => Fin.elim0 a
  have hK : cappedKinetic Λ₀ π = 0 := by
    simp [cappedKinetic]
  have hpot (g : LatSpace 0) : potential V hV g = (V x₀ : ℂ) • g := by
    ext x
    simp only [potential_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [Subsingleton.elim x x₀]
  have henergy (i : Fin m) :
      -(⟪u i, (cappedKinetic Λ₀ π - potential V hV) (u i)⟫_ℂ).re = V x₀ := by
    have hii : ⟪u i, u i⟫_ℂ = 1 := by
      simpa using (orthonormal_iff_ite.mp hu) i i
    rw [hK]
    simp only [zero_sub, ContinuousLinearMap.neg_apply, inner_neg_right,
      Complex.neg_re, neg_neg, hpot, inner_smul_right, hii, mul_one,
      Complex.ofReal_re]
  have hfamily :
      ∑ i, (max 0 (-(⟪u i, (cappedKinetic Λ₀ π - potential V hV)
        (u i)⟫_ℂ).re)) ^ (3 / 2 : ℝ) ≤
      (max 0 (V x₀)) ^ (3 / 2 : ℝ) := by
    simp_rw [henergy]
    calc
      ∑ _i : Fin m, (max 0 (V x₀)) ^ (3 / 2 : ℝ) =
          (m : ℝ) * (max 0 (V x₀)) ^ (3 / 2 : ℝ) := by
            simp [nsmul_eq_mul]
      _ ≤ 1 * (max 0 (V x₀)) ^ (3 / 2 : ℝ) := by
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast (zero_dim_card_le_one u hu)
        · exact Real.rpow_nonneg (le_max_left _ _) _
      _ = (max 0 (V x₀)) ^ (3 / 2 : ℝ) := one_mul _
  apply hfamily.trans
  rw [ltConst_three_halves_zero]
  simp only [one_mul, mul_one, Nat.cast_zero, add_zero]
  by_cases hv : 0 < V x₀
  · have hs_eq : hs.toFinset = {x₀} := by
      ext x
      constructor
      · intro _
        exact Finset.mem_singleton.mpr (Subsingleton.elim _ _)
      · intro _
        have hx : 0 < V x := by
          simpa only [Subsingleton.elim x x₀] using hv
        simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] using hx
    rw [hs_eq, Finset.sum_singleton, max_eq_right (le_of_lt hv)]
    have hp : 0 ≤ V x₀ ^ (3 / 2 : ℝ) :=
      Real.rpow_nonneg (le_of_lt hv) _
    nlinarith [mul_nonneg (le_of_lt hδ) hp]
  · have hv' : V x₀ ≤ 0 := le_of_not_gt hv
    have hs_eq : hs.toFinset = ∅ := by
      ext x
      have hxx : x = x₀ := Subsingleton.elim _ _
      simp [hxx, hv]
    rw [hs_eq, Finset.sum_empty, max_eq_left hv',
      Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    simp

/-- `L_{3/2,1} L_{2,d} = L_{3/2,d+1}`, where `L_{3/2,1} = 3/16`. -/
theorem ltConst_mul (d : ℕ) : 3 / 16 * ltConst 2 d = ltConst (3 / 2) (d + 1) := by
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    convert Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0) using 1 <;>
      norm_num [Real.Gamma_one]
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    convert Real.Gamma_add_one (by norm_num : (2 : ℝ) ≠ 0) using 1 <;>
      norm_num [hG2]
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    calc
      Real.Gamma (3 / 2 : ℝ) =
          (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
        convert Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0) using 1 <;>
          norm_num
      _ = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
        rw [Real.Gamma_one_half_eq]
  have hG52 : Real.Gamma (5 / 2 : ℝ) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    calc
      Real.Gamma (5 / 2 : ℝ) =
          (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) := by
        convert Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0) using 1 <;>
          norm_num
      _ = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
        rw [hG32]
        ring
  have hroot : (4 * Real.pi) ^ (1 / 2 : ℝ) = 2 * Real.sqrt Real.pi := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hroot_ne : Real.sqrt Real.pi ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)
  have harith (b : ℝ) :
      (3 / 16 : ℝ) * (2 / b) =
        ((3 / 4 : ℝ) * Real.sqrt Real.pi) / ((2 * Real.sqrt Real.pi) * b) := by
    by_cases hb : b = 0
    · simp [hb]
    · field_simp [hb, hroot_ne] <;> ring
  unfold ltConst
  rw [show (2 : ℝ) + 1 = 3 by norm_num, hG3]
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, hG52]
  rw [show ((d + 1 : ℕ) : ℝ) / 2 = (d : ℝ) / 2 + 1 / 2 by
    push_cast
    ring]
  rw [Real.rpow_add (by positivity : (0 : ℝ) < 4 * Real.pi), hroot]
  rw [show (5 / 2 : ℝ) + ((d : ℝ) / 2 + 1 / 2) = 3 + (d : ℝ) / 2 by ring]
  rw [show (4 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.sqrt Real.pi) *
      Real.Gamma (3 + (d : ℝ) / 2) =
      (2 * Real.sqrt Real.pi) *
        ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (3 + (d : ℝ) / 2)) by ring]
  exact harith _

private lemma potential_finite_rank_of_supported {d : ℕ}
    (V : (Fin d → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B)
    (s : Finset (Fin d → ℤ)) (hVs : ∀ x ∉ s, V x = 0) :
    FiniteDimensional ℂ (LinearMap.range (potential V hV).toLinearMap) := by
  classical
  let R : Submodule ℂ (LatSpace d) :=
    LinearMap.range (potential V hV).toLinearMap
  let e : R →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun g x => (g : LatSpace d) (x : Fin d → ℤ)
      map_add' := by
        intro g h
        rfl
      map_smul' := by
        intro c g
        rfl }
  have he : Function.Injective e := by
    intro g h hgh
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ s
    · exact congrFun hgh ⟨x, hx⟩
    · have hzero (z : R) : (z : LatSpace d) x = 0 := by
        rcases z.property with ⟨w, hw⟩
        change potential V hV w = (z : LatSpace d) at hw
        rw [← hw, potential_apply, hVs x hx]
        simp
      rw [hzero g, hzero h]
  exact FiniteDimensional.of_injective e he

private lemma potential_isSelfAdjoint {d : ℕ}
    (V : (Fin d → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B) :
    IsSelfAdjoint (potential V hV) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change ⟪potential V hV f, g⟫_ℂ = ⟪f, potential V hV g⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro x
  simp only [potential_apply]
  change ⟪(V x : ℂ) • f x, g x⟫_ℂ = ⟪f x, (V x : ℂ) • g x⟫_ℂ
  simp [inner_smul_left, inner_smul_right] <;> ring

private lemma potential_isPositive_of_nonneg {d : ℕ}
    (V : (Fin d → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B)
    (hV0 : ∀ x, 0 ≤ V x) :
    (potential V hV).IsPositive := by
  have hV' := hV
  obtain ⟨B, hB⟩ := hV'
  have hW : ∃ B', ∀ x, |Real.sqrt (V x)| ≤ B' := by
    refine ⟨Real.sqrt B, ?_⟩
    intro x
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hB x))
  let S : LatSpace d →L[ℂ] LatSpace d :=
    potential (fun x => Real.sqrt (V x)) hW
  have hS : IsSelfAdjoint S :=
    potential_isSelfAdjoint (fun x => Real.sqrt (V x)) hW
  have hSadj : ContinuousLinearMap.adjoint S = S := hS
  have hfac : ContinuousLinearMap.adjoint S ∘L S = potential V hV := by
    rw [hSadj]
    ext g x
    simp only [ContinuousLinearMap.comp_apply, S, potential_apply]
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hV0 x)]
  rw [← hfac]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self S

private lemma capped_positive_part_order {d : ℕ}
    (Λ₀ : ℝ) (π : Fin d → (Fin d → ℤ) → Circle)
    (V : (Fin d → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B)
    (hΛ : 0 < Λ₀)
    (hVp : ∃ B, ∀ x, |max 0 (V x)| ≤ B) :
    IsSelfAdjoint (cappedKinetic Λ₀ π - potential V hV) ∧
      IsSelfAdjoint (potential (fun x => max 0 (V x)) hVp) ∧
      ((cappedKinetic Λ₀ π - potential V hV) +
        potential (fun x => max 0 (V x)) hVp).IsPositive := by
  have hT : (cappedKinetic Λ₀ π).IsPositive := by
    unfold cappedKinetic
    apply ContinuousLinearMap.isPositive_sum
    intro a _
    exact capOp_isPositive (covLap π a)
      (ContinuousLinearMap.isPositive_adjoint_comp_self (covDiff π a)) Λ₀ hΛ
  have hVs : IsSelfAdjoint (potential V hV) :=
    potential_isSelfAdjoint V hV
  have hVpp : (potential (fun x => max 0 (V x)) hVp).IsPositive :=
    potential_isPositive_of_nonneg (fun x => max 0 (V x)) hVp
      (fun x => le_max_left _ _)
  refine ⟨hT.isSelfAdjoint.sub hVs, hVpp.isSelfAdjoint, ?_⟩
  let W : (Fin d → ℤ) → ℝ := fun x => max 0 (V x) - V x
  have hW : ∃ B, ∀ x, |W x| ≤ B := by
    obtain ⟨B, hB⟩ := hV
    obtain ⟨Bp, hBp⟩ := hVp
    refine ⟨Bp + B, ?_⟩
    intro x
    exact (abs_sub _ _).trans (add_le_add (hBp x) (hB x))
  have hWp : (potential W hW).IsPositive :=
    potential_isPositive_of_nonneg W hW
      (fun x => sub_nonneg.mpr (le_max_right _ _))
  have heq :
      (cappedKinetic Λ₀ π - potential V hV) +
          potential (fun x => max 0 (V x)) hVp =
        cappedKinetic Λ₀ π + potential W hW := by
    ext g x
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply,
      potential_apply, W, Complex.ofReal_sub]
    ring
  rw [heq]
  exact hT.add hWp

private lemma capped_finite_rank_lower_bound {d : ℕ}
    (Λ₀ : ℝ) (π : Fin d → (Fin d → ℤ) → Circle)
    (V : (Fin d → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B)
    (hΛ : 0 < Λ₀) (hs : {x | 0 < V x}.Finite) :
    ∃ K : LatSpace d →L[ℂ] LatSpace d,
      IsSelfAdjoint (cappedKinetic Λ₀ π - potential V hV) ∧
      FiniteDimensional ℂ (LinearMap.range K.toLinearMap) ∧
      IsSelfAdjoint K ∧
      ((cappedKinetic Λ₀ π - potential V hV) + K).IsPositive := by
  classical
  let Vp : (Fin d → ℤ) → ℝ := fun x => max 0 (V x)
  have hVp : ∃ B, ∀ x, |Vp x| ≤ B := by
    rcases hV with ⟨B, hB⟩
    refine ⟨B, ?_⟩
    intro x
    change |max 0 (V x)| ≤ B
    rw [abs_of_nonneg (le_max_left _ _)]
    exact (max_le (abs_nonneg _) (le_abs_self _)).trans (hB x)
  obtain ⟨hA, hKs, hAK⟩ :=
    capped_positive_part_order Λ₀ π V hV hΛ hVp
  refine ⟨potential Vp hVp, hA, ?_, hKs, hAK⟩
  apply potential_finite_rank_of_supported Vp hVp hs.toFinset
  intro x hx
  change max 0 (V x) = 0
  have hx' : ¬ 0 < V x := by
    intro hpos
    apply hx
    simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] using hpos
  exact max_eq_left (le_of_not_gt hx')

private lemma ltConst_moment_ratio (d : ℕ) :
    ltConst (3 / 2) d *
      (Real.Gamma ((5 / 2 : ℝ) + (d : ℝ) / 2) * Real.Gamma (3 : ℝ) /
        (Real.Gamma ((3 : ℝ) + (d : ℝ) / 2) * Real.Gamma (5 / 2 : ℝ))) =
      ltConst 2 d := by
  have hG52 : Real.Gamma (5 / 2 : ℝ) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hGd52 : Real.Gamma ((5 / 2 : ℝ) + (d : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  have hGd3 : Real.Gamma ((3 : ℝ) + (d : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  have hP : (4 * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
  simp only [ltConst,
    show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num,
    show (2 : ℝ) + 1 = 3 by norm_num]
  field_simp [hG52, hGd52, hGd3, hP] <;> ring

private def abelKernel (p a t : ℝ) : ℝ :=
  if 0 < t then t ^ (-(1 / 2 : ℝ)) * (max 0 (a - t)) ^ p else 0

private def abelBeta (p : ℝ) : ℝ :=
  Real.Gamma (1 / 2 : ℝ) * Real.Gamma (p + 1) / Real.Gamma (p + 3 / 2)

private lemma abelBeta_pos (p : ℝ) (hp : 0 < p) : 0 < abelBeta p := by
  unfold abelBeta
  apply div_pos
  · exact mul_pos
      (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by linarith))
  · exact Real.Gamma_pos_of_pos (by linarith)

private lemma abel_complex_scaled (p a : ℝ) (hp : 0 < p) (ha : 0 < a) :
    (∫ t : ℝ in 0..a,
      (t : ℂ) ^ (-(1 / 2 : ℂ)) * ((a : ℂ) - t) ^ (p : ℂ)) *
        Complex.Gamma ((p : ℂ) + 3 / 2) =
      (a : ℂ) ^ ((p : ℂ) + 1 / 2) *
        (Complex.Gamma (1 / 2 : ℂ) * Complex.Gamma ((p : ℂ) + 1)) := by
  have hbeta :=
    Complex.Gamma_mul_Gamma_eq_betaIntegral
      (s := (1 / 2 : ℂ)) (t := (p : ℂ) + 1)
      (by norm_num)
      (by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]
        linarith)
  have hscaled :=
    Complex.betaIntegral_scaled (1 / 2 : ℂ) ((p : ℂ) + 1) ha
  rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by norm_num,
    show (p : ℂ) + 1 - 1 = (p : ℂ) by ring,
    show (1 / 2 : ℂ) + ((p : ℂ) + 1) - 1 =
      (p : ℂ) + 1 / 2 by ring] at hscaled
  rw [show (1 / 2 : ℂ) + ((p : ℂ) + 1) =
    (p : ℂ) + 3 / 2 by ring] at hbeta
  rw [hscaled, hbeta]
  ring

private lemma complex_Gamma_of_pos_real (x : ℝ) (hx : 0 < x) :
    Complex.Gamma (x : ℂ) = (Real.Gamma x : ℂ) := by
  exact Complex.Gamma_ofReal x

private lemma abel_integral_realification (p a : ℝ) (hp : 0 < p) (ha : 0 < a)
    (h :
      (∫ t : ℝ in 0..a,
        (t : ℂ) ^ (-(1 / 2 : ℂ)) * ((a : ℂ) - t) ^ (p : ℂ)) *
          Complex.Gamma ((p : ℂ) + 3 / 2) =
        (a : ℂ) ^ ((p : ℂ) + 1 / 2) *
          (Complex.Gamma (1 / 2 : ℂ) * Complex.Gamma ((p : ℂ) + 1))) :
    (∫ t in Set.Ioo 0 a, t ^ (-(1 / 2 : ℝ)) * (a - t) ^ p) *
        Real.Gamma (p + 3 / 2) =
      a ^ (p + 1 / 2) *
        (Real.Gamma (1 / 2 : ℝ) * Real.Gamma (p + 1)) := by
  have hInt :
      (∫ t : ℝ in 0..a,
        (t : ℂ) ^ (-(1 / 2 : ℂ)) * ((a : ℂ) - t) ^ (p : ℂ)) =
        (((∫ t : ℝ in Set.Ioo 0 a,
          t ^ (-(1 / 2 : ℝ)) * (a - t) ^ p) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le ha.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    calc
      _ = ∫ t : ℝ in Set.Ioo 0 a,
          ((t ^ (-(1 / 2 : ℝ)) * (a - t) ^ p : ℝ) : ℂ) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        change (t : ℂ) ^ (-(1 / 2 : ℂ)) *
            ((a : ℂ) - (t : ℂ)) ^ (p : ℂ) =
          ((t ^ (-(1 / 2 : ℝ)) * (a - t) ^ p : ℝ) : ℂ)
        rw [Complex.ofReal_mul,
          Complex.ofReal_cpow ht.1.le,
          Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
        push_cast <;> rfl
      _ = _ := by rw [integral_complex_ofReal]
  have hGhalf := complex_Gamma_of_pos_real (1 / 2) (by norm_num)
  have hGnext := complex_Gamma_of_pos_real (p + 1) (by linarith)
  have hGden := complex_Gamma_of_pos_real (p + 3 / 2) (by linarith)
  push_cast at hGhalf hGnext hGden
  have hpow :
      ((a ^ (p + 1 / 2) : ℝ) : ℂ) =
        (a : ℂ) ^ ((p : ℂ) + 1 / 2) := by
    have hh := Complex.ofReal_cpow ha.le (p + 1 / 2)
    rw [Complex.ofReal_add,
      show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at hh
    exact hh
  rw [hInt, hGden, hGhalf, hGnext, ← hpow] at h
  exact_mod_cast h

private lemma abel_integral_Ioo (p a : ℝ) (hp : 0 < p) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * (a - t) ^ p)
      (Set.Ioo 0 a) ∧
      (∫ t in Set.Ioo 0 a, t ^ (-(1 / 2 : ℝ)) * (a - t) ^ p) =
        a ^ (p + 1 / 2) * abelBeta p := by
  have hid :=
    abel_integral_realification p a hp ha (abel_complex_scaled p a hp ha)
  have hG : Real.Gamma (p + 3 / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hE :
      (∫ t in Set.Ioo 0 a, t ^ (-(1 / 2 : ℝ)) * (a - t) ^ p) =
        a ^ (p + 1 / 2) * abelBeta p := by
    unfold abelBeta
    rw [← mul_div_assoc]
    exact (eq_div_iff hG).2 hid
  refine ⟨?_, hE⟩
  by_contra hI
  have hzero :
      (∫ t in Set.Ioo 0 a, t ^ (-(1 / 2 : ℝ)) * (a - t) ^ p) = 0 :=
    integral_undef hI
  have hpos : 0 < a ^ (p + 1 / 2) * abelBeta p :=
    mul_pos (Real.rpow_pos_of_pos ha _) (abelBeta_pos p hp)
  exact (ne_of_gt hpos) (hE.symm.trans hzero)

private lemma abelKernel_integrable_integral (p a : ℝ) (hp : 0 < p) (ha : 0 < a) :
    Integrable (abelKernel p a) ∧
      (∫ t, abelKernel p a t) = a ^ (p + 1 / 2) * abelBeta p := by
  obtain ⟨hI, hE⟩ := abel_integral_Ioo p a hp ha
  have heq :
      abelKernel p a =
        (Set.Ioo 0 a).indicator
          (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * (a - t) ^ p) := by
    funext t
    by_cases ht : 0 < t
    · by_cases hta : t < a
      · have hmem : t ∈ Set.Ioo 0 a := ⟨ht, hta⟩
        simp only [abelKernel, if_pos ht, Set.indicator_of_mem hmem,
          max_eq_right (sub_nonneg.mpr hta.le)]
      · have hnot : t ∉ Set.Ioo 0 a := fun hx => hta hx.2
        rw [Set.indicator_of_notMem hnot]
        simp only [abelKernel, if_pos ht,
          max_eq_left (sub_nonpos.mpr (le_of_not_gt hta)),
          Real.zero_rpow (ne_of_gt hp), mul_zero]
    · have hnot : t ∉ Set.Ioo 0 a := fun hx => ht hx.1
      simp only [abelKernel, if_neg ht, Set.indicator_of_notMem hnot]
  constructor
  · rw [heq]
    exact (integrable_indicator_iff measurableSet_Ioo).2 hI
  · rw [heq, integral_indicator measurableSet_Ioo]
    exact hE

private lemma abelKernel_sum_integral {X : Type*} [DecidableEq X]
    (s : Finset X) (p : ℝ) (v : X → ℝ)
    (hp : 0 < p) (hv : ∀ x ∈ s, 0 < v x) :
    Integrable (fun t => ∑ x ∈ s, abelKernel p (v x) t) ∧
      (∫ t, ∑ x ∈ s, abelKernel p (v x) t) =
        (∑ x ∈ s, v x ^ (p + 1 / 2)) * abelBeta p := by
  have hI : ∀ x ∈ s, Integrable (abelKernel p (v x)) := by
    intro x hx
    exact (abelKernel_integrable_integral p (v x) hp (hv x hx)).1
  refine ⟨integrable_finset_sum s hI, ?_⟩
  calc
    (∫ t, ∑ x ∈ s, abelKernel p (v x) t) =
        ∑ x ∈ s, ∫ t, abelKernel p (v x) t :=
      integral_finset_sum s hI
    _ = ∑ x ∈ s, v x ^ (p + 1 / 2) * abelBeta p := by
      apply Finset.sum_congr rfl
      intro x hx
      exact (abelKernel_integrable_integral p (v x) hp (hv x hx)).2
    _ = (∑ x ∈ s, v x ^ (p + 1 / 2)) * abelBeta p := by
      rw [Finset.sum_mul]

private lemma finite_moment_lift_beta (d : ℕ) {r : ℕ} {X : Type*} [DecidableEq X]
    (a : Fin r → ℝ) (v : X → ℝ) (s : Finset X) (B : ℝ)
    (ha : ∀ i, 0 < a i) (hv : ∀ x ∈ s, 0 < v x) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 ≤ t →
      ∑ i, (max 0 (a i - t)) ^ (3 / 2 : ℝ) ≤
        B * ∑ x ∈ s, (max 0 (v x - t)) ^ (((3 : ℝ) + d) / 2)) :
    ∑ i, a i ^ 2 ≤
      B *
        (Real.Gamma ((5 / 2 : ℝ) + (d : ℝ) / 2) * Real.Gamma (3 : ℝ) /
          (Real.Gamma ((3 : ℝ) + (d : ℝ) / 2) * Real.Gamma (5 / 2 : ℝ))) *
        ∑ x ∈ s, v x ^ (2 + (d : ℝ) / 2) := by
  have hp : 0 < ((3 : ℝ) + d) / 2 := by positivity
  obtain ⟨hIa, hEa⟩ :=
    abelKernel_sum_integral (Finset.univ : Finset (Fin r)) (3 / 2 : ℝ) a
      (by norm_num) (by intro i _; exact ha i)
  obtain ⟨hIv, hEv⟩ :=
    abelKernel_sum_integral s (((3 : ℝ) + d) / 2) v hp hv
  have hEa' :
      (∫ t, ∑ i, abelKernel (3 / 2) (a i) t) =
        (∑ i, a i ^ 2) * abelBeta (3 / 2) := by
    simpa only [show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num,
      Real.rpow_two] using hEa
  have hEv' :
      (∫ t, ∑ x ∈ s, abelKernel (((3 : ℝ) + d) / 2) (v x) t) =
        (∑ x ∈ s, v x ^ (2 + (d : ℝ) / 2)) *
          abelBeta (((3 : ℝ) + d) / 2) := by
    simpa only [show ((3 : ℝ) + d) / 2 + 1 / 2 = 2 + (d : ℝ) / 2 by ring]
      using hEv
  have hpoint (t : ℝ) :
      (∑ i, abelKernel (3 / 2) (a i) t) ≤
        B * ∑ x ∈ s, abelKernel (((3 : ℝ) + d) / 2) (v x) t := by
    by_cases ht : 0 < t
    · simp only [abelKernel, if_pos ht]
      calc
        (∑ i, t ^ (-(1 / 2 : ℝ)) * (max 0 (a i - t)) ^ (3 / 2 : ℝ)) =
            t ^ (-(1 / 2 : ℝ)) *
              ∑ i, (max 0 (a i - t)) ^ (3 / 2 : ℝ) := by
          rw [Finset.mul_sum]
        _ ≤ t ^ (-(1 / 2 : ℝ)) *
            (B * ∑ x ∈ s, (max 0 (v x - t)) ^ (((3 : ℝ) + d) / 2)) :=
          mul_le_mul_of_nonneg_left (h t ht.le) (Real.rpow_nonneg ht.le _)
        _ = B * ∑ x ∈ s,
            t ^ (-(1 / 2 : ℝ)) * (max 0 (v x - t)) ^ (((3 : ℝ) + d) / 2) := by
          rw [← Finset.mul_sum]
          ring
    · simp [abelKernel, ht]
  have hbound := integral_mono hIa (hIv.const_mul B) hpoint
  rw [integral_const_mul, hEa', hEv'] at hbound
  have hbeta : 0 < abelBeta (3 / 2) := by
    unfold abelBeta
    apply div_pos
    · exact mul_pos
        (Real.Gamma_pos_of_pos (by norm_num))
        (Real.Gamma_pos_of_pos (by norm_num))
    · exact Real.Gamma_pos_of_pos (by norm_num)
  have hG3 : Real.Gamma (3 : ℝ) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hG52 : Real.Gamma (5 / 2 : ℝ) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hGd3 : Real.Gamma ((3 : ℝ) + (d : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  have hcoef :
      (Real.Gamma ((5 / 2 : ℝ) + (d : ℝ) / 2) * Real.Gamma (3 : ℝ) /
        (Real.Gamma ((3 : ℝ) + (d : ℝ) / 2) * Real.Gamma (5 / 2 : ℝ))) *
          abelBeta (3 / 2) =
        abelBeta (((3 : ℝ) + d) / 2) := by
    unfold abelBeta
    rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num,
      show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num,
      show ((3 : ℝ) + d) / 2 + 1 = 5 / 2 + (d : ℝ) / 2 by ring,
      show ((3 : ℝ) + d) / 2 + 3 / 2 = 3 + (d : ℝ) / 2 by ring]
    field_simp [hG3, hG52, hGd3] <;> ring
  apply (mul_le_mul_iff_left₀ hbeta).mp
  calc
    (∑ i, a i ^ 2) * abelBeta (3 / 2) ≤
        B * ((∑ x ∈ s, v x ^ (2 + (d : ℝ) / 2)) *
          abelBeta (((3 : ℝ) + d) / 2)) := hbound
    _ =
        (B *
          (Real.Gamma ((5 / 2 : ℝ) + (d : ℝ) / 2) * Real.Gamma (3 : ℝ) /
            (Real.Gamma ((3 : ℝ) + (d : ℝ) / 2) * Real.Gamma (5 / 2 : ℝ))) *
          ∑ x ∈ s, v x ^ (2 + (d : ℝ) / 2)) *
            abelBeta (3 / 2) := by
      rw [← hcoef]
      ring

private lemma finite_moment_lift (d : ℕ) {r : ℕ} {X : Type*} [DecidableEq X]
    (a : Fin r → ℝ) (v : X → ℝ) (s : Finset X) (B : ℝ)
    (ha : ∀ i, 0 < a i) (hv : ∀ x ∈ s, 0 < v x) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 ≤ t →
      ∑ i, (max 0 (a i - t)) ^ (3 / 2 : ℝ) ≤
        B * ltConst (3 / 2) d *
          ∑ x ∈ s, (max 0 (v x - t)) ^ (((3 : ℝ) + d) / 2)) :
    ∑ i, a i ^ 2 ≤
      B * ltConst 2 d * ∑ x ∈ s, v x ^ (2 + (d : ℝ) / 2) := by
  have hL : 0 < ltConst (3 / 2) d := by
    unfold ltConst
    apply div_pos
    · exact Real.Gamma_pos_of_pos (by norm_num)
    · apply mul_pos
      · exact Real.rpow_pos_of_pos (by positivity) _
      · exact Real.Gamma_pos_of_pos (by positivity)
  have h' := finite_moment_lift_beta d a v s (B * ltConst (3 / 2) d)
    ha hv (mul_nonneg hB hL.le) h
  have hcoef :
      (B * ltConst (3 / 2) d) *
        (Real.Gamma ((5 / 2 : ℝ) + (d : ℝ) / 2) * Real.Gamma (3 : ℝ) /
          (Real.Gamma ((3 : ℝ) + (d : ℝ) / 2) * Real.Gamma (5 / 2 : ℝ))) =
        B * ltConst 2 d := by
    rw [mul_assoc, ltConst_moment_ratio]
  simpa only [hcoef] using h'

/-- The Aizenman--Lieb argument: from the exponent `3/2` to the exponent `2`, for the negative part of
`∑_a φ(T_a) - V`. -/
theorem hs_neg_part_le (d : ℕ) (h : TraceBound d) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (δ Λ₀ q : ℝ) (π : Fin d → (Fin d → ℤ) → Circle) (V : (Fin d → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B),
      0 < δ → δ < 1 / 8 → 0 < Λ₀ → 0 < q → q ≤ c * δ ^ 2 → q ≤ c * δ ^ 2 * Λ₀ → (∀ x, V x ≤ q) →
      ∀ hs : {x | 0 < V x}.Finite,
      hsNormSq (negPow 1 (cappedKinetic Λ₀ π - potential V hV)) ≤
        ENNReal.ofReal ((1 + C * δ) * ltConst 2 d * ∑ x ∈ hs.toFinset, V x ^ (2 + (d : ℝ) / 2)) := by
  classical
  rcases h with ⟨C, c, hC, hc, htrace⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro δ Λ₀ q π V hV hδ hδ' hΛ hq hqδ hqΛ hVq hs
  let A : LatSpace d →L[ℂ] LatSpace d :=
    cappedKinetic Λ₀ π - potential V hV
  obtain ⟨K, hA, hK, hKs, hAK⟩ :=
    capped_finite_rank_lower_bound Λ₀ π V hV hΛ hs
  obtain ⟨r, f, lam, hf, hlam, hfeig, hpow⟩ :=
    negative_part_finite A K hA hK hKs hAK
  change hsNormSq (negPow 1 A) ≤ _
  refine (hsNormSq_finite (negPow 1 A) f lam hf ?_).trans ?_
  · intro g
    simpa only [Real.rpow_one] using hpow 1 (by norm_num) g
  · apply ENNReal.ofReal_le_ofReal
    apply finite_moment_lift d lam V hs.toFinset (1 + C * δ) hlam
      (by intro x hx; simpa using hx) (by positivity)
    intro t ht
    let W : (Fin d → ℤ) → ℝ := fun x => V x - t
    have hW : ∃ B, ∀ x, |W x| ≤ B := by
      rcases hV with ⟨B, hB⟩
      refine ⟨B + t, ?_⟩
      intro x
      obtain ⟨hx₁, hx₂⟩ := abs_le.mp (hB x)
      apply abs_le.mpr
      dsimp only [W]
      constructor <;> linarith
    have hWq : ∀ x, W x ≤ q := by
      intro x
      dsimp only [W]
      linarith [hVq x]
    have hsW : {x | 0 < W x}.Finite := by
      apply hs.subset
      intro x hx
      change 0 < V x
      change 0 < V x - t at hx
      linarith
    have htr :=
      htrace δ Λ₀ q π W hW hδ hδ' hΛ hq hqδ hqΛ hWq hsW r f hf
    have hshift (g : LatSpace d) :
        (cappedKinetic Λ₀ π - potential W hW) g = A g + (t : ℂ) • g := by
      ext x
      simp only [A, ContinuousLinearMap.sub_apply, lp.coeFn_sub, Pi.sub_apply,
        potential_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, W, Complex.ofReal_sub]
      ring
    have henergy (k : Fin r) :
        -(⟪f k, (cappedKinetic Λ₀ π - potential W hW) (f k)⟫_ℂ).re =
          lam k - t := by
      have hkk : ⟪f k, f k⟫_ℂ = 1 := by
        simpa using (orthonormal_iff_ite.mp hf) k k
      rw [hshift, hfeig k]
      simp only [inner_add_right, inner_smul_right, hkk, mul_one,
        Complex.add_re, Complex.neg_re, Complex.ofReal_re]
      ring
    have hsub : hsW.toFinset ⊆ hs.toFinset := by
      intro x hx
      have hx' : 0 < V x - t := by
        simpa [W] using hx
      have hxV : 0 < V x := by linarith
      simpa using hxV
    have hsupport :
        (∑ x ∈ hsW.toFinset, W x ^ (((3 : ℝ) + d) / 2)) =
          ∑ x ∈ hs.toFinset,
            (max 0 (V x - t)) ^ (((3 : ℝ) + d) / 2) := by
      calc
        (∑ x ∈ hsW.toFinset, W x ^ (((3 : ℝ) + d) / 2)) =
            ∑ x ∈ hsW.toFinset,
              (max 0 (V x - t)) ^ (((3 : ℝ) + d) / 2) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hx' : 0 < V x - t := by
            simpa [W] using hx
          simp only [W, max_eq_right (le_of_lt hx')]
        _ = ∑ x ∈ hs.toFinset,
              (max 0 (V x - t)) ^ (((3 : ℝ) + d) / 2) := by
          apply Finset.sum_subset hsub
          intro x hx hxnot
          have hx' : ¬ 0 < V x - t := by
            intro hpos
            apply hxnot
            simpa [W] using hpos
          rw [max_eq_left (le_of_not_gt hx')]
          exact Real.zero_rpow (by positivity)
    simp_rw [henergy] at htr
    rw [hsupport] at htr
    exact htr

end HubbardDoping.Trace
