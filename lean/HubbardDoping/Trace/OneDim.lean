-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Trace.Cap
public import HubbardDoping.Trace.Family

/-! # The trace inequality on a line, with operator-valued potentials -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Trace

open scoped BigOperators InnerProductSpace ENNReal

/-- The bound for `φ(D^* D) - Q` on `ℓ²(ℤ; G)`, tested on finite orthonormal families. The operator `D` is any bounded
operator with `(D g)(n) = g (n+1) - g n`. -/
def OneDimBound : Prop := ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (G : Type) [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [TopologicalSpace.SeparableSpace G]
    (D : lp (fun _ : ℤ => G) 2 →L[ℂ] lp (fun _ : ℤ => G) 2) (Q : ℤ → G →L[ℂ] G) (s : Finset ℤ) (δ Λ₀ q : ℝ),
    (∀ g n, D g n = g (n + 1) - g n) → (∀ n, (Q n).IsPositive) → (∀ n, ‖Q n‖ ≤ q) → (∀ n ∉ s, Q n = 0) →
    (∀ n, hsNormSq (Q n) < ⊤) → 0 < δ → δ < 1 / 8 → 0 < Λ₀ → 0 < q → q ≤ c * δ ^ 2 → q ≤ c * δ ^ 2 * Λ₀ →
    ∀ (m : ℕ) (u : Fin m → lp (fun _ : ℤ => G) 2), Orthonormal ℂ u →
      ENNReal.ofReal (∑ i, (max 0 (-((⟪u i, capOp Λ₀ (ContinuousLinearMap.adjoint D ∘L D) (u i)⟫_ℂ).re -
        ∑ n ∈ s, (⟪u i n, Q n (u i n)⟫_ℂ).re))) ^ (3 / 2 : ℝ)) ≤
      ENNReal.ofReal ((1 + C * δ) * (3 / 16)) * ∑ n ∈ s, hsNormSq (Q n)

private lemma negative_moment_mono {ι : Type*} [Fintype ι]
    (E F : ι → ℝ) (p : ℝ) (hp : 0 ≤ p) (h : ∀ i, F i ≤ E i) :
    ENNReal.ofReal (∑ i, (max 0 (-E i)) ^ p) ≤
      ENNReal.ofReal (∑ i, (max 0 (-F i)) ^ p) := by
  classical
  apply ENNReal.ofReal_le_ofReal
  apply Finset.sum_le_sum
  intro i _
  exact Real.rpow_le_rpow (le_max_left _ _)
    (max_le_max le_rfl (neg_le_neg (h i))) hp

private lemma oneDim_parameters (δ Λ₀ q : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 8) (hΛ : 0 < Λ₀) (hq : 0 < q)
    (hsmall : q ≤ (1 / 100 : ℝ) * δ ^ 2) (hsmallΛ : q ≤ (1 / 100 : ℝ) * δ ^ 2 * Λ₀) :
    2 * q / δ ≤ Λ₀ ∧ (1 + δ) * q ≤ 1 ∧ 0 < 1 - Real.sqrt ((1 + δ) * q) / 3 ∧
      3 / 16 / (1 - Real.sqrt ((1 + δ) * q) / 3) * (1 + δ) ^ 2 ≤ (1 + 100 * δ) * (3 / 16) := by
  have h1 : (1 + δ) * q ≤ δ ^ 2 := by nlinarith only [hsmall, hδ, hδ', hq, sq_nonneg δ]
  have h2 : Real.sqrt ((1 + δ) * q) ≤ δ := Real.sqrt_le_iff.2 ⟨hδ.le, h1⟩
  have h3 : 0 < 1 - Real.sqrt ((1 + δ) * q) / 3 := by linarith
  have h4 : δ ^ 2 ≤ 1 := by nlinarith only [hδ, hδ']
  refine ⟨?_, h1.trans h4, h3, ?_⟩
  · rw [div_le_iff₀ hδ]
    have h5 : δ ^ 2 * Λ₀ ≤ δ * Λ₀ := mul_le_mul_of_nonneg_right (by nlinarith only [hδ, hδ']) hΛ.le
    nlinarith only [hsmallΛ, h5, mul_pos hδ hΛ]
  · rw [div_mul_eq_mul_div, div_le_iff₀ h3]
    nlinarith only [h2, hδ, hδ', mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + 100 * δ)]

private lemma cap_potential_reduction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : T.IsPositive)
    (Λ₀ : ℝ) (hΛ : 0 < Λ₀) (V : H → ℝ) (δ q : ℝ)
    (hV : ∀ g r, V g ≤ (1 + δ) * V r + (2 * q / δ) * ‖g - r‖ ^ 2)
    (hsmall : 2 * q / δ ≤ Λ₀) :
    ∃ R : H →L[ℂ] H, (∀ g, ‖R g‖ ≤ ‖g‖) ∧
      ∀ g, (⟪R g, T (R g)⟫_ℂ).re - (1 + δ) * V (R g) ≤
        (⟪g, capOp Λ₀ T g⟫_ℂ).re - V g := by
  obtain ⟨R, hR, hcap, _⟩ := cap_variational T hT Λ₀ hΛ
  refine ⟨R, hR, ?_⟩
  intro g
  have herr := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖g - R g‖)
  rw [hcap g]
  linarith only [herr, hV g (R g)]

section Auxiliary

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

private def latticePotential (Q : ℤ → G →L[ℂ] G) (s : Finset ℤ)
    (g : lp (fun _ : ℤ => G) 2) : ℝ :=
  ∑ n ∈ s, (⟪g n, Q n (g n)⟫_ℂ).re

omit [InnerProductSpace ℂ G] in
private lemma lattice_square_summable (g : lp (fun _ : ℤ => G) 2) :
    Summable (fun n : ℤ => ‖g n‖ ^ 2) := by
  have hm : Memℓp (fun n : ℤ => g n) (2 : ℝ≥0∞) := g.2
  simpa using
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp hm

omit [InnerProductSpace ℂ G] in
private lemma lattice_norm_square (g : lp (fun _ : ℤ => G) 2) :
    ‖g‖ ^ 2 = ∑' n : ℤ, ‖g n‖ ^ 2 := by
  simpa using
    (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g)

private lemma finite_potential_comparison [CompleteSpace G]
    (Q : ℤ → G →L[ℂ] G) (s : Finset ℤ) (q δ : ℝ)
    (hQ : ∀ n, (Q n).IsPositive) (hq : ∀ n, ‖Q n‖ ≤ q)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (g r : lp (fun _ : ℤ => G) 2) :
    latticePotential Q s g ≤
      (1 + δ) * latticePotential Q s r + (2 * q / δ) * ‖g - r‖ ^ 2 := by
  classical
  have hq0 : 0 ≤ q := (norm_nonneg (Q 0)).trans (hq 0)
  have hscale : 1 + 1 / δ ≤ 2 / δ := by
    apply (le_div_iff₀ hδ).2
    have hc : (1 / δ) * δ = (1 : ℝ) := by
      field_simp
    nlinarith only [hδ', hc]
  have hscale' : (1 + 1 / δ) * q ≤ 2 * q / δ := by
    calc
      (1 + 1 / δ) * q ≤ (2 / δ) * q :=
        mul_le_mul_of_nonneg_right hscale hq0
      _ = 2 * q / δ := by ring
  have hscale0 : 0 ≤ 1 + 1 / δ := by positivity
  have hpos (n : ℤ) (x : G) : 0 ≤ (⟪x, Q n x⟫_ℂ).re := by
    exact (hQ n).re_inner_nonneg_right x
  have hyoung (n : ℤ) (x y : G) :
      (⟪x, Q n x⟫_ℂ).re ≤
        (1 + δ) * (⟪y, Q n y⟫_ℂ).re +
          (1 + 1 / δ) * (⟪x - y, Q n (x - y)⟫_ℂ).re := by
    let d : G := x - y
    let Y : ℝ := (⟪y, Q n y⟫_ℂ).re
    let Z : ℝ := (⟪d, Q n d⟫_ℂ).re
    let W : ℝ := (⟪y, Q n d⟫_ℂ).re + (⟪d, Q n y⟫_ℂ).re
    have hx : x = y + d := by
      dsimp [d]
      abel
    have he : (⟪x, Q n x⟫_ℂ).re = Y + Z + W := by
      calc
        (⟪x, Q n x⟫_ℂ).re =
            (⟪y + d, Q n (y + d)⟫_ℂ).re := by
          simp only [← hx]
        _ = Y + Z + W := by
          dsimp [Y, Z, W]
          simp only [map_add, inner_add_left, inner_add_right, Complex.add_re]
          ring
    have hp := hpos n ((δ : ℂ) • y - d)
    have hquad : 0 ≤ δ ^ 2 * Y + Z - δ * W := by
      dsimp [Y, Z, W]
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right] at hp
      simp [Complex.mul_re] at hp
      nlinarith only [hp]
    have hcross : W ≤ δ * Y + Z / δ := by
      apply (mul_le_mul_iff_right₀ hδ).mp
      have hc : Z / δ * δ = Z := div_mul_cancel₀ Z (ne_of_gt hδ)
      nlinarith only [hquad, hc]
    change (⟪x, Q n x⟫_ℂ).re ≤ (1 + δ) * Y + (1 + 1 / δ) * Z
    calc
      (⟪x, Q n x⟫_ℂ).re = Y + Z + W := he
      _ ≤ Y + Z + (δ * Y + Z / δ) := by linarith only [hcross]
      _ = (1 + δ) * Y + (1 + 1 / δ) * Z := by ring
  have hbound (n : ℤ) (x : G) :
      (⟪x, Q n x⟫_ℂ).re ≤ q * ‖x‖ ^ 2 := by
    calc
      (⟪x, Q n x⟫_ℂ).re ≤ ‖⟪x, Q n x⟫_ℂ‖ :=
        Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖Q n x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖Q n‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((Q n).le_opNorm x) (norm_nonneg x)
      _ ≤ ‖x‖ * (q * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hq n) (norm_nonneg x)) (norm_nonneg x)
      _ = q * ‖x‖ ^ 2 := by ring
  have hpoint (n : ℤ) :
      (⟪g n, Q n (g n)⟫_ℂ).re ≤
        (1 + δ) * (⟪r n, Q n (r n)⟫_ℂ).re +
          (2 * q / δ) * ‖g n - r n‖ ^ 2 := by
    calc
      (⟪g n, Q n (g n)⟫_ℂ).re ≤
          (1 + δ) * (⟪r n, Q n (r n)⟫_ℂ).re +
            (1 + 1 / δ) * (⟪g n - r n, Q n (g n - r n)⟫_ℂ).re :=
        hyoung n (g n) (r n)
      _ ≤ (1 + δ) * (⟪r n, Q n (r n)⟫_ℂ).re +
            (1 + 1 / δ) * (q * ‖g n - r n‖ ^ 2) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (hbound n (g n - r n)) hscale0)
      _ = (1 + δ) * (⟪r n, Q n (r n)⟫_ℂ).re +
            ((1 + 1 / δ) * q) * ‖g n - r n‖ ^ 2 := by ring
      _ ≤ (1 + δ) * (⟪r n, Q n (r n)⟫_ℂ).re +
            (2 * q / δ) * ‖g n - r n‖ ^ 2 :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hscale' (sq_nonneg _))
  have hsumle : (∑ n ∈ s, ‖g n - r n‖ ^ 2) ≤ ‖g - r‖ ^ 2 := by
    change (∑ n ∈ s, ‖(g - r) n‖ ^ 2) ≤ ‖g - r‖ ^ 2
    rw [lattice_norm_square (g - r)]
    have ht := lattice_square_summable (g - r)
    exact ht.sum_le_tsum s (fun _ _ => sq_nonneg _)
  calc
    latticePotential Q s g ≤
        ∑ n ∈ s, ((1 + δ) * (⟪r n, Q n (r n)⟫_ℂ).re +
          (2 * q / δ) * ‖g n - r n‖ ^ 2) := by
      unfold latticePotential
      apply Finset.sum_le_sum
      intro n _
      exact hpoint n
    _ = (1 + δ) * latticePotential Q s r +
        (2 * q / δ) * ∑ n ∈ s, ‖g n - r n‖ ^ 2 := by
      simp only [latticePotential, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (1 + δ) * latticePotential Q s r +
        (2 * q / δ) * ‖g - r‖ ^ 2 :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hsumle (by positivity))

private lemma hsNormSq_real_smul_le (t : ℝ) (A : G →L[ℂ] G) :
    hsNormSq ((t : ℂ) • A) ≤ ENNReal.ofReal (t ^ 2) * hsNormSq A := by
  classical
  have hpoint (x : G) :
      ENNReal.ofReal (‖((t : ℂ) • A) x‖ ^ 2) =
        ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (‖A x‖ ^ 2) := by
    rw [smul_apply, norm_smul]
    simp only [Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact ENNReal.ofReal_mul (sq_nonneg t)
  have hle (n : ℕ) (e : Fin n → G) (he : Orthonormal ℂ e) :
      ∑ i, ENNReal.ofReal (‖A (e i)‖ ^ 2) ≤ hsNormSq A := by
    unfold hsNormSq
    exact le_iSup_of_le n (le_iSup_of_le e (le_iSup_of_le he le_rfl))
  conv_lhs => unfold hsNormSq
  refine iSup_le fun n => iSup_le fun e => iSup_le fun he => ?_
  calc
    (∑ i, ENNReal.ofReal (‖((t : ℂ) • A) (e i)‖ ^ 2)) =
        ENNReal.ofReal (t ^ 2) *
          ∑ i, ENNReal.ofReal (‖A (e i)‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hpoint (e i))
    _ ≤ _ := mul_le_mul le_rfl (hle n e he) zero_le zero_le

end Auxiliary

/-- The bound on the line, without any assumption. -/
theorem oneDimBound : OneDimBound := by
  refine ⟨100, 1 / 100, by norm_num, by norm_num, ?_⟩
  intro G _ _ _ _ D Q s δ Λ₀ q hD hQ hq hs _ hδ hδ' hΛ hqpos hsmall hsmallΛ m u hu
  obtain ⟨p1, p2, p3, p4⟩ := oneDim_parameters δ Λ₀ q hδ hδ' hΛ hqpos hsmall hsmallΛ
  have hδ0 : (0 : ℝ) ≤ 1 + δ := by linarith
  obtain ⟨R, hR, hcap⟩ := cap_potential_reduction (ContinuousLinearMap.adjoint D ∘L D)
    (ContinuousLinearMap.isPositive_adjoint_comp_self D) Λ₀ hΛ (latticePotential Q s) δ q
    (finite_potential_comparison Q s q δ hQ hq hδ (by linarith)) p1
  have hkin : ∀ g : lp (fun _ : ℤ => G) 2,
      (⟪g, (ContinuousLinearMap.adjoint D ∘L D) g⟫_ℂ).re = ‖D g‖ ^ 2 := fun g => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hpot : ∀ g : lp (fun _ : ℤ => G) 2, (1 + δ) * latticePotential Q s g =
      ∑ n ∈ s, (⟪g n, (((1 + δ : ℝ) : ℂ) • Q n) (g n)⟫_ℂ).re := fun g => by
    unfold latticePotential
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
  have hfam := family_bound G D hD (fun n => ((1 + δ : ℝ) : ℂ) • Q n) s ((1 + δ) * q)
    (fun n => (hQ n).smul_of_nonneg (by exact_mod_cast hδ0))
    (fun n => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ0]
      exact mul_le_mul_of_nonneg_left (hq n) hδ0)
    (fun n hn => by simp [hs n hn]) (by positivity) p2 R hR m u hu
  refine (negative_moment_mono _ _ (3 / 2 : ℝ) (by norm_num) fun i => ?_).trans (hfam.trans ?_)
  · have h := hcap (u i)
    rw [hkin, hpot] at h
    exact h
  · calc ENNReal.ofReal (3 / 16 / (1 - Real.sqrt ((1 + δ) * q) / 3)) *
          ∑ n ∈ s, hsNormSq (((1 + δ : ℝ) : ℂ) • Q n)
        ≤ ENNReal.ofReal (3 / 16 / (1 - Real.sqrt ((1 + δ) * q) / 3)) *
          ∑ n ∈ s, ENNReal.ofReal ((1 + δ) ^ 2) * hsNormSq (Q n) := by
          gcongr with n _
          exact hsNormSq_real_smul_le (1 + δ) (Q n)
      _ = ENNReal.ofReal (3 / 16 / (1 - Real.sqrt ((1 + δ) * q) / 3) * (1 + δ) ^ 2) * ∑ n ∈ s, hsNormSq (Q n) := by
          rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by gcongr

end HubbardDoping.Trace
