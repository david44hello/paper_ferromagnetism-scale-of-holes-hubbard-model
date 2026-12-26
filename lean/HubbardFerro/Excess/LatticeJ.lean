-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Defs
public import HubbardFerro.Excess.Lemma21Core
public import HubbardFerro.Excess.Lemma22
public import HubbardFerro.Excess.FermiShell
public import HubbardFerro.Excess.LatticeJ2D
public import HubbardFerro.Excess.LatticeJ3D
public import HubbardFerro.Cert2D.Certificate
public import HubbardFerro.Cert3D.Certificate
public import HubbardPlane.Pair.Theorem
public import HubbardTexture.Pair.Theorem

/-!
# Section 2 Assembly: Retained Lattice `J(K)` Lower Bound, Lemma 2.1, and Lemma 2.2

Combines the kernel-verified shifted-`θ'` continuum bounds (`Cert2D` at `θ' = 0.535` and `Cert3D`
at `θ' = 0.348`) with the lattice transfer (`LatticeJ2D` / `LatticeJ3D`), `Lemma21Core`, `Lemma22`,
and `FermiShell` to prove the complete **Lemma 2.1** and **Lemma 2.2** (and Hooks D-2, D-3).
-/

@[expose] public section

noncomputable section

namespace HubbardFerro.Excess

open MeasureTheory HubbardCoexistence HubbardTexture
open scoped BigOperators InnerProductSpace Matrix ComplexOrder

/-- **Shifted-`θ'` lattice lower bound for projections (`d = 2`, `θ' = 0.535` and `d = 3`, `θ' = 0.348`).**
For any projection `0 ≤ Γ ≤ P` (with `Γ^2 = Γ`), the shifted form `𝒬_{θ'}(Γ) - μ Tr(Γ) + |Ω| ∫ e_- dp`
is bounded below by `c_1 μ^{1 + d/2} ℬ(m)` with `c_1 > 0` depending only on `d` (independent of `n₀`). -/
theorem shifted_pair_bound_proj (d : Dim) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
          η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
          ∀ (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
            (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
            (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
            IsAdmissibleGamma Ω χ Γ → Γ * Γ = Γ →
            c₁ * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ ≤
              formQ d (thetaVal d + 0.001) n₀ s₀ Ω χ Γ - μ * Γ.trace.re +
                (Ω.card : ℝ) * ∫ p : TorMom d.toNat, negPartE d n₀ s₀ μ p := by
  cases d with
  | d2 => exact shifted_pair_bound_proj_2D
  | d3 => exact shifted_pair_bound_proj_3D

private lemma projMat_herm {d : ℕ} (Ω : Finset (Fin d → ℤ)) (χ : (Fin d → ℤ) → Fin 2 → ℂ) :
    (projMat Ω χ)ᴴ = projMat Ω χ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [Matrix.conjTranspose_apply, projMat, Matrix.of_apply, rankOneProj]
  by_cases h : y = x
  · subst h
    simp only [↓reduceIte, star_mul', star_star]
    ring
  · have h' : x ≠ y := Ne.symm h
    simp [h, h']

private lemma projMat_idem {d : ℕ} (Ω : Finset (Fin d → ℤ)) (χ : (Fin d → ℤ) → Fin 2 → ℂ)
    (hχ : ∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) :
    projMat Ω χ * projMat Ω χ = projMat Ω χ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [Matrix.mul_apply, projMat, Matrix.of_apply, rankOneProj]
  rw [Fintype.sum_prod_type]
  have hsum : ∀ z : ↥Ω,
      (∑ k : Fin 2, (if x = z then χ x.1 i * star (χ x.1 k) else 0) *
        (if z = y then χ z.1 k * star (χ z.1 j) else 0)) =
      if z = x ∧ x = y then χ x.1 i * star (χ x.1 j) else 0 := by
    intro z
    by_cases hxz : z = x
    · subst hxz
      by_cases hxy : z = y
      · subst hxy
        simp only [↓reduceIte, and_self]
        have hnorm : ∑ k : Fin 2, star (χ z.1 k) * χ z.1 k = 1 := by
          have h1 := hχ z.1 z.2
          have h2 : ∑ k : Fin 2, star (χ z.1 k) * χ z.1 k = ((∑ k : Fin 2, ‖χ z.1 k‖ ^ 2 : ℝ) : ℂ) := by
            push_cast
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Complex.star_def, Complex.conj_mul']
          rw [h2, h1, Complex.ofReal_one]
        calc ∑ k : Fin 2, χ z.1 i * star (χ z.1 k) * (χ z.1 k * star (χ z.1 j))
            = χ z.1 i * star (χ z.1 j) * ∑ k : Fin 2, star (χ z.1 k) * χ z.1 k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = χ z.1 i * star (χ z.1 j) := by rw [hnorm, mul_one]
      · simp [hxy]
    · have hzx : x ≠ z := Ne.symm hxz
      simp [hxz, hzx]
  simp_rw [hsum]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hxy]

private lemma momTrace_sum_smul {d m : ℕ} (f : TorMom d → ℝ) (hf : Integrable f)
    (Ω : Finset (Fin d → ℤ)) (w : Fin m → ℝ) (Q : Fin m → Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    momTrace f Ω (∑ k, (w k : ℂ) • Q k) = ∑ k, w k * momTrace f Ω (Q k) := by
  have hpoint : ∀ p : TorMom d,
      f p * (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        UnitAddTorus.mFourier (y.1 - x.1) p * (∑ k, (w k : ℂ) • Q k) (x, i) (y, i)).re =
      ∑ k, w k * (f p * (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        UnitAddTorus.mFourier (y.1 - x.1) p * Q k (x, i) (y, i)).re) := by
    intro p
    have hsum : (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        UnitAddTorus.mFourier (y.1 - x.1) p * (∑ k, (w k : ℂ) • Q k) (x, i) (y, i)) =
      ∑ k, (w k : ℂ) * (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        UnitAddTorus.mFourier (y.1 - x.1) p * Q k (x, i) (y, i)) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      calc (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2, ∑ k : Fin m,
              UnitAddTorus.mFourier (y.1 - x.1) p * ((w k : ℂ) * Q k (x, i) (y, i)))
          = ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ k : Fin m, ∑ i : Fin 2,
              UnitAddTorus.mFourier (y.1 - x.1) p * ((w k : ℂ) * Q k (x, i) (y, i)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x : ↥Ω, ∑ k : Fin m, ∑ y : ↥Ω, ∑ i : Fin 2,
              UnitAddTorus.mFourier (y.1 - x.1) p * ((w k : ℂ) * Q k (x, i) (y, i)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin m, ∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
              UnitAddTorus.mFourier (y.1 - x.1) p * ((w k : ℂ) * Q k (x, i) (y, i)) :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ =>
              Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_ofReal_mul]
    ring
  unfold momTrace
  simp_rw [hpoint]
  have hint : ∀ k : Fin m, Integrable (fun p : TorMom d =>
      w k * (f p * (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
        UnitAddTorus.mFourier (y.1 - x.1) p * Q k (x, i) (y, i)).re)) := by
    intro k
    refine Integrable.const_mul ?_ (w k)
    have hc : Continuous (fun p : TorMom d =>
        (∑ x : ↥Ω, ∑ y : ↥Ω, ∑ i : Fin 2,
          UnitAddTorus.mFourier (y.1 - x.1) p * Q k (x, i) (y, i)).re) := by
      refine Complex.continuous_re.comp ?_
      refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
        continuous_finsetSum _ fun i _ => ?_
      exact (UnitAddTorus.mFourier (y.1 - x.1)).continuous.mul continuous_const
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    refine (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC p (Set.mem_univ p)) (norm_nonneg _)
  rw [integral_finsetSum _ fun k _ => hint k]
  refine Finset.sum_congr rfl fun k _ => integral_const_mul (w k) _

private lemma scaleAvg_sum_smul {m : ℕ} (n₀ s₀ : ℕ) (w : Fin m → ℝ) (g : ℕ → Fin m → ℝ) :
    scaleAvg n₀ s₀ (fun s => ∑ k, w k * g s k) = ∑ k, w k * scaleAvg n₀ s₀ (fun s => g s k) := by
  unfold scaleAvg
  have h1 : ∀ i : ℕ,
      (∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), ∑ k : Fin m, w k * g s k) =
      ∑ k : Fin m, w k * ∑ s ∈ Finset.Ico (2 ^ i * s₀) (2 ^ (i + 1) * s₀), g s k := fun i => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring

private lemma turnW_sum_smul (d : Dim) (n₀ s₀ : ℕ) (Ω : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ) {m : ℕ} (w : Fin m → ℝ)
    (Q : Fin m → Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) :
    turnW d n₀ s₀ Ω χ (∑ k, (w k : ℂ) • Q k) = ∑ k, w k * turnW d n₀ s₀ Ω χ (Q k) := by
  let Msite (z : Fin d.toNat → ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
    if d = .d3 then (if z ∈ Ω then rankOneProj (χ z) else 0)
    else HubbardPlane.signN (if z ∈ Ω then rankOneProj (χ z) else 0)
  let term (a : Fin d.toNat) (s : ℕ) (x : ↥Ω) (M : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ) : ℝ :=
    (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      Msite (x.1 + Pi.single a (s : ℤ)) - Msite (x.1 - Pi.single a (s : ℤ))) *
      Matrix.of fun r c => M (x, r) (x, c)).trace.re
  have hturn : ∀ M, turnW d n₀ s₀ Ω χ M =
      (if d = .d3 then (1 / 2 : ℝ) else 1 / 4) *
        ∑ a : Fin d.toNat, scaleAvg n₀ s₀ fun s => (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ω, term a s x M :=
    fun _ => rfl
  have hinner : ∀ a s x, term a s x (∑ k, (w k : ℂ) • Q k) = ∑ k, w k * term a s x (Q k) := by
    intro a s x
    dsimp only [term]
    have hM : (Matrix.of fun r c : Fin 2 => (∑ k, (w k : ℂ) • Q k) (x, r) (x, c)) =
        ∑ k, (w k : ℂ) • Matrix.of fun r c : Fin 2 => Q k (x, r) (x, c) := by
      ext r c
      simp [Matrix.sum_apply, Matrix.smul_apply]
    rw [hM, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [hturn]
  simp_rw [hturn, hinner]
  have hha : ∀ a : Fin d.toNat,
      scaleAvg n₀ s₀ (fun s => (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ω, ∑ k : Fin m, w k * term a s x (Q k)) =
      ∑ k : Fin m, w k * scaleAvg n₀ s₀ (fun s => (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ω, term a s x (Q k)) := by
    intro a
    have hfun : (fun s : ℕ => (1 / (s : ℝ) ^ 2) * ∑ x : ↥Ω, ∑ k : Fin m, w k * term a s x (Q k)) =
        (fun s : ℕ => ∑ k : Fin m, w k * ((1 / (s : ℝ) ^ 2) * ∑ x : ↥Ω, term a s x (Q k))) := by
      funext s
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, mul_left_comm]
    rw [hfun]
    exact scaleAvg_sum_smul n₀ s₀ w _
  simp_rw [hha]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]

private lemma multiW_continuous (d : Dim) (n₀ s₀ : ℕ) : Continuous (multiW d n₀ s₀) := by
  unfold multiW scaleAvg
  refine continuous_finsetSum _ fun a _ => continuous_const.mul <|
    continuous_finsetSum _ fun i _ => continuous_const.mul <|
      continuous_finsetSum _ fun s _ => ?_
  refine Continuous.div_const ?_ _
  exact ((UnitAddTorus.mFourier (Pi.single a (s : ℤ))).continuous.sub continuous_const).norm.pow 2

private lemma boundaryB_nonneg (d : Dim) {μ : ℝ} (hμ : 0 < μ) (Ω : Finset (Fin d.toNat → ℤ))
    (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ) :
    0 ≤ boundaryB d μ Ω χ := by
  unfold boundaryB
  refine integral_nonneg fun K => mul_nonneg ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine le_min (div_nonneg ?_ hμ.le) zero_le_one
  unfold torMomNormSq
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Complete Lemma 2.1 (equations (2.2)–(2.5) and Hook D-2).** -/
theorem lemma_2_1_proved (d : Dim) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
          η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
          ∀ (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
            (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
            (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
            IsAdmissibleGamma Ω χ Γ →
            let X := excessX d n₀ s₀ μ Ω χ Γ
            let B := C * (μ ^ (d.toReal / 2) * (Ω.card : ℝ)) ^ (1 / 2 : ℝ) * (μ⁻¹ * X) ^ (1 / 2 : ℝ) +
              C * (μ⁻¹ * X)
            c₁ * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ + c₁ * turnW d n₀ s₀ Ω χ Γ ≤ X ∧
            momTrace (posPartE d n₀ s₀ μ) Ω Γ + momTrace (negPartE d n₀ s₀ μ) Ω (projMat Ω χ - Γ) ≤ C * X ∧
            hsDistSq d n₀ s₀ μ Ω χ Γ ≤ B ∧
            0 ≤ fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ∧
            fermiRho d n₀ s₀ μ * (Ω.card : ℝ) - momTrace (fermiInd d n₀ s₀ μ) Ω Γ ≤ 3 * B ∧
            momTrace (fun p => 1 - fermiInd d n₀ s₀ μ p) Ω Γ ≤ 3 * B ∧
            impurityTrace Γ ≤ 3 * B := by
  obtain ⟨c₁', hc₁', hshift⟩ := shifted_pair_bound_proj d
  obtain ⟨C_sh, hCsh, hshell⟩ := fermi_shell_measure_bounds d
  let c₁ : ℝ := min c₁' 0.001
  have hc₁ : 0 < c₁ := lt_min hc₁' (by norm_num)
  have hθ0 : 0 < thetaVal d := by cases d <;> norm_num [thetaVal]
  let C₂ : ℝ := 1 + thetaVal d / c₁
  have hC₂ : 0 < C₂ := by positivity
  let C : ℝ := 4 * max C_sh C₂
  have hC : 0 < C := by positivity
  refine ⟨c₁, C, hc₁, hC, fun n₀ hn₀ => ?_⟩
  obtain ⟨η₁, hη₁, hshift⟩ := hshift n₀ hn₀
  obtain ⟨η₂, hη₂, hshell⟩ := hshell n₀ hn₀
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη hηle => ?_⟩
  obtain ⟨μ₁, hμ₁, hshift⟩ := hshift η hη (hηle.trans (min_le_left _ _))
  obtain ⟨μ₂, hμ₂, hshell⟩ := hshell η hη (hηle.trans (min_le_right _ _))
  refine ⟨min μ₁ μ₂, lt_min hμ₁ hμ₂, fun μ s₀ hμ hμle hs₀ h1 h2 Ω χ Γ hχ hΓ => ?_⟩
  have hshift' := hshift μ s₀ hμ (hμle.trans (min_le_left _ _)) hs₀ h1 h2 Ω χ
  have hshell' := hshell μ s₀ hμ (hμle.trans (min_le_right _ _)) hs₀ h1 h2
  -- Step 1: equation (2.2) via convex combination of projections
  obtain ⟨m, w, Q, hw0, hw1, hQ, hΓeq⟩ := convex_comb_projections_of_admissible
    (projMat_herm Ω χ) (projMat_idem Ω χ hχ) hΓ.1 hΓ.2
  have hQ_bound : ∀ k : Fin m,
      c₁ * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ + c₁ * turnW d n₀ s₀ Ω χ (Q k) ≤
        excessX d n₀ s₀ μ Ω χ (Q k) := by
    intro k
    have hQk_psd : (Q k).PosSemidef := by
      have h1 : Q k = (Q k)ᴴ * Q k := by rw [(hQ k).1, (hQ k).2.1]
      rw [h1]
      exact Matrix.posSemidef_conjTranspose_mul_self (Q k)
    have hQk_adm : IsAdmissibleGamma Ω χ (Q k) := ⟨hQk_psd, (hQ k).2.2⟩
    have hstep := hshift' (Q k) hχ hQk_adm (hQ k).2.1
    have hW0 : 0 ≤ turnW d n₀ s₀ Ω χ (Q k) :=
      (excessX_eq_pos_neg_sub_turnW d n₀ s₀ hn₀ hs₀ μ Ω χ hχ (Q k) hQk_adm).2
    have hB0 : 0 ≤ boundaryB d μ Ω χ := boundaryB_nonneg d hμ Ω χ
    have hdiff : excessX d n₀ s₀ μ Ω χ (Q k) =
        (formQ d (thetaVal d + 0.001) n₀ s₀ Ω χ (Q k) - μ * (Q k).trace.re +
          (Ω.card : ℝ) * ∫ p : TorMom d.toNat, negPartE d n₀ s₀ μ p) +
        0.001 * turnW d n₀ s₀ Ω χ (Q k) := by
      unfold excessX formQ
      ring
    have hc1a : c₁ * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ ≤
        c₁' * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hμ.le _)) hB0
    have hc1b : c₁ * turnW d n₀ s₀ Ω χ (Q k) ≤ 0.001 * turnW d n₀ s₀ Ω χ (Q k) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hW0
    linarith
  have h22 : c₁ * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ + c₁ * turnW d n₀ s₀ Ω χ Γ ≤
      excessX d n₀ s₀ μ Ω χ Γ := by
    have htr : Γ.trace.re = ∑ k, w k * (Q k).trace.re := by
      rw [hΓeq, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hXsum : excessX d n₀ s₀ μ Ω χ Γ = ∑ k, w k * excessX d n₀ s₀ μ Ω χ (Q k) := by
      unfold excessX formQ
      rw [hΓeq, momTrace_sum_smul _ ((multiW_continuous d n₀ s₀).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) Ω w Q,
        turnW_sum_smul, ← hΓeq, htr]
      have hconst : (Ω.card : ℝ) * ∫ p : TorMom d.toNat, negPartE d n₀ s₀ μ p =
          ∑ k, w k * ((Ω.card : ℝ) * ∫ p : TorMom d.toNat, negPartE d n₀ s₀ μ p) := by
        rw [← Finset.sum_mul, hw1, one_mul]
      conv_lhs => rw [hconst]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum]
      congr 1
      · congr 1
        · congr 1
          exact Finset.sum_congr rfl fun k _ => by ring
        · exact Finset.sum_congr rfl fun k _ => by ring
    have hWsum : turnW d n₀ s₀ Ω χ Γ = ∑ k, w k * turnW d n₀ s₀ Ω χ (Q k) := by
      rw [hΓeq, turnW_sum_smul]
    have hBsum : c₁ * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ =
        ∑ k, w k * (c₁ * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ) := by
      rw [← Finset.sum_mul, hw1, one_mul]
    rw [hXsum, hWsum, hBsum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hmul := mul_le_mul_of_nonneg_left (hQ_bound k) (hw0 k)
    linarith
  -- Step 2: equation (2.3)
  obtain ⟨hXdecomp, hW0⟩ := excessX_eq_pos_neg_sub_turnW d n₀ s₀ hn₀ hs₀ μ Ω χ hχ Γ hΓ
  have hB0 : 0 ≤ boundaryB d μ Ω χ := boundaryB_nonneg d hμ Ω χ
  have hBterm : 0 ≤ c₁ * μ ^ (1 + d.toReal / 2) * boundaryB d μ Ω χ :=
    mul_nonneg (mul_nonneg hc₁.le (Real.rpow_nonneg hμ.le _)) hB0
  have hX0 : 0 ≤ excessX d n₀ s₀ μ Ω χ Γ := by
    have : 0 ≤ c₁ * turnW d n₀ s₀ Ω χ Γ := mul_nonneg hc₁.le hW0
    linarith
  have h23_C2 : momTrace (posPartE d n₀ s₀ μ) Ω Γ + momTrace (negPartE d n₀ s₀ μ) Ω (projMat Ω χ - Γ) ≤
      C₂ * excessX d n₀ s₀ μ Ω χ Γ := by
    have hWle : turnW d n₀ s₀ Ω χ Γ ≤ excessX d n₀ s₀ μ Ω χ Γ / c₁ := by
      rw [le_div_iff₀ hc₁]
      linarith
    have hmul : thetaVal d * turnW d n₀ s₀ Ω χ Γ ≤ (thetaVal d / c₁) * excessX d n₀ s₀ μ Ω χ Γ := by
      have := mul_le_mul_of_nonneg_left hWle hθ0.le
      linarith [mul_div_assoc (thetaVal d) (excessX d n₀ s₀ μ Ω χ Γ) c₁,
        div_mul_eq_mul_div (thetaVal d) c₁ (excessX d n₀ s₀ μ Ω χ Γ)]
    change _ ≤ (1 + thetaVal d / c₁) * excessX d n₀ s₀ μ Ω χ Γ
    linarith
  have h23 : momTrace (posPartE d n₀ s₀ μ) Ω Γ + momTrace (negPartE d n₀ s₀ μ) Ω (projMat Ω χ - Γ) ≤
      C * excessX d n₀ s₀ μ Ω χ Γ := by
    have hC2le : C₂ ≤ C := by
      change C₂ ≤ 4 * max C_sh C₂
      have := le_max_right C_sh C₂
      linarith
    exact h23_C2.trans (mul_le_mul_of_nonneg_right hC2le hX0)
  -- Step 3: equations (2.4) and (2.5)
  have h24 := lemma_2_1_part_iv d n₀ s₀ hμ hCsh hC₂
    (fun τ hτ hτ1 => (hshell' τ hτ hτ1).1)
    (fun τ hτ hτ1 => (hshell' τ hτ hτ1).2)
    Ω χ hχ Γ hΓ hX0 h23_C2
  exact ⟨h22, h23, h24.1, h24.2.1, h24.2.2.1, h24.2.2.2.1, h24.2.2.2.2⟩

/-- **Complete Lemma 2.2 (parts (a) and (b), and Hook D-3).** -/
theorem lemma_2_2_proved (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
          η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η →
          ∀ (Ω : Finset (Fin d.toNat → ℤ)) (χ : (Fin d.toNat → ℤ) → Fin 2 → ℂ)
            (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
            (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
            IsAdmissibleGamma Ω χ Γ →
            (∀ y : Fin d.toNat → ℤ,
              ∑' x : Fin d.toNat → ℤ, ∑ a : Fin 3, (magField Ω χ (x + y) a - magField Ω χ x a) ^ 2 ≤
                4 * (1 + μ * ∑ j : Fin d.toNat, ((y j : ℤ) : ℝ) ^ 2) * boundaryB d μ Ω χ) ∧
            (∀ B : Finset (Fin d.toNat → ℤ), B ⊆ Ω → VanishesOn B Γ →
              fermiRho d n₀ s₀ μ * (B.card : ℝ) ≤
                hsDistSq d n₀ s₀ μ Ω χ Γ +
                  C * fermiRho d n₀ s₀ μ * ((Ω.card : ℝ) * boundaryB d μ Ω χ) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hsh⟩ := fermi_shell_shift_bound d
  refine ⟨C, hC, fun n₀ hn₀ => ?_⟩
  obtain ⟨η₀, hη₀, hsh⟩ := hsh n₀ hn₀
  refine ⟨η₀, hη₀, fun η hη hη₀ => ?_⟩
  obtain ⟨μ₀, hμ₀, hsh⟩ := hsh η hη hη₀
  refine ⟨μ₀, hμ₀, fun μ s₀ hμ hμ₀ hs₀ h1 h2 Ω χ Γ hχ hΓ => ?_⟩
  exact ⟨fun y => lemma_2_2_part_a d hμ Ω χ y,
    fun B hB hvan => lemma_2_2_part_b_of_shell d n₀ s₀ hμ hC.le (hsh μ s₀ hμ hμ₀ hs₀ h1 h2) Ω χ hχ Γ hΓ B hB hvan⟩

end HubbardFerro.Excess
