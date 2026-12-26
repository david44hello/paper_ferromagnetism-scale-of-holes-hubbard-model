-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PhaseDefs
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import HubbardCoexistence.Phys.Bot

/-! # Mixed ground states are mixtures of ground vectors -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

/-! ### Vector states -/

/-- Expectations in the state of a vector. -/
theorem trace_mul_pureOp {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Module.End ℂ (Fock ι))
    (ψ : Fock ι) : LinearMap.trace ℂ (Fock ι) (B * pureOp ψ) = ⟪ψ, B ψ⟫_ℂ := by
  have h : B * pureOp ψ = (innerₛₗ ℂ ψ).smulRight (B ψ) := by
    ext1 χ
    simp [pureOp]
  rw [h, LinearMap.trace_smulRight]
  simp

private lemma pureOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ χ : Fock ι) :
    pureOp ψ χ = ⟪ψ, χ⟫_ℂ • ψ := rfl

/-- The ground energy bounds the expectation in every unit vector of the subspace. -/
private lemma groundEnergy_le_expect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) {K : Submodule ℂ (Fock ι)} {ψ : Fock ι} (hK : ψ ∈ K)
    (h1 : ‖ψ‖ = 1) : groundEnergy A K ≤ expect A ψ := by
  refine csInf_le ⟨-‖LinearMap.toContinuousLinearMap A‖, ?_⟩ ⟨ψ, hK, h1, rfl⟩
  rintro r ⟨χ, -, hχ, rfl⟩
  have h2 : ‖⟪χ, A χ⟫_ℂ‖ ≤ ‖LinearMap.toContinuousLinearMap A‖ := by
    refine (norm_inner_le_norm χ (A χ)).trans ?_
    have h3 := (LinearMap.toContinuousLinearMap A).le_opNorm χ
    rw [LinearMap.coe_toContinuousLinearMap', hχ, mul_one] at h3
    rw [hχ, one_mul]
    exact h3
  have h4 := (abs_le.1 (Complex.abs_re_le_norm ⟪χ, A χ⟫_ℂ)).1
  linarith

/-! ### Spectral decomposition of a ground state -/

/-- Every ground state is a finite convex combination of ground vectors. -/
theorem ground_state_mixture {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Module.End ℂ (Fock ι))
    (K : Submodule ℂ (Fock ι)) (ρ : Module.End ℂ (Fock ι)) (hρ : IsGroundState A K ρ) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (ψ : Fin n → Fock ι), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, IsGroundVector A K (ψ i)) ∧ ρ = ∑ i, (w i : ℂ) • pureOp (ψ i) := by
  obtain ⟨hpos, htr, hran, hE⟩ := hρ
  have hsym : ρ.IsSymmetric := hpos.isSymmetric
  set n := Module.finrank ℂ (Fock ι) with hn
  set b : OrthonormalBasis (Fin n) ℂ (Fock ι) := hsym.eigenvectorBasis hn.symm
  set w : Fin n → ℝ := hsym.eigenvalues hn.symm
  have hb : ∀ i, ρ (b i) = (w i : ℂ) • b i := fun i => hsym.apply_eigenvectorBasis hn.symm i
  have hb1 : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hw : ∀ i, 0 ≤ w i := fun i => hpos.nonneg_eigenvalues hn.symm i
  -- the spectral decomposition
  have hdec : ρ = ∑ i, (w i : ℂ) • pureOp (b i) := by
    refine b.toBasis.ext fun j => ?_
    rw [OrthonormalBasis.coe_toBasis, hb, LinearMap.sum_apply, Finset.sum_eq_single j]
    · rw [LinearMap.smul_apply, pureOp_apply, inner_self_eq_norm_sq_to_K, hb1]
      simp
    · intro i _ hij
      rw [LinearMap.smul_apply, pureOp_apply, b.orthonormal.2 hij, zero_smul, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have htrB : ∀ B : Module.End ℂ (Fock ι),
      LinearMap.trace ℂ (Fock ι) (B * ρ) = ∑ i, (w i : ℂ) * ⟪b i, B (b i)⟫_ℂ := by
    intro B
    conv_lhs => rw [hdec]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, map_smul, trace_mul_pureOp, smul_eq_mul]
  -- the weights add up to one
  have hsum : ∑ i, w i = 1 := by
    have h1 := htrB 1
    rw [one_mul, htr] at h1
    have h2 : ∀ i, ⟪b i, (1 : Module.End ℂ (Fock ι)) (b i)⟫_ℂ = 1 := by
      intro i
      rw [Module.End.one_apply, inner_self_eq_norm_sq_to_K, hb1]
      simp
    simp only [h2, mul_one] at h1
    exact_mod_cast h1.symm
  -- eigenvectors of positive weight lie in `K`
  have hmem : ∀ i, 0 < w i → b i ∈ K := by
    intro i hi
    refine hran ⟨((w i : ℂ))⁻¹ • b i, ?_⟩
    rw [map_smul, hb, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hi.ne'), one_smul]
  -- and have minimal expectation
  have hE' : ∑ i, w i * expect A (b i) = groundEnergy A K := by
    rw [← hE, stateExpect, htrB, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul, expect]
  have hterm : ∀ i, 0 ≤ w i * (expect A (b i) - groundEnergy A K) := by
    intro i
    rcases (hw i).eq_or_lt with h0 | hi
    · rw [← h0, zero_mul]
    · exact mul_nonneg hi.le (sub_nonneg.2 (groundEnergy_le_expect A (hmem i hi) (hb1 i)))
  have hzero : ∑ i, w i * (expect A (b i) - groundEnergy A K) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, hE']
    ring
  have hground : ∀ i, 0 < w i → IsGroundVector A K (b i) := by
    intro i hi
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).1 hzero i (Finset.mem_univ i)
    refine ⟨hmem i hi, hb1 i, ?_⟩
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hi.ne'
    · linarith
  -- vectors of weight zero are replaced by one of positive weight
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < w i := by
    by_contra hcon
    push Not at hcon
    have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hcon i
    linarith
  refine ⟨n, w, fun i => if 0 < w i then b i else b i₀, hw, hsum, fun i => ?_, ?_⟩
  · by_cases hi : 0 < w i
    · simp only [ite_eq_left hi]
      exact hground i hi
    · simp only [ite_eq_right hi]
      exact hground i₀ hi₀
  · conv_lhs => rw [hdec]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 0 < w i
    · simp only [ite_eq_left hi]
    · have h0 : w i = 0 := le_antisymm (not_lt.1 hi) (hw i)
      simp only [h0, Complex.ofReal_zero, zero_smul]

/-! ### Mixtures -/

/-- The averaged spin matrices are linear in the state. -/
theorem torusFamily_sum {d L n : ℕ} [NeZero L] (w : Fin n → ℂ)
    (ρ : Fin n → Module.End ℂ (Fock (Site d L × Fin 2))) (W : Window d) (σ τ : W → Fin 2) :
    torusFamily (∑ i, w i • ρ i) W σ τ = ∑ i, w i * torusFamily (ρ i) W σ τ := by
  simp only [torusFamily, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

/-- The window matrix of a real multiple of a vector. -/
private lemma windowMat_smul {d L : ℕ} [NeZero L] (c : ℝ) (φ : TJConf (Site d L) → ℂ)
    (x : Site d L) (W : Window d) (σ τ : W → Fin 2) :
    windowMat (fun η => c • φ η) x W σ τ = ((c ^ 2 : ℝ) : ℂ) * windowMat φ x W σ τ := by
  rw [windowMat, windowMat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  split_ifs
  · rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  · rw [mul_zero]

/-- Convex combinations of states with ensembles have ensembles, with the same constant. -/
theorem hasEnsemble_mixture {d : Dim} {L n h : ℕ} [NeZero L] {U C : ℝ} (w : Fin n → ℝ)
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (ρ : Fin n → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
    (hρ : ∀ i, HasEnsemble d L U h C (torusFamily (ρ i))) :
    HasEnsemble d L U h C (torusFamily (∑ i, (w i : ℂ) • ρ i)) := by
  choose m Φ k hsupp hnorm hen hen' hk hwin using hρ
  -- the disjoint union of the ensembles, with weights `√w i`
  let e : Fin (Fintype.card (Σ i, Fin (m i))) ≃ Σ i, Fin (m i) := (Fintype.equivFin _).symm
  have hsq : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (h0 i)
  -- sums over the union
  have hreal : ∀ f : (Σ i, Fin (m i)) → ℝ, ∑ ω, f (e ω) = ∑ i, ∑ ω, f ⟨i, ω⟩ := fun f => by
    rw [e.sum_comp, Fintype.sum_sigma]
  have hcplx : ∀ f : (Σ i, Fin (m i)) → ℂ, ∑ ω, f (e ω) = ∑ i, ∑ ω, f ⟨i, ω⟩ := fun f => by
    rw [e.sum_comp, Fintype.sum_sigma]
  -- convex combinations of inequalities with a common error
  have hconv : ∀ (a b : Fin n → ℝ) (c : ℝ), (∀ i, a i ≤ b i + c) →
      ∑ i, w i * a i ≤ ∑ i, w i * b i + c := by
    intro a b c hab
    calc ∑ i, w i * a i ≤ ∑ i, w i * (b i + c) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hab i) (h0 i)
      _ = ∑ i, w i * b i + c := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]
  refine ⟨_, fun ω η => Real.sqrt (w (e ω).1) • Φ (e ω).1 (e ω).2 η, fun ω => k (e ω).1 (e ω).2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω η hη
    simp only [hsupp (e ω).1 (e ω).2 η hη, smul_zero]
  · simp only [nsq_smul, hsq]
    rw [hreal fun p => w p.1 * nsq (Φ p.1 p.2)]
    simp only [← Finset.mul_sum, hnorm, mul_one, h1]
  · simp only [nsq_smul, qf_smul, hsq]
    rw [hreal fun p => w p.1 * qf _ (Φ p.1 p.2),
      hreal fun p => eTJ _ (exchangeJ U) (h + k p.1 p.2) * (w p.1 * nsq (Φ p.1 p.2))]
    simp only [mul_left_comm _ (w _), ← Finset.mul_sum]
    exact hconv _ _ _ hen
  · simp only [nsq_smul, qf_smul, hsq]
    rw [hreal fun p => w p.1 * qf _ (Φ p.1 p.2) +
      2 * d.toNat * k p.1 p.2 * (w p.1 * nsq (Φ p.1 p.2))]
    simp only [mul_left_comm _ (w _), ← mul_add, ← Finset.mul_sum]
    refine (hconv _ _ _ hen').trans_eq ?_
    rw [← Finset.sum_mul, h1, one_mul]
  · simp only [nsq_smul, hsq]
    rw [hreal fun p => (k p.1 p.2 : ℝ) * (w p.1 * nsq (Φ p.1 p.2))]
    simp only [mul_left_comm _ (w _), ← Finset.mul_sum]
    have := hconv _ (fun _ => 0) _ fun i => (hk i).trans_eq (zero_add _).symm
    simpa using this
  · intro W σ τ hW
    have hsum : ((L : ℂ) ^ d.toNat)⁻¹ * ∑ x, ∑ ω,
        windowMat (fun η => Real.sqrt (w (e ω).1) • Φ (e ω).1 (e ω).2 η) x W σ τ =
        ∑ i, (w i : ℂ) * (((L : ℂ) ^ d.toNat)⁻¹ * ∑ x, ∑ ω, windowMat (Φ i ω) x W σ τ) := by
      have hx : ∀ x, ∑ ω, windowMat (fun η => Real.sqrt (w (e ω).1) • Φ (e ω).1 (e ω).2 η) x W σ τ =
          ∑ i, ∑ ω, (w i : ℂ) * windowMat (Φ i ω) x W σ τ := by
        intro x
        simp only [windowMat_smul, hsq]
        exact hcplx fun p => (w p.1 : ℂ) * windowMat (Φ p.1 p.2) x W σ τ
      simp only [hx]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [torusFamily_sum, hsum, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    calc _ ≤ ∑ i, w i * (C * W.card / U) := by
          refine norm_sum_le_of_le _ fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 i)]
          exact mul_le_mul_of_nonneg_left (hwin i W σ τ hW) (h0 i)
      _ = C * W.card / U := by rw [← Finset.sum_mul, h1, one_mul]

end HubbardCoexistence.Phys
