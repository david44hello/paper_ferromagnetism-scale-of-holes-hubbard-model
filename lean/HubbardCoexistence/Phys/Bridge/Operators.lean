-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Gauge
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Fock space operators in the occupation basis

The action of `c†_a c_b` on amplitudes, and the identification of an operator ground energy with a
variational bottom. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

section Fermions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem annihilate_apply (i : ι) (ψ : Fock ι) (S : Finset ι) :
    annihilate i ψ S = if i ∈ S then 0 else (jwSign i S : ℂ) * ψ (insert i S) := rfl

theorem create_apply (i : ι) (ψ : Fock ι) (S : Finset ι) :
    create i ψ S = if i ∈ S then (jwSign i (S.erase i) : ℂ) * ψ (S.erase i) else 0 := by
  have h : create i ψ S = ⟪EuclideanSpace.single S (1 : ℂ), create i ψ⟫_ℂ := by
    rw [EuclideanSpace.inner_single_left]; simp
  rw [h, create, LinearMap.adjoint_inner_right, PiLp.inner_apply]
  have hterm : ∀ T : Finset ι,
      ⟪annihilate i (EuclideanSpace.single S (1 : ℂ)) T, ψ T⟫_ℂ =
        if i ∉ T ∧ insert i T = S then (jwSign i T : ℂ) * ψ T else 0 := by
    intro T
    rw [annihilate_apply]
    by_cases hT : i ∈ T
    · simp [hT]
    · by_cases hS : insert i T = S
      · simp [hT, hS, mul_comm]
      · simp [hT, hS]
  simp_rw [hterm]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, Finset.sum_eq_single (S.erase i)]
    · rw [ite_eq_left ⟨Finset.notMem_erase _ _, Finset.insert_erase hi⟩]
    · intro T _ hT
      refine ite_eq_right ?_
      rintro ⟨h1, rfl⟩
      exact hT (Finset.erase_insert h1).symm
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun T _ => ite_eq_right ?_
    rintro ⟨_, rfl⟩
    exact hi (Finset.mem_insert_self _ _)

omit [DecidableEq ι] in
theorem jwSign_mul_self (i : ι) (S : Finset ι) : jwSign i S * jwSign i S = 1 :=
  prod_mul_self_eq_one S _ fun k => (stdSign ι).sq_one k i

/-- `c†_a c_b` in the occupation basis. -/
theorem create_annihilate_apply {a b : ι} (hab : a ≠ b) (ψ : Fock ι) (S : Finset ι) :
    (create a * annihilate b) ψ S =
      if a ∈ S ∧ b ∉ S then (hopAmp (stdSign ι) b a S : ℂ) * ψ (hopTo b a S) else 0 := by
  rw [Module.End.mul_apply, create_apply]
  by_cases ha : a ∈ S
  · rw [ite_eq_left ha, annihilate_apply]
    by_cases hb : b ∈ S
    · rw [ite_eq_left (Finset.mem_erase.mpr ⟨hab.symm, hb⟩), ite_eq_right fun h => h.2 hb, mul_zero]
    · rw [ite_eq_right fun h => hb (Finset.mem_of_mem_erase h), ite_eq_left ⟨ha, hb⟩, ← mul_assoc,
        ← Complex.ofReal_mul]
      congr 2
      unfold jwSign hopAmp
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => mul_comm _ _
  · rw [ite_eq_right ha, ite_eq_right fun h => ha h.1]

/-- `c†_a c_a` is the occupation number of `a`. -/
theorem create_annihilate_self_apply (a : ι) (ψ : Fock ι) (S : Finset ι) :
    (create a * annihilate a) ψ S = if a ∈ S then ψ S else 0 := by
  rw [Module.End.mul_apply, create_apply]
  by_cases ha : a ∈ S
  · rw [ite_eq_left ha, ite_eq_left ha, annihilate_apply, ite_eq_right (Finset.notMem_erase _ _),
      Finset.insert_erase ha, ← mul_assoc, ← Complex.ofReal_mul, jwSign_mul_self, Complex.ofReal_one,
      one_mul]
  · rw [ite_eq_right ha, ite_eq_right ha]

omit [DecidableEq ι] in
theorem end_sum_apply {α : Type*} (T : Finset α) (A : α → Module.End ℂ (Fock ι)) (ψ : Fock ι)
    (S : Finset ι) : (∑ i ∈ T, A i) ψ S = ∑ i ∈ T, A i ψ S := by
  simp [LinearMap.sum_apply]

omit [DecidableEq ι] in
theorem end_ite_apply (p : Prop) [Decidable p] (A : Module.End ℂ (Fock ι)) (ψ : Fock ι)
    (S : Finset ι) : (if p then A else 0) ψ S = if p then A ψ S else 0 := by
  split_ifs <;> simp

omit [DecidableEq ι] in
/-- The ground energy of an operator that acts, in signed basis vectors labelled by `κ`, through a real
matrix `M` is the variational bottom of `M`. -/
theorem groundEnergy_eq_bot {κ : Type*} [Fintype κ] {A : Module.End ℂ (Fock ι)}
    {K : Submodule ℂ (Fock ι)} {M : κ → κ → ℝ} {P : κ → Prop} (e : κ → Finset ι)
    (he : Function.Injective e) (g : κ → ℝ) (hg : ∀ k, g k * g k = 1)
    (hK : ∀ ψ : Fock ι, ψ ∈ K ↔ ∀ S, (∀ k, P k → e k ≠ S) → ψ S = 0)
    (hA : ∀ ψ ∈ K, ∀ k', P k' →
      A ψ (e k') = ∑ k, ((g k' * g k * M k' k : ℝ) : ℂ) * ψ (e k)) :
    groundEnergy A K = bot M P := by
  -- the signed amplitudes of a Fock vector
  let φ : Fock ι → κ → ℂ := fun ψ k => (g k : ℂ) * ψ (e k)
  have hsupp : ∀ ψ ∈ K, SuppOn P (φ ψ) := by
    intro ψ hψ k hk
    have : ψ (e k) = 0 := (hK ψ).mp hψ _ fun k' hk' h => hk (he h ▸ hk')
    simp [φ, this]
  have hout : ∀ ψ ∈ K, ∀ S, S ∉ Set.range e → ψ S = 0 := fun ψ hψ S hS =>
    (hK ψ).mp hψ S fun k _ h => hS ⟨k, h⟩
  have hgabs : ∀ k, ‖(g k : ℂ)‖ ^ 2 = 1 := fun k => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, hg]
  have hnorm : ∀ ψ ∈ K, nsq (φ ψ) = ‖ψ‖ ^ 2 := by
    intro ψ hψ
    rw [EuclideanSpace.norm_sq_eq]
    refine Fintype.sum_of_injective e he _ _ (fun S hS => by simp [hout ψ hψ S hS]) fun k => ?_
    rw [norm_mul, mul_pow, hgabs, one_mul]
  have hform : ∀ ψ ∈ K, (⟪ψ, A ψ⟫_ℂ).re = qf M (φ ψ) := by
    intro ψ hψ
    rw [PiLp.inner_apply, Complex.re_sum]
    symm
    refine Fintype.sum_of_injective e he _ _ (fun S hS => by simp [hout ψ hψ S hS]) fun k' => ?_
    by_cases hk' : P k'
    · rw [hA ψ hψ k' hk', inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [φ, Complex.inner, RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    · have h0 : ψ (e k') = 0 := (hK ψ).mp hψ _ fun k hk h => hk' (he h ▸ hk)
      have h1 : φ ψ k' = 0 := hsupp ψ hψ k' hk'
      simp [h0, h1]
  have hlow : ∀ r ∈ {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re}, bot M P ≤ r := by
    rintro r ⟨ψ, hψ, h1, rfl⟩
    have := bot_mul_nsq_le M P (hsupp ψ hψ)
    rwa [hnorm ψ hψ, h1, one_pow, mul_one, ← hform ψ hψ] at this
  by_cases hP : ∃ k, P k
  · obtain ⟨χ, hχ, hχ1, hχq⟩ := exists_minimizer M hP
    let ψ : Fock ι := WithLp.toLp 2 (Function.extend e (fun k => ((g k * χ k : ℝ) : ℂ)) 0)
    have hψe : ∀ k, ψ (e k) = ((g k * χ k : ℝ) : ℂ) := fun k =>
      he.extend_apply (fun k => ((g k * χ k : ℝ) : ℂ)) (0 : Finset ι → ℂ) k
    have hψK : ψ ∈ K := by
      rw [hK]
      intro S hS
      by_cases h : ∃ k, e k = S
      · obtain ⟨k, rfl⟩ := h
        rw [hψe, hχ k fun hk => hS k hk rfl, mul_zero, Complex.ofReal_zero]
      · exact Function.extend_apply' (fun k => ((g k * χ k : ℝ) : ℂ)) (0 : Finset ι → ℂ) S h
    have hφ : φ ψ = fun k => ((χ k : ℝ) : ℂ) := by
      funext k
      change (g k : ℂ) * ψ (e k) = _
      rw [hψe, ← Complex.ofReal_mul, ← mul_assoc, hg, one_mul]
    have hn : ‖ψ‖ = 1 := by
      have h1 : ‖ψ‖ ^ 2 = 1 := by
        rw [← hnorm ψ hψK, hφ, ← hχ1]
        unfold nsq
        simp
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
    have hq : bot M P = (⟪ψ, A ψ⟫_ℂ).re := by
      rw [hform ψ hψK, hφ, ← hχq]
      unfold qf
      simp [Complex.inner]
    exact le_antisymm (csInf_le ⟨_, hlow⟩ ⟨ψ, hψK, hn, hq⟩) (le_csInf ⟨_, ψ, hψK, hn, hq⟩ hlow)
  · have h1 : {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro r ⟨ψ, hψ, hn, _⟩
      have : ψ = 0 := by
        ext S; exact (hK ψ).mp hψ S fun k hk => absurd ⟨k, hk⟩ hP
      simp [this] at hn
    have h2 : {r : ℝ | ∃ ψ : κ → ℝ, SuppOn P ψ ∧ nsq ψ = 1 ∧ r = qf M ψ} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro r ⟨ψ, hψ, hn, _⟩
      have : ψ = 0 := by
        funext k; exact hψ k fun hk => hP ⟨k, hk⟩
      simp [this, nsq] at hn
    unfold groundEnergy bot
    rw [h1, h2]

end Fermions

end HubbardCoexistence.Phys
