-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Bridge.Operators
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! # The lattice operators on amplitudes -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Occupation number of a site. -/
def siteOcc (S : Conf V) (x : V) : ℂ := ∑ σ : Fin 2, if (x, σ) ∈ S then 1 else 0

theorem siteNumber_apply (x : V) (ψ : Fock (V × Fin 2)) (S : Conf V) :
    siteNumber x ψ S = siteOcc S x * ψ S := by
  unfold siteNumber siteOcc
  rw [end_sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [create_annihilate_self_apply]
  split_ifs <;> simp

theorem siteNumber_sub_one_apply (x : V) (ψ : Fock (V × Fin 2)) (S : Conf V) :
    (siteNumber x - 1) ψ S = (siteOcc S x - 1) * ψ S := by
  rw [LinearMap.sub_apply, PiLp.sub_apply, siteNumber_apply, Module.End.one_apply]
  ring

theorem singleOp_apply (x : V) (ψ : Fock (V × Fin 2)) (S : Conf V) :
    singleOp x ψ S = siteOcc S x * (2 - siteOcc S x) * ψ S := by
  unfold singleOp
  rw [Module.End.mul_apply, siteNumber_apply, LinearMap.sub_apply, PiLp.sub_apply, siteNumber_apply]
  have h : (2 : Module.End ℂ (Fock (V × Fin 2))) ψ S = 2 * ψ S := by
    rw [show (2 : Module.End ℂ (Fock (V × Fin 2))) = 1 + 1 from one_add_one_eq_two.symm,
      LinearMap.add_apply, PiLp.add_apply, Module.End.one_apply]
    ring
  rw [h]
  ring

theorem onSite_apply (x : V) (ψ : Fock (V × Fin 2)) (S : Conf V) :
    ((siteNumber x - 1) ^ 2 : Module.End ℂ (Fock (V × Fin 2))) ψ S = if IsDefect S x then ψ S else 0 := by
  rw [sq, Module.End.mul_apply, siteNumber_sub_one_apply, siteNumber_sub_one_apply]
  unfold siteOcc IsDefect
  rw [Fin.sum_univ_two]
  by_cases h0 : (x, (0 : Fin 2)) ∈ S <;> by_cases h1 : (x, (1 : Fin 2)) ∈ S <;> simp [h0, h1]

/-- The hopping operator on amplitudes. -/
theorem hoppingOp_apply (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : Fock (V × Fin 2))
    (S : Conf V) : hoppingOp G ψ S =
      -∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ σ : Fin 2, (create (x, σ) * annihilate (y, σ)) ψ S else 0 := by
  unfold hoppingOp
  rw [LinearMap.neg_apply, PiLp.neg_apply, end_sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [end_sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [end_ite_apply, end_sum_apply]

/-- One hop term of the Hubbard matrix acting on amplitudes. -/
theorem hopTerm_sum (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : Fock (V × Fin 2)) (S' : Conf V)
    (x y : V) (σ : Fin 2) :
    ∑ S : Conf V, ((if G.Adj x y ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S
        then hopAmp (stdSign (V × Fin 2)) (x, σ) (y, σ) S else 0 : ℝ) : ℂ) * ψ S =
      if G.Adj x y then (create (x, σ) * annihilate (y, σ)) ψ S' else 0 := by
  by_cases hadj : G.Adj x y
  swap
  · rw [ite_eq_right hadj]
    exact Finset.sum_eq_zero fun S _ => by simp [hadj]
  have hne : ((x, σ) : V × Fin 2) ≠ (y, σ) := fun h => G.ne_of_adj hadj (Prod.ext_iff.mp h).1
  rw [ite_eq_left hadj, create_annihilate_apply hne]
  simp_rw [hopTerm_reverse _ G S' _ x y σ]
  by_cases h : (x, σ) ∈ S' ∧ (y, σ) ∉ S'
  · rw [ite_eq_left h, Finset.sum_eq_single (hopTo (y, σ) (x, σ) S')]
    · rw [ite_eq_left ⟨hadj.symm, h.1, h.2, rfl⟩]
    · intro S _ hS
      rw [ite_eq_right fun h' => hS h'.2.2.2, Complex.ofReal_zero, zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [ite_eq_right fun h' => h ⟨h'.2.1, h'.2.2.1⟩, Complex.ofReal_zero, zero_mul]

/-- The Hubbard Hamiltonian acts on amplitudes through `hubMat`. -/
theorem hubbardOp_apply (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (ψ : Fock (V × Fin 2))
    (S' : Conf V) :
    hubbardOp G U ψ S' = ∑ S, (hubMat (stdSign (V × Fin 2)) G U S' S : ℂ) * ψ S := by
  have h1 : ∑ S, ((if S' = S then U / 2 * defects S else 0 : ℝ) : ℂ) * ψ S =
      ((U / 2 : ℝ) : ℂ) * ∑ x : V, if IsDefect S' x then ψ S' else 0 := by
    rw [Finset.sum_eq_single S']
    · rw [ite_eq_left rfl, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      unfold defects
      push_cast
      ring
    · intro S _ hS; rw [ite_eq_right hS.symm, Complex.ofReal_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ S, ((∑ x : V, ∑ y : V, ∑ σ : Fin 2,
      if G.Adj x y ∧ (y, σ) ∈ S ∧ (x, σ) ∉ S ∧ S' = hopTo (x, σ) (y, σ) S
        then hopAmp (stdSign (V × Fin 2)) (x, σ) (y, σ) S else 0 : ℝ) : ℂ) * ψ S =
      ∑ x : V, ∑ y : V, if G.Adj x y then
        ∑ σ : Fin 2, (create (x, σ) * annihilate (y, σ)) ψ S' else 0 := by
    simp_rw [Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    simp_rw [hopTerm_sum]
    split_ifs <;> simp
  unfold hubMat
  simp_rw [Complex.ofReal_sub, sub_mul]
  rw [Finset.sum_sub_distrib, h1, h2]
  unfold hubbardOp
  rw [LinearMap.add_apply, PiLp.add_apply, hoppingOp_apply, LinearMap.smul_apply, PiLp.smul_apply,
    end_sum_apply, smul_eq_mul]
  simp_rw [onSite_apply]
  ring

/-! ### The exchange operator -/

/-- The scalar product of two spins in terms of the exchange `c†_{xσ} c_{xτ} c†_{yτ} c_{yσ}`. -/
theorem spin_dot (x y : V) :
    ∑ a : Fin 3, spinOp a x * spinOp a y =
      (1 / 2 : ℂ) • ∑ σ : Fin 2, ∑ τ : Fin 2, (create (x, σ) * annihilate (x, τ)) *
        (create (y, τ) * annihilate (y, σ)) - (1 / 4 : ℂ) • (siteNumber x * siteNumber y) := by
  unfold spinOp siteNumber
  simp only [Fin.sum_univ_three, Fin.sum_univ_two]
  generalize create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2)) = a1
  generalize create (x, (0 : Fin 2)) * annihilate (x, (1 : Fin 2)) = b1
  generalize create (x, (1 : Fin 2)) * annihilate (x, (0 : Fin 2)) = c1
  generalize create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2)) = d1
  generalize create (y, (0 : Fin 2)) * annihilate (y, (0 : Fin 2)) = a2
  generalize create (y, (0 : Fin 2)) * annihilate (y, (1 : Fin 2)) = b2
  generalize create (y, (1 : Fin 2)) * annihilate (y, (0 : Fin 2)) = c2
  generalize create (y, (1 : Fin 2)) * annihilate (y, (1 : Fin 2)) = d2
  simp only [pauli, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
    zero_div, zero_smul, add_zero, zero_add, mul_add, add_mul, smul_mul_smul_comm]
  match_scalars <;> ring_nf <;> simp <;> norm_num

end HubbardCoexistence.Phys
