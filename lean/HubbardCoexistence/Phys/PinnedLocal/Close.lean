-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedLocal.Cutoff
public import HubbardCoexistence.Phys.PinnedLocal.Expect
import Mathlib

/-! # Comparing a state with its normalized localization -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Pinned

open scoped BigOperators InnerProductSpace

section TotalVariation

variable {κ : Type*} [Fintype κ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Change of the weights when a normalized state is multiplied by `c f`, `|f| ≤ 1`. -/
lemma tv_le (φ : κ → H) (f : κ → ℝ) (hf : ∀ s, f s ^ 2 ≤ 1) (h1 : nsq φ = 1) {β c : ℝ}
    (hβ : nsq (fun s => f s • φ s) = 1 - β) (hc : c ^ 2 * (1 - β) = 1) (hβ0 : 0 ≤ β) :
    ∑ s, |1 - (c * f s) ^ 2| * ‖φ s‖ ^ 2 ≤ 2 * β := by
  have hc1 : 1 ≤ c ^ 2 := by nlinarith [sq_nonneg c]
  have hs : ∀ s, |1 - (c * f s) ^ 2| * ‖φ s‖ ^ 2 ≤
      ‖φ s‖ ^ 2 + (c ^ 2 - 2) * ‖f s • φ s‖ ^ 2 := by
    intro s
    have hn : ‖f s • φ s‖ ^ 2 = f s ^ 2 * ‖φ s‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have ha : |1 - (c * f s) ^ 2| ≤ 1 + (c ^ 2 - 2) * f s ^ 2 := by
      have h2 := hf s
      have h3 := sq_nonneg (f s)
      rw [abs_le]
      constructor <;> nlinarith
    rw [hn]
    calc |1 - (c * f s) ^ 2| * ‖φ s‖ ^ 2 ≤ (1 + (c ^ 2 - 2) * f s ^ 2) * ‖φ s‖ ^ 2 := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum fun s _ => hs s).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  change nsq φ + (c ^ 2 - 2) * nsq (fun s => f s • φ s) ≤ _
  rw [h1, hβ]
  nlinarith

end TotalVariation

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma vacProb_smul (x : V) (f : TJConf V → ℝ) (φ : TJConf V → H) :
    vacProb x (fun η => f η • φ η) = ∑ η, if η x = none then f η ^ 2 * ‖φ η‖ ^ 2 else 0 := by
  unfold vacProb
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The vacancy distributions are close. -/
lemma vac_close (φ : TJConf V → H) (hφ : SuppOn (fun η => (holes η).card = 1) φ) (f : TJConf V → ℝ) :
    ∑ x, |vacProb x φ - vacProb x (fun η => f η • φ η)| ≤ ∑ η, |1 - f η ^ 2| * ‖φ η‖ ^ 2 := by
  have h1 : ∀ x, |vacProb x φ - vacProb x (fun η => f η • φ η)| ≤
      ∑ η, if η x = none then |1 - f η ^ 2| * ‖φ η‖ ^ 2 else 0 := by
    intro x
    rw [vacProb_smul]
    unfold vacProb
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ => ?_)
    split_ifs
    · rw [← one_sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖φ η‖)]
    · simp
  refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun η _ => ?_
  by_cases h : (holes η).card = 1
  · rw [← Finset.sum_filter, Finset.sum_const]
    change (holes η).card • _ ≤ _
    rw [h, one_smul]
  · simp [hφ η h]

/-- The singlet expectations are close if the multiplier only depends on the vacancies. -/
lemma singlet_close (φ : TJConf V → H) (f : TJConf V → ℝ)
    (hf : ∀ η η' : TJConf V, holes η = holes η' → f η = f η') (x y : V) :
    |singletIn x y (fun _ => True) φ - singletIn x y (fun _ => True) (fun η => f η • φ η)| ≤
      ∑ η, |1 - f η ^ 2| * ‖φ η‖ ^ 2 := by
  let ψ : TJConf V → H := fun η => Real.sqrt |1 - f η ^ 2| • φ η
  have hψ : ∀ η, ‖ψ η‖ ^ 2 = |1 - f η ^ 2| * ‖φ η‖ ^ 2 := fun η => by
    change ‖Real.sqrt |1 - f η ^ 2| • φ η‖ ^ 2 = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (abs_nonneg _)]
  have hle := Crossover.sngl_le_nsq x y ψ
  have hn : nsq ψ = ∑ η, |1 - f η ^ 2| * ‖φ η‖ ^ 2 := Finset.sum_congr rfl fun η _ => hψ η
  rw [← hn]
  refine le_trans ?_ hle
  unfold singletIn Crossover.sngl
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ => ?_)
  by_cases h : η x ≠ none ∧ η y ≠ none
  · have hs : f (swapAt x y η) = f η := hf _ _ (Crossover.holes_swapAt h.1 h.2)
    rw [ite_eq_left ⟨trivial, h⟩, ite_eq_left ⟨trivial, h⟩, ite_eq_left h]
    simp only [ψ, hs]
    rw [← smul_sub, ← smul_sub, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (abs_nonneg _)]
    have e : ‖φ (swapAt x y η) - φ η‖ ^ 2 / 4 - f η ^ 2 * ‖φ (swapAt x y η) - φ η‖ ^ 2 / 4 =
        (1 - f η ^ 2) * (‖φ (swapAt x y η) - φ η‖ ^ 2 / 4) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖φ (swapAt x y η) - φ η‖ ^ 2 / 4)]
    exact le_of_eq (by ring)
  · rw [ite_eq_right fun h' => h h'.2, ite_eq_right fun h' => h h'.2, ite_eq_right h]
    simp

omit [InnerProductSpace ℝ H] in
lemma pairSum_eq (D : Finset V) (φ : TJConf V → H) :
    pairSum D φ = ∑ x ∈ D, ∑ y ∈ D, if x ≠ y then singletIn x y (fun _ => True) φ else 0 := by
  unfold pairSum singletIn
  simp only [true_and]

lemma pairSum_close (D : Finset V) (φ : TJConf V → H) (f : TJConf V → ℝ)
    (hf : ∀ η η' : TJConf V, holes η = holes η' → f η = f η') :
    |pairSum D φ - pairSum D (fun η => f η • φ η)| ≤
      (D.card : ℝ) ^ 2 * ∑ η, |1 - f η ^ 2| * ‖φ η‖ ^ 2 := by
  set t := ∑ η, |1 - f η ^ 2| * ‖φ η‖ ^ 2 with ht
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun _ _ => by positivity
  rw [pairSum_eq, pairSum_eq, ← Finset.sum_sub_distrib]
  have : ∀ x ∈ D, |(∑ y ∈ D, if x ≠ y then singletIn x y (fun _ => True) φ else 0) -
      ∑ y ∈ D, if x ≠ y then singletIn x y (fun _ => True) (fun η => f η • φ η) else 0| ≤
        D.card * t := by
    intro x _
    rw [← Finset.sum_sub_distrib, ← nsmul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun y _ => ?_)
    split_ifs
    · exact singlet_close φ f hf x y
    · simpa using ht0
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ this).trans ?_)
  rw [nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- The normalized squared spin of `D` in a state with one vacancy, up to `1 / |D|`. -/
lemma spin_ratio {N Q S E : ℝ} (hN : 1 ≤ N) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hE : E = N ^ 2 / 4 + N / 2 - (N / 2 + 1 / 4) * Q - S) :
    |E / N ^ 2 - (1 / 4 - S / N ^ 2)| ≤ 1 / N := by
  have hN0 : 0 < N := by linarith
  have e : E / N ^ 2 - (1 / 4 - S / N ^ 2) = (N / 2 - (N / 2 + 1 / 4) * Q) / N ^ 2 := by
    rw [hE]; field_simp; ring
  have e2 : 1 / N = N / N ^ 2 := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : 0 < N ^ 2), e2]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [abs_le]
  constructor <;> nlinarith

end HubbardCoexistence.Phys.Pinned
