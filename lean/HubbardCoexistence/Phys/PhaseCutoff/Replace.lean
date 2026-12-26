-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Exclusion.Sos
public import HubbardCoexistence.Phys.Crossover.Singlet
public import HubbardCoexistence.Phys.Compare.Fill
import Mathlib

/-! # Replacing the spins of a region without vacancies

The spins on `R` are replaced by a given state `D` without vacancies; the old spins are kept in a register. -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.PhaseCutoff

open scoped BigOperators InnerProductSpace
open Exclusion (edgeHop qf_tjHopMat)
open Crossover (sngl glue sum_glue glue_swap_in glue_swap_out qf_exchangeMat sngl_nonneg)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (R : V → Prop) [DecidablePred R]

/-- The trial ensemble: contents of `R` taken from `D`, the old contents kept in the register. -/
def repl (D : TJConf V → ℝ) (ψ : TJConf V → H) (ζ : TJConf V) : PiLp 2 fun _ : TJConf V => H :=
  WithLp.toLp 2 fun ρ => D (glue R ζ ρ) • ψ (glue R ρ ζ)

lemma inner_repl (D : TJConf V → ℝ) (ψ : TJConf V → H) (ζ ζ' : TJConf V) :
    ⟪repl R D ψ ζ, repl R D ψ ζ'⟫_ℝ =
      ∑ ρ, D (glue R ζ ρ) * D (glue R ζ' ρ) * ⟪ψ (glue R ρ ζ), ψ (glue R ρ ζ')⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  change ⟪D (glue R ζ ρ) • ψ (glue R ρ ζ), D (glue R ζ' ρ) • ψ (glue R ρ ζ')⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

lemma nsq_repl (D : TJConf V → ℝ) (ψ : TJConf V → H) :
    nsq (repl R D ψ) = nsq D * nsq ψ := by
  unfold nsq
  rw [← sum_glue R]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [← real_inner_self_eq_norm_sq, inner_repl]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq (D _)]

lemma sngl_repl_in {i j : V} (hi : R i) (hj : R j) (D : TJConf V → ℝ) (ψ : TJConf V → H) :
    sngl i j (repl R D ψ) = sngl i j D * nsq ψ := by
  unfold nsq sngl
  rw [← sum_glue R]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  have e1 : ∀ ρ, glue R ζ ρ i = ζ i := fun ρ => by simp [glue, hi]
  have e2 : ∀ ρ, glue R ζ ρ j = ζ j := fun ρ => by simp [glue, hj]
  simp_rw [e1, e2]
  split_ifs with h
  · rw [PiLp.norm_sq_eq_of_L2, Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [repl, PiLp.sub_apply, (glue_swap_in R hi hj ζ ρ).1, (glue_swap_in R hi hj ζ ρ).2]
    rw [← sub_smul, norm_smul, mul_pow]
    ring
  · simp

lemma sngl_repl_out {i j : V} (hi : ¬R i) (hj : ¬R j) (D : TJConf V → ℝ) (ψ : TJConf V → H) :
    sngl i j (repl R D ψ) = nsq D * sngl i j ψ := by
  unfold nsq sngl
  rw [← sum_glue R]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  have e1 : ∀ ρ, glue R ρ ζ i = ζ i := fun ρ => by simp [glue, hi]
  have e2 : ∀ ρ, glue R ρ ζ j = ζ j := fun ρ => by simp [glue, hj]
  simp_rw [e1, e2]
  split_ifs with h
  · rw [PiLp.norm_sq_eq_of_L2, Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [repl, PiLp.sub_apply, (glue_swap_out R hi hj ζ ρ).1, (glue_swap_out R hi hj ζ ρ).2]
    rw [← smul_sub, norm_smul, mul_pow]
    ring
  · simp

/-- Where the ensemble does not vanish, the vacancies of the new configuration are those of the old one. -/
lemma holes_glue {D : TJConf V → ℝ} {ψ : TJConf V → H} (hD : SuppOn (fun η => holes η = ∅) D)
    (hψ : SuppOn (fun η => ∀ x, R x → η x ≠ none) ψ) {ζ ρ : TJConf V}
    (h : D (glue R ζ ρ) • ψ (glue R ρ ζ) ≠ 0) : holes (glue R ρ ζ) = holes ζ := by
  have h1 : holes (glue R ζ ρ) = ∅ := by_contra fun hn => h (by rw [hD _ hn, zero_smul])
  have h2 : ∀ x, R x → glue R ρ ζ x ≠ none := by_contra fun hn => h (by rw [hψ _ hn, smul_zero])
  ext x
  rw [Crossover.mem_holes, Crossover.mem_holes]
  by_cases hx : R x
  · have h3 : glue R ζ ρ x ≠ none := fun hn => by
      have : x ∈ holes (glue R ζ ρ) := Crossover.mem_holes.mpr hn
      simp [h1] at this
    have h4 : ζ x ≠ none := by simpa [glue, hx] using h3
    exact ⟨fun h5 => absurd h5 (h2 x hx), fun h5 => absurd h5 h4⟩
  · simp [glue, hx]

lemma repl_supp {D : TJConf V → ℝ} {ψ : TJConf V → H} {h : ℕ} (hD : SuppOn (fun η => holes η = ∅) D)
    (hψ : SuppOn (fun η => ∀ x, R x → η x ≠ none) ψ) (hh : SuppOn (fun η => (holes η).card = h) ψ) :
    SuppOn (fun η => (holes η).card = h) (repl R D ψ) := by
  intro ζ hζ
  ext ρ
  change D (glue R ζ ρ) • ψ (glue R ρ ζ) = 0
  by_contra hne
  have h1 := holes_glue R hD hψ hne
  have h2 : ¬(holes (glue R ρ ζ)).card = h := by rw [h1]; exact hζ
  exact hne (by rw [hh _ h2, smul_zero])

/-- Hopping sees the spins outside `R` only. -/
lemma edgeHop_repl (s : SignRule V) {D : TJConf V → ℝ} {ψ : TJConf V → H}
    (hD : SuppOn (fun η => holes η = ∅) D) (hψ : SuppOn (fun η => ∀ x, R x → η x ≠ none) ψ) (x y : V) :
    edgeHop s (repl R D ψ) x y = nsq D * edgeHop s ψ x y := by
  by_cases hx : R x
  · -- no vacancy in `R` before the move
    have h1 : ∀ χ : TJConf V → H, SuppOn (fun η => ∀ x, R x → η x ≠ none) χ → edgeHop s χ x y = 0 := by
      intro χ hχ
      refine Finset.sum_eq_zero fun η _ => ite_eq_right_iff.mpr fun h => ?_
      rw [hχ η fun hn => hn x hx h.1, inner_zero_right, mul_zero]
    have h2 : edgeHop s (repl R D ψ) x y = 0 := by
      refine Finset.sum_eq_zero fun ζ _ => ite_eq_right_iff.mpr fun h => ?_
      rw [inner_repl, Finset.sum_eq_zero, mul_zero]
      intro ρ _
      rw [hD (glue R ζ ρ), mul_zero, zero_mul]
      intro he
      have : x ∈ holes (glue R ζ ρ) := Crossover.mem_holes.mpr (by simp [glue, hx, h.1])
      simp [he] at this
    rw [h1 ψ hψ, h2, mul_zero]
  by_cases hy : R y
  · have h1 : edgeHop s ψ x y = 0 := by
      refine Finset.sum_eq_zero fun η _ => ite_eq_right_iff.mpr fun h => ?_
      rw [hψ (swapAt x y η) fun hn => hn y hy (by rw [Crossover.swapAt_snd, h.1]), inner_zero_left, mul_zero]
    have h2 : edgeHop s (repl R D ψ) x y = 0 := by
      refine Finset.sum_eq_zero fun ζ _ => ite_eq_right_iff.mpr fun h => ?_
      rw [inner_repl, Finset.sum_eq_zero, mul_zero]
      intro ρ _
      rw [hD (glue R (swapAt x y ζ) ρ), zero_mul, zero_mul]
      intro he
      have : y ∈ holes (glue R (swapAt x y ζ) ρ) :=
        Crossover.mem_holes.mpr (by simp [glue, hy, Crossover.swapAt_snd, h.1])
      simp [he] at this
    rw [h1, h2, mul_zero]
  unfold nsq edgeHop
  rw [← sum_glue R]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  have e1 : ∀ ρ, glue R ρ ζ x = ζ x := fun ρ => by simp [glue, hx]
  have e2 : ∀ ρ, glue R ρ ζ y = ζ y := fun ρ => by simp [glue, hy]
  simp_rw [e1, e2]
  split_ifs with h
  · rw [inner_repl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [(glue_swap_out R hx hy ζ ρ).1, (glue_swap_out R hx hy ζ ρ).2, Real.norm_eq_abs, sq_abs]
    by_cases h0 : D (glue R ζ ρ) • ψ (glue R ρ ζ) = 0
    · rcases smul_eq_zero.mp h0 with h3 | h3
      · simp [h3]
      · simp [h3]
    · have h4 := holes_glue R hD hψ h0
      have h5 : holeSign s x y (glue R ρ ζ) = holeSign s x y ζ := by unfold holeSign; rw [h4]
      rw [h5]
      ring
  · simp

lemma qf_hop_repl (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] {D : TJConf V → ℝ}
    {ψ : TJConf V → H} (hD : SuppOn (fun η => holes η = ∅) D)
    (hψ : SuppOn (fun η => ∀ x, R x → η x ≠ none) ψ) :
    qf (tjHopMat s G) (repl R D ψ) = nsq D * qf (tjHopMat s G) ψ := by
  rw [qf_tjHopMat, qf_tjHopMat, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · exact edgeHop_repl R s hD hψ x y
  · simp

lemma qf_tjMat_split (s : SignRule V) (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ)
    (χ : TJConf V → H) :
    qf (tjMat s G J) χ = qf (tjHopMat s G) χ - J * qf (exchangeMat G) χ := by
  rw [← qf_mul_mat, ← qf_sub_mat]; rfl

/-- Energy of the trial ensemble. -/
theorem replace_energy (G : SimpleGraph V) [DecidableRel G.Adj] {J : ℝ} (hJ : 0 ≤ J) {h : ℕ}
    {D : TJConf V → ℝ} {ψ : TJConf V → H} (hD : SuppOn (fun η => holes η = ∅) D) (hD1 : nsq D = 1)
    (hψ : SuppOn (fun η => ∀ x, R x → η x ≠ none) ψ) (hh : SuppOn (fun η => (holes η).card = h) ψ) :
    eTJ G J h * nsq ψ ≤ qf (tjHopMat (stdSign V) G) ψ -
      J * (nsq ψ * (1 / 2 * ∑ x, ∑ y, if G.Adj x y ∧ R x ∧ R y then sngl x y D else 0) +
        1 / 2 * ∑ x, ∑ y, if G.Adj x y ∧ ¬R x ∧ ¬R y then sngl x y ψ else 0) := by
  have h1 := bot_mul_nsq_le (tjMat (stdSign V) G J) _ (repl_supp R hD hψ hh)
  rw [nsq_repl, hD1, one_mul, qf_tjMat_split, qf_hop_repl R _ G hD hψ, hD1, one_mul, qf_exchangeMat] at h1
  refine h1.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hJ) _)
  rw [mul_left_comm, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have h2 := sngl_nonneg x y (repl R D ψ)
  by_cases ha : G.Adj x y
  · by_cases hx : R x
    · by_cases hy : R y
      · simp [ha, hx, hy, sngl_repl_in R hx hy D ψ, mul_comm]
      · simpa [ha, hx, hy] using h2
    · by_cases hy : R y
      · simpa [ha, hx, hy] using h2
      · simp [ha, hx, hy, sngl_repl_out R hx hy D ψ, hD1]
  · simp [ha]

end HubbardCoexistence.Phys.PhaseCutoff
