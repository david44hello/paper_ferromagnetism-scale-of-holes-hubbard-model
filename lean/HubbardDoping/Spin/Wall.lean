-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Spin.Angle
public import HubbardDoping.Spin.Addition

/-! # A hop across a wall between two sets of spins -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Spin

open scoped BigOperators ComplexConjugate Matrix
open MeasureTheory Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The phase `π = ⟨χ, χ'⟩ / |⟨χ, χ'⟩|` on a wall bond, and `1` if the inner product vanishes. -/
def wallPhase (χ χ' : Fin 2 → ℂ) : ℂ := if ip χ χ' = 0 then 1 else ip χ χ' / (‖ip χ χ'‖ : ℂ)

/-- The vector in the error `r` of a hop across a wall (Proposition 4.2). The spin at `s` belongs to `A` after the hop and
to `A'` before it. -/
def wallVec (A A' : Finset V) (s : V) (p p' : Label V) (σ : Cfg V) : ℂ :=
  cellVec (insert s A) p σ * cellVec A' p' σ -
    conj (wallPhase (dirVec p.1) (dirVec p'.1)) * (cellVec A p σ * cellVec (insert s A') p' σ)

private lemma wallPhase_norm (χ χ' : Fin 2 → ℂ) :
    ‖wallPhase χ χ'‖ = 1 := by
  by_cases h : ip χ χ' = 0
  · simp [wallPhase, h]
  · have hn : ‖ip χ χ'‖ ≠ 0 := norm_ne_zero_iff.mpr h
    simp [wallPhase, h, norm_div, hn]

private lemma wall_partNorm_nonneg (T : Finset V) (ρ Ψ : Cfg V → ℂ) :
    0 ≤ partNorm T ρ Ψ := by
  unfold partNorm
  apply Finset.sum_nonneg
  intro τ _
  split_ifs <;> positivity

private lemma wall_partNorm_smul (T : Finset V) (a : ℂ) (ρ Ψ : Cfg V → ℂ) :
    partNorm T (fun σ => a * ρ σ) Ψ = ‖a‖ ^ 2 * partNorm T ρ Ψ := by
  unfold partNorm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  by_cases hτ : ∀ y ∈ T, τ y = 0
  · simp only [if_pos hτ]
    have hsum :
        (∑ σ : Cfg V, if ∀ y, y ∉ T → σ y = τ y then
          conj (a * ρ σ) * Ψ σ else 0) =
        conj a * (∑ σ : Cfg V, if ∀ y, y ∉ T → σ y = τ y then
          conj (ρ σ) * Ψ σ else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      by_cases hσ : ∀ y, y ∉ T → σ y = τ y
      · simp only [if_pos hσ, map_mul]
        ring
      · simp [hσ]
    rw [hsum, norm_mul, mul_pow]
    simp
  · simp [hτ]

private lemma wall_norm_add_sq_le (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hprod := mul_nonneg
    (sub_nonneg.mpr (norm_add_le a b))
    (add_nonneg
      (add_nonneg (norm_nonneg a) (norm_nonneg b))
      (norm_nonneg (a + b)))
  nlinarith only [hprod, sq_nonneg (‖a‖ - ‖b‖)]

private lemma wall_partNorm_add_le (T : Finset V) (ρ η Ψ : Cfg V → ℂ) :
    partNorm T (fun σ => ρ σ + η σ) Ψ ≤
      2 * (partNorm T ρ Ψ + partNorm T η Ψ) := by
  unfold partNorm
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro τ _
  by_cases hτ : ∀ y ∈ T, τ y = 0
  · simp only [if_pos hτ]
    have hsum :
        (∑ σ : Cfg V, if ∀ y, y ∉ T → σ y = τ y then
          conj (ρ σ + η σ) * Ψ σ else 0) =
        (∑ σ : Cfg V, if ∀ y, y ∉ T → σ y = τ y then
          conj (ρ σ) * Ψ σ else 0) +
        (∑ σ : Cfg V, if ∀ y, y ∉ T → σ y = τ y then
          conj (η σ) * Ψ σ else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro σ _
      by_cases hσ : ∀ y, y ∉ T → σ y = τ y
      · rw [if_pos hσ, if_pos hσ, if_pos hσ] <;>
          simp only [map_add, add_mul]
      · rw [if_neg hσ, if_neg hσ, if_neg hσ] <;> simp
    rw [hsum]
    exact wall_norm_add_sq_le _ _
  · simp [hτ]

private lemma wall_partNorm_four_le (T : Finset V)
    (ρ₁ ρ₂ ρ₃ ρ₄ Ψ : Cfg V → ℂ) :
    partNorm T (fun σ => ρ₁ σ + ρ₂ σ + ρ₃ σ + ρ₄ σ) Ψ ≤
      4 * (partNorm T ρ₁ Ψ + partNorm T ρ₂ Ψ +
        partNorm T ρ₃ Ψ + partNorm T ρ₄ Ψ) := by
  have heq :
      (fun σ => ρ₁ σ + ρ₂ σ + ρ₃ σ + ρ₄ σ) =
        (fun σ => (ρ₁ σ + ρ₂ σ) + (ρ₃ σ + ρ₄ σ)) := by
    funext σ
    ring
  rw [heq]
  have h := wall_partNorm_add_le T
    (fun σ => ρ₁ σ + ρ₂ σ) (fun σ => ρ₃ σ + ρ₄ σ) Ψ
  have h12 := wall_partNorm_add_le T ρ₁ ρ₂ Ψ
  have h34 := wall_partNorm_add_le T ρ₃ ρ₄ Ψ
  linarith only [h, h12, h34]

private def wall_index (A : Finset V) (p : Label V) : ℕ :=
  A.card - 2 * p.2.card

private def wall_base (A : Finset V) (p : Label V) : Cfg V → ℂ :=
  spinProj A (wall_index A p) *ᵥ prodVec A (dirVec p.1) p.2

private def wall_defect (A : Finset V) (s : V) (p : Label V) : Cfg V → ℂ :=
  fun σ =>
    (spinProj (insert s A) (wall_index A p + 1) *ᵥ
      (fun τ => prodVec A (dirVec p.1) p.2 τ * dirVec p.1 (τ s))) σ -
      wall_base A p σ * dirVec p.1 (σ s)

private def wall_coefficient (k l : ℕ) : ℂ :=
  (Real.sqrt ((k : ℝ) + 2) : ℂ) * (Real.sqrt ((l : ℝ) + 1) : ℂ)

private lemma wall_sqrt_cross_gap (a b M : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M)
    (hMa : M ≤ 2 * a) (hMb : M ≤ 2 * b) :
    (Real.sqrt (a + 1) * Real.sqrt b -
      Real.sqrt (b + 1) * Real.sqrt a) ^ 2 ≤
        4 / M ^ 2 * (a * b) := by
  let x := Real.sqrt a
  let y := Real.sqrt b
  let X := Real.sqrt (a + 1)
  let Y := Real.sqrt (b + 1)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg a
  have hy0 : 0 ≤ y := Real.sqrt_nonneg b
  have hX0 : 0 ≤ X := Real.sqrt_nonneg (a + 1)
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg (b + 1)
  have hx2 : x ^ 2 = a := Real.sq_sqrt ha.le
  have hy2 : y ^ 2 = b := Real.sq_sqrt hb.le
  have hX2 : X ^ 2 = a + 1 := Real.sq_sqrt (by linarith)
  have hY2 : Y ^ 2 = b + 1 := Real.sq_sqrt (by linarith)
  have hu : 0 ≤ X - x := by
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hv : 0 ≤ Y - y := by
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hux : (X - x) * x ≤ 1 := by
    have hp := mul_nonneg hu hX0
    nlinarith only [hp, hx2, hX2]
  have hvy : (Y - y) * y ≤ 1 := by
    have hp := mul_nonneg hv hY0
    nlinarith only [hp, hy2, hY2]
  have hMa' : M ≤ 2 * x ^ 2 := by
    rw [hx2]
    exact hMa
  have hMb' : M ≤ 2 * y ^ 2 := by
    rw [hy2]
    exact hMb
  have huM : (X - x) * M ≤ 2 * x := by
    have h₁ := mul_le_mul_of_nonneg_left hMa' hu
    have h₂ := mul_le_mul_of_nonneg_right hux hx0
    nlinarith only [h₁, h₂]
  have hvM : (Y - y) * M ≤ 2 * y := by
    have h₁ := mul_le_mul_of_nonneg_left hMb' hv
    have h₂ := mul_le_mul_of_nonneg_right hvy hy0
    nlinarith only [h₁, h₂]
  have hupper₁ := mul_le_mul_of_nonneg_right huM hy0
  have hupper₂ := mul_le_mul_of_nonneg_right hvM hx0
  have hpos₁ := mul_nonneg (mul_nonneg hu hy0) hM.le
  have hpos₂ := mul_nonneg (mul_nonneg hv hx0) hM.le
  have hbounds :
      -(2 * x * y) ≤ (X * y - Y * x) * M ∧
        (X * y - Y * x) * M ≤ 2 * x * y := by
    constructor <;> nlinarith only [hupper₁, hupper₂, hpos₁, hpos₂]
  have hab : |X * y - Y * x| * M ≤ 2 * x * y := by
    have h := abs_le.mpr hbounds
    simpa only [abs_mul, abs_of_pos hM] using h
  have hsum : 0 ≤ 2 * x * y + |X * y - Y * x| * M :=
    add_nonneg (by positivity) (mul_nonneg (abs_nonneg _) hM.le)
  have hp := mul_nonneg (sub_nonneg.mpr hab) hsum
  have hsq : (|X * y - Y * x| * M) ^ 2 ≤ (2 * x * y) ^ 2 := by
    nlinarith only [hp]
  simp only [mul_pow, sq_abs] at hsq
  have hsq' : (X * y - Y * x) ^ 2 * M ^ 2 ≤ 4 * (a * b) := by
    calc
      _ ≤ 4 * (x ^ 2 * y ^ 2) := by
        nlinarith only [hsq]
      _ = 4 * (a * b) := by rw [hx2, hy2]
  change (X * y - Y * x) ^ 2 ≤ 4 / M ^ 2 * (a * b)
  calc
    _ ≤ (4 * (a * b)) / M ^ 2 :=
      (le_div_iff₀ (pow_pos hM 2)).mpr hsq'
    _ = 4 / M ^ 2 * (a * b) := by ring

private lemma wall_coefficient_gap (k l m : ℕ) (hm : 0 < m)
    (hk : (m : ℝ) / 2 ≤ (k : ℝ)) (hl : (m : ℝ) / 2 ≤ (l : ℝ)) :
    ‖wall_coefficient k l - wall_coefficient l k‖ ^ 2 ≤
      4 / (m : ℝ) ^ 2 * (((k : ℝ) + 1) * ((l : ℝ) + 1)) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hreal := wall_sqrt_cross_gap
    ((k : ℝ) + 1) ((l : ℝ) + 1) (m : ℝ)
    (by positivity) (by positivity) hm' (by linarith) (by linarith)
  have hnorm :
      ‖wall_coefficient k l - wall_coefficient l k‖ ^ 2 =
        (Real.sqrt (((k : ℝ) + 1) + 1) * Real.sqrt ((l : ℝ) + 1) -
          Real.sqrt (((l : ℝ) + 1) + 1) * Real.sqrt ((k : ℝ) + 1)) ^ 2 := by
    rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
      show (l : ℝ) + 1 + 1 = (l : ℝ) + 2 by ring]
    unfold wall_coefficient
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  exact hreal

private def wall_piece (A A' : Finset V) (s : V) (p p' : Label V)
    (i : Fin 4) : Cfg V → ℂ :=
  let a := wall_coefficient (wall_index A p) (wall_index A' p')
  let b := wall_coefficient (wall_index A' p') (wall_index A p)
  let c := conj (wallPhase (dirVec p.1) (dirVec p'.1))
  if i = 0 then
    fun σ => a * (wall_base A p σ * wall_base A' p' σ *
      (dirVec p.1 (σ s) - c * dirVec p'.1 (σ s)))
  else if i = 1 then
    fun σ => c * (a - b) *
      (wall_base A p σ * wall_base A' p' σ * dirVec p'.1 (σ s))
  else if i = 2 then
    fun σ => a * (wall_defect A s p σ * wall_base A' p' σ)
  else
    fun σ => -c * b * (wall_base A p σ * wall_defect A' s p' σ)

private lemma wall_piece_mismatch_norm (T A A' : Finset V) (s : V)
    (p p' : Label V) (Ψ : Cfg V → ℂ) :
    partNorm T (wall_piece A A' s p p' 1) Ψ =
      ‖wall_coefficient (wall_index A p) (wall_index A' p') -
          wall_coefficient (wall_index A' p') (wall_index A p)‖ ^ 2 *
        partNorm T
          (fun σ => wall_base A p σ * wall_base A' p' σ * dirVec p'.1 (σ s))
          Ψ := by
  have hvec :
      wall_piece A A' s p p' 1 =
        (fun σ =>
          (conj (wallPhase (dirVec p.1) (dirVec p'.1)) *
            (wall_coefficient (wall_index A p) (wall_index A' p') -
              wall_coefficient (wall_index A' p') (wall_index A p))) *
            (wall_base A p σ * wall_base A' p' σ * dirVec p'.1 (σ s))) := by
    funext σ
    simp [wall_piece]
  have hc :
      ‖conj (wallPhase (dirVec p.1) (dirVec p'.1))‖ = 1 := by
    simpa using wallPhase_norm (dirVec p.1) (dirVec p'.1)
  rw [hvec, wall_partNorm_smul, norm_mul, hc, one_mul]

private lemma wall_piece_defect_symm (T A A' : Finset V) (s : V)
    (p p' : Label V) (Ψ : Cfg V → ℂ) :
    partNorm T (wall_piece A A' s p p' 3) Ψ =
      partNorm T (wall_piece A' A s p' p 2) Ψ := by
  have hvec :
      wall_piece A A' s p p' 3 =
        (fun σ => (-conj (wallPhase (dirVec p.1) (dirVec p'.1))) *
          wall_piece A' A s p' p 2 σ) := by
    funext σ
    simp [wall_piece] <;> ring
  have hc :
      ‖-conj (wallPhase (dirVec p.1) (dirVec p'.1))‖ = 1 := by
    simpa using wallPhase_norm (dirVec p.1) (dirVec p'.1)
  rw [hvec, wall_partNorm_smul, hc]
  simp

private lemma wall_cellVec_base (A : Finset V) (p : Label V)
    (hB : p.2 ⊆ A) (hν : 2 * p.2.card ≤ A.card) (σ : Cfg V) :
    cellVec A p σ =
      (Real.sqrt ((wall_index A p : ℝ) + 1) : ℂ) * wall_base A p σ := by
  simp [cellVec, hB, hν, wall_base, wall_index]

private lemma wall_cellVec_insert (A : Finset V) (s : V) (p : Label V)
    (hs : s ∉ A) (hB : p.2 ⊆ A) (hν : 2 * p.2.card ≤ A.card)
    (σ : Cfg V) :
    cellVec (insert s A) p σ =
      (Real.sqrt ((wall_index A p : ℝ) + 2) : ℂ) *
        (wall_base A p σ * dirVec p.1 (σ s) + wall_defect A s p σ) := by
  have hsB : s ∉ p.2 := fun h => hs (hB h)
  have hB' : p.2 ⊆ insert s A := by
    intro x hx
    exact Finset.mem_insert_of_mem (hB hx)
  have hcard : (insert s A).card = A.card + 1 := by
    simp [hs]
  have hν' : 2 * p.2.card ≤ (insert s A).card := by
    rw [hcard]
    omega
  have hk : wall_index (insert s A) p = wall_index A p + 1 := by
    dsimp only [wall_index]
    rw [hcard]
    omega
  have hreal :
      (wall_index (insert s A) p : ℝ) + 1 =
        (wall_index A p : ℝ) + 2 := by
    rw [hk, Nat.cast_add, Nat.cast_one]
    ring
  have hprod :
      prodVec (insert s A) (dirVec p.1) p.2 =
        (fun τ => prodVec A (dirVec p.1) p.2 τ * dirVec p.1 (τ s)) := by
    funext τ
    simp [prodVec, hs, flipVec, hsB, mul_comm]
  have hbase :
      wall_base (insert s A) p σ =
        (spinProj (insert s A) (wall_index A p + 1) *ᵥ
          (fun τ => prodVec A (dirVec p.1) p.2 τ * dirVec p.1 (τ s))) σ := by
    unfold wall_base
    rw [hk, hprod]
  rw [wall_cellVec_base (insert s A) p hB' hν' σ, hbase, hreal]
  simp only [wall_defect]
  ring

private lemma wallVec_decomposition (A A' : Finset V) (s : V)
    (p p' : Label V) (hs : s ∉ A) (hs' : s ∉ A')
    (hB : p.2 ⊆ A) (hB' : p'.2 ⊆ A')
    (hν : 2 * p.2.card ≤ A.card) (hν' : 2 * p'.2.card ≤ A'.card) :
    wallVec A A' s p p' =
      (fun σ => wall_piece A A' s p p' 0 σ +
        wall_piece A A' s p p' 1 σ +
        wall_piece A A' s p p' 2 σ +
        wall_piece A A' s p p' 3 σ) := by
  funext σ
  unfold wallVec
  rw [wall_cellVec_insert A s p hs hB hν σ,
    wall_cellVec_base A' p' hB' hν' σ,
    wall_cellVec_base A p hB hν σ,
    wall_cellVec_insert A' s p' hs' hB' hν' σ]
  simp [wall_piece, wall_coefficient] <;> ring

/-! ### Kernels -/

/-- The operator on the sites `T` with the kernel `f`. -/
private def wker (T : Finset V) (f : Cfg V → Cfg V → ℂ) : Op V :=
  Matrix.of fun σ τ => if ∀ y, y ∉ T → σ y = τ y then f σ τ else 0

private lemma wker_mul (A C : Finset V) (h : Disjoint A C) (f g : Cfg V → Cfg V → ℂ)
    (hf : ∀ σ τ σ' τ', (∀ y ∈ A, σ y = σ' y) → (∀ y ∈ A, τ y = τ' y) → f σ τ = f σ' τ')
    (hg : ∀ σ τ σ' τ', (∀ y ∈ C, σ y = σ' y) → (∀ y ∈ C, τ y = τ' y) → g σ τ = g σ' τ') :
    wker A f * wker C g = wker (A ∪ C) (fun σ τ => f σ τ * g σ τ) := by
  ext σ τ
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun y => if y ∈ A then τ y else σ y)]
  · simp only [wker, Matrix.of_apply]
    have h1 : ∀ y, y ∉ A → σ y = if y ∈ A then τ y else σ y := fun y hy => by simp [hy]
    rw [ite_eq_left h1]
    by_cases hT : ∀ y, y ∉ A ∪ C → σ y = τ y
    · have h2 : ∀ y, y ∉ C → (if y ∈ A then τ y else σ y) = τ y := fun y hy => by
        by_cases hA : y ∈ A
        · simp [hA]
        · simp [hA, hT y (by simp [hA, hy])]
      rw [ite_eq_left hT, ite_eq_left h2]
      congr 1
      · exact hf _ _ _ _ (fun _ _ => rfl) fun y hy => by simp [hy]
      · exact hg _ _ _ _ (fun y hy => by simp [Finset.disjoint_right.1 h hy]) fun _ _ => rfl
    · rw [ite_eq_right hT, ite_eq_right, mul_zero]
      intro h2
      refine hT fun y hy => ?_
      have := h2 y (fun hc => hy (Finset.mem_union_right _ hc))
      rwa [ite_eq_right (fun hc => hy (Finset.mem_union_left _ hc))] at this
  · intro α _ hα
    simp only [wker, Matrix.of_apply]
    by_cases h1 : ∀ y, y ∉ A → σ y = α y
    · by_cases h2 : ∀ y, y ∉ C → α y = τ y
      · refine absurd (funext fun y => ?_) hα
        by_cases hA : y ∈ A
        · simp [hA, h2 y (Finset.disjoint_left.1 h hA)]
        · simp [hA, h1 y hA]
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ _) hn

private lemma wsiteOp_ker (s : V) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp s m = wker {s} fun σ τ => m (σ s) (τ s) := by
  ext σ τ
  simp only [siteOp, wker, Matrix.of_apply, Finset.mem_singleton, ne_eq]

private lemma wweight_ker (A : Finset V) (χ : Fin 2 → ℂ) (ν : ℕ) :
    weightProj A χ ν = wker A fun σ τ => ∑ B ∈ A.powersetCard ν, prodVec A χ B σ * conj (prodVec A χ B τ) := by
  ext σ τ
  simp only [weightProj, wker, Matrix.of_apply]

private lemma wprodVec_congr (A : Finset V) (χ : Fin 2 → ℂ) (B : Finset V) {σ τ : Cfg V}
    (h : ∀ y ∈ A, σ y = τ y) : prodVec A χ B σ = prodVec A χ B τ :=
  Finset.prod_congr rfl fun y hy => by rw [h y hy]

/-! ### Quadratic forms -/

private lemma quad_expand (M : Op V) (Ψ : Cfg V → ℂ) :
    quad M Ψ = (∑ σ, ∑ τ, conj (Ψ σ) * M σ τ * Ψ τ).re := by
  unfold quad
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum, mul_assoc]

private lemma quad_add (M N : Op V) (Ψ : Cfg V → ℂ) : quad (M + N) Ψ = quad M Ψ + quad N Ψ := by
  simp [quad, Matrix.add_mulVec, dotProduct_add]

private lemma quad_sub (M N : Op V) (Ψ : Cfg V → ℂ) : quad (M - N) Ψ = quad M Ψ - quad N Ψ := by
  simp [quad, Matrix.sub_mulVec, dotProduct_sub]

private lemma quad_smul (c : ℝ) (M : Op V) (Ψ : Cfg V → ℂ) : quad ((c : ℂ) • M) Ψ = c * quad M Ψ := by
  simp [quad, Matrix.smul_mulVec, dotProduct_smul]

private lemma quad_sum {ι : Type*} (S : Finset ι) (M : ι → Op V) (Ψ : Cfg V → ℂ) :
    quad (∑ i ∈ S, M i) Ψ = ∑ i ∈ S, quad (M i) Ψ := by
  simp [quad, Matrix.sum_mulVec, dotProduct_sum]

private lemma sqn_eq (Ψ : Cfg V → ℂ) : sqn Ψ = (star Ψ ⬝ᵥ Ψ).re := by
  simp only [sqn, dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma quad_one (Ψ : Cfg V → ℂ) : quad 1 Ψ = sqn Ψ := by
  rw [sqn_eq, quad, Matrix.one_mulVec]

private lemma quad_conj (M N : Op V) (Ψ : Cfg V → ℂ) : quad (star M * N * M) Ψ = quad N (M *ᵥ Ψ) := by
  unfold quad
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rfl

private lemma quad_sq (M : Op V) (Ψ : Cfg V → ℂ) : quad (star M * M) Ψ = sqn (M *ᵥ Ψ) := by
  rw [← quad_one, ← quad_conj, mul_one]

private lemma sqn_nonneg (Ψ : Cfg V → ℂ) : 0 ≤ sqn Ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- An orthogonal projection. -/
private def IsPr (M : Op V) : Prop := star M = M ∧ M * M = M

private lemma IsPr.mul {M N : Op V} (hM : IsPr M) (hN : IsPr N) (h : Commute M N) : IsPr (M * N) := by
  refine ⟨by rw [star_mul, hM.1, hN.1, h.eq], ?_⟩
  rw [mul_assoc, ← mul_assoc N, ← h.eq, mul_assoc M, hN.2, ← mul_assoc, hM.2]

private lemma IsPr.compl {M : Op V} (hM : IsPr M) : IsPr (1 - M) := by
  refine ⟨by rw [star_sub, star_one, hM.1], ?_⟩
  rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, hM.2]; simp

private lemma IsPr.quad_eq {M : Op V} (hM : IsPr M) (Ψ : Cfg V → ℂ) : quad M Ψ = sqn (M *ᵥ Ψ) := by
  rw [← quad_sq, hM.1, hM.2]

private lemma IsPr.nonneg {M : Op V} (hM : IsPr M) (Ψ : Cfg V → ℂ) : 0 ≤ quad M Ψ := by
  rw [hM.quad_eq]; exact sqn_nonneg _

private lemma IsPr.quad_le {M : Op V} (hM : IsPr M) (Ψ : Cfg V → ℂ) : quad M Ψ ≤ sqn Ψ := by
  have := hM.compl.nonneg Ψ
  rw [quad_sub, quad_one] at this
  linarith

/-- `M N ≤ M` for commuting projections. -/
private lemma IsPr.mul_le {M N : Op V} (hM : IsPr M) (hN : IsPr N) (h : Commute M N) (Ψ : Cfg V → ℂ) :
    quad (M * N) Ψ ≤ quad M Ψ := by
  have := (hM.mul hN.compl ((Commute.one_right _).sub_right h)).nonneg Ψ
  rw [mul_sub, mul_one, quad_sub] at this
  linarith

private lemma sqn_add_le (Φ Ψ : Cfg V → ℂ) : sqn (Φ + Ψ) ≤ 2 * sqn Φ + 2 * sqn Ψ := by
  unfold sqn
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  have h1 := norm_add_le (Φ τ) (Ψ τ)
  have h2 := norm_nonneg (Φ τ + Ψ τ)
  rw [Pi.add_apply]
  nlinarith [sq_nonneg (‖Φ τ‖ - ‖Ψ τ‖)]

private lemma IsPr.quad_add_le {M : Op V} (hM : IsPr M) (Φ Ψ : Cfg V → ℂ) :
    quad M (Φ + Ψ) ≤ 2 * quad M Φ + 2 * quad M Ψ := by
  rw [hM.quad_eq, hM.quad_eq, hM.quad_eq, Matrix.mulVec_add]
  exact sqn_add_le _ _

private lemma partNorm_eq_quad (T : Finset V) (ρ Ψ : Cfg V → ℂ) :
    partNorm T ρ Ψ = quad (wker T fun σ τ => ρ σ * conj (ρ τ)) Ψ := by
  have hn : ∀ a : ℂ, ‖a‖ ^ 2 = (conj a * a).re := fun a => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hcount : ∀ σ σ' : Cfg V, (∑ τ : Cfg V, if (∀ y ∈ T, τ y = 0) ∧ (∀ y, y ∉ T → σ y = τ y) ∧
      ∀ y, y ∉ T → σ' y = τ y then (1 : ℂ) else 0) = if ∀ y, y ∉ T → σ y = σ' y then 1 else 0 := by
    intro σ σ'
    by_cases h : ∀ y, y ∉ T → σ y = σ' y
    · rw [ite_eq_left h, Finset.sum_eq_single (fun y => if y ∈ T then 0 else σ y)]
      · rw [ite_eq_left]
        refine ⟨fun y hy => by simp [hy], fun y hy => by simp [hy], fun y hy => by simp [hy, h y hy]⟩
      · intro τ _ hτ
        rw [ite_eq_right]
        rintro ⟨h1, h2, _⟩
        refine hτ (funext fun y => ?_)
        by_cases hy : y ∈ T
        · simp [hy, h1 y hy]
        · simp [hy, h2 y hy]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun τ _ => ite_eq_right ?_
      rintro ⟨_, h2, h3⟩
      exact h fun y hy => (h2 y hy).trans (h3 y hy).symm
  have key : ∀ τ : Cfg V, ((if ∀ y ∈ T, τ y = 0 then
      ‖∑ σ : Cfg V, if ∀ y, y ∉ T → σ y = τ y then conj (ρ σ) * Ψ σ else 0‖ ^ 2 else 0 : ℝ)) =
      (∑ σ, ∑ σ', (conj (Ψ σ) * (ρ σ * conj (ρ σ')) * Ψ σ') *
        if (∀ y ∈ T, τ y = 0) ∧ (∀ y, y ∉ T → σ y = τ y) ∧ ∀ y, y ∉ T → σ' y = τ y then (1 : ℂ) else 0).re := by
    intro τ
    by_cases h : ∀ y ∈ T, τ y = 0
    · rw [ite_eq_left h, hn, map_sum, Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun σ' _ => ?_
      by_cases h1 : ∀ y, y ∉ T → σ y = τ y <;> by_cases h2 : ∀ y, y ∉ T → σ' y = τ y
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h, h1, h2⟩, map_mul, Complex.conj_conj]; ring
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun hh => h2 hh.2.2)]; simp
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun hh => h1 hh.2.1)]; simp
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun hh => h1 hh.2.1)]; simp
    · rw [ite_eq_right h]
      symm
      convert Complex.zero_re
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun σ' _ => ?_
      rw [ite_eq_right (fun hh => h hh.1), mul_zero]
  unfold partNorm
  rw [quad_expand]
  rw [Finset.sum_congr rfl fun τ _ => key τ, ← Complex.re_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  rw [← Finset.mul_sum, hcount]
  simp only [wker, Matrix.of_apply]
  split_ifs <;> simp

/-- `M` does not change the spins outside of `T`. -/
private def Supp (T : Finset V) (M : Op V) : Prop := ∀ σ τ, (∃ y, y ∉ T ∧ σ y ≠ τ y) → M σ τ = 0

private lemma Supp.mono {A T : Finset V} (h : A ⊆ T) {M : Op V} (hM : Supp A M) : Supp T M :=
  fun σ τ ⟨y, hy, hn⟩ => hM σ τ ⟨y, fun hA => hy (h hA), hn⟩

private lemma Supp.mul {T : Finset V} {M N : Op V} (hM : Supp T M) (hN : Supp T N) : Supp T (M * N) := by
  rintro σ τ ⟨y, hy, hn⟩
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun α _ => ?_
  by_cases h : σ y = α y
  · rw [hN α τ ⟨y, hy, fun h' => hn (h.trans h')⟩, mul_zero]
  · rw [hM σ α ⟨y, hy, h⟩, zero_mul]

private lemma siteOp_mul_apply (y : V) (m : Matrix (Fin 2) (Fin 2) ℂ) (hm : ∀ i j, i ≠ j → m i j = 0) (M : Op V)
    (σ τ : Cfg V) : (siteOp y m * M) σ τ = m (σ y) (σ y) * M σ τ ∧ (M * siteOp y m) σ τ = M σ τ * m (τ y) (τ y) := by
  have h : ∀ σ τ : Cfg V, siteOp y m σ τ = if σ = τ then m (σ y) (σ y) else 0 := by
    intro σ τ
    simp only [siteOp, Matrix.of_apply]
    by_cases h : σ = τ
    · subst h; simp
    · rw [ite_eq_right h]
      split_ifs with h1
      · refine hm _ _ fun h2 => h (funext fun x => ?_)
        by_cases hx : x = y
        · rw [hx, h2]
        · exact h1 x hx
      · rfl
  constructor
  · rw [Matrix.mul_apply]; simp [h]
  · rw [Matrix.mul_apply]; simp [h]

private lemma supp_of_commute {T : Finset V} {M : Op V} (h : ∀ y, y ∉ T → ∀ m, Commute (siteOp y m) M) : Supp T M := by
  rintro σ τ ⟨y, hy, hn⟩
  have h1 := congrFun (congrFun (h y hy (Matrix.of fun i j => if i = σ y ∧ j = σ y then 1 else 0)).eq σ) τ
  obtain ⟨h2, h3⟩ := siteOp_mul_apply y (Matrix.of fun i j => if i = σ y ∧ j = σ y then (1 : ℂ) else 0) (by
    intro i j hij
    simp only [Matrix.of_apply]
    exact ite_eq_right fun hh => hij (hh.1.trans hh.2.symm)) M σ τ
  rw [h2, h3] at h1
  simpa [Ne.symm hn] using h1

/-- The norm of the component in the direction `M ρ`. -/
private lemma partNorm_mulVec {T : Finset V} {M : Op V} (hM : Supp T M) (ρ Ψ : Cfg V → ℂ) :
    partNorm T (M *ᵥ ρ) Ψ = quad (M * (wker T fun σ τ => ρ σ * conj (ρ τ)) * star M) Ψ := by
  rw [partNorm_eq_quad]
  congr 1
  ext σ τ
  have hr : ∀ σ α : Cfg V, (∀ y, y ∉ T → σ y = α y) ∨ M σ α = 0 := by
    intro σ α
    by_cases h : ∀ y, y ∉ T → σ y = α y
    · exact Or.inl h
    · push Not at h
      obtain ⟨y, hy⟩ := h
      exact Or.inr (hM σ α ⟨y, hy⟩)
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, wker, Matrix.of_apply, Matrix.star_apply, RCLike.star_def, Matrix.mulVec, dotProduct,
    map_sum, map_mul]
  by_cases h : ∀ y, y ∉ T → σ y = τ y
  · rw [ite_eq_left h, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rcases hr σ α with h1 | h1
    · rcases hr τ β with h2 | h2
      · rw [ite_eq_left fun y hy => by rw [← h1 y hy, h y hy, h2 y hy]]; ring
      · rw [h2]; simp
    · rw [h1]; simp
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun α _ => ?_
    rcases hr σ α with h1 | h1
    · rcases hr τ β with h2 | h2
      · rw [ite_eq_right fun h3 => h fun y hy => by rw [h1 y hy, h3 y hy, h2 y hy]]; simp
      · rw [h2]; simp
    · rw [h1]; simp

private lemma mulVec_mul_indep {A : Finset V} {M : Op V} (hM : Supp A M) (f g : Cfg V → ℂ)
    (hg : ∀ σ τ, (∀ y, y ∉ A → σ y = τ y) → g σ = g τ) :
    (M *ᵥ fun σ => f σ * g σ) = fun σ => (M *ᵥ f) σ * g σ := by
  funext σ
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h : ∀ y, y ∉ A → σ y = τ y
  · rw [hg σ τ h]; ring
  · push Not at h
    obtain ⟨y, hy⟩ := h
    rw [hM σ τ ⟨y, hy⟩]; simp

/-! ### Commutation -/

private lemma siteOp_add' (x : V) (m m' : Matrix (Fin 2) (Fin 2) ℂ) : siteOp x (m + m') = siteOp x m + siteOp x m' := by
  ext σ τ
  simp only [siteOp, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

private lemma siteOp_smul' (x : V) (c : ℂ) (m : Matrix (Fin 2) (Fin 2) ℂ) : siteOp x (c • m) = c • siteOp x m := by
  ext σ τ
  simp only [siteOp, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

private lemma siteOp_one' (x : V) : siteOp x (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext σ τ
  simp only [siteOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h; simp
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exact absurd (funext fun y => by
        by_cases hy : y = x
        · rw [hy, h2]
        · exact h1 y hy) h
    · rfl
    · rfl

private lemma spinA_single (s : V) (a : Fin 3) : spinA {s} a = siteOp s ((1 / 2 : ℂ) • sigma a) := by
  simp [spinA]

private lemma spinA_insert (A : Finset V) (s : V) (hs : s ∉ A) (a : Fin 3) :
    spinA (insert s A) a = spinA {s} a + spinA A a := by
  simp [spinA, Finset.sum_insert hs]

private lemma siteOp_comm_spinA {A : Finset V} {y : V} (hy : y ∉ A) (m : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 3) :
    Commute (siteOp y m) (spinA A a) := by
  unfold spinA
  exact Commute.sum_right _ _ _ fun x hx => siteOp_commute (fun h => hy (by rw [h]; exact hx)) _ _

private lemma com_totSq {A : Finset V} {M : Op V} (h : ∀ a, Commute M (spinA A a)) : Commute M (totSq A) :=
  Commute.sum_right _ _ _ fun a _ => (h a).mul_right (h a)

private lemma com_spinProj {A : Finset V} {M : Op V} (h : Commute M (totSq A)) (k : ℕ) : Commute M (spinProj A k) :=
  (spinProj_commute A k M h.symm).symm

private lemma com_weightProj_dir {A : Finset V} {M : Op V} {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1)
    (h : Commute M (∑ a, (nvec χ a : ℂ) • spinA A a)) (ν : ℕ) : Commute M (weightProj A χ ν) := by
  obtain ⟨horth, hsum⟩ := weightProj_orthogonal A χ hχ
  set S : Op V := ∑ a, (nvec χ a : ℂ) • spinA A a with hS
  have hMS : Commute M S := h
  have hl : ∀ μ, S * weightProj A χ μ = ((A.card : ℂ) / 2 - μ) • weightProj A χ μ := fun μ =>
    (weightProj_facts A χ hχ μ).2.2.1
  have hstar : star S = S := by
    rw [hS, star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_smul, (spinA_isSelfAdjoint A a).star_eq]
    congr 1
    exact Complex.conj_ofReal _
  have hr : ∀ μ, weightProj A χ μ * S = ((A.card : ℂ) / 2 - μ) • weightProj A χ μ := fun μ => by
    have h1 := congrArg star (hl μ)
    rw [star_mul, hstar, (weightProj_facts A χ hχ μ).1.star_eq, star_smul, (weightProj_facts A χ hχ μ).1.star_eq] at h1
    rw [h1]
    congr 1
    rw [star_sub, star_div₀, star_natCast, star_natCast, star_ofNat]
  have hoff : ∀ μ μ', μ ≠ μ' → weightProj A χ μ * M * weightProj A χ μ' = 0 := by
    intro μ μ' hne
    have h1 : weightProj A χ μ * (M * S) * weightProj A χ μ' = weightProj A χ μ * (S * M) * weightProj A χ μ' := by
      rw [hMS.eq]
    rw [← mul_assoc, mul_assoc _ S, hl, mul_smul_comm, ← mul_assoc, hr, smul_mul_assoc, smul_mul_assoc] at h1
    have h2 : ((μ : ℂ) - μ') • (weightProj A χ μ * M * weightProj A χ μ') = 0 := by
      have h3 := sub_eq_zero.2 h1
      rw [← sub_smul] at h3
      rw [← h3]; congr 1; ring
    exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 fun he => hne (Nat.cast_injective he))
  have hzero : ∀ μ, A.card < μ → weightProj A χ μ = 0 := by
    intro μ hμ
    ext σ τ
    simp [weightProj, Finset.powersetCard_eq_empty.2 hμ]
  have h1 : M * weightProj A χ ν = weightProj A χ ν * M * weightProj A χ ν := by
    have e : M * weightProj A χ ν = (∑ μ ∈ Finset.range (A.card + 1), weightProj A χ μ) * (M * weightProj A χ ν) := by
      rw [hsum, one_mul]
    refine e.trans ?_
    rw [Finset.sum_mul, Finset.sum_eq_single ν]
    · rw [mul_assoc]
    · intro μ _ hμ; rw [← mul_assoc]; exact hoff μ ν hμ
    · intro hn; rw [hzero ν (by simpa using hn), zero_mul]
  have h2 : weightProj A χ ν * M = weightProj A χ ν * M * weightProj A χ ν := by
    have e : weightProj A χ ν * M = (weightProj A χ ν * M) * (∑ μ ∈ Finset.range (A.card + 1), weightProj A χ μ) := by
      rw [hsum, mul_one]
    refine e.trans ?_
    rw [Finset.mul_sum, Finset.sum_eq_single ν]
    · intro μ _ hμ; exact hoff ν μ (Ne.symm hμ)
    · intro hn; rw [hzero ν (by simpa using hn), mul_zero]
  exact h1.trans h2.symm

private lemma com_weightProj {A : Finset V} {M : Op V} (h : ∀ a, Commute M (spinA A a)) {χ : Fin 2 → ℂ}
    (hχ : ip χ χ = 1) (ν : ℕ) : Commute M (weightProj A χ ν) :=
  com_weightProj_dir hχ (Commute.sum_right _ _ _ fun a _ => (h a).smul_right _) ν

private lemma com_topProj {A : Finset V} {M : Op V} (h : ∀ a, Commute M (spinA A a)) {χ : Fin 2 → ℂ}
    (hχ : ip χ χ = 1) (ν : ℕ) : Commute M (topProj A χ ν) :=
  (com_spinProj (com_totSq h) _).mul_right (com_weightProj h hχ ν)

private lemma spinProj_pr (A : Finset V) (k : ℕ) : IsPr (spinProj A k) :=
  ⟨((spinProj_facts A).1 k).1.star_eq, ((spinProj_facts A).1 k).2.1⟩

private lemma topProj_pr (A : Finset V) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) {ν : ℕ} (hν : 2 * ν ≤ A.card) :
    IsPr (topProj A χ ν) :=
  ⟨(topProj_facts A χ hχ ν hν).1.star_eq, (topProj_facts A χ hχ ν hν).2.1⟩

private lemma spinProj_mul_top (A : Finset V) (χ : Fin 2 → ℂ) (ν : ℕ) :
    spinProj A (A.card - 2 * ν) * topProj A χ ν = topProj A χ ν := by
  unfold topProj
  rw [← mul_assoc, (spinProj_pr A _).2]

private lemma supp_spinProj (A : Finset V) (k : ℕ) : Supp A (spinProj A k) :=
  supp_of_commute fun _ hy m => com_spinProj (com_totSq fun a => siteOp_comm_spinA hy m a) k

/-! ### Directions -/

private lemma ip_unit {χ : Fin 2 → ℂ} : ip χ χ = 1 ↔ conj (χ 0) * χ 0 + conj (χ 1) * χ 1 = 1 := by
  simp [ip, dotProduct, Fin.sum_univ_two]

/-- `|χ⟩⟨χ| = 1/2 + ∑ n_a s_a`. -/
private lemma site_dir (s : V) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) :
    siteOp s (Matrix.vecMulVec χ (star χ)) = (1 / 2 : ℂ) • (1 : Op V) + ∑ a, (nvec χ a : ℂ) • spinA {s} a := by
  have h := ip_unit.1 hχ
  have hm : Matrix.vecMulVec χ (star χ) = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ∑ a, (nvec χ a : ℂ) • ((1 / 2 : ℂ) • sigma a) := by
    have hn : ∀ a, (nvec χ a : ℂ) = ![conj (χ 0) * χ 1 + conj (χ 1) * χ 0,
        Complex.I * (conj (χ 1) * χ 0 - conj (χ 0) * χ 1), conj (χ 0) * χ 0 - conj (χ 1) * χ 1] a := by
      intro a
      fin_cases a <;> apply Complex.ext <;>
        simp [nvec, dotProduct, Matrix.mulVec, Fin.sum_univ_two, sigma] <;> ring
    simp only [Fin.sum_univ_three, hn]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sigma, Matrix.vecMulVec_apply]
    · linear_combination (1 / 2 : ℂ) * h
    · linear_combination (1 / 2 : ℂ) * (conj (χ 1) * χ 0 - conj (χ 0) * χ 1) * Complex.I_sq
    · linear_combination (1 / 2 : ℂ) * (conj (χ 0) * χ 1 - conj (χ 1) * χ 0) * Complex.I_sq
    · linear_combination (1 / 2 : ℂ) * h
  rw [hm, siteOp_add', siteOp_smul', siteOp_one']
  congr 1
  simp only [Fin.sum_univ_three, siteOp_add', siteOp_smul', spinA_single]

private lemma perp_unit' {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) : ip (perp χ) (perp χ) = 1 := by
  rw [ip_unit] at hχ ⊢
  simp [perp]
  linear_combination hχ

private lemma dir_add_perp {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) :
    Matrix.vecMulVec χ (star χ) + Matrix.vecMulVec (perp χ) (star (perp χ)) = 1 := by
  have h := ip_unit.1 hχ
  ext i j
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def]
  fin_cases i <;> fin_cases j <;> simp [perp]
  · linear_combination h
  · ring
  · ring
  · linear_combination h

private lemma dir_pr (s : V) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) : IsPr (siteOp s (Matrix.vecMulVec χ (star χ))) := by
  have h := ip_unit.1 hχ
  refine ⟨?_, ?_⟩
  · rw [siteOp_star]
    congr 1
    ext i j
    simp [Matrix.vecMulVec_apply, Matrix.star_apply, mul_comm]
  · rw [siteOp_mul]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def]
    linear_combination (χ i * conj (χ j)) * h

/-- `t = (1 - n n') / 2`. -/
private lemma angle_eq {χ χ' : Fin 2 → ℂ} (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1) :
    angle χ χ' = (1 - ∑ a, nvec χ a * nvec χ' a) / 2 := by
  have h := congrArg Complex.re (ip_unit.1 hχ)
  have h' := congrArg Complex.re (ip_unit.1 hχ')
  simp at h h'
  have e : ‖ip χ χ'‖ ^ 2 = Complex.normSq (ip χ χ') := (Complex.normSq_eq_norm_sq _).symm
  rw [angle, e]
  simp [ip, nvec, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_three, sigma, Complex.normSq_apply]
  linear_combination (-1 / 2 : ℝ) * h + (-1 / 2 : ℝ) *
    ((χ 0).re * (χ 0).re + (χ 0).im * (χ 0).im + ((χ 1).re * (χ 1).re + (χ 1).im * (χ 1).im)) * h'

/-- The components of `χ - c χ'` along `χ'` and orthogonal to it. -/
private lemma dir_diff {χ χ' : Fin 2 → ℂ} (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1) :
    ∃ x y : ℂ, ‖x‖ ^ 2 ≤ angle χ χ' ^ 2 ∧ ‖y‖ ^ 2 = angle χ χ' ∧ 0 ≤ angle χ χ' ∧
      ∀ i, χ i - conj (wallPhase χ χ') * χ' i = x * χ' i + y * perp χ' i := by
  have h := ip_unit.1 hχ
  have h' := ip_unit.1 hχ'
  have hsum : ‖ip χ χ'‖ ^ 2 + ‖ip (perp χ') χ‖ ^ 2 = 1 := by
    have e : ∀ a : ℂ, ((‖a‖ ^ 2 : ℝ) : ℂ) = conj a * a := fun a => by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    have h2 : ((‖ip χ χ'‖ ^ 2 + ‖ip (perp χ') χ‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_add, e, e]
      simp [ip, dotProduct, Fin.sum_univ_two, perp]
      linear_combination h + (conj (χ 0) * χ 0 + conj (χ 1) * χ 1) * h'
    exact_mod_cast h2
  have ht : ‖ip (perp χ') χ‖ ^ 2 = angle χ χ' := by rw [angle]; linarith
  have h0 : 0 ≤ angle χ χ' := ht ▸ sq_nonneg _
  have hc : ip χ' χ = conj (ip χ χ') := by
    simp [ip, dotProduct, Fin.sum_univ_two]; ring
  refine ⟨ip χ' χ - conj (wallPhase χ χ'), ip (perp χ') χ, ?_, ht, h0, ?_⟩
  · have hle : ‖ip χ χ'‖ ≤ 1 := by
      have := sq_nonneg ‖ip (perp χ') χ‖
      nlinarith [norm_nonneg (ip χ χ')]
    have hx : ‖ip χ' χ - conj (wallPhase χ χ')‖ = 1 - ‖ip χ χ'‖ := by
      rw [hc, ← map_sub, RCLike.norm_conj]
      by_cases hz : ip χ χ' = 0
      · simp [wallPhase, hz]
      · have hn : (‖ip χ χ'‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
        have hw : ip χ χ' - wallPhase χ χ' = -(((1 - ‖ip χ χ'‖ : ℝ) : ℂ) * wallPhase χ χ') := by
          rw [wallPhase, ite_eq_right hz]
          push_cast
          field_simp
          ring
        rw [hw, norm_neg, norm_mul, wallPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
    rw [hx]
    refine pow_le_pow_left₀ (by linarith) ?_ 2
    rw [angle]
    nlinarith [norm_nonneg (ip χ χ')]
  · intro i
    have hd : ip χ' χ * χ' i + ip (perp χ') χ * perp χ' i = χ i := by
      have := fun j => congrFun (congrFun (dir_add_perp hχ') i) j
      have h0 := this 0
      have h1 := this 1
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Matrix.one_apply] at h0 h1
      have e : χ i = (if i = 0 then 1 else 0) * χ 0 + (if i = 1 then 1 else 0) * χ 1 := by
        fin_cases i <;> simp
      rw [e, ← h0, ← h1]
      simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def]
      ring
    linear_combination -hd

/-! ### Integrals over two directions -/

/-- The product of the invariant measures for two directions. -/
private def dir2 : Measure (Dir × Dir) := dirMeasure.prod dirMeasure

private instance : IsProbabilityMeasure dir2 := by unfold dir2; infer_instance

private lemma dirVec_mem (z : Dir) : dirVec z ∈ Metric.closedBall (0 : Fin 2 → ℂ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  have h := congrArg Complex.re (ip_unit.1 (dirVec_unit z))
  simp at h
  intro i
  rw [← abs_of_nonneg (norm_nonneg _), ← sq_le_one_iff_abs_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · nlinarith [mul_self_nonneg (dirVec z 1).re, mul_self_nonneg (dirVec z 1).im]
  · nlinarith [mul_self_nonneg (dirVec z 0).re, mul_self_nonneg (dirVec z 0).im]

private lemma integrable_dir2 {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {g : (Fin 2 → ℂ) × (Fin 2 → ℂ) → E} (hg : Continuous g) :
    Integrable (fun p : Dir × Dir => g (dirVec p.1, dirVec p.2)) dir2 := by
  have hK : IsCompact (Metric.closedBall (0 : Fin 2 → ℂ) 1 ×ˢ Metric.closedBall (0 : Fin 2 → ℂ) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound (C := C) ?_ (Filter.Eventually.of_forall fun p => hC _ ⟨dirVec_mem _, dirVec_mem _⟩)
  exact (hg.measurable.comp ((measurable_dirVec.comp measurable_fst).prodMk
    (measurable_dirVec.comp measurable_snd))).aestronglyMeasurable

private lemma integrable_dir {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {g : (Fin 2 → ℂ) → E} (hg : Continuous g) : Integrable (fun z : Dir => g (dirVec z)) dirMeasure := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin 2 → ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound (C := C) (hg.measurable.comp measurable_dirVec).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => hC _ (dirVec_mem _))

/-- The integral of an operator over the direction. -/
private def mint (M : (Fin 2 → ℂ) → Op V) : Op V := Matrix.of fun σ τ => ∫ z, M (dirVec z) σ τ ∂dirMeasure

private lemma cont_entry {X : Type*} [TopologicalSpace X] {M : X → Op V} (h : Continuous M) (σ τ : Cfg V) :
    Continuous fun x => M x σ τ := (continuous_apply τ).comp ((continuous_apply σ).comp h)

private lemma cont_quad {X : Type*} [TopologicalSpace X] {M : X → Op V} (h : Continuous M) (Ψ : Cfg V → ℂ) :
    Continuous fun x => quad (M x) Ψ := by
  simp only [quad_expand]
  refine Complex.continuous_re.comp (continuous_finset_sum _ fun σ _ => continuous_finset_sum _ fun τ _ => ?_)
  exact (continuous_const.mul (cont_entry h σ τ)).mul continuous_const

private lemma quad_mul_expand (M N : Op V) (Ψ : Cfg V → ℂ) :
    quad (M * N) Ψ = (∑ σ, ∑ τ, ∑ α, conj (Ψ σ) * Ψ τ * (M σ α * N α τ)).re := by
  rw [quad_expand]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => by ring

private lemma int_quad (M N : (Fin 2 → ℂ) → Op V) (hM : Continuous M) (hN : Continuous N) (Ψ : Cfg V → ℂ) :
    ∫ p, quad (M (dirVec p.1) * N (dirVec p.2)) Ψ ∂dir2 = quad (mint M * mint N) Ψ := by
  have hi : ∀ σ τ α, Integrable (fun p : Dir × Dir => conj (Ψ σ) * Ψ τ * (M (dirVec p.1) σ α * N (dirVec p.2) α τ))
      dir2 := fun σ τ α => by
    refine integrable_dir2 (g := fun q => conj (Ψ σ) * Ψ τ * (M q.1 σ α * N q.2 α τ)) ?_
    exact continuous_const.mul (((cont_entry hM σ α).comp continuous_fst).mul ((cont_entry hN α τ).comp continuous_snd))
  simp only [quad_mul_expand]
  have hre : ∀ f : Dir × Dir → ℂ, Integrable f dir2 → ∫ p, (f p).re ∂dir2 = (∫ p, f p ∂dir2).re := fun f hf =>
    integral_re hf
  rw [hre _ (integrable_finset_sum _ fun σ _ => integrable_finset_sum _ fun τ _ => integrable_finset_sum _ fun α _ =>
    hi σ τ α)]
  congr 1
  rw [integral_finset_sum _ fun σ _ => integrable_finset_sum _ fun τ _ => integrable_finset_sum _ fun α _ => hi σ τ α]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finset_sum _ fun τ _ => integrable_finset_sum _ fun α _ => hi σ τ α]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [integral_finset_sum _ fun α _ => hi σ τ α]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_const_mul]
  congr 1
  exact integral_prod_mul (fun z => M (dirVec z) σ α) (fun z => N (dirVec z) α τ)

/-- The integral over two labels. -/
private lemma labels_eq (V : Type*) [Fintype V] [DecidableEq V] : (labelMeasure V).prod (labelMeasure V) =
    ∑ B : Finset V, ∑ B' : Finset V, dir2.map fun p => ((p.1, B), (p.2, B')) := by
  have h1 : labelMeasure V = Measure.sum fun B : Finset V => dirMeasure.map fun z => (z, B) := by
    unfold labelMeasure Measure.count
    rw [Measure.prod_sum_right]
    congr 1
    funext B
    exact Measure.prod_dirac _
  rw [h1, Measure.prod_sum, Measure.sum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun B' _ => ?_
  exact Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)

private lemma labels_le {f : Label V × Label V → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (h : (∀ B B', Integrable (fun p : Dir × Dir => f ((p.1, B), (p.2, B'))) dir2) →
      ∫ p : Dir × Dir, ∑ B, ∑ B', f ((p.1, B), (p.2, B')) ∂dir2 ≤ R) :
    ∫ p, f p ∂(labelMeasure V).prod (labelMeasure V) ≤ R := by
  by_cases hf : Integrable f ((labelMeasure V).prod (labelMeasure V))
  · rw [labels_eq] at hf ⊢
    have hm : ∀ B B' : Finset V, Measurable fun p : Dir × Dir => ((p.1, B), (p.2, B')) := fun B B' => by fun_prop
    have h1 := integrable_finset_sum_measure.1 hf
    have h2 := fun B => integrable_finset_sum_measure.1 (h1 B (Finset.mem_univ _))
    have h3 : ∀ B B', Integrable (fun p : Dir × Dir => f ((p.1, B), (p.2, B'))) dir2 := fun B B' =>
      (integrable_map_measure (h2 B B' (Finset.mem_univ _)).aestronglyMeasurable (hm B B').aemeasurable).1
        (h2 B B' (Finset.mem_univ _))
    refine le_trans (le_of_eq ?_) (h h3)
    rw [integral_finset_sum_measure h1, integral_finset_sum _ fun B _ => integrable_finset_sum _ fun B' _ => h3 B B']
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [integral_finset_sum_measure (h2 B), integral_finset_sum _ fun B' _ => h3 B B']
    refine Finset.sum_congr rfl fun B' _ => ?_
    exact integral_map (hm B B').aemeasurable (h2 B B' (Finset.mem_univ _)).aestronglyMeasurable
  · rw [integral_undef hf]; exact hR

/-! ### Vectors on disjoint sets of sites -/

/-- `f` depends only on the spins in `A`. -/
private def Ind (A : Finset V) (f : Cfg V → ℂ) : Prop := ∀ σ τ, (∀ y ∈ A, σ y = τ y) → f σ = f τ

private lemma siteOp_mulVec (y : V) (m : Matrix (Fin 2) (Fin 2) ℂ) (f : Cfg V → ℂ) (σ : Cfg V) :
    (siteOp y m *ᵥ f) σ = ∑ i, m (σ y) i * f (Function.update σ y i) := by
  simp only [Matrix.mulVec, dotProduct, siteOp, Matrix.of_apply]
  have h : ∀ i, m (σ y) i * f (Function.update σ y i) =
      ∑ τ, if τ = Function.update σ y i then m (σ y) i * f τ else 0 := fun i => by simp
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h1 : ∀ x, x ≠ y → σ x = τ x
  · rw [ite_eq_left h1, Finset.sum_eq_single (τ y)]
    · rw [ite_eq_left]
      funext x
      by_cases hx : x = y
      · subst hx; simp
      · simp [hx, h1 x hx]
    · intro i _ hi
      rw [ite_eq_right]
      intro h2
      exact hi (by rw [h2]; simp)
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · rw [ite_eq_right h1, zero_mul]
    refine (Finset.sum_eq_zero fun i _ => ite_eq_right fun h2 => h1 fun x hx => ?_).symm
    rw [h2]; simp [hx]

private lemma ind_of_update {A : Finset V} {f : Cfg V → ℂ} (h : ∀ y, y ∉ A → ∀ σ i, f (Function.update σ y i) = f σ) :
    Ind A f := by
  intro σ τ hst
  have key : ∀ S : Finset V, Disjoint S A → f (fun y => if y ∈ S then τ y else σ y) = f σ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert y S hy ih =>
      intro hd
      rw [Finset.disjoint_insert_left] at hd
      rw [← ih hd.2, ← h y hd.1 (fun y => if y ∈ S then τ y else σ y) (τ y)]
      congr 1
      funext x
      by_cases hx : x = y
      · subst hx; simp
      · simp [hx]
  have h1 := key (Finset.univ \ A) Finset.sdiff_disjoint
  rw [← h1]
  congr 1
  funext y
  by_cases hy : y ∈ A
  · simp [hy, hst y hy]
  · simp [hy]

private lemma ind_mulVec {A : Finset V} {M : Op V} (h : ∀ y, y ∉ A → ∀ m, Commute (siteOp y m) M) {f : Cfg V → ℂ}
    (hf : Ind A f) : Ind A (M *ᵥ f) := by
  refine ind_of_update fun y hy σ i => ?_
  have h1 : siteOp y (Matrix.of fun _ _ => (1 / 2 : ℂ)) *ᵥ f = f := by
    funext τ
    rw [siteOp_mulVec]
    have h2 : ∀ i, f (Function.update τ y i) = f τ := fun i => hf _ _ fun x hx => by
      rw [Function.update_of_ne (fun h => hy (by rw [← h]; exact hx))]
    simp only [h2, Matrix.of_apply, Fin.sum_univ_two]
    ring
  have h3 : M *ᵥ f = siteOp y (Matrix.of fun _ _ => (1 / 2 : ℂ)) *ᵥ (M *ᵥ f) := by
    rw [Matrix.mulVec_mulVec, (h y hy _).eq, ← Matrix.mulVec_mulVec, h1]
  rw [h3, siteOp_mulVec, siteOp_mulVec]
  simp

private lemma ind_prodVec (A : Finset V) (χ : Fin 2 → ℂ) (B : Finset V) : Ind A (prodVec A χ B) :=
  fun _ _ h => wprodVec_congr A χ B h

private lemma mulVec_prod {C C' : Finset V} (hd : Disjoint C C') {M M' : Op V} (hM : Supp C M)
    (hM' : ∀ y, y ∉ C' → ∀ m, Commute (siteOp y m) M') {f f' : Cfg V → ℂ} (hf : Ind C f) (hf' : Ind C' f') :
    (fun σ => (M *ᵥ f) σ * (M' *ᵥ f') σ) = (M * M') *ᵥ fun σ => f σ * f' σ := by
  have h1 : (M' *ᵥ fun σ => f' σ * f σ) = fun σ => (M' *ᵥ f') σ * f σ :=
    mulVec_mul_indep (supp_of_commute hM') f' f fun σ τ h => hf _ _ fun y hy => h y (Finset.disjoint_left.1 hd hy)
  have h2 : (M *ᵥ fun σ => f σ * (M' *ᵥ f') σ) = fun σ => (M *ᵥ f) σ * (M' *ᵥ f') σ :=
    mulVec_mul_indep hM f _ fun σ τ h => ind_mulVec hM' hf' _ _ fun y hy => h y (Finset.disjoint_right.1 hd hy)
  rw [← h2, ← Matrix.mulVec_mulVec]
  congr 1
  rw [show (fun σ => f σ * f' σ) = fun σ => f' σ * f σ from funext fun σ => mul_comm _ _, h1]
  exact funext fun σ => mul_comm _ _

/-- The sum over the flipped sites of the projections onto product vectors. -/
private lemma frame_sum {A A' : Finset V} {s : V} (hAA' : Disjoint A A') (hs : s ∉ A) (hs' : s ∉ A') {M : Op V}
    (hM : Supp (insert s (A ∪ A')) M) (χ χ' φ : Fin 2 → ℂ) (ν ν' : ℕ) (Ψ : Cfg V → ℂ) :
    ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', partNorm (insert s (A ∪ A'))
      (M *ᵥ fun σ => prodVec A χ B σ * φ (σ s) * prodVec A' χ' B' σ) Ψ =
    quad (M * (weightProj A χ ν * weightProj A' χ' ν' * siteOp s (Matrix.vecMulVec φ (star φ))) * star M) Ψ := by
  have h1 : ∀ B B', partNorm (insert s (A ∪ A')) (M *ᵥ fun σ => prodVec A χ B σ * φ (σ s) * prodVec A' χ' B' σ) Ψ =
      quad (M * (wker (insert s (A ∪ A')) fun σ τ => (prodVec A χ B σ * φ (σ s) * prodVec A' χ' B' σ) *
        conj (prodVec A χ B τ * φ (τ s) * prodVec A' χ' B' τ)) * star M) Ψ := fun B B' => partNorm_mulVec hM _ _
  simp only [h1, ← quad_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  congr 3
  have hd2 : Disjoint (A ∪ A') {s} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_union]; tauto
  rw [wweight_ker, wweight_ker, wsiteOp_ker, wker_mul A A' hAA', wker_mul (A ∪ A') {s} hd2]
  · ext σ τ
    simp only [Matrix.sum_apply, wker, Matrix.of_apply]
    have hT : (A ∪ A') ∪ {s} = insert s (A ∪ A') := by rw [Finset.union_comm, Finset.insert_eq]
    rw [hT]
    by_cases h : ∀ y, y ∉ insert s (A ∪ A') → σ y = τ y
    · simp only [ite_eq_left h]
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun B' _ => ?_
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, map_mul]
      ring
    · simp only [ite_eq_right h, Finset.sum_const_zero]
  · intro σ τ σ' τ' h h'
    have e1 : ∀ B, prodVec A χ B σ = prodVec A χ B σ' := fun B => ind_prodVec A χ B _ _ fun y hy => h y (Finset.mem_union_left _ hy)
    have e2 : ∀ B, prodVec A χ B τ = prodVec A χ B τ' := fun B => ind_prodVec A χ B _ _ fun y hy => h' y (Finset.mem_union_left _ hy)
    have e3 : ∀ B, prodVec A' χ' B σ = prodVec A' χ' B σ' := fun B => ind_prodVec A' χ' B _ _ fun y hy => h y (Finset.mem_union_right _ hy)
    have e4 : ∀ B, prodVec A' χ' B τ = prodVec A' χ' B τ' := fun B => ind_prodVec A' χ' B _ _ fun y hy => h' y (Finset.mem_union_right _ hy)
    simp only [e1, e2, e3, e4]
  · intro σ τ σ' τ' h h'
    rw [h s (Finset.mem_singleton_self s), h' s (Finset.mem_singleton_self s)]
  · intro σ τ σ' τ' h h'
    exact Finset.sum_congr rfl fun B _ => by rw [ind_prodVec A χ B _ _ h, ind_prodVec A χ B _ _ h']
  · intro σ τ σ' τ' h h'
    exact Finset.sum_congr rfl fun B _ => by rw [ind_prodVec A' χ' B _ _ h, ind_prodVec A' χ' B _ _ h']

/-! ### A spin that lowers the spin of a set -/

private lemma op_ext {M N : Op V} (h : ∀ Ψ : Cfg V → ℂ, M *ᵥ Ψ = N *ᵥ Ψ) : M = N :=
  Matrix.ext_of_mulVec_single fun i => h _

private lemma sqn_eq_zero {Ψ : Cfg V → ℂ} (h : sqn Ψ = 0) : Ψ = 0 := by
  funext τ
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => sq_nonneg ‖Ψ σ‖).1 h τ (Finset.mem_univ _)
  simpa using h1

private lemma quad_congr {M N : Op V} (h : M = N) (Ψ : Cfg V → ℂ) : quad M Ψ = quad N Ψ := by rw [h]

/-- The spin is at least the weight. -/
private lemma low_weight (A : Finset V) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) {ν i : ℕ} (hi : i < A.card - 2 * ν) :
    spinProj A i * weightProj A χ ν = 0 := by
  obtain ⟨w1, w2, w3, w4⟩ := weightProj_facts A χ hχ ν
  obtain ⟨p1, p2, p3⟩ := (spinProj_facts A).1 i
  have hc : Commute (spinProj A i) (weightProj A χ ν) := spinProj_commute A i _ w4
  set P := spinProj A i
  set W := weightProj A χ ν
  set S : Op V := ∑ a, (nvec χ a : ℂ) • spinA A a
  have hSP : S * P = P * S := by
    have : Commute (totSq A) S := Commute.sum_right _ _ _ fun a _ => (totSq_commute A a).smul_right _
    exact (spinProj_commute A i S this).eq.symm
  have hS : S * (P * W) = (((A.card : ℂ) / 2 - ν)) • (P * W) := by
    rw [← mul_assoc, hSP, mul_assoc, w3, mul_smul_comm]
  have hT : totSq A * (P * W) = ((((i : ℝ) / 2 * ((i : ℝ) / 2 + 1) : ℝ)) : ℂ) • (P * W) := by
    rw [← mul_assoc, p3, smul_mul_assoc]
  have hj : ((A.card : ℂ) / 2 - ν) = (((A.card - 2 * ν : ℕ) : ℝ) / 2 : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  set k := A.card - 2 * ν
  have hR : star (raise A χ) * raise A χ * (P * W) =
      ((((i : ℝ) / 2 * ((i : ℝ) / 2 + 1) - (k : ℝ) / 2 * ((k : ℝ) / 2 + 1) : ℝ)) : ℂ) • (P * W) := by
    rw [lower_mul_raise A χ hχ, sub_mul, sub_mul, hT, mul_assoc, hS, mul_smul_comm, hS, hj]
    rw [smul_smul, ← sub_smul, ← sub_smul]
    congr 1
    push_cast; ring
  have hstar : star (P * W) = P * W := by rw [star_mul, w1.star_eq, p1.star_eq, hc.eq]
  have hid : (P * W) * (P * W) = P * W := by
    rw [mul_assoc, ← mul_assoc W, ← hc.eq, mul_assoc P, w2, ← mul_assoc, p2]
  refine op_ext fun Ψ => ?_
  rw [Matrix.zero_mulVec]
  apply sqn_eq_zero
  have h1 : sqn ((raise A χ * (P * W)) *ᵥ Ψ) =
      ((i : ℝ) / 2 * ((i : ℝ) / 2 + 1) - (k : ℝ) / 2 * ((k : ℝ) / 2 + 1)) * sqn ((P * W) *ᵥ Ψ) := by
    rw [← quad_sq, star_mul, mul_assoc, ← mul_assoc (star (raise A χ)), hR, mul_smul_comm, quad_smul, hstar]
    congr 1
    rw [← quad_sq, hstar]
  have h2 := sqn_nonneg ((raise A χ * (P * W)) *ᵥ Ψ)
  have h3 := sqn_nonneg ((P * W) *ᵥ Ψ)
  have h4 : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
  have h5 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  rw [h1] at h2
  have h6 : (i : ℝ) / 2 * ((i : ℝ) / 2 + 1) - (k : ℝ) / 2 * ((k : ℝ) / 2 + 1) < 0 := by nlinarith
  by_contra hne
  have h7 := mul_neg_of_neg_of_pos h6 (lt_of_le_of_ne h3 (Ne.symm hne))
  linarith

private lemma weight_fix (A : Finset V) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) (ν : ℕ) (Y : Op V)
    (h : (∑ a, (nvec χ a : ℂ) • spinA A a) * Y = ((A.card : ℂ) / 2 - ν) • Y) : weightProj A χ ν * Y = Y := by
  obtain ⟨horth, hsum⟩ := weightProj_orthogonal A χ hχ
  set S : Op V := ∑ a, (nvec χ a : ℂ) • spinA A a with hS
  have hstar : star S = S := by
    rw [hS, star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_smul, (spinA_isSelfAdjoint A a).star_eq]
    congr 1
    exact Complex.conj_ofReal _
  have hr : ∀ μ, weightProj A χ μ * S = ((A.card : ℂ) / 2 - μ) • weightProj A χ μ := fun μ => by
    have h1 := congrArg star (weightProj_facts A χ hχ μ).2.2.1
    rw [star_mul, ← hS, hstar, (weightProj_facts A χ hχ μ).1.star_eq, star_smul,
      (weightProj_facts A χ hχ μ).1.star_eq] at h1
    rw [h1]
    congr 1
    rw [star_sub, star_div₀, star_natCast, star_natCast, star_ofNat]
  have h0 : ∀ μ, μ ≠ ν → weightProj A χ μ * Y = 0 := by
    intro μ hne
    have h1 : weightProj A χ μ * S * Y = weightProj A χ μ * (S * Y) := mul_assoc _ _ _
    rw [hr, h, smul_mul_assoc, mul_smul_comm] at h1
    have h2 := sub_eq_zero.2 h1
    rw [← sub_smul] at h2
    refine (smul_eq_zero.1 h2).resolve_left fun he => hne ?_
    have : (μ : ℂ) = ν := by linear_combination -he
    exact Nat.cast_injective this
  have hzero : A.card < ν → weightProj A χ ν = 0 := by
    intro hμ
    ext σ τ
    simp [weightProj, Finset.powersetCard_eq_empty.2 hμ]
  have e : Y = ∑ μ ∈ Finset.range (A.card + 1), weightProj A χ μ * Y := by rw [← Finset.sum_mul, hsum, one_mul]
  conv_rhs => rw [e]
  symm
  refine Finset.sum_eq_single ν (fun μ _ hμ => h0 μ hμ) fun hn => ?_
  rw [hzero (by simpa using hn), zero_mul]

/-- With an aligned spin at `s` the flipped sites of `A` and of `A ∪ {s}` are the same. -/
private lemma weight_insert (A : Finset V) (s : V) (hs : s ∉ A) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) (ν : ℕ) :
    weightProj (insert s A) χ ν * siteOp s (Matrix.vecMulVec χ (star χ)) =
      weightProj A χ ν * siteOp s (Matrix.vecMulVec χ (star χ)) := by
  set u := siteOp s (Matrix.vecMulVec χ (star χ)) with hu
  obtain ⟨u1, u2⟩ := dir_pr s hχ
  rw [← hu] at u1 u2
  set S : Op V := ∑ a, (nvec χ a : ℂ) • spinA A a with hS
  set S' : Op V := ∑ a, (nvec χ a : ℂ) • spinA (insert s A) a with hS'
  set n : Op V := ∑ a, (nvec χ a : ℂ) • spinA {s} a with hn
  have hun : u = (1 / 2 : ℂ) • (1 : Op V) + n := site_dir s hχ
  have hnu : n * u = (1 / 2 : ℂ) • u := by
    have : n = u - (1 / 2 : ℂ) • (1 : Op V) := by rw [hun]; module
    rw [this, sub_mul, u2, smul_mul_assoc, one_mul]; module
  have hSS : S' = n + S := by
    rw [hS', hn, hS, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [spinA_insert A s hs, smul_add]
  have huS : Commute u S := Commute.sum_right _ _ _ fun a _ => (siteOp_comm_spinA hs _ a).smul_right _
  have huS' : Commute u S' := by
    rw [hSS]
    refine Commute.add_right ?_ huS
    rw [hun]
    exact (Commute.smul_left (Commute.one_left _) _).add_left (Commute.refl _)
  have huW : Commute u (weightProj A χ ν) := com_weightProj (fun a => siteOp_comm_spinA hs _ a) hχ ν
  -- the projection for `A ∪ {s}` commutes with `u`
  have huW' : Commute u (weightProj (insert s A) χ ν) := com_weightProj_dir hχ huS' ν
  have hcard : ((insert s A).card : ℂ) = A.card + 1 := by rw [Finset.card_insert_of_notMem hs]; push_cast; ring
  have h1 : weightProj A χ ν * (weightProj (insert s A) χ ν * u) = weightProj (insert s A) χ ν * u := by
    refine weight_fix A hχ ν _ ?_
    rw [← hS, show S = S' - n by rw [hSS]; abel, sub_mul, ← mul_assoc, (weightProj_facts (insert s A) χ hχ ν).2.2.1,
      smul_mul_assoc, ← huW'.eq, ← mul_assoc, hnu, smul_mul_assoc, ← sub_smul, hcard]
    congr 1; ring
  have h2 : weightProj (insert s A) χ ν * (weightProj A χ ν * u) = weightProj A χ ν * u := by
    refine weight_fix (insert s A) hχ ν _ ?_
    rw [← hS', hSS, add_mul, ← mul_assoc S, (weightProj_facts A χ hχ ν).2.2.1, ← huW.eq, ← mul_assoc, hnu,
      smul_mul_assoc, smul_mul_assoc, ← huW.eq, ← add_smul, hcard]
    congr 1; ring
  have h3 := congrArg star h1
  rw [star_mul, star_mul, u1, (weightProj_facts (insert s A) χ hχ ν).1.star_eq, (weightProj_facts A χ hχ ν).1.star_eq,
    huW'.eq] at h3
  rw [← h2, ← h3, mul_assoc, huW.eq]

private lemma com_spinProj_insert (A : Finset V) {C : Finset V} (h : A ⊆ C) (i j : ℕ) :
    Commute (spinProj A i) (spinProj C j) :=
  spinProj_commute A i _ (com_spinProj (com_totSq fun a => totSq_commute_of_subset h a) j)

private lemma up_or_down (A : Finset V) (s : V) (hs : s ∉ A) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) (ν : ℕ)
    (hν : 2 * ν ≤ A.card) (k : ℕ) (hk : k = A.card - 2 * ν) :
    spinProj (insert s A) (k + 1) * weightProj A χ ν =
      spinProj A k * (spinProj (insert s A) (k + 1) * weightProj A χ ν) +
      spinProj A (k + 2) * (spinProj (insert s A) (k + 1) * weightProj A χ ν) := by
  obtain ⟨_, _, hpar, hsum⟩ := spinProj_facts A
  set X := spinProj (insert s A) (k + 1) * weightProj A χ ν with hX
  have h0 : ∀ i, i ≠ k → i ≠ k + 2 → spinProj A i * X = 0 := by
    intro i h1 h2
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · rw [hX, ← mul_assoc, (com_spinProj_insert A (Finset.subset_insert s A) i (k + 1)).eq, mul_assoc,
        low_weight A hχ (hk ▸ h3), mul_zero]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h4 := (spinProj_facts (insert s A)).2.1
      rw [hX, ← mul_assoc, spinProj_split A s hs i', add_mul, mul_assoc, mul_assoc _ (spinProj (insert s A) i'),
        h4 _ _ (by omega), h4 _ _ (by omega)]
      simp
  have h1 : X = ∑ μ ∈ Finset.range (A.card / 2 + 1), spinProj A (A.card - 2 * μ) * X := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have h2 : ∀ μ ∈ Finset.range (A.card / 2 + 1), spinProj A (A.card - 2 * μ) * X =
      (if μ = ν then spinProj A k * X else 0) + (if μ + 1 = ν then spinProj A (k + 2) * X else 0) := by
    intro μ hμ
    rw [Finset.mem_range] at hμ
    by_cases h3 : μ = ν
    · rw [ite_eq_left h3, ite_eq_right (by omega), add_zero, hk, h3]
    · rw [ite_eq_right h3, zero_add]
      by_cases h4 : μ + 1 = ν
      · rw [ite_eq_left h4, show A.card - 2 * μ = k + 2 by omega]
      · rw [ite_eq_right h4]
        exact h0 _ (by omega) (by omega)
  conv_lhs => rw [h1]
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_ite_eq' _ ν,
    ite_eq_left (Finset.mem_range.2 (by omega))]
  congr 1
  rcases ν with _ | ν
  · rw [Finset.sum_eq_zero fun μ _ => ite_eq_right (by omega)]
    have : spinProj A (k + 2) = 0 := by
      by_contra hne
      have := (hpar _ hne).1
      omega
    rw [this, zero_mul]
  · simp only [add_left_inj]
    rw [Finset.sum_ite_eq' _ ν, ite_eq_left (Finset.mem_range.2 (by omega))]

/-- The part of `χ_B ⊗ χ_s` with total spin `(k+1)/2` that is not in `P_k χ_B ⊗ χ_s`. -/
private lemma defect_op (A : Finset V) (s : V) (hs : s ∉ A) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) (ν : ℕ)
    (hν : 2 * ν ≤ A.card) (k : ℕ) (hk : k = A.card - 2 * ν) :
    (spinProj (insert s A) (k + 1) - spinProj A k) *
        (weightProj A χ ν * siteOp s (Matrix.vecMulVec χ (star χ))) =
      spinProj A (k + 2) * spinProj (insert s A) (k + 1) *
        (weightProj A χ ν * siteOp s (Matrix.vecMulVec χ (star χ))) := by
  have h1 := up_or_down A s hs hχ ν hν k hk
  have h2 := spinProj_mul_topProj A s hs χ hχ ν hν
  have h3 := weight_insert A s hs hχ ν
  have hc : (insert s A).card - 2 * ν = k + 1 := by rw [Finset.card_insert_of_notMem hs]; omega
  obtain ⟨_, u2⟩ := dir_pr s hχ
  set u := siteOp s (Matrix.vecMulVec χ (star χ))
  rw [topProj, topProj, hc, ← hk] at h2
  have h4 : spinProj A k * (spinProj (insert s A) (k + 1) * weightProj A χ ν) * u = spinProj A k * (weightProj A χ ν * u) := by
    calc _ = spinProj A k * (spinProj (insert s A) (k + 1) * (weightProj A χ ν * u)) := by simp only [mul_assoc]
      _ = spinProj A k * (spinProj (insert s A) (k + 1) * (weightProj (insert s A) χ ν * u)) := by rw [h3]
      _ = spinProj A k * (spinProj (insert s A) (k + 1) * weightProj (insert s A) χ ν) * u := by simp only [mul_assoc]
      _ = _ := by rw [h2, mul_assoc, u2, mul_assoc]
  rw [sub_mul, ← mul_assoc, h1, add_mul, h4]
  simp only [mul_assoc]
  abel

private lemma spinA_sq (s : V) : ∑ a, spinA {s} a * spinA {s} a = (3 / 4 : ℂ) • (1 : Op V) := by
  simp only [spinA_single, siteOp_mul]
  have h : ∀ a, ((1 / 2 : ℂ) • sigma a) * ((1 / 2 : ℂ) • sigma a) = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro a
    ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [sigma, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    all_goals linear_combination (-1 / 4 : ℂ) * Complex.I_mul_I
  simp only [h, siteOp_smul', siteOp_one', Fin.sum_univ_three]
  module

private lemma spinA_insert_vector (A : Finset V) (s : V) (hs : s ∉ A) : IsVectorOp (insert s A) (spinA {s}) := by
  intro a
  have hd : Disjoint A {s} := Finset.disjoint_singleton_right.2 hs
  have h1 := spinA_comm {s} a
  have h2 := spinA_comm {s} (a + 2)
  have e1 : a + 2 + 1 = a := (by decide : ∀ b : Fin 3, b + 2 + 1 = b) a
  have e2 : a + 2 + 2 = a + 1 := (by decide : ∀ b : Fin 3, b + 2 + 2 = b + 1) a
  rw [e1, e2] at h2
  have hc := fun b => (spinA_commute_of_disjoint hd a b).eq
  rw [spinA_insert A s hs]
  refine ⟨(Commute.refl _).add_left (hc a), ?_, ?_⟩
  · rw [add_mul, mul_add, hc, ← h1]; abel
  · rw [add_mul, mul_add, hc, neg_smul, ← h2]; abel

/-- The size of the defect: `R W_ν u R = (k+3)⁻¹ P_{k+2} F` with `F` for `A ∪ {s}`. -/
private lemma defect_sq (A : Finset V) (s : V) (hs : s ∉ A) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) (ν : ℕ)
    (hν : 2 * ν ≤ A.card) (k : ℕ) (hk : k = A.card - 2 * ν) :
    (spinProj (insert s A) (k + 1) - spinProj A k) *
        (weightProj A χ ν * siteOp s (Matrix.vecMulVec χ (star χ))) *
        star (spinProj (insert s A) (k + 1) - spinProj A k) =
      ((1 / ((k : ℝ) + 3) : ℝ) : ℂ) • (spinProj A (k + 2) * topProj (insert s A) χ ν) := by
  have hc : (insert s A).card - 2 * ν = k + 1 := by rw [Finset.card_insert_of_notMem hs]; omega
  have hν' : 2 * ν ≤ (insert s A).card := by rw [Finset.card_insert_of_notMem hs]; omega
  have h1 := defect_op A s hs hχ ν hν k hk
  have h3 := weight_insert A s hs hχ ν
  have hu := dir_pr s hχ
  have hW := weightProj_facts A χ hχ ν
  have hW' := weightProj_facts (insert s A) χ hχ ν
  have huW : Commute (siteOp s (Matrix.vecMulVec χ (star χ))) (weightProj A χ ν) :=
    com_weightProj (fun a => siteOp_comm_spinA hs _ a) hχ ν
  have hus := site_dir s hχ
  have hvec := topProj_vector (insert s A) χ hχ ν hν' (spinA {s}) (spinA_insert_vector A s hs)
  have hPQ := com_spinProj_insert A (Finset.subset_insert s A) (k + 2) (k + 1)
  have hPF : Commute (spinProj A (k + 2)) (topProj (insert s A) χ ν) := spinProj_commute A (k + 2) _
    (com_topProj (fun a => totSq_commute_of_subset (Finset.subset_insert s A) a) hχ ν)
  have hF := topProj_pr (insert s A) hχ hν'
  have hP := spinProj_pr A (k + 2)
  have hQ := spinProj_pr (insert s A) (k + 1)
  have hTA := ((spinProj_facts A).1 (k + 2)).2.2
  have hTF : totSq (insert s A) * topProj (insert s A) χ ν =
      ((((k + 1 : ℕ) : ℝ) / 2 * (((k + 1 : ℕ) : ℝ) / 2 + 1) : ℝ) : ℂ) • topProj (insert s A) χ ν := by
    have := ((spinProj_facts (insert s A)).1 (k + 1)).2.2
    rw [topProj, hc, ← mul_assoc, this, smul_mul_assoc]
  have hTins := totSq_insert A s hs
  have hFdef : topProj (insert s A) χ ν = spinProj (insert s A) (k + 1) * weightProj (insert s A) χ ν := by
    rw [topProj, hc]
  have hQW' : Commute (spinProj (insert s A) (k + 1)) (weightProj (insert s A) χ ν) :=
    spinProj_commute _ _ _ hW'.2.2.2
  have hdot : ∑ a, spinA (insert s A) a * spinA {s} a = (3 / 4 : ℂ) • (1 : Op V) + spinDot s A := by
    rw [← spinA_sq s, spinDot, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [spinA_insert A s hs, add_mul]
    congr 1
    exact (spinA_commute_of_disjoint (Finset.disjoint_singleton_right.2 hs) a a).eq
  set u := siteOp s (Matrix.vecMulVec χ (star χ))
  set W := weightProj A χ ν
  set W' := weightProj (insert s A) χ ν
  set F := topProj (insert s A) χ ν
  set P := spinProj A (k + 2)
  set Q := spinProj (insert s A) (k + 1)
  set D := Q - spinProj A k
  have hWu : (W * u) * star (W * u) = W * u := by
    rw [star_mul, hu.1, hW.1.star_eq, mul_assoc, ← mul_assoc u, hu.2, huW.eq, ← mul_assoc, hW.2.1]
  have hWu' : W * u = W' * u * W' := by
    have h5 : star (W * u) = W * u := by rw [star_mul, hu.1, hW.1.star_eq, huW.eq]
    have h6 : u * W' = W' * u := by
      have := congrArg star h3
      rw [star_mul, hu.1, hW'.1.star_eq, h5] at this
      rw [this, h3]
    rw [mul_assoc, h6, ← mul_assoc, hW'.2.1, h3]
  have h7 : D * (W * u) * star D = P * (F * u * F) * P := by
    calc D * (W * u) * star D = (D * (W * u)) * star (D * (W * u)) := by
          rw [star_mul]
          calc _ = D * ((W * u) * star (W * u)) * star D := by rw [hWu]
            _ = _ := by simp only [mul_assoc]
      _ = P * Q * ((W * u) * star (W * u)) * (star Q * star P) := by
          rw [h1, star_mul (P * Q), star_mul P Q]; simp only [mul_assoc]
      _ = P * Q * (W' * u * W') * (Q * P) := by rw [hWu, hQ.1, hP.1, ← hWu']
      _ = P * ((Q * W') * u * (W' * Q)) * P := by simp only [mul_assoc]
      _ = _ := by rw [← hQW'.eq, ← hFdef]
  have h8 : P * (F * (∑ a, spinA (insert s A) a * spinA {s} a) * F) * P = (-((k : ℂ) + 1) / 4) • (P * F) := by
    have hX : spinDot s A = (1 / 2 : ℂ) • totSq (insert s A) - (1 / 2 : ℂ) • totSq A - (3 / 8 : ℂ) • (1 : Op V) := by
      rw [hTins]; module
    have e1 : P * (F * totSq (insert s A) * F) * P = ((((k + 1 : ℕ) : ℝ) / 2 * (((k + 1 : ℕ) : ℝ) / 2 + 1) : ℝ) : ℂ) • (P * F) := by
      rw [mul_assoc F, hTF, mul_smul_comm, hF.2, mul_smul_comm, smul_mul_assoc, mul_assoc, ← hPF.eq, ← mul_assoc, hP.2]
    have e2 : P * (F * totSq A * F) * P = ((((k + 2 : ℕ) : ℝ) / 2 * (((k + 2 : ℕ) : ℝ) / 2 + 1) : ℝ) : ℂ) • (P * F) := by
      rw [mul_assoc P, mul_assoc _ F P, ← hPF.eq, mul_assoc F, ← mul_assoc _ P F, hTA, smul_mul_assoc, mul_smul_comm,
        mul_smul_comm, ← mul_assoc F, ← hPF.eq, mul_assoc P F F, hF.2, ← mul_assoc, hP.2]
    have e3 : P * (F * 1 * F) * P = P * F := by
      rw [mul_one, hF.2, mul_assoc, ← hPF.eq, ← mul_assoc, hP.2]
    rw [hdot, hX]
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, e1, e2, e3, smul_smul]
    rw [← sub_smul, ← sub_smul, ← add_smul]
    congr 1
    push_cast; ring
  have h9 : P * (F * (∑ a, (nvec χ a : ℂ) • spinA {s} a) * F) * P = (-((k : ℂ) + 1) / (2 * (k + 3))) • (P * F) := by
    rw [hvec, hc, mul_smul_comm, smul_mul_assoc] at h8
    have hne : ((k + 1 : ℕ) : ℂ) / 2 + 1 ≠ 0 := by
      have : ((k + 1 : ℕ) : ℂ) / 2 + 1 = ((((k : ℝ) + 3) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      exact Complex.ofReal_ne_zero.2 (by positivity)
    have h10 := congrArg (fun Y => (((k + 1 : ℕ) : ℂ) / 2 + 1)⁻¹ • Y) h8
    simp only [smul_smul] at h10
    rw [inv_mul_cancel₀ hne, one_smul] at h10
    rw [h10]
    congr 1
    have h3 : (k : ℂ) + 3 ≠ 0 := by
      have : (k : ℂ) + 3 = (((k : ℝ) + 3 : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact Complex.ofReal_ne_zero.2 (by positivity)
    rw [show ((k + 1 : ℕ) : ℂ) / 2 + 1 = ((k : ℂ) + 3) / 2 by push_cast; ring]
    field_simp
    ring
  have h3 : (k : ℂ) + 3 ≠ 0 := by
    have : (k : ℂ) + 3 = (((k : ℝ) + 3 : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact Complex.ofReal_ne_zero.2 (by positivity)
  rw [h7, hus]
  have e3 : P * (F * F) * P = P * F := by
    rw [hF.2, mul_assoc, ← hPF.eq, ← mul_assoc, hP.2]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, h9, e3]
  rw [← add_smul]
  congr 1
  push_cast
  field_simp
  ring

/-! ### The moments of the directions -/

private lemma cont_topProj (A : Finset V) (ν : ℕ) : Continuous fun χ : Fin 2 → ℂ => topProj A χ ν :=
  continuous_matrix fun σ τ => continuous_topProj A ν σ τ

private lemma cont_nvec (a : Fin 3) : Continuous fun χ : Fin 2 → ℂ => nvec χ a := by
  unfold nvec
  refine Complex.continuous_re.comp ?_
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def]
  fun_prop

private lemma cont_nvecC (a : Fin 3) : Continuous fun χ : Fin 2 → ℂ => (nvec χ a : ℂ) :=
  Complex.continuous_ofReal.comp (cont_nvec a)

private lemma mint_const_mul (C : Op V) {M : (Fin 2 → ℂ) → Op V} (hM : Continuous M) :
    mint (fun χ => C * M χ) = C * mint M := by
  ext σ τ
  simp only [mint, Matrix.of_apply, Matrix.mul_apply]
  rw [integral_finset_sum _ fun α _ => (integrable_dir (cont_entry hM α τ)).const_mul (C σ α)]
  exact Finset.sum_congr rfl fun α _ => integral_const_mul _ _

private lemma mint_top (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) (k : ℕ) (hk : k = A.card - 2 * ν) :
    mint (fun χ => topProj A χ ν) = ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) • spinProj A k := by
  ext σ τ
  have h := integral_topProj A ν hν σ τ
  rw [← hk] at h
  have hne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [Matrix.smul_apply, ← h]
  simp only [mint, Matrix.of_apply, smul_eq_mul]
  push_cast
  field_simp

private lemma mint_top_one (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) (k : ℕ) (hk : k = A.card - 2 * ν) (a : Fin 3) :
    mint (fun χ => (nvec χ a : ℂ) • topProj A χ ν) =
      (((((k : ℝ) + 1) * ((k : ℝ) / 2 + 1))⁻¹ : ℝ) : ℂ) • (spinA A a * spinProj A k) := by
  ext σ τ
  have h := integral_topProj_one A ν hν a σ τ
  rw [← hk] at h
  have hne : ((k : ℂ) + 1) * ((k : ℂ) / 2 + 1) ≠ 0 := by
    have : ((k : ℂ) + 1) * ((k : ℂ) / 2 + 1) = ((((k : ℝ) + 1) * ((k : ℝ) / 2 + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact Complex.ofReal_ne_zero.2 (by positivity)
  rw [Matrix.smul_apply, ← h]
  simp only [mint, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private lemma mint_top_two (A : Finset V) (ν : ℕ) (hν : 2 * ν ≤ A.card) (k : ℕ) (hk : k = A.card - 2 * ν) (a b : Fin 3) :
    mint (fun χ => ((nvec χ a : ℂ) * (nvec χ b : ℂ)) • topProj A χ ν) =
      (((((k : ℝ) + 1) * ((k : ℝ) / 2 + 1) * ((k : ℝ) + 3))⁻¹ : ℝ) : ℂ) •
        ((spinA A a * spinA A b + spinA A b * spinA A a + (if a = b then ((k : ℂ) / 2 + 1) else 0) • (1 : Op V)) *
          spinProj A k) := by
  ext σ τ
  have h := integral_topProj_two A ν hν a b σ τ
  rw [← hk] at h
  have hne : ((k : ℂ) + 1) * ((k : ℂ) / 2 + 1) * ((k : ℂ) + 3) ≠ 0 := by
    have : ((k : ℂ) + 1) * ((k : ℂ) / 2 + 1) * ((k : ℂ) + 3) =
      ((((k : ℝ) + 1) * ((k : ℝ) / 2 + 1) * ((k : ℝ) + 3) : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact Complex.ofReal_ne_zero.2 (by positivity)
  rw [Matrix.smul_apply, ← h]
  simp only [mint, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private lemma quad_smul_mul (c d : ℝ) (M N : Op V) (Ψ : Cfg V → ℂ) :
    quad (((c : ℂ) • M) * ((d : ℂ) • N)) Ψ = c * d * quad (M * N) Ψ := by
  rw [smul_mul_assoc, mul_smul_comm, quad_smul, quad_smul, mul_assoc]

private lemma cont_smulM {X : Type*} [TopologicalSpace X] {g : X → ℂ} {M : X → Op V} (hg : Continuous g)
    (hM : Continuous M) : Continuous fun x => g x • M x := hg.smul hM

/-- The first moment of `t`. -/
private lemma int_t (M N : (Fin 2 → ℂ) → Op V) (hM : Continuous M) (hN : Continuous N) (Ψ : Cfg V → ℂ) :
    ∫ p, angle (dirVec p.1) (dirVec p.2) * quad (M (dirVec p.1) * N (dirVec p.2)) Ψ ∂dir2 =
      (quad (mint M * mint N) Ψ -
        ∑ a, quad (mint (fun χ => (nvec χ a : ℂ) • M χ) * mint (fun χ => (nvec χ a : ℂ) • N χ)) Ψ) / 2 := by
  have h : ∀ p : Dir × Dir, angle (dirVec p.1) (dirVec p.2) * quad (M (dirVec p.1) * N (dirVec p.2)) Ψ =
      (quad (M (dirVec p.1) * N (dirVec p.2)) Ψ -
        ∑ a, quad (((nvec (dirVec p.1) a : ℂ) • M (dirVec p.1)) * ((nvec (dirVec p.2) a : ℂ) • N (dirVec p.2))) Ψ) / 2 := by
    intro p
    rw [angle_eq (dirVec_unit _) (dirVec_unit _)]
    simp only [quad_smul_mul, ← Finset.sum_mul]
    ring
  simp only [h]
  have i1 : Integrable (fun p : Dir × Dir => quad (M (dirVec p.1) * N (dirVec p.2)) Ψ) dir2 :=
    integrable_dir2 (g := fun q => quad (M q.1 * N q.2) Ψ)
      (cont_quad ((hM.comp continuous_fst).mul (hN.comp continuous_snd)) Ψ)
  have i2 : ∀ a, Integrable (fun p : Dir × Dir => quad (((nvec (dirVec p.1) a : ℂ) • M (dirVec p.1)) *
      ((nvec (dirVec p.2) a : ℂ) • N (dirVec p.2))) Ψ) dir2 := fun a =>
    integrable_dir2 (g := fun q => quad (((nvec q.1 a : ℂ) • M q.1) * ((nvec q.2 a : ℂ) • N q.2)) Ψ)
      (cont_quad (((cont_smulM (cont_nvecC a) hM).comp continuous_fst).mul
        ((cont_smulM (cont_nvecC a) hN).comp continuous_snd)) Ψ)
  rw [integral_div, integral_sub i1 (integrable_finset_sum _ fun a _ => i2 a), int_quad M N hM hN,
    integral_finset_sum _ fun a _ => i2 a]
  congr 2
  exact Finset.sum_congr rfl fun a _ => int_quad (fun χ => (nvec χ a : ℂ) • M χ) (fun χ => (nvec χ a : ℂ) • N χ)
    (cont_smulM (cont_nvecC a) hM) (cont_smulM (cont_nvecC a) hN) Ψ

/-- The second moment of `t`. -/
private lemma int_t2 (M N : (Fin 2 → ℂ) → Op V) (hM : Continuous M) (hN : Continuous N) (Ψ : Cfg V → ℂ) :
    ∫ p, angle (dirVec p.1) (dirVec p.2) ^ 2 * quad (M (dirVec p.1) * N (dirVec p.2)) Ψ ∂dir2 =
      (quad (mint M * mint N) Ψ -
        2 * ∑ a, quad (mint (fun χ => (nvec χ a : ℂ) • M χ) * mint (fun χ => (nvec χ a : ℂ) • N χ)) Ψ +
        ∑ a, ∑ b, quad (mint (fun χ => ((nvec χ a : ℂ) * (nvec χ b : ℂ)) • M χ) *
          mint (fun χ => ((nvec χ a : ℂ) * (nvec χ b : ℂ)) • N χ)) Ψ) / 4 := by
  have h : ∀ p : Dir × Dir, angle (dirVec p.1) (dirVec p.2) ^ 2 * quad (M (dirVec p.1) * N (dirVec p.2)) Ψ =
      (quad (M (dirVec p.1) * N (dirVec p.2)) Ψ -
        2 * ∑ a, quad (((nvec (dirVec p.1) a : ℂ) • M (dirVec p.1)) * ((nvec (dirVec p.2) a : ℂ) • N (dirVec p.2))) Ψ +
        ∑ a, ∑ b, quad ((((nvec (dirVec p.1) a : ℂ) * (nvec (dirVec p.1) b : ℂ)) • M (dirVec p.1)) *
          (((nvec (dirVec p.2) a : ℂ) * (nvec (dirVec p.2) b : ℂ)) • N (dirVec p.2))) Ψ) / 4 := by
    intro p
    rw [angle_eq (dirVec_unit _) (dirVec_unit _)]
    simp only [← Complex.ofReal_mul, quad_smul_mul, Fin.sum_univ_three]
    ring
  simp only [h]
  have i1 : Integrable (fun p : Dir × Dir => quad (M (dirVec p.1) * N (dirVec p.2)) Ψ) dir2 :=
    integrable_dir2 (g := fun q => quad (M q.1 * N q.2) Ψ)
      (cont_quad ((hM.comp continuous_fst).mul (hN.comp continuous_snd)) Ψ)
  have i2 : ∀ a, Integrable (fun p : Dir × Dir => quad (((nvec (dirVec p.1) a : ℂ) • M (dirVec p.1)) *
      ((nvec (dirVec p.2) a : ℂ) • N (dirVec p.2))) Ψ) dir2 := fun a =>
    integrable_dir2 (g := fun q => quad (((nvec q.1 a : ℂ) • M q.1) * ((nvec q.2 a : ℂ) • N q.2)) Ψ)
      (cont_quad (((cont_smulM (cont_nvecC a) hM).comp continuous_fst).mul
        ((cont_smulM (cont_nvecC a) hN).comp continuous_snd)) Ψ)
  have i3 : ∀ a b, Integrable (fun p : Dir × Dir => quad ((((nvec (dirVec p.1) a : ℂ) * (nvec (dirVec p.1) b : ℂ)) •
      M (dirVec p.1)) * (((nvec (dirVec p.2) a : ℂ) * (nvec (dirVec p.2) b : ℂ)) • N (dirVec p.2))) Ψ) dir2 := fun a b =>
    integrable_dir2 (g := fun q => quad ((((nvec q.1 a : ℂ) * (nvec q.1 b : ℂ)) • M q.1) *
        (((nvec q.2 a : ℂ) * (nvec q.2 b : ℂ)) • N q.2)) Ψ)
      (cont_quad (((cont_smulM ((cont_nvecC a).mul (cont_nvecC b)) hM).comp continuous_fst).mul
        ((cont_smulM ((cont_nvecC a).mul (cont_nvecC b)) hN).comp continuous_snd)) Ψ)
  have i2' := integrable_finset_sum Finset.univ fun a _ => i2 a
  have i3' := integrable_finset_sum Finset.univ fun a _ => integrable_finset_sum Finset.univ fun b _ => i3 a b
  have i12 : Integrable (fun p : Dir × Dir => quad (M (dirVec p.1) * N (dirVec p.2)) Ψ -
      2 * ∑ a, quad (((nvec (dirVec p.1) a : ℂ) • M (dirVec p.1)) * ((nvec (dirVec p.2) a : ℂ) • N (dirVec p.2))) Ψ)
      dir2 := i1.sub (i2'.const_mul 2)
  rw [integral_div, integral_add i12 i3', integral_sub i1 (i2'.const_mul 2), int_quad M N hM hN,
    integral_const_mul, integral_finset_sum _ fun a _ => i2 a,
    integral_finset_sum _ fun a _ => integrable_finset_sum Finset.univ fun b _ => i3 a b]
  congr 2
  · congr 2
    exact Finset.sum_congr rfl fun a _ => int_quad (fun χ => (nvec χ a : ℂ) • M χ) (fun χ => (nvec χ a : ℂ) • N χ)
      (cont_smulM (cont_nvecC a) hM) (cont_smulM (cont_nvecC a) hN) Ψ
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finset_sum _ fun b _ => i3 a b]
    exact Finset.sum_congr rfl fun b _ => int_quad (fun χ => ((nvec χ a : ℂ) * (nvec χ b : ℂ)) • M χ)
      (fun χ => ((nvec χ a : ℂ) * (nvec χ b : ℂ)) • N χ)
      (cont_smulM ((cont_nvecC a).mul (cont_nvecC b)) hM) (cont_smulM ((cont_nvecC a).mul (cont_nvecC b)) hN) Ψ

/-! ### Two spins of fixed size -/

private lemma quad_fix {M : Op V} {Φ : Cfg V → ℂ} (h : M *ᵥ Φ = Φ) (N : Op V) : quad (N * M) Φ = quad N Φ := by
  unfold quad; rw [← Matrix.mulVec_mulVec, h]

private lemma quad_right_eig {M : Op V} {Φ : Cfg V → ℂ} {c : ℝ} (h : M *ᵥ Φ = (c : ℂ) • Φ) (N : Op V) :
    quad (N * M) Φ = c * quad N Φ := by
  unfold quad; rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, dotProduct_smul]; simp

private lemma quad_star (M : Op V) (Φ : Cfg V → ℂ) : quad (star M) Φ = quad M Φ := by
  rw [quad_expand, quad_expand, ← Complex.conj_re, map_sum, Finset.sum_congr rfl fun σ _ => map_sum _ _ _,
    Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  simp only [map_mul, Complex.conj_conj, Matrix.star_apply, RCLike.star_def]
  ring

private lemma quad_left_eig {M : Op V} (hM : star M = M) {Φ : Cfg V → ℂ} {c : ℝ} (h : M *ᵥ Φ = (c : ℂ) • Φ) (N : Op V) :
    quad (M * N) Φ = c * quad N Φ := by
  rw [← quad_star, star_mul, hM, quad_right_eig h, quad_star]

private lemma quad_eig {M : Op V} {Φ : Cfg V → ℂ} {c : ℝ} (h : M *ᵥ Φ = (c : ℂ) • Φ) : quad M Φ = c * sqn Φ := by
  rw [← quad_one, ← quad_right_eig h, one_mul]

private lemma totSq_eig {A : Finset V} {k : ℕ} {Φ : Cfg V → ℂ} (h : spinProj A k *ᵥ Φ = Φ) :
    totSq A *ᵥ Φ = (((k : ℝ) / 2 * ((k : ℝ) / 2 + 1) : ℝ) : ℂ) • Φ := by
  conv_lhs => rw [← h]
  rw [Matrix.mulVec_mulVec, ((spinProj_facts A).1 k).2.2, Matrix.smul_mulVec, h]

/-- `∑ S_{A,a} S_{A',a}`. -/
private def dotOp (A A' : Finset V) : Op V := ∑ a, spinA A a * spinA A' a

private lemma totSq_union {A A' : Finset V} (h : Disjoint A A') :
    totSq (A ∪ A') = totSq A + totSq A' + (2 : ℂ) • dotOp A A' := by
  have h1 : ∀ a, spinA (A ∪ A') a = spinA A a + spinA A' a := fun a => by
    unfold spinA; rw [Finset.sum_union h]
  unfold totSq dotOp
  rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h1, add_mul, mul_add, mul_add, (spinA_commute_of_disjoint h a a).eq]
  module

private lemma pairSum_eq (T : Finset V) (Φ : Cfg V → ℂ) :
    pairSum T Φ = (T.card : ℝ) * (T.card + 2) / 4 * sqn Φ - quad (totSq T) Φ := by
  have h : pairSum T Φ = quad (∑ p ∈ T, ∑ q ∈ T.erase p, pairOp p q) Φ := by
    unfold pairSum
    rw [quad_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [quad_sum]
    exact Finset.sum_congr rfl fun q hq => ((pairOp_proj (Ne.symm (Finset.ne_of_mem_erase hq))).2.2 Φ).symm
  rw [h, sum_pairOp, quad_sub, ← quad_one, ← quad_smul]
  congr 3
  push_cast; ring

private lemma quad_dotOp {A A' : Finset V} (h : Disjoint A A') {k k' : ℕ} {Φ : Cfg V → ℂ}
    (hP : spinProj A k *ᵥ Φ = Φ) (hP' : spinProj A' k' *ᵥ Φ = Φ) :
    quad (dotOp A A') Φ = ((((A.card : ℝ) + A'.card) * (A.card + A'.card + 2) / 4 - (k : ℝ) / 2 * ((k : ℝ) / 2 + 1) -
      (k' : ℝ) / 2 * ((k' : ℝ) / 2 + 1)) * sqn Φ - pairSum (A ∪ A') Φ) / 2 := by
  have h1 := pairSum_eq (A ∪ A') Φ
  rw [totSq_union h, quad_add, quad_add, quad_eig (totSq_eig hP), quad_eig (totSq_eig hP'),
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, quad_smul, Finset.card_union_of_disjoint h] at h1
  push_cast at h1
  linarith

/-- The first moment of `t` in a vector with spins `k/2` and `k'/2`. -/
private lemma moment_one {A A' : Finset V} (h : Disjoint A A') {ν ν' k k' : ℕ} (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card)
    (hk : k = A.card - 2 * ν) (hk' : k' = A'.card - 2 * ν') {Φ : Cfg V → ℂ}
    (hP : spinProj A k *ᵥ Φ = Φ) (hP' : spinProj A' k' *ᵥ Φ = Φ) :
    ∫ p, angle (dirVec p.1) (dirVec p.2) * quad (topProj A (dirVec p.1) ν * topProj A' (dirVec p.2) ν') Φ ∂dir2 =
      (((k : ℝ) + 1)⁻¹ * ((k' : ℝ) + 1)⁻¹ * sqn Φ -
        (((k : ℝ) + 1) * ((k : ℝ) / 2 + 1))⁻¹ * (((k' : ℝ) + 1) * ((k' : ℝ) / 2 + 1))⁻¹ * quad (dotOp A A') Φ) / 2 := by
  rw [int_t (fun χ => topProj A χ ν) (fun χ => topProj A' χ ν') (cont_topProj A ν) (cont_topProj A' ν') Φ]
  simp only [mint_top A ν hν k hk, mint_top A' ν' hν' k' hk', mint_top_one A ν hν k hk, mint_top_one A' ν' hν' k' hk',
    quad_smul_mul, ← Finset.mul_sum]
  congr 3
  · rw [quad_fix hP', ← one_mul (spinProj A k), quad_fix hP, quad_one]
  · rw [dotOp, quad_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc : spinProj A k * spinA A' a = spinA A' a * spinProj A k :=
      (com_spinProj (com_totSq fun b => (spinA_commute_of_disjoint h b a).symm) k).eq.symm
    rw [← mul_assoc, quad_fix hP', mul_assoc, hc, ← mul_assoc, quad_fix hP]

/-- The first moment of `t` if the second spin is aligned with a spin at `s`. -/
private lemma moment_one_up {A A' : Finset V} (h : Disjoint A A') {s : V} (hs : s ∉ A) (hs' : s ∉ A') {ν ν' k k' : ℕ}
    (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card)
    (hk : k = A.card - 2 * ν) (hk' : k' = A'.card - 2 * ν') {Φ : Cfg V → ℂ}
    (hP : spinProj A k *ᵥ Φ = Φ) (hP' : spinProj A' k' *ᵥ Φ = Φ) (hQ : spinProj (insert s A') (k' + 1) *ᵥ Φ = Φ) :
    ∫ p, angle (dirVec p.1) (dirVec p.2) *
        quad (topProj A (dirVec p.1) ν * (spinProj A' k' * topProj (insert s A') (dirVec p.2) ν')) Φ ∂dir2 =
      (((k : ℝ) + 1)⁻¹ * ((k' : ℝ) + 2)⁻¹ * sqn Φ -
        (((k : ℝ) + 1) * ((k : ℝ) / 2 + 1))⁻¹ * (((k' : ℝ) + 2) * (((k' : ℝ) + 1) / 2 + 1))⁻¹ *
          quad (dotOp A (insert s A')) Φ) / 2 := by
  have hd : Disjoint A (insert s A') := Finset.disjoint_insert_right.2 ⟨hs, h⟩
  have hc : (insert s A').card = A'.card + 1 := Finset.card_insert_of_notMem hs'
  have hν2 : 2 * ν' ≤ (insert s A').card := by omega
  have hk2 : k' + 1 = (insert s A').card - 2 * ν' := by omega
  have hcont : Continuous fun χ : Fin 2 → ℂ => spinProj A' k' * topProj (insert s A') χ ν' :=
    continuous_const.mul (cont_topProj _ ν')
  have m1 : mint (fun χ => spinProj A' k' * topProj (insert s A') χ ν') =
      ((((k' : ℝ) + 2)⁻¹ : ℝ) : ℂ) • (spinProj A' k' * spinProj (insert s A') (k' + 1)) := by
    rw [mint_const_mul _ (cont_topProj _ ν'), mint_top _ ν' hν2 _ hk2, mul_smul_comm]
    congr 3
    push_cast; ring
  have m2 : ∀ a, mint (fun χ => (nvec χ a : ℂ) • (spinProj A' k' * topProj (insert s A') χ ν')) =
      ((((((k' : ℝ) + 2) * (((k' : ℝ) + 1) / 2 + 1))⁻¹) : ℝ) : ℂ) •
        (spinA (insert s A') a * (spinProj A' k' * spinProj (insert s A') (k' + 1))) := by
    intro a
    have h1 : (fun χ : Fin 2 → ℂ => (nvec χ a : ℂ) • (spinProj A' k' * topProj (insert s A') χ ν')) =
        fun χ => spinProj A' k' * ((nvec χ a : ℂ) • topProj (insert s A') χ ν') := by
      funext χ; rw [mul_smul_comm]
    have hcc : spinProj A' k' * spinA (insert s A') a = spinA (insert s A') a * spinProj A' k' :=
      (spinProj_commute A' k' _ (totSq_commute_of_subset (Finset.subset_insert s A') a)).eq
    rw [h1, mint_const_mul _ (cont_smulM (cont_nvecC a) (cont_topProj _ ν')), mint_top_one _ ν' hν2 _ hk2, mul_smul_comm,
      ← mul_assoc, hcc, mul_assoc]
    congr 3
    push_cast; ring
  rw [int_t (fun χ => topProj A χ ν) (fun χ => spinProj A' k' * topProj (insert s A') χ ν') (cont_topProj A ν) hcont Φ]
  simp only [mint_top A ν hν k hk, mint_top_one A ν hν k hk, m1, m2, quad_smul_mul, ← Finset.mul_sum]
  congr 3
  · rw [← mul_assoc, quad_fix hQ, quad_fix hP', ← one_mul (spinProj A k), quad_fix hP, quad_one]
  · rw [dotOp, quad_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc : spinProj A k * spinA (insert s A') a = spinA (insert s A') a * spinProj A k :=
      (com_spinProj (com_totSq fun b => (spinA_commute_of_disjoint hd b a).symm) k).eq.symm
    rw [← mul_assoc, ← mul_assoc, quad_fix hQ, quad_fix hP', mul_assoc, hc, ← mul_assoc, quad_fix hP]

private lemma sigma_anti (a b : Fin 3) : ((1 / 2 : ℂ) • sigma a) * ((1 / 2 : ℂ) • sigma b) +
    ((1 / 2 : ℂ) • sigma b) * ((1 / 2 : ℂ) • sigma a) = (if a = b then (1 / 2 : ℂ) else 0) • 1 := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [sigma, Matrix.mul_apply, Fin.sum_univ_two] <;> try ring_nf
  all_goals (try rw [Complex.I_sq]) <;> norm_num

/-- The projection theorem for a set and one more spin that is aligned with it. -/
private lemma dot_up {A A' : Finset V} (h : Disjoint A A') {s : V} (hs : s ∉ A) (hs' : s ∉ A') {k' : ℕ} {Φ : Cfg V → ℂ}
    (hP' : spinProj A' k' *ᵥ Φ = Φ) (hQ : spinProj (insert s A') (k' + 1) *ᵥ Φ = Φ) :
    ((k' : ℝ) + 1) * quad (dotOp A A') Φ = k' * quad (dotOp A (insert s A')) Φ := by
  have hX : spinDot s A' *ᵥ Φ = (((k' : ℝ) / 4 : ℝ) : ℂ) • Φ := by
    have h1 := congrArg (fun M => M *ᵥ Φ) (totSq_insert A' s hs')
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, totSq_eig hP', totSq_eig hQ] at h1
    have h2 : spinDot s A' *ᵥ Φ = (1 / 2 : ℂ) • ((((((k' + 1 : ℕ) : ℝ) / 2 * (((k' + 1 : ℕ) : ℝ) / 2 + 1) : ℝ) : ℂ) • Φ) -
        ((((k' : ℝ) / 2 * ((k' : ℝ) / 2 + 1) : ℝ) : ℂ) • Φ) - (3 / 4 : ℂ) • Φ) := by
      rw [h1]; module
    rw [h2, ← sub_smul, ← sub_smul, smul_smul]
    congr 1
    push_cast; ring
  have hXs : star (spinDot s A') = spinDot s A' := by
    rw [spinDot, star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_mul, (spinA_isSelfAdjoint _ a).star_eq, (spinA_isSelfAdjoint _ a).star_eq]
    exact (spinA_commute_of_disjoint (Finset.disjoint_singleton_right.2 hs') a a).eq
  have hanti : ∀ a, spinA {s} a * spinDot s A' + spinDot s A' * spinA {s} a = (1 / 2 : ℂ) • spinA A' a := by
    intro a
    have hc : ∀ b, spinA A' b * spinA {s} a = spinA {s} a * spinA A' b := fun b =>
      (spinA_commute_of_disjoint (Finset.disjoint_singleton_right.2 hs') b a).eq
    have h1 : ∀ b, spinA {s} a * spinA {s} b + spinA {s} b * spinA {s} a = (if a = b then (1 / 2 : ℂ) else 0) • (1 : Op V) := by
      intro b
      rw [spinA_single, spinA_single, siteOp_mul, siteOp_mul, ← siteOp_add', sigma_anti, siteOp_smul', siteOp_one']
    have h2 : spinA {s} a * spinDot s A' + spinDot s A' * spinA {s} a =
        ∑ b, (spinA {s} a * spinA {s} b + spinA {s} b * spinA {s} a) * spinA A' b := by
      rw [spinDot, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [add_mul, mul_assoc _ (spinA A' b), hc, mul_assoc, mul_assoc]
    rw [h2]
    simp only [h1, ite_smul, zero_smul, ite_mul, zero_mul, smul_mul_assoc, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hcX : ∀ a, spinA A a * spinDot s A' = spinDot s A' * spinA A a := by
    intro a
    refine (Commute.sum_right _ _ _ fun b _ => ?_ : Commute (spinA A a) (spinDot s A')).eq
    exact (spinA_commute_of_disjoint (Finset.disjoint_singleton_right.2 hs) a b).mul_right (spinA_commute_of_disjoint h a b)
  have hq : ∀ a, quad (spinA A a * spinA A' a) Φ = k' * quad (spinA A a * spinA {s} a) Φ := by
    intro a
    have h1 : quad (spinA A a * ((1 / 2 : ℂ) • spinA A' a)) Φ = (k' : ℝ) / 2 * quad (spinA A a * spinA {s} a) Φ := by
      rw [← hanti, mul_add, quad_add, ← mul_assoc, ← mul_assoc, quad_right_eig hX, hcX, mul_assoc, quad_left_eig hXs hX]
      ring
    rw [mul_smul_comm, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, quad_smul] at h1
    linarith
  have h3 : quad (dotOp A A') Φ = k' * ∑ a, quad (spinA A a * spinA {s} a) Φ := by
    rw [dotOp, quad_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => hq a
  have h4 : quad (dotOp A (insert s A')) Φ = (∑ a, quad (spinA A a * spinA {s} a) Φ) + quad (dotOp A A') Φ := by
    rw [dotOp, dotOp, quad_sum, quad_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [spinA_insert A' s hs', mul_add, quad_add]
  rw [h4, h3]; ring

private lemma dot_sq {A A' : Finset V} (h : Disjoint A A') :
    ∑ a, ∑ b, (spinA A a * spinA A b + spinA A b * spinA A a) * (spinA A' a * spinA A' b + spinA A' b * spinA A' a) =
      (4 : ℂ) • (dotOp A A' * dotOp A A') + (2 : ℂ) • dotOp A A' := by
  have hc : ∀ a b, spinA A' a * spinA A b = spinA A b * spinA A' a := fun a b => (spinA_commute_of_disjoint h b a).eq.symm
  have e1 : ∑ a, ∑ b, (spinA A a * spinA A b) * (spinA A' a * spinA A' b) = dotOp A A' * dotOp A A' := by
    rw [dotOp, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc, ← mul_assoc (spinA A b), ← hc, mul_assoc, mul_assoc]
  have e2 : ∑ a, ∑ b, (spinA A b * spinA A a) * (spinA A' b * spinA A' a) = dotOp A A' * dotOp A A' := by
    rw [Finset.sum_comm, e1]
  have e3 : ∑ a, ∑ b, (spinA A a * spinA A b) * (spinA A' b * spinA A' a) = dotOp A A' * dotOp A A' + dotOp A A' := by
    rw [← sub_eq_iff_eq_add', ← e1, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, ← mul_sub, Fin.sum_univ_three, dotOp]
    have c0 := spinA_comm A 0
    have c1 := spinA_comm A 1
    have c2 := spinA_comm A 2
    have d0 := spinA_comm A' 0
    have d1 := spinA_comm A' 1
    have d2 := spinA_comm A' 2
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at *
    have t : ∀ X Y : Op V, (Complex.I • X) * (Complex.I • Y) = -(X * Y) := fun X Y => by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
    have f0 := t (spinA A 2) (spinA A' 2)
    have f1 := t (spinA A 0) (spinA A' 0)
    have f2 := t (spinA A 1) (spinA A' 1)
    rw [← c0, ← d0] at f0
    rw [← c1, ← d1] at f1
    rw [← c2, ← d2] at f2
    have g0 := congrArg Neg.neg f0
    have g1 := congrArg Neg.neg f1
    have g2 := congrArg Neg.neg f2
    rw [neg_neg] at g0 g1 g2
    rw [← g0, ← g1, ← g2]
    noncomm_ring
  have e4 : ∑ a, ∑ b, (spinA A b * spinA A a) * (spinA A' a * spinA A' b) = dotOp A A' * dotOp A A' + dotOp A A' := by
    rw [Finset.sum_comm, e3]
  have e5 : ∀ a b, (spinA A a * spinA A b + spinA A b * spinA A a) * (spinA A' a * spinA A' b + spinA A' b * spinA A' a) =
      (spinA A a * spinA A b) * (spinA A' a * spinA A' b) + (spinA A b * spinA A a) * (spinA A' b * spinA A' a) +
      (spinA A a * spinA A b) * (spinA A' b * spinA A' a) + (spinA A b * spinA A a) * (spinA A' a * spinA A' b) := by
    intro a b; noncomm_ring
  simp only [e5, Finset.sum_add_distrib, e1, e2, e3, e4]
  module

/-- The second moment of `t` in a vector with spins `k/2`, `k'/2` and the scalar product `x`. -/
private lemma moment_two {A A' : Finset V} (h : Disjoint A A') {ν ν' k k' : ℕ} (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card)
    (hk : k = A.card - 2 * ν) (hk' : k' = A'.card - 2 * ν') {Φ : Cfg V → ℂ}
    (hP : spinProj A k *ᵥ Φ = Φ) (hP' : spinProj A' k' *ᵥ Φ = Φ) {x : ℝ} (hx : dotOp A A' *ᵥ Φ = (x : ℂ) • Φ) :
    ∫ p, angle (dirVec p.1) (dirVec p.2) ^ 2 * quad (topProj A (dirVec p.1) ν * topProj A' (dirVec p.2) ν') Φ ∂dir2 =
      (((k : ℝ) + 1)⁻¹ * ((k' : ℝ) + 1)⁻¹ -
        2 * ((((k : ℝ) + 1) * ((k : ℝ) / 2 + 1))⁻¹ * (((k' : ℝ) + 1) * ((k' : ℝ) / 2 + 1))⁻¹ * x) +
        (((k : ℝ) + 1) * ((k : ℝ) / 2 + 1) * ((k : ℝ) + 3))⁻¹ * (((k' : ℝ) + 1) * ((k' : ℝ) / 2 + 1) * ((k' : ℝ) + 3))⁻¹ *
          (4 * x ^ 2 + 2 * x + 2 * ((k : ℝ) / 2 + 1) * ((k' : ℝ) / 2 * ((k' : ℝ) / 2 + 1)) +
            2 * ((k' : ℝ) / 2 + 1) * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)) +
            3 * ((k : ℝ) / 2 + 1) * ((k' : ℝ) / 2 + 1))) / 4 * sqn Φ := by
  rw [int_t2 (fun χ => topProj A χ ν) (fun χ => topProj A' χ ν') (cont_topProj A ν) (cont_topProj A' ν') Φ]
  simp only [mint_top A ν hν k hk, mint_top A' ν' hν' k' hk', mint_top_one A ν hν k hk, mint_top_one A' ν' hν' k' hk',
    mint_top_two A ν hν k hk, mint_top_two A' ν' hν' k' hk', quad_smul_mul, ← Finset.mul_sum]
  have r0 : quad (spinProj A k * spinProj A' k') Φ = sqn Φ := by
    rw [quad_fix hP', ← one_mul (spinProj A k), quad_fix hP, quad_one]
  have hcP : ∀ a, spinProj A k * spinA A' a = spinA A' a * spinProj A k := fun a =>
    (com_spinProj (com_totSq fun b => (spinA_commute_of_disjoint h b a).symm) k).eq.symm
  have r1 : ∑ a, quad (spinA A a * spinProj A k * (spinA A' a * spinProj A' k')) Φ = x * sqn Φ := by
    rw [← quad_eig hx, dotOp, quad_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, quad_fix hP', mul_assoc, hcP, ← mul_assoc, quad_fix hP]
  have r2 : ∑ a, ∑ b, quad ((spinA A a * spinA A b + spinA A b * spinA A a +
      (if a = b then ((k : ℂ) / 2 + 1) else 0) • (1 : Op V)) * spinProj A k *
      ((spinA A' a * spinA A' b + spinA A' b * spinA A' a + (if a = b then ((k' : ℂ) / 2 + 1) else 0) • (1 : Op V)) *
        spinProj A' k')) Φ =
      (4 * x ^ 2 + 2 * x + 2 * ((k : ℝ) / 2 + 1) * ((k' : ℝ) / 2 * ((k' : ℝ) / 2 + 1)) +
            2 * ((k' : ℝ) / 2 + 1) * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)) +
            3 * ((k : ℝ) / 2 + 1) * ((k' : ℝ) / 2 + 1)) * sqn Φ := by
    have s1 : ∀ a b, quad ((spinA A a * spinA A b + spinA A b * spinA A a +
        (if a = b then ((k : ℂ) / 2 + 1) else 0) • (1 : Op V)) * spinProj A k *
        ((spinA A' a * spinA A' b + spinA A' b * spinA A' a + (if a = b then ((k' : ℂ) / 2 + 1) else 0) • (1 : Op V)) *
          spinProj A' k')) Φ =
        quad ((spinA A a * spinA A b + spinA A b * spinA A a + (if a = b then ((k : ℂ) / 2 + 1) else 0) • (1 : Op V)) *
          (spinA A' a * spinA A' b + spinA A' b * spinA A' a + (if a = b then ((k' : ℂ) / 2 + 1) else 0) • (1 : Op V))) Φ := by
      intro a b
      have hcc : spinProj A k * (spinA A' a * spinA A' b + spinA A' b * spinA A' a +
          (if a = b then ((k' : ℂ) / 2 + 1) else 0) • (1 : Op V)) = (spinA A' a * spinA A' b + spinA A' b * spinA A' a +
          (if a = b then ((k' : ℂ) / 2 + 1) else 0) • (1 : Op V)) * spinProj A k := by
        have ha : Commute (spinProj A k) (spinA A' a) := hcP a
        have hb : Commute (spinProj A k) (spinA A' b) := hcP b
        exact (((ha.mul_right hb).add_right (hb.mul_right ha)).add_right ((Commute.one_right _).smul_right _)).eq
      rw [← mul_assoc, quad_fix hP', mul_assoc, hcc, ← mul_assoc, quad_fix hP]
    simp only [s1, ← quad_sum]
    have s2 : ∑ a, ∑ b, (spinA A a * spinA A b + spinA A b * spinA A a + (if a = b then ((k : ℂ) / 2 + 1) else 0) • (1 : Op V)) *
          (spinA A' a * spinA A' b + spinA A' b * spinA A' a + (if a = b then ((k' : ℂ) / 2 + 1) else 0) • (1 : Op V)) =
        ((4 : ℂ) • (dotOp A A' * dotOp A A') + (2 : ℂ) • dotOp A A') + (2 * ((k : ℂ) / 2 + 1)) • totSq A' +
          (2 * ((k' : ℂ) / 2 + 1)) • totSq A + (3 * ((k : ℂ) / 2 + 1) * ((k' : ℂ) / 2 + 1)) • (1 : Op V) := by
      rw [← dot_sq h]
      simp only [Fin.sum_univ_three, totSq]
      simp [add_mul, mul_add]
      module
    rw [s2]
    have c1 : (2 * ((k : ℂ) / 2 + 1)) = ((2 * ((k : ℝ) / 2 + 1) : ℝ) : ℂ) := by push_cast; ring
    have c2 : (2 * ((k' : ℂ) / 2 + 1)) = ((2 * ((k' : ℝ) / 2 + 1) : ℝ) : ℂ) := by push_cast; ring
    have c3 : (3 * ((k : ℂ) / 2 + 1) * ((k' : ℂ) / 2 + 1)) = ((3 * ((k : ℝ) / 2 + 1) * ((k' : ℝ) / 2 + 1) : ℝ) : ℂ) := by
      push_cast; ring
    rw [c1, c2, c3, show (4 : ℂ) = ((4 : ℝ) : ℂ) by push_cast; rfl, show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl]
    simp only [quad_add, quad_smul, quad_right_eig hx, quad_eig hx, quad_eig (totSq_eig hP), quad_eig (totSq_eig hP'), quad_one]
    ring
  rw [r0, r1, r2]
  ring

/-! ### The bounds for the moments -/

private lemma inv_sum_le {a b M : ℝ} (hM : 0 < M) (ha : M / 2 ≤ a) (hb : M / 2 ≤ b) : (a + b) / (a * b) ≤ 4 / M := by
  have h1 : 0 < a := by linarith
  have h2 : 0 < b := by linarith
  rw [div_le_div_iff₀ (by positivity) hM]
  nlinarith

/-- The part of `t²` for completely parallel spins. -/
private lemma bound_two {A A' : Finset V} (h : Disjoint A A') {ν ν' k k' : ℕ} (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card)
    (hk : k = A.card - 2 * ν) (hk' : k' = A'.card - 2 * ν') {M : ℝ} (hM : 0 < M) (hkM : M / 2 ≤ k) (hkM' : M / 2 ≤ k')
    {Φ : Cfg V → ℂ} (hP : spinProj A k *ᵥ Φ = Φ) (hP' : spinProj A' k' *ᵥ Φ = Φ)
    (hx : dotOp A A' *ᵥ Φ = (((k : ℝ) * k' / 4 : ℝ) : ℂ) • Φ) :
    ((k : ℝ) + 1) * ((k' : ℝ) + 1) *
      ∫ p, angle (dirVec p.1) (dirVec p.2) ^ 2 * quad (topProj A (dirVec p.1) ν * topProj A' (dirVec p.2) ν') Φ ∂dir2 ≤
      32 / M ^ 2 * sqn Φ := by
  rw [moment_two h hν hν' hk hk' hP hP' hx, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sqn_nonneg _)
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
  generalize (k : ℝ) = x at *
  generalize (k' : ℝ) = y at *
  have e : (x + 1) * (y + 1) * (((x + 1)⁻¹ * (y + 1)⁻¹ -
        2 * (((x + 1) * (x / 2 + 1))⁻¹ * ((y + 1) * (y / 2 + 1))⁻¹ * (x * y / 4)) +
        ((x + 1) * (x / 2 + 1) * (x + 3))⁻¹ * ((y + 1) * (y / 2 + 1) * (y + 3))⁻¹ *
          (4 * (x * y / 4) ^ 2 + 2 * (x * y / 4) + 2 * (x / 2 + 1) * (y / 2 * (y / 2 + 1)) +
            2 * (y / 2 + 1) * (x / 2 * (x / 2 + 1)) + 3 * (x / 2 + 1) * (y / 2 + 1))) / 4) =
      2 * (((x + y + 2) / ((x + 2) * (y + 2))) * ((x + y + 3) / ((x + 3) * (y + 3)))) := by
    field_simp
    ring
  rw [e]
  have b1 : (x + y + 2) / ((x + 2) * (y + 2)) ≤ 4 / M := by
    refine le_trans ?_ (inv_sum_le hM (show M / 2 ≤ x + 2 by linarith) (show M / 2 ≤ y + 2 by linarith))
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have b2 : (x + y + 3) / ((x + 3) * (y + 3)) ≤ 4 / M := by
    refine le_trans ?_ (inv_sum_le hM (show M / 2 ≤ x + 3 by linarith) (show M / 2 ≤ y + 3 by linarith))
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc _ ≤ 2 * (4 / M * (4 / M)) := by gcongr
    _ = _ := by ring

private lemma pairSum_nonneg (T : Finset V) (Ψ : Cfg V → ℂ) : 0 ≤ pairSum T Ψ :=
  Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun τ _ => by positivity

/-- The first moment of `t`. -/
private lemma bound_one {A A' : Finset V} (h : Disjoint A A') {ν ν' k k' : ℕ} (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card)
    (hk : k = A.card - 2 * ν) (hk' : k' = A'.card - 2 * ν') {M : ℝ} (hM : 0 < M) (hkM : M / 2 ≤ k) (hkM' : M / 2 ≤ k')
    {Φ : Cfg V → ℂ} (hP : spinProj A k *ᵥ Φ = Φ) (hP' : spinProj A' k' *ᵥ Φ = Φ) :
    ((k : ℝ) + 1) * ((k' : ℝ) + 1) *
      ∫ p, angle (dirVec p.1) (dirVec p.2) * quad (topProj A (dirVec p.1) ν * topProj A' (dirVec p.2) ν') Φ ∂dir2 ≤
      4 / M * sqn Φ + 4 / M ^ 2 * pairSum (A ∪ A') Φ := by
  rw [moment_one h hν hν' hk hk' hP hP', quad_dotOp h hP hP']
  have hn : (k : ℝ) ≤ A.card := by exact_mod_cast (by omega : k ≤ A.card)
  have hn' : (k' : ℝ) ≤ A'.card := by exact_mod_cast (by omega : k' ≤ A'.card)
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
  have hS := sqn_nonneg Φ
  have hL := pairSum_nonneg (A ∪ A') Φ
  generalize (k : ℝ) = x at *
  generalize (k' : ℝ) = y at *
  generalize (A.card : ℝ) = n at *
  generalize (A'.card : ℝ) = n' at *
  generalize sqn Φ = S at *
  generalize pairSum (A ∪ A') Φ = L at *
  have hN : (x + y) * (x + y + 2) ≤ (n + n') * (n + n' + 2) := by nlinarith
  have e : (x + 1) * (y + 1) * (((x + 1)⁻¹ * (y + 1)⁻¹ * S - ((x + 1) * (x / 2 + 1))⁻¹ * ((y + 1) * (y / 2 + 1))⁻¹ *
      ((((n + n') * (n + n' + 2) / 4 - x / 2 * (x / 2 + 1) - y / 2 * (y / 2 + 1)) * S - L) / 2)) / 2) =
      (x + y + 2) / ((x + 2) * (y + 2)) * S + (1 / ((x + 2) * (y + 2))) * L -
        (1 / ((x + 2) * (y + 2))) * ((((n + n') * (n + n' + 2) - (x + y) * (x + y + 2)) / 4) * S) := by
    field_simp
    ring
  rw [e]
  have b1 : (x + y + 2) / ((x + 2) * (y + 2)) ≤ 4 / M := by
    refine le_trans ?_ (inv_sum_le hM (show M / 2 ≤ x + 2 by linarith) (show M / 2 ≤ y + 2 by linarith))
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have b2 : 1 / ((x + 2) * (y + 2)) ≤ 4 / M ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul (show M / 2 ≤ x + 2 by linarith) (show M / 2 ≤ y + 2 by linarith) (by positivity) (by positivity)]
  have b3 : 0 ≤ (1 / ((x + 2) * (y + 2))) * ((((n + n') * (n + n' + 2) - (x + y) * (x + y + 2)) / 4) * S) := by
    have : 0 ≤ (n + n') * (n + n' + 2) - (x + y) * (x + y + 2) := by linarith
    positivity
  have b4 := mul_le_mul_of_nonneg_right b1 hS
  have b5 := mul_le_mul_of_nonneg_right b2 hL
  linarith

private lemma flip_real {x y M S L Y : ℝ} (hM : 0 < M) (hkM : M / 2 ≤ x) (hkM' : M / 2 ≤ y) (h0 : 0 ≤ x) (h0' : 1 ≤ y)
    (hS : 0 ≤ S) (hL : 0 ≤ L) (hY' : (x * (y + 1) / 2 * S - L) / 2 ≤ Y) :
    1 / (2 * (y + 2)) * S - 2 * (y - 1) / ((x + 2) * (y + 2) * (y + 1) * (y + 3)) * Y ≤
      12 / M ^ 2 * S + 8 / M ^ 3 * L := by
  have b0 : 0 ≤ 2 * (y - 1) / ((x + 2) * (y + 2) * (y + 1) * (y + 3)) := by
    have : 0 ≤ y - 1 := by linarith
    positivity
  have b1 := mul_le_mul_of_nonneg_left hY' b0
  have e2 : 1 / (2 * (y + 2)) * S - 2 * (y - 1) / ((x + 2) * (y + 2) * (y + 1) * (y + 3)) * ((x * (y + 1) / 2 * S - L) / 2) =
      (2 / ((y + 2) * (y + 3)) + 1 / ((x + 2) * (y + 2)) - 1 / ((x + 2) * (y + 2) * (y + 3)) * 4) * S +
        ((y - 1) / (y + 1)) * (1 / ((x + 2) * (y + 2) * (y + 3))) * L := by
    field_simp
    ring
  have hx2 : M / 2 ≤ x + 2 := by linarith
  have hy2 : M / 2 ≤ y + 2 := by linarith
  have hy3 : M / 2 ≤ y + 3 := by linarith
  have q1 : 1 / ((y + 2) * (y + 3)) ≤ 4 / M ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul hy2 hy3 (by positivity) (by positivity)]
  have q2 : 1 / ((x + 2) * (y + 2)) ≤ 4 / M ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul hx2 hy2 (by positivity) (by positivity)]
  have q3 : 1 / ((x + 2) * (y + 2) * (y + 3)) ≤ 8 / M ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul (mul_le_mul hx2 hy2 (by positivity) (by positivity)) hy3 (by positivity) (by positivity)]
  have q4 : (y - 1) / (y + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have q5 : 0 ≤ (y - 1) / (y + 1) := div_nonneg (by linarith) (by linarith)
  have q6 : 0 ≤ 1 / ((x + 2) * (y + 2) * (y + 3)) := by positivity
  have c1 : (2 / ((y + 2) * (y + 3)) + 1 / ((x + 2) * (y + 2)) - 1 / ((x + 2) * (y + 2) * (y + 3)) * 4) * S ≤
      12 / M ^ 2 * S := by
    refine mul_le_mul_of_nonneg_right ?_ hS
    have : 2 / ((y + 2) * (y + 3)) = 2 * (1 / ((y + 2) * (y + 3))) := by ring
    have h12 : 12 / M ^ 2 = 2 * (4 / M ^ 2) + 4 / M ^ 2 := by ring
    linarith
  have c2 : ((y - 1) / (y + 1)) * (1 / ((x + 2) * (y + 2) * (y + 3))) * L ≤ 8 / M ^ 3 * L := by
    refine mul_le_mul_of_nonneg_right ?_ hL
    calc _ ≤ 1 * (1 / ((x + 2) * (y + 2) * (y + 3))) := mul_le_mul_of_nonneg_right q4 q6
      _ ≤ _ := by rw [one_mul]; exact q3
  linarith

/-- The first moment of `t` for a flipped spin at `s` that is aligned in the total spin. -/
private lemma bound_flip {A A' : Finset V} (h : Disjoint A A') {s : V} (hs : s ∉ A) (hs' : s ∉ A') {ν ν' k k' : ℕ}
    (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card)
    (hk : k = A.card - 2 * ν) (hk' : k' = A'.card - 2 * ν') {M : ℝ} (hM : 0 < M) (hkM : M / 2 ≤ k) (hkM' : M / 2 ≤ k')
    (hk1 : 1 ≤ k')
    {Φ : Cfg V → ℂ} (hP : spinProj A k *ᵥ Φ = Φ) (hP' : spinProj A' k' *ᵥ Φ = Φ)
    (hQ : spinProj (insert s A') (k' + 1) *ᵥ Φ = Φ) :
    ((k : ℝ) + 1) * ((k' : ℝ) + 1) *
      (∫ p, angle (dirVec p.1) (dirVec p.2) * quad (topProj A (dirVec p.1) ν * topProj A' (dirVec p.2) ν') Φ ∂dir2 -
       ∫ p, angle (dirVec p.1) (dirVec p.2) *
        quad (topProj A (dirVec p.1) ν * (spinProj A' k' * topProj (insert s A') (dirVec p.2) ν')) Φ ∂dir2) ≤
      12 / M ^ 2 * sqn Φ + 8 / M ^ 3 * pairSum (insert s (A ∪ A')) Φ := by
  have hd : Disjoint A (insert s A') := Finset.disjoint_insert_right.2 ⟨hs, h⟩
  have hX := dot_up h hs hs' hP' hQ
  have hY := quad_dotOp hd hP hQ
  rw [moment_one h hν hν' hk hk' hP hP', moment_one_up h hs hs' hν hν' hk hk' hP hP' hQ]
  rw [Finset.union_insert, Finset.card_insert_of_notMem hs'] at hY
  push_cast at hY
  have hn : (k : ℝ) ≤ A.card := by exact_mod_cast (by omega : k ≤ A.card)
  have hn' : (k' : ℝ) ≤ A'.card := by exact_mod_cast (by omega : k' ≤ A'.card)
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h0' : (1 : ℝ) ≤ k' := by exact_mod_cast hk1
  have hS := sqn_nonneg Φ
  have hL := pairSum_nonneg (insert s (A ∪ A')) Φ
  generalize quad (dotOp A A') Φ = X at *
  generalize quad (dotOp A (insert s A')) Φ = Y at *
  generalize (k : ℝ) = x at *
  generalize (k' : ℝ) = y at *
  generalize (A.card : ℝ) = n at *
  generalize (A'.card : ℝ) = n' at *
  generalize sqn Φ = S at *
  generalize pairSum (insert s (A ∪ A')) Φ = L at *
  have hY' : (x * (y + 1) / 2 * S - L) / 2 ≤ Y := by
    rw [hY]
    have h1 : (x + (y + 1)) * (x + (y + 1) + 2) ≤ (n + (n' + 1)) * (n + (n' + 1) + 2) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hS
    linarith
  have hXe : X = y / (y + 1) * Y := by
    field_simp; linarith
  have e : (x + 1) * (y + 1) * (((x + 1)⁻¹ * (y + 1)⁻¹ * S - ((x + 1) * (x / 2 + 1))⁻¹ * ((y + 1) * (y / 2 + 1))⁻¹ * X) / 2 -
      ((x + 1)⁻¹ * (y + 2)⁻¹ * S - ((x + 1) * (x / 2 + 1))⁻¹ * ((y + 2) * ((y + 1) / 2 + 1))⁻¹ * Y) / 2) =
      1 / (2 * (y + 2)) * S - 2 * (y - 1) / ((x + 2) * (y + 2) * (y + 1) * (y + 3)) * Y := by
    rw [hXe]
    field_simp
    ring
  rw [e]
  exact flip_real hM hkM hkM' h0 h0' hS hL hY'

/-! ### The sums over the flipped sites -/

private lemma wall_base_eq (A : Finset V) (z : Dir) (B : Finset V) {ν k : ℕ} (hB : B.card = ν) (hk : k = A.card - 2 * ν) :
    wall_base A (z, B) = spinProj A k *ᵥ prodVec A (dirVec z) B := by
  unfold wall_base wall_index
  rw [hk, ← hB]

private lemma com_out_spinProj (A : Finset V) (k : ℕ) : ∀ y, y ∉ A → ∀ m, Commute (siteOp y m) (spinProj A k) :=
  fun _ hy m => com_spinProj (com_totSq fun a => siteOp_comm_spinA hy m a) k

private lemma base_site {A : Finset V} {s : V} (hs : s ∉ A) (k : ℕ) (f : Cfg V → ℂ) (φ : Fin 2 → ℂ) :
    (spinProj A k *ᵥ fun σ => f σ * φ (σ s)) = fun σ => (spinProj A k *ᵥ f) σ * φ (σ s) :=
  mulVec_mul_indep (supp_spinProj A k) f (fun σ => φ (σ s)) fun σ τ h => by rw [h s hs]

private lemma ind_insert {A : Finset V} {s : V} (χ φ : Fin 2 → ℂ) (B : Finset V) :
    Ind (insert s A) fun σ => prodVec A χ B σ * φ (σ s) := fun σ τ h => by
  simp only []
  rw [ind_prodVec A χ B σ τ fun y hy => h y (Finset.mem_insert_of_mem hy), h s (Finset.mem_insert_self s A)]

private lemma base_prod {A A' : Finset V} (h : Disjoint A A') {s : V} (hs : s ∉ A) (hs' : s ∉ A') (k k' : ℕ)
    (χ χ' φ : Fin 2 → ℂ) (B B' : Finset V) :
    (fun σ => (spinProj A k *ᵥ prodVec A χ B) σ * φ (σ s) * (spinProj A' k' *ᵥ prodVec A' χ' B') σ) =
      (spinProj A k * spinProj A' k') *ᵥ fun σ => prodVec A χ B σ * φ (σ s) * prodVec A' χ' B' σ := by
  have hd : Disjoint (insert s A) A' := Finset.disjoint_insert_left.2 ⟨hs', h⟩
  rw [← mulVec_prod hd ((supp_spinProj A k).mono (Finset.subset_insert s A)) (com_out_spinProj A' k') (ind_insert χ φ B)
    (ind_prodVec A' χ' B'), base_site hs]

private lemma defect_prod {A A' : Finset V} (h : Disjoint A A') {s : V} (hs : s ∉ A) (hs' : s ∉ A') (k k' : ℕ)
    (χ χ' : Fin 2 → ℂ) (B B' : Finset V) :
    (fun σ => ((spinProj (insert s A) (k + 1) *ᵥ fun τ => prodVec A χ B τ * χ (τ s)) σ -
        (spinProj A k *ᵥ prodVec A χ B) σ * χ (σ s)) * (spinProj A' k' *ᵥ prodVec A' χ' B') σ) =
      ((spinProj (insert s A) (k + 1) - spinProj A k) * spinProj A' k') *ᵥ
        fun σ => prodVec A χ B σ * χ (σ s) * prodVec A' χ' B' σ := by
  have hd : Disjoint (insert s A) A' := Finset.disjoint_insert_left.2 ⟨hs', h⟩
  have hD : Supp (insert s A) (spinProj (insert s A) (k + 1) - spinProj A k) := by
    intro σ τ hh
    rw [Matrix.sub_apply, supp_spinProj (insert s A) (k + 1) σ τ hh,
      (supp_spinProj A k).mono (Finset.subset_insert s A) σ τ hh, sub_zero]
  rw [← mulVec_prod hd hD (com_out_spinProj A' k') (ind_insert χ χ B) (ind_prodVec A' χ' B')]
  funext σ
  rw [Matrix.sub_mulVec, base_site hs]
  rfl

/-- The operators for `A`, for `A'` and at `s` commute. -/
private lemma com_frames {A A' : Finset V} (h : Disjoint A A') {s : V} (hs : s ∉ A) (hs' : s ∉ A') (k k' ν ν' : ℕ)
    {χ χ' : Fin 2 → ℂ} (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (spinProj A k) (spinProj A' k') ∧ Commute (spinProj A k) (weightProj A χ ν) ∧
    Commute (spinProj A k) (weightProj A' χ' ν') ∧ Commute (spinProj A k) (siteOp s m) ∧
    Commute (spinProj A' k') (weightProj A χ ν) ∧ Commute (spinProj A' k') (weightProj A' χ' ν') ∧
    Commute (spinProj A' k') (siteOp s m) ∧ Commute (weightProj A χ ν) (weightProj A' χ' ν') ∧
    Commute (weightProj A χ ν) (siteOp s m) ∧ Commute (weightProj A' χ' ν') (siteOp s m) := by
  have c1 : ∀ b, Commute (spinProj A k) (spinA A' b) := fun b =>
    (com_spinProj (com_totSq fun a => (spinA_commute_of_disjoint h a b).symm) k).symm
  have c2 : ∀ b, Commute (spinProj A' k') (spinA A b) := fun b =>
    (com_spinProj (com_totSq fun a => (spinA_commute_of_disjoint h b a)) k').symm
  have c3 : ∀ b, Commute (weightProj A χ ν) (spinA A' b) := fun b =>
    (com_weightProj (fun a => (spinA_commute_of_disjoint h a b).symm) hχ ν).symm
  exact ⟨com_spinProj (com_totSq c1) k', spinProj_commute A k _ (weightProj_facts A χ hχ ν).2.2.2, com_weightProj c1 hχ' ν',
    (com_out_spinProj A k s hs m).symm, com_weightProj c2 hχ ν, spinProj_commute A' k' _ (weightProj_facts A' χ' hχ' ν').2.2.2,
    (com_out_spinProj A' k' s hs' m).symm, com_weightProj c3 hχ' ν',
    (com_weightProj (fun a => siteOp_comm_spinA hs m a) hχ ν).symm,
    (com_weightProj (fun a => siteOp_comm_spinA hs' m a) hχ' ν').symm⟩

private lemma supp_two {A A' : Finset V} (s : V) (k k' : ℕ) :
    Supp (insert s (A ∪ A')) (spinProj A k * spinProj A' k') :=
  ((supp_spinProj A k).mono (Finset.subset_union_left.trans (Finset.subset_insert _ _))).mul
    ((supp_spinProj A' k').mono (Finset.subset_union_right.trans (Finset.subset_insert _ _)))

/-- The sum for a spin `φ` at `s`. -/
private lemma sum_base {A A' : Finset V} (h : Disjoint A A') {s : V} (hs : s ∉ A) (hs' : s ∉ A') {k k' ν ν' : ℕ}
    (hk : k = A.card - 2 * ν) (hk' : k' = A'.card - 2 * ν')
    {χ χ' : Fin 2 → ℂ} (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1) (φ : Fin 2 → ℂ) (Ψ : Cfg V → ℂ) :
    ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', partNorm (insert s (A ∪ A'))
      (fun σ => (spinProj A k *ᵥ prodVec A χ B) σ * φ (σ s) * (spinProj A' k' *ᵥ prodVec A' χ' B') σ) Ψ =
    quad (topProj A χ ν * topProj A' χ' ν' * siteOp s (Matrix.vecMulVec φ (star φ))) Ψ := by
  simp only [base_prod h hs hs']
  rw [frame_sum h hs hs' (supp_two s k k')]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
    com_frames h hs hs' k k' ν ν' hχ hχ' (Matrix.vecMulVec φ (star φ))
  obtain ⟨p1, p2⟩ := spinProj_pr A k
  obtain ⟨q1, q2⟩ := spinProj_pr A' k'
  rw [topProj, topProj, ← hk, ← hk']
  set P := spinProj A k
  set P' := spinProj A' k'
  set W := weightProj A χ ν
  set W' := weightProj A' χ' ν'
  set u := siteOp s (Matrix.vecMulVec φ (star φ))
  have hM : IsPr (P * P') := IsPr.mul ⟨p1, p2⟩ ⟨q1, q2⟩ c1
  have hcom : Commute (P * P') (W * W' * u) :=
    ((c2.mul_right c3).mul_right c4).mul_left ((c5.mul_right c6).mul_right c7)
  congr 1
  rw [hM.1, hcom.eq, mul_assoc, hM.2, ← hcom.eq]
  calc P * P' * (W * W' * u) = P * (P' * W) * W' * u := by simp only [mul_assoc]
    _ = P * (W * P') * W' * u := by rw [c5.eq]
    _ = _ := by simp only [mul_assoc]

/-- The sum for the defect vectors. -/
private lemma sum_defect {A A' : Finset V} (h : Disjoint A A') {s : V} (hs : s ∉ A) (hs' : s ∉ A') {k k' ν ν' : ℕ}
    (hν : 2 * ν ≤ A.card) (hk : k = A.card - 2 * ν) (hk' : k' = A'.card - 2 * ν')
    {χ χ' : Fin 2 → ℂ} (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1) (Ψ : Cfg V → ℂ) :
    ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', partNorm (insert s (A ∪ A'))
      (fun σ => ((spinProj (insert s A) (k + 1) *ᵥ fun τ => prodVec A χ B τ * χ (τ s)) σ -
        (spinProj A k *ᵥ prodVec A χ B) σ * χ (σ s)) * (spinProj A' k' *ᵥ prodVec A' χ' B') σ) Ψ =
    1 / ((k : ℝ) + 3) * quad (spinProj A (k + 2) * topProj (insert s A) χ ν * topProj A' χ' ν') Ψ := by
  simp only [defect_prod h hs hs']
  have hD : Supp (insert s (A ∪ A')) (spinProj (insert s A) (k + 1) - spinProj A k) := by
    intro σ τ hh
    have h1 : insert s A ⊆ insert s (A ∪ A') := Finset.insert_subset_insert s Finset.subset_union_left
    rw [Matrix.sub_apply, (supp_spinProj (insert s A) (k + 1)).mono h1 σ τ hh,
      (supp_spinProj A k).mono ((Finset.subset_insert s A).trans h1) σ τ hh, sub_zero]
  rw [frame_sum h hs hs' (hD.mul ((supp_spinProj A' k').mono (Finset.subset_union_right.trans (Finset.subset_insert _ _))))]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
    com_frames h hs hs' k k' ν ν' hχ hχ' (Matrix.vecMulVec χ (star χ))
  obtain ⟨q1, q2⟩ := spinProj_pr A' k'
  have hsq := defect_sq A s hs hχ ν hν k hk
  have hd : Disjoint (insert s A) A' := Finset.disjoint_insert_left.2 ⟨hs', h⟩
  have c11 : ∀ b, Commute (spinProj (insert s A) (k + 1)) (spinA A' b) := fun b =>
    (com_spinProj (com_totSq fun a => (spinA_commute_of_disjoint hd a b).symm) (k + 1)).symm
  have c12 := com_spinProj (com_totSq c11) k'
  have c13 := com_weightProj c11 hχ' ν'
  rw [← quad_smul, topProj, topProj, ← hk']
  rw [topProj] at hsq
  set P := spinProj A k
  set P' := spinProj A' k'
  set W := weightProj A χ ν
  set W' := weightProj A' χ' ν'
  set u := siteOp s (Matrix.vecMulVec χ (star χ))
  set Q := spinProj (insert s A) (k + 1)
  have hDP : Commute (Q - P) P' := c12.sub_left c1
  have hDW : Commute (Q - P) W' := c13.sub_left c3
  have hDs : star (Q - P) = Q - P := by rw [star_sub, (spinProj_pr _ _).1, (spinProj_pr _ _).1]
  congr 1
  rw [← smul_mul_assoc, ← hsq, star_mul, hDs, q1]
  calc (Q - P) * P' * (W * W' * u) * (P' * (Q - P)) = (Q - P) * (P' * (W * W' * u)) * P' * (Q - P) := by
        simp only [mul_assoc]
    _ = (Q - P) * ((W * W' * u) * P') * P' * (Q - P) := by rw [((c5.mul_right c6).mul_right c7).eq]
    _ = (Q - P) * (W * (W' * u)) * (P' * P') * (Q - P) := by simp only [mul_assoc]
    _ = (Q - P) * (W * (u * W')) * (P' * (Q - P)) := by rw [q2, c10.eq]; simp only [mul_assoc]
    _ = (Q - P) * (W * u) * (W' * ((Q - P) * P')) := by rw [← hDP.eq]; simp only [mul_assoc]
    _ = (Q - P) * (W * u) * ((W' * (Q - P)) * P') := by simp only [mul_assoc]
    _ = (Q - P) * (W * u) * (((Q - P) * W') * P') := by rw [hDW.eq]
    _ = (Q - P) * (W * u) * (Q - P) * (W' * P') := by simp only [mul_assoc]
    _ = _ := by rw [c6.eq]

/-! ### Total spins and singlets -/

private lemma pr_mulVec_fix {R : Op V} (hR : IsPr R) (Φ : Cfg V → ℂ) : R *ᵥ (R *ᵥ Φ) = R *ᵥ Φ := by
  rw [Matrix.mulVec_mulVec, hR.2]

private lemma com_fix {R M : Op V} (h : Commute M R) {Φ : Cfg V → ℂ} (hM : M *ᵥ Φ = Φ) : M *ᵥ (R *ᵥ Φ) = R *ᵥ Φ := by
  rw [Matrix.mulVec_mulVec, h.eq, ← Matrix.mulVec_mulVec, hM]

/-- The sum over the spins of `A`. -/
private lemma sum_spin (A : Finset V) (L : Op V) (hL : Commute (totSq A) L) (Ψ : Cfg V → ℂ) :
    ∑ ν ∈ Finset.range (A.card / 2 + 1), quad L (spinProj A (A.card - 2 * ν) *ᵥ Ψ) = quad L Ψ := by
  have h : ∀ k, quad L (spinProj A k *ᵥ Ψ) = quad (L * spinProj A k) Ψ := fun k => by
    rw [← quad_conj, (spinProj_pr A k).1, (spinProj_commute A k L hL).eq, mul_assoc, (spinProj_pr A k).2]
  simp only [h]
  rw [← quad_sum, ← Finset.mul_sum, (spinProj_facts A).2.2.2, mul_one]

private lemma pairSum_split {T : Finset V} {R : Op V} (hR : IsPr R) (h : Commute R (totSq T)) (Φ : Cfg V → ℂ) :
    pairSum T (R *ᵥ Φ) + pairSum T ((1 - R) *ᵥ Φ) = pairSum T Φ := by
  have h1 : ∀ R' : Op V, IsPr R' → Commute R' (totSq T) → pairSum T (R' *ᵥ Φ) =
      (T.card : ℝ) * (T.card + 2) / 4 * quad R' Φ - quad (totSq T * R') Φ := by
    intro R' hR' h'
    rw [pairSum_eq, ← hR'.quad_eq, ← quad_conj, hR'.1, h'.eq, mul_assoc, hR'.2]
  rw [h1 R hR h, h1 (1 - R) hR.compl ((Commute.one_left _).sub_left h), pairSum_eq, mul_sub, mul_one, quad_sub, quad_sub,
    quad_one]
  ring

private lemma pairSum_pr_le {T : Finset V} {R : Op V} (hR : IsPr R) (h : Commute R (totSq T)) (Φ : Cfg V → ℂ) :
    pairSum T (R *ᵥ Φ) ≤ pairSum T Φ := by
  have := pairSum_split hR h Φ
  have := pairSum_nonneg T ((1 - R) *ᵥ Φ)
  linarith

/-- The gap above the largest total spin. -/
private lemma gap (T : Finset V) (hT : 2 ≤ T.card) {Φ : Cfg V → ℂ} (h0 : spinProj T T.card *ᵥ Φ = 0) :
    (T.card : ℝ) * sqn Φ ≤ pairSum T Φ := by
  have h1 := sum_spin T (totSq T) (Commute.refl _) Φ
  have h2 := sum_spin T 1 (Commute.one_right _) Φ
  rw [pairSum_eq, ← h1, ← quad_one Φ, ← h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [Finset.mem_range] at hμ
  have h3 : spinProj T (T.card - 2 * μ) *ᵥ (spinProj T (T.card - 2 * μ) *ᵥ Φ) = spinProj T (T.card - 2 * μ) *ᵥ Φ :=
    pr_mulVec_fix (spinProj_pr T _) Φ
  rw [quad_eig (totSq_eig h3), quad_one, ← sub_mul]
  rcases Nat.eq_zero_or_pos μ with h4 | h4
  · subst h4
    simp only [mul_zero, Nat.sub_zero, h0]
    simp [sqn]
  · refine mul_le_mul_of_nonneg_right ?_ (sqn_nonneg _)
    have h5 : ((T.card - 2 * μ : ℕ) : ℝ) + 2 ≤ T.card := by exact_mod_cast (by omega : T.card - 2 * μ + 2 ≤ T.card)
    have h6 : (0 : ℝ) ≤ ((T.card - 2 * μ : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

private lemma pairSum_mono {T T' : Finset V} (h : T ⊆ T') (Φ : Cfg V → ℂ) : pairSum T Φ ≤ pairSum T' Φ := by
  unfold pairSum
  have h0 : ∀ p q, 0 ≤ pairE p q Φ := fun p q => Finset.sum_nonneg fun τ _ => by positivity
  calc _ ≤ ∑ p ∈ T, ∑ q ∈ T'.erase p, pairE p q Φ := Finset.sum_le_sum fun p _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase p h) fun q _ _ => h0 p q
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg h fun p _ _ => Finset.sum_nonneg fun q _ => h0 p q

private lemma com_sub {A C : Finset V} (h : A ⊆ C) (i : ℕ) : Commute (spinProj A i) (totSq C) :=
  spinProj_commute A i _ (com_totSq fun a => totSq_commute_of_subset h a)

private lemma com_self (A : Finset V) (i : ℕ) : Commute (spinProj A i) (totSq A) := com_sub (Finset.Subset.refl _) i

/-- The part of `t²` in the largest total spin. -/
private lemma bound_par {A A' : Finset V} (h : Disjoint A A') {ν ν' k k' : ℕ} (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card)
    (hk : k = A.card - 2 * ν) (hk' : k' = A'.card - 2 * ν') {M : ℝ} (hM : 0 < M) (hkM : M / 2 ≤ k) (hkM' : M / 2 ≤ k')
    {Φ : Cfg V → ℂ} (hP : spinProj A k *ᵥ Φ = Φ) (hP' : spinProj A' k' *ᵥ Φ = Φ)
    (hQ : spinProj (A ∪ A') (A ∪ A').card *ᵥ Φ = Φ) :
    ((k : ℝ) + 1) * ((k' : ℝ) + 1) *
      ∫ p, angle (dirVec p.1) (dirVec p.2) ^ 2 * quad (topProj A (dirVec p.1) ν * topProj A' (dirVec p.2) ν') Φ ∂dir2 ≤
      32 / M ^ 2 * sqn Φ := by
  by_cases h0 : sqn Φ = 0
  · have h1 := sqn_eq_zero h0
    subst h1
    simp [quad, sqn]
  · have hpos : 0 < sqn Φ := lt_of_le_of_ne (sqn_nonneg _) (Ne.symm h0)
    have hzero : pairSum (A ∪ A') Φ = 0 := by
      rw [pairSum_eq, quad_eig (totSq_eig hQ)]; ring
    have hfull : ∀ (C : Finset V) (i : ℕ), C ⊆ A ∪ A' → i ≤ C.card → spinProj C i *ᵥ Φ = Φ → i = C.card := by
      intro C i hC hi hfix
      have h1 : pairSum C Φ = 0 := le_antisymm (hzero ▸ pairSum_mono hC Φ) (pairSum_nonneg _ _)
      rw [pairSum_eq, quad_eig (totSq_eig hfix), ← sub_mul] at h1
      have h2 := (mul_eq_zero.1 h1).resolve_right h0
      by_contra hne
      have h3 : (i : ℝ) + 1 ≤ C.card := by exact_mod_cast (by omega : i + 1 ≤ C.card)
      have h4 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      nlinarith
    have e1 := hfull A k Finset.subset_union_left (by omega) hP
    have e2 := hfull A' k' Finset.subset_union_right (by omega) hP'
    refine bound_two h hν hν' hk hk' hM hkM hkM' hP hP' ?_
    have h1 := congrArg (fun N => N *ᵥ Φ) (totSq_union h)
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, totSq_eig hP, totSq_eig hP', totSq_eig hQ] at h1
    rw [Finset.card_union_of_disjoint h, ← e1, ← e2] at h1
    have h2 : dotOp A A' *ᵥ Φ = (1 / 2 : ℂ) • ((((((k + k' : ℕ) : ℝ) / 2 * (((k + k' : ℕ) : ℝ) / 2 + 1) : ℝ) : ℂ) • Φ) -
        ((((k : ℝ) / 2 * ((k : ℝ) / 2 + 1) : ℝ) : ℂ) • Φ) - ((((k' : ℝ) / 2 * ((k' : ℝ) / 2 + 1) : ℝ) : ℂ) • Φ)) := by
      rw [h1]; module
    rw [h2, ← sub_smul, ← sub_smul, smul_smul]
    congr 1
    push_cast; ring

/-- The part of `t` below the largest total spin. -/
private lemma bound_low {A A' : Finset V} (h : Disjoint A A') {ν ν' k k' : ℕ} (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card)
    (hk : k = A.card - 2 * ν) (hk' : k' = A'.card - 2 * ν') {M : ℝ} (hM : 1 ≤ M) (hkM : M / 2 ≤ k) (hkM' : M / 2 ≤ k')
    (hn : M ≤ A.card) (hn' : M ≤ A'.card)
    {Φ : Cfg V → ℂ} (hP : spinProj A k *ᵥ Φ = Φ) (hP' : spinProj A' k' *ᵥ Φ = Φ)
    (hQ : spinProj (A ∪ A') (A ∪ A').card *ᵥ Φ = 0) :
    ((k : ℝ) + 1) * ((k' : ℝ) + 1) *
      ∫ p, angle (dirVec p.1) (dirVec p.2) * quad (topProj A (dirVec p.1) ν * topProj A' (dirVec p.2) ν') Φ ∂dir2 ≤
      6 / M ^ 2 * pairSum (A ∪ A') Φ := by
  have hM0 : 0 < M := by linarith
  refine (bound_one h hν hν' hk hk' hM0 hkM hkM' hP hP').trans ?_
  have h1 : 1 ≤ A.card := by exact_mod_cast hM.trans hn
  have h2 : 1 ≤ A'.card := by exact_mod_cast hM.trans hn'
  have h3 := gap (A ∪ A') (by rw [Finset.card_union_of_disjoint h]; omega) hQ
  rw [Finset.card_union_of_disjoint h] at h3
  push_cast at h3
  have h4 : 2 * M * sqn Φ ≤ pairSum (A ∪ A') Φ :=
    (mul_le_mul_of_nonneg_right (by linarith) (sqn_nonneg _)).trans h3
  have h5 : 4 / M * sqn Φ ≤ 2 / M ^ 2 * pairSum (A ∪ A') Φ := by
    calc 4 / M * sqn Φ = 2 / M ^ 2 * (2 * M * sqn Φ) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  calc _ ≤ 2 / M ^ 2 * pairSum (A ∪ A') Φ + 4 / M ^ 2 * pairSum (A ∪ A') Φ := by linarith
    _ = _ := by ring

/-! ### The four pieces at fixed directions -/

private lemma norm_coef (k l : ℕ) : ‖wall_coefficient k l‖ ^ 2 = ((k : ℝ) + 2) * ((l : ℝ) + 1) := by
  unfold wall_coefficient
  rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]

private lemma top_pr_two {A A' : Finset V} (h : Disjoint A A') {ν ν' : ℕ} (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card)
    {χ χ' : Fin 2 → ℂ} (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1) : IsPr (topProj A χ ν * topProj A' χ' ν') := by
  refine (topProj_pr A hχ hν).mul (topProj_pr A' hχ' hν') ?_
  exact com_topProj (fun b => (com_topProj (fun a => (spinA_commute_of_disjoint h a b).symm) hχ ν).symm) hχ' ν'

private lemma com_top_site {A A' : Finset V} {s : V} (hs : s ∉ A) (hs' : s ∉ A') (ν ν' : ℕ)
    {χ χ' : Fin 2 → ℂ} (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (topProj A χ ν * topProj A' χ' ν') (siteOp s m) :=
  ((com_topProj (fun a => siteOp_comm_spinA hs m a) hχ ν).mul_right (com_topProj (fun a => siteOp_comm_spinA hs' m a) hχ' ν')).symm

/-- A flipped spin at `s`. -/
private lemma flip_eq {A A' : Finset V} {s : V} (hs' : s ∉ A') {ν ν' k' : ℕ} (hν' : 2 * ν' ≤ A'.card)
    (hk' : k' = A'.card - 2 * ν') {χ χ' : Fin 2 → ℂ} (hχ' : ip χ' χ' = 1) :
    topProj A χ ν * topProj A' χ' ν' * siteOp s (Matrix.vecMulVec (perp χ') (star (perp χ'))) =
      topProj A χ ν * topProj A' χ' ν' - topProj A χ ν * (spinProj A' k' * topProj (insert s A') χ' ν') := by
  rw [hk', spinProj_mul_topProj A' s hs' χ' hχ' ν' hν']
  have h1 : siteOp s (Matrix.vecMulVec (perp χ') (star (perp χ'))) = 1 - siteOp s (Matrix.vecMulVec χ' (star χ')) := by
    rw [eq_sub_iff_add_eq, ← siteOp_add', add_comm, dir_add_perp hχ', siteOp_one']
  rw [h1, mul_sub, mul_one, mul_assoc]

section pieces
variable {A A' : Finset V} (h : Disjoint A A') {s : V} (hs : s ∉ A) (hs' : s ∉ A') {k k' ν ν' : ℕ}
  (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card) (hk : k = A.card - 2 * ν) (hk' : k' = A'.card - 2 * ν')
include h hs hs' hν hν' hk hk'

private lemma sum_piece_one (z z' : Dir) (Ψ : Cfg V → ℂ) {m : ℕ} (hm : 0 < m) (hkm : (m : ℝ) / 2 ≤ k) (hkm' : (m : ℝ) / 2 ≤ k') :
    ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν',
      partNorm (insert s (A ∪ A')) (wall_piece A A' s (z, B) (z', B') 1) Ψ ≤
    4 / (m : ℝ) ^ 2 * (((k : ℝ) + 1) * ((k' : ℝ) + 1)) * quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Ψ := by
  have e : ∀ B ∈ A.powersetCard ν, ∀ B' ∈ A'.powersetCard ν',
      partNorm (insert s (A ∪ A')) (wall_piece A A' s (z, B) (z', B') 1) Ψ =
      ‖wall_coefficient k k' - wall_coefficient k' k‖ ^ 2 * partNorm (insert s (A ∪ A'))
        (fun σ => (spinProj A k *ᵥ prodVec A (dirVec z) B) σ * dirVec z' (σ s) *
          (spinProj A' k' *ᵥ prodVec A' (dirVec z') B') σ) Ψ := by
    intro B hB B' hB'
    have hB := (Finset.mem_powersetCard.1 hB).2
    have hB' := (Finset.mem_powersetCard.1 hB').2
    rw [wall_piece_mismatch_norm, wall_base_eq A z B hB hk, wall_base_eq A' z' B' hB' hk']
    unfold wall_index
    simp only [hB, hB', ← hk, ← hk']
    congr 2
    funext σ; ring
  rw [Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun B' hB' => e B hB B' hB']
  simp only [← Finset.mul_sum]
  rw [sum_base h hs hs' hk hk' (dirVec_unit z) (dirVec_unit z')]
  have h1 := (top_pr_two h hν hν' (dirVec_unit z) (dirVec_unit z')).mul_le (dir_pr s (dirVec_unit z'))
    (com_top_site hs hs' ν ν' (dirVec_unit z) (dirVec_unit z') _) Ψ
  have h2 := ((top_pr_two h hν hν' (dirVec_unit z) (dirVec_unit z')).mul (dir_pr s (dirVec_unit z'))
    (com_top_site hs hs' ν ν' (dirVec_unit z) (dirVec_unit z') _)).nonneg Ψ
  exact mul_le_mul (wall_coefficient_gap k k' m hm hkm hkm') h1 h2 (by positivity)

private lemma sum_piece_two (z z' : Dir) (Ψ : Cfg V → ℂ) :
    ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν',
      partNorm (insert s (A ∪ A')) (wall_piece A A' s (z, B) (z', B') 2) Ψ =
    ((k : ℝ) + 2) * ((k' : ℝ) + 1) * (1 / ((k : ℝ) + 3)) *
      quad (spinProj A (k + 2) * topProj (insert s A) (dirVec z) ν * topProj A' (dirVec z') ν') Ψ := by
  have e : ∀ B ∈ A.powersetCard ν, ∀ B' ∈ A'.powersetCard ν',
      partNorm (insert s (A ∪ A')) (wall_piece A A' s (z, B) (z', B') 2) Ψ =
      ((k : ℝ) + 2) * ((k' : ℝ) + 1) * partNorm (insert s (A ∪ A'))
      (fun σ => ((spinProj (insert s A) (k + 1) *ᵥ fun τ => prodVec A (dirVec z) B τ * dirVec z (τ s)) σ -
        (spinProj A k *ᵥ prodVec A (dirVec z) B) σ * dirVec z (σ s)) * (spinProj A' k' *ᵥ prodVec A' (dirVec z') B') σ) Ψ := by
    intro B hB B' hB'
    have hB := (Finset.mem_powersetCard.1 hB).2
    have hB' := (Finset.mem_powersetCard.1 hB').2
    have hv : wall_piece A A' s (z, B) (z', B') 2 = fun σ => wall_coefficient k k' *
        (wall_defect A s (z, B) σ * wall_base A' (z', B') σ) := by
      funext σ
      simp [wall_piece, wall_index, hB, hB', ← hk, ← hk']
    rw [hv, wall_partNorm_smul, norm_coef]
    unfold wall_defect
    rw [wall_base_eq A z B hB hk, wall_base_eq A' z' B' hB' hk']
    unfold wall_index
    simp only [hB, ← hk]
  rw [Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun B' hB' => e B hB B' hB']
  simp only [← Finset.mul_sum]
  rw [sum_defect h hs hs' hν hk hk' (dirVec_unit z) (dirVec_unit z'), ← mul_assoc]

private lemma sum_piece_zero (z z' : Dir) (Ψ : Cfg V → ℂ) :
    ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν',
      partNorm (insert s (A ∪ A')) (wall_piece A A' s (z, B) (z', B') 0) Ψ ≤
    4 * (((k : ℝ) + 1) * ((k' : ℝ) + 1)) *
      (angle (dirVec z) (dirVec z') ^ 2 * quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν') Ψ +
       angle (dirVec z) (dirVec z') * quad (topProj A (dirVec z) ν * topProj A' (dirVec z') ν' *
          siteOp s (Matrix.vecMulVec (perp (dirVec z')) (star (perp (dirVec z'))))) Ψ) := by
  obtain ⟨x, y, hx, hy, ht, hxy⟩ := dir_diff (dirVec_unit z) (dirVec_unit z')
  set t := angle (dirVec z) (dirVec z')
  let vec : (Fin 2 → ℂ) → Finset V → Finset V → Cfg V → ℂ := fun φ B B' σ =>
    (spinProj A k *ᵥ prodVec A (dirVec z) B) σ * φ (σ s) * (spinProj A' k' *ᵥ prodVec A' (dirVec z') B') σ
  have e : ∀ B ∈ A.powersetCard ν, ∀ B' ∈ A'.powersetCard ν',
      partNorm (insert s (A ∪ A')) (wall_piece A A' s (z, B) (z', B') 0) Ψ ≤
      2 * (((k : ℝ) + 2) * ((k' : ℝ) + 1)) * (t ^ 2 * partNorm (insert s (A ∪ A')) (vec (dirVec z') B B') Ψ +
        t * partNorm (insert s (A ∪ A')) (vec (perp (dirVec z')) B B') Ψ) := by
    intro B hB B' hB'
    have hB := (Finset.mem_powersetCard.1 hB).2
    have hB' := (Finset.mem_powersetCard.1 hB').2
    have hv : wall_piece A A' s (z, B) (z', B') 0 = fun σ => wall_coefficient k k' *
        ((fun σ => x * vec (dirVec z') B B' σ + y * vec (perp (dirVec z')) B B' σ) σ) := by
      funext σ
      simp only [wall_piece, ite_true, wall_index, hB, hB', ← hk, ← hk', vec]
      rw [hxy, wall_base_eq A z B hB hk, wall_base_eq A' z' B' hB' hk']
      ring
    rw [hv, wall_partNorm_smul, norm_coef]
    have h1 := wall_partNorm_add_le (insert s (A ∪ A')) (fun σ => x * vec (dirVec z') B B' σ)
      (fun σ => y * vec (perp (dirVec z')) B B' σ) Ψ
    rw [wall_partNorm_smul, wall_partNorm_smul, hy] at h1
    have h2 := mul_le_mul_of_nonneg_right hx (wall_partNorm_nonneg (insert s (A ∪ A')) (vec (dirVec z') B B') Ψ)
    calc _ ≤ ((k : ℝ) + 2) * ((k' : ℝ) + 1) * (2 * (t ^ 2 * partNorm (insert s (A ∪ A')) (vec (dirVec z') B B') Ψ +
          t * partNorm (insert s (A ∪ A')) (vec (perp (dirVec z')) B B') Ψ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun B hB => Finset.sum_le_sum fun B' hB' => e B hB B' hB').trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  have s1 := sum_base h hs hs' hk hk' (dirVec_unit z) (dirVec_unit z') (dirVec z') Ψ
  have s2 := sum_base h hs hs' hk hk' (dirVec_unit z) (dirVec_unit z') (perp (dirVec z')) Ψ
  rw [s1, s2]
  have hF := top_pr_two h hν hν' (dirVec_unit z) (dirVec_unit z')
  have h1 := hF.mul_le (dir_pr s (dirVec_unit z')) (com_top_site hs hs' ν ν' (dirVec_unit z) (dirVec_unit z') _) Ψ
  have h2 := (hF.mul (dir_pr s (perp_unit' (dirVec_unit z')))
    (com_top_site hs hs' ν ν' (dirVec_unit z) (dirVec_unit z') _)).nonneg Ψ
  have h3 := hF.nonneg Ψ
  have h4 : 2 * (((k : ℝ) + 2) * ((k' : ℝ) + 1)) ≤ 4 * (((k : ℝ) + 1) * ((k' : ℝ) + 1)) := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
    nlinarith
  refine mul_le_mul h4 ?_ ?_ (by positivity)
  · have := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
    linarith
  · have h5 := (hF.mul (dir_pr s (dirVec_unit z')) (com_top_site hs hs' ν ν' (dirVec_unit z) (dirVec_unit z') _)).nonneg Ψ
    positivity
end pieces

/-! ### The integral at fixed numbers of flipped sites -/

private lemma cont_angle : Continuous fun q : (Fin 2 → ℂ) × (Fin 2 → ℂ) => angle q.1 q.2 := by
  unfold angle ip
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def]
  fun_prop

private lemma integrable_pow_quad (i : ℕ) {M N : (Fin 2 → ℂ) → Op V} (hM : Continuous M) (hN : Continuous N) (Ψ : Cfg V → ℂ) :
    Integrable (fun p : Dir × Dir => angle (dirVec p.1) (dirVec p.2) ^ i * quad (M (dirVec p.1) * N (dirVec p.2)) Ψ) dir2 :=
  integrable_dir2 (g := fun q => angle q.1 q.2 ^ i * quad (M q.1 * N q.2) Ψ)
    ((cont_angle.pow i).mul (cont_quad ((hM.comp continuous_fst).mul (hN.comp continuous_snd)) Ψ))

/-- A projection inside of a projection. -/
private lemma quad_inside {X R : Op V} (hX : IsPr X) (hR : IsPr R) (h : R * X = X) (Ψ : Cfg V → ℂ) :
    quad X Ψ = quad X (R *ᵥ Ψ) := by
  have h1 := congrArg star h
  rw [star_mul, hX.1, hR.1] at h1
  rw [← quad_conj, hR.1, h, h1]

private lemma fibre_real {x y M κ i0 i1 i2 i2' i3 i4 i5 i6 S S0 Sp Sm L L1 Lp q5 q6 : ℝ} (hM : 0 < M) (hx : M / 2 ≤ x)
    (hy : M / 2 ≤ y)
    (v0 : (x + 1) * (y + 1) * i0 ≤ 32 / M ^ 2 * S0) (v1 : (x + 1) * (y + 1) * i1 ≤ 6 / M ^ 2 * L1)
    (v2 : (x + 1) * (y + 1) * (i2 - i2') ≤ 12 / M ^ 2 * Sp + 8 / M ^ 3 * Lp)
    (v3 : (x + 1) * (y + 1) * i3 = Sm) (v4 : (x + 1) * (y + 1) * i4 = S)
    (v5 : (x + 2) * (y + 1) * i5 = q5) (v6 : (y + 2) * (x + 1) * i6 = q6) (n5 : 0 ≤ q5) (n6 : 0 ≤ q6)
    (x0 : S0 ≤ S) (x2 : Sp ≤ S) (x1 : L1 ≤ L) (x3 : Lp ≤ L) :
    32 * ((x + 1) * (y + 1)) * i0 + 32 * κ ^ 2 * ((x + 1) * (y + 1)) * i1 + 32 * ((x + 1) * (y + 1)) * i2 +
      -32 * ((x + 1) * (y + 1)) * i2' + 32 * κ ^ 2 * ((x + 1) * (y + 1)) * i3 +
      16 / M ^ 2 * ((x + 1) * (y + 1)) * i4 + 4 * ((x + 2) * (y + 1) * (1 / (x + 3))) * i5 +
      4 * ((y + 2) * (x + 1) * (1 / (y + 3))) * i6 ≤
    1424 / M ^ 2 * S + (192 * κ ^ 2 / M ^ 2 + 256 / M ^ 3) * L + 32 * κ ^ 2 * Sm + 8 / M * q5 + 8 / M * q6 := by
  have h0 : (x + 1) * (y + 1) * i0 ≤ 32 / M ^ 2 * S := v0.trans (mul_le_mul_of_nonneg_left x0 (by positivity))
  have h1 : (x + 1) * (y + 1) * i1 ≤ 6 / M ^ 2 * L := v1.trans (mul_le_mul_of_nonneg_left x1 (by positivity))
  have h1' := mul_le_mul_of_nonneg_left h1 (sq_nonneg κ)
  have h2 : (x + 1) * (y + 1) * (i2 - i2') ≤ 12 / M ^ 2 * S + 8 / M ^ 3 * L :=
    v2.trans (add_le_add (mul_le_mul_of_nonneg_left x2 (by positivity)) (mul_le_mul_of_nonneg_left x3 (by positivity)))
  have h3 : ∀ w : ℝ, M / 2 ≤ w → 1 / (w + 3) ≤ 2 / M := fun w hw => by
    rw [div_le_div_iff₀ (by linarith) hM]; linarith
  have h5 := mul_le_mul_of_nonneg_right (h3 x hx) n5
  have h6 := mul_le_mul_of_nonneg_right (h3 y hy) n6
  have e1 : 32 * ((x + 1) * (y + 1)) * i0 + 32 * κ ^ 2 * ((x + 1) * (y + 1)) * i1 + 32 * ((x + 1) * (y + 1)) * i2 +
      -32 * ((x + 1) * (y + 1)) * i2' + 32 * κ ^ 2 * ((x + 1) * (y + 1)) * i3 +
      16 / M ^ 2 * ((x + 1) * (y + 1)) * i4 + 4 * ((x + 2) * (y + 1) * (1 / (x + 3))) * i5 +
      4 * ((y + 2) * (x + 1) * (1 / (y + 3))) * i6 =
      32 * ((x + 1) * (y + 1) * i0) + 32 * (κ ^ 2 * ((x + 1) * (y + 1) * i1)) + 32 * ((x + 1) * (y + 1) * (i2 - i2')) +
      32 * κ ^ 2 * ((x + 1) * (y + 1) * i3) + 16 / M ^ 2 * ((x + 1) * (y + 1) * i4) +
      4 * (1 / (x + 3) * ((x + 2) * (y + 1) * i5)) + 4 * (1 / (y + 3) * ((y + 2) * (x + 1) * i6)) := by ring
  rw [e1, v3, v4, v5, v6]
  have e2 : 1424 / M ^ 2 * S + (192 * κ ^ 2 / M ^ 2 + 256 / M ^ 3) * L + 32 * κ ^ 2 * Sm + 8 / M * q5 + 8 / M * q6 =
      32 * (32 / M ^ 2 * S) + 32 * (κ ^ 2 * (6 / M ^ 2 * L)) + 32 * (12 / M ^ 2 * S + 8 / M ^ 3 * L) +
      32 * κ ^ 2 * Sm + 16 / M ^ 2 * S + 4 * (2 / M * q5) + 4 * (2 / M * q6) := by ring
  rw [e2]
  linarith

section fibre
variable {A A' : Finset V} (h : Disjoint A A') {s : V} (hs : s ∉ A) (hs' : s ∉ A') {k k' ν ν' : ℕ}
  (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card) (hk : k = A.card - 2 * ν) (hk' : k' = A'.card - 2 * ν')
include h hs hs' hν hν' hk hk'

private lemma sum_piece_three (z z' : Dir) (Ψ : Cfg V → ℂ) :
    ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν',
      partNorm (insert s (A ∪ A')) (wall_piece A A' s (z, B) (z', B') 3) Ψ =
    ((k' : ℝ) + 2) * ((k : ℝ) + 1) * (1 / ((k' : ℝ) + 3)) *
      quad (topProj A (dirVec z) ν * (spinProj A' (k' + 2) * topProj (insert s A') (dirVec z') ν')) Ψ := by
  simp only [wall_piece_defect_symm, Finset.union_comm A A']
  rw [Finset.sum_comm, sum_piece_two h.symm hs' hs hν' hν hk' hk z' z Ψ]
  congr 2
  have hd : Disjoint A (insert s A') := Finset.disjoint_insert_right.2 ⟨hs, h⟩
  have c1 : Commute (topProj A (dirVec z) ν) (spinProj A' (k' + 2)) :=
    com_spinProj (com_totSq fun b => (com_topProj (fun a => (spinA_commute_of_disjoint h a b).symm) (dirVec_unit z) ν).symm) _
  have c2 : Commute (topProj A (dirVec z) ν) (topProj (insert s A') (dirVec z') ν') :=
    com_topProj (fun b => (com_topProj (fun a => (spinA_commute_of_disjoint hd a b).symm) (dirVec_unit z) ν).symm)
      (dirVec_unit z') _
  exact (c1.mul_right c2).eq.symm

/-- The four pieces at fixed directions `χ`, `χ'` with `t ≤ κ²`. -/
private lemma pieces_le (z z' : Dir) (Ψ : Cfg V → ℂ) {m : ℕ} (hm : 0 < m) (hkm : (m : ℝ) / 2 ≤ k) (hkm' : (m : ℝ) / 2 ≤ k')
    (hk1 : 1 ≤ k') {κ : ℝ} {Φ Φ₀ Φ₁ Φp Φm : Cfg V → ℂ} (hΦ : Φ = (spinProj A k * spinProj A' k') *ᵥ Ψ)
    (h01 : Φ = Φ₀ + Φ₁) (hpm : Φ = Φp + Φm) (F F' G' : Op V) (D D' : Op V)
    (hF : F = topProj A (dirVec z) ν) (hF' : F' = topProj A' (dirVec z') ν')
    (hG' : G' = spinProj A' k' * topProj (insert s A') (dirVec z') ν')
    (hD : D = spinProj A (k + 2) * topProj (insert s A) (dirVec z) ν)
    (hD' : D' = spinProj A' (k' + 2) * topProj (insert s A') (dirVec z') ν') (t : ℝ)
    (ht : t = angle (dirVec z) (dirVec z')) (f : ℝ) (hf : f ≤ if t ≤ κ ^ 2 then
      ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', 4 *
        (partNorm (insert s (A ∪ A')) (wall_piece A A' s (z, B) (z', B') 0) Ψ +
         partNorm (insert s (A ∪ A')) (wall_piece A A' s (z, B) (z', B') 1) Ψ +
         partNorm (insert s (A ∪ A')) (wall_piece A A' s (z, B) (z', B') 2) Ψ +
         partNorm (insert s (A ∪ A')) (wall_piece A A' s (z, B) (z', B') 3) Ψ) else 0) :
    f ≤ 32 * (((k : ℝ) + 1) * ((k' : ℝ) + 1)) * (t ^ 2 * quad (F * F') Φ₀) +
      32 * κ ^ 2 * (((k : ℝ) + 1) * ((k' : ℝ) + 1)) * (t ^ 1 * quad (F * F') Φ₁) +
      32 * (((k : ℝ) + 1) * ((k' : ℝ) + 1)) * (t ^ 1 * quad (F * F') Φp) +
      -32 * (((k : ℝ) + 1) * ((k' : ℝ) + 1)) * (t ^ 1 * quad (F * G') Φp) +
      32 * κ ^ 2 * (((k : ℝ) + 1) * ((k' : ℝ) + 1)) * (t ^ 0 * quad (F * F') Φm) +
      16 / (m : ℝ) ^ 2 * (((k : ℝ) + 1) * ((k' : ℝ) + 1)) * (t ^ 0 * quad (F * F') Φ) +
      4 * (((k : ℝ) + 2) * ((k' : ℝ) + 1) * (1 / ((k : ℝ) + 3))) * (t ^ 0 * quad (D * F') Ψ) +
      4 * (((k' : ℝ) + 2) * ((k : ℝ) + 1) * (1 / ((k' : ℝ) + 3))) * (t ^ 0 * quad (F * D') Ψ) := by
  have hu := dirVec_unit z
  have hu' := dirVec_unit z'
  have hFF : IsPr (F * F') := by rw [hF, hF']; exact top_pr_two h hν hν' hu hu'
  set d := siteOp s (Matrix.vecMulVec (perp (dirVec z')) (star (perp (dirVec z')))) with hd
  have hdpr : IsPr d := dir_pr s (perp_unit' hu')
  have hcd : Commute (F * F') d := by rw [hF, hF']; exact com_top_site hs hs' ν ν' hu hu' _
  have hX : IsPr (F * F' * d) := hFF.mul hdpr hcd
  have hXG : F * F' * d = F * F' - F * G' := by rw [hF, hF', hG']; exact flip_eq hs' hν' hk' hu'
  have hXq : ∀ Θ : Cfg V → ℂ, quad (F * F' * d) Θ = quad (F * F') Θ - quad (F * G') Θ := fun Θ => by rw [hXG, quad_sub]
  have hcPP : Commute (spinProj A k) (spinProj A' k') := (com_frames h hs hs' k k' ν ν' hu hu' 1).1
  have hR : IsPr (spinProj A k * spinProj A' k') := (spinProj_pr A k).mul (spinProj_pr A' k') hcPP
  have hRF : spinProj A k * spinProj A' k' * (F * F') = F * F' := by
    have c1 : Commute (spinProj A' k') F := by
      rw [hF]
      exact com_topProj (fun b => (com_spinProj (com_totSq fun a => spinA_commute_of_disjoint h b a) k').symm) hu ν
    have e1 : spinProj A k * F = F := by rw [hF, hk]; exact spinProj_mul_top A _ ν
    have e2 : spinProj A' k' * F' = F' := by rw [hF', hk']; exact spinProj_mul_top A' _ ν'
    calc _ = spinProj A k * (spinProj A' k' * F) * F' := by simp only [mul_assoc]
      _ = (spinProj A k * F) * (spinProj A' k' * F') := by rw [c1.eq]; simp only [mul_assoc]
      _ = _ := by rw [e1, e2]
  have q1 : quad (F * F') Ψ = quad (F * F') Φ := by rw [hΦ]; exact quad_inside hFF hR hRF Ψ
  have q2 : quad (F * F' * d) Ψ = quad (F * F' * d) Φ := by
    rw [hΦ]; exact quad_inside hX hR (by rw [← mul_assoc, hRF]) Ψ
  have ht0 : 0 ≤ t := by
    obtain ⟨_, _, _, _, h0, _⟩ := dir_diff hu hu'
    rw [ht]; exact h0
  have s0 := sum_piece_zero h hs hs' hν hν' hk hk' z z' Ψ
  have s1 := sum_piece_one h hs hs' hν hν' hk hk' z z' Ψ hm hkm hkm'
  have s2 := sum_piece_two h hs hs' hν hν' hk hk' z z' Ψ
  have s3 := sum_piece_three h hs hs' hν hν' hk hk' z z' Ψ
  rw [← hd, ← hF, ← hF', ← ht, q1, q2] at s0
  rw [← hF, ← hF', q1] at s1
  rw [← hF', ← hD] at s2
  rw [← hF, ← hD'] at s3
  have n2 : 0 ≤ ((k : ℝ) + 2) * ((k' : ℝ) + 1) * (1 / ((k : ℝ) + 3)) * quad (D * F') Ψ := by
    rw [← s2]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => wall_partNorm_nonneg _ _ _
  have n3 : 0 ≤ ((k' : ℝ) + 2) * ((k : ℝ) + 1) * (1 / ((k' : ℝ) + 3)) * quad (F * D') Ψ := by
    rw [← s3]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => wall_partNorm_nonneg _ _ _
  have hK : 0 ≤ ((k : ℝ) + 1) * ((k' : ℝ) + 1) := by positivity
  set K := ((k : ℝ) + 1) * ((k' : ℝ) + 1)
  have a0 := hFF.nonneg Φ₀
  have a1 := hFF.nonneg Φ₁
  have am := hFF.nonneg Φm
  have aΦ := hFF.nonneg Φ
  have ap := hX.nonneg Φp
  have b0 : 0 ≤ K * (t ^ 2 * quad (F * F') Φ₀) := by positivity
  have b1 : 0 ≤ κ ^ 2 * K * (t * quad (F * F') Φ₁) := by positivity
  have bp : 0 ≤ K * (t * quad (F * F' * d) Φp) := by positivity
  have bm : 0 ≤ κ ^ 2 * K * quad (F * F') Φm := by positivity
  have bΦ : 0 ≤ 4 / (m : ℝ) ^ 2 * K * quad (F * F') Φ := by positivity
  have hrew : 32 * K * (t ^ 2 * quad (F * F') Φ₀) + 32 * κ ^ 2 * K * (t ^ 1 * quad (F * F') Φ₁) +
      32 * K * (t ^ 1 * quad (F * F') Φp) + -32 * K * (t ^ 1 * quad (F * G') Φp) +
      32 * κ ^ 2 * K * (t ^ 0 * quad (F * F') Φm) +
      16 / (m : ℝ) ^ 2 * K * (t ^ 0 * quad (F * F') Φ) +
      4 * (((k : ℝ) + 2) * ((k' : ℝ) + 1) * (1 / ((k : ℝ) + 3))) * (t ^ 0 * quad (D * F') Ψ) +
      4 * (((k' : ℝ) + 2) * ((k : ℝ) + 1) * (1 / ((k' : ℝ) + 3))) * (t ^ 0 * quad (F * D') Ψ) =
      32 * (K * (t ^ 2 * quad (F * F') Φ₀)) + 32 * (κ ^ 2 * K * (t * quad (F * F') Φ₁)) +
      32 * (K * (t * quad (F * F' * d) Φp)) + 32 * (κ ^ 2 * K * quad (F * F') Φm) +
      4 * (4 / (m : ℝ) ^ 2 * K * quad (F * F') Φ) +
      4 * (((k : ℝ) + 2) * ((k' : ℝ) + 1) * (1 / ((k : ℝ) + 3)) * quad (D * F') Ψ) +
      4 * (((k' : ℝ) + 2) * ((k : ℝ) + 1) * (1 / ((k' : ℝ) + 3)) * quad (F * D') Ψ) := by
    rw [hXq]; ring
  rw [hrew]
  refine hf.trans ?_
  split_ifs with htk
  · simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [s2, s3]
    have c1 : t ^ 2 * quad (F * F') Φ ≤ 2 * (t ^ 2 * quad (F * F') Φ₀) + 2 * (κ ^ 2 * (t * quad (F * F') Φ₁)) := by
      have e1 := hFF.quad_add_le Φ₀ Φ₁
      rw [← h01] at e1
      have e2 := mul_le_mul_of_nonneg_left e1 (sq_nonneg t)
      have e3 : t ^ 2 * quad (F * F') Φ₁ ≤ κ ^ 2 * (t * quad (F * F') Φ₁) := by
        rw [pow_two, mul_assoc]; exact mul_le_mul_of_nonneg_right htk (mul_nonneg ht0 a1)
      linarith
    have c2 : t * quad (F * F' * d) Φ ≤ 2 * (t * quad (F * F' * d) Φp) + 2 * (κ ^ 2 * quad (F * F') Φm) := by
      have e1 := hX.quad_add_le Φp Φm
      rw [← hpm] at e1
      have e2 := mul_le_mul_of_nonneg_left e1 ht0
      have e3 : t * quad (F * F' * d) Φm ≤ κ ^ 2 * quad (F * F') Φm :=
        mul_le_mul htk (hFF.mul_le hdpr hcd Φm) (hX.nonneg Φm) (sq_nonneg κ)
      linarith
    have c3 := mul_le_mul_of_nonneg_left (add_le_add c1 c2) (show 0 ≤ 4 * K by positivity)
    have c4 : 4 * K * (2 * (t ^ 2 * quad (F * F') Φ₀) + 2 * (κ ^ 2 * (t * quad (F * F') Φ₁)) +
        (2 * (t * quad (F * F' * d) Φp) + 2 * (κ ^ 2 * quad (F * F') Φm))) =
        8 * (K * (t ^ 2 * quad (F * F') Φ₀)) + 8 * (κ ^ 2 * K * (t * quad (F * F') Φ₁)) +
        8 * (K * (t * quad (F * F' * d) Φp)) + 8 * (κ ^ 2 * K * quad (F * F') Φm) := by ring
    rw [c4] at c3
    have c5 := s0.trans c3
    clear hrew c1 c2 c3 c4 s0 hf hXq
    linarith
  · positivity

/-- The integral over the two directions. -/
private lemma fibre_bound (Ψ : Cfg V → ℂ) {m : ℕ} (hm : 1 ≤ m) (hkm : (m : ℝ) / 2 ≤ k) (hkm' : (m : ℝ) / 2 ≤ k')
    (hn : m ≤ A.card) (hn' : m ≤ A'.card) (hk1 : 1 ≤ k') {κ : ℝ} {f : Dir × Dir → ℝ} (hfi : Integrable f dir2)
    (hf : ∀ p, f p ≤ if angle (dirVec p.1) (dirVec p.2) ≤ κ ^ 2 then
      ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', 4 *
        (partNorm (insert s (A ∪ A')) (wall_piece A A' s (p.1, B) (p.2, B') 0) Ψ +
         partNorm (insert s (A ∪ A')) (wall_piece A A' s (p.1, B) (p.2, B') 1) Ψ +
         partNorm (insert s (A ∪ A')) (wall_piece A A' s (p.1, B) (p.2, B') 2) Ψ +
         partNorm (insert s (A ∪ A')) (wall_piece A A' s (p.1, B) (p.2, B') 3) Ψ) else 0) :
    ∫ p, f p ∂dir2 ≤ 1424 / (m : ℝ) ^ 2 * sqn ((spinProj A k * spinProj A' k') *ᵥ Ψ) +
      (192 * κ ^ 2 / (m : ℝ) ^ 2 + 256 / (m : ℝ) ^ 3) *
        pairSum (insert s (A ∪ A')) ((spinProj A k * spinProj A' k') *ᵥ Ψ) +
      32 * κ ^ 2 * sqn (spinProj (insert s A') (k' - 1) *ᵥ ((spinProj A k * spinProj A' k') *ᵥ Ψ)) +
      8 / (m : ℝ) * quad (spinProj A (k + 2) * spinProj (insert s A) (k + 1) * spinProj A' k') Ψ +
      8 / (m : ℝ) * quad (spinProj A k * (spinProj A' (k' + 2) * spinProj (insert s A') (k' + 1))) Ψ := by
  have hu := dirVec_unit (0 : Dir)
  have hcPP : Commute (spinProj A k) (spinProj A' k') := (com_frames h hs hs' k k' ν ν' hu hu 1).1
  have hR : IsPr (spinProj A k * spinProj A' k') := (spinProj_pr A k).mul (spinProj_pr A' k') hcPP
  set Φ := (spinProj A k * spinProj A' k') *ᵥ Ψ with hΦ
  have hP : spinProj A k *ᵥ Φ = Φ := by rw [hΦ, Matrix.mulVec_mulVec, ← mul_assoc, (spinProj_pr A k).2]
  have hP' : spinProj A' k' *ᵥ Φ = Φ := by
    rw [hΦ, Matrix.mulVec_mulVec, hcPP.eq, ← mul_assoc, (spinProj_pr A' k').2]
  have hd : Disjoint A (insert s A') := Finset.disjoint_insert_right.2 ⟨hs, h⟩
  -- the largest total spin
  set R := spinProj (A ∪ A') (A ∪ A').card with hRdef
  have hRp : IsPr R := spinProj_pr _ _
  have cPR : Commute (spinProj A k) R := com_spinProj_insert A Finset.subset_union_left _ _
  have cPR' : Commute (spinProj A' k') R := com_spinProj_insert A' Finset.subset_union_right _ _
  -- the total spins of `A' ∪ {s}`
  set Qp := spinProj (insert s A') (k' + 1) with hQp
  set Qm := spinProj (insert s A') (k' - 1) with hQm
  have cPQ : ∀ i, Commute (spinProj A k) (spinProj (insert s A') i) := fun i =>
    com_spinProj (com_totSq fun b => (com_spinProj (com_totSq fun a => (spinA_commute_of_disjoint hd a b).symm) k).symm) i
  have cPQ' : ∀ i, Commute (spinProj A' k') (spinProj (insert s A') i) := fun i =>
    com_spinProj_insert A' (Finset.subset_insert s A') _ _
  have h01 : Φ = R *ᵥ Φ + (1 - R) *ᵥ Φ := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have hpm : Φ = Qp *ᵥ Φ + Qm *ᵥ Φ := by
    obtain ⟨i, hi⟩ : ∃ i, k' = i + 1 := ⟨k' - 1, by omega⟩
    have h1 := spinProj_split A' s hs' i
    have h2 : spinProj A' k' = spinProj A' k' * Qp + spinProj A' k' * Qm := by
      rw [hQp, hQm, hi]; exact h1
    conv_lhs => rw [← hP', h2]
    rw [Matrix.add_mulVec, (cPQ' _).eq, (cPQ' _).eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP']
  -- the eight integrals
  let c : Fin 8 → ℝ := ![32 * (((k : ℝ) + 1) * ((k' : ℝ) + 1)), 32 * κ ^ 2 * (((k : ℝ) + 1) * ((k' : ℝ) + 1)),
    32 * (((k : ℝ) + 1) * ((k' : ℝ) + 1)), -32 * (((k : ℝ) + 1) * ((k' : ℝ) + 1)),
    32 * κ ^ 2 * (((k : ℝ) + 1) * ((k' : ℝ) + 1)), 16 / (m : ℝ) ^ 2 * (((k : ℝ) + 1) * ((k' : ℝ) + 1)),
    4 * (((k : ℝ) + 2) * ((k' : ℝ) + 1) * (1 / ((k : ℝ) + 3))), 4 * (((k' : ℝ) + 2) * ((k : ℝ) + 1) * (1 / ((k' : ℝ) + 3)))]
  let F : (Fin 2 → ℂ) → Op V := fun χ => topProj A χ ν
  let F' : (Fin 2 → ℂ) → Op V := fun χ => topProj A' χ ν'
  let G' : (Fin 2 → ℂ) → Op V := fun χ => spinProj A' k' * topProj (insert s A') χ ν'
  let D : (Fin 2 → ℂ) → Op V := fun χ => spinProj A (k + 2) * topProj (insert s A) χ ν
  let D' : (Fin 2 → ℂ) → Op V := fun χ => spinProj A' (k' + 2) * topProj (insert s A') χ ν'
  let e : Fin 8 → ℕ := ![2, 1, 1, 1, 0, 0, 0, 0]
  let X : Fin 8 → (Fin 2 → ℂ) → Op V := ![F, F, F, F, F, F, D, F]
  let Y : Fin 8 → (Fin 2 → ℂ) → Op V := ![F', F', F', G', F', F', F', D']
  let Θ : Fin 8 → Cfg V → ℂ := ![R *ᵥ Φ, (1 - R) *ᵥ Φ, Qp *ᵥ Φ, Qp *ᵥ Φ, Qm *ᵥ Φ, Φ, Ψ, Ψ]
  let g : Fin 8 → Dir × Dir → ℝ := fun i p =>
    angle (dirVec p.1) (dirVec p.2) ^ e i * quad (X i (dirVec p.1) * Y i (dirVec p.2)) (Θ i)
  have hXc : ∀ i, Continuous (X i) := by
    intro i
    have h1 : Continuous F := cont_topProj A ν
    have h2 : Continuous D := continuous_const.mul (cont_topProj _ ν)
    fin_cases i <;> first | exact h1 | exact h2
  have hYc : ∀ i, Continuous (Y i) := by
    intro i
    have h1 : Continuous F' := cont_topProj A' ν'
    have h2 : Continuous D' := continuous_const.mul (cont_topProj _ ν')
    have h3 : Continuous G' := continuous_const.mul (cont_topProj _ ν')
    fin_cases i <;> first | exact h1 | exact h2 | exact h3
  have hgi : ∀ i, Integrable (g i) dir2 := fun i => integrable_pow_quad (e i) (hXc i) (hYc i) (Θ i)
  have hpt : ∀ p, f p ≤ ∑ i, c i * g i p := by
    intro p
    have h1 := pieces_le h hs hs' hν hν' hk hk' p.1 p.2 Ψ (by omega) hkm hkm' hk1 (κ := κ) hΦ h01 hpm _ _ _ _ _
      rfl rfl rfl rfl rfl _ rfl (f p) (hf p)
    refine h1.trans (le_of_eq ?_)
    rw [Fin.sum_univ_eight]
    rfl
  have hint : ∫ p, f p ∂dir2 ≤ ∑ i, c i * ∫ p, g i p ∂dir2 := by
    refine (integral_mono hfi (integrable_finset_sum _ fun i _ => (hgi i).const_mul (c i)) hpt).trans (le_of_eq ?_)
    rw [integral_finset_sum _ fun i _ => (hgi i).const_mul (c i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  refine hint.trans ?_
  rw [Fin.sum_univ_eight]
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  -- the values
  have v0 := bound_par h hν hν' hk hk' hM hkm hkm' (com_fix cPR hP) (com_fix cPR' hP') (pr_mulVec_fix hRp Φ)
  have v1 := bound_low h hν hν' hk hk' hM1 hkm hkm' (by exact_mod_cast hn) (by exact_mod_cast hn')
    (com_fix ((Commute.one_right _).sub_right cPR) hP) (com_fix ((Commute.one_right _).sub_right cPR') hP')
    (Φ := (1 - R) *ᵥ Φ) (by rw [← hRdef, Matrix.mulVec_mulVec, mul_sub, mul_one, hRp.2, sub_self, Matrix.zero_mulVec])
  have v2 := bound_flip h hs hs' hν hν' hk hk' hM hkm hkm' hk1 (com_fix (cPQ _) hP) (com_fix (cPQ' _) hP')
    (pr_mulVec_fix (spinProj_pr (insert s A') (k' + 1)) Φ)
  have g1 : ∀ i, e i = 1 → ∫ p, g i p ∂dir2 = ∫ p, angle (dirVec p.1) (dirVec p.2) *
      quad (X i (dirVec p.1) * Y i (dirVec p.2)) (Θ i) ∂dir2 := fun i hi => by simp only [g, hi, pow_one]
  have v1' : ((k : ℝ) + 1) * ((k' : ℝ) + 1) * ∫ p, g 1 p ∂dir2 ≤
      6 / (m : ℝ) ^ 2 * pairSum (A ∪ A') ((1 - R) *ᵥ Φ) := by rw [g1 1 rfl]; exact v1
  have v2' : ((k : ℝ) + 1) * ((k' : ℝ) + 1) * (∫ p, g 2 p ∂dir2 - ∫ p, g 3 p ∂dir2) ≤
      12 / (m : ℝ) ^ 2 * sqn (Qp *ᵥ Φ) + 8 / (m : ℝ) ^ 3 * pairSum (insert s (A ∪ A')) (Qp *ᵥ Φ) := by
    rw [g1 2 rfl, g1 3 rfl]; exact v2
  have w0 : ∀ Θ' : Cfg V → ℂ, spinProj A k *ᵥ Θ' = Θ' → spinProj A' k' *ᵥ Θ' = Θ' →
      ((k : ℝ) + 1) * ((k' : ℝ) + 1) * ∫ p : Dir × Dir, angle (dirVec p.1) (dirVec p.2) ^ 0 *
        quad (F (dirVec p.1) * F' (dirVec p.2)) Θ' ∂dir2 = sqn Θ' := by
    intro Θ' h1 h2
    simp only [pow_zero, one_mul]
    rw [int_quad F F' (cont_topProj A ν) (cont_topProj A' ν'), mint_top A ν hν k hk, mint_top A' ν' hν' k' hk',
      quad_smul_mul, quad_fix h2, ← one_mul (spinProj A k), quad_fix h1, quad_one]
    field_simp
  have v3 := w0 _ (com_fix (cPQ (k' - 1)) hP) (com_fix (cPQ' (k' - 1)) hP')
  have v4 := w0 Φ hP hP'
  have hc : (insert s A).card = A.card + 1 := Finset.card_insert_of_notMem hs
  have hc' : (insert s A').card = A'.card + 1 := Finset.card_insert_of_notMem hs'
  have mD : mint D = ((((k : ℝ) + 2)⁻¹ : ℝ) : ℂ) • (spinProj A (k + 2) * spinProj (insert s A) (k + 1)) := by
    have := mint_const_mul (spinProj A (k + 2)) (cont_topProj (insert s A) ν)
    refine this.trans ?_
    rw [mint_top (insert s A) ν (by omega) (k + 1) (by omega), mul_smul_comm]
    congr 3
    push_cast; ring
  have mD' : mint D' = ((((k' : ℝ) + 2)⁻¹ : ℝ) : ℂ) • (spinProj A' (k' + 2) * spinProj (insert s A') (k' + 1)) := by
    have := mint_const_mul (spinProj A' (k' + 2)) (cont_topProj (insert s A') ν')
    refine this.trans ?_
    rw [mint_top (insert s A') ν' (by omega) (k' + 1) (by omega), mul_smul_comm]
    congr 3
    push_cast; ring
  have v5 : ((k : ℝ) + 2) * ((k' : ℝ) + 1) * ∫ p : Dir × Dir, angle (dirVec p.1) (dirVec p.2) ^ 0 *
      quad (D (dirVec p.1) * F' (dirVec p.2)) Ψ ∂dir2 =
      quad (spinProj A (k + 2) * spinProj (insert s A) (k + 1) * spinProj A' k') Ψ := by
    simp only [pow_zero, one_mul]
    rw [int_quad D F' (hXc 6) (cont_topProj A' ν'), mD, mint_top A' ν' hν' k' hk', quad_smul_mul]
    field_simp
  have v6 : ((k' : ℝ) + 2) * ((k : ℝ) + 1) * ∫ p : Dir × Dir, angle (dirVec p.1) (dirVec p.2) ^ 0 *
      quad (F (dirVec p.1) * D' (dirVec p.2)) Ψ ∂dir2 =
      quad (spinProj A k * (spinProj A' (k' + 2) * spinProj (insert s A') (k' + 1))) Ψ := by
    simp only [pow_zero, one_mul]
    rw [int_quad F D' (cont_topProj A ν) (hYc 7), mD', mint_top A ν hν k hk, quad_smul_mul]
    field_simp
  -- nonnegativity of the two last ones
  have n5 : 0 ≤ quad (spinProj A (k + 2) * spinProj (insert s A) (k + 1) * spinProj A' k') Ψ := by
    have hd' : Disjoint (insert s A) A' := Finset.disjoint_insert_left.2 ⟨hs', h⟩
    refine (((spinProj_pr _ _).mul (spinProj_pr _ _) (com_spinProj_insert A (Finset.subset_insert s A) _ _)).mul
      (spinProj_pr _ _) (Commute.mul_left ?_ ?_)).nonneg Ψ
    · exact com_spinProj (com_totSq fun b => (com_spinProj (com_totSq fun a => (spinA_commute_of_disjoint h a b).symm) _).symm) _
    · exact com_spinProj (com_totSq fun b => (com_spinProj (com_totSq fun a => (spinA_commute_of_disjoint hd' a b).symm) _).symm) _
  have n6 : 0 ≤ quad (spinProj A k * (spinProj A' (k' + 2) * spinProj (insert s A') (k' + 1))) Ψ := by
    refine ((spinProj_pr _ _).mul ((spinProj_pr _ _).mul (spinProj_pr _ _)
      (com_spinProj_insert A' (Finset.subset_insert s A') _ _)) (Commute.mul_right ?_ (cPQ _))).nonneg Ψ
    exact com_spinProj (com_totSq fun b => (com_spinProj (com_totSq fun a => (spinA_commute_of_disjoint h a b).symm) _).symm) _
  -- the estimates of the vectors
  have x0 : sqn (R *ᵥ Φ) ≤ sqn Φ := by rw [← hRp.quad_eq]; exact hRp.quad_le Φ
  have x2 : sqn (Qp *ᵥ Φ) ≤ sqn Φ := by
    have := (spinProj_pr (insert s A') (k' + 1))
    rw [← this.quad_eq]; exact this.quad_le Φ
  have x1 : pairSum (A ∪ A') ((1 - R) *ᵥ Φ) ≤ pairSum (insert s (A ∪ A')) Φ :=
    (pairSum_pr_le hRp.compl ((Commute.one_left _).sub_left (com_self _ _)) Φ).trans
      (pairSum_mono (Finset.subset_insert _ _) Φ)
  have x3 : pairSum (insert s (A ∪ A')) (Qp *ᵥ Φ) ≤ pairSum (insert s (A ∪ A')) Φ :=
    pairSum_pr_le (spinProj_pr _ _) (com_sub (Finset.insert_subset_insert s Finset.subset_union_right) _) Φ
  exact fibre_real hM hkm hkm' v0 v1' v2' v3 v4 v5 v6 n5 n6 x0 x2 x1 x3
end fibre

/-! ### The sum over the spins -/

private lemma low_sum (A : Finset V) (s : V) (hs : s ∉ A) (J : Finset ℕ) (g : ℕ → ℕ)
    (hinj : ∀ a ∈ J, ∀ b ∈ J, g a = g b → a = b) (hmem : ∀ a ∈ J, g a ≤ A.card) (Ψ : Cfg V → ℂ) :
    ∑ a ∈ J, quad (spinProj A (g a + 1) * spinProj (insert s A) (g a)) Ψ ≤ 4 / (A.card : ℝ) * ∑ q ∈ A, pairE s q Ψ := by
  have h1 : ∑ a ∈ J, quad (spinProj A (g a + 1) * spinProj (insert s A) (g a)) Ψ =
      ∑ i ∈ J.image g, quad (spinProj A (i + 1) * spinProj (insert s A) i) Ψ :=
    (Finset.sum_image (f := fun i => quad (spinProj A (i + 1) * spinProj (insert s A) i) Ψ)
      fun a ha b hb hab => hinj a ha b hb hab).symm
  rw [h1]
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => ?_).trans (spin_lowered A s hs Ψ)
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (hmem a ha))
  · exact ((spinProj_pr _ _).mul (spinProj_pr _ _) (com_spinProj_insert A (Finset.subset_insert s A) _ _)).nonneg Ψ

/-- The numbers of flipped sites. -/
private def few (A : Finset V) : Finset ℕ := (Finset.range (A.card / 2 + 1)).filter fun ν => 4 * ν ≤ A.card

private lemma sum_few (A : Finset V) (L : Op V) (hL : Commute (totSq A) L) (h0 : ∀ Φ : Cfg V → ℂ, 0 ≤ quad L Φ)
    (Ψ : Cfg V → ℂ) : ∑ ν ∈ few A, quad L (spinProj A (A.card - 2 * ν) *ᵥ Ψ) ≤ quad L Ψ := by
  rw [← sum_spin A L hL Ψ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => h0 _

private lemma sum_few_two (A A' : Finset V) (L : Op V) (hL : Commute (totSq A) L) (hL' : Commute (totSq A') L)
    (h0 : ∀ Φ : Cfg V → ℂ, 0 ≤ quad L Φ) (Ψ : Cfg V → ℂ) :
    ∑ ν ∈ few A, ∑ ν' ∈ few A', quad L ((spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) *ᵥ Ψ) ≤ quad L Ψ := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun ν' _ => ?_).trans (sum_few A' L hL' h0 Ψ)
  simp only [← Matrix.mulVec_mulVec]
  exact sum_few A L hL h0 _

private lemma sum_labels (A : Finset V) (f : Finset V → ℝ) (hf : ∀ B, ¬ (B ⊆ A ∧ 4 * B.card ≤ A.card) → f B = 0) :
    ∑ B, f B = ∑ ν ∈ few A, ∑ B ∈ A.powersetCard ν, f B := by
  have h1 : ∑ B, f B = ∑ B ∈ A.powerset, f B := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun B _ hB => hf B fun h => hB (Finset.mem_powerset.2 h.1)
  rw [h1, Finset.sum_powerset]
  symm
  refine Finset.sum_subset ?_ fun ν hν hn => ?_
  · intro ν hν
    have := Finset.mem_range.1 (Finset.mem_filter.1 hν).1
    exact Finset.mem_range.2 (by omega)
  · refine Finset.sum_eq_zero fun B hB => hf B fun h => hn ?_
    have hc := (Finset.mem_powersetCard.1 hB).2
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by rw [← hc]; exact h.2⟩

private lemma sum_bounds {A A' : Finset V} (h : Disjoint A A') {s : V} (hs : s ∉ A) (hs' : s ∉ A') {m : ℕ} (hm : 4 ≤ m)
    (hn : m ≤ A.card) (hn' : m ≤ A'.card) {κ : ℝ} (Ψ : Cfg V → ℂ) :
    ∑ ν ∈ few A, ∑ ν' ∈ few A', (1424 / (m : ℝ) ^ 2 *
        sqn ((spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) *ᵥ Ψ) +
      (192 * κ ^ 2 / (m : ℝ) ^ 2 + 256 / (m : ℝ) ^ 3) *
        pairSum (insert s (A ∪ A')) ((spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) *ᵥ Ψ) +
      32 * κ ^ 2 * sqn (spinProj (insert s A') (A'.card - 2 * ν' - 1) *ᵥ
        ((spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) *ᵥ Ψ)) +
      8 / (m : ℝ) * quad (spinProj A (A.card - 2 * ν + 2) * spinProj (insert s A) (A.card - 2 * ν + 1) *
        spinProj A' (A'.card - 2 * ν')) Ψ +
      8 / (m : ℝ) * quad (spinProj A (A.card - 2 * ν) * (spinProj A' (A'.card - 2 * ν' + 2) *
        spinProj (insert s A') (A'.card - 2 * ν' + 1))) Ψ) ≤
    1424 * ((κ ^ 2 + 1 / m) * ((∑ q ∈ A ∪ A', pairE s q Ψ) / m + pairSum (insert s (A ∪ A')) Ψ / (m : ℝ) ^ 2) +
        sqn Ψ / (m : ℝ) ^ 2) := by
  have hM : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd : Disjoint A (insert s A') := Finset.disjoint_insert_right.2 ⟨hs, h⟩
  have hd' : Disjoint (insert s A) A' := Finset.disjoint_insert_left.2 ⟨hs', h⟩
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- the norm
  have t1 : ∑ ν ∈ few A, ∑ ν' ∈ few A', sqn ((spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) *ᵥ Ψ) ≤ sqn Ψ := by
    have := sum_few_two A A' 1 (Commute.one_right _) (Commute.one_right _) (fun Φ => by rw [quad_one]; exact sqn_nonneg Φ) Ψ
    simpa only [quad_one] using this
  -- the singlets
  have t2 : ∑ ν ∈ few A, ∑ ν' ∈ few A', pairSum (insert s (A ∪ A'))
      ((spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) *ᵥ Ψ) ≤ pairSum (insert s (A ∪ A')) Ψ := by
    set T := insert s (A ∪ A') with hT
    have hA : A ⊆ T := Finset.subset_union_left.trans (Finset.subset_insert _ _)
    have hA' : A' ⊆ T := Finset.subset_union_right.trans (Finset.subset_insert _ _)
    have hq : ∀ Φ : Cfg V → ℂ, quad ((((T.card : ℝ) * (T.card + 2) / 4 : ℝ) : ℂ) • (1 : Op V) - totSq T) Φ = pairSum T Φ :=
      fun Φ => by rw [quad_sub, quad_smul, quad_one, pairSum_eq]
    have hc : ∀ C, C ⊆ T → Commute (totSq C) ((((T.card : ℝ) * (T.card + 2) / 4 : ℝ) : ℂ) • (1 : Op V) - totSq T) := fun C hC =>
      ((Commute.one_right _).smul_right _).sub_right (com_totSq fun a => totSq_commute_of_subset hC a)
    have := sum_few_two A A' _ (hc A hA) (hc A' hA') (fun Φ => by rw [hq]; exact pairSum_nonneg _ _) Ψ
    simpa only [hq] using this
  -- the lowered spins
  have hmem : ∀ (C : Finset V) (ν : ℕ), ν ∈ few C → 4 * ν ≤ C.card := fun C ν hν => (Finset.mem_filter.1 hν).2
  have low : ∀ C : Finset V, 0 ≤ ∑ q ∈ C, pairE s q Ψ := fun C =>
    Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun τ _ => by positivity
  have hdiv : ∀ C : Finset V, m ≤ C.card → 4 / (C.card : ℝ) * ∑ q ∈ C, pairE s q Ψ ≤ 4 / (m : ℝ) * ∑ q ∈ C, pairE s q Ψ :=
    fun C hC => mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hM (by exact_mod_cast hC)) (low C)
  have t3 : ∑ ν ∈ few A, ∑ ν' ∈ few A', sqn (spinProj (insert s A') (A'.card - 2 * ν' - 1) *ᵥ
        ((spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) *ᵥ Ψ)) ≤ 4 / (m : ℝ) * ∑ q ∈ A', pairE s q Ψ := by
    refine le_trans ?_ (hdiv A' hn')
    refine le_trans ?_ (low_sum A' s hs' (few A') (fun ν' => A'.card - 2 * ν' - 1) (fun a ha b hb hab => by
      have := hmem A' a ha
      have := hmem A' b hb
      omega) (fun a _ => by omega) Ψ)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ν' hν' => ?_
    have h4 := hmem A' ν' hν'
    have e1 : ∀ ν, sqn (spinProj (insert s A') (A'.card - 2 * ν' - 1) *ᵥ
        ((spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) *ᵥ Ψ)) =
        quad 1 (spinProj A (A.card - 2 * ν) *ᵥ (spinProj A' (A'.card - 2 * ν') * spinProj (insert s A') (A'.card - 2 * ν' - 1)) *ᵥ Ψ) := by
      intro ν
      have c1 : Commute (spinProj A (A.card - 2 * ν)) (spinProj (insert s A') (A'.card - 2 * ν' - 1)) :=
        com_spinProj (com_totSq fun b => (com_spinProj (com_totSq fun a => (spinA_commute_of_disjoint hd a b).symm) _).symm) _
      have c2 := com_spinProj_insert A' (Finset.subset_insert s A') (A'.card - 2 * ν') (A'.card - 2 * ν' - 1)
      rw [quad_one, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← mul_assoc, ← c1.eq, mul_assoc, c2.eq]
    simp only [e1]
    refine (sum_few A 1 (Commute.one_right _) (fun Φ => by rw [quad_one]; exact sqn_nonneg Φ) _).trans (le_of_eq ?_)
    rw [quad_one, show A'.card - 2 * ν' - 1 + 1 = A'.card - 2 * ν' by omega]
    exact (((spinProj_pr _ _).mul (spinProj_pr _ _)
      (com_spinProj_insert A' (Finset.subset_insert s A') _ _)).quad_eq Ψ).symm
  have up : ∀ (C C' : Finset V), s ∉ C → Disjoint (insert s C) C' → m ≤ C.card →
      ∑ ν ∈ few C, ∑ ν' ∈ few C', quad (spinProj C (C.card - 2 * ν + 2) * spinProj (insert s C) (C.card - 2 * ν + 1) *
        spinProj C' (C'.card - 2 * ν')) Ψ ≤ 4 / (m : ℝ) * ∑ q ∈ C, pairE s q Ψ := by
    intro C C' hsC hdC hmC
    refine le_trans ?_ (hdiv C hmC)
    have b1 : ∀ ν ∈ few C, ∑ ν' ∈ few C', quad (spinProj C (C.card - 2 * ν + 2) * spinProj (insert s C) (C.card - 2 * ν + 1) *
        spinProj C' (C'.card - 2 * ν')) Ψ ≤
        quad (spinProj C (C.card - 2 * ν + 2) * spinProj (insert s C) (C.card - 2 * ν + 1)) Ψ := by
      intro ν _
      set X := spinProj C (C.card - 2 * ν + 2) * spinProj (insert s C) (C.card - 2 * ν + 1) with hX
      have hXp : IsPr X := (spinProj_pr _ _).mul (spinProj_pr _ _) (com_spinProj_insert C (Finset.subset_insert s C) _ _)
      have hXc : Commute (totSq C') X := by
        have hd2 : Disjoint C C' := Finset.disjoint_of_subset_left (Finset.subset_insert s C) hdC
        refine Commute.mul_right ?_ ?_
        · exact (com_totSq fun b => (com_spinProj (com_totSq fun a => (spinA_commute_of_disjoint hd2 a b).symm) _).symm).symm
        · exact (com_totSq fun b => (com_spinProj (com_totSq fun a => (spinA_commute_of_disjoint hdC a b).symm) _).symm).symm
      have e1 : ∀ ν', quad (X * spinProj C' (C'.card - 2 * ν')) Ψ = quad X (spinProj C' (C'.card - 2 * ν') *ᵥ Ψ) := by
        intro ν'
        rw [← quad_conj, (spinProj_pr C' _).1, (spinProj_commute C' _ X hXc).eq, mul_assoc X, (spinProj_pr C' _).2]
      simp only [e1]
      exact sum_few C' X hXc hXp.nonneg Ψ
    refine (Finset.sum_le_sum b1).trans ?_
    have b2 : ∑ ν ∈ few C, quad (spinProj C (C.card - 2 * ν + 2) * spinProj (insert s C) (C.card - 2 * ν + 1)) Ψ =
        ∑ ν ∈ (few C).filter (fun ν => ν ≠ 0),
          quad (spinProj C (C.card - 2 * ν + 1 + 1) * spinProj (insert s C) (C.card - 2 * ν + 1)) Ψ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ν _ => ?_
      by_cases h0 : ν = 0
      · subst h0
        have : spinProj C (C.card - 2 * 0 + 2) = 0 := by
          by_contra hne
          have := ((spinProj_facts C).2.2.1 _ hne).1
          omega
        rw [this, zero_mul, ite_eq_right (by simp)]
        simp [quad]
      · rw [ite_eq_left h0]
    rw [b2]
    refine low_sum C s hsC _ (fun ν => C.card - 2 * ν + 1) (fun a ha b hb hab => ?_) (fun a ha => ?_) Ψ
    · have := hmem C a (Finset.mem_filter.1 ha).1
      have := hmem C b (Finset.mem_filter.1 hb).1
      have hab' : C.card - 2 * a + 1 = C.card - 2 * b + 1 := hab
      omega
    · have := hmem C a (Finset.mem_filter.1 ha).1
      have := (Finset.mem_filter.1 ha).2
      omega
  have t4 := up A A' hs hd' hn
  have t5 : ∑ ν ∈ few A, ∑ ν' ∈ few A', quad (spinProj A (A.card - 2 * ν) * (spinProj A' (A'.card - 2 * ν' + 2) *
        spinProj (insert s A') (A'.card - 2 * ν' + 1))) Ψ ≤ 4 / (m : ℝ) * ∑ q ∈ A', pairE s q Ψ := by
    refine le_trans (le_of_eq ?_) (up A' A hs' hd.symm hn')
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν' _ => Finset.sum_congr rfl fun ν _ => ?_
    refine quad_congr ((Commute.mul_right ?_ ?_ : Commute _ _).eq) Ψ
    · exact com_spinProj (com_totSq fun b => (com_spinProj (com_totSq fun a => (spinA_commute_of_disjoint h a b).symm) _).symm) _
    · exact com_spinProj (com_totSq fun b => (com_spinProj (com_totSq fun a => (spinA_commute_of_disjoint hd a b).symm) _).symm) _
  have hsum : ∑ q ∈ A ∪ A', pairE s q Ψ = ∑ q ∈ A, pairE s q Ψ + ∑ q ∈ A', pairE s q Ψ := Finset.sum_union h
  rw [hsum]
  have l1 := low A
  have l2 := low A'
  have l3 := pairSum_nonneg (insert s (A ∪ A')) Ψ
  have l4 := sqn_nonneg Ψ
  generalize ∑ q ∈ A, pairE s q Ψ = L1 at *
  generalize ∑ q ∈ A', pairE s q Ψ = L2 at *
  generalize pairSum (insert s (A ∪ A')) Ψ = L3 at *
  generalize sqn Ψ = S at *
  generalize (m : ℝ) = M at *
  have u1 := mul_le_mul_of_nonneg_left t1 (show 0 ≤ 1424 / M ^ 2 by positivity)
  have u2 := mul_le_mul_of_nonneg_left t2 (show 0 ≤ 192 * κ ^ 2 / M ^ 2 + 256 / M ^ 3 by positivity)
  have u3 := mul_le_mul_of_nonneg_left t3 (show 0 ≤ 32 * κ ^ 2 by positivity)
  have u4 := mul_le_mul_of_nonneg_left t4 (show 0 ≤ 8 / M by positivity)
  have u5 := mul_le_mul_of_nonneg_left t5 (show 0 ≤ 8 / M by positivity)
  refine (add_le_add (add_le_add (add_le_add (add_le_add u1 u2) u3) u4) u5).trans ?_
  have w : 1424 * ((κ ^ 2 + 1 / M) * ((L1 + L2) / M + L3 / M ^ 2) + S / M ^ 2) -
      (1424 / M ^ 2 * S + (192 * κ ^ 2 / M ^ 2 + 256 / M ^ 3) * L3 + 32 * κ ^ 2 * (4 / M * L2) + 8 / M * (4 / M * L1) +
        8 / M * (4 / M * L2)) =
      1232 * (κ ^ 2 * L3 / M ^ 2) + 1168 * (L3 / M ^ 3) + 1424 * (κ ^ 2 * L1 / M) + 1296 * (κ ^ 2 * L2 / M) +
        1392 * (L1 / M ^ 2) + 1392 * (L2 / M ^ 2) := by
    field_simp
    ring
  have w2 : 0 ≤ 1232 * (κ ^ 2 * L3 / M ^ 2) + 1168 * (L3 / M ^ 3) + 1424 * (κ ^ 2 * L1 / M) + 1296 * (κ ^ 2 * L2 / M) +
        1392 * (L1 / M ^ 2) + 1392 * (L2 / M ^ 2) := by positivity
  linarith

/-- The error of a hop across a wall between two sets of spins with almost the same direction. -/
theorem wall_error (K : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (A A' : Finset V) (s : V) (m : ℕ)
    (κ : ℝ) (Ψ : Cfg V → ℂ), Disjoint A A' → s ∉ A → s ∉ A' → 4 ≤ m → m ≤ A.card → m ≤ A'.card → A.card ≤ K * m →
    A'.card ≤ K * m → 0 < κ → κ ≤ 1 →
    ∫ p : Label V × Label V, (if p.1.2 ⊆ A ∧ p.2.2 ⊆ A' ∧ 4 * p.1.2.card ≤ A.card ∧ 4 * p.2.2.card ≤ A'.card ∧
        angle (dirVec p.1.1) (dirVec p.2.1) ≤ κ ^ 2 then
      partNorm (insert s (A ∪ A')) (wallVec A A' s p.1 p.2) Ψ else 0) ∂(labelMeasure V).prod (labelMeasure V) ≤
      C * ((κ ^ 2 + 1 / m) * ((∑ q ∈ A ∪ A', pairE s q Ψ) / m + pairSum (insert s (A ∪ A')) Ψ / (m : ℝ) ^ 2) +
        sqn Ψ / (m : ℝ) ^ 2) := by
  refine ⟨1424, by norm_num, ?_⟩
  intro V _ _ A A' s m κ Ψ hAA' hs hs' hm hmA hmA' _ _ _ _
  have hE : 0 ≤ 1424 * ((κ ^ 2 + 1 / m) * ((∑ q ∈ A ∪ A', pairE s q Ψ) / m + pairSum (insert s (A ∪ A')) Ψ / (m : ℝ) ^ 2) +
        sqn Ψ / (m : ℝ) ^ 2) := by
    have h1 : 0 ≤ ∑ q ∈ A ∪ A', pairE s q Ψ := Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun τ _ => by positivity
    have h2 := pairSum_nonneg (insert s (A ∪ A')) Ψ
    have h3 := sqn_nonneg Ψ
    positivity
  refine labels_le hE fun hi => ?_
  let f : Finset V → Finset V → Dir × Dir → ℝ := fun B B' p =>
    if B ⊆ A ∧ B' ⊆ A' ∧ 4 * B.card ≤ A.card ∧ 4 * B'.card ≤ A'.card ∧ angle (dirVec p.1) (dirVec p.2) ≤ κ ^ 2 then
      partNorm (insert s (A ∪ A')) (wallVec A A' s (p.1, B) (p.2, B')) Ψ else 0
  have hfi : ∀ B B', Integrable (f B B') dir2 := hi
  change ∫ p, ∑ B, ∑ B', f B B' p ∂dir2 ≤ _
  have hsplit : ∀ p, ∑ B, ∑ B', f B B' p =
      ∑ ν ∈ few A, ∑ ν' ∈ few A', ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', f B B' p := by
    intro p
    rw [sum_labels A _ fun B hB => Finset.sum_eq_zero fun B' _ => ite_eq_right fun hh => hB ⟨hh.1, hh.2.2.1⟩]
    refine Finset.sum_congr rfl fun ν _ => ?_
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun B _ => ?_
    exact sum_labels A' _ fun B' hB' => ite_eq_right fun hh => hB' ⟨hh.2.1, hh.2.2.2.1⟩
  simp only [hsplit]
  have hgi : ∀ ν ν', Integrable (fun p => ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', f B B' p) dir2 := fun ν ν' =>
    integrable_finset_sum _ fun B _ => integrable_finset_sum _ fun B' _ => hfi B B'
  have hI : ∫ p, ∑ ν ∈ few A, ∑ ν' ∈ few A', ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', f B B' p ∂dir2 =
      ∑ ν ∈ few A, ∑ ν' ∈ few A', ∫ p, ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', f B B' p ∂dir2 := by
    rw [integral_finset_sum _ fun ν _ => integrable_finset_sum _ fun ν' _ => hgi ν ν']
    exact Finset.sum_congr rfl fun ν _ => integral_finset_sum _ fun ν' _ => hgi ν ν'
  rw [hI]
  refine le_trans (Finset.sum_le_sum fun ν hν => Finset.sum_le_sum fun ν' hν' => ?_)
    (sum_bounds hAA' hs hs' hm hmA hmA' (κ := κ) Ψ)
  have h4 : 4 * ν ≤ A.card := (Finset.mem_filter.1 hν).2
  have h4' : 4 * ν' ≤ A'.card := (Finset.mem_filter.1 hν').2
  have hk : (m : ℝ) / 2 ≤ ((A.card - 2 * ν : ℕ) : ℝ) := by
    have : (m : ℝ) ≤ 2 * ((A.card - 2 * ν : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * (A.card - 2 * ν))
    linarith
  have hk' : (m : ℝ) / 2 ≤ ((A'.card - 2 * ν' : ℕ) : ℝ) := by
    have : (m : ℝ) ≤ 2 * ((A'.card - 2 * ν' : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * (A'.card - 2 * ν'))
    linarith
  refine fibre_bound hAA' hs hs' (by omega) (by omega) rfl rfl Ψ (by omega) hk hk' hmA hmA' (by omega) (hgi ν ν') fun p => ?_
  split_ifs with ht
  · refine Finset.sum_le_sum fun B hB => Finset.sum_le_sum fun B' hB' => ?_
    obtain ⟨hB1, hB2⟩ := Finset.mem_powersetCard.1 hB
    obtain ⟨hB1', hB2'⟩ := Finset.mem_powersetCard.1 hB'
    have hf : f B B' p = partNorm (insert s (A ∪ A')) (wallVec A A' s (p.1, B) (p.2, B')) Ψ :=
      ite_eq_left ⟨hB1, hB1', by rw [hB2]; exact h4, by rw [hB2']; exact h4', ht⟩
    rw [hf, wallVec_decomposition A A' s (p.1, B) (p.2, B') hs hs' hB1 hB1' (by simp only [hB2]; omega)
      (by simp only [hB2']; omega)]
    exact wall_partNorm_four_le _ _ _ _ _ Ψ
  · refine le_of_eq (Finset.sum_eq_zero fun B _ => Finset.sum_eq_zero fun B' _ => ite_eq_right fun hh => ht hh.2.2.2.2)

end HubbardDoping.Spin
