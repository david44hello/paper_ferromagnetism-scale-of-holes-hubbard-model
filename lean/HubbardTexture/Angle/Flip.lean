-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Angle.OneCell
public import HubbardTexture.Angle.Frames
import all HubbardTexture.Angle.Frames
import all HubbardDoping.Spin.Wall

/-! # A flipped spin next to a cell -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin
open MeasureTheory Classical
open scoped ComplexConjugate Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-- With `ν` flipped sites the spin of `A` is at least `(j+1)/2`. If the spin of `A ∪ {s}` is `j/2`, it is equal to
`(j+1)/2`. -/
private lemma down_only (A : Finset V) (s : V) (hs : s ∉ A) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) (ν j : ℕ)
    (hj : j + 1 + 2 * ν = A.card) :
    spinProj (insert s A) j * weightProj A χ ν = spinProj (insert s A) j * (spinProj A (j + 1) * weightProj A χ ν) := by
  obtain ⟨_, _, _, hsum⟩ := spinProj_facts A
  have hc := fun i => com_spinProj_insert A (Finset.subset_insert s A) i j
  set X := spinProj (insert s A) j * weightProj A χ ν with hX
  have h0 : ∀ i, i ≠ j + 1 → spinProj A i * X = 0 := by
    intro i h1
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · rw [hX, ← mul_assoc, (hc i).eq, mul_assoc, low_weight A hχ (by omega), mul_zero]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h4 := (spinProj_facts (insert s A)).2.1
      rw [hX, ← mul_assoc, spinProj_split A s hs i', add_mul, mul_assoc, mul_assoc _ (spinProj (insert s A) i'),
        h4 _ _ (by omega), h4 _ _ (by omega)]
      simp
  have h1 : X = ∑ μ ∈ Finset.range (A.card / 2 + 1), spinProj A (A.card - 2 * μ) * X := by
    rw [← Finset.sum_mul, hsum, one_mul]
  rw [Finset.sum_eq_single ν (fun μ hμ hne => h0 _ (by have := Finset.mem_range.1 hμ; omega))
    (fun hn => absurd (Finset.mem_range.2 (by omega)) hn), show A.card - 2 * ν = j + 1 by omega] at h1
  rw [h1, hX, ← mul_assoc, (hc (j + 1)).eq, mul_assoc]

/-- `(√(j+1) - √(j+2))² ≤ 1 / (j+1)`. -/
private lemma sqrt_gap_one (j : ℕ) : (Real.sqrt ((j : ℝ) + 1) - Real.sqrt ((j : ℝ) + 2)) ^ 2 ≤ 1 / ((j : ℝ) + 1) := by
  have h0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h1 := Real.sq_sqrt h0.le
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ (j : ℝ) + 2 by positivity)
  have p1 := Real.sqrt_pos.2 h0
  have h3 : Real.sqrt ((j : ℝ) + 1) ≤ Real.sqrt ((j : ℝ) + 2) := Real.sqrt_le_sqrt (by linarith)
  set a := Real.sqrt ((j : ℝ) + 2)
  set b := Real.sqrt ((j : ℝ) + 1)
  have h4 : (a - b) * (a + b) = 1 := by ring_nf; linarith
  have h5 : (a - b) * b ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 h3) (h3.trans' p1.le)]
  have h6 : 0 ≤ (a - b) * b := mul_nonneg (sub_nonneg.2 h3) p1.le
  rw [le_div_iff₀ h0, ← h1]
  calc (b - a) ^ 2 * b ^ 2 = ((a - b) * b) ^ 2 := by ring
    _ ≤ 1 := by nlinarith

/-- The projection onto the opposite direction, as an operator that is continuous in `χ`. -/
private def topFlip (A : Finset V) (s : V) (ν : ℕ) (χ : Fin 2 → ℂ) : Op V :=
  ((1 / 2 : ℝ) : ℂ) • topProj A χ ν - ∑ a, spinA {s} a * ((nvec χ a : ℂ) • topProj A χ ν)

private lemma cont_topFlip (A : Finset V) (s : V) (ν : ℕ) : Continuous (topFlip A s ν) := by
  unfold topFlip
  refine (cont_smulM continuous_const (cont_topProj A ν)).sub (continuous_finsetSum _ fun a _ => ?_)
  exact continuous_const.mul (cont_smulM (cont_nvecC a) (cont_topProj A ν))

private lemma com_spin_top (A : Finset V) (s : V) (hs : s ∉ A) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) (ν : ℕ) (a : Fin 3) :
    Commute (spinA {s} a) (topProj A χ ν) :=
  com_topProj (fun b => (spinA_commute_of_disjoint (Finset.disjoint_singleton_right.2 hs) b a).symm) hχ ν

private lemma topFlip_eq (A : Finset V) (s : V) (hs : s ∉ A) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) (ν : ℕ) :
    topFlip A s ν χ = topProj A χ ν * siteOp s (Matrix.vecMulVec (perp χ) (star (perp χ))) := by
  have h1 : siteOp s (Matrix.vecMulVec (perp χ) (star (perp χ))) =
      (1 / 2 : ℂ) • (1 : Op V) - ∑ a, (nvec χ a : ℂ) • spinA {s} a := by
    have h2 := congrArg (siteOp s) (dir_add_perp hχ)
    rw [siteOp_add', siteOp_one', site_dir s hχ] at h2
    rw [eq_sub_of_add_eq' h2]
    module
  rw [h1, mul_sub, mul_smul_comm, mul_one, Finset.mul_sum, topFlip]
  congr 1
  · norm_num
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_smul_comm, mul_smul_comm, (com_spin_top A s hs hχ ν a).eq]

/-- The integral of the projection onto a flipped spin at `s`, on a state with total spin `(k+1)/2` of `A ∪ {s}`. -/
private lemma int_topFlip (A : Finset V) (s : V) (hs : s ∉ A) (ν k : ℕ) (hk : k + 2 * ν = A.card) {Φ : Cfg V → ℂ}
    (hΦ : spinProj (insert s A) (k + 1) *ᵥ Φ = Φ) :
    ∫ z, quad (topFlip A s ν (dirVec z)) Φ ∂dirMeasure =
      1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) * quad (spinProj A k) Φ := by
  have c1 := cont_topProj A ν
  have c2 : ∀ a, Continuous fun χ : Fin 2 → ℂ => (nvec χ a : ℂ) • topProj A χ ν := fun a => cont_smulM (cont_nvecC a) c1
  have c3 : ∀ a, Continuous fun χ : Fin 2 → ℂ => spinA {s} a * ((nvec χ a : ℂ) • topProj A χ ν) := fun a =>
    continuous_const.mul (c2 a)
  have i1 : Integrable (fun z : Dir => quad (topProj A (dirVec z) ν) Φ) dirMeasure := integrable_dir (cont_quad c1 Φ)
  have i3 : ∀ a, Integrable (fun z : Dir => quad (spinA {s} a * ((nvec (dirVec z) a : ℂ) • topProj A (dirVec z) ν)) Φ)
      dirMeasure := fun a => integrable_dir (cont_quad (c3 a) Φ)
  simp only [topFlip, quad_sub, quad_smul, quad_sum]
  rw [integral_sub (i1.const_mul _) (integrable_finsetSum _ fun a _ => i3 a), integral_const_mul,
    integral_finsetSum _ fun a _ => i3 a, int_dir (M := fun χ => topProj A χ ν) c1, mint_top A ν (by omega) k (by omega),
    quad_smul]
  have e1 : ∀ a, ∫ z, quad (spinA {s} a * ((nvec (dirVec z) a : ℂ) • topProj A (dirVec z) ν)) Φ ∂dirMeasure =
      (((k : ℝ) + 1) * ((k : ℝ) / 2 + 1))⁻¹ * quad (spinA {s} a * spinA A a * spinProj A k) Φ := by
    intro a
    rw [int_dir (M := fun χ => spinA {s} a * ((nvec χ a : ℂ) • topProj A χ ν)) (c3 a), mint_const_mul _ (c2 a),
      mint_top_one A ν (by omega) k (by omega) a, mul_smul_comm, quad_smul, mul_assoc]
  rw [Finset.sum_congr rfl fun a _ => e1 a, ← Finset.mul_sum, ← quad_sum, ← Finset.sum_mul]
  -- the product of the two spins is fixed by the total spins
  have e2 : quad ((∑ a, spinA {s} a * spinA A a) * spinProj A k) Φ = (k : ℝ) / 4 * quad (spinProj A k) Φ := by
    have hX : (∑ a, spinA {s} a * spinA A a) = ((1 / 2 : ℝ) : ℂ) • totSq (insert s A) - ((1 / 2 : ℝ) : ℂ) • totSq A -
        ((3 / 8 : ℝ) : ℂ) • (1 : Op V) := by
      rw [totSq_insert A s hs, spinDot]
      push_cast
      module
    have h1 : quad (totSq (insert s A) * spinProj A k) Φ =
        (((k + 1 : ℕ) : ℝ) / 2 * (((k + 1 : ℕ) : ℝ) / 2 + 1)) * quad (spinProj A k) Φ :=
      quad_left_eig (totSq_isSelfAdjoint _).star_eq (totSq_eig hΦ) _
    have h2 : quad (totSq A * spinProj A k) Φ = ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)) * quad (spinProj A k) Φ := by
      rw [((spinProj_facts A).1 k).2.2, quad_smul]
    rw [hX, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, quad_sub, quad_sub, quad_smul,
      quad_smul, quad_smul, h1, h2]
    push_cast
    ring
  rw [e2]
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  field_simp
  ring

/-- The sum over the sets of `ν` flipped sites, for one direction. -/
private lemma flip_sum (A : Finset V) (s : V) (hs : s ∉ A) (ν j : ℕ) (hj : j + 1 + 2 * ν = A.card) (z : Dir)
    (Ψ : Cfg V → ℂ) :
    ∑ B ∈ A.powersetCard ν, partNorm (insert s A)
      (fun σ => cellVec (insert s A) (z, insert s B) σ - flippedVec A s (z, B) σ) Ψ ≤
      2 / ((j : ℝ) + 1) * quad (topProj A (dirVec z) ν) (spinProj (insert s A) j *ᵥ Ψ) +
        2 * ((j : ℝ) + 2) * quad (topFlip A s ν (dirVec z)) (spinProj (insert s A) (j + 2) *ᵥ Ψ) := by
  have hχ : ip (dirVec z) (dirVec z) = 1 := dirVec_unit z
  rw [topFlip_eq A s hs hχ ν]
  have hdown := down_only A s hs hχ ν j hj
  have hsplit := spinProj_split A s hs j
  set χ := dirVec z with hχd
  set Qm := spinProj (insert s A) j with hQm
  set Qp := spinProj (insert s A) (j + 2) with hQp
  set P := spinProj A (j + 1) with hP
  set d := siteOp s (Matrix.vecMulVec (perp χ) (star (perp χ))) with hd
  set W := weightProj A χ ν with hW
  set a := Real.sqrt ((j : ℝ) + 1)
  set b := Real.sqrt ((j : ℝ) + 2)
  have hcard : (insert s A).card = A.card + 1 := Finset.card_insert_of_notMem hs
  have hsub : A ⊆ insert s A := Finset.subset_insert s A
  have hSP : Supp (insert s A) P := (supp_spinProj A (j + 1)).mono hsub
  have hSQ : Supp (insert s A) Qm := supp_spinProj (insert s A) j
  set M : Op V := (a : ℂ) • Qm - (b : ℂ) • P with hM
  have hSM : Supp (insert s A) M := fun σ τ h => by
    simp only [hM, Matrix.smul_apply, Matrix.sub_apply, hSP σ τ h, hSQ σ τ h, sub_zero, smul_zero]
  have hvec : ∀ B ∈ A.powersetCard ν, (fun σ => cellVec (insert s A) (z, insert s B) σ - flippedVec A s (z, B) σ) =
      M *ᵥ withSpin A s χ (perp χ) B := by
    intro B hB
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 hB
    have hsB : s ∉ B := fun h => hs (h1 h)
    have e1 : cellVec (insert s A) (z, insert s B) = (a : ℂ) • (Qm *ᵥ withSpin A s χ (perp χ) B) := by
      rw [cellVec_eq (insert s A) z (insert s B) (Finset.insert_subset_insert s h1) j
        (by rw [Finset.card_insert_of_notMem hsB]; omega), prodVec_insert_flipped A s hs _ B]
    have e2 : flippedVec A s (z, B) = (b : ℂ) • (P *ᵥ withSpin A s χ (perp χ) B) := by
      rw [flippedVec_eq hs z B h1 (j + 1) (by omega)]
      congr 3
      push_cast
      ring
    funext σ
    rw [e1, e2, hM, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    rfl
  have hdW : Commute d W := com_weightProj (fun a => siteOp_comm_spinA hs _ a) hχ ν
  have hWp : IsPr W := ⟨(weightProj_facts A χ hχ ν).1.star_eq, (weightProj_facts A χ hχ ν).2.1⟩
  have hdp : IsPr d := dir_pr s (perp_unit' hχ)
  have hT : IsPr (W * d) := hWp.mul hdp hdW.symm
  have hPp : IsPr P := spinProj_pr A (j + 1)
  have hPW : Commute P W := spinProj_commute A (j + 1) _ (weightProj_facts A χ hχ ν).2.2.2
  have hPd : Commute P d := (com_out_spinProj A (j + 1) s hs _).symm
  have hkn : A.card - 2 * ν = j + 1 := by omega
  have htop : topProj A χ ν = P * W := by rw [topProj, hkn]
  have hPT : Commute P (W * d) := hPW.mul_right hPd
  -- on the vectors with `ν` flipped sites `M` is `N P`
  set N : Op V := ((a - b : ℝ) : ℂ) • Qm + ((-b : ℝ) : ℂ) • Qp with hN
  have hPm : Commute P Qm := com_spinProj_insert A hsub (j + 1) j
  have hPq : Commute P Qp := com_spinProj_insert A hsub (j + 1) (j + 2)
  have hMW : M * W = N * P * W := by
    have h1 : P * W = Qp * (P * W) + Qm * (P * W) := by
      conv_lhs => rw [hsplit]
      rw [hPq.eq, hPm.eq, add_mul, mul_assoc, mul_assoc]
    have h2 : M * W = (a : ℂ) • (Qm * (P * W)) - (b : ℂ) • (Qp * (P * W) + Qm * (P * W)) := by
      rw [← h1, hM, sub_mul, smul_mul_assoc, smul_mul_assoc, hdown]
    rw [h2, hN, mul_assoc, add_mul, smul_mul_assoc, smul_mul_assoc]
    push_cast
    module
  have hMT : M * (W * d) * star M = N * (topProj A χ ν * d) * star N := by
    have h1 : M * (W * d) = N * (P * (W * d)) := by rw [← mul_assoc, hMW]; simp only [mul_assoc]
    calc M * (W * d) * star M = (M * (W * d)) * star (M * (W * d)) := by
          conv_lhs => rw [← hT.2]
          rw [star_mul, hT.1]
          simp only [mul_assoc]
      _ = N * ((P * (W * d)) * star (P * (W * d))) * star N := by rw [h1, star_mul N]; simp only [mul_assoc]
      _ = N * (P * (W * d)) * star N := by
          have h2 := hPp.mul hT hPT
          rw [h2.1, h2.2]
      _ = _ := by rw [htop]; simp only [mul_assoc]
  have hFd : Commute d (topProj A χ ν) := com_topProj (fun a => siteOp_comm_spinA hs _ a) hχ ν
  have hFp : IsPr (topProj A χ ν) := topProj_pr A hχ (by omega)
  have hFdp : IsPr (topProj A χ ν * d) := hFp.mul hdp hFd.symm
  rw [Finset.sum_congr rfl fun B hB => by rw [hvec B hB], frame_one hs hSM χ (perp χ) ν Ψ, hMT]
  refine (quad_comb hFdp Qm Qp (a - b) (-b) Ψ).trans ?_
  have e : ∀ K : Op V, IsPr K → quad (K * (topProj A χ ν * d) * star K) Ψ = quad (topProj A χ ν * d) (K *ᵥ Ψ) :=
    fun K hK => by
      have := quad_conj (star K) (topProj A χ ν * d) Ψ
      rw [star_star, hK.1] at this
      rw [hK.1]
      exact this
  rw [e Qm (spinProj_pr _ _), e Qp (spinProj_pr _ _)]
  have hb : (-b) ^ 2 = (j : ℝ) + 2 := by rw [neg_sq]; exact Real.sq_sqrt (by positivity)
  have hc : (a - b) ^ 2 ≤ 1 / ((j : ℝ) + 1) := sqrt_gap_one j
  rw [hb]
  refine add_le_add ?_ le_rfl
  calc 2 * (a - b) ^ 2 * quad (topProj A χ ν * d) (Qm *ᵥ Ψ) ≤ 2 * (a - b) ^ 2 * quad (topProj A χ ν) (Qm *ᵥ Ψ) :=
        mul_le_mul_of_nonneg_left (hFp.mul_le hdp hFd.symm _) (by positivity)
    _ ≤ 2 * (1 / ((j : ℝ) + 1)) * quad (topProj A χ ν) (Qm *ᵥ Ψ) :=
        mul_le_mul_of_nonneg_right (by linarith) (hFp.nonneg _)
    _ = _ := by ring

/-- The integral over the direction for `ν` flipped sites. -/
private lemma flip_integral_dir (A : Finset V) (s : V) (hs : s ∉ A) (ν j : ℕ) (hj : j + 1 + 2 * ν = A.card)
    (Ψ : Cfg V → ℂ) :
    ∫ z, (2 / ((j : ℝ) + 1) * quad (topProj A (dirVec z) ν) (spinProj (insert s A) j *ᵥ Ψ) +
        2 * ((j : ℝ) + 2) * quad (topFlip A s ν (dirVec z)) (spinProj (insert s A) (j + 2) *ᵥ Ψ)) ∂dirMeasure ≤
      4 / ((j : ℝ) + 1) * quad (spinProj A (j + 1)) Ψ := by
  have c1 := cont_topProj A ν
  have c2 := cont_topFlip A s ν
  have i1 : Integrable (fun z : Dir => quad (topProj A (dirVec z) ν) (spinProj (insert s A) j *ᵥ Ψ)) dirMeasure :=
    integrable_dir (cont_quad c1 _)
  have i2 : Integrable (fun z : Dir => quad (topFlip A s ν (dirVec z)) (spinProj (insert s A) (j + 2) *ᵥ Ψ)) dirMeasure :=
    integrable_dir (cont_quad c2 _)
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    int_dir (M := fun χ => topProj A χ ν) c1, mint_top A ν (by omega) (j + 1) (by omega), quad_smul,
    int_topFlip A s hs ν (j + 1) hj (pr_mulVec_fix (spinProj_pr (insert s A) (j + 1 + 1)) Ψ)]
  have hle : ∀ i, quad (spinProj A (j + 1)) (spinProj (insert s A) i *ᵥ Ψ) ≤ quad (spinProj A (j + 1)) Ψ := by
    intro i
    have hc := com_spinProj_insert A (Finset.subset_insert s A) (j + 1) i
    obtain ⟨q1, q2⟩ := spinProj_pr (insert s A) i
    have h1 : quad (spinProj A (j + 1)) (spinProj (insert s A) i *ᵥ Ψ) =
        quad (spinProj A (j + 1) * spinProj (insert s A) i) Ψ := by
      rw [← quad_conj, q1, ← hc.eq, mul_assoc, q2]
    rw [h1]
    exact (spinProj_pr A (j + 1)).mul_le (spinProj_pr _ _) hc Ψ
  have h0 := (spinProj_pr A (j + 1)).nonneg Ψ
  have p1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have p2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have p3 : (0 : ℝ) < (j : ℝ) + 3 := by positivity
  have hm := hle j
  have hp := hle (j + 2)
  push_cast
  set S := quad (spinProj A (j + 1)) Ψ
  set Sm := quad (spinProj A (j + 1)) (spinProj (insert s A) j *ᵥ Ψ)
  set Sp := quad (spinProj A (j + 1)) (spinProj (insert s A) (j + 2) *ᵥ Ψ)
  have t1 : 2 / ((j : ℝ) + 1) * (((j : ℝ) + 1 + 1)⁻¹ * Sm) ≤ 2 / ((j : ℝ) + 1) * S := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((j : ℝ) + 1 + 1)⁻¹ * Sm ≤ ((j : ℝ) + 1 + 1)⁻¹ * S := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ 1 * S := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith)) h0
      _ = S := one_mul S
  have t2 : 2 * ((j : ℝ) + 2) * (1 / (((j : ℝ) + 1 + 1) * ((j : ℝ) + 1 + 2)) * Sp) ≤ 2 / ((j : ℝ) + 1) * S := by
    have e1 : 2 * ((j : ℝ) + 2) * (1 / (((j : ℝ) + 1 + 1) * ((j : ℝ) + 1 + 2)) * Sp) = 2 / ((j : ℝ) + 3) * Sp := by
      have h2 : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
      have h3 : (j : ℝ) + 1 + 2 ≠ 0 := by positivity
      rw [show (j : ℝ) + 2 = (j : ℝ) + 1 + 1 by ring, show (j : ℝ) + 3 = (j : ℝ) + 1 + 2 by ring]
      field_simp
    rw [e1]
    calc 2 / ((j : ℝ) + 3) * Sp ≤ 2 / ((j : ℝ) + 3) * S := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ 2 / ((j : ℝ) + 1) * S :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) p1 (by linarith)) h0
  refine (add_le_add t1 t2).trans (le_of_eq ?_)
  ring

/-- A flipped spin at `s` is almost the same as a spin that belongs to the cell and is flipped. The error is the uncertainty
of the direction of the cell. -/
theorem flipped_error (A : Finset V) (s : V) (hs : s ∉ A) (hA : 4 ≤ A.card) (Ψ : Cfg V → ℂ) :
    Integrable (fun p : Label V => if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then
      partNorm (insert s A) (fun σ => cellVec (insert s A) (p.1, insert s p.2) σ - flippedVec A s p σ) Ψ else 0)
      (labelMeasure V) ∧
    ∫ p : Label V, (if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then
      partNorm (insert s A) (fun σ => cellVec (insert s A) (p.1, insert s p.2) σ - flippedVec A s p σ) Ψ else 0)
      ∂labelMeasure V ≤ 100 / (A.card : ℝ) * sqn Ψ := by
  have hmem : ∀ ν ∈ few A, 4 * ν ≤ A.card := fun ν hν => (Finset.mem_filter.1 hν).2
  have hk : ∀ ν ∈ few A, (A.card - 2 * ν - 1) + 1 + 2 * ν = A.card := fun ν hν => by have := hmem ν hν; omega
  obtain ⟨h1, h2⟩ := label_bound A (insert s A)
    (fun p σ => cellVec (insert s A) (p.1, insert s p.2) σ - flippedVec A s p σ)
    (fun σ => ((measurable_cellVec_label (insert s A) σ).comp (measurable_insert_label s)).sub
      (measurable_flippedVec A s σ)) Ψ
    (fun ν χ => 2 / (((A.card - 2 * ν - 1 : ℕ) : ℝ) + 1) *
        quad (topProj A χ ν) (spinProj (insert s A) (A.card - 2 * ν - 1) *ᵥ Ψ) +
      2 * (((A.card - 2 * ν - 1 : ℕ) : ℝ) + 2) *
        quad (topFlip A s ν χ) (spinProj (insert s A) (A.card - 2 * ν - 1 + 2) *ᵥ Ψ))
    (fun ν => (continuous_const.mul (cont_quad (cont_topProj A ν) _)).add
      (continuous_const.mul (cont_quad (cont_topFlip A s ν) _)))
    (fun ν hν z => flip_sum A s hs ν _ (hk ν hν) z Ψ)
  refine ⟨h1, h2.trans ((Finset.sum_le_sum fun ν hν => flip_integral_dir A s hs ν _ (hk ν hν) Ψ).trans ?_)⟩
  have hn : (4 : ℝ) ≤ A.card := by exact_mod_cast hA
  have hn0 : (0 : ℝ) < A.card := by linarith
  have hterm : ∀ ν ∈ few A, 4 / (((A.card - 2 * ν - 1 : ℕ) : ℝ) + 1) * quad (spinProj A (A.card - 2 * ν - 1 + 1)) Ψ ≤
      8 / (A.card : ℝ) * quad (spinProj A (A.card - 2 * ν)) Ψ := by
    intro ν hν
    have h4 := hmem ν hν
    have h3 : (A.card : ℝ) ≤ 2 * (((A.card - 2 * ν - 1 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (by omega : A.card ≤ 2 * ((A.card - 2 * ν - 1) + 1))
    rw [show A.card - 2 * ν - 1 + 1 = A.card - 2 * ν by omega]
    refine mul_le_mul_of_nonneg_right ?_ ((spinProj_pr _ _).nonneg Ψ)
    generalize (((A.card - 2 * ν - 1 : ℕ) : ℝ) + 1) = x at h3 ⊢
    rw [div_le_div_iff₀ (by linarith) hn0]
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  calc 8 / (A.card : ℝ) * ∑ ν ∈ few A, quad (spinProj A (A.card - 2 * ν)) Ψ ≤ 8 / (A.card : ℝ) * sqn Ψ :=
        mul_le_mul_of_nonneg_left (sum_few_sqn A Ψ) (by positivity)
    _ ≤ 100 / (A.card : ℝ) * sqn Ψ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hn0.le) (sqn_nn Ψ)

/-- The weight of the vectors with a flipped spin at `s`. -/
theorem flipped_weight (A : Finset V) (s : V) (hs : s ∉ A) (hA : 16 ≤ A.card) (Ψ : Cfg V → ℂ) :
    Integrable (fun p : Label V => if p.2 ⊆ A ∧ 8 * p.2.card ≤ A.card then
      partNorm (insert s A) (flippedVec A s p) Ψ else 0) (labelMeasure V) ∧
    ∫ p : Label V, (if p.2 ⊆ A ∧ 8 * p.2.card ≤ A.card then
      partNorm (insert s A) (flippedVec A s p) Ψ else 0) ∂labelMeasure V ≤
      200 / (A.card : ℝ) * (∑ q ∈ A, pairE s q Ψ + sqn Ψ) := by
  have hcard : (insert s A).card = A.card + 1 := Finset.card_insert_of_notMem hs
  have hn : (16 : ℝ) ≤ A.card := by exact_mod_cast hA
  have hn0 : (0 : ℝ) < A.card := by linarith
  have l1 : 0 ≤ ∑ q ∈ A, pairE s q Ψ := Finset.sum_nonneg fun q _ => spinPairE_nn s q Ψ
  have l2 := sqn_nn Ψ
  obtain ⟨g1, g2⟩ := flipped_error A s hs (by omega) Ψ
  -- the vectors of the cell `A ∪ {s}` with a flipped spin at `s`
  set F : Label V → ℝ := fun p => if s ∈ p.2 ∧ 4 * p.2.card ≤ (insert s A).card then
    partNorm (insert s A) (cellVec (insert s A) p) Ψ else 0 with hF
  have F0 : ∀ p, 0 ≤ F p := fun p => by
    simp only [hF]
    split_ifs
    · exact partNorm_nn _ _ _
    · exact le_rfl
  have hFm : Measurable F := Measurable.ite
    (measurable_flips_label fun B => s ∈ B ∧ 4 * B.card ≤ (insert s A).card)
    (integrable_partNorm_cellVec (insert s A) Ψ).1 measurable_const
  have hFi : Integrable F (labelMeasure V) := by
    refine (integrable_partNorm_cellVec (insert s A) Ψ).2.mono' hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (F0 p)]
    simp only [hF]
    split_ifs
    · exact le_rfl
    · exact partNorm_nn _ _ _
  have hFb : ∫ p, F p ∂labelMeasure V ≤ 4 / (A.card : ℝ) * ∑ q ∈ A, pairE s q Ψ := by
    refine (lemma_3_2_flip (insert s A) s (Finset.mem_insert_self s A) Ψ).trans ?_
    rw [Finset.erase_insert hs]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hn0 ?_) l1
    rw [hcard]
    push_cast
    linarith
  set P : Finset V → Prop := fun B => B ⊆ A ∧ 8 * B.card ≤ A.card with hP
  have hPs : ∀ B, P B → s ∉ B := fun B hB h => hs (hB.1 h)
  set K : Label V → ℝ := fun p => if P p.2 then F (p.1, insert s p.2) else 0 with hK
  have K0 : ∀ p, 0 ≤ K p := fun p => by
    simp only [hK]
    split_ifs
    · exact F0 _
    · exact le_rfl
  have hKm : Measurable K := Measurable.ite (measurable_flips_label P) (hFm.comp (measurable_insert_label s))
    measurable_const
  obtain ⟨k1, k2⟩ := integral_of_lintegral (labelMeasure V) K hKm K0 (4 / (A.card : ℝ) * ∑ q ∈ A, pairE s q Ψ)
    (by positivity) (by
      refine le_trans (le_of_eq (lintegral_congr fun p => ?_)) ((lintegral_insert_label s P hPs
        (fun p => ENNReal.ofReal (F p)) (ENNReal.measurable_ofReal.comp hFm)).trans
          (lintegral_of_integral (labelMeasure V) F F hFi F0 (fun _ => le_rfl) _ hFb))
      simp only [hK]
      split_ifs
      · rfl
      · exact ENNReal.ofReal_zero)
  -- the comparison
  have hfm : Measurable fun p : Label V => if p.2 ⊆ A ∧ 8 * p.2.card ≤ A.card then
      partNorm (insert s A) (flippedVec A s p) Ψ else 0 :=
    Measurable.ite (measurable_flips_label P)
      (measurable_partNorm_fun (insert s A) (flippedVec A s) (measurable_flippedVec A s) Ψ) measurable_const
  have hle : ∀ p : Label V, (if p.2 ⊆ A ∧ 8 * p.2.card ≤ A.card then partNorm (insert s A) (flippedVec A s p) Ψ else 0) ≤
      2 * K p + 2 * (if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then
        partNorm (insert s A) (fun σ => cellVec (insert s A) (p.1, insert s p.2) σ - flippedVec A s p σ) Ψ else 0) := by
    intro p
    by_cases hp : p.2 ⊆ A ∧ 8 * p.2.card ≤ A.card
    · have h4 : p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card := ⟨hp.1, by have := hp.2; omega⟩
      have h5 : s ∈ insert s p.2 ∧ 4 * (insert s p.2).card ≤ (insert s A).card := by
        refine ⟨Finset.mem_insert_self _ _, ?_⟩
        rw [hcard, Finset.card_insert_of_notMem (hPs p.2 hp)]
        have := hp.2
        omega
      have e1 : K p = partNorm (insert s A) (cellVec (insert s A) (p.1, insert s p.2)) Ψ := by
        have e2 : K p = F (p.1, insert s p.2) := ite_eq_left hp
        rw [e2]
        exact ite_eq_left h5
      rw [ite_eq_left hp, ite_eq_left h4, e1]
      have e3 : flippedVec A s p = fun σ => cellVec (insert s A) (p.1, insert s p.2) σ +
          (-1 : ℂ) * (cellVec (insert s A) (p.1, insert s p.2) σ - flippedVec A s p σ) := by
        funext σ
        ring
      have h6 := partNorm_add_fun (insert s A) (cellVec (insert s A) (p.1, insert s p.2))
        (fun σ => (-1 : ℂ) * (cellVec (insert s A) (p.1, insert s p.2) σ - flippedVec A s p σ)) Ψ
      rw [← e3, partNorm_smul_fun, norm_neg, norm_one, one_pow, one_mul, mul_add] at h6
      exact h6
    · rw [ite_eq_right hp]
      have h7 : 0 ≤ (if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then
        partNorm (insert s A) (fun σ => cellVec (insert s A) (p.1, insert s p.2) σ - flippedVec A s p σ) Ψ else 0) := by
        split_ifs
        · exact partNorm_nn _ _ _
        · exact le_rfl
      linarith [K0 p]
  have hdom := (k1.const_mul 2).add (g1.const_mul 2)
  have hint := hdom.mono' hfm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
    rw [Real.norm_of_nonneg (by
      split_ifs
      · exact partNorm_nn _ _ _
      · exact le_rfl)]
    exact hle p)
  refine ⟨hint, (integral_mono hint hdom hle).trans ?_⟩
  refine (le_of_eq (integral_add (k1.const_mul 2) (g1.const_mul 2))).trans ?_
  rw [integral_const_mul, integral_const_mul]
  have e : 200 / (A.card : ℝ) * (∑ q ∈ A, pairE s q Ψ + sqn Ψ) -
      (2 * (4 / (A.card : ℝ) * ∑ q ∈ A, pairE s q Ψ) + 2 * (100 / (A.card : ℝ) * sqn Ψ)) =
      192 * (∑ q ∈ A, pairE s q Ψ) / (A.card : ℝ) := by
    field_simp
    ring
  have e2 : 0 ≤ 192 * (∑ q ∈ A, pairE s q Ψ) / (A.card : ℝ) := by positivity
  linarith

end HubbardTexture
