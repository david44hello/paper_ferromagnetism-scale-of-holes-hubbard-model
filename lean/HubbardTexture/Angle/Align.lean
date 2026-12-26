-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Angle.OneCell
public import HubbardTexture.Angle.Frames
import all HubbardTexture.Angle.Frames
import all HubbardDoping.Spin.Wall

/-! # An aligned spin next to a cell -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin
open MeasureTheory Classical
open scoped ComplexConjugate Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `(√(k+2) - √(k+1))² ≤ 1 / (4 (k+1))`. -/
private lemma sqrt_gap (k : ℕ) : (Real.sqrt ((k : ℝ) + 2) - Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤ 1 / (4 * ((k : ℝ) + 1)) := by
  have h0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 := Real.sq_sqrt h0.le
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ (k : ℝ) + 2 by positivity)
  have p1 := Real.sqrt_pos.2 h0
  have h3 : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt ((k : ℝ) + 2) := Real.sqrt_le_sqrt (by linarith)
  set a := Real.sqrt ((k : ℝ) + 2)
  set b := Real.sqrt ((k : ℝ) + 1)
  have h4 : (a - b) * (a + b) = 1 := by ring_nf; linarith
  have h5 : (a - b) * (2 * b) ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h3)]
  have h6 : 0 ≤ (a - b) * (2 * b) := mul_nonneg (sub_nonneg.2 h3) (by linarith)
  rw [le_div_iff₀ (by positivity), ← h1]
  calc (a - b) ^ 2 * (4 * b ^ 2) = ((a - b) * (2 * b)) ^ 2 := by ring
    _ ≤ 1 := by nlinarith

/-- The sum over the sets of `ν` flipped sites, for one direction. -/
private lemma align_sum (A : Finset V) (s : V) (hs : s ∉ A) (ν k : ℕ) (hk : k + 2 * ν = A.card) (z : Dir) (Ψ : Cfg V → ℂ) :
    ∑ B ∈ A.powersetCard ν, partNorm (insert s A) (fun σ => cellVec (insert s A) (z, B) σ - alignVec A s (z, B) σ) Ψ ≤
      2 * ((k : ℝ) + 2) / ((k : ℝ) + 3) * quad (spinProj A (k + 2) * topProj (insert s A) (dirVec z) ν) Ψ +
        1 / (2 * ((k : ℝ) + 1)) * quad (topProj A (dirVec z) ν) Ψ := by
  have hχ : ip (dirVec z) (dirVec z) = 1 := dirVec_unit z
  set χ := dirVec z with hχd
  set Q := spinProj (insert s A) (k + 1) with hQ
  set P := spinProj A k with hP
  set u := siteOp s (Matrix.vecMulVec χ (star χ)) with hu
  set W := weightProj A χ ν with hW
  set a := Real.sqrt ((k : ℝ) + 2)
  set b := Real.sqrt ((k : ℝ) + 1)
  have hcard : (insert s A).card = A.card + 1 := Finset.card_insert_of_notMem hs
  have hsub : A ⊆ insert s A := Finset.subset_insert s A
  have hSP : Supp (insert s A) P := (supp_spinProj A k).mono hsub
  have hSQ : Supp (insert s A) Q := supp_spinProj (insert s A) (k + 1)
  have hSM : Supp (insert s A) ((a : ℂ) • (Q - P) + ((a - b : ℝ) : ℂ) • P) := fun σ τ h => by
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, hSP σ τ h, hSQ σ τ h, sub_zero, smul_zero, add_zero]
  have hvec : ∀ B ∈ A.powersetCard ν, (fun σ => cellVec (insert s A) (z, B) σ - alignVec A s (z, B) σ) =
      ((a : ℂ) • (Q - P) + ((a - b : ℝ) : ℂ) • P) *ᵥ withSpin A s χ χ B := by
    intro B hB
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 hB
    have e1 : cellVec (insert s A) (z, B) = (a : ℂ) • (Q *ᵥ withSpin A s χ χ B) := by
      rw [cellVec_eq (insert s A) z B (h1.trans hsub) (k + 1) (by omega), prodVec_insert_aligned A s hs _ B h1]
      congr 3
      push_cast
      ring
    have e2 := alignVec_eq hs z B h1 k (by omega)
    funext σ
    rw [e1, e2, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  have huW : Commute u W := com_weightProj (fun a => siteOp_comm_spinA hs _ a) hχ ν
  have hWp : IsPr W := ⟨(weightProj_facts A χ hχ ν).1.star_eq, (weightProj_facts A χ hχ ν).2.1⟩
  have hup : IsPr u := dir_pr s hχ
  have hT : IsPr (W * u) := hWp.mul hup huW.symm
  rw [Finset.sum_congr rfl fun B hB => by rw [hvec B hB], frame_one hs hSM χ χ ν Ψ]
  refine (quad_comb hT (Q - P) P a (a - b) Ψ).trans ?_
  have hPp : IsPr P := spinProj_pr A k
  have hPW : Commute P W := spinProj_commute A k _ (weightProj_facts A χ hχ ν).2.2.2
  have hPu : Commute P u := (com_out_spinProj A k s hs _).symm
  have hkn : A.card - 2 * ν = k := by omega
  have htop : topProj A χ ν = P * W := by rw [topProj, hkn]
  have e1 : quad ((Q - P) * (W * u) * star (Q - P)) Ψ =
      1 / ((k : ℝ) + 3) * quad (spinProj A (k + 2) * topProj (insert s A) χ ν) Ψ := by
    rw [defect_sq A s hs hχ ν (by omega) k hkn.symm, quad_smul]
  have e2 : quad (P * (W * u) * star P) Ψ ≤ quad (topProj A χ ν) Ψ := by
    have e3 : P * (W * u) * star P = topProj A χ ν * u := by
      rw [hPp.1, mul_assoc, ← (hPW.mul_right hPu).eq, ← mul_assoc P P, hPp.2, ← mul_assoc, htop]
    rw [e3]
    exact (topProj_pr A hχ (by omega)).mul_le hup (com_topProj (fun a => siteOp_comm_spinA hs _ a) hχ ν).symm Ψ
  have ha : a ^ 2 = (k : ℝ) + 2 := Real.sq_sqrt (by positivity)
  have hc : (a - b) ^ 2 ≤ 1 / (4 * ((k : ℝ) + 1)) := sqrt_gap k
  have h0 : 0 ≤ quad (topProj A χ ν) Ψ := (topProj_pr A hχ (by omega)).nonneg Ψ
  rw [e1, ha]
  refine add_le_add (le_of_eq (by ring)) ?_
  calc 2 * (a - b) ^ 2 * quad (P * (W * u) * star P) Ψ ≤ 2 * (a - b) ^ 2 * quad (topProj A χ ν) Ψ :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
    _ ≤ 2 * (1 / (4 * ((k : ℝ) + 1))) * quad (topProj A χ ν) Ψ :=
        mul_le_mul_of_nonneg_right (by linarith) h0
    _ = _ := by
        congr 1
        field_simp
        norm_num

/-- The integral over the direction for `ν` flipped sites. -/
private lemma align_integral (A : Finset V) (s : V) (hs : s ∉ A) (ν k : ℕ) (hk : k + 2 * ν = A.card) (Ψ : Cfg V → ℂ) :
    ∫ z, (2 * ((k : ℝ) + 2) / ((k : ℝ) + 3) * quad (spinProj A (k + 2) * topProj (insert s A) (dirVec z) ν) Ψ +
        1 / (2 * ((k : ℝ) + 1)) * quad (topProj A (dirVec z) ν) Ψ) ∂dirMeasure =
      2 / ((k : ℝ) + 3) * quad (spinProj A (k + 2) * spinProj (insert s A) (k + 1)) Ψ +
        1 / (2 * ((k : ℝ) + 1) ^ 2) * quad (spinProj A k) Ψ := by
  have hcard : (insert s A).card = A.card + 1 := Finset.card_insert_of_notMem hs
  have c1 : Continuous fun χ : Fin 2 → ℂ => spinProj A (k + 2) * topProj (insert s A) χ ν :=
    continuous_const.mul (cont_topProj (insert s A) ν)
  have c2 := cont_topProj A ν
  have i1 : Integrable (fun z : Dir => quad (spinProj A (k + 2) * topProj (insert s A) (dirVec z) ν) Ψ) dirMeasure :=
    integrable_dir (cont_quad c1 Ψ)
  have i2 : Integrable (fun z : Dir => quad (topProj A (dirVec z) ν) Ψ) dirMeasure := integrable_dir (cont_quad c2 Ψ)
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    int_dir (M := fun χ => spinProj A (k + 2) * topProj (insert s A) χ ν) c1, int_dir (M := fun χ => topProj A χ ν) c2,
    mint_const_mul _ (cont_topProj (insert s A) ν), mint_top (insert s A) ν (by omega) (k + 1) (by omega),
    mint_top A ν (by omega) k (by omega), mul_smul_comm, quad_smul, quad_smul]
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  push_cast
  congr 1
  · field_simp
    ring
  · field_simp

/-- An aligned spin at `s` is almost the same as a spin that belongs to the cell and is not flipped. -/
theorem align_error (A : Finset V) (s : V) (hs : s ∉ A) (hA : 4 ≤ A.card) (Ψ : Cfg V → ℂ) :
    Integrable (fun p : Label V => if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then
      partNorm (insert s A) (fun σ => cellVec (insert s A) p σ - alignVec A s p σ) Ψ else 0) (labelMeasure V) ∧
    ∫ p : Label V, (if p.2 ⊆ A ∧ 4 * p.2.card ≤ A.card then
      partNorm (insert s A) (fun σ => cellVec (insert s A) p σ - alignVec A s p σ) Ψ else 0) ∂labelMeasure V ≤
      100 / (A.card : ℝ) ^ 2 * (∑ q ∈ A, pairE s q Ψ + sqn Ψ) := by
  have hmem : ∀ ν ∈ few A, 4 * ν ≤ A.card := fun ν hν => (Finset.mem_filter.1 hν).2
  have hk : ∀ ν ∈ few A, (A.card - 2 * ν) + 2 * ν = A.card := fun ν hν => by have := hmem ν hν; omega
  obtain ⟨h1, h2⟩ := label_bound A (insert s A) (fun p σ => cellVec (insert s A) p σ - alignVec A s p σ)
    (fun σ => (measurable_cellVec_label (insert s A) σ).sub (measurable_alignVec A s σ)) Ψ
    (fun ν χ => 2 * (((A.card - 2 * ν : ℕ) : ℝ) + 2) / (((A.card - 2 * ν : ℕ) : ℝ) + 3) *
        quad (spinProj A (A.card - 2 * ν + 2) * topProj (insert s A) χ ν) Ψ +
      1 / (2 * (((A.card - 2 * ν : ℕ) : ℝ) + 1)) * quad (topProj A χ ν) Ψ)
    (fun ν => (continuous_const.mul (cont_quad (continuous_const.mul (cont_topProj (insert s A) ν)) Ψ)).add
      (continuous_const.mul (cont_quad (cont_topProj A ν) Ψ)))
    (fun ν hν z => align_sum A s hs ν _ (hk ν hν) z Ψ)
  refine ⟨h1, h2.trans ?_⟩
  rw [Finset.sum_congr rfl fun ν hν => align_integral A s hs ν _ (hk ν hν) Ψ]
  have hn : (4 : ℝ) ≤ A.card := by exact_mod_cast hA
  have hpr : ∀ i j, IsPr (spinProj A i * spinProj (insert s A) j) := fun i j =>
    (spinProj_pr _ _).mul (spinProj_pr _ _) (com_spinProj_insert A (Finset.subset_insert s A) i j)
  -- the coefficients
  have hterm : ∀ ν ∈ few A, 2 / (((A.card - 2 * ν : ℕ) : ℝ) + 3) *
        quad (spinProj A (A.card - 2 * ν + 2) * spinProj (insert s A) (A.card - 2 * ν + 1)) Ψ +
        1 / (2 * (((A.card - 2 * ν : ℕ) : ℝ) + 1) ^ 2) * quad (spinProj A (A.card - 2 * ν)) Ψ ≤
      4 / (A.card : ℝ) * quad (spinProj A (A.card - 2 * ν + 2) * spinProj (insert s A) (A.card - 2 * ν + 1)) Ψ +
        2 / (A.card : ℝ) ^ 2 * quad (spinProj A (A.card - 2 * ν)) Ψ := by
    intro ν hν
    have h3 : (A.card : ℝ) ≤ 2 * ((A.card - 2 * ν : ℕ) : ℝ) := by
      have := hmem ν hν
      exact_mod_cast (by omega : A.card ≤ 2 * (A.card - 2 * ν))
    generalize ((A.card - 2 * ν : ℕ) : ℝ) = x at h3 ⊢
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ ((hpr _ _).nonneg Ψ))
      (mul_le_mul_of_nonneg_right ?_ ((spinProj_pr _ _).nonneg Ψ))
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    · rw [div_le_div_iff₀ (by have : 0 < x + 1 := by linarith
                              positivity) (by positivity)]
      nlinarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- the lowered spins
  have b2 : ∑ ν ∈ few A, quad (spinProj A (A.card - 2 * ν + 2) * spinProj (insert s A) (A.card - 2 * ν + 1)) Ψ ≤
      4 / (A.card : ℝ) * ∑ q ∈ A, pairE s q Ψ := by
    have b3 : ∑ ν ∈ few A, quad (spinProj A (A.card - 2 * ν + 2) * spinProj (insert s A) (A.card - 2 * ν + 1)) Ψ =
        ∑ ν ∈ (few A).filter (fun ν => ν ≠ 0),
          quad (spinProj A (A.card - 2 * ν + 1 + 1) * spinProj (insert s A) (A.card - 2 * ν + 1)) Ψ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ν _ => ?_
      by_cases h0 : ν = 0
      · subst h0
        have : spinProj A (A.card - 2 * 0 + 2) = 0 := by
          by_contra hne
          have := ((spinProj_facts A).2.2.1 _ hne).1
          omega
        rw [this, zero_mul, ite_eq_right (by simp)]
        simp [quad]
      · rw [ite_eq_left h0]
    rw [b3]
    refine low_sum A s hs _ (fun ν => A.card - 2 * ν + 1) (fun a ha b hb hab => ?_) (fun a ha => ?_) Ψ
    · have := hmem a (Finset.mem_filter.1 ha).1
      have := hmem b (Finset.mem_filter.1 hb).1
      have hab' : A.card - 2 * a + 1 = A.card - 2 * b + 1 := hab
      omega
    · have := hmem a (Finset.mem_filter.1 ha).1
      have := (Finset.mem_filter.1 ha).2
      omega
  have b4 := sum_few_sqn A Ψ
  have l1 : 0 ≤ ∑ q ∈ A, pairE s q Ψ := Finset.sum_nonneg fun q _ => spinPairE_nn s q Ψ
  have l2 := sqn_nn Ψ
  have hn0 : (0 : ℝ) < A.card := by linarith
  have u1 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 4 / (A.card : ℝ) by positivity)
  have u2 := mul_le_mul_of_nonneg_left b4 (show 0 ≤ 2 / (A.card : ℝ) ^ 2 by positivity)
  refine (add_le_add u1 u2).trans ?_
  have e : 100 / (A.card : ℝ) ^ 2 * (∑ q ∈ A, pairE s q Ψ + sqn Ψ) -
      (4 / (A.card : ℝ) * (4 / (A.card : ℝ) * ∑ q ∈ A, pairE s q Ψ) + 2 / (A.card : ℝ) ^ 2 * sqn Ψ) =
      (84 * ∑ q ∈ A, pairE s q Ψ + 98 * sqn Ψ) / (A.card : ℝ) ^ 2 := by
    field_simp
    ring
  have e2 : 0 ≤ (84 * ∑ q ∈ A, pairE s q Ψ + 98 * sqn Ψ) / (A.card : ℝ) ^ 2 := by positivity
  linarith

end HubbardTexture
