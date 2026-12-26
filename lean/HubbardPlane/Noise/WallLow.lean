-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Noise.Insert
public import HubbardTexture.Angle.TwoCells
import all HubbardPlane.Noise.Lower
import all HubbardPlane.Noise.Insert
import all HubbardTexture.Angle.Frames
import all HubbardTexture.Angle.Parts
import all HubbardDoping.Spin.Wall

/-! # The change of the uncertainty across a wall: the two cells (Lemma D.1 (c))

`A` and `A'` are the spins of the two cells without the spin at `s` that moves in the hop. The first cell has the lowered vector. The
main error is `t |⟨S^- b ⊗ b', Ψ⟩|²`. Its integral over the two directions follows from the first moments. -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardTexture
open MeasureTheory Classical
open scoped ComplexConjugate Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The difference of the vectors in `N_D(y)` and `N_D(x)`, where `D` is the first cell. -/
def lowWallVec (A A' : Finset V) (s : V) (p p' : Label V) (σ : Cfg V) : ℂ :=
  lowVec (insert s A) p σ * cellVec A' p' σ -
    conj (wallPhase (dirVec p.1) (dirVec p'.1)) * (lowVec A p σ * cellVec (insert s A') p' σ)

/-! ### The first moment of `t` -/

private lemma quad_support {X R : Op V} (hR : IsPr R) (h1 : R * X = X) (h2 : X * R = X) (Ψ : Cfg V → ℂ) :
    quad X Ψ = quad X (R *ᵥ Ψ) := by
  rw [← quad_conj, hR.1, h1, h2]

private lemma low_moment {A A' : Finset V} (h : Disjoint A A') {ν ν' k k' : ℕ} (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card)
    (hk : k = A.card - 2 * ν) (hk' : k' = A'.card - 2 * ν') {Φ : Cfg V → ℂ}
    (hP : spinProj A k *ᵥ Φ = Φ) (hP' : spinProj A' k' *ᵥ Φ = Φ) :
    ∫ p, angle (dirVec p.1) (dirVec p.2) * quad (lowTop A ν (dirVec p.1) * topProj A' (dirVec p.2) ν') Φ ∂dir2 =
      ((k : ℝ) / ((k : ℝ) + 1) * ((k' : ℝ) + 1)⁻¹ * sqn Φ -
        ((k : ℝ) - 2) / (((k : ℝ) + 1) * ((k : ℝ) / 2 + 1)) * (((k' : ℝ) + 1) * ((k' : ℝ) / 2 + 1))⁻¹ * quad (dotOp A A') Φ) / 2 := by
  rw [int_t (fun χ => lowTop A ν χ) (fun χ => topProj A' χ ν') (cont_lowTop A ν) (cont_topProj A' ν') Φ]
  have e1 : mint (fun χ => lowTop A ν χ) = (((k : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ) • spinProj A k := mint_lowTop A ν hν k hk
  simp only [e1, mint_top A' ν' hν' k' hk', mint_lowTop_one A ν hν k hk, mint_top_one A' ν' hν' k' hk',
    quad_smul_mul, ← Finset.mul_sum]
  congr 3
  · rw [quad_fix hP', ← one_mul (spinProj A k), quad_fix hP, quad_one]
  · rw [dotOp, quad_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc : spinProj A k * spinA A' a = spinA A' a * spinProj A k :=
      (com_spinProj (com_totSq fun b => (spinA_commute_of_disjoint h b a).symm) k).eq.symm
    rw [← mul_assoc, quad_fix hP', mul_assoc, hc, ← mul_assoc, quad_fix hP]

/-- The first moment, with the prefactor of the vectors. -/
private lemma low_bound_one {A A' : Finset V} (h : Disjoint A A') {ν ν' k k' : ℕ} (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card)
    (hk : k = A.card - 2 * ν) (hk' : k' = A'.card - 2 * ν') {M : ℝ} (hM : 0 < M) (hkM : M / 2 ≤ k) (hkM' : M / 2 ≤ k')
    (hk2 : 2 ≤ k) {Φ : Cfg V → ℂ} (hP : spinProj A k *ᵥ Φ = Φ) (hP' : spinProj A' k' *ᵥ Φ = Φ) :
    ((k : ℝ) + 1) / (k : ℝ) ^ 2 * ((k' : ℝ) + 1) *
      ∫ p, angle (dirVec p.1) (dirVec p.2) * quad (lowTop A ν (dirVec p.1) * topProj A' (dirVec p.2) ν') Φ ∂dir2 ≤
      16 / M ^ 2 * sqn Φ + 8 / M ^ 3 * pairSum (A ∪ A') Φ := by
  rw [low_moment h hν hν' hk hk' hP hP', quad_dotOp h hP hP']
  have hn : (k : ℝ) ≤ A.card := by exact_mod_cast (by omega : k ≤ A.card)
  have hn' : (k' : ℝ) ≤ A'.card := by exact_mod_cast (by omega : k' ≤ A'.card)
  have h0 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have h0' : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
  have hS := sqn_nonneg Φ
  have hL := pairSum_nonneg (A ∪ A') Φ
  generalize (k : ℝ) = x at *
  generalize (k' : ℝ) = y at *
  generalize (A.card : ℝ) = n at *
  generalize (A'.card : ℝ) = n' at *
  generalize sqn Φ = S at *
  generalize pairSum (A ∪ A') Φ = L at *
  have hx0 : 0 < x := by linarith
  have hN : (x + y) * (x + y + 2) ≤ (n + n') * (n + n' + 2) := by nlinarith
  have e : (x + 1) / x ^ 2 * (y + 1) * ((x / (x + 1) * (y + 1)⁻¹ * S - (x - 2) / ((x + 1) * (x / 2 + 1)) * ((y + 1) * (y / 2 + 1))⁻¹ *
      ((((n + n') * (n + n' + 2) / 4 - x / 2 * (x / 2 + 1) - y / 2 * (y / 2 + 1)) * S - L) / 2)) / 2) =
      (x + 2 * y + 2) / (x * ((x + 2) * (y + 2))) * S + ((x - 2) / (x ^ 2 * ((x + 2) * (y + 2)))) * L -
        ((x - 2) / (x ^ 2 * ((x + 2) * (y + 2)))) * ((((n + n') * (n + n' + 2) - (x + y) * (x + y + 2)) / 4) * S) := by
    field_simp
    ring
  rw [e]
  have b0 : 0 ≤ (x - 2) / (x ^ 2 * ((x + 2) * (y + 2))) := div_nonneg (by linarith) (by positivity)
  have q1 : 0 < M / 2 := by positivity
  have r1 : 1 / x ≤ 2 / M := by rw [div_le_div_iff₀ hx0 hM]; linarith
  have r2 : 1 / (x + 2) ≤ 2 / M := by rw [div_le_div_iff₀ (by linarith) hM]; linarith
  have r3 : 1 / (y + 2) ≤ 2 / M := by rw [div_le_div_iff₀ (by linarith) hM]; linarith
  have b1 : (x + 2 * y + 2) / (x * ((x + 2) * (y + 2))) ≤ 16 / M ^ 2 := by
    have e1 : (x + 2 * y + 2) / (x * ((x + 2) * (y + 2))) ≤ 1 / x * (1 / (y + 2)) + 2 * (1 / x * (1 / (x + 2))) := by
      have e2 : 1 / x * (1 / (y + 2)) + 2 * (1 / x * (1 / (x + 2))) = (x + 2 * y + 6) / (x * ((x + 2) * (y + 2))) := by
        field_simp
        ring
      rw [e2]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine e1.trans ?_
    have a1 : 1 / x * (1 / (y + 2)) ≤ 2 / M * (2 / M) := by gcongr
    have a2 : 1 / x * (1 / (x + 2)) ≤ 2 / M * (2 / M) := by gcongr
    have e3 : 16 / M ^ 2 = 4 * (2 / M * (2 / M)) := by ring
    have a3 : 0 ≤ 2 / M * (2 / M) := by positivity
    rw [e3]
    linarith
  have b2 : (x - 2) / (x ^ 2 * ((x + 2) * (y + 2))) ≤ 8 / M ^ 3 := by
    have e1 : (x - 2) / (x ^ 2 * ((x + 2) * (y + 2))) ≤ 1 / x * (1 / x) * (1 / (y + 2)) := by
      have e2 : 1 / x * (1 / x) * (1 / (y + 2)) = (x + 2) / (x ^ 2 * ((x + 2) * (y + 2))) := by
        field_simp
      rw [e2]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine e1.trans ?_
    calc 1 / x * (1 / x) * (1 / (y + 2)) ≤ 2 / M * (2 / M) * (2 / M) := by gcongr
      _ = 8 / M ^ 3 := by ring
  have b3 : 0 ≤ ((x - 2) / (x ^ 2 * ((x + 2) * (y + 2)))) *
      ((((n + n') * (n + n' + 2) - (x + y) * (x + y + 2)) / 4) * S) := by
    have : 0 ≤ (n + n') * (n + n' + 2) - (x + y) * (x + y + 2) := by linarith
    exact mul_nonneg b0 (by positivity)
  have b4 := mul_le_mul_of_nonneg_right b1 hS
  have b5 := mul_le_mul_of_nonneg_right b2 hL
  linarith

/-! ### The sum over the flipped sites of both cells -/

private lemma low_sum_two {A A' : Finset V} (h : Disjoint A A') {s : V} (hs : s ∉ A) (hs' : s ∉ A') {k k' ν ν' : ℕ}
    (hν : 2 * ν ≤ A.card) (hν' : 2 * ν' ≤ A'.card) (hk : k = A.card - 2 * ν) (hk' : k' = A'.card - 2 * ν') (z z' : Dir)
    (Ψ : Cfg V → ℂ) :
    ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', partNorm (insert s (A ∪ A'))
      (fun σ => lowVec A (z, B) σ * alignVec A' s (z', B') σ) Ψ ≤
      ((k : ℝ) + 1) / (k : ℝ) ^ 2 * ((k' : ℝ) + 1) * quad (lowTop A ν (dirVec z) * topProj A' (dirVec z') ν') Ψ := by
  have hχ := dirVec_unit z
  have hχ' := dirVec_unit z'
  set χ := dirVec z with hχd
  set χ' := dirVec z' with hχd'
  have hvec : ∀ B ∈ A.powersetCard ν, ∀ B' ∈ A'.powersetCard ν',
      partNorm (insert s (A ∪ A')) (fun σ => lowVec A (z, B) σ * alignVec A' s (z', B') σ) Ψ =
        ((k : ℝ) + 1) / (k : ℝ) ^ 2 * ((k' : ℝ) + 1) * partNorm (insert s (A ∪ A'))
          (fun σ => (spinProj A k *ᵥ prodVec A χ B) σ * χ' (σ s) * (spinProj A' k' *ᵥ prodVec A' χ' B') σ) (raise A χ *ᵥ Ψ) := by
    intro B hB B' hB'
    obtain ⟨b1, b2⟩ := Finset.mem_powersetCard.1 hB
    obtain ⟨b1', b2'⟩ := Finset.mem_powersetCard.1 hB'
    have e1 := lowVec_eq A z B b1 k (by omega)
    have e2 : cellVec A' (z', B') = _ := cellVec_eq A' z' B' b1' k' (by omega)
    have hind : ∀ σ τ : Cfg V, (∀ y, y ∉ A → σ y = τ y) → χ' (σ s) * (spinProj A' k' *ᵥ prodVec A' χ' B') σ =
        χ' (τ s) * (spinProj A' k' *ᵥ prodVec A' χ' B') τ := by
      intro σ τ hστ
      have h1 := ind_mulVec (com_out_spinProj A' k') (ind_prodVec A' χ' B') σ τ fun y hy =>
        hστ y fun hy' => (Finset.disjoint_left.1 h hy' hy)
      rw [h1, hστ s hs]
    have h3 := mulVec_mul_indep (supp_lowerOp A χ) (spinProj A k *ᵥ prodVec A χ B)
      (fun σ => χ' (σ s) * (spinProj A' k' *ᵥ prodVec A' χ' B') σ) hind
    have e3 : (fun σ => lowVec A (z, B) σ * alignVec A' s (z', B') σ) =
        fun σ => ((Real.sqrt ((k : ℝ) + 1) / k * Real.sqrt ((k' : ℝ) + 1) : ℝ) : ℂ) * (lowerOp A χ *ᵥ fun σ =>
          (spinProj A k *ᵥ prodVec A χ B) σ * (χ' (σ s) * (spinProj A' k' *ᵥ prodVec A' χ' B') σ)) σ := by
      funext σ
      rw [h3, alignVec, e1, e2]
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    have hS : Supp (insert s (A ∪ A')) (lowerOp A χ) :=
      (supp_lowerOp A χ).mono (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    rw [e3, partNorm_smul_fun, partNorm_op hS, lowerOp_eq, star_star]
    congr 1
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    · congr 1
      funext σ
      ring
  rw [Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun B' hB' => hvec B hB B' hB']
  simp only [← Finset.mul_sum]
  rw [sum_base h hs hs' hk hk' hχ hχ' χ']
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine ((top_pr_two h hν hν' hχ hχ').mul_le (dir_pr s hχ') (com_top_site hs hs' ν ν' hχ hχ' _) _).trans (le_of_eq ?_)
  have hc : Commute (topProj A' χ' ν') (raise A χ) := by
    rw [raise_eq]
    refine Commute.sum_right _ _ _ fun a _ => Commute.smul_right ?_ _
    exact (com_topProj (fun b => spinA_commute_of_disjoint h a b) hχ' ν').symm
  rw [← quad_conj, lowTop_eq A hχ hν]
  congr 1
  simp only [mul_assoc]
  rw [hc.eq]

/-! ### The integral over both labels -/

private lemma spinProj_lowTop (A : Finset V) {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) {ν k : ℕ} (hν : 2 * ν ≤ A.card)
    (hk : k = A.card - 2 * ν) : spinProj A k * lowTop A ν χ = lowTop A ν χ ∧ lowTop A ν χ * spinProj A k = lowTop A ν χ := by
  have h1 : spinProj A k * topProj A χ ν = topProj A χ ν := by rw [hk]; exact spinProj_mul_top A χ ν
  have h2 : topProj A χ ν * spinProj A k = topProj A χ ν := by
    have := congrArg star h1
    rwa [star_mul, (topProj_pr A hχ hν).1, (spinProj_pr A k).1] at this
  constructor
  · unfold lowTop
    rw [mul_sub, mul_smul_comm, mul_smul_comm, h1, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, ← mul_assoc, spinA_spinProj, mul_assoc (spinA A a), h1]
  · unfold lowTop
    rw [sub_mul, smul_mul_assoc, smul_mul_assoc, h2, Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, ← spinA_spinProj, ← mul_assoc, mul_assoc (spinA A a), h2]

/-- The weights of a bounded family of vectors are bounded. -/
private lemma partNorm_le_bound (T : Finset V) (M : ℝ) (hM : 0 ≤ M) (Ψ : Cfg V → ℂ) : ∃ C : ℝ, ∀ ρ : Cfg V → ℂ,
    (∀ σ, ‖ρ σ‖ ≤ M) → partNorm T ρ Ψ ≤ C := by
  refine ⟨∑ _τ : Cfg V, (∑ σ : Cfg V, M * ‖Ψ σ‖) ^ 2, fun ρ hρ => ?_⟩
  have h0 : 0 ≤ ∑ σ : Cfg V, M * ‖Ψ σ‖ := Finset.sum_nonneg fun σ _ => by positivity
  unfold partNorm
  refine Finset.sum_le_sum fun τ _ => ?_
  split_ifs
  · refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)) 2
    split_ifs
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (hρ σ) (norm_nonneg _)
    · rw [norm_zero]; positivity
  · positivity

private lemma dirVec_le (z : Dir) (i : Fin 2) : ‖dirVec z i‖ ≤ 1 := by
  have h := dirVec_mem z
  rw [mem_closedBall_zero_iff] at h
  exact (norm_le_pi_norm _ i).trans h

private lemma angle_range (z z' : Dir) : 0 ≤ angle (dirVec z) (dirVec z') ∧ angle (dirVec z) (dirVec z') ≤ 1 := by
  obtain ⟨x, y, -, -, h, -⟩ := dir_diff (dirVec_unit z) (dirVec_unit z')
  refine ⟨h, ?_⟩
  unfold angle
  have := sq_nonneg ‖ip (dirVec z) (dirVec z')‖
  linarith

/-- The main error: `t` times the weight of `(2j)⁻¹ S^- b ⊗ b'`. -/
private lemma low_angle_lintegral {A A' : Finset V} (h : Disjoint A A') {s : V} (hs : s ∉ A) (hs' : s ∉ A') {m : ℕ} (hm : 4 ≤ m)
    (hn : m ≤ A.card) (hn' : m ≤ A'.card) (Ψ : Cfg V → ℂ) :
    ∫⁻ q : Label V × Label V, ENNReal.ofReal (if FewIn A q.1 ∧ FewIn A' q.2 then angle (dirVec q.1.1) (dirVec q.2.1) *
      partNorm (insert s (A ∪ A')) (fun σ => lowVec A q.1 σ * alignVec A' s q.2 σ) Ψ else 0)
        ∂(labelMeasure V).prod (labelMeasure V) ≤
      ENNReal.ofReal (16 / (m : ℝ) ^ 2 * sqn Ψ + 8 / (m : ℝ) ^ 3 * pairSum (A ∪ A') Ψ) := by
  have hMp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hRn : 0 ≤ 16 / (m : ℝ) ^ 2 * sqn Ψ + 8 / (m : ℝ) ^ 3 * pairSum (A ∪ A') Ψ := by
    have h2 := pairSum_nonneg (A ∪ A') Ψ
    have h3 := sqn_nonneg Ψ
    positivity
  let F : Finset V → Finset V → Dir × Dir → ℝ := fun B B' p =>
    if (B ⊆ A ∧ 4 * B.card ≤ A.card) ∧ B' ⊆ A' ∧ 4 * B'.card ≤ A'.card then angle (dirVec p.1) (dirVec p.2) *
      partNorm (insert s (A ∪ A')) (fun σ => lowVec A (p.1, B) σ * alignVec A' s (p.2, B') σ) Ψ else 0
  let f : Label V × Label V → ℝ := fun q => F q.1.2 q.2.2 (q.1.1, q.2.1)
  have hvm : ∀ σ, Measurable fun q : Label V × Label V => lowVec A q.1 σ * alignVec A' s q.2 σ := fun σ =>
    ((measurable_lowVec A σ).comp measurable_fst).mul ((measurable_alignVec A' s σ).comp measurable_snd)
  have hcond : MeasurableSet {q : Label V × Label V | (q.1.2 ⊆ A ∧ 4 * q.1.2.card ≤ A.card) ∧ q.2.2 ⊆ A' ∧ 4 * q.2.2.card ≤ A'.card} :=
    ((measurable_flips_label fun B => B ⊆ A ∧ 4 * B.card ≤ A.card).preimage measurable_fst).inter
      ((measurable_flips_label fun B => B ⊆ A' ∧ 4 * B.card ≤ A'.card).preimage measurable_snd)
  have hfm : Measurable f := Measurable.ite hcond (measurable_angle_two.mul
    (measurable_partNorm_fun (insert s (A ∪ A')) (fun (q : Label V × Label V) σ => lowVec A q.1 σ * alignVec A' s q.2 σ) hvm Ψ))
      measurable_const
  have hf0 : ∀ q, 0 ≤ f q := by
    intro q
    simp only [f, F]
    split_ifs
    · exact mul_nonneg (angle_range _ _).1 (partNorm_nn _ _ _)
    · exact le_rfl
  have hfi : Integrable f ((labelMeasure V).prod (labelMeasure V)) := by
    have : IsFiniteMeasure (labelMeasure V) := labelMeasure_finite
    obtain ⟨M1, hM1, h1⟩ := lowVec_bounded A
    obtain ⟨M2, hM2, h2⟩ := cellVec_bounded A'
    obtain ⟨C, hC⟩ := partNorm_le_bound (insert s (A ∪ A')) (M1 * (M2 * 1)) (by positivity) Ψ
    have h3 : ∀ q : Label V × Label V, partNorm (insert s (A ∪ A')) (fun σ => lowVec A q.1 σ * alignVec A' s q.2 σ) Ψ ≤ C :=
      fun q => hC _ fun σ => by
        rw [norm_mul, alignVec, norm_mul]
        exact mul_le_mul (h1 _ _) (mul_le_mul (h2 _ _) (dirVec_le _ _) (norm_nonneg _) hM2) (by positivity) hM1
    refine Integrable.of_bound (C := C) hfm.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (hf0 q)]
    have h4 : 0 ≤ C := (partNorm_nn _ _ _).trans (h3 q)
    simp only [f, F]
    split_ifs
    · calc _ ≤ 1 * C := mul_le_mul (angle_range _ _).2 (h3 q) (partNorm_nn _ _ _) zero_le_one
        _ = C := one_mul C
    · exact h4
  refine lintegral_of_integral _ _ f hfi hf0 (fun q => ?_) _ ?_
  · simp only [f, F]
    by_cases hq : FewIn A q.1 ∧ FewIn A' q.2
    · rw [ite_eq_left hq, ite_eq_left ⟨⟨hq.1.1, by have := hq.1.2; omega⟩, hq.2.1, by have := hq.2.2; omega⟩]
    · rw [ite_eq_right hq]
      exact hf0 q
  refine labels_le hRn fun hi => ?_
  have hFi : ∀ B B', Integrable (F B B') dir2 := hi
  change ∫ p, ∑ B, ∑ B', F B B' p ∂dir2 ≤ _
  have hsplit : ∀ p, ∑ B, ∑ B', F B B' p =
      ∑ ν ∈ few A, ∑ ν' ∈ few A', ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', F B B' p := by
    intro p
    rw [sum_labels A _ fun B hB => Finset.sum_eq_zero fun B' _ => ite_eq_right fun hh => hB hh.1]
    refine Finset.sum_congr rfl fun ν _ => ?_
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun B _ => ?_
    exact sum_labels A' _ fun B' hB' => ite_eq_right fun hh => hB' hh.2
  simp only [hsplit]
  have hgi : ∀ ν ν', Integrable (fun p => ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', F B B' p) dir2 := fun ν ν' =>
    integrable_finsetSum _ fun B _ => integrable_finsetSum _ fun B' _ => hFi B B'
  have hI : ∫ p, ∑ ν ∈ few A, ∑ ν' ∈ few A', ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', F B B' p ∂dir2 =
      ∑ ν ∈ few A, ∑ ν' ∈ few A', ∫ p, ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', F B B' p ∂dir2 := by
    rw [integral_finsetSum _ fun ν _ => integrable_finsetSum _ fun ν' _ => hgi ν ν']
    exact Finset.sum_congr rfl fun ν _ => integral_finsetSum _ fun ν' _ => hgi ν ν'
  rw [hI]
  -- fixed numbers of flipped sites
  have hone : ∀ ν ∈ few A, ∀ ν' ∈ few A', ∫ p, ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', F B B' p ∂dir2 ≤
      16 / (m : ℝ) ^ 2 * sqn ((spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) *ᵥ Ψ) +
        8 / (m : ℝ) ^ 3 * pairSum (A ∪ A') ((spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) *ᵥ Ψ) := by
    intro ν hν ν' hν'
    have h4 : 4 * ν ≤ A.card := (Finset.mem_filter.1 hν).2
    have h4' : 4 * ν' ≤ A'.card := (Finset.mem_filter.1 hν').2
    have hu := dirVec_unit (0 : Dir)
    have hkm : (m : ℝ) / 2 ≤ ((A.card - 2 * ν : ℕ) : ℝ) := by
      have : (m : ℝ) ≤ 2 * ((A.card - 2 * ν : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * (A.card - 2 * ν))
      linarith
    have hkm' : (m : ℝ) / 2 ≤ ((A'.card - 2 * ν' : ℕ) : ℝ) := by
      have : (m : ℝ) ≤ 2 * ((A'.card - 2 * ν' : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * (A'.card - 2 * ν'))
      linarith
    have hk2 : 2 ≤ A.card - 2 * ν := by omega
    obtain ⟨k, hk⟩ : ∃ k, k = A.card - 2 * ν := ⟨_, rfl⟩
    obtain ⟨k', hk'⟩ : ∃ k', k' = A'.card - 2 * ν' := ⟨_, rfl⟩
    rw [← hk] at hkm hk2 ⊢
    rw [← hk'] at hkm' ⊢
    have hcPP : Commute (spinProj A k) (spinProj A' k') := (com_frames h hs hs' k k' ν ν' hu hu 1).1
    have hR : IsPr (spinProj A k * spinProj A' k') := (spinProj_pr A k).mul (spinProj_pr A' k') hcPP
    set Φ := (spinProj A k * spinProj A' k') *ᵥ Ψ with hΦ
    have hP : spinProj A k *ᵥ Φ = Φ := by rw [hΦ, Matrix.mulVec_mulVec, ← mul_assoc, (spinProj_pr A k).2]
    have hP' : spinProj A' k' *ᵥ Φ = Φ := by
      rw [hΦ, Matrix.mulVec_mulVec, hcPP.eq, ← mul_assoc, (spinProj_pr A' k').2]
    have hX : ∀ p : Dir × Dir, quad (lowTop A ν (dirVec p.1) * topProj A' (dirVec p.2) ν') Ψ =
        quad (lowTop A ν (dirVec p.1) * topProj A' (dirVec p.2) ν') Φ := by
      intro p
      have hχ := dirVec_unit p.1
      have hχ' := dirVec_unit p.2
      obtain ⟨l1, l2⟩ := spinProj_lowTop A hχ (by omega : 2 * ν ≤ A.card) hk
      have t1 : spinProj A' k' * topProj A' (dirVec p.2) ν' = topProj A' (dirVec p.2) ν' := by
        rw [hk']; exact spinProj_mul_top A' _ ν'
      have t2 : topProj A' (dirVec p.2) ν' * spinProj A' k' = topProj A' (dirVec p.2) ν' := by
        have := congrArg star t1
        rwa [star_mul, (topProj_pr A' hχ' (by omega)).1, (spinProj_pr A' k').1] at this
      have c1 : ∀ a, Commute (spinProj A' k') (spinA A a) := fun a =>
        (com_spinProj (com_totSq fun b => spinA_commute_of_disjoint h a b) k').symm
      have c2 : Commute (spinProj A' k') (lowTop A ν (dirVec p.1)) := by
        have c3 : Commute (spinProj A' k') (topProj A (dirVec p.1) ν) := com_topProj c1 hχ ν
        unfold lowTop
        exact ((Commute.sum_right _ _ _ fun a _ => ((c1 a).mul_right c3).mul_right (c1 a)).smul_right _).sub_right
          (c3.smul_right _)
      have c4 : Commute (topProj A' (dirVec p.2) ν') (spinProj A k) :=
        com_spinProj (com_totSq fun a => (com_topProj (fun b => spinA_commute_of_disjoint h a b) hχ' ν').symm) k
      refine quad_support hR ?_ ?_ Ψ
      · calc _ = spinProj A k * (spinProj A' k' * lowTop A ν (dirVec p.1)) * topProj A' (dirVec p.2) ν' := by simp only [mul_assoc]
          _ = (spinProj A k * lowTop A ν (dirVec p.1)) * (spinProj A' k' * topProj A' (dirVec p.2) ν') := by
              rw [c2.eq]; simp only [mul_assoc]
          _ = _ := by rw [l1, t1]
      · calc _ = lowTop A ν (dirVec p.1) * (topProj A' (dirVec p.2) ν' * spinProj A k) * spinProj A' k' := by simp only [mul_assoc]
          _ = (lowTop A ν (dirVec p.1) * spinProj A k) * (topProj A' (dirVec p.2) ν' * spinProj A' k') := by
              rw [c4.eq]; simp only [mul_assoc]
          _ = _ := by rw [l2, t2]
    have hGi : Integrable (fun p : Dir × Dir => ((k : ℝ) + 1) / (k : ℝ) ^ 2 * ((k' : ℝ) + 1) * (angle (dirVec p.1) (dirVec p.2) *
        quad (lowTop A ν (dirVec p.1) * topProj A' (dirVec p.2) ν') Φ)) dir2 := by
      have h1 := integrable_pow_quad 1 (cont_lowTop A ν) (cont_topProj A' ν') Φ
      simp only [pow_one] at h1
      exact h1.const_mul _
    have hle : ∀ p : Dir × Dir, ∑ B ∈ A.powersetCard ν, ∑ B' ∈ A'.powersetCard ν', F B B' p ≤
        ((k : ℝ) + 1) / (k : ℝ) ^ 2 * ((k' : ℝ) + 1) * (angle (dirVec p.1) (dirVec p.2) *
          quad (lowTop A ν (dirVec p.1) * topProj A' (dirVec p.2) ν') Φ) := by
      intro p
      have h1 := low_sum_two h hs hs' (by omega : 2 * ν ≤ A.card) (by omega : 2 * ν' ≤ A'.card) hk hk' p.1 p.2 Ψ
      rw [hX p] at h1
      have h2 : ∀ B ∈ A.powersetCard ν, ∀ B' ∈ A'.powersetCard ν', F B B' p = angle (dirVec p.1) (dirVec p.2) *
          partNorm (insert s (A ∪ A')) (fun σ => lowVec A (p.1, B) σ * alignVec A' s (p.2, B') σ) Ψ := by
        intro B hB B' hB'
        obtain ⟨b1, b2⟩ := Finset.mem_powersetCard.1 hB
        obtain ⟨b1', b2'⟩ := Finset.mem_powersetCard.1 hB'
        exact ite_eq_left ⟨⟨b1, by omega⟩, b1', by omega⟩
      rw [Finset.sum_congr rfl fun B hB => Finset.sum_congr rfl fun B' hB' => h2 B hB B' hB']
      simp only [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left h1 (angle_range p.1 p.2).1).trans (le_of_eq ?_)
      ring
    refine (integral_mono (hgi ν ν') hGi hle).trans ?_
    rw [integral_const_mul]
    exact low_bound_one h (by omega) (by omega) hk hk' hMp hkm hkm' hk2 hP hP'
  refine (Finset.sum_le_sum fun ν hν => Finset.sum_le_sum fun ν' hν' => hone ν hν ν' hν').trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have t1 : ∑ ν ∈ few A, ∑ ν' ∈ few A', sqn ((spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) *ᵥ Ψ) ≤ sqn Ψ := by
    have := sum_few_two A A' 1 (Commute.one_right _) (Commute.one_right _) (fun Φ => by rw [quad_one]; exact sqn_nonneg Φ) Ψ
    simpa only [quad_one] using this
  have t2 : ∑ ν ∈ few A, ∑ ν' ∈ few A', pairSum (A ∪ A')
      ((spinProj A (A.card - 2 * ν) * spinProj A' (A'.card - 2 * ν')) *ᵥ Ψ) ≤ pairSum (A ∪ A') Ψ := by
    set T := A ∪ A' with hT
    have hq : ∀ Φ : Cfg V → ℂ, quad ((((T.card : ℝ) * (T.card + 2) / 4 : ℝ) : ℂ) • (1 : Op V) - totSq T) Φ = pairSum T Φ :=
      fun Φ => by rw [quad_sub, quad_smul, quad_one, pairSum_eq]
    have hc : ∀ C, C ⊆ T → Commute (totSq C) ((((T.card : ℝ) * (T.card + 2) / 4 : ℝ) : ℂ) • (1 : Op V) - totSq T) := fun C hC =>
      ((Commute.one_right _).smul_right _).sub_right (com_totSq fun a => totSq_commute_of_subset hC a)
    have := sum_few_two A A' _ (hc A Finset.subset_union_left) (hc A' Finset.subset_union_right)
      (fun Φ => by rw [hq]; exact pairSum_nonneg _ _) Ψ
    simpa only [hq] using this
  exact add_le_add (mul_le_mul_of_nonneg_left t1 (by positivity)) (mul_le_mul_of_nonneg_left t2 (by positivity))

/-- The label of the first cell is integrated out, with a constant. -/
theorem lintegral_two_const (A₁ A₂ : Finset V) (hd : Disjoint A₁ A₂) (F G : Label V → Cfg V → ℂ)
    (φ ψ : Label V → Prop) [DecidablePred φ] [DecidablePred ψ]
    (hF : ∀ σ, Measurable fun p => F p σ) (hG : ∀ σ, Measurable fun p => G p σ)
    (hφ : MeasurableSet {p | φ p}) (hψ : MeasurableSet {p | ψ p})
    (dF : ∀ p σ τ, (∀ y ∈ A₁, σ y = τ y) → F p σ = F p τ) (c E : ℝ) (hc : 0 < c)
    (hres : ∀ Φ : Cfg V → ℂ, ∫⁻ p, ENNReal.ofReal (if φ p then partNorm A₁ (F p) Φ else 0) ∂labelMeasure V ≤
      ENNReal.ofReal (c * sqn Φ)) (Ψ : Cfg V → ℂ)
    (hE : ∫⁻ p, ENNReal.ofReal (if ψ p then partNorm A₂ (G p) Ψ else 0) ∂labelMeasure V ≤ ENNReal.ofReal E) :
    ∫⁻ q : Label V × Label V, ENNReal.ofReal (if φ q.1 ∧ ψ q.2 then
        partNorm (A₁ ∪ A₂) (fun σ => F q.1 σ * G q.2 σ) Ψ else 0) ∂(labelMeasure V).prod (labelMeasure V) ≤
      ENNReal.ofReal (c * E) := by
  set r : ℝ := (Real.sqrt c)⁻¹ with hr
  have hr2 : ‖(r : ℂ)‖ ^ 2 = c⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hr, inv_pow, Real.sq_sqrt hc.le]
  have hp : ∀ (T : Finset V) (ρ Φ : Cfg V → ℂ), partNorm T (fun σ => (r : ℂ) * ρ σ) Φ = c⁻¹ * partNorm T ρ Φ := fun T ρ Φ => by
    rw [partNorm_smul_fun, hr2]
  have hite : ∀ (P : Prop) [Decidable P] (x : ℝ), ENNReal.ofReal (if P then c⁻¹ * x else 0) =
      ENNReal.ofReal c⁻¹ * ENNReal.ofReal (if P then x else 0) := fun P _ x => by
    split_ifs
    · rw [ENNReal.ofReal_mul (by positivity)]
    · simp
  have h1 := lintegral_two' A₁ A₂ hd (fun p σ => (r : ℂ) * F p σ) G φ ψ (fun σ => (hF σ).const_mul _) hG hφ hψ
    (fun p σ τ h => by rw [dF p σ τ h]) (fun Φ => by
      simp only [hp, hite]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (hres Φ) _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]) Ψ
  have h2 : ∀ q : Label V × Label V, (fun σ => (r : ℂ) * F q.1 σ * G q.2 σ) = fun σ => (r : ℂ) * (F q.1 σ * G q.2 σ) := fun q => by
    funext σ; ring
  simp only [h2, hp, hite] at h1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  have h3 := h1.trans hE
  calc _ = ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * ∫⁻ q : Label V × Label V, ENNReal.ofReal (if φ q.1 ∧ ψ q.2 then
        partNorm (A₁ ∪ A₂) (fun σ => F q.1 σ * G q.2 σ) Ψ else 0) ∂(labelMeasure V).prod (labelMeasure V)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal E := mul_le_mul_right h3 _
    _ = _ := (ENNReal.ofReal_mul hc.le).symm

/-- The lowered vectors of a cell with few flipped sites. -/
theorem res_low (A : Finset V) (hA : 4 ≤ A.card) (Φ : Cfg V → ℂ) :
    ∫⁻ p, ENNReal.ofReal (if FewIn A p then partNorm A (lowVec A p) Φ else 0) ∂labelMeasure V ≤
      ENNReal.ofReal (2 / (A.card : ℝ) * sqn Φ) := by
  obtain ⟨h1, h2⟩ := low_size A hA Φ
  refine lintegral_of_integral _ _ _ h1 (fun p => ?_) (fun p => ?_) _ h2
  · split_ifs
    · exact partNorm_nn _ _ _
    · exact le_rfl
  · by_cases hp : FewIn A p
    · rw [ite_eq_left hp, ite_eq_left ⟨hp.1, by have := hp.2; omega⟩]
    · rw [ite_eq_right hp]
      split_ifs
      · exact partNorm_nn _ _ _
      · exact le_rfl

/-- The first comparison of a cell with one more spin. -/
private def errD (A : Finset V) (s : V) (p : Label V) (σ : Cfg V) : ℂ := lowVec (insert s A) p σ - lowVec A p σ * dirVec p.1 (σ s)

private lemma bound_errD (A : Finset V) (s : V) (hs : s ∉ A) (hA : 4 ≤ A.card) (Ψ : Cfg V → ℂ) :
    ∫⁻ p, ENNReal.ofReal (if FewIn A p then partNorm (insert s A) (errD A s p) Ψ else 0) ∂labelMeasure V ≤
      ENNReal.ofReal (400 / (A.card : ℝ) ^ 2 * sqn Ψ) := by
  obtain ⟨h1, h2⟩ := low_align_error A s hs hA Ψ
  refine lintegral_of_integral _ _ _ h1 (fun p => ?_) (fun p => ?_) _ h2
  · split_ifs
    · exact partNorm_nn _ _ _
    · exact le_rfl
  · by_cases hp : FewIn A p
    · rw [ite_eq_left hp, ite_eq_left ⟨hp.1, by have := hp.2; omega⟩]
      exact le_rfl
    · rw [ite_eq_right hp]
      split_ifs
      · exact partNorm_nn _ _ _
      · exact le_rfl

/-- The four parts of the error vector. -/
private lemma lowWallVec_le (T A A' : Finset V) (s : V) (p p' : Label V) (Ψ : Cfg V → ℂ) :
    partNorm T (lowWallVec A A' s p p') Ψ ≤ 4 * (partNorm T (fun σ => errD A s p σ * cellVec A' p' σ) Ψ +
      partNorm T (fun σ => lowVec A p σ * errA A' s p' σ) Ψ +
      angle (dirVec p.1) (dirVec p'.1) * partNorm T (fun σ => lowVec A p σ * alignVec A' s p' σ) Ψ +
      partNorm T (fun σ => lowVec A p σ * flippedVec A' s p' σ) Ψ) := by
  obtain ⟨x, y, hx, hy, h0, hxy⟩ := dir_diff (dirVec_unit p.1) (dirVec_unit p'.1)
  have h1 := (angle_range p.1 p'.1).2
  set w := conj (wallPhase (dirVec p.1) (dirVec p'.1)) with hw
  have hwn : ‖-w‖ ^ 2 = 1 := by rw [norm_neg, hw, RCLike.norm_conj, wallPhase_norm]; norm_num
  have e : lowWallVec A A' s p p' = fun σ => errD A s p σ * cellVec A' p' σ + -w * (lowVec A p σ * errA A' s p' σ) +
      x * (lowVec A p σ * alignVec A' s p' σ) + y * (lowVec A p σ * flippedVec A' s p' σ) := by
    funext σ
    have h2 := hxy (σ s)
    unfold lowWallVec errD errA alignVec flippedVec
    rw [← hw]
    linear_combination (lowVec A p σ * cellVec A' p' σ) * h2
  rw [e]
  refine (partNorm_four_fun T _ _ _ _ Ψ).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [partNorm_smul_fun, partNorm_smul_fun, partNorm_smul_fun, hwn, one_mul, hy]
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (partNorm_nn _ _ _))) ?_
  · refine hx.trans ?_
    nlinarith
  · calc _ ≤ 1 * partNorm T (fun σ => lowVec A p σ * flippedVec A' s p' σ) Ψ :=
        mul_le_mul_of_nonneg_right h1 (partNorm_nn _ _ _)
      _ = _ := one_mul _

/-- **Lemma D.1 (c)** for two cells, with the lowered vector in the first cell. -/
theorem low_wall_error (A A' : Finset V) (s : V) (m : ℕ) (Ψ : Cfg V → ℂ) (hd : Disjoint A A') (hs : s ∉ A) (hs' : s ∉ A')
    (hm : 16 ≤ m) (hn : m ≤ A.card) (hn' : m ≤ A'.card) :
    ∫⁻ q : Label V × Label V, ENNReal.ofReal (if FewIn A q.1 ∧ FewIn A' q.2 then
      partNorm (insert s (A ∪ A')) (lowWallVec A A' s q.1 q.2) Ψ else 0) ∂(labelMeasure V).prod (labelMeasure V) ≤
      ENNReal.ofReal (5000 * ((∑ q ∈ A', HubbardDoping.Spin.pairE s q Ψ + sqn Ψ) / (m : ℝ) ^ 2 +
        pairSum (A ∪ A') Ψ / (m : ℝ) ^ 3)) := by
  have hA : 16 ≤ A.card := hm.trans hn
  have hA' : 16 ≤ A'.card := hm.trans hn'
  have hd1 : Disjoint (insert s A) A' := Finset.disjoint_insert_left.2 ⟨hs', hd⟩
  have hd2 : Disjoint A (insert s A') := Finset.disjoint_insert_right.2 ⟨hs, hd⟩
  have hT1 : insert s (A ∪ A') = insert s A ∪ A' := (Finset.insert_union s A A').symm
  have hT2 : insert s (A ∪ A') = A ∪ insert s A' := (Finset.union_insert s A A').symm
  set P : ℝ := ∑ q ∈ A', HubbardDoping.Spin.pairE s q Ψ with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun q _ => spinPairE_nn _ _ _
  have hN := sqn_nn Ψ
  have hS := pairSum_nonneg (A ∪ A') Ψ
  have hM : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hnr : (m : ℝ) ≤ A.card := by exact_mod_cast hn
  have hnr' : (m : ℝ) ≤ A'.card := by exact_mod_cast hn'
  have mA := measurable_lowVec A
  have mD : ∀ σ, Measurable fun p : Label V => errD A s p σ := fun σ =>
    (measurable_lowVec (insert s A) σ).sub ((measurable_lowVec A σ).mul (measurable_dirVec_label (σ s)))
  have hmm : ∀ {F G : Label V → Cfg V → ℂ}, (∀ σ, Measurable fun p => F p σ) → (∀ σ, Measurable fun p => G p σ) →
      ∀ σ, Measurable fun q : Label V × Label V => F q.1 σ * G q.2 σ := fun hF hG σ =>
    ((hF σ).comp measurable_fst).mul ((hG σ).comp measurable_snd)
  have hφ : MeasurableSet {q : Label V × Label V | FewIn A q.1 ∧ FewIn A' q.2} :=
    ((measurable_fewIn A).preimage measurable_fst).inter ((measurable_fewIn A').preimage measurable_snd)
  let X : Fin 4 → Label V × Label V → ℝ := ![
    fun q => if FewIn A q.1 ∧ FewIn A' q.2 then partNorm (insert s (A ∪ A')) (fun σ => errD A s q.1 σ * cellVec A' q.2 σ) Ψ else 0,
    fun q => if FewIn A q.1 ∧ FewIn A' q.2 then partNorm (insert s (A ∪ A')) (fun σ => lowVec A q.1 σ * errA A' s q.2 σ) Ψ else 0,
    fun q => if FewIn A q.1 ∧ FewIn A' q.2 then angle (dirVec q.1.1) (dirVec q.2.1) *
      partNorm (insert s (A ∪ A')) (fun σ => lowVec A q.1 σ * alignVec A' s q.2 σ) Ψ else 0,
    fun q => if FewIn A q.1 ∧ FewIn A' q.2 then partNorm (insert s (A ∪ A')) (fun σ => lowVec A q.1 σ * flippedVec A' s q.2 σ) Ψ else 0]
  let E : Fin 4 → ℝ := ![400 / (A.card : ℝ) ^ 2 * sqn Ψ, 2 / (A.card : ℝ) * (100 / (A'.card : ℝ) ^ 2 * (P + sqn Ψ)),
    16 / (m : ℝ) ^ 2 * sqn Ψ + 8 / (m : ℝ) ^ 3 * pairSum (A ∪ A') Ψ, 2 / (A.card : ℝ) * (200 / (A'.card : ℝ) * (P + sqn Ψ))]
  have hXm : ∀ i, Measurable (X i) := by
    intro i
    fin_cases i
    · exact Measurable.ite hφ (measurable_partNorm_fun _ _ (hmm mD (measurable_cellVec_label A')) Ψ) measurable_const
    · exact Measurable.ite hφ (measurable_partNorm_fun _ _ (hmm mA (measurable_errA A' s)) Ψ) measurable_const
    · exact Measurable.ite hφ (measurable_angle_two.mul
        (measurable_partNorm_fun _ _ (hmm mA (measurable_alignVec A' s)) Ψ)) measurable_const
    · exact Measurable.ite hφ (measurable_partNorm_fun _ _ (hmm mA (measurable_flippedVec A' s)) Ψ) measurable_const
  have hX0 : ∀ i q, 0 ≤ X i q := by
    intro i q
    have hit : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ if FewIn A q.1 ∧ FewIn A' q.2 then x else 0 := fun hx => by
      split_ifs
      · exact hx
      · exact le_rfl
    fin_cases i
    · exact hit (partNorm_nn _ _ _)
    · exact hit (partNorm_nn _ _ _)
    · exact hit (mul_nonneg (angle_range _ _).1 (partNorm_nn _ _ _))
    · exact hit (partNorm_nn _ _ _)
  have hE0 : ∀ i, 0 ≤ E i := by
    intro i
    fin_cases i
    · change 0 ≤ 400 / (A.card : ℝ) ^ 2 * sqn Ψ; positivity
    · change 0 ≤ 2 / (A.card : ℝ) * (100 / (A'.card : ℝ) ^ 2 * (P + sqn Ψ)); positivity
    · change 0 ≤ 16 / (m : ℝ) ^ 2 * sqn Ψ + 8 / (m : ℝ) ^ 3 * pairSum (A ∪ A') Ψ; positivity
    · change 0 ≤ 2 / (A.card : ℝ) * (200 / (A'.card : ℝ) * (P + sqn Ψ)); positivity
  have hA0 : (0 : ℝ) < 2 / (A.card : ℝ) := by have : (0 : ℝ) < A.card := by linarith
                                              positivity
  have hXE : ∀ i, ∫⁻ q, ENNReal.ofReal (X i q) ∂(labelMeasure V).prod (labelMeasure V) ≤ ENNReal.ofReal (E i) := by
    intro i
    fin_cases i
    · change ∫⁻ q : Label V × Label V, ENNReal.ofReal (if FewIn A q.1 ∧ FewIn A' q.2 then
        partNorm (insert s (A ∪ A')) (fun σ => errD A s q.1 σ * cellVec A' q.2 σ) Ψ else 0) ∂_ ≤ _
      rw [hT1]
      exact (lintegral_two (insert s A) A' hd1 (errD A s) (cellVec A') (FewIn A) (FewIn A') mD (measurable_cellVec_label A')
        (measurable_fewIn A) (measurable_fewIn A') (cellVec_congr A') (res_cell A' A') Ψ).trans (bound_errD A s hs (by omega) Ψ)
    · change ∫⁻ q : Label V × Label V, ENNReal.ofReal (if FewIn A q.1 ∧ FewIn A' q.2 then
        partNorm (insert s (A ∪ A')) (fun σ => lowVec A q.1 σ * errA A' s q.2 σ) Ψ else 0) ∂_ ≤ _
      rw [hT2]
      exact lintegral_two_const A (insert s A') hd2 (lowVec A) (errA A' s) (FewIn A) (FewIn A') mA (measurable_errA A' s)
        (measurable_fewIn A) (measurable_fewIn A') (lowVec_congr A) _ _ hA0 (res_low A (by omega)) Ψ (bound_errA A' s hs' hA' Ψ)
    · exact low_angle_lintegral hd hs hs' (by omega) hn hn' Ψ
    · change ∫⁻ q : Label V × Label V, ENNReal.ofReal (if FewIn A q.1 ∧ FewIn A' q.2 then
        partNorm (insert s (A ∪ A')) (fun σ => lowVec A q.1 σ * flippedVec A' s q.2 σ) Ψ else 0) ∂_ ≤ _
      rw [hT2]
      exact lintegral_two_const A (insert s A') hd2 (lowVec A) (flippedVec A' s) (FewIn A) (FewIn A') mA (measurable_flippedVec A' s)
        (measurable_fewIn A) (measurable_fewIn A') (lowVec_congr A) _ _ hA0 (res_low A (by omega)) Ψ (bound_flipped A' s hs' hA' Ψ)
  have hle : ∀ q : Label V × Label V, (if FewIn A q.1 ∧ FewIn A' q.2 then
      partNorm (insert s (A ∪ A')) (lowWallVec A A' s q.1 q.2) Ψ else 0) ≤ ∑ i, (4 : ℝ) * X i q := by
    intro q
    rw [← Finset.mul_sum, Fin.sum_univ_four]
    by_cases hq : FewIn A q.1 ∧ FewIn A' q.2
    · rw [ite_eq_left hq]
      refine (lowWallVec_le _ A A' s q.1 q.2 Ψ).trans (le_of_eq ?_)
      congr 1
      have x0 : X 0 q = _ := ite_eq_left hq
      have x1 : X 1 q = _ := ite_eq_left hq
      have x2 : X 2 q = _ := ite_eq_left hq
      have x3 : X 3 q = _ := ite_eq_left hq
      rw [x0, x1, x2, x3]
    · rw [ite_eq_right hq]
      have := hX0 0 q
      have := hX0 1 q
      have := hX0 2 q
      have := hX0 3 q
      positivity
  refine (lintegral_combine _ _ X (fun _ => 4) E hXm hX0 (fun _ => by norm_num) hE0 hle hXE).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← Finset.mul_sum, Fin.sum_univ_four]
  change 4 * (400 / (A.card : ℝ) ^ 2 * sqn Ψ + 2 / (A.card : ℝ) * (100 / (A'.card : ℝ) ^ 2 * (P + sqn Ψ)) +
    (16 / (m : ℝ) ^ 2 * sqn Ψ + 8 / (m : ℝ) ^ 3 * pairSum (A ∪ A') Ψ) + 2 / (A.card : ℝ) * (200 / (A'.card : ℝ) * (P + sqn Ψ))) ≤ _
  have hPN : 0 ≤ P + sqn Ψ := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have i1 : 400 / (A.card : ℝ) ^ 2 * sqn Ψ ≤ 400 * (1 / (m : ℝ) ^ 2 * (P + sqn Ψ)) := by
    calc 400 / (A.card : ℝ) ^ 2 * sqn Ψ ≤ 400 / (m : ℝ) ^ 2 * (P + sqn Ψ) := by gcongr; linarith
      _ = _ := by ring
  have i2 : 2 / (A.card : ℝ) * (100 / (A'.card : ℝ) ^ 2 * (P + sqn Ψ)) ≤ 200 * (1 / (m : ℝ) ^ 2 * (P + sqn Ψ)) := by
    calc _ ≤ 2 / 1 * (100 / (m : ℝ) ^ 2 * (P + sqn Ψ)) := by gcongr; linarith
      _ = _ := by ring
  have i3 : 16 / (m : ℝ) ^ 2 * sqn Ψ ≤ 16 * (1 / (m : ℝ) ^ 2 * (P + sqn Ψ)) := by
    calc 16 / (m : ℝ) ^ 2 * sqn Ψ ≤ 16 / (m : ℝ) ^ 2 * (P + sqn Ψ) := by gcongr; linarith
      _ = _ := by ring
  have i4 : 2 / (A.card : ℝ) * (200 / (A'.card : ℝ) * (P + sqn Ψ)) ≤ 400 * (1 / (m : ℝ) ^ 2 * (P + sqn Ψ)) := by
    calc _ ≤ 2 / (m : ℝ) * (200 / (m : ℝ) * (P + sqn Ψ)) := by gcongr
      _ = _ := by ring
  have i5 : 0 ≤ 1 / (m : ℝ) ^ 3 * pairSum (A ∪ A') Ψ := by positivity
  have i6 : 0 ≤ 1 / (m : ℝ) ^ 2 * (P + sqn Ψ) := by positivity
  have e1 : 5000 * ((P + sqn Ψ) / (m : ℝ) ^ 2 + pairSum (A ∪ A') Ψ / (m : ℝ) ^ 3) =
      5000 * (1 / (m : ℝ) ^ 2 * (P + sqn Ψ)) + 5000 * (1 / (m : ℝ) ^ 3 * pairSum (A ∪ A') Ψ) := by ring
  have e2 : 8 / (m : ℝ) ^ 3 * pairSum (A ∪ A') Ψ = 8 * (1 / (m : ℝ) ^ 3 * pairSum (A ∪ A') Ψ) := by ring
  rw [e1, e2]
  linarith

end HubbardPlane
