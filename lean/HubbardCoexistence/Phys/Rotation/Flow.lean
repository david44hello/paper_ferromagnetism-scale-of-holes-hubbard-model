-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Rotation.Sums
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic

/-!
# The rotation

The generator `S = (V₊ - V₋) / U`, the orthogonal matrix `exp (-S)`, and the rotated Hamiltonian in
terms of the hop matrices.
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Rot

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The part of the hopping that changes the number of defects by `2 ε`. -/
def Vop (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] (ε : SignType) :
    Matrix (TagConf V) (TagConf V) ℝ := -∑ b ∈ bonds G, hopM s ε b

/-- The number of defects as a diagonal matrix. -/
def defM (V : Type*) [Fintype V] [DecidableEq V] : Matrix (TagConf V) (TagConf V) ℝ :=
  Matrix.diagonal fun c => (defects c.2 : ℝ)

/-- The generator, without the factor `1 / U`. -/
def genM (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (TagConf V) (TagConf V) ℝ := Vop s G 1 - Vop s G (-1)

variable (s : SignRule (V × Fin 2)) (G : SimpleGraph V) [DecidableRel G.Adj]

lemma vop_transpose (ε : SignType) : (Vop s G ε)ᵀ = Vop s G (-ε) := by
  unfold Vop
  rw [Matrix.transpose_neg, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_nbij' Bond.rev Bond.rev ?_ ?_ ?_ ?_ ?_
  · intro b hb
    rw [mem_bonds] at hb ⊢
    exact hb.symm
  · intro b hb
    rw [mem_bonds] at hb ⊢
    exact hb.symm
  · intro b _; rfl
  · intro b _; rfl
  · intro b _; exact hopM_transpose s ε b

lemma genM_transpose : (genM s G)ᵀ = -genM s G := by
  unfold genM
  rw [Matrix.transpose_sub, vop_transpose, vop_transpose, neg_neg, neg_sub]

lemma cm_hopM_defM (ε : SignType) (b : Bond V) :
    cm (hopM s ε b) (defM V) = (-(2 * (ε : ℝ))) • hopM s ε b := by
  ext c' c
  simp only [cm, defM, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul]
  by_cases h : hopM s ε b c' c = 0
  · simp [h]
  · obtain ⟨h1, rfl⟩ := hopM_ne_zero h
    have h2 : ((defects (hopMap b c).2 : ℤ) : ℝ) = ((defects c.2 + 2 * (ε : ℤ) : ℤ) : ℝ) := by
      rw [defects_hopMap h1]
    push_cast at h2
    rw [h2]
    ring

lemma cm_vop_defM (ε : SignType) :
    cm (Vop s G ε) (defM V) = (-(2 * (ε : ℝ))) • Vop s G ε := by
  have h : Vop s G ε = ∑ b ∈ bonds G, -hopM s ε b := by rw [Vop, Finset.sum_neg_distrib]
  rw [h, cm_sum_left, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have : cm (-hopM s ε b) (defM V) = -cm (hopM s ε b) (defM V) := by simp only [cm]; noncomm_ring
  rw [this, cm_hopM_defM, smul_neg]

lemma cm_smul_left {A : Type*} [Ring A] [Algebra ℝ A] (r : ℝ) (X Y : A) :
    cm (r • X) Y = r • cm X Y := by
  simp only [cm, smul_mul_assoc, mul_smul_comm, smul_sub]

lemma cm_smul_right {A : Type*} [Ring A] [Algebra ℝ A] (r : ℝ) (X Y : A) :
    cm X (r • Y) = r • cm X Y := by
  simp only [cm, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- `[S, H₀] = -(V₊ + V₋)`. -/
lemma cm_gen_onsite {U : ℝ} (hU : U ≠ 0) :
    cm (U⁻¹ • genM s G) ((U / 2) • defM V) = -(Vop s G 1 + Vop s G (-1)) := by
  have h1 : cm (genM s G) (defM V) = cm (Vop s G 1) (defM V) - cm (Vop s G (-1)) (defM V) := by
    simp only [genM, cm]; noncomm_ring
  rw [cm_smul_left, cm_smul_right, h1, cm_vop_defM, cm_vop_defM, smul_smul]
  have h2 : U⁻¹ * (U / 2) = 1 / 2 := by field_simp
  rw [h2]
  ext c' c
  simp
  ring

/-- `½ [S, V₊ + V₋] = [V₊, V₋] / U`. -/
lemma cm_gen_half (U : ℝ) :
    (1 / 2 : ℝ) • cm (U⁻¹ • genM s G) (Vop s G 1 + Vop s G (-1)) =
      U⁻¹ • cm (Vop s G 1) (Vop s G (-1)) := by
  have h : cm (genM s G) (Vop s G 1 + Vop s G (-1)) = (2 : ℝ) • cm (Vop s G 1) (Vop s G (-1)) := by
    rw [two_smul]; simp only [genM, cm]; noncomm_ring
  rw [cm_smul_left, h, smul_smul, smul_smul]
  congr 1
  ring

lemma bf_cm_gen_zero (U : ℝ) (ψ : TagConf V → ℝ) :
    bf (cm (U⁻¹ • genM s G) (Vop s G 0)) ψ ψ =
      2 * U⁻¹ * bf (cm (Vop s G 1) (Vop s G 0)) ψ ψ := by
  have h1 : cm (genM s G) (Vop s G 0) =
      cm (Vop s G 1) (Vop s G 0) - cm (Vop s G (-1)) (Vop s G 0) := by
    simp only [genM, cm]; noncomm_ring
  have h2 : (cm (Vop s G (-1)) (Vop s G 0))ᵀ = (-1 : ℝ) • cm (Vop s G 1) (Vop s G 0) := by
    simp only [cm, Matrix.transpose_sub, Matrix.transpose_mul, vop_transpose, neg_neg, neg_zero]
    rw [neg_one_smul]; abel
  have h3 : bf (cm (Vop s G (-1)) (Vop s G 0)) ψ ψ = -bf (cm (Vop s G 1) (Vop s G 0)) ψ ψ := by
    rw [← bf_transpose, h2, bf_smul]; ring
  rw [cm_smul_left, bf_smul, h1, bf_sub, h3]
  ring

lemma cm_vop (ε ε' : SignType) :
    cm (Vop s G ε) (Vop s G ε') = cm (∑ b ∈ bonds G, hopM s ε b) (∑ b ∈ bonds G, hopM s ε' b) := by
  simp only [Vop, cm]; noncomm_ring

/-! ### Size of the remainder -/

variable {G} {Δ : ℕ}

lemma norm_nested_le (hG : DegLe G Δ) (g : Bond V → Matrix (TagConf V) (TagConf V) ℝ)
    (hg : ∀ b, ‖g b‖ ≤ 3)
    (hgh : ∀ b b' ε, ¬Touch b b' → cm (hopM s ε b) (g b') = 0) :
    ‖cm (genM s G) (cm (genM s G) (∑ b ∈ bonds G, g b))‖ ≤ 27648 * Δ ^ 3 * Fintype.card V := by
  let t : Bond V → Matrix (TagConf V) (TagConf V) ℝ := fun b => hopM s (-1) b - hopM s 1 b
  have ht : genM s G = ∑ b ∈ bonds G, t b := by
    simp only [genM, Vop, t, Finset.sum_sub_distrib]; abel
  have ht3 : ∀ b, ‖t b‖ ≤ 3 := fun b => by
    refine (norm_sub_le _ _).trans ?_
    linarith [hopM_norm_le s (-1) b, hopM_norm_le s 1 b]
  have htg : ∀ b b', ¬Touch b b' → cm (t b) (g b') = 0 := by
    intro b b' h
    have : cm (t b) (g b') = cm (hopM s (-1) b) (g b') - cm (hopM s 1 b) (g b') := by
      simp only [t, cm]; noncomm_ring
    rw [this, hgh _ _ _ h, hgh _ _ _ h, sub_zero]
  have htt : ∀ b b', ¬Touch b b' → cm (t b) (t b') = 0 := by
    intro b b' h
    have : cm (t b) (t b') = cm (hopM s (-1) b) (hopM s (-1) b') - cm (hopM s (-1) b) (hopM s 1 b') -
        (cm (hopM s 1 b) (hopM s (-1) b') - cm (hopM s 1 b) (hopM s 1 b')) := by
      simp only [t, cm]; noncomm_ring
    rw [this]
    simp only [cm_hopM s _ _ _ _ h, sub_zero]
  have hgt : ∀ b b', ¬Touch b b' → cm (g b) (t b') = 0 := by
    intro b b' h
    have h1 := htg b' b fun h' => h h'.symm
    have h2 : cm (g b) (t b') = -cm (t b') (g b) := by simp only [cm]; noncomm_ring
    rw [h2, h1, neg_zero]
  rw [ht]
  have h := norm_cm_cm_le (bonds G) Touch (card_touch_le hG) t t g (n := 3) (by norm_num)
    ht3 ht3 hg htg htt hgt
  refine h.trans ?_
  have h1 := card_bonds_le hG
  have h2 : (0 : ℝ) ≤ 8 * 3 ^ 3 * ((8 * Δ : ℕ) : ℝ) ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_left h1 h2).trans (le_of_eq ?_)
  push_cast
  ring

lemma norm_nested_pm_le (hG : DegLe G Δ) :
    ‖cm (genM s G) (cm (genM s G) (Vop s G 1 + Vop s G (-1)))‖ ≤
      27648 * Δ ^ 3 * Fintype.card V := by
  have h : Vop s G 1 + Vop s G (-1) = ∑ b ∈ bonds G, (-hopM s 1 b - hopM s (-1) b) := by
    simp only [Vop, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; abel
  rw [h]
  refine norm_nested_le s hG _ (fun b => ?_) (fun b b' ε ht => ?_)
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    linarith [hopM_norm_le s (-1) b, hopM_norm_le s 1 b]
  · have : cm (hopM s ε b) (-hopM s 1 b' - hopM s (-1) b') =
        -cm (hopM s ε b) (hopM s 1 b') - cm (hopM s ε b) (hopM s (-1) b') := by
      simp only [cm]; noncomm_ring
    rw [this, cm_hopM s _ _ _ _ ht, cm_hopM s _ _ _ _ ht]
    simp

lemma norm_nested_all_le (hG : DegLe G Δ) :
    ‖cm (genM s G) (cm (genM s G) (Vop s G 0 + Vop s G 1 + Vop s G (-1)))‖ ≤
      27648 * Δ ^ 3 * Fintype.card V := by
  have h : Vop s G 0 + Vop s G 1 + Vop s G (-1) =
      ∑ b ∈ bonds G, (-hopM s 0 b - hopM s 1 b - hopM s (-1) b) := by
    simp only [Vop, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; abel
  rw [h]
  refine norm_nested_le s hG _ (fun b => ?_) (fun b b' ε ht => ?_)
  · refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le (-hopM s 0 b) (hopM s 1 b)
    rw [norm_neg] at this
    linarith [hopM_norm_le s (-1) b, hopM_norm_le s 1 b, hopM_norm_le s 0 b]
  · have : cm (hopM s ε b) (-hopM s 0 b' - hopM s 1 b' - hopM s (-1) b') =
        -cm (hopM s ε b) (hopM s 0 b') - cm (hopM s ε b) (hopM s 1 b') -
          cm (hopM s ε b) (hopM s (-1) b') := by
      simp only [cm]; noncomm_ring
    rw [this, cm_hopM s _ _ _ _ ht, cm_hopM s _ _ _ _ ht, cm_hopM s _ _ _ _ ht]
    simp

/-! ### The rotation matrix -/

variable (G)

/-- The rotation `exp (-S)`. -/
def rotM (U : ℝ) : Matrix (TagConf V) (TagConf V) ℝ :=
  NormedSpace.exp ((1 : ℝ) • (-(U⁻¹ • genM s G)))

/-- Its inverse `exp S`. -/
def rotM' (U : ℝ) : Matrix (TagConf V) (TagConf V) ℝ :=
  NormedSpace.exp ((1 : ℝ) • (U⁻¹ • genM s G))

lemma star_gen (U : ℝ) : star (U⁻¹ • genM s G) = -(U⁻¹ • genM s G) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_smul, genM_transpose, smul_neg]

lemma rotM_transpose (U : ℝ) : (rotM s G U)ᵀ = rotM' s G U := by
  unfold rotM rotM'
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_neg, Matrix.transpose_smul,
    genM_transpose]
  simp only [smul_neg, neg_neg]

omit [Fintype V] [DecidableEq V] in
lemma exp_neg_mul_exp {κ : Type*} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℝ) :
    NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  have h : Commute (-X) X := (Commute.refl X).neg_left
  rw [← Matrix.exp_add_of_commute _ _ h, neg_add_cancel, NormedSpace.exp_zero]

omit [Fintype V] [DecidableEq V] in
lemma exp_mul_exp_neg {κ : Type*} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℝ) :
    NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  have h : Commute X (-X) := (Commute.refl X).neg_right
  rw [← Matrix.exp_add_of_commute _ _ h, add_neg_cancel, NormedSpace.exp_zero]

lemma rotM_mul_rotM' (U : ℝ) : rotM s G U * rotM' s G U = 1 := by
  unfold rotM rotM'
  rw [smul_neg, exp_neg_mul_exp]

lemma rotM'_mul_rotM (U : ℝ) : rotM' s G U * rotM s G U = 1 := by
  unfold rotM rotM'
  rw [smul_neg, exp_mul_exp_neg]

lemma bf_rotM (U : ℝ) (A : Matrix (TagConf V) (TagConf V) ℝ) (ψ : TagConf V → ℝ) :
    bf A (rotM s G U *ᵥ ψ) (rotM s G U *ᵥ ψ) = bf (cexp (U⁻¹ • genM s G) A 1) ψ ψ := by
  have h : cexp (U⁻¹ • genM s G) A 1 = (rotM s G U)ᵀ * A * rotM s G U := by
    rw [rotM_transpose]; rfl
  rw [h, bf, bf, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec ψ,
    Matrix.vecMul_transpose]

/-- The rotation as a bijection of functions. -/
def rotE (U : ℝ) : (TagConf V → ℝ) ≃ₗ[ℝ] (TagConf V → ℝ) :=
  Matrix.toLin'OfInv (rotM'_mul_rotM s G U) (rotM_mul_rotM' s G U)

lemma rotE_apply (U : ℝ) (ψ : TagConf V → ℝ) : rotE s G U ψ = rotM s G U *ᵥ ψ := rfl

lemma nsq_rotE (U : ℝ) (ψ : TagConf V → ℝ) : nsq (rotE s G U ψ) = nsq ψ := by
  rw [rotE_apply, nsq_eq_dot, nsq_eq_dot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    rotM_transpose, Matrix.mulVec_mulVec, rotM'_mul_rotM, Matrix.one_mulVec]

/-- The rotation keeps every sector that the hops keep. -/
lemma suppOn_rotE (U : ℝ) (P : TagConf V → Prop)
    (hP : ∀ ε b c, HopCond ε b c → (P (hopMap b c) ↔ P c)) (ψ : TagConf V → ℝ) :
    SuppOn P ψ ↔ SuppOn P (rotE s G U ψ) := by
  classical
  let Q : Matrix (TagConf V) (TagConf V) ℝ := Matrix.diagonal fun c => if P c then 1 else 0
  have hQ : ∀ φ : TagConf V → ℝ, SuppOn P φ ↔ Q *ᵥ φ = φ := by
    intro φ
    rw [funext_iff]
    refine forall_congr' fun c => ?_
    rw [Matrix.mulVec_diagonal]
    by_cases h : P c <;> simp [h, eq_comm]
  have h1 : ∀ ε b, Commute Q (hopM s ε b) := by
    intro ε b
    ext c' c
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : hopM s ε b c' c = 0
    · simp [h]
    · obtain ⟨h2, rfl⟩ := hopM_ne_zero h
      simp only [hP ε b c h2]
      ring
  have h2 : ∀ ε, Commute Q (Vop s G ε) := fun ε =>
    (Commute.sum_right _ _ _ fun b _ => h1 ε b).neg_right
  have h3 : Commute Q (rotM s G U) := by
    unfold rotM genM
    exact ((((h2 1).sub_right (h2 (-1))).smul_right _).neg_right.smul_right _).exp_right
  have h4 : ∀ φ, Q *ᵥ (rotM s G U *ᵥ φ) = rotM s G U *ᵥ (Q *ᵥ φ) := by
    intro φ
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h3.eq]
  rw [hQ, hQ, rotE_apply, h4]
  constructor
  · intro h; rw [h]
  · intro h; exact (rotE s G U).injective h

/-! ### The rotated form -/

variable {G}

/-- The constant of the rotated form. -/
def rotC (Δ : ℕ) : ℝ := 128 * Δ ^ 2 + 55296 * Δ ^ 3 + 32768 * Δ ^ 2 * (Δ ^ 2 + 1) + 1

lemma rotated_remainder (hG : DegLe G Δ) {U : ℝ} (hU : 1 ≤ U) :
    ‖cexp (U⁻¹ • genM s G) ((U / 2) • defM V + (Vop s G 0 + Vop s G 1 + Vop s G (-1))) 1 -
      ((U / 2) • defM V + Vop s G 0 + cm (U⁻¹ • genM s G) (Vop s G 0) +
        U⁻¹ • cm (Vop s G 1) (Vop s G (-1)))‖ ≤ 55296 * Δ ^ 3 * Fintype.card V / U ^ 2 := by
  have hU0 : (0 : ℝ) < U := by linarith
  have h := cexp_rotated (star_gen s G U) (cm_gen_onsite s G hU0.ne')
    (Z := Vop s G 0) (P := Vop s G 1) (M := Vop s G (-1))
  rw [cm_gen_half] at h
  refine h.trans ?_
  have h1 : ∀ X : Matrix (TagConf V) (TagConf V) ℝ,
      ‖cm (U⁻¹ • genM s G) (cm (U⁻¹ • genM s G) X)‖ =
        ‖cm (genM s G) (cm (genM s G) X)‖ / U ^ 2 := by
    intro X
    rw [cm_smul_left, cm_smul_left, cm_smul_right, smul_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    field_simp
  rw [h1, h1, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith [norm_nested_pm_le s hG, norm_nested_all_le s hG]

/-- Collection of the three error terms. -/
lemma rotated_arith {U d N n D R a b x : ℝ} (hU : 1 ≤ U) (hd : 0 ≤ d) (hN : 0 ≤ N) (hn : 0 ≤ n)
    (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hx : |x| ≤ 55296 * d ^ 3 * N / U ^ 2 * n) (hb : |b| ≤ 128 * d ^ 2 * R)
    (ha : |a| ≤ U ^ 2 / (1024 * (d ^ 2 + 1)) * (64 * d ^ 2 * D) +
      16 * d ^ 2 * N * (n / (U ^ 2 / (1024 * (d ^ 2 + 1))))) :
    |x + 2 * U⁻¹ * a + U⁻¹ * b| ≤
      (128 * d ^ 2 + 55296 * d ^ 3 + 32768 * d ^ 2 * (d ^ 2 + 1) + 1) / U * R + U / 8 * D +
        (128 * d ^ 2 + 55296 * d ^ 3 + 32768 * d ^ 2 * (d ^ 2 + 1) + 1) * N / U ^ 2 * n := by
  have hU0 : (0 : ℝ) < U := by linarith
  have hΔ : 0 < d ^ 2 + 1 := by positivity
  have hUi : 0 < U⁻¹ := by positivity
  have t1 : |U⁻¹ * b| ≤ 128 * d ^ 2 / U * R := by
    rw [abs_mul, abs_of_pos hUi]
    refine (mul_le_mul_of_nonneg_left hb hUi.le).trans (le_of_eq ?_)
    field_simp
  have t2 : |2 * U⁻¹ * a| ≤ U / 8 * D + 32768 * d ^ 2 * (d ^ 2 + 1) * N / U ^ 2 * n := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * U⁻¹)]
    refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · have h1 : 2 * U⁻¹ * (U ^ 2 / (1024 * (d ^ 2 + 1)) * (64 * d ^ 2 * D)) =
          U / 8 * D * (d ^ 2 / (d ^ 2 + 1)) := by
        field_simp; ring
      rw [h1]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one hΔ]; linarith
    · have h1 : 2 * U⁻¹ * (16 * d ^ 2 * N * (n / (U ^ 2 / (1024 * (d ^ 2 + 1))))) =
          32768 * d ^ 2 * (d ^ 2 + 1) * N / U ^ 2 * n * U⁻¹ := by
        field_simp; ring
      rw [h1]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hU)
  have t3 : (128 * d ^ 2 + 55296 * d ^ 3 + 32768 * d ^ 2 * (d ^ 2 + 1) + 1) / U * R =
      128 * d ^ 2 / U * R + (55296 * d ^ 3 + 32768 * d ^ 2 * (d ^ 2 + 1) + 1) / U * R := by
    ring
  have t4 : (128 * d ^ 2 + 55296 * d ^ 3 + 32768 * d ^ 2 * (d ^ 2 + 1) + 1) * N / U ^ 2 * n =
      55296 * d ^ 3 * N / U ^ 2 * n + 32768 * d ^ 2 * (d ^ 2 + 1) * N / U ^ 2 * n +
        (128 * d ^ 2 + 1) * N / U ^ 2 * n := by
    ring
  have t5 : 0 ≤ (55296 * d ^ 3 + 32768 * d ^ 2 * (d ^ 2 + 1) + 1) / U * R := by positivity
  have t6 : 0 ≤ (128 * d ^ 2 + 1) * N / U ^ 2 * n := by positivity
  rw [t3, t4]
  refine (abs_add_le _ _).trans ?_
  have t7 := abs_add_le x (2 * U⁻¹ * a)
  linarith

/-- The rotated form minus its remainder. -/
lemma bf_rotated_main (U : ℝ) (ψ : TagConf V → ℝ) :
    bf ((U / 2) • defM V + Vop s G 0 + cm (U⁻¹ • genM s G) (Vop s G 0) +
        U⁻¹ • cm (Vop s G 1) (Vop s G (-1))) ψ ψ =
      bf ((U / 2) • defM V) ψ ψ + bf (Vop s G 0) ψ ψ +
        2 * U⁻¹ * bf (cm (Vop s G 1) (Vop s G 0)) ψ ψ +
          U⁻¹ * bf (cm (Vop s G 1) (Vop s G (-1))) ψ ψ := by
  rw [bf_add, bf_add, bf_add, bf_cm_gen_zero, bf_smul U⁻¹]

theorem rotated_form (hG : DegLe G Δ) {U : ℝ} (hU : 1 ≤ U) (ψ : TagConf V → ℝ) :
    |bf ((U / 2) • defM V + (Vop s G 0 + Vop s G 1 + Vop s G (-1))) (rotE s G U ψ) (rotE s G U ψ) -
        (bf ((U / 2) • defM V) ψ ψ + bf (Vop s G 0) ψ ψ - U⁻¹ * bf (exchM s G) ψ ψ)| ≤
      rotC Δ / U * (∑ c, (udf c : ℝ) * ψ c ^ 2) +
        U / 8 * (∑ c, ((Finset.univ.filter fun z => Dbl z c).card : ℝ) * ψ c ^ 2) +
          rotC Δ * Fintype.card V / U ^ 2 * nsq ψ := by
  have hU0 : (0 : ℝ) < U := by linarith
  have hD0 : 0 ≤ ∑ c, ((Finset.univ.filter fun z => Dbl z c).card : ℝ) * ψ c ^ 2 :=
    Finset.sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hR0 : 0 ≤ ∑ c, (udf c : ℝ) * ψ c ^ 2 :=
    Finset.sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have e2 := abs_bf_le (cexp (U⁻¹ • genM s G) ((U / 2) • defM V +
      (Vop s G 0 + Vop s G 1 + Vop s G (-1))) 1 -
      ((U / 2) • defM V + Vop s G 0 + cm (U⁻¹ • genM s G) (Vop s G 0) +
        U⁻¹ • cm (Vop s G 1) (Vop s G (-1)))) ψ ψ one_pos
  have e2' : (1 * nsq ψ + nsq ψ / 1) / 2 = nsq ψ := by ring
  rw [e2'] at e2
  replace e2 := e2.trans (mul_le_mul_of_nonneg_right (rotated_remainder s hG hU) (nsq_nonneg ψ))
  have e3 := exchange_bound hG s ψ
  rw [← cm_vop, bf_add] at e3
  have hl : 0 < U ^ 2 / (1024 * ((Δ : ℝ) ^ 2 + 1)) := by positivity
  have e4 := cross_bound hG s ψ hl
  rw [← cm_vop] at e4
  have key := rotated_arith hU (Nat.cast_nonneg Δ) (Nat.cast_nonneg (Fintype.card V)) (nsq_nonneg ψ)
    hD0 hR0 e2 e3 e4
  rw [rotE_apply, bf_rotM]
  refine (le_of_eq (congrArg abs ?_)).trans key
  rw [bf_sub, bf_rotated_main]
  ring

end HubbardCoexistence.Phys.Rot
