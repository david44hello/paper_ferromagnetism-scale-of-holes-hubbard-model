-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Bot
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-!
# Signed partial maps as matrices, and forms of localized matrices
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Rot

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Matrix of the partial map `f` with domain `p` and amplitudes `a`. -/
def pm (p : κ → Prop) [DecidablePred p] (f : κ → κ) (a : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun c' c => if p c ∧ c' = f c then a c else 0

omit [Fintype κ] in
lemma pm_apply (p : κ → Prop) [DecidablePred p] (f : κ → κ) (a : κ → ℝ) (c' c : κ) :
    pm p f a c' c = if p c ∧ c' = f c then a c else 0 := rfl

lemma pm_mul (p q : κ → Prop) [DecidablePred p] [DecidablePred q] (f g : κ → κ) (a b : κ → ℝ) :
    pm q g b * pm p f a = pm (fun c => p c ∧ q (f c)) (fun c => g (f c)) (fun c => b (f c) * a c) := by
  ext c' c
  rw [Matrix.mul_apply, pm_apply]
  rw [Finset.sum_eq_single (f c)]
  · simp only [pm_apply, and_true]
    by_cases h1 : p c <;> by_cases h2 : q (f c) <;> by_cases h3 : c' = g (f c) <;> simp [h1, h2, h3]
  · intro d _ hd
    simp [pm_apply, hd]
  · simp

omit [Fintype κ] in
lemma pm_congr {p q : κ → Prop} [DecidablePred p] [DecidablePred q] {f g : κ → κ} {a b : κ → ℝ}
    (h1 : ∀ c, p c ↔ q c) (h2 : ∀ c, p c → f c = g c) (h3 : ∀ c, p c → a c = b c) :
    pm p f a = pm q g b := by
  ext c' c
  rw [pm_apply, pm_apply]
  by_cases h : p c
  · have h' := (h1 c).mp h
    simp [h, h', h2 c h, h3 c h]
  · have h' : ¬q c := fun hq => h ((h1 c).mpr hq)
    simp [h, h']

omit [Fintype κ] in
/-- A partial map with an inverse has the transposed matrix of the inverse. -/
lemma pm_transpose {p q : κ → Prop} [DecidablePred p] [DecidablePred q] {f g : κ → κ} {a b : κ → ℝ}
    (h1 : ∀ c, p c → q (f c) ∧ g (f c) = c ∧ b (f c) = a c)
    (h2 : ∀ c, q c → p (g c) ∧ f (g c) = c ∧ a (g c) = b c) : (pm p f a)ᵀ = pm q g b := by
  ext c c'
  rw [Matrix.transpose_apply, pm_apply, pm_apply]
  by_cases h : p c ∧ c' = f c
  · obtain ⟨hp, rfl⟩ := h
    obtain ⟨a1, a2, a3⟩ := h1 c hp
    simp [hp, a1, a2, a3]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨hq, rfl⟩
    obtain ⟨a1, a2, a3⟩ := h2 c' hq
    exact h ⟨a1, a2.symm⟩

lemma pm_norm_le {p : κ → Prop} [DecidablePred p] {f : κ → κ} {a : κ → ℝ}
    (hf : ∀ c d, p c → p d → f c = f d → c = d) (ha : ∀ c, p c → a c * a c = 1) :
    ‖pm p f a‖ ≤ 1 := by
  have h : (pm p f a)ᴴ * pm p f a = Matrix.diagonal fun c => if p c then (1 : ℝ) else 0 := by
    ext c d
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [Matrix.conjTranspose_apply, star_trivial, pm_apply]
    rw [Finset.sum_eq_single (f d)]
    · by_cases hd : p d
      · by_cases hc : c = d
        · subst hc; simp [hd, ha c hd]
        · have : ¬(p c ∧ f d = f c) := fun h => hc (hf c d h.1 hd h.2.symm)
          simp [this, hc]
      · by_cases hc : c = d
        · subst hc; simp [hd]
        · simp [hd, hc]
    · intro e _ he
      simp [he]
    · simp
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (pm p f a)
  rw [h, Matrix.l2_opNorm_diagonal] at h1
  have h2 : ‖fun c => if p c then (1 : ℝ) else 0‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro c
    split_ifs <;> simp
  rw [h1] at h2
  nlinarith [norm_nonneg (pm p f a)]

/-! ### Forms -/

/-- The bilinear form of a matrix. -/
def bf (A : Matrix κ κ ℝ) (φ ψ : κ → ℝ) : ℝ := φ ⬝ᵥ (A *ᵥ ψ)

omit [DecidableEq κ] in
lemma qf_eq_bf (A : Matrix κ κ ℝ) (ψ : κ → ℝ) : qf A ψ = bf A ψ ψ := by
  simp only [qf, bf, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

omit [DecidableEq κ] in
lemma bf_eq_sum (A : Matrix κ κ ℝ) (φ ψ : κ → ℝ) : bf A φ ψ = ∑ s, ∑ t, φ s * A s t * ψ t := by
  simp only [bf, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

omit [DecidableEq κ] in
lemma nsq_eq_dot (ψ : κ → ℝ) : nsq ψ = ψ ⬝ᵥ ψ := by
  simp only [nsq, dotProduct, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun _ _ => sq _

omit [DecidableEq κ] in
lemma bf_transpose (A : Matrix κ κ ℝ) (φ ψ : κ → ℝ) : bf Aᵀ φ ψ = bf A ψ φ := by
  rw [bf, bf, Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]

omit [DecidableEq κ] in
lemma bf_add (A B : Matrix κ κ ℝ) (φ ψ : κ → ℝ) : bf (A + B) φ ψ = bf A φ ψ + bf B φ ψ := by
  simp [bf, Matrix.add_mulVec, dotProduct_add]

omit [DecidableEq κ] in
lemma bf_sub (A B : Matrix κ κ ℝ) (φ ψ : κ → ℝ) : bf (A - B) φ ψ = bf A φ ψ - bf B φ ψ := by
  simp [bf, Matrix.sub_mulVec, dotProduct_sub]

omit [DecidableEq κ] in
lemma bf_smul (r : ℝ) (A : Matrix κ κ ℝ) (φ ψ : κ → ℝ) : bf (r • A) φ ψ = r * bf A φ ψ := by
  simp [bf, Matrix.smul_mulVec, dotProduct_smul]

omit [DecidableEq κ] in
lemma bf_sum {β : Type*} (B : Finset β) (f : β → Matrix κ κ ℝ) (φ ψ : κ → ℝ) :
    bf (∑ i ∈ B, f i) φ ψ = ∑ i ∈ B, bf (f i) φ ψ := by
  simp [bf, Matrix.sum_mulVec, dotProduct_sum]

omit [DecidableEq κ] in
lemma nsq_eq_norm (ψ : κ → ℝ) : nsq ψ = ‖(WithLp.toLp 2 ψ : EuclideanSpace ℝ κ)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma abs_bf_le (A : Matrix κ κ ℝ) (φ ψ : κ → ℝ) {l : ℝ} (hl : 0 < l) :
    |bf A φ ψ| ≤ ‖A‖ * ((l * nsq φ + nsq ψ / l) / 2) := by
  have h1 : bf A φ ψ = ⟪(WithLp.toLp 2 φ : EuclideanSpace ℝ κ),
      (WithLp.toLp 2 (A *ᵥ ψ) : EuclideanSpace ℝ κ)⟫_ℝ := by
    rw [bf, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  have h2 := abs_real_inner_le_norm (WithLp.toLp 2 φ : EuclideanSpace ℝ κ)
    (WithLp.toLp 2 (A *ᵥ ψ) : EuclideanSpace ℝ κ)
  have h3 := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 ψ : EuclideanSpace ℝ κ)
  rw [h1, nsq_eq_norm φ, nsq_eq_norm ψ]
  set a := ‖(WithLp.toLp 2 φ : EuclideanSpace ℝ κ)‖
  set b := ‖(WithLp.toLp 2 ψ : EuclideanSpace ℝ κ)‖
  have h4 : a * b ≤ (l * a ^ 2 + b ^ 2 / l) / 2 := by
    have h5 : 0 ≤ (l * a - b) ^ 2 / l := by positivity
    have h6 : (l * a - b) ^ 2 / l = l * a ^ 2 + b ^ 2 / l - 2 * (a * b) := by
      field_simp; ring
    linarith
  calc _ ≤ _ := h2
    _ ≤ a * (‖A‖ * b) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = ‖A‖ * (a * b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

/-- Weight of `ψ` on `p`. -/
def wt (p : κ → Prop) [DecidablePred p] (ψ : κ → ℝ) : ℝ := ∑ c, if p c then ψ c ^ 2 else 0

omit [DecidableEq κ] in
lemma nsq_restrict (p : κ → Prop) [DecidablePred p] (ψ : κ → ℝ) :
    nsq (fun c => if p c then ψ c else 0) = wt p ψ := by
  unfold nsq wt
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : p c <;> simp [h]

/-- Form of a matrix whose nonzero entries have both ends in `p`. -/
lemma abs_bf_local_both {A : Matrix κ κ ℝ} {p : κ → Prop} [DecidablePred p]
    (h : ∀ c' c, A c' c ≠ 0 → p c' ∧ p c) (ψ : κ → ℝ) : |bf A ψ ψ| ≤ ‖A‖ * wt p ψ := by
  have e : bf A ψ ψ = bf A (fun c => if p c then ψ c else 0) (fun c => if p c then ψ c else 0) := by
    rw [bf_eq_sum, bf_eq_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases hA : A s t = 0
    · simp [hA]
    · simp [(h s t hA).1, (h s t hA).2]
  have := abs_bf_le A (fun c => if p c then ψ c else 0) (fun c => if p c then ψ c else 0) one_pos
  rw [e]
  rw [nsq_restrict] at this
  refine this.trans (le_of_eq ?_)
  ring

/-- Form of a matrix whose nonzero entries have the left end in `p`. -/
lemma abs_bf_local_left {A : Matrix κ κ ℝ} {p : κ → Prop} [DecidablePred p]
    (h : ∀ c' c, A c' c ≠ 0 → p c') (ψ : κ → ℝ) {l : ℝ} (hl : 0 < l) :
    |bf A ψ ψ| ≤ ‖A‖ * ((l * wt p ψ + nsq ψ / l) / 2) := by
  have e : bf A ψ ψ = bf A (fun c => if p c then ψ c else 0) ψ := by
    rw [bf_eq_sum, bf_eq_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases hA : A s t = 0
    · simp [hA]
    · simp [h s t hA]
  have := abs_bf_le A (fun c => if p c then ψ c else 0) ψ hl
  rw [e]
  rwa [nsq_restrict] at this

end HubbardCoexistence.Phys.Rot
