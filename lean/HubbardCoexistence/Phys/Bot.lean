-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Core
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Variational toolkit for the bottoms `bot A P`
-/

@[expose] public section

namespace HubbardCoexistence.Phys

open scoped BigOperators InnerProductSpace

variable {κ : Type*} [Fintype κ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
lemma nsq_nonneg (ψ : κ → H) : 0 ≤ nsq ψ := Finset.sum_nonneg fun _ _ => by positivity

omit [InnerProductSpace ℝ H] in
lemma nsq_eq_zero {ψ : κ → H} : nsq ψ = 0 ↔ ψ = 0 := by
  unfold nsq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)]
  constructor
  · intro h; funext s; simpa using h s (Finset.mem_univ s)
  · rintro rfl s _; simp

lemma nsq_smul (c : ℝ) (ψ : κ → H) : nsq (fun s => c • ψ s) = c ^ 2 * nsq ψ := by
  unfold nsq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

lemma qf_smul (A : κ → κ → ℝ) (c : ℝ) (ψ : κ → H) : qf A (fun s => c • ψ s) = c ^ 2 * qf A ψ := by
  unfold qf
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]; ring

lemma qf_add_mat (A B : κ → κ → ℝ) (ψ : κ → H) :
    qf (fun s t => A s t + B s t) ψ = qf A ψ + qf B ψ := by
  unfold qf
  simp_rw [add_mul, Finset.sum_add_distrib]

lemma qf_sub_mat (A B : κ → κ → ℝ) (ψ : κ → H) :
    qf (fun s t => A s t - B s t) ψ = qf A ψ - qf B ψ := by
  unfold qf
  simp_rw [sub_mul, Finset.sum_sub_distrib]

lemma qf_mul_mat (c : ℝ) (A : κ → κ → ℝ) (ψ : κ → H) :
    qf (fun s t => c * A s t) ψ = c * qf A ψ := by
  unfold qf
  simp_rw [Finset.mul_sum, mul_assoc]

lemma qf_diag [DecidableEq κ] (D : κ → ℝ) (ψ : κ → H) :
    qf (fun s t => if s = t then D t else 0) ψ = ∑ s, D s * ‖ψ s‖ ^ 2 := by
  unfold qf
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s] <;> simp +contextual [eq_comm]

/-- Crude uniform lower bound, used only for boundedness. -/
lemma neg_le_qf (A : κ → κ → ℝ) (ψ : κ → H) : -(∑ s, ∑ t, |A s t|) * nsq ψ ≤ qf A ψ := by
  unfold qf
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  have h1 : |A s t * ⟪ψ s, ψ t⟫_ℝ| ≤ |A s t| * nsq ψ := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hs : ‖ψ s‖ ^ 2 ≤ nsq ψ :=
      Finset.single_le_sum (f := fun s => ‖ψ s‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ s)
    have ht : ‖ψ t‖ ^ 2 ≤ nsq ψ :=
      Finset.single_le_sum (f := fun s => ‖ψ s‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ t)
    have := abs_real_inner_le_norm (ψ s) (ψ t)
    nlinarith [sq_nonneg (‖ψ s‖ - ‖ψ t‖)]
  linarith [neg_abs_le (A s t * ⟪ψ s, ψ t⟫_ℝ)]

lemma bot_bddBelow (A : κ → κ → ℝ) (P : κ → Prop) :
    BddBelow {r : ℝ | ∃ ψ : κ → ℝ, SuppOn P ψ ∧ nsq ψ = 1 ∧ r = qf A ψ} := by
  refine ⟨-(∑ s, ∑ t, |A s t|), ?_⟩
  rintro r ⟨ψ, _, h1, rfl⟩
  simpa [h1] using neg_le_qf A ψ

lemma bot_mul_nsq_le_real (A : κ → κ → ℝ) (P : κ → Prop) {ψ : κ → ℝ} (hψ : SuppOn P ψ) :
    bot A P * nsq ψ ≤ qf A ψ := by
  rcases (nsq_nonneg ψ).eq_or_lt with h0 | hpos
  · have : ψ = 0 := nsq_eq_zero.mp h0.symm
    subst this
    simp [nsq, qf]
  · set c : ℝ := (Real.sqrt (nsq ψ))⁻¹ with hc
    have hcsq : c ^ 2 * nsq ψ = 1 := by
      rw [hc, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hmem : bot A P ≤ qf A (fun s => c • ψ s) := by
      refine csInf_le (bot_bddBelow A P) ⟨fun s => c • ψ s, ?_, ?_, rfl⟩
      · intro s hs; simp [hψ s hs]
      · rw [nsq_smul, hcsq]
    rw [qf_smul] at hmem
    calc bot A P * nsq ψ ≤ (c ^ 2 * qf A ψ) * nsq ψ := mul_le_mul_of_nonneg_right hmem hpos.le
      _ = (c ^ 2 * nsq ψ) * qf A ψ := by ring
      _ = qf A ψ := by rw [hcsq, one_mul]

/-- The bottom bounds the form for vectors with values in any real inner product space, hence for
every ensemble. -/
theorem bot_mul_nsq_le (A : κ → κ → ℝ) (P : κ → Prop) {ψ : κ → H} (hψ : SuppOn P ψ) :
    bot A P * nsq ψ ≤ qf A ψ := by
  classical
  let W : Submodule ℝ H := Submodule.span ℝ (Set.range ψ)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range ψ)
  let b := stdOrthonormalBasis ℝ W
  have hmem : ∀ s, ψ s ∈ W := fun s => Submodule.subset_span ⟨s, rfl⟩
  let φ : κ → W := fun s => ⟨ψ s, hmem s⟩
  have hin : ∀ s t, ⟪ψ s, ψ t⟫_ℝ = ∑ i, ⟪b i, φ s⟫_ℝ * ⟪b i, φ t⟫_ℝ := by
    intro s t
    have : ⟪ψ s, ψ t⟫_ℝ = ⟪φ s, φ t⟫_ℝ := rfl
    rw [this, ← b.sum_inner_mul_inner (φ s) (φ t)]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  have hq : qf A ψ = ∑ i, qf A (fun s => ⟪b i, φ s⟫_ℝ) := by
    unfold qf
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hn : nsq ψ = ∑ i, nsq (fun s => ⟪b i, φ s⟫_ℝ) := by
    unfold nsq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← real_inner_self_eq_norm_sq, hin]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hq, hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => bot_mul_nsq_le_real A P ?_
  intro s hs
  have : φ s = 0 := Subtype.ext (hψ s hs)
  simp [this]

lemma continuous_qf (A : κ → κ → ℝ) : Continuous fun ψ : κ → ℝ => qf A ψ := by
  unfold qf
  fun_prop

lemma continuous_nsq : Continuous fun ψ : κ → ℝ => nsq ψ := by
  unfold nsq
  fun_prop

/-- The bottom is attained as soon as `P` holds somewhere. -/
theorem exists_minimizer (A : κ → κ → ℝ) {P : κ → Prop} (hP : ∃ s, P s) :
    ∃ ψ : κ → ℝ, SuppOn P ψ ∧ nsq ψ = 1 ∧ qf A ψ = bot A P := by
  classical
  let K : Set (κ → ℝ) := {ψ | SuppOn P ψ ∧ nsq ψ = 1}
  have hclosed : IsClosed K := by
    have h1 : IsClosed {ψ : κ → ℝ | SuppOn P ψ} := by
      have : {ψ : κ → ℝ | SuppOn P ψ} = ⋂ s, {ψ : κ → ℝ | ¬P s → ψ s = 0} := by
        ext ψ; simp [SuppOn]
      rw [this]
      refine isClosed_iInter fun s => ?_
      by_cases hs : P s
      · simp [hs]
      · simpa [hs] using isClosed_eq (continuous_apply s) continuous_const
    exact h1.inter (isClosed_eq continuous_nsq continuous_const)
  have hbdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : κ → ℝ)) (r := 1)).subset ?_
    rintro ψ ⟨_, h1⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro s
    have : ‖ψ s‖ ^ 2 ≤ 1 := h1 ▸
      Finset.single_le_sum (f := fun s => ‖ψ s‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ s)
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp this
  have hcomp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hne : K.Nonempty := by
    obtain ⟨s0, hs0⟩ := hP
    refine ⟨Pi.single s0 1, ?_, ?_⟩
    · intro s hs
      have : s ≠ s0 := fun h => hs (h ▸ hs0)
      simp [this]
    · unfold nsq
      rw [Finset.sum_eq_single s0] <;> simp +contextual
  obtain ⟨ψ, hψ, hmin⟩ := hcomp.exists_isMinOn hne (continuous_qf A).continuousOn
  refine ⟨ψ, hψ.1, hψ.2, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨_, ψ, hψ.1, hψ.2, rfl⟩ ?_
    rintro r ⟨χ, h1, h2, rfl⟩
    exact hmin ⟨h1, h2⟩
  · exact csInf_le (bot_bddBelow A P) ⟨ψ, hψ.1, hψ.2, rfl⟩

/-- Lower bounds for the bottom. -/
theorem le_bot {A : κ → κ → ℝ} {P : κ → Prop} (hP : ∃ s, P s) {c : ℝ}
    (h : ∀ ψ : κ → ℝ, SuppOn P ψ → nsq ψ = 1 → c ≤ qf A ψ) : c ≤ bot A P := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_minimizer A hP
  exact h3 ▸ h ψ h1 h2

/-- Upper bounds for the bottom from any nonzero trial ensemble. -/
theorem bot_le_of_trial {A : κ → κ → ℝ} {P : κ → Prop} {ψ : κ → H} (hψ : SuppOn P ψ)
    (hpos : 0 < nsq ψ) {c : ℝ} (h : qf A ψ ≤ c * nsq ψ) : bot A P ≤ c :=
  le_of_mul_le_mul_right ((bot_mul_nsq_le A P hψ).trans h) hpos

/-- A larger sector has a smaller bottom. -/
theorem bot_anti {A : κ → κ → ℝ} {P Q : κ → Prop} (hPQ : ∀ s, P s → Q s) (hP : ∃ s, P s) :
    bot A Q ≤ bot A P := by
  refine le_bot hP fun ψ h1 h2 => ?_
  have := bot_mul_nsq_le_real A Q (ψ := ψ) fun s hs => h1 s fun h => hs (hPQ s h)
  simpa [h2] using this

/-- Relabelling configurations and changing signs does not change the bottom. -/
theorem bot_congr {κ' : Type*} [Fintype κ'] (e : κ ≃ κ') {A : κ → κ → ℝ} {A' : κ' → κ' → ℝ}
    {P : κ → Prop} {P' : κ' → Prop} (g : κ → ℝ) (hg : ∀ s, g s * g s = 1)
    (hP : ∀ s, P s ↔ P' (e s))
    (hA : ∀ s t, P s → P t → A' (e s) (e t) = g s * g t * A s t) : bot A P = bot A' P' := by
  unfold bot
  congr 1
  ext r
  constructor
  · rintro ⟨ψ, h1, h2, rfl⟩
    refine ⟨fun s' => g (e.symm s') * ψ (e.symm s'), ?_, ?_, ?_⟩
    · intro s' hs'
      have : ¬P (e.symm s') := fun h => hs' (by simpa using (hP _).mp h)
      simp [h1 _ this]
    · rw [← h2]
      unfold nsq
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Equiv.symm_apply_apply, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [sq (g s), hg, one_mul]
    · unfold qf
      conv_rhs => rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun s _ => ?_
      conv_rhs => rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Equiv.symm_apply_apply]
      by_cases hs : P s
      · by_cases ht : P t
        · rw [hA s t hs ht]
          simp only [RCLike.inner_apply, conj_trivial]
          linear_combination (-(A s t * ψ s * ψ t) * (g t * g t)) * hg s - (A s t * ψ s * ψ t) * hg t
        · simp [h1 t ht]
      · simp [h1 s hs]
  · rintro ⟨ψ, h1, h2, rfl⟩
    refine ⟨fun s => g s * ψ (e s), ?_, ?_, ?_⟩
    · intro s hs
      have : ¬P' (e s) := fun h => hs ((hP s).mpr h)
      simp [h1 _ this]
    · rw [← h2]
      unfold nsq
      conv_rhs => rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [sq (g s), hg, one_mul]
    · unfold qf
      conv_lhs => rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun s _ => ?_
      conv_lhs => rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hs : P s
      · by_cases ht : P t
        · rw [hA s t hs ht]
          simp only [RCLike.inner_apply, conj_trivial]
          ring
        · have : ¬P' (e t) := fun h => ht ((hP t).mpr h)
          simp [h1 _ this]
      · have : ¬P' (e s) := fun h => hs ((hP s).mpr h)
        simp [h1 _ this]

/-- Localization identity. For multipliers with `∑_α f_α(s)^2 = 1`, the localized energies sum to the
energy minus half the squared multiplier changes weighted by the matrix elements. -/
theorem ims_identity {α : Type*} [Fintype α] (A : κ → κ → ℝ) (f : α → κ → ℝ)
    (hf : ∀ s, ∑ a, f a s ^ 2 = 1) (ψ : κ → H) :
    ∑ a, qf A (fun s => f a s • ψ s) =
      qf A ψ - (1 / 2) * ∑ s, ∑ t, A s t * (∑ a, (f a s - f a t) ^ 2) * ⟪ψ s, ψ t⟫_ℝ := by
  unfold qf
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : ∑ a, (f a s - f a t) ^ 2 = 2 - 2 * ∑ a, f a s * f a t := by
    have : ∀ a, (f a s - f a t) ^ 2 = f a s ^ 2 + f a t ^ 2 - 2 * (f a s * f a t) := fun a => by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, hf, ← Finset.mul_sum]
    ring
  have h2 : ∑ a, A s t * ⟪f a s • ψ s, f a t • ψ t⟫_ℝ =
      A s t * (∑ a, f a s * f a t) * ⟪ψ s, ψ t⟫_ℝ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [h1, h2]; ring

/-- Schur test for a form with nonnegative symmetric majorant. -/
theorem abs_qf_le_of_row_sum (A : κ → κ → ℝ) (w : κ → ℝ) (ψ : κ → H)
    (hrow : ∀ s, ∑ t, |A s t| ≤ w s) (hcol : ∀ t, ∑ s, |A s t| ≤ w t) :
    |qf A ψ| ≤ ∑ s, w s * ‖ψ s‖ ^ 2 := by
  unfold qf
  calc |∑ s, ∑ t, A s t * ⟪ψ s, ψ t⟫_ℝ|
      ≤ ∑ s, ∑ t, |A s t| * ((‖ψ s‖ ^ 2 + ‖ψ t‖ ^ 2) / 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have := abs_real_inner_le_norm (ψ s) (ψ t)
        nlinarith [sq_nonneg (‖ψ s‖ - ‖ψ t‖)]
    _ = (∑ s, (∑ t, |A s t|) * ‖ψ s‖ ^ 2) / 2 + (∑ t, (∑ s, |A s t|) * ‖ψ t‖ ^ 2) / 2 := by
        have e1 : ∀ s t, |A s t| * ((‖ψ s‖ ^ 2 + ‖ψ t‖ ^ 2) / 2) =
            |A s t| * ‖ψ s‖ ^ 2 / 2 + |A s t| * ‖ψ t‖ ^ 2 / 2 := fun s t => by ring
        simp_rw [e1, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul, Finset.sum_div]
        congr 1
        exact Finset.sum_comm
    _ ≤ (∑ s, w s * ‖ψ s‖ ^ 2) / 2 + (∑ s, w s * ‖ψ s‖ ^ 2) / 2 := by
        gcongr with s _ t _
        · exact hrow s
        · exact hcol t
    _ = ∑ s, w s * ‖ψ s‖ ^ 2 := by ring

end HubbardCoexistence.Phys
