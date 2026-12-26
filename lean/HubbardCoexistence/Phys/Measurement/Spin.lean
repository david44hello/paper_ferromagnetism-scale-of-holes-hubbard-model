-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Crossover.Singlet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib

/-! # Transport, vacancy projections and weighted exchange sums as operators -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Measurement

open scoped BigOperators InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complex amplitudes on the projected configurations. -/
abbrev Amp (V : Type*) [Fintype V] : Type _ := EuclideanSpace ℂ (TJConf V)

omit [Fintype V] in
lemma sw_sw (x y : V) (η : TJConf V) : swapAt x y (swapAt x y η) = η := by
  funext z; simp [swapAt]

omit [Fintype V] in
lemma sw_left (x y : V) (η : TJConf V) : swapAt x y η x = η y := by simp [swapAt]

omit [Fintype V] in
lemma sw_right (x y : V) (η : TJConf V) : swapAt x y η y = η x := by simp [swapAt]

omit [Fintype V] in
lemma sw_other {x y z : V} (hx : z ≠ x) (hy : z ≠ y) (η : TJConf V) : swapAt x y η z = η z := by
  simp [swapAt, Equiv.swap_apply_of_ne_of_ne hx hy]

lemma sum_sw {M : Type*} [AddCommMonoid M] (x y : V) (f : TJConf V → M) :
    ∑ η, f (swapAt x y η) = ∑ η, f η :=
  Equiv.sum_comp (Function.Involutive.toPerm (swapAt x y) (sw_sw x y)) f

/-- Transport along the pair `(x, y)`. -/
def sw (x y : V) : Amp V →L[ℂ] Amp V := LinearMap.toContinuousLinearMap
  { toFun := fun φ => WithLp.toLp 2 fun η => φ (swapAt x y η)
    map_add' := fun φ χ => by ext η; simp
    map_smul' := fun c φ => by ext η; simp }

@[simp] lemma sw_apply (x y : V) (φ : Amp V) (η : TJConf V) : sw x y φ η = φ (swapAt x y η) := rfl

/-- Projection on the configurations with a vacancy at `x`. -/
def vac (x : V) : Amp V →L[ℂ] Amp V := LinearMap.toContinuousLinearMap
  { toFun := fun φ => WithLp.toLp 2 fun η => if η x = none then φ η else 0
    map_add' := fun φ χ => by ext η; by_cases h : η x = none <;> simp [h]
    map_smul' := fun c φ => by ext η; by_cases h : η x = none <;> simp [h] }

omit [DecidableEq V] in
@[simp] lemma vac_apply [DecidableEq V] (x : V) (φ : Amp V) (η : TJConf V) :
    vac x φ η = if η x = none then φ η else 0 := rfl

/-- The singlet projection on two sites. -/
def sing (x y : V) : Amp V →L[ℂ] Amp V := LinearMap.toContinuousLinearMap
  { toFun := fun φ => WithLp.toLp 2 fun η =>
      if η x ≠ none ∧ η y ≠ none then (φ η - φ (swapAt x y η)) / 2 else 0
    map_add' := fun φ χ => by
      ext η
      by_cases h : η x ≠ none ∧ η y ≠ none
      · simp only [PiLp.add_apply, ite_eq_left h]; ring
      · simp only [PiLp.add_apply, ite_eq_right h, add_zero]
    map_smul' := fun c φ => by
      ext η
      by_cases h : η x ≠ none ∧ η y ≠ none
      · simp only [PiLp.smul_apply, ite_eq_left h, smul_eq_mul, RingHom.id_apply]; ring
      · simp only [PiLp.smul_apply, ite_eq_right h, smul_zero] }

@[simp] lemma sing_apply (x y : V) (φ : Amp V) (η : TJConf V) :
    sing x y φ η = if η x ≠ none ∧ η y ≠ none then (φ η - φ (swapAt x y η)) / 2 else 0 := rfl

lemma norm_sq_eq (φ : Amp V) : ‖φ‖ ^ 2 = ∑ η, ‖φ η‖ ^ 2 := EuclideanSpace.norm_sq_eq φ

lemma sw_mul_sw (x y : V) : sw x y * sw x y = (1 : Amp V →L[ℂ] Amp V) := by
  ext φ η
  change φ (swapAt x y (swapAt x y η)) = φ η
  rw [sw_sw]

/-- A vacancy at `x` after transport was at `y` before. -/
lemma norm_vac_sw (x y : V) (φ : Amp V) : ‖vac x (sw x y φ)‖ = ‖vac y φ‖ := by
  have h : ‖vac x (sw x y φ)‖ ^ 2 = ‖vac y φ‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, ← sum_sw x y fun η => ‖vac y φ η‖ ^ 2]
    refine Finset.sum_congr rfl fun η _ => ?_
    simp only [vac_apply, sw_apply, sw_right]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma norm_vac_le (x : V) (φ : Amp V) : ‖vac x φ‖ ≤ ‖φ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq, norm_sq_eq]
  refine Finset.sum_le_sum fun η _ => ?_
  rw [vac_apply]
  split_ifs
  · exact le_rfl
  · simp

omit [Fintype V] in
lemma occ_sw {x y : V} {η : TJConf V} :
    (swapAt x y η x ≠ none ∧ swapAt x y η y ≠ none) ↔ (η x ≠ none ∧ η y ≠ none) := by
  rw [sw_left, sw_right]; exact and_comm

lemma sing_idem (x y : V) (φ : Amp V) : sing x y (sing x y φ) = sing x y φ := by
  ext η
  rw [sing_apply x y (sing x y φ), sing_apply, sing_apply]
  simp only [occ_sw, sw_sw]
  split_ifs
  · ring
  · rfl

lemma sing_symm (x y : V) (φ χ : Amp V) : ⟪sing x y φ, χ⟫_ℂ = ⟪φ, sing x y χ⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have h1 : ∀ η : TJConf V, ⟪sing x y φ η, χ η⟫_ℂ =
      (if η x ≠ none ∧ η y ≠ none then χ η * conj (φ η) / 2 else 0) -
        if η x ≠ none ∧ η y ≠ none then χ η * conj (φ (swapAt x y η)) / 2 else 0 := by
    intro η
    rw [sing_apply]
    split_ifs
    · simp only [RCLike.inner_apply, map_div₀, map_sub, Complex.conj_ofNat]; ring
    · simp
  have h2 : ∀ η : TJConf V, ⟪φ η, sing x y χ η⟫_ℂ =
      (if η x ≠ none ∧ η y ≠ none then χ η * conj (φ η) / 2 else 0) -
        if η x ≠ none ∧ η y ≠ none then χ (swapAt x y η) * conj (φ η) / 2 else 0 := by
    intro η
    rw [sing_apply]
    split_ifs
    · simp only [RCLike.inner_apply]; ring
    · simp
  simp_rw [h1, h2, Finset.sum_sub_distrib]
  congr 1
  rw [← sum_sw x y]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [occ_sw, sw_sw]

lemma sing_selfAdjoint (x y : V) : IsSelfAdjoint (sing x y : Amp V →L[ℂ] Amp V) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun φ χ => sing_symm x y φ χ

lemma re_inner_sing (x y : V) (φ : Amp V) :
    (⟪φ, sing x y φ⟫_ℂ).re = Crossover.sngl x y (fun η => φ η) := by
  rw [← sing_idem, ← sing_symm]
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (sing x y φ)
  have h2 : (⟪sing x y φ, sing x y φ⟫_ℂ).re = ‖sing x y φ‖ ^ 2 := by
    rw [h]; norm_cast
  rw [h2, norm_sq_eq]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [sing_apply]
  split_ifs
  · rw [norm_div, div_pow, norm_sub_rev]; norm_num
  · simp

lemma norm_sing_le (x y : V) : ‖(sing x y : Amp V →L[ℂ] Amp V)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => ?_
  rw [one_mul]
  have h1 : ‖sing x y φ‖ ^ 2 ≤ ‖φ‖ * ‖sing x y φ‖ := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (sing x y φ)
    have h2 : (⟪sing x y φ, sing x y φ⟫_ℂ).re = ‖sing x y φ‖ ^ 2 := by rw [h]; norm_cast
    rw [← h2, sing_symm, sing_idem]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_contra hcon
  push Not at hcon
  have : 0 < ‖sing x y φ‖ := (norm_nonneg _).trans_lt hcon
  nlinarith

/-! ### Commutation -/

omit [Fintype V] in
lemma sw_none_iff {x y : V} {η : TJConf V} (h : η x ≠ none ∧ η y ≠ none) (z : V) :
    (swapAt x y η z = none) ↔ η z = none := by
  by_cases h1 : z = x
  · subst h1; rw [sw_left]; exact ⟨fun e => absurd e h.2, fun e => absurd e h.1⟩
  by_cases h2 : z = y
  · subst h2; rw [sw_right]; exact ⟨fun e => absurd e h.1, fun e => absurd e h.2⟩
  rw [sw_other h1 h2]

lemma vac_comm_sing (z x y : V) : Commute (vac z) (sing x y : Amp V →L[ℂ] Amp V) := by
  ext φ η
  change vac z (sing x y φ) η = sing x y (vac z φ) η
  rw [vac_apply, sing_apply, sing_apply]
  by_cases h : η x ≠ none ∧ η y ≠ none
  · have hz := sw_none_iff h z
    simp only [ite_eq_left h, vac_apply, hz]
    split_ifs <;> simp
  · simp only [ite_eq_right h, ite_self]

omit [Fintype V] in
lemma swap_comm_of_disjoint {x y u v : V} (h1 : u ≠ x) (h2 : u ≠ y) (h3 : v ≠ x) (h4 : v ≠ y)
    (η : TJConf V) : swapAt x y (swapAt u v η) = swapAt u v (swapAt x y η) := by
  funext z
  by_cases hx : z = x
  · subst hx; rw [sw_left, sw_other h1.symm h3.symm, sw_other h2.symm h4.symm, sw_left]
  by_cases hy : z = y
  · subst hy; rw [sw_right, sw_other h2.symm h4.symm, sw_other h1.symm h3.symm, sw_right]
  rw [sw_other hx hy]
  by_cases hu : z = u
  · subst hu; rw [sw_left, sw_left, sw_other h3 h4]
  by_cases hv : z = v
  · subst hv; rw [sw_right, sw_right, sw_other h1 h2]
  rw [sw_other hu hv, sw_other hu hv, sw_other hx hy]

lemma sing_comm_sing {x y u v : V} (h1 : u ≠ x) (h2 : u ≠ y) (h3 : v ≠ x) (h4 : v ≠ y) :
    Commute (sing x y) (sing u v : Amp V →L[ℂ] Amp V) := by
  ext φ η
  change sing x y (sing u v φ) η = sing u v (sing x y φ) η
  simp only [sing_apply, sw_other h1 h2, sw_other h3 h4, sw_other h1.symm h3.symm,
    sw_other h2.symm h4.symm, swap_comm_of_disjoint h1 h2 h3 h4]
  split_ifs <;> ring

omit [Fintype V] in
lemma swap_conj (x y u v : V) (η : TJConf V) : swapAt u v (swapAt x y η) =
    swapAt x y (swapAt (Equiv.swap x y u) (Equiv.swap x y v) η) := by
  funext z
  simp only [swapAt, Function.comp_apply]
  congr 1
  have := (Equiv.swap x y).injective.swap_apply u v z
  rw [this]

lemma sw_sing_sw (x y u v : V) : sw x y * sing u v * sw x y =
    (sing (Equiv.swap x y u) (Equiv.swap x y v) : Amp V →L[ℂ] Amp V) := by
  ext φ η
  change sing u v (sw x y φ) (swapAt x y η) = _
  rw [sing_apply, sing_apply, sw_apply, sw_apply, sw_sw, swap_conj, sw_sw]
  rfl

/-! ### Weighted exchange sums -/

/-- Weighted sum of singlet projections. -/
def exOp (w : V → V → ℝ) : Amp V →L[ℂ] Amp V := ∑ u, ∑ v, (w u v : ℂ) • sing u v

lemma exOp_apply (w : V → V → ℝ) (φ : Amp V) (η : TJConf V) :
    exOp w φ η = ∑ u, ∑ v, (w u v : ℂ) * sing u v φ η := by
  have h : exOp w φ = ∑ u, ∑ v, (w u v : ℂ) • sing u v φ := by
    simp only [exOp, sum_apply, smul_apply]
  rw [h]
  simp

lemma exOp_selfAdjoint (w : V → V → ℝ) : IsSelfAdjoint (exOp w) := by
  unfold exOp
  refine sum_mem (S := selfAdjoint (Amp V →L[ℂ] Amp V)) fun u _ =>
    sum_mem (S := selfAdjoint (Amp V →L[ℂ] Amp V)) fun v _ => ?_
  refine IsSelfAdjoint.smul ?_ (sing_selfAdjoint u v)
  exact Complex.conj_ofReal _

lemma vac_comm_exOp (z : V) (w : V → V → ℝ) : Commute (vac z) (exOp w) :=
  Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ =>
    (vac_comm_sing z u v).smul_right _

lemma exOp_comm_exOp {w w' : V → V → ℝ}
    (h : ∀ x y u v, w x y ≠ 0 → w' u v ≠ 0 → u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y) :
    Commute (exOp w) (exOp w') := by
  refine Commute.sum_left _ _ _ fun x _ => Commute.sum_left _ _ _ fun y _ => ?_
  refine Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ => ?_
  by_cases h1 : w x y = 0
  · have e : (w x y : ℂ) • (sing x y : Amp V →L[ℂ] Amp V) = 0 := by
      rw [h1, Complex.ofReal_zero]; ext φ η; exact zero_mul _
    rw [e]; exact Commute.zero_left _
  by_cases h2 : w' u v = 0
  · have e : (w' u v : ℂ) • (sing u v : Amp V →L[ℂ] Amp V) = 0 := by
      rw [h2, Complex.ofReal_zero]; ext φ η; exact zero_mul _
    rw [e]; exact Commute.zero_right _
  obtain ⟨a, b, c, e⟩ := h x y u v h1 h2
  exact ((sing_comm_sing a b c e).smul_left _).smul_right _

lemma re_inner_exOp (w : V → V → ℝ) (φ : Amp V) :
    (⟪φ, exOp w φ⟫_ℂ).re = ∑ u, ∑ v, w u v * Crossover.sngl u v (fun η => φ η) := by
  have h : exOp w φ = ∑ u, ∑ v, (w u v : ℂ) • sing u v φ := by
    simp only [exOp, sum_apply, smul_apply]
  rw [h, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inner_smul_right, Complex.re_ofReal_mul, re_inner_sing]

lemma sw_exOp_sw (x y : V) (w : V → V → ℝ) : sw x y * exOp w * sw x y =
    exOp fun u v => w (Equiv.swap x y u) (Equiv.swap x y v) := by
  unfold exOp
  rw [Finset.mul_sum, Finset.sum_mul, ← Equiv.sum_comp (Equiv.swap x y)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Equiv.sum_comp (Equiv.swap x y)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, sw_sing_sw, Equiv.swap_apply_self, Equiv.swap_apply_self]

lemma norm_exOp_sub_le (w w' : V → V → ℝ) :
    ‖exOp w - exOp w'‖ ≤ ∑ u, ∑ v, |w u v - w' u v| := by
  unfold exOp
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  have e : (w u v : ℂ) • (sing u v : Amp V →L[ℂ] Amp V) - (w' u v : ℂ) • sing u v =
      ((w u v - w' u v : ℝ) : ℂ) • sing u v := by
    rw [Complex.ofReal_sub]; ext φ η; exact (sub_mul _ _ _).symm
  rw [e]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (norm_sing_le u v)

/-- Transport changes a bounded exchange sum only through the bonds at the two sites. -/
lemma norm_transport_le (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : DegLe G Δ)
    {w : V → V → ℝ} {W : ℝ} (hW : 0 ≤ W) (h0 : ∀ u v, 0 ≤ w u v) (h1 : ∀ u v, w u v ≤ W)
    (h2 : ∀ u v, ¬G.Adj u v → w u v = 0) (x y : V) :
    ‖sw x y * exOp w * sw x y - exOp w‖ ≤ 8 * Δ * W := by
  rw [sw_exOp_sw]
  refine (norm_exOp_sub_le _ _).trans ?_
  set σ := Equiv.swap x y with hσ
  let T : V → Prop := fun u => u = x ∨ u = y
  have hT : ∀ u, T (σ u) ↔ T u := by
    intro u
    by_cases h1 : u = x
    · subst h1; simp [T, hσ]
    by_cases h2 : u = y
    · subst h2; simp [T, hσ]
    rw [hσ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hfix : ∀ u, ¬T u → σ u = u := fun u hu => by
    simp only [T, not_or] at hu
    exact Equiv.swap_apply_of_ne_of_ne hu.1 hu.2
  have hdT : DecidablePred T := fun u => by unfold T; infer_instance
  let g : V → V → ℝ := fun u v => if T u ∨ T v then w u v else 0
  have hg0 : ∀ u v, 0 ≤ g u v := fun u v => by simp only [g]; split_ifs <;> simp [h0]
  have hstep : ∀ u v, |w (σ u) (σ v) - w u v| ≤ g (σ u) (σ v) + g u v := by
    intro u v
    by_cases h : T u ∨ T v
    · have h' : T (σ u) ∨ T (σ v) := by rwa [hT, hT]
      simp only [g, ite_eq_left h, ite_eq_left h']
      rw [abs_le]
      constructor <;> linarith [h0 u v, h0 (σ u) (σ v)]
    · have hu := hfix u fun e => h (Or.inl e)
      have hv := hfix v fun e => h (Or.inr e)
      rw [hu, hv, sub_self, abs_zero]
      exact add_nonneg (hg0 _ _) (hg0 _ _)
  have hsum : ∑ u, ∑ v, g (σ u) (σ v) = ∑ u, ∑ v, g u v := by
    rw [← Equiv.sum_comp σ fun u => ∑ v, g u v]
    exact Finset.sum_congr rfl fun u _ => Equiv.sum_comp σ fun v => g (σ u) v
  have hrow : ∀ u, ∑ v, w u v ≤ Δ * W := by
    intro u
    calc ∑ v, w u v ≤ ∑ v, if G.Adj u v then W else 0 := by
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with h
          · exact h1 u v
          · exact (h2 u v h).le
      _ = ((Finset.univ.filter fun v => G.Adj u v).card : ℝ) * W := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Δ * W := by
          refine mul_le_mul_of_nonneg_right ?_ hW
          exact_mod_cast hΔ u
  have hcol : ∀ v, ∑ u, w u v ≤ Δ * W := by
    intro v
    calc ∑ u, w u v ≤ ∑ u, if G.Adj v u then W else 0 := by
          refine Finset.sum_le_sum fun u _ => ?_
          split_ifs with h
          · exact h1 u v
          · exact (h2 u v fun e => h e.symm).le
      _ = ((Finset.univ.filter fun u => G.Adj v u).card : ℝ) * W := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Δ * W := by
          refine mul_le_mul_of_nonneg_right ?_ hW
          exact_mod_cast hΔ v
  have hK : 0 ≤ (Δ : ℝ) * W := by positivity
  have hTsum : ∀ K : ℝ, 0 ≤ K → ∑ u, (if T u then K else 0) ≤ 2 * K := by
    intro K hK
    calc ∑ u, (if T u then K else 0) ≤ ∑ u, ((if u = x then K else 0) + if u = y then K else 0) := by
          refine Finset.sum_le_sum fun u _ => ?_
          split_ifs with p a b b
          · linarith
          · linarith
          · linarith
          · exact absurd p (not_or.mpr ⟨a, b⟩)
          all_goals linarith
      _ = 2 * K := by rw [Finset.sum_add_distrib]; simp; ring
  have hgsum : ∑ u, ∑ v, g u v ≤ 4 * (Δ * W) := by
    have e1 : ∀ u v, g u v ≤ (if T u then w u v else 0) + if T v then w u v else 0 := by
      intro u v
      simp only [g]
      by_cases a : T u <;> by_cases b : T v <;> simp [a, b, h0]
    calc ∑ u, ∑ v, g u v ≤ ∑ u, ∑ v, ((if T u then w u v else 0) + if T v then w u v else 0) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => e1 u v
      _ = (∑ u, if T u then ∑ v, w u v else 0) + ∑ v, if T v then ∑ u, w u v else 0 := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun u _ => ?_
            split_ifs <;> simp
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            split_ifs <;> simp
      _ ≤ (∑ u, if T u then Δ * W else 0) + ∑ v, if T v then Δ * W else 0 := by
          refine add_le_add (Finset.sum_le_sum fun u _ => ?_) (Finset.sum_le_sum fun v _ => ?_)
          · split_ifs
            · exact hrow u
            · exact le_rfl
          · split_ifs
            · exact hcol v
            · exact le_rfl
      _ ≤ 2 * (Δ * W) + 2 * (Δ * W) := add_le_add (hTsum _ hK) (hTsum _ hK)
      _ = _ := by ring
  calc ∑ u, ∑ v, |w (σ u) (σ v) - w u v| ≤ ∑ u, ∑ v, (g (σ u) (σ v) + g u v) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hstep u v
    _ = 2 * ∑ u, ∑ v, g u v := by
        simp_rw [Finset.sum_add_distrib]; rw [hsum]; ring
    _ ≤ 8 * Δ * W := by linarith

end HubbardCoexistence.Phys.Measurement
