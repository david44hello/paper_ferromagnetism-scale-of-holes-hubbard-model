-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Pair.Lattice
public import HubbardPlane.Limit.Defs
public import HubbardTexture.Limit.Ortho

/-! # Reduction from operators `0 ≤ Γ ≤ 1_Ω P` to projections -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardTexture (IsLatFrame exists_orthonormal_le)

open scoped Matrix InnerProductSpace

open Classical in
/-- `1_Ω P`: the projections `P(x)` for `x ∈ Ω`, and zero outside. -/
def cutP (Ω : Finset Z2) (P : Z2 → Matrix (Fin 2) (Fin 2) ℂ) (x : Z2) : Matrix (Fin 2) (Fin 2) ℂ := if x ∈ Ω then P x else 0

theorem cutP_in {Ω : Finset Z2} (P : Z2 → Matrix (Fin 2) (Fin 2) ℂ) {x : Z2} (hx : x ∈ Ω) : cutP Ω P x = P x := by
  simp [cutP, hx]

theorem cutP_out {Ω : Finset Z2} (P : Z2 → Matrix (Fin 2) (Fin 2) ℂ) {x : Z2} (hx : x ∉ Ω) : cutP Ω P x = 0 := by
  simp [cutP, hx]

/-- Functions on the finite set `Ω` with values in `ℂ²`. -/
abbrev OmSpace (Ω : Finset Z2) : Type := EuclideanSpace ℂ ({x // x ∈ Ω} × Fin 2)

open Classical in
/-- The extension by zero to `ℤ²`. -/
def extZ (Ω : Finset Z2) : OmSpace Ω →ₗ[ℂ] (Z2 → Fin 2 → ℂ) where
  toFun v x i := if h : x ∈ Ω then v (⟨x, h⟩, i) else 0
  map_add' v v' := by
    ext x i
    by_cases h : x ∈ Ω <;> simp [h]
  map_smul' c v := by
    ext x i
    by_cases h : x ∈ Ω <;> simp [h]

theorem extZ_in {Ω : Finset Z2} (v : OmSpace Ω) (x : {x // x ∈ Ω}) (i : Fin 2) : extZ Ω v x.1 i = v (x, i) := by
  simp [extZ, x.2]

theorem extZ_out {Ω : Finset Z2} (v : OmSpace Ω) {x : Z2} (hx : x ∉ Ω) : extZ Ω v x = 0 := by
  ext i; simp [extZ, hx]

theorem inner_extZ {Ω : Finset Z2} (v v' : OmSpace Ω) :
    ⟪v, v'⟫_ℂ = ∑ x ∈ Ω, star (extZ Ω v x) ⬝ᵥ extZ Ω v' x := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, ← Finset.sum_coe_sort Ω]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, extZ_in, extZ_in, RCLike.inner_apply, mul_comm]
  rfl

theorem norm_extZ {Ω : Finset Z2} (v : OmSpace Ω) : ‖v‖ ^ 2 = ∑ x ∈ Ω, sq2 (extZ Ω v x) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, ← Finset.sum_coe_sort Ω]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sq2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [extZ_in]

/-- Finite sums of squares of linear functionals. -/
def IsSqSum {V : Type*} [AddCommGroup V] [Module ℂ V] (Q : V → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (L : ι → V →ₗ[ℂ] ℂ), ∀ v, Q v = ∑ i, ‖L i v‖ ^ 2

section SqSum

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem IsSqSum.zero : IsSqSum fun _ : V => 0 := ⟨Empty, inferInstance, fun i => i.elim, fun v => by simp⟩

theorem IsSqSum.single (L : V →ₗ[ℂ] ℂ) : IsSqSum fun v => ‖L v‖ ^ 2 := ⟨Unit, inferInstance, fun _ => L, fun v => by simp⟩

theorem IsSqSum.add {Q Q' : V → ℝ} (h : IsSqSum Q) (h' : IsSqSum Q') : IsSqSum fun v => Q v + Q' v := by
  obtain ⟨ι, _, L, hL⟩ := h
  obtain ⟨ι', _, L', hL'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim L L', fun v => ?_⟩
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (hL v) (hL' v)

theorem IsSqSum.const_mul {Q : V → ℝ} (h : IsSqSum Q) {c : ℝ} (hc : 0 ≤ c) : IsSqSum fun v => c * Q v := by
  obtain ⟨ι, _, L, hL⟩ := h
  refine ⟨ι, inferInstance, fun i => ((Real.sqrt c : ℝ) : ℂ) • L i, fun v => ?_⟩
  change c * Q v = _
  rw [hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hc]

theorem IsSqSum.sum {κ : Type*} (s : Finset κ) {Q : κ → V → ℝ} (h : ∀ k ∈ s, IsSqSum (Q k)) :
    IsSqSum fun v => ∑ k ∈ s, Q k v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSqSum.zero
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    simpa only [Finset.sum_insert ha] using h1

theorem IsSqSum.sq2 (D : V →ₗ[ℂ] (Fin 2 → ℂ)) : IsSqSum fun v => sq2 (D v) :=
  IsSqSum.sum Finset.univ fun i _ => IsSqSum.single (LinearMap.proj i ∘ₗ D)

theorem IsSqSum.formXY (δ : ℝ) (P P' : Matrix (Fin 2) (Fin 2) ℂ) (D : V →ₗ[ℂ] (Fin 2 → ℂ)) :
    IsSqSum fun v => formXY δ P P' (D v) := by
  unfold HubbardPlane.formXY
  by_cases h : projDist P P' ≤ δ ^ 2
  · simp only [ite_eq_left h]
    exact ((IsSqSum.sq2 D).const_mul (by unfold alpha0; norm_num)).add
      (((IsSqSum.sq2 (P.mulVecLin ∘ₗ D)).add (IsSqSum.sq2 (P'.mulVecLin ∘ₗ D))).const_mul (by unfold theta0; norm_num))
  · simp only [ite_eq_right h]
    exact IsSqSum.sq2 D

end SqSum

theorem formXY_zero (δ : ℝ) (P P' : Matrix (Fin 2) (Fin 2) ℂ) : formXY δ P P' 0 = 0 := by simp [formXY, sq2]

/-- The form for one direction and one distance. -/
theorem isSqSum_latQ (δ : ℝ) (Ω : Finset Z2) (P : Z2 → Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2) (s : ℕ) :
    IsSqSum fun v : OmSpace Ω => latQ δ P (extZ Ω v) a s := by
  classical
  set k := stepZ s a with hk
  have h : ∀ v : OmSpace Ω, latQ δ P (extZ Ω v) a s = 1 / (s : ℝ) ^ 2 * ∑ x ∈ Ω ∪ Ω.image (fun y => y - k),
      formXY δ (P x) (P (x + k)) (extZ Ω v (x + k) - extZ Ω v x) := by
    intro v
    rw [latQ, tsum_eq_sum]
    intro x hx
    rw [Finset.mem_union, not_or, Finset.mem_image] at hx
    have h1 : extZ Ω v x = 0 := extZ_out v hx.1
    have h2 : extZ Ω v (x + k) = 0 := extZ_out v fun h => hx.2 ⟨x + k, h, by abel⟩
    rw [← hk, h1, h2, sub_zero, formXY_zero]
  simp only [h]
  refine IsSqSum.const_mul (IsSqSum.sum _ fun x _ => ?_) (by positivity)
  exact IsSqSum.formXY δ (P x) (P (x + k)) (LinearMap.proj (x + k) ∘ₗ extZ Ω - LinearMap.proj x ∘ₗ extZ Ω)

theorem isSqSum_latQbar (δ : ℝ) (n₀ s₀ : ℕ) (Ω : Finset Z2) (P : Z2 → Matrix (Fin 2) (Fin 2) ℂ) :
    IsSqSum fun v : OmSpace Ω => latQbar δ n₀ s₀ P (extZ Ω v) := by
  unfold latQbar scaleAvg
  refine IsSqSum.sum _ fun a _ => IsSqSum.const_mul (IsSqSum.sum _ fun i _ => IsSqSum.const_mul (IsSqSum.sum _ fun s _ => ?_)
    (by positivity)) (by positivity)
  exact isSqSum_latQ δ Ω P a s

/-- The functions on `Ω` that are carried by `P`. -/
def carriedBy (Ω : Finset Z2) (P : Z2 → Matrix (Fin 2) (Fin 2) ℂ) : Submodule ℂ (OmSpace Ω) where
  carrier := {v | ∀ x, P x *ᵥ extZ Ω v x = extZ Ω v x}
  add_mem' {v v'} h h' x := by
    rw [map_add, Pi.add_apply, Matrix.mulVec_add, h x, h' x]
  zero_mem' x := by rw [map_zero, Pi.zero_apply, Matrix.mulVec_zero]
  smul_mem' c v h x := by
    rw [map_smul, Pi.smul_apply, Matrix.mulVec_smul, h x]

/-- For every `Γ = ∑_i |F_i⟩⟨F_i|` with `0 ≤ Γ ≤ 1_Ω P` there is a frame with a value of the form that is not larger. -/
theorem exists_frame (δ : ℝ) (n₀ s₀ : ℕ) (μ : ℝ) (Ω : Finset Z2) (P : Z2 → Matrix (Fin 2) (Fin 2) ℂ) {N : ℕ}
    (F : Fin N → Z2 → Fin 2 → ℂ) (hF0 : ∀ i x, x ∉ Ω → F i x = 0) (hF : ∀ i x, P x *ᵥ F i x = F i x)
    (hΓ : ∀ φ : Z2 → Fin 2 → ℂ, ∑ i, ‖∑ x ∈ Ω, star (φ x) ⬝ᵥ F i x‖ ^ 2 ≤ ∑ x ∈ Ω, sq2 (φ x)) :
    ∃ (n : ℕ) (ψ : Fin n → Z2 → Fin 2 → ℂ), IsLatFrame (cutP Ω P) ψ ∧ (∀ j x, x ∉ Ω → ψ j x = 0) ∧
      ∑ j, latQbar δ n₀ s₀ P (ψ j) - μ * n ≤
        ∑ i, latQbar δ n₀ s₀ P (F i) - μ * ∑ i, ∑ x ∈ Ω, sq2 (F i x) := by
  obtain ⟨ι, _, L, hL⟩ := isSqSum_latQbar δ n₀ s₀ Ω P
  set T : OmSpace Ω →ₗ[ℂ] EuclideanSpace ℂ ι := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap ∘ₗ LinearMap.pi L with hT
  have hTv : ∀ v, ‖T v‖ ^ 2 = latQbar δ n₀ s₀ P (extZ Ω v) := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    exact (hL v).symm
  set f : Fin N → OmSpace Ω := fun i => WithLp.toLp 2 fun y => F i y.1.1 y.2 with hf
  have hfF : ∀ i, extZ Ω (f i) = F i := by
    intro i
    funext x
    by_cases hx : x ∈ Ω
    · funext c
      exact extZ_in (f i) ⟨x, hx⟩ c
    · rw [extZ_out _ hx, hF0 i x hx]
  have hfm : ∀ i, f i ∈ carriedBy Ω P := by
    intro i x
    rw [hfF]; exact hF i x
  set g : Fin N → carriedBy Ω P := fun i => ⟨f i, hfm i⟩ with hg
  have hgΓ : ∀ φ : carriedBy Ω P, ∑ i, ‖⟪φ, g i⟫_ℂ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    intro φ
    have h1 := hΓ (extZ Ω φ.1)
    have h2 : ∀ i, ⟪φ, g i⟫_ℂ = ∑ x ∈ Ω, star (extZ Ω φ.1 x) ⬝ᵥ F i x := by
      intro i
      rw [Submodule.coe_inner, inner_extZ, hfF]
    have h3 : ‖φ‖ ^ 2 = ∑ x ∈ Ω, sq2 (extZ Ω φ.1 x) := by rw [← Submodule.norm_coe, norm_extZ]
    simp only [h2, h3]
    exact h1
  obtain ⟨n, ψ, hψ, hle⟩ := exists_orthonormal_le (T ∘ₗ (carriedBy Ω P).subtype) μ g hgΓ
  refine ⟨n, fun j => extZ Ω (ψ j).1, ⟨?_, ?_, ?_⟩, fun j x hx => extZ_out _ hx, ?_⟩
  · intro j c
    refine summable_of_ne_finset_zero (s := Ω) fun x hx => ?_
    rw [extZ_out _ hx]; simp
  · intro i j
    rw [tsum_eq_sum (s := Ω) fun x hx => by rw [extZ_out _ hx]; simp, ← inner_extZ, ← Submodule.coe_inner]
    exact orthonormal_iff_ite.1 hψ i j
  · intro j x
    by_cases hx : x ∈ Ω
    · rw [cutP_in P hx]; exact (ψ j).2 x
    · rw [cutP_out P hx, Matrix.zero_mulVec, extZ_out _ hx]
  · have h1 : ∀ v : carriedBy Ω P, ‖(T ∘ₗ (carriedBy Ω P).subtype) v‖ ^ 2 = latQbar δ n₀ s₀ P (extZ Ω v.1) := fun v => hTv v.1
    have h2 : ∀ i, ‖g i‖ ^ 2 = ∑ x ∈ Ω, sq2 (F i x) := by
      intro i
      rw [← Submodule.norm_coe, norm_extZ]
      change ∑ x ∈ Ω, sq2 (extZ Ω (f i) x) = _
      rw [hfF]
    have h3 : ∀ i, extZ Ω (g i).1 = F i := hfF
    simp only [h1, h2, h3] at hle
    exact hle

end HubbardPlane
