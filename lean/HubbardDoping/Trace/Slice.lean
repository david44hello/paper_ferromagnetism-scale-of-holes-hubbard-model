-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Trace.Step

/-! # Slicing the lattice into lines -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Trace

open scoped BigOperators InnerProductSpace ENNReal

private def sliceV {d : ℕ} (V : (Fin (d + 1) → ℤ) → ℝ) (n : ℤ) :
    (Fin d → ℤ) → ℝ :=
  fun x => V (Fin.cons n x)

private lemma sliceV_bounded {d : ℕ} (V : (Fin (d + 1) → ℤ) → ℝ)
    (hV : ∃ B, ∀ x, |V x| ≤ B) (n : ℤ) :
    ∃ B, ∀ x, |sliceV V n x| ≤ B := by
  rcases hV with ⟨B, hB⟩
  exact ⟨B, fun x => hB (Fin.cons n x)⟩

private lemma sliceV_finite {d : ℕ} (V : (Fin (d + 1) → ℤ) → ℝ)
    (hs : {x | 0 < V x}.Finite) (n : ℤ) :
    {x | 0 < sliceV V n x}.Finite := by
  refine (hs.image (fun x : Fin (d + 1) → ℤ => fun a : Fin d => x a.succ)).subset ?_
  intro x hx
  exact ⟨Fin.cons n x, hx, rfl⟩

private def sliceIndex {d : ℕ} {V : (Fin (d + 1) → ℤ) → ℝ}
    (hs : {x | 0 < V x}.Finite) : Finset ℤ :=
  hs.toFinset.image (fun x => x 0)

private lemma sliceV_nonpos_of_not_mem {d : ℕ}
    (V : (Fin (d + 1) → ℤ) → ℝ) (hs : {x | 0 < V x}.Finite)
    (n : ℤ) (hn : n ∉ sliceIndex hs) (x : Fin d → ℤ) :
    sliceV V n x ≤ 0 := by
  classical
  apply le_of_not_gt
  intro hx
  apply hn
  change n ∈ hs.toFinset.image (fun y => y 0)
  refine Finset.mem_image.mpr ⟨Fin.cons n x, ?_, rfl⟩
  simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, sliceV] using hx

private lemma cons_head_tail {d : ℕ} (x : Fin (d + 1) → ℤ) :
    Fin.cons (x 0) (fun a : Fin d => x a.succ) = x := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private lemma cons_shift_zero {d : ℕ} (n : ℤ) (x : Fin d → ℤ) :
    (Fin.cons n x : Fin (d + 1) → ℤ) + Pi.single (0 : Fin (d + 1)) 1 =
      (Fin.cons (n + 1) x : Fin (d + 1) → ℤ) := by
  funext i
  refine Fin.cases ?_ (fun a => ?_) i
  · simp [Pi.single_apply]
  · simp [Pi.single_apply]

private lemma cons_shift_succ {d : ℕ} (n : ℤ) (x : Fin d → ℤ) (a : Fin d) :
    (Fin.cons n x : Fin (d + 1) → ℤ) + Pi.single a.succ 1 =
      (Fin.cons n (x + Pi.single a 1) : Fin (d + 1) → ℤ) := by
  funext i
  refine Fin.cases ?_ (fun b => ?_) i
  · simp [Pi.single_apply]
  · simp [Pi.single_apply]

private lemma sum_slices {d : ℕ} (V : (Fin (d + 1) → ℤ) → ℝ)
    (hs : {x | 0 < V x}.Finite) (F : (Fin (d + 1) → ℤ) → ℝ) :
    (∑ n ∈ sliceIndex hs,
      ∑ x ∈ (sliceV_finite V hs n).toFinset, F (Fin.cons n x)) =
      ∑ x ∈ hs.toFinset, F x := by
  classical
  have fiber (n : ℤ) :
      (∑ y ∈ (sliceV_finite V hs n).toFinset, F (Fin.cons n y)) =
        ∑ x ∈ hs.toFinset.filter (fun x => x 0 = n), F x := by
    refine Finset.sum_bij (fun y _ => Fin.cons n y) ?_ ?_ ?_ ?_
    · intro y hy
      refine Finset.mem_filter.mpr ⟨?_, rfl⟩
      simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, sliceV] using hy
    · intro y hy z hz he
      funext a
      exact congrFun he a.succ
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx, hxn⟩
      have he : Fin.cons n (fun a : Fin d => x a.succ) = x := by
        rw [← hxn]
        exact cons_head_tail x
      refine ⟨(fun a : Fin d => x a.succ), ?_, he⟩
      simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, sliceV, he] using hx
    · intro y hy
      rfl
  calc
    _ = ∑ n ∈ sliceIndex hs,
        ∑ x ∈ hs.toFinset, if x 0 = n then F x else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [fiber n, Finset.sum_filter]
    _ = ∑ x ∈ hs.toFinset,
        ∑ n ∈ sliceIndex hs, if x 0 = n then F x else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx0 : x 0 ∈ sliceIndex hs :=
        Finset.mem_image.mpr ⟨x, hx, rfl⟩
      simp [eq_comm, hx0]

private lemma positive_support_sum_nonneg {α : Type*} (W : α → ℝ)
    (hs : {x | 0 < W x}.Finite) (p : ℝ) :
    0 ≤ ∑ x ∈ hs.toFinset, W x ^ p := by
  classical
  apply Finset.sum_nonneg
  intro x hx
  have hxpos : 0 < W x := by
    simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] using hx
  exact Real.rpow_nonneg hxpos.le _

private lemma ltConst_two_nonneg (d : ℕ) : 0 ≤ ltConst 2 d := by
  unfold ltConst
  refine div_nonneg ?_ ?_
  · exact (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 + 1)).le
  · refine mul_nonneg (Real.rpow_nonneg (by positivity) _) ?_
    exact (Real.Gamma_pos_of_pos
      (by positivity : (0 : ℝ) < 2 + 1 + (d : ℝ) / 2)).le

private def lineGaugePos (a : ℤ → Circle) : ℕ → Circle
  | 0 => 1
  | k + 1 => lineGaugePos a k * a (k : ℤ)

private def lineGaugeNeg (a : ℤ → Circle) : ℕ → Circle
  | 0 => 1
  | k + 1 => lineGaugeNeg a k * (a (Int.negSucc k))⁻¹

private def lineGauge (a : ℤ → Circle) : ℤ → Circle
  | Int.ofNat k => lineGaugePos a k
  | Int.negSucc k => lineGaugeNeg a (k + 1)

private lemma lineGauge_succ (a : ℤ → Circle) (n : ℤ) :
    lineGauge a (n + 1) = lineGauge a n * a n := by
  cases n with
  | ofNat k =>
      change lineGaugePos a (k + 1) = lineGaugePos a k * a (k : ℤ)
      rfl
  | negSucc k =>
      cases k with
      | zero =>
          change (1 : Circle) =
            (1 * (a (Int.negSucc 0))⁻¹) * a (Int.negSucc 0)
          simp
      | succ k =>
          have hi : Int.negSucc (k + 1) + 1 = Int.negSucc k := by
            omega
          rw [hi]
          change lineGaugeNeg a (k + 1) =
            (lineGaugeNeg a (k + 1) * (a (Int.negSucc (k + 1)))⁻¹) *
              a (Int.negSucc (k + 1))
          simp [mul_assoc]

private def sliceGauge {d : ℕ}
    (π : Fin (d + 1) → (Fin (d + 1) → ℤ) → Circle)
    (n : ℤ) (x : Fin d → ℤ) : Circle :=
  lineGauge (fun k => π 0 (Fin.cons k x)) n

private lemma sliceGauge_zero {d : ℕ}
    (π : Fin (d + 1) → (Fin (d + 1) → ℤ) → Circle) (x : Fin d → ℤ) :
    sliceGauge π 0 x = 1 := by
  rfl

private lemma sliceGauge_succ {d : ℕ}
    (π : Fin (d + 1) → (Fin (d + 1) → ℤ) → Circle)
    (n : ℤ) (x : Fin d → ℤ) :
    sliceGauge π (n + 1) x = sliceGauge π n x * π 0 (Fin.cons n x) := by
  exact lineGauge_succ (fun k => π 0 (Fin.cons k x)) n

private def slicePhase {d : ℕ}
    (π : Fin (d + 1) → (Fin (d + 1) → ℤ) → Circle)
    (ρ : ℤ → (Fin d → ℤ) → Circle) (n : ℤ) :
    Fin d → (Fin d → ℤ) → Circle :=
  fun a x =>
    π a.succ (Fin.cons n x) * ρ n x * (ρ n (x + Pi.single a 1))⁻¹

private lemma gauged_covDiff_zero_norm {d : ℕ}
    (π : Fin (d + 1) → (Fin (d + 1) → ℤ) → Circle)
    (ρ : ℤ → (Fin d → ℤ) → Circle)
    (hρstep : ∀ n x, ρ (n + 1) x = ρ n x * π 0 (Fin.cons n x))
    (g : LatSpace (d + 1)) (n : ℤ) (x : Fin d → ℤ) :
    ‖(((ρ (n + 1) x)⁻¹ : Circle) : ℂ) * g (Fin.cons (n + 1) x) -
        (((ρ n x)⁻¹ : Circle) : ℂ) * g (Fin.cons n x)‖ =
      ‖covDiff π 0 g (Fin.cons n x)‖ := by
  have hscalar :
      (((ρ (n + 1) x)⁻¹ : Circle) : ℂ) * (π 0 (Fin.cons n x) : ℂ) =
        (((ρ n x)⁻¹ : Circle) : ℂ) := by
    have hc : (ρ (n + 1) x)⁻¹ * π 0 (Fin.cons n x) = (ρ n x)⁻¹ := by
      rw [hρstep n x, mul_inv_rev, mul_right_comm]
      simp
    exact congrArg (fun z : Circle => (z : ℂ)) hc
  rw [covDiff_apply, cons_shift_zero]
  calc
    _ = ‖(((ρ (n + 1) x)⁻¹ : Circle) : ℂ) *
        (g (Fin.cons (n + 1) x) -
          (π 0 (Fin.cons n x) : ℂ) * g (Fin.cons n x))‖ := by
      simp only [mul_sub, ← mul_assoc, hscalar]
    _ = _ := by simp [norm_mul]

private lemma gauged_covDiff_succ_norm {d : ℕ}
    (π : Fin (d + 1) → (Fin (d + 1) → ℤ) → Circle)
    (ρ : ℤ → (Fin d → ℤ) → Circle)
    (g : LatSpace (d + 1)) (n : ℤ) (a : Fin d) (x : Fin d → ℤ) :
    ‖(((ρ n (x + Pi.single a 1))⁻¹ : Circle) : ℂ) *
          g (Fin.cons n (x + Pi.single a 1)) -
        (slicePhase π ρ n a x : ℂ) *
          ((((ρ n x)⁻¹ : Circle) : ℂ) * g (Fin.cons n x))‖ =
      ‖covDiff π a.succ g (Fin.cons n x)‖ := by
  have hscalar :
      (slicePhase π ρ n a x : ℂ) * (((ρ n x)⁻¹ : Circle) : ℂ) =
        (((ρ n (x + Pi.single a 1))⁻¹ : Circle) : ℂ) *
          (π a.succ (Fin.cons n x) : ℂ) := by
    have hc :
        slicePhase π ρ n a x * (ρ n x)⁻¹ =
          (ρ n (x + Pi.single a 1))⁻¹ * π a.succ (Fin.cons n x) := by
      dsimp [slicePhase]
      calc
        _ = ((ρ n (x + Pi.single a 1))⁻¹ * π a.succ (Fin.cons n x)) *
            (ρ n x * (ρ n x)⁻¹) := by ac_rfl
        _ = _ := by simp
    exact congrArg (fun z : Circle => (z : ℂ)) hc
  rw [covDiff_apply, cons_shift_succ]
  calc
    _ = ‖(((ρ n (x + Pi.single a 1))⁻¹ : Circle) : ℂ) *
        (g (Fin.cons n (x + Pi.single a 1)) -
          (π a.succ (Fin.cons n x) : ℂ) * g (Fin.cons n x))‖ := by
      simp only [mul_sub, ← mul_assoc, hscalar]
    _ = _ := by simp [norm_mul]

private lemma capOp_form_le_of_linearIsometry
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J : H →ₗᵢ[ℂ] K) (T : H →L[ℂ] H) (S : K →L[ℂ] K)
    (hT : T.IsPositive) (hS : S.IsPositive)
    (Λ₀ : ℝ) (hΛ : 0 < Λ₀)
    (hform : ∀ g, (⟪J g, S (J g)⟫_ℂ).re ≤ (⟪g, T g⟫_ℂ).re)
    (g : H) :
    (⟪J g, capOp Λ₀ S (J g)⟫_ℂ).re ≤
      (⟪g, capOp Λ₀ T g⟫_ℂ).re := by
  rcases cap_variational T hT Λ₀ hΛ with ⟨R, _, hR, _⟩
  rcases cap_variational S hS Λ₀ hΛ with ⟨_, _, _, hmin⟩
  have hnorm : ‖J g - J (R g)‖ = ‖g - R g‖ := by
    simpa only [map_sub] using J.norm_map (g - R g)
  calc
    _ ≤ (⟪J (R g), S (J (R g))⟫_ℂ).re +
        Λ₀ * ‖J g - J (R g)‖ ^ 2 := hmin (J g) (J (R g))
    _ = (⟪J (R g), S (J (R g))⟫_ℂ).re +
        Λ₀ * ‖g - R g‖ ^ 2 := by rw [hnorm]
    _ ≤ (⟪R g, T (R g)⟫_ℂ).re +
        Λ₀ * ‖g - R g‖ ^ 2 := by
      linarith only [hform (R g)]
    _ = _ := (hR g).symm

private lemma capOp_sum_form_le
    {H K ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (s : Finset ι) (J : H → ι → K)
    (T : H →L[ℂ] H) (S : ι → K →L[ℂ] K)
    (hT : T.IsPositive) (hS : ∀ n, (S n).IsPositive)
    (Λ₀ : ℝ) (hΛ : 0 < Λ₀)
    (henergy : ∀ g,
      (∑ n ∈ s, (⟪J g n, S n (J g n)⟫_ℂ).re) ≤
        (⟪g, T g⟫_ℂ).re)
    (hdist : ∀ g r,
      (∑ n ∈ s, ‖J g n - J r n‖ ^ 2) ≤ ‖g - r‖ ^ 2)
    (g : H) :
    (∑ n ∈ s, (⟪J g n, capOp Λ₀ (S n) (J g n)⟫_ℂ).re) ≤
      (⟪g, capOp Λ₀ T g⟫_ℂ).re := by
  classical
  rcases cap_variational T hT Λ₀ hΛ with ⟨R, _, hR, _⟩
  calc
    _ ≤ ∑ n ∈ s,
        ((⟪J (R g) n, S n (J (R g) n)⟫_ℂ).re +
          Λ₀ * ‖J g n - J (R g) n‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro n hn
      rcases cap_variational (S n) (hS n) Λ₀ hΛ with ⟨_, _, _, hmin⟩
      exact hmin (J g n) (J (R g) n)
    _ = (∑ n ∈ s, (⟪J (R g) n, S n (J (R g) n)⟫_ℂ).re) +
        Λ₀ * ∑ n ∈ s, ‖J g n - J (R g) n‖ ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (⟪R g, T (R g)⟫_ℂ).re + Λ₀ * ‖g - R g‖ ^ 2 := by
      have he := henergy (R g)
      have hd := mul_le_mul_of_nonneg_left (hdist g (R g)) hΛ.le
      linarith only [he, hd]
    _ = _ := (hR g).symm

private lemma re_inner_sum_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (s : Finset ι) (T : ι → H →L[ℂ] H) (g : H) :
    (⟪g, (∑ i ∈ s, T i) g⟫_ℂ).re =
      ∑ i ∈ s, (⟪g, T i g⟫_ℂ).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, ContinuousLinearMap.add_apply,
        inner_add_right, Complex.add_re, ih]

private lemma adjoint_comp_form_eq_norm_sq
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (D : H →L[ℂ] K) (g : H) :
    (⟪g, (ContinuousLinearMap.adjoint D ∘L D) g⟫_ℂ).re = ‖D g‖ ^ 2 := by
  change (⟪g, ContinuousLinearMap.adjoint D (D g)⟫_ℂ).re = ‖D g‖ ^ 2
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (D g)

private lemma covLap_positive {d : ℕ}
    (π : Fin d → (Fin d → ℤ) → Circle) (a : Fin d) :
    (covLap π a).IsPositive := by
  exact (covDiff π a).isPositive_adjoint_comp_self

private lemma cappedKinetic_form_nonneg {d : ℕ} (Λ₀ : ℝ)
    (π : Fin d → (Fin d → ℤ) → Circle) (hΛ : 0 < Λ₀)
    (g : LatSpace d) :
    0 ≤ (⟪g, cappedKinetic Λ₀ π g⟫_ℂ).re := by
  classical
  have hcap (a : Fin d) :
      0 ≤ (⟪g, capOp Λ₀ (covLap π a) g⟫_ℂ).re := by
    rcases cap_variational (covLap π a) (covLap_positive π a) Λ₀ hΛ with
      ⟨R, _, hR, _⟩
    rw [hR g, covLap, adjoint_comp_form_eq_norm_sq]
    positivity
  unfold cappedKinetic
  rw [re_inner_sum_apply]
  exact Finset.sum_nonneg (fun a _ => hcap a)

private lemma cappedKinetic_selfAdjoint {d : ℕ} (Λ₀ : ℝ)
    (π : Fin d → (Fin d → ℤ) → Circle) (hΛ : 0 < Λ₀) :
    IsSelfAdjoint (cappedKinetic Λ₀ π) := by
  classical
  have hsa (a : Fin d) : IsSelfAdjoint (capOp Λ₀ (covLap π a)) := by
    have hp := capOp_isPositive (covLap π a) (covLap_positive π a) Λ₀ hΛ
    exact hp.isSelfAdjoint
  change star (∑ a : Fin d, capOp Λ₀ (covLap π a)) =
    ∑ a : Fin d, capOp Λ₀ (covLap π a)
  rw [star_sum]
  exact Finset.sum_congr rfl (fun a _ => hsa a)

private def sliceOperator {d : ℕ} (Λ₀ : ℝ)
    (π : Fin d → (Fin d → ℤ) → Circle)
    (V : (Fin (d + 1) → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B) (n : ℤ) :
    LatSpace d →L[ℂ] LatSpace d :=
  cappedKinetic Λ₀ π - potential (sliceV V n) (sliceV_bounded V hV n)

private lemma lp_sum_norm_sq_le
    {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    (g : lp E 2) (s : Finset ι) :
    (∑ i ∈ s, ‖g i‖ ^ 2) ≤ ‖g‖ ^ 2 := by
  have hs := (memℓp_gen_iff' (p := 2) (by norm_num)).mp (lp.memℓp g) s
  rw [← lp.norm_rpow_eq_tsum (by norm_num) g] at hs
  simpa using hs

private lemma lp2_hasSum_norm_sq
    {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] (g : lp E 2) :
    HasSum (fun i => ‖g i‖ ^ 2) (‖g‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) g

private lemma latSpace_separable (d : ℕ) : TopologicalSpace.SeparableSpace (LatSpace d) := by
  have hc : TopologicalSpace.IsSeparable (Set.range (latDelta (d := d))) :=
    (Set.countable_range _).isSeparable
  have h1 := (hc.span (R := ℂ)).closure
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine h1.mono (fun g _ => ?_)
  have hg := lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top g
  refine mem_closure_of_tendsto hg (Filter.Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun x _ => ?_
  have hx : lp.single 2 x (g x) = g x • latDelta x := by
    unfold latDelta
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [hx]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

private def sliceEquiv (d : ℕ) : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, fun a => x a.succ)
  left_inv _ := rfl
  right_inv x := cons_head_tail x

/-- A sum over `ℤ^{d+1}` is the sum over the first coordinate of the sums over the slices. -/
private lemma slice_hasSum {d : ℕ} {F : (Fin (d + 1) → ℤ) → ℝ} {a : ℝ} (h : HasSum F a) :
    HasSum (fun n : ℤ => ∑' x : Fin d → ℤ, F (Fin.cons n x)) a := by
  have h1 : HasSum (fun p : ℤ × (Fin d → ℤ) => F (Fin.cons p.1 p.2)) a :=
    (sliceEquiv d).hasSum_iff.mpr h
  exact h1.prod_fiberwise fun n => (h1.summable.prod_factor n).hasSum

private lemma slices_norm_sq {d : ℕ} (f : LatSpace (d + 1)) (k : ℤ → LatSpace d)
    (hk : ∀ n x, ‖k n x‖ = ‖f (Fin.cons n x)‖) :
    HasSum (fun n => ‖k n‖ ^ 2) (‖f‖ ^ 2) := by
  have h := slice_hasSum (lp2_hasSum_norm_sq f)
  have he : (fun n : ℤ => ∑' x : Fin d → ℤ, ‖f (Fin.cons n x)‖ ^ 2) = fun n => ‖k n‖ ^ 2 := by
    funext n
    rw [← (lp2_hasSum_norm_sq (k n)).tsum_eq]
    exact tsum_congr fun x => by rw [hk]
  rwa [he] at h

private lemma sliceVec_mem {d : ℕ} (ρ : ℤ → (Fin d → ℤ) → Circle)
    (g : LatSpace (d + 1)) (n : ℤ) :
    Memℓp (fun x : Fin d → ℤ => (((ρ n x)⁻¹ : Circle) : ℂ) * g (Fin.cons n x)) 2 := by
  have h := lp.memℓp g
  rw [memℓp_gen_iff (by norm_num)] at h ⊢
  have hinj : Function.Injective
      (fun x : Fin d → ℤ => (Fin.cons n x : Fin (d + 1) → ℤ)) := by
    intro x y hxy
    funext a
    exact congrFun hxy a.succ
  refine (h.comp_injective hinj).congr fun x => ?_
  simp [norm_mul]

private def sliceVec {d : ℕ} (ρ : ℤ → (Fin d → ℤ) → Circle)
    (g : LatSpace (d + 1)) (n : ℤ) : LatSpace d :=
  ⟨fun x => (((ρ n x)⁻¹ : Circle) : ℂ) * g (Fin.cons n x), sliceVec_mem ρ g n⟩

private lemma sliceVec_norm_apply {d : ℕ} (ρ : ℤ → (Fin d → ℤ) → Circle)
    (g : LatSpace (d + 1)) (n : ℤ) (x : Fin d → ℤ) :
    ‖sliceVec ρ g n x‖ = ‖g (Fin.cons n x)‖ := by
  change ‖(((ρ n x)⁻¹ : Circle) : ℂ) * g (Fin.cons n x)‖ = _
  simp [norm_mul]

private lemma sliceVec_memℓp {d : ℕ} (ρ : ℤ → (Fin d → ℤ) → Circle)
    (g : LatSpace (d + 1)) : Memℓp (fun n : ℤ => sliceVec ρ g n) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa using (slices_norm_sq g (sliceVec ρ g) (sliceVec_norm_apply ρ g)).summable

/-- The gauge transformation and slicing map `J`. -/
private def sliceMap {d : ℕ} (ρ : ℤ → (Fin d → ℤ) → Circle) :
    LatSpace (d + 1) →ₗᵢ[ℂ] lp (fun _ : ℤ => LatSpace d) 2 where
  toFun g := ⟨fun n => sliceVec ρ g n, sliceVec_memℓp ρ g⟩
  map_add' g h := by
    ext n x
    exact mul_add _ _ _
  map_smul' c g := by
    ext n x
    exact mul_left_comm _ _ _
  norm_map' g := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    exact (lp2_hasSum_norm_sq _).unique
      (slices_norm_sq g (sliceVec ρ g) (sliceVec_norm_apply ρ g))

private lemma sliceMap_apply {d : ℕ} (ρ : ℤ → (Fin d → ℤ) → Circle)
    (g : LatSpace (d + 1)) (n : ℤ) : sliceMap ρ g n = sliceVec ρ g n := rfl

section LineDifference

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

private lemma lineShift_mem (k : lp (fun _ : ℤ => G) 2) :
    Memℓp (fun n : ℤ => k (n + 1)) 2 := by
  have h := lp.memℓp k
  rw [memℓp_gen_iff (by norm_num)] at h ⊢
  exact h.comp_injective (add_left_injective (1 : ℤ))

private def lineShift : lp (fun _ : ℤ => G) 2 →ₗ[ℂ] lp (fun _ : ℤ => G) 2 where
  toFun k := ⟨fun n => k (n + 1), lineShift_mem k⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma lineShift_norm (k : lp (fun _ : ℤ => G) 2) : ‖lineShift k‖ = ‖k‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  refine (lp2_hasSum_norm_sq (lineShift k)).unique ?_
  exact (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (lp2_hasSum_norm_sq k)

/-- The difference operator `(D k)(n) = k (n+1) - k n` on `ℓ²(ℤ; G)`. -/
private def lineDiff : lp (fun _ : ℤ => G) 2 →L[ℂ] lp (fun _ : ℤ => G) 2 :=
  lineShift.mkContinuous 1 (fun k => by rw [one_mul, lineShift_norm]) -
    ContinuousLinearMap.id ℂ _

private lemma lineDiff_apply (k : lp (fun _ : ℤ => G) 2) (n : ℤ) :
    lineDiff k n = k (n + 1) - k n := rfl

end LineDifference

private lemma potential_form_hasSum {d : ℕ} (V : (Fin d → ℤ) → ℝ)
    (hV : ∃ B, ∀ x, |V x| ≤ B) (g : LatSpace d) :
    HasSum (fun x => V x * ‖g x‖ ^ 2) (⟪g, potential V hV g⟫_ℂ).re := by
  have h := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) g (potential V hV g))
  have he : (fun x => V x * ‖g x‖ ^ 2) =
      fun x => Complex.reCLM ⟪g x, potential V hV g x⟫_ℂ := by
    funext x
    have hself : ⟪g x, g x⟫_ℂ = ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
      simpa using inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (g x)
    change V x * ‖g x‖ ^ 2 = (⟪g x, (V x : ℂ) • g x⟫_ℂ).re
    rw [inner_smul_right, hself, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [he]
  exact h

private lemma slice_potential_selfAdjoint {d : ℕ}
    (V : (Fin d → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B) :
    IsSelfAdjoint (potential V hV) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change ⟪potential V hV f, g⟫_ℂ = ⟪f, potential V hV g⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro x
  simp only [potential_apply]
  change ⟪(V x : ℂ) • f x, g x⟫_ℂ = ⟪f x, (V x : ℂ) • g x⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

private lemma slice_line_energy {d : ℕ}
    (π : Fin (d + 1) → (Fin (d + 1) → ℤ) → Circle)
    (ρ : ℤ → (Fin d → ℤ) → Circle)
    (hρstep : ∀ n x, ρ (n + 1) x = ρ n x * π 0 (Fin.cons n x))
    (g : LatSpace (d + 1)) :
    (⟪sliceMap ρ g, (ContinuousLinearMap.adjoint (lineDiff (G := LatSpace d)) ∘L lineDiff)
        (sliceMap ρ g)⟫_ℂ).re ≤ (⟪g, covLap π 0 g⟫_ℂ).re := by
  rw [covLap, adjoint_comp_form_eq_norm_sq, adjoint_comp_form_eq_norm_sq]
  refine le_of_eq ((lp2_hasSum_norm_sq (lineDiff (sliceMap ρ g))).unique ?_)
  exact slices_norm_sq (covDiff π 0 g) (fun n => lineDiff (sliceMap ρ g) n)
    (fun n x => gauged_covDiff_zero_norm π ρ hρstep g n x)

private lemma slice_cross_energy {d : ℕ}
    (π : Fin (d + 1) → (Fin (d + 1) → ℤ) → Circle)
    (ρ : ℤ → (Fin d → ℤ) → Circle) (s : Finset ℤ) (a : Fin d)
    (g : LatSpace (d + 1)) :
    (∑ n ∈ s, (⟪(sliceMap ρ g) n,
        covLap (slicePhase π ρ n) a ((sliceMap ρ g) n)⟫_ℂ).re) ≤
      (⟪g, covLap π a.succ g⟫_ℂ).re := by
  have h := slices_norm_sq (covDiff π a.succ g)
    (fun n => covDiff (slicePhase π ρ n) a ((sliceMap ρ g) n))
    (fun n x => gauged_covDiff_succ_norm π ρ g n a x)
  calc
    _ = ∑ n ∈ s, ‖covDiff (slicePhase π ρ n) a ((sliceMap ρ g) n)‖ ^ 2 :=
      Finset.sum_congr rfl fun n _ => adjoint_comp_form_eq_norm_sq _ _
    _ ≤ ‖covDiff π a.succ g‖ ^ 2 := sum_le_hasSum s (fun _ _ => sq_nonneg _) h
    _ = _ := (adjoint_comp_form_eq_norm_sq _ _).symm

private lemma slice_potential_form {d : ℕ}
    (V : (Fin (d + 1) → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B)
    (ρ : ℤ → (Fin d → ℤ) → Circle) (s : Finset ℤ)
    (houtside : ∀ n ∉ s, ∀ x, sliceV V n x ≤ 0) (g : LatSpace (d + 1)) :
    (⟪g, potential V hV g⟫_ℂ).re ≤
      ∑ n ∈ s, (⟪(sliceMap ρ g) n,
        potential (sliceV V n) (sliceV_bounded V hV n) ((sliceMap ρ g) n)⟫_ℂ).re := by
  have h := slice_hasSum (potential_form_hasSum V hV g)
  have he : (fun n : ℤ => ∑' x : Fin d → ℤ, V (Fin.cons n x) * ‖g (Fin.cons n x)‖ ^ 2) =
      fun n => (⟪(sliceMap ρ g) n,
        potential (sliceV V n) (sliceV_bounded V hV n) ((sliceMap ρ g) n)⟫_ℂ).re := by
    funext n
    rw [← (potential_form_hasSum (sliceV V n) (sliceV_bounded V hV n)
      ((sliceMap ρ g) n)).tsum_eq]
    refine tsum_congr fun x => ?_
    rw [sliceMap_apply, sliceVec_norm_apply]
    rfl
  rw [he] at h
  have hoff : ∀ n ∉ s, 0 ≤ -(⟪(sliceMap ρ g) n,
      potential (sliceV V n) (sliceV_bounded V hV n) ((sliceMap ρ g) n)⟫_ℂ).re := by
    intro n hn
    refine neg_nonneg.mpr (hasSum_le (fun x => ?_)
      (potential_form_hasSum (sliceV V n) (sliceV_bounded V hV n) ((sliceMap ρ g) n))
      hasSum_zero)
    exact mul_nonpos_of_nonpos_of_nonneg (houtside n hn x) (sq_nonneg _)
  have hneg := sum_le_hasSum s hoff h.neg
  rw [Finset.sum_neg_distrib] at hneg
  exact neg_le_neg_iff.mp hneg

private lemma slicing_l2_geometry_core {d : ℕ} (Λ₀ q : ℝ)
    (π : Fin (d + 1) → (Fin (d + 1) → ℤ) → Circle)
    (V : (Fin (d + 1) → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B)
    (hΛ : 0 < Λ₀) (hq : 0 < q) (hVq : ∀ x, V x ≤ q)
    (hs : {x | 0 < V x}.Finite)
    (ρ : ℤ → (Fin d → ℤ) → Circle)
    (hρzero : ∀ x, ρ 0 x = 1)
    (hρstep : ∀ n x, ρ (n + 1) x = ρ n x * π 0 (Fin.cons n x))
    (houtside : ∀ n ∉ sliceIndex hs, ∀ x, sliceV V n x ≤ 0) :
    TopologicalSpace.SeparableSpace (LatSpace d) ∧
      ∃ (J : LatSpace (d + 1) →ₗᵢ[ℂ] lp (fun _ : ℤ => LatSpace d) 2)
        (D : lp (fun _ : ℤ => LatSpace d) 2 →L[ℂ]
          lp (fun _ : ℤ => LatSpace d) 2),
        (∀ g n, D g n = g (n + 1) - g n) ∧
        (∀ n, IsSelfAdjoint
          (potential (sliceV V n) (sliceV_bounded V hV n))) ∧
        (∀ n g,
          (⟪g, potential (sliceV V n) (sliceV_bounded V hV n) g⟫_ℂ).re ≤
            q * ‖g‖ ^ 2) ∧
        (∀ n ∉ sliceIndex hs, ∀ g,
          (⟪g, potential (sliceV V n) (sliceV_bounded V hV n) g⟫_ℂ).re ≤ 0) ∧
        (∀ g,
          (⟪J g, (ContinuousLinearMap.adjoint D ∘L D) (J g)⟫_ℂ).re ≤
            (⟪g, covLap π 0 g⟫_ℂ).re) ∧
        (∀ a g,
          (∑ n ∈ sliceIndex hs,
            (⟪(J g) n, covLap (slicePhase π ρ n) a ((J g) n)⟫_ℂ).re) ≤
              (⟪g, covLap π a.succ g⟫_ℂ).re) ∧
        ∀ g,
          (⟪g, potential V hV g⟫_ℂ).re ≤
            ∑ n ∈ sliceIndex hs,
              (⟪(J g) n,
                potential (sliceV V n) (sliceV_bounded V hV n) ((J g) n)⟫_ℂ).re := by
  refine ⟨latSpace_separable d, sliceMap ρ, lineDiff, lineDiff_apply,
    fun n => slice_potential_selfAdjoint _ _, ?_, ?_,
    slice_line_energy π ρ hρstep,
    slice_cross_energy π ρ (sliceIndex hs),
    slice_potential_form V hV ρ (sliceIndex hs) houtside⟩
  · intro n g
    exact hasSum_le
      (fun x => mul_le_mul_of_nonneg_right (hVq (Fin.cons n x)) (sq_nonneg _))
      (potential_form_hasSum (sliceV V n) (sliceV_bounded V hV n) g)
      ((lp2_hasSum_norm_sq g).mul_left q)
  · intro n hn g
    exact hasSum_le
      (fun x => mul_nonpos_of_nonpos_of_nonneg (houtside n hn x) (sq_nonneg _))
      (potential_form_hasSum (sliceV V n) (sliceV_bounded V hV n) g) hasSum_zero

private lemma slicing_l2_geometry {d : ℕ} (Λ₀ q : ℝ)
    (π : Fin (d + 1) → (Fin (d + 1) → ℤ) → Circle)
    (V : (Fin (d + 1) → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B)
    (hΛ : 0 < Λ₀) (hq : 0 < q) (hVq : ∀ x, V x ≤ q)
    (hs : {x | 0 < V x}.Finite)
    (ρ : ℤ → (Fin d → ℤ) → Circle)
    (hρzero : ∀ x, ρ 0 x = 1)
    (hρstep : ∀ n x, ρ (n + 1) x = ρ n x * π 0 (Fin.cons n x))
    (houtside : ∀ n ∉ sliceIndex hs, ∀ x, sliceV V n x ≤ 0) :
    TopologicalSpace.SeparableSpace (LatSpace d) ∧
      ∃ (J : LatSpace (d + 1) →ₗᵢ[ℂ] lp (fun _ : ℤ => LatSpace d) 2)
        (D : lp (fun _ : ℤ => LatSpace d) 2 →L[ℂ]
          lp (fun _ : ℤ => LatSpace d) 2),
        (∀ g n, D g n = g (n + 1) - g n) ∧
        (∀ n, IsSelfAdjoint
          (potential (sliceV V n) (sliceV_bounded V hV n))) ∧
        (∀ n g,
          (⟪g, potential (sliceV V n) (sliceV_bounded V hV n) g⟫_ℂ).re ≤
            q * ‖g‖ ^ 2) ∧
        (∀ n ∉ sliceIndex hs, ∀ g,
          (⟪g, potential (sliceV V n) (sliceV_bounded V hV n) g⟫_ℂ).re ≤ 0) ∧
        (∀ g,
          (⟪J g, (ContinuousLinearMap.adjoint D ∘L D) (J g)⟫_ℂ).re ≤
            (⟪g, covLap π 0 g⟫_ℂ).re) ∧
        (∀ a g,
          (∑ n ∈ sliceIndex hs,
            (⟪(J g) n, covLap (slicePhase π ρ n) a ((J g) n)⟫_ℂ).re) ≤
              (⟪g, covLap π a.succ g⟫_ℂ).re) ∧
        (∀ g r,
          (∑ n ∈ sliceIndex hs, ‖(J g) n - (J r) n‖ ^ 2) ≤
            ‖g - r‖ ^ 2) ∧
        ∀ g,
          (⟪g, potential V hV g⟫_ℂ).re ≤
            ∑ n ∈ sliceIndex hs,
              (⟪(J g) n,
                potential (sliceV V n) (sliceV_bounded V hV n) ((J g) n)⟫_ℂ).re := by
  rcases slicing_l2_geometry_core Λ₀ q π V hV hΛ hq hVq hs ρ
      hρzero hρstep houtside with
    ⟨hsep, J, D, hD, hVsa, hVupper, hVoutside, hzero, hsucc, hpot⟩
  refine ⟨hsep, J, D, hD, hVsa, hVupper, hVoutside, hzero, hsucc, ?_, hpot⟩
  intro g r
  have hd := lp_sum_norm_sq_le (J (g - r)) (sliceIndex hs)
  rw [J.norm_map] at hd
  simpa only [map_sub, lp.coeFn_sub, Pi.sub_apply] using hd

private lemma slicing_uncapped_geometry {d : ℕ} (Λ₀ q : ℝ)
    (π : Fin (d + 1) → (Fin (d + 1) → ℤ) → Circle)
    (V : (Fin (d + 1) → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B)
    (hΛ : 0 < Λ₀) (hq : 0 < q) (hVq : ∀ x, V x ≤ q)
    (hs : {x | 0 < V x}.Finite)
    (ρ : ℤ → (Fin d → ℤ) → Circle)
    (hρzero : ∀ x, ρ 0 x = 1)
    (hρstep : ∀ n x, ρ (n + 1) x = ρ n x * π 0 (Fin.cons n x))
    (houtside : ∀ n ∉ sliceIndex hs, ∀ x, sliceV V n x ≤ 0) :
    TopologicalSpace.SeparableSpace (LatSpace d) ∧
      ∃ (J : LatSpace (d + 1) →ₗᵢ[ℂ] lp (fun _ : ℤ => LatSpace d) 2)
        (D : lp (fun _ : ℤ => LatSpace d) 2 →L[ℂ]
          lp (fun _ : ℤ => LatSpace d) 2),
        (∀ g n, D g n = g (n + 1) - g n) ∧
        (∀ n, IsSelfAdjoint (sliceOperator Λ₀ (slicePhase π ρ n) V hV n)) ∧
        (∀ n g, -(q * ‖g‖ ^ 2) ≤
          (⟪g, sliceOperator Λ₀ (slicePhase π ρ n) V hV n g⟫_ℂ).re) ∧
        (∀ n ∉ sliceIndex hs, ∀ g,
          0 ≤ (⟪g, sliceOperator Λ₀ (slicePhase π ρ n) V hV n g⟫_ℂ).re) ∧
        (∀ a, (covLap π a).IsPositive) ∧
        (∀ n a, (covLap (slicePhase π ρ n) a).IsPositive) ∧
        (ContinuousLinearMap.adjoint D ∘L D).IsPositive ∧
        (∀ g,
          (⟪J g, (ContinuousLinearMap.adjoint D ∘L D) (J g)⟫_ℂ).re ≤
            (⟪g, covLap π 0 g⟫_ℂ).re) ∧
        (∀ a g,
          (∑ n ∈ sliceIndex hs,
            (⟪(J g) n, covLap (slicePhase π ρ n) a ((J g) n)⟫_ℂ).re) ≤
              (⟪g, covLap π a.succ g⟫_ℂ).re) ∧
        (∀ g r,
          (∑ n ∈ sliceIndex hs, ‖(J g) n - (J r) n‖ ^ 2) ≤
            ‖g - r‖ ^ 2) ∧
        ∀ g,
          (⟪g, potential V hV g⟫_ℂ).re ≤
            ∑ n ∈ sliceIndex hs,
              (⟪(J g) n,
                potential (sliceV V n) (sliceV_bounded V hV n) ((J g) n)⟫_ℂ).re := by
  rcases slicing_l2_geometry Λ₀ q π V hV hΛ hq hVq hs ρ
      hρzero hρstep houtside with
    ⟨hsep, J, D, hD, hVsa, hVupper, hVoutside, hzero, hsucc, hdist, hpot⟩
  refine ⟨hsep, J, D, hD, ?_, ?_, ?_, ?_, ?_, ?_, hzero, hsucc, hdist, hpot⟩
  · intro n
    have hk := ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (cappedKinetic_selfAdjoint Λ₀ (slicePhase π ρ n) hΛ)
    have hv := ContinuousLinearMap.isSelfAdjoint_iff'.mp (hVsa n)
    refine ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_
    rw [sliceOperator, map_sub, hk, hv]
  · intro n g
    have hk := cappedKinetic_form_nonneg Λ₀ (slicePhase π ρ n) hΛ g
    have hv := hVupper n g
    simp only [sliceOperator, ContinuousLinearMap.sub_apply,
      inner_sub_right, Complex.sub_re]
    linarith only [hk, hv]
  · intro n hn g
    have hk := cappedKinetic_form_nonneg Λ₀ (slicePhase π ρ n) hΛ g
    have hv := hVoutside n hn g
    simp only [sliceOperator, ContinuousLinearMap.sub_apply,
      inner_sub_right, Complex.sub_re]
    linarith only [hk, hv]
  · exact covLap_positive π
  · intro n
    exact covLap_positive (slicePhase π ρ n)
  · exact D.isPositive_adjoint_comp_self

private lemma slicing_of_gauge {d : ℕ} (Λ₀ q : ℝ)
    (π : Fin (d + 1) → (Fin (d + 1) → ℤ) → Circle)
    (V : (Fin (d + 1) → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B)
    (hΛ : 0 < Λ₀) (hq : 0 < q) (hVq : ∀ x, V x ≤ q)
    (hs : {x | 0 < V x}.Finite)
    (ρ : ℤ → (Fin d → ℤ) → Circle)
    (hρzero : ∀ x, ρ 0 x = 1)
    (hρstep : ∀ n x, ρ (n + 1) x = ρ n x * π 0 (Fin.cons n x))
    (houtside : ∀ n ∉ sliceIndex hs, ∀ x, sliceV V n x ≤ 0) :
    TopologicalSpace.SeparableSpace (LatSpace d) ∧
      ∃ (J : LatSpace (d + 1) →ₗᵢ[ℂ] lp (fun _ : ℤ => LatSpace d) 2)
        (D : lp (fun _ : ℤ => LatSpace d) 2 →L[ℂ]
          lp (fun _ : ℤ => LatSpace d) 2),
        (∀ g n, D g n = g (n + 1) - g n) ∧
        (∀ n, IsSelfAdjoint (sliceOperator Λ₀ (slicePhase π ρ n) V hV n)) ∧
        (∀ n g, -(q * ‖g‖ ^ 2) ≤
          (⟪g, sliceOperator Λ₀ (slicePhase π ρ n) V hV n g⟫_ℂ).re) ∧
        (∀ n ∉ sliceIndex hs, ∀ g,
          0 ≤ (⟪g, sliceOperator Λ₀ (slicePhase π ρ n) V hV n g⟫_ℂ).re) ∧
        ∀ g,
          (⟪J g, capOp Λ₀ (ContinuousLinearMap.adjoint D ∘L D) (J g)⟫_ℂ).re +
            ∑ n ∈ sliceIndex hs,
              (⟪(J g) n,
                sliceOperator Λ₀ (slicePhase π ρ n) V hV n ((J g) n)⟫_ℂ).re ≤
            (⟪g, (cappedKinetic Λ₀ π - potential V hV) g⟫_ℂ).re := by
  classical
  rcases slicing_uncapped_geometry Λ₀ q π V hV hΛ hq hVq hs ρ
      hρzero hρstep houtside with
    ⟨hsep, J, D, hD, hA, hlower, hnonneg, hpos, hposSlice, hposD,
      hzero, hsucc, hdist, hpot⟩
  refine ⟨hsep, J, D, hD, hA, hlower, hnonneg, ?_⟩
  intro g
  have h0 := capOp_form_le_of_linearIsometry J (covLap π 0)
    (ContinuousLinearMap.adjoint D ∘L D) (hpos 0) hposD Λ₀ hΛ hzero g
  have ha (a : Fin d) :
      (∑ n ∈ sliceIndex hs,
        (⟪(J g) n,
          capOp Λ₀ (covLap (slicePhase π ρ n) a) ((J g) n)⟫_ℂ).re) ≤
        (⟪g, capOp Λ₀ (covLap π a.succ) g⟫_ℂ).re := by
    exact capOp_sum_form_le (sliceIndex hs) (fun r n => (J r) n)
      (covLap π a.succ) (fun n => covLap (slicePhase π ρ n) a)
      (hpos a.succ) (fun n => hposSlice n a) Λ₀ hΛ (hsucc a) hdist g
  have hsum :
      (∑ a : Fin d, ∑ n ∈ sliceIndex hs,
        (⟪(J g) n,
          capOp Λ₀ (covLap (slicePhase π ρ n) a) ((J g) n)⟫_ℂ).re) ≤
        ∑ a : Fin d, (⟪g, capOp Λ₀ (covLap π a.succ) g⟫_ℂ).re := by
    exact Finset.sum_le_sum (fun a _ => ha a)
  have hkin :
      (⟪g, cappedKinetic Λ₀ π g⟫_ℂ).re =
        (⟪g, capOp Λ₀ (covLap π 0) g⟫_ℂ).re +
          ∑ a : Fin d, (⟪g, capOp Λ₀ (covLap π a.succ) g⟫_ℂ).re := by
    unfold cappedKinetic
    rw [re_inner_sum_apply]
    exact Fin.sum_univ_succ _
  have hsplit :
      (∑ n ∈ sliceIndex hs,
        (⟪(J g) n,
          sliceOperator Λ₀ (slicePhase π ρ n) V hV n ((J g) n)⟫_ℂ).re) =
        (∑ a : Fin d, ∑ n ∈ sliceIndex hs,
          (⟪(J g) n,
            capOp Λ₀ (covLap (slicePhase π ρ n) a) ((J g) n)⟫_ℂ).re) -
          ∑ n ∈ sliceIndex hs,
            (⟪(J g) n,
              potential (sliceV V n) (sliceV_bounded V hV n) ((J g) n)⟫_ℂ).re := by
    simp only [sliceOperator, ContinuousLinearMap.sub_apply, inner_sub_right,
      Complex.sub_re, cappedKinetic, re_inner_sum_apply, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  rw [hsplit, ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re, hkin]
  have hp := hpot g
  linarith only [h0, hsum, hp]

/-- The geometric slicing and gauge transformation, before applying trace estimates. -/
private lemma slicing_data {d : ℕ} (Λ₀ q : ℝ)
    (π : Fin (d + 1) → (Fin (d + 1) → ℤ) → Circle)
    (V : (Fin (d + 1) → ℤ) → ℝ) (hV : ∃ B, ∀ x, |V x| ≤ B)
    (hΛ : 0 < Λ₀) (hq : 0 < q) (hVq : ∀ x, V x ≤ q)
    (hs : {x | 0 < V x}.Finite) :
    TopologicalSpace.SeparableSpace (LatSpace d) ∧
      ∃ (J : LatSpace (d + 1) →ₗᵢ[ℂ] lp (fun _ : ℤ => LatSpace d) 2)
        (D : lp (fun _ : ℤ => LatSpace d) 2 →L[ℂ]
          lp (fun _ : ℤ => LatSpace d) 2)
        (π' : ℤ → Fin d → (Fin d → ℤ) → Circle),
        (∀ g n, D g n = g (n + 1) - g n) ∧
        (∀ n, IsSelfAdjoint (sliceOperator Λ₀ (π' n) V hV n)) ∧
        (∀ n g, -(q * ‖g‖ ^ 2) ≤
          (⟪g, sliceOperator Λ₀ (π' n) V hV n g⟫_ℂ).re) ∧
        (∀ n ∉ sliceIndex hs, ∀ g,
          0 ≤ (⟪g, sliceOperator Λ₀ (π' n) V hV n g⟫_ℂ).re) ∧
        ∀ g,
          (⟪J g, capOp Λ₀ (ContinuousLinearMap.adjoint D ∘L D) (J g)⟫_ℂ).re +
            ∑ n ∈ sliceIndex hs,
              (⟪(J g) n, sliceOperator Λ₀ (π' n) V hV n ((J g) n)⟫_ℂ).re ≤
            (⟪g, (cappedKinetic Λ₀ π - potential V hV) g⟫_ℂ).re := by
  rcases slicing_of_gauge Λ₀ q π V hV hΛ hq hVq hs
      (sliceGauge π) (sliceGauge_zero π) (sliceGauge_succ π)
      (sliceV_nonpos_of_not_mem V hs) with
    ⟨hsep, J, D, hD, hA, hlower, hnonneg, hform⟩
  exact ⟨hsep, J, D, slicePhase π (sliceGauge π), hD, hA, hlower, hnonneg, hform⟩

/-- The step from dimension `d` to dimension `d + 1`: the first coordinate is the line, and the others give the
operator-valued potential. The phases on the bonds in the first direction are removed by a gauge transformation. -/
theorem traceBound_succ (hone : OneDimBound) (d : ℕ) (h : TraceBound d) : TraceBound (d + 1) := by
  classical
  rcases hone with ⟨C₁, c₁, hC₁, hc₁, hone'⟩
  rcases hs_neg_part_le d h with ⟨C₂, c₂, hC₂, hc₂, hhs⟩
  refine ⟨C₁ + C₂ + C₁ * C₂, min c₁ c₂, by positivity, by positivity, ?_⟩
  intro δ Λ₀ q π V hV hδ hδ8 hΛ hq hsmall hsmallΛ hVq hs m u hu
  have hq₁ : q ≤ c₁ * δ ^ 2 :=
    hsmall.trans
      (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (sq_nonneg δ))
  have hq₂ : q ≤ c₂ * δ ^ 2 :=
    hsmall.trans
      (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (sq_nonneg δ))
  have hq₁Λ : q ≤ c₁ * δ ^ 2 * Λ₀ :=
    hsmallΛ.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (sq_nonneg δ)) hΛ.le)
  have hq₂Λ : q ≤ c₂ * δ ^ 2 * Λ₀ :=
    hsmallΛ.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (sq_nonneg δ)) hΛ.le)
  rcases slicing_data Λ₀ q π V hV hΛ hq hVq hs with
    ⟨hsep, J, D, π', hD, hA, hAlower, hAnonneg, hgeom⟩
  letI : TopologicalSpace.SeparableSpace (LatSpace d) := hsep
  let Q : ℤ → LatSpace d →L[ℂ] LatSpace d :=
    fun n => negPow 1 (sliceOperator Λ₀ (π' n) V hV n)
  have hbounds (n : ℤ) : (Q n).IsPositive ∧ ‖Q n‖ ≤ q := by
    exact neg_part_bounds (sliceOperator Λ₀ (π' n) V hV n)
      (hA n) q hq.le (hAlower n)
  have hQzero (n : ℤ) (hn : n ∉ sliceIndex hs) : Q n = 0 := by
    have hzero := neg_part_bounds (sliceOperator Λ₀ (π' n) V hV n)
      (hA n) 0 (by norm_num)
      (by
        intro g
        simpa only [zero_mul, neg_zero] using hAnonneg n hn g)
    have hz : ‖Q n‖ ≤ 0 := hzero.2
    exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg (Q n)))
  have hform (g : LatSpace (d + 1)) :
      (⟪J g, capOp Λ₀ (ContinuousLinearMap.adjoint D ∘L D) (J g)⟫_ℂ).re -
          ∑ n ∈ sliceIndex hs, (⟪(J g) n, Q n ((J g) n)⟫_ℂ).re ≤
        (⟪g, (cappedKinetic Λ₀ π - potential V hV) g⟫_ℂ).re := by
    have hsum :
        (∑ n ∈ sliceIndex hs, -(⟪(J g) n, Q n ((J g) n)⟫_ℂ).re) ≤
          ∑ n ∈ sliceIndex hs,
            (⟪(J g) n, sliceOperator Λ₀ (π' n) V hV n ((J g) n)⟫_ℂ).re := by
      apply Finset.sum_le_sum
      intro n hn
      exact neg_part_le (sliceOperator Λ₀ (π' n) V hV n) (hA n) ((J g) n)
    rw [Finset.sum_neg_distrib] at hsum
    linarith [hgeom g]
  have hslice (n : ℤ) :
      hsNormSq (Q n) ≤
        ENNReal.ofReal ((1 + C₂ * δ) * ltConst 2 d *
          ∑ x ∈ (sliceV_finite V hs n).toFinset,
            sliceV V n x ^ (2 + (d : ℝ) / 2)) := by
    exact hhs δ Λ₀ q (π' n) (sliceV V n) (sliceV_bounded V hV n)
      hδ hδ8 hΛ hq hq₂ hq₂Λ (fun x => hVq (Fin.cons n x))
      (sliceV_finite V hs n)
  have hQfinite (n : ℤ) : hsNormSq (Q n) < ⊤ :=
    lt_of_le_of_lt (hslice n) (by simp)
  have hJu : Orthonormal ℂ (fun i => J (u i)) := by
    simpa only [Function.comp_def] using hu.comp_linearIsometry J
  have hline := hone' (LatSpace d) D Q (sliceIndex hs) δ Λ₀ q
    hD (fun n => (hbounds n).1) (fun n => (hbounds n).2) hQzero hQfinite
    hδ hδ8 hΛ hq hq₁ hq₁Λ m (fun i => J (u i)) hJu
  have hfamily :
      (∑ i, (max 0
        (-(⟪u i, (cappedKinetic Λ₀ π - potential V hV) (u i)⟫_ℂ).re)) ^
          (3 / 2 : ℝ)) ≤
        ∑ i, (max 0
          (-((⟪J (u i), capOp Λ₀ (ContinuousLinearMap.adjoint D ∘L D)
                (J (u i))⟫_ℂ).re -
            ∑ n ∈ sliceIndex hs,
              (⟪(J (u i)) n, Q n ((J (u i)) n)⟫_ℂ).re))) ^
            (3 / 2 : ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    exact Real.rpow_le_rpow (le_max_left _ _)
      (max_le_max le_rfl (neg_le_neg (hform (u i)))) (by norm_num)
  let S : ℝ := ∑ x ∈ hs.toFinset, V x ^ (2 + (d : ℝ) / 2)
  have hS : 0 ≤ S :=
    positive_support_sum_nonneg V hs (2 + (d : ℝ) / 2)
  have hlt : 0 ≤ ltConst 2 d := ltConst_two_nonneg d
  have hK : 0 ≤ (1 + C₂ * δ) * ltConst 2 d :=
    mul_nonneg (by positivity) hlt
  have hHS :
      (∑ n ∈ sliceIndex hs, hsNormSq (Q n)) ≤
        ENNReal.ofReal ((1 + C₂ * δ) * ltConst 2 d * S) := by
    calc
      _ ≤ ∑ n ∈ sliceIndex hs,
          ENNReal.ofReal ((1 + C₂ * δ) * ltConst 2 d *
            ∑ x ∈ (sliceV_finite V hs n).toFinset,
              sliceV V n x ^ (2 + (d : ℝ) / 2)) :=
        Finset.sum_le_sum (fun n hn => hslice n)
      _ = ENNReal.ofReal (((1 + C₂ * δ) * ltConst 2 d) *
          ∑ n ∈ sliceIndex hs,
            ∑ x ∈ (sliceV_finite V hs n).toFinset,
              sliceV V n x ^ (2 + (d : ℝ) / 2)) := by
        symm
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
        intro n hn
        exact mul_nonneg hK
          (positive_support_sum_nonneg (sliceV V n) (sliceV_finite V hs n)
            (2 + (d : ℝ) / 2))
      _ = _ := by
        simpa only [sliceV, S] using
          congrArg
            (fun t : ℝ => ENNReal.ofReal ((1 + C₂ * δ) * ltConst 2 d * t))
            (sum_slices V hs (fun x => V x ^ (2 + (d : ℝ) / 2)))
  have ha₁ : 0 ≤ (1 + C₁ * δ) * (3 / 16 : ℝ) := by positivity
  have ha₂ : 0 ≤ (1 + C₂ * δ) * ltConst 2 d * S := mul_nonneg hK hS
  have henn := (ENNReal.ofReal_le_ofReal hfamily).trans
    (hline.trans (mul_le_mul le_rfl hHS zero_le zero_le))
  have hreal :
      (∑ i, (max 0
        (-(⟪u i, (cappedKinetic Λ₀ π - potential V hV) (u i)⟫_ℂ).re)) ^
          (3 / 2 : ℝ)) ≤
        (1 + C₁ * δ) * (3 / 16 : ℝ) *
          ((1 + C₂ * δ) * ltConst 2 d * S) := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha₁ ha₂)).mp
    rw [ENNReal.ofReal_mul ha₁]
    exact henn
  have hδone : δ ≤ 1 := by linarith
  have hδsq : δ * δ ≤ δ := by
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδone)]
  have hcoeff :
      (1 + C₁ * δ) * (1 + C₂ * δ) ≤
        1 + (C₁ + C₂ + C₁ * C₂) * δ := by
    have hm := mul_le_mul_of_nonneg_left hδsq (mul_nonneg hC₁.le hC₂.le)
    nlinarith only [hm]
  have hexp :
      ((3 : ℝ) + ((d + 1 : ℕ) : ℝ)) / 2 = 2 + (d : ℝ) / 2 := by
    push_cast
    ring
  rw [hexp]
  calc
    _ ≤ (1 + C₁ * δ) * (3 / 16 : ℝ) *
        ((1 + C₂ * δ) * ltConst 2 d * S) := hreal
    _ = ((1 + C₁ * δ) * (1 + C₂ * δ)) *
        ((3 / 16 : ℝ) * ltConst 2 d * S) := by ring
    _ ≤ (1 + (C₁ + C₂ + C₁ * C₂) * δ) *
        ((3 / 16 : ℝ) * ltConst 2 d * S) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = (1 + (C₁ + C₂ + C₁ * C₂) * δ) *
        ltConst (3 / 2) (d + 1) * S := by
      rw [ltConst_mul d]
      ring
    _ = _ := rfl

theorem traceBound (d : ℕ) : TraceBound d := by
  induction d with
  | zero => exact traceBound_zero
  | succ d ih => exact traceBound_succ (oneDimBound) d ih

end HubbardDoping.Trace
