-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Boxes
public import HubbardCoexistence.Phys.FreeDomain.Eig
public import HubbardCoexistence.Phys.FreeDomain.Truncate
import Mathlib

/-! # Smooth interpolation of lattice functions -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.FreeDomain

open scoped BigOperators ContDiff
open MeasureTheory

variable {d : ℕ}

/-! ### Products of one-variable functions -/

/-- The product hat centred at the lattice cell `y`. -/
def hatAt (y : Fin d → ℤ) (x : Space d) : ℝ := ∏ i, hatFun (x i - y i)

/-- The product hat with the bump in direction `j`. -/
def slopeAt (j : Fin d) (y : Fin d → ℤ) (x : Space d) : ℝ :=
  ∏ i, (if i = j then bumpFun else hatFun) (x i - y i)

theorem hatAt_nonneg (y : Fin d → ℤ) (x : Space d) : 0 ≤ hatAt y x :=
  Finset.prod_nonneg fun _ _ => hatFun_nonneg _

theorem slopeAt_nonneg (j : Fin d) (y : Fin d → ℤ) (x : Space d) : 0 ≤ slopeAt j y x :=
  Finset.prod_nonneg fun i _ => by
    split_ifs
    · exact bumpFun_nonneg _
    · exact hatFun_nonneg _

theorem hatAt_ne_zero {y : Fin d → ℤ} {x : Space d} (h : hatAt y x ≠ 0) (j : Fin d) :
    -1 < x j - y j ∧ x j - y j < 2 := by
  have := Finset.prod_ne_zero_iff.1 h j (Finset.mem_univ j)
  exact ⟨not_le.1 fun h => this (hatFun_zero_left h), not_le.1 fun h => this (hatFun_zero_right h)⟩

theorem slopeAt_ne_zero {k : Fin d} {y : Fin d → ℤ} {x : Space d} (h : slopeAt k y x ≠ 0)
    (j : Fin d) : -1 < x j - y j ∧ x j - y j < 2 := by
  have := Finset.prod_ne_zero_iff.1 h j (Finset.mem_univ j)
  split_ifs at this
  · refine ⟨not_le.1 fun h => this (bumpFun_zero_left h), ?_⟩
    have : x j - y j < 1 := not_le.1 fun h => this (bumpFun_zero_right h)
    linarith
  · exact ⟨not_le.1 fun h => this (hatFun_zero_left h),
      not_le.1 fun h => this (hatFun_zero_right h)⟩

theorem compactSupport_of_coord {f : Space d → ℝ} (a b : Fin d → ℝ)
    (h : ∀ x, f x ≠ 0 → ∀ j, a j ≤ x j ∧ x j ≤ b j) : HasCompactSupport f := by
  have hK : IsCompact {x : Space d | ∀ j, a j ≤ x j ∧ x j ≤ b j} := by
    have h1 := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun j => isCompact_Icc (a := a j) (b := b j))
    refine h1.of_isClosed_subset ?_ ?_
    · simp only [Set.ofPred_forall, Set.ofPred_and]
      refine isClosed_iInter fun j => IsClosed.inter ?_ ?_
      · exact isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
      · exact isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) j).continuous continuous_const
    · intro x hx j _
      exact hx j
  refine HasCompactSupport.intro hK fun x hx => ?_
  by_contra h0
  exact hx (h x h0)

theorem hatAt_hasCompactSupport (y : Fin d → ℤ) : HasCompactSupport (hatAt y) :=
  compactSupport_of_coord (fun j => y j - 1) (fun j => y j + 2) fun x hx j => by
    have := hatAt_ne_zero hx j
    constructor <;> linarith [this.1, this.2]

theorem slopeAt_hasCompactSupport (k : Fin d) (y : Fin d → ℤ) : HasCompactSupport (slopeAt k y) :=
  compactSupport_of_coord (fun j => y j - 1) (fun j => y j + 2) fun x hx j => by
    have := slopeAt_ne_zero hx j
    constructor <;> linarith [this.1, this.2]

theorem coord_contDiff (j : Fin d) (c : ℝ) : ContDiff ℝ ∞ fun x : Space d => x j - c :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.sub contDiff_const

theorem hatAt_contDiff (y : Fin d → ℤ) : ContDiff ℝ ∞ (hatAt y) :=
  contDiff_prod fun i _ => hatFun_contDiff.comp (coord_contDiff i _)

theorem slopeAt_continuous (k : Fin d) (y : Fin d → ℤ) : Continuous (slopeAt k y) :=
  continuous_finsetProd _ fun i _ => by
    split_ifs
    · exact bumpFun_contDiff.continuous.comp (coord_contDiff i _).continuous
    · exact hatFun_contDiff.continuous.comp (coord_contDiff i _).continuous

theorem hatAt_integrable (y : Fin d → ℤ) : Integrable (hatAt y) :=
  (hatAt_contDiff y).continuous.integrable_of_hasCompactSupport (hatAt_hasCompactSupport y)

theorem slopeAt_integrable (k : Fin d) (y : Fin d → ℤ) : Integrable (slopeAt k y) :=
  (slopeAt_continuous k y).integrable_of_hasCompactSupport (slopeAt_hasCompactSupport k y)

theorem integral_prod_coord (f : Fin d → ℝ → ℝ) :
    ∫ x : Space d, ∏ i, f i (x i) = ∏ i, ∫ s, f i s := by
  rw [← integral_fintype_prod_volume_eq_prod f]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
    (fun x : Fin d → ℝ => ∏ i, f i (x i))

theorem integral_hatAt (y : Fin d → ℤ) : ∫ x, hatAt y x = 1 := by
  unfold hatAt
  rw [integral_prod_coord fun i s => hatFun (s - y i)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [integral_sub_right_eq_self hatFun (y i : ℝ), integral_hatFun]

theorem integral_slopeAt (k : Fin d) (y : Fin d → ℤ) : ∫ x, slopeAt k y x = 1 := by
  unfold slopeAt
  rw [integral_prod_coord fun i s => (if i = k then bumpFun else hatFun) (s - y i)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [integral_sub_right_eq_self (if i = k then bumpFun else hatFun) (y i : ℝ)]
  split_ifs
  · exact integral_bumpFun
  · exact integral_hatFun

/-! ### Partition of unity on a large box -/

/-- The box `[-N, N]^d`. -/
def bigBox (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (-(N : ℤ)) (-(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ))

theorem mem_bigBox {N : ℕ} {y : Fin d → ℤ} : y ∈ bigBox d N ↔ ∀ j, |y j| ≤ N := by
  unfold bigBox
  simp only [Fintype.mem_piFinset, Finset.mem_Ico, abs_le]
  refine forall_congr' fun j => ?_
  push_cast
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem sum_bigBox_prod (N : ℕ) (f : Fin d → ℤ → ℝ) : ∑ y ∈ bigBox d N, ∏ i, f i (y i) =
    ∏ i, ∑ k ∈ Finset.Ico (-(N : ℤ)) (-(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ)), f i k :=
  (Finset.prod_univ_sum _ _).symm

theorem sum_hatAt_le (N : ℕ) (x : Space d) : ∑ y ∈ bigBox d N, hatAt y x ≤ 1 := by
  unfold hatAt
  rw [sum_bigBox_prod N fun i k => hatFun (x i - k)]
  exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun k _ => hatFun_nonneg _)
    fun i _ => sum_hatFun_le _ _ _

theorem sum_slopeAt_le (j : Fin d) (N : ℕ) (x : Space d) : ∑ y ∈ bigBox d N, slopeAt j y x ≤ 1 := by
  unfold slopeAt
  rw [sum_bigBox_prod N fun i k => (if i = j then bumpFun else hatFun) (x i - k)]
  refine Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun k _ => ?_) fun i _ => ?_
  · split_ifs
    · exact bumpFun_nonneg _
    · exact hatFun_nonneg _
  · split_ifs
    · exact sum_bumpFun_le _ _ _
    · exact sum_hatFun_le _ _ _

theorem sum_hatAt_eq {N : ℕ} {x : Space d} (h : ∀ j, -(N : ℝ) + 1 ≤ x j ∧ x j ≤ N) :
    ∑ y ∈ bigBox d N, hatAt y x = 1 := by
  unfold hatAt
  rw [sum_bigBox_prod N fun i k => hatFun (x i - k)]
  refine Finset.prod_eq_one fun i _ => sum_hatFun_eq ?_ ?_
  · push_cast; exact (h i).1
  · push_cast; linarith [(h i).2]

theorem hatAt_le_one (y : Fin d → ℤ) (x : Space d) : hatAt y x ≤ 1 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, y ∈ bigBox d N := by
    refine ⟨∑ j, (y j).natAbs, mem_bigBox.2 fun j => ?_⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun j => (y j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  exact (Finset.single_le_sum (f := fun y => hatAt y x) (fun y _ => hatAt_nonneg y x) hN).trans
    (sum_hatAt_le N x)

/-! ### Derivatives -/

theorem hatAt_hasFDerivAt (y : Fin d → ℤ) (x : Space d) :
    HasFDerivAt (hatAt y) (∑ i, (∏ j ∈ Finset.univ.erase i, hatFun (x j - y j)) •
      ((bumpFun (x i - y i) - bumpFun (x i - y i - 1)) •
        (EuclideanSpace.proj i : Space d →L[ℝ] ℝ))) x := by
  unfold hatAt
  refine HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i (x : Space d) => hatFun (x i - y i))
    fun i _ => ?_
  have h : HasFDerivAt (fun x : Space d => x i - (y i : ℝ)) (EuclideanSpace.proj i : Space d →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const _
  exact (hatFun_hasDerivAt (x i - y i)).comp_hasFDerivAt x h

theorem slopeAt_eq (j : Fin d) (y : Fin d → ℤ) (x : Space d) : slopeAt j y x =
    (∏ i ∈ Finset.univ.erase j, hatFun (x i - y i)) * bumpFun (x j - y j) := by
  unfold slopeAt
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), ite_eq_left rfl]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hi)]

theorem hatAt_partial (j : Fin d) (y : Fin d → ℤ) (x : Space d) :
    fderiv ℝ (hatAt y) x (EuclideanSpace.single j 1) =
      slopeAt j y x - slopeAt j (y + Pi.single j 1) x := by
  rw [(hatAt_hasFDerivAt y x).fderiv, slopeAt_eq, slopeAt_eq]
  have h1 : ∏ i ∈ Finset.univ.erase j, hatFun (x i - ((y + Pi.single j 1 : Fin d → ℤ) i : ℤ)) =
      ∏ i ∈ Finset.univ.erase j, hatFun (x i - y i) :=
    Finset.prod_congr rfl fun i hi => by
      rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]
  rw [h1, ← mul_sub, ContinuousLinearMap.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp only [ContinuousLinearMap.smul_apply, PiLp.proj_apply, smul_eq_mul, Pi.add_apply,
      Pi.single_eq_same, PiLp.single_apply, if_true, mul_one]
    push_cast
    rw [sub_sub]
  · intro i _ hij
    simp [hij]
  · simp

theorem norm_dual_sq (L : Space d →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ j, L (EuclideanSpace.single j 1) ^ 2 := by
  obtain ⟨w, rfl⟩ := (InnerProductSpace.toDual ℝ (Space d)).surjective L
  rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
  simp

/-! ### The interpolation -/

/-- Smooth interpolation of a finitely supported lattice function. -/
def interp (v : (Fin d → ℤ) →₀ ℝ) (x : Space d) : ℝ := ∑ y ∈ v.support, v y * hatAt y x

theorem interp_eq_sum (v : (Fin d → ℤ) →₀ ℝ) {F : Finset (Fin d → ℤ)} (hF : v.support ⊆ F)
    (x : Space d) : interp v x = ∑ y ∈ F, v y * hatAt y x :=
  Finset.sum_subset hF fun y _ hy => by rw [Finsupp.notMem_support_iff.1 hy, zero_mul]

theorem interp_contDiff (v : (Fin d → ℤ) →₀ ℝ) : ContDiff ℝ ∞ (interp v) :=
  ContDiff.sum fun y _ => contDiff_const.mul (hatAt_contDiff y)

theorem exists_bigBox (v : (Fin d → ℤ) →₀ ℝ) : ∃ M : ℕ, v.support ⊆ bigBox d M := by
  refine ⟨∑ y ∈ v.support, ∑ j, (y j).natAbs, fun y hy => mem_bigBox.2 fun j => ?_⟩
  rw [Int.abs_eq_natAbs]
  have h1 := Finset.single_le_sum (f := fun j => (y j).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f := fun y : Fin d → ℤ => ∑ j, (y j).natAbs)
    (fun _ _ => Nat.zero_le _) hy
  exact_mod_cast h1.trans h2

theorem interp_hasCompactSupport (v : (Fin d → ℤ) →₀ ℝ) : HasCompactSupport (interp v) := by
  obtain ⟨M, hM⟩ := exists_bigBox v
  refine compactSupport_of_coord (fun _ => -(M : ℝ) - 1) (fun _ => (M : ℝ) + 2) fun x hx j => ?_
  obtain ⟨y, hy, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have h1 := hatAt_ne_zero (right_ne_zero_of_mul h) j
  have h2 := abs_le.1 (mem_bigBox.1 (hM hy) j)
  have h3 : -(M : ℝ) ≤ y j := by exact_mod_cast h2.1
  have h4 : (y j : ℝ) ≤ M := by exact_mod_cast h2.2
  constructor <;> linarith [h1.1, h1.2]

theorem bigBox_mono {M N : ℕ} (h : M ≤ N) : bigBox d M ⊆ bigBox d N := fun y hy =>
  mem_bigBox.2 fun j => (mem_bigBox.1 hy j).trans (by exact_mod_cast h)

/-- Discrete integration by parts for the partial derivatives of the interpolation. -/
theorem interp_partial (v : (Fin d → ℤ) →₀ ℝ) {M : ℕ} (hM : v.support ⊆ bigBox d M) (j : Fin d)
    (x : Space d) : fderiv ℝ (interp v) x (EuclideanSpace.single j 1) =
      ∑ y ∈ bigBox d (M + 1), (v y - v (y - Pi.single j 1)) * slopeAt j y x := by
  have h0 : ∀ y, y ∉ v.support → v y = 0 := fun y hy => Finsupp.notMem_support_iff.1 hy
  have hM1 : v.support ⊆ bigBox d (M + 1) := hM.trans (bigBox_mono (by omega))
  have h1 : fderiv ℝ (interp v) x (EuclideanSpace.single j 1) =
      ∑ y ∈ v.support, v y * (slopeAt j y x - slopeAt j (y + Pi.single j 1) x) := by
    have : HasFDerivAt (interp v) (∑ y ∈ v.support, v y • fderiv ℝ (hatAt y) x) x := by
      refine HasFDerivAt.fun_sum fun y _ => ?_
      exact ((test_diff (hatAt_contDiff y)) x).hasFDerivAt.const_smul (v y)
    rw [this.fderiv, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ContinuousLinearMap.smul_apply, hatAt_partial, smul_eq_mul]
  have h2 : ∑ y ∈ v.support, v y * slopeAt j (y + Pi.single j 1) x =
      ∑ y ∈ bigBox d (M + 1), v (y - Pi.single j 1) * slopeAt j y x := by
    have e1 := tsum_eq_sum (f := fun y => v y * slopeAt j (y + Pi.single j 1) x) (s := v.support)
      (L := .unconditional _) fun y hy => by rw [h0 y hy, zero_mul]
    have e2 := tsum_eq_sum (f := fun y => v (y - Pi.single j 1) * slopeAt j y x)
      (s := bigBox d (M + 1)) (L := .unconditional _) fun y hy => by
        rw [h0 _ fun h => hy ?_, zero_mul]
        have := mem_bigBox.1 (hM h)
        refine mem_bigBox.2 fun i => ?_
        have h3 := this i
        rw [Pi.sub_apply] at h3
        by_cases hij : i = j
        · subst hij
          rw [Pi.single_eq_same] at h3
          rw [abs_le] at h3 ⊢; push_cast; constructor <;> linarith [h3.1, h3.2]
        · rw [Pi.single_eq_of_ne hij, sub_zero] at h3
          exact h3.trans (by push_cast; linarith)
    rw [← e1, ← e2]
    refine Eq.trans (tsum_congr fun y => ?_) ((Equiv.addRight (Pi.single j 1 : Fin d → ℤ)).tsum_eq
      fun y => v (y - Pi.single j 1) * slopeAt j y x)
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [h1]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [h2, Finset.sum_subset hM1 fun y _ hy => by rw [h0 y hy, zero_mul]]

/-- Translation differences of a finitely supported function. -/
def shiftSq (v : (Fin d → ℤ) →₀ ℝ) (z : Fin d → ℤ) : ℝ := ∑' y, (v (y + z) - v y) ^ 2

theorem summable_shift (v : (Fin d → ℤ) →₀ ℝ) (z : Fin d → ℤ) :
    Summable fun y => (v (y + z) - v y) ^ 2 := by
  classical
  refine summable_of_ne_finset_zero (s := v.support ∪ v.support.image fun y => y - z)
    fun y hy => ?_
  rw [Finset.mem_union, not_or, Finset.mem_image] at hy
  rw [Finsupp.notMem_support_iff.1 hy.1, Finsupp.notMem_support_iff.1 fun h => hy.2 ⟨_, h, by simp⟩]
  simp

theorem shiftSq_nonneg (v : (Fin d → ℤ) →₀ ℝ) (z : Fin d → ℤ) : 0 ≤ shiftSq v z :=
  tsum_nonneg fun _ => sq_nonneg _

theorem latEnergy_eq (v : (Fin d → ℤ) →₀ ℝ) : latEnergy v = ∑ j, shiftSq v (Pi.single j 1) := by
  unfold latEnergy shiftSq
  exact Summable.tsum_finsetSum fun j _ => summable_shift v _

theorem latEnergy_nonneg (v : (Fin d → ℤ) →₀ ℝ) : 0 ≤ latEnergy v := by
  rw [latEnergy_eq]; exact Finset.sum_nonneg fun j _ => shiftSq_nonneg v _

theorem shiftSq_neg (v : (Fin d → ℤ) →₀ ℝ) (z : Fin d → ℤ) : shiftSq v (-z) = shiftSq v z := by
  unfold shiftSq
  rw [← (Equiv.addRight z).tsum_eq fun y => (v (y + -z) - v y) ^ 2]
  refine tsum_congr fun y => ?_
  simp only [Equiv.coe_addRight, add_neg_cancel_right]
  ring

theorem shiftSq_add (v : (Fin d → ℤ) →₀ ℝ) (z w : Fin d → ℤ) :
    shiftSq v (z + w) ≤ 2 * shiftSq v z + 2 * shiftSq v w := by
  have h1 : ∑' y, (v (y + z + w) - v (y + z)) ^ 2 = shiftSq v w :=
    (Equiv.addRight z).tsum_eq fun y => (v (y + w) - v y) ^ 2
  have h2 : Summable fun y => (v (y + z + w) - v (y + z)) ^ 2 :=
    ((Equiv.addRight z).summable_iff (f := fun y => (v (y + w) - v y) ^ 2)).2 (summable_shift v w)
  have h3 : Summable fun y => 2 * (v (y + z) - v y) ^ 2 := (summable_shift v z).mul_left 2
  have h4 : Summable fun y => 2 * (v (y + z + w) - v (y + z)) ^ 2 := h2.mul_left 2
  calc shiftSq v (z + w)
      ≤ ∑' y, (2 * (v (y + z) - v y) ^ 2 + 2 * (v (y + z + w) - v (y + z)) ^ 2) := by
        refine Summable.tsum_le_tsum (fun y => ?_) (summable_shift v _) (h3.add h4)
        rw [← add_assoc]
        nlinarith [sq_nonneg ((v (y + z + w) - v (y + z)) - (v (y + z) - v y))]
    _ = 2 * shiftSq v z + 2 * shiftSq v w := by
        rw [Summable.tsum_add h3 h4, tsum_mul_left, tsum_mul_left, h1]
        rfl

/-- Every translation difference is controlled by the lattice energy. -/
theorem shiftSq_le (z : Fin d → ℤ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, shiftSq v z ≤ C * latEnergy v := by
  let H : AddSubgroup (Fin d → ℤ) :=
    { carrier := {z | ∃ C : ℝ, 0 ≤ C ∧ ∀ v, shiftSq v z ≤ C * latEnergy v}
      zero_mem' := ⟨0, le_rfl, fun v => by simp [shiftSq]⟩
      add_mem' := by
        rintro a b ⟨C, hC, h1⟩ ⟨D, hD, h2⟩
        refine ⟨2 * C + 2 * D, by positivity, fun v => (shiftSq_add v a b).trans ?_⟩
        linarith [h1 v, h2 v]
      neg_mem' := by
        rintro a ⟨C, hC, h1⟩
        exact ⟨C, hC, fun v => by rw [shiftSq_neg]; exact h1 v⟩ }
  have h1 : ∀ j : Fin d, (Pi.single j 1 : Fin d → ℤ) ∈ H := fun j =>
    ⟨1, zero_le_one, fun v => by
      rw [one_mul, latEnergy_eq]
      exact Finset.single_le_sum (f := fun j => shiftSq v (Pi.single j 1))
        (fun j _ => shiftSq_nonneg v _) (Finset.mem_univ j)⟩
  have h2 : z ∈ H := by
    rw [← Finset.univ_sum_single z]
    refine H.sum_mem fun j _ => ?_
    have : (Pi.single j (z j) : Fin d → ℤ) = z j • Pi.single j 1 := by
      rw [← Pi.single_smul]; simp
    rw [this]
    exact H.zsmul_mem (h1 j) _
  exact h2

theorem interp_partial_sq_le (v : (Fin d → ℤ) →₀ ℝ) {M : ℕ} (hM : v.support ⊆ bigBox d M)
    (j : Fin d) (x : Space d) : (fderiv ℝ (interp v) x (EuclideanSpace.single j 1)) ^ 2 ≤
      ∑ y ∈ bigBox d (M + 1), (v y - v (y - Pi.single j 1)) ^ 2 * slopeAt j y x := by
  rw [interp_partial v hM]
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (bigBox d (M + 1))
    (r := fun y => (v y - v (y - Pi.single j 1)) * slopeAt j y x)
    (f := fun y => (v y - v (y - Pi.single j 1)) ^ 2 * slopeAt j y x)
    (g := fun y => slopeAt j y x)
    (fun y _ => mul_nonneg (sq_nonneg _) (slopeAt_nonneg j y x))
    (fun y _ => slopeAt_nonneg j y x) (fun y _ => le_of_eq (by ring))
  refine h.trans ?_
  exact mul_le_of_le_one_right
    (Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (slopeAt_nonneg j y x))
    (sum_slopeAt_le j _ x)

/-- The interpolation does not increase the energy. -/
theorem interp_energy_le (v : (Fin d → ℤ) →₀ ℝ) : dirichletEnergy (interp v) ≤ latEnergy v := by
  obtain ⟨M, hM⟩ := exists_bigBox v
  have hint : ∀ j : Fin d, ∀ y ∈ bigBox d (M + 1), Integrable fun x =>
      (v y - v (y - Pi.single j 1)) ^ 2 * slopeAt j y x := fun j y _ =>
    (slopeAt_integrable j y).const_mul _
  calc dirichletEnergy (interp v)
      ≤ ∫ x, ∑ j, ∑ y ∈ bigBox d (M + 1), (v y - v (y - Pi.single j 1)) ^ 2 * slopeAt j y x := by
        refine integral_mono (integrable_energy (interp_contDiff v) (interp_hasCompactSupport v))
          (integrable_finsetSum _ fun j _ => integrable_finsetSum _ (hint j)) fun x => ?_
        dsimp only
        rw [norm_dual_sq]
        exact Finset.sum_le_sum fun j _ => interp_partial_sq_le v hM j x
    _ = ∑ j, ∑ y ∈ bigBox d (M + 1), (v y - v (y - Pi.single j 1)) ^ 2 := by
        rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ (hint j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum _ (hint j)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [integral_const_mul, integral_slopeAt, mul_one]
    _ ≤ ∑ j, shiftSq v (Pi.single j 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← shiftSq_neg]
        have h1 : ∀ y, (v y - v (y - Pi.single j 1)) ^ 2 = (v (y + -Pi.single j 1) - v y) ^ 2 :=
          fun y => by rw [← sub_eq_add_neg]; ring
        simp only [h1]
        exact (summable_shift v _).sum_le_tsum _ fun y _ => sq_nonneg _
    _ = latEnergy v := (latEnergy_eq v).symm

/-! ### Mass of the interpolation -/

/-- Pointwise variance bound for the local averages. -/
theorem interp_variance (v : (Fin d → ℤ) →₀ ℝ) {M : ℕ} (hM : v.support ⊆ bigBox d M) (x : Space d) :
    ∑ y ∈ bigBox d (M + 3), v y ^ 2 * hatAt y x ≤ interp v x ^ 2 +
      1 / 2 * ∑ y ∈ bigBox d (M + 3), ∑ y' ∈ bigBox d (M + 3),
        hatAt y x * hatAt y' x * (v y' - v y) ^ 2 := by
  have hM3 : v.support ⊆ bigBox d (M + 3) := hM.trans (bigBox_mono (by omega))
  set F := bigBox d (M + 3)
  have hrhs : 0 ≤ ∑ y ∈ F, ∑ y' ∈ F, hatAt y x * hatAt y' x * (v y' - v y) ^ 2 :=
    Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun y' _ =>
      mul_nonneg (mul_nonneg (hatAt_nonneg _ _) (hatAt_nonneg _ _)) (sq_nonneg _)
  by_cases hx : ∀ j, -((M + 3 : ℕ) : ℝ) + 1 ≤ x j ∧ x j ≤ ((M + 3 : ℕ) : ℝ)
  · have h1 : ∑ y ∈ F, hatAt y x = 1 := sum_hatAt_eq hx
    have h2 : ∑ y ∈ F, ∑ y' ∈ F, hatAt y x * hatAt y' x * (v y' - v y) ^ 2 =
        2 * ((∑ y ∈ F, hatAt y x) * ∑ y ∈ F, v y ^ 2 * hatAt y x) -
          2 * ((∑ y ∈ F, v y * hatAt y x) * ∑ y ∈ F, v y * hatAt y x) := by
      have e1 : (∑ y ∈ F, hatAt y x) * ∑ y ∈ F, v y ^ 2 * hatAt y x =
          ∑ y ∈ F, ∑ y' ∈ F, hatAt y x * (v y' ^ 2 * hatAt y' x) := Finset.sum_mul_sum _ _ _ _
      have e2 : (∑ y ∈ F, hatAt y x) * ∑ y ∈ F, v y ^ 2 * hatAt y x =
          ∑ y ∈ F, ∑ y' ∈ F, v y ^ 2 * hatAt y x * hatAt y' x := by
        rw [mul_comm]; exact Finset.sum_mul_sum _ _ _ _
      have e3 := Finset.sum_mul_sum F F (fun y => v y * hatAt y x) fun y => v y * hatAt y x
      rw [two_mul, two_mul]
      nth_rewrite 1 [e1]
      rw [e2, e3]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      ring
    rw [h2, h1, interp_eq_sum v hM3]
    refine le_of_eq ?_
    ring
  · have h1 : ∀ y ∈ F, v y ^ 2 * hatAt y x = 0 := fun y _ => by
      by_contra h
      have hy : y ∈ v.support := by
        rw [Finsupp.mem_support_iff]; intro h0; exact h (by rw [h0]; ring)
      have h2 := hatAt_ne_zero (right_ne_zero_of_mul h)
      refine hx fun j => ?_
      have h3 := abs_le.1 (mem_bigBox.1 (hM hy) j)
      have h4 : -(M : ℝ) ≤ y j := by exact_mod_cast h3.1
      have h5 : (y j : ℝ) ≤ M := by exact_mod_cast h3.2
      push_cast
      constructor <;> linarith [(h2 j).1, (h2 j).2]
    rw [Finset.sum_eq_zero h1]
    have := sq_nonneg (interp v x)
    linarith

/-- Lattice vectors of sup norm at most two. -/
def nearBox (d : ℕ) : Finset (Fin d → ℤ) := bigBox d 2

theorem near_of_hatAt {y y' : Fin d → ℤ} {x : Space d} (h : hatAt y x ≠ 0) (h' : hatAt y' x ≠ 0) :
    y' - y ∈ nearBox d := by
  refine mem_bigBox.2 fun j => ?_
  have h1 := hatAt_ne_zero h j
  have h2 := hatAt_ne_zero h' j
  have h3 : (y' j : ℝ) - y j < 3 := by linarith [h1.1, h1.2, h2.1, h2.2]
  have h4 : -3 < (y' j : ℝ) - y j := by linarith [h1.1, h1.2, h2.1, h2.2]
  have h5 : y' j - y j < 3 := by exact_mod_cast h3
  have h6 : -3 < y' j - y j := by exact_mod_cast h4
  rw [Pi.sub_apply, abs_le]
  push_cast
  constructor <;> omega

theorem interp_variance_le (v : (Fin d → ℤ) →₀ ℝ) (F : Finset (Fin d → ℤ)) (x : Space d) :
    ∑ y ∈ F, ∑ y' ∈ F, hatAt y x * hatAt y' x * (v y' - v y) ^ 2 ≤
      ∑ y ∈ F, ∑ z ∈ nearBox d, (v (y + z) - v y) ^ 2 * hatAt y x := by
  classical
  refine Finset.sum_le_sum fun y _ => ?_
  have h1 : ∑ z ∈ nearBox d, (v (y + z) - v y) ^ 2 * hatAt y x =
      ∑ y' ∈ (nearBox d).image fun z => y + z, (v y' - v y) ^ 2 * hatAt y x := by
    rw [Finset.sum_image fun a _ b _ h => add_left_cancel h]
  rw [h1]
  have h2 : ∑ y' ∈ F, hatAt y x * hatAt y' x * (v y' - v y) ^ 2 =
      ∑ y' ∈ F with hatAt y x * hatAt y' x * (v y' - v y) ^ 2 ≠ 0,
        hatAt y x * hatAt y' x * (v y' - v y) ^ 2 := (Finset.sum_filter_ne_zero _).symm
  rw [h2]
  refine (Finset.sum_le_sum fun y' _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun y' hy' => ?_)
      fun y' _ _ => mul_nonneg (sq_nonneg _) (hatAt_nonneg _ _))
  · have := hatAt_le_one y' x
    have h3 := mul_nonneg (hatAt_nonneg y x) (sq_nonneg (v y' - v y))
    nlinarith
  · have h3 := (Finset.mem_filter.1 hy').2
    have h4 := left_ne_zero_of_mul h3
    exact Finset.mem_image.2 ⟨y' - y,
      near_of_hatAt (left_ne_zero_of_mul h4) (right_ne_zero_of_mul h4), by abel⟩

theorem interp_mass_ge (d : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ v : (Fin d → ℤ) →₀ ℝ,
    ∑ y ∈ v.support, v y ^ 2 ≤ l2Mass (interp v) + K * latEnergy v := by
  choose C hC0 hC using fun z : Fin d → ℤ => shiftSq_le z
  refine ⟨1 / 2 * ∑ z ∈ nearBox d, C z, mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ => hC0 z),
    fun v => ?_⟩
  obtain ⟨M, hM⟩ := exists_bigBox v
  have hM3 : v.support ⊆ bigBox d (M + 3) := hM.trans (bigBox_mono (by omega))
  set F := bigBox d (M + 3) with hF
  have hi1 : ∀ y ∈ F, Integrable fun x => v y ^ 2 * hatAt y x := fun y _ =>
    (hatAt_integrable y).const_mul _
  have hi2 : ∀ y ∈ F, ∀ z ∈ nearBox d, Integrable fun x => (v (y + z) - v y) ^ 2 * hatAt y x :=
    fun y _ z _ => (hatAt_integrable y).const_mul _
  have hi3 : Integrable fun x => ∑ y ∈ F, ∑ z ∈ nearBox d, (v (y + z) - v y) ^ 2 * hatAt y x :=
    integrable_finsetSum _ fun y hy => integrable_finsetSum _ (hi2 y hy)
  have hi4 := integrable_sq (interp_contDiff v) (interp_hasCompactSupport v)
  have h1 : ∫ x, ∑ y ∈ F, v y ^ 2 * hatAt y x = ∑ y ∈ v.support, v y ^ 2 := by
    rw [integral_finsetSum _ hi1]
    simp only [integral_const_mul, integral_hatAt, mul_one]
    exact (Finset.sum_subset hM3 fun y _ hy => by
      rw [Finsupp.notMem_support_iff.1 hy]; ring).symm
  have h2 : ∫ x, ∑ y ∈ F, v y ^ 2 * hatAt y x ≤ ∫ x, (interp v x ^ 2 +
      1 / 2 * ∑ y ∈ F, ∑ z ∈ nearBox d, (v (y + z) - v y) ^ 2 * hatAt y x) := by
    refine integral_mono (integrable_finsetSum _ hi1) (hi4.add (hi3.const_mul _)) fun x => ?_
    dsimp only
    linarith [interp_variance v hM x, interp_variance_le v F x]
  rw [h1, integral_add hi4 (hi3.const_mul _), integral_const_mul,
    integral_finsetSum _ fun y hy => integrable_finsetSum _ (hi2 y hy)] at h2
  have h3 : ∑ y ∈ F, ∫ x, ∑ z ∈ nearBox d, (v (y + z) - v y) ^ 2 * hatAt y x ≤
      (∑ z ∈ nearBox d, C z) * latEnergy v := by
    have : ∀ y ∈ F, ∫ x, ∑ z ∈ nearBox d, (v (y + z) - v y) ^ 2 * hatAt y x =
        ∑ z ∈ nearBox d, (v (y + z) - v y) ^ 2 := fun y hy => by
      rw [integral_finsetSum _ (hi2 y hy)]
      simp only [integral_const_mul, integral_hatAt, mul_one]
    rw [Finset.sum_congr rfl this, Finset.sum_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ =>
      ((summable_shift v z).sum_le_tsum _ fun y _ => sq_nonneg _).trans (hC z v)
  unfold l2Mass
  linarith

/-! ### Mass outside a set and volumes -/

theorem interp_sq_le (v : (Fin d → ℤ) →₀ ℝ) (x : Space d) :
    interp v x ^ 2 ≤ ∑ y ∈ v.support, v y ^ 2 * hatAt y x := by
  obtain ⟨M, hM⟩ := exists_bigBox v
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul v.support
    (r := fun y => v y * hatAt y x) (f := fun y => v y ^ 2 * hatAt y x) (g := fun y => hatAt y x)
    (fun y _ => mul_nonneg (sq_nonneg _) (hatAt_nonneg y x))
    (fun y _ => hatAt_nonneg y x) (fun y _ => le_of_eq (by ring))
  refine h.trans (mul_le_of_le_one_right
    (Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (hatAt_nonneg y x)) ?_)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hM fun y _ _ => hatAt_nonneg y x).trans
    (sum_hatAt_le M x)

/-- Union of the unit cells with index in `B`. -/
def cellUnion (B : Finset (Fin d → ℤ)) : Set (Space d) := {x | (fun j => ⌊x j⌋) ∈ B}

theorem cellUnion_eq (B : Finset (Fin d → ℤ)) : cellUnion B =
    ⋃ y ∈ B, (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Set.pi Set.univ fun j => Set.Ico (y j : ℝ) (y j + 1) := by
  ext x
  simp only [cellUnion, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
    true_imp_iff, Set.mem_Ico, exists_prop]
  constructor
  · intro h
    exact ⟨_, h, fun j => ⟨Int.floor_le (x j), Int.lt_floor_add_one (x j)⟩⟩
  · rintro ⟨y, hy, h⟩
    have : (fun j => ⌊x j⌋) = y := funext fun j => Int.floor_eq_iff.2 (h j)
    rw [this]; exact hy

theorem cellUnion_measurable (B : Finset (Fin d → ℤ)) : MeasurableSet (cellUnion B) := by
  rw [cellUnion_eq]
  exact Finset.measurableSet_biUnion _ fun y _ =>
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
      (MeasurableSet.univ_pi fun j => measurableSet_Ico)

theorem cellUnion_volume (B : Finset (Fin d → ℤ)) : volume (cellUnion B) ≤ B.card := by
  rw [cellUnion_eq]
  refine (measure_biUnion_finset_le _ _).trans ?_
  have : ∀ y ∈ B, volume ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Set.pi Set.univ fun j => Set.Ico (y j : ℝ) (y j + 1)) = 1 := fun y _ => by
    rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun j => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
    simp
  rw [Finset.sum_congr rfl this]
  simp

theorem interp_outside (v : (Fin d → ℤ) →₀ ℝ) {B B' : Finset (Fin d → ℤ)}
    (hB : ∀ y ∈ B, ∀ z, (∀ j, |z j - y j| ≤ 2) → z ∈ B') :
    ∫ x in (cellUnion B')ᶜ, interp v x ^ 2 ≤ ∑ y ∈ v.support \ B, v y ^ 2 := by
  have hi : ∀ y ∈ v.support \ B, Integrable fun x => v y ^ 2 * hatAt y x := fun y _ =>
    (hatAt_integrable y).const_mul _
  have hnn : ∀ x, 0 ≤ ∑ y ∈ v.support \ B, v y ^ 2 * hatAt y x := fun x =>
    Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (hatAt_nonneg y x)
  calc ∫ x in (cellUnion B')ᶜ, interp v x ^ 2
      ≤ ∫ x in (cellUnion B')ᶜ, ∑ y ∈ v.support \ B, v y ^ 2 * hatAt y x := by
        refine setIntegral_mono_on
          (integrable_sq (interp_contDiff v) (interp_hasCompactSupport v)).integrableOn
          (integrable_finsetSum _ hi).integrableOn (cellUnion_measurable B').compl fun x hx => ?_
        refine (interp_sq_le v x).trans (le_of_eq (Finset.sum_subset Finset.sdiff_subset ?_).symm)
        intro y hy hyB
        have hyB : y ∈ B := by
          by_contra h; exact hyB (Finset.mem_sdiff.2 ⟨hy, h⟩)
        by_contra h
        have h1 := hatAt_ne_zero (right_ne_zero_of_mul h)
        refine hx (hB y hyB _ fun j => ?_)
        have h2 : ⌊x j⌋ < y j + 2 := by
          rw [Int.floor_lt]; push_cast; linarith [(h1 j).2]
        have h3 : y j - 1 ≤ ⌊x j⌋ := by
          rw [Int.le_floor]; push_cast; linarith [(h1 j).1]
        rw [abs_le]; constructor <;> linarith
    _ ≤ ∫ x, ∑ y ∈ v.support \ B, v y ^ 2 * hatAt y x :=
        setIntegral_le_integral (integrable_finsetSum _ hi) (Filter.Eventually.of_forall hnn)
    _ = ∑ y ∈ v.support \ B, v y ^ 2 := by
        rw [integral_finsetSum _ hi]
        simp only [integral_const_mul, integral_hatAt, mul_one]

end HubbardCoexistence.Phys.FreeDomain
