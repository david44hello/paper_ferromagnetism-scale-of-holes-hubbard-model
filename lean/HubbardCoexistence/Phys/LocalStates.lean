-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Defs.SpinStates
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Limits of local spin families and the saturation criterion (Sections 1.2 and 8) -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open Filter
open scoped BigOperators ComplexOrder MatrixOrder

/-! ### Subsequences -/

/-- Entries of a local family, one index for every matrix element on every window. -/
abbrev LocalStates.LocalEntry (d : ℕ) : Type := Σ W : Window d, (W → Fin 2) × (W → Fin 2)

open LocalStates

/-- Uniformly bounded families have a subsequence that converges on every window. -/
theorem exists_local_subsequence {d : ℕ} (seq : ℕ → LocalFamily d) (B : ℝ)
    (hb : ∀ W, ∀ᶠ n in atTop, ∀ σ τ, ‖seq n W σ τ‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (ω : LocalFamily d), StrictMono φ ∧ LocalTendsto (fun n => seq (φ n)) ω := by
  classical
  let f : ℕ → LocalEntry d → ℂ := fun n i =>
    if ‖seq n i.1 i.2.1 i.2.2‖ ≤ B then seq n i.1 i.2.1 i.2.2 else 0
  have hK : IsCompact (Set.pi Set.univ fun _ : LocalEntry d => Metric.closedBall (0 : ℂ) |B|) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hf : ∀ n, f n ∈ Set.pi Set.univ fun _ : LocalEntry d => Metric.closedBall (0 : ℂ) |B| := by
    intro n i _
    rw [mem_closedBall_zero_iff]
    by_cases h : ‖seq n i.1 i.2.1 i.2.2‖ ≤ B
    · simp only [f, ite_eq_left h]
      exact h.trans (le_abs_self B)
    · simp [f, ite_eq_right h]
  obtain ⟨lim, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hf
  refine ⟨φ, fun W σ τ => lim ⟨W, σ, τ⟩, hφ, fun W σ τ => ?_⟩
  have h1 : Tendsto (fun n => f (φ n) ⟨W, σ, τ⟩) atTop (nhds (lim ⟨W, σ, τ⟩)) :=
    (tendsto_pi_nhds.mp hlim) ⟨W, σ, τ⟩
  refine h1.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually (hb W)] with n hn
  simp only [f, ite_eq_left (hn σ τ)]

/-! ### Positive matrices and permutations of the index set -/

namespace LocalStates

/-- For a positive matrix `M` and a permutation `e` of its indices, `tr M - Re ∑ M (e i) i` is half a sum
of squares; if it vanishes, `M` is invariant under `e`. -/
lemma posSemidef_perm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    (e : Equiv.Perm ι) :
    (∑ i, M (e i) i).re ≤ M.trace.re ∧
      ((∑ i, M (e i) i).re = M.trace.re → ∀ i j, M (e i) j = M i j) := by
  classical
  obtain ⟨B, hB'⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB'
  subst hB'
  have hent : ∀ i j, (B.conjTranspose * B) i j = ∑ k, starRingEnd ℂ (B k i) * B k j := by
    intro i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hpt : ∀ i k, ‖B k (e i) - B k i‖ ^ 2 =
      (starRingEnd ℂ (B k (e i)) * B k (e i)).re + (starRingEnd ℂ (B k i) * B k i).re -
        2 * (starRingEnd ℂ (B k (e i)) * B k i).re := by
    intro i k
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im]
    ring
  have hsum : ∑ i, ∑ k, ‖B k (e i) - B k i‖ ^ 2 =
      2 * (B.conjTranspose * B).trace.re - 2 * (∑ i, (B.conjTranspose * B) (e i) i).re := by
    have h1 : ∑ i, ∑ k, (starRingEnd ℂ (B k (e i)) * B k (e i)).re =
        (B.conjTranspose * B).trace.re := by
      rw [Equiv.sum_comp e fun i => ∑ k, (starRingEnd ℂ (B k i) * B k i).re]
      simp only [Matrix.trace, Matrix.diag, hent, Complex.re_sum]
    have h2 : ∑ i, ∑ k, (starRingEnd ℂ (B k i) * B k i).re = (B.conjTranspose * B).trace.re := by
      simp only [Matrix.trace, Matrix.diag, hent, Complex.re_sum]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, hent, Complex.re_sum,
      Finset.mul_sum]
    ring
  have hnn : 0 ≤ ∑ i, ∑ k, ‖B k (e i) - B k i‖ ^ 2 := by positivity
  refine ⟨by linarith, fun h i j => ?_⟩
  have h0 : ∑ i, ∑ k, ‖B k (e i) - B k i‖ ^ 2 = 0 := by rw [hsum, h]; ring
  have hB : ∀ k, B k (e i) = B k i := by
    intro k
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).mp h0 i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by positivity).mp h1 k (Finset.mem_univ k)
    exact sub_eq_zero.mp (by simpa using h2)
  rw [hent, hent]
  exact Finset.sum_congr rfl fun k _ => by rw [hB]

/-! ### Site permutations of windows -/

/-- The permutation `σ ↦ σ ∘ e` of the spin configurations. -/
def confPerm {α : Type*} (e : Equiv.Perm α) : Equiv.Perm (α → Fin 2) := e.symm.arrowCongr (Equiv.refl _)

lemma confPerm_apply {α : Type*} (e : Equiv.Perm α) (σ : α → Fin 2) : confPerm e σ = σ ∘ e := by
  ext x; simp [confPerm, Equiv.arrowCongr]

variable {d : ℕ}

/-- `ω` is invariant under the permutation `e` of the sites of `W`. -/
def SiteInv (ω : LocalFamily d) {W : Window d} (e : Equiv.Perm W) : Prop :=
  ∀ σ τ : W → Fin 2, ω W (σ ∘ e) τ = ω W σ τ

/-- `e'` extends `e` by the identity. -/
def Extends {W W' : Window d} (hW : W ⊆ W') (e : Equiv.Perm W) (e' : Equiv.Perm W') : Prop :=
  (∀ x : W, e' ⟨x.1, hW x.2⟩ = ⟨(e x).1, hW (e x).2⟩) ∧ ∀ x : W', x.1 ∉ W → e' x = x

/-- Matrix elements of the small window with permuted sites, from those of the large window. -/
lemma perm_consistent {ω : LocalFamily d} (hω : IsSpinState ω) {W W' : Window d} (hW : W ⊆ W')
    {e : Equiv.Perm W} {e' : Equiv.Perm W'} (he : Extends hW e e') (σ τ : W → Fin 2) :
    ω W (σ ∘ e) τ = ∑ σ' : W' → Fin 2, ∑ τ' : W' → Fin 2,
        if (∀ x : W, σ' ⟨x.1, hW x.2⟩ = σ x) ∧ (∀ x : W, τ' ⟨x.1, hW x.2⟩ = τ x) ∧
            (∀ x : W', x.1 ∉ W → σ' x = τ' x) then ω W' (σ' ∘ e') τ' else 0 := by
  rw [hω.2 W W' hW, ← Equiv.sum_comp (confPerm e')]
  refine Finset.sum_congr rfl fun σ' _ => Finset.sum_congr rfl fun τ' _ => ?_
  rw [confPerm_apply]
  refine if_congr (and_congr ?_ (and_congr Iff.rfl ?_)) rfl rfl
  · simp only [Function.comp_apply, he.1]
    exact ⟨fun h x => by simpa using h (e.symm x), fun h x => h (e x)⟩
  · refine forall_congr' fun x => imp_congr_right fun hx => ?_
    rw [Function.comp_apply, he.2 x hx]

/-- Invariance passes to smaller windows. -/
lemma SiteInv.restrict {ω : LocalFamily d} (hω : IsSpinState ω) {W W' : Window d} (hW : W ⊆ W')
    {e : Equiv.Perm W} {e' : Equiv.Perm W'} (he : Extends hW e e') (h : SiteInv ω e') :
    SiteInv ω e := by
  intro σ τ
  rw [perm_consistent hω hW he, hω.2 W W' hW]
  simp_rw [h _ _]

/-- The expectation of a site permutation does not depend on the window. -/
lemma sum_perm_eq {ω : LocalFamily d} (hω : IsSpinState ω) {W W' : Window d} (hW : W ⊆ W')
    {e : Equiv.Perm W} {e' : Equiv.Perm W'} (he : Extends hW e e') :
    ∑ σ, ω W (σ ∘ e) σ = ∑ σ', ω W' (σ' ∘ e') σ' := by
  simp_rw [perm_consistent hω hW he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  rw [Finset.sum_eq_single fun x : W => σ' ⟨x.1, hW x.2⟩]
  · rw [Finset.sum_eq_single σ']
    · simp
    · intro τ' _ hne
      refine ite_eq_right fun h => hne ?_
      funext x
      by_cases hx : x.1 ∈ W
      · exact h.2.1 ⟨x.1, hx⟩
      · exact (h.2.2 x hx).symm
    · simp
  · intro σ _ hne
    refine Finset.sum_eq_zero fun τ' _ => ite_eq_right fun h => hne ?_
    funext x
    exact (h.1 x).symm
  · simp

/-- A site permutation with expectation one leaves the state invariant. -/
lemma siteInv_of_sum {ω : LocalFamily d} (hω : IsSpinState ω) {W : Window d} (e : Equiv.Perm W)
    (h : (∑ σ, ω W (σ ∘ e) σ).re = 1) : SiteInv ω e := by
  have h1 := (posSemidef_perm (hω.1 W).1 (confPerm e)).2
  simp only [confPerm_apply, (hω.1 W).2, Complex.one_re] at h1
  exact h1 h

/-! ### Exchange of two sites -/

/-- Exchanging `x` and `y` leaves the state invariant on every window that contains both. -/
def SwapInv (ω : LocalFamily d) (x y : Fin d → ℤ) : Prop :=
  ∀ (W : Window d) (hx : x ∈ W) (hy : y ∈ W), SiteInv ω (Equiv.swap (⟨x, hx⟩ : W) ⟨y, hy⟩)

lemma extends_swap {W W' : Window d} (hW : W ⊆ W') (x y : W) :
    Extends hW (Equiv.swap x y) (Equiv.swap ⟨x.1, hW x.2⟩ ⟨y.1, hW y.2⟩) := by
  constructor
  · intro z
    simp only [Equiv.swap_apply_def, Subtype.ext_iff]
    split_ifs <;> rfl
  · intro z hz
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> rintro rfl
    · exact hz x.2
    · exact hz y.2

lemma SwapInv.symm {ω : LocalFamily d} {x y : Fin d → ℤ} (h : SwapInv ω x y) : SwapInv ω y x := by
  intro W hy hx
  rw [Equiv.swap_comm]
  exact h W hx hy

lemma SiteInv.mul {ω : LocalFamily d} {W : Window d} {e f : Equiv.Perm W} (he : SiteInv ω e)
    (hf : SiteInv ω f) : SiteInv ω (e * f) := by
  intro σ τ
  rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hf, he]

lemma siteInv_one (ω : LocalFamily d) (W : Window d) : SiteInv ω (1 : Equiv.Perm W) := fun _ _ => rfl

lemma SwapInv.trans {ω : LocalFamily d} (hω : IsSpinState ω) {x y z : Fin d → ℤ}
    (h1 : SwapInv ω x y) (h2 : SwapInv ω y z) : SwapInv ω x z := by
  classical
  intro W hx hz
  by_cases hxy : x = y
  · subst hxy; exact h2 W hx hz
  by_cases hxz : x = z
  · subst hxz
    rw [Equiv.swap_self]
    exact siteInv_one ω W
  have hW : W ⊆ insert y W := Finset.subset_insert _ _
  refine SiteInv.restrict hω hW (extends_swap hW ⟨x, hx⟩ ⟨z, hz⟩) ?_
  have hy' : y ∈ insert y W := Finset.mem_insert_self _ _
  have key : Equiv.swap (⟨x, hW hx⟩ : (insert y W : Window d)) ⟨z, hW hz⟩ =
      Equiv.swap ⟨y, hy'⟩ ⟨z, hW hz⟩ * Equiv.swap ⟨x, hW hx⟩ ⟨y, hy'⟩ *
        Equiv.swap ⟨y, hy'⟩ ⟨z, hW hz⟩ := by
    have hne1 : (⟨x, hW hx⟩ : (insert y W : Window d)) ≠ ⟨y, hy'⟩ := fun h => hxy (congrArg Subtype.val h)
    have hne2 : (⟨x, hW hx⟩ : (insert y W : Window d)) ≠ ⟨z, hW hz⟩ := fun h =>
      hxz (congrArg Subtype.val h)
    rw [Equiv.swap_mul_swap_mul_swap hne1 hne2, Equiv.swap_comm]
  dsimp only
  rw [key]
  exact ((h2 _ hy' (hW hz)).mul (h1 _ (hW hx) hy')).mul (h2 _ hy' (hW hz))

/-- All site permutations act trivially once all exchanges do. -/
lemma saturated_of_swapInv {ω : LocalFamily d} (h : ∀ x y, SwapInv ω x y) : IsSaturated ω := by
  classical
  intro W π
  change SiteInv ω π
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact siteInv_one ω W
  | swap_mul f x y _ hf => exact (h x.1 y.1 W x.2 y.2).mul hf

/-! ### The unit bonds -/

/-- Exchange of the two sites of the unit bond, as the reflection used in `bondSinglet`. -/
def bondFlip (j : Fin d) : Equiv.Perm (unitBond j) :=
  Equiv.swap ⟨0, by simp [unitBond]⟩ ⟨Pi.single j 1, by simp [unitBond]⟩

lemma bondFlip_val (j : Fin d) (x : unitBond j) : (bondFlip j x).1 = Pi.single j 1 - x.1 := by
  obtain ⟨x, hx⟩ := x
  have hne : (Pi.single j 1 : Fin d → ℤ) ≠ 0 := by simp
  simp only [unitBond, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · simp [bondFlip]
  · simp [bondFlip]

lemma bondSinglet_eq (ω : LocalFamily d) (j : Fin d) :
    bondSinglet ω j = (1 - (∑ σ, ω (unitBond j) (σ ∘ bondFlip j) σ).re) / 2 := by
  unfold bondSinglet
  have h : ∀ σ : unitBond j → Fin 2, σ ∘ bondFlip j =
      fun x => σ ⟨Pi.single j 1 - x.1, bondFlip_val j x ▸ (bondFlip j x).2⟩ := fun σ => by
    funext x
    exact congrArg σ (Subtype.ext (bondFlip_val j x))
  simp_rw [h]

lemma bondSinglet_nonneg {ω : LocalFamily d} (hω : IsSpinState ω) (j : Fin d) :
    0 ≤ bondSinglet ω j := by
  have h1 := (posSemidef_perm (hω.1 (unitBond j)).1 (confPerm (bondFlip j))).1
  simp only [confPerm_apply, (hω.1 (unitBond j)).2, Complex.one_re] at h1
  rw [bondSinglet_eq]
  linarith

/-- Sites of a translated window. -/
def shiftEquiv (v : Fin d → ℤ) (W : Window d) : W ≃ shiftWindow v W where
  toFun x := ⟨x.1 + v, Finset.mem_image_of_mem _ x.2⟩
  invFun x := ⟨x.1 - v, by
    obtain ⟨y, hy, h⟩ := Finset.mem_image.mp x.2
    rw [← h]; simpa using hy⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)

/-- The expectation of a site permutation is translation invariant. -/
lemma sum_perm_shift {ω : LocalFamily d} (ht : IsTranslationInvariant ω) (v : Fin d → ℤ) (W : Window d)
    (e : Equiv.Perm W) :
    ∑ σ, ω (shiftWindow v W) (σ ∘ (shiftEquiv v W).permCongr e) σ = ∑ σ, ω W (σ ∘ e) σ := by
  rw [← Equiv.sum_comp ((shiftEquiv v W).arrowCongr (Equiv.refl (Fin 2)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [ht v W]
  congr 1
  · funext x
    change σ ((shiftEquiv v W).symm ((shiftEquiv v W)
      (e ((shiftEquiv v W).symm (shiftEquiv v W x))))) = σ (e x)
    simp
  · funext x
    change σ ((shiftEquiv v W).symm (shiftEquiv v W x)) = σ x
    simp

/-- Without singlets on the unit bond `j`, neighbours in direction `j` can be exchanged. -/
lemma swapInv_neighbour {ω : LocalFamily d} (hω : IsSpinState ω) (ht : IsTranslationInvariant ω)
    {j : Fin d} (h0 : bondSinglet ω j = 0) (v : Fin d → ℤ) : SwapInv ω v (v + Pi.single j 1) := by
  classical
  intro W hx hy
  have hW : shiftWindow v (unitBond j) ⊆ W := by
    intro z hz
    simp only [shiftWindow, unitBond, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hz
    obtain ⟨u, rfl | rfl, rfl⟩ := hz
    · simpa using hx
    · simpa [add_comm] using hy
  have hperm : (shiftEquiv v (unitBond j)).permCongr (bondFlip j) =
      Equiv.swap (shiftEquiv v _ ⟨0, by simp [unitBond]⟩)
        (shiftEquiv v _ ⟨Pi.single j 1, by simp [unitBond]⟩) := by
    rw [bondFlip, Equiv.permCongr_def, Equiv.symm_trans_swap_trans]
  have he := extends_swap hW (shiftEquiv v _ ⟨0, by simp [unitBond]⟩)
    (shiftEquiv v _ ⟨Pi.single j 1, by simp [unitBond]⟩)
  rw [← hperm] at he
  have hsum := sum_perm_eq hω hW he
  rw [sum_perm_shift ht] at hsum
  have h1 : (∑ σ, ω (unitBond j) (σ ∘ bondFlip j) σ).re = 1 := by
    rw [bondSinglet_eq] at h0; linarith
  rw [hsum] at h1
  have h2 := siteInv_of_sum hω _ h1
  convert h2 using 3
  · simp [shiftEquiv]
  · simp [shiftEquiv, add_comm]

end LocalStates

set_option linter.unusedVariables false in
/-- A translation-invariant spin state without nearest-neighbour singlets is saturated. -/
theorem saturated_of_no_singlets {d : ℕ} (hd : 1 ≤ d) (ω : LocalFamily d) (hω : IsSpinState ω)
    (ht : IsTranslationInvariant ω) (h0 : ∑ j, bondSinglet ω j = 0) : IsSaturated ω := by
  classical
  have hj : ∀ j, bondSinglet ω j = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => bondSinglet_nonneg hω j).mp h0 j (Finset.mem_univ j)
  let G : AddSubgroup (Fin d → ℤ) :=
    { carrier := {v | ∀ x, SwapInv ω x (x + v)}
      zero_mem' := fun x W hx hy => by
        have : (⟨x + 0, hy⟩ : W) = ⟨x, hx⟩ := Subtype.ext (add_zero x)
        rw [this, Equiv.swap_self]
        exact siteInv_one ω W
      add_mem' := fun {u v} hu hv x => by
        have := (hu x).trans hω (hv (x + u))
        rwa [add_assoc] at this
      neg_mem' := fun {u} hu x => by
        have := (hu (x + -u)).symm
        rwa [neg_add_cancel_right] at this }
  have hG : ∀ v, v ∈ G := by
    intro v
    have hv : v = ∑ j, v j • (Pi.single j 1 : Fin d → ℤ) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact G.sum_mem fun j _ => G.zsmul_mem (fun x => swapInv_neighbour hω ht (hj j) x) _
  refine saturated_of_swapInv fun x y => ?_
  have := hG (y - x) x
  rwa [add_sub_cancel] at this

/-! ### From the joint limit to the iterated limit -/

lemma LocalStates.polaronR_pos (d : Dim) {U : ℝ} (hU : 0 < U) : 0 < polaronR d U :=
  Real.rpow_pos_of_pos (div_pos (by norm_num) hU) _

/-- The iterated form of Theorem 1.1 follows from the joint form with the same constants. -/
theorem iterated_of_joint (d : Dim) (c₀ cl Ch : ℝ)
    (hjoint : ∀ (m : Model) (c : ℝ) (S : GroundSequence d m) (ω : LocalFamily d.toNat),
      0 < c → c < c₀ →
      Tendsto (fun n => polaronR d (S.U n)) atTop atTop →
      Tendsto (fun n => (S.L n : ℝ) / polaronR d (S.U n)) atTop atTop →
      Tendsto (fun n => holeDensity d (S.L n) (S.h n) * polaronR d (S.U n) ^ d.toReal) atTop
        (nhds c) →
      LocalTendsto S.family ω →
      ∃ p : ℝ, cl * c ≤ p ∧ p ≤ Ch * c ∧ Ch * c < 1 ∧ IsCoexistenceMixture d p ω) :
    ∀ (m : Model) (c : ℝ) (δ U : ℕ → ℝ) (ω : ℕ → LocalFamily d.toNat) (ω' : LocalFamily d.toNat),
      0 < c → c < c₀ → (∀ k, 0 < U k ∧ 0 < δ k ∧ IsThermoLimit d m (δ k) (U k) (ω k)) →
      Tendsto (fun k => polaronR d (U k)) atTop atTop →
      Tendsto (fun k => δ k * polaronR d (U k) ^ d.toReal) atTop (nhds c) →
      LocalTendsto ω ω' →
      ∃ p : ℝ, cl * c ≤ p ∧ p ≤ Ch * c ∧ Ch * c < 1 ∧ IsCoexistenceMixture d p ω' := by
  classical
  intro m c δ U ω ω' hc hc0 hk hR hδ hω
  choose S hSU hSL hSδ hSω using fun k => (hk k).2.2
  have : Encodable (LocalEntry d.toNat) := Encodable.ofCountable _
  have hRpos : ∀ k, 0 < polaronR d (U k) := fun k => polaronR_pos d (hk k).1
  have hPpos : ∀ k, 0 < polaronR d (U k) ^ d.toReal := fun k => Real.rpow_pos_of_pos (hRpos k) _
  have hinv : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k => by positivity
  -- the finitely many entries controlled at step `k`
  have hfin : ∀ k : ℕ, {i : LocalEntry d.toNat | Encodable.encode i ≤ k}.Finite := fun k =>
    (Set.finite_Iic k).preimage Encodable.encode_injective.injOn
  have hchoose : ∀ k : ℕ, ∃ n,
      ((k : ℝ) + 1) * polaronR d (U k) ≤ ((S k).L n : ℝ) ∧
      |holeDensity d ((S k).L n) ((S k).h n) - δ k| < 1 / (k + 1) / (1 + polaronR d (U k) ^ d.toReal) ∧
      ∀ i ∈ {i : LocalEntry d.toNat | Encodable.encode i ≤ k},
        ‖(S k).family n i.1 i.2.1 i.2.2 - ω k i.1 i.2.1 i.2.2‖ < 1 / (k + 1) := by
    intro k
    have e1 : ∀ᶠ n in atTop, ((k : ℝ) + 1) * polaronR d (U k) ≤ ((S k).L n : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp (hSL k)).eventually_ge_atTop _
    have e2 : ∀ᶠ n in atTop, |holeDensity d ((S k).L n) ((S k).h n) - δ k| <
        1 / (k + 1) / (1 + polaronR d (U k) ^ d.toReal) := by
      have := (Metric.tendsto_nhds.mp (hSδ k)) (1 / (k + 1) / (1 + polaronR d (U k) ^ d.toReal))
        (div_pos (hinv k) (by linarith [hPpos k]))
      simpa only [Real.dist_eq] using this
    have e3 : ∀ᶠ n in atTop, ∀ i ∈ {i : LocalEntry d.toNat | Encodable.encode i ≤ k},
        ‖(S k).family n i.1 i.2.1 i.2.2 - ω k i.1 i.2.1 i.2.2‖ < 1 / (k + 1) := by
      refine (Filter.eventually_all_finite (hfin k)).mpr fun i _ => ?_
      have := (Metric.tendsto_nhds.mp (hSω k i.1 i.2.1 i.2.2)) _ (hinv k)
      simpa only [dist_eq_norm] using this
    exact (e1.and (e2.and e3)).exists
  choose n hnL hnδ hnω using hchoose
  let T : GroundSequence d m :=
    { L := fun k => (S k).L (n k)
      ne := fun k => (S k).ne (n k)
      even_size := fun k => (S k).even_size (n k)
      U := fun k => (S k).U (n k)
      U_pos := fun k => (S k).U_pos (n k)
      h := fun k => (S k).h (n k)
      h_le := fun k => (S k).h_le (n k)
      ρ := fun k => (S k).ρ (n k)
      ground := fun k => (S k).ground (n k) }
  have hTU : ∀ k, T.U k = U k := fun k => hSU k (n k)
  have hzero : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine hjoint m c T ω' hc hc0 ?_ ?_ ?_ ?_
  · simpa only [hTU] using hR
  · simp only [hTU]
    refine tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ)) (fun k => ?_) tendsto_natCast_atTop_atTop
    rw [le_div_iff₀ (hRpos k)]
    have := hnL k
    change (k : ℝ) * polaronR d (U k) ≤ ((S k).L (n k) : ℝ)
    nlinarith [hRpos k]
  · simp only [hTU]
    have hdiff : Tendsto (fun k => holeDensity d (T.L k) (T.h k) * polaronR d (U k) ^ d.toReal -
        δ k * polaronR d (U k) ^ d.toReal) atTop (nhds 0) := by
      refine squeeze_zero_norm (fun k => ?_) hzero
      have h1 := hnδ k
      have h2 := hPpos k
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h2]
      rw [lt_div_iff₀ (by linarith)] at h1
      have h3 := abs_nonneg (holeDensity d ((S k).L (n k)) ((S k).h (n k)) - δ k)
      change |holeDensity d ((S k).L (n k)) ((S k).h (n k)) - δ k| * _ ≤ _
      nlinarith
    simpa using hdiff.add hδ
  · intro W σ τ
    have hdiff : Tendsto (fun k => T.family k W σ τ - ω k W σ τ) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [eventually_ge_atTop (Encodable.encode (⟨W, σ, τ⟩ : LocalEntry d.toNat))] with k hk'
      exact (hnω k ⟨W, σ, τ⟩ hk').le
    simpa using hdiff.add (hω W σ τ)

end HubbardCoexistence.Phys
