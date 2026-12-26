-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedHubbard.Cutoff
public import HubbardCoexistence.Phys.PinnedHubbard.Split
public import HubbardCoexistence.Phys.Droplet
public import HubbardCoexistence.Phys.BallTrial
public import HubbardCoexistence.Phys.ExchangeDensity
import Mathlib

/-!
# The centred cube inside the torus and the profile of the cutoff
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace HubbardCoexistence.Phys.Pin

open scoped BigOperators
open BallTrial

variable {d L k : ℕ}

/-- Euclidean length of a lattice point. -/
def len (x : Fin d → ℤ) : ℝ := ‖(WithLp.toLp 2 fun j => (x j : ℝ) : EuclideanSpace ℝ (Fin d))‖

lemma len_sq (x : Fin d → ℤ) : len x ^ 2 = ∑ j, (x j : ℝ) ^ 2 := by
  unfold len
  rw [EuclideanSpace.norm_sq_eq]
  simp

lemma len_nonneg (x : Fin d → ℤ) : 0 ≤ len x := norm_nonneg _

lemma abs_coord_le (x : Fin d → ℤ) (j : Fin d) : |(x j : ℝ)| ≤ len x := by
  have := PiLp.norm_apply_le (WithLp.toLp 2 fun j => (x j : ℝ) : EuclideanSpace ℝ (Fin d)) j
  unfold len
  simpa using this

lemma abs_len_sub {x y : Fin d → ℤ} (h : (latGraph d).Adj x y) : |len x - len y| ≤ 1 := by
  have key : ∀ (z : Fin d → ℤ) (j : Fin d), |len (z + Pi.single j 1) - len z| ≤ 1 := by
    intro z j
    unfold len
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    have : (WithLp.toLp 2 fun i => ((z + Pi.single j 1 : Fin d → ℤ) i : ℝ) : EuclideanSpace ℝ (Fin d)) -
        WithLp.toLp 2 (fun i => (z i : ℝ)) = EuclideanSpace.single j (1 : ℝ) := by
      ext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
    rw [this]; simp
  obtain ⟨j, rfl | rfl⟩ := h
  · rw [abs_sub_comm]; exact key x j
  · exact key y j

lemma mem_ctrCube {x : Fin d → ℤ} : x ∈ ctrCube d k ↔ ∀ j, |x j| ≤ (k : ℤ) := by
  unfold ctrCube
  rw [ExDensity.mem_latBox]
  refine forall_congr' fun j => ?_
  rw [abs_le]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

lemma mem_ctrCube_of_len {x : Fin d → ℤ} (h : len x < k + 1) : x ∈ ctrCube d k := by
  rw [mem_ctrCube]
  intro j
  have h1 := (abs_coord_le x j).trans_lt h
  have h2 : |x j| < (k : ℤ) + 1 := by exact_mod_cast h1
  omega

lemma mem_latticeBall {ρ : ℝ} (hρ : 0 < ρ) {x : Fin d → ℤ} : x ∈ latticeBall d ρ ↔ len x < ρ := by
  unfold latticeBall
  rw [Finset.mem_filter, ← len_sq, Fintype.mem_piFinset]
  constructor
  · rintro ⟨-, h⟩; exact lt_of_pow_lt_pow_left₀ 2 hρ.le h
  · intro h
    refine ⟨fun j => ?_, pow_lt_pow_left₀ h (len_nonneg x) two_ne_zero⟩
    have h1 := abs_lt.mp ((abs_coord_le x j).trans_lt h)
    have h2 := Int.le_ceil ρ
    rw [Finset.mem_Icc]
    constructor
    · have : (-⌈ρ⌉ : ℝ) ≤ x j := by linarith
      exact_mod_cast this
    · have : (x j : ℝ) ≤ ⌈ρ⌉ := by linarith
      exact_mod_cast this

section Torus

variable [NeZero L] (hL : 2 * k + 1 + 2 ≤ L)

/-- Lattice points of the cube. -/
abbrev Cube (d k : ℕ) : Type := {x : Fin d → ℤ // x ∈ ctrCube d k}

/-- Torus sites outside the cube. -/
abbrev Outer (d L k : ℕ) : Type := {a : Site d L // ¬InRegion L (ctrCube d k) a}

/-- The torus is the cube and its complement. -/
def cubeSplit : Cube d k ⊕ Outer d L k ≃ Site d L :=
  ((regionEquiv hL (Finset.Subset.refl (ctrCube d k))).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (InRegion L (ctrCube d k)))

lemma cubeSplit_inl (x : Cube d k) : cubeSplit hL (Sum.inl x) = BallTrial.toTorus L x.1 := rfl

lemma cubeSplit_inr (y : Outer d L k) : cubeSplit hL (Sum.inr y) = y.1 := rfl

lemma cubeSplit_adj_inl (x y : Cube d k) :
    (torusGraph d L).Adj (cubeSplit hL (Sum.inl x)) (cubeSplit hL (Sum.inl y)) ↔
      (regionGraph (ctrCube d k)).Adj x y :=
  torus_adj_iff hL (Finset.Subset.refl _) x.2 y.2

lemma cubeSplit_adj_inr (x y : Outer d L k) :
    (torusGraph d L).Adj (cubeSplit hL (Sum.inr x)) (cubeSplit hL (Sum.inr y)) ↔
      (subGraph (torusGraph d L) fun a => ¬InRegion L (ctrCube d k) a).Adj x y := Iff.rfl

lemma inW_iff (z : Site d L) : InW (cubeSplit hL) z ↔ InRegion L (ctrCube d k) z := by
  obtain ⟨w, rfl⟩ := (cubeSplit (d := d) hL).surjective z
  rcases w with x | y
  · refine iff_of_true (inW_inl _ x) ?_
    rw [cubeSplit_inl]
    exact Finset.mem_image_of_mem _ x.2
  · refine iff_of_false (not_inW_inr _ y) ?_
    rw [cubeSplit_inr]; exact y.2

lemma cutSize_cube_le : cutSize (torusGraph d L) (InW (cubeSplit (d := d) hL)) ≤
    2 * latBoundary (ctrCube d k) := by
  refine le_trans (le_of_eq ?_) (cutSize_region_le (L := L) (ctrCube d k))
  unfold cutSize
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, inW_iff]

/-- A torus neighbour of the image of a lattice point is the image of a lattice neighbour. -/
lemma torus_nbr {x : Fin d → ℤ} {y : Site d L} (h : (torusGraph d L).Adj (BallTrial.toTorus L x) y) :
    ∃ x', y = BallTrial.toTorus L x' ∧ (latGraph d).Adj x x' := by
  obtain ⟨-, j, h | h⟩ := h
  · exact ⟨x + Pi.single j 1, by rw [h, toTorus_add, toTorus_single], j, Or.inl rfl⟩
  · refine ⟨x - Pi.single j 1, ?_, j, Or.inr (by abel)⟩
    have h1 : BallTrial.toTorus L (x - Pi.single j 1) + Pi.single j 1 = BallTrial.toTorus L x := by
      rw [← toTorus_single, ← toTorus_add]; simp
    exact (add_right_cancel (h1.trans h)).symm

/-- The radial profile. -/
def prof (r R : ℝ) (x : Fin d → ℤ) : ℝ := min 1 (max 0 (r + 3 / 2 - len x / R))

/-- The profile on the torus. -/
def torProf (r R : ℝ) (z : Site d L) : ℝ :=
  match (cubeSplit hL).symm z with
  | Sum.inl x => prof r R x.1
  | Sum.inr _ => 0

lemma torProf_inl (r R : ℝ) (x : Cube d k) : torProf hL r R (cubeSplit hL (Sum.inl x)) = prof r R x.1 := by
  simp [torProf]

lemma torProf_inr (r R : ℝ) (y : Outer d L k) : torProf hL r R (cubeSplit hL (Sum.inr y)) = 0 := by
  simp [torProf]

lemma torProf_toTorus (r R : ℝ) {x : Fin d → ℤ} (hx : x ∈ ctrCube d k) :
    torProf hL r R (BallTrial.toTorus L x) = prof r R x := torProf_inl hL r R ⟨x, hx⟩

lemma prof_nonneg (r R : ℝ) (x : Fin d → ℤ) : 0 ≤ prof r R x :=
  le_min zero_le_one (le_max_left _ _)

lemma prof_step {r R : ℝ} (hR : 0 < R) {x y : Fin d → ℤ} (h : (latGraph d).Adj x y) :
    |prof r R x - prof r R y| ≤ 1 / R := by
  refine (clamp_dist _ _).trans ?_
  have : r + 3 / 2 - len x / R - (r + 3 / 2 - len y / R) = -((len x - len y) / R) := by ring
  rw [this, abs_neg, abs_div, abs_of_pos hR]
  exact div_le_div_of_nonneg_right (abs_len_sub h) hR.le

lemma prof_eq_one {r R : ℝ} (hR : 0 < R) {x : Fin d → ℤ} (h : len x ≤ (r + 1 / 2) * R) :
    prof r R x = 1 := by
  have : len x / R ≤ r + 1 / 2 := by rw [div_le_iff₀ hR]; exact h
  exact min_eq_left (le_max_of_le_right (by linarith))

lemma len_lt_of_prof {r R : ℝ} (hR : 0 < R) {x : Fin d → ℤ} (h : prof r R x ≠ 0) :
    len x < (r + 3 / 2) * R := by
  by_contra hc
  push Not at hc
  have : r + 3 / 2 ≤ len x / R := by rw [le_div_iff₀ hR]; exact hc
  exact h (by unfold prof; rw [max_eq_left (by linarith), min_eq_right zero_le_one])

/-- The pinned lattice points inside the cube. -/
def ballIn (d k : ℕ) (ρ : ℝ) : Finset (Cube d k) := Finset.univ.filter fun x => x.1 ∈ latticeBall d ρ

/-- The profile of the cutoff satisfies the conditions of the localization. -/
theorem torus_profile {r R : ℝ} (hr : 0 < r) (hR : 2 ≤ R) (hk : (r + 2) * R ≤ k) (D : Finset (Site d L))
    (hD : ∀ z, z ∈ D ↔ ∃ x ∈ latticeBall d (R * r), BallTrial.toTorus L x = z) :
    Profile (torusGraph d L) (InW (cubeSplit (d := d) hL)) (fun z => z ∈ D) (torProf hL r R) (1 / R) := by
  have hR0 : 0 < R := by linarith
  have hkR : (r + 3 / 2) * R + 1 ≤ k := by nlinarith
  -- neighbours of points in the support stay in the cube
  have hnbr : ∀ x : Fin d → ℤ, len x < (r + 3 / 2) * R → ∀ x', (latGraph d).Adj x x' →
      x' ∈ ctrCube d k := by
    intro x hx x' h
    refine mem_ctrCube_of_len ?_
    have := abs_le.mp (abs_len_sub h)
    linarith
  have hedge : ∀ z y, (torusGraph d L).Adj z y → InW (cubeSplit (d := d) hL) z →
      ¬InW (cubeSplit (d := d) hL) y → torProf hL r R z = 0 := by
    intro z y hzy hz hy
    obtain ⟨w, rfl⟩ := (cubeSplit (d := d) hL).surjective z
    rcases w with x | w
    swap
    · exact absurd hz (not_inW_inr _ w)
    rw [torProf_inl]
    by_contra h0
    have hlen := len_lt_of_prof hR0 h0
    obtain ⟨x', rfl, hadj⟩ := torus_nbr hzy
    exact hy ((inW_iff hL _).mpr (Finset.mem_image_of_mem _ (hnbr _ hlen x' hadj)))
  have hout : ∀ z, ¬InW (cubeSplit (d := d) hL) z → torProf hL r R z = 0 := by
    intro z hz
    obtain ⟨w, rfl⟩ := (cubeSplit (d := d) hL).surjective z
    rcases w with x | w
    · exact absurd (inW_inl _ x) hz
    · exact torProf_inr hL r R w
  refine ⟨?_, ?_, hedge, ?_, ?_⟩
  · intro z
    obtain ⟨w, rfl⟩ := (cubeSplit (d := d) hL).surjective z
    rcases w with x | w
    · rw [torProf_inl]; exact prof_nonneg _ _ _
    · rw [torProf_inr]
  · intro z hz
    by_contra h; exact hz (hout z h)
  · intro z y hzy
    have hpos : 0 ≤ 1 / R := by positivity
    by_cases hz : InW (cubeSplit (d := d) hL) z
    · by_cases hy : InW (cubeSplit (d := d) hL) y
      · obtain ⟨w, rfl⟩ := (cubeSplit (d := d) hL).surjective z
        obtain ⟨v, rfl⟩ := (cubeSplit (d := d) hL).surjective y
        rcases w with x | w
        swap
        · exact absurd hz (not_inW_inr _ w)
        rcases v with x' | v
        swap
        · exact absurd hy (not_inW_inr _ v)
        rw [torProf_inl, torProf_inl]
        exact prof_step hR0 ((cubeSplit_adj_inl hL x x').mp hzy)
      · rw [hedge z y hzy hz hy, hout y hy, sub_zero, abs_zero]; exact hpos
    · by_cases hy : InW (cubeSplit (d := d) hL) y
      · rw [hedge y z hzy.symm hy hz, hout z hz, sub_zero, abs_zero]; exact hpos
      · rw [hout z hz, hout y hy, sub_zero, abs_zero]; exact hpos
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := (hD z).mp hz
    have hlen := (mem_latticeBall (by positivity)).mp hx
    have hxk : x ∈ ctrCube d k := mem_ctrCube_of_len (by nlinarith)
    refine ⟨(inW_iff hL _).mpr (Finset.mem_image_of_mem _ hxk), ?_, ?_⟩
    · rw [torProf_toTorus hL r R hxk]
      exact prof_eq_one hR0 (by nlinarith)
    · intro y hy
      obtain ⟨x', rfl, hadj⟩ := torus_nbr hy
      have h1 := abs_le.mp (abs_len_sub hadj)
      have hlen' : len x' ≤ (r + 1 / 2) * R := by nlinarith
      have hxk' : x' ∈ ctrCube d k := mem_ctrCube_of_len (by nlinarith)
      rw [torProf_toTorus hL r R hxk']
      exact prof_eq_one hR0 hlen'

end Torus

/-! ### Induced graphs -/

section Induced

variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype X]
  [DecidableEq X] (e : W ⊕ X ≃ V) {G : SimpleGraph V} [DecidableRel G.Adj] {G₁ : SimpleGraph W}
  [DecidableRel G₁.Adj] (h₁ : ∀ x y, G.Adj (e (Sum.inl x)) (e (Sum.inl y)) ↔ G₁.Adj x y)

include h₁

lemma induced_degLe {Δ : ℕ} (hG : DegLe G Δ) : DegLe G₁ Δ := by
  intro x
  refine le_trans ?_ (hG (e (Sum.inl x)))
  refine Finset.card_le_card_of_injOn (fun y => e (Sum.inl y)) ?_
    ((e.injective.comp Sum.inl_injective).injOn)
  intro y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h₁ x y).mpr (Finset.mem_filter.mp hy).2⟩

lemma induced_bipartite (hG : Bipartite G) : Bipartite G₁ := by
  obtain ⟨ε, hε⟩ := hG
  exact ⟨fun x => ε (e (Sum.inl x)), fun x y h => hε _ _ ((h₁ x y).mpr h)⟩

end Induced

/-! ### Sizes -/

lemma card_cube (d k : ℕ) : Fintype.card (Cube d k) = (2 * k + 1) ^ d := by
  rw [Fintype.card_coe]
  unfold ctrCube
  rw [ExDensity.card_latBox]; simp

lemma boundary_cube_le (d k : ℕ) :
    ((2 * k + 1 : ℕ) : ℝ) * latBoundary (ctrCube d k) ≤ 2 * d * ((2 * k + 1 : ℕ) : ℝ) ^ d := by
  have h := ExDensity.latBoundary_box_le (d := d) (fun _ => -(k : ℤ)) (ℓ := fun _ => 2 * k + 1)
    (l := 2 * k + 1) fun _ => le_rfl
  rw [ExDensity.card_latBox] at h
  unfold ctrCube
  simpa using h

/-- Without vacancies the projected bottom is not positive. -/
lemma eTJ_zero_nonpos {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (J : ℝ) : eTJ G J 0 ≤ 0 := by
  let η₀ : TJConf W := fun _ => some 0
  have hh : (holes η₀).card = 0 := by simp [holes, η₀]
  have h := bot_mul_nsq_le_real (tjMat (stdSign W) G J) (fun η => (holes η).card = 0)
    (ψ := Pi.single η₀ 1) (fun η hη => by
      have : η ≠ η₀ := fun h => hη (h ▸ hh)
      simp [this])
  have h1 : nsq (Pi.single η₀ (1 : ℝ)) = 1 := by
    unfold nsq
    rw [Finset.sum_eq_single η₀] <;> simp +contextual
  have h2 : qf (tjMat (stdSign W) G J) (Pi.single η₀ (1 : ℝ)) = tjMat (stdSign W) G J η₀ η₀ := by
    unfold qf
    rw [Finset.sum_eq_single η₀, Finset.sum_eq_single η₀]
    · simp
    · intro η _ hη; simp [hη]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro η _ hη; refine Finset.sum_eq_zero fun ζ _ => ?_; simp [hη]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : tjMat (stdSign W) G J η₀ η₀ = 0 := by
    have a1 : tjHopMat (stdSign W) G η₀ η₀ = 0 := by
      unfold tjHopMat
      rw [neg_eq_zero]
      exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ite_eq_right fun h => by
        simp [η₀] at h
    have a2 : exchangeMat G η₀ η₀ = 0 := by
      unfold exchangeMat
      have : ∀ x y, singletMat x y η₀ η₀ = 0 := fun x y => by
        have : swapAt x y η₀ = η₀ := rfl
        unfold singletMat; rw [this]; simp
      simp [this]
    unfold tjMat; rw [a1, a2]; ring
  rw [h1, h2, h3, mul_one] at h
  exact h

end HubbardCoexistence.Phys.Pin
