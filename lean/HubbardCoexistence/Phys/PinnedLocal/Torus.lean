-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Droplet
public import Mathlib.Data.ZMod.ValMinAbs
public import HubbardCoexistence.Phys.BallTrial.Region
public import HubbardCoexistence.Phys.BallModes
public import HubbardCoexistence.Phys.ExchangeDensity.Region
import Mathlib

/-! # Geometry of the pinned ball and of the centred cube on the torus -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Pinned

open scoped BigOperators
open BallTrial (InRegion regionEquiv)

/-! ### The cutoff angle -/

/-- A ramp from `0` below `ρ` to `π / 2` above `ρ + w`. -/
def ramp (ρ w t : ℝ) : ℝ := Real.pi / 2 * min 1 (max 0 ((t - ρ) / w))

lemma ramp_eq_zero {ρ w t : ℝ} (hw : 0 < w) (h : t ≤ ρ) : ramp ρ w t = 0 := by
  have : (t - ρ) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
  simp [ramp, max_eq_left this]

lemma ramp_eq_top {ρ w t : ℝ} (hw : 0 < w) (h : ρ + w ≤ t) : ramp ρ w t = Real.pi / 2 := by
  have h1 : 1 ≤ (t - ρ) / w := by rw [le_div_iff₀ hw]; linarith
  rw [ramp, max_eq_right (zero_le_one.trans h1), min_eq_left h1, mul_one]

lemma ramp_step {ρ w t t' : ℝ} (hw : 0 < w) (h : |t - t'| ≤ 1) :
    (ramp ρ w t - ramp ρ w t') ^ 2 ≤ 4 / w ^ 2 := by
  have h1 : |min 1 (max 0 ((t - ρ) / w)) - min 1 (max 0 ((t' - ρ) / w))| ≤ 1 / w := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (by positivity) ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero]
    refine max_le (by positivity) ?_
    rw [← sub_div, abs_div, abs_of_pos hw]
    refine div_le_div_of_nonneg_right ?_ hw.le
    rwa [sub_sub_sub_cancel_right]
  have h2 : |ramp ρ w t - ramp ρ w t'| ≤ 2 / w := by
    unfold ramp
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have h3 := Real.pi_le_four
    calc Real.pi / 2 * _ ≤ 2 * (1 / w) :=
          mul_le_mul (by linarith) h1 (abs_nonneg _) (by norm_num)
      _ = 2 / w := by ring
  calc (ramp ρ w t - ramp ρ w t') ^ 2 = |ramp ρ w t - ramp ρ w t'| ^ 2 := (sq_abs _).symm
    _ ≤ (2 / w) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    _ = 4 / w ^ 2 := by rw [div_pow]; norm_num

section Torus

variable {d L : ℕ} [NeZero L]

/-- Distance to the origin in the maximum norm. -/
def supN (a : Site d L) : ℕ := Finset.univ.sup fun j => (ZMod.valMinAbs (a j)).natAbs

omit [NeZero L] in
lemma natAbs_le_supN (a : Site d L) (j : Fin d) : (ZMod.valMinAbs (a j)).natAbs ≤ supN a :=
  Finset.le_sup (f := fun j => (ZMod.valMinAbs (a j)).natAbs) (Finset.mem_univ j)

lemma natAbs_one_le : (ZMod.valMinAbs (1 : ZMod L)).natAbs ≤ 1 := by
  have h := ZMod.natAbs_min_of_le_div_two L (ZMod.valMinAbs (1 : ZMod L)) 1
    (by rw [ZMod.coe_valMinAbs]; simp) (ZMod.natAbs_valMinAbs_le _)
  simpa using h

lemma supN_step {a b : Site d L} (h : (torusGraph d L).Adj a b) : supN b ≤ supN a + 1 := by
  have key : ∀ (u v : ZMod L), v.valMinAbs.natAbs ≤ 1 →
      (u + v).valMinAbs.natAbs ≤ u.valMinAbs.natAbs + 1 := fun u v hv => by
    have h1 := ZMod.natAbs_valMinAbs_add_le u v
    have h2 := Int.natAbs_add_le u.valMinAbs v.valMinAbs
    omega
  have hz : (ZMod.valMinAbs (0 : ZMod L)).natAbs ≤ 1 := by simp
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨_, j, h | h⟩ := h
  · rw [h, Pi.add_apply]
    refine (key _ _ ?_).trans (Nat.add_le_add_right (natAbs_le_supN a i) 1)
    by_cases hij : i = j
    · subst hij; rw [Pi.single_eq_same]; exact natAbs_one_le
    · rw [Pi.single_eq_of_ne hij]; exact hz
  · have hb : b i = a i + -((Pi.single j 1 : Site d L) i) := by
      rw [h, Pi.add_apply]; ring
    rw [hb]
    refine (key _ _ ?_).trans (Nat.add_le_add_right (natAbs_le_supN a i) 1)
    rw [ZMod.natAbs_valMinAbs_neg]
    by_cases hij : i = j
    · subst hij; rw [Pi.single_eq_same]; exact natAbs_one_le
    · rw [Pi.single_eq_of_ne hij]; exact hz

lemma supN_step_abs {a b : Site d L} (h : (torusGraph d L).Adj a b) :
    |(supN a : ℝ) - supN b| ≤ 1 := by
  have h1 : (supN b : ℝ) ≤ supN a + 1 := by exact_mod_cast supN_step h
  have h2 : (supN a : ℝ) ≤ supN b + 1 := by exact_mod_cast supN_step h.symm
  rw [abs_le]; constructor <;> linarith

lemma mem_ctrCube {k : ℕ} {x : Fin d → ℤ} : x ∈ ctrCube d k ↔ ∀ j, (x j).natAbs ≤ k := by
  unfold ctrCube latBox
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun j => ?_
  rw [Finset.mem_Ico]
  push_cast
  omega

omit [NeZero L] in
lemma inRegion_of_supN {k : ℕ} {a : Site d L} (h : supN a ≤ k) : InRegion L (ctrCube d k) a := by
  refine Finset.mem_image.mpr ⟨fun j => (ZMod.valMinAbs (a j)), mem_ctrCube.mpr fun j =>
    (natAbs_le_supN a j).trans h, ?_⟩
  funext j
  exact ZMod.coe_valMinAbs (a j)

end Torus

/-! ### The ball -/

lemma latticeBall_eq (d : ℕ) (R r : ℝ) : latticeBall d (R * r) = ballSites d R r := rfl

lemma abs_lt_of_mem_ball {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {x : Fin d → ℤ} (hx : x ∈ latticeBall d ρ)
    (j : Fin d) : ((x j).natAbs : ℝ) < ρ := by
  have h1 := (Finset.mem_filter.mp hx).2
  have h2 : (x j : ℝ) ^ 2 < ρ ^ 2 :=
    (Finset.single_le_sum (f := fun j => (x j : ℝ) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)).trans_lt h1
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact abs_lt_of_sq_lt_sq h2 hρ

lemma ball_subset_cube {d k : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ k) :
    latticeBall d ρ ⊆ ctrCube d k := fun x hx => mem_ctrCube.mpr fun j => by
  have := (abs_lt_of_mem_ball hρ hx j).le.trans h
  exact_mod_cast this

lemma supN_ball {d L : ℕ} [NeZero L] {ρ : ℝ} (hρ : 0 < ρ) {a : Site d L}
    (ha : a ∈ (latticeBall d ρ).image (toTorus L)) : (supN a : ℝ) ≤ ρ := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  have h : supN (toTorus L x) ≤ ⌊ρ⌋₊ := by
    refine Finset.sup_le fun j _ => ?_
    have h1 : (ZMod.valMinAbs (toTorus L x j)).natAbs ≤ (x j).natAbs :=
      ZMod.natAbs_min_of_le_div_two L _ _ (by rw [ZMod.coe_valMinAbs]; rfl)
        (ZMod.natAbs_valMinAbs_le _)
    exact h1.trans (Nat.le_floor (abs_lt_of_mem_ball hρ.le hx j).le)
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hρ.le)

/-! ### Sums over the cube -/

section Sums

variable {d L k : ℕ} [NeZero L]

omit [NeZero L] in
lemma toTorus_injOn_cube (hL : 2 * k + 1 + 2 ≤ L) :
    Set.InjOn (toTorus L) (ctrCube d k : Set (Fin d → ℤ)) :=
  BallTrial.toTorus_injOn (n := 2 * k + 1) (c := fun _ => -(k : ℤ)) hL Finset.Subset.rfl

lemma sum_cube_le (hL : 2 * k + 1 + 2 ≤ L) (F : Site d L → ℝ) (hF : ∀ a, 0 ≤ F a) :
    ∑ x ∈ ctrCube d k, F (toTorus L x) ≤ ∑ a, F a := by
  rw [← Finset.sum_image (f := F) (toTorus_injOn_cube hL)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => hF a

lemma sum_cube_sdiff_le (hL : 2 * k + 1 + 2 ≤ L) {B : Finset (Fin d → ℤ)} (hB : B ⊆ ctrCube d k)
    (F : Site d L → ℝ) (hF : ∀ a, 0 ≤ F a) :
    ∑ x ∈ ctrCube d k \ B, F (toTorus L x) + ∑ a ∈ B.image (toTorus L), F a ≤ ∑ a, F a := by
  rw [Finset.sum_image ((toTorus_injOn_cube hL).mono (Finset.coe_subset.mpr hB)),
    Finset.sum_sdiff hB]
  exact sum_cube_le hL F hF

/-- The cut bonds of the cube, relative to its size. -/
lemma cutSize_cube (d L k : ℕ) [NeZero L] :
    (2 * k + 1 : ℝ) * cutSize (torusGraph d L) (InRegion L (ctrCube d k)) ≤
      4 * d * (2 * k + 1 : ℝ) ^ d := by
  have h1 : (cutSize (torusGraph d L) (InRegion L (ctrCube d k)) : ℝ) ≤
      2 * latBoundary (ctrCube d k) := by
    exact_mod_cast BallTrial.cutSize_region_le (L := L) (ctrCube d k)
  have h2 := ExDensity.latBoundary_box_le (fun _ : Fin d => -(k : ℤ)) (ℓ := fun _ => 2 * k + 1)
    (l := 2 * k + 1) fun _ => le_rfl
  have h3 : ((latBox (fun _ : Fin d => -(k : ℤ)) fun _ => 2 * k + 1).card : ℝ) =
      (2 * k + 1 : ℝ) ^ d := by
    unfold latBox
    rw [Fintype.card_piFinset]
    simp
    norm_cast
  rw [h3] at h2
  push_cast at h2
  have h4 : (0 : ℝ) ≤ 2 * k + 1 := by positivity
  calc (2 * k + 1 : ℝ) * cutSize (torusGraph d L) (InRegion L (ctrCube d k))
      ≤ (2 * k + 1 : ℝ) * (2 * latBoundary (ctrCube d k)) := mul_le_mul_of_nonneg_left h1 h4
    _ = 2 * ((2 * k + 1 : ℝ) * latBoundary (ctrCube d k)) := by ring
    _ ≤ 2 * (2 * d * (2 * k + 1 : ℝ) ^ d) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = _ := by ring

end Sums

end HubbardCoexistence.Phys.Pinned
