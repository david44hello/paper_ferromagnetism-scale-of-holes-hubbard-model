-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Tensor
public import HubbardCoexistence.Phys.Compare
public import HubbardCoexistence.Phys.Winding
public import HubbardCoexistence.Phys.Bridge
public import HubbardCoexistence.Phys.Localize.Partition
public import HubbardCoexistence.Phys.Localize.Moves
public import HubbardCoexistence.Phys.Localize.Torus
public import HubbardCoexistence.Phys.Localize.Region
import Mathlib

/-! # Half filling and Proposition 4.3 -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

theorem torus_stepCover (d L : ℕ) [NeZero L] : StepCover (torusGraph d L) (2 * d) := by
  refine ⟨fun c => if (finProdFinEquiv.symm c).1 = 0
    then (Equiv.addRight (Pi.single (finProdFinEquiv.symm c).2 1 : Site d L)).toPEquiv
    else (Equiv.addRight (Pi.single (finProdFinEquiv.symm c).2 1 : Site d L)).symm.toPEquiv, ?_⟩
  rintro x y ⟨_, j, rfl | rfl⟩
  · exact ⟨finProdFinEquiv (0, j), by simp [Equiv.toPEquiv_apply]⟩
  · exact ⟨finProdFinEquiv (1, j), by simp [Equiv.toPEquiv_apply]⟩

namespace Localize

/-- Inclusion of a subtype as a partial bijection. -/
def subtypePEquiv {V : Type*} (p : V → Prop) [DecidablePred p] : PEquiv {x // p x} V where
  toFun x := some x.1
  invFun v := if h : p v then some ⟨v, h⟩ else none
  inv x v := by
    by_cases h : p v
    · simp [h, Subtype.ext_iff, eq_comm]
    · simp only [h, dite_false, reduceCtorEq, Option.some.injEq, false_iff]
      exact fun he => h (he ▸ x.2)

end Localize

open Localize in
theorem subGraph_stepCover {V : Type*} (G : SimpleGraph V) (p : V → Prop)
    [DecidablePred p] {K : ℕ} (h : StepCover G K) : StepCover (subGraph G p) K := by
  obtain ⟨step, hstep⟩ := h
  refine ⟨fun c => ((subtypePEquiv p).trans (step c)).trans (subtypePEquiv p).symm, ?_⟩
  intro x y hxy
  obtain ⟨c, hc⟩ := hstep x.1 y.1 hxy
  refine ⟨c, ?_⟩
  rw [PEquiv.mem_trans]
  refine ⟨y.1, ?_, ?_⟩
  · rw [PEquiv.mem_trans]
    exact ⟨x.1, rfl, hc⟩
  · rw [← PEquiv.mem_iff_mem, PEquiv.symm_symm]
    rfl

namespace Localize

lemma eTag_linear_lower {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U C : ℝ}
    (hadj : ∀ j : ℕ, j < Fintype.card V → |eTag G U (j + 1) - eTag G U j - U / 2| ≤ C) :
    ∀ h : ℕ, h ≤ Fintype.card V → eTag G U 0 + h * (U / 2 - C) ≤ eTag G U h := by
  intro h
  induction h with
  | zero => simp
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := (abs_le.mp (hadj n (by omega))).1
    push_cast
    linarith

end Localize

open Localize in
/-- For large `U` the unrestricted Hubbard bottom is attained at half filling. The paper proves this for
every `U > 0` by the reflection method. Here it follows from Lemma 4.2 and Proposition 5.1. -/
theorem free_eq_half (Δ K : ℕ) : ∃ U₀ : ℝ, 0 < U₀ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ),
      DegLe G Δ → StepCover G K → Bipartite G → U₀ ≤ U →
      eFree G U = eHub G U (Fintype.card V) := by
  obtain ⟨C₁, hC₁, hadj⟩ := tag_adjacent Δ
  obtain ⟨U₁, C₂, hU₁, hC₂, hwind⟩ := winding_bound Δ K
  refine ⟨max U₁ (2 * C₁ + 2 * C₂ + 2), lt_max_of_lt_left hU₁, ?_⟩
  intro V _ _ G _ U hΔ hK hb hU
  have hU1 : U₁ ≤ U := (le_max_left _ _).trans hU
  have hU2 : 2 * C₁ + 2 * C₂ + 2 ≤ U := (le_max_right _ _).trans hU
  have hUpos : 0 < U := hU₁.trans_le hU1
  refine le_antisymm ?_ ?_
  · refine bot_anti (fun _ _ => trivial) ?_
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (V × Fin 2)))
      (n := Fintype.card V)
      (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; omega)
    exact ⟨S, hS⟩
  · -- no deficit can be favourable
    have key : ∀ h : ℕ, 1 ≤ h → h ≤ Fintype.card V → eFree G U < eHub G U (Fintype.card V - h) := by
      intro h h1 hh
      have b1 := hwind V G U h hΔ hK hU1 hh
      have b2 := eTag_linear_lower G (fun j hj => hadj V G U j hΔ hUpos.le hj) h hh
      rw [eTag_zero] at b2
      have hpos : (0 : ℝ) < h := by exact_mod_cast h1
      have b3 : C₂ * h / U ≤ C₂ * h := div_le_self (by positivity) (by linarith)
      nlinarith
    obtain ⟨n, hn, hle⟩ := exists_eHub_le_eFree G U
    rcases lt_trichotomy n (Fintype.card V) with hlt | rfl | hgt
    · have := key (Fintype.card V - n) (by omega) (by omega)
      rw [Nat.sub_sub_self hlt.le] at this
      linarith
    · exact hle
    · have := key (n - Fintype.card V) (by omega) (by omega)
      rw [← eHub_particle_hole G hb U _ (by omega), Nat.add_sub_cancel' hgt.le] at this
      linarith

namespace Localize

/-! ### Localization on the torus -/

section Torus

variable {d L : ℕ} [NeZero L]

lemma card_site (d L : ℕ) [NeZero L] : Fintype.card (Site d L) = L ^ d := by
  simp

/-- Multipliers of the localization at the scale `ell`. -/
lemma exists_torus_multipliers (d : ℕ) {L ell : ℕ} [NeZero L] (h1 : 1 ≤ ell) (hL : 2 * ell < L) :
    ∃ g : Finset (Site d L) → Finset (Site d L) → ℝ, (∀ X, ∑ T, g T X ^ 2 = 1) ∧
      (∀ X x y, (torusGraph d L).Adj x y → x ∈ X → y ∉ X →
        ∑ T, (g T (insert y (X.erase x)) - g T X) ^ 2 ≤ 9 / (ell : ℝ) ^ 2) ∧
      (∀ T X, g T X ≠ 0 → T.card ≤ X.card) ∧
      ∀ T X, g T X ≠ 0 → ∀ x ∈ X, ∃ z ∈ T, x ∈ coreBox (2 * ell) z := by
  obtain ⟨f, hf1, hf2, hf3⟩ := exists_profile h1 hL
  refine ⟨setMult (torusCut f), sum_setMult_sq (sum_torusCut_sq hf1), ?_,
    fun T X h => card_le_of_setMult_ne_zero h, ?_⟩
  · intro X x y hxy hx hy
    have h := setMult_move (sum_torusCut_sq hf1) (X.erase x) (x := y) (y := x)
      (fun h => hy (Finset.mem_of_mem_erase h)) (Finset.notMem_erase x X)
    rw [Finset.insert_erase hx] at h
    exact h.trans (sum_torusCut_adj hf1 hf2 hxy.symm)
  · intro T X h x hx
    obtain ⟨z, hz, hzx⟩ := center_of_setMult_ne_zero h hx
    exact ⟨z, hz, mem_coreBox_of_torusCut hf3 hzx⟩

lemma card_region_cast_le {h ell : ℕ} (h1 : 1 ≤ ell) {T : Finset (Site d L)} (hT : T.card ≤ h) :
    (Fintype.card {x // x ∈ region (2 * ell) T} : ℝ) ≤ 4 ^ d * (h * (ell : ℝ) ^ d) := by
  rw [Fintype.card_coe]
  have h2 : (region (2 * ell) T).card ≤ h * (4 * ell) ^ d :=
    (card_region_le _ T).trans (Nat.mul_le_mul hT (Nat.pow_le_pow_left (by omega) d))
  calc ((region (2 * ell) T).card : ℝ) ≤ (h * (4 * ell) ^ d : ℕ) := by exact_mod_cast h2
    _ = 4 ^ d * (h * (ell : ℝ) ^ d) := by push_cast; ring

lemma cutSize_region_cast_le {h ell : ℕ} (h1 : 1 ≤ ell) {T : Finset (Site d L)} (hT : T.card ≤ h) :
    (cutSize (torusGraph d L) (fun x => x ∈ region (2 * ell) T) : ℝ) ≤
      8 * d ^ 2 * 4 ^ (d - 1) * (h * (ell : ℝ) ^ (d - 1)) := by
  have h2 : cutSize (torusGraph d L) (fun x => x ∈ region (2 * ell) T) ≤
      2 * (h * (d * (2 * (4 * ell) ^ (d - 1))) * (2 * d)) :=
    (cutSize_region_le (torus_degLe d L) _ T).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul hT (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by omega) _))))))
  calc (cutSize (torusGraph d L) (fun x => x ∈ region (2 * ell) T) : ℝ)
      ≤ (2 * (h * (d * (2 * (4 * ell) ^ (d - 1))) * (2 * d)) : ℕ) := by exact_mod_cast h2
    _ = 8 * d ^ 2 * 4 ^ (d - 1) * (h * (ell : ℝ) ^ (d - 1)) := by push_cast; ring

end Torus

/-- The error of Proposition 4.3 at the scale `ell`. -/
def scaleErr (d ell h : ℕ) (U : ℝ) : ℝ :=
  (h : ℝ) * (((ell : ℝ) ^ 2)⁻¹ + (ell : ℝ) ^ (d - 1) / U + (ell : ℝ) ^ d / U ^ 2)

/-- Collecting the three errors of a localized region. -/
lemma region_err_le {d h ell : ℕ} {U C c p a b : ℝ} (hU : 0 < U) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : c ≤ a * (h * (ell : ℝ) ^ (d - 1))) (hp : p ≤ b * (h * (ell : ℝ) ^ d)) :
    h * (2 * d : ℕ) * (9 / (ell : ℝ) ^ 2) + C * (c / U + p / U ^ 2) ≤
      (18 * d + C * (a + b)) * scaleErr d ell h U := by
  have h1 : c / U ≤ a * (h * ((ell : ℝ) ^ (d - 1) / U)) := by
    refine (div_le_div_of_nonneg_right hc hU.le).trans (le_of_eq (by ring))
  have h2 : p / U ^ 2 ≤ b * (h * ((ell : ℝ) ^ d / U ^ 2)) := by
    refine (div_le_div_of_nonneg_right hp (by positivity)).trans (le_of_eq (by ring))
  have h3 : C * (c / U + p / U ^ 2) ≤
      C * (a * (h * ((ell : ℝ) ^ (d - 1) / U)) + b * (h * ((ell : ℝ) ^ d / U ^ 2))) :=
    mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC
  have q1 : (0 : ℝ) ≤ h * ((ell : ℝ) ^ 2)⁻¹ := by positivity
  have q2 : (0 : ℝ) ≤ h * ((ell : ℝ) ^ (d - 1) / U) := by positivity
  have q3 : (0 : ℝ) ≤ h * ((ell : ℝ) ^ d / U ^ 2) := by positivity
  have e : (18 * d + C * (a + b)) * scaleErr d ell h U =
      h * (2 * d : ℕ) * (9 / (ell : ℝ) ^ 2) +
        C * (a * (h * ((ell : ℝ) ^ (d - 1) / U)) + b * (h * ((ell : ℝ) ^ d / U ^ 2))) +
        (18 * d * (h * ((ell : ℝ) ^ (d - 1) / U)) + 18 * d * (h * ((ell : ℝ) ^ d / U ^ 2)) +
          C * a * (h * ((ell : ℝ) ^ 2)⁻¹) + C * b * (h * ((ell : ℝ) ^ 2)⁻¹) +
          C * a * (h * ((ell : ℝ) ^ d / U ^ 2)) + C * b * (h * ((ell : ℝ) ^ (d - 1) / U))) := by
    unfold scaleErr
    push_cast
    ring
  rw [e]
  have : (0 : ℝ) ≤ 18 * d * (h * ((ell : ℝ) ^ (d - 1) / U)) + 18 * d * (h * ((ell : ℝ) ^ d / U ^ 2)) +
      C * a * (h * ((ell : ℝ) ^ 2)⁻¹) + C * b * (h * ((ell : ℝ) ^ 2)⁻¹) +
      C * a * (h * ((ell : ℝ) ^ d / U ^ 2)) + C * b * (h * ((ell : ℝ) ^ (d - 1) / U)) := by positivity
  linarith

/-- Lower bound on a large torus. -/
theorem tag_lower_large (d : ℕ) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h ell : ℕ), Even L → U₀ ≤ U → h ≤ L ^ d → 1 ≤ ell →
      2 * ell < L →
      U * h / 2 + eTJ (torusGraph d L) (4 / U) h - eTJ (torusGraph d L) (4 / U) 0 -
          C * scaleErr d ell h U ≤
        eTag (torusGraph d L) U h - eFree (torusGraph d L) U := by
  obtain ⟨U₀, C, hU₀, hC, hreg⟩ := tag_lower_region (2 * d)
  refine ⟨U₀, 18 * d + C * (8 * d ^ 2 * 4 ^ (d - 1) + 4 ^ d), hU₀, by positivity, ?_⟩
  intro L _ U h ell hL hU hh hell hsize
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := exists_torus_multipliers d hell hsize
  obtain ⟨T, ⟨c, hc, hgc⟩, hloc⟩ := tag_localize (stdSign _) (torusGraph d L) (torus_degLe d L) U h
    (by rw [card_site]; exact hh) g hg1 (by positivity) hg2
    (fun T x => ∃ z ∈ T, x ∈ coreBox (2 * ell) z) hg4
  have hT : T.card ≤ h := hc.1 ▸ hg3 T c.1 hgc
  have key := hreg (Site d L) (torusGraph d L) (fun x => x ∈ region (2 * ell) T)
    (fun x => ∃ z ∈ T, x ∈ coreBox (2 * ell) z) U (h * (2 * d : ℕ) * (9 / (ell : ℝ) ^ 2)) h
    (torus_degLe d L) (torus_bipartite d L hL) hU
    (fun x ⟨z, hz, hx⟩ => Finset.mem_biUnion.mpr ⟨z, hz, coreBox_subset_wideBox _ _ hx⟩)
    (fun x y hx hxy => region_sep hx hxy) ⟨c, hc, hg4 T c.1 hgc⟩ hloc
  have herr := region_err_le (hU₀.trans_le hU) hC.le (by positivity) (by positivity)
    (cutSize_region_cast_le hell hT) (card_region_cast_le hell hT)
  linarith

/-- Upper bound on a large torus. -/
theorem hub_upper_large (d : ℕ) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h ell : ℕ), Even L → U₀ ≤ U → h ≤ L ^ d → 1 ≤ ell →
      2 * ell < L →
      eHub (torusGraph d L) U (L ^ d - h) - eHub (torusGraph d L) U (L ^ d) ≤
        U * h / 2 + eTJ (torusGraph d L) (4 / U) h - eTJ (torusGraph d L) (4 / U) 0 +
          C * (scaleErr d ell h U + h / U) := by
  obtain ⟨U₁, C, hU₁, hC, hreg⟩ := hub_upper_region (2 * d)
  obtain ⟨U₂, hU₂, hhalf⟩ := free_eq_half (2 * d) (2 * d)
  refine ⟨max U₁ U₂, 18 * d + C * (8 * d ^ 2 * 4 ^ (d - 1) + 4 ^ d) + C, lt_max_of_lt_left hU₁,
    by positivity, ?_⟩
  intro L _ U h ell hL hU hh hell hsize
  have hU1 : U₁ ≤ U := (le_max_left _ _).trans hU
  have hU2 : U₂ ≤ U := (le_max_right _ _).trans hU
  have hUpos : 0 < U := hU₁.trans_le hU1
  have hdeg := torus_degLe d L
  have hbip := torus_bipartite d L hL
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := exists_torus_multipliers d hell hsize
  obtain ⟨T, ⟨η, hη, hgη⟩, hloc⟩ := tj_localize (stdSign _) (torusGraph d L) hdeg (4 / U) h
    (by rw [card_site]; exact hh) g hg1 (by positivity) hg2
    (fun T x => ∃ z ∈ T, x ∈ coreBox (2 * ell) z) hg4
  have hT : T.card ≤ h := hη ▸ hg3 T (holes η) hgη
  have key := hreg (Site d L) (torusGraph d L) (fun x => x ∈ region (2 * ell) T)
    (fun x => ∃ z ∈ T, x ∈ coreBox (2 * ell) z) U (h * (2 * d : ℕ) * (9 / (ell : ℝ) ^ 2)) h
    hdeg hbip hU1
    (fun x ⟨z, hz, hx⟩ => Finset.mem_biUnion.mpr ⟨z, hz, coreBox_subset_wideBox _ _ hx⟩)
    (fun x y hx hxy => region_sep hx hxy) ⟨η, hη, hg4 T (holes η) hgη⟩ hloc
    (hhalf _ _ U hdeg (torus_stepCover d L) hbip hU2)
    (hhalf _ _ U (subGraph_degLe _ _ hdeg) (subGraph_stepCover _ _ (torus_stepCover d L))
      (subGraph_bipartite _ _ hbip) hU2)
  rw [card_site] at key
  have herr := region_err_le hUpos hC.le (by positivity) (by positivity)
    (cutSize_region_cast_le hell hT) (card_region_cast_le hell hT)
  have q1 : 0 ≤ scaleErr d ell h U := by unfold scaleErr; positivity
  have q2 : (0 : ℝ) ≤ h / U := by positivity
  have q3 : (0 : ℝ) ≤ (18 * d + C * (8 * d ^ 2 * 4 ^ (d - 1) + 4 ^ d)) * (h / U) := by positivity
  nlinarith [mul_nonneg hC.le q1]

/-- On a small torus the extensive error of Lemma 4.1 is already good enough. -/
lemma small_err_le {d L ell h : ℕ} {U : ℝ} (hU : 0 < U) (h1 : 1 ≤ h) (hL : L ≤ 8 * ell) :
    ((L ^ d : ℕ) : ℝ) / U ^ 2 ≤ 8 ^ d * scaleErr d ell h U := by
  have h2 : ((L ^ d : ℕ) : ℝ) ≤ 8 ^ d * (ell : ℝ) ^ d := by
    calc ((L ^ d : ℕ) : ℝ) ≤ ((8 * ell) ^ d : ℕ) := by exact_mod_cast Nat.pow_le_pow_left hL d
      _ = 8 ^ d * (ell : ℝ) ^ d := by push_cast; ring
  have h3 : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have q1 : (0 : ℝ) ≤ (ell : ℝ) ^ d / U ^ 2 := by positivity
  have q2 : (0 : ℝ) ≤ ((ell : ℝ) ^ 2)⁻¹ + (ell : ℝ) ^ (d - 1) / U := by positivity
  have h4 : (ell : ℝ) ^ d / U ^ 2 ≤ scaleErr d ell h U := by
    unfold scaleErr
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) q1, mul_nonneg (zero_le_one.trans h3) q2]
  calc ((L ^ d : ℕ) : ℝ) / U ^ 2 ≤ 8 ^ d * (ell : ℝ) ^ d / U ^ 2 :=
        div_le_div_of_nonneg_right h2 (by positivity)
    _ = 8 ^ d * ((ell : ℝ) ^ d / U ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- Both bounds on a small torus. -/
theorem small_torus_bounds (d : ℕ) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h ell : ℕ), Even L → U₀ ≤ U → 1 ≤ h → h ≤ L ^ d →
      L ≤ 8 * ell →
      U * h / 2 + eTJ (torusGraph d L) (4 / U) h - eTJ (torusGraph d L) (4 / U) 0 -
          C * scaleErr d ell h U ≤
        eTag (torusGraph d L) U h - eFree (torusGraph d L) U ∧
      eHub (torusGraph d L) U (L ^ d - h) - eHub (torusGraph d L) U (L ^ d) ≤
        U * h / 2 + eTJ (torusGraph d L) (4 / U) h - eTJ (torusGraph d L) (4 / U) 0 +
          C * (scaleErr d ell h U + h / U) := by
  obtain ⟨U₁, C₁, hU₁, hC₁, htag⟩ := density_tag (2 * d)
  obtain ⟨U₂, C₂, hU₂, hC₂, hhub⟩ := density_hub (2 * d)
  refine ⟨max U₁ U₂, 2 * C₁ * 8 ^ d + 2 * C₂ * 8 ^ d + C₂, lt_max_of_lt_left hU₁, by positivity, ?_⟩
  intro L _ U h ell hL hU h1 hh hsize
  have hU1 : U₁ ≤ U := (le_max_left _ _).trans hU
  have hU2 : U₂ ≤ U := (le_max_right _ _).trans hU
  have hUpos : 0 < U := hU₁.trans_le hU1
  have hdeg := torus_degLe d L
  have hbip := torus_bipartite d L hL
  have herr := small_err_le (d := d) hUpos h1 hsize
  have a1 := (abs_le.mp (htag _ (torusGraph d L) U h hdeg hbip hU1 (by rw [card_site]; exact hh))).1
  have a2 := (abs_le.mp (htag _ (torusGraph d L) U 0 hdeg hbip hU1 (Nat.zero_le _))).2
  have a3 := (abs_le.mp (hhub _ (torusGraph d L) U h hdeg hbip hU2 (by rw [card_site]; exact hh))).2
  have a4 := (abs_le.mp (hhub _ (torusGraph d L) U 0 hdeg hbip hU2 (Nat.zero_le _))).1
  rw [eTag_zero] at a2
  rw [card_site] at a1 a2 a3 a4
  simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero, Nat.sub_zero, add_zero] at a2 a4
  rw [mul_div_assoc] at a1 a2
  have q1 : 0 ≤ scaleErr d ell h U := by unfold scaleErr; positivity
  have q2 : (0 : ℝ) ≤ h / U := by positivity
  have b1 := mul_le_mul_of_nonneg_left herr hC₁.le
  have b2 := mul_le_mul_of_nonneg_left herr hC₂.le
  have q3 : 0 ≤ C₁ * (8 ^ d * scaleErr d ell h U) := by positivity
  have q4 : 0 ≤ C₂ * (8 ^ d * scaleErr d ell h U) := by positivity
  have q5 : 0 ≤ C₂ * scaleErr d ell h U := by positivity
  have q6 : 0 ≤ C₁ * (8 ^ d * (h / U)) := by positivity
  have q7 : 0 ≤ C₂ * (8 ^ d * (h / U)) := by positivity
  constructor <;> nlinarith

end Localize

open Localize in
/-- Proposition 4.3 before the choice of the length scale. -/
theorem localized_bounds (d : Dim) : ∃ U₀ C : ℝ, 1 ≤ U₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h ell : ℕ), IsEvenTorusSize L → U₀ ≤ U → 1 ≤ h →
      h ≤ torusSites d L → 1 ≤ ell →
      let G := torusGraph d.toNat L
      let b := U * h / 2 + eTJ G (4 / U) h - eTJ G (4 / U) 0
      let e := (h : ℝ) * (((ell : ℝ) ^ 2)⁻¹ + (ell : ℝ) ^ (d.toNat - 1) / U +
        (ell : ℝ) ^ d.toNat / U ^ 2)
      b - C * e ≤ eTag G U h - eFree G U ∧
      eHub G U (torusSites d L - h) - eHub G U (torusSites d L) ≤ b + C * (e + h / U) := by
  obtain ⟨U₁, C₁, hU₁, hC₁, hsmall⟩ := small_torus_bounds d.toNat
  obtain ⟨U₂, C₂, hU₂, hC₂, hlow⟩ := tag_lower_large d.toNat
  obtain ⟨U₃, C₃, hU₃, hC₃, hupp⟩ := hub_upper_large d.toNat
  refine ⟨max 1 (max U₁ (max U₂ U₃)), C₁ + C₂ + C₃, le_max_left _ _, by positivity, ?_⟩
  intro L _ U h ell hL hU h1 hh hell
  have hU0 : 1 ≤ U := (le_max_left _ _).trans hU
  have hU' : max U₁ (max U₂ U₃) ≤ U := (le_max_right _ _).trans hU
  have hU1 : U₁ ≤ U := (le_max_left _ _).trans hU'
  have hU2 : U₂ ≤ U := ((le_max_left _ _).trans (le_max_right _ _)).trans hU'
  have hU3 : U₃ ≤ U := ((le_max_right _ _).trans (le_max_right _ _)).trans hU'
  have hUpos : 0 < U := zero_lt_one.trans_le hU0
  have q1 : 0 ≤ scaleErr d.toNat ell h U := by unfold scaleErr; positivity
  have q2 : (0 : ℝ) ≤ h / U := by positivity
  have r1 := mul_nonneg hC₁.le q1
  have r2 := mul_nonneg hC₂.le q1
  have r3 := mul_nonneg hC₃.le q1
  have r4 := mul_nonneg hC₁.le q2
  have r5 := mul_nonneg hC₂.le q2
  have r6 := mul_nonneg hC₃.le q2
  change U * h / 2 + eTJ (torusGraph d.toNat L) (4 / U) h - eTJ (torusGraph d.toNat L) (4 / U) 0 -
      (C₁ + C₂ + C₃) * scaleErr d.toNat ell h U ≤
        eTag (torusGraph d.toNat L) U h - eFree (torusGraph d.toNat L) U ∧
    eHub (torusGraph d.toNat L) U (L ^ d.toNat - h) - eHub (torusGraph d.toNat L) U (L ^ d.toNat) ≤
      U * h / 2 + eTJ (torusGraph d.toNat L) (4 / U) h - eTJ (torusGraph d.toNat L) (4 / U) 0 +
        (C₁ + C₂ + C₃) * (scaleErr d.toNat ell h U + h / U)
  by_cases hsize : L ≤ 8 * ell
  · obtain ⟨c1, c2⟩ := hsmall L U h ell hL.2 hU1 h1 hh hsize
    constructor <;> nlinarith
  · have hsize' : 2 * ell < L := by omega
    have c1 := hlow L U h ell hL.2 hU2 hh hell hsize'
    have c2 := hupp L U h ell hL.2 hU3 hh hell hsize'
    constructor <;> nlinarith

end HubbardCoexistence.Phys
