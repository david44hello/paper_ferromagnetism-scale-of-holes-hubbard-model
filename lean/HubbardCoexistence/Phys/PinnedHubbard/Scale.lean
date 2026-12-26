-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedHubbard.Assemble
public import HubbardCoexistence.Phys.PinnedHubbard.Numbers
import Mathlib

/-!
# Errors on the scale `R` and the pinned energy on the torus
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace HubbardCoexistence.Phys.Pin

open scoped BigOperators InnerProductSpace
open Compare Tensor

/-- Size of the defect mass, `U q ≤ Q / R²`. -/
lemma q_bounds {D₀ A R U n : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R) (hRU : R ≤ U)
    (hn : n * R ^ 2 ≤ A * U) :
    U * (2048 * D₀ ^ 2 * n / U ^ 2) ≤ 2048 * D₀ ^ 2 * A / R ^ 2 ∧
      2048 * D₀ ^ 2 * n / U ^ 2 ≤ 2048 * D₀ ^ 2 * A / R := by
  have hR0 : 0 < R := by linarith
  have hU0 : 0 < U := by linarith
  have h1 : n / U ≤ A / R ^ 2 := by rw [div_le_div_iff₀ hU0 (by positivity)]; exact hn
  have h2 : U * (2048 * D₀ ^ 2 * n / U ^ 2) = 2048 * D₀ ^ 2 * (n / U) := by field_simp
  have h3 : U * (2048 * D₀ ^ 2 * n / U ^ 2) ≤ 2048 * D₀ ^ 2 * A / R ^ 2 := by
    rw [h2, mul_div_assoc]; gcongr
  refine ⟨h3, ?_⟩
  have h4 : 2048 * D₀ ^ 2 * A / R ^ 2 ≤ 2048 * D₀ ^ 2 * A := by
    refine div_le_self (by positivity) (one_le_pow₀ hR)
  rw [le_div_iff₀ hR0]
  by_cases hq : 0 ≤ 2048 * D₀ ^ 2 * n / U ^ 2
  · calc 2048 * D₀ ^ 2 * n / U ^ 2 * R ≤ 2048 * D₀ ^ 2 * n / U ^ 2 * U := by gcongr
      _ = U * (2048 * D₀ ^ 2 * n / U ^ 2) := mul_comm _ _
      _ ≤ _ := h3.trans h4
  · push Not at hq
    have := mul_neg_of_neg_of_pos hq hR0
    have h5 : 0 ≤ 2048 * D₀ ^ 2 * A := by positivity
    linarith

/-- The energy error on the scale `R^{-2}`. -/
lemma ensErr_bound {Δ : ℕ} {A A' R U n cs C lam ε δ₁ : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R) (hRU : R ^ 3 ≤ U)
    (hn0 : 0 ≤ n) (hn : n * R ^ 2 ≤ A * U) (hcs : cs * R ^ 3 ≤ A' * U) (hC : 0 ≤ C) (hlam : 0 ≤ lam)
    (hδ : 0 < δ₁) :
    R ^ 2 * ensErr Δ (1 / R) U (lam / R ^ 2) (δ₁ * R / U) (U / (4 * δ₁ * R)) C n cs
        (2048 * ((Δ : ℝ) + 1) ^ 2 * n / U ^ 2) (ε + 2048 * ((Δ : ℝ) + 1) ^ 2 * n / U ^ 2) ≤
      12 * Δ * ε + 4 * δ₁ * A' +
        (12 * Δ * (A + 2 * (2048 * ((Δ : ℝ) + 1) ^ 2 * A)) + lam * (2048 * ((Δ : ℝ) + 1) ^ 2 * A) +
          2 * Δ * (2048 * ((Δ : ℝ) + 1) ^ 2 * A) / δ₁ + C * (1 + A)) / R := by
  have hR0 : 0 < R := by linarith
  have hR3 : R ≤ R ^ 3 := le_self_pow₀ hR (by norm_num)
  have hU0 : 0 < U := by linarith
  have hR2 : R ≤ R ^ 2 := le_self_pow₀ hR (by norm_num)
  obtain ⟨q1, q2⟩ := q_bounds (D₀ := (Δ : ℝ) + 1) hA hR (hR3.trans hRU) hn
  set Q : ℝ := 2048 * ((Δ : ℝ) + 1) ^ 2 * A with hQ
  set q : ℝ := 2048 * ((Δ : ℝ) + 1) ^ 2 * n / U ^ 2 with hq
  have hQ0 : 0 ≤ Q := by positivity
  have hq0 : 0 ≤ q := by positivity
  have n1 : n / U ≤ A / R := by
    rw [div_le_div_iff₀ hU0 hR0]
    exact (mul_le_mul_of_nonneg_left hR2 hn0).trans hn
  have q3 : U / 4 * q ≤ Q / R := by
    have : Q / R ^ 2 ≤ Q / R := div_le_div_of_nonneg_left hQ0 hR0 hR2
    have h0 : 0 ≤ U * q := by positivity
    linarith
  have t1 : R ^ 2 * (4 * Δ * (3 * (1 / R) ^ 2) * (n / U + U / 4 * q + (ε + q))) ≤
      12 * Δ * (A / R + Q / R + (ε + Q / R)) := by
    have e : R ^ 2 * (4 * Δ * (3 * (1 / R) ^ 2) * (n / U + U / 4 * q + (ε + q))) =
        12 * Δ * (n / U + U / 4 * q + (ε + q)) := by field_simp; ring
    rw [e]
    gcongr
  have t2 : R ^ 2 * (lam / R ^ 2 * q) ≤ lam * (Q / R) := by
    have e : R ^ 2 * (lam / R ^ 2 * q) = lam * q := by field_simp
    rw [e]; gcongr
  have t3 : R ^ 2 * (2 * (δ₁ * R / U * (2 * cs))) ≤ 4 * δ₁ * A' := by
    have e : R ^ 2 * (2 * (δ₁ * R / U * (2 * cs))) = 4 * δ₁ * (cs * R ^ 3 / U) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ hU0]; exact hcs
  have t4 : R ^ 2 * (2 * (U / (4 * δ₁ * R) * (4 * Δ) * q)) ≤ 2 * Δ * Q / δ₁ / R := by
    have e : R ^ 2 * (2 * (U / (4 * δ₁ * R) * (4 * Δ) * q)) = 2 * Δ / δ₁ * R * (U * q) := by
      field_simp
    rw [e]
    calc 2 * Δ / δ₁ * R * (U * q) ≤ 2 * Δ / δ₁ * R * (Q / R ^ 2) := by gcongr
      _ = _ := by field_simp
  have t5 : R ^ 2 * (C / U + C * n / U ^ 2) ≤ C * (1 + A) / R := by
    have a1 : R ^ 2 / U ≤ 1 / R := by
      rw [div_le_div_iff₀ hU0 hR0]; linarith [pow_succ R 2]
    have a2 : R ^ 2 * n / U ^ 2 ≤ A / R := by
      rw [div_le_div_iff₀ (by positivity) hR0]
      calc R ^ 2 * n * R = (n * R ^ 2) * R := by ring
        _ ≤ (A * U) * U := mul_le_mul hn (hR3.trans hRU) hR0.le (by positivity)
        _ = A * U ^ 2 := by ring
    have e : R ^ 2 * (C / U + C * n / U ^ 2) = C * (R ^ 2 / U + R ^ 2 * n / U ^ 2) := by ring
    rw [e]
    calc C * (R ^ 2 / U + R ^ 2 * n / U ^ 2) ≤ C * (1 / R + A / R) := by gcongr
      _ = _ := by ring
  have e : R ^ 2 * ensErr Δ (1 / R) U (lam / R ^ 2) (δ₁ * R / U) (U / (4 * δ₁ * R)) C n cs q (ε + q) =
      R ^ 2 * (4 * Δ * (3 * (1 / R) ^ 2) * (n / U + U / 4 * q + (ε + q))) +
        R ^ 2 * (lam / R ^ 2 * q) + R ^ 2 * (2 * (δ₁ * R / U * (2 * cs))) +
        R ^ 2 * (2 * (U / (4 * δ₁ * R) * (4 * Δ) * q)) + R ^ 2 * (C / U + C * n / U ^ 2) := by
    unfold ensErr; ring
  rw [e]
  have e2 : 12 * Δ * ε + 4 * δ₁ * A' + (12 * Δ * (A + 2 * Q) + lam * Q + 2 * Δ * Q / δ₁ + C * (1 + A)) / R =
      12 * Δ * (A / R + Q / R + (ε + Q / R)) + lam * (Q / R) + 4 * δ₁ * A' + 2 * Δ * Q / δ₁ / R +
        C * (1 + A) / R := by ring
  rw [e2]
  linarith

/-! ### Transport of an ensemble along an isometry -/

section Transport

variable {W : Type*} [Fintype W] [DecidableEq W] {E F : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (I : E ≃ₗᵢ[ℝ] F)

lemma qf_isom {κ : Type*} [Fintype κ] (A : κ → κ → ℝ) (u : κ → E) : qf A (fun x => I (u x)) = qf A u := by
  unfold qf
  simp only [LinearIsometryEquiv.inner_map_map]

lemma nsq_isom {κ : Type*} [Fintype κ] (u : κ → E) : nsq (fun x => I (u x)) = nsq u := by
  unfold nsq
  simp only [LinearIsometryEquiv.norm_map]

lemma vacProb_isom (x : W) (u : TJConf W → E) : vacProb x (fun η => I (u η)) = vacProb x u := by
  unfold vacProb
  simp only [LinearIsometryEquiv.norm_map]

lemma singletIn_isom (x y : W) (u : TJConf W → E) :
    singletIn x y (fun _ => True) (fun η => I (u η)) = singletIn x y (fun _ => True) u := by
  unfold singletIn
  simp only [← map_sub, LinearIsometryEquiv.norm_map]

end Transport

/-! ### The pinned energy on the torus -/

section Torus

variable {d : Dim} {L : ℕ} [NeZero L] {k : ℕ}

lemma ballSites_eq (n : ℕ) (R r : ℝ) : ballSites n R r = latticeBall n (R * r) := rfl

lemma pinRegion_eq (U r : ℝ) :
    pinRegion d L U r = (ballSites d.toNat (polaronR d U) r).image (BallTrial.toTorus L) := rfl

lemma ball_subset_cube {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hk : ρ ≤ k) : latticeBall n ρ ⊆ ctrCube n k := by
  intro x hx
  exact mem_ctrCube_of_len (by linarith [(mem_latticeBall hρ).mp hx])

lemma map_ballIn {n : ℕ} (hL : 2 * k + 1 + 2 ≤ L) {ρ : ℝ} (hρ : 0 < ρ) (hk : ρ ≤ k) :
    (ballIn n k ρ).map (inlEmb (cubeSplit hL)) = (latticeBall n ρ).image (BallTrial.toTorus L) := by
  ext z
  rw [Finset.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1, (Finset.mem_filter.mp hx).2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, ball_subset_cube hρ hk hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

lemma card_ballIn {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hk : ρ ≤ k) :
    (ballIn n k ρ).card = (latticeBall n ρ).card := by
  refine Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun x _ y _ h => Subtype.ext h) fun x hx => ?_
  exact ⟨⟨x, ball_subset_cube hρ hk hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

/-- Upper bound for the pinned ground energy on the torus. -/
theorem pinned_upper (d : Dim) (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (L : ℕ) [NeZero L] (U l : ℝ) (k : ℕ), IsEvenTorusSize L → 0 < U →
      R₀ ≤ polaronR d U → 2 * k + 1 + 2 ≤ L → polaronR d U * r ≤ k →
      eFree (torusGraph d.toNat L) U = torusE d L U 0 ∧
      polaronR d U ^ 2 * (groundEnergy (hubbardOp (torusGraph d.toNat L) U +
          ((-l : ℝ) : ℂ) • deficitOp (pinRegion d L U r))
            (electronSector (Site d.toNat L × Fin 2) (torusSites d L - 1)) -
          (torusE d L U 0 + U / 2 - l - 2 * d.toNat)) ≤ dropletEnergy d.toNat r + ε ∧
      1 / R₀ * polaronR d U ≤ (latticeBall d.toNat (polaronR d U * r)).card := by
  obtain ⟨U₁, C, hU₁, hC, htrial⟩ := pinned_trial (2 * d.toNat) (2 * d.toNat)
  obtain ⟨U₂, hU₂, hhalf⟩ := free_eq_half (2 * d.toNat) (2 * d.toNat)
  obtain ⟨R₁, hR₁, hball⟩ := ball_numbers d r ε C hr hε hC
  obtain ⟨R₂, hR₂, hlarge⟩ := large_U_of_large_R d (max U₁ U₂)
  refine ⟨max R₁ R₂, le_max_of_le_left hR₁, fun L _ U l k hL hU hR hkL hRk => ?_⟩
  have hUl := hlarge U hU ((le_max_right _ _).trans hR)
  have hRR1 : R₁ ≤ polaronR d U := (le_max_left _ _).trans hR
  obtain ⟨v, hv, hv1, hen, hcard⟩ := hball U hU hRR1
  set R := polaronR d U with hRdef
  have hR0 : 0 < R := by linarith
  set S := ballSites d.toNat R r with hS
  have hSk : S ⊆ latBox (fun _ => -(k : ℤ)) fun _ => 2 * k + 1 :=
    ball_subset_cube (by positivity) hRk
  have hdeg := torus_degLe d.toNat L
  have hbip := torus_bipartite d.toNat L hL.2
  have hstep := torus_stepCover d.toNat L
  have hfree : eFree (torusGraph d.toNat L) U = torusE d L U 0 := by
    rw [hhalf _ _ U hdeg hstep hbip ((le_max_right _ _).trans hUl), torusE_eq, Phys.card_site]
    rfl
  refine ⟨hfree, ?_, ?_⟩
  · have n₁ : ∑ a, BallTrial.onRegion hkL hSk v a ^ 2 = 1 :=
      (BallTrial.sum_onRegion hkL hSk fun x => v x ^ 2).trans hv1
    have e₁ := BallTrial.hop_onRegion hkL hSk hv hv1
    obtain ⟨c1, c2⟩ := BallTrial.eTJ_one_le
      (subGraph (torusGraph d.toNat L) (BallTrial.InRegion L S)) 0 _ n₁
    rw [e₁] at c2
    have h1 := htrial (Site d.toNat L) (torusGraph d.toNat L) (BallTrial.InRegion L S)
      (pinRegion d L U r) U l hdeg hbip hstep ((le_max_left _ _).trans hUl) (fun x => Iff.rfl) c1
    have h2 : groundEnergy (hubbardOp (torusGraph d.toNat L) U +
        ((-l : ℝ) : ℂ) • deficitOp (pinRegion d L U r))
          (electronSector (Site d.toNat L × Fin 2) (torusSites d L - 1)) =
        bot (pinMat (stdSign (Site d.toNat L × Fin 2)) (torusGraph d.toNat L) U l (pinRegion d L U r))
          (fun S => S.card = Fintype.card (Site d.toNat L) - 1) := by
      rw [groundEnergy_pinned, Phys.card_site]
      rfl
    rw [h2]
    rw [BallTrial.exMax_region hkL hSk, hfree] at h1
    have h3 : (cutSize (torusGraph d.toNat L) (BallTrial.InRegion L S) : ℝ) ≤ 2 * latBoundary S := by
      exact_mod_cast BallTrial.cutSize_region_le (L := L) S
    have h4 : (Fintype.card {x // BallTrial.InRegion L S x} : ℝ) = S.card := by
      rw [← Fintype.card_congr (BallTrial.regionEquiv hkL hSk), Fintype.card_coe]
    rw [h4] at h1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hen
    have h5 : C * ((cutSize (torusGraph d.toNat L) (BallTrial.InRegion L S) : ℝ) / U + S.card / U ^ 2) ≤
        C * (2 * latBoundary S / U + S.card / U ^ 2) := by gcongr
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hR0.le) hcard
    exact one_div_le_one_div_of_le (by linarith) (le_max_left _ _)

end Torus

end HubbardCoexistence.Phys.Pin
