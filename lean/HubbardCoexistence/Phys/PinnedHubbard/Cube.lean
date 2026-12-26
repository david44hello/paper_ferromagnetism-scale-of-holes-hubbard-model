-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedHubbard.Scale
import Mathlib

/-!
# Sizes and energies of the centred cube on the scale `R`
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace HubbardCoexistence.Phys.Pin

open scoped BigOperators InnerProductSpace
open Compare Tensor

/-- The volume of the cube is at most a multiple of `U / R²`. -/
lemma cube_volume (d : Dim) {U : ℝ} (hU : 0 < U) (hR1 : 1 ≤ polaronR d U) {M : ℝ} (hM : 1 ≤ M) {k : ℕ}
    (hk : (k : ℝ) ≤ M * polaronR d U) :
    (Fintype.card (Cube d.toNat k) : ℝ) * polaronR d U ^ 2 ≤ (3 * M) ^ d.toNat / 4 * U := by
  have hUeq := U_eq d hU
  set R := polaronR d U
  have hR0 : 0 < R := by linarith
  have h1 : ((2 * k + 1 : ℕ) : ℝ) ≤ 3 * M * R := by
    have a1 : 1 * 1 ≤ M * R := mul_le_mul hM hR1 zero_le_one (by linarith)
    push_cast; linarith
  have h2 : (Fintype.card (Cube d.toNat k) : ℝ) ≤ (3 * M) ^ d.toNat * R ^ d.toNat := by
    rw [card_cube, ← mul_pow, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
  calc (Fintype.card (Cube d.toNat k) : ℝ) * R ^ 2 ≤ (3 * M) ^ d.toNat * R ^ d.toNat * R ^ 2 := by gcongr
    _ = (3 * M) ^ d.toNat / 4 * (4 * R ^ (d.toNat + 2)) := by rw [pow_add]; ring
    _ = (3 * M) ^ d.toNat / 4 * U := by rw [← hUeq]

/-- The boundary of the cube is smaller than its volume by a factor `R`. -/
lemma cube_boundary {d L k : ℕ} [NeZero L] (hL : 2 * k + 1 + 2 ≤ L) {R A U : ℝ} (hR : 0 < R)
    (hRk : R ≤ k) (hn : (Fintype.card (Cube d k) : ℝ) * R ^ 2 ≤ A * U) :
    (cutSize (torusGraph d L) (InW (cubeSplit (d := d) hL)) : ℝ) * R ^ 3 ≤ 4 * d * A * U := by
  have h1 : (cutSize (torusGraph d L) (InW (cubeSplit (d := d) hL)) : ℝ) ≤ 2 * latBoundary (ctrCube d k) := by
    exact_mod_cast cutSize_cube_le (d := d) hL
  have h2 := boundary_cube_le d k
  set n : ℝ := (Fintype.card (Cube d k) : ℝ) with hndef
  have hncast : n = ((2 * k + 1 : ℕ) : ℝ) ^ d := by rw [hndef, card_cube, Nat.cast_pow]
  rw [← hncast] at h2
  have h3 : R ≤ ((2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h4 : (latBoundary (ctrCube d k) : ℝ) * R ≤ 2 * d * n := by
    refine le_trans ?_ h2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
  calc (cutSize (torusGraph d L) (InW (cubeSplit (d := d) hL)) : ℝ) * R ^ 3
      ≤ 2 * latBoundary (ctrCube d k) * R ^ 3 := by gcongr
    _ = 2 * (latBoundary (ctrCube d k) * R) * R ^ 2 := by ring
    _ ≤ 2 * (2 * d * n) * R ^ 2 := by gcongr
    _ = 4 * d * (n * R ^ 2) := by ring
    _ ≤ 4 * d * (A * U) := by gcongr
    _ = 4 * d * A * U := by ring

/-- The half-filled energy of the torus is at most the sum of those of the cube and its complement. -/
theorem cube_split (d : Dim) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (k : ℕ), IsEvenTorusSize L → U₀ ≤ U → 2 * k + 1 + 2 ≤ L →
      torusE d L U 0 ≤ eFree (subGraph (torusGraph d.toNat L) fun a =>
        ¬BallTrial.InRegion L (ctrCube d.toNat k) a) U +
          eTJ (regionGraph (ctrCube d.toNat k)) (4 / U) 0 +
          C * Fintype.card (Cube d.toNat k) / U ^ 2 := by
  obtain ⟨U₃, C₃, hU₃, hC₃, hdens⟩ := density_hub (2 * d.toNat)
  obtain ⟨U₅, hU₅, hhalf⟩ := free_eq_half (2 * d.toNat) (2 * d.toNat)
  refine ⟨max U₃ U₅, C₃, lt_max_of_lt_left hU₃, hC₃, fun L _ U k hL hU hLsize => ?_⟩
  have uU₃ : U₃ ≤ U := (le_max_left _ _).trans hU
  have uU₅ : U₅ ≤ U := (le_max_right _ _).trans hU
  have hdeg := torus_degLe d.toNat L
  have hbip := torus_bipartite d.toNat L hL.2
  have h₁ := cubeSplit_adj_inl (d := d.toNat) hLsize
  have hdeg₁ : DegLe (regionGraph (ctrCube d.toNat k)) (2 * d.toNat) := induced_degLe _ h₁ hdeg
  have hbip₁ : Bipartite (regionGraph (ctrCube d.toNat k)) := induced_bipartite _ h₁ hbip
  have b1 := hub_split_upper (torusGraph d.toNat L) (BallTrial.InRegion L (ctrCube d.toNat k)) U
    (Fintype.card {x // BallTrial.InRegion L (ctrCube d.toNat k) x})
    (Fintype.card {x // ¬BallTrial.InRegion L (ctrCube d.toNat k) x}) (by omega) (by omega)
  rw [Localize.card_split] at b1
  have b2 : torusE d L U 0 = eHub (torusGraph d.toNat L) U (Fintype.card (Site d.toNat L)) := by
    rw [torusE_eq, Phys.card_site]; rfl
  have b3 := hhalf _ (subGraph (torusGraph d.toNat L) fun a =>
      ¬BallTrial.InRegion L (ctrCube d.toNat k) a) U (subGraph_degLe _ _ hdeg)
    (subGraph_stepCover _ _ (torus_stepCover d.toNat L)) (subGraph_bipartite _ _ hbip) uU₅
  have b4 := eHub_congr (BallTrial.regionEquiv hLsize (Finset.Subset.refl (ctrCube d.toNat k)))
    (regionGraph (ctrCube d.toNat k))
    (subGraph (torusGraph d.toNat L) (BallTrial.InRegion L (ctrCube d.toNat k)))
    (fun x y => (BallTrial.regionEquiv_adj hLsize (Finset.Subset.refl _) x y).symm) U
    (Fintype.card {x // BallTrial.InRegion L (ctrCube d.toNat k) x})
  have b5 := (abs_le.mp (hdens _ (regionGraph (ctrCube d.toNat k)) U 0 hdeg₁ hbip₁ uU₃
    (Nat.zero_le _))).2
  have b6 : Fintype.card {x // BallTrial.InRegion L (ctrCube d.toNat k) x} =
      Fintype.card (Cube d.toNat k) :=
    (Fintype.card_congr
      (BallTrial.regionEquiv hLsize (Finset.Subset.refl (ctrCube d.toNat k)))).symm
  rw [← b4, b6, ← b3, ← b2] at b1
  simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero, add_zero, Nat.sub_zero] at b5
  have b7 : C₃ * (Fintype.card (Cube d.toNat k) / U ^ 2) = C₃ * Fintype.card (Cube d.toNat k) / U ^ 2 := by
    ring
  rw [← b7]
  linarith

/-- The vacancy of a pinned ground vector sits in the pinned set. -/
lemma pinned_mass (d : Dim) {L : ℕ} [NeZero L] {U lam ε₂ C₁ : ℝ} {ψ : Fock (Site d.toNat L × Fin 2)}
    {D : Finset (Site d.toNat L)} (hR : 0 < polaronR d U) (hlam : 0 < lam)
    (hψs : ψ ∈ electronSector (Site d.toNat L × Fin 2) (torusSites d L - 1)) (hψ1 : ‖ψ‖ = 1)
    (hlow : -ε₂ < polaronR d U ^ 2 * torusX d L U 1 - C₁)
    (hup : polaronR d U ^ 2 * (expect (hubbardOp (torusGraph d.toNat L) U +
      ((-(lam / polaronR d U ^ 2) : ℝ) : ℂ) • deficitOp D) ψ -
        (torusE d L U 0 + U / 2 - lam / polaronR d U ^ 2 - 2 * d.toNat)) ≤ C₁ + ε₂) :
    1 - 2 * ε₂ / lam ≤ expect (deficitOp D) ψ := by
  set R := polaronR d U
  have hR2pos : 0 < R ^ 2 := by positivity
  set l := lam / R ^ 2 with hl
  set qn := expect (deficitOp D) ψ with hqn
  set E₀ := torusE d L U 0
  have b2 : torusE d L U 1 ≤ expect (hubbardOp (torusGraph d.toNat L) U) ψ := by
    unfold torusE hubbardEnergy groundEnergy
    refine csInf_le ?_ ⟨ψ, hψs, hψ1, rfl⟩
    refine ⟨bot (hubMat (stdSign (Site d.toNat L × Fin 2)) (torusGraph d.toNat L) U) fun _ => True, ?_⟩
    rintro x ⟨χ, -, hχ, rfl⟩
    have c1 := expect_pinned (torusGraph d.toNat L) U 0 ∅ χ
    have c2 := bot_mul_nsq_le (hubMat (stdSign (Site d.toNat L × Fin 2)) (torusGraph d.toNat L) U)
      (fun _ => True) (ψ := fun S => χ S) fun S hS => absurd trivial hS
    rw [nsq_fock, hχ] at c2
    have c3 : hubbardOp (torusGraph d.toNat L) U + ((0 : ℝ) : ℂ) • deficitOp ∅ =
        hubbardOp (torusGraph d.toNat L) U := by simp
    rw [c3] at c1
    unfold enF at c1
    simp only [zero_mul, Finset.sum_const_zero, add_zero] at c1
    change _ ≤ expect _ χ
    rw [c1]; linarith
  have b3 : expect (hubbardOp (torusGraph d.toNat L) U + ((-l : ℝ) : ℂ) • deficitOp D) ψ =
      expect (hubbardOp (torusGraph d.toNat L) U) ψ - l * qn := by
    rw [hqn]
    unfold expect
    rw [LinearMap.add_apply, inner_add_right, LinearMap.smul_apply, inner_smul_right, Complex.add_re,
      Complex.re_ofReal_mul]
    ring
  rw [b3] at hup
  have b4 : torusX d L U 1 = torusE d L U 1 - E₀ - (U / 2 - 2 * d.toNat) := by
    unfold torusX excessX; rw [← dim_cast]; push_cast; ring
  rw [b4] at hlow
  have b5 : R ^ 2 * (l * (1 - qn)) ≤ 2 * ε₂ := by
    have c1 : l * (1 - qn) ≤ (expect (hubbardOp (torusGraph d.toNat L) U) ψ - l * qn -
        (E₀ + U / 2 - l - 2 * d.toNat)) - (torusE d L U 1 - E₀ - (U / 2 - 2 * d.toNat)) := by linarith
    have c2 := mul_le_mul_of_nonneg_left c1 hR2pos.le
    rw [mul_sub] at c2
    linarith
  have b6 : R ^ 2 * (l * (1 - qn)) = lam * (1 - qn) := by rw [hl]; field_simp
  rw [b6] at b5
  have b7 : 1 - qn ≤ 2 * ε₂ / lam := by rw [le_div_iff₀ hlam]; linarith
  linarith

/-! ### The errors for large `R` -/

/-- The closeness of the ensemble for large `R`. -/
lemma close_error {Δ A Q R U n τ ε q : ℝ} (hΔ : 0 ≤ Δ) (hA : 0 ≤ A) (hR : 1 ≤ R)
    (hU : 0 < U) (hn0 : 0 ≤ n) (hn : n * R ^ 2 ≤ A * U) (hq : q ≤ Q / R) (hε : ε ≤ τ ^ 2 / 24)
    (hτ : 0 < τ) (hbig : 24 * (3 * Q + (4 * Δ * A) ^ 2) / τ ^ 2 ≤ R) :
    3 * (2 * q + (ε + q) + (4 * Δ * n / U) ^ 2) ≤ (τ / 2) ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hRsq : R ≤ R ^ 2 := le_self_pow₀ hR (by norm_num)
  have hnU : n / U ≤ A / R := by
    rw [div_le_div_iff₀ hU hR0]
    exact (mul_le_mul_of_nonneg_left hRsq hn0).trans hn
  have b1 : (4 * Δ * n / U) ^ 2 ≤ (4 * Δ * A) ^ 2 / R := by
    have c1 : 4 * Δ * n / U ≤ 4 * Δ * A / R := by
      rw [mul_div_assoc, mul_div_assoc]; gcongr
    calc (4 * Δ * n / U) ^ 2 ≤ (4 * Δ * A / R) ^ 2 := pow_le_pow_left₀ (by positivity) c1 2
      _ = (4 * Δ * A) ^ 2 / R ^ 2 := by rw [div_pow]
      _ ≤ (4 * Δ * A) ^ 2 / R := div_le_div_of_nonneg_left (by positivity) hR0 hRsq
  have b2 : (3 * Q + (4 * Δ * A) ^ 2) / R ≤ τ ^ 2 / 24 := by
    rw [div_le_iff₀ hR0]
    rw [div_le_iff₀ (by positivity)] at hbig
    linarith
  have b3 : (3 * Q + (4 * Δ * A) ^ 2) / R = 3 * (Q / R) + (4 * Δ * A) ^ 2 / R := by ring
  rw [b3] at b2
  have b4 : (τ / 2) ^ 2 = τ ^ 2 / 4 := by ring
  rw [b4]
  linarith [sq_nonneg τ]

/-- The energy of the ensemble for large `R`. -/
lemma energy_error {Δ A A' B C₁ C₃ R U n ε ε₂ δ δ₁ F₀ dn er Y : ℝ} (hΔ : 0 ≤ Δ) (hA' : 0 ≤ A')
    (hA : 0 ≤ A) (hC₃ : 0 < C₃) (hR : 1 ≤ R) (hRU : R ≤ U) (hn : n * R ^ 2 ≤ A * U) (hδ : 0 < δ)
    (hε : ε ≤ δ / (400 * (Δ + 1))) (hε₂ : ε₂ ≤ δ / 4) (hδ₁ : δ₁ = δ / (128 * (A' + 1)))
    (hB : 32 * B / δ ≤ R) (hC : 8 * C₃ * A / δ ≤ R)
    (hY : Y = F₀ + C₃ * n / U ^ 2 - dn + (C₁ + ε₂) / R ^ 2)
    (her : R ^ 2 * er ≤ 12 * Δ * ε + 4 * δ₁ * A' + B / R) :
    R ^ 2 * (Y + 4 * er - F₀ + dn) ≤ C₁ + δ := by
  have hR0 : 0 < R := by linarith
  have hU : 0 < U := by linarith
  have b1 : R ^ 2 * (Y + 4 * er - F₀ + dn) =
      R ^ 2 * (C₃ * n / U ^ 2) + (C₁ + ε₂) + 4 * (R ^ 2 * er) := by
    rw [hY]; field_simp; ring
  have b2 : R ^ 2 * (C₃ * n / U ^ 2) ≤ δ / 8 := by
    have c1 : R ^ 2 * (C₃ * n / U ^ 2) = C₃ * (n * R ^ 2) / U ^ 2 := by ring
    have c2 : C₃ * (n * R ^ 2) / U ^ 2 ≤ C₃ * (A * U) / U ^ 2 := by gcongr
    have c3 : C₃ * (A * U) / U ^ 2 = C₃ * A / U := by field_simp
    have c4 : C₃ * A / U ≤ C₃ * A / R := div_le_div_of_nonneg_left (by positivity) hR0 hRU
    have c5 : C₃ * A / R ≤ δ / 8 := by
      rw [div_le_iff₀ hR0]; rw [div_le_iff₀ hδ] at hC; linarith
    linarith
  have b3 : 12 * Δ * ε ≤ δ / 32 := by
    calc 12 * Δ * ε ≤ 12 * Δ * (δ / (400 * (Δ + 1))) := by gcongr
      _ ≤ δ / 32 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have b4 : 4 * δ₁ * A' ≤ δ / 32 := by
    rw [hδ₁]
    have : 4 * (δ / (128 * (A' + 1))) * A' = δ / 32 * (A' / (A' + 1)) := by field_simp; ring
    rw [this]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]; linarith
  have b5 : B / R ≤ δ / 32 := by
    rw [div_le_iff₀ hR0]; rw [div_le_iff₀ hδ] at hB; linarith
  rw [b1]
  linarith

/-- The target energy is at most one for large `R`. -/
lemma target_le_one {A C₁ C₃ R U n ε₂ F₀ dn : ℝ} (hA : 0 ≤ A) (hC₃ : 0 < C₃) (hR : 1 ≤ R) (hRU : R ≤ U)
    (hn0 : 0 ≤ n) (hn : n * R ^ 2 ≤ A * U) (hF : F₀ ≤ 0) (hdn : 0 ≤ dn) (h1 : 2 * C₃ * A ≤ R)
    (h2 : 2 * |C₁ + ε₂| ≤ R) :
    C₃ * n / U ^ 2 ≤ 1 / 2 ∧ (C₁ + ε₂) / R ^ 2 ≤ 1 / 2 ∧
      F₀ + C₃ * n / U ^ 2 - dn + (C₁ + ε₂) / R ^ 2 ≤ 1 := by
  have hR0 : 0 < R := by linarith
  have hU : 0 < U := by linarith
  have hRsq : R ≤ R ^ 2 := le_self_pow₀ hR (by norm_num)
  have hnU : n / U ≤ A / R := by
    rw [div_le_div_iff₀ hU hR0]
    exact (mul_le_mul_of_nonneg_left hRsq hn0).trans hn
  have a1 : C₃ * n / U ^ 2 ≤ 1 / 2 := by
    have b1 : C₃ * n / U ^ 2 = C₃ * (n / U) / U := by field_simp
    rw [b1, div_le_iff₀ hU]
    have b2 : C₃ * (n / U) ≤ C₃ * (A / R) := by gcongr
    have b3 : C₃ * (A / R) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hR0]; linarith
    linarith
  have a2 : (C₁ + ε₂) / R ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [le_abs_self (C₁ + ε₂)]
  exact ⟨a1, a2, by linarith⟩

/-- The auxiliary conditions on the coupling for large `U`. -/
lemma coupling_conditions {Δ A C R U n δ₁ : ℝ} (hR : 1 ≤ R) (hR3U : R ^ 3 ≤ U)
    (hn0 : 0 ≤ n) (hn : n * R ^ 2 ≤ A * U) (hC : 0 ≤ C) (h1 : 1024 * (Δ + 1) ^ 2 * A ≤ U)
    (h2 : 4 * (2 * C + 3 * Δ) ≤ U) (hδ₁ : 0 < δ₁) (h3 : 2 * δ₁ ≤ R) :
    1024 * (Δ + 1) ^ 2 * n ≤ U ^ 2 ∧ 2 * (C / U) + 3 * Δ ≤ 5 * U / 8 ∧
      1 / 2 ≤ U / (4 * δ₁ * R) ∧ 1 ≤ 4 * (δ₁ * R / U) * (U / (4 * δ₁ * R)) := by
  have hR0 : 0 < R := by linarith
  have hU1 : 1 ≤ U := (one_le_pow₀ hR).trans hR3U
  have hU : 0 < U := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have b1 : n ≤ A * U := by
      have : n * 1 ≤ n * R ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hR) hn0
      linarith
    calc 1024 * (Δ + 1) ^ 2 * n ≤ 1024 * (Δ + 1) ^ 2 * (A * U) := by gcongr
      _ = 1024 * (Δ + 1) ^ 2 * A * U := by ring
      _ ≤ U * U := by gcongr
      _ = U ^ 2 := by ring
  · have : C / U ≤ C := div_le_self hC hU1
    linarith
  · rw [le_div_iff₀ (by positivity)]
    have b1 : 2 * δ₁ * R ≤ R * R := by gcongr
    have b2 : R * R ≤ R ^ 3 := by
      have : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
      linarith [sq R]
    linarith
  · have : 4 * (δ₁ * R / U) * (U / (4 * δ₁ * R)) = 1 := by field_simp
    rw [this]

end HubbardCoexistence.Phys.Pin
