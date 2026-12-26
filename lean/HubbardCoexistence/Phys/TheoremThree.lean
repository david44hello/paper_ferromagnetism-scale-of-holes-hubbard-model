-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.TheoremTwo
public import HubbardCoexistence.Phys.OneHoleBox
public import HubbardCoexistence.Phys.BindingGap
public import HubbardCoexistence.Phys.BallModes
public import HubbardCoexistence.Phys.BallTrial
public import HubbardCoexistence.Phys.TorusBox
import HubbardCoexistence.Phys.Scales
import Mathlib

/-!
# Theorem 1.3, energies: one-hole asymptotics, two-hole binding and the charge gap
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open HubbardCoexistence.Proofs
open scoped BigOperators
open MeasureTheory

/-! ### The scale `R` -/

lemma dim_cast (d : Dim) : (d.toNat : ℝ) = d.toReal := by
  cases d <;> norm_num [Dim.toNat, Dim.toReal]

lemma dim_two_le (d : Dim) : 2 ≤ d.toNat := by cases d <;> simp [Dim.toNat]

/-- `J = R^{-(d+2)}`. -/
lemma exchangeJ_eq_inv_pow (d : Dim) {U : ℝ} (hU : 0 < U) :
    4 / U = (polaronR d U ^ (d.toNat + 2))⁻¹ := by
  have hJ : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have h := exchangeJ_mul_polaronR_pow_d_add_two d hU
  have e : polaronR d U ^ (d.toReal + 2) = polaronR d U ^ (d.toNat + 2) := by
    rw [← Real.rpow_natCast]; congr 1; push_cast; rw [dim_cast]
  rw [e] at h
  exact eq_inv_of_mul_eq_one_left h

lemma rpow_neg_two {R : ℝ} (hR : 0 < R) : R ^ (-(2 : ℝ)) = (R ^ 2)⁻¹ := by
  rw [Real.rpow_neg hR.le]; norm_num

/-- `R` large forces `U` large. -/
lemma large_U_of_large_R (d : Dim) (U₀ : ℝ) : ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ U : ℝ, 0 < U → R₀ ≤ polaronR d U → U₀ ≤ U := by
  refine ⟨max 1 U₀, le_max_left _ _, fun U hU hR => ?_⟩
  have h1 : 1 ≤ polaronR d U := (le_max_left _ _).trans hR
  have hinv := exchangeJ_eq_inv_pow d hU
  have hUeq : U = 4 * polaronR d U ^ (d.toNat + 2) := by
    have hp : 0 < polaronR d U ^ (d.toNat + 2) := by positivity
    field_simp at hinv
    linarith
  have h2 : polaronR d U ≤ polaronR d U ^ (d.toNat + 2) := le_self_pow₀ h1 (by omega)
  have h3 : U₀ ≤ polaronR d U := (le_max_right _ _).trans hR
  nlinarith

/-- `X_h` and `Y_h` agree to order `o(R^{-2})` for bounded `h`. -/
lemma compare_small (d : Dim) (ε : ℝ) (hε : 0 < ε) : ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
      1 ≤ h → h ≤ torusSites d L →
      |polaronR d U ^ 2 * torusX d L U h - polaronR d U ^ 2 * torusY d L U h| ≤ ε * h := by
  obtain ⟨U₁, C, hU₁, hC, hcmp⟩ := uniform_comparison d
  obtain ⟨U₂, hU₂, hdom⟩ := sec_5_error_dominance_over_R d (ε / C) (by positivity)
  obtain ⟨R₀, hR₀, hlarge⟩ := large_U_of_large_R d (max U₁ U₂)
  refine ⟨R₀, hR₀, fun L _ U h hL hU hR hh1 hhN => ?_⟩
  have hUl := hlarge U hU hR
  have hRpos : 0 < polaronR d U := by linarith
  have h1 := hcmp L U h hL ((le_max_left _ _).trans hUl) hh1 hhN
  have h2 := hdom U ((le_max_right _ _).trans hUl)
  rw [rpow_neg_two hRpos] at h2
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < polaronR d U ^ 2)]
  calc polaronR d U ^ 2 * |torusX d L U h - torusY d L U h|
      ≤ polaronR d U ^ 2 * (C * h * (ε / C * (polaronR d U ^ 2)⁻¹)) := by
        gcongr; exact h1.trans (by gcongr)
    _ = ε * h := by field_simp

lemma torusY_eq (d : Dim) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L) (U : ℝ) (h : ℕ)
    (hh : h ≤ torusSites d L) :
    torusY d L U h = eTJ (torusGraph d.toNat L) (4 / U) h - eTJ (torusGraph d.toNat L) (4 / U) 0 +
      2 * d.toNat * h := by
  unfold torusY excessY
  rw [torusF_eq d L hL U h hh, torusF_eq d L hL U 0 (Nat.zero_le _), dim_cast]

lemma two_le_sites (d : Dim) {L : ℕ} (hL : IsEvenTorusSize L) : 2 ≤ torusSites d L := by
  have h4 := hL.1
  calc 2 ≤ L := by omega
    _ ≤ L ^ d.toNat := Nat.le_self_pow (by have := dim_two_le d; omega) L

/-! ### Lower bound for one hole -/

lemma one_hole_lower (d : Dim) (hFK : FaberKrahn d.toNat) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ M₀ : ℝ, 1 ≤ R₀ ∧ 0 < M₀ ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
      M₀ * polaronR d U ≤ L →
      ballConst d.toNat (exchangeDensity d.toNat) - ε ≤ polaronR d U ^ 2 * torusY d L U 1 := by
  obtain ⟨C, hC, hbox⟩ := one_hole_torus_box d.toNat (dim_two_le d)
  obtain ⟨M, hM⟩ := exists_nat_gt (max 4 (3 * C / ε))
  have hM4 : (4 : ℝ) < M := (le_max_left _ _).trans_lt hM
  have hMC : 3 * C / ε < M := (le_max_right _ _).trans_lt hM
  obtain ⟨R₁, hR₁, hlow⟩ := one_hole_box d.toNat (dim_two_le d) hFK (M + 1) (ε / 3) (by positivity)
  refine ⟨max (max 1 R₁) (3 * C * (M + 1) ^ (d.toNat - 1) / ε), M + 3,
    (le_max_left _ _).trans (le_max_left _ _), by positivity, fun L _ U hL hU hR hLR => ?_⟩
  set R := polaronR d U with hRdef
  have hR1 : 1 ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hRR : R₁ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hRC : 3 * C * (M + 1) ^ (d.toNat - 1) / ε ≤ R := (le_max_right _ _).trans hR
  have hRpos : 0 < R := by linarith
  set m : ℕ := ⌈(M : ℝ) * R⌉₊ with hm
  have hm1 : (M : ℝ) * R ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < M * R + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmM : (m : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * R := by push_cast; nlinarith
  have hRm : R ≤ m := by nlinarith
  have h4m : 4 ≤ m := by
    have : (4 : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have hmL : m + 2 ≤ L := by
    have : (m : ℝ) + 2 ≤ L := by nlinarith
    exact_mod_cast this
  have hJ := exchangeJ_eq_inv_pow d hU
  have hJ0 : 0 ≤ 4 / U := by positivity
  have h1 := hbox L (4 / U) m (by have := hL.1; omega) hL.2 hJ0 h4m hmL
  have h2 := hlow R m hRR hRm hmM
  rw [torusY_eq d L hL U 1 (by have := two_le_sites d hL; omega)]
  rw [← hRdef] at hJ
  rw [hJ] at h1 ⊢
  have hmpos : (0 : ℝ) < m := by linarith
  have e1 : R ^ 2 * (C / (m : ℝ) ^ 2) ≤ ε / 3 := by
    have hq : R ^ 2 * (M : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith [mul_comm R (M : ℝ)]) 2
    have hMsq : 3 * C ≤ ε * (M : ℝ) ^ 2 := by
      have h3 : 3 * C < ε * M := by rw [div_lt_iff₀ hε] at hMC; linarith
      nlinarith
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg R]
  have e2 : R ^ 2 * (C * (R ^ (d.toNat + 2))⁻¹ * (m : ℝ) ^ (d.toNat - 1)) ≤ ε / 3 := by
    have hp : (m : ℝ) ^ (d.toNat - 1) ≤ ((M : ℝ) + 1) ^ (d.toNat - 1) * R ^ (d.toNat - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hmpos.le (by push_cast at hmM; exact hmM) _
    have hsplit : R ^ (d.toNat + 2) = R ^ 2 * (R ^ (d.toNat - 1) * R) := by
      rw [← pow_succ, ← pow_add]; congr 1; have := dim_two_le d; omega
    calc R ^ 2 * (C * (R ^ (d.toNat + 2))⁻¹ * (m : ℝ) ^ (d.toNat - 1))
        ≤ R ^ 2 * (C * (R ^ (d.toNat + 2))⁻¹ *
            (((M : ℝ) + 1) ^ (d.toNat - 1) * R ^ (d.toNat - 1))) := by gcongr
      _ = C * ((M : ℝ) + 1) ^ (d.toNat - 1) / R := by rw [hsplit]; field_simp
      _ ≤ ε / 3 := by
        rw [div_le_iff₀ hRpos]
        rw [div_le_iff₀ hε] at hRC
        linarith
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ R ^ 2)
  have h4 : R ^ 2 * (openExcess (latBox (0 : Fin d.toNat → ℤ) fun _ => m) (R ^ (d.toNat + 2))⁻¹ -
      C / (m : ℝ) ^ 2 - C * (R ^ (d.toNat + 2))⁻¹ * (m : ℝ) ^ (d.toNat - 1)) =
      R ^ 2 * openExcess (latBox (0 : Fin d.toNat → ℤ) fun _ => m) (R ^ (d.toNat + 2))⁻¹ -
        R ^ 2 * (C / (m : ℝ) ^ 2) -
        R ^ 2 * (C * (R ^ (d.toNat + 2))⁻¹ * (m : ℝ) ^ (d.toNat - 1)) := by ring
  rw [h4] at h3
  simp only [Nat.cast_one, mul_one]
  linarith

/-! ### Upper bounds from polarized balls -/

lemma ballSites_subset (d : ℕ) (R r : ℝ) :
    ballSites d R r ⊆ latBox (fun _ => -⌈R * r⌉) fun _ => (2 * ⌈R * r⌉ + 1).toNat := by
  intro x hx
  unfold ballSites at hx
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
  unfold latBox
  rw [Fintype.mem_piFinset]
  intro j
  have := Finset.mem_Icc.mp (hx.1 j)
  rw [Finset.mem_Ico]
  dsimp only at this ⊢
  omega

set_option maxHeartbeats 1000000 in
lemma ball_upper (d : Dim) (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ R₀ M₀ : ℝ, 1 ≤ R₀ ∧ 0 < M₀ ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
      M₀ * polaronR d U ≤ L →
      polaronR d U ^ 2 * torusY d L U 1 ≤
          dirichletEig 1 (Metric.ball (0 : Space d.toNat) r) +
            exchangeDensity d.toNat * (volume (Metric.ball (0 : Space d.toNat) r)).toReal + ε ∧
      polaronR d U ^ 2 * torusY d L U 2 ≤
          dirichletEig 1 (Metric.ball (0 : Space d.toNat) r) +
            dirichletEig 2 (Metric.ball (0 : Space d.toNat) r) +
            exchangeDensity d.toNat * (volume (Metric.ball (0 : Space d.toNat) r)).toReal + ε := by
  have hd1 : 1 ≤ d.toNat := by have := dim_two_le d; omega
  obtain ⟨-, ha⟩ := exchange_density_tendsto d.toNat hd1
  set a := exchangeDensity d.toNat with haDef
  obtain ⟨C₁, hC₁, htrial⟩ := polarized_trial d.toNat hd1
  obtain ⟨C₂, hC₂, hreg⟩ := exchange_region d.toNat hd1
  obtain ⟨R₁, hR₁, hmodes⟩ := ball_modes d.toNat hd1 r (ε / 4) hr (by positivity)
  obtain ⟨hvol, C₃, R₃, hC₃, hR₃, hsurf⟩ := ball_count d.toNat hd1 r hr
  obtain ⟨R₂, hR₂, hcount⟩ := hvol (ε / (4 * a)) (by positivity)
  -- one constant for all exchange errors, each of which is at most `K / √R`
  set K : ℝ := C₂ * (2 * r + 3) ^ d.toNat + C₂ * 2 * C₃ + C₁ * C₃ with hK
  have hKpos : 0 < K := by positivity
  refine ⟨max (max (max 1 (R₁)) (max R₂ R₃)) (max (4 * K / ε) 1 ^ 2 + (1 / r) ^ 2 + 1), 2 * r + 5,
    ?_, by positivity, fun L _ U hL hU hR hLR => ?_⟩
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  set R := polaronR d U with hRdef
  have hR1 : 1 ≤ R := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hR
  have hRa : R₁ ≤ R := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hR
  have hRb : R₂ ≤ R := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hR
  have hRc : R₃ ≤ R := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hR
  have hRd : max (4 * K / ε) 1 ^ 2 + (1 / r) ^ 2 + 1 ≤ R := (le_max_right _ _).trans hR
  have hRpos : 0 < R := by linarith
  set q := Real.sqrt R with hq
  have hqpos : 0 < q := Real.sqrt_pos.mpr hRpos
  have hqq : q * q = R := Real.mul_self_sqrt hRpos.le
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.mpr hR1
  have hqK : 4 * K / ε ≤ q := by
    refine (le_max_left _ 1).trans (Real.le_sqrt_of_sq_le ?_)
    linarith [sq_nonneg (1 / r)]
  have hqr : 1 / r ≤ q := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith [sq_nonneg (max (4 * K / ε) 1)]
  obtain ⟨v₁, v₂, hs1, hs2, hn1, hn2, ho, he1, he2⟩ := hmodes R hRa
  set S := ballSites d.toNat R r with hS
  set n : ℕ := (2 * ⌈R * r⌉ + 1).toNat with hn
  have hRr : 0 < R * r := by positivity
  have hc0 : 0 ≤ ⌈R * r⌉ := Int.ceil_nonneg hRr.le
  have hncast : (n : ℝ) = 2 * (⌈R * r⌉ : ℝ) + 1 := by
    have : ((n : ℕ) : ℤ) = 2 * ⌈R * r⌉ + 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hnle : (n : ℝ) ≤ (2 * r + 3) * R := by
    have := (Int.ceil_lt_add_one (R * r)).le
    rw [hncast]
    have e : (2 * r + 3) * R = 2 * (R * r) + 3 * R := by ring
    rw [e]; linarith
  have hnL : n + 2 ≤ L := by
    have e : (2 * r + 5) * R = (2 * r + 3) * R + 2 * R := by ring
    have : (n : ℝ) + 2 ≤ L := by rw [e] at hLR; linarith
    exact_mod_cast this
  have hsub : S ⊆ latBox (fun _ => -⌈R * r⌉) fun _ => n := ballSites_subset _ _ _
  set l : ℕ := ⌈q⌉₊ with hl
  have hl1 : q ≤ l := Nat.le_ceil _
  have hl2 : (l : ℝ) ≤ 2 * q := by
    have := (Nat.ceil_lt_add_one hqpos.le).le
    linarith
  have hlpos : (0 : ℝ) < l := by linarith
  have hl1' : 1 ≤ l := by exact_mod_cast hq1.trans hl1
  have hln : l ≤ n := by
    have h1 : q ≤ R * r := by
      have h3 : 1 ≤ q * r := by rw [div_le_iff₀ hr] at hqr; linarith
      calc q = q * 1 := (mul_one q).symm
        _ ≤ q * (q * r) := by gcongr
        _ = R * r := by rw [← hqq]; ring
    have h2 : (l : ℝ) ≤ n := by
      have := Int.le_ceil (R * r)
      rw [hncast]
      have := (Nat.ceil_lt_add_one hqpos.le).le
      linarith
    exact_mod_cast h2
  have hbd := hsurf R hRc
  have hcnt := (abs_le.mp (hcount R hRb)).2
  have hexc := hreg n l _ S hl1' hln hsub
  have hJ := exchangeJ_eq_inv_pow d hU
  rw [← hRdef] at hJ
  have hJ0 : 0 ≤ 4 / U := by positivity
  obtain ⟨t1, t2⟩ := htrial L (4 / U) n _ S v₁ v₂ hL.1 hL.2 hJ0 hnL hsub hs1 hs2 hn1 hn2 ho
  -- the exchange contribution
  have hexch : R ^ 2 * (4 / U * (exMax (regionGraph S) + C₁ * latBoundary S)) ≤
      a * (volume (Metric.ball (0 : Space d.toNat) r)).toReal + ε / 2 := by
    have hRd0 : 0 < R ^ d.toNat := by positivity
    have hscale : R ^ 2 * (4 / U) = (R ^ d.toNat)⁻¹ := by
      rw [hJ, pow_add]; field_simp
    have hb0 : (0 : ℝ) ≤ latBoundary S := Nat.cast_nonneg _
    have hpred : R ^ (d.toNat - 1) * R = R ^ d.toNat := by
      rw [← pow_succ]; congr 1; omega
    have hbR : (latBoundary S : ℝ) / R ^ d.toNat ≤ C₃ / R := by
      rw [div_le_div_iff₀ hRd0 hRpos, ← hpred, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hbd hRpos.le
    have hnR : (n : ℝ) ^ d.toNat / R ^ d.toNat ≤ (2 * r + 3) ^ d.toNat := by
      rw [div_le_iff₀ hRd0, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hnle _
    have k1 : C₂ * ((n : ℝ) ^ d.toNat / l) / R ^ d.toNat ≤ C₂ * (2 * r + 3) ^ d.toNat / q := by
      calc C₂ * ((n : ℝ) ^ d.toNat / l) / R ^ d.toNat
          = C₂ * ((n : ℝ) ^ d.toNat / R ^ d.toNat) / l := by field_simp
        _ ≤ C₂ * (2 * r + 3) ^ d.toNat / q := by gcongr
    have k2 : C₂ * (l * latBoundary S) / R ^ d.toNat ≤ C₂ * 2 * C₃ / q := by
      calc C₂ * (l * latBoundary S) / R ^ d.toNat
          = C₂ * l * (latBoundary S / R ^ d.toNat) := by ring
        _ ≤ C₂ * (2 * q) * (C₃ / R) := by gcongr
        _ = C₂ * 2 * C₃ / q := by rw [← hqq]; field_simp
    have k3 : C₁ * latBoundary S / R ^ d.toNat ≤ C₁ * C₃ / q := by
      calc C₁ * latBoundary S / R ^ d.toNat = C₁ * (latBoundary S / R ^ d.toNat) := by ring
        _ ≤ C₁ * (C₃ / R) := by gcongr
        _ ≤ C₁ * C₃ / q := by
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_left (by positivity) hqpos ?_
          calc q = q * 1 := (mul_one q).symm
            _ ≤ q * q := by gcongr
            _ = R := hqq
    have k4 : K / q ≤ ε / 4 := by
      rw [div_le_iff₀ hqpos]; rw [div_le_iff₀ hε] at hqK; linarith
    have k5 : a * (S.card / R ^ d.toNat) ≤
        a * (volume (Metric.ball (0 : Space d.toNat) r)).toReal + ε / 4 := by
      have : a * (S.card / R ^ d.toNat - (volume (Metric.ball (0 : Space d.toNat) r)).toReal) ≤
          a * (ε / (4 * a)) := mul_le_mul_of_nonneg_left hcnt ha.le
      have e : a * (ε / (4 * a)) = ε / 4 := by field_simp
      rw [e] at this; linarith
    calc R ^ 2 * (4 / U * (exMax (regionGraph S) + C₁ * latBoundary S))
        = (exMax (regionGraph S) + C₁ * latBoundary S) / R ^ d.toNat := by
          rw [← mul_assoc, hscale]; ring
      _ ≤ (a * S.card + C₂ * ((n : ℝ) ^ d.toNat / l + l * latBoundary S) + C₁ * latBoundary S) /
            R ^ d.toNat := by gcongr
      _ = a * (S.card / R ^ d.toNat) + (C₂ * ((n : ℝ) ^ d.toNat / l) / R ^ d.toNat +
            C₂ * (l * latBoundary S) / R ^ d.toNat + C₁ * latBoundary S / R ^ d.toNat) := by ring
      _ ≤ (a * (volume (Metric.ball (0 : Space d.toNat) r)).toReal + ε / 4) +
            (C₂ * (2 * r + 3) ^ d.toNat / q + C₂ * 2 * C₃ / q + C₁ * C₃ / q) := by gcongr
      _ = a * (volume (Metric.ball (0 : Space d.toNat) r)).toReal + ε / 4 + K / q := by
          rw [hK]; ring
      _ ≤ _ := by linarith
  have hsites := two_le_sites d hL
  rw [torusY_eq d L hL U 1 (by omega), torusY_eq d L hL U 2 hsites]
  constructor
  · have := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ R ^ 2)
    rw [mul_add] at this
    simp only [Nat.cast_one, mul_one]
    linarith
  · have := mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ R ^ 2)
    rw [mul_add] at this
    have e : 2 * (d.toNat : ℝ) * ((2 : ℕ) : ℝ) = 4 * d.toNat := by push_cast; ring
    rw [e]
    linarith

/-! ### Theorem 1.3, energies -/

/-- One-hole asymptotics: `R² X_1 → C_1` and `R² Y_1 → C_1` as `R → ∞`, `L/R → ∞`. -/
theorem one_hole_asymptotic (d : Dim) (hFK : FaberKrahn d.toNat) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ M₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
      M₀ * polaronR d U ≤ L →
      |polaronR d U ^ 2 * torusX d L U 1 - oneHoleConst d.toNat| < ε ∧
      |polaronR d U ^ 2 * torusY d L U 1 - oneHoleConst d.toNat| < ε := by
  have hd1 : 1 ≤ d.toNat := by have := dim_two_le d; omega
  have hC : oneHoleConst d.toNat = ballConst d.toNat (exchangeDensity d.toNat) := rfl
  obtain ⟨-, r, hr, hrC⟩ :=
    ballConst_attained d.toNat hd1 _ (exchange_density_tendsto d.toNat hd1).2
  obtain ⟨R₁, M₁, hR₁, hM₁, hlo⟩ := one_hole_lower d hFK (ε / 4) (by positivity)
  obtain ⟨R₂, M₂, hR₂, hM₂, hup⟩ := ball_upper d r (ε / 4) hr (by positivity)
  obtain ⟨R₃, hR₃, hcmp⟩ := compare_small d (ε / 4) (by positivity)
  refine ⟨max R₁ (max R₂ R₃), max M₁ M₂, lt_of_lt_of_le (by linarith) (le_max_left _ _),
    lt_of_lt_of_le hM₁ (le_max_left _ _), fun L _ U hL hU hR hLR => ?_⟩
  have hRR1 : R₁ ≤ polaronR d U := (le_max_left _ _).trans hR
  have hRR2 : R₂ ≤ polaronR d U := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRR3 : R₃ ≤ polaronR d U := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hRpos : 0 < polaronR d U := by linarith
  have h1 := hlo L U hL hU hRR1
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hRpos.le).trans hLR)
  have h2 := (hup L U hL hU hRR2
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hRpos.le).trans hLR)).1
  have h3 := hcmp L U 1 hL hU hRR3 le_rfl (by have := two_le_sites d hL; omega)
  rw [hrC] at h2
  rw [hC]
  have h3' := abs_le.mp h3
  simp only [Nat.cast_one, mul_one] at h3'
  constructor <;> rw [abs_lt] <;> constructor <;> linarith [h3'.1, h3'.2]

set_option maxHeartbeats 1000000 in
/-- Two-hole binding for both Hamiltonians, without a pin. -/
theorem two_hole_binding (d : Dim) (hFK : FaberKrahn d.toNat) :
    ∃ c C R₀ M₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < R₀ ∧ 0 < M₀ ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
      M₀ * polaronR d U ≤ L →
      c * polaronR d U ^ (-(2 : ℝ)) ≤ 2 * torusE d L U 1 - torusE d L U 2 - torusE d L U 0 ∧
      2 * torusE d L U 1 - torusE d L U 2 - torusE d L U 0 ≤ C * polaronR d U ^ (-(2 : ℝ)) ∧
      c * polaronR d U ^ (-(2 : ℝ)) ≤ 2 * torusF d L U 1 - torusF d L U 2 - torusF d L U 0 ∧
      2 * torusF d L U 1 - torusF d L U 2 - torusF d L U 0 ≤ C * polaronR d U ^ (-(2 : ℝ)) := by
  have hd1 : 1 ≤ d.toNat := by have := dim_two_le d; omega
  have ha := (exchange_density_tendsto d.toNat hd1).2
  have hC1pos := (ballConst_attained d.toNat hd1 _ ha).1
  obtain ⟨r, hr, hgap⟩ := binding_gap d.toNat (by cases d <;> simp [Dim.toNat]) _ ha
  set A := oneHoleConst d.toNat with hA
  have hAC : A = ballConst d.toNat (exchangeDensity d.toNat) := rfl
  set B := dirichletEig 1 (Metric.ball (0 : Space d.toNat) r) +
    dirichletEig 2 (Metric.ball (0 : Space d.toNat) r) +
    exchangeDensity d.toNat * (volume (Metric.ball (0 : Space d.toNat) r)).toReal with hB
  set g := 2 * A - B with hg
  have hgpos : 0 < g := by rw [hg, hAC]; linarith
  obtain ⟨R₁, M₁, hR₁, hM₁, hone⟩ := one_hole_asymptotic d hFK (min (g / 8) 1) (by positivity)
  obtain ⟨R₂, M₂, hR₂, hM₂, hup⟩ := ball_upper d r (g / 8) hr (by positivity)
  obtain ⟨R₃, hR₃, hcmp⟩ := compare_small d (g / 16) (by positivity)
  obtain ⟨U₀, C', c, C, hU₀, hC', hc, hC, hcross⟩ := crossover_bounds d
  obtain ⟨R₄, hR₄, hlarge⟩ := large_U_of_large_R d U₀
  refine ⟨g / 2, 2 * A + 2, max R₁ (max R₂ (max R₃ R₄)), max M₁ (max M₂ C'), by positivity,
    by rw [hAC]; positivity, lt_of_lt_of_le hR₁ (le_max_left _ _),
    lt_of_lt_of_le hM₁ (le_max_left _ _), fun L _ U hL hU hR hLR => ?_⟩
  set R := polaronR d U with hRdef
  have hRR1 : R₁ ≤ R := (le_max_left _ _).trans hR
  have hRR2 : R₂ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRR3 : R₃ ≤ R := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR
  have hRR4 : R₄ ≤ R := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR
  have hRpos : 0 < R := hR₁.trans_le hRR1
  have hsites := two_le_sites d hL
  obtain ⟨x1, y1⟩ := hone L U hL hU hRR1
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hRpos.le).trans hLR)
  have y2 := (hup L U hL hU hRR2 ((mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) hRpos.le).trans hLR)).2
  have xy2 := abs_le.mp (hcmp L U 2 hL hU hRR3 (by norm_num) hsites)
  have hLC : C' * R ≤ L := (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) hRpos.le).trans hLR
  have hnn : ∀ Z, Z = torusX d L U 2 ∨ Z = torusY d L U 2 → 0 ≤ Z := by
    intro Z hZ
    have h1 := (hcross L U 2 hL (hlarge U hU hRR4) hLC (by norm_num) hsites Z hZ).1
    have h2 : 0 ≤ Z / ((2 : ℕ) : ℝ) := le_trans (mul_nonneg hc.le
      ((Real.rpow_nonneg hRpos.le _).trans (le_max_left _ _))) h1
    have h3 : (0 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
    simpa using (le_div_iff₀ h3).mp h2
  have x2n := hnn _ (Or.inl rfl)
  have y2n := hnn _ (Or.inr rfl)
  rw [rpow_neg_two hRpos]
  have hsq : 0 < R ^ 2 := by positivity
  have eE : 2 * torusE d L U 1 - torusE d L U 2 - torusE d L U 0 =
      2 * torusX d L U 1 - torusX d L U 2 := by
    unfold torusX excessX; push_cast; ring
  have eF : 2 * torusF d L U 1 - torusF d L U 2 - torusF d L U 0 =
      2 * torusY d L U 1 - torusY d L U 2 := by
    unfold torusY excessY; push_cast; ring
  rw [eE, eF, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ hsq, le_div_iff₀ hsq, div_le_iff₀ hsq,
    le_div_iff₀ hsq]
  have x1' := abs_lt.mp x1
  have y1' := abs_lt.mp y1
  have m1 : min (g / 8) 1 ≤ g / 8 := min_le_left _ _
  have m2 : min (g / 8) 1 ≤ 1 := min_le_right _ _
  have p1 : 0 ≤ R ^ 2 * torusX d L U 2 := by positivity
  have p2 : 0 ≤ R ^ 2 * torusY d L U 2 := by positivity
  push_cast at xy2
  have q1 : (2 * torusX d L U 1 - torusX d L U 2) * R ^ 2 =
      2 * (R ^ 2 * torusX d L U 1) - R ^ 2 * torusX d L U 2 := by ring
  have q2 : (2 * torusY d L U 1 - torusY d L U 2) * R ^ 2 =
      2 * (R ^ 2 * torusY d L U 1) - R ^ 2 * torusY d L U 2 := by ring
  rw [q1, q2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [x1'.1, x1'.2, y1'.1, y1'.2, xy2.1, xy2.2]

/-- The charge gap: `E_1 + E_{-1} - 2 E_0 = U - 4 d + 2 C_1 R^{-2} + o(R^{-2})`. -/
theorem charge_gap (d : Dim) (hFK : FaberKrahn d.toNat) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ M₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
      M₀ * polaronR d U ≤ L →
      |polaronR d U ^ 2 * (torusE d L U 1 + torusEPlus d L U - 2 * torusE d L U 0 -
          (U - 4 * d.toReal)) - 2 * oneHoleConst d.toNat| < ε := by
  obtain ⟨R₀, M₀, hR₀, hM₀, h⟩ := one_hole_asymptotic d hFK (ε / 2) (by positivity)
  refine ⟨R₀, M₀, hR₀, hM₀, fun L _ U hL hU hR hLR => ?_⟩
  have h1 := (h L U hL hU hR hLR).1
  have hcard : Fintype.card (Site d.toNat L) = torusSites d L := card_site _ _
  have hph : torusEPlus d L U = torusE d L U 1 := by
    rw [torusE_eq]
    unfold torusEPlus
    rw [hubbardEnergy_eq, ← hcard]
    exact eHub_particle_hole _ (torus_bipartite _ _ hL.2) U 1
      (by rw [hcard]; have := two_le_sites d hL; omega)
  have e : polaronR d U ^ 2 * (torusE d L U 1 + torusEPlus d L U - 2 * torusE d L U 0 -
      (U - 4 * d.toReal)) - 2 * oneHoleConst d.toNat =
      2 * (polaronR d U ^ 2 * torusX d L U 1 - oneHoleConst d.toNat) := by
    rw [hph]; unfold torusX excessX; push_cast; ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

end HubbardCoexistence.Phys
