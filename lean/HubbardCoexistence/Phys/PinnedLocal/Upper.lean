-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.PinnedLocal.Register
public import HubbardCoexistence.Phys.TheoremThree
import HubbardCoexistence.Phys.Scales
import Mathlib

/-! # The energy of a vacancy confined to the pinned ball -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Pinned

open scoped BigOperators InnerProductSpace
open Tensor MeasureTheory HubbardCoexistence.Proofs

section Split

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Product trials in which all vacancies lie in `p`. -/
theorem split_upper_in (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Prop) [DecidablePred p]
    (J : ℝ) (hJ : 0 ≤ J) (m : ℕ) (hm : m ≤ Fintype.card {x // p x}) :
    bot (tjMat (stdSign V) G J) (fun η => (holes η).card = m ∧ ∀ x ∈ holes η, p x) ≤
      eTJ (subGraph G p) J m + eTJ (subGraph G fun x => ¬p x) J 0 := by
  let e := Equiv.sumCompl p
  let s := glue e (stdSign _) (stdSign _)
  have hll : ∀ x y : {x // p x}, (cutGraph G p).Adj (e (Sum.inl x)) (e (Sum.inl y)) ↔
      (subGraph G p).Adj x y := fun x y => by simp [e, cutGraph, subGraph, x.2, y.2]
  have hrr : ∀ x y : {x // ¬p x}, (cutGraph G p).Adj (e (Sum.inr x)) (e (Sum.inr y)) ↔
      (subGraph G fun x => ¬p x).Adj x y := fun x y => by simp [e, cutGraph, subGraph, x.2, y.2]
  have hlr : ∀ (x : {x // p x}) (y : {x // ¬p x}),
      ¬(cutGraph G p).Adj (e (Sum.inl x)) (e (Sum.inr y)) := fun x y => by
    simp [e, cutGraph, x.2, y.2]
  have hne : ∃ η : TJConf {x // p x}, (holes η).card = m := by
    obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset {x // p x})) hm
    refine ⟨fun x => if x ∈ t then none else some 0, ?_⟩
    rw [← ht]
    congr 1
    ext x
    simp [holes]
  unfold eTJ
  rw [bot_tjMat_sign (stdSign V) s]
  refine bot_le_bot_add (joinT e) (fun _ _ _ _ h => (joinT_inj e).mp h)
    (B := fun η' η => tjHopMat s G η' η - J * exchangeMat (cutGraph G p) η' η)
    hne ⟨fun _ => some 0, by simp [holes]⟩ ?_ ?_ ?_
  · intro ψ
    have hex : qf (exchangeMat (cutGraph G p)) ψ ≤ qf (exchangeMat G) ψ := by
      rw [Crossover.qf_exchangeMat, Crossover.qf_exchangeMat]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      have := Crossover.sngl_nonneg x y ψ
      by_cases h : G.Adj x y <;> by_cases h' : (p x ↔ p y) <;> simp [cutGraph, h, h', this]
    have h := mul_le_mul_of_nonneg_left hex hJ
    rw [qf_sub_mat, qf_mul_mat, qf_tjMat_split]
    linarith
  · intro η₁' η₂' η₁ η₂ h₁' h₂' h₁ h₂
    rw [tjHopMat_joinT e (G := G) (G₁ := subGraph G p) (G₂ := subGraph G fun x => ¬p x)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) _ _ (h₁'.trans h₁.symm) (h₂'.trans h₂.symm),
      exchangeMat_joinT e hll hrr hlr]
    unfold prodMat tjMat
    split_ifs <;> ring
  · intro η₁ η₂ h₁ h₂
    rw [Finset.card_eq_zero] at h₂
    refine ⟨by rw [holes_joinT, card_joinS, h₁, h₂, Finset.card_empty, add_zero], fun x hx => ?_⟩
    rw [holes_joinT, h₂] at hx
    obtain ⟨y, rfl⟩ := e.surjective x
    rcases y with y | y
    · exact y.2
    · exact absurd ((inr_mem_joinS e).mp hx) (Finset.notMem_empty y)

end Split

/-- One vacancy with amplitude `v` in the polarized region `S`, with an undoped exterior. -/
theorem region_trial {d L n : ℕ} [NeZero L] {c : Fin d → ℤ} {S : Finset (Fin d → ℤ)}
    (hL : n + 2 ≤ L) (hS : S ⊆ latBox c fun _ => n) {J : ℝ} (hJ : 0 ≤ J) {v : (Fin d → ℤ) →₀ ℝ}
    (hv : v.support ⊆ S) (h1 : ∑ x ∈ S, v x ^ 2 = 1) :
    (∃ η : TJConf (Site d L), (holes η).card = 1 ∧ ∀ x ∈ holes η, BallTrial.InRegion L S x) ∧
    bot (tjMat (stdSign _) (torusGraph d L) J)
        (fun η => (holes η).card = 1 ∧ ∀ x ∈ holes η, BallTrial.InRegion L S x) -
        eTJ (torusGraph d L) J 0 + 2 * d ≤
      latEnergy v + J * (exMax (regionGraph S) + 2 * latBoundary S) := by
  have n₁ : ∑ a, BallTrial.onRegion hL hS v a ^ 2 = 1 :=
    (BallTrial.sum_onRegion hL hS fun x => v x ^ 2).trans h1
  have e₁ := BallTrial.hop_onRegion hL hS hv h1
  obtain ⟨hc, hq⟩ := BallTrial.eTJ_one_le (subGraph (torusGraph d L) (BallTrial.InRegion L S)) J _ n₁
  rw [e₁] at hq
  have a1 := split_upper_in (torusGraph d L) (BallTrial.InRegion L S) J hJ 1 hc
  have a2 := BallTrial.eTJ_compl_le (torusGraph d L) (BallTrial.InRegion L S) hJ
  have a3 : (cutSize (torusGraph d L) (BallTrial.InRegion L S) : ℝ) ≤ 2 * latBoundary S := by
    exact_mod_cast BallTrial.cutSize_region_le (L := L) S
  have a4 := mul_le_mul_of_nonneg_left a3 hJ
  rw [BallTrial.exMax_region hL hS] at a2
  refine ⟨?_, by linarith⟩
  obtain ⟨a⟩ : Nonempty {a : Site d L // BallTrial.InRegion L S a} :=
    Fintype.card_pos_iff.mp (by omega)
  have hh : holes (fun x : Site d L => if x = a.1 then none else some (0 : Fin 2)) = {a.1} := by
    ext x; simp [holes]
  exact ⟨fun x => if x = a.1 then none else some 0, by rw [hh]; simp, fun x hx => by
    rw [hh, Finset.mem_singleton] at hx; rw [hx]; exact a.2⟩

set_option maxHeartbeats 1000000 in
/-- A vacancy confined to the ball of radius `r` reaches the ball energy. -/
lemma confined_upper (d : Dim) (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ R₀ M₀ : ℝ, 1 ≤ R₀ ∧ 0 < M₀ ∧
    ∀ (L : ℕ) [NeZero L] (U : ℝ), IsEvenTorusSize L → 0 < U → R₀ ≤ polaronR d U →
      M₀ * polaronR d U ≤ L →
      (∃ η : TJConf (Site d.toNat L), (holes η).card = 1 ∧
        ∀ x ∈ holes η, BallTrial.InRegion L (ballSites d.toNat (polaronR d U) r) x) ∧
      polaronR d U ^ 2 * (bot (tjMat (stdSign _) (torusGraph d.toNat L) (4 / U))
          (fun η => (holes η).card = 1 ∧
            ∀ x ∈ holes η, BallTrial.InRegion L (ballSites d.toNat (polaronR d U) r) x) -
          eTJ (torusGraph d.toNat L) (4 / U) 0 + 2 * d.toNat) ≤
        dropletEnergy d.toNat r + ε := by
  have hd1 : 1 ≤ d.toNat := by have := dim_two_le d; omega
  obtain ⟨-, ha⟩ := exchange_density_tendsto d.toNat hd1
  unfold dropletEnergy
  set a := exchangeDensity d.toNat with haDef
  obtain ⟨C₂, hC₂, hreg⟩ := exchange_region d.toNat hd1
  obtain ⟨R₁, hR₁, hmodes⟩ := ball_modes d.toNat hd1 r (ε / 4) hr (by positivity)
  obtain ⟨hvol, C₃, R₃, hC₃, hR₃, hsurf⟩ := ball_count d.toNat hd1 r hr
  obtain ⟨R₂, hR₂, hcount⟩ := hvol (ε / (4 * a)) (by positivity)
  set K : ℝ := C₂ * (2 * r + 3) ^ d.toNat + C₂ * 2 * C₃ + 2 * C₃ with hK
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
  obtain ⟨hne, t1⟩ := region_trial (L := L) hnL hsub hJ0 hs1 hn1
  refine ⟨hne, ?_⟩
  have hexch : R ^ 2 * (4 / U * (exMax (regionGraph S) + 2 * latBoundary S)) ≤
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
    have k3 : 2 * latBoundary S / R ^ d.toNat ≤ 2 * C₃ / q := by
      calc 2 * (latBoundary S : ℝ) / R ^ d.toNat = 2 * (latBoundary S / R ^ d.toNat) := by ring
        _ ≤ 2 * (C₃ / R) := by gcongr
        _ ≤ 2 * C₃ / q := by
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
    calc R ^ 2 * (4 / U * (exMax (regionGraph S) + 2 * latBoundary S))
        = (exMax (regionGraph S) + 2 * latBoundary S) / R ^ d.toNat := by
          rw [← mul_assoc, hscale]; ring
      _ ≤ (a * S.card + C₂ * ((n : ℝ) ^ d.toNat / l + l * latBoundary S) + 2 * latBoundary S) /
            R ^ d.toNat := by gcongr
      _ = a * (S.card / R ^ d.toNat) + (C₂ * ((n : ℝ) ^ d.toNat / l) / R ^ d.toNat +
            C₂ * (l * latBoundary S) / R ^ d.toNat + 2 * latBoundary S / R ^ d.toNat) := by ring
      _ ≤ (a * (volume (Metric.ball (0 : Space d.toNat) r)).toReal + ε / 4) +
            (C₂ * (2 * r + 3) ^ d.toNat / q + C₂ * 2 * C₃ / q + 2 * C₃ / q) := by gcongr
      _ = a * (volume (Metric.ball (0 : Space d.toNat) r)).toReal + ε / 4 + K / q := by
          rw [hK]; ring
      _ ≤ _ := by linarith
  have := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ R ^ 2)
  rw [mul_add (R ^ 2) (latEnergy v₁)] at this
  linarith

end HubbardCoexistence.Phys.Pinned
