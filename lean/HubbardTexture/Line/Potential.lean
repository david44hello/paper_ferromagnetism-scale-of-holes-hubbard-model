-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Line.Shrink
public import HubbardDoping.Line.Weak

/-! # Lemma A.6 -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open scoped BigOperators ComplexConjugate
open HubbardDoping.Line (dif ends Separated)
open HubbardDoping.Spin (ip)

private lemma potential_young (x y : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖x + y‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2 + (2 / δ) * ‖y‖ ^ 2 := by
  have ht := norm_add_le x y
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have hz := norm_nonneg (x + y)
  have ht2 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left ht2 hδ.le
  have haux := mul_nonneg (sub_nonneg.mpr hδ1) (sq_nonneg ‖y‖)
  have hmain :
      δ * ‖x + y‖ ^ 2 ≤ δ * (1 + δ) * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (δ * ‖x‖ - ‖y‖)]
  have hfinal :
      δ * ‖x + y‖ ^ 2 ≤
        δ * ((1 + δ) * ‖x‖ ^ 2 + (2 / δ) * ‖y‖ ^ 2) := by
    calc
      δ * ‖x + y‖ ^ 2 ≤
          δ * (1 + δ) * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := hmain
      _ = δ * ((1 + δ) * ‖x‖ ^ 2 + (2 / δ) * ‖y‖ ^ 2) := by
        field_simp [ne_of_gt hδ] <;> ring
  by_contra hf
  have hp := mul_pos hδ (sub_pos.mpr (lt_of_not_ge hf))
  nlinarith only [hfinal, hp]

private lemma potential_two (x y : ℂ) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := potential_young x y (δ := 1) (by norm_num) (by norm_num)
  norm_num at h
  exact h

private lemma potential_compare {L : ℕ} [NeZero L]
    (V : ZMod L → ℝ) (g g₁ : ZMod L → ℂ) (M δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hV : ∀ n, 0 ≤ V n ∧ V n ≤ M) :
    ∑ n, V n * ‖g₁ n‖ ^ 2 ≤
      (1 + δ) * ∑ n, V n * ‖g n‖ ^ 2 +
        (2 / δ) * M * ∑ n, ‖g₁ n - g n‖ ^ 2 := by
  classical
  calc
    ∑ n, V n * ‖g₁ n‖ ^ 2 ≤
        ∑ n, ((1 + δ) * (V n * ‖g n‖ ^ 2) +
          (2 / δ) * M * ‖g₁ n - g n‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro n hn
      have hy := potential_young (g n) (g₁ n - g n) hδ hδ1
      have he : g n + (g₁ n - g n) = g₁ n := by ring
      rw [he] at hy
      have hm := mul_le_mul_of_nonneg_left hy (hV n).1
      have hc : 0 ≤ (2 / δ) * ‖g₁ n - g n‖ ^ 2 := by positivity
      have hM := mul_le_mul_of_nonneg_left (hV n).2 hc
      nlinarith
    _ = (1 + δ) * ∑ n, V n * ‖g n‖ ^ 2 +
        (2 / δ) * M * ∑ n, ‖g₁ n - g n‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]

private lemma potential_scale {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀) (hΛ₀1 : Λ₀ ≤ 1) :
    ∃ s : ℕ, 1 ≤ s ∧
      1 / (s : ℝ) ≤ Real.sqrt Λ₀ ∧
      Λ₀ * (s : ℝ) ≤ 2 * Real.sqrt Λ₀ := by
  let t : ℝ := Real.sqrt Λ₀
  have ht : 0 < t := Real.sqrt_pos.mpr hΛ₀
  have htt : t ^ 2 = Λ₀ := Real.sq_sqrt hΛ₀.le
  have ht1 : t ≤ 1 := by
    nlinarith [sq_nonneg (t - 1)]
  have hex : ∃ s : ℕ, 1 / t ≤ (s : ℝ) := exists_nat_ge (1 / t)
  let s : ℕ := Nat.find hex
  have hsbound : 1 / t ≤ (s : ℝ) := Nat.find_spec hex
  have hspos : 0 < s := by
    by_contra hnot
    have hs0 : s = 0 := by omega
    have hb : 1 / t ≤ 0 := by simpa [hs0] using hsbound
    have hp : 0 < 1 / t := one_div_pos.mpr ht
    linarith
  have hs : 1 ≤ s := by omega
  have hsreal : 0 < (s : ℝ) := by exact_mod_cast hspos
  have hsupper : (s : ℝ) < 1 / t + 1 := by
    have hlt : s - 1 < s := by omega
    have hmin : ¬ (1 / t ≤ ((s - 1 : ℕ) : ℝ)) := Nat.find_min hex hlt
    have hsubcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      have hn : s - 1 + 1 = s := Nat.sub_add_cancel hs
      have hr : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
        exact_mod_cast hn
      linarith
    rw [hsubcast] at hmin
    have hm := lt_of_not_ge hmin
    linarith
  have hlower : 1 ≤ (s : ℝ) * t := (div_le_iff₀ ht).mp hsbound
  have hinv : 1 / (s : ℝ) ≤ t := by
    apply (div_le_iff₀ hsreal).mpr
    nlinarith
  have hupper : t * (s : ℝ) ≤ 2 := by
    have hm := mul_lt_mul_of_pos_left hsupper ht
    have hcancel : t * (1 / t) = 1 := by
      field_simp [ne_of_gt ht]
    rw [mul_add, hcancel, mul_one] at hm
    linarith
  have hΛs : Λ₀ * (s : ℝ) ≤ 2 * t := by
    calc
      Λ₀ * (s : ℝ) = t * (t * (s : ℝ)) := by rw [← htt]; ring
      _ ≤ t * 2 := mul_le_mul_of_nonneg_left hupper ht.le
      _ = 2 * t := by ring
  exact ⟨s, hs, hinv, hΛs⟩

private lemma potential_sum_shift {L : ℕ} [NeZero L] (f : ZMod L → ℝ) :
    ∑ n, f (n + 1) = ∑ n, f n := by
  classical
  refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
  · intro n hn
    exact Finset.mem_univ _
  · intro a ha b hb hab
    exact add_right_cancel hab
  · intro b hb
    refine ⟨b - 1, Finset.mem_univ _, ?_⟩
    simp
  · intro n hn
    rfl

private lemma potential_norm_cast (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
  rw [← Complex.normSq_eq_norm_sq]
  apply Complex.ext <;>
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

private lemma potential_real_norm_sq (r : ℝ) :
    ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
  have h := congrArg Complex.re (potential_norm_cast (r : ℂ))
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul] at h
  simpa only [Complex.ofReal_re, pow_two] using h

private lemma potential_ip_coord (u v : Fin 2 → ℂ) :
    ip u v = conj (u 0) * v 0 + conj (u 1) * v 1 := by
  change (∑ i : Fin 2, conj (u i) * v i) = _
  simp only [Fin.sum_univ_two]

private lemma potential_ip_conj (u v : Fin 2 → ℂ) :
    ip u v = conj (ip v u) := by
  simp [potential_ip_coord, map_add, map_mul, mul_comm]

private lemma potential_sq2_cast (w : Fin 2 → ℂ) :
    ((sq2 w : ℝ) : ℂ) = ip w w := by
  simp only [sq2, Fin.sum_univ_two, Complex.ofReal_add,
    potential_norm_cast, potential_ip_coord]

private lemma potential_bond_identity
    (u v : Fin 2 → ℂ) (p a b : ℂ) (c : ℝ)
    (hp : ‖p‖ = 1) (hu : ip u u = 1) (hv : ip v v = 1)
    (hvu : ip v u = (c : ℂ) * p) :
    formA u (fun i => v i * a - u i * b) =
      ‖(c : ℂ) * a - p * b‖ ^ 2 +
        alpha0 * (1 - c ^ 2) * ‖a‖ ^ 2 := by
  let w : Fin 2 → ℂ := fun i => v i * a - u i * b
  have huv : ip u v = conj ((c : ℂ) * p) := by
    rw [potential_ip_conj u v, hvu]
  have hpp : conj p * p = 1 := by
    rw [← potential_norm_cast, hp]
    norm_num
  have hconst : (alpha0 : ℂ) + (theta0 : ℂ) = 1 := by
    norm_num [alpha0, theta0]
  have hsqw :
      ((sq2 w : ℝ) : ℂ) =
        conj a * a + conj b * b -
          (conj a * ((c : ℂ) * p) * b +
            conj b * conj ((c : ℂ) * p) * a) := by
    calc
      ((sq2 w : ℝ) : ℂ) =
          conj a * a * ip v v + conj b * b * ip u u -
            (conj a * ip v u * b + conj b * ip u v * a) := by
        rw [potential_sq2_cast]
        simp only [potential_ip_coord, w, map_sub, map_mul]
        ring
      _ = _ := by
        rw [hv, hu, hvu, huv]
        ring
  have hipw : ip u w = conj ((c : ℂ) * p) * a - b := by
    calc
      ip u w = ip u v * a - ip u u * b := by
        simp only [potential_ip_coord, w]
        ring
      _ = _ := by
        rw [huv, hu]
        ring
  have hconj (z : ℂ) : conj (conj z) = z := by simp
  have hreal (r : ℝ) : conj (r : ℂ) = (r : ℂ) := by simp
  change formA u w = _
  apply Complex.ofReal_injective
  simp only [formA, Complex.ofReal_add, Complex.ofReal_mul,
    potential_norm_cast, hsqw, hipw]
  push_cast
  simp only [map_sub, map_mul, map_add, hconj, hreal]
  linear_combination
    ((theta0 : ℂ) * (c : ℂ) ^ 2 * conj a * a - conj b * b) * hpp +
    ((c : ℂ) ^ 2 * conj a * a + conj b * b -
      (c : ℂ) * (conj a * p * b + conj b * conj p * a)) * hconst

private lemma potential_sin_sq (t : ℝ) :
    Real.sin t ^ 2 ≤ t ^ 2 := by
  have h : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
  have hm := mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg (abs_nonneg t) (abs_nonneg (Real.sin t)))
  nlinarith only [hm, sq_abs t, sq_abs (Real.sin t)]

private lemma potential_bond
    (u v : Fin 2 → ℂ) (p a b : ℂ) (t δ : ℝ)
    (hp : ‖p‖ = 1) (hu : ip u u = 1) (hv : ip v v = 1)
    (hvu : ip v u = (Real.cos t : ℂ) * p)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 ≤ t) (htδ : t ≤ δ) :
    formA u (fun i => v i * a - u i * b) ≤
      (1 + δ) * ‖a - p * b‖ ^ 2 +
        (1 + 2 * δ) * (alpha0 * t ^ 2 * ‖a‖ ^ 2) := by
  have hcos0 : 0 ≤ 1 - Real.cos t :=
    sub_nonneg.mpr (Real.cos_le_one t)
  have hcos : 1 - Real.cos t ≤ t ^ 2 / 2 := by
    have hd := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hd
    have hs := potential_sin_sq (t / 2)
    have hi := Real.sin_sq_add_cos_sq (t / 2)
    nlinarith only [hd, hs, hi]
  have he2 : (1 - Real.cos t) ^ 2 ≤ (t ^ 2 / 2) ^ 2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hcos)
      (add_nonneg (by positivity : 0 ≤ t ^ 2 / 2) hcos0)
    nlinarith only [hm]
  have htdsq : t ^ 2 ≤ δ ^ 2 := by
    have hm := mul_nonneg (sub_nonneg.mpr htδ) (add_nonneg hδ.le ht)
    nlinarith only [hm]
  have hpow := mul_le_mul_of_nonneg_left htdsq (sq_nonneg t)
  have hnum : 2 * (1 - Real.cos t) ^ 2 ≤ δ ^ 2 * t ^ 2 := by
    nlinarith only [he2, hpow, sq_nonneg (1 - Real.cos t)]
  have herror : (2 / δ) * (1 - Real.cos t) ^ 2 ≤ δ * t ^ 2 := by
    calc
      (2 / δ) * (1 - Real.cos t) ^ 2 =
          (2 * (1 - Real.cos t) ^ 2) / δ := by ring
      _ ≤ δ * t ^ 2 := by
        apply (div_le_iff₀ hδ).mpr
        nlinarith only [hnum]
  have hgeom : 1 - Real.cos t ^ 2 ≤ t ^ 2 := by
    nlinarith only [potential_sin_sq t, Real.sin_sq_add_cos_sq t]
  have hcoef :
      (2 / δ) * (1 - Real.cos t) ^ 2 +
          alpha0 * (1 - Real.cos t ^ 2) ≤
        (1 + 2 * δ) * (alpha0 * t ^ 2) := by
    have hg := mul_le_mul_of_nonneg_left hgeom
      (by norm_num [alpha0] : 0 ≤ alpha0)
    have ha := mul_le_mul_of_nonneg_right
      (by norm_num [alpha0] : (1 : ℝ) ≤ 2 * alpha0)
      (mul_nonneg hδ.le (sq_nonneg t))
    nlinarith only [herror, hg, ha]
  have he :
      (Real.cos t : ℂ) * a - p * b =
        (a - p * b) + (((Real.cos t - 1 : ℝ) : ℂ) * a) := by
    push_cast
    ring
  have hy := potential_young (a - p * b)
    (((Real.cos t - 1 : ℝ) : ℂ) * a) hδ hδ1
  rw [← he] at hy
  have herr :
      ‖((Real.cos t - 1 : ℝ) : ℂ) * a‖ ^ 2 =
        (1 - Real.cos t) ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_mul, mul_pow, potential_real_norm_sq]
    ring
  rw [herr] at hy
  rw [potential_bond_identity u v p a b (Real.cos t) hp hu hv hvu]
  have hcoef' := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖a‖)
  nlinarith only [hy, hcoef']

private lemma potential_lineX {L : ℕ} [NeZero L]
    (π : ZMod L → ℂ) (χ : ZMod L → Fin 2 → ℂ) (h : ZMod L → ℂ)
    (ϑ V : ZMod L → ℝ) (D : Finset (ZMod L)) (l : ℕ) (δ κ : ℝ)
    (hπ : ∀ n, ‖π n‖ = 1) (hl : 2 ≤ l)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκδ : κ ≤ δ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1)
    (hang : ∀ n, n ∉ D → 0 ≤ ϑ n ∧ ϑ n ≤ 2 * κ / l ∧
      ip (χ (n + 1)) (χ n) = (Real.cos (ϑ n) : ℂ) * π n)
    (hV : ∀ n, n ∉ D → alpha0 * ϑ n ^ 2 ≤ V (n + 1))
    (hh : ∀ n ∈ ends D, h n = 0) :
    lineX χ h ≤
      (1 + δ) * ∑ n, ‖dif π h n‖ ^ 2 +
        (1 + 2 * δ) * ∑ n, V n * ‖h n‖ ^ 2 := by
  classical
  have hlreal : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hlpos : 0 < (l : ℝ) := by linarith
  have hsmall : 2 * κ / (l : ℝ) ≤ δ := by
    apply (div_le_iff₀ hlpos).mpr
    have hm := mul_nonneg hδ.le (sub_nonneg.mpr hlreal)
    nlinarith
  have hpoint : ∀ n : ZMod L,
      formA (χ n) (lineF χ h (n + 1) - lineF χ h n) ≤
        (1 + δ) * ‖dif π h n‖ ^ 2 +
          (1 + 2 * δ) * (V (n + 1) * ‖h (n + 1)‖ ^ 2) := by
    intro n
    by_cases hn : n ∈ D
    · have hn0 : h n = 0 := hh n (by simp [ends, hn])
      have hn1 : h (n + 1) = 0 := hh (n + 1) (by simp [ends, hn])
      simp [lineF, dif, hn0, hn1, formA, sq2, ip]
    · obtain ⟨ht0, htbound, hip⟩ := hang n hn
      have htδ : ϑ n ≤ δ := htbound.trans hsmall
      have hloc := potential_bond (χ n) (χ (n + 1)) (π n)
        (h (n + 1)) (h n) (ϑ n) δ
        (hπ n) (hχ n) (hχ (n + 1)) hip hδ hδ1 ht0 htδ
      have hloc' :
          formA (χ n) (lineF χ h (n + 1) - lineF χ h n) ≤
            (1 + δ) * ‖dif π h n‖ ^ 2 +
              (1 + 2 * δ) * (alpha0 * ϑ n ^ 2 * ‖h (n + 1)‖ ^ 2) := by
        have he :
            lineF χ h (n + 1) - lineF χ h n =
              (fun i => χ (n + 1) i * h (n + 1) - χ n i * h n) := by
          funext i
          simp only [Pi.sub_apply, lineF]
        rw [he]
        simpa only [dif, smul_eq_mul] using hloc
      have hpot :
          alpha0 * ϑ n ^ 2 * ‖h (n + 1)‖ ^ 2 ≤
            V (n + 1) * ‖h (n + 1)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hV n hn) (sq_nonneg _)
      have hpot' := mul_le_mul_of_nonneg_left hpot
        (by linarith : 0 ≤ 1 + 2 * δ)
      exact hloc'.trans (add_le_add le_rfl hpot')
  have hshift :
      ∑ n, V (n + 1) * ‖h (n + 1)‖ ^ 2 = ∑ n, V n * ‖h n‖ ^ 2 :=
    potential_sum_shift (fun n => V n * ‖h n‖ ^ 2)
  unfold lineX
  calc
    ∑ n, formA (χ n) (lineF χ h (n + 1) - lineF χ h n) ≤
        ∑ n, ((1 + δ) * ‖dif π h n‖ ^ 2 +
          (1 + 2 * δ) * (V (n + 1) * ‖h (n + 1)‖ ^ 2)) :=
      Finset.sum_le_sum (fun n hn => hpoint n)
    _ = (1 + δ) * ∑ n, ‖dif π h n‖ ^ 2 +
        (1 + 2 * δ) * ∑ n, V (n + 1) * ‖h (n + 1)‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (1 + δ) * ∑ n, ‖dif π h n‖ ^ 2 +
        (1 + 2 * δ) * ∑ n, V n * ‖h n‖ ^ 2 := by
      rw [hshift]

private lemma potential_div_scale {a b δ r : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (h : a / r ≤ b * δ ^ 2) :
    a / (δ * r) ≤ δ * b := by
  have hm := (div_le_iff₀ hr).mp h
  apply (div_le_iff₀ (mul_pos hδ hr)).mpr
  nlinarith only [hm]

private lemma potential_arithmetic
    (C₁ C₂ C₀ : ℝ) (l s : ℕ) (δ κ w β Λ₀ F A B Q : ℝ)
    (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hC₀ : 1000 * C₁ ^ 2 * C₂ ^ 2 ≤ C₀)
    (hl : 2 ≤ l) (hs : 1 ≤ s)
    (hδ : 0 < δ) (hδsmall : δ < 1 / 8)
    (hκ : 0 ≤ κ) (hκδ : κ ≤ δ)
    (hw : 0 < w) (hw1 : w ≤ 1) (hβ : 0 < β)
    (hΛ₀ : 0 < Λ₀) (hΛ₀1 : Λ₀ ≤ 1)
    (hwl : C₀ / δ ^ 2 ≤ w * l)
    (hΛl : Λ₀ * (l : ℝ) ^ 2 ≤ 1)
    (hβscale : C₀ / δ ^ 2 * Real.sqrt Λ₀ ≤ β)
    (hinv : 1 / (s : ℝ) ≤ Real.sqrt Λ₀)
    (hΛs : Λ₀ * (s : ℝ) ≤ 2 * Real.sqrt Λ₀)
    (hF : 0 ≤ F) (hA : 0 ≤ A) (hB : 0 ≤ B) (hQ : 0 ≤ Q) :
    (1 + δ) *
        ((1 + δ) * ((1 + δ) * F + C₁ / (δ * l) * A) +
          C₂ / (δ * s) * (2 * B + C₁ * A)) +
      Λ₀ * (2 * (C₁ * l * A) + 2 * (C₂ * s * (2 * B + C₁ * A))) +
      (1 + 2 * δ) *
        ((1 + δ) * Q +
          (2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) * (C₁ * l * A)) ≤
      (1 + C₀ * δ) * (F + w * A + β * B + Q) := by
  have hC₁0 : 0 ≤ C₁ := by linarith
  have hC₂0 : 0 ≤ C₂ := by linarith
  have hprod0 : 0 ≤ C₁ * C₂ := mul_nonneg hC₁0 hC₂0
  have hprod : 1 ≤ C₁ * C₂ := by
    have hm := mul_le_mul_of_nonneg_left hC₂ hC₁0
    nlinarith only [hm, hC₁]
  have hprod_sq : C₁ * C₂ ≤ C₁ ^ 2 * C₂ ^ 2 := by
    have hm := mul_nonneg hprod0 (sub_nonneg.mpr hprod)
    nlinarith only [hm]
  have hCbig : 1000 ≤ C₀ := by
    nlinarith only [hC₀, hprod_sq, hprod]
  have hprodC : C₁ * C₂ ≤ C₀ := by
    nlinarith only [hC₀, hprod_sq, hprod]
  have hC₁C : C₁ ≤ C₀ := by
    have hm := mul_le_mul_of_nonneg_left hC₂ hC₁0
    nlinarith only [hm, hprodC]
  have hC₂C : C₂ ≤ C₀ := by
    have hm := mul_le_mul_of_nonneg_left hC₁ hC₂0
    nlinarith only [hm, hprodC]
  have hlreal : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hsreal : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlpos : 0 < (l : ℝ) := by linarith
  have hspos : 0 < (s : ℝ) := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hδsqpos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hδsq : δ ^ 2 ≤ δ := by
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
  have hδcube : δ ^ 3 ≤ δ := by
    calc
      δ ^ 3 = δ ^ 2 * δ := by ring
      _ ≤ δ * δ := mul_le_mul_of_nonneg_right hδsq hδ.le
      _ ≤ δ := by nlinarith only [hδsq]
  have hwδ : w * δ ^ 2 ≤ δ * w := by
    calc
      w * δ ^ 2 ≤ w * δ := mul_le_mul_of_nonneg_left hδsq hw.le
      _ = δ * w := mul_comm _ _
  have hβδ : β * δ ^ 2 ≤ δ * β := by
    calc
      β * δ ^ 2 ≤ β * δ := mul_le_mul_of_nonneg_left hδsq hβ.le
      _ = δ * β := mul_comm _ _
  have hroot0 : 0 ≤ Real.sqrt Λ₀ := Real.sqrt_nonneg _
  have hrootl_sq : (Real.sqrt Λ₀ * (l : ℝ)) ^ 2 ≤ 1 := by
    calc
      (Real.sqrt Λ₀ * (l : ℝ)) ^ 2 = Λ₀ * (l : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hΛ₀.le]
      _ ≤ 1 := hΛl
  have hrootl : Real.sqrt Λ₀ * (l : ℝ) ≤ 1 := by
    nlinarith [sq_nonneg (Real.sqrt Λ₀ * (l : ℝ) - 1)]
  have hrootinv : Real.sqrt Λ₀ ≤ 1 / (l : ℝ) :=
    (le_div_iff₀ hlpos).mpr hrootl
  have hΛlinv : Λ₀ * (l : ℝ) ≤ 1 / (l : ℝ) := by
    apply (le_div_iff₀ hlpos).mpr
    nlinarith only [hΛl]
  have hbase : C₀ ≤ w * (l : ℝ) * δ ^ 2 :=
    (div_le_iff₀ hδsqpos).mp hwl
  have hAl : C₁ / (l : ℝ) ≤ w * δ ^ 2 := by
    apply (div_le_iff₀ hlpos).mpr
    nlinarith only [hC₁C, hbase]
  have hApl : (C₁ * C₂) / (l : ℝ) ≤ w * δ ^ 2 := by
    apply (div_le_iff₀ hlpos).mpr
    nlinarith only [hprodC, hbase]
  have hAt : (C₁ * C₂) * Real.sqrt Λ₀ ≤ w * δ ^ 2 := by
    calc
      (C₁ * C₂) * Real.sqrt Λ₀ ≤ (C₁ * C₂) * (1 / (l : ℝ)) :=
        mul_le_mul_of_nonneg_left hrootinv hprod0
      _ = (C₁ * C₂) / (l : ℝ) := by ring
      _ ≤ w * δ ^ 2 := hApl
  have hAs : (C₁ * C₂) / (s : ℝ) ≤ w * δ ^ 2 := by
    calc
      (C₁ * C₂) / (s : ℝ) = (C₁ * C₂) * (1 / (s : ℝ)) := by ring
      _ ≤ (C₁ * C₂) * Real.sqrt Λ₀ :=
        mul_le_mul_of_nonneg_left hinv hprod0
      _ ≤ w * δ ^ 2 := hAt
  have hβbase : C₀ * Real.sqrt Λ₀ ≤ β * δ ^ 2 := by
    apply (div_le_iff₀ hδsqpos).mp
    calc
      (C₀ * Real.sqrt Λ₀) / δ ^ 2 =
          C₀ / δ ^ 2 * Real.sqrt Λ₀ := by ring
      _ ≤ β := hβscale
  have hBt : C₂ * Real.sqrt Λ₀ ≤ β * δ ^ 2 :=
    (mul_le_mul_of_nonneg_right hC₂C hroot0).trans hβbase
  have hBs : C₂ / (s : ℝ) ≤ β * δ ^ 2 := by
    calc
      C₂ / (s : ℝ) = C₂ * (1 / (s : ℝ)) := by ring
      _ ≤ C₂ * Real.sqrt Λ₀ := mul_le_mul_of_nonneg_left hinv hC₂0
      _ ≤ β * δ ^ 2 := hBt
  have ha1 : C₁ / (δ * (l : ℝ)) ≤ δ * w :=
    potential_div_scale hδ hlpos hAl
  have ha2 : C₂ / (δ * (s : ℝ)) * C₁ ≤ δ * w := by
    calc
      C₂ / (δ * (s : ℝ)) * C₁ =
          (C₁ * C₂) / (δ * (s : ℝ)) := by ring
      _ ≤ δ * w := potential_div_scale hδ hspos hAs
  have ha3 : Λ₀ * C₁ * (l : ℝ) ≤ δ * w := by
    calc
      Λ₀ * C₁ * (l : ℝ) = C₁ * (Λ₀ * (l : ℝ)) := by ring
      _ ≤ C₁ * (1 / (l : ℝ)) := mul_le_mul_of_nonneg_left hΛlinv hC₁0
      _ = C₁ / (l : ℝ) := by ring
      _ ≤ w * δ ^ 2 := hAl
      _ ≤ δ * w := hwδ
  have ha4 : Λ₀ * C₂ * (s : ℝ) * C₁ ≤ 2 * (δ * w) := by
    calc
      Λ₀ * C₂ * (s : ℝ) * C₁ = (C₁ * C₂) * (Λ₀ * (s : ℝ)) := by ring
      _ ≤ (C₁ * C₂) * (2 * Real.sqrt Λ₀) :=
        mul_le_mul_of_nonneg_left hΛs hprod0
      _ = 2 * ((C₁ * C₂) * Real.sqrt Λ₀) := by ring
      _ ≤ 2 * (w * δ ^ 2) :=
        mul_le_mul_of_nonneg_left hAt (by norm_num)
      _ ≤ 2 * (δ * w) :=
        mul_le_mul_of_nonneg_left hwδ (by norm_num)
  have hb1 : C₂ / (δ * (s : ℝ)) ≤ δ * β :=
    potential_div_scale hδ hspos hBs
  have hb2 : Λ₀ * C₂ * (s : ℝ) ≤ 2 * (δ * β) := by
    calc
      Λ₀ * C₂ * (s : ℝ) = C₂ * (Λ₀ * (s : ℝ)) := by ring
      _ ≤ C₂ * (2 * Real.sqrt Λ₀) :=
        mul_le_mul_of_nonneg_left hΛs hC₂0
      _ = 2 * (C₂ * Real.sqrt Λ₀) := by ring
      _ ≤ 2 * (β * δ ^ 2) :=
        mul_le_mul_of_nonneg_left hBt (by norm_num)
      _ ≤ 2 * (δ * β) :=
        mul_le_mul_of_nonneg_left hβδ (by norm_num)
  have hκ1 : κ ≤ 1 := hκδ.trans hδ1
  have hκsq : κ ^ 2 ≤ 1 := by
    have hm := mul_nonneg (sub_nonneg.mpr hκ1)
      (show 0 ≤ 1 + κ by linarith)
    nlinarith only [hm]
  have ha1nonneg : 0 ≤ C₁ / (δ * (l : ℝ)) := by positivity
  have ha5 :
      (2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) * (C₁ * (l : ℝ)) ≤
        8 * (δ * w) := by
    calc
      (2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) * (C₁ * (l : ℝ)) =
          8 * κ ^ 2 * (C₁ / (δ * (l : ℝ))) := by
        field_simp [ne_of_gt hδ, ne_of_gt hlpos] <;> ring
      _ ≤ 8 * 1 * (C₁ / (δ * (l : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hκsq (by norm_num)) ha1nonneg
      _ ≤ 8 * (δ * w) := by nlinarith only [ha1]
  have hone : 0 ≤ 1 + δ := by linarith
  have hone2 : 0 ≤ 1 + 2 * δ := by linarith
  have hone_le : 1 + δ ≤ 2 := by linarith
  have hone2_le : 1 + 2 * δ ≤ 3 := by linarith
  have honesq_le : (1 + δ) ^ 2 ≤ 4 := by
    nlinarith only [hδsq, hδ1]
  have hδw : 0 ≤ δ * w := mul_nonneg hδ.le hw.le
  have hδβ : 0 ≤ δ * β := mul_nonneg hδ.le hβ.le
  have ha1' :
      (1 + δ) ^ 2 * (C₁ / (δ * (l : ℝ))) ≤ 4 * (δ * w) := by
    calc
      (1 + δ) ^ 2 * (C₁ / (δ * (l : ℝ))) ≤
          (1 + δ) ^ 2 * (δ * w) :=
        mul_le_mul_of_nonneg_left ha1 (sq_nonneg _)
      _ ≤ 4 * (δ * w) := mul_le_mul_of_nonneg_right honesq_le hδw
  have ha2' :
      (1 + δ) * (C₂ / (δ * (s : ℝ)) * C₁) ≤ 2 * (δ * w) := by
    calc
      (1 + δ) * (C₂ / (δ * (s : ℝ)) * C₁) ≤ (1 + δ) * (δ * w) :=
        mul_le_mul_of_nonneg_left ha2 hone
      _ ≤ 2 * (δ * w) := mul_le_mul_of_nonneg_right hone_le hδw
  have ha5' :
      (1 + 2 * δ) *
          ((2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) * (C₁ * (l : ℝ))) ≤
        24 * (δ * w) := by
    calc
      (1 + 2 * δ) *
          ((2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) * (C₁ * (l : ℝ))) ≤
          (1 + 2 * δ) * (8 * (δ * w)) :=
        mul_le_mul_of_nonneg_left ha5 hone2
      _ ≤ 3 * (8 * (δ * w)) :=
        mul_le_mul_of_nonneg_right hone2_le (by positivity)
      _ = 24 * (δ * w) := by ring
  have hb1' :
      (1 + δ) * (C₂ / (δ * (s : ℝ))) ≤ 2 * (δ * β) := by
    calc
      (1 + δ) * (C₂ / (δ * (s : ℝ))) ≤ (1 + δ) * (δ * β) :=
        mul_le_mul_of_nonneg_left hb1 hone
      _ ≤ 2 * (δ * β) := mul_le_mul_of_nonneg_right hone_le hδβ
  have hcoefA :
      (1 + δ) ^ 2 * (C₁ / (δ * (l : ℝ))) +
          (1 + δ) * (C₂ / (δ * (s : ℝ)) * C₁) +
          2 * (Λ₀ * C₁ * (l : ℝ)) +
          2 * (Λ₀ * C₂ * (s : ℝ) * C₁) +
          (1 + 2 * δ) *
            ((2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) * (C₁ * (l : ℝ))) ≤
        36 * (δ * w) := by
    nlinarith only [ha1', ha2', ha3, ha4, ha5']
  have hcoefB :
      2 * ((1 + δ) * (C₂ / (δ * (s : ℝ)))) +
          4 * (Λ₀ * C₂ * (s : ℝ)) ≤
        12 * (δ * β) := by
    nlinarith only [hb1', hb2]
  have hcoefF : (1 + δ) ^ 3 ≤ 1 + 7 * δ := by
    nlinarith only [hδsq, hδcube]
  have hcoefQ : (1 + 2 * δ) * (1 + δ) ≤ 1 + 5 * δ := by
    nlinarith only [hδsq]
  have h40 : 40 * δ ≤ C₀ * δ :=
    mul_le_mul_of_nonneg_right (by linarith : (40 : ℝ) ≤ C₀) hδ.le
  have h36 : 36 * δ ≤ 1 + C₀ * δ := by
    nlinarith only [h40, hδ]
  have h12 : 12 * δ ≤ 1 + C₀ * δ := by
    nlinarith only [h40, hδ]
  have hFF : (1 + δ) ^ 3 ≤ 1 + C₀ * δ := by
    nlinarith only [hcoefF, h40, hδ]
  have hQQ : (1 + 2 * δ) * (1 + δ) ≤ 1 + C₀ * δ := by
    nlinarith only [hcoefQ, h40, hδ]
  have hAA :
      (1 + δ) ^ 2 * (C₁ / (δ * (l : ℝ))) +
          (1 + δ) * (C₂ / (δ * (s : ℝ)) * C₁) +
          2 * (Λ₀ * C₁ * (l : ℝ)) +
          2 * (Λ₀ * C₂ * (s : ℝ) * C₁) +
          (1 + 2 * δ) *
            ((2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) * (C₁ * (l : ℝ))) ≤
        (1 + C₀ * δ) * w := by
    apply hcoefA.trans
    calc
      36 * (δ * w) = (36 * δ) * w := by ring
      _ ≤ (1 + C₀ * δ) * w := mul_le_mul_of_nonneg_right h36 hw.le
  have hBB :
      2 * ((1 + δ) * (C₂ / (δ * (s : ℝ)))) +
          4 * (Λ₀ * C₂ * (s : ℝ)) ≤
        (1 + C₀ * δ) * β := by
    apply hcoefB.trans
    calc
      12 * (δ * β) = (12 * δ) * β := by ring
      _ ≤ (1 + C₀ * δ) * β := mul_le_mul_of_nonneg_right h12 hβ.le
  calc
    (1 + δ) *
          ((1 + δ) * ((1 + δ) * F + C₁ / (δ * l) * A) +
            C₂ / (δ * s) * (2 * B + C₁ * A)) +
        Λ₀ * (2 * (C₁ * l * A) + 2 * (C₂ * s * (2 * B + C₁ * A))) +
        (1 + 2 * δ) *
          ((1 + δ) * Q +
            (2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) * (C₁ * l * A)) =
        (1 + δ) ^ 3 * F +
          ((1 + δ) ^ 2 * (C₁ / (δ * (l : ℝ))) +
            (1 + δ) * (C₂ / (δ * (s : ℝ)) * C₁) +
            2 * (Λ₀ * C₁ * (l : ℝ)) +
            2 * (Λ₀ * C₂ * (s : ℝ) * C₁) +
            (1 + 2 * δ) *
              ((2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) * (C₁ * (l : ℝ)))) * A +
          (2 * ((1 + δ) * (C₂ / (δ * (s : ℝ)))) +
            4 * (Λ₀ * C₂ * (s : ℝ))) * B +
          ((1 + 2 * δ) * (1 + δ)) * Q := by ring
    _ ≤ (1 + C₀ * δ) * F + ((1 + C₀ * δ) * w) * A +
          ((1 + C₀ * δ) * β) * B + (1 + C₀ * δ) * Q := by
      exact add_le_add
        (add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_right hFF hF)
            (mul_le_mul_of_nonneg_right hAA hA))
          (mul_le_mul_of_nonneg_right hBB hB))
        (mul_le_mul_of_nonneg_right hQQ hQ)
    _ = (1 + C₀ * δ) * (F + w * A + β * B + Q) := by ring

/-- **Lemma A.6** on a cycle. The bonds are free, weak (`W`) or dropped (`D`), `ϑ` is the angle between `χ(n)` and
`χ(n+1)`, `π(n)` the phase of `⟨χ(n+1), χ(n)⟩`, and `V` the potential. -/
theorem lemma_A_6 : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (L : ℕ) [NeZero L] (π : ZMod L → ℂ) (g : ZMod L → ℂ) (W D : Finset (ZMod L))
    (χ : ZMod L → Fin 2 → ℂ) (ϑ V : ZMod L → ℝ) (l : ℕ) (δ κ w β Λ₀ : ℝ),
    (∀ n, ‖π n‖ = 1) → 2 ≤ l → 4 * l ≤ L → 0 < δ → δ < 1 / 8 → 0 ≤ κ → κ ≤ δ → 0 < w → w ≤ 1 → 0 < β →
    0 < Λ₀ → Λ₀ ≤ 1 → Disjoint W D → Separated l W →
    C₀ / δ ^ 2 ≤ w * l → Λ₀ * (l : ℝ) ^ 2 ≤ 1 → C₀ / δ ^ 2 * Real.sqrt Λ₀ ≤ β →
    (∀ n, ip (χ n) (χ n) = 1) →
    (∀ n, n ∉ D → 0 ≤ ϑ n ∧ ϑ n ≤ 2 * κ / l ∧ ip (χ (n + 1)) (χ n) = (Real.cos (ϑ n) : ℂ) * π n) →
    (∀ n, 0 ≤ V n ∧ V n ≤ 4 * κ ^ 2 / (l : ℝ) ^ 2) → (∀ n, n ∉ D → alpha0 * ϑ n ^ 2 ≤ V (n + 1)) →
    ∃ h : ZMod L → ℂ, (∀ n ∈ ends D, h n = 0) ∧
      lineX χ h + Λ₀ * ∑ n, ‖g n - h n‖ ^ 2 ≤
        (1 + C₀ * δ) * (∑ n ∈ (W ∪ D)ᶜ, ‖dif π g n‖ ^ 2 + w * ∑ n ∈ W, ‖dif π g n‖ ^ 2 +
          β * ∑ n ∈ ends D, ‖g n‖ ^ 2 + ∑ n, V n * ‖g n‖ ^ 2) := by
  classical
  obtain ⟨C₁, hC₁, weak⟩ := HubbardDoping.Line.weak_step
  obtain ⟨C₂, hC₂, shrink⟩ := shrink_step
  have hC₁0 : 0 ≤ C₁ := by linarith
  have hC₂0 : 0 ≤ C₂ := by linarith
  let C₀ : ℝ := 1000 * C₁ ^ 2 * C₂ ^ 2
  have hC₀ : 1 ≤ C₀ := by
    have hs₁ : 1 ≤ C₁ ^ 2 := by nlinarith [sq_nonneg (C₁ - 1)]
    have hs₂ : 1 ≤ C₂ ^ 2 := by nlinarith [sq_nonneg (C₂ - 1)]
    have hm := mul_le_mul_of_nonneg_left hs₂ (sq_nonneg C₁)
    dsimp only [C₀]
    nlinarith
  refine ⟨C₀, hC₀, ?_⟩
  intro L inst π g W D χ ϑ V l δ κ w β Λ₀
    hπ hl hL hδ hδsmall hκ hκδ hw hw1 hβ hΛ₀ hΛ₀1
    hWD hsep hwl hΛl hβscale hχ hang hV hVα
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨s, hs, hinv, hΛs⟩ := potential_scale hΛ₀ hΛ₀1
  obtain ⟨g₁, hg₁W, hg₁F, hg₁dist, hg₁ends⟩ :=
    weak L ℂ π g W D l δ hπ hl hL hδ hδ1 hWD hsep
  obtain ⟨h, hhends, hhpoint, hhgrad, hhdist⟩ :=
    shrink L π g₁ D s δ hπ (by omega) hs hδ hδ1
  let F : ℝ := ∑ n ∈ (W ∪ D)ᶜ, ‖dif π g n‖ ^ 2
  let A : ℝ := ∑ n ∈ W, ‖dif π g n‖ ^ 2
  let B : ℝ := ∑ n ∈ ends D, ‖g n‖ ^ 2
  let Q : ℝ := ∑ n, V n * ‖g n‖ ^ 2
  let G : ℝ :=
    (1 + δ) * ((1 + δ) * F + C₁ / (δ * l) * A) +
      C₂ / (δ * s) * (2 * B + C₁ * A)
  let R : ℝ :=
    2 * (C₁ * l * A) + 2 * (C₂ * s * (2 * B + C₁ * A))
  let P : ℝ :=
    (1 + δ) * Q +
      (2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) * (C₁ * l * A)
  have hF : 0 ≤ F := by
    dsimp only [F]
    exact Finset.sum_nonneg (fun n hn => sq_nonneg _)
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact Finset.sum_nonneg (fun n hn => sq_nonneg _)
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact Finset.sum_nonneg (fun n hn => sq_nonneg _)
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    exact Finset.sum_nonneg (fun n hn => mul_nonneg (hV n).1 (sq_nonneg _))
  have hsplit :
      ∑ n ∈ Dᶜ, ‖dif π g₁ n‖ ^ 2 =
        ∑ n ∈ (W ∪ D)ᶜ, ‖dif π g₁ n‖ ^ 2 := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      simp only [Finset.mem_compl, Finset.mem_union, not_or] at hn ⊢
      exact hn.2
    · intro n hnD hnfree
      have hnW : n ∈ W := by
        by_contra hnot
        apply hnfree
        apply Finset.mem_compl.mpr
        intro hnunion
        rcases Finset.mem_union.mp hnunion with hnW | hnD'
        · exact hnot hnW
        · exact (Finset.mem_compl.mp hnD) hnD'
      simp [hg₁W n hnW]
  have hgF :
      ∑ n ∈ Dᶜ, ‖dif π g₁ n‖ ^ 2 ≤
        (1 + δ) * F + C₁ / (δ * l) * A := by
    rw [hsplit]
    exact hg₁F
  have hdiv : 0 ≤ C₂ / (δ * (s : ℝ)) := by positivity
  have hgrad : ∑ n, ‖dif π h n‖ ^ 2 ≤ G := by
    dsimp only [G]
    exact hhgrad.trans
      (add_le_add
        (mul_le_mul_of_nonneg_left hgF (by linarith))
        (mul_le_mul_of_nonneg_left hg₁ends hdiv))
  have hdist₀ :
      ∑ n, ‖g n - h n‖ ^ 2 ≤
        2 * ∑ n, ‖g₁ n - g n‖ ^ 2 +
          2 * ∑ n, ‖g₁ n - h n‖ ^ 2 := by
    calc
      ∑ n, ‖g n - h n‖ ^ 2 ≤
          ∑ n, (2 * ‖g₁ n - g n‖ ^ 2 + 2 * ‖g₁ n - h n‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro n hn
        have ht := potential_two (g n - g₁ n) (g₁ n - h n)
        have he : (g n - g₁ n) + (g₁ n - h n) = g n - h n := by ring
        rw [he, norm_sub_rev (g n) (g₁ n)] at ht
        exact ht
      _ = 2 * ∑ n, ‖g₁ n - g n‖ ^ 2 +
          2 * ∑ n, ‖g₁ n - h n‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hdist₁ :
      ∑ n, ‖g₁ n - h n‖ ^ 2 ≤
        C₂ * (s : ℝ) * (2 * B + C₁ * A) := by
    exact hhdist.trans
      (mul_le_mul_of_nonneg_left hg₁ends (by positivity))
  have hdist : ∑ n, ‖g n - h n‖ ^ 2 ≤ R := by
    dsimp only [R]
    exact hdist₀.trans
      (add_le_add
        (mul_le_mul_of_nonneg_left hg₁dist (by norm_num))
        (mul_le_mul_of_nonneg_left hdist₁ (by norm_num)))
  have hpot : ∑ n, V n * ‖h n‖ ^ 2 ≤ P := by
    dsimp only [P]
    calc
      ∑ n, V n * ‖h n‖ ^ 2 ≤ ∑ n, V n * ‖g₁ n‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        have hp := hhpoint n
        have hn0 := norm_nonneg (h n)
        have hg0 := norm_nonneg (g₁ n)
        have hsquare : ‖h n‖ ^ 2 ≤ ‖g₁ n‖ ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left hsquare (hV n).1
      _ ≤ (1 + δ) * Q +
          (2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) *
            ∑ n, ‖g₁ n - g n‖ ^ 2 :=
        potential_compare V g g₁ (4 * κ ^ 2 / (l : ℝ) ^ 2) δ hδ hδ1 hV
      _ ≤ (1 + δ) * Q +
          (2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) * (C₁ * l * A) := by
        have hcoef :
            0 ≤ (2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) := by positivity
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hg₁dist hcoef)
  have hline :=
    potential_lineX π χ h ϑ V D l δ κ hπ hl hδ hδ1 hκδ hχ hang hVα hhends
  have htotal :
      lineX χ h + Λ₀ * ∑ n, ‖g n - h n‖ ^ 2 ≤
        (1 + δ) * G + Λ₀ * R + (1 + 2 * δ) * P := by
    calc
      lineX χ h + Λ₀ * ∑ n, ‖g n - h n‖ ^ 2 ≤
          ((1 + δ) * ∑ n, ‖dif π h n‖ ^ 2 +
            (1 + 2 * δ) * ∑ n, V n * ‖h n‖ ^ 2) +
              Λ₀ * ∑ n, ‖g n - h n‖ ^ 2 :=
        add_le_add hline le_rfl
      _ ≤ ((1 + δ) * G + (1 + 2 * δ) * P) + Λ₀ * R :=
        add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_left hgrad (by linarith))
            (mul_le_mul_of_nonneg_left hpot (by linarith)))
          (mul_le_mul_of_nonneg_left hdist hΛ₀.le)
      _ = (1 + δ) * G + Λ₀ * R + (1 + 2 * δ) * P := by ring
  have harith :=
    potential_arithmetic C₁ C₂ C₀ l s δ κ w β Λ₀ F A B Q
      hC₁ hC₂ (le_refl _) hl hs hδ hδsmall hκ hκδ hw hw1 hβ
      hΛ₀ hΛ₀1 hwl hΛl hβscale hinv hΛs hF hA hB hQ
  exact ⟨h, hhends, htotal.trans harith⟩

end HubbardTexture
