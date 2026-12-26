-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Body.Transport
public import HubbardTexture.Limit.Bounded
public import HubbardDoping.Body.Pauli
public import HubbardDoping.Body.Windows
public import HubbardDoping.Body.Reduce

/-! # Windows, and the trace (Appendix A, Steps 3 and 4) -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin (ip)
open HubbardDoping.Body

variable {L : ℕ} [NeZero L]

private lemma shift_sum (S : T3 L) (f : T3 L → ℝ) : ∑ x, f (x + S) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight S) f

omit [NeZero L] in
private lemma window_steps {n : ℕ} (z : Fin n → T3 L → ℝ) {k : ℝ}
    (hk : ∀ x a, ∑ α, (z α (x + Pi.single a 1) - z α x) ^ 2 ≤ k) (a : Fin 3) (s : ℕ) (x : T3 L) :
    ∑ α, (z α (x + Pi.single a (s : ZMod L)) - z α x) ^ 2 ≤ (s : ℝ) ^ 2 * k := by
  have hstep : ∀ i : ℕ, (x + Pi.single a ((i + 1 : ℕ) : ZMod L) : T3 L) = x + Pi.single a (i : ZMod L) + Pi.single a 1 := by
    intro i
    rw [add_assoc, ← Pi.single_add]
    push_cast
    rfl
  have h1 : ∀ α, (z α (x + Pi.single a (s : ZMod L)) - z α x) ^ 2 ≤
      s * ∑ i ∈ Finset.range s, (z α (x + Pi.single a (i : ZMod L) + Pi.single a 1) - z α (x + Pi.single a (i : ZMod L))) ^ 2 := by
    intro α
    have h2 : z α (x + Pi.single a (s : ZMod L)) - z α x =
        ∑ i ∈ Finset.range s, (z α (x + Pi.single a (i : ZMod L) + Pi.single a 1) - z α (x + Pi.single a (i : ZMod L))) := by
      have h3 := Finset.sum_range_sub (fun i : ℕ => z α (x + Pi.single a (i : ZMod L))) s
      simp only [hstep] at h3
      rw [h3]
      simp
    rw [h2]
    have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.range s)
      (f := fun i : ℕ => z α (x + Pi.single a (i : ZMod L) + Pi.single a 1) - z α (x + Pi.single a (i : ZMod L)))
    rwa [Finset.card_range] at h4
  refine (Finset.sum_le_sum fun α _ => h1 α).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h5 : ∑ i ∈ Finset.range s, ∑ α, (z α (x + Pi.single a (i : ZMod L) + Pi.single a 1) -
      z α (x + Pi.single a (i : ZMod L))) ^ 2 ≤ s * k := by
    refine (Finset.sum_le_sum fun i _ => hk _ a).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc _ ≤ (s : ℝ) * (s * k) := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg s)
    _ = _ := by ring

/-- The partition into windows costs `k` in the form. -/
theorem window_ims {n : ℕ} (χ F : T3 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1) (z : Fin n → T3 L → ℝ) {k : ℝ}
    (hz : ∀ x, ∑ α, z α x ^ 2 = 1) (hk : ∀ x a, ∑ α, (z α (x + Pi.single a 1) - z α x) ^ 2 ≤ k) (a : Fin 3) (s : ℕ)
    (hs : 1 ≤ s) :
    ∑ α, torQ χ (fun x => (z α x : ℂ) • F x) a s ≤ torQ χ F a s + k * ∑ x, sq2 (F x) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hst := window_steps z hk a s
  have hk0 : 0 ≤ k := le_trans (Finset.sum_nonneg fun α _ => sq_nonneg _) (hk 0 a)
  unfold torQ
  generalize (Pi.single a (s : ZMod L) : T3 L) = S at hst ⊢
  have h1 : ∀ ψ : Fin 2 → ℂ, ip ψ ψ = 1 → ∀ x, ∑ α, formA ψ ((z α (x + S) : ℂ) • F (x + S) - (z α x : ℂ) • F x) ≤
      formA ψ (F (x + S) - F x) + (s : ℝ) ^ 2 * k / 2 * (sq2 (F (x + S)) + sq2 (F x)) := by
    intro ψ hψ x
    refine (formA_ims ψ (fun α => z α (x + S)) (fun α => z α x) (hz _) (hz x) (hst x) _ _).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add (formA_le hψ _) (formA_le hψ _)) (by positivity)
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∑ x, ∑ α, (formA (χ x) ((z α (x + S) : ℂ) • F (x + S) - (z α x : ℂ) • F x) +
      formA (χ (x + S)) ((z α (x + S) : ℂ) • F (x + S) - (z α x : ℂ) • F x)) ≤
      ∑ x, (formA (χ x) (F (x + S) - F x) + formA (χ (x + S)) (F (x + S) - F x)) + 2 * (s : ℝ) ^ 2 * k * ∑ x, sq2 (F x) := by
    have h3 := shift_sum S fun x => sq2 (F x)
    have h4 : 2 * (s : ℝ) ^ 2 * k * ∑ x, sq2 (F x) = ∑ x, (s : ℝ) ^ 2 * k * (sq2 (F (x + S)) + sq2 (F x)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, h3]
      ring
    rw [h4, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_add_distrib]
    have h5 := h1 _ (hχ x) x
    have h6 := h1 _ (hχ (x + S)) x
    linarith
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  rw [mul_add]
  congr 1
  field_simp

/-- `P = |χ⟩⟨χ|`. -/
private def rankOne (χ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => χ i * star (χ j)

private lemma rankOne_mulVec (χ u : Fin 2 → ℂ) : (rankOne χ).mulVec u = fun i => ip χ u * χ i := by
  funext i
  simp only [rankOne, Matrix.mulVec, dotProduct, Matrix.of_apply, ip, Fin.sum_univ_two, Pi.star_apply]
  ring

private lemma sq2_of_unit {χ : Fin 2 → ℂ} (h : ip χ χ = 1) : sq2 χ = 1 := by
  have e : ip χ χ = ((sq2 χ : ℝ) : ℂ) := by
    simp only [ip, sq2, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
    push_cast
    ring
  rw [e] at h
  exact_mod_cast h

private lemma sq2_mul (c : ℂ) (u : Fin 2 → ℂ) : sq2 (fun i => c * u i) = ‖c‖ ^ 2 * sq2 u := by
  simp only [sq2, norm_mul, mul_pow, Finset.mul_sum]

private lemma rankOne_proj {χ : Fin 2 → ℂ} (h : ip χ χ = 1) : IsProj (rankOne χ) ∧ (rankOne χ).trace.re ≤ 1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i j
    simp only [rankOne, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_star]
    ring
  · ext i j
    have h' := h
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply] at h'
    simp only [rankOne, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
    linear_combination (χ i * star (χ j)) * h'
  · have h' := h
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply] at h'
    have e : (rankOne χ).trace = 1 := by
      simp only [rankOne, Matrix.trace, Matrix.diag, Matrix.of_apply, Fin.sum_univ_two]
      linear_combination h'
    rw [e]
    simp

private lemma zero_proj : IsProj (0 : Matrix (Fin 2) (Fin 2) ℂ) ∧ (0 : Matrix (Fin 2) (Fin 2) ℂ).trace.re ≤ 1 := by
  refine ⟨⟨by simp, by simp⟩, by simp⟩

private lemma formP_rankOne {χ : Fin 2 → ℂ} (h : ip χ χ = 1) (u : Fin 2 → ℂ) : formP (rankOne χ) u = formA χ u := by
  unfold formP formA
  rw [rankOne_mulVec, sq2_mul, sq2_of_unit h, mul_one]

private lemma formP_zero_le (χ u : Fin 2 → ℂ) : formP 0 u ≤ formA χ u := by
  have : sq2 (Matrix.mulVec (0 : Matrix (Fin 2) (Fin 2) ℂ) u) = 0 := by simp [sq2]
  unfold formP
  rw [this, mul_zero, add_zero]
  exact alpha_sq2_le χ u

private lemma cauchy2 (u w : Fin 2 → ℂ) : ‖ip u w‖ ^ 2 ≤ sq2 u * sq2 w := by
  have e3 : ‖ip u w‖ ^ 2 + ‖u 0 * w 1 - u 1 * w 0‖ ^ 2 = sq2 u * sq2 w := by
    simp only [sq2, ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have : 0 ≤ ‖u 0 * w 1 - u 1 * w 0‖ ^ 2 := sq_nonneg _
  linarith

/-- The one-particle density matrix, for coefficients on a set `N` of sites. -/
private lemma density {V N : Type*} [Fintype V] [DecidableEq V] [Fintype N] (sg : V → V → ℝ) (hsq : ∀ z x, sg z x * sg z x = 1)
    (ha : ∀ z x, z ≠ x → sg x z = -sg z x) (F : Finset V → ℂ) (g : N → V) (hg : Function.Injective g) (d : N → ℂ) :
    ∑ Y : Finset V, ‖∑ v, d v * amp sg F Y (g v)‖ ^ 2 ≤ (∑ v, ‖d v‖ ^ 2) * ∑ X : Finset V, ‖F X‖ ^ 2 := by
  obtain ⟨b, hb1, hb2⟩ : ∃ b : V → ℂ, (∀ v, b (g v) = d v) ∧ ∀ x, x ∉ Set.range g → b x = 0 :=
    ⟨Function.extend g d (fun _ => 0), fun v => hg.extend_apply _ _ v, fun x hx => Function.extend_apply' _ _ _ hx⟩
  have e1 : ∀ Y : Finset V, ∑ v, d v * amp sg F Y (g v) = ∑ x, b x * amp sg F Y x := fun Y =>
    Fintype.sum_of_injective g hg _ _ (fun x hx => by rw [hb2 x hx, zero_mul]) (fun v => by rw [hb1])
  have e2 : ∑ v, ‖d v‖ ^ 2 = ∑ x, ‖b x‖ ^ 2 :=
    Fintype.sum_of_injective g hg _ _ (fun x hx => by rw [hb2 x hx]; simp) (fun v => by rw [hb1])
  simp only [e1]
  rw [e2]
  exact pauli_bound sg hsq ha F b

private lemma formA_smul (χ : Fin 2 → ℂ) (c : ℂ) (u : Fin 2 → ℂ) : formA χ (c • u) = ‖c‖ ^ 2 * formA χ u := by
  have h1 : ip χ (c • u) = c * ip χ u := by
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : sq2 (c • u) = ‖c‖ ^ 2 * sq2 u := sq2_mul c u
  unfold formA
  rw [h1, h2, norm_mul]
  ring

private lemma torQbar_smul (n₀ s₀ : ℕ) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (χ F : T3 L → Fin 2 → ℂ) (c : ℂ) :
    torQbar n₀ s₀ χ (fun x => c • F x) = ‖c‖ ^ 2 * torQbar n₀ s₀ χ F := by
  unfold torQbar
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := scaleAvg_affine n₀ s₀ hn hs (torQ χ F a) (‖c‖ ^ 2) 0
  rw [add_zero] at h1
  rw [← h1]
  congr 1
  funext s
  unfold torQ
  rw [add_zero, mul_left_comm]
  refine congrArg (fun t => 1 / (2 * (s : ℝ) ^ 2) * t) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show c • F (x + Pi.single a (s : ZMod L)) - c • F x = c • (F (x + Pi.single a (s : ZMod L)) - F x) from
    (smul_sub c _ _).symm, formA_smul, formA_smul]
  ring

omit [NeZero L] in
private lemma torCh_inj (c : T3 L) (m : Fin 3 → ℕ) (hm : ∀ j, m j ≤ L) {v v' : Z3} (hv : v ∈ boxZ m) (hv' : v' ∈ boxZ m)
    (h : torCh c v = torCh c v') : v = v' := by
  funext j
  have h1 : c j + ((v j : ℤ) : ZMod L) = c j + ((v' j : ℤ) : ZMod L) := congrFun h j
  have h3 : v j % (L : ℤ) = v' j % (L : ℤ) := (ZMod.intCast_eq_intCast_iff _ _ _).1 (add_left_cancel h1)
  have h4 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hv j)
  have h5 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hv' j)
  have h6 := hm j
  rwa [Int.emod_eq_of_lt h4.1 (by omega), Int.emod_eq_of_lt h5.1 (by omega)] at h3

open Classical in
/-- Proposition A.4 for one window and a function `F` of norm at most one. -/
private lemma window_trace_one (n₀ : ℕ) (hn : 1 ≤ n₀) (ζ : ℝ) (hζ : 0 < ζ) : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ L : ℕ) [NeZero L] (Ω : Finset (T3 L)) (sg : T3 L → T3 L → ℝ) (F : Finset (T3 L) → ℂ)
      (χ : T3 L → Fin 2 → ℂ) (c : T3 L) (m : Fin 3 → ℕ) (M : ℕ) (z : T3 L → ℝ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
      η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η → 2 ^ (n₀ + 2) * s₀ ≤ L → 2 * M + 2 ≤ L →
      (∀ j, m j ≤ M) → (∀ x, z x ≠ 0 → ∃ v ∈ boxZ m, x = torCh c v) → (∀ x, |z x| ≤ 1) → IsSignRule sg →
      (∀ x, ip (χ x) (χ x) = 1) → ∑ X, ‖F X‖ ^ 2 ≤ 1 →
      μ * ∑ Y, ∑ x ∈ Ω, z x ^ 2 * ‖amp sg F Y x‖ ^ 2 -
          (1 + ζ) * L13 * μ ^ (5 / 2 : ℝ) * (∑ v ∈ boxZ m, if torCh c v ∈ Ω then 1 else 0) ≤
        ∑ Y, torQbar n₀ s₀ χ (fun x => (z x : ℂ) • if x ∈ Ω then fun i => χ x i * amp sg F Y x else 0) := by
  obtain ⟨η₀, hη₀, H⟩ := prop_A_4 n₀ hn ζ hζ
  refine ⟨η₀, hη₀, fun η hη hηη => ?_⟩
  obtain ⟨μ₀, hμ₀, H⟩ := H η hη hηη
  refine ⟨μ₀, hμ₀, ?_⟩
  intro μ s₀ L _ Ω sg F χ c m M z hμ hμμ hs₀ h1 h2 hL hML hm hz hz1 hsg hχ hF
  have hmL : ∀ j, m j ≤ L := fun j => (hm j).trans (by omega)
  -- the window as a subset of `ℤ³`
  obtain ⟨Ωh, hΩh⟩ : ∃ Ωh : Finset Z3, Ωh = (boxZ m).filter fun v => torCh c v ∈ Ω := ⟨_, rfl⟩
  have memΩ : ∀ v, v ∈ Ωh ↔ v ∈ boxZ m ∧ torCh c v ∈ Ω := fun v => by rw [hΩh, Finset.mem_filter]
  obtain ⟨P, hP⟩ : ∃ P : Z3 → Matrix (Fin 2) (Fin 2) ℂ, ∀ v, P v = if v ∈ Ωh then rankOne (χ (torCh c v)) else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Finset (T3 L) → T3 L → Fin 2 → ℂ, ∀ Y, G Y = fun x => (z x : ℂ) • if x ∈ Ω then
    fun i => χ x i * amp sg F Y x else 0 := ⟨_, fun _ => rfl⟩
  have hG1 : ∀ Y x, x ∈ Ω → G Y x = fun i => (z x * amp sg F Y x : ℂ) * χ x i := by
    intro Y x hx
    funext i
    simp only [hG, ite_eq_left hx, Pi.smul_apply, smul_eq_mul]
    ring
  have hG2 : ∀ Y x, x ∉ Ω → G Y x = 0 := by
    intro Y x hx
    simp only [hG, ite_eq_right hx, smul_zero]
  let e := (Fintype.equivFin (Finset (T3 L))).symm
  have key := H μ s₀ hμ hμμ hs₀ h1 h2 Ωh P (Fintype.card (Finset (T3 L)))
    (fun i v => if v ∈ boxZ m then G (e i) (torCh c v) else 0)
    (fun v => by
      rw [hP]
      split_ifs
      · exact rankOne_proj (hχ _)
      · exact zero_proj)
    (fun v hv => by rw [hP, ite_eq_right hv])
    (fun i v => by
      by_cases hv : v ∈ Ωh
      · obtain ⟨hv1, hv2⟩ := (memΩ v).1 hv
        simp only [hP, ite_eq_left hv, ite_eq_left hv1, hG1 _ _ hv2]
        rw [rankOne_mulVec]
        funext j
        have h3 : ip (χ (torCh c v)) (fun i' => (z (torCh c v) * amp sg F (e i) (torCh c v) : ℂ) * χ (torCh c v) i') =
            z (torCh c v) * amp sg F (e i) (torCh c v) * ip (χ (torCh c v)) (χ (torCh c v)) := by
          simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply]
          ring
        rw [h3, hχ, mul_one]
      · rw [hP, ite_eq_right hv, Matrix.zero_mulVec]
        by_cases hv1 : v ∈ boxZ m
        · have hv2 : torCh c v ∉ Ω := fun h => hv ((memΩ v).2 ⟨hv1, h⟩)
          rw [ite_eq_left hv1, hG2 _ _ hv2]
        · rw [ite_eq_right hv1])
    (fun φ => by
      have h3 : ∀ Y : Finset (T3 L), ∑ v ∈ Ωh, star (φ v) ⬝ᵥ (if v ∈ boxZ m then G Y (torCh c v) else 0) =
          ∑ v : ↥Ωh, (z (torCh c v.1) * ip (φ v.1) (χ (torCh c v.1)) : ℂ) * amp sg F Y (torCh c v.1) := by
        intro Y
        rw [← Finset.sum_coe_sort Ωh]
        refine Finset.sum_congr rfl fun v _ => ?_
        obtain ⟨hv1, hv2⟩ := (memΩ v.1).1 v.2
        rw [ite_eq_left hv1, hG1 _ _ hv2]
        simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply]
        ring
      have h4 := density sg hsg.1 hsg.2 F (fun v : ↥Ωh => torCh c v.1)
        (fun v v' h => Subtype.ext (torCh_inj c m hmL ((memΩ v.1).1 v.2).1 ((memΩ v'.1).1 v'.2).1 h))
        (fun v => (z (torCh c v.1) * ip (φ v.1) (χ (torCh c v.1)) : ℂ))
      have h5 : ∑ v : ↥Ωh, ‖(z (torCh c v.1) * ip (φ v.1) (χ (torCh c v.1)) : ℂ)‖ ^ 2 ≤ ∑ v ∈ Ωh, sq2 (φ v) := by
        rw [← Finset.sum_coe_sort Ωh]
        refine Finset.sum_le_sum fun v _ => ?_
        have h6 := cauchy2 (φ v.1) (χ (torCh c v.1))
        rw [sq2_of_unit (hχ _), mul_one] at h6
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        have h7 : |z (torCh c v.1)| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (hz1 _)
        exact (mul_le_of_le_one_left (sq_nonneg _) h7).trans h6
      have h8 : 0 ≤ ∑ v : ↥Ωh, ‖(z (torCh c v.1) * ip (φ v.1) (χ (torCh c v.1)) : ℂ)‖ ^ 2 :=
        Finset.sum_nonneg fun v _ => sq_nonneg _
      have h9 : ∑ i, ‖∑ v ∈ Ωh, star (φ v) ⬝ᵥ (if v ∈ boxZ m then G (e i) (torCh c v) else 0)‖ ^ 2 =
          ∑ Y, ‖∑ v ∈ Ωh, star (φ v) ⬝ᵥ (if v ∈ boxZ m then G Y (torCh c v) else 0)‖ ^ 2 :=
        Equiv.sum_comp e fun Y => ‖∑ v ∈ Ωh, star (φ v) ⬝ᵥ (if v ∈ boxZ m then G Y (torCh c v) else 0)‖ ^ 2
      rw [h9]
      simp only [h3]
      exact h4.trans ((mul_le_of_le_one_right h8 hF).trans h5))
  -- the left side
  have hcard : (Ωh.card : ℝ) = ∑ v ∈ boxZ m, if torCh c v ∈ Ω then (1 : ℝ) else 0 := by
    rw [hΩh, Finset.card_filter]
    push_cast
    rfl
  have hleft : ∀ Y, ∑ v ∈ Ωh, sq2 (if v ∈ boxZ m then G Y (torCh c v) else 0) = ∑ x ∈ Ω, z x ^ 2 * ‖amp sg F Y x‖ ^ 2 := by
    intro Y
    have h3 : ∑ v ∈ Ωh, sq2 (if v ∈ boxZ m then G Y (torCh c v) else 0) =
        ∑ v ∈ Ωh, z (torCh c v) ^ 2 * ‖amp sg F Y (torCh c v)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨hv1, hv2⟩ := (memΩ v).1 hv
      rw [ite_eq_left hv1, hG1 _ _ hv2, sq2_mul, sq2_of_unit (hχ _), mul_one, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    rw [h3, ← Finset.sum_image (s := Ωh) (g := torCh c) (f := fun x => z x ^ 2 * ‖amp sg F Y x‖ ^ 2) fun v hv v' hv' h =>
      torCh_inj c m hmL ((memΩ v).1 hv).1 ((memΩ v').1 hv').1 h]
    refine Finset.sum_subset (fun x hx => ?_) fun x hx hnx => ?_
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      exact ((memΩ v).1 hv).2
    · by_contra hne
      obtain ⟨v, hv, hxv⟩ := hz x fun h0 => hne (by simp [h0])
      exact hnx (Finset.mem_image.2 ⟨v, (memΩ v).2 ⟨hv, hxv ▸ hx⟩, hxv.symm⟩)
  have hl2 : ∑ i, ∑ v ∈ Ωh, sq2 (if v ∈ boxZ m then G (e i) (torCh c v) else 0) =
      ∑ Y, ∑ x ∈ Ω, z x ^ 2 * ‖amp sg F Y x‖ ^ 2 := by
    rw [← Finset.sum_congr rfl fun Y _ => hleft Y]
    exact Equiv.sum_comp e fun Y => ∑ v ∈ Ωh, sq2 (if v ∈ boxZ m then G Y (torCh c v) else 0)
  -- the right side
  have hp2 : 2 ^ (n₀ + 2) * s₀ = 4 * (2 ^ n₀ * s₀) := by rw [pow_add]; ring
  have hright : ∀ Y, latQbar n₀ s₀ P (fun v => if v ∈ boxZ m then G Y (torCh c v) else 0) ≤ torQbar n₀ s₀ χ (G Y) := by
    intro Y
    refine Finset.sum_le_sum fun a _ => scaleAvg_mono n₀ s₀ fun s _ hs => ?_
    refine latQ_le_torQ c m M hm χ (G Y) P (fun v u => ?_) (fun x hx => ?_) a s (by omega)
    · rw [hP]
      split_ifs
      · exact (formP_rankOne (hχ _) u).le
      · exact formP_zero_le _ u
    · refine hz x fun h0 => hx ?_
      simp only [hG, h0, Complex.ofReal_zero, zero_smul]
  have hr2 : ∑ i, latQbar n₀ s₀ P (fun v => if v ∈ boxZ m then G (e i) (torCh c v) else 0) ≤ ∑ Y, torQbar n₀ s₀ χ (G Y) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun Y _ => hright Y)
    exact Equiv.sum_comp e fun Y => latQbar n₀ s₀ P (fun v => if v ∈ boxZ m then G Y (torCh c v) else 0)
  rw [hl2, hcard] at key
  have := key.trans hr2
  simpa only [hG] using this

open Classical in
/-- Proposition A.4 for one window. -/
theorem window_trace (n₀ : ℕ) (hn : 1 ≤ n₀) (ζ : ℝ) (hζ : 0 < ζ) : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ (μ : ℝ) (s₀ L : ℕ) [NeZero L] (Ω : Finset (T3 L)) (sg : T3 L → T3 L → ℝ) (F : Finset (T3 L) → ℂ)
      (χ : T3 L → Fin 2 → ℂ) (c : T3 L) (m : Fin 3 → ℕ) (M : ℕ) (z : T3 L → ℝ), 0 < μ → μ ≤ μ₀ → 1 ≤ s₀ →
      η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η → 2 ^ (n₀ + 2) * s₀ ≤ L → 2 * M + 2 ≤ L →
      (∀ j, m j ≤ M) → (∀ x, z x ≠ 0 → ∃ v ∈ boxZ m, x = torCh c v) → (∀ x, |z x| ≤ 1) → IsSignRule sg →
      (∀ x, ip (χ x) (χ x) = 1) →
      μ * ∑ Y, ∑ x ∈ Ω, z x ^ 2 * ‖amp sg F Y x‖ ^ 2 -
          (1 + ζ) * L13 * μ ^ (5 / 2 : ℝ) * (∑ v ∈ boxZ m, if torCh c v ∈ Ω then 1 else 0) * ∑ X, ‖F X‖ ^ 2 ≤
        ∑ Y, torQbar n₀ s₀ χ (fun x => (z x : ℂ) • if x ∈ Ω then fun i => χ x i * amp sg F Y x else 0) := by
  obtain ⟨η₀, hη₀, H⟩ := window_trace_one n₀ hn ζ hζ
  refine ⟨η₀, hη₀, fun η hη hηη => ?_⟩
  obtain ⟨μ₀, hμ₀, H⟩ := H η hη hηη
  refine ⟨μ₀, hμ₀, ?_⟩
  intro μ s₀ L _ Ω sg F χ c m M z hμ hμμ hs₀ h1 h2 hL hML hm hz hz1 hsg hχ
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ X, ‖F X‖ ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact Finset.sum_nonneg fun X _ => sq_nonneg _
  have hRn : 0 ≤ ∑ Y, torQbar n₀ s₀ χ (fun x => (z x : ℂ) • if x ∈ Ω then fun i => χ x i * amp sg F Y x else 0) :=
    Finset.sum_nonneg fun Y _ => Finset.sum_nonneg fun a _ => scaleAvg_nonneg n₀ s₀ fun s => torQ_nonneg _ _ _ _
  rw [← hS]
  rcases hS0.eq_or_lt with h0 | hpos
  · have hF : ∀ X, F X = 0 := by
      intro X
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun X _ => sq_nonneg ‖F X‖).1 (hS.symm.trans h0.symm) X (Finset.mem_univ X)
      simpa using h3
    have ha : ∀ Y x, amp sg F Y x = 0 := by
      intro Y x
      unfold amp
      split_ifs
      · rfl
      · rw [hF, smul_zero]
    refine le_trans (le_of_eq ?_) hRn
    simp [ha, ← h0]
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (Real.sqrt S)⁻¹ := ⟨_, rfl⟩
    have hr2 : r ^ 2 * S = 1 := by
      rw [hr, inv_pow, Real.sq_sqrt hS0]
      exact inv_mul_cancel₀ hpos.ne'
    have ha : ∀ Y x, amp sg (fun X => (r : ℂ) * F X) Y x = (r : ℂ) * amp sg F Y x := by
      intro Y x
      unfold amp
      split_ifs
      · rw [mul_zero]
      · simp only [smul_eq_mul]
        ring
    have hn2 : ∀ w : ℂ, ‖(r : ℂ) * w‖ ^ 2 = r ^ 2 * ‖w‖ ^ 2 := by
      intro w
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have key := H μ s₀ L Ω sg (fun X => (r : ℂ) * F X) χ c m M z hμ hμμ hs₀ h1 h2 hL hML hm hz hz1 hsg hχ (by
      simp only [hn2]
      rw [← Finset.mul_sum, ← hS, hr2])
    have e1 : ∀ Y, torQbar n₀ s₀ χ (fun x => (z x : ℂ) • if x ∈ Ω then
        fun i => χ x i * amp sg (fun X => (r : ℂ) * F X) Y x else 0) =
        r ^ 2 * torQbar n₀ s₀ χ (fun x => (z x : ℂ) • if x ∈ Ω then fun i => χ x i * amp sg F Y x else 0) := by
      intro Y
      have h3 := torQbar_smul n₀ s₀ hn hs₀ χ (fun x => (z x : ℂ) • if x ∈ Ω then fun i => χ x i * amp sg F Y x else 0) (r : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h3
      rw [← h3]
      congr 1
      funext x i
      by_cases hx : x ∈ Ω
      · simp only [ite_eq_left hx, Pi.smul_apply, smul_eq_mul, ha]
        ring
      · simp only [ite_eq_right hx, smul_zero]
    simp only [e1] at key
    simp only [ha, hn2] at key
    rw [← Finset.mul_sum] at key
    have e2 : ∑ Y, ∑ x ∈ Ω, z x ^ 2 * (r ^ 2 * ‖amp sg F Y x‖ ^ 2) = r ^ 2 * ∑ Y, ∑ x ∈ Ω, z x ^ 2 * ‖amp sg F Y x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e2] at key
    have h4 := mul_le_mul_of_nonneg_left key hS0
    have h5 : ∀ t : ℝ, S * (r ^ 2 * t) = t := fun t => by rw [← mul_assoc, mul_comm S, hr2, one_mul]
    rw [h5, mul_sub, mul_left_comm S μ, h5] at h4
    linarith

open Classical in
/-- **Steps 3 and 4** for one label. -/
theorem trace_step (n₀ : ℕ) (hn : 1 ≤ n₀) (ζ M₀ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hM : 1 ≤ M₀) : ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ ε₀ C₁ : ℝ, 0 < ε₀ ∧ 0 < C₁ ∧
    ∀ (ε μ : ℝ) (s₀ L : ℕ) [NeZero L] (Ω : Finset (T3 L)) (sg : T3 L → T3 L → ℝ) (F : Finset (T3 L) → ℂ)
      (χ : T3 L → Fin 2 → ℂ), 0 < ε → ε ≤ ε₀ → C₁ / ε ≤ L → 0 < μ → μ ≤ M₀ * ε ^ 2 → 1 ≤ s₀ →
      η / 2 ≤ Real.sqrt μ * (2 ^ n₀ * s₀) → Real.sqrt μ * (2 ^ n₀ * s₀) ≤ η → 2 ^ (n₀ + 2) * s₀ ≤ L → IsSignRule sg →
      (∀ x, ip (χ x) (χ x) = 1) →
      μ * ∑ Y, ∑ x ∈ Ω, ‖amp sg F Y x‖ ^ 2 - (1 + 3 * ζ) * L13 * μ ^ (5 / 2 : ℝ) * Ω.card * ∑ X, ‖F X‖ ^ 2 ≤
        ∑ Y, torQbar n₀ s₀ χ (fun x => if x ∈ Ω then fun i => χ x i * amp sg F Y x else 0) +
          3 * ζ * ε ^ 2 * ∑ Y, ∑ x, ‖amp sg F Y x‖ ^ 2 := by
  obtain ⟨η₀, hη₀, H⟩ := window_trace n₀ hn ζ hζ
  refine ⟨η₀, hη₀, fun η hη hηη => ?_⟩
  obtain ⟨μ₀, hμ₀, H⟩ := H η hη hηη
  obtain ⟨C₁, hC₁, hwin⟩ := windows 3 (by norm_num) ζ hζ hζ1
  have hM0 : 0 < M₀ := by linarith
  refine ⟨min 1 (μ₀ / M₀), C₁, lt_min one_pos (by positivity), hC₁, ?_⟩
  intro ε μ s₀ L _ Ω sg F χ hε hεε hL hμ hμM hs₀ h1 h2 hL2 hsg hχ
  have hε1 : ε ≤ 1 := hεε.trans (min_le_left _ _)
  have hμμ : μ ≤ μ₀ := by
    have h3 : ε * M₀ ≤ μ₀ := (le_div_iff₀ hM0).1 (hεε.trans (min_le_right _ _))
    have h4 : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε1 two_ne_zero
    have h5 := mul_le_mul_of_nonneg_left h4 hM0.le
    linarith
  obtain ⟨n, M, c, m, z, hML, hm, hz, hz2, hz3, hcov⟩ := hwin ε L (fun x => if x ∈ Ω then 1 else 0) hε hε1 hL
    (fun x => by split_ifs <;> norm_num)
  have hzabs : ∀ α x, |z α x| ≤ 1 := by
    intro α x
    have h3 : z α x ^ 2 ≤ ∑ α', z α' x ^ 2 :=
      Finset.single_le_sum (f := fun α' => z α' x ^ 2) (fun α' _ => sq_nonneg _) (Finset.mem_univ α)
    rw [hz2] at h3
    exact (sq_le_one_iff_abs_le_one _).1 h3
  have hwd := fun α => H μ s₀ L Ω sg F χ (c α) (m α) M (z α) hμ hμμ hs₀ h1 h2 hL2 hML (hm α) (fun x hx => by
    obtain ⟨v, hv, hxv⟩ := hz α x hx
    refine ⟨fun j => (v j : ℤ), Fintype.mem_piFinset.2 fun j => Finset.mem_Ico.2 ⟨by positivity, ?_⟩, ?_⟩
    · have := (hv j).2
      omega
    · rw [hxv]
      funext j
      simp [torPt, torCh]) (hzabs α) hsg hχ
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun α _ => hwd α
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ X, ‖F X‖ ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact Finset.sum_nonneg fun X _ => sq_nonneg _
  rw [← hS] at hsum ⊢
  -- the first term
  have e1 : ∑ α, ∑ Y, ∑ x ∈ Ω, z α x ^ 2 * ‖amp sg F Y x‖ ^ 2 = ∑ Y, ∑ x ∈ Ω, ‖amp sg F Y x‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, hz2, one_mul]
  -- the volume of the windows
  have e2 : ∑ α, ∑ v ∈ boxZ (m α), (if torCh (c α) v ∈ Ω then (1 : ℝ) else 0) ≤ (1 + ζ) * Ω.card := by
    have h3 : ∀ α, ∑ v ∈ boxZ (m α), (if torCh (c α) v ∈ Ω then (1 : ℝ) else 0) =
        ∑ v ∈ boxPts (m α), (if torPt (c α) v ∈ Ω then (1 : ℝ) else 0) := by
      intro α
      refine (Finset.sum_nbij' (fun (v : Fin 3 → ℕ) (j : Fin 3) => (v j : ℤ)) (fun (v : Z3) (j : Fin 3) => (v j).toNat)
        ?_ ?_ ?_ ?_ ?_).symm
      · intro v hv
        refine Fintype.mem_piFinset.2 fun j => Finset.mem_Ico.2 ⟨by positivity, ?_⟩
        have := Finset.mem_range.1 (Fintype.mem_piFinset.1 hv j)
        exact_mod_cast this
      · intro v hv
        refine Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 ?_
        have := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hv j)
        omega
      · intro v _
        funext j
        simp
      · intro v hv
        funext j
        have := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hv j)
        exact Int.toNat_of_nonneg this.1
      · intro v _
        have h4 : torPt (c α) v = torCh (c α) fun j => (v j : ℤ) := by
          funext j
          simp [torPt, torCh]
        rw [h4]
    rw [Finset.sum_congr rfl fun α _ => h3 α]
    refine hcov.trans (le_of_eq ?_)
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- the energy
  obtain ⟨G, hG⟩ : ∃ G : Finset (T3 L) → T3 L → Fin 2 → ℂ, ∀ Y, G Y = fun x => if x ∈ Ω then
    fun i => χ x i * amp sg F Y x else 0 := ⟨_, fun _ => rfl⟩
  have hGx : ∀ Y x, G Y x = if x ∈ Ω then fun i => χ x i * amp sg F Y x else 0 := fun Y x => by rw [hG]
  have e3 : ∀ Y, ∑ α, torQbar n₀ s₀ χ (fun x => (z α x : ℂ) • G Y x) ≤
      torQbar n₀ s₀ χ (G Y) + 3 * ζ * ε ^ 2 * ∑ x, ‖amp sg F Y x‖ ^ 2 := by
    intro Y
    have h3 : ∑ x, sq2 (G Y x) ≤ ∑ x, ‖amp sg F Y x‖ ^ 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hGx]
      split_ifs
      · have h4 := sq2_mul (amp sg F Y x) (χ x)
        rw [sq2_of_unit (hχ x), mul_one] at h4
        rw [← h4]
        exact le_of_eq (congrArg sq2 (funext fun i => mul_comm _ _))
      · simp [sq2]
    have h4 : ∀ a, ∑ α, scaleAvg n₀ s₀ (torQ χ (fun x => (z α x : ℂ) • G Y x) a) ≤
        scaleAvg n₀ s₀ (torQ χ (G Y) a) + ζ * ε ^ 2 * ∑ x, sq2 (G Y x) := by
      intro a
      have h5 := scaleAvg_affine n₀ s₀ hn hs₀ (torQ χ (G Y) a) 1 (ζ * ε ^ 2 * ∑ x, sq2 (G Y x))
      rw [one_mul] at h5
      rw [← h5, ← scaleAvg_sum]
      refine scaleAvg_mono n₀ s₀ fun s hs _ => ?_
      rw [one_mul]
      exact window_ims χ (G Y) hχ z hz2 hz3 a s (hs₀.trans hs)
    unfold torQbar
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun a _ => h4 a).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 3 * ζ * ε ^ 2)
    push_cast
    linarith
  have e4 := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset (T3 L)))) fun Y _ => e3 Y
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at e4
  simp only [← hGx] at hsum
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, e1, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  have hT : 0 ≤ (1 + ζ) * L13 * μ ^ (5 / 2 : ℝ) := by unfold L13; positivity
  have h7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hT) hS0
  have h8 : (1 + ζ) * L13 * μ ^ (5 / 2 : ℝ) * ((1 + ζ) * Ω.card) * S ≤
      (1 + 3 * ζ) * L13 * μ ^ (5 / 2 : ℝ) * Ω.card * S := by
    have h9 : (1 + ζ) * (1 + ζ) ≤ 1 + 3 * ζ := by nlinarith
    have h10 : 0 ≤ L13 * μ ^ (5 / 2 : ℝ) * Ω.card * S := by unfold L13; positivity
    have := mul_le_mul_of_nonneg_right h9 h10
    linarith
  have e5 : ∀ Y, (fun x => if x ∈ Ω then fun i => χ x i * amp sg F Y x else 0) = G Y := fun Y => (hG Y).symm
  simp only [e5]
  linarith

end HubbardTexture
