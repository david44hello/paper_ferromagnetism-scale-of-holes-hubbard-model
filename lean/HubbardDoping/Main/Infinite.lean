-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Main.Loops
public import HubbardDoping.Main.Trial
public import HubbardDoping.Main.Constants
import HubbardCoexistence.Phys.PhaseSplit.Energy
import HubbardCoexistence.Phys.PinnedHubbard.Geometry
import HubbardCoexistence.Phys.Compare.Density

/-! # The energy bounds for the states of the projected model, and Theorem 1.1 -/

@[expose] public section

noncomputable section

namespace HubbardDoping

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardDoping.Body HubbardDoping.Spin
open HubbardDoping.Weyl (weylK)
open scoped BigOperators

/-! ### Auxiliary facts -/

namespace InfiniteVolume

lemma dim_pos (d : Dim) : (0 : ℝ) < d.toReal := by cases d <;> norm_num [Dim.toReal]

lemma two_le_dim (d : Dim) : 2 ≤ d.toNat := by cases d <;> simp [Dim.toNat]

lemma toReal_cast (d : Dim) : d.toReal = (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat, Dim.toReal]

lemma qf_ofReal {κ : Type*} [Fintype κ] (A : κ → κ → ℝ) (ψ : κ → ℝ) : qf A (fun s => (ψ s : ℂ)) = qf A ψ := by
  unfold qf
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  congr 1
  simp [Complex.inner, mul_comm]

lemma nsq_ofReal {κ : Type*} [Fintype κ] (ψ : κ → ℝ) : nsq (fun s => (ψ s : ℂ)) = nsq ψ := by
  unfold nsq
  exact Finset.sum_congr rfl fun s _ => by rw [Complex.norm_real]

lemma sites_pos (d : Dim) (L : ℕ) [NeZero L] : (0 : ℝ) < torusSites d L := by
  have : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  unfold torusSites
  positivity

lemma sites_rpow (d : Dim) (L : ℕ) (a : ℝ) : (torusSites d L : ℝ) ^ (a / d.toReal) = (L : ℝ) ^ a := by
  have hd := dim_pos d
  unfold torusSites
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← toReal_cast, ← Real.rpow_mul (Nat.cast_nonneg L)]
  congr 1
  field_simp

/-- A bound for the kinetic form of all normalized states with `h` holes bounds the smallest kinetic energy. -/
lemma le_kineticMin (d : Dim) (L : ℕ) [NeZero L] (hL : IsEvenTorusSize L) (h : ℕ) (hh : h ≤ torusSites d L) {c : ℝ}
    (H : ∀ ψ : TJConf (Site d.toNat L) → ℂ, SuppOn (fun η => (holes η).card = h) ψ → nsq ψ = 1 →
      c ≤ kin (stdSign _) (torusGraph d.toNat L) ψ) : c ≤ kineticMin d L h := by
  rw [kineticMin_eq d L hL h hh]
  have h3 : 3 ≤ L := by have := hL.1; omega
  have key : c - 2 * d.toReal * h ≤ eTJ (torusGraph d.toNat L) 0 h := by
    unfold eTJ
    refine le_bot (Compare.exists_holes (by simpa [torusSites, ZMod.card] using hh)) fun ψ hs hn => ?_
    have hs' : SuppOn (fun η => (holes η).card = h) fun η => (ψ η : ℂ) := fun η hη => by simp [hs η hη]
    have hq := Split.qf_tj h3 (stdSign _) 0 h hs'
    have hk := H _ hs' (by rw [nsq_ofReal, hn])
    rw [qf_ofReal, nsq_ofReal, hn] at hq
    rw [hq, toReal_cast]
    linarith
  linarith

lemma potBound_const (d : Dim) (L : ℕ) [NeZero L] {μ : ℝ} (hμ : 0 < μ) :
    potBound d.toNat L (μ / (d.toNat + 2)) (fun _ => μ) =
      torusSites d L * (ltRatio d.toNat * ltConst 1 d.toNat * μ ^ (1 + d.toReal / 2)) := by
  have hc := Trace.constant_potential d.toNat (by have := two_le_dim d; omega) μ hμ
  have h0 : 0 ≤ μ + μ / ((d.toNat : ℝ) + 2) := by positivity
  rw [toReal_cast, ← hc]
  unfold potBound
  rw [Finset.sum_const, max_eq_right h0, nsmul_eq_mul]
  have hcard : ((Finset.univ : Finset (Tor d.toNat L)).card : ℝ) = torusSites d L := by
    simp [torusSites, ZMod.card]
  rw [hcard]
  ring

lemma tendsto_ratio : Tendsto (fun L : ℕ => (L : ℝ) / ((L : ℝ) - 1)) atTop (𝓝 1) := by
  simpa [sub_eq_add_neg] using tendsto_natCast_div_add_atTop (𝕜 := ℝ) (-1 : ℝ)

/-- The sum of the kinetic energies of the modes. -/
lemma sum_modes_le {D : ℕ} (S : Finset (Fin D → ℕ)) (M : ℝ) :
    ∑ k ∈ S, ∑ j, 2 * (1 - Real.cos (Real.pi * k j / M)) ≤
      (Real.pi / M) ^ 2 * ∑ k ∈ S, ∑ j, (k j : ℝ) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := Real.one_sub_sq_div_two_le_cos (x := Real.pi * k j / M)
  have e : (Real.pi / M) ^ 2 * (k j : ℝ) ^ 2 = (Real.pi * k j / M) ^ 2 := by ring
  rw [e]
  linarith

/-- `ρ_h ^ (1 + 2/d)` in terms of `h` and `L`. -/
lemma holes_rpow (d : Dim) (L : ℕ) [NeZero L] (h : ℕ) :
    (h : ℝ) ^ (1 + 2 / d.toReal) = holeDensity d L h ^ (1 + 2 / d.toReal) * torusSites d L * (L : ℝ) ^ 2 := by
  have hN := sites_pos d L
  have hd := dim_pos d
  have h1 : (h : ℝ) = holeDensity d L h * torusSites d L := by unfold holeDensity; field_simp
  have h0 : 0 ≤ holeDensity d L h := by unfold holeDensity; positivity
  have h2 : (torusSites d L : ℝ) ^ (1 + 2 / d.toReal) = torusSites d L * (L : ℝ) ^ 2 := by
    rw [Real.rpow_add hN, Real.rpow_one, sites_rpow, Real.rpow_two]
  conv_lhs => rw [h1]
  rw [Real.mul_rpow h0 hN.le, h2, mul_assoc]

lemma sites_even_tendsto (d : Dim) : Tendsto (fun n : ℕ => (torusSites d (2 * n + 4) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  have h1 : n ≤ torusSites d (2 * n + 4) := by
    unfold torusSites
    calc n ≤ 2 * n + 4 := by omega
      _ ≤ (2 * n + 4) ^ d.toNat := Nat.le_self_pow (by have := two_le_dim d; omega) _
  exact_mod_cast h1

lemma isEven_size (n : ℕ) : IsEvenTorusSize (2 * n + 4) := ⟨by omega, ⟨n + 2, by omega⟩⟩

lemma density_tendsto (d : Dim) (ρ : ℝ) :
    Tendsto (fun p : ℕ × ℕ => holeDensity d (2 * p.1 + 4) p.2) (densityLimit d ρ) (𝓝 ρ) :=
  tendsto_comap.mono_left inf_le_right

lemma size_tendsto (d : Dim) (ρ : ℝ) : Tendsto (fun p : ℕ × ℕ => p.1) (densityLimit d ρ) atTop :=
  tendsto_fst.mono_left inf_le_left

instance densityLimit_neBot (d : Dim) (ρ : ℝ) [hρ : Fact (0 ≤ ρ)] : (densityLimit d ρ).NeBot := by
  have h : Tendsto (fun n : ℕ => (n, ⌊ρ * (torusSites d (2 * n + 4) : ℝ)⌋₊)) atTop (densityLimit d ρ) := by
    unfold densityLimit
    refine tendsto_inf.2 ⟨tendsto_id.prodMk tendsto_top, tendsto_comap_iff.2 ?_⟩
    exact (tendsto_nat_floor_mul_div_atTop hρ.out).comp (sites_even_tendsto d)
  exact h.neBot

/-- Along the limit of positive density below one, the finite-volume hypotheses hold eventually. -/
lemma eventually_admissible (d : Dim) {ρ ρ₀ C : ℝ} (h0 : 0 < ρ) (h1 : ρ < ρ₀) (h2 : ρ < 1) :
    ∀ᶠ p : ℕ × ℕ in densityLimit d ρ, 1 ≤ p.2 ∧ p.2 ≤ torusSites d (2 * p.1 + 4) ∧
      holeDensity d (2 * p.1 + 4) p.2 ≤ ρ₀ ∧ C ≤ p.2 := by
  have ht := density_tendsto d ρ
  have hN : Tendsto (fun p : ℕ × ℕ => (torusSites d (2 * p.1 + 4) : ℝ)) (densityLimit d ρ) atTop :=
    (sites_even_tendsto d).comp (size_tendsto d ρ)
  filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self h0)), ht.eventually (gt_mem_nhds h1),
    ht.eventually (gt_mem_nhds h2), hN.eventually_ge_atTop (2 * max C 1 / ρ)] with p a1 a2 a3 a4
  have hNp := sites_pos d (2 * p.1 + 4)
  unfold holeDensity at a1 a3
  rw [lt_div_iff₀ hNp] at a1
  rw [div_lt_one hNp] at a3
  rw [div_le_iff₀ h0] at a4
  have a5 : max C 1 ≤ p.2 := by linarith
  refine ⟨by exact_mod_cast (le_max_right C 1).trans a5, by exact_mod_cast a3.le, a2.le,
    (le_max_left C 1).trans a5⟩

end InfiniteVolume

open InfiniteVolume

/-- **Proposition 7.1** for the pure states of the projected model. -/
theorem kinetic_lower (d : Dim) (M₀ ζ : ℝ) (hM : 1 ≤ M₀) (hζ : 0 < ζ) (hζ' : ζ < 1) :
    ∃ ε₀ C₁ : ℝ, 0 < ε₀ ∧ 0 < C₁ ∧ ∀ (ε : ℝ) (L : ℕ) [NeZero L] (μ σ : ℝ) (P : Site d.toNat L → ℝ)
      (ψ : TJConf (Site d.toNat L) → ℂ), 0 < ε → ε ≤ ε₀ → C₁ / ε ≤ L → 0 < μ → 0 < σ → μ + σ ≤ M₀ * ε ^ 2 →
      (∀ x, P x ≤ μ) →
      (μ - ζ * ε ^ 2) * ∑ x, vacProb x ψ - (1 + ζ) * potBound d.toNat L σ P * nsq ψ ≤
        kin (stdSign _) (torusGraph d.toNat L) ψ + ∑ x, (μ - P x) * vacProb x ψ := by
  have hd := two_le_dim d
  obtain ⟨ε₀, C₁, hε₀, hC₁, H⟩ :=
    general_bound d.toNat hd (loopBound _ hd) (twoHoleBound _ hd) M₀ ζ hM hζ hζ'
  refine ⟨min ε₀ 1, max C₁ 3, lt_min hε₀ one_pos, lt_max_of_lt_left hC₁, ?_⟩
  intro ε L _ μ σ P ψ hε hεle hL hμ hσ hμσ hP
  have h1 : C₁ / ε ≤ L := (div_le_div_of_nonneg_right (le_max_left _ _) hε.le).trans hL
  have h3 : 3 ≤ L := by
    have a1 : (3 : ℝ) ≤ L := by
      refine le_trans ?_ hL
      rw [le_div_iff₀ hε]
      have a2 := hεle.trans (min_le_right _ _)
      have a3 := le_max_right C₁ (3 : ℝ)
      linarith
    exact_mod_cast a1
  have h := H ε L μ σ P (stdSign _).sgn (holeVec ψ) hε (hεle.trans (min_le_left _ _)) h1 hμ hσ hμσ hP
    (signRule_isSignRule _) (holeVec_dummy ψ)
  have h0 : holeSum (stdSign _).sgn (holeVec ψ) = ∑ x, vacProb x ψ := by
    have h5 := sum_vacProb_eq (stdSign _) ψ fun _ => 1
    simpa only [holeSum, one_mul] using h5
  rwa [← kin_eq_kinSum h3, sum_vacProb_eq, sum_sqn_holeVec, h0] at h

/-- The lower bound of Theorem 1.1 in finite volume. -/
theorem kineticMin_lower (d : Dim) (ε : ℝ) (hε : 0 < ε) : ∃ ρ₀ C₁ : ℝ, 0 < ρ₀ ∧ 0 < C₁ ∧
    ∀ (L : ℕ) [NeZero L] (h : ℕ), IsEvenTorusSize L → 1 ≤ h → h ≤ torusSites d L → holeDensity d L h ≤ ρ₀ → C₁ ≤ h →
      (theta d * weylK d.toNat - ε) * holeDensity d L h ^ (1 + 2 / d.toReal) ≤ kineticMin d L h / torusSites d L := by
  obtain ⟨m, hm, hleg⟩ := legendre d
  have hdr := dim_pos d
  set T := theta d * weylK d.toNat with hT
  have hB : 0 < 1 + |m - T| := by positivity
  set ζ := min (1 / 2) (ε / (1 + |m - T|)) with hζdef
  have hζ : 0 < ζ := lt_min (by norm_num) (by positivity)
  have hζ1 : ζ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hζε : ζ * (1 + (m - T)) ≤ ε := by
    calc ζ * (1 + (m - T)) ≤ ζ * (1 + |m - T|) := by gcongr; exact le_abs_self _
      _ ≤ ε / (1 + |m - T|) * (1 + |m - T|) := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp
  obtain ⟨ε₀, C₁, hε₀, hC₁, H⟩ := kinetic_lower d (max 1 (2 * m)) ζ (le_max_left _ _) hζ hζ1
  refine ⟨ε₀ ^ d.toReal, C₁ ^ d.toReal, by positivity, by positivity, ?_⟩
  intro L _ h hL h1 hh hρ hC
  have hN := sites_pos d L
  have hh0 : (0 : ℝ) < h := by exact_mod_cast h1
  have hhρ : (h : ℝ) = holeDensity d L h * torusSites d L := by unfold holeDensity; field_simp
  have hρ0 : 0 < holeDensity d L h := by unfold holeDensity; positivity
  set ρ := holeDensity d L h with hρdef
  set e := ρ ^ (1 / d.toReal) with hedef
  have he : 0 < e := by positivity
  have he2 : e ^ 2 = ρ ^ (2 / d.toReal) := by
    rw [hedef, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    congr 1
    push_cast
    ring
  have hroot : ∀ x : ℝ, 0 ≤ x → (x ^ d.toReal) ^ (1 / d.toReal) = x := fun x hx => by
    rw [← Real.rpow_mul hx, mul_one_div_cancel hdr.ne', Real.rpow_one]
  have hee : e ≤ ε₀ := by
    rw [← hroot ε₀ hε₀.le]
    exact Real.rpow_le_rpow hρ0.le hρ (by positivity)
  have hCe : C₁ / e ≤ L := by
    rw [div_le_iff₀ he, ← hroot C₁ hC₁.le]
    calc (C₁ ^ d.toReal) ^ (1 / d.toReal) ≤ (h : ℝ) ^ (1 / d.toReal) :=
          Real.rpow_le_rpow (by positivity) hC (by positivity)
      _ = L * e := by rw [hhρ, Real.mul_rpow hρ0.le hN.le, sites_rpow, Real.rpow_one, mul_comm]
  set μ := m * ρ ^ (2 / d.toReal) with hμdef
  have hμ : 0 < μ := by positivity
  have hσ : 0 < μ / ((d.toNat : ℝ) + 2) := by positivity
  have hμσ : μ + μ / ((d.toNat : ℝ) + 2) ≤ max 1 (2 * m) * e ^ 2 := by
    have a1 : μ / ((d.toNat : ℝ) + 2) ≤ μ := div_le_self hμ.le (by linarith [(Nat.cast_nonneg d.toNat : (0 : ℝ) ≤ _)])
    calc μ + μ / ((d.toNat : ℝ) + 2) ≤ 2 * m * e ^ 2 := by rw [he2]; linarith
      _ ≤ _ := by gcongr; exact le_max_right _ _
  rw [le_div_iff₀ hN]
  refine le_kineticMin d L hL h hh fun ψ hs hn => ?_
  have hk := H e L μ (μ / ((d.toNat : ℝ) + 2)) (fun _ => μ) ψ he hee hCe hμ hσ hμσ fun _ => le_rfl
  simp only [sub_self, zero_mul, Finset.sum_const_zero, add_zero] at hk
  rw [Split.sum_vacProb h hs, hn, potBound_const d L hμ, he2] at hk
  have hl := hleg ρ hρ0
  have hX : ρ ^ (2 / d.toReal) * ρ = ρ ^ (1 + 2 / d.toReal) := by
    rw [Real.rpow_add hρ0, Real.rpow_one, mul_comm]
  have hX0 : 0 < ρ ^ (1 + 2 / d.toReal) := by positivity
  rw [← hμdef] at hl
  have hl' : ltRatio d.toNat * ltConst 1 d.toNat * μ ^ (1 + d.toReal / 2) =
      (m - T) * ρ ^ (1 + 2 / d.toReal) := by
    have : μ * ρ = m * ρ ^ (1 + 2 / d.toReal) := by rw [hμdef, mul_assoc, hX]
    linarith
  rw [hl'] at hk
  refine le_trans ?_ hk
  have e1 : (μ - ζ * ρ ^ (2 / d.toReal)) * (h * 1) =
      (m - ζ) * ρ ^ (1 + 2 / d.toReal) * torusSites d L := by
    rw [← hX, hμdef, hhρ]; ring
  rw [e1]
  have e2 : 0 ≤ (ε - ζ * (1 + (m - T))) * (ρ ^ (1 + 2 / d.toReal) * torusSites d L) :=
    mul_nonneg (sub_nonneg.2 hζε) (by positivity)
  linarith

/-- The upper bound of Theorem 1.1 in finite volume. -/
theorem kineticMin_upper (d : Dim) (ε : ℝ) (hε : 0 < ε) : ∃ ρ₀ C₁ : ℝ, 0 < ρ₀ ∧ 0 < C₁ ∧
    ∀ (L : ℕ) [NeZero L] (h : ℕ), IsEvenTorusSize L → 1 ≤ h → h ≤ torusSites d L → holeDensity d L h ≤ ρ₀ → C₁ ≤ h →
      kineticMin d L h / torusSites d L ≤ (weylK d.toNat + ε) * holeDensity d L h ^ (1 + 2 / d.toReal) := by
  have hd := two_le_dim d
  have hdr := dim_pos d
  have hK := weylK_pos d.toNat (by omega)
  obtain ⟨A, hA, HA⟩ := Weyl.exists_low_modes d.toNat (by omega)
  obtain ⟨h₀, Hh⟩ := HA (ε / (2 * Real.pi ^ 2)) (by positivity)
  obtain ⟨C, -, HC⟩ := eTJ_torus_le d.toNat (by omega)
  have hev : ∀ᶠ L : ℕ in atTop, (weylK d.toNat + ε / 2) * ((L : ℝ) / ((L : ℝ) - 1)) ^ 2 < weylK d.toNat + ε := by
    have ht := (tendsto_ratio.pow 2).const_mul (weylK d.toNat + ε / 2)
    exact ht.eventually (gt_mem_nhds (by linarith))
  obtain ⟨L₀, HL⟩ := eventually_atTop.1 hev
  refine ⟨(1 / (2 * A)) ^ d.toReal, max (h₀ : ℝ) ((L₀ : ℝ) ^ d.toNat) + 1, by positivity, by positivity, ?_⟩
  intro L _ h hL h1 hh hρ hC
  have hL4 : 4 ≤ L := hL.1
  have hL4' : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hh₀ : h₀ ≤ h := by
    have : (h₀ : ℝ) ≤ h := by linarith [le_max_left (h₀ : ℝ) ((L₀ : ℝ) ^ d.toNat)]
    exact_mod_cast this
  have hLL : L₀ ≤ L := by
    by_contra hlt
    have a1 : (L₀ : ℝ) ^ d.toNat ≤ h := by linarith [le_max_right (h₀ : ℝ) ((L₀ : ℝ) ^ d.toNat)]
    have a2 : L₀ ^ d.toNat ≤ h := by exact_mod_cast a1
    have a3 : L ^ d.toNat < L₀ ^ d.toNat := Nat.pow_lt_pow_left (by omega) (by omega)
    unfold torusSites at hh
    omega
  have hN := sites_pos d L
  have hh0 : (0 : ℝ) < h := by exact_mod_cast h1
  have hhρ : (h : ℝ) = holeDensity d L h * torusSites d L := by unfold holeDensity; field_simp
  have hρ0 : 0 < holeDensity d L h := by unfold holeDensity; positivity
  obtain ⟨S, hcard, hS, hsum⟩ := Hh h hh₀
  rw [← toReal_cast] at hS hsum
  have hroot : A * (h : ℝ) ^ (1 / d.toReal) ≤ L / 2 := by
    have a1 : holeDensity d L h ^ (1 / d.toReal) ≤ 1 / (2 * A) := by
      calc holeDensity d L h ^ (1 / d.toReal) ≤ ((1 / (2 * A)) ^ d.toReal) ^ (1 / d.toReal) :=
            Real.rpow_le_rpow hρ0.le hρ (by positivity)
        _ = 1 / (2 * A) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hdr.ne', Real.rpow_one]
    rw [hhρ, Real.mul_rpow hρ0.le hN.le, sites_rpow, Real.rpow_one]
    calc A * (holeDensity d L h ^ (1 / d.toReal) * L) ≤ A * (1 / (2 * A) * L) := by gcongr
      _ = L / 2 := by field_simp
  have hb : ∀ k ∈ S, ∀ j, 1 ≤ k j ∧ k j ≤ L - 2 := fun k hk j => by
    refine ⟨(hS k hk j).1, ?_⟩
    have a1 : (k j : ℝ) ≤ (L : ℝ) - 2 := by linarith [(hS k hk j).2]
    have a2 : ((k j + 2 : ℕ) : ℝ) ≤ L := by push_cast; linarith
    have a3 : k j + 2 ≤ L := by exact_mod_cast a2
    omega
  have hM : (((L - 2 : ℕ) : ℝ) + 1) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hM0 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have h2 := HC L (L - 2) 0 S (by omega) (by omega) le_rfl hb
  rw [hcard, zero_mul, add_zero, hM] at h2
  have h3 := Pin.eTJ_zero_nonpos (torusGraph d.toNat L) 0
  have h4 := sum_modes_le S ((L : ℝ) - 1)
  have h5 : (Real.pi / ((L : ℝ) - 1)) ^ 2 * ∑ k ∈ S, ∑ j, (k j : ℝ) ^ 2 ≤
      (weylK d.toNat + ε / 2) * ((L : ℝ) / ((L : ℝ) - 1)) ^ 2 *
        (holeDensity d L h ^ (1 + 2 / d.toReal) * torusSites d L) := by
    calc _ ≤ (Real.pi / ((L : ℝ) - 1)) ^ 2 *
          ((weylK d.toNat / Real.pi ^ 2 + ε / (2 * Real.pi ^ 2)) * (h : ℝ) ^ (1 + 2 / d.toReal)) := by gcongr
      _ = _ := by
          rw [holes_rpow d L h]
          have := Real.pi_pos.ne'
          field_simp
  have h6 : (weylK d.toNat + ε / 2) * ((L : ℝ) / ((L : ℝ) - 1)) ^ 2 *
        (holeDensity d L h ^ (1 + 2 / d.toReal) * torusSites d L) ≤
      (weylK d.toNat + ε) * (holeDensity d L h ^ (1 + 2 / d.toReal) * torusSites d L) :=
    mul_le_mul_of_nonneg_right (HL L hLL).le (by positivity)
  rw [div_le_iff₀ hN, kineticMin_eq d L hL h hh, mul_assoc]
  rw [← toReal_cast] at h2
  linarith

theorem eInfty_bounds (d : Dim) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (theta d * weylK d.toNat - ε) * ρ ^ (1 + 2 / d.toReal) ≤ eInfty d ρ ∧
      eInfty d ρ ≤ (weylK d.toNat + ε) * ρ ^ (1 + 2 / d.toReal) := by
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, H1⟩ := kineticMin_lower d ε hε
  obtain ⟨ρ₂, C₂, hρ₂, hC₂, H2⟩ := kineticMin_upper d ε hε
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < min (min ρ₁ ρ₂) 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min (lt_min hρ₁ hρ₂) one_pos))
  filter_upwards [hsmall, self_mem_nhdsWithin] with ρ hρ hρ0
  replace hρ0 : 0 < ρ := hρ0
  have : Fact (0 ≤ ρ) := ⟨hρ0.le⟩
  have hρ1 : ρ < 1 := hρ.trans_le (min_le_right _ _)
  have hρ' : ρ < min ρ₁ ρ₂ := hρ.trans_le (min_le_left _ _)
  have ht := density_tendsto d ρ
  have hpow : ∀ c : ℝ, Tendsto (fun p : ℕ × ℕ => c * holeDensity d (2 * p.1 + 4) p.2 ^ (1 + 2 / d.toReal))
      (densityLimit d ρ) (𝓝 (c * ρ ^ (1 + 2 / d.toReal))) := fun c =>
    (ht.rpow_const (Or.inl hρ0.ne')).const_mul c
  have hlow : ∀ᶠ p : ℕ × ℕ in densityLimit d ρ,
      (theta d * weylK d.toNat - ε) * holeDensity d (2 * p.1 + 4) p.2 ^ (1 + 2 / d.toReal) ≤
        kineticMin d (2 * p.1 + 4) p.2 / torusSites d (2 * p.1 + 4) := by
    filter_upwards [eventually_admissible d (C := C₁) hρ0 (hρ'.trans_le (min_le_left _ _)) hρ1] with p hp
    exact H1 _ _ (isEven_size _) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hupp : ∀ᶠ p : ℕ × ℕ in densityLimit d ρ,
      kineticMin d (2 * p.1 + 4) p.2 / torusSites d (2 * p.1 + 4) ≤
        (weylK d.toNat + ε) * holeDensity d (2 * p.1 + 4) p.2 ^ (1 + 2 / d.toReal) := by
    filter_upwards [eventually_admissible d (C := C₂) hρ0 (hρ'.trans_le (min_le_right _ _)) hρ1] with p hp
    exact H2 _ _ (isEven_size _) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hbdd : IsBoundedUnder (· ≤ ·) (densityLimit d ρ) fun p : ℕ × ℕ =>
      kineticMin d (2 * p.1 + 4) p.2 / torusSites d (2 * p.1 + 4) :=
    (hpow _).isBoundedUnder_le.mono_le hupp
  have hbdd' : IsBoundedUnder (· ≥ ·) (densityLimit d ρ) fun p : ℕ × ℕ =>
      kineticMin d (2 * p.1 + 4) p.2 / torusSites d (2 * p.1 + 4) :=
    (hpow _).isBoundedUnder_ge.mono_ge hlow
  unfold eInfty
  constructor
  · rw [← (hpow (theta d * weylK d.toNat - ε)).liminf_eq]
    exact liminf_le_liminf hlow (hpow _).isBoundedUnder_ge hbdd.isCoboundedUnder_ge
  · rw [← (hpow (weylK d.toNat + ε)).liminf_eq]
    exact liminf_le_liminf hupp hbdd' (hpow _).isBoundedUnder_le.isCoboundedUnder_ge

theorem eInfty_liminf_limsup (d : Dim) :
    theta d * weylK d.toNat ≤ liminf (fun ρ : ℝ => eInfty d ρ / ρ ^ (1 + 2 / d.toReal)) (𝓝[>] 0) ∧
    liminf (fun ρ : ℝ => eInfty d ρ / ρ ^ (1 + 2 / d.toReal)) (𝓝[>] 0) ≤
      limsup (fun ρ : ℝ => eInfty d ρ / ρ ^ (1 + 2 / d.toReal)) (𝓝[>] 0) ∧
    limsup (fun ρ : ℝ => eInfty d ρ / ρ ^ (1 + 2 / d.toReal)) (𝓝[>] 0) ≤ weylK d.toNat := by
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      theta d * weylK d.toNat - ε ≤ eInfty d ρ / ρ ^ (1 + 2 / d.toReal) ∧
        eInfty d ρ / ρ ^ (1 + 2 / d.toReal) ≤ weylK d.toNat + ε := fun ε hε => by
    filter_upwards [eInfty_bounds d ε hε, self_mem_nhdsWithin] with ρ h hρ
    have hp : 0 < ρ ^ (1 + 2 / d.toReal) := Real.rpow_pos_of_pos hρ _
    exact ⟨(le_div_iff₀ hp).2 h.1, (div_le_iff₀ hp).2 h.2⟩
  have hle : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) fun ρ : ℝ => eInfty d ρ / ρ ^ (1 + 2 / d.toReal) :=
    isBoundedUnder_of_eventually_le ((key 1 one_pos).mono fun _ h => h.2)
  have hge : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) fun ρ : ℝ => eInfty d ρ / ρ ^ (1 + 2 / d.toReal) :=
    isBoundedUnder_of_eventually_ge ((key 1 one_pos).mono fun _ h => h.1)
  refine ⟨le_of_forall_pos_le_add fun ε hε => ?_, liminf_le_limsup hle hge,
    le_of_forall_pos_le_add fun ε hε => ?_⟩
  · have := le_liminf_of_le hle.isCoboundedUnder_ge ((key ε hε).mono fun _ h => h.1)
    linarith
  · exact limsup_le_of_le hge.isCoboundedUnder_le ((key ε hε).mono fun _ h => h.2)

end HubbardDoping
