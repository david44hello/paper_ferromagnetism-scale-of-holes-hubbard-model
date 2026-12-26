-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.DropletState.Small
import Mathlib

/-! # The vacancy is seldom near the boundary of the ball -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys.Droplet

open scoped BigOperators Topology
open MeasureTheory Filter Modes Plaquette

variable {d : ℕ}

/-- The translation by `± N` along an axis. -/
def shiftV (N : ℕ) (jb : Fin d × Bool) : Fin d → ℤ := Pi.single jb.1 (if jb.2 then (N : ℤ) else -N)

lemma shiftV_abs (N : ℕ) (jb : Fin d × Bool) (i : Fin d) : |shiftV N jb i| ≤ N := by
  unfold shiftV
  by_cases h : i = jb.1
  · subst h
    rw [Pi.single_eq_same]
    split_ifs <;> simp
  · rw [Pi.single_eq_of_ne h]; simp

/-- From any point near the boundary one of the shifts leaves the ball. -/
lemma exists_shift_out {R r r₀ β : ℝ} (hR : 0 < R) (hr0 : 0 < r₀) (hr : r₀ < r)
    (hβ : d * (r ^ 2 - r₀ ^ 2) ≤ 2 * r₀ * β) {N : ℕ} (hN : β * R ≤ N) {x : Fin d → ℤ}
    (hx : x ∉ latticeBall d (R * r₀)) : ∃ jb : Fin d × Bool, x + shiftV N jb ∉ latticeBall d (R * r) := by
  have hrr : 0 < r := hr0.trans hr
  rw [mem_latticeBall (by positivity), not_lt] at hx
  have hd : Nonempty (Fin d) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hx
    rcases hx with hx | hx <;> linarith
  have hd0 : (1 : ℝ) ≤ d := by
    have := Fin.pos_iff_nonempty.mpr hd
    exact_mod_cast this
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => |(x i : ℝ)|
  have h1 : ∑ i, (x i : ℝ) ^ 2 ≤ (d * |(x j : ℝ)|) ^ 2 := by
    calc ∑ i, (x i : ℝ) ^ 2 ≤ ∑ _i : Fin d, |(x j : ℝ)| ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [← sq_abs (x i : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hj i) 2
      _ = d * |(x j : ℝ)| ^ 2 := by simp
      _ ≤ d * (d * |(x j : ℝ)| ^ 2) := by
          have : 0 ≤ (d : ℝ) * |(x j : ℝ)| ^ 2 := by positivity
          nlinarith [sq_nonneg |(x j : ℝ)|]
      _ = _ := by ring
  have h2 : R * r₀ ≤ d * |(x j : ℝ)| :=
    le_of_sq_le_sq (hx.trans h1) (by positivity)
  have hd1 : (0 : ℝ) < d := by linarith
  -- the gain
  have h3 : R ^ 2 * (r ^ 2 - r₀ ^ 2) ≤ 2 * N * |(x j : ℝ)| := by
    refine le_of_mul_le_mul_left ?_ hd1
    calc (d : ℝ) * (R ^ 2 * (r ^ 2 - r₀ ^ 2)) = R ^ 2 * (d * (r ^ 2 - r₀ ^ 2)) := by ring
      _ ≤ R ^ 2 * (2 * r₀ * β) := by gcongr
      _ = 2 * (β * R) * (R * r₀) := by ring
      _ ≤ 2 * N * (R * r₀) := by gcongr
      _ ≤ 2 * N * (d * |(x j : ℝ)|) := by gcongr
      _ = _ := by ring
  refine ⟨(j, decide (0 ≤ x j)), ?_⟩
  rw [mem_latticeBall (by positivity), not_lt]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤ, σ = if decide (0 ≤ x j) then (N : ℤ) else -N := ⟨_, rfl⟩
  have hσx : (x j : ℝ) * σ = N * |(x j : ℝ)| := by
    by_cases h : 0 ≤ x j
    · have h' : (0 : ℝ) ≤ x j := by exact_mod_cast h
      rw [hσ, abs_of_nonneg h']; simp [h]; ring
    · have h' : (x j : ℝ) < 0 := by exact_mod_cast not_le.mp h
      rw [hσ, abs_of_neg h']; simp [h]; ring
  have h4 : ∑ i, (((x + shiftV N (j, decide (0 ≤ x j))) i : ℤ) : ℝ) ^ 2 =
      ∑ i, (x i : ℝ) ^ 2 + 2 * (x j * σ) + (σ : ℝ) ^ 2 := by
    have : ∀ i, (((x + shiftV N (j, decide (0 ≤ x j))) i : ℤ) : ℝ) ^ 2 = (x i : ℝ) ^ 2 +
        if i = j then 2 * ((x j : ℝ) * σ) + (σ : ℝ) ^ 2 else 0 := by
      intro i
      rw [Pi.add_apply, shiftV]
      simp only
      rw [← hσ]
      by_cases h : i = j
      · subst h; simp; ring
      · simp [h]
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib]
    simp
    ring
  rw [h4, hσx]
  nlinarith [sq_nonneg (σ : ℝ)]

section Region

variable {S D : Finset (Fin d → ℤ)}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Mass at points that are close to the exterior along an axis. -/
lemma sum_shift_le (s : SignRule {x // x ∈ S}) {ψ : TJConf {x // x ∈ S} → H} (hψ : OneVac ψ)
    {N : ℕ} (jb : Fin d × Bool) {X : Finset (Fin d → ℤ)}
    (hS : ∀ x ∈ X, ∀ y : Fin d → ℤ, (∀ i, |y i| ≤ N) → x + y ∈ S)
    (hX : ∀ x ∈ X, x + shiftV N jb ∉ D) :
    ∑ x ∈ X, siteProb ψ x ≤ 4 * (N : ℝ) ^ 2 * regE S s ψ + 2 * ∑ x ∈ S \ D, siteProb ψ x := by
  classical
  obtain ⟨l, h1, h2, h3, h4⟩ := exists_box_walk _ 0 (shiftV N jb) rfl
  have hlen : l.length = N := by
    rw [h3, Finset.sum_eq_single jb.1]
    · simp only [shiftV, Pi.single_eq_same, Pi.zero_apply]; split_ifs <;> omega
    · intro i _ hi; simp [shiftV, Pi.single_eq_of_ne hi]
    · simp
  have hpt : ∀ y ∈ (0 : Fin d → ℤ) :: l, ∀ i, |y i| ≤ N := by
    intro y hy i
    have h5 := abs_le.mp (shiftV_abs N jb i)
    rcases List.mem_cons.mp hy with rfl | hy
    · simp
    · have := h4 y hy i
      simp only [Pi.zero_apply] at this
      rw [abs_le]; omega
  have h5 := sum_amp_sq_le (T := S) subset_rfl s hψ (X := X) h1 h2 fun x hx y hy =>
    hS x hx y (hpt y hy)
  rw [hlen] at h5
  have h6 : ∑ x ∈ X, siteProb ψ (x + shiftV N jb) ≤ ∑ x ∈ S \ D, siteProb ψ x := by
    rw [← Finset.sum_image (f := siteProb ψ) (g := (· + shiftV N jb)) fun a _ b _ h =>
      add_right_cancel h]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => siteProb_nonneg ψ u
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_sdiff.mpr ⟨hS x hx _ (shiftV_abs N jb), hX x hx⟩
  have h7 : ∀ x ∈ X, siteProb ψ x ≤ 2 * (√(siteProb ψ x) - √(siteProb ψ (x + shiftV N jb))) ^ 2 +
      2 * siteProb ψ (x + shiftV N jb) := by
    intro x _
    have e1 := Real.sq_sqrt (siteProb_nonneg ψ x)
    have e2 := Real.sq_sqrt (siteProb_nonneg ψ (x + shiftV N jb))
    nlinarith [sq_nonneg (√(siteProb ψ x) - 2 * √(siteProb ψ (x + shiftV N jb)))]
  refine (Finset.sum_le_sum h7).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

/-- Mass between two regions when every point in between has a shift that leaves the larger one. -/
lemma sum_shell_le {D₀ : Finset (Fin d → ℤ)} (s : SignRule {x // x ∈ S})
    {ψ : TJConf {x // x ∈ S} → H} (hψ : OneVac ψ) {N : ℕ}
    (hin : ∀ x ∈ D, ∀ y : Fin d → ℤ, (∀ i, |y i| ≤ N) → x + y ∈ S)
    (hshift : ∀ x ∉ D₀, ∃ jb : Fin d × Bool, x + shiftV N jb ∉ D) :
    ∑ x ∈ S \ D₀, siteProb ψ x ≤ ∑ x ∈ S \ D, siteProb ψ x +
      2 * d * (4 * (N : ℝ) ^ 2 * regE S s ψ + 2 * ∑ x ∈ S \ D, siteProb ψ x) := by
  classical
  let X : Fin d × Bool → Finset (Fin d → ℤ) := fun jb => (D \ D₀).filter fun x => x + shiftV N jb ∉ D
  have hX : ∀ jb, ∑ x ∈ X jb, siteProb ψ x ≤
      4 * (N : ℝ) ^ 2 * regE S s ψ + 2 * ∑ x ∈ S \ D, siteProb ψ x := by
    intro jb
    refine sum_shift_le (D := D) s hψ (N := N) jb (fun x hx => ?_) fun x hx => ?_
    · exact hin x (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
    · exact (Finset.mem_filter.mp hx).2
  have hcover : ∑ x ∈ D \ D₀, siteProb ψ x ≤ ∑ jb, ∑ x ∈ X jb, siteProb ψ x := by
    simp only [X, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨jb, hjb⟩ := hshift x (Finset.mem_sdiff.mp hx).2
    refine le_trans (le_of_eq (ite_eq_left hjb).symm) (Finset.single_le_sum
      (f := fun jb => if x + shiftV N jb ∉ D then siteProb ψ x else 0) (fun jb _ => ?_)
      (Finset.mem_univ jb))
    split_ifs <;> first | exact siteProb_nonneg ψ x | exact le_rfl
  have hshell : ∑ x ∈ D \ D₀, siteProb ψ x ≤
      2 * d * (4 * (N : ℝ) ^ 2 * regE S s ψ + 2 * ∑ x ∈ S \ D, siteProb ψ x) := by
    refine hcover.trans ((Finset.sum_le_sum fun jb _ => hX jb).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul]
    push_cast; ring
  refine le_trans ?_ (add_le_add le_rfl hshell)
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h2 h3 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h3).1)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => siteProb_nonneg ψ u
  intro x hx
  obtain ⟨h2, h3⟩ := Finset.mem_sdiff.mp hx
  by_cases h4 : x ∈ D
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h4, h3⟩)
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h2, h4⟩)

end Region

/-- Most of the vacancy probability sits in a ball strictly inside the droplet. -/
theorem shell_small (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) {κ : ℝ} (hκ : 0 < κ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < r ∧ EvD d r fun _ k R _ ψ =>
      ∑ x ∈ ctrCube d k \ latticeBall d (R * r₀), siteProb ψ x ≤ κ := by
  classical
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = dirichletEig 1 (Metric.ball (0 : Space d) r) := ⟨_, rfl⟩
  have hΛ : 0 < |lam| + 1 := by positivity
  obtain ⟨β, hβ0, hβ1, hβ2⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ 64 * d * (|lam| + 1) * β ≤ κ := by
    refine ⟨min (1 / 2) (κ / (64 * d * (|lam| + 1))), by positivity, min_le_left _ _, ?_⟩
    have := min_le_right (1 / 2 : ℝ) (κ / (64 * d * (|lam| + 1)))
    calc _ ≤ 64 * d * (|lam| + 1) * (κ / (64 * d * (|lam| + 1))) := by gcongr
      _ = κ := by field_simp
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ r / 2 ∧ 2 * d * t ≤ β := by
    refine ⟨min (r / 2) (β / (2 * d)), by positivity, min_le_left _ _, ?_⟩
    have := min_le_right (r / 2) (β / (2 * d))
    calc _ ≤ 2 * d * (β / (2 * d)) := by gcongr
      _ = β := by field_simp
  have hr0 : 0 < r - t := by linarith
  have hgeo : d * (r ^ 2 - (r - t) ^ 2) ≤ 2 * (r - t) * β := by
    have e1 : r ^ 2 - (r - t) ^ 2 ≤ 2 * r * t := by nlinarith
    calc (d : ℝ) * (r ^ 2 - (r - t) ^ 2) ≤ d * (2 * r * t) := by gcongr
      _ = r * (2 * d * t) := by ring
      _ ≤ r * β := by gcongr
      _ ≤ 2 * (r - t) * β := by gcongr; linarith
  refine ⟨r - t, hr0, by linarith, ?_⟩
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (4 * d + 1) * δ ≤ κ / 2 := by
    refine ⟨min 1 (κ / (8 * d + 2)), by positivity, min_le_left _ _, ?_⟩
    have := min_le_right 1 (κ / (8 * d + 2))
    calc _ ≤ (4 * d + 1) * (κ / (8 * d + 2)) := by gcongr
      _ = κ / 2 := by field_simp; ring
  have e1 : 32 * d * β ^ 2 * (|lam| + 1) ≤ κ / 4 := by
    have : β ^ 2 ≤ β * (1 / 2) := by nlinarith
    calc 32 * d * β ^ 2 * (|lam| + 1) ≤ 32 * d * (β * (1 / 2)) * (|lam| + 1) := by gcongr
      _ = (64 * d * (|lam| + 1) * β) / 4 := by ring
      _ ≤ κ / 4 := by gcongr
  refine ((EvD.basic (d := d) r hδ0).and (EvD.of_eventually ((eventually_ge_atTop 2).and
    (eventually_ge_atTop (1 / β))))).mono ?_
  rintro n k R s ψ ⟨⟨hk, ⟨hψ, h1, hout⟩, hen⟩, hR2, hRβ⟩
  have hR : 0 < R := by linarith
  replace hout : ∑ x ∈ ctrCube d k \ latticeBall d (R * r), siteProb ψ x ≤ δ := hout
  have hE : R ^ 2 * regE (ctrCube d k) s ψ ≤ |lam| + 1 := by
    have h2 := mul_le_mul_of_nonneg_left (regE_self_le s hψ h1) (sq_nonneg R)
    rw [← hlam] at hen
    linarith [le_abs_self lam]
  have hE0 := regE_nonneg (ctrCube d k) s ψ
  -- the shift
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, β * R ≤ N ∧ (N : ℝ) ≤ β * R + 1 :=
    ⟨⌈β * R⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have hβR : β * R ≤ 1 / 2 * R := by gcongr
  have hN3 : (N : ℝ) ≤ 2 * (β * R) := by
    have : 1 ≤ β * R := by rwa [div_le_iff₀ hβ0, mul_comm] at hRβ
    linarith
  have hNE : 4 * (N : ℝ) ^ 2 * regE (ctrCube d k) s ψ ≤ 16 * β ^ 2 * (|lam| + 1) := by
    calc 4 * (N : ℝ) ^ 2 * regE (ctrCube d k) s ψ
        ≤ 4 * (2 * (β * R)) ^ 2 * regE (ctrCube d k) s ψ := by gcongr
      _ = 16 * β ^ 2 * (R ^ 2 * regE (ctrCube d k) s ψ) := by ring
      _ ≤ _ := by gcongr
  have hin : ∀ x ∈ latticeBall d (R * r), ∀ y : Fin d → ℤ, (∀ i, |y i| ≤ N) → x + y ∈ ctrCube d k := by
    intro x hx y hy
    rw [mem_ctrCube]
    intro i
    have h2 := (abs_coord_lt (by positivity) hx i).le
    have h3 : (|y i| : ℝ) ≤ N := by exact_mod_cast hy i
    have h4 : |((x i : ℝ) + y i)| ≤ k := by
      refine (abs_add_le _ _).trans ?_
      linarith
    exact_mod_cast h4
  have hmain := sum_shell_le (D := latticeBall d (R * r)) (D₀ := latticeBall d (R * (r - t))) s hψ hin
    fun x hx => exists_shift_out hR hr0 (by linarith) hgeo hN1 hx
  refine hmain.trans ?_
  have h5 : 2 * d * (4 * (N : ℝ) ^ 2 * regE (ctrCube d k) s ψ +
      2 * ∑ x ∈ ctrCube d k \ latticeBall d (R * r), siteProb ψ x) ≤
      2 * d * (16 * β ^ 2 * (|lam| + 1) + 2 * δ) := by gcongr
  linarith

end HubbardCoexistence.Phys.Droplet
