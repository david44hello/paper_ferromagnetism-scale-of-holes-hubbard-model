-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.LineTotal

/-! # Proposition A.3: the constants, and the sum over both directions -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body Finset

namespace Ln

open Classical in
/-- The pairs of all distances, before the bad pairs are estimated. -/
lemma avg_pairs {L : ℕ} [NeZero L] (d : Dat L) (δ : ℝ) (n₀ s₀ : ℕ) (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hb : 1 ≤ d.b) (hκ : 0 ≤ d.κ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκδ' : d.κ ≤ δ) (hn1 : 1 ≤ n₀) (hs5 : 5 * d.l ≤ s₀) (hr : (d.l : ℝ) / s₀ ≤ δ) :
    scaleAvg n₀ s₀ (torQ δ d.cb d.Fg d.a) ≤
      ((1 + 1000 * δ) * (d.EgS + alpha0 * d.EjW) + 200000 / δ * (3 / d.l * d.EgW + 3 / (s₀ * d.l) * d.EnW + d.EnS + 3 / d.l * d.EnK +
        2 * δ ^ 2 * d.EjW)) +
        ∑ x, 4 * ‖d.g x‖ ^ 2 * scaleAvg n₀ s₀ (fun s => if d.Bad δ x s then 1 / (s : ℝ) ^ 2 else 0) := by
  have hs1 : 1 ≤ s₀ := by omega
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs1
  have hs5' : 5 * (d.l : ℝ) ≤ s₀ := by exact_mod_cast hs5
  have p2 := d.EjW_nonneg
  have p4 := d.EnW_nonneg
  rw [← avg_split n₀ s₀ hn1 hs1]
  refine avg_mono n₀ s₀ fun s h1 _ => ?_
  refine (Dat.pairs_sum hl hL hb hκ hδ hδ1 hκδ' s (by omega)).trans ?_
  have hss : (s₀ : ℝ) ≤ s := by exact_mod_cast h1
  have hsp : (0 : ℝ) < s := by linarith
  have q1 : δ ^ 2 / (d.l * s) * d.EnW ≤ 1 / (s₀ * d.l) * d.EnW := by
    refine mul_le_mul_of_nonneg_right ?_ p4
    rw [mul_comm (d.l : ℝ)]
    gcongr
    exact pow_le_one₀ hδ.le hδ1
  have q2 : 2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) ≤ 2 * δ ^ 2 * d.EjW + 2 / (s₀ * d.l) * d.EnW := by
    have r1 : 2 / (s : ℝ) ^ 2 * (d.l : ℝ) ^ 2 ≤ 2 * δ ^ 2 := by
      calc _ ≤ 2 / (s₀ : ℝ) ^ 2 * (d.l : ℝ) ^ 2 := by gcongr
        _ = 2 * ((d.l : ℝ) / s₀) ^ 2 := by ring
        _ ≤ _ := by gcongr
    have r2 : 2 / (s : ℝ) ^ 2 ≤ 2 / (s₀ * d.l) := by
      have : (s₀ : ℝ) * d.l ≤ s ^ 2 := by nlinarith
      gcongr
    have r3 := mul_le_mul_of_nonneg_right r1 p2
    have r4 := mul_le_mul_of_nonneg_right r2 p4
    linarith
  have q3 : (3 : ℝ) / (s₀ * d.l) * d.EnW = 1 / (s₀ * d.l) * d.EnW + 2 / (s₀ * d.l) * d.EnW := by ring
  have q4 : 3 / d.l * d.EgW + δ ^ 2 / (d.l * s) * d.EnW + d.EnS + 3 / d.l * d.EnK +
      2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) ≤
      3 / d.l * d.EgW + 3 / (s₀ * d.l) * d.EnW + d.EnS + 3 / d.l * d.EnK + 2 * δ ^ 2 * d.EjW := by
    rw [q3]; linarith
  have q5 := mul_le_mul_of_nonneg_left q4 (show (0 : ℝ) ≤ 200000 / δ by positivity)
  linarith

set_option maxHeartbeats 1000000 in
/-- Proposition A.3 for the lines in one direction. -/
theorem line_dir : ∃ C : ℝ, 5 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (d : Dat L) (δ : ℝ) (n₀ s₀ : ℕ) (w β₁ : ℝ), 0 < δ → δ < 1 / C →
    1 / δ ^ 3 ≤ n₀ → 5 ≤ d.l → 1 ≤ d.b → 0 < d.κ → d.κ ≤ δ ^ 2 → (d.l : ℝ) / δ ^ 4 ≤ s₀ → 2 ^ (n₀ + 3) * s₀ ≤ L →
    1 / δ ^ 3 ≤ w * d.l → 0 < w → 0 < β₁ → 1 ≤ δ * β₁ * s₀ →
    (∀ x, d.Dr x → (d.g x = 0 ∨ Marked d.b d.κ d.l d.v d.Y d.ω x) ∧
      (d.g (x + ee d.a) = 0 ∨ Marked d.b d.κ d.l d.v d.Y d.ω (x + ee d.a))) →
    scaleAvg n₀ s₀ (torQ δ d.cb d.Fg d.a) ≤
      (1 + C * δ) * (d.EgS + alpha0 * d.EjW) + C * δ * (w * d.EgW + β₁ * d.Emk) +
        C / δ ^ 2 * (1 / (s₀ * d.l) * d.EnW + d.EnS + 1 / d.l * d.EnK) := by
  classical
  obtain ⟨K, hK, hbad⟩ := Dat.bad_sum
  refine ⟨2000000 + 10 * K, by linarith, ?_⟩
  intro L _ d δ n₀ s₀ w β₁ hδ hδC hn hl hb hκ hκδ hls hLL hwl hw hβ hβs hmark
  have hC0 : (0 : ℝ) < 2000000 + 10 * K := by linarith
  have hδ5 : δ < 1 / 5 := hδC.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hδ1 : δ ≤ 1 := by linarith
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have hl1 : (1 : ℝ) ≤ d.l := by exact_mod_cast (by omega : 1 ≤ d.l)
  have hls' : (d.l : ℝ) ≤ s₀ * δ ^ 4 := by rwa [div_le_iff₀ (by positivity)] at hls
  have h4 : δ ^ 4 ≤ 1 / 5 := by
    calc δ ^ 4 ≤ (1 / 5) ^ 4 := by gcongr
      _ ≤ _ := by norm_num
  have hs5' : 5 * (d.l : ℝ) ≤ s₀ := by
    have : (s₀ : ℝ) * δ ^ 4 ≤ s₀ * (1 / 5) := by gcongr
    linarith
  have hs5 : 5 * d.l ≤ s₀ := by exact_mod_cast hs5'
  have hs1 : 1 ≤ s₀ := by omega
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs1
  have hn' : (1 : ℝ) ≤ n₀ := by
    refine le_trans ?_ hn
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_one₀ hδ.le hδ1
  have hn1 : 1 ≤ n₀ := by exact_mod_cast hn'
  have hn0 : (0 : ℝ) < n₀ := by linarith
  have hκδ' : d.κ ≤ δ := hκδ.trans (by nlinarith)
  have hL : 2 * d.l ≤ L := by
    have : 2 * s₀ ≤ 2 ^ (n₀ + 3) * s₀ := Nat.mul_le_mul_right _ (by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n₀ + 3) := Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have p1 := d.EgS_nonneg
  have p2 := d.EjW_nonneg
  have p3 := d.EgW_nonneg
  have p4 := d.EnW_nonneg
  have p5 := d.EnS_nonneg
  have p6 := d.EnK_nonneg
  have p7 := d.Emk_nonneg
  have hr : (d.l : ℝ) / s₀ ≤ δ := by
    rw [div_le_iff₀ hs0]
    have : δ ^ 4 ≤ δ := by
      calc δ ^ 4 = δ * δ ^ 3 := by ring
        _ ≤ δ * 1 := by gcongr; exact pow_le_one₀ hδ.le hδ1
        _ = δ := mul_one _
    nlinarith
  have havg := avg_pairs d δ n₀ s₀ hl hL hb hκ.le hδ hδ1 hκδ' hn1 hs5 hr
  have hb2 := hbad L d δ n₀ s₀ hl hb hκ.le (hκδ'.trans hδ1) hδ hδ1 hn1 hs5 hLL hmark
  refine (havg.trans (add_le_add le_rfl hb2)).trans ?_
  -- the constants
  have k1 : K / (n₀ * δ ^ 2) ≤ K * δ := by
    have : 1 ≤ n₀ * δ ^ 3 := by rwa [div_le_iff₀ (by positivity)] at hn
    rw [div_le_iff₀ (by positivity)]
    calc K = K * 1 := (mul_one K).symm
      _ ≤ K * (n₀ * δ ^ 3) := by gcongr
      _ = _ := by ring
  have k2 : 1 / (d.l : ℝ) ≤ δ ^ 3 * w := by
    rw [div_le_iff₀ (by positivity)] at hwl ⊢
    linarith
  have k3 : 1 / (s₀ : ℝ) ≤ δ * β₁ := by rw [div_le_iff₀ hs0]; exact hβs
  have hnz : 0 ≤ 1 / (s₀ * d.l) * d.EnW := by positivity
  have hkz : 0 ≤ 1 / d.l * d.EnK := by positivity
  set A1 := 1 / (s₀ * d.l) * d.EnW with hA1
  set A2 := 1 / d.l * d.EnK with hA2
  have m1 : 1 / (d.l : ℝ) * d.EgW ≤ δ ^ 2 * (δ * (w * d.EgW)) := by
    calc _ ≤ δ ^ 3 * w * d.EgW := by gcongr
      _ = _ := by ring
  have m2 : 1 / (s₀ : ℝ) * d.Emk ≤ δ * (β₁ * d.Emk) := by
    calc _ ≤ δ * β₁ * d.Emk := by gcongr
      _ = _ := by ring
  have m3 : 1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) ≤ d.EjW + A1 := by
    have e : 1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) = (d.l : ℝ) / s₀ * d.EjW + A1 := by rw [hA1]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right (hr.trans hδ1) p2
    linarith
  have hWw : 0 ≤ w * d.EgW := by positivity
  have hMm : 0 ≤ β₁ * d.Emk := by positivity
  have hd2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have z1 : δ ≤ 1 / δ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc δ * δ ^ 2 = δ ^ 3 := by ring
      _ ≤ 1 := pow_le_one₀ hδ.le hδ1
  have z2 : 1 / δ ≤ 1 / δ ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hN0 : 0 ≤ A1 + d.EnS + A2 := by positivity
  -- the first part
  have f1 : 200000 / δ * (3 / d.l * d.EgW + 3 / (s₀ * d.l) * d.EnW + d.EnS + 3 / d.l * d.EnK + 2 * δ ^ 2 * d.EjW) ≤
      600000 * (δ * (w * d.EgW)) + 600000 * (1 / δ ^ 2 * (A1 + d.EnS + A2)) + 400000 * (δ * d.EjW) := by
    have e : 200000 / δ * (3 / d.l * d.EgW + 3 / (s₀ * d.l) * d.EnW + d.EnS + 3 / d.l * d.EnK + 2 * δ ^ 2 * d.EjW) =
        600000 * (1 / δ * (1 / (d.l : ℝ) * d.EgW)) + 1 / δ * (600000 * A1 + 200000 * d.EnS + 600000 * A2) + 400000 * (δ * d.EjW) := by
      rw [hA1, hA2]; field_simp; ring
    rw [e]
    have g1 : 1 / δ * (1 / (d.l : ℝ) * d.EgW) ≤ δ * (w * d.EgW) := by
      calc _ ≤ 1 / δ * (δ ^ 2 * (δ * (w * d.EgW))) := by gcongr
        _ = δ * (δ * (w * d.EgW)) := by field_simp
        _ ≤ 1 * (δ * (w * d.EgW)) := by gcongr
        _ = _ := one_mul _
    have g2 : 1 / δ * (600000 * A1 + 200000 * d.EnS + 600000 * A2) ≤ 600000 * (1 / δ ^ 2 * (A1 + d.EnS + A2)) := by
      calc _ ≤ 1 / δ ^ 2 * (600000 * (A1 + d.EnS + A2)) := by gcongr; linarith
        _ = _ := by ring
    linarith
  -- the second part
  have f2 : K / (n₀ * δ ^ 2) * (d.EgS + d.EjW + d.EnS + 1 / d.l * (d.EgW + d.EnK) + 1 / s₀ * d.Emk +
        1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW)) ≤
      K * (δ * d.EgS + 2 * (δ * d.EjW) + δ * (w * d.EgW) + δ * (β₁ * d.Emk) + 1 / δ ^ 2 * (A1 + d.EnS + A2)) := by
    have g0 : 0 ≤ 1 / (d.l : ℝ) * d.EgW := by positivity
    have g1 : d.EgS + d.EjW + d.EnS + 1 / d.l * (d.EgW + d.EnK) + 1 / s₀ * d.Emk + 1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) ≤
        d.EgS + 2 * d.EjW + w * d.EgW + β₁ * d.Emk + (A1 + d.EnS + A2) := by
      have h1 : 1 / (d.l : ℝ) * (d.EgW + d.EnK) = 1 / d.l * d.EgW + A2 := by rw [hA2]; ring
      have h2 : δ ^ 2 * (δ * (w * d.EgW)) ≤ 1 * (1 * (w * d.EgW)) := by gcongr
      have h3 : δ * (β₁ * d.Emk) ≤ 1 * (β₁ * d.Emk) := by gcongr
      rw [h1]; linarith
    have g2 : 0 ≤ d.EgS + 2 * d.EjW + w * d.EgW + β₁ * d.Emk + (A1 + d.EnS + A2) := by positivity
    calc _ ≤ K / (n₀ * δ ^ 2) * (d.EgS + 2 * d.EjW + w * d.EgW + β₁ * d.Emk + (A1 + d.EnS + A2)) := by gcongr
      _ ≤ K * δ * (d.EgS + 2 * d.EjW + w * d.EgW + β₁ * d.Emk + (A1 + d.EnS + A2)) := by gcongr
      _ = K * (δ * d.EgS + 2 * (δ * d.EjW) + δ * (w * d.EgW) + δ * (β₁ * d.Emk) + δ * (A1 + d.EnS + A2)) := by ring
      _ ≤ _ := by gcongr
  refine (add_le_add (add_le_add le_rfl f1) f2).trans ?_
  have e : (2000000 + 10 * K) / δ ^ 2 * (A1 + d.EnS + A2) = (2000000 + 10 * K) * (1 / δ ^ 2 * (A1 + d.EnS + A2)) := by ring
  rw [e]
  have n1 : 0 ≤ 1 / δ ^ 2 * (A1 + d.EnS + A2) := by positivity
  have n2 : 0 ≤ δ * d.EgS := by positivity
  have n3 : 0 ≤ δ * d.EjW := by positivity
  have n4 : 0 ≤ δ * (w * d.EgW) := by positivity
  have n5 : 0 ≤ δ * (β₁ * d.Emk) := by positivity
  have hK0 : 0 ≤ K := by linarith
  have w1 := mul_nonneg hK0 n1
  have w2 := mul_nonneg hK0 n2
  have w3 := mul_nonneg hK0 n3
  have w4 := mul_nonneg hK0 n4
  have w5 := mul_nonneg hK0 n5
  unfold alpha0
  linarith

end Ln

variable {L : ℕ} [NeZero L]

/-- The data for one direction. -/
def datOf (b : ℕ) (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ) (N : T2 L → T2 L → ℂ)
    (a : Fin 2) : Ln.Dat L := ⟨l, b, κ, v, Y, ω, a, g, N⟩

private lemma ite_sq (P : Prop) [Decidable P] (c : ℝ) : (if P then c else 0) ^ 2 = if P then c ^ 2 else 0 := by split_ifs <;> simp

private lemma add_sq_le (p r : ℝ) : (p + r) ^ 2 ≤ 2 * (r ^ 2 + p ^ 2) := by nlinarith [sq_nonneg (p - r)]

/-- **Proposition A.3** as in `prop_A_3`, for `1 ≤ b`: then an isolated site and its neighbours lie in the same cell. -/
theorem lines_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C →
    ∀ (L : ℕ) [NeZero L] (n₀ s₀ b l : ℕ) (κ w β₁ : ℝ) (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (g : T2 L → ℂ)
      (N : T2 L → T2 L → ℂ), 1 ≤ b →
      1 / δ ^ 3 ≤ n₀ → 5 ≤ l → 0 < κ → κ ≤ δ ^ 2 → (l : ℝ) / δ ^ 4 ≤ s₀ → 2 ^ (n₀ + 3) * s₀ ≤ L → 1 / δ ^ 3 ≤ w * l → 0 < w → 0 < β₁ →
      1 ≤ δ * β₁ * s₀ →
      (∀ a x, DropB κ l v Y ω a x → ¬StarB b l v Y ω a x →
        (g x = 0 ∨ Marked b κ l v Y ω x) ∧ (g (x + ee a) = 0 ∨ Marked b κ l v Y ω (x + ee a))) →
      torQbar δ n₀ s₀ (cbar l v ω) (fun x i => cbar l v ω x i * g x) ≤
        (1 + C * δ) * (freeStarE b l v Y ω g + alpha0 * jumpSum κ l v Y ω g N) +
          C * δ * (w * weakSum κ l v Y ω g + β₁ * markSum b κ l v Y ω g) + C / δ ^ 2 * noiseSum b κ l s₀ v Y ω N := by
  classical
  obtain ⟨C, hC, hdir⟩ := Ln.line_dir
  refine ⟨2 * C, by linarith, ?_⟩
  intro δ hδ hδC L _ n₀ s₀ b l κ w β₁ v Y ω g N hb hn hl hκ hκδ hls hLL hwl hw hβ hβs hmark
  have hC0 : 0 < C := by linarith
  have hδC' : δ < 1 / C := hδC.trans_le (one_div_le_one_div_of_le hC0 (by linarith))
  set D : Fin 2 → Ln.Dat L := datOf b κ l v Y ω g N with hD
  have h : ∀ a, scaleAvg n₀ s₀ (torQ δ (cbar l v ω) (fun x i => cbar l v ω x i * g x) a) ≤
      (1 + C * δ) * ((D a).EgS + alpha0 * (D a).EjW) + C * δ * (w * (D a).EgW + β₁ * (D a).Emk) +
        C / δ ^ 2 * (1 / (s₀ * l) * (D a).EnW + (D a).EnS + 1 / l * (D a).EnK) := fun a =>
    hdir L (D a) δ n₀ s₀ w β₁ hδ hδC' hn hl hb hκ hκδ hls hLL hwl hw hβ hβs fun x hx => hmark a x hx.1 hx.2
  -- the bonds of `free*` have the phase one
  have hphase : ∀ a x, StarB b l v Y ω a x → bondPhase l v ω a x = 1 := by
    intro a x hx
    have := Ln.Dat.St_cell (d := D a) hb hx
    unfold bondPhase
    exact ite_eq_left this
  have s1 : ∑ a, (D a).EgS = freeStarE b l v Y ω g := by
    unfold Ln.Dat.EgS freeStarE
    refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
    unfold Ln.Dat.gS
    rw [ite_sq]
    by_cases hx : StarB b l v Y ω a x
    · rw [ite_eq_left (show (D a).St x from hx), ite_eq_left (by unfold StarB at hx; exact hx)]
      change ‖g (x + ee a) - bondPhase l v ω a x * g x‖ ^ 2 = _
      rw [hphase a x hx, one_mul]
    · rw [ite_eq_right (show ¬(D a).St x from hx), ite_eq_right (by unfold StarB at hx; exact hx)]
  have s2 : ∑ a, (D a).EjW = jumpSum κ l v Y ω g N := by
    unfold Ln.Dat.EjW jumpSum
    refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
    unfold Ln.Dat.jW
    rw [ite_sq, div_pow]
    rfl
  have s3 : ∑ a, (D a).EgW = weakSum κ l v Y ω g := by
    unfold Ln.Dat.EgW weakSum
    refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
    unfold Ln.Dat.gW
    rw [ite_sq]
    rfl
  have s4 : ∑ a, (D a).Emk = 2 * markSum b κ l v Y ω g := by
    have : ∀ a, (D a).Emk = markSum b κ l v Y ω g := fun a => rfl
    rw [Fin.sum_univ_two, this, this]; ring
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have s5 : ∑ a, (1 / ((s₀ : ℝ) * l) * (D a).EnW + (D a).EnS + 1 / l * (D a).EnK) ≤ 2 * noiseSum b κ l s₀ v Y ω N := by
    have t1 : ∑ a, (D a).EnW ≤ 2 * ∑ a, ∑ x, ∑ e : Bool, if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) then
        ‖N (wallCell l v a x e) x‖ ^ 2 else 0 := by
      unfold Ln.Dat.EnW
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      unfold Ln.Dat.nW
      rw [ite_sq, Fintype.sum_bool]
      change (if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) then
        (‖N (wallCell l v a x false) x‖ + ‖N (wallCell l v a x true) x‖) ^ 2 else 0) ≤ _
      split_ifs
      · exact add_sq_le _ _
      · simp
    have t2 : ∑ a, (D a).EnS ≤ 2 * ∑ a, ∑ x, ∑ e : Bool, if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) ∧
        StarB b l v Y ω a x then ‖N (wallCell l v a x e) (x + ee a) - N (wallCell l v a x e) x‖ ^ 2 else 0 := by
      unfold Ln.Dat.EnS
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      unfold Ln.Dat.nS
      rw [ite_sq, Fintype.sum_bool]
      change (if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) ∧ StarB b l v Y ω a x then
        (‖N (wallCell l v a x false) (x + ee a) - bondPhase l v ω a x * N (wallCell l v a x false) x‖ +
          ‖N (wallCell l v a x true) (x + ee a) - bondPhase l v ω a x * N (wallCell l v a x true) x‖) ^ 2 else 0) ≤ _
      split_ifs with hx
      · rw [hphase a x hx.2, one_mul, one_mul]; exact add_sq_le _ _
      · simp
    have hL : 2 * l ≤ L := by
      have h1 : (l : ℝ) ≤ s₀ := by
        have hδ1 : δ ≤ 1 := hδC'.le.trans ((div_le_one hC0).2 (by linarith))
        refine le_trans ?_ hls
        rw [le_div_iff₀ (by positivity)]
        nlinarith [pow_le_one₀ hδ.le hδ1 (n := 4)]
      have h2 : l ≤ s₀ := by exact_mod_cast h1
      have : 2 * s₀ ≤ 2 ^ (n₀ + 3) * s₀ := Nat.mul_le_mul_right _ (by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (n₀ + 3) := Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    have t3 : ∑ a, (D a).EnK ≤ 2 * ∑ a, ∑ x, ∑ e : Bool, if WeakB κ l v Y ω a x then
        ‖N (cellIdx l v (if e then x + ee a else x)) (x + ee a) -
          bondPhase l v ω a x * N (cellIdx l v (if e then x + ee a else x)) x‖ ^ 2 else 0 := by
      unfold Ln.Dat.EnK
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      unfold Ln.Dat.nK
      rw [ite_sq, Fintype.sum_bool]
      change (if WeakB κ l v Y ω a x then
        (‖N (wallCell l v a x false) (x + ee a) - bondPhase l v ω a x * N (wallCell l v a x false) x‖ +
          ‖N (wallCell l v a x true) (x + ee a) - bondPhase l v ω a x * N (wallCell l v a x true) x‖) ^ 2 else 0) ≤ _
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hx
      · obtain ⟨c1, c2⟩ := Ln.wall_cells hl hL v a x hx.1
        rw [c1, c2]
        exact add_sq_le _ _
      · simp
    unfold noiseSum
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    have t1' := mul_le_mul_of_nonneg_left t1 (show (0 : ℝ) ≤ 1 / ((s₀ : ℝ) * l) by positivity)
    have t3' := mul_le_mul_of_nonneg_left t3 (show (0 : ℝ) ≤ 1 / (l : ℝ) by positivity)
    linarith
  have hsum := sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin 2))) => h a
  have e : ∑ a, ((1 + C * δ) * ((D a).EgS + alpha0 * (D a).EjW) + C * δ * (w * (D a).EgW + β₁ * (D a).Emk) +
        C / δ ^ 2 * (1 / (s₀ * l) * (D a).EnW + (D a).EnS + 1 / l * (D a).EnK)) =
      (1 + C * δ) * (∑ a, (D a).EgS + alpha0 * ∑ a, (D a).EjW) + C * δ * (w * ∑ a, (D a).EgW + β₁ * ∑ a, (D a).Emk) +
        C / δ ^ 2 * ∑ a, (1 / (s₀ * l) * (D a).EnW + (D a).EnS + 1 / l * (D a).EnK) := by
    simp only [Fin.sum_univ_two]; ring
  rw [e, s1, s2, s3, s4] at hsum
  have g1 : 0 ≤ freeStarE b l v Y ω g := by rw [← s1]; exact sum_nonneg fun a _ => (D a).EgS_nonneg
  have g2 : 0 ≤ jumpSum κ l v Y ω g N := by rw [← s2]; exact sum_nonneg fun a _ => (D a).EjW_nonneg
  have g3 : 0 ≤ weakSum κ l v Y ω g := by rw [← s3]; exact sum_nonneg fun a _ => (D a).EgW_nonneg
  have ha : (0 : ℝ) ≤ alpha0 := by unfold alpha0; norm_num
  unfold torQbar
  refine hsum.trans ?_
  have u1 := mul_le_mul_of_nonneg_left s5 (show 0 ≤ C / δ ^ 2 by positivity)
  have u2 : 0 ≤ C * δ * (freeStarE b l v Y ω g + alpha0 * jumpSum κ l v Y ω g N) := by positivity
  have u3 : 0 ≤ C * δ * (w * weakSum κ l v Y ω g) := by positivity
  have e2 : 2 * C / δ ^ 2 * noiseSum b κ l s₀ v Y ω N = C / δ ^ 2 * (2 * noiseSum b κ l s₀ v Y ω N) := by ring
  rw [e2]
  linarith

end HubbardPlane
