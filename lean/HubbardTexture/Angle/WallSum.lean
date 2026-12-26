-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardTexture.Angle.WallBound

/-! # The potential at one wall: the sum over the sites between the two planes -/

@[expose] public section

noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body

variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 3200000 in
/-- The numbers in the sum over the sites at one wall. `N` is the number of lines, `Gc` the number of good lines, `ℓ` the
distance of the planes, and `k` the number of positions near the wall. -/
private lemma wall_arith {δ κ N Gc k ℓ l M n₁ n₂ c₁ c₂ Gr t₁ t₂ P Sg₁ Sg₂ Dp₁ Dp₂ Cr₁ Cr₂ Mn₁ Mn₂ Sf₁ Sf₂ Wt₁ Wt₂ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hl : 1 ≤ l) (hM : 0 < M) (hMl : M ≤ l) (hN : l ^ 2 ≤ N) (hGc : (1 - δ ^ 2) * N ≤ Gc)
    (hℓ : l ≤ ℓ) (hk : M / 2 ≤ k) (hn₁ : l * N ≤ n₁) (hn₂ : l * N ≤ n₂) (hc₁ : (1 - δ ^ 2) * n₁ ≤ c₁)
    (hc₂ : (1 - δ ^ 2) * n₂ ≤ c₂) (hGr : 0 ≤ Gr) (hP : 0 ≤ P) (hSg₁ : 0 ≤ Sg₁) (hSg₂ : 0 ≤ Sg₂) (hDp₁ : 0 ≤ Dp₁)
    (hDp₂ : 0 ≤ Dp₂) (hCr₁ : 0 ≤ Cr₁) (hCr₂ : 0 ≤ Cr₂) (hMn₁ : 0 ≤ Mn₁) (hMn₂ : 0 ≤ Mn₂) (hSf₁ : 0 ≤ Sf₁) (hSf₂ : 0 ≤ Sf₂)
    (hWt₁ : 0 ≤ Wt₁) (hWt₂ : 0 ≤ Wt₂)
    (ht₁ : t₁ ≤ 64 / n₁ ^ 2 * Mn₁ + 64 / n₁ ^ 3 * Sf₁ + 64 * δ ^ 2 / n₁ ^ 2 * Wt₁ + 1 / c₁ * Dp₁)
    (ht₂ : t₂ ≤ 64 / n₂ ^ 2 * Mn₂ + 64 / n₂ ^ 3 * Sf₂ + 64 * δ ^ 2 / n₂ ^ 2 * Wt₂ + 1 / c₂ * Dp₂) :
    1 / ℓ ^ 2 * (ℓ * N * ((1 + δ) * (ℓ / Gc * Gr) + 6 / δ * (t₁ + t₂ + 1 / (Gc * k) * (5 * (Sg₁ + Dp₁ + Cr₁ + Dp₂)))) +
        6 / δ * (1 / (Gc * k) * (5 * (κ ^ 2 * P)))) ≤
      (1 + 4 * δ) * Gr + 500 / δ * (κ ^ 2 / (l ^ 4 * M) * P + 1 / (l * M) * (Sg₁ + Sg₂ + (Dp₁ + Dp₂) + (Cr₁ + Cr₂)) +
        1 / l ^ 5 * (Mn₁ + Mn₂) + 1 / l ^ 8 * (Sf₁ + Sf₂) + δ ^ 2 / l ^ 5 * (Wt₁ + Wt₂)) := by
  have hl0 : 0 < l := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hd2 : δ ^ 2 ≤ 1 / 16 := by
    calc δ ^ 2 ≤ (1 / 4) ^ 2 := by gcongr
      _ = 1 / 16 := by norm_num
  have hd34 : 3 / 4 ≤ 1 - δ ^ 2 := by linarith
  have hGc' : 3 / 4 * N ≤ Gc := (mul_le_mul_of_nonneg_right hd34 hN0.le).trans hGc
  have hGc0 : 0 < Gc := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hk0 : 0 < k := by linarith
  have hlN : 0 < l * N := by positivity
  -- the main term
  have u1 : N * (1 + δ) ≤ (1 + 4 * δ) * Gc := by
    have h1 : 1 + δ ≤ (1 + 4 * δ) * (1 - δ ^ 2) := by
      have h2 : δ * δ ≤ δ * (1 / 4) := by gcongr
      have h3 : δ * δ ^ 2 ≤ δ * (1 / 16) := by gcongr
      have e : (1 + 4 * δ) * (1 - δ ^ 2) = 1 + 4 * δ - δ * δ - 4 * (δ * δ ^ 2) := by ring
      rw [e]
      linarith
    calc N * (1 + δ) ≤ N * ((1 + 4 * δ) * (1 - δ ^ 2)) := by gcongr
      _ = (1 + 4 * δ) * ((1 - δ ^ 2) * N) := by ring
      _ ≤ _ := by gcongr
  have m1 : 1 / ℓ ^ 2 * (ℓ * N * ((1 + δ) * (ℓ / Gc * Gr))) ≤ (1 + 4 * δ) * Gr := by
    have e : 1 / ℓ ^ 2 * (ℓ * N * ((1 + δ) * (ℓ / Gc * Gr))) = (N * (1 + δ)) / Gc * Gr := by field_simp
    rw [e]
    have : (N * (1 + δ)) / Gc ≤ 1 + 4 * δ := by rw [div_le_iff₀ hGc0]; exact u1
    gcongr
  -- the averages over the cells
  have key : ∀ n c t Mn Sf Wt Dp : ℝ, l * N ≤ n → (1 - δ ^ 2) * n ≤ c → 0 ≤ Mn → 0 ≤ Sf → 0 ≤ Wt → 0 ≤ Dp →
      t ≤ 64 / n ^ 2 * Mn + 64 / n ^ 3 * Sf + 64 * δ ^ 2 / n ^ 2 * Wt + 1 / c * Dp →
      N / ℓ * t ≤ 64 * (1 / l ^ 5 * Mn) + 64 * (1 / l ^ 8 * Sf) + 64 * (δ ^ 2 / l ^ 5 * Wt) + 2 * (1 / (l * M) * Dp) := by
    intro n c t Mn Sf Wt Dp hn hc hMn hSf hWt hDp ht
    have hn0 : 0 < n := lt_of_lt_of_le hlN hn
    have hc' : 3 / 4 * n ≤ c := (mul_le_mul_of_nonneg_right hd34 hn0.le).trans hc
    have hc0 : 0 < c := by linarith
    have hNn : N / n ≤ 1 / l := by
      rw [div_le_div_iff₀ hn0 hl0]; linarith
    have hninv : 1 / n ≤ 1 / l ^ 3 := by
      refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ hn)
      calc l ^ 3 = l * l ^ 2 := by ring
        _ ≤ l * N := by gcongr
    have hℓinv : 1 / ℓ ≤ 1 / l := one_div_le_one_div_of_le hl0 hℓ
    have a1 : N / ℓ * (64 / n ^ 2) ≤ 64 * (1 / l ^ 5) := by
      calc N / ℓ * (64 / n ^ 2) = 64 * ((1 / ℓ) * (N / n) * (1 / n)) := by field_simp
        _ ≤ 64 * ((1 / l) * (1 / l) * (1 / l ^ 3)) := by gcongr
        _ = _ := by field_simp
    have a2 : N / ℓ * (64 / n ^ 3) ≤ 64 * (1 / l ^ 8) := by
      calc N / ℓ * (64 / n ^ 3) = 64 * ((1 / ℓ) * (N / n) * (1 / n) * (1 / n)) := by field_simp
        _ ≤ 64 * ((1 / l) * (1 / l) * (1 / l ^ 3) * (1 / l ^ 3)) := by gcongr
        _ = _ := by field_simp
    have a3 : N / ℓ * (64 * δ ^ 2 / n ^ 2) ≤ 64 * (δ ^ 2 / l ^ 5) := by
      calc N / ℓ * (64 * δ ^ 2 / n ^ 2) = δ ^ 2 * (N / ℓ * (64 / n ^ 2)) := by ring
        _ ≤ δ ^ 2 * (64 * (1 / l ^ 5)) := by gcongr
        _ = _ := by ring
    have a4 : N / ℓ * (1 / c) ≤ 2 * (1 / (l * M)) := by
      have h1 : 1 / c ≤ 1 / (3 / 4 * n) := one_div_le_one_div_of_le (by positivity) hc'
      have h2 : 1 / l * (1 / l) ≤ 1 / (l * M) := by
        rw [one_div_mul_one_div]
        exact one_div_le_one_div_of_le (by positivity) (by gcongr)
      calc N / ℓ * (1 / c) ≤ N / ℓ * (1 / (3 / 4 * n)) := by gcongr
        _ = 4 / 3 * ((1 / ℓ) * (N / n)) := by field_simp
        _ ≤ 4 / 3 * ((1 / l) * (1 / l)) := by gcongr
        _ ≤ 4 / 3 * (1 / (l * M)) := by gcongr
        _ ≤ 2 * (1 / (l * M)) := by gcongr; norm_num
    calc N / ℓ * t ≤ N / ℓ * (64 / n ^ 2 * Mn + 64 / n ^ 3 * Sf + 64 * δ ^ 2 / n ^ 2 * Wt + 1 / c * Dp) := by gcongr
      _ = N / ℓ * (64 / n ^ 2) * Mn + N / ℓ * (64 / n ^ 3) * Sf + N / ℓ * (64 * δ ^ 2 / n ^ 2) * Wt + N / ℓ * (1 / c) * Dp := by
          ring
      _ ≤ 64 * (1 / l ^ 5) * Mn + 64 * (1 / l ^ 8) * Sf + 64 * (δ ^ 2 / l ^ 5) * Wt + 2 * (1 / (l * M)) * Dp := by gcongr
      _ = _ := by ring
  have b1 := key n₁ c₁ t₁ Mn₁ Sf₁ Wt₁ Dp₁ hn₁ hc₁ hMn₁ hSf₁ hWt₁ hDp₁ ht₁
  have b2 := key n₂ c₂ t₂ Mn₂ Sf₂ Wt₂ Dp₂ hn₂ hc₂ hMn₂ hSf₂ hWt₂ hDp₂ ht₂
  -- the sites near the wall
  have hGk : 1 / (Gc * k) ≤ 8 / 3 * (1 / (N * M)) := by
    have h1 : 3 / 8 * (N * M) ≤ Gc * k := by
      calc 3 / 8 * (N * M) = (3 / 4 * N) * (M / 2) := by ring
        _ ≤ Gc * k := by gcongr
    calc 1 / (Gc * k) ≤ 1 / (3 / 8 * (N * M)) := one_div_le_one_div_of_le (by positivity) h1
      _ = _ := by field_simp
  have b3 : N / ℓ * (1 / (Gc * k)) ≤ 8 / 3 * (1 / (l * M)) := by
    calc N / ℓ * (1 / (Gc * k)) ≤ N / l * (8 / 3 * (1 / (N * M))) := by gcongr
      _ = _ := by field_simp
  have b4 : 1 / ℓ ^ 2 * (1 / (Gc * k)) ≤ 8 / 3 * (1 / (l ^ 4 * M)) := by
    calc 1 / ℓ ^ 2 * (1 / (Gc * k)) ≤ 1 / l ^ 2 * (8 / 3 * (1 / (l ^ 2 * M))) := by
          have : 1 / (N * M) ≤ 1 / (l ^ 2 * M) := one_div_le_one_div_of_le (by positivity) (by gcongr)
          have h2 := hGk.trans (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 8 / 3))
          gcongr
      _ = _ := by field_simp
  set R := Sg₁ + Dp₁ + Cr₁ + Dp₂
  have hR : 0 ≤ R := by positivity
  have b3' := mul_le_mul_of_nonneg_right b3 hR
  have b4' := mul_le_mul_of_nonneg_right b4 (show 0 ≤ κ ^ 2 * P by positivity)
  have e : 1 / ℓ ^ 2 * (ℓ * N * ((1 + δ) * (ℓ / Gc * Gr) + 6 / δ * (t₁ + t₂ + 1 / (Gc * k) * (5 * R))) +
        6 / δ * (1 / (Gc * k) * (5 * (κ ^ 2 * P)))) =
      1 / ℓ ^ 2 * (ℓ * N * ((1 + δ) * (ℓ / Gc * Gr))) + 1 / δ * (6 * (N / ℓ * t₁) + 6 * (N / ℓ * t₂) +
        30 * (N / ℓ * (1 / (Gc * k)) * R) + 30 * (1 / ℓ ^ 2 * (1 / (Gc * k)) * (κ ^ 2 * P))) := by
    field_simp
    ring
  rw [e]
  refine add_le_add m1 ?_
  have e2 : 500 / δ * (κ ^ 2 / (l ^ 4 * M) * P + 1 / (l * M) * (Sg₁ + Sg₂ + (Dp₁ + Dp₂) + (Cr₁ + Cr₂)) +
        1 / l ^ 5 * (Mn₁ + Mn₂) + 1 / l ^ 8 * (Sf₁ + Sf₂) + δ ^ 2 / l ^ 5 * (Wt₁ + Wt₂)) =
      1 / δ * (500 * (1 / (l ^ 4 * M) * (κ ^ 2 * P)) + 500 * (1 / (l * M) * Sg₁) + 500 * (1 / (l * M) * Sg₂) +
        500 * (1 / (l * M) * Dp₁) + 500 * (1 / (l * M) * Dp₂) + 500 * (1 / (l * M) * Cr₁) + 500 * (1 / (l * M) * Cr₂) +
        500 * (1 / l ^ 5 * Mn₁) + 500 * (1 / l ^ 5 * Mn₂) + 500 * (1 / l ^ 8 * Sf₁) + 500 * (1 / l ^ 8 * Sf₂) +
        500 * (δ ^ 2 / l ^ 5 * Wt₁) + 500 * (δ ^ 2 / l ^ 5 * Wt₂)) := by ring
  rw [e2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e3 : 8 / 3 * (1 / (l * M)) * R = 8 / 3 * (1 / (l * M) * Sg₁) + 8 / 3 * (1 / (l * M) * Dp₁) +
      8 / 3 * (1 / (l * M) * Cr₁) + 8 / 3 * (1 / (l * M) * Dp₂) := by simp only [R]; ring
  have e4 : 8 / 3 * (1 / (l ^ 4 * M)) * (κ ^ 2 * P) = 8 / 3 * (1 / (l ^ 4 * M) * (κ ^ 2 * P)) := by ring
  rw [e3] at b3'
  rw [e4] at b4'
  have p0 : 0 ≤ 1 / (l ^ 4 * M) * (κ ^ 2 * P) := by positivity
  have p1 : 0 ≤ 1 / (l * M) * Sg₁ := by positivity
  have p2 : 0 ≤ 1 / (l * M) * Sg₂ := by positivity
  have p3 : 0 ≤ 1 / (l * M) * Dp₁ := by positivity
  have p4 : 0 ≤ 1 / (l * M) * Dp₂ := by positivity
  have p5 : 0 ≤ 1 / (l * M) * Cr₁ := by positivity
  have p6 : 0 ≤ 1 / (l * M) * Cr₂ := by positivity
  have p7 : 0 ≤ 1 / l ^ 5 * Mn₁ := by positivity
  have p8 : 0 ≤ 1 / l ^ 5 * Mn₂ := by positivity
  have p9 : 0 ≤ 1 / l ^ 8 * Sf₁ := by positivity
  have p10 : 0 ≤ 1 / l ^ 8 * Sf₂ := by positivity
  have p11 : 0 ≤ δ ^ 2 / l ^ 5 * Wt₁ := by positivity
  have p12 : 0 ≤ δ ^ 2 / l ^ 5 * Wt₂ := by positivity
  linarith

variable {δ κ : ℝ} {b l M : ℕ} {v : T3 L} {Y : Finset (T3 L)} {ω : T3 L → Label (T3 L)} {a : Fin 3} {I : T3 L}
  {g : T3 L → Cfg (T3 L) → ℂ}

/-- The average of `m` over the good lines in one cell (`ϱ₅`). -/
private lemma lineAvg_le (h : Sizes δ κ b l M L) {G : Finset (T3 L)} {q m : ℕ} (J x₀ : T3 L) (hx₀ : cellIdx l v x₀ = J)
    (hQ : Quiet κ l v Y ω J)
    (hinj : ∀ c ∈ G, ∀ c' ∈ G, ∀ i < m, ∀ i' < m, sh a (q + i) c = sh a (q + i') c' → c = c' ∧ i = i')
    (hT : ∀ c ∈ G, ∀ i < m, cellIdx l v (sh a (q + i) c) = J ∧ ¬Flipped l v ω (sh a (q + i) c) ∧
      cellIdx l v (sh a (q + i) c + ee a) = J ∧ cellIdx l v (sh a (q + i) c - ee a) = J ∧
      ¬Flipped l v ω (sh a (q + i) c + ee a) ∧ ¬Flipped l v ω (sh a (q + i) c - ee a))
    (hc : (1 - δ ^ 2) * (fullCell l v J).card ≤ (G.card : ℝ) * m) :
    ‖lineAvg l v Y g a ω G q m‖ ^ 2 ≤
      64 / ((fullCell l v J).card : ℝ) ^ 2 * ∑ s ∈ fullCell l v J, meanAt κ l v Y g a ω s +
      64 / ((fullCell l v J).card : ℝ) ^ 3 * ∑ s ∈ fullCell l v J, selfAt l v Y g a ω s +
      64 * δ ^ 2 / ((fullCell l v J).card : ℝ) ^ 2 * ∑ s ∈ fullCell l v J, weightAt κ l v Y g ω s +
      1 / ((G.card : ℝ) * m) * ∑ s ∈ fullCell l v J, dipAt l v Y g a ω s := by
  classical
  set e : T3 L × ℕ → T3 L := fun r => sh a (q + r.2) r.1
  have he : Set.InjOn e (G ×ˢ Finset.range m : Finset (T3 L × ℕ)) := by
    rintro ⟨c, i⟩ hr ⟨c', i'⟩ hr' hee
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hr hr'
    obtain ⟨h1, h2⟩ := hinj c hr.1 c' hr'.1 i hr.2 i' hr'.2 hee
    rw [h1, h2]
  set T : Finset (T3 L) := (G ×ˢ Finset.range m).image e
  have hTc : T.card = G.card * m := by
    rw [Finset.card_image_of_injOn he, Finset.card_product, Finset.card_range]
  have hcm := cell_mean κ l h.hl (by have := h.hL; omega) h.hκ h.hκ1 v Y g a ω J x₀ hx₀ hQ T (fun s hs => by
    obtain ⟨⟨c, i⟩, hr, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hr
    exact hT c h1 i (Finset.mem_range.1 h2)) (δ ^ 2) (by have := h.hδ1; have := h.hδ; nlinarith)
    (by rw [hTc]; push_cast; exact hc)
  have e1 : lineAvg l v Y g a ω G q m = (∑ s ∈ T, meanM l v Y g ω a s) / (T.card : ℂ) := by
    rw [Finset.sum_image he, Finset.sum_product, hTc]
    unfold lineAvg
    push_cast
    rfl
  rw [e1]
  refine hcm.trans (le_of_eq ?_)
  rw [hTc]
  push_cast
  rfl

/-- The number of good lines. -/
private lemma good_count (h : Sizes δ κ b l M L) (hI : ValidCell l I) {bad N Gc : ℝ} (hN : (l : ℝ) ^ 2 ≤ N)
    (hbad : bad ≤ 2 * (4 * (b : ℝ) + 1) ^ 2 * κ ^ 2 * (l : ℝ) ^ 2 + 16 * b * l) (hG : N = Gc + bad) :
    (1 - δ ^ 2 + 4 * b / l) * N ≤ Gc := by
  have hl : (0 : ℝ) < l := by have := h.hl; positivity
  have h1 := mul_le_mul_of_nonneg_right h.hε (show (0 : ℝ) ≤ (l : ℝ) ^ 2 by positivity)
  have e1 : (2 * (4 * (b : ℝ) + 1) ^ 2 * κ ^ 2 + 20 * b / l) * (l : ℝ) ^ 2 =
      2 * (4 * (b : ℝ) + 1) ^ 2 * κ ^ 2 * (l : ℝ) ^ 2 + 20 * b * l := by field_simp
  have e2 : (δ ^ 2 - 4 * b / l) * (l : ℝ) ^ 2 = δ ^ 2 * (l : ℝ) ^ 2 - 4 * b * l := by field_simp
  have h2 : bad ≤ (δ ^ 2 - 4 * b / l) * (l : ℝ) ^ 2 := by
    rw [e2]; rw [e1] at h1; linarith
  have h3 : 0 ≤ δ ^ 2 - 4 * b / l := by
    have := h.hε
    have h4 : 0 ≤ 2 * (4 * (b : ℝ) + 1) ^ 2 * κ ^ 2 := by positivity
    have h5 : 20 * (b : ℝ) / l = 5 * (4 * b / l) := by ring
    have h6 : 0 ≤ 4 * (b : ℝ) / l := by positivity
    linarith
  have h4 : bad ≤ (δ ^ 2 - 4 * b / l) * N := h2.trans (mul_le_mul_of_nonneg_left hN h3)
  have e3 : (1 - δ ^ 2 + 4 * b / l) * N = N - (δ ^ 2 - 4 * b / l) * N := by ring
  rw [e3]
  linarith

/-- The good lines contain almost all sites of a cell. -/
private lemma good_sites (h : Sizes δ κ b l M L) {N Gc : ℝ} {l1 : ℕ} (hN : 0 ≤ N) (h1 : l ≤ l1)
    (hG : (1 - δ ^ 2 + 4 * b / l) * N ≤ Gc) : (1 - δ ^ 2) * (l1 * N) ≤ Gc * (l1 - 4 * b : ℕ) := by
  have hl : (0 : ℝ) < l := by have := h.hl; positivity
  have hb4 : 4 * b ≤ l1 := by have := h.hM; have := h.hMl; omega
  have hl1 : (l : ℝ) ≤ l1 := by exact_mod_cast h1
  have hl1' : (0 : ℝ) < l1 := by linarith
  rw [Nat.cast_sub hb4]
  push_cast
  set u : ℝ := 4 * b / l with hu
  have hu0 : 0 ≤ u := by positivity
  have hub : 4 * (b : ℝ) ≤ u * l1 := by
    rw [hu, div_mul_eq_mul_div, le_div_iff₀ hl]
    gcongr
  have hud : u ≤ δ ^ 2 := by
    have := h.hε
    have h4 : 0 ≤ 2 * (4 * (b : ℝ) + 1) ^ 2 * κ ^ 2 := by positivity
    have h5 : 20 * (b : ℝ) / l = 5 * u := by rw [hu]; ring
    linarith
  have hbl : (0 : ℝ) ≤ l1 - 4 * b := by
    have : (4 * (b : ℝ)) ≤ l1 := by exact_mod_cast hb4
    linarith
  have h2 := mul_le_mul_of_nonneg_right hG hbl
  refine le_trans ?_ h2
  have h3 : (1 - δ ^ 2) * l1 ≤ (1 - δ ^ 2 + u) * (l1 - 4 * b) := by
    have e : (1 - δ ^ 2 + u) * (l1 - 4 * b) - (1 - δ ^ 2) * l1 = (u * l1 - 4 * b) + (δ ^ 2 - u) * (4 * b) := by ring
    have : 0 ≤ (δ ^ 2 - u) * (4 * b) := mul_nonneg (by linarith) (by positivity)
    linarith
  calc (1 - δ ^ 2) * (l1 * N) = ((1 - δ ^ 2) * l1) * N := by ring
    _ ≤ ((1 - δ ^ 2 + u) * (l1 - 4 * b)) * N := by gcongr
    _ = _ := by ring

/-- A difference of `m` at two neighbours on a good line, with the weight for the wall behind the cell. -/
private lemma grad_first (h : Sizes δ κ b l M L) (hI : ValidCell l I) {G : Finset (T3 L)} (hG : G ⊆ cross l v I a)
    (hGood : ∀ c ∈ G, GoodLine b l v Y ω a I c) :
    ∑ c ∈ G, ∑ i ∈ Finset.range (lenA l I a - 4 * b - 1), ((i : ℝ) + 1) / (lenA l I a - 4 * b : ℕ) *
        ‖meanM l v Y g ω a (sh a (2 * b + i + 1) c) - meanM l v Y g ω a (sh a (2 * b + i) c)‖ ^ 2 ≤
      ∑ x ∈ fullCell l v I, wtR b l v a x * gradAt b l v Y g ω a x := by
  obtain ⟨b1, b2, b3, b4⟩ := len_bounds l (by have := h.hl; omega) (by have := h.hL; omega) I a hI
  have hl := h.hl
  have hL := h.hL
  have hM := h.hM
  have hMl := h.hMl
  refine le_trans (Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun i hi => ?_)
    (sum_first_le (by omega) (by omega) hI (fun x => wtR b l v a x * gradAt b l v Y g ω a x)
      (fun x => mul_nonneg (weights b l v a x).1 (gradAt_nonneg b l v Y g ω a x)) hG (q := 2 * b)
      (m := lenA l I a - 4 * b - 1) (by omega))
  have hi := Finset.mem_range.1 hi
  obtain ⟨p1, p2⟩ := pos_first l (by omega) (by omega) v I a hI c (hG hc) (2 * b + i) (by omega)
  have hg := hGood c hc
  refine le_of_eq ?_
  unfold wtR gradAt
  rw [p1, p2, sh_add_ee, if_pos ⟨by omega, by omega⟩,
    if_pos ⟨hg.1 _ (by omega), hg.1 _ (by omega), hg.2.1 _ (by omega) (by omega), hg.2.1 _ (by omega) (by omega)⟩]
  have : 2 * b + i - 2 * b = i := by omega
  rw [this]

/-- The same in the second cell, with the weight for the wall before the cell. -/
private lemma grad_second (h : Sizes δ κ b l M L) (hI : ValidCell l I) {G : Finset (T3 L)} (hG : G ⊆ cross l v I a)
    (hGood : ∀ c ∈ G, GoodLine b l v Y ω a I c) :
    ∑ c ∈ G, ∑ i ∈ Finset.range (lenB l I a - 4 * b - 1), (((lenB l I a - 4 * b : ℕ) : ℝ) - 1 - i) / (lenB l I a - 4 * b : ℕ) *
        ‖meanM l v Y g ω a (sh a (lenA l I a + 2 * b + i + 1) c) - meanM l v Y g ω a (sh a (lenA l I a + 2 * b + i) c)‖ ^ 2 ≤
      ∑ x ∈ fullCell l v (nxtCell l I a), wtL b l v a x * gradAt b l v Y g ω a x := by
  obtain ⟨b1, b2, b3, b4⟩ := len_bounds l (by have := h.hl; omega) (by have := h.hL; omega) I a hI
  have hl := h.hl
  have hL := h.hL
  have hM := h.hM
  have hMl := h.hMl
  refine le_trans (Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun i hi => ?_)
    (sum_second_le (by omega) (by omega) hI (fun x => wtL b l v a x * gradAt b l v Y g ω a x)
      (fun x => mul_nonneg (weights b l v a x).2.1 (gradAt_nonneg b l v Y g ω a x)) hG (q := 2 * b)
      (m := lenB l I a - 4 * b - 1) (by omega))
  have hi := Finset.mem_range.1 hi
  obtain ⟨p1, p2⟩ := pos_second l (by omega) (by omega) v I a hI c (hG hc) (2 * b + i) (by omega)
  have hg := hGood c hc
  have e1 : sh a (lenA l I a + 2 * b + i) c = sh a (lenA l I a + (2 * b + i)) c := by rw [add_assoc]
  have e2 : lenA l I a + 2 * b + i + 1 = lenA l I a + (2 * b + i + 1) := by omega
  have e3 : lenA l (nxtCell l I a) a = lenB l I a := rfl
  refine le_of_eq ?_
  unfold wtL gradAt
  rw [e1, p1, p2, sh_add_ee, e2, ← add_assoc, e3, if_pos ⟨by omega, by omega⟩,
    if_pos ⟨hg.1 _ (by omega), by rw [add_assoc]; exact hg.1 _ (by omega), hg.2.2 _ (by omega) (by omega),
      by rw [add_assoc]; exact hg.2.2 _ (by omega) (by omega)⟩]
  have : 2 * b + i - 2 * b = i := by omega
  rw [this]

open Classical in
set_option maxHeartbeats 1600000 in
/-- **The potential at one wall.** -/
theorem wall_bound (h : Sizes δ κ b l M L) (hI : ValidCell l I) (hw : WeakWall κ l v Y ω I (nxtCell l I a)) :
    ∑ x, (if wallL l v a x = I then potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2 else 0) ≤
      (1 + 4 * δ) * (∑ x ∈ fullCell l v I, wtR b l v a x * gradAt b l v Y g ω a x +
        ∑ x ∈ fullCell l v (nxtCell l I a), wtL b l v a x * gradAt b l v Y g ω a x) +
      500 / δ * (∑ s ∈ fullCell l v I, dens δ κ l M v Y g a ω s + ∑ s ∈ fullCell l v (nxtCell l I a), dens δ κ l M v Y g a ω s) := by
  have hl := h.hl
  have hL := h.hL
  have hb := h.hb
  have hM := h.hM
  have hMl := h.hMl
  have hδ := h.hδ
  have hδ1 := h.hδ1
  obtain ⟨b1, b2, b3, b4⟩ := len_bounds l (by omega) (by omega) I a hI
  obtain ⟨c1, c2, c3, c4⟩ := card_cross l (by omega) (by omega) v I a hI
  obtain ⟨w1, w2⟩ := card_wall l (by omega) (by omega) v I a hI
  have hbad := bad_lines κ b l (by omega) (by omega) hL v Y ω a I hI hw
  set I' := nxtCell l I a with hI'
  set S := cross l v I a with hS
  set G := S.filter fun c => GoodLine b l v Y ω a I c with hGdef
  have hG : G ⊆ S := Finset.filter_subset _ _
  have hGood : ∀ c ∈ G, GoodLine b l v Y ω a I c := fun c hc => (Finset.mem_filter.1 hc).2
  have hlr : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hN : (l : ℝ) ^ 2 ≤ S.card := by exact_mod_cast c1
  have hN0 : (0 : ℝ) < S.card := lt_of_lt_of_le (by positivity) hN
  have hSG : (S.card : ℝ) = G.card + (S.filter fun c => ¬GoodLine b l v Y ω a I c).card := by
    rw [hGdef]
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) (fun c => GoodLine b l v Y ω a I c)).symm
  have hGc := good_count h hI hN hbad hSG
  have hbl0 : 0 ≤ 4 * (b : ℝ) / l := by positivity
  have hGc' : (1 - δ ^ 2) * (S.card : ℝ) ≤ G.card := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hN0.le) hGc
    linarith
  have hd2 : δ ^ 2 ≤ 1 / 16 := by
    calc δ ^ 2 ≤ (1 / 4) ^ 2 := by gcongr
      _ = 1 / 16 := by norm_num
  have hG0 : (0 : ℝ) < G.card := lt_of_lt_of_le (mul_pos (by linarith) hN0) hGc'
  have hGne : G.Nonempty := Finset.card_pos.1 (by exact_mod_cast hG0)
  obtain ⟨c₀, hc₀⟩ := hGne
  have hGne : G.Nonempty := ⟨c₀, hc₀⟩
  have p1 := fun c (hc : c ∈ G) i hi => pos_first l (by omega) (by omega) v I a hI c (hG hc) i hi
  have p2 := fun c (hc : c ∈ G) i hi => pos_second l (by omega) (by omega) v I a hI c (hG hc) i hi
  -- the two averages over the cells
  have t₁ := lineAvg_le (Y := Y) (ω := ω) (a := a) (g := g) h (G := G) (q := 2 * b) (m := lenA l I a - 4 * b) I
    (sh a 0 c₀) (p1 c₀ hc₀ 0 (by omega)).1 ⟨fun z hz => (hw.1 z hz).1, hw.2.1⟩
    (fun c hc c' hc' i hi i' hi' he => by
      have e1 := (p1 c hc (2 * b + i) (by omega)).2
      have e2 := (p1 c' hc' (2 * b + i') (by omega)).2
      rw [he] at e1
      have : i = i' := by omega
      subst this
      exact ⟨add_right_cancel he, rfl⟩)
    (fun c hc i hi => by
      obtain ⟨m, hm⟩ : ∃ m, 2 * b + i = m + 1 := ⟨2 * b + i - 1, by omega⟩
      refine ⟨(p1 c hc _ (by omega)).1, (hGood c hc).1 _ (by omega), ?_, ?_, ?_, ?_⟩
      · rw [sh_add_ee]; exact (p1 c hc _ (by omega)).1
      · rw [hm, sh_sub_ee]; exact (p1 c hc _ (by omega)).1
      · rw [sh_add_ee]; exact (hGood c hc).1 _ (by omega)
      · rw [hm, sh_sub_ee]; exact (hGood c hc).1 _ (by omega))
    (by rw [c3]; push_cast; exact good_sites h hN0.le b1 hGc)
  have t₂ := lineAvg_le (Y := Y) (ω := ω) (a := a) (g := g) h (G := G) (q := lenA l I a + 2 * b) (m := lenB l I a - 4 * b) I'
    (sh a (lenA l I a + 0) c₀) (p2 c₀ hc₀ 0 (by omega)).1 ⟨fun z hz => (hw.1 z hz).2, hw.2.2.1⟩
    (fun c hc c' hc' i hi i' hi' he => by
      have e1 := (p2 c hc (2 * b + i) (by omega)).2
      have e2 := (p2 c' hc' (2 * b + i') (by omega)).2
      rw [add_assoc, add_assoc] at he
      rw [he] at e1
      have : i = i' := by omega
      subst this
      exact ⟨add_right_cancel he, rfl⟩)
    (fun c hc i hi => by
      obtain ⟨m, hm⟩ : ∃ m, 2 * b + i = m + 1 := ⟨2 * b + i - 1, by omega⟩
      have hm' : lenA l I a + 2 * b + i = lenA l I a + m + 1 := by omega
      have e0 : lenA l I a + 2 * b + i = lenA l I a + (2 * b + i) := by omega
      refine ⟨by rw [e0]; exact (p2 c hc _ (by omega)).1, (hGood c hc).1 _ (by omega), ?_, ?_, ?_, ?_⟩
      · rw [sh_add_ee, e0, add_assoc]; exact (p2 c hc _ (by omega)).1
      · rw [hm', sh_sub_ee]; exact (p2 c hc _ (by omega)).1
      · rw [sh_add_ee]; exact (hGood c hc).1 _ (by omega)
      · rw [hm', sh_sub_ee]; exact (hGood c hc).1 _ (by omega))
    (by rw [c4]; push_cast; exact good_sites h hN0.le b3 hGc)
  -- the main term
  set A : ℝ := (‖lineAvg l v Y g a ω G (lenA l I a - 2 * b - (M - 4 * b)) (M - 4 * b) -
            lineAvg l v Y g a ω G (2 * b) (lenA l I a - 4 * b)‖ +
          ‖lineAvg l v Y g a ω G (lenA l I a + 2 * b) (M - 4 * b) -
            lineAvg l v Y g a ω G (lenA l I a + 2 * b) (lenB l I a - 4 * b)‖) ^ 2 with hA
  have hgap : gapLen l I a = lenA l I a - lenA l I a / 2 + lenB l I a / 2 := rfl
  have hmain : A ≤ (gapLen l I a : ℝ) / G.card * (∑ x ∈ fullCell l v I, wtR b l v a x * gradAt b l v Y g ω a x +
        ∑ x ∈ fullCell l v I', wtL b l v a x * gradAt b l v Y g ω a x) := by
    have h2 := two_sides G hGne (fun c i => meanM l v Y g ω a (sh a i c)) (2 * b) (lenA l I a - 4 * b) (lenA l I a + 2 * b)
      (lenB l I a - 4 * b) (M - 4 * b) (gapLen l I a) (by omega) (by omega) (by omega) (by rw [hgap]; omega)
    have e : 2 * b + (lenA l I a - 4 * b - (M - 4 * b)) = lenA l I a - 2 * b - (M - 4 * b) := by omega
    rw [e] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Finset.sum_add_distrib]
    exact add_le_add (grad_first h hI hG hGood) (grad_second h hI hG hGood)
  -- the sum over the sites between the planes
  set R := Finset.univ.filter fun x => wallL l v a x = I with hR
  have hℓ : (l : ℝ) ≤ gapLen l I a := by
    have : l ≤ gapLen l I a := by rw [hgap]; omega
    exact_mod_cast this
  have hℓ0 : (0 : ℝ) < gapLen l I a := by linarith
  have hkr : (M : ℝ) / 2 ≤ (M - 4 * b : ℕ) := by
    rw [Nat.cast_sub (by omega)]
    have : (8 * (b : ℝ)) ≤ M := by exact_mod_cast hM
    push_cast
    linarith
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hk0 : (0 : ℝ) < (M - 4 * b : ℕ) := by linarith
  have hang0 : 0 ≤ cellAngle ω I I' := angle_dir_nonneg _ _ (dirVec_unit _) (dirVec_unit _)
  have hrest0 : 0 ≤ restSum κ l M v Y g a ω I :=
    add_nonneg (Finset.sum_nonneg fun s _ => add_nonneg (add_nonneg (singAt_nonneg s) (dipAt_nonneg s)) (crossAt_nonneg s))
      (Finset.sum_nonneg fun s _ => dipAt_nonneg s)
  set τ₁ := ‖lineAvg l v Y g a ω G (2 * b) (lenA l I a - 4 * b)‖ ^ 2 with hτ₁
  set τ₂ := ‖lineAvg l v Y g a ω G (lenA l I a + 2 * b) (lenB l I a - 4 * b)‖ ^ 2 with hτ₂
  have hpoint : ∀ x ∈ R, potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2 ≤ 1 / (gapLen l I a : ℝ) ^ 2 *
      ((1 + δ) * A + 6 / δ * (τ₁ + τ₂ + 1 / ((G.card : ℝ) * (M - 4 * b : ℕ)) * (5 * restSum κ l M v Y g a ω I)) +
        6 / δ * (1 / ((G.card : ℝ) * (M - 4 * b : ℕ)) * (5 * (κ ^ 2 * pairAt l v Y g ω x)))) := by
    intro x hx
    have hxI : wallL l v a x = I := (Finset.mem_filter.1 hx).2
    have hpot : potV κ l v Y ω a x = cellAngle ω I I' / (gapLen l I a : ℝ) ^ 2 := by
      unfold potV
      rw [hxI, if_pos hw]
    have hp0 := pairAt_nonneg (l := l) (v := v) (Y := Y) (g := g) (ω := ω) x
    have hA0 : 0 ≤ A := sq_nonneg _
    have e : potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2 =
        1 / (gapLen l I a : ℝ) ^ 2 * (cellAngle ω I I' * ‖amplAt l v Y g ω x‖ ^ 2) := by rw [hpot]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hxf : Flipped l v ω x
    · rw [amplAt_flipped l v Y g ω x hxf]
      have : 0 ≤ τ₁ := sq_nonneg _
      have : 0 ≤ τ₂ := sq_nonneg _
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    · refine (wall_point h hI hw hG hGood hGne x (w1 x hxI) hxf).trans (le_of_eq ?_)
      ring
  have hsumR : ∑ x, (if wallL l v a x = I then potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2 else 0) =
      ∑ x ∈ R, potV κ l v Y ω a x * ‖amplAt l v Y g ω x‖ ^ 2 := by rw [hR, Finset.sum_filter]
  have hRpair : ∑ x ∈ R, pairAt l v Y g ω x ≤ ∑ x ∈ fullCell l v I, pairAt l v Y g ω x +
      ∑ x ∈ fullCell l v I', pairAt l v Y g ω x := by
    have hdis : Disjoint (fullCell l v I) (fullCell l v I') := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [mem_fullCell] at hx hx'
      exact nxt_ne l (by omega) (by omega) I a hI (hx'.symm.trans hx)
    rw [← Finset.sum_union hdis]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => pairAt_nonneg x
    rw [Finset.mem_union, mem_fullCell, mem_fullCell]
    exact w1 x (Finset.mem_filter.1 hx).2
  rw [hsumR]
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, w2, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  -- the numbers
  have hsn : ∀ (f : T3 L → ℝ) (J : T3 L), (∀ x, 0 ≤ f x) → 0 ≤ ∑ x ∈ fullCell l v J, f x := fun f J hf =>
    Finset.sum_nonneg fun x _ => hf x
  have hcard1 : ((fullCell l v I).card : ℝ) = lenA l I a * S.card := by rw [c3]; push_cast; rfl
  have hcard2 : ((fullCell l v I').card : ℝ) = lenB l I a * S.card := by rw [c4]; push_cast; rfl
  have hb1r : (l : ℝ) ≤ lenA l I a := by exact_mod_cast b1
  have hb3r : (l : ℝ) ≤ lenB l I a := by exact_mod_cast b3
  have har := wall_arith (δ := δ) (κ := κ) (N := S.card) (Gc := G.card) (k := (M - 4 * b : ℕ)) (ℓ := gapLen l I a) (l := l) (M := M)
    (n₁ := (fullCell l v I).card) (n₂ := (fullCell l v I').card) (c₁ := (G.card : ℝ) * (lenA l I a - 4 * b : ℕ))
    (c₂ := (G.card : ℝ) * (lenB l I a - 4 * b : ℕ))
    (Gr := ∑ x ∈ fullCell l v I, wtR b l v a x * gradAt b l v Y g ω a x +
        ∑ x ∈ fullCell l v I', wtL b l v a x * gradAt b l v Y g ω a x) (t₁ := τ₁) (t₂ := τ₂)
    (P := ∑ x ∈ fullCell l v I, pairAt l v Y g ω x + ∑ x ∈ fullCell l v I', pairAt l v Y g ω x)
    (Sg₁ := ∑ x ∈ fullCell l v I, singAt κ l M v Y g a ω x) (Sg₂ := ∑ x ∈ fullCell l v I', singAt κ l M v Y g a ω x)
    (Dp₁ := ∑ x ∈ fullCell l v I, dipAt l v Y g a ω x) (Dp₂ := ∑ x ∈ fullCell l v I', dipAt l v Y g a ω x)
    (Cr₁ := ∑ x ∈ fullCell l v I, crossAt κ l M v Y g a ω x) (Cr₂ := ∑ x ∈ fullCell l v I', crossAt κ l M v Y g a ω x)
    (Mn₁ := ∑ x ∈ fullCell l v I, meanAt κ l v Y g a ω x) (Mn₂ := ∑ x ∈ fullCell l v I', meanAt κ l v Y g a ω x)
    (Sf₁ := ∑ x ∈ fullCell l v I, selfAt l v Y g a ω x) (Sf₂ := ∑ x ∈ fullCell l v I', selfAt l v Y g a ω x)
    (Wt₁ := ∑ x ∈ fullCell l v I, weightAt κ l v Y g ω x) (Wt₂ := ∑ x ∈ fullCell l v I', weightAt κ l v Y g ω x)
    hδ hδ1 (by linarith) hM0 (by exact_mod_cast (by omega : M ≤ l)) hN hGc' hℓ hkr
    (by rw [hcard1]; gcongr) (by rw [hcard2]; gcongr)
    (by rw [hcard1]; exact good_sites h hN0.le b1 hGc) (by rw [hcard2]; exact good_sites h hN0.le b3 hGc)
    (add_nonneg (hsn _ _ fun x => mul_nonneg (weights b l v a x).1 (gradAt_nonneg b l v Y g ω a x))
      (hsn _ _ fun x => mul_nonneg (weights b l v a x).2.1 (gradAt_nonneg b l v Y g ω a x)))
    (add_nonneg (hsn _ _ pairAt_nonneg) (hsn _ _ pairAt_nonneg)) (hsn _ _ singAt_nonneg) (hsn _ _ singAt_nonneg)
    (hsn _ _ dipAt_nonneg) (hsn _ _ dipAt_nonneg) (hsn _ _ crossAt_nonneg) (hsn _ _ crossAt_nonneg)
    (hsn _ _ meanAt_nonneg) (hsn _ _ meanAt_nonneg) (hsn _ _ selfAt_nonneg) (hsn _ _ selfAt_nonneg)
    (hsn _ _ weightAt_nonneg) (hsn _ _ weightAt_nonneg) t₁ t₂
  refine le_trans ?_ (har.trans (le_of_eq ?_))
  · have hrs : restSum κ l M v Y g a ω I = ∑ x ∈ fullCell l v I, singAt κ l M v Y g a ω x +
        ∑ x ∈ fullCell l v I, dipAt l v Y g a ω x + ∑ x ∈ fullCell l v I, crossAt κ l M v Y g a ω x +
          ∑ x ∈ fullCell l v I', dipAt l v Y g a ω x := by
      unfold restSum
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← hrs]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    push_cast
    refine add_le_add ?_ ?_
    · gcongr
    · gcongr
  · congr 2
    unfold dens
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

end HubbardTexture
