-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardFerro.Cert2D.PhiCell

/-! # The pair term on a cell, with approximate values at the nodes -/

@[expose] public section

noncomputable section

namespace HubbardFerro.Cert2D
open HubbardPlane hiding theta0
open HubbardTexture (Mom)

open Set

/-- `nn` with approximate values `u, v` of `hh A, hh B`. -/
def nnA (a u b v k : ℝ) : ℝ := a * u ^ 2 + b * v ^ 2 - u * v * (a + b - k)

theorem nn_node {a u b v k ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hu : hh a ≤ u)
    (hu' : u ≤ hh a + ε) (hv : hh b ≤ v) (hv' : v ≤ hh b + ε) :
    |nn a b k - nnA a u b v k| ≤ 8 * ε * (a + b + k) ∧
      |nn a b k + wF a + wF b - (nnA a u b v k + (a * u ^ 2 + b * v ^ 2))| ≤ 8 * ε * (a + b + k) := by
  have x0 := hh_nonneg a
  have x1 := hh_le_one a
  have y0 := hh_nonneg b
  have y1 := hh_le_one b
  unfold nn nnA wF
  generalize hh a = x at *
  generalize hh b = y at *
  have d1 : 0 ≤ u ^ 2 - x ^ 2 := by nlinarith
  have d2 : u ^ 2 - x ^ 2 ≤ 5 / 2 * ε := by nlinarith
  have d3 : 0 ≤ v ^ 2 - y ^ 2 := by nlinarith
  have d4 : v ^ 2 - y ^ 2 ≤ 5 / 2 * ε := by nlinarith
  have d5 : 0 ≤ u * v - x * y := by nlinarith
  have d6 : u * v - x * y ≤ 5 / 2 * ε := by nlinarith
  have p1 := mul_nonneg ha d1
  have p2 := mul_le_mul_of_nonneg_left d2 ha
  have p3 := mul_nonneg hb d3
  have p4 := mul_le_mul_of_nonneg_left d4 hb
  have p5 := mul_nonneg ha d5
  have p6 := mul_le_mul_of_nonneg_left d6 ha
  have p7 := mul_nonneg hb d5
  have p8 := mul_le_mul_of_nonneg_left d6 hb
  have p9 := mul_nonneg hk d5
  have p10 := mul_le_mul_of_nonneg_left d6 hk
  have q1 := mul_nonneg ha hε
  have q2 := mul_nonneg hb hε
  have q3 := mul_nonneg hk hε
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

/-- Two numbers close to each other at the eight corners give interpolations close to each other. -/
theorem tri_close {x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ x'₀₀ x'₀₁ x'₁₀ x'₁₁ y'₀₀ y'₀₁ y'₁₀ y'₁₁ s t l δ : ℝ}
    (h₀₀ : |x₀₀ - x'₀₀| ≤ δ) (h₀₁ : |x₀₁ - x'₀₁| ≤ δ) (h₁₀ : |x₁₀ - x'₁₀| ≤ δ) (h₁₁ : |x₁₁ - x'₁₁| ≤ δ)
    (g₀₀ : |y₀₀ - y'₀₀| ≤ δ) (g₀₁ : |y₀₁ - y'₀₁| ≤ δ) (g₁₀ : |y₁₀ - y'₁₀| ≤ δ) (g₁₁ : |y₁₁ - y'₁₁| ≤ δ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    |tri x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ s t l - tri x'₀₀ x'₀₁ x'₁₀ x'₁₁ y'₀₀ y'₀₁ y'₁₀ y'₁₁ s t l| ≤ δ := by
  have e : tri x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ s t l - tri x'₀₀ x'₀₁ x'₁₀ x'₁₁ y'₀₀ y'₀₁ y'₁₀ y'₁₁ s t l =
      ln (ln (ln (x₀₀ - x'₀₀) (x₀₁ - x'₀₁) t) (ln (x₁₀ - x'₁₀) (x₁₁ - x'₁₁) t) s)
        (ln (ln (y₀₀ - y'₀₀) (y₀₁ - y'₀₁) t) (ln (y₁₀ - y'₁₀) (y₁₁ - y'₁₁) t) s) l := by
    unfold tri bl ln; ring
  rw [e]
  exact ln_abs_le (ln_abs_le (ln_abs_le h₀₀ h₀₁ ht ht1) (ln_abs_le h₁₀ h₁₁ ht ht1) hs hs1)
    (ln_abs_le (ln_abs_le g₀₀ g₀₁ ht ht1) (ln_abs_le g₁₀ g₁₁ ht ht1) hs hs1) l0 l1

/-- The data of a cell: the nodes `a₀, a₁` with the values `u₀, u₁`, the nodes `b₀, b₁` with `v₀, v₁`, the errors. -/
structure CellD (a₀ a₁ u₀ u₁ eA b₀ b₁ v₀ v₁ eB k₁ k₂ l k ε : ℝ) : Prop where
  c : CellW a₀ a₁ b₀ b₁ k₁ k₂ l k
  hb0 : 0 ≤ b₀
  hk1 : 0 ≤ k₁
  hk12 : k₁ ≤ k₂
  sA : SideI a₀ a₁ eA
  sB : SideI b₀ b₁ eB
  ε0 : 0 ≤ ε
  ε1 : ε ≤ 1 / 2
  u₀l : hh a₀ ≤ u₀
  u₀u : u₀ ≤ hh a₀ + ε
  u₁l : hh a₁ ≤ u₁
  u₁u : u₁ ≤ hh a₁ + ε
  v₀l : hh b₀ ≤ v₀
  v₀u : v₀ ≤ hh b₀ + ε
  v₁l : hh b₁ ≤ v₁
  v₁u : v₁ ≤ hh b₁ + ε

/-- The bound of the error of `nn`. -/
structure ErrD (a₀ a₁ eA b₀ b₁ eB k₁ k₂ ε E : ℝ) : Prop where
  h : (a₁ ≤ 1 ∧ 4 * eB + 8 * ε * (a₁ + b₁ + k₂) ≤ E) ∨
    ∃ Ma Mb, a₁ - k₁ ≤ Ma ∧ k₂ - a₀ ≤ Ma ∧ b₁ - k₁ ≤ Mb ∧ k₂ - b₀ ≤ Mb ∧
      5 * (eA + eB) + 3 * (eA * Mb + eB * Ma) + 8 * ε * (a₁ + b₁ + k₂) ≤ E

section

variable {a₀ a₁ u₀ u₁ eA b₀ b₁ v₀ v₁ eB k₁ k₂ l k ε E : ℝ}

theorem CellD.k_mem (h : CellD a₀ a₁ u₀ u₁ eA b₀ b₁ v₀ v₁ eB k₁ k₂ l k ε) : k₁ ≤ k ∧ k ≤ k₂ := by
  have h1 := h.c.l0
  have h2 := h.c.l1
  have h3 := h.hk12
  rw [h.c.hk]; constructor <;> nlinarith

/-- The error of `nn` on the cell. -/
theorem nn_cell (h : CellD a₀ a₁ u₀ u₁ eA b₀ b₁ v₀ v₁ eB k₁ k₂ l k ε) (hE : ErrD a₀ a₁ eA b₀ b₁ eB k₁ k₂ ε E) {A B : ℝ}
    (hA : A ∈ Icc a₀ a₁) (hB : B ∈ Icc b₀ b₁) :
    |nn A B k - tri (nnA a₀ u₀ b₀ v₀ k₁) (nnA a₀ u₀ b₁ v₁ k₁) (nnA a₁ u₁ b₀ v₀ k₁) (nnA a₁ u₁ b₁ v₁ k₁)
        (nnA a₀ u₀ b₀ v₀ k₂) (nnA a₀ u₀ b₁ v₁ k₂) (nnA a₁ u₁ b₀ v₀ k₂) (nnA a₁ u₁ b₁ v₁ k₂)
        ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀)) l| ≤ E ∧
    |nn A B k + wF A + wF B - tri (nnA a₀ u₀ b₀ v₀ k₁ + (a₀ * u₀ ^ 2 + b₀ * v₀ ^ 2)) (nnA a₀ u₀ b₁ v₁ k₁ + (a₀ * u₀ ^ 2 + b₁ * v₁ ^ 2))
        (nnA a₁ u₁ b₀ v₀ k₁ + (a₁ * u₁ ^ 2 + b₀ * v₀ ^ 2)) (nnA a₁ u₁ b₁ v₁ k₁ + (a₁ * u₁ ^ 2 + b₁ * v₁ ^ 2))
        (nnA a₀ u₀ b₀ v₀ k₂ + (a₀ * u₀ ^ 2 + b₀ * v₀ ^ 2)) (nnA a₀ u₀ b₁ v₁ k₂ + (a₀ * u₀ ^ 2 + b₁ * v₁ ^ 2))
        (nnA a₁ u₁ b₀ v₀ k₂ + (a₁ * u₁ ^ 2 + b₀ * v₀ ^ 2)) (nnA a₁ u₁ b₁ v₁ k₂ + (a₁ * u₁ ^ 2 + b₁ * v₁ ^ 2))
        ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀)) l| ≤ E + 4 * (eA + eB) := by
  obtain ⟨⟨s0, s1⟩, ⟨t0, t1⟩, -, -⟩ := h.c.coord hA hB
  have hk := h.k_mem
  have hk1 := h.hk1
  have hk2 : 0 ≤ k₂ := hk1.trans h.hk12
  have ha0 := h.c.ha0
  have ha1 : 0 ≤ a₁ := ha0.trans h.c.ha.le
  have hb0 := h.hb0
  have hb1 : 0 ≤ b₁ := hb0.trans h.c.hb.le
  have hε := h.ε0
  have hab := h.c.ha.le
  have hbb := h.c.hb.le
  have hkk := h.hk12
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 8 * ε * (a₁ + b₁ + k₂) := ⟨_, rfl⟩
  have node : ∀ a u b v κ, 0 ≤ a → a ≤ a₁ → 0 ≤ b → b ≤ b₁ → 0 ≤ κ → κ ≤ k₂ → hh a ≤ u → u ≤ hh a + ε → hh b ≤ v →
      v ≤ hh b + ε → |nn a b κ - nnA a u b v κ| ≤ δ ∧
        |nn a b κ + wF a + wF b - (nnA a u b v κ + (a * u ^ 2 + b * v ^ 2))| ≤ δ := by
    intro a u b v κ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    obtain ⟨g1, g2⟩ := nn_node h1 h3 h5 hε h.ε1 h7 h8 h9 h10
    have : 8 * ε * (a + b + κ) ≤ δ := by rw [hδ]; gcongr
    exact ⟨g1.trans this, g2.trans this⟩
  have n₀₀ := node a₀ u₀ b₀ v₀ k₁ ha0 hab hb0 hbb hk1 hkk h.u₀l h.u₀u h.v₀l h.v₀u
  have n₀₁ := node a₀ u₀ b₁ v₁ k₁ ha0 hab hb1 le_rfl hk1 hkk h.u₀l h.u₀u h.v₁l h.v₁u
  have n₁₀ := node a₁ u₁ b₀ v₀ k₁ ha1 le_rfl hb0 hbb hk1 hkk h.u₁l h.u₁u h.v₀l h.v₀u
  have n₁₁ := node a₁ u₁ b₁ v₁ k₁ ha1 le_rfl hb1 le_rfl hk1 hkk h.u₁l h.u₁u h.v₁l h.v₁u
  have m₀₀ := node a₀ u₀ b₀ v₀ k₂ ha0 hab hb0 hbb hk2 le_rfl h.u₀l h.u₀u h.v₀l h.v₀u
  have m₀₁ := node a₀ u₀ b₁ v₁ k₂ ha0 hab hb1 le_rfl hk2 le_rfl h.u₀l h.u₀u h.v₁l h.v₁u
  have m₁₀ := node a₁ u₁ b₀ v₀ k₂ ha1 le_rfl hb0 hbb hk2 le_rfl h.u₁l h.u₁u h.v₀l h.v₀u
  have m₁₁ := node a₁ u₁ b₁ v₁ k₂ ha1 le_rfl hb1 le_rfl hk2 le_rfl h.u₁l h.u₁u h.v₁l h.v₁u
  have c1 := tri_close n₀₀.1 n₀₁.1 n₁₀.1 n₁₁.1 m₀₀.1 m₀₁.1 m₁₀.1 m₁₁.1 s0 s1 t0 t1 h.c.l0 h.c.l1
  have c2 := tri_close n₀₀.2 n₀₁.2 n₁₀.2 n₁₁.2 m₀₀.2 m₀₁.2 m₁₀.2 m₁₁.2 s0 s1 t0 t1 h.c.l0 h.c.l1
  have w1 := h.sA.hw A hA
  have w2 := h.sB.hw B hB
  -- the interpolation of the exact values
  have main : |nn A B k - bl (nn a₀ b₀ k) (nn a₀ b₁ k) (nn a₁ b₀ k) (nn a₁ b₁ k) ((A - a₀) / (a₁ - a₀))
      ((B - b₀) / (b₁ - b₀))| ≤ E - δ := by
    rcases hE.h with ⟨g1, g2⟩ | ⟨Ma, Mb, g1, g2, g3, g4, g5⟩
    · exact (nn_interp_in g1 h.c.ha h.sB hA hB).trans (by rw [hδ]; linarith)
    · refine (nn_interp h.sA h.sB hA hB (Ma := Ma) (Mb := Mb) ?_ ?_ ?_).trans (by rw [hδ]; linarith)
      · rw [abs_le]; constructor <;> linarith [hk.1, hk.2]
      · rw [abs_le]; constructor <;> linarith [hk.1, hk.2]
      · rw [abs_le]; constructor <;> linarith [hk.1, hk.2, hB.1, hB.2]
  generalize (A - a₀) / (a₁ - a₀) = s at *
  generalize (B - b₀) / (b₁ - b₀) = t at *
  have e1 : tri (nn a₀ b₀ k₁) (nn a₀ b₁ k₁) (nn a₁ b₀ k₁) (nn a₁ b₁ k₁) (nn a₀ b₀ k₂) (nn a₀ b₁ k₂) (nn a₁ b₀ k₂) (nn a₁ b₁ k₂)
      s t l = bl (nn a₀ b₀ k) (nn a₀ b₁ k) (nn a₁ b₀ k) (nn a₁ b₁ k) s t := by
    rw [h.c.hk]; unfold tri bl nn; ring
  have e2 : tri (nn a₀ b₀ k₁ + wF a₀ + wF b₀) (nn a₀ b₁ k₁ + wF a₀ + wF b₁) (nn a₁ b₀ k₁ + wF a₁ + wF b₀)
      (nn a₁ b₁ k₁ + wF a₁ + wF b₁) (nn a₀ b₀ k₂ + wF a₀ + wF b₀) (nn a₀ b₁ k₂ + wF a₀ + wF b₁) (nn a₁ b₀ k₂ + wF a₁ + wF b₀)
      (nn a₁ b₁ k₂ + wF a₁ + wF b₁) s t l =
      bl (nn a₀ b₀ k) (nn a₀ b₁ k) (nn a₁ b₀ k) (nn a₁ b₁ k) s t + ln (wF a₀) (wF a₁) s + ln (wF b₀) (wF b₁) t := by
    rw [h.c.hk]; unfold tri bl nn ln; ring
  rw [e1] at c1
  rw [e2] at c2
  rw [abs_le] at c1 c2 main w1 w2
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith [c1.1, c1.2, c2.1, c2.2, main.1, main.2, w1.1, w1.2, w2.1, w2.2]

/-- **The pair term on a cell.** Here `M₀, M₁` are the values of `4 (1 - A)` at `a₀, a₁` if exactly one of the two points is
inside of the disk, and zero otherwise. -/
theorem phi_cell {θ M₀ M₁ x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ : ℝ} (hθ : 0 ≤ θ)
    (h : CellD a₀ a₁ u₀ u₁ eA b₀ b₁ v₀ v₁ eB k₁ k₂ l k ε) (hE : ErrD a₀ a₁ eA b₀ b₁ eB k₁ k₂ ε E)
    (hsA : a₁ ≤ 1 ∨ 1 ≤ a₀) (hsB : b₁ ≤ 1 ∨ 1 ≤ b₀)
    (hM : (a₁ ≤ 1 ∧ 1 ≤ b₀ ∧ M₀ = 4 * (1 - a₀) ∧ M₁ = 4 * (1 - a₁)) ∨ ((a₁ ≤ 1 ∧ b₁ ≤ 1 ∨ 1 ≤ a₀ ∧ 1 ≤ b₀) ∧ M₀ = 0 ∧ M₁ = 0))
    {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} (hF : F = fun a u b v κ M => (|M + θ * (κ - nnA a u b v κ)| + θ * E) ^ 2 /
      (8 * (2 * (|a - 1| + |b - 1|) - θ * (nnA a u b v κ + (a * u ^ 2 + b * v ^ 2)) - θ * (E + 4 * (eA + eB)))))
    {D : ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (hD : D = fun a u b v κ =>
      0 < 2 * (|a - 1| + |b - 1|) - θ * (nnA a u b v κ + (a * u ^ 2 + b * v ^ 2)) - θ * (E + 4 * (eA + eB)))
    (d₀₀ : D a₀ u₀ b₀ v₀ k₁) (d₀₁ : D a₀ u₀ b₁ v₁ k₁) (d₁₀ : D a₁ u₁ b₀ v₀ k₁) (d₁₁ : D a₁ u₁ b₁ v₁ k₁)
    (g₀₀ : D a₀ u₀ b₀ v₀ k₂) (g₀₁ : D a₀ u₀ b₁ v₁ k₂) (g₁₀ : D a₁ u₁ b₀ v₀ k₂) (g₁₁ : D a₁ u₁ b₁ v₁ k₂)
    (h₀₀ : F a₀ u₀ b₀ v₀ k₁ M₀ ≤ x₀₀) (h₀₁ : F a₀ u₀ b₁ v₁ k₁ M₀ ≤ x₀₁) (h₁₀ : F a₁ u₁ b₀ v₀ k₁ M₁ ≤ x₁₀)
    (h₁₁ : F a₁ u₁ b₁ v₁ k₁ M₁ ≤ x₁₁) (l₀₀ : F a₀ u₀ b₀ v₀ k₂ M₀ ≤ y₀₀) (l₀₁ : F a₀ u₀ b₁ v₁ k₂ M₀ ≤ y₀₁)
    (l₁₀ : F a₁ u₁ b₀ v₀ k₂ M₁ ≤ y₁₀) (l₁₁ : F a₁ u₁ b₁ v₁ k₂ M₁ ≤ y₁₁) {A B : ℝ} (hA : A ∈ Ico a₀ a₁) (hB : B ∈ Ico b₀ b₁) :
    phi θ A B k ≤ tri x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ ((A - a₀) / (a₁ - a₀)) ((B - b₀) / (b₁ - b₀)) l := by
  have hA' : A ∈ Icc a₀ a₁ := ⟨hA.1, hA.2.le⟩
  have hB' : B ∈ Icc b₀ b₁ := ⟨hB.1, hB.2.le⟩
  obtain ⟨⟨s0, s1⟩, ⟨t0, t1⟩, eA', eB'⟩ := h.c.coord hA' hB'
  obtain ⟨n1, n2⟩ := nn_cell h hE hA' hB'
  have l0 := h.c.l0
  have l1 := h.c.l1
  rw [hD] at d₀₀ d₀₁ d₁₀ d₁₁ g₀₀ g₀₁ g₁₀ g₁₁
  have habs : ∀ {x y : ℝ} {z : ℝ}, (y ≤ 1 ∨ 1 ≤ x) → z ∈ Icc x y → |z - 1| = ln |x - 1| |y - 1| ((z - x) / (y - x)) ∨ y = x := by
    intro x y z h1 hz
    rcases eq_or_ne y x with h2 | h2
    · exact Or.inr h2
    · left
      have h3 : y - x ≠ 0 := sub_ne_zero.mpr h2
      have hxy : x ≤ y := hz.1.trans hz.2
      unfold ln
      rcases h1 with h1 | h1
      · rw [abs_of_nonpos (by linarith [hz.2]), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        field_simp; ring
      · rw [abs_of_nonneg (by linarith [hz.1]), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        field_simp; ring
  have aA := (habs hsA hA').resolve_right h.c.ha.ne'
  have aB := (habs hsB hB').resolve_right h.c.hb.ne'
  have e0 : 0 ≤ θ * E := mul_nonneg hθ ((abs_nonneg _).trans n1)
  have hTT : ∃ M, M = ln M₀ M₁ ((A - a₀) / (a₁ - a₀)) ∧ tt θ A B k = M + θ * k - θ * nn A B k := by
    unfold tt
    rcases hM with ⟨m1, m2, m3, m4⟩ | ⟨m1, m3, m4⟩
    · refine ⟨4 * (1 - A), ?_, ?_⟩
      · rw [m3, m4]; unfold ln
        have : a₁ - a₀ ≠ 0 := by linarith [h.c.ha]
        field_simp; ring
      · have h1 : ¬ B < 1 := not_lt.mpr (m2.trans hB.1)
        have h2 : A < 1 := lt_of_lt_of_le hA.2 m1
        rw [ite_eq_right (fun h => h1 h.2)]
        unfold fF; rw [max_eq_right (by linarith), max_eq_left (by linarith [not_lt.mp h1])]; ring
    · refine ⟨0, by rw [m3, m4]; unfold ln; ring, ?_⟩
      rcases m1 with ⟨m1, m2⟩ | ⟨m1, m2⟩
      · have h2 : A < 1 := lt_of_lt_of_le hA.2 m1
        have h3 : B < 1 := lt_of_lt_of_le hB.2 m2
        rw [ite_eq_left ⟨h2, h3⟩]
        have hn : nn A B k = 0 := by unfold nn; rw [wF_of_lt h2, wF_of_lt h3, hh_lt_one h2]; ring
        rw [hn]; ring
      · have h2 : ¬ A < 1 := not_lt.mpr (m1.trans hA.1)
        rw [ite_eq_right (fun h => h2 h.1)]
        unfold fF; rw [max_eq_left (by linarith [not_lt.mp h2]), max_eq_left (by linarith [m2.trans hB.1])]; ring
  obtain ⟨M, hMe, hT⟩ := hTT
  have hkk := h.c.hk
  unfold phi
  rw [hT]
  unfold dd
  rw [aA, aB]
  rw [hF] at h₀₀ h₀₁ h₁₀ h₁₁ l₀₀ l₀₁ l₁₀ l₁₁
  generalize (A - a₀) / (a₁ - a₀) = s at *
  generalize (B - b₀) / (b₁ - b₀) = t at *
  refine le_trans (sq_div_tri d₀₀ d₀₁ d₁₀ d₁₁ g₀₀ g₀₁ g₁₀ g₁₁ s0 s1 t0 t1 l0 l1 ?_ ?_)
    (tri_mono h₀₀ h₀₁ h₁₀ h₁₁ l₀₀ l₀₁ l₁₀ l₁₁ s0 s1 t0 t1 l0 l1)
  · -- the numerator
    have q1 : |M + θ * k - θ * nn A B k| ≤ |M + θ * k - θ * tri (nnA a₀ u₀ b₀ v₀ k₁) (nnA a₀ u₀ b₁ v₁ k₁) (nnA a₁ u₁ b₀ v₀ k₁)
        (nnA a₁ u₁ b₁ v₁ k₁) (nnA a₀ u₀ b₀ v₀ k₂) (nnA a₀ u₀ b₁ v₁ k₂) (nnA a₁ u₁ b₀ v₀ k₂) (nnA a₁ u₁ b₁ v₁ k₂) s t l| + θ * E := by
      have h1 : ∀ x y : ℝ, |x - y| ≤ E → |M + θ * k - θ * x| ≤ |M + θ * k - θ * y| + θ * E := by
        intro x y hxy
        have h2 : M + θ * k - θ * x = (M + θ * k - θ * y) - θ * (x - y) := by ring
        rw [h2]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hθ]
        have := mul_le_mul_of_nonneg_left hxy hθ
        linarith
      exact h1 _ _ n1
    refine q1.trans ?_
    have q2 : M + θ * k - θ * tri (nnA a₀ u₀ b₀ v₀ k₁) (nnA a₀ u₀ b₁ v₁ k₁) (nnA a₁ u₁ b₀ v₀ k₁)
        (nnA a₁ u₁ b₁ v₁ k₁) (nnA a₀ u₀ b₀ v₀ k₂) (nnA a₀ u₀ b₁ v₁ k₂) (nnA a₁ u₁ b₀ v₀ k₂) (nnA a₁ u₁ b₁ v₁ k₂) s t l =
        tri (M₀ + θ * (k₁ - nnA a₀ u₀ b₀ v₀ k₁)) (M₀ + θ * (k₁ - nnA a₀ u₀ b₁ v₁ k₁)) (M₁ + θ * (k₁ - nnA a₁ u₁ b₀ v₀ k₁))
          (M₁ + θ * (k₁ - nnA a₁ u₁ b₁ v₁ k₁)) (M₀ + θ * (k₂ - nnA a₀ u₀ b₀ v₀ k₂)) (M₀ + θ * (k₂ - nnA a₀ u₀ b₁ v₁ k₂))
          (M₁ + θ * (k₂ - nnA a₁ u₁ b₀ v₀ k₂)) (M₁ + θ * (k₂ - nnA a₁ u₁ b₁ v₁ k₂)) s t l := by
      rw [hMe, hkk]; unfold tri bl ln; ring
    rw [q2]
    have q3 : ∀ x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ : ℝ, |tri x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ s t l| + θ * E ≤
        tri (|x₀₀| + θ * E) (|x₀₁| + θ * E) (|x₁₀| + θ * E) (|x₁₁| + θ * E) (|y₀₀| + θ * E) (|y₀₁| + θ * E) (|y₁₀| + θ * E)
          (|y₁₁| + θ * E) s t l := by
      intro x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁
      have a1 : tri (|x₀₀| + θ * E) (|x₀₁| + θ * E) (|x₁₀| + θ * E) (|x₁₁| + θ * E) (|y₀₀| + θ * E) (|y₀₁| + θ * E)
          (|y₁₀| + θ * E) (|y₁₁| + θ * E) s t l =
          tri |x₀₀| |x₀₁| |x₁₀| |x₁₁| |y₀₀| |y₀₁| |y₁₀| |y₁₁| s t l + θ * E := by unfold tri bl; ring
      rw [a1]
      have a2 : |tri x₀₀ x₀₁ x₁₀ x₁₁ y₀₀ y₀₁ y₁₀ y₁₁ s t l| ≤ tri |x₀₀| |x₀₁| |x₁₀| |x₁₁| |y₀₀| |y₀₁| |y₁₀| |y₁₁| s t l := by
        rw [abs_le]
        constructor
        · have a3 := tri_mono (neg_abs_le x₀₀) (neg_abs_le x₀₁) (neg_abs_le x₁₀) (neg_abs_le x₁₁) (neg_abs_le y₀₀)
            (neg_abs_le y₀₁) (neg_abs_le y₁₀) (neg_abs_le y₁₁) s0 s1 t0 t1 l0 l1
          have a4 : tri (-|x₀₀|) (-|x₀₁|) (-|x₁₀|) (-|x₁₁|) (-|y₀₀|) (-|y₀₁|) (-|y₁₀|) (-|y₁₁|) s t l =
              -tri |x₀₀| |x₀₁| |x₁₀| |x₁₁| |y₀₀| |y₀₁| |y₁₀| |y₁₁| s t l := by unfold tri bl; ring
          rw [a4] at a3; exact a3
        · exact tri_mono (le_abs_self _) (le_abs_self _) (le_abs_self _) (le_abs_self _) (le_abs_self _) (le_abs_self _)
            (le_abs_self _) (le_abs_self _) s0 s1 t0 t1 l0 l1
      linarith
    exact q3 _ _ _ _ _ _ _ _
  · -- the denominator
    have q1 := mul_le_mul_of_nonneg_left (abs_le.mp n2).2 hθ
    have q2 : ∀ p₀₀ p₀₁ p₁₀ p₁₁ r₀₀ r₀₁ r₁₀ r₁₁ : ℝ,
        tri (2 * (|a₀ - 1| + |b₀ - 1|) - θ * p₀₀ - θ * (E + 4 * (eA + eB))) (2 * (|a₀ - 1| + |b₁ - 1|) - θ * p₀₁ - θ * (E + 4 * (eA + eB)))
          (2 * (|a₁ - 1| + |b₀ - 1|) - θ * p₁₀ - θ * (E + 4 * (eA + eB))) (2 * (|a₁ - 1| + |b₁ - 1|) - θ * p₁₁ - θ * (E + 4 * (eA + eB)))
          (2 * (|a₀ - 1| + |b₀ - 1|) - θ * r₀₀ - θ * (E + 4 * (eA + eB))) (2 * (|a₀ - 1| + |b₁ - 1|) - θ * r₀₁ - θ * (E + 4 * (eA + eB)))
          (2 * (|a₁ - 1| + |b₀ - 1|) - θ * r₁₀ - θ * (E + 4 * (eA + eB))) (2 * (|a₁ - 1| + |b₁ - 1|) - θ * r₁₁ - θ * (E + 4 * (eA + eB))) s t l =
        2 * (ln |a₀ - 1| |a₁ - 1| s + ln |b₀ - 1| |b₁ - 1| t) - θ * tri p₀₀ p₀₁ p₁₀ p₁₁ r₀₀ r₀₁ r₁₀ r₁₁ s t l
          - θ * (E + 4 * (eA + eB)) := by
      intro p₀₀ p₀₁ p₁₀ p₁₁ r₀₀ r₀₁ r₁₀ r₁₁; unfold tri bl ln; ring
    rw [q2]
    linarith

end

end HubbardFerro.Cert2D
