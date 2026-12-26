-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.PEquiv
public import HubbardCoexistence.Phys.WindingHierarchy
public import HubbardCoexistence.Phys.Winding.Assemble
import Mathlib

/-!
# Proposition 5.1: the charge-sector bound by coherent propagation of vacancies

The closed equations of `exists_hierarchy` are tested with weighted marginals. The weights sum over all
ways to order the designated pairs in chains behind the marks (`Winding.Words`, `Winding.Weights`). The
unmarked background gives the tagged energy (`Winding.Background`), and the remaining terms are small
against the cost `U` of a designated pair (`Winding.Schur` and the files `Winding.Term*`).
-/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

/-- The bonds are covered by `K` partial injections (on the torus, the `2d` unit translations). -/
def StepCover {V : Type*} (G : SimpleGraph V) (K : ℕ) : Prop :=
  ∃ step : Fin K → PEquiv V V, ∀ x y : V, G.Adj x y → ∃ c, y ∈ step c x

/-- Proposition 5.1 on every finite graph of bounded degree. -/
theorem charge_sector_bound (Δ : ℕ) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (h : ℕ),
      DegLe G Δ → U₀ ≤ U → h ≤ Fintype.card V →
      eTag G U h - C * h / U ≤ eHub G U (Fintype.card V - h) := by
  obtain ⟨CK, hCK, Hker⟩ := exists_kernel Δ
  obtain ⟨CT, hCT, Htag⟩ := tag_adjacent Δ
  have hD : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have hC0 : 0 ≤ CK := zero_le_one.trans hCK
  have hQ : 0 ≤ Δ * CK ^ 3 := by positivity
  have ha : 0 ≤ 3 * Δ + CK * Δ + 2 * (CK ^ 2 * Δ) := by positivity
  refine ⟨1 + 2 * (CT + (3 * Δ + CK * Δ + 2 * (CK ^ 2 * Δ)) + 32 * (Δ * CK ^ 3)),
    48 * (Δ * CK ^ 3) + 1, by positivity, by positivity, ?_⟩
  intro V _ _ G _ U h hG hU hh
  have hU1 : 1 ≤ U := by linarith
  have hU0 : 0 < U := by linarith
  rcases Nat.eq_zero_or_pos h with rfl | h0
  · -- no missing electrons: the sector energy is at least the unrestricted one
    have h1 : eFree G U ≤ eHub G U (Fintype.card V) := by
      refine bot_anti (fun _ _ => trivial) ⟨Finset.univ.image fun x : V => (x, (0 : Fin 2)), ?_⟩
      rw [Finset.card_image_of_injective _ fun x y e => congrArg Prod.fst e, Finset.card_univ]
    simpa [eTag_zero] using h1
  · obtain ⟨K, h1, h2, h3, h4, h5, h6⟩ := Hker V G hG
    have k : Wind.Ker G CK K := ⟨hCK, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨Ψ, g1, g2, g3⟩ := exists_hierarchy (stdSign (V × Fin 2)) G U h hh
    have hT : ∀ j < Fintype.card V, eTag G U (j + 1) ≤ eTag G U j + (U / 2 + CT) := by
      intro j hj
      have := (abs_le.mp (Htag V G U j hG hU0.le hj)).2
      linarith
    have hbig : 3 * Δ + CK * Δ + 2 * (CK ^ 2 * Δ) + 3 * (U / 16) + 32 / U * (Δ * CK ^ 3) + CT ≤ U := by
      have e1 : 32 / U * (Δ * CK ^ 3) ≤ 32 * (Δ * CK ^ 3) :=
        mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hU1) hQ
      linarith
    have key := Wind.hierarchy_bound (stdSign (V × Fin 2)) k hG hU0 g1 g2 g3 hCT.le h0 hh hT hbig
    have e2 : 48 * (Δ * CK ^ 3) * h / U ≤ (48 * (Δ * CK ^ 3) + 1) * h / U := by
      have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
      gcongr
      linarith
    unfold eHub
    linarith

theorem winding_bound (Δ K : ℕ) : ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (h : ℕ),
      DegLe G Δ → StepCover G K → U₀ ≤ U → h ≤ Fintype.card V →
      eTag G U h - C * h / U ≤ eHub G U (Fintype.card V - h) := by
  obtain ⟨U₀, C, hU, hC, H⟩ := charge_sector_bound Δ
  exact ⟨U₀, C, hU, hC, fun V _ _ G _ U h hG _ => H V G U h hG⟩

end HubbardCoexistence.Phys
