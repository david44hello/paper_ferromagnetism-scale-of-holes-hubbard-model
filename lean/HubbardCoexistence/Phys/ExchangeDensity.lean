-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardCoexistence.Phys.Boxes
public import HubbardCoexistence.Phys.Bridge
public import HubbardCoexistence.Phys.ExchangeDensity.Density
public import HubbardCoexistence.Phys.ExchangeDensity.Isoperimetric
import Mathlib

/-! # The undoped exchange density -/

@[expose] public section

noncomputable section

namespace HubbardCoexistence.Phys

open scoped BigOperators
open Filter ExDensity

/-- The operator maximum is the matrix maximum. -/
theorem undopedMax_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : Bipartite G) : undopedMax G = exMax G := by
  obtain ⟨g, hg1, hg2, hg3⟩ := vacancy_gauge G hb (stdSign (V × Fin 2)) (stdSign V)
  have hg : IsVacancyGauge G g := ⟨hg1, hg2, hg3⟩
  have hop : -exchangeOp G = tJOp G 1 - tJOp G 0 := by
    unfold exchangeOp tJOp
    simp
  unfold undopedMax exMax
  congr 1
  refine groundEnergy_eq_bot emb emb_injective g hg1 (fun ψ => ?_) fun ψ hψ η' _ => ?_
  · rw [Submodule.mem_inf]
    constructor
    · rintro ⟨h1, h2⟩ S hS
      by_cases hd : NoDouble S
      · obtain ⟨η, rfl⟩ := exists_emb_of_noDouble hd
        refine h2 _ fun hc => hS η ?_ rfl
        have := card_emb η
        omega
      · exact h1 S hd
    · intro h0
      constructor
      · intro S hd
        refine h0 S ?_
        rintro η _ rfl
        exact hd (noDouble_emb η)
      · intro S hc
        refine h0 S ?_
        rintro η hη rfl
        have := card_emb η
        omega
  · have hp := (Submodule.mem_inf.mp hψ).1
    rw [hop, LinearMap.sub_apply, PiLp.sub_apply, tJOp_apply hg 1 hp η', tJOp_apply hg 0 hp η',
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [← sub_mul, ← Complex.ofReal_sub]
    congr 2
    unfold tjMat
    ring

/-- The even tori converge to the supremum over open boxes. -/
theorem undopedMax_tendsto (d : ℕ) :
    Tendsto (fun n : ℕ => undopedMax (torusGraph d (2 * n + 4)) / ((2 * n + 4 : ℕ) : ℝ) ^ d) atTop
      (nhds (boxDensity d)) := by
  refine (torus_density_tendsto d).congr fun n => ?_
  rw [undopedMax_eq _ (torus_bipartite d (2 * n + 4) ⟨n + 2, by ring⟩)]

theorem exchangeDensity_eq (d : ℕ) : exchangeDensity d = boxDensity d :=
  (undopedMax_tendsto d).limsup_eq

/-- The exchange density exists along even tori and is positive. -/
theorem exchange_density_tendsto (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => undopedMax (torusGraph d (2 * n + 4)) / ((2 * n + 4 : ℕ) : ℝ) ^ d) atTop
      (nhds (exchangeDensity d)) ∧ 0 < exchangeDensity d := by
  rw [exchangeDensity_eq]
  exact ⟨undopedMax_tendsto d, boxDensity_pos hd⟩

/-- Boxes of comparable sides have the same density up to `O(1/l)`. -/
theorem exchange_box (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) (c : Fin d → ℤ) (ℓ : Fin d → ℕ), 1 ≤ l → (∀ j, l ≤ ℓ j ∧ ℓ j ≤ 2 * l) →
      |exMax (regionGraph (latBox c ℓ)) - exchangeDensity d * (latBox c ℓ).card| ≤
        C / l * (latBox c ℓ).card := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨4 * d, by positivity, fun l c ℓ hl hℓ => ?_⟩
  rw [exchangeDensity_eq]
  have h1 := regMax_box_le c fun j => hl.trans (hℓ j).1
  have h2 := boxDensity_mul_le' c hl fun j => (hℓ j).1
  have h3 : (0 : ℝ) ≤ 4 * d / l * (latBox c ℓ).card := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- The two cases of the cell estimate: `v` sites in the region, `w` outside, `v * w ≤ N * b`. -/
private lemma cell_arith {a D v w N b A : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ D) (hv0 : 0 ≤ v) (hw0 : 0 ≤ w)
    (hN : 0 < N) (hsum : v + w = N) (hiso : v * w ≤ N * b) (h1 : A ≤ D * v) (h2 : A ≤ a * N) :
    A ≤ a * v + 2 * D * b := by
  have hD : 0 ≤ D := ha0.trans ha1
  rcases le_total v w with hvw | hvw
  · have h3 : v ≤ 2 * b := by
      refine le_of_mul_le_mul_left ?_ hN
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 hD
    have h5 := mul_nonneg ha0 hv0
    linarith
  · have h3 : w ≤ 2 * b := by
      refine le_of_mul_le_mul_left ?_ hN
      nlinarith
    have h4 := mul_le_mul ha1 h3 hw0 hD
    rw [← hsum] at h2
    linarith

/-- One cubic cell of the region bound: either the region or its complement is small in the cell. -/
private lemma region_cell_le {d : ℕ} (c : Fin d → ℤ) {l : ℕ} (hl : 1 ≤ l) (S : Finset (Fin d → ℤ)) :
    regMax ((latBox c fun _ => l).filter (· ∈ S)) ≤
      boxDensity d * ((latBox c fun _ => l).filter (· ∈ S)).card +
        4 * d * (l * ∑ x ∈ (latBox c fun _ => l).filter (· ∈ S), outDeg S x) := by
  have hsum : (((latBox c fun _ => l).filter (· ∈ S)).card : ℝ) +
      ((latBox c fun _ => l).filter (· ∉ S)).card = (latBox c fun _ => l).card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := latBox c fun _ => l) (· ∈ S)
  have h := cell_arith boxDensity_nonneg boxDensity_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (card_latBox_pos c fun _ : Fin d => hl) hsum (isoperimetric c l S)
    (regMax_le_card ((latBox c fun _ => l).filter (· ∈ S)))
    ((regMax_mono (Finset.filter_subset (· ∈ S) _)).trans (regMax_box_le c fun _ => hl))
  refine h.trans (le_of_eq ?_)
  unfold outDeg
  ring

/-- Upper bound for an arbitrary region inside a box of side `n`, at any smaller length `l`. -/
theorem exchange_region (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (n l : ℕ) (c : Fin d → ℤ) (S : Finset (Fin d → ℤ)), 1 ≤ l → l ≤ n →
      S ⊆ latBox c (fun _ => n) →
      exMax (regionGraph S) ≤ exchangeDensity d * S.card +
        C * ((n : ℝ) ^ d / l + l * latBoundary S) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨4 * d * 2 ^ d, by positivity, fun n l c S hl hln hS => ?_⟩
  rw [exchangeDensity_eq]
  have hpos : (0 : ℝ) < l := by exact_mod_cast hl
  have hside : ∀ _ : Fin d, 1 ≤ l := fun _ => hl
  let m : ℕ := n / l + 1
  let φ := cellIdx c fun _ => l
  let I := latBox (0 : Fin d → ℤ) fun _ => m
  have hmem : ∀ x ∈ S, φ x ∈ I := by
    intro x hx
    refine (cellIdx_mem c hside (fun _ => m) x).mpr ?_
    have h1 := mem_latBox.mp (hS hx)
    rw [mem_latBox]
    intro j
    have h2 : n < l * m := Nat.lt_mul_div_succ n hl
    have h3 : (n : ℤ) < ((l * m : ℕ) : ℤ) := by exact_mod_cast h2
    exact ⟨(h1 j).1, by linarith [(h1 j).2]⟩
  have hcell : ∀ i, S.filter (fun x => φ x = i) = (cell c (fun _ => l) i).filter (· ∈ S) := by
    intro i
    ext x
    rw [Finset.mem_filter, Finset.mem_filter, mem_cell c hside, and_comm]
  have hmain := le_sum_fibre φ (cell c fun _ => l) (mem_cell c hside) I S hmem
  have hterm : ∀ i ∈ I, regMax (S.filter fun x => φ x = i) + 2 * latBoundary (cell c (fun _ => l) i) ≤
      boxDensity d * (S.filter fun x => φ x = i).card +
        4 * d * (l * ∑ x ∈ S.filter (fun x => φ x = i), outDeg S x) + 4 * d / l * (l : ℝ) ^ d := by
    intro i _
    have h1 := region_cell_le (fun j => c j + i j * (l : ℕ)) hl S
    have h2 := latBoundary_box_le (fun j => c j + i j * (l : ℕ)) fun _ : Fin d => (le_refl l)
    have h3 : ((latBox (fun j => c j + i j * (l : ℕ)) fun _ : Fin d => l).card : ℝ) = (l : ℝ) ^ d := by
      rw [card_latBox]; simp
    rw [hcell]
    rw [h3] at h2
    have h4 : 2 * (latBoundary (cell c (fun _ => l) i) : ℝ) ≤ 4 * d / l * (l : ℝ) ^ d := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      unfold cell
      linarith
    exact add_le_add h1 h4
  refine (hmain.trans (Finset.sum_le_sum hterm)).trans ?_
  have hcount : ∑ i ∈ I, ((S.filter fun x => φ x = i).card : ℝ) = S.card := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmem).symm
  have hbd : ∑ i ∈ I, ∑ x ∈ S.filter (fun x => φ x = i), outDeg S x = latBoundary S := by
    rw [latBoundary_eq]
    exact Finset.sum_fiberwise_of_maps_to hmem _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hcount, hbd, Finset.sum_const, nsmul_eq_mul]
  have hI : (I.card : ℝ) = (m : ℝ) ^ d := by
    rw [card_latBox]; simp
  have hvol : (I.card : ℝ) * (4 * d / l * (l : ℝ) ^ d) ≤ 4 * d * 2 ^ d * ((n : ℝ) ^ d / l) := by
    have h1 : (m : ℝ) * l ≤ 2 * n := by
      have h2 : m * l ≤ 2 * n := by
        have := Nat.div_mul_le_self n l
        calc m * l = n / l * l + l := by simp only [m]; ring
          _ ≤ 2 * n := by omega
      exact_mod_cast h2
    have h3 : ((m : ℝ) * l) ^ d ≤ (2 * n) ^ d := pow_le_pow_left₀ (by positivity) h1 d
    rw [mul_pow, mul_pow] at h3
    calc (I.card : ℝ) * (4 * d / l * (l : ℝ) ^ d) = 4 * d / l * ((m : ℝ) ^ d * (l : ℝ) ^ d) := by
          rw [hI]; ring
      _ ≤ 4 * d / l * (2 ^ d * (n : ℝ) ^ d) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have hlb : 4 * (d : ℝ) * (l * latBoundary S) ≤ 4 * d * 2 ^ d * (l * latBoundary S) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  linarith

end HubbardCoexistence.Phys
