-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Jump.Defs
public import HubbardPlane.Jump.WallSum

/-! # The inequality for one label -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture

variable {L : ℕ} [NeZero L]

/-- A sum over different cells is at most the sum over all sites. -/
private lemma sum_cells_le (l : ℕ) (v : T2 L) (V : Finset (T2 L)) (φ : T2 L → T2 L) (hφ : ∀ I ∈ V, ∀ J ∈ V, φ I = φ J → I = J)
    (F : T2 L → ℝ) (hF : ∀ x, 0 ≤ F x) : ∑ I ∈ V, ∑ x ∈ fullCell l v (φ I), F x ≤ ∑ x, F x := by
  classical
  rw [← Finset.sum_biUnion]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hF x
  · intro I hI J hJ hIJ
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    rw [mem_fullCell] at hx hx'
    exact hIJ (hφ I hI J hJ (hx.symm.trans hx'))

/-- The densities add up to the errors. The parts without a direction are counted for every direction. -/
private lemma sum_dens (δ κ : ℝ) (l M : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) : ∑ a, ∑ s, dens δ κ l M v Y g a ω s ≤ 3 * errAll δ κ l M v Y g ω := by
  have e : ∀ a, ∑ s, dens δ κ l M v Y g a ω s = κ ^ 2 / ((l : ℝ) ^ 3 * M) * errPair (2 * l) l v Y g ω +
      (1 / ((l : ℝ) ^ 3 * M) * errNoise (2 * l) l v Y g a ω +
        1 / ((l : ℝ) * M) * (errSing κ l v Y g a M ω + errDip l v Y g a ω + errCross κ l v Y g a M ω) +
        1 / (l : ℝ) ^ 4 * errMean κ l v Y g a ω + 1 / (l : ℝ) ^ 6 * errSelf l v Y g a ω) +
      δ ^ 2 / (l : ℝ) ^ 4 * errWeight κ l v Y g ω := by
    intro a
    have h1 : errPair (2 * l) l v Y g ω = ∑ s, pairAt l v Y g ω s := rfl
    have h0 : errNoise (2 * l) l v Y g a ω = ∑ s, noiseAt l v Y g a ω s := rfl
    have h2 : errSing κ l v Y g a M ω = ∑ s, singAt κ l M v Y g a ω s := rfl
    have h3 : errDip l v Y g a ω = ∑ s, dipAt l v Y g a ω s := rfl
    have h4 : errCross κ l v Y g a M ω = ∑ s, crossAt κ l M v Y g a ω s := rfl
    have h5 : errMean κ l v Y g a ω = ∑ s, meanAt κ l v Y g a ω s := rfl
    have h6 : errSelf l v Y g a ω = ∑ s, selfAt l v Y g a ω s := rfl
    have h7 : errWeight κ l v Y g ω = ∑ s, weightAt κ l v Y g ω s := rfl
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    unfold dens movAt
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have h1 : 0 ≤ errPair (2 * l) l v Y g ω := Finset.sum_nonneg fun x _ => pairAt_nonneg x
  have h7 : 0 ≤ errWeight κ l v Y g ω := Finset.sum_nonneg fun x _ => weightAt_nonneg x
  have h8 : 0 ≤ ∑ a, (1 / ((l : ℝ) ^ 3 * M) * errNoise (2 * l) l v Y g a ω +
        1 / ((l : ℝ) * M) * (errSing κ l v Y g a M ω + errDip l v Y g a ω + errCross κ l v Y g a M ω) +
        1 / (l : ℝ) ^ 4 * errMean κ l v Y g a ω + 1 / (l : ℝ) ^ 6 * errSelf l v Y g a ω) := by
    refine Finset.sum_nonneg fun a _ => ?_
    have q1 : 0 ≤ errNoise (2 * l) l v Y g a ω := Finset.sum_nonneg fun x _ => noiseAt_nonneg x
    have q2 : 0 ≤ errSing κ l v Y g a M ω := Finset.sum_nonneg fun x _ => singAt_nonneg x
    have q3 : 0 ≤ errDip l v Y g a ω := Finset.sum_nonneg fun x _ => dipAt_nonneg x
    have q4 : 0 ≤ errCross κ l v Y g a M ω := Finset.sum_nonneg fun x _ => crossAt_nonneg x
    have q5 : 0 ≤ errMean κ l v Y g a ω := Finset.sum_nonneg fun x _ => meanAt_nonneg x
    have q6 : 0 ≤ errSelf l v Y g a ω := Finset.sum_nonneg fun x _ => selfAt_nonneg x
    positivity
  have p1 : 0 ≤ κ ^ 2 / ((l : ℝ) ^ 3 * M) * errPair (2 * l) l v Y g ω := by positivity
  have p7 : 0 ≤ δ ^ 2 / (l : ℝ) ^ 4 * errWeight κ l v Y g ω := by positivity
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  unfold errAll
  push_cast
  linarith

open Classical in
/-- The jumps for one direction. -/
private lemma one_direction {δ κ : ℝ} {b l M : ℕ} (h : Sizes δ κ b l M L) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (a : Fin 2) :
    ∑ x, jumpE κ l v Y g ω a x ≤
      (1 + 4 * δ) * ∑ x, gradAt b l v Y g ω a x + 1000 / δ * ∑ s, dens δ κ l M v Y g a ω s := by
  have hl := h.hl
  have hL := h.hL
  have hδ := h.hδ
  set V : Finset (T2 L) := Finset.univ.filter fun I => ValidCell l I
  have hR0 : ∀ I, 0 ≤ (1 + 4 * δ) * (∑ x ∈ fullCell l v I, wtR b l v a x * gradAt b l v Y g ω a x +
        ∑ x ∈ fullCell l v (nxtCell l I a), wtL b l v a x * gradAt b l v Y g ω a x) +
      500 / δ * (∑ s ∈ fullCell l v I, dens δ κ l M v Y g a ω s +
        ∑ s ∈ fullCell l v (nxtCell l I a), dens δ κ l M v Y g a ω s) := by
    intro I
    have h1 : ∀ J, 0 ≤ ∑ x ∈ fullCell l v J, wtR b l v a x * gradAt b l v Y g ω a x := fun J =>
      Finset.sum_nonneg fun x _ => mul_nonneg (weights b l v a x).1 (gradAt_nonneg b l v Y g ω a x)
    have h2 : ∀ J, 0 ≤ ∑ x ∈ fullCell l v J, wtL b l v a x * gradAt b l v Y g ω a x := fun J =>
      Finset.sum_nonneg fun x _ => mul_nonneg (weights b l v a x).2.1 (gradAt_nonneg b l v Y g ω a x)
    have h3 : ∀ J, 0 ≤ ∑ s ∈ fullCell l v J, dens δ κ l M v Y g a ω s := fun J =>
      Finset.sum_nonneg fun s _ => dens_nonneg δ κ l M v Y g a ω s
    have := h1 I; have := h2 (nxtCell l I a); have := h3 I; have := h3 (nxtCell l I a)
    positivity
  have hsplit : ∑ x, jumpE κ l v Y g ω a x =
      ∑ I ∈ V, ∑ x, (if wallL l v a x = I then jumpE κ l v Y g ω a x else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq V (wallL l v a x), ite_eq_left]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, valid_wallL l (by omega) (by omega) v x a⟩
  have hwall : ∀ I ∈ V, ∑ x, (if wallL l v a x = I then jumpE κ l v Y g ω a x else 0) ≤
      (1 + 4 * δ) * (∑ x ∈ fullCell l v I, wtR b l v a x * gradAt b l v Y g ω a x +
        ∑ x ∈ fullCell l v (nxtCell l I a), wtL b l v a x * gradAt b l v Y g ω a x) +
      500 / δ * (∑ s ∈ fullCell l v I, dens δ κ l M v Y g a ω s +
        ∑ s ∈ fullCell l v (nxtCell l I a), dens δ κ l M v Y g a ω s) := by
    intro I hI
    by_cases hw : WeakWall κ l v Y ω I (nxtCell l I a)
    · exact wall_bound h (Finset.mem_filter.1 hI).2 hw
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun x _ => ?_)) (hR0 I)
      split_ifs with hx
      · unfold jumpE
        rw [hx, ite_eq_right hw]
      · rfl
  rw [hsplit]
  refine (Finset.sum_le_sum hwall).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hinj : ∀ I ∈ V, ∀ J ∈ V, nxtCell l I a = nxtCell l J a → I = J := fun I hI J hJ =>
    nxt_inj l (by omega) (by omega) I J a (Finset.mem_filter.1 hI).2 (Finset.mem_filter.1 hJ).2
  have g1 := sum_cells_le l v V (fun I => I) (fun I _ J _ h => h) (fun x => wtR b l v a x * gradAt b l v Y g ω a x)
    fun x => mul_nonneg (weights b l v a x).1 (gradAt_nonneg b l v Y g ω a x)
  have g2 := sum_cells_le l v V (fun I => nxtCell l I a) hinj (fun x => wtL b l v a x * gradAt b l v Y g ω a x)
    fun x => mul_nonneg (weights b l v a x).2.1 (gradAt_nonneg b l v Y g ω a x)
  have d1 := sum_cells_le l v V (fun I => I) (fun I _ J _ h => h) (fun s => dens δ κ l M v Y g a ω s)
    fun s => dens_nonneg δ κ l M v Y g a ω s
  have d2 := sum_cells_le l v V (fun I => nxtCell l I a) hinj (fun s => dens δ κ l M v Y g a ω s)
    fun s => dens_nonneg δ κ l M v Y g a ω s
  have g3 : ∑ x, wtR b l v a x * gradAt b l v Y g ω a x + ∑ x, wtL b l v a x * gradAt b l v Y g ω a x ≤
      ∑ x, gradAt b l v Y g ω a x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← add_mul]
    exact mul_le_of_le_one_left (gradAt_nonneg b l v Y g ω a x) (weights b l v a x).2.2
  have e : 1000 / δ * ∑ s, dens δ κ l M v Y g a ω s =
      500 / δ * (∑ s, dens δ κ l M v Y g a ω s + ∑ s, dens δ κ l M v Y g a ω s) := by ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left ((add_le_add g1 g2).trans g3) (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add d1 d2) (by positivity))

/-- **Proposition A.2 for one label**: the jumps cost at most the energy of the flipped spins plus the error terms. -/
theorem jumps_pointwise : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C → ∀ b : ℕ, 1 ≤ b → ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ l₀ : ℕ, ∀ (L : ℕ) [NeZero L] (l M : ℕ) (v : T2 L) (Y : Finset (T2 L))
      (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)), l₀ ≤ l → C * l ≤ L → IsHoleFamily Y g →
      δ ^ 3 * l ≤ M → (M : ℝ) ≤ 2 * δ ^ 3 * l →
      ∑ a, ∑ x, jumpE κ l v Y g ω a x ≤
        (1 + C * δ) * gradM b l v Y g ω + C / δ * errAll δ κ l M v Y g ω := by
  refine ⟨3000, by norm_num, ?_⟩
  intro δ hδ hδ1 b hb
  have hδ4 : δ ≤ 1 / 4 := by
    refine hδ1.le.trans ?_
    norm_num
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨min (1 / 4) (δ / (2 * (4 * (b : ℝ) + 1))), lt_min (by norm_num) (by positivity), ?_⟩
  intro κ hκ hκ0
  refine ⟨5 + ⌈40 * b / δ ^ 2⌉₊ + ⌈8 * b / δ ^ 3⌉₊, ?_⟩
  intro L _ l M v Y g ω hl hL _ hM hM'
  have hl5 : 5 ≤ l := by omega
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hs1 : 20 * (b : ℝ) / l ≤ δ ^ 2 / 2 := by
    have h1 : 40 * b / δ ^ 2 ≤ (l : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈40 * b / δ ^ 2⌉₊ ≤ l))
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hl0]
    linarith
  have hs2 : 2 * (4 * (b : ℝ) + 1) ^ 2 * κ ^ 2 ≤ δ ^ 2 / 2 := by
    have h1 : κ ≤ δ / (2 * (4 * (b : ℝ) + 1)) := hκ0.trans (min_le_right _ _)
    calc 2 * (4 * (b : ℝ) + 1) ^ 2 * κ ^ 2 ≤ 2 * (4 * (b : ℝ) + 1) ^ 2 * (δ / (2 * (4 * (b : ℝ) + 1))) ^ 2 := by gcongr
      _ = δ ^ 2 / 2 := by field_simp
  have hs3 : 8 * b ≤ M := by
    have h1 : 8 * b / δ ^ 3 ≤ (l : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈8 * b / δ ^ 3⌉₊ ≤ l))
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : (8 * b : ℝ) ≤ M := by linarith
    exact_mod_cast h2
  have hs4 : 2 * M ≤ l := by
    have h1 : δ ^ 3 ≤ 1 / 64 := by
      calc δ ^ 3 ≤ (1 / 4) ^ 3 := by gcongr
        _ = 1 / 64 := by norm_num
    have h2 : δ ^ 3 * l ≤ 1 / 64 * l := by gcongr
    have h3 : (2 * M : ℝ) ≤ l := by linarith
    exact_mod_cast h3
  have hsz : Sizes δ κ b l M L := ⟨hδ, hδ4, hκ, hκ0.trans (min_le_left _ _), hb, hl5, by
    have : (4 : ℝ) * l ≤ L := by linarith
    exact_mod_cast this, hs3, hs4, by linarith⟩
  refine (Finset.sum_le_sum fun a _ => one_direction hsz v Y g ω a).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hgr : ∑ a, ∑ x, gradAt b l v Y g ω a x = gradM b l v Y g ω := rfl
  have hg0 : 0 ≤ gradM b l v Y g ω := hgr ▸ Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ =>
    gradAt_nonneg b l v Y g ω a x
  rw [hgr]
  have hd := sum_dens δ κ l M v Y g ω
  refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) hg0) ?_
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans (le_of_eq ?_)
  ring

end HubbardPlane
