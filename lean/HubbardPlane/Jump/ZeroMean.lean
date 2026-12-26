-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Jump.Defs
import all HubbardDoping.Spin.Wall
import all HubbardDoping.Spin.Weights

/-! # The sum over one flipped spin vanishes (Lemma E.4) -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture
open scoped BigOperators ComplexConjugate Matrix

private lemma zeroMean_cellVec_zero_of_not_subset
    {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (p : Label V) (h : ¬p.2 ⊆ A) (σ : Cfg V) :
    cellVec A p σ = 0 := by
  simp [cellVec, h]

/-- The product vector `χ_B` is fixed by the projection onto `χ_B`. -/
private lemma zeroMean_tp_mulVec {V : Type} [Fintype V] [DecidableEq V] (A : Finset V) {χ : Fin 2 → ℂ}
    (hχ : ip χ χ = 1) (B : Finset V) : tp (qm A χ B) *ᵥ prodVec A χ B = prodVec A χ B := by
  have hu := unit_eq χ hχ
  have hφ (y : V) : conj (flipVec χ B y 0) * flipVec χ B y 0 + conj (flipVec χ B y 1) * flipVec χ B y 1 = 1 := by
    unfold flipVec
    split_ifs
    · exact perp_unit χ hu
    · exact hu
  have hp (τ : Cfg V) : prodVec A χ B τ = ∏ y, if y ∈ A then flipVec χ B y (τ y) else 1 := by
    rw [prodVec, Finset.prod_ite_mem, Finset.univ_inter]
  funext σ
  rw [hp σ]
  simp only [Matrix.mulVec, dotProduct, tp, Matrix.of_apply, hp]
  simp only [← Finset.prod_mul_distrib]
  have h2 := (Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset (Fin 2)))
    (fun y i => qm A χ B y (σ y) i * if y ∈ A then flipVec χ B y i else 1)).symm
  rw [Fintype.piFinset_univ] at h2
  refine h2.trans (Finset.prod_congr rfl fun y _ => ?_)
  by_cases hy : y ∈ A
  · simp only [qm, hy, ite_true, pr, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Fin.sum_univ_two]
    linear_combination flipVec χ B y (σ y) * hφ y
  · simp only [qm, hy, ite_false, mul_one, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The lowering operator turns `χ_B` into the sum of the product vectors with one more flipped spin. -/
private lemma zeroMean_lower {V : Type} [Fintype V] [DecidableEq V] (A : Finset V) {χ : Fin 2 → ℂ}
    (hχ : ip χ χ = 1) (B : Finset V) :
    star (raise A χ) *ᵥ prodVec A χ B = ∑ s ∈ A \ B, prodVec A χ (insert s B) := by
  have hu := unit_eq χ hχ
  have hsite (x : V) (hx : x ∈ A) : siteOp x (star (Matrix.vecMulVec χ (star (perp χ)))) *ᵥ prodVec A χ B =
      if x ∉ B then prodVec A χ (insert x B) else 0 := by
    funext σ
    rw [siteOp_mulVec]
    have h1 (i : Fin 2) : prodVec A χ B (Function.update σ x i) =
        flipVec χ B x i * ∏ y ∈ A.erase x, flipVec χ B y (σ y) := by
      rw [prodVec, ← Finset.mul_prod_erase A _ hx, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun y hy => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
    simp only [h1, Fin.sum_univ_two, Matrix.star_apply, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def,
      map_mul, Complex.conj_conj]
    by_cases hB : x ∈ B
    · rw [ite_eq_right (not_not.2 hB)]
      have h2 : flipVec χ B x = perp χ := by simp [flipVec, hB]
      rw [h2, Pi.zero_apply]
      simp only [perp, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · rw [ite_eq_left hB]
      have h2 : flipVec χ B x = χ := by simp [flipVec, hB]
      have h3 : prodVec A χ (insert x B) σ = perp χ (σ x) * ∏ y ∈ A.erase x, flipVec χ B y (σ y) := by
        rw [prodVec, ← Finset.mul_prod_erase A _ hx]
        congr 1
        · simp [flipVec]
        · refine Finset.prod_congr rfl fun y hy => ?_
          simp [flipVec, Finset.ne_of_mem_erase hy]
      rw [h2, h3]
      linear_combination (perp χ (σ x) * ∏ y ∈ A.erase x, flipVec χ B y (σ y)) * hu
  rw [raise, star_sum, Matrix.sum_mulVec]
  simp only [siteOp_star]
  rw [Finset.sum_congr rfl hsite, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp

private lemma zeroMean_projected_insert_sum
    {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (z : Dir) (B : Finset V) (hB : B ⊆ A)
    (hc : 2 * (B.card + 1) ≤ A.card) (σ : Cfg V) :
    (∑ s ∈ A \ B,
      (spinProj A (A.card - 2 * (B.card + 1)) *ᵥ
        prodVec A (dirVec z) (insert s B)) σ) = 0 := by
  have hχ : ip (dirVec z) (dirVec z) = 1 := dirVec_unit z
  have hu := unit_eq _ hχ
  have hW : weightProj A (dirVec z) B.card * tp (qm A (dirVec z) B) = tp (qm A (dirVec z) B) := by
    rw [wq, Finset.sum_mul, Finset.sum_eq_single B]
    · exact q_self A _ hu B
    · intro B' hB' hne
      exact q_ne A _ (Finset.mem_powersetCard.1 hB').1 hB hne
    · intro hn
      exact absurd (Finset.mem_powersetCard.2 ⟨hB, rfl⟩) hn
  have hcom : Commute (spinProj A (A.card - 2 * (B.card + 1))) (star (raise A (dirVec z))) := by
    refine spinProj_commute A _ _ ?_
    rw [lower_eq]
    exact tcs A _
  have h0 : spinProj A (A.card - 2 * (B.card + 1)) *ᵥ prodVec A (dirVec z) B = 0 := by
    rw [← zeroMean_tp_mulVec A hχ B, ← hW, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      low_weight A hχ (by omega), Matrix.zero_mulVec]
  have h1 : ∑ s ∈ A \ B, spinProj A (A.card - 2 * (B.card + 1)) *ᵥ prodVec A (dirVec z) (insert s B) = 0 := by
    rw [← Matrix.mulVec_sum, ← zeroMean_lower A hχ B, Matrix.mulVec_mulVec, hcom.eq, ← Matrix.mulVec_mulVec, h0,
      Matrix.mulVec_zero]
  have h2 := congrFun h1 σ
  rwa [Finset.sum_apply] at h2

/-- **Lemma E.4** for the vectors of one cell. -/
theorem sum_cellVec_insert {V : Type} [Fintype V] [DecidableEq V] (A : Finset V) (z : Dir) (B : Finset V) (hB : B ⊆ A)
    (hc : 2 * B.card < A.card) (σ : Cfg V) : ∑ s ∈ A \ B, cellVec A (z, insert s B) σ = 0 := by
  classical
  by_cases hstep : 2 * (B.card + 1) ≤ A.card
  · let c : ℂ :=
      ((Real.sqrt ((A.card - 2 * (B.card + 1) : ℕ) + 1) : ℝ) : ℂ)
    have hterm (s : V) (hs : s ∈ A \ B) :
        cellVec A (z, insert s B) σ =
          c * (spinProj A (A.card - 2 * (B.card + 1)) *ᵥ
            prodVec A (dirVec z) (insert s B)) σ := by
      rcases Finset.mem_sdiff.mp hs with ⟨hsA, hsB⟩
      have hsub : insert s B ⊆ A := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hsA
        · exact hB hx
      have hcard : (insert s B).card = B.card + 1 := by
        simp [hsB]
      simp [cellVec, hsub, hcard, hstep, c, Pi.smul_apply, smul_eq_mul]
    calc
      _ = ∑ s ∈ A \ B,
          c * (spinProj A (A.card - 2 * (B.card + 1)) *ᵥ
            prodVec A (dirVec z) (insert s B)) σ :=
        Finset.sum_congr rfl hterm
      _ = c * (∑ s ∈ A \ B,
          (spinProj A (A.card - 2 * (B.card + 1)) *ᵥ
            prodVec A (dirVec z) (insert s B)) σ) := by
        rw [Finset.mul_sum]
      _ = 0 := by
        rw [zeroMean_projected_insert_sum A z B hB hstep σ, mul_zero]
  · apply Finset.sum_eq_zero
    intro s hs
    have hsB : s ∉ B := (Finset.mem_sdiff.mp hs).2
    have hcard : (insert s B).card = B.card + 1 := by
      simp [hsB]
    have hn : ¬2 * (insert s B).card ≤ A.card := by
      simpa only [hcard] using hstep
    simp [cellVec, hn]

private lemma zeroMean_sum_cellVec_insert
    {V : Type} [Fintype V] [DecidableEq V]
    (A : Finset V) (z : Dir) (B : Finset V)
    (hc : 2 * B.card < A.card) (σ : Cfg V) :
    ∑ s ∈ A \ B, cellVec A (z, insert s B) σ = 0 := by
  classical
  by_cases hBA : B ⊆ A
  · exact sum_cellVec_insert A z B hBA hc σ
  · apply Finset.sum_eq_zero
    intro s _
    apply zeroMean_cellVec_zero_of_not_subset A (z, insert s B) _ σ
    intro hsub
    apply hBA
    intro b hb
    exact hsub (Finset.mem_insert.mpr (Or.inr hb))

private lemma zeroMean_ampl_zero_of_not_subset
    {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (cell : V → ι) (X : Finset V) (ω : ι → Label V)
    (Ψ : Cfg V → ℂ) (i : ι)
    (h : ¬(ω i).2 ⊆ cellSites cell X i) :
    ampl cell X ω Ψ = 0 := by
  classical
  unfold ampl
  apply Finset.sum_eq_zero
  intro σ _
  have hz : cellVec (cellSites cell X i) (ω i) σ = 0 :=
    zeroMean_cellVec_zero_of_not_subset _ _ h σ
  have hp : (∏ j, cellVec (cellSites cell X j) (ω j) σ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hz
  rw [hp]
  simp

private lemma zeroMean_ampl_update
    {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (cell : V → ι) (X : Finset V) (ω : ι → Label V)
    (Ψ : Cfg V → ℂ) (i : ι) (p : Label V) :
    ampl cell X (Function.update ω i p) Ψ =
      ∑ σ : Cfg V,
        conj (cellVec (cellSites cell X i) p σ *
          ∏ j ∈ Finset.univ.erase i,
            cellVec (cellSites cell X j) (ω j) σ) * Ψ σ := by
  classical
  unfold ampl
  apply Finset.sum_congr rfl
  intro σ _
  have hp :
      (∏ j, cellVec (cellSites cell X j) ((Function.update ω i p) j) σ) =
        cellVec (cellSites cell X i) p σ *
          ∏ j ∈ Finset.univ.erase i,
            cellVec (cellSites cell X j) (ω j) σ := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => cellVec (cellSites cell X j) ((Function.update ω i p) j) σ)
      (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hp]

private lemma zeroMean_sum_ampl_update
    {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (cell : V → ι) (X : Finset V) (ω : ι → Label V)
    (Ψ : Cfg V → ℂ) (i : ι) (T : Finset V) (p : V → Label V)
    (hz : ∀ σ : Cfg V,
      ∑ s ∈ T, cellVec (cellSites cell X i) (p s) σ = 0) :
    ∑ s ∈ T, ampl cell X (Function.update ω i (p s)) Ψ = 0 := by
  classical
  simp_rw [zeroMean_ampl_update]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro σ _
  calc
    (∑ s ∈ T,
        conj (cellVec (cellSites cell X i) (p s) σ *
          ∏ j ∈ Finset.univ.erase i,
            cellVec (cellSites cell X j) (ω j) σ) * Ψ σ) =
        conj ((∑ s ∈ T, cellVec (cellSites cell X i) (p s) σ) *
          ∏ j ∈ Finset.univ.erase i,
            cellVec (cellSites cell X j) (ω j) σ) * Ψ σ := by
      simp only [Finset.sum_mul, map_sum]
    _ = 0 := by
      rw [hz σ]
      simp

open Classical in
/-- **Lemma E.4** for the amplitudes. -/
theorem zero_mean {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ)
    (ω : T2 L → Label (T2 L)) (y : T2 L) (hY : ∀ z ∈ Y, cellIdx l v z ≠ cellIdx l v y)
    (hB : 2 * (ω (cellIdx l v y)).2.card + 2 ≤ (fullCell l v (cellIdx l v y)).card) :
    ∑ s, (if cellIdx l v s = cellIdx l v y ∧ ¬Flipped l v ω s then amplAt l v Y g (addFlip l v ω s) y else 0) = 0 := by
  classical
  let I : T2 L := cellIdx l v y
  let D : Finset (T2 L) := fullCell l v I
  let A : Finset (T2 L) := cellSites (cellIdx l v) (insert y Y) I
  let B : Finset (T2 L) := (ω I).2
  let F : T2 L → ℂ := fun s =>
    ampl (cellIdx l v) (insert y Y)
      (Function.update ω I ((ω I).1, insert s B)) (g y)
  have hA : A = D.erase y := by
    ext s
    simp only [A, D, cellSites, fullCell, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, not_or, Finset.mem_erase]
    constructor
    · rintro ⟨hs, hne, _⟩
      exact ⟨hne, hs⟩
    · rintro ⟨hne, hs⟩
      refine ⟨hs, hne, ?_⟩
      intro hsY
      exact (hY s hsY) hs
  have hyD : y ∈ D := by
    simp [D, fullCell, I]
  have hB' : 2 * B.card + 2 ≤ D.card := hB
  have hcard : A.card + 1 = D.card := by
    rw [hA, Finset.card_erase_of_mem hyD]
    omega
  have hc : 2 * B.card < A.card := by
    omega
  have hyA : y ∉ A := by
    rw [hA]
    simp
  have hsub : A \ B ⊆ D \ B := by
    intro s hs
    rcases Finset.mem_sdiff.mp hs with ⟨hsA, hsB⟩
    rw [hA] at hsA
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hsA).2, hsB⟩
  have hsumsmall : (∑ s ∈ A \ B, F s) = 0 := by
    apply zeroMean_sum_ampl_update (cellIdx l v) (insert y Y) ω (g y) I
      (A \ B) (fun s => ((ω I).1, insert s B))
    intro σ
    exact zeroMean_sum_cellVec_insert A (ω I).1 B hc σ
  have hsum : (∑ s ∈ D \ B, F s) = ∑ s ∈ A \ B, F s := by
    symm
    apply Finset.sum_subset hsub
    intro s hsD hns
    have hsy : s = y := by
      by_contra hne
      apply hns
      refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hsD).2⟩
      rw [hA]
      exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hsD).1⟩
    subst s
    dsimp only [F]
    apply zeroMean_ampl_zero_of_not_subset
      (cellIdx l v) (insert y Y)
      (Function.update ω I ((ω I).1, insert y B)) (g y) I
    simp only [Function.update_self]
    change ¬insert y B ⊆ A
    intro hsub'
    exact hyA (hsub' (by simp))
  have hset :
      (Finset.univ.filter fun s : T2 L =>
        cellIdx l v s = I ∧ ¬Flipped l v ω s) = D \ B := by
    ext s
    simp only [D, fullCell, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hs, hf⟩
      exact ⟨hs, by simpa only [Flipped, hs, B] using hf⟩
    · rintro ⟨hs, hf⟩
      exact ⟨hs, by simpa only [Flipped, hs, B] using hf⟩
  calc
    _ = ∑ s ∈ D \ B, F s := by
      change (∑ s, if cellIdx l v s = I ∧ ¬Flipped l v ω s then
        amplAt l v Y g (addFlip l v ω s) y else 0) = _
      rw [← Finset.sum_filter, hset]
      apply Finset.sum_congr rfl
      intro s hs
      have hsD : s ∈ D := (Finset.mem_sdiff.mp hs).1
      have hsc : cellIdx l v s = I := by
        simpa only [D, fullCell, Finset.mem_filter,
          Finset.mem_univ, true_and] using hsD
      simp only [amplAt, addFlip, hsc, F, B]
    _ = ∑ s ∈ A \ B, F s := hsum
    _ = 0 := hsumsmall

end HubbardPlane
