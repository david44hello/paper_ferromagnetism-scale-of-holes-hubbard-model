-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Trace.Defs
public import HubbardDoping.Trace.HilbertSchmidt
public import HubbardDoping.Trace.Box

/-! # The trace inequality for `D^* D - Q` on `ℓ²(ℤ; G)`, tested on families of vectors -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Trace

open scoped InnerProductSpace ENNReal
open Filter Topology

section Coordinates

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- The matrix of an operator in a finite orthonormal family. -/
private def compress {r : ℕ} (e : Fin r → G) (A : G →L[ℂ] G) : Matrix (Fin r) (Fin r) ℂ :=
  fun a b => ⟪e a, A (e b)⟫_ℂ

private lemma compress_form {r : ℕ} (e : Fin r → G) (A : G →L[ℂ] G) (c : Fin r → ℂ) :
    star c ⬝ᵥ (compress e A).mulVec c = ⟪∑ a, c a • e a, A (∑ b, c b • e b)⟫_ℂ := by
  simp only [dotProduct, Matrix.mulVec, compress, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma coord_norm {r : ℕ} {e : Fin r → G} (he : Orthonormal ℂ e) (c : Fin r → ℂ) :
    ∑ a, ‖c a‖ ^ 2 = ‖∑ a, c a • e a‖ ^ 2 := by
  have h := he.inner_sum c c Finset.univ
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ((‖∑ a, c a • e a‖ ^ 2 : ℝ) : ℂ) = ((∑ a, ‖c a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
    exact Complex.conj_mul' (c a)
  exact (Complex.ofReal_injective h2).symm

private lemma compress_isHermitian {r : ℕ} (e : Fin r → G) {A : G →L[ℂ] G} (hA : A.IsPositive) :
    (compress e A).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, compress, RCLike.star_def, inner_conj_symm]
  exact hA.inner_left_eq_inner_right _ _

private lemma compress_trace {r : ℕ} (e : Fin r → G) {A : G →L[ℂ] G} (hA : A.IsPositive) :
    (Matrix.trace (compress e A * compress e A)).re = ∑ b, ∑ a, ‖⟪e a, A (e b)⟫_ℂ‖ ^ 2 := by
  have h : Matrix.trace (compress e A * compress e A) = ((∑ b, ∑ a, ‖⟪e a, A (e b)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← Complex.conj_mul']
    congr 1
    exact ((compress_isHermitian e hA).apply b a).symm
  rw [h, Complex.ofReal_re]

private lemma compress_trace_le {r : ℕ} {e : Fin r → G} (he : Orthonormal ℂ e) {A : G →L[ℂ] G}
    (hA : A.IsPositive) :
    ENNReal.ofReal (Matrix.trace (compress e A * compress e A)).re ≤ hsNormSq A := by
  rw [compress_trace e hA]
  calc ENNReal.ofReal (∑ b, ∑ a, ‖⟪e a, A (e b)⟫_ℂ‖ ^ 2) ≤ ENNReal.ofReal (∑ b, ‖A (e b)‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun b _ => he.sum_inner_products_le (A (e b)))
    _ = ∑ b, ENNReal.ofReal (‖A (e b)‖ ^ 2) := ENNReal.ofReal_sum_of_nonneg fun b _ => sq_nonneg _
    _ ≤ hsNormSq A := le_iSup_of_le r (le_iSup_of_le e (le_iSup_of_le he le_rfl))

private lemma re_inner_le {A : G →L[ℂ] G} {q : ℝ} (hA : ‖A‖ ≤ q) (x : G) : (⟪x, A x⟫_ℂ).re ≤ q * ‖x‖ ^ 2 := by
  calc (⟪x, A x⟫_ℂ).re ≤ ‖x‖ * ‖A x‖ := re_inner_le_norm (𝕜 := ℂ) x (A x)
    _ ≤ ‖x‖ * (q * ‖x‖) := by gcongr; exact A.le_of_opNorm_le hA x
    _ = q * ‖x‖ ^ 2 := by ring

/-- Finitely many vectors lie in the span of a finite orthonormal family. -/
private lemma exists_coordinates {ι : Type*} [Finite ι] (x : ι → G) :
    ∃ (r : ℕ) (e : Fin r → G), Orthonormal ℂ e ∧ ∀ i, ∑ a, ⟪e a, x i⟫_ℂ • e a = x i := by
  let W : Submodule ℂ G := Submodule.span ℂ (Set.range x)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
  let b := stdOrthonormalBasis ℂ W
  refine ⟨Module.finrank ℂ W, fun a => (b a : G), ?_, fun i => ?_⟩
  · exact b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  · have h := congrArg (fun y : W => (y : G)) (b.sum_repr' ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simpa using h

end Coordinates

section Truncation

variable {G : Type} [NormedAddCommGroup G]

private lemma norm_sq_eq_tsum (g : lp (fun _ : ℤ => G) 2) : ‖g‖ ^ 2 = ∑' n : ℤ, ‖g n‖ ^ 2 := by
  simpa using (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g)

/-- The cut-off to `{-N, …, N}`. -/
private def trunc (N : ℕ) (g : lp (fun _ : ℤ => G) 2) : lp (fun _ : ℤ => G) 2 :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, lp.single 2 n (g n)

private lemma trunc_apply (N : ℕ) (g : lp (fun _ : ℤ => G) 2) (n : ℤ) :
    trunc N g n = if n ∈ Finset.Icc (-(N : ℤ)) N then g n else 0 := by
  simp only [trunc, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]

private lemma trunc_norm_le (N : ℕ) (g : lp (fun _ : ℤ => G) 2) : ‖trunc N g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  have h1 := lp.norm_sum_single (p := 2) (by norm_num) (fun n => g n) (Finset.Icc (-(N : ℤ)) N)
  have h2 := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) g (Finset.Icc (-(N : ℤ)) N)
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h1 h2
  exact h1.trans_le h2

private lemma trunc_tendsto (g : lp (fun _ : ℤ => G) 2) : Tendsto (fun N => trunc N g) atTop (𝓝 g) :=
  (lp.hasSum_single (by norm_num) g).comp (Finset.tendsto_Icc_neg (R := ℤ))

private lemma trunc_sum [InnerProductSpace ℂ G] {m : ℕ} (N : ℕ) (c : Fin m → ℂ)
    (v : Fin m → lp (fun _ : ℤ => G) 2) : ∑ i, c i • trunc N (v i) = trunc N (∑ i, c i • v i) := by
  refine lp.ext (funext fun n => ?_)
  rw [trunc_apply]
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, trunc_apply]
  split_ifs <;> simp

/-- A sum over the sites `j - N`, `j < 2 N + 1`. -/
private lemma sum_sites {X : Type*} [AddCommMonoid X] (N : ℕ) (s : Finset ℤ) (hsN : s ⊆ Finset.Icc (-(N : ℤ)) N)
    (f : ℤ → X) (hf : ∀ n ∉ s, f n = 0) : ∑ j : Fin (2 * N + 1), f ((j : ℕ) - (N : ℤ)) = ∑ n ∈ s, f n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f ((j : ℤ) - N)),
    Finset.sum_subset hsN fun n _ hn => hf n hn]
  refine Finset.sum_bij (fun j _ => (j : ℤ) - N) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro a _ b _ hab
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact ⟨(n + N).toNat, by rw [Finset.mem_range]; omega, by omega⟩
  · intro _ _
    rfl

end Truncation

section Core

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

private lemma kinetic_eq (D : lp (fun _ : ℤ => G) 2 →L[ℂ] lp (fun _ : ℤ => G) 2)
    (hD : ∀ g n, D g n = g (n + 1) - g n) (N : ℕ) (w : lp (fun _ : ℤ => G) 2)
    (hw : ∀ n ∉ Finset.Icc (-(N : ℤ)) N, w n = 0) :
    ‖D w‖ ^ 2 = ∑ k ∈ Finset.range (2 * N + 1 + 1), ‖w ((k : ℤ) - N) - w ((k : ℤ) - 1 - N)‖ ^ 2 := by
  have hinj : Function.Injective (fun k : ℕ => (k : ℤ) - 1 - N) := fun a b hab => by
    simp only at hab
    omega
  rw [norm_sq_eq_tsum, tsum_eq_sum (s := (Finset.range (2 * N + 1 + 1)).map ⟨_, hinj⟩), Finset.sum_map]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.Embedding.coeFn_mk, hD]
    rw [show (k : ℤ) - 1 - N + 1 = (k : ℤ) - N by ring]
  · intro n hn
    have h1 : n + 1 ∉ Finset.Icc (-(N : ℤ)) N ∧ n ∉ Finset.Icc (-(N : ℤ)) N := by
      by_contra hcon
      apply hn
      rw [Finset.mem_map]
      refine ⟨(n + 1 + N).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        simp only [Finset.mem_Icc] at hcon
        omega
      · simp only [Finset.mem_Icc] at hcon
        simp only [Function.Embedding.coeFn_mk]
        omega
    rw [hD, hw _ h1.1, hw _ h1.2, sub_zero, norm_zero]
    norm_num

/-- The coordinates of a function on the sites `j - N`. -/
private def coords {r : ℕ} (e : Fin r → G) (N : ℕ) (w : lp (fun _ : ℤ => G) 2) :
    Fin (2 * N + 1) × Fin r → ℂ := fun x => ⟪e x.2, w ((x.1 : ℕ) - (N : ℤ))⟫_ℂ

private lemma lineExt_coords {r : ℕ} (e : Fin r → G) (N : ℕ) (w : lp (fun _ : ℤ => G) 2)
    (hw : ∀ n ∉ Finset.Icc (-(N : ℤ)) N, w n = 0) (n : ℕ) (a : Fin r) :
    lineExt (coords e N w) n a = ⟪e a, w ((n : ℤ) - 1 - N)⟫_ℂ := by
  unfold lineExt
  split_ifs with h
  · simp only [coords]
    rw [Nat.cast_sub h.1, Nat.cast_one]
  · rw [hw _ (by rw [Finset.mem_Icc]; omega), inner_zero_right]

private lemma coords_form (D : lp (fun _ : ℤ => G) 2 →L[ℂ] lp (fun _ : ℤ => G) 2)
    (hD : ∀ g n, D g n = g (n + 1) - g n) (Q : ℤ → G →L[ℂ] G) (s : Finset ℤ) (hs : ∀ n ∉ s, Q n = 0) (N : ℕ)
    (hsN : s ⊆ Finset.Icc (-(N : ℤ)) N) (w : lp (fun _ : ℤ => G) 2)
    (hw : ∀ n ∉ Finset.Icc (-(N : ℤ)) N, w n = 0) {r : ℕ} (e : Fin r → G) (he : Orthonormal ℂ e)
    (hx : ∀ n, ∑ a, ⟪e a, w n⟫_ℂ • e a = w n) :
    (star (coords e N w) ⬝ᵥ (lineMatrix (2 * N + 1)
        fun j => compress e (Q ((j : ℕ) - (N : ℤ)))).mulVec (coords e N w)).re =
      ‖D w‖ ^ 2 - ∑ n ∈ s, (⟪w n, Q n (w n)⟫_ℂ).re := by
  rw [lineMatrix_form, kinetic_eq D hD N w hw]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [lineExt_coords e N w hw, ← inner_sub_right]
    rw [coord_norm he]
    simp only [inner_sub_right, sub_smul, Finset.sum_sub_distrib, hx]
    rw [show ((k + 1 : ℕ) : ℤ) - 1 - N = (k : ℤ) - N by push_cast; ring]
  · rw [← sum_sites N s hsN (fun n => (⟪w n, Q n (w n)⟫_ℂ).re) fun n hn => by simp [hs n hn]]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [compress_form]
    simp only [coords, hx]

private lemma coords_contraction {m : ℕ} (N : ℕ) (w : Fin m → lp (fun _ : ℤ => G) 2)
    (hc : ∀ c : Fin m → ℂ, ‖∑ i, c i • w i‖ ^ 2 ≤ ∑ i, ‖c i‖ ^ 2) {r : ℕ} (e : Fin r → G)
    (he : Orthonormal ℂ e) (c : Fin m → ℂ) :
    ∑ x, ‖∑ i, c i * coords e N (w i) x‖ ^ 2 ≤ ∑ i, ‖c i‖ ^ 2 := by
  refine le_trans ?_ (hc c)
  set g := ∑ i, c i • w i with hg
  have h1 : ∀ x, ∑ i, c i * coords e N (w i) x = coords e N g x := by
    intro x
    simp only [hg, coords, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, inner_sum,
      inner_smul_right]
  simp only [h1]
  rw [Fintype.sum_prod_type]
  calc ∑ j : Fin (2 * N + 1), ∑ a, ‖coords e N g (j, a)‖ ^ 2
      ≤ ∑ j : Fin (2 * N + 1), ‖g ((j : ℕ) - (N : ℤ))‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => he.sum_inner_products_le (g ((j : ℕ) - (N : ℤ)))
    _ = ∑ j : Fin (2 * N + 1), ‖trunc N g ((j : ℕ) - (N : ℤ))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj := j.isLt
        rw [trunc_apply, ite_eq_left (by rw [Finset.mem_Icc]; omega)]
    _ = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖trunc N g n‖ ^ 2 := by
        refine sum_sites N _ (Finset.Subset.refl _) (fun n => ‖trunc N g n‖ ^ 2) fun n hn => ?_
        rw [trunc_apply, ite_eq_right hn, norm_zero]
        norm_num
    _ ≤ ‖trunc N g‖ ^ 2 := by
        have h2 := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (trunc N g) (Finset.Icc (-(N : ℤ)) N)
        simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using h2
    _ ≤ ‖g‖ ^ 2 := trunc_norm_le N g

/-- The bound for functions that vanish outside `{-N, …, N}`. -/
private lemma family_bound_finite (D : lp (fun _ : ℤ => G) 2 →L[ℂ] lp (fun _ : ℤ => G) 2)
    (hD : ∀ g n, D g n = g (n + 1) - g n) (Q : ℤ → G →L[ℂ] G) (s : Finset ℤ) (q : ℝ)
    (hQ : ∀ n, (Q n).IsPositive) (hq : ∀ n, ‖Q n‖ ≤ q) (hs : ∀ n ∉ s, Q n = 0) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (N : ℕ) (hsN : s ⊆ Finset.Icc (-(N : ℤ)) N) (m : ℕ) (w : Fin m → lp (fun _ : ℤ => G) 2)
    (hw : ∀ i, ∀ n ∉ Finset.Icc (-(N : ℤ)) N, w i n = 0)
    (hc : ∀ c : Fin m → ℂ, ‖∑ i, c i • w i‖ ^ 2 ≤ ∑ i, ‖c i‖ ^ 2) :
    ENNReal.ofReal (∑ i, (max 0 (-(‖D (w i)‖ ^ 2 - ∑ n ∈ s, (⟪w i n, Q n (w i n)⟫_ℂ).re))) ^ (3 / 2 : ℝ)) ≤
      ENNReal.ofReal (3 / 16 / (1 - Real.sqrt q / 3)) * ∑ n ∈ s, hsNormSq (Q n) := by
  obtain ⟨r, e, he, hx⟩ := exists_coordinates
    (fun p : Fin m × Finset.Icc (-(N : ℤ)) (N : ℤ) => w p.1 p.2)
  have hx' : ∀ i n, ∑ a, ⟪e a, w i n⟫_ℂ • e a = w i n := by
    intro i n
    by_cases hn : n ∈ Finset.Icc (-(N : ℤ)) N
    · exact hx (i, ⟨n, hn⟩)
    · simp [hw i n hn]
  have hsq : Real.sqrt q ≤ 1 := Real.sqrt_le_one.mpr hq1
  have hpos : 0 < 1 - Real.sqrt q / 3 := by linarith
  set Q' : Fin (2 * N + 1) → Matrix (Fin r) (Fin r) ℂ := fun j => compress e (Q ((j : ℕ) - (N : ℤ))) with hQ'
  have hH : ∀ j, (Q' j).IsHermitian := fun j => compress_isHermitian e (hQ _)
  have hP := peierls_neg (3 / 2) (by norm_num) (lineMatrix_isHermitian (2 * N + 1) Q' hH)
    (fun i => coords e N (w i)) (coords_contraction N w hc e he)
  have hM := lineMatrix_negMoment (2 * N + 1) Q' hH q hq0 hq1 (by
    intro j v
    rw [hQ', compress_form, coord_norm he]
    exact re_inner_le (hq _) _)
  have hE : ∀ i, (star (coords e N (w i)) ⬝ᵥ (lineMatrix (2 * N + 1) Q').mulVec (coords e N (w i))).re =
      ‖D (w i)‖ ^ 2 - ∑ n ∈ s, (⟪w i n, Q n (w i n)⟫_ℂ).re := fun i =>
    coords_form D hD Q s hs N hsN (w i) (hw i) e he (hx' i)
  simp only [hE] at hP
  have hT0 : ∀ j, 0 ≤ (Matrix.trace (Q' j * Q' j)).re := by
    intro j
    rw [hQ', compress_trace e (hQ _)]
    positivity
  calc _ ≤ ENNReal.ofReal (3 / 16 / (1 - Real.sqrt q / 3) * ∑ j, (Matrix.trace (Q' j * Q' j)).re) := by
        refine ENNReal.ofReal_le_ofReal (hP.trans ?_)
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
        exact hM
    _ = ENNReal.ofReal (3 / 16 / (1 - Real.sqrt q / 3)) *
          ∑ j, ENNReal.ofReal (Matrix.trace (Q' j * Q' j)).re := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun j _ => hT0 j]
    _ ≤ ENNReal.ofReal (3 / 16 / (1 - Real.sqrt q / 3)) *
          ∑ j : Fin (2 * N + 1), hsNormSq (Q ((j : ℕ) - (N : ℤ))) := by
        gcongr with j _
        exact compress_trace_le he (hQ _)
    _ = _ := by
        rw [sum_sites N s hsN (fun n => hsNormSq (Q n)) fun n hn => by simp [hs n hn, hsNormSq]]

end Core

/-- The bound for `D^* D - Q` on `ℓ²(ℤ; G)`, `0 ≤ Q ≤ q ≤ 1` with `Q n = 0` outside a finite set, with the sharp constant `3/16`, up to a factor that tends to one for
small `q`. The vectors `R u_i` are the image of an orthonormal family under a contraction `R`. -/
theorem family_bound (G : Type) [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (D : lp (fun _ : ℤ => G) 2 →L[ℂ] lp (fun _ : ℤ => G) 2) (hD : ∀ g n, D g n = g (n + 1) - g n)
    (Q : ℤ → G →L[ℂ] G) (s : Finset ℤ) (q : ℝ) (hQ : ∀ n, (Q n).IsPositive) (hq : ∀ n, ‖Q n‖ ≤ q)
    (hs : ∀ n ∉ s, Q n = 0) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (R : lp (fun _ : ℤ => G) 2 →L[ℂ] lp (fun _ : ℤ => G) 2) (hR : ∀ g, ‖R g‖ ≤ ‖g‖)
    (m : ℕ) (u : Fin m → lp (fun _ : ℤ => G) 2) (hu : Orthonormal ℂ u) :
    ENNReal.ofReal (∑ i, (max 0 (-(‖D (R (u i))‖ ^ 2 -
        ∑ n ∈ s, (⟪R (u i) n, Q n (R (u i) n)⟫_ℂ).re))) ^ (3 / 2 : ℝ)) ≤
      ENNReal.ofReal (3 / 16 / (1 - Real.sqrt q / 3)) * ∑ n ∈ s, hsNormSq (Q n) := by
  have hcont : Continuous fun w : Fin m → lp (fun _ : ℤ => G) 2 =>
      ENNReal.ofReal (∑ i, (max 0 (-(‖D (w i)‖ ^ 2 -
        ∑ n ∈ s, (⟪w i n, Q n (w i n)⟫_ℂ).re))) ^ (3 / 2 : ℝ)) := by
    have hev : ∀ i n, Continuous fun w : Fin m → lp (fun _ : ℤ => G) 2 => w i n := fun i n =>
      ((lp.lipschitzWith_one_eval (E := fun _ : ℤ => G) 2 n).continuous).comp (continuous_apply i)
    refine ENNReal.continuous_ofReal.comp (continuous_finsetSum _ fun i _ => ?_)
    refine Continuous.rpow_const ?_ fun _ => Or.inr (by norm_num)
    refine continuous_const.max (Continuous.neg (Continuous.sub ?_ (continuous_finsetSum _ fun n _ => ?_)))
    · exact ((D.continuous.comp (continuous_apply i)).norm).pow 2
    · exact Complex.continuous_re.comp ((hev i n).inner ((Q n).continuous.comp (hev i n)))
  have hlim : Tendsto (fun N => fun i => trunc N (R (u i))) atTop (𝓝 fun i => R (u i)) :=
    tendsto_pi_nhds.mpr fun i => trunc_tendsto (R (u i))
  refine le_of_tendsto ((hcont.tendsto _).comp hlim) ?_
  have hsub : ∀ᶠ N : ℕ in atTop, s ⊆ Finset.Icc (-(N : ℤ)) N :=
    (Finset.tendsto_Icc_neg (R := ℤ)).eventually (eventually_ge_atTop s)
  filter_upwards [hsub] with N hsN
  refine family_bound_finite D hD Q s q hQ hq hs hq0 hq1 N hsN m (fun i => trunc N (R (u i))) ?_ ?_
  · intro i n hn
    rw [trunc_apply, ite_eq_right hn]
  · intro c
    rw [trunc_sum]
    refine (trunc_norm_le N _).trans ?_
    have h1 : ∑ i, c i • R (u i) = R (∑ i, c i • u i) := by simp only [map_sum, map_smul]
    rw [h1, coord_norm hu c]
    exact pow_le_pow_left₀ (norm_nonneg _) (hR _) 2

end HubbardDoping.Trace
