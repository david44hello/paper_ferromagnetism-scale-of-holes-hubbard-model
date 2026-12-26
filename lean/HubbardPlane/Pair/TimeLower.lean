-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Pair.TimeKernel

/-! # The pair inequality with time reversal (Section 5) -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open MeasureTheory
open HubbardTexture (PairData pairX pairYsq pairZsq)
open scoped ENNReal Matrix ComplexConjugate

variable {M : Type*} [AddCommGroup M] [MeasurableSpace M] [MeasurableAdd₂ M] [MeasurableNeg M] {ν : Measure M} [SigmaFinite ν]
  [ν.IsAddLeftInvariant] [ν.IsNegInvariant] {n : ℕ} {W w : M → ℝ} {Ph Ph' : M → Matrix (Fin 2) (Fin 2) ℂ}
  {ψ : Fin n → M → Fin 2 → ℂ} {V : ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]

/-- The function `u` has at most linear growth in `W`. -/
private def Gr {M : Type*} (W u : M → ℝ) : Prop := ∃ C, ∀ p, |u p| ≤ C * (1 + W p)

/-- The function `h` of two momenta is bounded by the product of the two weights. -/
private def Gr2 {M : Type*} (W : M → ℝ) (h : M × M → ℝ) : Prop := ∃ C, ∀ z : M × M, |h z| ≤ C * ((1 + W z.1) * (1 + W z.2))

/-- `f` is integrable with integral `c`. -/
private def HI {α : Type*} [MeasurableSpace α] (ρ : Measure α) (f : α → ℝ) (c : ℝ) : Prop :=
  Integrable f ρ ∧ ∫ a, f a ∂ρ = c

private lemma HI.add {α : Type*} [MeasurableSpace α] {ρ : Measure α} {f g : α → ℝ} {c c' : ℝ} (hf : HI ρ f c) (hg : HI ρ g c') :
    HI ρ (fun a => f a + g a) (c + c') :=
  ⟨Integrable.add hf.1 hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private lemma HI.sub {α : Type*} [MeasurableSpace α] {ρ : Measure α} {f g : α → ℝ} {c c' : ℝ} (hf : HI ρ f c) (hg : HI ρ g c') :
    HI ρ (fun a => f a - g a) (c - c') :=
  ⟨Integrable.sub hf.1 hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

private lemma HI.cmul {α : Type*} [MeasurableSpace α] {ρ : Measure α} {f : α → ℝ} {c : ℝ} (r : ℝ) (hf : HI ρ f c) :
    HI ρ (fun a => r * f a) (r * c) :=
  ⟨Integrable.const_mul hf.1 r, by rw [integral_const_mul, hf.2]⟩

private lemma HI.congr {α : Type*} [MeasurableSpace α] {ρ : Measure α} {f g : α → ℝ} {c c' : ℝ} (hf : HI ρ f c)
    (h : ∀ a, f a = g a) (hc : c = c') : HI ρ g c' := by
  have e : f = g := funext h
  rw [← e, ← hc]
  exact hf

private lemma gr_const {M : Type*} {W : M → ℝ} (hW0 : ∀ p, 0 ≤ W p) (c : ℝ) : Gr W fun _ => c :=
  ⟨|c|, fun p => by nlinarith [abs_nonneg c, hW0 p, mul_nonneg (abs_nonneg c) (hW0 p)]⟩

private lemma gr_congr {M : Type*} {W u v : M → ℝ} (hu : Gr W u) (h : ∀ p, u p = v p) : Gr W v := by
  have e : u = v := funext h
  rw [← e]
  exact hu

private lemma gr_add {M : Type*} {W u v : M → ℝ} (hu : Gr W u) (hv : Gr W v) : Gr W fun p => u p + v p := by
  obtain ⟨C, hC⟩ := hu
  obtain ⟨C', hC'⟩ := hv
  refine ⟨C + C', fun p => ?_⟩
  have h := abs_add_le (u p) (v p)
  have h1 := hC p
  have h2 := hC' p
  linarith [add_mul C C' (1 + W p)]

private lemma gr_cmul {M : Type*} {W u : M → ℝ} (r : ℝ) (hu : Gr W u) : Gr W fun p => r * u p := by
  obtain ⟨C, hC⟩ := hu
  refine ⟨|r| * C, fun p => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC p) (abs_nonneg r)

private lemma gr_abs {M : Type*} {W u : M → ℝ} (hu : Gr W u) : Gr W fun p => |u p| := by
  obtain ⟨C, hC⟩ := hu
  refine ⟨C, fun p => ?_⟩
  rw [abs_abs]
  exact hC p

private lemma gr_nonneg {M : Type*} {W u : M → ℝ} (hu0 : ∀ p, 0 ≤ u p) (hu : ∃ C, ∀ p, u p ≤ C * (1 + W p)) : Gr W u := by
  obtain ⟨C, hC⟩ := hu
  refine ⟨C, fun p => ?_⟩
  rw [abs_of_nonneg (hu0 p)]
  exact hC p

private lemma wt_aux {A a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : |A| ≤ c * a) : |A| ≤ |c| * (a * b) := by
  have h1 : c * a ≤ |c| * a := mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
  have h2 : a ≤ a * b := le_mul_of_one_le_right (by linarith) hb
  have h3 : |c| * a ≤ |c| * (a * b) := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  linarith

private lemma gr_fst {M : Type*} {W u : M → ℝ} (hW0 : ∀ p, 0 ≤ W p) (hu : Gr W u) : Gr2 W fun z => u z.1 := by
  obtain ⟨C, hC⟩ := hu
  exact ⟨|C|, fun z => wt_aux (by linarith [hW0 z.1]) (by linarith [hW0 z.2]) (hC z.1)⟩

private lemma gr_snd {M : Type*} {W u : M → ℝ} (hW0 : ∀ p, 0 ≤ W p) (hu : Gr W u) : Gr2 W fun z => u z.2 := by
  obtain ⟨C, hC⟩ := hu
  refine ⟨|C|, fun z => ?_⟩
  rw [mul_comm (1 + W z.1)]
  exact wt_aux (by linarith [hW0 z.2]) (by linarith [hW0 z.1]) (hC z.2)

private lemma gr2_add {M : Type*} {W : M → ℝ} {u v : M × M → ℝ} (hu : Gr2 W u) (hv : Gr2 W v) : Gr2 W fun z => u z + v z := by
  obtain ⟨C, hC⟩ := hu
  obtain ⟨C', hC'⟩ := hv
  refine ⟨C + C', fun z => ?_⟩
  have h := abs_add_le (u z) (v z)
  have h1 := hC z
  have h2 := hC' z
  linarith [add_mul C C' ((1 + W z.1) * (1 + W z.2))]

private lemma gr2_mono {M : Type*} {W : M → ℝ} {u v : M × M → ℝ} (hu : Gr2 W u) (h : ∀ z, |v z| ≤ u z) : Gr2 W v := by
  obtain ⟨C, hC⟩ := hu
  exact ⟨C, fun z => (h z).trans ((le_abs_self _).trans (hC z))⟩

/-! ### The Hilbert space valued map -/

private lemma free_bd (a b x s : ℝ) :
    ‖a * b * (x - s) + 1 / 2 * (a ^ 2 + b ^ 2) * s‖ ≤ (a ^ 2 + b ^ 2) * (|x| + |s|) := by
  rw [Real.norm_eq_abs]
  have hq : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have h1 : |a * b| ≤ 1 / 2 * (a ^ 2 + b ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  have h2 : |x - s| ≤ |x| + |s| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le x, le_abs_self x, neg_abs_le s, le_abs_self s]
  have h3 : |a * b * (x - s)| ≤ 1 / 2 * (a ^ 2 + b ^ 2) * (|x| + |s|) := by
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
  have h4 : |1 / 2 * (a ^ 2 + b ^ 2) * s| = 1 / 2 * (a ^ 2 + b ^ 2) * |s| := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 / 2 * (a ^ 2 + b ^ 2))]
  have h5 := abs_add_le (a * b * (x - s)) (1 / 2 * (a ^ 2 + b ^ 2) * s)
  have h6 : 0 ≤ (a ^ 2 + b ^ 2) * |x| := mul_nonneg hq (abs_nonneg x)
  nlinarith

private lemma basis_countable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [SecondCountableTopology F] {ι : Type*} {b : ι → F} (hb : Orthonormal ℝ b) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1 / 2)) ?_
    (fun i => Metric.isOpen_ball) (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  show Disjoint (Metric.ball (b i) (1 / 2)) (Metric.ball (b j) (1 / 2))
  refine Metric.ball_disjoint_ball ?_
  have h0 : (inner ℝ (b i) (b j) : ℝ) = 0 := hb.2 hij
  have h1 := norm_sub_sq_real (b i) (b j)
  rw [h0, hb.1 i, hb.1 j] at h1
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (b i - b j)]

/-- The sum over an orthonormal basis: positivity for every coordinate gives positivity for the map. -/
private lemma basis_sum {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    (A B : α → F) (hA : Measurable A) (hB : Measurable B) (x s : α → ℝ) (hx : AEStronglyMeasurable x ρ)
    (hs : AEStronglyMeasurable s ρ) (hI : Integrable (fun z => (‖A z‖ ^ 2 + ‖B z‖ ^ 2) * (|x z| + |s z|)) ρ)
    (hpos : ∀ e : F, ‖e‖ = 1 → 0 ≤ ∫ z, ((inner ℝ e (A z) : ℝ) * (inner ℝ e (B z) : ℝ) * (x z - s z) +
      1 / 2 * ((inner ℝ e (A z) : ℝ) ^ 2 + (inner ℝ e (B z) : ℝ) ^ 2) * s z) ∂ρ) :
    0 ≤ ∫ z, ((inner ℝ (A z) (B z) : ℝ) * (x z - s z) + 1 / 2 * (‖A z‖ ^ 2 + ‖B z‖ ^ 2) * s z) ∂ρ := by
  obtain ⟨S, b, -⟩ := exists_hilbertBasis ℝ F
  have : Countable S := basis_countable b.orthonormal
  have hAm : ∀ i, Measurable fun z => (inner ℝ (b i) (A z) : ℝ) := fun i => Measurable.inner measurable_const hA
  have hBm : ∀ i, Measurable fun z => (inner ℝ (b i) (B z) : ℝ) := fun i => Measurable.inner measurable_const hB
  have hin2 : ∀ u v : F, HasSum (fun i => (inner ℝ (b i) u : ℝ) * (inner ℝ (b i) v : ℝ)) (inner ℝ u v : ℝ) := by
    intro u v
    have h := b.hasSum_inner_mul_inner u v
    have e : (fun i => (inner ℝ u (b i) : ℝ) * (inner ℝ (b i) v : ℝ)) =
        fun i => (inner ℝ (b i) u : ℝ) * (inner ℝ (b i) v : ℝ) :=
      funext fun i => by rw [real_inner_comm]
    rw [e] at h
    exact h
  have hsq : ∀ u : F, HasSum (fun i => (inner ℝ (b i) u : ℝ) ^ 2) (‖u‖ ^ 2) := by
    intro u
    have h := hin2 u u
    simp only [← pow_two] at h
    rw [real_inner_self_eq_norm_sq] at h
    exact h
  have hbs : ∀ z, HasSum (fun i => ((inner ℝ (b i) (A z) : ℝ) ^ 2 + (inner ℝ (b i) (B z) : ℝ) ^ 2) * (|x z| + |s z|))
      ((‖A z‖ ^ 2 + ‖B z‖ ^ 2) * (|x z| + |s z|)) := fun z => ((hsq (A z)).add (hsq (B z))).mul_right _
  have key := hasSum_integral_of_dominated_convergence (μ := ρ)
    (F := fun (i : S) (z : α) => (inner ℝ (b i) (A z) : ℝ) * (inner ℝ (b i) (B z) : ℝ) * (x z - s z) +
      1 / 2 * ((inner ℝ (b i) (A z) : ℝ) ^ 2 + (inner ℝ (b i) (B z) : ℝ) ^ 2) * s z)
    (f := fun z => (inner ℝ (A z) (B z) : ℝ) * (x z - s z) + 1 / 2 * (‖A z‖ ^ 2 + ‖B z‖ ^ 2) * s z)
    (fun i z => ((inner ℝ (b i) (A z) : ℝ) ^ 2 + (inner ℝ (b i) (B z) : ℝ) ^ 2) * (|x z| + |s z|))
    (fun i => (((hAm i).mul (hBm i)).aestronglyMeasurable.mul (hx.sub hs)).add
      (((((hAm i).pow_const (2 : ℕ)).add ((hBm i).pow_const (2 : ℕ))).const_mul (1 / 2)).aestronglyMeasurable.mul hs))
    (fun i => ae_of_all _ fun z => free_bd _ _ _ _)
    (ae_of_all _ fun z => (hbs z).summable)
    (by
      have e : (fun z => ∑' i : S, ((inner ℝ (b i) (A z) : ℝ) ^ 2 + (inner ℝ (b i) (B z) : ℝ) ^ 2) * (|x z| + |s z|)) =
          fun z => (‖A z‖ ^ 2 + ‖B z‖ ^ 2) * (|x z| + |s z|) := funext fun z => (hbs z).tsum_eq
      rw [e]
      exact hI)
    (ae_of_all _ fun z => ((hin2 (A z) (B z)).mul_right (x z - s z)).add
      ((((hsq (A z)).add (hsq (B z))).mul_left (1 / 2)).mul_right (s z)))
  exact key.nonneg fun i => hpos (b i) (b.orthonormal.1 i)

/-- **Lemma 5.2** for a map `Φ` to a separable real Hilbert space. -/
theorem time_free_map (hW : Measurable W) (hW0 : ∀ p, 0 ≤ W p) (T : TimeData ν W Ph Ph' ψ V) (Φ : M → F) (hΦ : Measurable Φ)
    (hΦ1 : ∃ C, ∀ p, ‖Φ p‖ ^ 2 ≤ C * (1 + W p)) :
    0 ≤ ∫ z : M × M, (inner ℝ (Φ z.1) (Φ z.2) * (pairSN (fun k => Ph k - Ph' k) ψ z.1 z.2 - pairSS ψ z.1 z.2) +
      1 / 2 * (‖Φ z.1‖ ^ 2 + ‖Φ z.2‖ ^ 2) * pairSS ψ z.1 z.2) ∂ν.prod ν := by
  have hPm : Measurable fun p => ‖Φ p‖ ^ 2 := hΦ.norm.pow_const (2 : ℕ)
  have hPg : Gr W fun p => ‖Φ p‖ ^ 2 := gr_nonneg (fun p => sq_nonneg _) hΦ1
  have h1 := time_integrable hW hW0 T (fun _ => 1) measurable_const (gr_fst hW0 (gr_const hW0 1))
  have h2 := time_integrable hW hW0 T (fun z => ‖Φ z.1‖ ^ 2 + ‖Φ z.2‖ ^ 2)
    ((hPm.comp measurable_fst).add (hPm.comp measurable_snd)) (gr2_add (gr_fst hW0 hPg) (gr_snd hW0 hPg))
  simp only [one_mul] at h1
  refine basis_sum (ρ := ν.prod ν) (fun z : M × M => Φ z.1) (fun z : M × M => Φ z.2) (hΦ.comp measurable_fst)
    (hΦ.comp measurable_snd) (fun z : M × M => pairSN (fun k => Ph k - Ph' k) ψ z.1 z.2)
    (fun z : M × M => pairSS ψ z.1 z.2) h1.2.1 h1.1.1 ?_ ?_
  · refine (h2.2.norm.add h2.1.norm).congr (ae_of_all _ fun z => ?_)
    have hq : 0 ≤ ‖Φ z.1‖ ^ 2 + ‖Φ z.2‖ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq]
    ring
  · intro e he
    refine time_free hW hW0 T (fun p => (inner ℝ e (Φ p) : ℝ)) (Measurable.inner measurable_const hΦ) ?_
    obtain ⟨C, hC⟩ := hΦ1
    refine ⟨C, fun p => le_trans ?_ (hC p)⟩
    have h := abs_real_inner_le_norm e (Φ p)
    rw [he, one_mul] at h
    show (inner ℝ e (Φ p) : ℝ) ^ 2 ≤ ‖Φ p‖ ^ 2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-! ### The integrals of one momentum -/

/-- Fubini and translation invariance. -/
private lemma shift_fst {e Z : M → ℝ} (he : Integrable e ν) (hZ : Integrable Z ν) :
    HI (ν.prod ν) (fun z : M × M => e z.1 * Z (z.2 - z.1)) ((∫ p, e p ∂ν) * ∫ k, Z k ∂ν) := by
  have hm := measurePreserving_prod_neg_add ν ν
  have hp : Integrable (fun z : M × M => e z.1 * Z z.2) (ν.prod ν) := he.mul_prod hZ
  have hE : ∀ z : M × M, ((fun z : M × M => e z.1 * Z z.2) ∘ fun z : M × M => (z.1, -z.1 + z.2)) z =
      e z.1 * Z (z.2 - z.1) := fun z => by
    simp only [Function.comp_apply, neg_add_eq_sub]
  have hc := hm.integrable_comp_of_integrable hp
  have hi : ∫ z : M × M, ((fun z : M × M => e z.1 * Z z.2) ∘ fun z : M × M => (z.1, -z.1 + z.2)) z ∂ν.prod ν =
      (∫ p, e p ∂ν) * ∫ k, Z k ∂ν := by
    have hg : AEStronglyMeasurable (fun z : M × M => e z.1 * Z z.2)
        (Measure.map (fun z : M × M => (z.1, -z.1 + z.2)) (ν.prod ν)) := by
      rw [hm.map_eq]
      exact hp.1
    have h := integral_map hm.measurable.aemeasurable hg
    rw [hm.map_eq] at h
    exact h.symm.trans (integral_prod_mul e Z)
  exact HI.congr ⟨hc, hi⟩ hE rfl

private lemma shift_snd {e Z : M → ℝ} (he : Integrable e ν) (hZ : Integrable Z ν) :
    HI (ν.prod ν) (fun z : M × M => e z.2 * Z (z.2 - z.1)) ((∫ p, e p ∂ν) * ∫ k, Z k ∂ν) := by
  have hZ' : Integrable (fun k => Z (-k)) ν := hZ.comp_neg
  obtain ⟨h1, h2⟩ := shift_fst he hZ'
  rw [integral_neg_eq_self Z ν] at h2
  have h3 : HI (ν.prod ν) (fun z : M × M => (fun z : M × M => e z.1 * Z (-(z.2 - z.1))) z.swap)
      ((∫ p, e p ∂ν) * ∫ k, Z k ∂ν) :=
    ⟨h1.swap, (integral_prod_swap (μ := ν) (ν := ν) fun z : M × M => e z.1 * Z (-(z.2 - z.1))).trans h2⟩
  refine h3.congr (fun z => ?_) rfl
  show e z.2 * Z (-(z.1 - z.2)) = e z.2 * Z (z.2 - z.1)
  rw [neg_sub]

private lemma swap_HI {g f : M × M → ℝ} {c : ℝ} (h : HI (ν.prod ν) f c) (e : ∀ z : M × M, f z.swap = g z) :
    HI (ν.prod ν) g c := by
  have h3 : HI (ν.prod ν) (fun z : M × M => f z.swap) c :=
    ⟨h.1.swap, (integral_prod_swap (μ := ν) (ν := ν) f).trans h.2⟩
  exact h3.congr e rfl

private lemma trev_sq (v : Fin 2 → ℂ) : ∑ a, ‖trev v a‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  have h0 : trev v 0 = conj (v 1) := rfl
  have h1 : trev v 1 = -conj (v 0) := rfl
  rw [Fin.sum_univ_two, Fin.sum_univ_two, h0, h1, norm_neg, Complex.norm_conj, Complex.norm_conj, add_comm]

private lemma psi_meas (D : PairData ν W Ph ψ V) (j : Fin n) : Measurable fun p => ∑ a, ‖ψ j p a‖ ^ 2 :=
  Finset.measurable_fun_sum _ fun a _ => ((measurable_pi_iff.1 (D.meas_ψ j) a).norm).pow_const (2 : ℕ)

private lemma psi_int (hW0 : ∀ p, 0 ≤ W p) (D : PairData ν W Ph ψ V) {u : M → ℝ} (hu : Measurable u) (hu1 : Gr W u)
    (j : Fin n) : Integrable (fun p => u p * ∑ a, ‖ψ j p a‖ ^ 2) ν := by
  obtain ⟨C, hC⟩ := hu1
  refine ((D.decay j).2.const_mul |C|).mono' (hu.mul (psi_meas D j)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  have hS : 0 ≤ ∑ a, ‖ψ j p a‖ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h1 : 1 ≤ 1 + W p := by linarith [hW0 p]
  have h2 := wt_aux h1 h1 (hC p)
  rw [← pow_two] at h2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hS, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 hS

private lemma dens_int (hW0 : ∀ p, 0 ≤ W p) (D : PairData ν W Ph ψ V) {u : M → ℝ} (hu : Measurable u) (hu1 : Gr W u) :
    Integrable (fun p => u p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2) ν := by
  simp only [Finset.mul_sum (s := (Finset.univ : Finset (Fin n)))]
  exact integrable_finsetSum _ fun j _ => psi_int hW0 D hu hu1 j

private lemma dot_self {k : ℕ} (v : Fin k → ℂ) : star v ⬝ᵥ v = ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun a _ => Complex.conj_mul' (v a)

private lemma psi_one (D : PairData ν W Ph ψ V) (j : Fin n) : ∫ p, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν = 1 := by
  have h := (D.orthonormal j j).trans (if_pos rfl)
  simp only [dot_self] at h
  have h2 : ((∫ p, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one]
    exact (integral_complex_ofReal (μ := ν) (f := fun p => ∑ a, ‖ψ j p a‖ ^ 2)).symm.trans h
  exact Complex.ofReal_injective h2

private lemma dens_total (hW0 : ∀ p, 0 ≤ W p) (D : PairData ν W Ph ψ V) : ∫ p, ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν = n := by
  have hi : ∀ j, Integrable (fun p => ∑ a, ‖ψ j p a‖ ^ 2) ν := fun j => by
    have h := psi_int hW0 D (u := fun _ => 1) measurable_const (gr_const hW0 1) j
    simp only [one_mul] at h
    exact h
  rw [integral_finsetSum _ fun j _ => hi j]
  simp only [psi_one D, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- For an even function `u` the reversed functions give the same integral. -/
private lemma dens_even (hW0 : ∀ p, 0 ≤ W p) (D : PairData ν W Ph ψ V) {u : M → ℝ} (hu : Measurable u) (hu1 : Gr W u)
    (hu2 : ∀ p, u (-p) = u p) :
    HI ν (fun p => u p * ∑ j, ∑ a, (‖ψ j p a‖ ^ 2 + ‖trevHat (ψ j) p a‖ ^ 2))
      (2 * ∫ p, u p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν) := by
  have h1 := dens_int hW0 D hu hu1
  have h2 : HI ν (fun p => (fun p => u p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2) (-p)) (∫ p, u p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν) :=
    ⟨h1.comp_neg, integral_neg_eq_self (fun p => u p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2) ν⟩
  have h3 : HI ν (fun p => u p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2) (∫ p, u p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν) := ⟨h1, rfl⟩
  refine (h3.add h2).congr (fun p => ?_) (two_mul _).symm
  have e : ∑ j, ∑ a, ‖trevHat (ψ j) p a‖ ^ 2 = ∑ j, ∑ a, ‖ψ j (-p) a‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => trev_sq (ψ j (-p))
  simp only [Finset.sum_add_distrib, e, hu2]
  ring

/-! ### The algebra of the coefficients -/

private lemma negE_abs (w : M → ℝ) (μ : ℝ) (p : M) : |w p - μ| = (w p - μ) + 2 * negE w μ p := by
  unfold negE
  rcases le_total (w p) μ with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
    ring

/-- The integrand of `time_lower`, written with one half of the integrand of `time_free_map` taken off. -/
private lemma coeff_id {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (w d : M → ℝ) (μ θ : ℝ) (Φ : M → F)
    (p p' : M) (s x y : ℝ) :
    (1 / 4 * |w p - μ| + (1 / 2 * d p + -(1 / 4) * ‖Φ p‖ ^ 2)) * s +
          (1 / 4 * |w p' - μ| + (1 / 2 * d p' + -(1 / 4) * ‖Φ p'‖ ^ 2)) * s -
          ((1 / 2 * negE w μ p + (1 / 2 * d p + -(1 / 4) * ‖Φ p‖ ^ 2)) * x +
            (1 / 2 * negE w μ p' + (1 / 2 * d p' + -(1 / 4) * ‖Φ p'‖ ^ 2)) * x) -
          θ / 8 * (w (p - p') * x) + 1 / 4 * (negE w μ p * y + negE w μ p' * y) -
        1 / 2 * (inner ℝ (Φ p) (Φ p') * (x - s) + 1 / 2 * (‖Φ p‖ ^ 2 + ‖Φ p'‖ ^ 2) * s) =
      1 / 2 * (pairD w μ Φ p p' + (d p + d p')) * s -
        1 / 2 * (2 * pairF w μ p p' + 2 * pairB θ w p p' - pairG Φ p p' + (d p + d p')) * x +
        1 / 2 * pairF w μ p p' * y := by
  unfold pairD pairF pairB pairG
  rw [norm_sub_sq_real]
  ring

private lemma inner_bd {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (a b : F) :
    |(inner ℝ a b : ℝ)| ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h := abs_real_inner_le_norm a b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg ‖a‖, sq_nonneg ‖b‖]

/-- The integrand of `time_free_map` is integrable. -/
private lemma free_int (hW : Measurable W) (hW0 : ∀ p, 0 ≤ W p) (T : TimeData ν W Ph Ph' ψ V) (Φ : M → F) (hΦ : Measurable Φ)
    (hΦ1 : ∃ C, ∀ p, ‖Φ p‖ ^ 2 ≤ C * (1 + W p)) :
    Integrable (fun z : M × M => inner ℝ (Φ z.1) (Φ z.2) * (pairSN (fun k => Ph k - Ph' k) ψ z.1 z.2 - pairSS ψ z.1 z.2) +
      1 / 2 * (‖Φ z.1‖ ^ 2 + ‖Φ z.2‖ ^ 2) * pairSS ψ z.1 z.2) (ν.prod ν) := by
  have hPm : Measurable fun p => ‖Φ p‖ ^ 2 := hΦ.norm.pow_const (2 : ℕ)
  have hPg : Gr W fun p => ‖Φ p‖ ^ 2 := gr_nonneg (fun p => sq_nonneg _) hΦ1
  have hg : Gr2 W fun z : M × M => ‖Φ z.1‖ ^ 2 + ‖Φ z.2‖ ^ 2 := gr2_add (gr_fst hW0 hPg) (gr_snd hW0 hPg)
  have h1 := time_integrable hW hW0 T (fun z => ‖Φ z.1‖ ^ 2 + ‖Φ z.2‖ ^ 2)
    ((hPm.comp measurable_fst).add (hPm.comp measurable_snd)) hg
  have h2 := time_integrable hW hW0 T (fun z => (inner ℝ (Φ z.1) (Φ z.2) : ℝ))
    (Measurable.inner (hΦ.comp measurable_fst) (hΦ.comp measurable_snd)) (gr2_mono hg fun z => inner_bd _ _)
  have hx : HI (ν.prod ν) _ _ := ⟨h2.2, rfl⟩
  have hs : HI (ν.prod ν) _ _ := ⟨h2.1, rfl⟩
  have hq : HI (ν.prod ν) _ _ := ⟨h1.1, rfl⟩
  exact (((hx.sub hs).add (hq.cmul (1 / 2))).congr (fun z => by beta_reduce; ring) rfl).1

/-- The integrals against a function of one momentum, on either side. -/
private lemma one_mom (hW : Measurable W) (hW0 : ∀ p, 0 ≤ W p) (T : TimeData ν W Ph Ph' ψ V) (u : M → ℝ) (hu : Measurable u)
    (hu1 : Gr W u) :
    HI (ν.prod ν) (fun z : M × M => u z.1 * pairSS ψ z.1 z.2 + u z.2 * pairSS ψ z.1 z.2)
        (2 * ∫ p, u p * ∑ j, ∑ a, (‖ψ j p a‖ ^ 2 + ‖trevHat (ψ j) p a‖ ^ 2) ∂ν) ∧
      HI (ν.prod ν) (fun z : M × M => u z.1 * pairSN (fun k => Ph k - Ph' k) ψ z.1 z.2 +
        u z.2 * pairSN (fun k => Ph k - Ph' k) ψ z.1 z.2)
        (2 * ∫ p, u p * ∑ j, ∑ a, (‖ψ j p a‖ ^ 2 + ‖trevHat (ψ j) p a‖ ^ 2) ∂ν) := by
  have hi := time_integrable hW hW0 T (fun z => u z.1) (hu.comp measurable_fst) (gr_fst hW0 hu1)
  have hd := time_diagonal hW hW0 T u hu hu1
  have hs : HI (ν.prod ν) (fun z : M × M => u z.1 * pairSS ψ z.1 z.2) _ := ⟨hi.1, hd.1⟩
  have hx : HI (ν.prod ν) (fun z : M × M => u z.1 * pairSN (fun k => Ph k - Ph' k) ψ z.1 z.2) _ := ⟨hi.2, hd.2⟩
  have hs' : HI (ν.prod ν) (fun z : M × M => u z.2 * pairSS ψ z.1 z.2) _ :=
    swap_HI hs fun z => by
      show u z.2 * pairSS ψ z.2 z.1 = _
      rw [(time_symm T z.2 z.1).1]
  have hx' : HI (ν.prod ν) (fun z : M × M => u z.2 * pairSN (fun k => Ph k - Ph' k) ψ z.1 z.2) _ :=
    swap_HI hx fun z => by
      show u z.2 * pairSN (fun k => Ph k - Ph' k) ψ z.2 z.1 = _
      rw [(time_symm T z.2 z.1).2]
  exact ⟨(hs.add hs').congr (fun _ => rfl) (two_mul _).symm, (hx.add hx').congr (fun _ => rfl) (two_mul _).symm⟩

/-- The left side of Theorem 5.3 is at least the integral of `½ (D + d + d') |S|² - ½ (2 F + 2 b - G + d + d') S · N + ½ F |N|²`, for every
function `d` of one momentum. -/
theorem time_lower (hW : Measurable W) (hW0 : ∀ p, 0 ≤ W p) (hw : Measurable w) (hw0 : ∀ p, 0 ≤ w p) (hws : ∀ p, w (-p) = w p)
    (hw1 : ∃ C, ∀ p, w p ≤ C * (1 + W p)) (hwd : ∃ C, ∀ p p', w (p - p') ≤ C * ((1 + W p) * (1 + W p')))
    (T : TimeData ν W Ph Ph' ψ V) (Φ : M → F) (hΦ : Measurable Φ) (hΦ1 : ∃ C, ∀ p, ‖Φ p‖ ^ 2 ≤ C * (1 + W p)) (d : M → ℝ)
    (hd : Measurable d) (hd1 : ∃ C, ∀ p, |d p| ≤ C * (1 + W p)) (θ μ : ℝ) (hμ : 0 < μ) (hint : Integrable (negE w μ) ν) :
    Integrable (fun z : M × M => 1 / 2 * (pairD w μ Φ z.1 z.2 + (d z.1 + d z.2)) * pairSS ψ z.1 z.2 -
        1 / 2 * (2 * pairF w μ z.1 z.2 + 2 * pairB θ w z.1 z.2 - pairG Φ z.1 z.2 + (d z.1 + d z.2)) *
          pairSN (fun k => Ph k - Ph' k) ψ z.1 z.2 +
        1 / 2 * pairF w μ z.1 z.2 * pairZsq (fun k => Ph k - Ph' k) (z.2 - z.1)) (ν.prod ν) ∧
      ∫ z : M × M, (1 / 2 * (pairD w μ Φ z.1 z.2 + (d z.1 + d z.2)) * pairSS ψ z.1 z.2 -
        1 / 2 * (2 * pairF w μ z.1 z.2 + 2 * pairB θ w z.1 z.2 - pairG Φ z.1 z.2 + (d z.1 + d z.2)) *
          pairSN (fun k => Ph k - Ph' k) ψ z.1 z.2 +
        1 / 2 * pairF w μ z.1 z.2 * pairZsq (fun k => Ph k - Ph' k) (z.2 - z.1)) ∂ν.prod ν ≤
      timeQ ν θ w (fun k => Ph k - Ph' k) ψ - μ * n + V * ∫ p, negE w μ p ∂ν := by
  have hPm : Measurable fun p => ‖Φ p‖ ^ 2 := hΦ.norm.pow_const (2 : ℕ)
  have hPg : Gr W fun p => ‖Φ p‖ ^ 2 := gr_nonneg (fun p => sq_nonneg _) hΦ1
  have hwg : Gr W w := gr_nonneg hw0 hw1
  have hem : Measurable fun p => w p - μ := hw.sub measurable_const
  have heg : Gr W fun p => w p - μ := by
    exact gr_congr (gr_add hwg (gr_const hW0 (-μ))) fun p => (sub_eq_add_neg _ _).symm
  have ham : Measurable fun p => |w p - μ| := hem.norm
  have hag : Gr W fun p => |w p - μ| := gr_abs heg
  have hnE : ∀ p, 1 / 2 * |w p - μ| + -(1 / 2) * (w p - μ) = negE w μ p := fun p => by
    rw [negE_abs]
    ring
  have hnm : Measurable fun p => negE w μ p := by
    have h := (ham.const_mul (1 / 2)).add (hem.const_mul (-(1 / 2)))
    have e : (fun p => 1 / 2 * |w p - μ| + -(1 / 2) * (w p - μ)) = fun p => negE w μ p := funext hnE
    rw [← e]
    exact h
  have hng : Gr W fun p => negE w μ p := by
    exact gr_congr (gr_add (gr_cmul (1 / 2) hag) (gr_cmul (-(1 / 2)) heg)) hnE
  -- the function `u = d / 2 - ‖Φ‖² / 4`, and the two coefficients
  have hum : Measurable fun p => 1 / 2 * d p + -(1 / 4) * ‖Φ p‖ ^ 2 := (hd.const_mul (1 / 2)).add (hPm.const_mul (-(1 / 4)))
  have hug : Gr W fun p => 1 / 2 * d p + -(1 / 4) * ‖Φ p‖ ^ 2 := gr_add (gr_cmul (1 / 2) hd1) (gr_cmul (-(1 / 4)) hPg)
  have hsm : Measurable fun p => 1 / 4 * |w p - μ| + (1 / 2 * d p + -(1 / 4) * ‖Φ p‖ ^ 2) := (ham.const_mul (1 / 4)).add hum
  have hsg : Gr W fun p => 1 / 4 * |w p - μ| + (1 / 2 * d p + -(1 / 4) * ‖Φ p‖ ^ 2) := gr_add (gr_cmul (1 / 4) hag) hug
  have hxm : Measurable fun p => 1 / 2 * negE w μ p + (1 / 2 * d p + -(1 / 4) * ‖Φ p‖ ^ 2) := (hnm.const_mul (1 / 2)).add hum
  have hxg : Gr W fun p => 1 / 2 * negE w μ p + (1 / 2 * d p + -(1 / 4) * ‖Φ p‖ ^ 2) := gr_add (gr_cmul (1 / 2) hng) hug
  have A1 := (one_mom hW hW0 T _ hsm hsg).1
  have A2 := (one_mom hW hW0 T _ hxm hxg).2
  have hwx : HI (ν.prod ν) (fun z : M × M => w (z.1 - z.2) * pairSN (fun k => Ph k - Ph' k) ψ z.1 z.2) _ :=
    ⟨(time_integrable hW hW0 T (fun z => w (z.1 - z.2)) (hw.comp (measurable_fst.sub measurable_snd)) (by
      obtain ⟨C, hC⟩ := hwd
      exact ⟨C, fun z => by rw [abs_of_nonneg (hw0 _)]; exact hC z.1 z.2⟩)).2, rfl⟩
  have hz1 := shift_fst hint T.plancherel.1
  have hz2 := shift_snd hint T.plancherel.1
  rw [T.plancherel.2] at hz1 hz2
  have hfr : HI (ν.prod ν) _ _ := ⟨free_int hW hW0 T Φ hΦ hΦ1, rfl⟩
  have hfr0 := time_free_map hW hW0 T Φ hΦ hΦ1
  have tot := (((A1.sub A2).sub (hwx.cmul (θ / 8))).add ((hz1.add hz2).cmul (1 / 4))).sub (hfr.cmul (1 / 2))
  have tot2 := tot.congr (fun z => coeff_id w d μ θ Φ z.1 z.2 (pairSS ψ z.1 z.2) (pairSN (fun k => Ph k - Ph' k) ψ z.1 z.2)
    (pairZsq (fun k => Ph k - Ph' k) (z.2 - z.1))) rfl
  refine ⟨tot2.1, tot2.2.le.trans ?_⟩
  -- the difference of the two diagonal integrals
  have J := dens_even hW0 T.data hem heg fun p => by simp only [hws]
  have K1 : ∀ {u : M → ℝ}, Measurable u → Gr W u →
      Integrable (fun p => u p * ∑ j, ∑ a, (‖ψ j p a‖ ^ 2 + ‖trevHat (ψ j) p a‖ ^ 2)) ν := by
    intro u hu hu1
    have h1 := (dens_int hW0 T.data hu hu1).add (dens_int hW0 T.data' hu hu1)
    refine h1.congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  have hsI : HI ν _ _ := ⟨K1 hsm hsg, rfl⟩
  have hxI : HI ν _ _ := ⟨K1 hxm hxg, rfl⟩
  have E1 := (hsI.sub hxI).congr (g := fun p => 1 / 4 * ((w p - μ) * ∑ j, ∑ a, (‖ψ j p a‖ ^ 2 + ‖trevHat (ψ j) p a‖ ^ 2)))
    (fun p => by simp only [negE_abs]; ring) rfl
  have E2 := E1.2.symm.trans (J.cmul (1 / 4)).2
  have L1 := dens_int hW0 T.data hw hwg
  have L2 := dens_int hW0 T.data (u := fun _ => μ) measurable_const (gr_const hW0 μ)
  have E3 : ∫ p, (w p - μ) * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν = ∫ p, w p * ∑ j, ∑ a, ‖ψ j p a‖ ^ 2 ∂ν - μ * n := by
    simp only [sub_mul]
    rw [integral_sub L1 L2, integral_const_mul, dens_total hW0 T.data]
  rw [E3] at E2
  unfold timeQ
  linarith

end HubbardPlane
