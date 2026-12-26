-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardDoping.Spin.Algebra

/-! # Highest weight projections -/

@[expose] public section

noncomputable section

namespace HubbardDoping.Spin

open scoped BigOperators ComplexConjugate Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The projection onto the span of the product vectors `χ_B`, `|B| = ν`, on the sites `A`. -/
def weightProj (A : Finset V) (χ : Fin 2 → ℂ) (ν : ℕ) : Op V :=
  Matrix.of fun σ τ => if ∀ y, y ∉ A → σ y = τ y then
    ∑ B ∈ A.powersetCard ν, prodVec A χ B σ * conj (prodVec A χ B τ) else 0

/-- The projection onto the vectors with total spin `j = |A|/2 - ν` and with the highest weight `j` in the direction
`χ`. -/
def topProj (A : Finset V) (χ : Fin 2 → ℂ) (ν : ℕ) : Op V :=
  spinProj A (A.card - 2 * ν) * weightProj A χ ν

/-- The raising operator for the direction `χ`. -/
def raise (A : Finset V) (χ : Fin 2 → ℂ) : Op V :=
  ∑ x ∈ A, siteOp x (Matrix.vecMulVec χ (star (perp χ)))

local notation "pc" => Finset.prod_congr rfl
local notation "sc" => Finset.sum_congr rfl
local notation "mu" => Finset.mem_univ
local macro "lin" e:term : tactic => `(tactic| linear_combination $e:term)
local notation "I" => Complex.I
local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "U(" χ ")" => conj (χ 0) * χ 0 + conj (χ 1) * χ 1 = 1
local notation "lc(" p ", " X ")" => ∑ a, p a • X a
local notation "jj(" A ", " ν ")" => ((Finset.card A - 2 * ν : ℕ) : ℂ) / 2
local notation "hf" => (1 / 2 : ℂ)
local notation "wP" => weightProj
local notation "tP(" A ", " χ ", " ν ")" => topProj A χ ν

private lemma iI : I * I = -1 := Complex.I_mul_I
private lemma cj (z : ℂ) : conj (conj z) = z := Complex.conj_conj z
private def tp (m : V → M2) : Op V := Matrix.of fun σ τ => ∏ y, m y (σ y) (τ y)
private lemma tp_mul (m m' : V → M2) : tp m * tp m' = tp fun y => m y * m' y := by
  ext σ τ
  simp only [tp, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact sc fun κ _ => Finset.prod_mul_distrib.symm
private lemma tp_star (m : V → M2) : star (tp m) = tp fun y => star (m y) := by
  ext σ τ
  simp only [tp, Matrix.star_apply, Matrix.of_apply, star_prod]
private lemma tp_zero (m : V → M2) (y : V) (h : m y = 0) : tp m = 0 := by
  ext σ τ
  simp only [tp, Matrix.of_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (mu y) (by rw [h]; rfl)
private lemma siteOp_eq_tp (x : V) (m : M2) : siteOp x m = tp fun y => if y = x then m else 1 := by
  ext σ τ
  simp only [tp, siteOp, Matrix.of_apply]
  rw [← Finset.mul_prod_erase _ _ (mu x), ite_eq_left (rfl : x = x)]
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [ite_eq_left h, Finset.prod_eq_one, mul_one]
    intro y hy
    have hy' := Finset.ne_of_mem_erase hy
    rw [ite_eq_right hy', h y hy', Matrix.one_apply_eq]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨y, hy, hn⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩), mul_zero]
    rw [ite_eq_right hy, Matrix.one_apply_ne hn]
private lemma siteOp_mul_tp (x : V) (m : M2) (m' : V → M2) (c : ℂ)
    (h : m * m' x = c • m' x) : siteOp x m * tp m' = c • tp m' := by
  rw [siteOp_eq_tp, tp_mul]
  ext σ τ
  simp only [tp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase _ _ (mu x), ← Finset.mul_prod_erase Finset.univ (fun y => m' y (σ y) (τ y))
    (mu x), ite_eq_left (rfl : x = x), h, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  refine pc fun y hy => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hy), one_mul]

section
variable (A : Finset V) (χ : Fin 2 → ℂ)
local notation "D" => χ 0
local notation "E" => χ 1
local notation "G" => conj (χ 0)
local notation "H" => conj (χ 1)
private def nv : Fin 3 → ℂ := ![G * E + H * D, I * (H * D - G * E), G * D - H * E]
local notation "Sz" => ∑ a, nv χ a • spinA A a
local notation "W" => weightProj A χ
private def wv : Fin 3 → ℂ := ![D * D - E * E, I * (D * D + E * E), -(2 * D * E)]
private def wc : Fin 3 → ℂ := ![G * G - H * H, -(I * (G * G + H * H)), -(2 * G * H)]
private lemma n0 : nv χ 0 = G * E + H * D := rfl
private lemma n1 : nv χ 1 = I * (H * D - G * E) := rfl
private lemma n2 : nv χ 2 = G * D - H * E := rfl
private lemma w0 : wv χ 0 = D * D - E * E := rfl
private lemma w1 : wv χ 1 = I * (D * D + E * E) := rfl
private lemma w2 : wv χ 2 = -(2 * D * E) := rfl
private lemma c0 : wc χ 0 = G * G - H * H := rfl
private lemma c1 : wc χ 1 = -(I * (G * G + H * H)) := rfl
private lemma c2 : wc χ 2 = -(2 * G * H) := rfl
private lemma unit_eq (hχ : ip χ χ = 1) : G * D + H * E = 1 := by
  rw [← hχ, ip, dotProduct, Fin.sum_univ_two]; rfl
private lemma nvec_cast (a : Fin 3) : (nvec χ a : ℂ) = nv χ a := by
  have key : ∀ z w : ℂ, z = w → conj w = w → ((z.re : ℝ) : ℂ) = w := by
    rintro z w rfl h
    exact Complex.conj_eq_iff_re.1 h
  apply key
  · rw [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_two]
    change G * _ + H * _ = _
    fin_cases a
    · change G * (0 * D + 1 * E) + H * (1 * D + 0 * E) = G * E + H * D; ring
    · change G * (0 * D + -I * E) + H * (I * D + 0 * E) = I * (H * D - G * E); ring
    · change G * (1 * D + 0 * E) + H * (0 * D + -1 * E) = G * D - H * E; ring
  · fin_cases a
    · change conj (G * E + H * D) = G * E + H * D
      simp only [map_add, map_mul, cj]; ring
    · change conj (I * (H * D - G * E)) = I * (H * D - G * E)
      simp only [map_sub, map_mul, cj, Complex.conj_I]; ring
    · change conj (G * D - H * E) = G * D - H * E
      simp only [map_sub, map_mul, cj]; ring
private lemma wc_eq (a : Fin 3) : star (wv χ a) = wc χ a := by
  fin_cases a
  · change conj (D * D - E * E) = G * G - H * H
    simp only [map_sub, map_mul]
  · change conj (I * (D * D + E * E)) = -(I * (G * G + H * H))
    simp only [map_add, map_mul, Complex.conj_I]; ring
  · change conj (-(2 * D * E)) = -(2 * G * H)
    simp only [map_neg, map_mul, map_ofNat]
private lemma comb_eq (p : Fin 3 → ℂ) : ∑ a, p a • (hf • sigma a) =
    !![p 2 / 2, (p 0 - I * p 1) / 2; (p 0 + I * p 1) / 2, -(p 2 / 2)] := by
  rw [Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j
  · change p 0 * (1 / 2 * 0) + p 1 * (1 / 2 * 0) + p 2 * (1 / 2 * 1) = p 2 / 2; ring
  · change p 0 * (1 / 2 * 1) + p 1 * (1 / 2 * -I) + p 2 * (1 / 2 * 0) = (p 0 - I * p 1) / 2; ring
  · change p 0 * (1 / 2 * 1) + p 1 * (1 / 2 * I) + p 2 * (1 / 2 * 0) = (p 0 + I * p 1) / 2; ring
  · change p 0 * (1 / 2 * 0) + p 1 * (1 / 2 * 0) + p 2 * (1 / 2 * -1) = -(p 2 / 2); ring
private lemma comb_nv : ∑ a, nv χ a • (hf • sigma a) = !![(G * D - H * E) / 2, H * D; G * E,
      -((G * D - H * E) / 2)] := by
  rw [comb_eq]
  have e1 : (nv χ 0 - I * nv χ 1) / 2 = H * D := by
    rw [n0, n1]
    lin (-(H * D - G * E) / 2) * iI
  have e2 : (nv χ 0 + I * nv χ 1) / 2 = G * E := by
    rw [n0, n1]
    lin ((H * D - G * E) / 2) * iI
  rw [e1, e2]
  rfl
private lemma comb_wv : ∑ a, wv χ a • (hf • sigma a) = Matrix.vecMulVec χ (star (perp χ)) := by
  rw [comb_eq]
  have p0 : star (perp χ) 0 = -E := by
    change conj (-H) = _
    rw [map_neg, cj]
  have p1 : star (perp χ) 1 = D := cj _
  ext i j
  rw [Matrix.vecMulVec_apply]
  fin_cases i <;> fin_cases j
  · change -(2 * D * E) / 2 = D * star (perp χ) 0
    rw [p0]; ring
  · change (D * D - E * E - I * (I * (D * D + E * E))) / 2 = D * star (perp χ) 1
    rw [p1]
    lin (-(D * D + E * E) / 2) * iI
  · change (D * D - E * E + I * (I * (D * D + E * E))) / 2 = E * star (perp χ) 0
    rw [p0]
    lin ((D * D + E * E) / 2) * iI
  · change -(-(2 * D * E) / 2) = E * star (perp χ) 1
    rw [p1]; ring
private def pr (φ : Fin 2 → ℂ) : M2 := Matrix.vecMulVec φ (star φ)
private lemma pr_star (φ : Fin 2 → ℂ) : star (pr φ) = pr φ := by
  ext i j
  change conj (φ j * conj (φ i)) = φ i * conj (φ j)
  rw [map_mul, cj, mul_comm]
private lemma pr_eq : pr χ = !![D * G, D * H; E * G, E * H] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl
private lemma pr_perp : pr (perp χ) = !![H * E, -(H * D); -(G * E), G * D] := by
  rw [pr_eq]
  have p0 : perp χ 0 = -H := rfl
  have p1 : perp χ 1 = G := rfl
  rw [p0, p1, map_neg, cj, cj, neg_mul_neg, neg_mul, mul_neg]
private lemma mat_ext {m m' : M2} (h00 : m 0 0 = m' 0 0) (h01 : m 0 1 = m' 0 1)
    (h10 : m 1 0 = m' 1 0) (h11 : m 1 1 = m' 1 1) : m = m' := by
  ext i j
  fin_cases i <;> fin_cases j
  exacts [h00, h01, h10, h11]
private lemma mul_ent (m m' : M2) (i j : Fin 2) : (m * m') i j = m i 0 * m' 0 j + m i 1 * m' 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
private lemma pr_mul_self (h : U(χ)) : pr χ * pr χ = pr χ := by
  have e : ∀ i j, (pr χ * pr χ) i j = pr χ i j := by
    intro i j
    rw [mul_ent]
    change χ i * G * (D * conj (χ j)) + χ i * H * (E * conj (χ j)) = χ i * conj (χ j)
    lin (χ i * conj (χ j)) * h
  exact Matrix.ext e
private lemma pr_mul_perp : pr χ * pr (perp χ) = 0 := by
  have e : ∀ i j, (pr χ * pr (perp χ)) i j = 0 := by
    intro i j
    rw [mul_ent]
    change χ i * G * (-H * conj (perp χ j)) + χ i * H * (G * conj (perp χ j)) = 0; ring
  exact Matrix.ext e
private lemma pr_perp_mul : pr (perp χ) * pr χ = 0 := by
  have h := congrArg star (pr_mul_perp χ)
  rwa [star_mul, pr_star, pr_star, star_zero] at h
private lemma pr_add (h : U(χ)) : pr (perp χ) + pr χ = 1 := by
  rw [pr_perp, pr_eq]
  apply mat_ext
  · change H * E + D * G = 1; lin h
  · change -(H * D) + D * H = 0; ring
  · change -(G * E) + E * G = 0; ring
  · change G * D + E * H = 1; lin h
private lemma perp_unit (h : U(χ)) : conj (perp χ 0) * perp χ 0 + conj (perp χ 1) * perp χ 1 = 1 := by
  change conj (-H) * -H + conj (G) * G = 1
  rw [map_neg, cj, cj]; lin h
private lemma comb_np : ∑ a, nv χ a • (hf • sigma a) = hf • (pr χ - pr (perp χ)) := by
  rw [comb_nv, pr_perp, pr_eq]
  apply mat_ext
  · change (G * D - H * E) / 2 = 1 / 2 * (D * G - H * E); ring
  · change H * D = 1 / 2 * (D * H - -(H * D)); ring
  · change G * E = 1 / 2 * (E * G - -(G * E)); ring
  · change -((G * D - H * E) / 2) = 1 / 2 * (E * H - G * D); ring
private def qm (B : Finset V) (y : V) : M2 := if y ∈ A then pr (flipVec χ B y) else 1
private lemma wq (ν : ℕ) : W ν = ∑ B ∈ A.powersetCard ν, tp (qm A χ B) := by
  ext σ τ
  rw [Matrix.sum_apply]
  simp only [weightProj, tp, Matrix.of_apply]
  by_cases h : ∀ y, y ∉ A → σ y = τ y
  · rw [ite_eq_left h]
    refine sc fun B _ => ?_
    rw [← Finset.prod_subset (Finset.subset_univ A), prodVec, prodVec, map_prod, ← Finset.prod_mul_distrib]
    · refine pc fun y hy => ?_
      rw [qm, ite_eq_left hy]
      rfl
    · intro y _ hy
      rw [qm, ite_eq_right hy, h y hy, Matrix.one_apply_eq]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨y, hy, hn⟩ := h
    refine (Finset.sum_eq_zero fun B _ => Finset.prod_eq_zero (mu y) ?_).symm
    rw [qm, ite_eq_right hy, Matrix.one_apply_ne hn]
private lemma q_star (B : Finset V) : star (tp (qm A χ B)) = tp (qm A χ B) := by
  rw [tp_star]
  congr 1; funext y
  rw [qm]
  split_ifs
  · exact pr_star _
  · exact star_one _
private lemma q_self (h : U(χ)) (B : Finset V) : tp (qm A χ B) * tp (qm A χ B) = tp (qm A χ B) := by
  rw [tp_mul]
  congr 1; funext y
  rw [qm]
  split_ifs
  · rw [flipVec]
    split_ifs
    · exact pr_mul_self _ (perp_unit χ h)
    · exact pr_mul_self _ h
  · exact one_mul _
private lemma q_ne {B B' : Finset V} (hB : B ⊆ A) (hB' : B' ⊆ A) (hne : B ≠ B') : tp (qm A χ B) * tp (qm A χ B') =
    0 := by
  have hex : ∃ y, ¬ (y ∈ B ↔ y ∈ B') := by
    by_contra hc
    push Not at hc
    exact hne (Finset.ext hc)
  obtain ⟨y, hy⟩ := hex
  rw [tp_mul]
  apply tp_zero _ y
  by_cases h1 : y ∈ B
  · have h2 : y ∉ B' := fun h2 => hy ⟨fun _ => h2, fun _ => h1⟩
    rw [qm, qm, ite_eq_left (hB h1), ite_eq_left (hB h1), flipVec, flipVec, ite_eq_left h1, ite_eq_right h2]
    exact pr_perp_mul χ
  · have h2 : y ∈ B' := by
      by_contra h2
      exact hy ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    rw [qm, qm, ite_eq_left (hB' h2), ite_eq_left (hB' h2), flipVec, flipVec, ite_eq_right h1, ite_eq_left h2]
    exact pr_mul_perp χ
private lemma q_sum (h : U(χ)) : ∑ B ∈ A.powerset, tp (qm A χ B) = 1 := by
  have h1 : (1 : Op V) = tp fun y => if y ∈ A then pr (perp χ) + pr χ else 1 := by
    ext σ τ
    simp only [tp, Matrix.of_apply, pr_add χ h, ite_self]
    by_cases hs : σ = τ
    · subst hs
      rw [Matrix.one_apply_eq]
      exact (Finset.prod_eq_one fun y _ => Matrix.one_apply_eq _).symm
    · rw [Matrix.one_apply_ne hs]
      obtain ⟨y, hy⟩ := Function.ne_iff.1 hs
      exact (Finset.prod_eq_zero (mu y)
        (show (1 : M2) (σ y) (τ y) = 0 from Matrix.one_apply_ne hy)).symm
  rw [h1]
  ext σ τ
  rw [Matrix.sum_apply]
  simp only [tp, Matrix.of_apply]
  have split : ∀ m : V → M2, ∏ y, (if y ∈ A then m y else 1) (σ y) (τ y) =
      (∏ y ∈ A, m y (σ y) (τ y)) * ∏ y ∈ Finset.univ \ A, (1 : M2) (σ y) (τ y) := by
    intro m
    rw [← Finset.prod_sdiff (Finset.subset_univ A), mul_comm]
    congr 1
    · exact pc fun y hy => by rw [ite_eq_left hy]
    · exact pc fun y hy => by rw [ite_eq_right (Finset.mem_sdiff.1 hy).2]
  rw [split fun _ => pr (perp χ) + pr χ]
  simp only [Matrix.add_apply]
  rw [Finset.prod_add, Finset.sum_mul]
  refine sc fun B hB => ?_
  have hB' := Finset.mem_powerset.1 hB
  have h2 : ∏ y, qm A χ B y (σ y) (τ y) = _ := split fun y => pr (flipVec χ B y)
  rw [h2, ← Finset.prod_sdiff hB', mul_comm (∏ y ∈ A \ B, _)]
  congr 2
  · exact pc fun y hy => by rw [flipVec, ite_eq_left hy]
  · exact pc fun y hy => by rw [flipVec, ite_eq_right (Finset.mem_sdiff.1 hy).2]
private lemma wp_star (ν : ℕ) : star (W ν) = W ν := by
  rw [wq, star_sum]
  exact sc fun B _ => q_star A χ B
private lemma wp_self (h : U(χ)) (ν : ℕ) : W ν * W ν = W ν := by
  rw [wq, Finset.sum_mul]
  refine sc fun B hB => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single B]
  · exact q_self A χ h B
  · intro B' hB' hne
    exact q_ne A χ (Finset.mem_powersetCard.1 hB).1 (Finset.mem_powersetCard.1 hB').1 (Ne.symm hne)
  · exact fun hn => absurd hB hn
private lemma wp_ne {ν ν' : ℕ} (hne : ν ≠ ν') : W ν * W ν' = 0 := by
  rw [wq, wq, Finset.sum_mul]
  refine Finset.sum_eq_zero fun B hB => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun B' hB' => ?_
  have h1 := Finset.mem_powersetCard.1 hB
  have h2 := Finset.mem_powersetCard.1 hB'
  refine q_ne A χ h1.1 h2.1 fun he => hne ?_
  rw [← h1.2, ← h2.2, he]
private lemma wp_sum (h : U(χ)) : ∑ ν ∈ Finset.range (A.card + 1), W ν = 1 := by
  rw [← q_sum A χ h, Finset.sum_powerset]
  exact sc fun ν _ => wq A χ ν
private lemma wp_big {ν : ℕ} (hν : A.card < ν) : W ν = 0 := by
  rw [wq, Finset.powersetCard_eq_empty.2 hν, Finset.sum_empty]

private lemma siteOp_lin (x : V) (p : Fin 3 → ℂ) (m : Fin 3 → M2) : siteOp x (∑ a, p a • m a) = ∑ a, p a • siteOp x (m a) := by
  ext σ τ
  rw [Matrix.sum_apply]
  simp only [siteOp, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  split_ifs
  · rfl
  · simp only [mul_zero, Finset.sum_const_zero]
private lemma spin_lin (p : Fin 3 → ℂ) : ∑ a, p a • spinA A a = ∑ x ∈ A, siteOp x (∑ a, p a • (hf • sigma a)) := by
  simp only [siteOp_lin, spinA, Finset.smul_sum]
  exact Finset.sum_comm
private lemma raise_eq : raise A χ = lc(wv χ, spinA A) := by
  rw [spin_lin, comb_wv, raise]
private lemma lower_eq : star (raise A χ) = lc(wc χ, spinA A) := by
  rw [raise_eq, star_sum]
  refine sc fun a _ => ?_
  rw [star_smul, wc_eq, (spinA_isSelfAdjoint A a).star_eq]
private lemma nv_eq (K : Fin 3 → Op V) :
    ∑ a, (nvec χ a : ℂ) • K a = lc(nv χ, K) := sc fun a _ => by rw [nvec_cast]
private lemma s_star : star Sz = Sz := by
  rw [star_sum]
  refine sc fun a _ => ?_
  rw [star_smul, (spinA_isSelfAdjoint A a).star_eq, ← nvec_cast]
  congr 1
  exact Complex.conj_ofReal _
private lemma s_q (h : U(χ)) (B : Finset V)
    (hB : B ⊆ A) : Sz * tp (qm A χ B) = ((A.card : ℂ) / 2 - B.card) • tp (qm A χ B) := by
  have hs : ∀ x ∈ A, siteOp x (∑ a, nv χ a • (hf • sigma a)) * tp (qm A χ B) =
      (hf - if x ∈ B then 1 else 0) • tp (qm A χ B) := by
    intro x hx
    apply siteOp_mul_tp
    rw [comb_np, qm, ite_eq_left hx, flipVec, smul_mul_assoc, sub_mul]
    split_ifs
    · rw [pr_mul_perp, pr_mul_self _ (perp_unit χ h)]; module
    · rw [pr_perp_mul, pr_mul_self _ h]; module
  have hsm : ∀ (f : V → ℂ) (T : Op V), ∑ x ∈ A, f x • T = (∑ x ∈ A, f x) • T := by
    intro f T
    ext σ τ
    rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact sc fun x _ => rfl
  rw [spin_lin, Finset.sum_mul, sc hs, hsm, Finset.sum_sub_distrib, Finset.sum_const,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hB, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul]
  congr 1; ring
private lemma s_wp (h : U(χ)) (ν : ℕ) : Sz * W ν = ((A.card : ℂ) / 2 - ν) • W ν := by
  rw [wq, Finset.mul_sum, Finset.smul_sum]
  refine sc fun B hB => ?_
  have hB' := Finset.mem_powersetCard.1 hB
  rw [s_q A χ h B hB'.1, hB'.2]
private lemma wp_s (h : U(χ)) (ν : ℕ) : W ν * Sz = ((A.card : ℂ) / 2 - ν) • W ν := by
  have h1 := congrArg star (s_wp A χ h ν)
  rw [star_mul, s_star, wp_star, star_smul, wp_star] at h1
  rw [h1]
  congr 1
  rw [star_sub, star_div₀, star_natCast, star_natCast, star_ofNat]
private lemma wp_off (h : U(χ)) (M : Op V) (c : ℂ)
    (hM : Sz * M - M * Sz = c • M) (μ ν : ℕ)
    (hne : (ν : ℂ) - μ ≠ c) : W μ * M * W ν = 0 := by
  have h1 : W μ * (Sz * M - M * Sz) * W ν = ((ν : ℂ) - μ) • (W μ * M * W ν) := by
    rw [mul_sub, sub_mul, ← mul_assoc, wp_s A χ h, mul_assoc _ (M * _), mul_assoc M, s_wp A χ h]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]; module
  rw [hM, mul_smul_comm, smul_mul_assoc] at h1
  have h2 : ((ν : ℂ) - μ - c) • (W μ * M * W ν) = 0 := by
    rw [sub_smul, ← h1, sub_self]
  have h3 := congrArg (fun Z => ((ν : ℂ) - μ - c)⁻¹ • Z) h2
  change ((ν : ℂ) - μ - c)⁻¹ • ((ν : ℂ) - μ - c) • (W μ * M * W ν) = _ • 0 at h3
  rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul, smul_zero] at h3
private lemma wp_right (h : U(χ)) (X : Op V)
    (ν : ℕ) (hX : ∀ μ, μ ≠ ν → X * W μ = 0) : X * W ν = X := by
  have h1 : X = ∑ μ ∈ Finset.range (A.card + 1), X * W μ := by
    rw [← Finset.mul_sum, wp_sum A χ h, mul_one]
  conv_rhs => rw [h1]
  refine (Finset.sum_eq_single ν (fun μ _ hμ => hX μ hμ) fun hn => ?_).symm
  rw [wp_big A χ (by rw [Finset.mem_range] at hn; omega), mul_zero]
private lemma wp_left (h : U(χ)) (X : Op V)
    (ν : ℕ) (hX : ∀ μ, μ ≠ ν → W μ * X = 0) : W ν * X = X := by
  have h1 : X = ∑ μ ∈ Finset.range (A.card + 1), W μ * X := by
    rw [← Finset.sum_mul, wp_sum A χ h, one_mul]
  conv_rhs => rw [h1]
  refine (Finset.sum_eq_single ν (fun μ _ hμ => hX μ hμ) fun hn => ?_).symm
  rw [wp_big A χ (by rw [Finset.mem_range] at hn; omega), zero_mul]
private lemma tcs (p : Fin 3 → ℂ) : Commute (totSq A) (∑ a, p a • spinA A a) :=
  Commute.sum_right _ _ _ fun a _ => (totSq_commute A a).smul_right (p a)

end

theorem weightProj_facts (A : Finset V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (ν : ℕ) :
    IsSelfAdjoint (weightProj A χ ν) ∧ weightProj A χ ν * weightProj A χ ν = weightProj A χ ν ∧
    (∑ a, (nvec χ a : ℂ) • spinA A a) * weightProj A χ ν = ((A.card : ℂ) / 2 - ν) • weightProj A χ ν ∧
    Commute (totSq A) (weightProj A χ ν) := by
  have h := unit_eq χ hχ
  refine ⟨wp_star A χ ν, wp_self A χ h ν, ?_, ?_⟩
  · rw [nv_eq]
    exact s_wp A χ h ν
  · have hM : lc(nv χ, spinA A) * totSq A - totSq A * lc(nv χ, spinA A) = (0 : ℂ) • totSq A := by
      rw [(tcs A (nv χ)).eq, sub_self, zero_smul]
    have hoff : ∀ μ μ' : ℕ, μ' ≠ μ → wP A χ μ * totSq A * wP A χ μ' = 0 := fun μ μ' hne =>
      wp_off A χ h _ 0 hM μ μ' (sub_ne_zero.2 fun he => hne (Nat.cast_injective he))
    have h1 := wp_right A χ h (wP A χ ν * totSq A) ν fun μ hμ => hoff ν μ hμ
    have h2 := wp_left A χ h (totSq A * wP A χ ν) ν fun μ hμ => by
      rw [← mul_assoc]
      exact hoff μ ν (Ne.symm hμ)
    change totSq A * wP A χ ν = wP A χ ν * totSq A
    rw [← h1, ← h2, mul_assoc]

theorem weightProj_orthogonal (A : Finset V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) :
    (∀ ν ν', ν ≠ ν' → weightProj A χ ν * weightProj A χ ν' = 0) ∧
    ∑ ν ∈ Finset.range (A.card + 1), weightProj A χ ν = 1 := by
  exact ⟨fun _ _ hne => wp_ne A χ hne, wp_sum A χ (unit_eq χ hχ)⟩

/-- `K` transforms as a vector under the rotations of the spins in `A`. -/
def IsVectorOp (A : Finset V) (K : Fin 3 → Op V) : Prop :=
  ∀ a, Commute (spinA A a) (K a) ∧
    spinA A a * K (a + 1) - K (a + 1) * spinA A a = Complex.I • K (a + 2) ∧
    spinA A a * K (a + 2) - K (a + 2) * spinA A a = -Complex.I • K (a + 1)

private lemma spinA_vector (A : Finset V) : IsVectorOp A (spinA A) := by
  intro a
  refine ⟨Commute.refl _, spinA_comm A a, ?_⟩
  have h := spinA_comm A (a + 2)
  have e1 : a + 2 + 1 = a := (by decide : ∀ b : Fin 3, b + 2 + 1 = b) a
  have e2 : a + 2 + 2 = a + 1 := (by decide : ∀ b : Fin 3, b + 2 + 2 = b + 1) a
  rw [e1, e2] at h
  rw [neg_smul, ← h, neg_sub]

section
variable (A : Finset V) (χ : Fin 2 → ℂ)
local notation "Sz" => ∑ a, nv χ a • spinA A a
local notation "D" => χ 0
local notation "E" => χ 1
local notation "G" => conj (χ 0)
local notation "H" => conj (χ 1)
local notation "sa" => Iff.mp sub_eq_iff_eq_add
private lemma vec_comm (K : Fin 3 → Op V) (hK : IsVectorOp A K) (p q : Fin 3 → ℂ) :
    (∑ a, p a • spinA A a) * (∑ a, q a • K a) - (∑ a, q a • K a) * (∑ a, p a • spinA A a) =
      (I * (p 1 * q 2 - p 2 * q 1)) • K 0 + (I * (p 2 * q 0 - p 0 * q 2)) • K 1 +
        (I * (p 0 * q 1 - p 1 * q 0)) • K 2 := by
  have h00 : spinA A 0 * K 0 = K 0 * spinA A 0 := (hK 0).1
  have h11 : spinA A 1 * K 1 = K 1 * spinA A 1 := (hK 1).1
  have h22 : spinA A 2 * K 2 = K 2 * spinA A 2 := (hK 2).1
  have h01 : spinA A 0 * K 1 = I • K 2 + K 1 * spinA A 0 := sa (hK 0).2.1
  have h02 : spinA A 0 * K 2 = -I • K 1 + K 2 * spinA A 0 := sa (hK 0).2.2
  have h12 : spinA A 1 * K 2 = I • K 0 + K 2 * spinA A 1 := sa (hK 1).2.1
  have h10 : spinA A 1 * K 0 = -I • K 2 + K 0 * spinA A 1 := sa (hK 1).2.2
  have h20 : spinA A 2 * K 0 = I • K 1 + K 0 * spinA A 2 := sa (hK 2).2.1
  have h21 : spinA A 2 * K 1 = -I • K 0 + K 1 * spinA A 2 := sa (hK 2).2.2
  simp only [Fin.sum_univ_three, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h00, h11, h22, h01, h02, h12, h10,
    h20, h21]; module
private lemma s_raise (h : U(χ)) : Sz * raise A χ - raise A χ * Sz = (1 : ℂ) • raise A χ := by
  have e0 : I * (nv χ 1 * wv χ 2 - nv χ 2 * wv χ 1) = wv χ 0 := by
    rw [n1, w2, n2, w1, w0]
    lin ((H * D - G * E) * -(2 * D * E) - (G * D - H * E) * (D * D + E * E)) * iI + (D * D - E * E) * h
  have e1 : I * (nv χ 2 * wv χ 0 - nv χ 0 * wv χ 2) = wv χ 1 := by
    rw [n2, w0, n0, w2, w1]
    lin (I * (D * D + E * E)) * h
  have e2 : I * (nv χ 0 * wv χ 1 - nv χ 1 * wv χ 0) = wv χ 2 := by
    rw [n0, w1, n1, w0, w2]
    lin ((G * E + H * D) * (D * D + E * E) - (H * D - G * E) * (D * D - E * E)) * iI - (2 * D * E) * h
  rw [raise_eq, vec_comm A _ (spinA_vector A), e0, e1, e2, one_smul, Fin.sum_univ_three]
private lemma raise_comm (h : U(χ))
    (K : Fin 3 → Op V) (hK : IsVectorOp A K) :
    raise A χ * lc(wc χ, K) = lc(wc χ, K) * raise A χ + (2 : ℂ) • lc(nv χ, K) := by
  have e0 : I * (wv χ 1 * wc χ 2 - wv χ 2 * wc χ 1) = 2 * nv χ 0 := by
    rw [w1, c2, w2, c1, n0]
    lin ((D * D + E * E) * -(2 * G * H) - (2 * D * E) *
      (G * G + H * H)) * iI + (2 * (G * E + H * D)) * h
  have e1 : I * (wv χ 2 * wc χ 0 - wv χ 0 * wc χ 2) = 2 * nv χ 1 := by
    rw [w2, c0, w0, c2, n1]
    lin (2 * (I * (H * D - G * E))) * h
  have e2 : I * (wv χ 0 * wc χ 1 - wv χ 1 * wc χ 0) = 2 * nv χ 2 := by
    rw [w0, c1, w1, c0, n2]
    lin (-((D * D - E * E) * (G * G + H * H)) - (D * D + E * E) * (G * G - H * H)) * iI +
      (2 * (G * D - H * E)) * h
  have hc := vec_comm A K hK (wv χ) (wc χ)
  rw [e0, e1, e2, ← raise_eq] at hc
  rw [sa hc, Fin.sum_univ_three (fun a => nv χ a • K a)]; module
local notation "N(" i ", " j ")" => nv χ i * nv χ j + 1 / 2 * (wv χ i * wc χ j + wc χ i * wv χ j)
private lemma complete (h : U(χ)) (X K : Fin 3 → Op V) :
    ∑ a, X a * K a = lc(nv χ, X) * lc(nv χ, K) + hf • (lc(wv χ, X) * lc(wc χ, K) + lc(wc χ, X) * lc(wv χ, K)) := by
  have e00 : N(0, 0) = 1 := by
    rw [n0, w0, c0]
    lin (G * D + H * E + 1) * h
  have e11 : N(1, 1) = 1 := by
    rw [n1, w1, c1]
    lin (G * D + H * E + 1) * h +
      ((H * D - G * E) * (H * D - G * E) - (D * D + E * E) * (G * G + H * H)) * iI
  have e22 : N(2, 2) = 1 := by
    rw [n2, w2, c2]
    lin (G * D + H * E + 1) * h
  have e01 : N(0, 1) = 0 := by
    rw [n0, n1, w0, w1, c0, c1]; ring
  have e02 : N(0, 2) = 0 := by
    rw [n0, n2, w0, w2, c0, c2]; ring
  have e12 : N(1, 2) = 0 := by
    rw [n1, n2, w1, w2, c1, c2]; ring
  have hr : lc(nv χ, X) * lc(nv χ, K) + hf • (lc(wv χ, X) * lc(wc χ, K) + lc(wc χ, X) * lc(wv χ, K)) =
      (N(0, 0)) • (X 0 * K 0) +
      (N(1, 1)) • (X 1 * K 1) +
      (N(2, 2)) • (X 2 * K 2) +
      (N(0, 1)) • (X 0 * K 1 + X 1 * K 0) +
      (N(0, 2)) • (X 0 * K 2 + X 2 * K 0) +
      (N(1, 2)) • (X 1 * K 2 + X 2 * K 1) := by
    simp only [Fin.sum_univ_three, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module
  rw [hr, e00, e11, e22, e01, e02, e12, Fin.sum_univ_three]; module

end

theorem raise_mul_weightProj (A : Finset V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (ν : ℕ) :
    raise A χ * weightProj A χ (ν + 1) = weightProj A χ ν * raise A χ ∧ raise A χ * weightProj A χ 0 = 0 := by
  have h := unit_eq χ hχ
  have hoff : ∀ μ μ' : ℕ, μ' ≠ μ + 1 → wP A χ μ * raise A χ * wP A χ μ' = 0 := by
    intro μ μ' hne
    refine wp_off A χ h _ 1 (s_raise A χ h) μ μ' fun he => hne ?_
    have h1 : (μ' : ℂ) = ((μ + 1 : ℕ) : ℂ) := by
      push_cast
      lin he
    exact Nat.cast_injective h1
  constructor
  · have h1 := wp_right A χ h (wP A χ ν * raise A χ) (ν + 1) fun μ hμ => hoff ν μ hμ
    have h2 := wp_left A χ h (raise A χ * wP A χ (ν + 1)) ν fun μ hμ => by
      rw [← mul_assoc]
      exact hoff μ (ν + 1) fun he => hμ (Nat.succ_injective he).symm
    rw [← h1, ← h2, mul_assoc]
  · have h1 : raise A χ * wP A χ 0 = ∑ μ ∈ Finset.range (A.card + 1), wP A χ μ * (raise A χ * wP A χ 0) := by
      rw [← Finset.sum_mul, wp_sum A χ h, one_mul]
    rw [h1]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [← mul_assoc]
    exact hoff μ 0 (Nat.succ_ne_zero μ).symm

/-- `S^- S^+ = S² - S_χ² - S_χ`. -/
theorem lower_mul_raise (A : Finset V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) :
    star (raise A χ) * raise A χ = totSq A - (∑ a, (nvec χ a : ℂ) • spinA A a) * (∑ a, (nvec χ a : ℂ) • spinA A a) -
      ∑ a, (nvec χ a : ℂ) • spinA A a := by
  have h := unit_eq χ hχ
  have h1 := raise_comm A χ h _ (spinA_vector A)
  have h2 := complete χ h (spinA A) (spinA A)
  rw [← lower_eq] at h1
  rw [← lower_eq, ← raise_eq, h1] at h2
  rw [nv_eq, totSq, h2]; module
private lemma zsm (M : Op V) (h : star M * M = 0) : M = 0 := by
  ext σ τ
  have h1 : ∑ κ, conj (M κ τ) * M κ τ = 0 := by
    have h2 := congrFun (congrFun h τ) τ
    rw [Matrix.mul_apply] at h2
    exact h2
  have h3 : ∑ κ, Complex.normSq (M κ τ) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero, ← h1]
    exact sc fun κ _ => Complex.normSq_eq_conj_mul_self
  exact Complex.normSq_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun κ _ => Complex.normSq_nonneg (M κ τ)).1 h3 σ (mu σ))
private lemma top_star (A : Finset V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (ν : ℕ) : star (tP(A, χ, ν)) = tP(A, χ, ν) := by
  obtain ⟨w1, _, _, w4⟩ := weightProj_facts A χ hχ ν
  rw [topProj, star_mul, w1.star_eq, ((spinProj_facts A).1 _).1.star_eq]
  exact (spinProj_commute A _ _ w4).eq.symm
private lemma top_s (A : Finset V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (ν : ℕ) (hν : 2 * ν ≤ A.card) : lc(nv χ, spinA A) * tP(A, χ, ν) =
    jj(A, ν) • tP(A, χ, ν) := by
  have hc := (spinProj_commute A (A.card - 2 * ν) _ (tcs A (nv χ))).eq
  rw [topProj, ← mul_assoc, ← hc, mul_assoc, s_wp A χ (unit_eq χ hχ), mul_smul_comm]
  congr 1
  rw [Nat.cast_sub hν]
  push_cast; ring

theorem topProj_facts (A : Finset V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (ν : ℕ) (hν : 2 * ν ≤ A.card) :
    IsSelfAdjoint (topProj A χ ν) ∧ topProj A χ ν * topProj A χ ν = topProj A χ ν ∧
    raise A χ * topProj A χ ν = 0 ∧
    (∑ a, (nvec χ a : ℂ) • spinA A a) * topProj A χ ν = (((A.card - 2 * ν : ℕ) : ℂ) / 2) • topProj A χ ν := by
  obtain ⟨_, w2, _, w4⟩ := weightProj_facts A χ hχ ν
  obtain ⟨_, p2, p3⟩ := (spinProj_facts A).1 (A.card - 2 * ν)
  have hc := (spinProj_commute A (A.card - 2 * ν) _ w4).eq
  have hs := top_s A χ hχ ν hν
  refine ⟨top_star A χ hχ ν, ?_, ?_, by rw [nv_eq]; exact hs⟩
  · rw [topProj, mul_assoc, ← mul_assoc (wP A χ ν), ← hc, mul_assoc, w2, ← mul_assoc, p2]
  · have ht : totSq A * tP(A, χ, ν) = (jj(A, ν) * (jj(A, ν) + 1)) • tP(A, χ, ν) := by
      rw [topProj, ← mul_assoc, p3, smul_mul_assoc]
      congr 1
      push_cast; ring
    have h0 : star (raise A χ) * raise A χ * tP(A, χ, ν) = 0 := by
      rw [lower_mul_raise A χ hχ, nv_eq, sub_mul, sub_mul, mul_assoc, hs, mul_smul_comm, hs, ht]; module
    have h1 : star (raise A χ * tP(A, χ, ν)) * (raise A χ * tP(A, χ, ν)) = 0 := by
      rw [star_mul, mul_assoc, ← mul_assoc (star (raise A χ)), h0, mul_zero]
    exact zsm _ h1

/-- The projection theorem on the vectors of highest weight. -/
theorem topProj_vector (A : Finset V) (χ : Fin 2 → ℂ) (hχ : ip χ χ = 1) (ν : ℕ) (hν : 2 * ν ≤ A.card)
    (K : Fin 3 → Op V) (hK : IsVectorOp A K) :
    topProj A χ ν * (∑ a, spinA A a * K a) * topProj A χ ν =
      (((A.card - 2 * ν : ℕ) : ℂ) / 2 + 1) • (topProj A χ ν * (∑ a, (nvec χ a : ℂ) • K a) * topProj A χ ν) := by
  have h := unit_eq χ hχ
  have hF := top_star A χ hχ ν
  have hR := (topProj_facts A χ hχ ν hν).2.2.1
  have hs := top_s A χ hχ ν hν
  have hL : tP(A, χ, ν) * star (raise A χ) = 0 := by
    have h1 := congrArg star hR
    rwa [star_mul, hF, star_zero] at h1
  have hs' : tP(A, χ, ν) * lc(nv χ, spinA A) = jj(A, ν) • tP(A, χ, ν) := by
    have h1 := congrArg star hs
    rw [star_mul, s_star, hF, star_smul, hF] at h1
    rw [h1]
    congr 1
    rw [star_div₀, star_natCast, star_ofNat]
  have hc := raise_comm A χ h K hK
  rw [nv_eq, complete χ h (spinA A) K, ← raise_eq, ← lower_eq, hc]
  generalize tP(A, χ, ν) = F at *
  generalize raise A χ = R at *
  generalize lc(nv χ, spinA A) = S at *
  generalize lc(nv χ, K) = N at *
  generalize lc(wc χ, K) = Km at *
  generalize lc(wv χ, K) = Kp at *
  have h1 : F * (S * N) = jj(A, ν) • (F * N) := by
    rw [← mul_assoc, hs', smul_mul_assoc]
  have h2 : F * (star R * Kp) = 0 := by rw [← mul_assoc, hL, zero_mul]
  have h3 : F * (Km * R) * F = 0 := by rw [mul_assoc, mul_assoc, hR, mul_zero, mul_zero]
  simp only [mul_add, mul_smul_comm, add_mul, smul_mul_assoc, h1, h2, h3, zero_mul]; module

end HubbardDoping.Spin
