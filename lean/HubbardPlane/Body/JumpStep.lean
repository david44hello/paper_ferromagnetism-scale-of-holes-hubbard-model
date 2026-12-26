-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Body.Parts
public import HubbardPlane.Body.Layer

/-! # The jumps after the map `M` (Appendix A.7, Step 1) -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body

open Finset (sum_le_sum sum_congr sum_nonneg mul_sum sum_add_distrib sum_comm mem_univ)

local notation "ifL" => ite_eq_left
local notation "ifR" => ite_eq_right
local notation "mulL" => mul_le_mul_of_nonneg_left
local notation "LL" L:max => (T2 L → Label (T2 L))
local notation "FS" L:max => Finset (T2 L)
local notation "FF" L:max => (T2 L → ℂ)
local notation "GG" L:max => (T2 L → T2 L → ℂ)
local notation "pz" => by positivity
local notation "Fl(" b "," l "," v "," Y "," ω "," y ")" => (Flipped l v ω y ∧ Isolated b l v Y ω y)

private def kL (a : Fin 2) : Bool → Option (Fin 2 × Bool)
  | true => none
  | false => some (a, false)

private def kR (a : Fin 2) : Bool → Option (Fin 2 × Bool)
  | true => some (a, true)
  | false => none

local notation "wL(" l "," v "," x "," a "," s ")" => (nbr l (cellIdx l v x) (kL a s))
local notation "wR(" l "," v "," x "," a "," s ")" => (nbr l (cellIdx l v x) (kR a s))
local notation "Bh(" l "," v "," a "," s "," x ")" => (Behind l v a x ↔ s = true)
local macro "sp" : tactic => `(tactic| (split_ifs <;> positivity))

section Cube

variable {L : ℕ} [NeZero L]

private def phi (y : T2 L) (u : Z2) : T2 L := y + fun j => ((u j : ℤ) : ZMod L)

private lemma mem_box' {b : ℕ} {x : Z2} : x ∈ box b ↔ ∀ j, |x j| ≤ b := by
  simp only [box, Finset.mem_Icc, Pi.le_def, abs_le]
  exact forall_and.symm

private lemma phi_inj {b : ℕ} (hL : 2 * b < L) (y : T2 L) {u u' : Z2} (hu : u ∈ box b) (hu' : u' ∈ box b)
    (h : phi y u = phi y u') : u = u' := by
  funext j
  have h1 : y j + ((u j : ℤ) : ZMod L) = y j + ((u' j : ℤ) : ZMod L) := congrFun h j
  have h2 : (L : ℤ) ∣ u' j - u j := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).1 (add_left_cancel h1)
  have h3 := abs_le.1 (mem_box'.1 hu j)
  have h4 := abs_le.1 (mem_box'.1 hu' j)
  have h5 := Int.eq_zero_of_abs_lt_dvd h2 (abs_lt.2 ⟨by omega, by omega⟩)
  omega

private lemma phi_add (y : T2 L) (u : Z2) (a : Fin 2) : phi y (u + ez a) = phi y u + ee a := by
  funext j
  by_cases hj : j = a
  · subst hj
    simp [phi, ez, add_assoc]
  · simp [phi, ez, hj]

private lemma phi_zero (y : T2 L) : phi y 0 = y := by
  funext j
  simp [phi]

private lemma near_phi {b : ℕ} (y : T2 L) {u : Z2} (hu : u ∈ box b) : Near b y (phi y u) := ⟨u, mem_box'.1 hu, rfl⟩

open Classical in
private lemma near_sum {b : ℕ} (hL : 2 * b < L) (y : T2 L) (f : T2 L → ℝ) :
    ∑ x, (if Near b y x then f x else 0) = ∑ u ∈ box b, f (phi y u) := by
  rw [← Finset.sum_filter, ← Finset.sum_image (s := box b) (g := phi y) (f := f) fun u hu u' hu' h => phi_inj hL y hu hu' h]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨-, u, hu, rfl⟩
    exact ⟨u, mem_box'.2 hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨mem_univ _, near_phi y hu⟩

private lemma iso_cell {b l : ℕ} {v : T2 L} {Y : FS L} {ω : LL L} {y x : T2 L}
    (hiso : Isolated b l v Y ω y) (h : Near b y x) : cellIdx l v x = cellIdx l v y :=
  (hiso _ (near_mono' (by omega) h)).1

private lemma phi_pos {b l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (Y : FS L) (ω : LL L) (y : T2 L)
    (hiso : Isolated b l v Y ω y) (a : Fin 2) : ∀ (n : ℕ) (u u' : Z2), u ∈ box b → u' ∈ box b → u' a = u a + (n : ℤ) →
      cellPos l v a (phi y u) ≤ cellPos l v a (phi y u') := by
  have hcell : ∀ u ∈ box b, cellIdx l v (phi y u) = cellIdx l v y := fun u hu => iso_cell hiso (near_phi y hu)
  have e1 : ez a a = 1 := by simp [ez]
  intro n
  induction n with
  | zero =>
    intro u u' hu hu' h
    have h1 : u' a = u a := by simpa using h
    have h2 : phi y u' a = phi y u a := by simp only [phi, Pi.add_apply, h1]
    unfold cellPos
    rw [hcell u hu, hcell u' hu', h2]
  | succ n ih =>
    intro u u' hu hu' h
    push_cast at h
    have hw : u' - ez a ∈ box b := by
      refine mem_box'.2 fun j => ?_
      have h1 := abs_le.1 (mem_box'.1 hu j)
      have h2 := abs_le.1 (mem_box'.1 hu' j)
      rw [Pi.sub_apply, abs_le]
      by_cases hj : j = a
      · rw [hj] at h1 h2 ⊢
        rw [e1]
        omega
      · have e0 : ez a j = 0 := by simp [ez, hj]
        rw [e0]
        omega
    have e : phi y u' = phi y (u' - ez a) + ee a := by rw [← phi_add, sub_add_cancel]
    have h3 := ih u (u' - ez a) hu hw (by rw [Pi.sub_apply, e1]; omega)
    rcases cell_step l hl hL v a (phi y (u' - ez a)) with h4 | h4
    · rw [e, h4.2]
      omega
    · refine absurd ?_ h4.1
      rw [← e, hcell _ hw, hcell _ hu']

/-- If one site of the cube lies on the side `s`, then a full layer of the cube does. -/
private lemma side_layer {b l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (Y : FS L) (ω : LL L)
    (y : T2 L) (hiso : Isolated b l v Y ω y) (a : Fin 2) (s : Bool) (x : T2 L) (hx : Near b y x)
    (hs : Bh(l,v,a,s,x)) :
    ∃ k : ℤ, |k| ≤ b ∧ ∀ u ∈ box b, u a = k → (Behind l v a (phi y u) ↔ s = true) := by
  obtain ⟨u₀, hu₀, rfl⟩ := hx
  have h0 : u₀ ∈ box b := mem_box'.2 hu₀
  have hs' : Behind l v a (phi y u₀) ↔ s = true := hs
  have hcell : ∀ u ∈ box b, cellIdx l v (phi y u) = cellIdx l v y := fun u hu => iso_cell hiso (near_phi y hu)
  have hmono : ∀ u u' : Z2, u ∈ box b → u' ∈ box b → u a ≤ u' a → Behind l v a (phi y u) → Behind l v a (phi y u') := by
    intro u u' hu hu' h hB
    have h1 := phi_pos hl hL v Y ω y hiso a (u' a - u a).toNat u u' hu hu' (by omega)
    unfold Behind at hB ⊢
    rw [hcell u hu] at hB
    rw [hcell u' hu']
    exact hB.trans_le h1
  have h1 := abs_le.1 (hu₀ a)
  cases s with
  | true =>
    refine ⟨(b : ℤ), by simp, fun u hu hk => ?_⟩
    exact iff_of_true (hmono u₀ u h0 hu (by omega) (hs'.2 rfl)) rfl
  | false =>
    refine ⟨-(b : ℤ), by simp, fun u hu hk => ?_⟩
    refine iff_of_false (fun h => ?_) (by simp)
    exact absurd (hs'.1 (hmono u u₀ hu h0 (by omega) h)) (by simp)

open Classical in
/-- The energy on the free bonds in the cube around `y`. -/
private def cubE (b l : ℕ) (v : T2 L) (ω : LL L) (f : FF L) (y : T2 L) : ℝ :=
  ∑ a, ∑ x, if Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x then ‖f (x + ee a) - f x‖ ^ 2 else 0

private lemma cubE_nonneg (b l : ℕ) (v : T2 L) (ω : LL L) (f : FF L) (y : T2 L) : 0 ≤ cubE b l v ω f y := by
  unfold cubE
  exact sum_nonneg fun a _ => sum_nonneg fun x _ => by sp

end Cube

open Classical in
/-- One cube around an isolated flipped site, and a set `S` that contains a layer of the cube. -/
private lemma one_cube (b : ℕ) (hb : 1 ≤ b) : ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (B : ℝ) (L : ℕ) [NeZero L] (l : ℕ)
    (v : T2 L) (Y : FS L) (ω : LL L) (J M : FF L) (y : T2 L), 8 * b + 4 ≤ L →
      J y = 0 → Isolated b l v Y ω y →
      ∑ x, (if Near b y x then ‖M x - J x‖ ^ 2 else 0) ≤ δ ^ 2 / b * ∑ x, (if Near b y x then ‖J x‖ ^ 2 else 0) +
          B * cubE b l v ω J y →
      ∀ (a : Fin 2) (S : T2 L → Prop) (k : ℤ), |k| ≤ b → (∀ u ∈ box b, u a = k → S (phi y u)) →
      ∑ x, (if Near b y x then ‖M x - J x‖ ^ 2 else 0) ≤
        16 * δ ^ 2 * ∑ x, (if Near b y x then (if S x then ‖J x‖ ^ 2 else 0) else 0) + (C + B) * cubE b l v ω J y := by
  obtain ⟨C₁, hC₁, hlay⟩ := layer_poincare b hb
  have hb0 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨C₁, hC₁, ?_⟩
  intro δ hδ hδ1 B L _ l v Y ω J M y hL hJ hiso hM a S k hk hS
  have h2b : 2 * b < L := by omega
  have hE0 := cubE_nonneg b l v ω J y
  have hbox : boxE' b (fun u => J (phi y u)) ≤ cubE b l v ω J y := by
    unfold boxE' cubE
    refine sum_le_sum fun a' _ => ?_
    have e : ∑ x, (if Near b y x ∧ Near b y (x + ee a') ∧ freeBond l v ω a' x then ‖J (x + ee a') - J x‖ ^ 2 else 0) =
        ∑ x, (if Near b y x then (if Near b y (x + ee a') ∧ freeBond l v ω a' x then ‖J (x + ee a') - J x‖ ^ 2 else 0) else 0) :=
      sum_congr rfl fun x _ => ite_and _ _ _ _
    rw [e, near_sum h2b y fun x => if Near b y (x + ee a') ∧ freeBond l v ω a' x then ‖J (x + ee a') - J x‖ ^ 2 else 0]
    refine sum_le_sum fun u hu => ?_
    by_cases h : u + ez a' ∈ box b ∧ u ≠ 0 ∧ u + ez a' ≠ 0
    · obtain ⟨h1, h2, h3⟩ := h
      have hz : (0 : Z2) ∈ box b := mem_box'.2 fun j => by simp
      have n1 : phi y u ≠ y := fun h => h2 (phi_inj h2b y hu hz (h.trans (phi_zero y).symm))
      have n2 : phi y (u + ez a') ≠ y := fun h => h3 (phi_inj h2b y h1 hz (h.trans (phi_zero y).symm))
      have i1 := hiso _ (near_mono' (by omega) (near_phi y hu))
      have i2 := hiso _ (near_mono' (by omega) (near_phi y h1))
      have hf : freeBond l v ω a' (phi y u) := by
        have f1 := i1.2.2 n1
        have f2 := i2.2.2 n2
        unfold Flipped at f1 f2
        rw [phi_add] at f2 i2
        refine ⟨i1.1.trans i2.1.symm, f1, ?_⟩
        rwa [i2.1, ← i1.1] at f2
      have hnear : Near b y (phi y u + ee a') := by rw [← phi_add]; exact near_phi y h1
      rw [ifL ⟨h1, h2, h3⟩, ifL ⟨hnear, hf⟩, ← phi_add]
    · rw [ifR h]
      sp
  have hJ0 : J (phi y 0) = 0 := by rw [phi_zero]; exact hJ
  rw [near_sum h2b y fun x => ‖J x‖ ^ 2] at hM
  rw [near_sum h2b y fun x => if S x then ‖J x‖ ^ 2 else 0]
  have h2 := hlay (fun u => J (phi y u)) hJ0 a k hk
  have h3 : ∑ u ∈ (box b).filter (fun u => u a = k), ‖J (phi y u)‖ ^ 2 ≤
      ∑ u ∈ box b, (if S (phi y u) then ‖J (phi y u)‖ ^ 2 else 0) := by
    rw [Finset.sum_filter]
    refine sum_le_sum fun u hu => ?_
    by_cases h : u a = k
    · rw [ifL h, ifL (hS u hu h)]
    · rw [ifR h]
      sp
  have h4 : ∑ u ∈ box b, ‖J (phi y u)‖ ^ 2 ≤ 16 * b * ∑ u ∈ box b, (if S (phi y u) then ‖J (phi y u)‖ ^ 2 else 0) +
      C₁ * cubE b l v ω J y :=
    h2.trans (add_le_add (mulL h3 pz) (mulL hbox hC₁.le))
  have h5 : δ ^ 2 / b ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact (pow_le_one₀ hδ.le hδ1).trans hb0
  have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg hC₁.le hE0)
  have h7 := mulL h4 (pz : 0 ≤ δ ^ 2 / (b : ℝ))
  generalize ∑ u ∈ box b, (if S (phi y u) then ‖J (phi y u)‖ ^ 2 else 0) = T at h7 ⊢
  have h8 : δ ^ 2 / (b : ℝ) * (16 * b * T + C₁ * cubE b l v ω J y) =
      16 * δ ^ 2 * T + δ ^ 2 / (b : ℝ) * (C₁ * cubE b l v ω J y) := by
    field_simp
  rw [h8] at h7
  linarith

section Jump

variable {L : ℕ} [NeZero L] (κ : ℝ) (b l : ℕ) (v : T2 L) (Y : FS L) (ω : LL L)

private lemma dirVec_unit (z : Dir) : ‖dirVec z 0‖ ^ 2 + ‖dirVec z 1‖ ^ 2 = 1 := by
  by_cases h : z = 0
  · rw [dirVec, ifL h]
    simp
  · have h1 := EuclideanSpace.norm_sq_eq z
    rw [Fin.sum_univ_two] at h1
    have h2 : 0 < ‖z‖ := norm_pos_iff.2 h
    have h3 : ∀ i, ‖dirVec z i‖ ^ 2 = (‖z‖ ^ 2)⁻¹ * ‖z i‖ ^ 2 := by
      intro i
      rw [dirVec, ifR h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h2.le), mul_pow, inv_pow]
    rw [h3, h3, ← mul_add, ← h1]
    exact inv_mul_cancel₀ (pow_pos h2 2).ne'

private lemma perp_unit (χ : Fin 2 → ℂ) (h : ‖χ 0‖ ^ 2 + ‖χ 1‖ ^ 2 = 1) : ‖perp χ 0‖ ^ 2 + ‖perp χ 1‖ ^ 2 = 1 := by
  change ‖-(starRingEnd ℂ) (χ 1)‖ ^ 2 + ‖(starRingEnd ℂ) (χ 0)‖ ^ 2 = 1
  rw [norm_neg, Complex.norm_conj, Complex.norm_conj, add_comm]
  exact h

private lemma det2_le (χ χ' : Fin 2 → ℂ) (h : ‖χ 0‖ ^ 2 + ‖χ 1‖ ^ 2 = 1) (h' : ‖χ' 0‖ ^ 2 + ‖χ' 1‖ ^ 2 = 1) : ‖det2 χ χ'‖ ≤ 1 := by
  have h1 : ‖det2 χ χ'‖ ≤ ‖χ 0‖ * ‖χ' 1‖ + ‖χ 1‖ * ‖χ' 0‖ := by
    unfold det2
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
  nlinarith [sq_nonneg (‖χ 0‖ - ‖χ' 1‖), sq_nonneg (‖χ 1‖ - ‖χ' 0‖)]

private lemma three_sq {c₁ c₂ c₃ : ℂ} (h₁ : ‖c₁‖ ≤ 1) (h₂ : ‖c₂‖ ≤ 1) (h₃ : ‖c₃‖ ≤ 1) (p q r : ℂ) :
    ‖c₁ * p + c₂ * q + c₃ * r‖ ^ 2 ≤ 3 * ‖p‖ ^ 2 + 3 * ‖q‖ ^ 2 + 3 * ‖r‖ ^ 2 := by
  have h : ∀ {c : ℂ} (_ : ‖c‖ ≤ 1) (z : ℂ), ‖c * z‖ ≤ ‖z‖ := fun hc z => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  have h1 : ‖c₁ * p + c₂ * q + c₃ * r‖ ≤ ‖p‖ + ‖q‖ + ‖r‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (h h₁ p) (h h₂ q))) (h h₃ r))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖p‖ - ‖q‖), sq_nonneg (‖p‖ - ‖r‖), sq_nonneg (‖q‖ - ‖r‖)]

private lemma jump_lin (ω : LL L) (M : FF L →ₗ[ℂ] FF L) (β : FF L) (N : GG L)
    (I I' : T2 L) : jumpOf ω (M β) (fun I => M (N I)) I I' = M (jumpOf ω β N I I') := by
  have e : jumpOf ω β N I I' = det2 (dirVec (ω I).1) (dirVec (ω I').1) • β +
      det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1) • N I + det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)) • N I' := by
    funext x
    simp only [jumpOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [e, map_add, map_add, map_smul, map_smul, map_smul]
  funext x
  simp only [jumpOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma jump_cubE (β : FF L) (N : GG L) (I I' y : T2 L) : cubE b l v ω (jumpOf ω β N I I') y ≤
      3 * cubE b l v ω β y + 3 * cubE b l v ω (N I) y + 3 * cubE b l v ω (N I') y := by
  unfold cubE
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => sum_le_sum fun x _ => ?_
  split_ifs with h
  · have e : jumpOf ω β N I I' (x + ee a) - jumpOf ω β N I I' x =
        det2 (dirVec (ω I).1) (dirVec (ω I').1) * (β (x + ee a) - β x) +
          det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1) * (N I (x + ee a) - N I x) +
          det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)) * (N I' (x + ee a) - N I' x) := by
      unfold jumpOf
      ring
    rw [e]
    have u := dirVec_unit (ω I).1
    have u' := dirVec_unit (ω I').1
    exact three_sq (det2_le _ _ u u') (det2_le _ _ (perp_unit _ u) u') (det2_le _ _ u (perp_unit _ u')) _ _ _
  · simp

private lemma wall_pair {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (a : Fin 2) (s : Bool) (x : T2 L)
    (hs : Bh(l,v,a,s,x)) : wallL l v a x = wL(l,v,x,a,s) ∧
      nxtCell l (wallL l v a x) a = wR(l,v,x,a,s) := by
  cases s with
  | true =>
    have h : wallL l v a x = cellIdx l v x := by
      unfold wallL
      exact ifL (hs.2 rfl)
    rw [h]
    exact ⟨rfl, rfl⟩
  | false =>
    have h : wallL l v a x = prvCell l (cellIdx l v x) a := by
      unfold wallL
      exact ifR fun h => absurd (hs.1 h) (by simp)
    rw [h, nxt_prv l hl hL]
    exact ⟨rfl, rfl⟩

open Classical in
private def wt (a : Fin 2) (I I' : T2 L) : ℝ :=
  if WeakWall κ l v Y ω I I' then 1 / (gapLen l I a : ℝ) ^ 2 else 0

private lemma wt_nonneg (a : Fin 2) (I I' : T2 L) : 0 ≤ wt κ l v Y ω a I I' := by
  unfold wt
  sp

private lemma wt_le (κ : ℝ) {l : ℕ} (hl : 1 ≤ l) (hL : l ≤ L) (v : T2 L) (Y : FS L) (ω : LL L) (a : Fin 2)
    (I I' : T2 L) (hI : (I a).val < L / l) : wt κ l v Y ω a I I' ≤ 1 / (l : ℝ) ^ 2 := by
  have h0 : (0 : ℝ) < l := by exact_mod_cast hl
  have h1 : (l : ℝ) ≤ gapLen l I a := by exact_mod_cast gapLen_ge l hl hL I a hI
  unfold wt
  split_ifs
  · exact one_div_le_one_div_of_le (pow_pos h0 2) (pow_le_pow_left₀ h0.le h1 2)
  · positivity

private lemma calm_of_weak {κ : ℝ} {l : ℕ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 8) (hl : 5 ≤ l) (v : T2 L) (Y : FS L)
    (ω : LL L) (I I' : T2 L) (h : WeakWall κ l v Y ω I I') : Calm l v Y ω I ∧ Calm l v Y ω I' := by
  have h0 : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hk : κ ^ 2 ≤ 1 / 64 := by nlinarith
  have h1 : κ ^ 2 * (l : ℝ) ≤ 1 / 64 * l := mul_le_mul_of_nonneg_right hk (by linarith)
  have h2 : ∀ n : ℕ, (n : ℝ) ≤ κ ^ 2 * (l : ℝ) → 8 * n ≤ l ^ 2 := by
    intro n hn
    have h3 : (8 : ℝ) * n ≤ (l : ℝ) ^ 2 := by nlinarith
    exact_mod_cast h3
  exact ⟨⟨fun z hz => (h.1 z hz).1, h2 _ h.2.1⟩, ⟨fun z hz => (h.1 z hz).2, h2 _ h.2.2.1⟩⟩

open Classical in
/-- The weighted square of `F I I'` at `x` on the side `s` of its cell, for the wall `(I, I')` there. -/
private def side (a : Fin 2) (s : Bool) (F : T2 L → GG L) (x : T2 L) : ℝ :=
  if Bh(l,v,a,s,x) then
    wt κ l v Y ω a wL(l,v,x,a,s) wR(l,v,x,a,s) *
      ‖F wL(l,v,x,a,s) wR(l,v,x,a,s) x‖ ^ 2 else 0

private lemma side_nonneg (a : Fin 2) (s : Bool) (F : T2 L → GG L) (x : T2 L) : 0 ≤ side κ l v Y ω a s F x := by
  unfold side
  split_ifs
  · exact mul_nonneg (wt_nonneg ..) (sq_nonneg _)
  · exact le_rfl

open Classical in
private lemma side_on (κ : ℝ) {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (Y : FS L) (ω : LL L)
    (g : FF L) (N : GG L) (a : Fin 2) (s : Bool) (x : T2 L) (hs : Bh(l,v,a,s,x)) :
    (if WeakWall κ l v Y ω (wallCell l v a x false) (wallCell l v a x true) then
      ‖jumpOf ω g N (wallCell l v a x false) (wallCell l v a x true) x‖ ^ 2 / (gapLen l (wallL l v a x) a : ℝ) ^ 2 else 0) =
      side κ l v Y ω a s (jumpOf ω g N) x := by
  obtain ⟨e1, e2⟩ := wall_pair hl hL v a s x hs
  have w0 : wallCell l v a x false = wL(l,v,x,a,s) := by rw [← e1]; rfl
  have w1 : wallCell l v a x true = wR(l,v,x,a,s) := by rw [← e2]; rfl
  unfold side
  rw [w0, w1, e1, ifL hs]
  unfold wt
  split_ifs <;> ring

private lemma jumpSum_eq (κ : ℝ) {l : ℕ} (hl : 1 ≤ l) (hL : 2 * l ≤ L) (v : T2 L) (Y : FS L) (ω : LL L)
    (g : FF L) (N : GG L) :
    jumpSum κ l v Y ω g N = ∑ a, ∑ s : Bool, ∑ x, side κ l v Y ω a s (jumpOf ω g N) x := by
  unfold jumpSum
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  by_cases h : Behind l v a x
  · have h2 : side κ l v Y ω a false (jumpOf ω g N) x = 0 := by
      unfold side
      exact ifR fun h' => absurd (h'.1 h) (by simp)
    rw [h2, add_zero]
    exact side_on κ hl hL v Y ω g N a true x (iff_of_true h rfl)
  · have h2 : side κ l v Y ω a true (jumpOf ω g N) x = 0 := by
      unfold side
      exact ifR fun h' => h (h'.2 rfl)
    rw [h2, zero_add]
    exact side_on κ hl hL v Y ω g N a false x (iff_of_false h (by simp))

open Classical in
private lemma cubes_bond (h : Fin 2 → T2 L → ℝ) (h0 : ∀ a x, 0 ≤ h a x) : ∑ y, (if Fl(b,l,v,Y,ω,y) then
      ∑ a, ∑ x, (if Near b y x ∧ Near b y (x + ee a) then h a x else 0) else 0) ≤ ∑ a, ∑ x, h a x := by
  have h1 : ∀ y, (if Fl(b,l,v,Y,ω,y) then
      ∑ a, ∑ x, (if Near b y x ∧ Near b y (x + ee a) then h a x else 0) else 0) =
      ∑ a, (if Fl(b,l,v,Y,ω,y) then
        ∑ x, (if Near b y x ∧ Near b y (x + ee a) then h a x else 0) else 0) := by
    intro y
    by_cases h : Fl(b,l,v,Y,ω,y)
    · simp only [ifL h]
    · simp only [ifR h, Finset.sum_const_zero]
  rw [sum_congr rfl fun y _ => h1 y, sum_comm]
  refine sum_le_sum fun a _ => ?_
  exact cubes_sum_le b l v Y ω (h a) (h0 a) (fun y x => Near b y x ∧ Near b y (x + ee a)) fun y x h => h.1

open Classical in
private lemma free_cubes (β : FF L) : ∑ y, (if Fl(b,l,v,Y,ω,y) then cubE b l v ω β y else 0) ≤ freeE l v ω β := by
  refine le_trans (sum_le_sum fun y _ => ?_) (cubes_bond b l v Y ω
    (fun a x => if freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) fun a x => by sp)
  by_cases hP : Fl(b,l,v,Y,ω,y)
  · rw [ifL hP, ifL hP]
    unfold cubE
    refine sum_le_sum fun a _ => sum_le_sum fun x _ => ?_
    by_cases h : Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x
    · rw [ifL h, ifL ⟨h.1, h.2.1⟩, ifL h.2.2]
    · rw [ifR h]
      sp
  · rw [ifR hP, ifR hP]

open Classical in
private lemma raw_cubes (N : GG L) (k : Option (Fin 2 × Bool)) : ∑ y, (if Fl(b,l,v,Y,ω,y) then
      (if Calm l v Y ω (nbr l (cellIdx l v y) k) then cubE b l v ω (N (nbr l (cellIdx l v y) k)) y else 0) else 0) ≤
      rawFree l v Y ω N := by
  have h0 := cubes_bond b l v Y ω (fun a x => if Calm l v Y ω (nbr l (cellIdx l v x) k) ∧ freeBond l v ω a x then
    ‖N (nbr l (cellIdx l v x) k) (x + ee a) - N (nbr l (cellIdx l v x) k) x‖ ^ 2 else 0) fun a x => by sp
  refine (le_trans (sum_le_sum fun y _ => ?_) h0).trans ?_
  · by_cases hP : Fl(b,l,v,Y,ω,y)
    · rw [ifL hP, ifL hP]
      by_cases hc : Calm l v Y ω (nbr l (cellIdx l v y) k)
      · rw [ifL hc]
        unfold cubE
        refine sum_le_sum fun a _ => sum_le_sum fun x _ => ?_
        by_cases h : Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x
        · have e : cellIdx l v x = cellIdx l v y := iso_cell hP.2 h.1
          rw [ifL h, ifL ⟨h.1, h.2.1⟩, e, ifL ⟨hc, h.2.2⟩]
        · rw [ifR h]
          sp
      · rw [ifR hc]
        exact sum_nonneg fun a _ => sum_nonneg fun x _ => by sp
    · rw [ifR hP, ifR hP]
  · unfold rawFree
    refine sum_le_sum fun a _ => sum_le_sum fun x _ => ?_
    exact Finset.single_le_sum (f := fun k => if Calm l v Y ω (nbr l (cellIdx l v x) k) ∧ freeBond l v ω a x then
      ‖N (nbr l (cellIdx l v x) k) (x + ee a) - N (nbr l (cellIdx l v x) k) x‖ ^ 2 else 0)
      (fun k _ => by sp) (mem_univ k)

private lemma rawFree_nonneg (N : GG L) : 0 ≤ rawFree l v Y ω N := by
  unfold rawFree
  exact sum_nonneg fun a _ => sum_nonneg fun x _ => sum_nonneg fun k _ => by sp

open Classical in
private def cubS (β : FF L) (N : GG L) (a : Fin 2) (s : Bool) (y : T2 L) : ℝ :=
  cubE b l v ω β y +
    (if Calm l v Y ω wL(l,v,y,a,s) then cubE b l v ω (N wL(l,v,y,a,s)) y else 0) +
    (if Calm l v Y ω wR(l,v,y,a,s) then cubE b l v ω (N wR(l,v,y,a,s)) y else 0)

private lemma cubS_nonneg (β : FF L) (N : GG L) (a : Fin 2) (s : Bool) (y : T2 L) : 0 ≤ cubS b l v Y ω β N a s y := by
  unfold cubS
  refine add_nonneg (add_nonneg (cubE_nonneg ..) ?_) ?_
  · split_ifs
    · exact cubE_nonneg ..
    · exact le_rfl
  · split_ifs
    · exact cubE_nonneg ..
    · exact le_rfl

open Classical in
private lemma cubS_sum (β : FF L) (N : GG L)
    (a : Fin 2) (s : Bool) : ∑ y, (if Fl(b,l,v,Y,ω,y) then cubS b l v Y ω β N a s y else 0) ≤
      freeE l v ω β + rawFree l v Y ω N + rawFree l v Y ω N := by
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add (free_cubes b l v Y ω β) (raw_cubes b l v Y ω N (kL a s)))
    (raw_cubes b l v Y ω N (kR a s)))
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hP : Fl(b,l,v,Y,ω,y)
  · rw [ifL hP, ifL hP, ifL hP, ifL hP, cubS]
  · rw [ifR hP, ifR hP, ifR hP, ifR hP, add_zero, add_zero]

end Jump

open Classical in
private lemma side_cube (b : ℕ) (hb : 1 ≤ b) : ∃ C : ℝ, 0 < C ∧ ∀ (δ Cb κ : ℝ) (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L)
    (Y : FS L) (ω : LL L) (M : FF L →ₗ[ℂ] FF L) (β : FF L) (N : GG L),
      0 < δ → δ ≤ 1 → 0 ≤ Cb → FlipMap (δ ^ 2) b Cb l v Y ω M → 0 < κ → κ ≤ 1 / 8 → 5 ≤ l → 2 * l ≤ L → 8 * b + 4 ≤ L →
      (∀ y, Flipped l v ω y → β y = 0) → (∀ I y, Flipped l v ω y → N I y = 0) →
      ∀ (a : Fin 2) (s : Bool) (y : T2 L), Flipped l v ω y → Isolated b l v Y ω y →
      ∑ x, (if Near b y x then
          side κ l v Y ω a s (fun I I' x => M (jumpOf ω β N I I') x - jumpOf ω β N I I' x) x else 0) ≤
        16 * δ ^ 2 * ∑ x, (if Near b y x then side κ l v Y ω a s (jumpOf ω β N) x else 0) +
          3 / (l : ℝ) ^ 2 * (C + Cb) * cubS b l v Y ω β N a s y := by
  obtain ⟨C, hC, hone⟩ := one_cube b hb
  refine ⟨C, hC, ?_⟩
  intro δ Cb κ L _ l v Y ω M β N hδ hδ1 hCb hM hκ hκ1 hl hL hbL hβ hN a s y hy hiso
  have hl1 : 1 ≤ l := by omega
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hS0 := cubS_nonneg b l v Y ω β N a s y
  obtain ⟨I, hI⟩ : ∃ I, I = wL(l,v,y,a,s) := ⟨_, rfl⟩
  obtain ⟨I', hI'⟩ : ∃ I', I' = wR(l,v,y,a,s) := ⟨_, rfl⟩
  have hside : ∀ F : T2 L → GG L, ∑ x, (if Near b y x then side κ l v Y ω a s F x else 0) =
      wt κ l v Y ω a I I' * ∑ x, (if Near b y x then (if Bh(l,v,a,s,x) then ‖F I I' x‖ ^ 2 else 0) else 0) := by
    intro F
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : Near b y x
    · rw [ifL h, ifL h]
      unfold side
      rw [iso_cell hiso h, ← hI, ← hI']
      by_cases hs : Bh(l,v,a,s,x)
      · rw [ifL hs, ifL hs]
      · rw [ifR hs, ifR hs, mul_zero]
    · rw [ifR h, ifR h, mul_zero]
  rw [hside, hside]
  have hG0 : 0 ≤ ∑ x, (if Near b y x then (if Bh(l,v,a,s,x) then ‖jumpOf ω β N I I' x‖ ^ 2 else 0) else 0) :=
    sum_nonneg fun x _ => by sp
  have hw0 := wt_nonneg κ l v Y ω a I I'
  have hR : 0 ≤ 3 / (l : ℝ) ^ 2 * (C + Cb) * cubS b l v Y ω β N a s y := mul_nonneg pz hS0
  by_cases hw : WeakWall κ l v Y ω I I'
  swap
  · have e : wt κ l v Y ω a I I' = 0 := by
      unfold wt
      exact ifR hw
    rw [e, zero_mul, zero_mul, mul_zero, zero_add]
    exact hR
  by_cases hex : ∃ x, Near b y x ∧ Bh(l,v,a,s,x)
  swap
  · have e : ∑ x, (if Near b y x then (if Bh(l,v,a,s,x) then
        ‖M (jumpOf ω β N I I') x - jumpOf ω β N I I' x‖ ^ 2 else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h : Near b y x
      · rw [ifL h]
        exact ifR fun h' => hex ⟨x, h, h'⟩
      · rw [ifR h]
    rw [e, mul_zero]
    exact add_nonneg (mul_nonneg pz (mul_nonneg hw0 hG0)) hR
  obtain ⟨x₀, hx₀, hs₀⟩ := hex
  obtain ⟨k, hk, hlayer⟩ := side_layer hl1 hL v Y ω y hiso a s x₀ hx₀ hs₀
  have hJ0 : ∀ z, Flipped l v ω z → jumpOf ω β N I I' z = 0 := by
    intro z hz
    unfold jumpOf
    rw [hβ z hz, hN I z hz, hN I' z hz]
    simp
  have h1 := hone δ hδ hδ1 Cb L l v Y ω (jumpOf ω β N I I') (M (jumpOf ω β N I I')) y hbL (hJ0 y hy) hiso
    (hM.cube _ hJ0 y hy hiso) a (fun x => Bh(l,v,a,s,x)) k hk hlayer
  have h2 : ∑ x, (if Near b y x then (if Bh(l,v,a,s,x) then
      ‖M (jumpOf ω β N I I') x - jumpOf ω β N I I' x‖ ^ 2 else 0) else 0) ≤
      ∑ x, (if Near b y x then ‖M (jumpOf ω β N I I') x - jumpOf ω β N I I' x‖ ^ 2 else 0) := by
    refine sum_le_sum fun x _ => ?_
    split_ifs <;> first | exact le_rfl | positivity
  have h3 := mulL (h2.trans h1) hw0
  have hv : (I a).val < L / l := by
    have h4 := cellIdx_val_lt l hl1 (by omega) v y a
    rw [hI]
    cases s with
    | true => exact h4
    | false => exact (nxt_prv_val_lt l hl1 (by omega) _ a h4).2
  have h5 := wt_le κ hl1 (by omega) v Y ω a I I' hv
  have h6 : cubE b l v ω (jumpOf ω β N I I') y ≤ 3 * cubS b l v Y ω β N a s y := by
    obtain ⟨c1, c2⟩ := calm_of_weak hκ hκ1 hl v Y ω I I' hw
    have h7 := jump_cubE b l v ω β N I I' y
    unfold cubS
    rw [← hI, ← hI', ifL c1, ifL c2]
    linarith
  have h8 : wt κ l v Y ω a I I' * ((C + Cb) * cubE b l v ω (jumpOf ω β N I I') y) ≤
      1 / (l : ℝ) ^ 2 * ((C + Cb) * (3 * cubS b l v Y ω β N a s y)) :=
    mul_le_mul h5 (mulL h6 pz) (mul_nonneg pz (cubE_nonneg ..))
      pz
  have h9 : 1 / (l : ℝ) ^ 2 * ((C + Cb) * (3 * cubS b l v Y ω β N a s y)) =
      3 / (l : ℝ) ^ 2 * (C + Cb) * cubS b l v Y ω β N a s y := by ring
  rw [h9] at h8
  refine h3.trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) h8
  rw [mul_left_comm]
  refine congrArg _ (congrArg _ (sum_congr rfl fun x _ => ?_))
  split_ifs <;> rfl

/-- The energy of the jumps for `M β` and `M N_D` in place of `β` and `N_D`. The map `M` is applied to the jump `J` itself. -/
theorem jump_step (b : ℕ) (hb : 1 ≤ b) : ∃ P : ℝ, 0 < P ∧ ∀ (δ Cb κ : ℝ) (L : ℕ) [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (ω : T2 L → Label (T2 L)) (M : (T2 L → ℂ) →ₗ[ℂ] (T2 L → ℂ)) (β : T2 L → ℂ) (N : T2 L → T2 L → ℂ),
      0 < δ → δ ≤ 1 / 8 → 0 ≤ Cb → FlipMap (δ ^ 2) b Cb l v Y ω M → 0 < κ → κ ≤ 1 / 8 → 5 ≤ l → 2 * l ≤ L → 8 * b + 4 ≤ L →
      (∀ y, Flipped l v ω y → β y = 0) → (∀ I y, Flipped l v ω y → N I y = 0) →
      jumpSum κ l v Y ω (M β) (fun I => M (N I)) ≤ (1 + 33 * δ) * jumpSum κ l v Y ω β N +
        P * (1 + 1 / δ) * (1 + Cb) / (l : ℝ) ^ 2 * (freeE l v ω β + rawFree l v Y ω N) := by
  classical
  obtain ⟨C, hC, hcube⟩ := side_cube b hb
  refine ⟨24 * (1 + C), pz, ?_⟩
  intro δ Cb κ L _ l v Y ω M β N hδ hδ1 hCb hM hκ hκ1 hl hL hbL hβ hN
  have hl1 : 1 ≤ l := by omega
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hE := freeE_nonneg l v ω β
  have hF := rawFree_nonneg l v Y ω N
  have hD : ∀ (a : Fin 2) (s : Bool),
      ∑ x, side κ l v Y ω a s (fun I I' x => M (jumpOf ω β N I I') x - jumpOf ω β N I I' x) x ≤
        16 * δ ^ 2 * ∑ x, side κ l v Y ω a s (jumpOf ω β N) x +
          3 / (l : ℝ) ^ 2 * (C + Cb) * (freeE l v ω β + rawFree l v Y ω N + rawFree l v Y ω N) := by
    intro a s
    refine cubes_total b l v Y ω _ _ (cubS b l v Y ω β N a s) pz pz
      (fun x => side_nonneg ..) (fun x => side_nonneg ..) (fun x hx => ?_)
      (fun y hy hiso => hcube δ Cb κ L l v Y ω M β N hδ (by linarith) hCb hM hκ hκ1 hl hL hbL hβ hN a s y hy hiso)
      (cubS_sum b l v Y ω β N a s)
    by_contra hcon
    refine hx ?_
    have h1 : ∀ J : T2 L → ℂ, M J x - J x = 0 := by
      intro J
      by_contra hne
      obtain ⟨y, h1, h2, h3⟩ := hM.near J x fun h => hne (sub_eq_zero.2 h)
      exact hcon ⟨y, h1, h2, near_mono' (by omega) h3⟩
    unfold side
    simp only [h1]
    simp
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (1 + 1 / δ) *
      (3 / (l : ℝ) ^ 2 * (C + Cb) * (freeE l v ω β + rawFree l v Y ω N + rawFree l v Y ω N)) := ⟨_, rfl⟩
  have hS : ∀ (a : Fin 2) (s : Bool), ∑ x, side κ l v Y ω a s (jumpOf ω (M β) fun I => M (N I)) x ≤
      (1 + 33 * δ) * ∑ x, side κ l v Y ω a s (jumpOf ω β N) x + K := by
    intro a s
    have h1 : ∑ x, side κ l v Y ω a s (jumpOf ω (M β) fun I => M (N I)) x ≤
        (1 + δ) * ∑ x, side κ l v Y ω a s (jumpOf ω β N) x + (1 + 1 / δ) *
          ∑ x, side κ l v Y ω a s (fun I I' x => M (jumpOf ω β N I I') x - jumpOf ω β N I I' x) x := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      unfold side
      split_ifs
      · rw [jump_lin]
        have h2 := mulL (sq_split δ hδ
          (M (jumpOf ω β N wL(l,v,x,a,s) wR(l,v,x,a,s)) x)
          (jumpOf ω β N wL(l,v,x,a,s) wR(l,v,x,a,s) x))
          (wt_nonneg κ l v Y ω a wL(l,v,x,a,s) wR(l,v,x,a,s))
        refine h2.trans (le_of_eq ?_)
        ring
      · simp
    have h2 := mulL (hD a s) (pz : 0 ≤ 1 + 1 / δ)
    have h3 : (1 + 1 / δ) * (16 * δ ^ 2) = 16 * δ ^ 2 + 16 * δ := by field_simp
    have h4 : 0 ≤ ∑ x, side κ l v Y ω a s (jumpOf ω β N) x := sum_nonneg fun x _ => side_nonneg ..
    have h5 : (1 + δ + (1 + 1 / δ) * (16 * δ ^ 2)) * ∑ x, side κ l v Y ω a s (jumpOf ω β N) x ≤
        (1 + 33 * δ) * ∑ x, side κ l v Y ω a s (jumpOf ω β N) x :=
      mul_le_mul_of_nonneg_right (by rw [h3]; nlinarith) h4
    rw [mul_add, ← hK] at h2
    linarith
  rw [jumpSum_eq κ hl1 hL, jumpSum_eq κ hl1 hL]
  refine (sum_le_sum fun a _ => sum_le_sum fun s _ => hS a s).trans ?_
  simp only [sum_add_distrib, ← mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  have h1 : C + Cb ≤ (1 + C) * (1 + Cb) := by nlinarith [mul_nonneg hC.le hCb]
  have h2 : (C + Cb) * (freeE l v ω β + rawFree l v Y ω N + rawFree l v Y ω N) ≤
      ((1 + C) * (1 + Cb)) * (2 * (freeE l v ω β + rawFree l v Y ω N)) :=
    mul_le_mul h1 (by linarith) (by linarith) pz
  have h3 := mulL h2 (pz : 0 ≤ 12 * ((1 + 1 / δ) / (l : ℝ) ^ 2))
  rw [hK]
  push_cast
  refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
  · ring
  · ring

end HubbardPlane
