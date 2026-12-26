-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HubbardPlane.Jump.TwoCells
public import HubbardTexture.Angle.MeanAbs
public import HubbardPlane.Jump.ZeroMean
public import HubbardPlane.Jump.Geometry

/-! # The identity (E.1) for one pair of sites, and the average of `m` over a cell -/

@[expose] public section

noncomputable section

namespace HubbardPlane

open HubbardDoping.Spin HubbardDoping.Body HubbardTexture

variable {L : ℕ} [NeZero L]

/-! ### The error terms as sums over sites -/

section Densities

variable (κ : ℝ) (l M : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (ω : T2 L → Label (T2 L))

open Classical in
/-- The term of `errPair` for the site `x`. -/
def pairAt (x : T2 L) : ℝ :=
  ∑ x', if cellIdx l v x = cellIdx l v x' ∧ Near (2 * l) x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x' then
    ‖amplAt l v Y g ω x' - amplAt l v Y g ω x‖ ^ 2 else 0

open Classical in
/-- The term of `errNoise` for the site `x`. -/
def noiseAt (x : T2 L) : ℝ :=
  ∑ x', if cellIdx l v x = cellIdx l v x' ∧ Near (2 * l) x x' ∧ ¬Flipped l v ω x ∧ ¬Flipped l v ω x' then
    ∑ I ∈ {cellIdx l v x, nxtCell l (cellIdx l v x) a, prvCell l (cellIdx l v x) a},
      (if Calm l v Y ω I then ‖nAmp l v Y g ω I x' - nAmp l v Y g ω I x‖ ^ 2 else 0) else 0

open Classical in
/-- The term of `errSing` for the site `s`. -/
def singAt (s : T2 L) : ℝ :=
  if LineOK κ l v Y ω a M s then
    ‖singR l v Y g ω s (sh a M s) (s - ee a)‖ ^ 2 + ‖singR l v Y g ω s (sh a M s) (sh a M s + ee a)‖ ^ 2 else 0

open Classical in
/-- The term of `errDip` for the site `s`. -/
def dipAt (s : T2 L) : ℝ :=
  if ¬Flipped l v ω s ∧ cellIdx l v (s + ee a) = cellIdx l v s ∧ cellIdx l v (s - ee a) = cellIdx l v s ∧
      ¬Flipped l v ω (s + ee a) ∧ ¬Flipped l v ω (s - ee a) then ‖dipM l v Y g ω a s‖ ^ 2 else 0

open Classical in
/-- The term of `errCross` for the site `s`. -/
def crossAt (s : T2 L) : ℝ :=
  if LineOK κ l v Y ω a M s then
    ‖amplAt l v Y g (addFlip l v ω (sh a M s)) (sh a M s - ee a) -
      cellPhase l v ω s (sh a M s) * amplAt l v Y g (addFlip l v ω (sh a M s)) (s - ee a)‖ ^ 2 +
    ‖amplAt l v Y g (addFlip l v ω s) (sh a M s + ee a) -
      cellPhase l v ω s (sh a M s) * amplAt l v Y g (addFlip l v ω s) (s + ee a)‖ ^ 2 else 0

open Classical in
/-- The term of `errMean` for the site `s`. -/
def meanAt (s : T2 L) : ℝ :=
  if ¬Flipped l v ω s ∧ Quiet κ l v Y ω (cellIdx l v s) ∧ ¬Flipped l v ω (s - ee a) ∧
      cellIdx l v (s - ee a) = cellIdx l v s then
    ∑ y, (if cellIdx l v y = cellIdx l v s ∧ ¬Flipped l v ω y ∧ y ≠ s then
      ‖amplAt l v Y g (addFlip l v ω s) (s - ee a) - amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0) else 0

open Classical in
/-- The term of `errSelf` for the site `s`. -/
def selfAt (s : T2 L) : ℝ :=
  if ¬Flipped l v ω s then ‖amplAt l v Y g (addFlip l v ω s) (s - ee a)‖ ^ 2 else 0

open Classical in
/-- The term of `errWeight` for the site `s`. -/
def weightAt (s : T2 L) : ℝ :=
  if ¬Flipped l v ω s ∧ Quiet κ l v Y ω (cellIdx l v s) then
    ∑ y, (if cellIdx l v y = cellIdx l v s ∧ y ≠ s then ‖amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 else 0) else 0

end Densities

lemma ite_nonneg' {P : Prop} {hP : Decidable P} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ if P then x else 0 := by
  split_ifs
  · exact hx
  · exact le_rfl

section DensNonneg

variable {κ : ℝ} {l M : ℕ} {v : T2 L} {Y : Finset (T2 L)} {g : T2 L → Cfg (T2 L) → ℂ} {a : Fin 2} {ω : T2 L → Label (T2 L)}

lemma pairAt_nonneg (x : T2 L) : 0 ≤ pairAt l v Y g ω x :=
  Finset.sum_nonneg fun _ _ => ite_nonneg' (sq_nonneg _)

lemma noiseAt_nonneg (x : T2 L) : 0 ≤ noiseAt l v Y g a ω x :=
  Finset.sum_nonneg fun _ _ => ite_nonneg' (Finset.sum_nonneg fun _ _ => ite_nonneg' (sq_nonneg _))

lemma singAt_nonneg (x : T2 L) : 0 ≤ singAt κ l M v Y g a ω x :=
  ite_nonneg' (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma dipAt_nonneg (x : T2 L) : 0 ≤ dipAt l v Y g a ω x := ite_nonneg' (sq_nonneg _)

lemma crossAt_nonneg (x : T2 L) : 0 ≤ crossAt κ l M v Y g a ω x :=
  ite_nonneg' (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma meanAt_nonneg (x : T2 L) : 0 ≤ meanAt κ l v Y g a ω x :=
  ite_nonneg' (Finset.sum_nonneg fun _ _ => ite_nonneg' (sq_nonneg _))

lemma selfAt_nonneg (x : T2 L) : 0 ≤ selfAt l v Y g a ω x := ite_nonneg' (sq_nonneg _)

lemma weightAt_nonneg (x : T2 L) : 0 ≤ weightAt κ l v Y g ω x :=
  ite_nonneg' (Finset.sum_nonneg fun _ _ => ite_nonneg' (sq_nonneg _))

end DensNonneg

/-! ### Steps on a line -/

lemma sh_zero (a : Fin 2) (x : T2 L) : sh a 0 x = x := by simp [sh]

lemma sh_sh (a : Fin 2) (i j : ℕ) (x : T2 L) : sh a i (sh a j x) = sh a (j + i) x := by
  simp only [sh, add_assoc, ← Pi.single_add]
  push_cast
  rfl

lemma sh_add_ee (a : Fin 2) (i : ℕ) (x : T2 L) : sh a i x + ee a = sh a (i + 1) x := by
  simp only [sh, ee, add_assoc, ← Pi.single_add]
  push_cast
  rfl

lemma sh_sub_ee (a : Fin 2) (i : ℕ) (x : T2 L) : sh a (i + 1) x - ee a = sh a i x := by
  rw [← sh_add_ee, add_sub_cancel_right]

/-! ### One pair of sites -/

lemma wallPhase_norm' (χ χ' : Fin 2 → ℂ) : ‖wallPhase χ χ'‖ = 1 := by
  by_cases h : ip χ χ' = 0
  · simp [wallPhase, h]
  · have hn : ‖ip χ χ'‖ ≠ 0 := norm_ne_zero_iff.mpr h
    simp [wallPhase, h, norm_div, hn]

private lemma five_sq (x1 x2 x3 x4 x5 : ℂ) : ‖x1 + x2 + x3 + x4 + x5‖ ^ 2 ≤
    5 * (‖x1‖ ^ 2 + ‖x2‖ ^ 2 + ‖x3‖ ^ 2 + ‖x4‖ ^ 2 + ‖x5‖ ^ 2) := by
  have h := norm_add_le (x1 + x2 + x3 + x4) x5
  have h1 := norm_add_le (x1 + x2 + x3) x4
  have h2 := norm_add_le (x1 + x2) x3
  have h3 := norm_add_le x1 x2
  have h0 : ‖x1 + x2 + x3 + x4 + x5‖ ≤ ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ + ‖x5‖ := by linarith
  have h5 : ‖x1 + x2 + x3 + x4 + x5‖ ^ 2 ≤ (‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ + ‖x5‖) ^ 2 := by gcongr
  nlinarith [sq_nonneg (‖x1‖ - ‖x2‖), sq_nonneg (‖x1‖ - ‖x3‖), sq_nonneg (‖x1‖ - ‖x4‖), sq_nonneg (‖x1‖ - ‖x5‖),
    sq_nonneg (‖x2‖ - ‖x3‖), sq_nonneg (‖x2‖ - ‖x4‖), sq_nonneg (‖x2‖ - ‖x5‖), sq_nonneg (‖x3‖ - ‖x4‖),
    sq_nonneg (‖x3‖ - ‖x5‖), sq_nonneg (‖x4‖ - ‖x5‖)]

private lemma small_mul {u x : ℂ} (hu : ‖u‖ ≤ 1) : ‖u * x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have : ‖u * x‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hu
  gcongr

private lemma half_sq (x : ℂ) : ‖x / 2‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [norm_div, div_pow]
  have : ‖(2 : ℂ)‖ ^ 2 = 4 := by norm_num
  rw [this]
  nlinarith [sq_nonneg ‖x‖]

/-- The change of the jump amplitude between two positions of the hole, for a small angle. -/
lemma jump_diff (κ : ℝ) (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L))
    (I I' x z : T2 L) (ha : cellAngle ω I I' ≤ κ ^ 2) :
    ‖jumpAmp l v Y g ω I I' x - jumpAmp l v Y g ω I I' z‖ ^ 2 ≤
      3 * (κ ^ 2 * ‖amplAt l v Y g ω z - amplAt l v Y g ω x‖ ^ 2 +
        (‖nAmp l v Y g ω I z - nAmp l v Y g ω I x‖ ^ 2 + ‖nAmp l v Y g ω I' z - nAmp l v Y g ω I' x‖ ^ 2)) := by
  obtain ⟨h0, h1, h2⟩ := det2_norm (ω I).1 (ω I').1
  have e : jumpAmp l v Y g ω I I' x - jumpAmp l v Y g ω I I' z =
      -(det2 (dirVec (ω I).1) (dirVec (ω I').1) * (amplAt l v Y g ω z - amplAt l v Y g ω x)) +
      -(det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1) * (nAmp l v Y g ω I z - nAmp l v Y g ω I x)) +
      -(det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)) * (nAmp l v Y g ω I' z - nAmp l v Y g ω I' x)) := by
    unfold jumpAmp
    ring
  have three : ∀ a b c : ℂ, ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
    intro a b c
    have h : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h' : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]
  rw [e]
  refine (three _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [norm_neg, norm_neg, norm_neg, add_assoc]
  refine add_le_add ?_ (add_le_add (small_mul h1) (small_mul h2))
  rw [norm_mul, mul_pow, h0]
  exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)

/-- **The identity (E.1) for one pair of sites**, on the side of the first cell. -/
lemma site_first (l M : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2)
    (ω : T2 L → Label (T2 L)) (x s : T2 L) (I I' : T2 L) (hs : cellIdx l v s = I) (hs' : cellIdx l v (sh a M s) = I') :
    ‖jumpAmp l v Y g ω I I' x +
        det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1) * meanM l v Y g ω a s +
        det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)) * star (wallPhase (dirVec (ω I).1) (dirVec (ω I').1)) *
          meanM l v Y g ω a (sh a M s)‖ ^ 2 ≤
      5 * (‖jumpAmp l v Y g ω I I' x - jumpAmp l v Y g ω I I' (s - ee a)‖ ^ 2 +
        ‖singR l v Y g ω s (sh a M s) (s - ee a)‖ ^ 2 + ‖dipM l v Y g ω a s‖ ^ 2 + ‖dipM l v Y g ω a (sh a M s)‖ ^ 2 +
        ‖amplAt l v Y g (addFlip l v ω (sh a M s)) (sh a M s - ee a) -
          wallPhase (dirVec (ω I).1) (dirVec (ω I').1) * amplAt l v Y g (addFlip l v ω (sh a M s)) (s - ee a)‖ ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := det2_norm (ω I).1 (ω I').1
  have hp := wallPhase_norm' (dirVec (ω I).1) (dirVec (ω I').1)
  simp only [singR, hs, hs']
  set c1 := det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1)
  set c2 := det2 (dirVec (ω I).1) (perp (dirVec (ω I').1))
  set w := wallPhase (dirVec (ω I).1) (dirVec (ω I').1)
  have hw : star w * w = 1 := by
    have := Complex.mul_conj w
    rw [mul_comm, Complex.star_def, this, Complex.normSq_eq_norm_sq, hp]
    norm_num
  have hc2 : ‖c2 * star w‖ ≤ 1 := by
    rw [norm_mul, norm_star, hp, mul_one]; exact h2
  set b1 := amplAt l v Y g (addFlip l v ω s) (s - ee a)
  set b2 := amplAt l v Y g (addFlip l v ω (sh a M s)) (s - ee a)
  set d2 := amplAt l v Y g (addFlip l v ω (sh a M s)) (sh a M s - ee a)
  set z := jumpAmp l v Y g ω I I' (s - ee a)
  have hm : meanM l v Y g ω a s = b1 + dipM l v Y g ω a s / 2 := by
    simp only [meanM, dipM, b1]; ring
  have hm' : meanM l v Y g ω a (sh a M s) = d2 + dipM l v Y g ω a (sh a M s) / 2 := by
    simp only [meanM, dipM, d2]; ring
  have hid : jumpAmp l v Y g ω I I' x + c1 * meanM l v Y g ω a s + c2 * star w * meanM l v Y g ω a (sh a M s) =
      (jumpAmp l v Y g ω I I' x - z) + (z + c1 * b1 + c2 * b2) + c1 * (dipM l v Y g ω a s / 2) +
        c2 * star w * (dipM l v Y g ω a (sh a M s) / 2) + c2 * star w * (d2 - w * b2) := by
    rw [hm, hm']
    linear_combination (c2 * b2) * hw
  rw [hid]
  refine (five_sq _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl le_rfl) ?_) ?_) (small_mul hc2)
  · exact (small_mul h1).trans (half_sq _)
  · exact (small_mul hc2).trans (half_sq _)

/-- **The identity (E.1) for one pair of sites**, on the side of the second cell. -/
lemma site_second (l M : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2)
    (ω : T2 L → Label (T2 L)) (x s : T2 L) (I I' : T2 L) (hs : cellIdx l v s = I) (hs' : cellIdx l v (sh a M s) = I') :
    ‖jumpAmp l v Y g ω I I' x +
        det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1) * wallPhase (dirVec (ω I).1) (dirVec (ω I').1) *
          meanM l v Y g ω a s +
        det2 (dirVec (ω I).1) (perp (dirVec (ω I').1)) * meanM l v Y g ω a (sh a M s)‖ ^ 2 ≤
      5 * (‖jumpAmp l v Y g ω I I' x - jumpAmp l v Y g ω I I' (sh a M s + ee a)‖ ^ 2 +
        ‖singR l v Y g ω s (sh a M s) (sh a M s + ee a)‖ ^ 2 + ‖dipM l v Y g ω a s‖ ^ 2 +
        ‖dipM l v Y g ω a (sh a M s)‖ ^ 2 +
        ‖amplAt l v Y g (addFlip l v ω s) (sh a M s + ee a) -
          wallPhase (dirVec (ω I).1) (dirVec (ω I').1) * amplAt l v Y g (addFlip l v ω s) (s + ee a)‖ ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := det2_norm (ω I).1 (ω I').1
  have hp := wallPhase_norm' (dirVec (ω I).1) (dirVec (ω I').1)
  simp only [singR, hs, hs']
  set c1 := det2 (perp (dirVec (ω I).1)) (dirVec (ω I').1)
  set c2 := det2 (dirVec (ω I).1) (perp (dirVec (ω I').1))
  set w := wallPhase (dirVec (ω I).1) (dirVec (ω I').1)
  have hc1 : ‖c1 * w‖ ≤ 1 := by
    rw [norm_mul, hp, mul_one]; exact h1
  set b1 := amplAt l v Y g (addFlip l v ω s) (sh a M s + ee a)
  set b2 := amplAt l v Y g (addFlip l v ω (sh a M s)) (sh a M s + ee a)
  set d1 := amplAt l v Y g (addFlip l v ω s) (s + ee a)
  set z := jumpAmp l v Y g ω I I' (sh a M s + ee a)
  have hm : meanM l v Y g ω a s = d1 - dipM l v Y g ω a s / 2 := by
    simp only [meanM, dipM, d1]; ring
  have hm' : meanM l v Y g ω a (sh a M s) = b2 - dipM l v Y g ω a (sh a M s) / 2 := by
    simp only [meanM, dipM, b2]; ring
  have hid : jumpAmp l v Y g ω I I' x + c1 * w * meanM l v Y g ω a s + c2 * meanM l v Y g ω a (sh a M s) =
      (jumpAmp l v Y g ω I I' x - z) + (z + c1 * b1 + c2 * b2) + -(c1 * w) * (dipM l v Y g ω a s / 2) +
        -c2 * (dipM l v Y g ω a (sh a M s) / 2) + -c1 * (b1 - w * d1) := by
    rw [hm, hm']
    ring
  rw [hid]
  refine (five_sq _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl le_rfl) ?_) ?_) (small_mul (by rwa [norm_neg]))
  · exact (small_mul (by rwa [norm_neg])).trans (half_sq _)
  · exact (small_mul (by rwa [norm_neg])).trans (half_sq _)

/-! ### The average of `m` over a cell -/

/-- The amplitude vanishes if the hole is at a flipped site. -/
lemma amplAt_flipped (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (x : T2 L)
    (hx : Flipped l v ω x) : amplAt l v Y g ω x = 0 := by
  unfold amplAt ampl
  refine Finset.sum_eq_zero fun σ _ => ?_
  have h : cellVec (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x)) (ω (cellIdx l v x)) σ = 0 := by
    have hn : ¬(ω (cellIdx l v x)).2 ⊆ cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) := by
      intro hs
      have := hs hx
      simp [cellSites] at this
    simp [cellVec, hn]
  rw [Finset.prod_eq_zero (Finset.mem_univ (cellIdx l v x)) h, map_zero, zero_mul]

/-- The uncertainty vanishes if the hole is at a flipped site. -/
lemma nAmp_flipped (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L)) (I x : T2 L)
    (hx : Flipped l v ω x) : nAmp l v Y g ω I x = 0 := by
  unfold nAmp
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hn : ¬(ω (cellIdx l v x)).2 ⊆ cellSites (cellIdx l v) (insert x Y) (cellIdx l v x) := by
    intro hs
    have := hs hx
    simp [cellSites] at this
  have hc : cellVec (cellSites (cellIdx l v) (insert x Y) (cellIdx l v x)) (ω (cellIdx l v x)) = 0 := by
    simp [cellVec, hn]
  by_cases hI : I = cellIdx l v x
  · rw [hI]
    simp [lowVec, hc]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun h => hI h.symm, Finset.mem_univ (cellIdx l v x)⟩) (congrFun hc σ)]
    simp

/-- The jump amplitude vanishes if the hole is at a flipped site. -/
lemma jumpAmp_flipped (l : ℕ) (v : T2 L) (Y : Finset (T2 L)) (g : T2 L → Cfg (T2 L) → ℂ) (ω : T2 L → Label (T2 L))
    (I I' x : T2 L) (hx : Flipped l v ω x) : jumpAmp l v Y g ω I I' x = 0 := by
  unfold jumpAmp
  rw [amplAt_flipped l v Y g ω x hx, nAmp_flipped l v Y g ω I x hx, nAmp_flipped l v Y g ω I' x hx]
  ring

lemma flipped_addFlip_self (l : ℕ) (v : T2 L) (ω : T2 L → Label (T2 L)) (y : T2 L) : Flipped l v (addFlip l v ω y) y := by
  simp [Flipped, addFlip]

private lemma avg_sq (T : Finset (T2 L)) (h : T2 L → ℂ) :
    ‖(∑ s ∈ T, h s) / (T.card : ℂ)‖ ^ 2 ≤ 1 / (T.card : ℝ) * ∑ s ∈ T, ‖h s‖ ^ 2 := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  have hc : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.2 hT
  have h1 : ‖∑ s ∈ T, h s‖ ^ 2 ≤ T.card * ∑ s ∈ T, ‖h s‖ ^ 2 := by
    calc ‖∑ s ∈ T, h s‖ ^ 2 ≤ (∑ s ∈ T, ‖h s‖) ^ 2 := by gcongr; exact norm_sum_le _ _
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  rw [norm_div, div_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine h1.trans (le_of_eq ?_)
  field_simp

open Classical in
/-- **The average of `m` over almost all sites of a cell** is small (the estimate of `ϱ₅`). -/
lemma cell_mean (κ : ℝ) (l : ℕ) (hl : 5 ≤ l) (hL : l ≤ L) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 4) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (a : Fin 2) (ω : T2 L → Label (T2 L)) (J x₀ : T2 L) (hx₀ : cellIdx l v x₀ = J)
    (hQ : Quiet κ l v Y ω J) (T : Finset (T2 L))
    (hT : ∀ s ∈ T, cellIdx l v s = J ∧ ¬Flipped l v ω s ∧ cellIdx l v (s + ee a) = J ∧ cellIdx l v (s - ee a) = J ∧
      ¬Flipped l v ω (s + ee a) ∧ ¬Flipped l v ω (s - ee a))
    (ε : ℝ) (hε : ε ≤ 1 / 4) (hc : (1 - ε) * (fullCell l v J).card ≤ T.card) :
    ‖(∑ s ∈ T, meanM l v Y g ω a s) / (T.card : ℂ)‖ ^ 2 ≤
      64 / ((fullCell l v J).card : ℝ) ^ 2 * ∑ s ∈ fullCell l v J, meanAt κ l v Y g a ω s +
      64 / ((fullCell l v J).card : ℝ) ^ 3 * ∑ s ∈ fullCell l v J, selfAt l v Y g a ω s +
      64 * ε / ((fullCell l v J).card : ℝ) ^ 2 * ∑ s ∈ fullCell l v J, weightAt κ l v Y g ω s +
      1 / (T.card : ℝ) * ∑ s ∈ fullCell l v J, dipAt l v Y g a ω s := by
  subst hx₀
  set J := cellIdx l v x₀ with hJ
  set n := (fullCell l v J).card with hn
  have hn3 : l ^ 2 ≤ n := (card_fullCell l (by omega) hL v x₀).1
  have hl3 : 25 ≤ l ^ 2 := by
    calc 25 = 5 ^ 2 := by norm_num
      _ ≤ l ^ 2 := by gcongr
  have hn1 : 1 ≤ n := by omega
  set U := (fullCell l v J).filter fun s => ¬Flipped l v ω s with hU
  have hmemD : ∀ s, s ∈ fullCell l v J ↔ cellIdx l v s = J := fun s => by simp [fullCell]
  have hmemU : ∀ s, s ∈ U ↔ cellIdx l v s = J ∧ ¬Flipped l v ω s := fun s => by simp [hU, hmemD]
  have hTU : T ⊆ U := fun s hs => (hmemU s).2 ⟨(hT s hs).1, (hT s hs).2.1⟩
  have hTD : T ⊆ fullCell l v J := fun s hs => (hmemD s).2 (hT s hs).1
  have hB : 2 * (ω J).2.card + 2 ≤ n := by
    have h1 := hQ.2
    have h3 : (5 : ℝ) ≤ l := by exact_mod_cast hl
    have h2 : ((ω J).2.card : ℝ) ≤ (l : ℝ) / 16 := by
      refine h1.trans ?_
      have : κ ^ 2 ≤ (1 / 4) ^ 2 := by gcongr
      nlinarith
    have h4 : (l : ℝ) ^ 2 ≤ n := by exact_mod_cast hn3
    have h5 : (2 * (ω J).2.card + 2 : ℝ) ≤ n := by nlinarith
    exact_mod_cast h5
  have h0 : ∀ y ∈ U, ∑ s ∈ U, amplAt l v Y g (addFlip l v ω s) y = 0 := by
    intro y hy
    have hyJ := ((hmemU y).1 hy).1
    have hz := zero_mean l v Y g ω y (by rw [hyJ]; exact hQ.1) (by rw [hyJ]; exact hB)
    rw [hyJ, ← Finset.sum_filter] at hz
    refine (Finset.sum_congr ?_ fun _ _ => rfl).trans hz
    ext s
    simp [hmemU]
  have hd : ∀ s ∈ U, amplAt l v Y g (addFlip l v ω s) s = 0 := fun s _ =>
    amplAt_flipped l v Y g _ s (flipped_addFlip_self l v ω s)
  have hmain := mean_abs U T hTU n (Finset.card_filter_le _ _) hn1 ε hε hc
    (fun s y => amplAt l v Y g (addFlip l v ω s) y) (fun s => amplAt l v Y g (addFlip l v ω s) (s - ee a)) h0 hd
  have hε0 : 0 ≤ ε := by
    have h1 : (T.card : ℝ) ≤ n := by exact_mod_cast Finset.card_le_card hTD
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  -- the three sums
  have s1 : ∑ s ∈ T, ∑ y ∈ U.erase s, ‖amplAt l v Y g (addFlip l v ω s) (s - ee a) - amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 ≤
      ∑ s ∈ fullCell l v J, meanAt κ l v Y g a ω s := by
    refine (Finset.sum_le_sum fun s hs => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hTD fun s _ _ => meanAt_nonneg s)
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hT s hs
    unfold meanAt
    rw [p1, ite_eq_left ⟨p2, hQ, p6, p4⟩, ← Finset.sum_filter]
    refine le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)
    ext y
    simp only [Finset.mem_erase, hmemU, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have s2 : ∑ s ∈ T, ‖amplAt l v Y g (addFlip l v ω s) (s - ee a)‖ ^ 2 ≤ ∑ s ∈ fullCell l v J, selfAt l v Y g a ω s := by
    refine (Finset.sum_le_sum fun s hs => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hTD fun s _ _ => selfAt_nonneg s)
    unfold selfAt
    rw [ite_eq_left (hT s hs).2.1]
  have s3 : ∑ s ∈ U, ∑ y ∈ U.erase s, ‖amplAt l v Y g (addFlip l v ω s) y‖ ^ 2 ≤
      ∑ s ∈ fullCell l v J, weightAt κ l v Y g ω s := by
    refine (Finset.sum_le_sum fun s hs => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => weightAt_nonneg s)
    obtain ⟨p1, p2⟩ := (hmemU s).1 hs
    unfold weightAt
    rw [p1, ite_eq_left ⟨p2, hQ⟩, ← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => sq_nonneg _
    rw [Finset.mem_erase, hmemU] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hy.2.1, hy.1⟩
  have s4 : ∑ s ∈ T, ‖dipM l v Y g ω a s / 2‖ ^ 2 ≤ 1 / 4 * ∑ s ∈ fullCell l v J, dipAt l v Y g a ω s := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun s hs => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hTD fun s _ _ => mul_nonneg (by norm_num) (dipAt_nonneg s))
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hT s hs
    unfold dipAt
    rw [p1, ite_eq_left ⟨p2, p3, p4, p5, p6⟩, norm_div, div_pow]
    refine le_of_eq ?_
    norm_num
    ring
  -- `m` is the amplitude next to the flipped spin plus half of the dipole
  have hsplit : (∑ s ∈ T, meanM l v Y g ω a s) / (T.card : ℂ) =
      (∑ s ∈ T, amplAt l v Y g (addFlip l v ω s) (s - ee a)) / (T.card : ℂ) +
        (∑ s ∈ T, dipM l v Y g ω a s / 2) / (T.card : ℂ) := by
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [meanM, dipM]
    ring
  have htwo : ∀ p q : ℂ, ‖p + q‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
    intro p q
    have h1 := norm_add_le p q
    have h2 : ‖p + q‖ ^ 2 ≤ (‖p‖ + ‖q‖) ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖p‖ - ‖q‖)]
  have hdip := (avg_sq T fun s => dipM l v Y g ω a s / 2).trans
    (mul_le_mul_of_nonneg_left s4 (show (0 : ℝ) ≤ 1 / (T.card : ℝ) by positivity))
  have m1 := mul_le_mul_of_nonneg_left s1 (show (0 : ℝ) ≤ 32 / (n : ℝ) ^ 2 by positivity)
  have m2 := mul_le_mul_of_nonneg_left s2 (show (0 : ℝ) ≤ 32 / (n : ℝ) ^ 3 by positivity)
  have m3 := mul_le_mul_of_nonneg_left s3 (show (0 : ℝ) ≤ 32 * ε / (n : ℝ) ^ 2 by positivity)
  have hdn : 0 ≤ 1 / (T.card : ℝ) * ∑ s ∈ fullCell l v J, dipAt l v Y g a ω s :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => dipAt_nonneg s)
  rw [hsplit]
  refine (htwo _ _).trans ?_
  have e1 : 64 / (n : ℝ) ^ 2 = 2 * (32 / (n : ℝ) ^ 2) := by ring
  have e2 : 64 / (n : ℝ) ^ 3 = 2 * (32 / (n : ℝ) ^ 3) := by ring
  have e3 : 64 * ε / (n : ℝ) ^ 2 = 2 * (32 * ε / (n : ℝ) ^ 2) := by ring
  rw [e1, e2, e3]
  linarith [hmain, hdip, m1, m2, m3, hdn]

end HubbardPlane
