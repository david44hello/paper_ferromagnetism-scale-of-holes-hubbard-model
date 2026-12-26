-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Nat.Notation

/-! # The checker of the certificate

Everything here is a computation with natural numbers. Let `O = 2³²`. A *node* is a radius `r = n / 2¹⁶` together with
`y`, the integer part of `O |ξ(r)| / r`. Squared radii are `a / O` with `a = n²`, and `k = κ² / O` for `|K| = κ / 2¹⁶`.
The functions return an upper bound of an integral of `phi`, in units of `1 / (32000 O⁵)`, and the number `big` if a
condition fails. A certificate is a list of columns `a ≤ |p| < b`. The values of `|p + K|` in a column are covered by
rectangles and by *zones* along the boundary, where only the maximum of `phi` is used.

The kernel evaluates these functions. So the operations are those that it computes with big numbers directly. -/

@[expose] public section

namespace HubbardFerro.Cert3D.Cert

local infixl:65 (priority := high) " + " => Nat.add
local infixl:65 (priority := high) " - " => Nat.sub
local infixl:70 (priority := high) " * " => Nat.mul
local infixl:70 (priority := high) " / " => Nat.div
local infixl:70 (priority := high) " % " => Nat.mod
local infixr:75 (priority := high) " ^ " => Nat.pow
local infix:50 (priority := high) " ≤? " => Nat.ble
local infix:50 (priority := high) " <? " => Nat.blt

/-- The maximum. -/
def mx (u v : ℕ) : ℕ := bif u ≤? v then v else u

/-- The minimum. -/
def mn (u v : ℕ) : ℕ := bif u ≤? v then u else v

/-- The distance of two numbers. -/
def dist (u v : ℕ) : ℕ := (u - v) + (v - u)

/-- A number that no correct bound exceeds, `2 ^ 512`. -/
def big : ℕ := 2 ^ 512

/-- With `x = 0.038025 (1 - A)` or `x = yOut(A)²` as a fraction `num / den`, `y` is the integer part of `√(num / den)`. -/
def isRoot (num den y : ℕ) : Bool := (y * y * den ≤? num) && (num <? (y + 1) * (y + 1) * den)

/-- `y` is the integer part of `O |ξ(r)| / r` at `r² = a / 2³²`, on the side `i`. -/
def nodeOK (i : Bool) (a y : ℕ) : Bool :=
  bif i then (a ≤? 4294967296) && isRoot (163316131430400 * (4294967296 - a)) 1000000 y
  else (4294967296 ≤? a) &&
    isRoot (348 * (a - 4294967296) * (10000 * a * a + 21474836480000 * a - 98782314514714648903680) ^ 2 * 2 ^ 64)
      (a ^ 5 * 100000000000) y

/-- The error of the interpolation of `y`, in units of `1 / O`. -/
def errY (i : Bool) (a₀ a₁ y₀ y₁ : ℕ) : ℕ :=
  bif i then (dist y₀ y₁ + 1) ^ 2 / (4 * (y₀ + y₁)) + 2
  else (348 * (a₁ - a₀) ^ 2 * mn (11 * 2 ^ 128) (a₀ ^ 4) / (2000 * a₀ ^ 4) + 1 + (dist y₀ y₁ + 1) ^ 2) / (4 * (y₀ + y₁)) + 2

/-- The error of the interpolation of `(A - 1) y`, in units of `1 / O²`. Here `e₀`, `e₁` are `|A - 1|` at the ends. -/
def errZ (a₀ a₁ y₀ y₁ e₀ e₁ ey : ℕ) : ℕ := (a₁ - a₀) * dist y₀ y₁ / 4 + 1 + mx e₀ e₁ * ey

/-- The error of the interpolation of `A y²`, in units of `1 / O³`. -/
def errX (i : Bool) (a₀ a₁ y₀ y₁ : ℕ) : ℕ :=
  (bif i then 38025 * (a₁ - a₀) ^ 2 * 2 ^ 32 / 4000000 else 12876 * (a₁ - a₀) ^ 2 * 2 ^ 128 / (80000 * a₀ ^ 3)) + 1
    + a₁ * (2 * (y₀ + y₁) + 1)

/-- The error of the interpolation of `|Φ₀(p) - Φ₀(p')|²` on a rectangle, in units of `1 / O³`. For the two intervals,
`Y, V` are the maxima of `y` and `Z, W` those of `|A - 1| y`. The number `h` is a bound of `|2 - k|`. -/
def errN (Y Z ey ez ex V W fy fz fx h : ℕ) : ℕ :=
  ex + fx + (Z * fy + (V + fy) * ez) + (Y * fz + (W + fz) * ey) + h * (Y * fy + (V + fy) * ey)

/-- `1000 (|b| + E)² / (U - E)` at a corner of a rectangle, in units of `1 / O³`. Here `P` is the sum of the two `A y²`,
`Q` the product of the two `y`, `s` the sum of the two `A`, `S` the sum of the two `|A - 1|` times `O²`, `M` twice the
sum of the two `(1 - A)₊` times `O²` plus `θ k O²`, all times 1000, and `F = 1000 E`. -/
def corner (same both : Bool) (P Q s S M k E F : ℕ) : ℕ :=
  let Np := P + (bif same then k else s) * Q
  let Nm := (bif same then s else k) * Q
  let D := S + Nm - (Np + E)
  bif 0 <? D then
    (bif both then dist (1000 * Np + M) (1000 * Nm) + F else dist (1000 * Nm + M) (1000 * Np) + F) ^ 2 / (1000 * D) + 1
  else big

/-- The bound of `𝒰 / (|e| + |e'|)`, times 1000, next to `|p| = |p + K| = 1`. -/
def nearQ (i j : Bool) (k : ℕ) : ℕ :=
  bif i then (bif j then 923 else 605) else bif j then 605 else
    bif k ≤? 8589934592 then 643 else bif k ≤? 17179869184 then 1000 - (179 * k / 4294967296 + 1) else 286

/-- The bound of `|b|` next to `|p| = |p + K| = 1`, in units of `1 / (10⁵ O)`. The rectangle has the sides `X` and `Y`. -/
def nearV (i j : Bool) (X Y k : ℕ) : ℕ :=
  bif i then (bif j then 34800 * k + 7605 * (X + Y) else mx (34800 * k + 200000 * X) (39460 * (X + Y)))
    else bif j then mx (34800 * k + 200000 * Y) (39460 * (X + Y)) else mx (34800 * k) (71400 * (X + Y))

/-- The integral over a rectangle with the corner `|p| = |p + K| = 1`. -/
def near (i j : Bool) (X Y k k₂ : ℕ) : ℕ :=
  nearV i j X Y k ^ 2 * mn (2 * X + 2 * Y) (mn (4 * X + Y) (X + 4 * Y)) * 2 ^ 64 / (2500 * nearQ i j k₂) + 1

/-- A radius that is far enough inside or close enough outside for `near`. -/
def nearOK (a : ℕ) : Bool := 10 * a ≤? 47244640256

/-- Whether the interval of radii with the upper end `n` is inside the ball. -/
def inside (n : ℕ) : Bool := n ≤? 65536

/-- An interval of radii that does not contain 1 in its interior. -/
def oneSide (m n : ℕ) : Bool := (m <? n) && ((n ≤? 65536) || (65536 ≤? m))

/-- The interval of radii between `m` and `n` ends at 1. -/
def touches (m n : ℕ) : Bool := Nat.beq m 65536 || Nat.beq n 65536

/-- The numbers that belong to one interval of radii `(m₀, m₁)`, with the values `y₀, y₁`, handed to `f`: the squares of
the radii, `|A - 1|` at the ends, `A y²` at the ends, and the three errors. -/
def withData {β : Type} (m₀ m₁ y₀ y₁ : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → β) : β :=
  let i := inside m₁
  let a₀ := m₀ * m₀
  let a₁ := m₁ * m₁
  let e₀ := dist a₀ 4294967296
  let e₁ := dist a₁ 4294967296
  let ey := errY i a₀ a₁ y₀ y₁
  f a₀ a₁ e₀ e₁ (a₀ * y₀ * y₀) (a₁ * y₁ * y₁) ey (errZ a₀ a₁ y₀ y₁ e₀ e₁ ey) (errX i a₀ a₁ y₀ y₁)

/-- The sum (`op = Nat.add`) or the maximum (`op = mx`) over the four corners of a rectangle. The first interval has the squared radii `a₀, a₁`, the values `y₀, y₁`,
the distances `e₀, e₁` from 1 and the numbers `x₀, x₁ = A y²`; the second one has `b₀, b₁, v₀, v₁, f₀, f₁, u₀, u₁`. -/
def corners (op : ℕ → ℕ → ℕ) (i j : Bool) (a₀ a₁ y₀ y₁ e₀ e₁ x₀ x₁ b₀ b₁ v₀ v₁ f₀ f₁ u₀ u₁ k E : ℕ) : ℕ :=
  let same := bif i then j else !j
  let both := i && j
  let T := 348 * k * 2 ^ 64
  let F := 1000 * E
  let g := fun e f : ℕ => bif i then (bif j then T else 2000 * e * 2 ^ 64 + T) else (bif j then 2000 * f * 2 ^ 64 + T else T)
  op (op (corner same both (x₀ + u₀) (y₀ * v₀) (a₀ + b₀) ((e₀ + f₀) * 2 ^ 64) (g e₀ f₀) k E F)
      (corner same both (x₀ + u₁) (y₀ * v₁) (a₀ + b₁) ((e₀ + f₁) * 2 ^ 64) (g e₀ f₁) k E F))
    (op (corner same both (x₁ + u₀) (y₁ * v₀) (a₁ + b₀) ((e₁ + f₀) * 2 ^ 64) (g e₁ f₀) k E F)
      (corner same both (x₁ + u₁) (y₁ * v₁) (a₁ + b₁) ((e₁ + f₁) * 2 ^ 64) (g e₁ f₁) k E F))

/-- The integral over a rectangle, twice its area times the mean value of the corners. The first interval is given by its
data, the second one by its ends `n₀, n₁` and the values `v₀, v₁`. The number `h` is a bound of `|2 - k|`, and `k₂ ≥ k`. -/
def rect (m₀ m₁ y₀ y₁ a₀ a₁ e₀ e₁ x₀ x₁ ey ez ex n₀ n₁ v₀ v₁ k k₂ h : ℕ) : ℕ :=
  bif oneSide n₀ n₁ && (0 <? v₀ + v₁) then
    bif touches m₀ m₁ && touches n₀ n₁ then
      bif nearOK a₁ && nearOK (n₁ * n₁) then
        near (inside m₁) (inside n₁) (a₁ - a₀) (n₁ * n₁ - n₀ * n₀) k k₂
      else big
    else
      withData n₀ n₁ v₀ v₁ fun b₀ b₁ f₀ f₁ u₀ u₁ fy fz fx =>
        2 * ((a₁ - a₀) * (b₁ - b₀)) * corners Nat.add (inside m₁) (inside n₁) a₀ a₁ y₀ y₁ e₀ e₁ x₀ x₁ b₀ b₁ v₀ v₁ f₀ f₁ u₀ u₁ k
          (errN (mx y₀ y₁) (mx (e₀ * y₀) (e₁ * y₁)) ey ez ex (mx v₀ v₁) (mx (f₀ * v₀) (f₁ * v₁)) fy fz fx h)
  else big

/-- The bound of `|2 - k|` for `k₁ ≤ k ≤ k₂`. -/
def gap (k₁ k₂ : ℕ) : ℕ := mx (8589934592 - k₁) (k₂ - 8589934592)

/-- The maximum of `phi` on a rectangle, for `k₁` and for `k₂`, in units of `1 / (4000 O³)`. -/
def rectMax (m₀ m₁ y₀ y₁ a₀ a₁ e₀ e₁ x₀ x₁ ey ez ex n₀ n₁ v₀ v₁ k₁ k₂ h : ℕ) : ℕ :=
  bif oneSide n₀ n₁ && ((0 <? v₀ + v₁) && !(touches m₀ m₁ && touches n₀ n₁)) then
    withData n₀ n₁ v₀ v₁ fun b₀ b₁ f₀ f₁ u₀ u₁ fy fz fx =>
      let E := errN (mx y₀ y₁) (mx (e₀ * y₀) (e₁ * y₁)) ey ez ex (mx v₀ v₁) (mx (f₀ * v₀) (f₁ * v₁)) fy fz fx h
      mx (corners mx (inside m₁) (inside n₁) a₀ a₁ y₀ y₁ e₀ e₁ x₀ x₁ b₀ b₁ v₀ v₁ f₀ f₁ u₀ u₁ k₁ E)
        (corners mx (inside m₁) (inside n₁) a₀ a₁ y₀ y₁ e₀ e₁ x₀ x₁ b₀ b₁ v₀ v₁ f₀ f₁ u₀ u₁ k₂ E)
  else big

/-- The radius of a packed node. -/
def nr (w : ℕ) : ℕ := w / 4294967296
/-- The value of a packed node. -/
def ny (w : ℕ) : ℕ := w % 4294967296
/-- The first node of a packed list. -/
def hd (s : ℕ) : ℕ := s % 18446744073709551616
/-- The rest of a packed list. -/
def tl (s : ℕ) : ℕ := s / 18446744073709551616

/-- A packed node is correct (on both sides if the radius is 1, where `y = 0`). -/
def nodeW (w : ℕ) : Bool := nodeOK (inside (nr w)) (nr w * nr w) (ny w)

/-- The sum over the rectangles of a column. `F` is the bound for the rectangle between two radii with given values, `c`
the last node, `s` the packed list of the next ones. The last node has to reach the radius `hi`. -/
def rects (F : ℕ → ℕ → ℕ → ℕ → ℕ) (hi : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, c, _ => bif hi ≤? nr c then 0 else big
  | .succ n, c, s => (bif nodeW (hd s) then F (nr c) (nr (hd s)) (ny c) (ny (hd s)) else big) + rects F hi n (hd s) (tl s)

/-- The maximum over the rectangles of a zone. -/
def zone (F : ℕ → ℕ → ℕ → ℕ → ℕ) (hi : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, c, _ => bif hi ≤? nr c then 0 else big
  | .succ n, c, s => mx (bif nodeW (hd s) then F (nr c) (nr (hd s)) (ny c) (ny (hd s)) else big) (zone F hi n (hd s) (tl s))

/-- A bound of the mean of `|p| - m₀ / 2¹⁶` over the column, in units of `1 / 2²⁴`. -/
def meanH (m₀ m₁ : ℕ) : ℕ := 64 * (m₁ - m₀) * (3 * m₁ + m₀) / (m₀ + m₁) + 1

/-- The part of a column below the rectangles: the zone along `|p| + |p + K| = |K|`, or, if `n = 0`, one half of the
square over the column. `c` is the first node of the rectangles. -/
def lower (κ₁ κ₂ : ℕ) (e : Bool) (m₀ m₁ IA H n s c : ℕ) (square : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  bif Nat.beq n 0 then bif (nr c ≤? m₁) && (square <? big) then square / 2 + 1 else big
  else bif nodeW (hd s) && ((nr (hd s) ≤? κ₁ - m₁) && ((nr c ≤? κ₂ - m₀) && (m₀ ≤? κ₂))) then
    zone F (κ₂ - m₀) n (hd s) (tl s) * (IA * (2 * (κ₂ - m₀)) * (H + (bif e then 256 * (κ₂ - κ₁) else 0))) / 32 + 1
  else big

/-- The part of a column above the rectangles: the zone along `|p + K| = |p| + |K|`. -/
def upper (κ₁ κ₂ : ℕ) (e : Bool) (m₀ m₁ IA H n s : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  bif nodeW (hd s) && (nr (hd s) ≤? m₀ + κ₁) then
    zone F (m₁ + κ₂) n (hd s) (tl s)
      * (IA * (m₀ + m₁ + (κ₁ + κ₂)) * (H + (bif e then 0 else 128 * (κ₂ - κ₁) * (κ₁ + κ₂) / κ₁ + 1))) / 32 + 1
  else big

/-- The bound for one column `m₀ ≤ 2¹⁶ |p| < m₁`, for the interval `κ₁ ≤ 2¹⁶ |K| ≤ κ₂`. With `e = true` the values
belong to `κ₁`, with `e = false` to `κ₂`. The packed list `s` begins with a word of three lengths; then come the nodes of
the lower zone (if there is one), of the rectangles and of the upper zone. -/
def column (κ₁ κ₂ : ℕ) (e : Bool) (m₀ m₁ y₀ y₁ s : ℕ) : ℕ :=
  let nlow := s % 256
  let s₂ := bif Nat.beq nlow 0 then tl s else tl s / 2 ^ (64 * (nlow + 1))
  let nrect := s / 256 % 256
  let k₁ := κ₁ * κ₁
  let k₂ := κ₂ * κ₂
  let g := gap k₁ k₂
  bif oneSide m₀ m₁ && ((0 <? y₀ + y₁) && nodeW (hd s₂)) then
    withData m₀ m₁ y₀ y₁ fun a₀ a₁ e₀ e₁ x₀ x₁ ey ez ex =>
      let F := fun n₀ n₁ v₀ v₁ : ℕ => rect m₀ m₁ y₀ y₁ a₀ a₁ e₀ e₁ x₀ x₁ ey ez ex n₀ n₁ v₀ v₁ (bif e then k₁ else k₂) k₂ g
      let G := fun n₀ n₁ v₀ v₁ : ℕ => rectMax m₀ m₁ y₀ y₁ a₀ a₁ e₀ e₁ x₀ x₁ ey ez ex n₀ n₁ v₀ v₁ k₁ k₂ g
      lower κ₁ κ₂ e m₀ m₁ (a₁ - a₀) (meanH m₀ m₁) nlow (tl s) (hd s₂) (F m₀ m₁ y₀ y₁) G
        + (rects F (m₀ + κ₁) nrect (hd s₂) (tl s₂)
          + upper κ₁ κ₂ e m₀ m₁ (a₁ - a₀) (meanH m₀ m₁) (s / 65536 % 256) (s₂ / 2 ^ (64 * (nrect + 1))) G)
  else big

/-- The sum over the columns. `m`, `y` is the last node. The last column has to end at the radius `R`. -/
def columns (κ₁ κ₂ : ℕ) (e : Bool) (R : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], m, _ => bif Nat.beq m R then 0 else big
  | (w, s) :: rest, m, y =>
    (bif nodeW w then column κ₁ κ₂ e m (nr w) y (ny w) s else big) + columns κ₁ κ₂ e R rest (nr w) (ny w)

/-- The part `|p| < m / 2¹⁶`: one zone. The packed list begins with its length. -/
def origin (κ₁ κ₂ m y s : ℕ) : ℕ :=
  bif (0 <? m) && ((m ≤? 65535) && ((m <? κ₁) && (nodeW (hd (tl s)) && (nr (hd (tl s)) ≤? κ₁ - m)))) then
    withData 0 m 837518622 y fun a₀ a₁ e₀ e₁ x₀ x₁ ey ez ex =>
      zone (fun n₀ n₁ v₀ v₁ : ℕ => rectMax 0 m 837518622 y a₀ a₁ e₀ e₁ x₀ x₁ ey ez ex n₀ n₁ v₀ v₁ (κ₁ * κ₁) (κ₂ * κ₂)
        (gap (κ₁ * κ₁) (κ₂ * κ₂))) (κ₂ + m) (s % 256) (hd (tl s)) (tl (tl s)) * (32 * κ₂ * m ^ 3)
  else big

/-- The part `R ≤ |p| ≤ |p + K|`. -/
def tailN (κ R : ℕ) : ℕ :=
  let w := 1822 * 2 ^ 64 / (1000 * R ^ 3) + 1
  let u := 2000 * R ^ 2 - (2000 * 4294967296 + 348 * κ ^ 2 + 348 * (w * (2 * κ + w)))
  bif (0 <? u) && (72090 ≤? R) then
    40206528 * 2 ^ 192 * (2 * κ + w) ^ 2 * κ * (4 * R + κ) / (25 * R ^ 4 * u) + 1
  else big

/-- Three times the exact part, in units of `1 / (32000 O⁵)`. -/
def exactN (κ : ℕ) : ℕ :=
  bif κ ≤? 131072 then κ ^ 3 * (10432 * 2 ^ 48 + 52 * κ ^ 3 - 3824 * κ * 2 ^ 32) * 2 ^ 68 else κ * 2 ^ 144 * 204800

/-- What the exact part may lie below its chord between `κ₁` and `κ₂`, in units of `1 / (32000 O⁵)`. -/
def chordN (κ₁ κ₂ : ℕ) : ℕ :=
  bif 131072 ≤? κ₁ then 0 else 20896 * 2 ^ 112 * (κ₂ - κ₁) ^ 2 * κ₂ ^ 2 / κ₁ + 1

/-- The check for one end of the interval `κ₁ ≤ 2¹⁶ |K| ≤ κ₂`. -/
def endOK (κ₁ κ₂ : ℕ) (e : Bool) (R w s : ℕ) (cols : List (ℕ × ℕ)) : Bool :=
  let T := origin κ₁ κ₂ (nr w) (ny w) s + (columns κ₁ κ₂ e R cols (nr w) (ny w) + tailN κ₂ R)
  (T <? big) && (6000 * (2 * T + chordN κ₁ κ₂) ≤? 1999 * exactN (bif e then κ₁ else κ₂))

/-- The check for the interval `κ₁ ≤ 2¹⁶ |K| ≤ κ₂`. -/
def intervalOK (κ₁ κ₂ R w s : ℕ) (cols : List (ℕ × ℕ)) : Bool :=
  (0 <? κ₁) && ((κ₁ <? κ₂) && (((κ₂ ≤? 131072) || (131072 ≤? κ₁)) && (nodeW w &&
    (endOK κ₁ κ₂ true R w s cols && endOK κ₁ κ₂ false R w s cols))))

/-- The radii `|K|` between `a / 2¹⁶` and `b / 2¹⁶` are covered by accepted intervals. -/
inductive Chain : ℕ → ℕ → Prop
  | refl (a : ℕ) : Chain a a
  | step {a b c R w s : ℕ} {cols : List (ℕ × ℕ)} (h : Chain a b) (h' : intervalOK b c R w s cols = true) : Chain a c

theorem Chain.trans {a b c : ℕ} (h : Chain a b) (h' : Chain b c) : Chain a c := by
  induction h' with
  | refl => exact h
  | step _ h2 ih => exact .step ih h2

end HubbardFerro.Cert3D.Cert
