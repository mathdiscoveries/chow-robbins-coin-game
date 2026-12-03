/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Init

/-!
# Zero-Mathlib Core Outward-Rounded Taylor-Shift Interval Evaluator (`E1`)

Pure-kernel `Init`-only implementation of `10^35`-scaled outward-rounded centered Taylor-shift
interval arithmetic and Horner upper bounds for the degree-56/55 Hermite–Shepp terminal envelope
polynomials `e1PolySup` and `e1PolySub` (`N₀ ≥ 95,001`). Discharges polynomial well-formedness,
positive-endpoint Horner upper bounds, and exact 4-term Shepp operator tail dominance via
`decide +kernel` with zero axioms and zero `set_option`.
Generated and checked by AI systems.
-/

@[expose] public section

namespace ChowRobbins

/-- Integer scale `10^35` for outward-rounded Taylor-shift interval arithmetic. -/
def e1Scale : Nat := 100000000000000000000000000000000000

/-- Scale unit `10^29 = e1Scale / 10^6` for `10^-6`-grid derivative/operator caps. -/
def e1CapUnit : Nat := 100000000000000000000000000000

/-- Scale unit `10^31 = e1Scale / 10^4` for `10^-4`-grid `uTailProfile` comparison thresholds. -/
def e1MidUnit : Nat := 10000000000000000000000000000000

/-- Exact integer floor division `⌊a / d⌋` (`d > 0`) via `Nat` division on `a.natAbs`. -/
def intFloorDiv (a : Int) (d : Nat) : Int :=
  if 0 ≤ a then ((a.natAbs / d : Nat) : Int)
  else -(((a.natAbs - 1) / d + 1 : Nat) : Int)

/-- Exact integer ceiling division `⌈a / d⌉` (`d > 0`). -/
def intCeilDiv (a : Int) (d : Nat) : Int :=
  -intFloorDiv (-a) d

/-- Upper bound `max (-a) b` on `|x|` for `a ≤ x ≤ b`. -/
def absMaxInt (a b : Int) : Int :=
  if -a ≤ b then b else -a

/-- Outward lower endpoint of `[a, b] * (m / d)` (`d > 0`). -/
def scaleMulLo (m : Int) (d : Nat) (a b : Int) : Int :=
  if 0 ≤ m then intFloorDiv (a * m) d else intFloorDiv (b * m) d

/-- Outward upper endpoint of `[a, b] * (m / d)` (`d > 0`). -/
def scaleMulHi (m : Int) (d : Nat) (a b : Int) : Int :=
  if 0 ≤ m then intCeilDiv (b * m) d else intCeilDiv (a * m) d

/-- One structural step of low-to-high interval Taylor shift combining `[prevLo, prevHi]`
with `(m / d + u) * R(u)` where `(rLo, rHi)` brackets `R(u)`. -/
def shiftMerge (m : Int) (d : Nat) :
    Int → Int → List Int → List Int → List Int × List Int
  | prevLo, prevHi, [], [] => ([prevLo], [prevHi])
  | prevLo, prevHi, a :: as, b :: bs =>
      let lo0 := prevLo + scaleMulLo m d a b
      let hi0 := prevHi + scaleMulHi m d a b
      let rest := shiftMerge m d a b as bs
      (lo0 :: rest.1, hi0 :: rest.2)
  | _, _, _, _ => ([], [])

/-- Outward-rounded centered Taylor shift `p(m / d + u)` from low-to-high interval boxes. -/
def taylorShift (m : Int) (d : Nat) : List Int → List Int → List Int × List Int
  | [], [] => ([], [])
  | cLo :: loRest, cHi :: hiRest =>
      let shifted := taylorShift m d loRest hiRest
      shiftMerge m d cLo cHi shifted.1 shifted.2
  | _, _ => ([], [])

/-- Outward upper bound on `∑_{k ≥ 1} |c_k| (rNum / rDen)^k` from shifted tail boxes. -/
def remBound (rNum rDen : Nat) : Nat → Nat → List Int → List Int → Int
  | _, _, [], [] => 0
  | pNum, pDen, a :: as, b :: bs =>
      intCeilDiv (absMaxInt a b * (pNum : Int)) pDen +
        remBound rNum rDen (pNum * rNum) (pDen * rDen) as bs
  | _, _, _, _ => 0

/-- Outward-rounded enclosure `(vLo, vHi)` of `e1Scale * p(z)` across the closed cell
`[m / d - rNum / rDen, m / d + rNum / rDen]`. -/
def cellBounds (m : Int) (d rNum rDen : Nat) (lo hi : List Int) : Int × Int :=
  let shifted := taylorShift m d lo hi
  match shifted.1, shifted.2 with
  | vLo :: tailLo, vHi :: tailHi =>
      let rem := remBound rNum rDen rNum rDen tailLo tailHi
      (vLo - rem, vHi + rem)
  | _, _ => (0, 0)

/-- Boolean certificate checking that `cellBounds` lies within `[-cap, cap]` in one pass. -/
def cellAbsLe (m : Int) (d rNum rDen : Nat) (lo hi : List Int) (cap : Int) : Bool :=
  let b := cellBounds m d rNum rDen lo hi
  decide (-cap ≤ b.1 ∧ b.2 ≤ cap)

/-- Outward Horner upper bound on `e1Scale * p(yNum / yDen)` at `yNum / yDen ≥ 0`
for non-negative upper coefficient boxes. -/
def pointUpperHorner (yNum yDen : Nat) : List Int → Int
  | [] => 0
  | b :: bs => b + intCeilDiv (pointUpperHorner yNum yDen bs * (yNum : Int)) yDen

/-- Structural double factorial `n!!`. -/
def dfactNat : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => (n + 2) * dfactNat n

/-- Build a length-`n` list `[f k, f (k + 1), ..., f (k + n - 1)]` structurally. -/
def qpolyFromFnAux (f : Nat → Int × Nat) : Nat → Nat → List (Int × Nat)
  | _, 0 => []
  | k, n + 1 => f k :: qpolyFromFnAux f (k + 1) n

/-- Index-scaled derivative tail `(k + 1) * c_{k+1}` on rational coefficient lists. -/
def qpolyDerivAux : Nat → List (Int × Nat) → List (Int × Nat)
  | _, [] => []
  | k, (num, den) :: rest => (((k + 1 : Nat) : Int) * num, den) :: qpolyDerivAux (k + 1) rest

/-- Exact formal derivative on rational coefficient lists. -/
def qpolyDeriv : List (Int × Nat) → List (Int × Nat)
  | [] => []
  | _ :: rest => qpolyDerivAux 0 rest

/-- Index-scaled `3 p + 5 z p' + z^2 p''` (`k ↦ k^2 + 4k + 3`) on rational coefficient lists. -/
def qpolyTimeAux : Nat → List (Int × Nat) → List (Int × Nat)
  | _, [] => []
  | k, (num, den) :: rest =>
      (((k * k + 4 * k + 3 : Nat) : Int) * num, den) :: qpolyTimeAux (k + 1) rest

/-- Exact coefficient list for `3 p + 5 z p' + z^2 p''`. -/
def qpolyTime (qs : List (Int × Nat)) : List (Int × Nat) :=
  qpolyTimeAux 0 qs

/-- Index-scaled `3 q + z q'` (`k ↦ k + 3`) on rational coefficient lists. -/
def qpolyShiftAux : Nat → List (Int × Nat) → List (Int × Nat)
  | _, [] => []
  | k, (num, den) :: rest =>
      (((k + 3 : Nat) : Int) * num, den) :: qpolyShiftAux (k + 1) rest

/-- Exact coefficient list for `3 p'' + z p'''`. -/
def qpolyShift (qs : List (Int × Nat)) : List (Int × Nat) :=
  qpolyShiftAux 0 (qpolyDeriv (qpolyDeriv qs))

/-- Subtract `X` from a rational coefficient list. -/
def qpolySubX : List (Int × Nat) → List (Int × Nat)
  | [] => []
  | [c0] => [c0]
  | c0 :: (n1, d1) :: rest => c0 :: (n1 - (d1 : Int), d1) :: rest

/-- Lower `Q`-scaled integer box coefficients `⌊Q * num / den⌋`. -/
def qpolyBoxLo (Q : Nat) : List (Int × Nat) → List Int
  | [] => []
  | (num, den) :: rest => intFloorDiv ((Q : Int) * num) den :: qpolyBoxLo Q rest

/-- Upper `Q`-scaled integer box coefficients `⌈Q * num / den⌉`. -/
def qpolyBoxHi (Q : Nat) : List (Int × Nat) → List Int
  | [] => []
  | (num, den) :: rest => intCeilDiv ((Q : Int) * num) den :: qpolyBoxHi Q rest

/-- Structural check that every rational coefficient has a positive denominator. -/
def qpolyAllPosDen : List (Int × Nat) → Bool
  | [] => true
  | (_, den) :: rest => decide (0 < den) && qpolyAllPosDen rest

/-- Structural check that every rational coefficient is non-negative with positive denominator. -/
def qpolyAllNonneg : List (Int × Nat) → Bool
  | [] => true
  | (num, den) :: rest => decide (0 ≤ num ∧ 0 < den) && qpolyAllNonneg rest

/-- Exact rational `k`-th coefficient of `e1PolySup` (degree 56). -/
def e1SupCoeffAt (k : Nat) : Int × Nat :=
  if k = 0 then (3725, 10000)
  else if k % 2 = 0 then
    if k ≤ 12 then (3717, 10000 * dfactNat k)
    else if k ≤ 56 then (3692, 10000 * dfactNat k)
    else (0, 1)
  else
    if k ≤ 55 then (2946, 10000 * dfactNat k)
    else (0, 1)

/-- Exact rational `k`-th coefficient of `e1PolySub` (degree 55). -/
def e1SubCoeffAt (k : Nat) : Int × Nat :=
  if k = 0 then (3670, 10000)
  else if k % 2 = 0 then
    if k ≤ 12 then (3676, 10000 * dfactNat k)
    else if k ≤ 54 then (3691, 10000 * dfactNat k)
    else (0, 1)
  else
    if k ≤ 55 then (2945, 10000 * dfactNat k)
    else (0, 1)

def e1SupCoeffs : List (Int × Nat) := qpolyFromFnAux e1SupCoeffAt 0 57
def e1SubCoeffs : List (Int × Nat) := qpolyFromFnAux e1SubCoeffAt 0 56
def e1SupD4Coeffs : List (Int × Nat) := qpolyDeriv (qpolyDeriv (qpolyDeriv (qpolyDeriv e1SupCoeffs)))
def e1SupTimeCoeffs : List (Int × Nat) := qpolyTime e1SupCoeffs
def e1SupShiftCoeffs : List (Int × Nat) := qpolyShift e1SupCoeffs
def e1SubD4Coeffs : List (Int × Nat) := qpolyDeriv (qpolyDeriv (qpolyDeriv (qpolyDeriv e1SubCoeffs)))
def e1SubTimeCoeffs : List (Int × Nat) := qpolyTime e1SubCoeffs
def e1SubShiftCoeffs : List (Int × Nat) := qpolyShift e1SubCoeffs
def e1SupSubXCoeffs : List (Int × Nat) := qpolySubX e1SupCoeffs
def e1SubSubXCoeffs : List (Int × Nat) := qpolySubX e1SubCoeffs

def e1SupBoxLo : List Int := qpolyBoxLo e1Scale e1SupCoeffs
def e1SupBoxHi : List Int := qpolyBoxHi e1Scale e1SupCoeffs
def e1SubBoxLo : List Int := qpolyBoxLo e1Scale e1SubCoeffs
def e1SubBoxHi : List Int := qpolyBoxHi e1Scale e1SubCoeffs
def e1SupD4BoxLo : List Int := qpolyBoxLo e1Scale e1SupD4Coeffs
def e1SupD4BoxHi : List Int := qpolyBoxHi e1Scale e1SupD4Coeffs
def e1SupTimeBoxLo : List Int := qpolyBoxLo e1Scale e1SupTimeCoeffs
def e1SupTimeBoxHi : List Int := qpolyBoxHi e1Scale e1SupTimeCoeffs
def e1SupShiftBoxLo : List Int := qpolyBoxLo e1Scale e1SupShiftCoeffs
def e1SupShiftBoxHi : List Int := qpolyBoxHi e1Scale e1SupShiftCoeffs
def e1SubD4BoxLo : List Int := qpolyBoxLo e1Scale e1SubD4Coeffs
def e1SubD4BoxHi : List Int := qpolyBoxHi e1Scale e1SubD4Coeffs
def e1SubTimeBoxLo : List Int := qpolyBoxLo e1Scale e1SubTimeCoeffs
def e1SubTimeBoxHi : List Int := qpolyBoxHi e1Scale e1SubTimeCoeffs
def e1SubShiftBoxLo : List Int := qpolyBoxLo e1Scale e1SubShiftCoeffs
def e1SubShiftBoxHi : List Int := qpolyBoxHi e1Scale e1SubShiftCoeffs
def e1SupSubXBoxLo : List Int := qpolyBoxLo e1Scale e1SupSubXCoeffs
def e1SupSubXBoxHi : List Int := qpolyBoxHi e1Scale e1SupSubXCoeffs
def e1SubSubXBoxLo : List Int := qpolyBoxLo e1Scale e1SubSubXCoeffs
def e1SubSubXBoxHi : List Int := qpolyBoxHi e1Scale e1SubSubXCoeffs

def e1M4SupCap : Int := 57032980 * (e1CapUnit : Int)
def e1MtSupCap : Int := 49139440 * (e1CapUnit : Int)
def e1MsSupCap : Int := 49135667 * (e1CapUnit : Int)
def e1M4SubCap : Int := 9211454 * (e1CapUnit : Int)
def e1MtSubCap : Int := 15354390 * (e1CapUnit : Int)
def e1MsSubCap : Int := 10352780 * (e1CapUnit : Int)

def e1LeftThr : Int := 3186 * (e1MidUnit : Int)
def e1Mid0Thr : Int := 3618 * (e1MidUnit : Int)
def e1Mid1Thr : Int := 5220 * (e1MidUnit : Int)

theorem e1_qpoly_wellformed :
    qpolyAllNonneg e1SupCoeffs = true ∧
    qpolyAllNonneg e1SubCoeffs = true ∧
    qpolyAllNonneg e1SupD4Coeffs = true ∧
    qpolyAllNonneg e1SupTimeCoeffs = true ∧
    qpolyAllNonneg e1SupShiftCoeffs = true ∧
    qpolyAllNonneg e1SubD4Coeffs = true ∧
    qpolyAllNonneg e1SubTimeCoeffs = true ∧
    qpolyAllNonneg e1SubShiftCoeffs = true ∧
    qpolyAllPosDen e1SupSubXCoeffs = true ∧
    qpolyAllPosDen e1SubSubXCoeffs = true := by
  decide +kernel

theorem e1_pos_point_bounds :
    pointUpperHorner 31 20 e1SupD4BoxHi ≤ e1M4SupCap ∧
    pointUpperHorner 3 2 e1SupTimeBoxHi ≤ e1MtSupCap ∧
    pointUpperHorner 3 2 e1SupShiftBoxHi ≤ e1MsSupCap ∧
    pointUpperHorner 9 10 e1SubD4BoxHi ≤ e1M4SubCap ∧
    pointUpperHorner 17 20 e1SubTimeBoxHi ≤ e1MtSubCap ∧
    pointUpperHorner 17 20 e1SubShiftBoxHi ≤ e1MsSubCap := by
  decide +kernel

theorem e1_L_dom_bounds :
    (3691 * 55 * dfactNat 55 * 10 + 2945 * 56 * dfactNat 54 * 31) * 31 ^ 42 * dfactNat 12 ≤
      15 * 13 * dfactNat 54 * dfactNat 55 * 10 ^ 43 ∧
    2946 * 56 * 33 ^ 43 * dfactNat 12 ≤
      25 * 13 * dfactNat 55 * 10 ^ 43 := by
  decide +kernel

end ChowRobbins
