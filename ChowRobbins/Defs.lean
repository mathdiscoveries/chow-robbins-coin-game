/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Shared Specification Definitions for `ChowRobbins`

Contains the 65 shared explicit public definitions of the Chow–Robbins (1965) formalization
matching `Challenge.lean` in source content (`Challenge.lean` organizes them by theorem section
and adds the Mathlib Riemann zeta import used in `C97`; `comparator.json` selects the 97
compared theorem targets rather than explicit definition entries, while the separate local
kernel audit in `ChowRobbins/receipt.json` records 228 expression comparisons across those 97
theorems and their transitive project constants). Generated and checked by AI systems.
-/

@[expose] public section

namespace ChowRobbins

/-! ## 1. Optimal Stopping Model, Bellman Equation, Structural OST, & Backward DP -/

/-- A stopping policy with at most `k` remaining coin tosses. -/
inductive StoppingTree : ℕ → Type
  | stop {k : ℕ} : StoppingTree k
  | toss {k : ℕ} (onHeads onTails : StoppingTree k) : StoppingTree (k + 1)

/-- Expected payoff `E[H_τ / τ]` of a `k`-step stopping tree starting from `(h, n)`. -/
noncomputable def treePayoff : {k : ℕ} → StoppingTree k → ℕ → ℕ → ℝ
  | _, .stop, h, n => (h : ℝ) / n
  | _, .toss tH tT, h, n =>
      (treePayoff tH (h + 1) (n + 1) + treePayoff tT h (n + 1)) / 2

/-- Stopped `(heads, tosses)` pair along an explicit coin path `ω : Fin k → Bool`
(`true` = heads, `false` = tails). -/
def treeStoppedState : {k : ℕ} → StoppingTree k → (Fin k → Bool) → ℕ → ℕ → ℕ × ℕ
  | _, .stop, _, h, n => (h, n)
  | _, .toss tH tT, ω, h, n =>
      if ω 0 then
        treeStoppedState tH (fun i => ω i.succ) (h + 1) (n + 1)
      else
        treeStoppedState tT (fun i => ω i.succ) h (n + 1)

/-- Exact `k`-step finite-horizon optimal value starting from `h` heads in `n` tosses. -/
noncomputable def valHoriz : ℕ → ℕ → ℕ → ℝ
  | 0, h, n => (h : ℝ) / n
  | k + 1, h, n =>
      max ((h : ℝ) / n) ((valHoriz k (h + 1) (n + 1) + valHoriz k h (n + 1)) / 2)

/-- Canonical backward-induction optimal stopping tree for horizon `k` at `(h, n)`. -/
noncomputable def optTree : (k : ℕ) → ℕ → ℕ → StoppingTree k
  | 0, _, _ => .stop
  | k + 1, h, n =>
      let _ := Classical.propDecidable
      if (valHoriz k (h + 1) (n + 1) + valHoriz k h (n + 1)) / 2 ≤ (h : ℝ) / n then
        .stop
      else
        .toss (optTree k (h + 1) (n + 1)) (optTree k h (n + 1))

/-- Canonical infinite-horizon Chow–Robbins value at `h` heads in `n` total tosses. -/
noncomputable def valAt (h n : ℕ) : ℝ :=
  ⨆ k : ℕ, valHoriz k h n

/-- Infinite-horizon continuation value `C` at `h` heads in `n` total tosses. -/
noncomputable def contAt (h n : ℕ) : ℝ :=
  (valAt (h + 1) (n + 1) + valAt h (n + 1)) / 2

/-- `(heads, tails)`-indexed Chow–Robbins value `V(h, t)`
(`V(0, 0) = (1 + V(0, 1)) / 2` and `V(h, t) = valAt h (h + t)` for `h + t ≥ 1`). -/
noncomputable def chowRobbinsVal (h t : ℕ) : ℝ :=
  if h + t = 0 then (1 + valAt 0 1) / 2 else valAt h (h + t)

/-- `(heads, tails)`-indexed continuation value `C(h, t) = contAt h (h + t)`. -/
noncomputable def contVal (h t : ℕ) : ℝ :=
  contAt h (h + t)

/-- An adapted infinite-horizon stopping rule on fair coin sequences: at step `k`, decides
whether to stop based solely on the observed history `Fin k → Bool`. -/
def StoppingRule : Type :=
  (k : ℕ) → (Fin k → Bool) → Bool

/-- Shift an adapted stopping rule after observing first coin outcome `b : Bool`. -/
def shiftStoppingRule (b : Bool) (σ : StoppingRule) : StoppingRule :=
  fun k hist => σ (k + 1) (Fin.cons b hist)

/-- Expected payoff accumulated on paths that have stopped within `K` steps (`0` on unstopped paths). -/
noncomputable def stoppedPayoffSum : StoppingRule → ℕ → ℕ → ℕ → ℝ
  | σ, 0, h, n => if σ 0 Fin.elim0 then (h : ℝ) / n else 0
  | σ, K + 1, h, n =>
      if σ 0 Fin.elim0 then (h : ℝ) / n
      else (stoppedPayoffSum (shiftStoppingRule true σ) K (h + 1) (n + 1) +
            stoppedPayoffSum (shiftStoppingRule false σ) K h (n + 1)) / 2

/-- One-step Bellman upper operator at toss `n`. -/
noncomputable def backwardStep (n : ℕ) (uNext : ℕ → ℝ) (h : ℕ) : ℝ :=
  max ((h : ℝ) / n) ((uNext (h + 1) + uNext h) / 2)

/-- Exact real-valued backward-induction upper envelope stepping `steps` times down from
terminal row `uTerm N` to toss `n`. -/
noncomputable def upperDPSteps (uTerm : ℕ → ℕ → ℝ) (N : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, h => uTerm N h
  | steps + 1, n, h => backwardStep n (upperDPSteps uTerm N steps (n + 1)) h

/-- Exact real-valued backward-induction upper envelope at `(n, h)` from horizon `N` (`n ≤ N`). -/
noncomputable def upperDP (uTerm : ℕ → ℕ → ℝ) (N n h : ℕ) : ℝ :=
  upperDPSteps uTerm N (N - n) n h

/-! ## 2. Polynomial SOS Supermartingales, Exact Minimal Horizons, & `V(5, 3) = 5 / 8` -/

/-- Tuned quadratic supermartingale kernel `Φ_b(m, S) = (S^2 + b m) / (2 √b m^{3/2})`. -/
noncomputable def phiB (b : ℝ) (m : ℕ) (S : ℝ) : ℝ :=
  (S ^ 2 + b * (m : ℝ)) / (2 * Real.sqrt b * (m : ℝ) * Real.sqrt (m : ℝ))

/-- Asymmetric degree-2 supermartingale kernel `Ψ_3(m, S) = S / (3m) + (S^2 + 3m) / √(27 m^3)`. -/
noncomputable def psi3 (m : ℕ) (S : ℝ) : ℝ :=
  S / (3 * (m : ℝ)) + (S ^ 2 + 3 * (m : ℝ)) / Real.sqrt (27 * (m : ℝ) ^ 3)

/-- Structural-recursion initial upper guess `2^⌈bit_length(n)/2⌉` (`n < 4^fuel`). -/
def bitHalfGuess : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
      if n = 0 then acc else bitHalfGuess fuel (n / 4) (2 * acc)

/-- Structural-recursion Newton step for integer square root (reduces rapidly in `decide`). -/
def isqrtNewton : ℕ → ℕ → ℕ → ℕ
  | _, 0, x => x
  | n, fuel + 1, x =>
      if x = 0 then 0
      else
        let y := (x + n / x) / 2
        if y < x then isqrtNewton n fuel y else x

/-- Verified-by-guard structural floor square root: is designed to coincide with `⌊√n⌋` for `n < 4^260` (a design note, not a Lean theorem)
while guaranteeing `1 ≤ safeFloorSqrt n` (`n ≥ 1`) and `(safeFloorSqrt n)^2 ≤ n` unconditionally. -/
def safeFloorSqrt (n : ℕ) : ℕ :=
  let r := isqrtNewton n 40 (bitHalfGuess 260 n 1)
  if 1 ≤ r ∧ r * r ≤ n then r else if 1 ≤ n then 1 else 0

/-- Degree-4 asymmetric SOS supermartingale kernel `Ψ_4(m, S)` defined by
`200 Ψ_4(m, S) = (9 S^4 + 36 m S^2 + 92 m^2) / m^{5/2} + (16 S^3 + 48 m S) / m^2`. -/
noncomputable def psi4 (m : ℕ) (S : ℝ) : ℝ :=
  ((9 * S ^ 4 + 36 * (m : ℝ) * S ^ 2 + 92 * (m : ℝ) ^ 2) /
      ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) +
    (16 * S ^ 3 + 48 * (m : ℝ) * S) / (m : ℝ) ^ 2) / 200

/-- Degree-6 Pólya–SOS supermartingale kernel `Ψ_6^{(7/8)}(m, S)` defined by
`64,000 Ψ_6^{(7/8)}(m, S) = (448 S^6 + 3223 m S^4 + 12501 m^2 S^2 + 26019 m^3) / m^{7/2} +
(1264 S^5 + 5360 m S^3 + 16092 m^2 S) / m^3`. -/
noncomputable def psi6 (m : ℕ) (S : ℝ) : ℝ :=
  ((448 * S ^ 6 + 3223 * (m : ℝ) * S ^ 4 + 12501 * (m : ℝ) ^ 2 * S ^ 2 +
        26019 * (m : ℝ) ^ 3) /
      ((m : ℝ) ^ 3 * Real.sqrt (m : ℝ)) +
    (1264 * S ^ 5 + 5360 * (m : ℝ) * S ^ 3 + 16092 * (m : ℝ) ^ 2 * S) /
      (m : ℝ) ^ 3) / 64000

/-- The four supermartingale terminal upper-envelope families for `(5, 3)`. -/
inductive EnvelopeMode
  | B2 | B3 | B4 | B6
  deriving DecidableEq, Repr

def dyadicK : ℕ := 10 ^ 36

def dyadicQ : ℕ := 10 ^ 20

/-- Exact integer ceiling `⌈a / d⌉` on `ℕ` (`d > 0`). -/
def natCeilDiv (a d : ℕ) : ℕ :=
  (a + d - 1) / d

/-- Unclamped `K`-scaled terminal ceiling candidate at horizon `N` and heads `h`. -/
def terminalCand (mode : EnvelopeMode) (N h : ℕ) : ℕ :=
  let w : ℕ := (if N ≤ 2 * h then 2 * h - N else N - 2 * h) ^ 2
  match mode with
  | .B2 =>
      let rad := safeFloorSqrt (8 * N ^ 3 * dyadicQ ^ 2)
      natCeilDiv (dyadicK * (rad + dyadicQ * (w + 2 * N))) (2 * rad)
  | .B3 =>
      let rad := safeFloorSqrt (27 * N ^ 3 * dyadicQ ^ 2)
      natCeilDiv (dyadicK * (2 * rad * (h + N) + 3 * N * dyadicQ * (w + 3 * N))) (6 * N * rad)
  | .B4 =>
      let sqQ := safeFloorSqrt (N * dyadicQ ^ 2)
      let denEv := 400 * N ^ 2 * sqQ
      let denOd := 400 * N ^ 2
      let evHi := natCeilDiv (dyadicK * dyadicQ * (9 * w ^ 2 + 36 * N * w + 92 * N ^ 2)) denEv
      let odBase := 16 * w + 48 * N
      let odShiftNum :=
        if N ≤ 2 * h then 400 * N ^ 3 + 200 * N ^ 2 + (2 * h - N) * odBase
        else 400 * N ^ 3 + 200 * N ^ 2 - (N - 2 * h) * odBase
      (evHi + natCeilDiv (dyadicK * odShiftNum) denOd) - dyadicK * N
  | .B6 =>
      let sqQ := safeFloorSqrt (N * dyadicQ ^ 2)
      let denEv := 128000 * N ^ 3 * sqQ
      let denOd := 128000 * N ^ 3
      let evHi :=
        natCeilDiv
          (dyadicK * dyadicQ *
            (448 * w ^ 3 + 3223 * N * w ^ 2 + 12501 * N ^ 2 * w + 26019 * N ^ 3))
          denEv
      let odBase := 1264 * w ^ 2 + 5360 * N * w + 16092 * N ^ 2
      let odShiftNum :=
        if N ≤ 2 * h then 128000 * N ^ 5 + 64000 * N ^ 3 + (2 * h - N) * odBase
        else 128000 * N ^ 5 + 64000 * N ^ 3 - (N - 2 * h) * odBase
      (evHi + natCeilDiv (dyadicK * odShiftNum) denOd) - dyadicK * N ^ 2

/-- Right-to-left monotone clamping `B_r(h, N) = min_{h ≤ h' ≤ N} min(K, cand(h'))`. -/
def buildTermRowAux (candFn : ℕ → ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, best, acc =>
      let b' := min best (candFn 0)
      b' :: acc
  | h + 1, best, acc =>
      let b' := min best (candFn (h + 1))
      buildTermRowAux candFn h b' (b' :: acc)

def buildTermRow (mode : EnvelopeMode) (N : ℕ) : List ℕ :=
  buildTermRowAux (terminalCand mode N) N dyadicK []

/-- Single-pass `O(n)` backward DP update from `n + 1` to `n` at dyadic scale `scaleN`. -/
def dpStepRowAux (n scaleN : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | _, [_] => []
  | h, u0 :: u1 :: rest =>
      max (natCeilDiv (scaleN * h) n) (u0 + u1) :: dpStepRowAux n scaleN (h + 1) (u1 :: rest)

def dpRunSteps : ℕ → ℕ → ℕ → List ℕ → List ℕ × ℕ
  | 0, _, scalePrev, row => (row, scalePrev)
  | steps + 1, n, scalePrev, row =>
      let scaleN := 2 * scalePrev
      dpRunSteps steps (n - 1) scaleN (dpStepRowAux n scaleN 0 row)

/-- Exact zero-float dyadic backward-induction decision predicate certifying `8 C^+(5, 3) < 5 S_8`
from horizon `N ≥ 9`. -/
def certifies53Dyadic (mode : EnvelopeMode) (N : ℕ) : Bool :=
  if N < 9 then false
  else
    let res9 := dpRunSteps (N - 9) (N - 1) dyadicK (buildTermRow mode N)
    let row9 := res9.1
    let scale9 := res9.2
    let scale8 := 2 * scale9
    let cHi := row9.getD 5 0 + row9.getD 6 0
    decide (8 * cHi < 5 * scale8)

/-! ## 3. Catalan–Wallis Infinite `TOSS` Family, `J_r(n)` Dichotomy, & `√(2/π)` First-Passage Barrier -/

/-- The Weierstrass sine rational map `s(w) = 2w / (1 + w^2)`. -/
noncomputable def weierstrassSin (w : ℝ) : ℝ :=
  2 * w / (1 + w ^ 2)

/-- Integrand `F_{n, r}(w) = (2w / (1 + w^2))^n w^{r - 1}` of `J_r(n)`. -/
noncomputable def jIntegrand (r n : ℕ) (w : ℝ) : ℝ :=
  weierstrassSin w ^ n * w ^ (r - 1)

/-- Canonical Weierstrass integral `J_r(n) = ∫_0^1 (2w / (1 + w^2))^n w^{r - 1} dw`. -/
noncomputable def JInt (r n : ℕ) : ℝ :=
  ∫ w in (0 : ℝ)..1, jIntegrand r n w

/-- Integrand of the parametric first-passage harmonic kernel `Φ_{S^*}(m, S)`. -/
noncomputable def phiHitIntegrand (m k : ℕ) (w : ℝ) : ℝ :=
  weierstrassSin w ^ (m - 1) * (2 * (1 - w ^ 2) / (1 + w ^ 2) ^ 2) * w ^ k

/-- Parametric first-passage harmonic kernel `phiHit m k = ∫_0^1 s(w)^{m-1} s'(w) w^k dw`. -/
noncomputable def phiHit (m k : ℕ) : ℝ :=
  ∫ w in (0 : ℝ)..1, phiHitIntegrand m k w

/-- Pure rational shifted Wallis sequence `B_m = 4^{2m} / ((m + 1/4) C(2m, m)^2)`. -/
def wallisB (m : ℕ) : ℚ :=
  (4 : ℚ) ^ (2 * m) / (((m : ℚ) + 1 / 4) * (Nat.choose (2 * m) m : ℚ) ^ 2)

/-! ## 4. Decaying Tail `U_tail`, Taylor–Lagrange Drift, Crossing Barrier, `n = 8` Refutation, & SWAR -/

/-- Decaying left-tail supermartingale kernel
`U_tail(m, S) = (9 / 25) * (√(S^2 + 5 m) + (19 / 20) S) / m`. -/
noncomputable def uTail (m : ℕ) (S : ℝ) : ℝ :=
  (9 / 25 : ℝ) * (Real.sqrt (S ^ 2 + 5 * (m : ℝ)) + (19 / 20 : ℝ) * S) / (m : ℝ)

/-- Shepp's continuous Brownian optimal-stopping differential operator on real polynomials:
`L(p) = p'' - X p' - p`. -/
noncomputable def sheppPolyOp (p : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.derivative (Polynomial.derivative p) - Polynomial.X * Polynomial.derivative p - p

/-- Even Hermite–Shepp partial sum `E_K(X) = ∑_{j=0}^K X^{2j} / (2j)!!`. -/
noncomputable def sheppEvenPoly (K : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (K + 1),
    Polynomial.C (1 / ((2 * j).doubleFactorial : ℝ)) * Polynomial.X ^ (2 * j)

/-- Odd Hermite–Shepp partial sum `O_K(X) = ∑_{j=0}^K X^{2j+1} / (2j+1)!!`. -/
noncomputable def sheppOddPoly (K : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (K + 1),
    Polynomial.C (1 / ((2 * j + 1).doubleFactorial : ℝ)) * Polynomial.X ^ (2 * j + 1)

/-- Self-similar discrete ansatz `u_p(m, S) = m^{-1/2} p(S / √m)` for a polynomial `p`. -/
noncomputable def polyAnsatz (p : Polynomial ℝ) (m : ℕ) (S : ℝ) : ℝ :=
  p.eval (S / Real.sqrt (m : ℝ)) / Real.sqrt (m : ℝ)

/-- One-step discrete drift `Δ u_p(m, S) = (u_p(m+1, S+1) + u_p(m+1, S-1))/2 - u_p(m, S)`. -/
noncomputable def polyDiscreteDrift (p : Polynomial ℝ) (m : ℕ) (S : ℝ) : ℝ :=
  (polyAnsatz p (m + 1) (S + 1) + polyAnsatz p (m + 1) (S - 1)) / 2 - polyAnsatz p m S

/-- Self-similar one-variable profile `(9/25) (√(z^2 + 5) + (19/20) z)` of the decaying tail
`uTail m S = uTailProfile (S / √m) / √m`. -/
noncomputable def uTailProfile (z : ℝ) : ℝ :=
  (9 / 25 : ℝ) * (Real.sqrt (z ^ 2 + 5) + (19 / 20 : ℝ) * z)

/-- Glued upper terminal envelope process at toss `m` and heads `h` combining the closed-form
quadratic stopping region `S > 0 ∧ S^2 ≥ 2 m + 1`, the left-tail branch switch at `z = -3.2`,
and `min (polyAnsatz pSup m S) (uTail m S)` on the interior band. -/
noncomputable def gluedUpperVal (pSup : Polynomial ℝ) (m h : ℕ) : ℝ :=
  let S : ℝ := 2 * (h : ℝ) - (m : ℝ)
  if 0 < S ∧ 2 * (m : ℝ) + 1 ≤ S ^ 2 then (h : ℝ) / m
  else if S ≤ -(16 / 5 : ℝ) * Real.sqrt (m : ℝ) then 1 / 2 + uTail m S / 2
  else 1 / 2 + min (polyAnsatz pSup m S) (uTail m S) / 2

/-- Glued lower terminal envelope process at toss `m` and heads `h` combining `1 / 2`, immediate
stopping `h / m`, and `1 / 2 + polyAnsatz pSub m S / 2` across the active band `-3.1 < z < 0.84`. -/
noncomputable def gluedLowerVal (pSub : Polynomial ℝ) (m h : ℕ) : ℝ :=
  let S : ℝ := 2 * (h : ℝ) - (m : ℝ)
  max (1 / 2 : ℝ)
    (max ((h : ℝ) / m)
      (if -(31 / 10 : ℝ) * Real.sqrt (m : ℝ) < S ∧ S < (21 / 25 : ℝ) * Real.sqrt (m : ℝ) then
        1 / 2 + polyAnsatz pSub m S / 2
      else 1 / 2))

section CrossingBarrier

open Classical

/-- Distance from a real number `x` to the nearest integer `dist(x, ℤ)`. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

/-- Parity-filtered uncertain set `𝒰_η(X) = {2 ≤ n ≤ X : n ≡ η (mod 2), dist(h̃(n), ℤ) ≤ C n^{-γ}}`. -/
noncomputable def uncertainSetParity (hTilde : ℕ → ℝ) (C γ : ℝ) (η : Fin 2) (X : ℕ) : Finset ℕ :=
  (Finset.Icc 2 X).filter fun n =>
    n % 2 = η.val ∧ distToInt (hTilde n) ≤ C * (n : ℝ) ^ (-γ)

/-- Full uncertain set `𝒰(X) = {2 ≤ n ≤ X : dist(h̃(n), ℤ) ≤ C n^{-γ}}`. -/
noncomputable def uncertainSet (hTilde : ℕ → ℝ) (C γ : ℝ) (X : ℕ) : Finset ℕ :=
  (Finset.Icc 2 X).filter fun n =>
    distToInt (hTilde n) ≤ C * (n : ℝ) ^ (-γ)

/-- Asymptotic threshold approximation `h̃(n) = n/2 + (α/2)√n - 1/4 + R(n)`. -/
noncomputable def approxThreshold (α : ℝ) (R : ℝ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / 2 + (α / 2) * Real.sqrt (n : ℝ) - 1 / 4 + R (n : ℝ)

/-- Elton's 3-term continuous threshold approximation
`h_Elton(α, c₁, n) = (n + α √n - 1/2 + c₁ n^(-1/4)) / 2`. -/
noncomputable def eltonThreeTerm (α c₁ : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + α * Real.sqrt (n : ℝ) - 1 / 2 + c₁ * (n : ℝ) ^ (-(1 / 4 : ℝ))) / 2

end CrossingBarrier

/-- Bit stride per slot in the zero-loop SWAR big-int engine. -/
def swarStride : ℕ := 96

/-- Value-width bit index (guard bit `2^66`) used in borrow-free `SWAR_MAX`. -/
def swarValBits : ℕ := 66

/-- Single-slot mask `2^66 - 1` (`SLOT_MASK`). -/
def swarSlotMask : ℕ := 2 ^ swarValBits - 1

/-- Pack `cnt` slot values `f 0, ..., f (cnt - 1)` into one `ℕ` at bit stride `96`. -/
def swarPack (cnt : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ k ∈ Finset.range cnt, f k * 2 ^ (k * swarStride)

/-- Extract slot `k` (lower `66` bits at stride `96 * k`). -/
def swarSlot (p k : ℕ) : ℕ :=
  (p >>> (k * swarStride)) &&& swarSlotMask

/-- Packed all-ones mask `∑_{k < cnt} 2^{96 k}` (`ones`). -/
def swarOnes (cnt : ℕ) : ℕ :=
  swarPack cnt (fun _ => 1)

/-- Packed slot-value mask `∑_{k < cnt} (2^66 - 1) 2^{96 k}` (`vmask`). -/
def swarVmask (cnt : ℕ) : ℕ :=
  swarPack cnt (fun _ => swarSlotMask)

/-- Packed bit-0-clearing mask `∑_{k < cnt} (2^96 - 2) 2^{96 k}`. -/
def swarKeepMask (cnt : ℕ) : ℕ :=
  swarPack cnt (fun _ => 2 ^ swarStride - 2)

/-- Packed 66-bit-lane bit-0-clearing mask `∑_{k < cnt} (2^66 - 2) 2^{96 k}` (`keep_tbl`). -/
def swarSlotKeepMask (cnt : ℕ) : ℕ :=
  swarPack cnt (fun _ => swarSlotMask - 1)

/-- Borrow-free bit-66 `SWAR_MAX` operation. -/
def swarMax (cnt pa pb : ℕ) : ℕ :=
  let ones := swarOnes cnt
  let vmask := swarVmask cnt
  let diff := (pa ||| (ones <<< swarValBits)) - pb
  let geBits := (diff >>> swarValBits) &&& ones
  let sel := (geBits <<< swarValBits) - geBits
  (pa &&& sel) ||| (pb &&& (vmask ^^^ sel))

/-- Shepp's (1969) optimal-stopping boundary function
`F(x) = (1 - x^2) exp(x^2 / 2) (√(π / 2) + ∫_0^x exp(-t^2 / 2) dt) - x`,
whose unique non-negative root is Shepp's constant `α ≈ 0.83992367569237...`. -/
noncomputable def sheppFn (x : ℝ) : ℝ :=
  (1 - x ^ 2) * Real.exp (x ^ 2 / 2) *
    (Real.sqrt (Real.pi / 2) + ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2 / 2))) - x

/-- Degree-56 Hermite–Shepp upper terminal envelope polynomial `g_sup` for horizons `m ≥ 95,001`. -/
noncomputable def e1PolySup : Polynomial ℝ :=
  Polynomial.C (3692 / 10000 : ℝ) * sheppEvenPoly 28 +
  Polynomial.C (25 / 10000 : ℝ) * sheppEvenPoly 6 +
  Polynomial.C (8 / 10000 : ℝ) +
  Polynomial.C (2946 / 10000 : ℝ) * sheppOddPoly 27

/-- Degree-55 Hermite–Shepp lower terminal envelope polynomial `g_sub` for horizons `m ≥ 95,001`. -/
noncomputable def e1PolySub : Polynomial ℝ :=
  Polynomial.C (3691 / 10000 : ℝ) * sheppEvenPoly 27 -
  Polynomial.C (15 / 10000 : ℝ) * sheppEvenPoly 6 -
  Polynomial.C (6 / 10000 : ℝ) +
  Polynomial.C (2945 / 10000 : ℝ) * sheppOddPoly 27

end ChowRobbins
