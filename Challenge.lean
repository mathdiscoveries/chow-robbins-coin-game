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
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Palomar Challenge: Chow–Robbins Coin Game (`ChowRobbins`)

Standalone statement-first specification for the Chow–Robbins (1965) fair coin-tossing
optimal stopping problem. Defines the finite- and infinite-horizon optimal stopping model,
exact real backward-DP upper envelopes, the polynomial sum-of-squares supermartingale hierarchy
(`Φ_b`, `Ψ_3`, `Ψ_4`, `Ψ_6^{(7/8)}`), exact dyadic minimal-horizon predicates for `(5, 3)`, the
Weierstrass integral `J_r(n)` and Wallis sequence `B_m`, the decaying tail kernel `U_tail`,
Shepp's differential operator, glued terminal envelopes `W_m` and `Z_m`, the parity-filtered
uncertain sets `𝒰_η(X)` and `𝒰(X)`, Elton's 3-term threshold formula, and 96-bit-stride SWAR
arithmetic, and states all 97 compared theorems (`comparator.json`).
Generated and checked by AI systems.
-/

@[expose] public section

namespace ChowRobbins

/-! ## 1. Optimal Stopping Model, Bellman Equation, Structural Bounds, & Backward DP -/
/-- A stopping policy with at most `k` remaining coin tosses. -/
inductive StoppingTree : ℕ → Type
  | stop {k : ℕ} : StoppingTree k
  | toss {k : ℕ} (onHeads onTails : StoppingTree k) : StoppingTree (k + 1)
/-- Expected payoff `E[H_τ / τ]` of a `k`-step stopping tree starting from `(h, n)`. -/
noncomputable def treePayoff : {k : ℕ} → StoppingTree k → ℕ → ℕ → ℝ
  | _, .stop, h, n => (h : ℝ) / n
  | _, .toss tH tT, h, n =>
      (treePayoff tH (h + 1) (n + 1) + treePayoff tT h (n + 1)) / 2
/-- Stopped `(heads, tosses)` pair along an explicit coin path `ω : Fin k → Bool` (`true` = heads, `false` = tails). -/
def treeStoppedState : {k : ℕ} → StoppingTree k → (Fin k → Bool) → ℕ → ℕ → ℕ × ℕ
  | _, .stop, _, h, n => (h, n)
  | _, .toss tH tT, ω, h, n =>
      if ω 0 then
        treeStoppedState tH (fun i => ω i.succ) (h + 1) (n + 1)
      else
        treeStoppedState tT (fun i => ω i.succ) h (n + 1)
/-- `treePayoff` equals the exact uniform sample-path average over `{false, true}^k`. -/
theorem treePayoff_eq_uniform_avg :
    ∀ {k : ℕ} (τ : StoppingTree k) (h n : ℕ),
      treePayoff τ h n =
        (1 / (2 : ℝ) ^ k) *
          ∑ ω : Fin k → Bool,
            ((treeStoppedState τ ω h n).1 : ℝ) / (treeStoppedState τ ω h n).2 := by sorry
/-- Exact `k`-step finite-horizon optimal value starting from `h` heads in `n` tosses. -/
noncomputable def valHoriz : ℕ → ℕ → ℕ → ℝ
  | 0, h, n => (h : ℝ) / n
  | k + 1, h, n =>
      max ((h : ℝ) / n) ((valHoriz k (h + 1) (n + 1) + valHoriz k h (n + 1)) / 2)
/-- Every `k`-step stopping tree achieves expected payoff at most `valHoriz k h n`. -/
theorem treePayoff_le_valHoriz :
    ∀ {k : ℕ} (τ : StoppingTree k) (h n : ℕ), treePayoff τ h n ≤ valHoriz k h n := by sorry
/-- Canonical backward-induction optimal stopping tree for horizon `k` at `(h, n)`. -/
noncomputable def optTree : (k : ℕ) → ℕ → ℕ → StoppingTree k
  | 0, _, _ => .stop
  | k + 1, h, n =>
      let _ := Classical.propDecidable
      if (valHoriz k (h + 1) (n + 1) + valHoriz k h (n + 1)) / 2 ≤ (h : ℝ) / n then
        .stop
      else
        .toss (optTree k (h + 1) (n + 1)) (optTree k h (n + 1))
/-- `optTree k h n` attains `valHoriz k h n` exactly. -/
theorem treePayoff_optTree :
    ∀ (k h n : ℕ), treePayoff (optTree k h n) h n = valHoriz k h n := by sorry
/-- Canonical infinite-horizon Chow–Robbins value at `h` heads in `n` total tosses. -/
noncomputable def valAt (h n : ℕ) : ℝ :=
  ⨆ k : ℕ, valHoriz k h n
/-- Infinite-horizon continuation value `C` at `h` heads in `n` total tosses. -/
noncomputable def contAt (h n : ℕ) : ℝ :=
  (valAt (h + 1) (n + 1) + valAt h (n + 1)) / 2
/-- `(heads, tails)`-indexed Chow–Robbins value `V(h, t)` (`V(0, 0) = (1 + V(0, 1)) / 2` and `V(h, t) = valAt h (h + t)` for `h + t ≥ 1`). -/
noncomputable def chowRobbinsVal (h t : ℕ) : ℝ :=
  if h + t = 0 then (1 + valAt 0 1) / 2 else valAt h (h + t)
/-- `(heads, tails)`-indexed continuation value `C(h, t) = contAt h (h + t)`. -/
noncomputable def contVal (h t : ℕ) : ℝ :=
  contAt h (h + t)
theorem chowRobbinsVal_zero_zero :
    contAt 0 0 = (1 + valAt 0 1) / 2 ∧ valAt 0 0 = (1 + valAt 0 1) / 2 ∧
      chowRobbinsVal 0 0 = (1 + valAt 0 1) / 2 := by sorry
/-- Infinite-horizon Bellman Optimality Equation for the Chow–Robbins coin game. -/
theorem valAt_bellman {h n : ℕ} (hle : h ≤ n) :
    valAt h n = max ((h : ℝ) / n) (contAt h n) := by sorry
theorem chowRobbinsVal_bellman {h t : ℕ} (hpos : 1 ≤ h + t) :
    chowRobbinsVal h t = max ((h : ℝ) / (h + t : ℕ)) (contVal h t) := by sorry
/-- `(heads, tails)` monotonicity in heads: `V(h, t + 1) ≤ V(h + 1, t)`. -/
theorem chowRobbinsVal_mono_heads (h t : ℕ) :
    chowRobbinsVal h (t + 1) ≤ chowRobbinsVal (h + 1) t := by sorry
/-- Universal lower bound `1 / 2 ≤ valAt h n` for `1 ≤ n` and `h ≤ n`. -/
theorem half_le_valAt {h n : ℕ} (hn : 1 ≤ n) (hle : h ≤ n) :
    (1 / 2 : ℝ) ≤ valAt h n := by sorry
/-- Universal lower bound `1 / 2 ≤ contAt h n` for continuation values (`h ≤ n`). -/
theorem half_le_contAt {h n : ℕ} (hle : h ≤ n) :
    (1 / 2 : ℝ) ≤ contAt h n := by sorry
/-- An adapted infinite-horizon stopping rule on fair coin sequences: at step `k`, decides whether to stop based solely on the observed history `Fin k → Bool`. -/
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
/-- Finite-cutoff non-negative supermartingale upper bound on adapted stopping rules: If `M_proc` is non-negative (`0 ≤ M_proc m S`), majorizes `h / m` on reachable states, and is a discrete supermartingale for all `m ≥ N`, then `stoppedPayoffSum σ K h m ≤ M_proc m (2*h - m)` for every finite cutoff horizon `K`, proved by induction on `K` using `0 ≤ M_proc` on unstopped paths at horizon `m + K` (without formalizing an unbounded stopping-time limit or Fatou passage). -/
theorem nonneg_supermartingale_ost_rule
    {M_proc : ℕ → ℤ → ℝ} {N : ℕ}
    (hnonneg : ∀ m ≥ N, ∀ S : ℤ, 0 ≤ M_proc m S)
    (hmaj : ∀ m ≥ N, ∀ h ≤ m, (h : ℝ) / m ≤ M_proc m (2 * (h : ℤ) - m))
    (hsuper : ∀ m ≥ N, ∀ S : ℤ,
      (M_proc (m + 1) (S + 1) + M_proc (m + 1) (S - 1)) / 2 ≤ M_proc m S) :
    ∀ (K : ℕ) (σ : StoppingRule) {h m : ℕ},
      N ≤ m → h ≤ m → stoppedPayoffSum σ K h m ≤ M_proc m (2 * (h : ℤ) - m) := by sorry
/-- Canonical `valAt` non-negative supermartingale upper bound: Any non-negative discrete supermartingale `M_proc` majorizing `h / m` for `m ≥ N` satisfies `0 ≤ M_proc N (2 * h - N)` and `valAt h N ≤ min 1 (M_proc N (2 * h - N))` for all `h ≤ N`. -/
theorem nonneg_supermartingale_ost_upper
    {M_proc : ℕ → ℤ → ℝ} {N h : ℕ} (hle : h ≤ N)
    (hnonneg : ∀ m ≥ N, ∀ S : ℤ, 0 ≤ M_proc m S)
    (hmaj : ∀ m ≥ N, ∀ h' ≤ m, (h' : ℝ) / m ≤ M_proc m (2 * (h' : ℤ) - m))
    (hsuper : ∀ m ≥ N, ∀ S : ℤ,
      (M_proc (m + 1) (S + 1) + M_proc (m + 1) (S - 1)) / 2 ≤ M_proc m S) :
    0 ≤ M_proc N (2 * (h : ℤ) - N) ∧ valAt h N ≤ min 1 (M_proc N (2 * (h : ℤ) - N)) := by sorry
/-- Dvoretzky continuous-tangency stopping lemma: If a real-state function `ψ` majorizes the payoff (`S / m ≤ ψ m S` for every real `S` and every time `m ≥ n + 1`), is a supermartingale at every time `m ≥ n + 1` (`(ψ (m + 1) (S + 1) + ψ (m + 1) (S - 1)) / 2 ≤ ψ m S`), has strictly negative drift at `(n, s₀)`, and is tangent to `s₀ / n` at `(n, s₀)` (`ψ n s₀ ≤ s₀ / n`), then every integer state `(h, n)` with `1 ≤ n`, `h ≤ n` and `2*h - n ≥ s₀` satisfies `contAt h n < h / n` and `valAt h n = h / n`. -/
theorem stop_of_real_supermartingale_tangent
    {ψ : ℕ → ℝ → ℝ} {n h : ℕ} {s₀ : ℝ}
    (hn : 1 ≤ n) (hle : h ≤ n)
    (hs_ge : s₀ ≤ 2 * (h : ℝ) - (n : ℝ))
    (hmaj : ∀ m ≥ n + 1, ∀ S : ℝ, S / (m : ℝ) ≤ ψ m S)
    (hsuper : ∀ m ≥ n + 1, ∀ S : ℝ, (ψ (m + 1) (S + 1) + ψ (m + 1) (S - 1)) / 2 ≤ ψ m S)
    (htang : ψ n s₀ ≤ s₀ / (n : ℝ))
    (hdrift : (ψ (n + 1) (s₀ + 1) + ψ (n + 1) (s₀ - 1)) / 2 < ψ n s₀) :
    contAt h n < (h : ℝ) / n ∧ valAt h n = (h : ℝ) / n := by sorry
/-- One-step Bellman upper operator at toss `n`. -/
noncomputable def backwardStep (n : ℕ) (uNext : ℕ → ℝ) (h : ℕ) : ℝ :=
  max ((h : ℝ) / n) ((uNext (h + 1) + uNext h) / 2)
/-- Soundness of outward-rounded finite backward dynamic programming from horizon `N`: if `U N` upper-bounds `valAt · N` and each step `U n` upper-bounds `backwardStep n (U (n + 1))`, then `U n h` upper-bounds `valAt h n` across all `n₀ ≤ n ≤ N` and `h ≤ n`. -/
theorem backward_upper_from_horizon
    {U : ℕ → ℕ → ℝ} {n₀ N : ℕ}
    (hterm : ∀ h ≤ N, valAt h N ≤ U N h)
    (hstep : ∀ n, n₀ ≤ n → n < N → ∀ h ≤ n, backwardStep n (U (n + 1)) h ≤ U n h) :
    ∀ {n h : ℕ}, n₀ ≤ n → n ≤ N → h ≤ n → valAt h n ≤ U n h := by sorry
/-- Exact real-valued backward-induction upper envelope stepping `steps` times down from terminal row `uTerm N` to toss `n`. -/
noncomputable def upperDPSteps (uTerm : ℕ → ℕ → ℝ) (N : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, h => uTerm N h
  | steps + 1, n, h => backwardStep n (upperDPSteps uTerm N steps (n + 1)) h
/-- Exact real-valued backward-induction upper envelope at `(n, h)` from horizon `N` (`n ≤ N`). -/
noncomputable def upperDP (uTerm : ℕ → ℕ → ℝ) (N n h : ℕ) : ℝ :=
  upperDPSteps uTerm N (N - n) n h
/-- Exact real-valued backward-induction horizon monotonicity: for any non-negative discrete supermartingale `M_proc` majorizing `h / m` for `m ≥ N`, exact backward induction from `uTerm m h := min 1 (M_proc m (2 * h - m))` upper-bounds `valAt h n` and is antitone (non-increasing) as the terminal horizon increases from `N` to `N + 1`, at every state `(h, n)` with `1 ≤ n₀ ≤ n ≤ N` and `h ≤ n`. -/
theorem upperDP_antitone_horizon
    {M_proc : ℕ → ℤ → ℝ} {n₀ N : ℕ}
    (hn₀ : 1 ≤ n₀) (hN : n₀ ≤ N)
    (hnonneg : ∀ m ≥ N, ∀ S : ℤ, 0 ≤ M_proc m S)
    (hmaj : ∀ m ≥ N, ∀ h ≤ m, (h : ℝ) / m ≤ M_proc m (2 * (h : ℤ) - m))
    (hsuper : ∀ m ≥ N, ∀ S : ℤ,
      (M_proc (m + 1) (S + 1) + M_proc (m + 1) (S - 1)) / 2 ≤ M_proc m S) :
    let uTerm : ℕ → ℕ → ℝ := fun m h => min 1 (M_proc m (2 * (h : ℤ) - m))
    ∀ {n h : ℕ}, n₀ ≤ n → n ≤ N → h ≤ n →
      valAt h n ≤ upperDP uTerm N n h ∧
        upperDP uTerm (N + 1) n h ≤ upperDP uTerm N n h := by sorry

/-! ## 2. Polynomial SOS Supermartingales, Exact Minimal Horizons, & `V(5, 3) = 5 / 8` -/
/-- Quadratic parametric supermartingale kernel `Φ_b(m, S) = (S^2 + b m) / (2 √b m^{3/2})`. -/
noncomputable def phiB (b : ℝ) (m : ℕ) (S : ℝ) : ℝ :=
  (S ^ 2 + b * (m : ℝ)) / (2 * Real.sqrt b * (m : ℝ) * Real.sqrt (m : ℝ))
theorem phiB_pos {b : ℝ} {m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (S : ℝ) :
    0 < phiB b m S := by sorry
theorem phiB_majorizes {b : ℝ} {m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (S : ℝ) :
    S / (m : ℝ) ≤ phiB b m S := by sorry
theorem phiB_strict_supermartingale {b : ℝ} {m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (S : ℝ) :
    (phiB b (m + 1) (S + 1) + phiB b (m + 1) (S - 1)) / 2 < phiB b m S := by sorry
/-- Unconditional closed-form quadratic stopping dominance for every state with `1 ≤ n`, `h ≤ n`, `s = 2h - n > 0` and `s^2 ≥ 2n + 1`: `contAt h n < h / n`, `valAt h n = h / n`, and `contAt h n ≤ 1/2 + √(s^2 + 1) / (2(n + 1))`. -/
theorem closed_form_stop_quadratic {h n : ℕ}
    (hn : 1 ≤ n) (hle : h ≤ n)
    (hs_pos : 0 < 2 * (h : ℤ) - (n : ℤ))
    (hs_sq : 2 * (n : ℤ) + 1 ≤ (2 * (h : ℤ) - (n : ℤ)) ^ 2) :
    contAt h n ≤
        1 / 2 + Real.sqrt ((2 * (h : ℝ) - (n : ℝ)) ^ 2 + 1) / (2 * ((n : ℝ) + 1)) ∧
      contAt h n < (h : ℝ) / n ∧
      valAt h n = (h : ℝ) / n := by sorry
/-- Cubic-quadratic supermartingale kernel `Ψ_3(m, S) = S / (3m) + (S^2 + 3m) / √(27 m^3)`. -/
noncomputable def psi3 (m : ℕ) (S : ℝ) : ℝ :=
  S / (3 * (m : ℝ)) + (S ^ 2 + 3 * (m : ℝ)) / Real.sqrt (27 * (m : ℝ) ^ 3)
theorem psi3_pos {m : ℕ} (hm : 1 ≤ m) (S : ℝ) : 0 < psi3 m S := by sorry
theorem psi3_majorizes {m : ℕ} (hm : 1 ≤ m) (S : ℝ) : S / (m : ℝ) ≤ psi3 m S := by sorry
theorem psi3_strict_supermartingale {m : ℕ} (hm : 1 ≤ m) (S : ℝ) :
    (psi3 (m + 1) (S + 1) + psi3 (m + 1) (S - 1)) / 2 < psi3 m S := by sorry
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
/-- Verified-by-guard structural floor square root: is designed to coincide with `⌊√n⌋` for `n < 4^260` (a design note, not a Lean theorem) while guaranteeing `1 ≤ safeFloorSqrt n` (`n ≥ 1`) and `(safeFloorSqrt n)^2 ≤ n` unconditionally. -/
def safeFloorSqrt (n : ℕ) : ℕ :=
  let r := isqrtNewton n 40 (bitHalfGuess 260 n 1)
  if 1 ≤ r ∧ r * r ≤ n then r else if 1 ≤ n then 1 else 0
/-- Degree-4 polynomial SOS supermartingale kernel `Ψ_4(m, S)` defined by `200 Ψ_4(m, S) = (9 S^4 + 36 m S^2 + 92 m^2) / m^{5/2} + (16 S^3 + 48 m S) / m^2`. -/
noncomputable def psi4 (m : ℕ) (S : ℝ) : ℝ :=
  ((9 * S ^ 4 + 36 * (m : ℝ) * S ^ 2 + 92 * (m : ℝ) ^ 2) /
      ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) +
    (16 * S ^ 3 + 48 * (m : ℝ) * S) / (m : ℝ) ^ 2) / 200
theorem psi4_pos {m : ℕ} (hm : 1 ≤ m) (S : ℝ) : 0 < psi4 m S := by sorry
theorem psi4_majorizes {m : ℕ} (hm : 1 ≤ m) (S : ℝ) : S / (m : ℝ) ≤ psi4 m S := by sorry
theorem psi4_strict_supermartingale {m : ℕ} (hm : 1 ≤ m) (S : ℝ) :
    (psi4 (m + 1) (S + 1) + psi4 (m + 1) (S - 1)) / 2 < psi4 m S := by sorry
/-- Degree-2 Shepp supermartingale sharpness (`deg2_shepp_supermartingale_ge_sqrt2`): Any quadratic `P_2(t) = a_2 t^2 + a_1 t + a_0` satisfying `t ≤ P_2(t)` on `ℝ`, tangency `P_2(t_0) = t_0` at `t_0 > 0`, and non-positive Shepp drift `P_2''(t) - t P_2'(t) - P_2(t) ≤ 0` on `ℝ` must have `2 ≤ t_0 ^ 2` and `√2 ≤ t_0`. -/
theorem deg2_shepp_supermartingale_ge_sqrt2
    {a₂ a₁ a₀ t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hmaj : ∀ t : ℝ, t ≤ a₂ * t ^ 2 + a₁ * t + a₀)
    (htang : a₂ * t₀ ^ 2 + a₁ * t₀ + a₀ = t₀)
    (hdrift : ∀ t : ℝ, 2 * a₂ - t * (2 * a₂ * t + a₁) - (a₂ * t ^ 2 + a₁ * t + a₀) ≤ 0) :
    2 ≤ t₀ ^ 2 ∧ Real.sqrt 2 ≤ t₀ := by sorry
/-- Degree-6 tangent supermartingale kernel `Ψ_6^{(7/8)}(m, S)` defined by `64,000 Ψ_6^{(7/8)}(m, S) = (448 S^6 + 3223 m S^4 + 12501 m^2 S^2 + 26019 m^3) / m^{7/2} + (1264 S^5 + 5360 m S^3 + 16092 m^2 S) / m^3`. -/
noncomputable def psi6 (m : ℕ) (S : ℝ) : ℝ :=
  ((448 * S ^ 6 + 3223 * (m : ℝ) * S ^ 4 + 12501 * (m : ℝ) ^ 2 * S ^ 2 +
        26019 * (m : ℝ) ^ 3) /
      ((m : ℝ) ^ 3 * Real.sqrt (m : ℝ)) +
    (1264 * S ^ 5 + 5360 * (m : ℝ) * S ^ 3 + 16092 * (m : ℝ) ^ 2 * S) /
      (m : ℝ) ^ 3) / 64000
theorem psi6_pos {m : ℕ} (hm : 1 ≤ m) (S : ℝ) : 0 < psi6 m S := by sorry
theorem psi6_majorizes {m : ℕ} (hm : 1 ≤ m) (S : ℝ) : S / (m : ℝ) ≤ psi6 m S := by sorry
theorem psi6_tangent_seven_eighths {m : ℕ} (hm : 1 ≤ m) :
    psi6 m ((7 / 8 : ℝ) * Real.sqrt (m : ℝ)) =
      ((7 / 8 : ℝ) * Real.sqrt (m : ℝ)) / (m : ℝ) := by sorry
theorem psi6_strict_supermartingale {m : ℕ} (hm : 1 ≤ m) (S : ℝ) :
    (psi6 (m + 1) (S + 1) + psi6 (m + 1) (S - 1)) / 2 < psi6 m S := by sorry
/-- All-`n` closed-form stopping region `64 (2h - n)^2 ≥ 49 n` (`2h - n > 0`), certifying `contAt h n < h / n` and `valAt h n = h / n` for every `1 ≤ n` and `h ≤ n`. -/
theorem closed_form_stop_seven_eighths {h n : ℕ}
    (hn : 1 ≤ n) (hle : h ≤ n)
    (hs_pos : 0 < 2 * (h : ℤ) - (n : ℤ))
    (hs_sq : 49 * (n : ℤ) ≤ 64 * (2 * (h : ℤ) - (n : ℤ)) ^ 2) :
    contAt h n < (h : ℝ) / n ∧ valAt h n = (h : ℝ) / n := by sorry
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
/-- Exact zero-float dyadic backward-induction decision predicate certifying `8 C^+(5, 3) < 5 S_8` from horizon `N ≥ 9`. -/
def certifies53Dyadic (mode : EnvelopeMode) (N : ℕ) : Bool :=
  if N < 9 then false
  else
    let res9 := dpRunSteps (N - 9) (N - 1) dyadicK (buildTermRow mode N)
    let row9 := res9.1
    let scale9 := res9.2
    let scale8 := 2 * scale9
    let cHi := row9.getD 5 0 + row9.getD 6 0
    decide (8 * cHi < 5 * scale8)
/-- Dyadic horizon transition for `B_6^{(7/8)}` (fails at `26`, passes at `27`). -/
theorem certifies53Dyadic_B6_26 : certifies53Dyadic .B6 26 = false := by sorry
theorem certifies53Dyadic_B6_27 : certifies53Dyadic .B6 27 = true := by sorry
/-- Dyadic horizon transition for `B_4` (fails at `61`, passes at `62`). -/
theorem certifies53Dyadic_B4_61 : certifies53Dyadic .B4 61 = false := by sorry
theorem certifies53Dyadic_B4_62 : certifies53Dyadic .B4 62 = true := by sorry
/-- Dyadic horizon transition for `B_3` (fails at `133`, passes at `134`). -/
theorem certifies53Dyadic_B3_133 : certifies53Dyadic .B3 133 = false := by sorry
theorem certifies53Dyadic_B3_134 : certifies53Dyadic .B3 134 = true := by sorry
/-- Dyadic horizon transition for `B_2` (fails at `317`, passes at `318`). -/
theorem certifies53Dyadic_B2_317 : certifies53Dyadic .B2 317 = false := by sorry
theorem certifies53Dyadic_B2_318 : certifies53Dyadic .B2 318 = true := by sorry
/-- One-step dyadic horizon monotonicity: whenever the terminal candidates at `N` and `N + 1` satisfy the integer discrete supermartingale inequality `terminalCand mode (N + 1) h + terminalCand mode (N + 1) (h + 1) ≤ 2 * terminalCand mode N h` for all `h ≤ N`, certification at horizon `N ≥ 9` implies certification at horizon `N + 1`. -/
theorem certifies53Dyadic_step_mono {mode : EnvelopeMode} {N : ℕ}
    (hN : 9 ≤ N)
    (hstep : ∀ h ≤ N,
      terminalCand mode (N + 1) h + terminalCand mode (N + 1) (h + 1) ≤
        2 * terminalCand mode N h)
    (hcert : certifies53Dyadic mode N = true) :
    certifies53Dyadic mode (N + 1) = true := by sorry
/-- Exact minimal certifying dyadic horizon for `B_6^{(7/8)}`: `27` is the least `N` with `certifies53Dyadic .B6 N = true`. -/
theorem certifies53Dyadic_B6_isLeast :
    IsLeast {N : ℕ | certifies53Dyadic .B6 N = true} 27 := by sorry
/-- Exact minimal certifying dyadic horizon for `B_4`: `62` is the least `N` with `certifies53Dyadic .B4 N = true`. -/
theorem certifies53Dyadic_B4_isLeast :
    IsLeast {N : ℕ | certifies53Dyadic .B4 N = true} 62 := by sorry
/-- Exact minimal certifying dyadic horizon for `B_3`: `134` is the least `N` with `certifies53Dyadic .B3 N = true`. -/
theorem certifies53Dyadic_B3_isLeast :
    IsLeast {N : ℕ | certifies53Dyadic .B3 N = true} 134 := by sorry
/-- Exact minimal certifying dyadic horizon for `B_2`: `318` is the least `N` with `certifies53Dyadic .B2 N = true`. -/
theorem certifies53Dyadic_B2_isLeast :
    IsLeast {N : ℕ | certifies53Dyadic .B2 N = true} 318 := by sorry
/-- Full real-valued soundness of `certifies53Dyadic`: whenever `certifies53Dyadic mode N = true`, the true infinite-horizon continuation value at `(5, 3)` satisfies `contVal 5 3 < 5 / 8`. -/
theorem certifies53Dyadic_sound {mode : EnvelopeMode} {N : ℕ}
    (hcert : certifies53Dyadic mode N = true) :
    contVal 5 3 < (5 : ℝ) / 8 := by sorry
/-- Unconditional in-kernel proof that continuing at `5` heads, `3` tails is strictly suboptimal (`C(5, 3) < 5 / 8`). -/
theorem contVal_five_three_lt_five_eighths : contVal 5 3 < (5 : ℝ) / 8 := by sorry
/-- Unconditional in-kernel proof of the Dvoretzky / Häggström–Wästlund benchmark `V(5, 3) = 5 / 8`. -/
theorem chowRobbinsVal_five_three_eq_five_eighths :
    chowRobbinsVal 5 3 = (5 : ℝ) / 8 := by sorry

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
/-- Strict monotonicity of `jIntegrand r n` on `[0, 1]` for all `r, n ≥ 1`. -/
theorem strictMonoOn_jIntegrand {r n : ℕ} (_hr : 1 ≤ r) (hn : 1 ≤ n) :
    StrictMonoOn (jIntegrand r n) (Set.Icc (0 : ℝ) 1) := by sorry
/-- Pure rational right-endpoint Riemann sum strictly upper-bounds `JInt r n` for every `r ≥ 1`, `n ≥ 1`, and grid size `G ≥ 1`. -/
theorem JInt_lt_right_riemann_sum {r n G : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hG : 1 ≤ G) :
    JInt r n < (1 / (G : ℝ)) * ∑ k ∈ Finset.Icc 1 G, jIntegrand r n ((k : ℝ) / (G : ℝ)) := by sorry
/-- Exact two-term recurrence `(n + r) J_r(n) - n J_{r+1}(n+1) = 1` for all integers `r ≥ 1` and `n ≥ 1`. -/
theorem JInt_two_term_recurrence {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    ((n + r : ℕ) : ℝ) * JInt r n - (n : ℝ) * JInt (r + 1) (n + 1) = 1 := by sorry
/-- Base evaluation `J_1(1) = log 2`. -/
theorem JInt_one_one : JInt 1 1 = Real.log 2 := by sorry
/-- Exact rational evaluation of `J_1(2m + 1)` for every `m ≥ 1`. -/
theorem JInt_one_odd {m : ℕ} (hm : 1 ≤ m) :
    JInt 1 (2 * m + 1) =
      (4 : ℝ) ^ m / (2 * (m : ℝ) * (Nat.choose (2 * m) m : ℝ)) - 1 / (2 * (m : ℝ)) := by sorry
/-- Exact evaluation of `J_1(2m)` for every `m ≥ 1`. -/
theorem JInt_one_even {m : ℕ} (hm : 1 ≤ m) :
    JInt 1 (2 * m) =
      (Nat.choose (2 * m - 2) (m - 1) : ℝ) / (2 : ℝ) ^ (2 * m - 1) * Real.pi -
        1 / (2 * (m : ℝ) - 1) := by sorry
/-- Full 2D parity rationality/irrationality dichotomy for `J_r(n)` across all integers `n > r ≥ 1`. -/
theorem JInt_parity_dichotomy {r n : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    (n % 2 = r % 2 → ∃ q : ℚ, JInt r n = (q : ℝ)) ∧
      (n % 2 ≠ r % 2 →
        (∃ a b : ℚ, 0 < b ∧ JInt r n = (a : ℝ) + (b : ℝ) * Real.pi) ∧ Irrational (JInt r n)) := by sorry
/-- Integrand of the parametric first-passage harmonic kernel `Φ_{S^*}(m, S)`. -/
noncomputable def phiHitIntegrand (m k : ℕ) (w : ℝ) : ℝ :=
  weierstrassSin w ^ (m - 1) * (2 * (1 - w ^ 2) / (1 + w ^ 2) ^ 2) * w ^ k
/-- Parametric first-passage harmonic kernel `phiHit m k = ∫_0^1 s(w)^{m-1} s'(w) w^k dw`. -/
noncomputable def phiHit (m k : ℕ) : ℝ :=
  ∫ w in (0 : ℝ)..1, phiHitIntegrand m k w
/-- Exact harmonic (martingale) identity of `phiHit` across all interior states `k ≥ 1`. -/
theorem phiHit_martingale {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (phiHit (m + 1) (k - 1) + phiHit (m + 1) (k + 1)) / 2 = phiHit m k := by sorry
/-- Integration-by-parts link `phiHit n r = (1 - r J_r(n)) / n` for all `r, n ≥ 1`. -/
theorem phiHit_eq_one_sub_mul_JInt {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    phiHit n r = (1 - (r : ℝ) * JInt r n) / (n : ℝ) := by sorry
/-- Unconditional horizontal first-passage lower bound on `contAt h n` across all `n ≥ 1`, `0 ≤ h ≤ n`, and `r ≥ 1`. -/
theorem first_passage_payoff_le_contAt {h n r : ℕ}
    (hn : 1 ≤ n) (hle : h ≤ n) (hr : 1 ≤ r) :
    (h : ℝ) / n +
        ((r : ℝ) / (2 * (n : ℝ))) * (1 - ((2 * (h : ℤ) - (n : ℤ) + (r : ℤ) : ℤ) : ℝ) * JInt r n) ≤
      contAt h n := by sorry
/-- Corollary: If `1 ≤ n`, `h ≤ n`, `1 ≤ r` and `(2h - n + r) J_r(n) < 1`, then continuing (`TOSS`) is strictly optimal at `(h, n)`. -/
theorem strict_toss_of_first_passage {h n r : ℕ}
    (hn : 1 ≤ n) (hle : h ≤ n) (hr : 1 ≤ r)
    (htoss : ((2 * (h : ℤ) - (n : ℤ) + (r : ℤ) : ℤ) : ℝ) * JInt r n < 1) :
    (h : ℝ) / n < contAt h n ∧ valAt h n = contAt h n := by sorry
/-- Every tied or behind state `2h ≤ n` (`n ≥ 1`) is unconditionally strictly `TOSS`. -/
theorem strict_toss_of_nonpos_excess {h n : ℕ}
    (hn : 1 ≤ n) (hle : 2 * h ≤ n) :
    (h : ℝ) / n < contAt h n ∧ valAt h n = contAt h n := by sorry
/-- Pure rational shifted Wallis sequence `B_m = 4^{2m} / ((m + 1/4) C(2m, m)^2)`. -/
def wallisB (m : ℕ) : ℚ :=
  (4 : ℚ) ^ (2 * m) / (((m : ℚ) + 1 / 4) * (Nat.choose (2 * m) m : ℚ) ^ 2)
/-- Exact polynomial ratio `B_{m+1} / B_m = (16m^3 + 36m^2 + 24m + 4) / (16m^3 + 36m^2 + 24m + 5) < 1` for all `m ≥ 0`. -/
theorem wallisB_ratio (m : ℕ) :
    wallisB (m + 1) / wallisB m =
        (16 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 24 * (m : ℚ) + 4) /
          (16 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 24 * (m : ℚ) + 5) ∧
      wallisB (m + 1) < wallisB m := by sorry
/-- Exact reduced evaluation `B_8 = 4294967296 / 1366504425 > 22 / 7`. -/
theorem wallisB_eight_gt_22_div_7 :
    wallisB 8 = 4294967296 / 1366504425 ∧ (22 / 7 : ℚ) < wallisB 8 := by sorry
/-- Exact reduced evaluation `B_9 = 17179869184 / 5466528925 < 22 / 7`. -/
theorem wallisB_nine_lt_22_div_7 :
    wallisB 9 = 17179869184 / 5466528925 ∧ wallisB 9 < (22 / 7 : ℚ) := by sorry
/-- Unconditional infinite `TOSS` family across **every `n ≥ 19`** (both odd and even) whenever `h ≤ n` and `2h - n ≤ ⌊√⌊7n / 11⌋⌋ - 2`. -/
theorem unconditional_wallis_toss_ge_19 {h n : ℕ}
    (hn : 19 ≤ n) (hle : h ≤ n)
    (hexcess : 2 * (h : ℤ) - (n : ℤ) ≤ (Nat.sqrt (7 * n / 11) : ℤ) - 2) :
    (h : ℝ) / n < contAt h n ∧ valAt h n = contAt h n := by sorry
/-- Universal `√(2 / π)` horizontal first-passage barrier: for every integer `n ≥ 1`, every integer `r ≥ 1`, and every real `s ≥ √(2 / π * n)`, `1 < (s + r) * JInt r n`. Hence, with `s = 2h - n`, the hypothesis `(2h - n + r) J_r(n) < 1` of `strict_toss_of_first_passage` fails for every `r ≥ 1` once `2h - n ≥ √(2n / π)`; this limits that `TOSS` criterion only and makes no statement about the payoff of other stopping rules. -/
theorem horizontal_barrier_no_go_sqrt_two_div_pi
    {r n : ℕ} {s : ℝ}
    (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hs : Real.sqrt (2 / Real.pi * (n : ℝ)) ≤ s) :
    1 < (s + (r : ℝ)) * JInt r n := by sorry

/-! ## 4. Decaying Tail `U_tail`, Taylor–Lagrange Drift, Crossing Barrier, Small-`n` Elton Mismatches, & SWAR -/
/-- Decaying left-tail supermartingale kernel `U_tail(m, S) = (9 / 25) * (√(S^2 + 5 m) + (19 / 20) S) / m`. -/
noncomputable def uTail (m : ℕ) (S : ℝ) : ℝ :=
  (9 / 25 : ℝ) * (Real.sqrt (S ^ 2 + 5 * (m : ℝ)) + (19 / 20 : ℝ) * S) / (m : ℝ)
/-- Global strict positivity `0 < U_tail(m, S)` for all `m ≥ 1` and `S ∈ ℝ`. -/
theorem uTail_pos {m : ℕ} (hm : 1 ≤ m) (S : ℝ) : 0 < uTail m S := by sorry
/-- Majorization `S / m ≤ U_tail(m, S)` for all `m ≥ 1000` and `S ≤ √(2m + 1)`. -/
theorem uTail_majorizes {m : ℕ} {S : ℝ}
    (hm : 1000 ≤ m) (hS : S ≤ Real.sqrt (2 * (m : ℝ) + 1)) :
    S / (m : ℝ) ≤ uTail m S := by sorry
/-- Strict negative discrete drift of `U_tail` for all `m ≥ 1` and `S ≥ 0`. -/
theorem uTail_drift_nonneg {m : ℕ} {S : ℝ} (hm : 1 ≤ m) (hS : 0 ≤ S) :
    (uTail (m + 1) (S + 1) + uTail (m + 1) (S - 1)) / 2 < uTail m S := by sorry
/-- Strict negative discrete drift of `U_tail` on the left tail `S ≤ -2√m` for every `m ≥ 1` via exact positive `ℤ[m, u]` SOS clearing. -/
theorem uTail_drift_left_tail {m : ℕ} {S : ℝ}
    (hm : 1 ≤ m) (hS : S ≤ -2 * Real.sqrt (m : ℝ)) :
    (uTail (m + 1) (S + 1) + uTail (m + 1) (S - 1)) / 2 < uTail m S := by sorry
/-- Shepp's continuous Brownian optimal-stopping differential operator on real polynomials: `L(p) = p'' - X p' - p`. -/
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
/-- Exact Shepp operator identity for even Hermite–Shepp partial sums: `sheppPolyOp (E_K) = -((2K + 1) / (2K)!!) * X^(2K)` for all `K ≥ 0`. -/
theorem sheppPolyOp_even (K : ℕ) :
    sheppPolyOp (sheppEvenPoly K) =
      -Polynomial.C (((2 * K + 1 : ℕ) : ℝ) / ((2 * K).doubleFactorial : ℝ)) *
        Polynomial.X ^ (2 * K) := by sorry
/-- Corollary of `sheppPolyOp_even`: `(sheppPolyOp (E_K)).eval z ≤ 0` for all `K : ℕ` and `z : ℝ`. -/
theorem sheppPolyOp_even_eval_nonpos (K : ℕ) (z : ℝ) :
    (sheppPolyOp (sheppEvenPoly K)).eval z ≤ 0 := by sorry
/-- Exact Shepp operator identity for odd Hermite–Shepp partial sums: `sheppPolyOp (O_K) = -((2K + 2) / (2K + 1)!!) * X^(2K + 1)` for all `K ≥ 0`. -/
theorem sheppPolyOp_odd (K : ℕ) :
    sheppPolyOp (sheppOddPoly K) =
      -Polynomial.C (((2 * K + 2 : ℕ) : ℝ) / ((2 * K + 1).doubleFactorial : ℝ)) *
        Polynomial.X ^ (2 * K + 1) := by sorry
/-- Self-similar discrete ansatz `u_p(m, S) = m^{-1/2} p(S / √m)` for a polynomial `p`. -/
noncomputable def polyAnsatz (p : Polynomial ℝ) (m : ℕ) (S : ℝ) : ℝ :=
  p.eval (S / Real.sqrt (m : ℝ)) / Real.sqrt (m : ℝ)
/-- One-step discrete drift `Δ u_p(m, S) = (u_p(m+1, S+1) + u_p(m+1, S-1))/2 - u_p(m, S)`. -/
noncomputable def polyDiscreteDrift (p : Polynomial ℝ) (m : ℕ) (S : ℝ) : ℝ :=
  (polyAnsatz p (m + 1) (S + 1) + polyAnsatz p (m + 1) (S - 1)) / 2 - polyAnsatz p m S
/-- Exact Discrete-to-Continuous Taylor–Lagrange Drift Bound: For any polynomial `p`, horizon `N ≥ 1`, `m ≥ N`, and `z := S / √m ∈ [zMin, zMax]` (`zMin < 0 < zMax`), if `M_4` bounds `|p⁗(ξ)|` on `[zMin - 1/√(N + 1), zMax + 1/√(N + 1)]`, `M_time` bounds `|3 p(ζ) + 5 ζ p'(ζ) + ζ² p''(ζ)|` on `[zMin, zMax]`, and `M_shift` bounds `|3 p''(ζ) + ζ p'''(ζ)|` on `[zMin, zMax]`, then `|2 m^{3/2} Δ u_p(m, S) - L(p)(z)| ≤ (M_4 + 3 M_time + 6 M_shift) / (12 N)`. -/
theorem taylor_lagrange_discrete_drift
    (p : Polynomial ℝ) {N m : ℕ} {zMin zMax S M4 Mtime Mshift : ℝ}
    (hN : 1 ≤ N) (hNm : N ≤ m)
    (hzMin : zMin < 0) (hzMax : 0 < zMax)
    (hz : S / Real.sqrt (m : ℝ) ∈ Set.Icc zMin zMax)
    (hM4 : ∀ ξ ∈ Set.Icc (zMin - 1 / Real.sqrt ((N : ℝ) + 1)) (zMax + 1 / Real.sqrt ((N : ℝ) + 1)),
      |(Polynomial.derivative^[4] p).eval ξ| ≤ M4)
    (hMtime : ∀ ζ ∈ Set.Icc zMin zMax,
      |3 * p.eval ζ + 5 * ζ * (Polynomial.derivative p).eval ζ +
        ζ ^ 2 * (Polynomial.derivative^[2] p).eval ζ| ≤ Mtime)
    (hMshift : ∀ ζ ∈ Set.Icc zMin zMax,
      |3 * (Polynomial.derivative^[2] p).eval ζ +
        ζ * (Polynomial.derivative^[3] p).eval ζ| ≤ Mshift) :
    |2 * (m : ℝ) * Real.sqrt (m : ℝ) * polyDiscreteDrift p m S -
        (sheppPolyOp p).eval (S / Real.sqrt (m : ℝ))| ≤
      (M4 + 3 * Mtime + 6 * Mshift) / (12 * (N : ℝ)) := by sorry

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
/-- Crossing-Barrier Both-Parity Tightness: `Θ(X^{1 - γ})` tightness (`cLo X^{1 - γ} ≤ |𝒰_η(X)| ≤ cHi X^{1 - γ}` for all `X ≥ X₀`, some `cLo, cHi > 0`) on BOTH parity classes `η ∈ {0, 1}` for `h̃ = approxThreshold α R`, whenever `α > 0`, `C > 0`, `0 < γ < 1/2`, and `R` has derivative `R'` on `[t₀, ∞)` for some `t₀ > 0` with `√t R'(t) → 0`; no Diophantine hypothesis on `α`. -/
theorem crossing_pigeonhole_tightness_both_parities
    {α γ C : ℝ} {R R' : ℝ → ℝ}
    (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hC : 0 < C)
    (hR_deriv : ∃ t₀ : ℝ, 0 < t₀ ∧ (∀ t ≥ t₀, HasDerivAt R (R' t) t) ∧
      Filter.Tendsto (fun t : ℝ => Real.sqrt t * R' t) Filter.atTop (nhds 0)) :
    ∃ (cLo cHi : ℝ) (X₀ : ℕ), 0 < cLo ∧ 0 < cHi ∧
      ∀ (η : Fin 2) (X : ℕ), X₀ ≤ X →
        cLo * (X : ℝ) ^ (1 - γ) ≤ ((uncertainSetParity (approxThreshold α R) C γ η X).card : ℝ) ∧
        ((uncertainSetParity (approxThreshold α R) C γ η X).card : ℝ) ≤ cHi * (X : ℝ) ^ (1 - γ) := by sorry
/-- Crossing-Barrier Total Uncertain Set Tightness: `|𝒰(X)| = Θ(X^{1 - γ})` for `h̃ = approxThreshold α R`, under the hypotheses of `crossing_pigeonhole_tightness_both_parities` (`α > 0`, `C > 0`, `0 < γ < 1/2`, `R` has derivative `R'` on `[t₀, ∞)` for some `t₀ > 0`, `√t R'(t) → 0`). -/
theorem crossing_pigeonhole_tightness_total
    {α γ C : ℝ} {R R' : ℝ → ℝ}
    (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hC : 0 < C)
    (hR_deriv : ∃ t₀ : ℝ, 0 < t₀ ∧ (∀ t ≥ t₀, HasDerivAt R (R' t) t) ∧
      Filter.Tendsto (fun t : ℝ => Real.sqrt t * R' t) Filter.atTop (nhds 0)) :
    ∃ (cLo cHi : ℝ) (X₀ : ℕ), 0 < cLo ∧ 0 < cHi ∧
      ∀ X : ℕ, X₀ ≤ X →
        cLo * (X : ℝ) ^ (1 - γ) ≤ ((uncertainSet (approxThreshold α R) C γ X).card : ℝ) ∧
        ((uncertainSet (approxThreshold α R) C γ X).card : ℝ) ≤ cHi * (X : ℝ) ^ (1 - γ) := by sorry
/-- Elton's 3-term continuous threshold approximation `h_Elton(α, c₁, n) = (n + α √n - 1/2 + c₁ n^(-1/4)) / 2`. -/
noncomputable def eltonThreeTerm (α c₁ : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + α * Real.sqrt (n : ℝ) - 1 / 2 + c₁ * (n : ℝ) ^ (-(1 / 4 : ℝ))) / 2
/-- Crossing-Barrier Corollary (Elton `γ = 7 / 24`, `1 - γ = 17 / 24` Instantiation): For every `α > 0`, `c₁ : ℝ`, and `C > 0`, BOTH parity classes and the total Elton uncertain set satisfy unconditional `Θ(X^{17/24})` tightness without any Diophantine hypothesis on `α`. -/
theorem crossing_pigeonhole_elton_17_24
    {α c₁ C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    (∃ (cLo cHi : ℝ) (X₀ : ℕ), 0 < cLo ∧ 0 < cHi ∧
      ∀ (η : Fin 2) (X : ℕ), X₀ ≤ X →
        cLo * (X : ℝ) ^ (17 / 24 : ℝ) ≤ ((uncertainSetParity (eltonThreeTerm α c₁) C (7 / 24) η X).card : ℝ) ∧
        ((uncertainSetParity (eltonThreeTerm α c₁) C (7 / 24) η X).card : ℝ) ≤ cHi * (X : ℝ) ^ (17 / 24 : ℝ)) ∧
    (∃ (cLo cHi : ℝ) (X₀ : ℕ), 0 < cLo ∧ 0 < cHi ∧
      ∀ X : ℕ, X₀ ≤ X →
        cLo * (X : ℝ) ^ (17 / 24 : ℝ) ≤ ((uncertainSet (eltonThreeTerm α c₁) C (7 / 24) X).card : ℝ) ∧
        ((uncertainSet (eltonThreeTerm α c₁) C (7 / 24) X).card : ℝ) ≤ cHi * (X : ℝ) ^ (17 / 24 : ℝ)) := by sorry

end CrossingBarrier
/-- Unconditional in-kernel determination of the exact Chow–Robbins stopping threshold at `n = 8`: `contVal 5 3 < 5/8`, `4/8 < contVal 4 4`, full `STOP`/`TOSS` classification across all `0 ≤ h ≤ 8`, and `IsLeast {h ≤ 8 | contAt h 8 ≤ h / 8} 5`. -/
theorem optimal_threshold_n8_eq_5 :
    contVal 5 3 < (5 : ℝ) / 8 ∧
      (4 : ℝ) / 8 < contVal 4 4 ∧
      (∀ h : ℕ, h ≤ 4 → (h : ℝ) / 8 < contAt h 8) ∧
      (∀ h : ℕ, 5 ≤ h → h ≤ 8 → contAt h 8 < (h : ℝ) / 8) ∧
      IsLeast {h : ℕ | h ≤ 8 ∧ contAt h 8 ≤ (h : ℝ) / 8} 5 := by sorry
/-- Box-certified small-`n` mismatch of Elton's 3-term ceiling formula at `n = 8`: for every `(α, c₁)` in `[0.839923675692, 0.839923675693] × [0.214981299571, 0.214981299574]`, `5 < eltonThreeTerm α c₁ 8 ≤ 6`, so `⌈eltonThreeTerm α c₁ 8⌉₊ = 6 ≠ 5 = h*(8)`. -/
theorem elton_three_term_ceiling_counterexample_n8
    {α c₁ : ℝ}
    (hα_lo : (839923675692 / 10 ^ 12 : ℝ) ≤ α)
    (hα_hi : α ≤ (839923675693 / 10 ^ 12 : ℝ))
    (hc1_lo : (214981299571 / 10 ^ 12 : ℝ) ≤ c₁)
    (hc1_hi : c₁ ≤ (214981299574 / 10 ^ 12 : ℝ)) :
    5 < eltonThreeTerm α c₁ 8 ∧
      eltonThreeTerm α c₁ 8 ≤ 6 ∧
      Nat.ceil (eltonThreeTerm α c₁ 8) = 6 ∧
      Int.ceil (eltonThreeTerm α c₁ 8) = 6 ∧
      Nat.ceil (eltonThreeTerm α c₁ 8) ≠ 5 := by sorry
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
/-- SWAR Soundness Theorem 1: Borrow-free bit-66 `SWAR_MAX` computes the exact slotwise maximum across ALL `cnt` packed 96-bit slots simultaneously, whenever every lane satisfies `a k, b k < 2^66` (`k < cnt`). -/
theorem swarMax_eq_pack_max {cnt : ℕ} {a b : ℕ → ℕ}
    (ha : ∀ k < cnt, a k < 2 ^ swarValBits)
    (hb : ∀ k < cnt, b k < 2 ^ swarValBits) :
    swarMax cnt (swarPack cnt a) (swarPack cnt b) = swarPack cnt (fun k => max (a k) (b k)) := by sorry
/-- Slotwise corollary of `swarMax_eq_pack_max`: extracting slot `k < cnt` returns `max (a k) (b k)`, whenever every lane satisfies `a j, b j < 2^66` (`j < cnt`). -/
theorem swarMax_slot_eq {cnt k : ℕ} {a b : ℕ → ℕ}
    (hk : k < cnt)
    (ha : ∀ j < cnt, a j < 2 ^ swarValBits)
    (hb : ∀ j < cnt, b j < 2 ^ swarValBits) :
    swarSlot (swarMax cnt (swarPack cnt a) (swarPack cnt b)) k = max (a k) (b k) := by sorry
/-- SWAR Soundness Theorem 2a: Bit-0-masked parallel floor halving computes `⌊(u k + v k) / 2⌋` across all `cnt` slots with zero inter-slot bit-0 bleed, whenever `u k, v k ≤ 2^64` (`k < cnt`). -/
theorem swarHalveFloor_eq {cnt : ℕ} {u v : ℕ → ℕ}
    (hu : ∀ k < cnt, u k ≤ 2 ^ 64)
    (hv : ∀ k < cnt, v k ≤ 2 ^ 64) :
    (((swarPack cnt u + swarPack cnt v) &&& swarKeepMask cnt) >>> 1) =
      swarPack cnt (fun k => (u k + v k) / 2) := by sorry
/-- SWAR Soundness Theorem 2b: Bit-0-masked parallel ceiling halving computes `⌈(u k + v k) / 2⌉ = (u k + v k + 1) / 2` across all `cnt` slots with zero bleed, whenever `u k, v k ≤ 2^64` (`k < cnt`). -/
theorem swarHalveCeil_eq {cnt : ℕ} {u v : ℕ → ℕ}
    (hu : ∀ k < cnt, u k ≤ 2 ^ 64)
    (hv : ∀ k < cnt, v k ≤ 2 ^ 64) :
    (((swarPack cnt u + swarPack cnt v + swarOnes cnt) &&& swarKeepMask cnt) >>> 1) =
      swarPack cnt (fun k => (u k + v k + 1) / 2) := by sorry
/-- SWAR Soundness Theorem 3: 80-bit sub-precision linear ramp soundness for both outward upper and inward lower `2^64`-scaled payoff approximations. -/
theorem swarRamp_sound {n h₀ k : ℕ} (hn : 1 ≤ n) :
    natCeilDiv (2 ^ 64 * (h₀ + k)) n ≤
      (natCeilDiv (2 ^ 80 * h₀) n + (2 ^ 16 - 1) + k * natCeilDiv (2 ^ 80) n) / 2 ^ 16 ∧
    ((2 ^ 80 * h₀) / n + k * (2 ^ 80 / n)) / 2 ^ 16 ≤
      (2 ^ 64 * (h₀ + k)) / n := by sorry

/-! ## 5. Glued Envelopes, Banded Row Update, SWAR `2^66 - 2` Mask, Radical Sums, & Unconditional `ζ(-1/2)` -/
/-- Self-similar one-variable profile `(9/25) (√(z^2 + 5) + (19/20) z)` of the decaying tail `uTail m S = uTailProfile (S / √m) / √m`. -/
noncomputable def uTailProfile (z : ℝ) : ℝ :=
  (9 / 25 : ℝ) * (Real.sqrt (z ^ 2 + 5) + (19 / 20 : ℝ) * z)
/-- Glued upper terminal envelope process at toss `m` and heads `h` combining the closed-form quadratic stopping region `S > 0 ∧ S^2 ≥ 2 m + 1`, the left-tail branch switch at `z = -3.2`, and `min (polyAnsatz pSup m S) (uTail m S)` on the interior band. -/
noncomputable def gluedUpperVal (pSup : Polynomial ℝ) (m h : ℕ) : ℝ :=
  let S : ℝ := 2 * (h : ℝ) - (m : ℝ)
  if 0 < S ∧ 2 * (m : ℝ) + 1 ≤ S ^ 2 then (h : ℝ) / m
  else if S ≤ -(16 / 5 : ℝ) * Real.sqrt (m : ℝ) then 1 / 2 + uTail m S / 2
  else 1 / 2 + min (polyAnsatz pSup m S) (uTail m S) / 2
/-- Glued lower terminal envelope process at toss `m` and heads `h` combining `1 / 2`, immediate stopping `h / m`, and `1 / 2 + polyAnsatz pSub m S / 2` across the active band `-3.1 < z < 0.84`. -/
noncomputable def gluedLowerVal (pSub : Polynomial ℝ) (m h : ℕ) : ℝ :=
  let S : ℝ := 2 * (h : ℝ) - (m : ℝ)
  max (1 / 2 : ℝ)
    (max ((h : ℝ) / m)
      (if -(31 / 10 : ℝ) * Real.sqrt (m : ℝ) < S ∧ S < (21 / 25 : ℝ) * Real.sqrt (m : ℝ) then
        1 / 2 + polyAnsatz pSub m S / 2
      else 1 / 2))
/-- Glued upper terminal envelope theorem (E1): atomic per-interval operator, majorization, left-tail crossing (`[-3.3, -3.1]`), and interior comparison (`[-2, 0]`) inequalities for a polynomial `pSup` at horizon `N₀ ≥ 10000` (in particular `N₀ = 95,001`) imply that the glued upper envelope `gluedUpperVal pSup m h` (a discrete supermartingale before entry into the quadratic stopping region, with the stopping region handled separately via `closed_form_stop_quadratic`) dominates `valAt h m` for ALL `m ≥ N₀` and `h ≤ m`. -/
theorem gluedUpperVal_ge_valAt
    (pSup : Polynomial ℝ) {N₀ : ℕ} {M4 Mtime Mshift : ℝ}
    (hN₀ : 10000 ≤ N₀)
    (hM4 : ∀ ξ ∈ Set.Icc (-(33 / 10 : ℝ) - 1 / Real.sqrt ((N₀ : ℝ) + 1))
        ((3 / 2 : ℝ) + 1 / Real.sqrt ((N₀ : ℝ) + 1)),
      |(Polynomial.derivative^[4] pSup).eval ξ| ≤ M4)
    (hMtime : ∀ ζ ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ),
      |3 * pSup.eval ζ + 5 * ζ * (Polynomial.derivative pSup).eval ζ +
        ζ ^ 2 * (Polynomial.derivative^[2] pSup).eval ζ| ≤ Mtime)
    (hMshift : ∀ ζ ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ),
      |3 * (Polynomial.derivative^[2] pSup).eval ζ +
        ζ * (Polynomial.derivative^[3] pSup).eval ζ| ≤ Mshift)
    (hL : ∀ z ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ),
      (sheppPolyOp pSup).eval z + (M4 + 3 * Mtime + 6 * Mshift) / (12 * (N₀ : ℝ)) ≤ 0)
    (hmaj : ∀ z ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ), z ≤ pSup.eval z)
    (hleft : ∀ z ∈ Set.Icc (-(33 / 10 : ℝ)) (-(31 / 10 : ℝ)), uTailProfile z ≤ pSup.eval z)
    (hmid : ∀ z ∈ Set.Icc (-2 : ℝ) 0, pSup.eval z ≤ uTailProfile z)
    {m h : ℕ} (hm : N₀ ≤ m) (hle : h ≤ m) :
    valAt h m ≤ gluedUpperVal pSup m h := by sorry
/-- Glued lower terminal envelope theorem (E1): atomic per-interval subharmonicity (`[-3.1, 0.84]`), left dead-zone non-positivity (`[-3.2, -3.0]`), and right overshoot dominance (`[0.84, 0.85]`) for a polynomial `pSub` at horizon `N₀ ≥ 10000` (in particular `N₀ = 95,001`) imply that `gluedLowerVal pSub m h ≤ valAt h m` for ALL `m ≥ N₀` and `h ≤ m`. -/
theorem gluedLowerVal_le_valAt
    (pSub : Polynomial ℝ) {N₀ : ℕ} {M4 Mtime Mshift : ℝ}
    (hN₀ : 10000 ≤ N₀)
    (hM4 : ∀ ξ ∈ Set.Icc (-(31 / 10 : ℝ) - 1 / Real.sqrt ((N₀ : ℝ) + 1))
        ((21 / 25 : ℝ) + 1 / Real.sqrt ((N₀ : ℝ) + 1)),
      |(Polynomial.derivative^[4] pSub).eval ξ| ≤ M4)
    (hMtime : ∀ ζ ∈ Set.Icc (-(31 / 10 : ℝ)) (21 / 25 : ℝ),
      |3 * pSub.eval ζ + 5 * ζ * (Polynomial.derivative pSub).eval ζ +
        ζ ^ 2 * (Polynomial.derivative^[2] pSub).eval ζ| ≤ Mtime)
    (hMshift : ∀ ζ ∈ Set.Icc (-(31 / 10 : ℝ)) (21 / 25 : ℝ),
      |3 * (Polynomial.derivative^[2] pSub).eval ζ +
        ζ * (Polynomial.derivative^[3] pSub).eval ζ| ≤ Mshift)
    (hL : ∀ z ∈ Set.Icc (-(31 / 10 : ℝ)) (21 / 25 : ℝ),
      0 ≤ (sheppPolyOp pSub).eval z - (M4 + 3 * Mtime + 6 * Mshift) / (12 * (N₀ : ℝ)))
    (hleft : ∀ z ∈ Set.Icc (-(16 / 5 : ℝ)) (-3 : ℝ), pSub.eval z ≤ 0)
    (hright : ∀ z ∈ Set.Icc (21 / 25 : ℝ) (17 / 20 : ℝ), pSub.eval z ≤ z)
    {m h : ℕ} (hm : N₀ ≤ m) (hle : h ≤ m) :
    gluedLowerVal pSub m h ≤ valAt h m := by sorry
/-- Banded backward row-update soundness (E1): given valid upper/lower bounds on `[hLoPrev, hLim + 1]` at toss `n + 1`, prepending left-edge lanes (`j < hLoPrev`) with the leftmost upper entry `uHiPrev hLoPrev` and lower floor `1 / 2` (or trimming when `hLo ≥ hLoPrev`) preserves valid continuation and Bellman-updated value envelopes across `[hLo, hLim]` at toss `n`, while every state in the closed-form quadratic stopping region (`S > 0 ∧ S^2 ≥ 2 n + 1`) satisfies `valAt h n = h / n`. -/
theorem banded_row_update_sound
    {n hLo hLoPrev hLim : ℕ} {uLoPrev uHiPrev : ℕ → ℝ}
    (hn : 1 ≤ n)
    (hLoPrev_le : hLoPrev ≤ hLim + 1)
    (hLim_le : hLim ≤ n)
    (hprev : ∀ h, hLoPrev ≤ h → h ≤ hLim + 1 →
      uLoPrev h ≤ valAt h (n + 1) ∧ valAt h (n + 1) ≤ uHiPrev h) :
    let extHi : ℕ → ℝ := fun j => if j < hLoPrev then uHiPrev hLoPrev else uHiPrev j
    let extLo : ℕ → ℝ := fun j => if j < hLoPrev then (1 / 2 : ℝ) else uLoPrev j
    (∀ h, hLo ≤ h → h ≤ hLim →
      (extLo (h + 1) + extLo h) / 2 ≤ contAt h n ∧
      contAt h n ≤ (extHi (h + 1) + extHi h) / 2 ∧
      max ((h : ℝ) / n) ((extLo (h + 1) + extLo h) / 2) ≤ valAt h n ∧
      valAt h n ≤ max ((h : ℝ) / n) ((extHi (h + 1) + extHi h) / 2)) ∧
    (∀ h ≤ n, 0 < 2 * (h : ℤ) - (n : ℤ) → 2 * (n : ℤ) + 1 ≤ (2 * (h : ℤ) - (n : ℤ)) ^ 2 →
      valAt h n = (h : ℝ) / n) := by sorry
/-- SWAR Soundness Theorem 4a: The implemented `2^66 - 2` per-lane clearing mask `swarSlotKeepMask` agrees identically with the `2^96 - 2` mask `swarKeepMask` on every packed vector whose lanes satisfy `f k < 2^66` (covering all sums `u k + v k` and `u k + v k + 1` with `u k, v k ≤ 2^64`). -/
theorem swarSlotKeepMask_eq_keepMask_on_sums {cnt : ℕ} {f : ℕ → ℕ}
    (hf : ∀ k < cnt, f k < 2 ^ swarValBits) :
    (swarPack cnt f &&& swarSlotKeepMask cnt) = (swarPack cnt f &&& swarKeepMask cnt) := by sorry
/-- SWAR Soundness Theorem 4b: Parallel floor halving using the implemented `2^66 - 2` per-lane mask `swarSlotKeepMask` computes `⌊(u k + v k) / 2⌋` across all `cnt` slots with zero bleed, whenever `u k, v k ≤ 2^64` (`k < cnt`). -/
theorem swarHalveFloor_slotMask_eq {cnt : ℕ} {u v : ℕ → ℕ}
    (hu : ∀ k < cnt, u k ≤ 2 ^ 64)
    (hv : ∀ k < cnt, v k ≤ 2 ^ 64) :
    (((swarPack cnt u + swarPack cnt v) &&& swarSlotKeepMask cnt) >>> 1) =
      swarPack cnt (fun k => (u k + v k) / 2) := by sorry
/-- SWAR Soundness Theorem 4c: Parallel ceiling halving using the implemented `2^66 - 2` per-lane mask `swarSlotKeepMask` computes `⌈(u k + v k) / 2⌉` across all `cnt` slots with zero bleed, whenever `u k, v k ≤ 2^64` (`k < cnt`). -/
theorem swarHalveCeil_slotMask_eq {cnt : ℕ} {u v : ℕ → ℕ}
    (hu : ∀ k < cnt, u k ≤ 2 ^ 64)
    (hv : ∀ k < cnt, v k ≤ 2 ^ 64) :
    (((swarPack cnt u + swarPack cnt v + swarOnes cnt) &&& swarSlotKeepMask cnt) >>> 1) =
      swarPack cnt (fun k => (u k + v k + 1) / 2) := by sorry
/-- SWAR Soundness Theorem 4d: Shifted-self floor/ceil continuation halving with the `2^66 - 2` lane mask `swarSlotKeepMask`, simultaneous upper-lane truncation beyond `numAct`, left-edge lane prepending (`edge ≤ 2^64`), left-edge trimming, and `≤ 2^64` lane-bound preservation across banded backward DP steps, for lanes `f k ≤ 2^64` (`k < cnt`) with `numAct + 1 ≤ cnt`. -/
theorem swarShiftHalve_and_edgeLanes_sound {cnt numAct d edge : ℕ} {f : ℕ → ℕ}
    (hf : ∀ k < cnt, f k ≤ 2 ^ 64)
    (hnum : numAct + 1 ≤ cnt)
    (hedge : edge ≤ 2 ^ 64) :
    (((swarPack cnt f + (swarPack cnt f >>> swarStride)) &&& swarSlotKeepMask numAct) >>> 1 =
        swarPack numAct (fun k => (f k + f (k + 1)) / 2)) ∧
    (((swarPack cnt f + (swarPack cnt f >>> swarStride) + swarOnes numAct) &&&
          swarSlotKeepMask numAct) >>> 1 =
        swarPack numAct (fun k => (f k + f (k + 1) + 1) / 2)) ∧
    (∀ k < numAct, (f k + f (k + 1) + 1) / 2 ≤ 2 ^ 64) ∧
    (((swarPack cnt f <<< (d * swarStride)) ||| (swarOnes d * edge)) =
        swarPack (d + cnt) (fun k => if k < d then edge else f (k - d))) ∧
    (∀ k < d + cnt, (if k < d then edge else f (k - d)) ≤ 2 ^ 64) ∧
    ((swarPack cnt f >>> (d * swarStride)) =
        swarPack (cnt - d) (fun k => f (k + d))) := by sorry
/-- Pure-kernel `10^35`-scale enclosure of `∑_{k=1}^{2500} √k` certified from the 50 blocks of 50 exact integer square-root witnesses in `ChowRobbins.E3RadicalsCore`. -/
theorem sum_sqrt_Icc_2500_bounds :
    (8335812628044168764543403824882465849525 : ℝ) / (10 : ℝ) ^ 35 ≤
      ∑ k ∈ Finset.Icc (1 : ℕ) 2500, Real.sqrt (k : ℝ) ∧
    ∑ k ∈ Finset.Icc (1 : ℕ) 2500, Real.sqrt (k : ℝ) ≤
      (8335812628044168764543403824882465851975 : ℝ) / (10 : ℝ) ^ 35 := by sorry
/-- Pure-kernel 14-digit enclosure `3.14159265358979 ≤ Real.pi ≤ 3.14159265358980` via Dalzell's degree-40 rational integral `0 ≤ ∫_0^1 x^20 (1 - x)^20 / (1 + x^2) dx ≤ 2^(-40)`. -/
theorem pi_enclosure_14d :
    (314159265358979 : ℝ) / (10 : ℝ) ^ 14 ≤ Real.pi ∧
    Real.pi ≤ (314159265358980 : ℝ) / (10 : ℝ) ^ 14 := by sorry
/-- Conditional Euler–Maclaurin arithmetic bridge: for any reals `z, α` satisfying the `M = 2500` Euler–Maclaurin inequality and `α ∈ [0.839923675692, 0.839923675693]`, certifies 15-digit bounds on `z`, 12-digit bounds on `c₁ = (-2 z) √(α / π)`, and `⌈h_Elton(α, c₁, 8)⌉₊ = 6` (see `elton_five_ceilings_unconditional_of_shepp_and_zeta` for the unconditional `riemannZeta (-1/2)` theorem). -/
theorem e3_zeta_and_c1_enclosure_of_euler_maclaurin
    {z α : ℝ}
    (hEM : |z - ((∑ k ∈ Finset.Icc (1 : ℕ) 2500, Real.sqrt (k : ℝ)) -
        (2 * (50 : ℝ) ^ 3 / 3 + 25 + 1 / 1200 - 1 / (1920 * (50 : ℝ) ^ 5)))| ≤
      1 / (9216 * (50 : ℝ) ^ 9))
    (hα_lo : (839923675692 : ℝ) / 10 ^ 12 ≤ α)
    (hα_hi : α ≤ (839923675693 : ℝ) / 10 ^ 12) :
    let c₁ : ℝ := (-2 * z) * Real.sqrt (α / Real.pi)
    (-(207886224977355 : ℝ) / 10 ^ 15 ≤ z ∧ z ≤ -(207886224977354 : ℝ) / 10 ^ 15) ∧
    ((214981299571 : ℝ) / 10 ^ 12 ≤ c₁ ∧ c₁ ≤ (214981299572 : ℝ) / 10 ^ 12) ∧
    Nat.ceil (eltonThreeTerm α c₁ 8) = 6 := by sorry
/-- Shepp's (1969) optimal-stopping boundary function `F(x) = (1 - x^2) exp(x^2 / 2) (√(π / 2) + ∫_0^x exp(-t^2 / 2) dt) - x`, whose unique non-negative root is Shepp's constant `α ≈ 0.83992367569237...`. -/
noncomputable def sheppFn (x : ℝ) : ℝ :=
  (1 - x ^ 2) * Real.exp (x ^ 2 / 2) *
    (Real.sqrt (Real.pi / 2) + ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2 / 2))) - x
/-- Pure-kernel 12-digit root enclosure for Shepp's transcendental equation `sheppFn α = 0`: `sheppFn` is strictly decreasing on `[0, ∞)`, strictly positive at `839923675692 / 10^12`, strictly negative at `839923675693 / 10^12`, and has a unique non-negative root `α`, which lies strictly inside `(839923675692 / 10^12, 839923675693 / 10^12)`. -/
theorem shepp_root_enclosure_12d :
    StrictAntiOn sheppFn (Set.Ici (0 : ℝ)) ∧
    0 < sheppFn ((839923675692 : ℝ) / 10 ^ 12) ∧
    sheppFn ((839923675693 : ℝ) / 10 ^ 12) < 0 ∧
    (∃! α : ℝ, 0 ≤ α ∧ sheppFn α = 0) ∧
    (∀ α : ℝ, 0 ≤ α → sheppFn α = 0 →
      (839923675692 : ℝ) / 10 ^ 12 < α ∧ α < (839923675693 : ℝ) / 10 ^ 12) := by sorry
/-- Conditional Euler–Maclaurin bridge from `sheppFn α = 0` (`α ≥ 0`) and `hEM`: derives strict 12-digit `α` bounds, 15-digit `z` bounds, 12-digit `c₁` bounds, and `Nat.ceil (eltonThreeTerm α c₁ 8) = 6` (see `elton_five_ceilings_unconditional_of_shepp_and_zeta` for the unconditional theorem). -/
theorem e3_elton_n8_of_shepp_root_and_euler_maclaurin
    {z α : ℝ}
    (hEM : |z - ((∑ k ∈ Finset.Icc (1 : ℕ) 2500, Real.sqrt (k : ℝ)) -
        (2 * (50 : ℝ) ^ 3 / 3 + 25 + 1 / 1200 - 1 / (1920 * (50 : ℝ) ^ 5)))| ≤
      1 / (9216 * (50 : ℝ) ^ 9))
    (hα_nn : 0 ≤ α)
    (hα_root : sheppFn α = 0) :
    let c₁ : ℝ := (-2 * z) * Real.sqrt (α / Real.pi)
    ((839923675692 : ℝ) / 10 ^ 12 < α ∧ α < (839923675693 : ℝ) / 10 ^ 12) ∧
    (-(207886224977355 : ℝ) / 10 ^ 15 ≤ z ∧ z ≤ -(207886224977354 : ℝ) / 10 ^ 15) ∧
    ((214981299571 : ℝ) / 10 ^ 12 ≤ c₁ ∧ c₁ ≤ (214981299572 : ℝ) / 10 ^ 12) ∧
    Nat.ceil (eltonThreeTerm α c₁ 8) = 6 := by sorry
/-- Elementary padding transfer for Barrier E1: for every horizon `N₀ ≥ 95001`, `1 / √(N₀ + 1) < 33 / 10000`, so the fixed rational padded domains `[-3.3 - 33/10000, 1.5 + 33/10000]` and `[-3.1 - 33/10000, 0.85 + 33/10000]` strictly contain the `± 1 / √(N₀ + 1)` fourth-derivative domains required by `gluedUpperVal_ge_valAt` (`C85`) and `gluedLowerVal_le_valAt` (`C86`). -/
theorem e1_fixed_pad_33_div_10000_subset {N₀ : ℕ} (hN₀ : 95001 ≤ N₀) :
    1 / Real.sqrt ((N₀ : ℝ) + 1) < (33 : ℝ) / 10000 ∧
    Set.Icc (-(33 / 10 : ℝ) - 1 / Real.sqrt ((N₀ : ℝ) + 1))
      ((3 / 2 : ℝ) + 1 / Real.sqrt ((N₀ : ℝ) + 1)) ⊆
      Set.Icc (-(33 / 10 : ℝ) - (33 : ℝ) / 10000) ((3 / 2 : ℝ) + (33 : ℝ) / 10000) ∧
    Set.Icc (-(31 / 10 : ℝ) - 1 / Real.sqrt ((N₀ : ℝ) + 1))
      ((21 / 25 : ℝ) + 1 / Real.sqrt ((N₀ : ℝ) + 1)) ⊆
      Set.Icc (-(31 / 10 : ℝ) - (33 : ℝ) / 10000) ((17 / 20 : ℝ) + (33 : ℝ) / 10000) := by sorry
/-- Box-certified Elton 3-term formula ceiling evaluations at `n ∈ {28, 220, 296, 384}` (the remaining small-`n` mismatch indices of the external `E2` threshold table; the true optimal thresholds there are not proved in Lean) across `[0.839923675692, 0.839923675693] × [0.214981299571, 0.214981299574]`: `Nat.ceil` and `Int.ceil` equal `17`, `117`, `156`, and `201`. -/
theorem elton_three_term_ceilings_28_220_296_384
    {α c₁ : ℝ}
    (hα_lo : (839923675692 / 10 ^ 12 : ℝ) ≤ α)
    (hα_hi : α ≤ (839923675693 / 10 ^ 12 : ℝ))
    (hc1_lo : (214981299571 / 10 ^ 12 : ℝ) ≤ c₁)
    (hc1_hi : c₁ ≤ (214981299574 / 10 ^ 12 : ℝ)) :
    (16 < eltonThreeTerm α c₁ 28 ∧ eltonThreeTerm α c₁ 28 ≤ 17 ∧
      Nat.ceil (eltonThreeTerm α c₁ 28) = 17 ∧ Int.ceil (eltonThreeTerm α c₁ 28) = 17) ∧
    (116 < eltonThreeTerm α c₁ 220 ∧ eltonThreeTerm α c₁ 220 ≤ 117 ∧
      Nat.ceil (eltonThreeTerm α c₁ 220) = 117 ∧ Int.ceil (eltonThreeTerm α c₁ 220) = 117) ∧
    (155 < eltonThreeTerm α c₁ 296 ∧ eltonThreeTerm α c₁ 296 ≤ 156 ∧
      Nat.ceil (eltonThreeTerm α c₁ 296) = 156 ∧ Int.ceil (eltonThreeTerm α c₁ 296) = 156) ∧
    (200 < eltonThreeTerm α c₁ 384 ∧ eltonThreeTerm α c₁ 384 ≤ 201 ∧
      Nat.ceil (eltonThreeTerm α c₁ 384) = 201 ∧ Int.ceil (eltonThreeTerm α c₁ 384) = 201) := by sorry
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
/-- Complete pure-kernel Hermite–Shepp terminal envelope audit and global bracket for all horizons `m ≥ 95,001`: certifies all seven interval inequalities on `e1PolySub` (degree 55) and `e1PolySup` (degree 56) — including the exact derivative error bounds `err_sub ≤ 102974 / 10^9` and `err_sup ≤ 437948 / 10^9` against `min L(g_sub) ≥ 6 / 10000` and `min (-L(g_sup)) ≥ 8 / 10000`, dead-zone negativity on `[-3.2, -3.0]`, overshoot dominance on `[0.84, 0.85]`, majorization on `[-3.3, 1.5]`, left-tail crossing on `[-3.3, -3.1]`, and interior dominance `g_sup < uTailProfile` on `[-2.1, 0.1]` — and instantiates `gluedLowerVal_le_valAt` and `gluedUpperVal_ge_valAt` via `e1_fixed_pad_33_div_10000_subset` to prove `gluedLowerVal e1PolySub m h ≤ valAt h m ≤ gluedUpperVal e1PolySup m h` for ALL `m ≥ 95,001` and `h ≤ m`. -/
theorem e1_taylor_shift_envelope_n95001 :
    (∀ z ∈ Set.Icc (-(16 / 5 : ℝ)) (-3 : ℝ), e1PolySub.eval z < 0) ∧
    (∃ M4 Mtime Mshift : ℝ,
      (∀ ξ ∈ Set.Icc (-(31 / 10 : ℝ) - (33 : ℝ) / 10000) ((17 / 20 : ℝ) + (33 : ℝ) / 10000),
        |(Polynomial.derivative^[4] e1PolySub).eval ξ| ≤ M4) ∧
      (∀ ζ ∈ Set.Icc (-(31 / 10 : ℝ)) (17 / 20 : ℝ),
        |3 * e1PolySub.eval ζ + 5 * ζ * (Polynomial.derivative e1PolySub).eval ζ +
          ζ ^ 2 * (Polynomial.derivative^[2] e1PolySub).eval ζ| ≤ Mtime) ∧
      (∀ ζ ∈ Set.Icc (-(31 / 10 : ℝ)) (17 / 20 : ℝ),
        |3 * (Polynomial.derivative^[2] e1PolySub).eval ζ +
          ζ * (Polynomial.derivative^[3] e1PolySub).eval ζ| ≤ Mshift) ∧
      (M4 + 3 * Mtime + 6 * Mshift) / (12 * (95001 : ℝ)) ≤ (102974 : ℝ) / 10 ^ 9 ∧
      (∀ z ∈ Set.Icc (-(31 / 10 : ℝ)) (17 / 20 : ℝ),
        (6 / 10000 : ℝ) ≤ (sheppPolyOp e1PolySub).eval z)) ∧
    (∃ M4 Mtime Mshift : ℝ,
      (∀ ξ ∈ Set.Icc (-(33 / 10 : ℝ) - (33 : ℝ) / 10000) ((3 / 2 : ℝ) + (33 : ℝ) / 10000),
        |(Polynomial.derivative^[4] e1PolySup).eval ξ| ≤ M4) ∧
      (∀ ζ ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ),
        |3 * e1PolySup.eval ζ + 5 * ζ * (Polynomial.derivative e1PolySup).eval ζ +
          ζ ^ 2 * (Polynomial.derivative^[2] e1PolySup).eval ζ| ≤ Mtime) ∧
      (∀ ζ ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ),
        |3 * (Polynomial.derivative^[2] e1PolySup).eval ζ +
          ζ * (Polynomial.derivative^[3] e1PolySup).eval ζ| ≤ Mshift) ∧
      (M4 + 3 * Mtime + 6 * Mshift) / (12 * (95001 : ℝ)) ≤ (437948 : ℝ) / 10 ^ 9 ∧
      (∀ z ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ),
        (8 / 10000 : ℝ) ≤ -((sheppPolyOp e1PolySup).eval z))) ∧
    (∀ z ∈ Set.Icc (21 / 25 : ℝ) (17 / 20 : ℝ), e1PolySub.eval z < z) ∧
    (∀ z ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ), z < e1PolySup.eval z) ∧
    (∀ z ∈ Set.Icc (-(33 / 10 : ℝ)) (-(31 / 10 : ℝ)), uTailProfile z < e1PolySup.eval z) ∧
    (∀ z ∈ Set.Icc (-(21 / 10 : ℝ)) (1 / 10 : ℝ), e1PolySup.eval z < uTailProfile z) ∧
    (∀ {m h : ℕ}, 95001 ≤ m → h ≤ m →
      gluedLowerVal e1PolySub m h ≤ valAt h m ∧ valAt h m ≤ gluedUpperVal e1PolySup m h) := by sorry
/-- Unconditional pure-kernel determination of `ζ(-1 / 2)`, Elton's `c₁`, and all five small-`n` Elton 3-term formula ceilings at `n ∈ {8, 28, 220, 296, 384}` from Mathlib's `riemannZeta (-1 / 2 : ℂ)` and the unique non-negative root `α` of `sheppFn α = 0`. -/
theorem elton_five_ceilings_unconditional_of_shepp_and_zeta {α : ℝ} (hα_nn : 0 ≤ α) (hα_root : sheppFn α = 0) :
    let z : ℝ := (riemannZeta (-1 / 2 : ℂ)).re
    let c₁ : ℝ := (-2 * z) * Real.sqrt (α / Real.pi)
    (riemannZeta (-1 / 2 : ℂ) = (z : ℂ)) ∧ (-(2078865 : ℝ) / 10 ^ 7 ≤ z ∧ z ≤ -(2078856 : ℝ) / 10 ^ 7) ∧
    ((214980 : ℝ) / 10 ^ 6 ≤ c₁ ∧ c₁ ≤ (214982 : ℝ) / 10 ^ 6) ∧
    (5 < eltonThreeTerm α c₁ 8 ∧ eltonThreeTerm α c₁ 8 ≤ 6 ∧ Nat.ceil (eltonThreeTerm α c₁ 8) = 6 ∧ Int.ceil (eltonThreeTerm α c₁ 8) = 6 ∧ Nat.ceil (eltonThreeTerm α c₁ 8) ≠ 5) ∧
    (16 < eltonThreeTerm α c₁ 28 ∧ eltonThreeTerm α c₁ 28 ≤ 17 ∧ Nat.ceil (eltonThreeTerm α c₁ 28) = 17 ∧ Int.ceil (eltonThreeTerm α c₁ 28) = 17) ∧
    (116 < eltonThreeTerm α c₁ 220 ∧ eltonThreeTerm α c₁ 220 ≤ 117 ∧ Nat.ceil (eltonThreeTerm α c₁ 220) = 117 ∧ Int.ceil (eltonThreeTerm α c₁ 220) = 117) ∧
    (155 < eltonThreeTerm α c₁ 296 ∧ eltonThreeTerm α c₁ 296 ≤ 156 ∧ Nat.ceil (eltonThreeTerm α c₁ 296) = 156 ∧ Int.ceil (eltonThreeTerm α c₁ 296) = 156) ∧
    (200 < eltonThreeTerm α c₁ 384 ∧ eltonThreeTerm α c₁ 384 ≤ 201 ∧ Nat.ceil (eltonThreeTerm α c₁ 384) = 201 ∧ Int.ceil (eltonThreeTerm α c₁ 384) = 201) := by sorry

end ChowRobbins
