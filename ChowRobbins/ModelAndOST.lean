/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChowRobbins.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence

import Mathlib.Tactic

/-!
# Chow–Robbins Coin Game Optimal Stopping Model, Bellman Equation, & Supermartingale OST

Formalizes the finite-horizon and infinite-horizon Chow–Robbins (1965) fair coin-tossing
optimal stopping problem (`sources/claims.md`). Generated and checked by AI systems.

1. **Finite-Horizon Stopping Policies (`StoppingTree`, `treePayoff`, `treeStoppedState`):**
   - Exact representation of `k`-horizon stopping rules on `{false, true}^k` coin sequences,
     uniform sample-path expectation `treePayoff_eq_uniform_avg`, backward-induction value
     `valHoriz k h n`, policy upper bound `treePayoff_le_valHoriz`, and optimal policy attainment
     `treePayoff_optTree`.
2. **Infinite-Horizon Value & Bellman Equation (`valAt`, `contAt`, `chowRobbinsVal`, `contVal`):**
   - Monotonicity in horizon `k`, `[0, 1]` boundedness, canonical infinite-horizon value
     `valAt h n := ⨆ k, valHoriz k h n` (and `(h, tails)`-indexed `chowRobbinsVal h t` matching
     `V(h, n - h)` and `V(0, 0) = (1 + V(0, 1)) / 2`), and the exact infinite-horizon Bellman
     optimality equation `valAt h n = max ((h : ℝ) / n) (contAt h n)`.
3. **Structural Monotonicity, `1 / 2` Baseline, & Optional Stopping Foundations:**
   - **Head monotonicity (`valAt_mono_heads`, `chowRobbinsVal_mono_heads`):** Pathwise `h`-monotonicity
     `V(h, t + 1) ≤ V(h + 1, t)`.
   - **Baseline `1 / 2` bound (`half_le_valAt`, `half_le_contAt`):** Universal lower bound `1 / 2 ≤ valAt h n`
     and `1 / 2 ≤ contAt h n` via deterministic constant-horizon stopping `constHorizTree d` as
     `d → ∞`.
   - **Finite-cutoff non-negative supermartingale bounds (`nonneg_supermartingale_ost_rule`, `nonneg_supermartingale_ost_upper`):**
     Adapted stopping rules (`StoppingRule`, with `IsASFinite` defined alongside), finite-cutoff
     induction on horizon `K` giving `stoppedPayoffSum σ K h m ≤ M_proc m (2 * h - m)` (without
     formalizing `IsASFinite` passage or Fatou's lemma), and the resulting finite-horizon supremum
     bound `valAt h N ≤ min 1 (M_proc N (2 * h - N))`.
4. **Dvoretzky Continuous-Initial-Heads Shift & Backward-Induction Envelope Soundness:**
   - `valHorizReal` shift inequality (`valHorizReal_add_le`) and continuous-state supermartingale
     bound (`stop_of_real_supermartingale_tangent`), plus outward-rounded finite backward-induction
     soundness (`backward_upper_from_horizon`, `backward_contAt_upper_from_horizon`).
-/

@[expose] public section

namespace ChowRobbins

/-! ## 1. Finite-Horizon Stopping Trees and Sample-Path Expectation -/

/-- `treePayoff` equals the exact uniform sample-path average over `{false, true}^k`. -/
theorem treePayoff_eq_uniform_avg :
    ∀ {k : ℕ} (τ : StoppingTree k) (h n : ℕ),
      treePayoff τ h n =
        (1 / (2 : ℝ) ^ k) *
          ∑ ω : Fin k → Bool,
            ((treeStoppedState τ ω h n).1 : ℝ) / (treeStoppedState τ ω h n).2
  | k, .stop, h, n => by
      simp only [treePayoff, treeStoppedState, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      field_simp
  | k + 1, .toss tH tT, h, n => by
      simp only [treePayoff]
      rw [treePayoff_eq_uniform_avg tH (h + 1) (n + 1),
          treePayoff_eq_uniform_avg tT h (n + 1)]
      have hsum :
          (∑ ω : Fin (k + 1) → Bool,
              ((treeStoppedState (.toss tH tT) ω h n).1 : ℝ) /
                (treeStoppedState (.toss tH tT) ω h n).2) =
            (∑ ω' : Fin k → Bool,
                ((treeStoppedState tH ω' (h + 1) (n + 1)).1 : ℝ) /
                  (treeStoppedState tH ω' (h + 1) (n + 1)).2) +
              (∑ ω' : Fin k → Bool,
                ((treeStoppedState tT ω' h (n + 1)).1 : ℝ) /
                  (treeStoppedState tT ω' h (n + 1)).2) := by
        rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp]
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        congr 1
      rw [hsum, pow_succ]
      ring

/-! ## 2. Finite-Horizon Backward-Induction Value `valHoriz` -/

lemma valHoriz_zero (h n : ℕ) : valHoriz 0 h n = (h : ℝ) / n := rfl

lemma valHoriz_succ (k h n : ℕ) :
    valHoriz (k + 1) h n =
      max ((h : ℝ) / n) ((valHoriz k (h + 1) (n + 1) + valHoriz k h (n + 1)) / 2) := rfl

/-- Every `k`-step stopping tree achieves expected payoff at most `valHoriz k h n`. -/
theorem treePayoff_le_valHoriz :
    ∀ {k : ℕ} (τ : StoppingTree k) (h n : ℕ), treePayoff τ h n ≤ valHoriz k h n
  | 0, .stop, h, n => le_rfl
  | k + 1, .stop, h, n => le_max_left _ _
  | k + 1, .toss tH tT, h, n => by
      simp only [treePayoff, valHoriz]
      refine le_trans ?_ (le_max_right _ _)
      have h1 := treePayoff_le_valHoriz tH (h + 1) (n + 1)
      have h2 := treePayoff_le_valHoriz tT h (n + 1)
      linarith

/-- `optTree k h n` attains `valHoriz k h n` exactly. -/
theorem treePayoff_optTree :
    ∀ (k h n : ℕ), treePayoff (optTree k h n) h n = valHoriz k h n
  | 0, h, n => rfl
  | k + 1, h, n => by
      simp only [optTree, valHoriz]
      split_ifs with hle
      · simp [treePayoff, max_eq_left hle]
      · simp only [treePayoff, treePayoff_optTree k (h + 1) (n + 1),
          treePayoff_optTree k h (n + 1)]
        exact (max_eq_right (le_of_not_ge hle)).symm

lemma payoff_le_valHoriz (k h n : ℕ) : (h : ℝ) / n ≤ valHoriz k h n := by
  cases k with
  | zero => exact le_rfl
  | succ m => exact le_max_left _ _

lemma valHoriz_nonneg (k h n : ℕ) : 0 ≤ valHoriz k h n :=
  le_trans (by positivity) (payoff_le_valHoriz k h n)

lemma valHoriz_le_one : ∀ (k : ℕ) {h n : ℕ}, h ≤ n → valHoriz k h n ≤ 1
  | 0, h, n, hle => by
      simp only [valHoriz]
      by_cases hn : n = 0
      · subst hn; simp
      · exact div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity)
  | k + 1, h, n, hle => by
      simp only [valHoriz]
      refine max_le ?_ ?_
      · by_cases hn : n = 0
        · subst hn; simp
        · exact div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity)
      · have h1 := valHoriz_le_one k (Nat.add_le_add_right hle 1)
        have h2 := valHoriz_le_one k (Nat.le_succ_of_le hle)
        linarith

theorem valHoriz_mem_Icc (k : ℕ) {h n : ℕ} (hle : h ≤ n) :
    valHoriz k h n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨valHoriz_nonneg k h n, valHoriz_le_one k hle⟩

theorem valHoriz_mono_horizon :
    ∀ (k h n : ℕ), valHoriz k h n ≤ valHoriz (k + 1) h n
  | 0, h, n => le_max_left _ _
  | k + 1, h, n => by
      rw [valHoriz_succ (k + 1) h n]
      nth_rw 1 [valHoriz_succ k h n]
      refine max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
      have h1 := valHoriz_mono_horizon k (h + 1) (n + 1)
      have h2 := valHoriz_mono_horizon k h (n + 1)
      linarith

lemma monotone_valHoriz (h n : ℕ) : Monotone (fun k => valHoriz k h n) :=
  monotone_nat_of_le_succ fun k => valHoriz_mono_horizon k h n

lemma valHoriz_bddAbove {h n : ℕ} (hle : h ≤ n) :
    BddAbove (Set.range (fun k => valHoriz k h n)) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; exact valHoriz_le_one k hle⟩

theorem valHoriz_mono_heads :
    ∀ (k : ℕ) {h₁ h₂ : ℕ} (n : ℕ), h₁ ≤ h₂ → valHoriz k h₁ n ≤ valHoriz k h₂ n
  | 0, h₁, h₂, n, hh => by
      simp only [valHoriz]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)
  | k + 1, h₁, h₂, n, hh => by
      simp only [valHoriz]
      refine max_le ?_ ?_
      · exact le_trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity))
          (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        have h1 := valHoriz_mono_heads k (n + 1) (Nat.add_le_add_right hh 1)
        have h2 := valHoriz_mono_heads k (n + 1) hh
        linarith

/-! ## 3. Infinite-Horizon Value `valAt`, `chowRobbinsVal`, & Bellman Equation -/

theorem chowRobbinsVal_eq_valAt {h t : ℕ} (hpos : 1 ≤ h + t) :
    chowRobbinsVal h t = valAt h (h + t) := by
  unfold chowRobbinsVal
  split_ifs with h0
  · omega
  · rfl

theorem tendsto_valHoriz {h n : ℕ} (hle : h ≤ n) :
    Filter.Tendsto (fun k => valHoriz k h n) Filter.atTop (nhds (valAt h n)) :=
  tendsto_atTop_ciSup (monotone_valHoriz h n) (valHoriz_bddAbove hle)

theorem valHoriz_le_valAt (k : ℕ) {h n : ℕ} (hle : h ≤ n) :
    valHoriz k h n ≤ valAt h n :=
  le_ciSup (valHoriz_bddAbove hle) k

theorem payoff_le_valAt {h n : ℕ} (hle : h ≤ n) :
    (h : ℝ) / n ≤ valAt h n :=
  le_trans (payoff_le_valHoriz 0 h n) (valHoriz_le_valAt 0 hle)

theorem valAt_nonneg {h n : ℕ} (hle : h ≤ n) : 0 ≤ valAt h n :=
  le_trans (valHoriz_nonneg 0 h n) (valHoriz_le_valAt 0 hle)

theorem valAt_le_one {h n : ℕ} (hle : h ≤ n) : valAt h n ≤ 1 :=
  ciSup_le fun k => valHoriz_le_one k hle

theorem valAt_mem_Icc {h n : ℕ} (hle : h ≤ n) : valAt h n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨valAt_nonneg hle, valAt_le_one hle⟩

theorem tendsto_valHoriz_cont {h n : ℕ} (hle : h ≤ n) :
    Filter.Tendsto
      (fun k => (valHoriz k (h + 1) (n + 1) + valHoriz k h (n + 1)) / 2)
      Filter.atTop (nhds (contAt h n)) := by
  unfold contAt
  have h1 := tendsto_valHoriz (Nat.add_le_add_right hle 1)
  have h2 := tendsto_valHoriz (Nat.le_succ_of_le hle)
  exact (h1.add h2).div_const 2

/-- Infinite-horizon Bellman Optimality Equation for the Chow–Robbins coin game. -/
theorem valAt_bellman {h n : ℕ} (hle : h ≤ n) :
    valAt h n = max ((h : ℝ) / n) (contAt h n) := by
  have h_lhs : Filter.Tendsto (fun k => valHoriz (k + 1) h n) Filter.atTop (nhds (valAt h n)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_valHoriz hle)
  have h_rhs : Filter.Tendsto
      (fun k => max ((h : ℝ) / n) ((valHoriz k (h + 1) (n + 1) + valHoriz k h (n + 1)) / 2))
      Filter.atTop (nhds (max ((h : ℝ) / n) (contAt h n))) :=
    tendsto_const_nhds.max (tendsto_valHoriz_cont hle)
  exact tendsto_nhds_unique h_lhs h_rhs

theorem chowRobbinsVal_bellman {h t : ℕ} (hpos : 1 ≤ h + t) :
    chowRobbinsVal h t = max ((h : ℝ) / (h + t : ℕ)) (contVal h t) := by
  rw [chowRobbinsVal_eq_valAt hpos, contVal]
  exact valAt_bellman (Nat.le_add_right h t)

theorem contAt_le_valAt {h n : ℕ} (hle : h ≤ n) :
    contAt h n ≤ valAt h n := by
  rw [valAt_bellman hle]
  exact le_max_right _ _

theorem valAt_eq_payoff_of_contAt_le {h n : ℕ} (hle : h ≤ n)
    (hstop : contAt h n ≤ (h : ℝ) / n) :
    valAt h n = (h : ℝ) / n := by
  rw [valAt_bellman hle, max_eq_left hstop]

theorem valAt_eq_contAt_of_payoff_le {h n : ℕ} (hle : h ≤ n)
    (htoss : (h : ℝ) / n ≤ contAt h n) :
    valAt h n = contAt h n := by
  rw [valAt_bellman hle, max_eq_right htoss]

/-! ## 4. Monotonicity in Heads and Baseline `1 / 2` -/

/-- Pathwise `h`-monotonicity `valAt h₁ n ≤ valAt h₂ n` for `h₁ ≤ h₂ ≤ n`. -/
theorem valAt_mono_heads_le {h₁ h₂ n : ℕ} (hh : h₁ ≤ h₂) (hle : h₂ ≤ n) :
    valAt h₁ n ≤ valAt h₂ n :=
  ciSup_le fun k => le_trans (valHoriz_mono_heads k n hh) (valHoriz_le_valAt k hle)

/-- One-step `h`-monotonicity `valAt h n ≤ valAt (h + 1) n`. -/
theorem valAt_mono_heads {h n : ℕ} (hle : h + 1 ≤ n) :
    valAt h n ≤ valAt (h + 1) n :=
  valAt_mono_heads_le (Nat.le_succ h) hle

theorem contAt_mono_heads_le {h₁ h₂ n : ℕ} (hh : h₁ ≤ h₂) (hle : h₂ ≤ n) :
    contAt h₁ n ≤ contAt h₂ n := by
  unfold contAt
  have h1 := valAt_mono_heads_le (Nat.add_le_add_right hh 1) (Nat.add_le_add_right hle 1)
  have h2 := valAt_mono_heads_le hh (Nat.le_succ_of_le hle)
  linarith

/-- `(heads, tails)` form of head monotonicity: `V(h, t + 1) ≤ V(h + 1, t)`. -/
theorem chowRobbinsVal_mono_heads (h t : ℕ) :
    chowRobbinsVal h (t + 1) ≤ chowRobbinsVal (h + 1) t := by
  rw [chowRobbinsVal_eq_valAt (by omega), chowRobbinsVal_eq_valAt (by omega)]
  have heq : h + (t + 1) = (h + 1) + t := by omega
  rw [heq]
  exact valAt_mono_heads (by omega)

/-- Deterministic constant-horizon stopping tree that always tosses `d` more times. -/
def constHorizTree : (d : ℕ) → StoppingTree d
  | 0 => .stop
  | d + 1 => .toss (constHorizTree d) (constHorizTree d)

/-- Expected payoff of stopping deterministically after `d` future fair tosses. -/
theorem treePayoff_constHorizTree :
    ∀ (d h n : ℕ),
      treePayoff (constHorizTree d) h n = ((h : ℝ) + (d : ℝ) / 2) / ((n + d : ℕ) : ℝ)
  | 0, h, n => by simp [constHorizTree, treePayoff]
  | d + 1, h, n => by
      simp only [constHorizTree, treePayoff,
        treePayoff_constHorizTree d (h + 1) (n + 1),
        treePayoff_constHorizTree d h (n + 1)]
      have hnd : ((n + 1 + d : ℕ) : ℝ) = ((n + (d + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n + 1 + d = n + (d + 1))
      rw [hnd]
      push_cast
      ring

/-- Universal lower bound `1 / 2 ≤ valAt h n` for `1 ≤ n` and `h ≤ n`. -/
theorem half_le_valAt {h n : ℕ} (hn : 1 ≤ n) (hle : h ≤ n) :
    (1 / 2 : ℝ) ≤ valAt h n := by
  have hbound : ∀ d : ℕ,
      (1 / 2 : ℝ) + (2 * (h : ℝ) - (n : ℝ)) * (1 / (2 * ((n : ℝ) + (d : ℝ)))) ≤ valAt h n := by
    intro d
    have hpos : (0 : ℝ) < (n + d : ℕ) := by exact_mod_cast (by omega : 0 < n + d)
    have hpos' : (0 : ℝ) < (n : ℝ) + (d : ℝ) := by exact_mod_cast hpos
    have h_eq :
        (1 / 2 : ℝ) + (2 * (h : ℝ) - (n : ℝ)) * (1 / (2 * ((n : ℝ) + (d : ℝ)))) =
          ((h : ℝ) + (d : ℝ) / 2) / ((n + d : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [h_eq, ← treePayoff_constHorizTree d h n]
    exact le_trans (treePayoff_le_valHoriz (constHorizTree d) h n) (valHoriz_le_valAt d hle)
  have htend_inv :
      Filter.Tendsto (fun d : ℕ => 1 / (2 * ((n : ℝ) + (d : ℝ)))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun d : ℕ => (d : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun d : ℕ => (n : ℝ) + (d : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop (n : ℝ) h1
    have h3 : Filter.Tendsto (fun d : ℕ => 2 * ((n : ℝ) + (d : ℝ))) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) h2
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp h3
  have htend :
      Filter.Tendsto
        (fun d : ℕ => (1 / 2 : ℝ) + (2 * (h : ℝ) - (n : ℝ)) * (1 / (2 * ((n : ℝ) + (d : ℝ)))))
        Filter.atTop (nhds (1 / 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul htend_inv)
  exact le_of_tendsto' htend hbound

/-- Universal lower bound for continuation values: `1 / 2 ≤ contAt h n` for all `h ≤ n`. -/
theorem half_le_contAt {h n : ℕ} (hle : h ≤ n) :
    (1 / 2 : ℝ) ≤ contAt h n := by
  unfold contAt
  have h1 := half_le_valAt (by omega : 1 ≤ n + 1) (Nat.add_le_add_right hle 1)
  have h2 := half_le_valAt (by omega : 1 ≤ n + 1) (Nat.le_succ_of_le hle)
  linarith

/-- Lemma `lem:val-zero-zero`: from the start of the game, the first toss enters the state
`(h, n) = (1, 1)` (value `valAt 1 1 = 1`) or `(h, n) = (0, 1)`, so
`contAt 0 0 = (1 + valAt 0 1) / 2`; the Bellman
equation at `(0, 0)` then gives `valAt 0 0 = contAt 0 0`, matching the `(0, 0)` branch of
`chowRobbinsVal`. -/
theorem chowRobbinsVal_zero_zero :
    contAt 0 0 = (1 + valAt 0 1) / 2 ∧ valAt 0 0 = (1 + valAt 0 1) / 2 ∧
      chowRobbinsVal 0 0 = (1 + valAt 0 1) / 2 := by
  have h11 : valAt 1 1 = 1 := by
    have h1 : (1 : ℝ) ≤ valAt 1 1 := by
      simpa using payoff_le_valAt (h := 1) (n := 1) le_rfl
    exact le_antisymm (valAt_le_one le_rfl) h1
  have hc : contAt 0 0 = (1 + valAt 0 1) / 2 := by
    show (valAt 1 1 + valAt 0 1) / 2 = (1 + valAt 0 1) / 2
    rw [h11]
  have hhalf : (1 / 2 : ℝ) ≤ contAt 0 0 := half_le_contAt (Nat.zero_le 0)
  have hb := valAt_bellman (h := 0) (n := 0) (Nat.zero_le 0)
  simp only [Nat.cast_zero, zero_div] at hb
  refine ⟨hc, ?_, by simp [chowRobbinsVal]⟩
  rw [hb, max_eq_right (show (0 : ℝ) ≤ contAt 0 0 by linarith), hc]

theorem half_le_chowRobbinsVal (h t : ℕ) :
    (1 / 2 : ℝ) ≤ chowRobbinsVal h t := by
  unfold chowRobbinsVal
  split_ifs with h0
  · have hv : (1 / 2 : ℝ) ≤ valAt 0 1 := half_le_valAt (by omega) (by omega)
    linarith
  · exact half_le_valAt (by omega) (Nat.le_add_right h t)

/-! ## 5. Adapted Infinite-Horizon Stopping Rules & Non-Negative Supermartingale OST -/

/-- Probability that `σ` has not yet stopped within `K` tosses. -/
noncomputable def probUnstopped : StoppingRule → ℕ → ℝ
  | σ, 0 => if σ 0 Fin.elim0 then 0 else 1
  | σ, K + 1 =>
      if σ 0 Fin.elim0 then 0
      else (probUnstopped (shiftStoppingRule true σ) K +
            probUnstopped (shiftStoppingRule false σ) K) / 2

/-- Almost-sure finiteness `P(τ < ∞) = 1`, expressed as `lim_{K → ∞} P(τ > n + K) = 0`. -/
def IsASFinite (σ : StoppingRule) : Prop :=
  Filter.Tendsto (probUnstopped σ) Filter.atTop (nhds 0)

/-- Truncation of an infinite-horizon `StoppingRule` at horizon `K` into a `StoppingTree K`. -/
def truncStoppingRule : StoppingRule → (K : ℕ) → StoppingTree K
  | _, 0 => .stop
  | σ, K + 1 =>
      if σ 0 Fin.elim0 then .stop
      else .toss (truncStoppingRule (shiftStoppingRule true σ) K)
                 (truncStoppingRule (shiftStoppingRule false σ) K)

lemma stoppedPayoffSum_le_truncTree :
    ∀ (σ : StoppingRule) (K h n : ℕ),
      stoppedPayoffSum σ K h n ≤ treePayoff (truncStoppingRule σ K) h n
  | σ, 0, h, n => by
      simp only [stoppedPayoffSum, truncStoppingRule, treePayoff]
      split_ifs
      · exact le_rfl
      · positivity
  | σ, K + 1, h, n => by
      simp only [stoppedPayoffSum, truncStoppingRule]
      split_ifs
      · simp [treePayoff]
      · simp only [treePayoff]
        have h1 := stoppedPayoffSum_le_truncTree (shiftStoppingRule true σ) K (h + 1) (n + 1)
        have h2 := stoppedPayoffSum_le_truncTree (shiftStoppingRule false σ) K h (n + 1)
        linarith

lemma truncTree_le_stoppedPayoffSum_add_unstopped :
    ∀ (σ : StoppingRule) (K : ℕ) {h n : ℕ}, h ≤ n →
      treePayoff (truncStoppingRule σ K) h n ≤
        stoppedPayoffSum σ K h n + probUnstopped σ K
  | σ, 0, h, n, hle => by
      simp only [truncStoppingRule, treePayoff, stoppedPayoffSum, probUnstopped]
      split_ifs
      · linarith
      · simp only [zero_add]
        by_cases hn : n = 0
        · subst hn; simp
        · exact div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity)
  | σ, K + 1, h, n, hle => by
      simp only [truncStoppingRule, stoppedPayoffSum, probUnstopped]
      split_ifs
      · simp [treePayoff]
      · simp only [treePayoff]
        have h1 := truncTree_le_stoppedPayoffSum_add_unstopped
          (shiftStoppingRule true σ) K (Nat.add_le_add_right hle 1)
        have h2 := truncTree_le_stoppedPayoffSum_add_unstopped
          (shiftStoppingRule false σ) K (Nat.le_succ_of_le hle)
        linarith

/-- Every adapted stopping rule `σ` satisfies `stoppedPayoffSum σ K h n ≤ valAt h n`. -/
theorem stoppedPayoffSum_le_valAt (σ : StoppingRule) (K : ℕ) {h n : ℕ} (hle : h ≤ n) :
    stoppedPayoffSum σ K h n ≤ valAt h n :=
  le_trans (stoppedPayoffSum_le_truncTree σ K h n)
    (le_trans (treePayoff_le_valHoriz (truncStoppingRule σ K) h n) (valHoriz_le_valAt K hle))

/-- Finite-cutoff non-negative supermartingale upper bound on adapted stopping rules:
if `M_proc` is non-negative (`0 ≤ M_proc m S`), majorizes `h / m` on reachable states, and is
a discrete supermartingale for all `m ≥ N`, then `stoppedPayoffSum σ K h m ≤ M_proc m (2*h - m)`
for every finite cutoff horizon `K`, proved by induction on `K` using `0 ≤ M_proc` on unstopped
paths at horizon `m + K` (no unbounded stopping-time limit or Fatou passage is formalized). -/
theorem nonneg_supermartingale_ost_rule
    {M_proc : ℕ → ℤ → ℝ} {N : ℕ}
    (hnonneg : ∀ m ≥ N, ∀ S : ℤ, 0 ≤ M_proc m S)
    (hmaj : ∀ m ≥ N, ∀ h ≤ m, (h : ℝ) / m ≤ M_proc m (2 * (h : ℤ) - m))
    (hsuper : ∀ m ≥ N, ∀ S : ℤ,
      (M_proc (m + 1) (S + 1) + M_proc (m + 1) (S - 1)) / 2 ≤ M_proc m S) :
    ∀ (K : ℕ) (σ : StoppingRule) {h m : ℕ},
      N ≤ m → h ≤ m → stoppedPayoffSum σ K h m ≤ M_proc m (2 * (h : ℤ) - m)
  | 0, σ, h, m, hmN, hle => by
      simp only [stoppedPayoffSum]
      split_ifs
      · exact hmaj m hmN h hle
      · exact hnonneg m hmN (2 * (h : ℤ) - m)
  | K + 1, σ, h, m, hmN, hle => by
      simp only [stoppedPayoffSum]
      split_ifs
      · exact hmaj m hmN h hle
      · have h1 := nonneg_supermartingale_ost_rule hnonneg hmaj hsuper K
          (shiftStoppingRule true σ) (Nat.le_succ_of_le hmN) (Nat.add_le_add_right hle 1)
        have h2 := nonneg_supermartingale_ost_rule hnonneg hmaj hsuper K
          (shiftStoppingRule false σ) (Nat.le_succ_of_le hmN) (Nat.le_succ_of_le hle)
        have hs1 : 2 * ((h + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = (2 * (h : ℤ) - m) + 1 := by
          push_cast; ring
        have hs2 : 2 * (h : ℤ) - ((m + 1 : ℕ) : ℤ) = (2 * (h : ℤ) - m) - 1 := by
          push_cast; ring
        rw [hs1] at h1
        rw [hs2] at h2
        exact le_trans (by linarith) (hsuper m hmN (2 * (h : ℤ) - m))

/-- Canonical `valAt` non-negative supermartingale upper bound:
any non-negative discrete supermartingale `M_proc` majorizing `h / m` for `m ≥ N` satisfies
`0 ≤ M_proc N (2 * h - N)` and `valAt h N ≤ min 1 (M_proc N (2 * h - N))` for all `h ≤ N`. -/
theorem nonneg_supermartingale_ost_upper
    {M_proc : ℕ → ℤ → ℝ} {N h : ℕ} (hle : h ≤ N)
    (hnonneg : ∀ m ≥ N, ∀ S : ℤ, 0 ≤ M_proc m S)
    (hmaj : ∀ m ≥ N, ∀ h' ≤ m, (h' : ℝ) / m ≤ M_proc m (2 * (h' : ℤ) - m))
    (hsuper : ∀ m ≥ N, ∀ S : ℤ,
      (M_proc (m + 1) (S + 1) + M_proc (m + 1) (S - 1)) / 2 ≤ M_proc m S) :
    0 ≤ M_proc N (2 * (h : ℤ) - N) ∧ valAt h N ≤ min 1 (M_proc N (2 * (h : ℤ) - N)) := by
  refine ⟨hnonneg N le_rfl (2 * (h : ℤ) - N), le_min (valAt_le_one hle) ?_⟩
  have hhoriz : ∀ (k : ℕ) {m h' : ℕ}, N ≤ m → h' ≤ m →
      valHoriz k h' m ≤ M_proc m (2 * (h' : ℤ) - m) := by
    intro k
    induction k with
    | zero =>
        intro m h' hmN hh'
        exact hmaj m hmN h' hh'
    | succ j ih =>
        intro m h' hmN hh'
        simp only [valHoriz]
        refine max_le (hmaj m hmN h' hh') ?_
        have h1 := ih (Nat.le_succ_of_le hmN) (Nat.add_le_add_right hh' 1)
        have h2 := ih (Nat.le_succ_of_le hmN) (Nat.le_succ_of_le hh')
        have hs1 : 2 * ((h' + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = (2 * (h' : ℤ) - m) + 1 := by
          push_cast; ring
        have hs2 : 2 * (h' : ℤ) - ((m + 1 : ℕ) : ℤ) = (2 * (h' : ℤ) - m) - 1 := by
          push_cast; ring
        rw [hs1] at h1
        rw [hs2] at h2
        exact le_trans (by linarith) (hsuper m hmN (2 * (h' : ℤ) - m))
  exact ciSup_le fun k => hhoriz k le_rfl hle

/-! ## 6. Dvoretzky Continuous-Initial-Heads Shift & Backward-Induction Envelope Soundness -/

/-- Continuous-initial-heads finite-horizon value `V_k^{cont}(u, n)` (Dvoretzky 1967). -/
noncomputable def valHorizReal : ℕ → ℝ → ℕ → ℝ
  | 0, u, n => u / n
  | k + 1, u, n =>
      max (u / n) ((valHorizReal k (u + 1) (n + 1) + valHorizReal k u (n + 1)) / 2)

lemma valHoriz_eq_valHorizReal :
    ∀ (k h n : ℕ), valHoriz k h n = valHorizReal k (h : ℝ) n
  | 0, h, n => rfl
  | k + 1, h, n => by
      simp only [valHoriz, valHorizReal, valHoriz_eq_valHorizReal k (h + 1) (n + 1),
        valHoriz_eq_valHorizReal k h (n + 1)]
      push_cast
      rfl

/-- Dvoretzky shift bound: increasing initial heads by `δ ≥ 0` at toss `n ≥ 1` increases
any `k`-horizon value by at most `δ / n`. -/
theorem valHorizReal_add_le :
    ∀ (k : ℕ) (u : ℝ) {δ : ℝ} {n : ℕ},
      1 ≤ n → 0 ≤ δ → valHorizReal k (u + δ) n ≤ valHorizReal k u n + δ / n
  | 0, u, δ, n, _hn, _hδ => by
      simp only [valHorizReal, add_div]
      exact le_rfl
  | k + 1, u, δ, n, hn, hδ => by
      simp only [valHorizReal]
      let mL : ℝ := u / (n : ℝ)
      let mR : ℝ := (valHorizReal k (u + 1) (n + 1) + valHorizReal k u (n + 1)) / 2
      refine max_le ?_ ?_
      · rw [add_div]
        have hleL : mL ≤ max mL mR := le_max_left mL mR
        dsimp only [mL, mR] at hleL ⊢
        linarith
      · have h1 := valHorizReal_add_le k (u + 1) (by omega : 1 ≤ n + 1) hδ
        have h2 := valHorizReal_add_le k u (by omega : 1 ≤ n + 1) hδ
        have hu1 : u + 1 + δ = u + δ + 1 := by ring
        rw [hu1] at h1
        have hdiv : δ / ((n + 1 : ℕ) : ℝ) ≤ δ / (n : ℝ) := by
          exact div_le_div_of_nonneg_left hδ (by positivity)
            (by exact_mod_cast Nat.le_succ n)
        have hleR : mR ≤ max mL mR := le_max_right mL mR
        dsimp only [mL, mR] at hleR ⊢
        linarith

/-- Continuous-state supermartingale upper bound on `valHorizReal` for all real `u`. -/
theorem valHorizReal_le_of_real_supermartingale
    {ψ : ℕ → ℝ → ℝ} {N : ℕ}
    (hmaj : ∀ m ≥ N, ∀ S : ℝ, S / (m : ℝ) ≤ ψ m S)
    (hsuper : ∀ m ≥ N, ∀ S : ℝ, (ψ (m + 1) (S + 1) + ψ (m + 1) (S - 1)) / 2 ≤ ψ m S) :
    ∀ (k : ℕ) (u : ℝ) {m : ℕ},
      1 ≤ m → N ≤ m → valHorizReal k u m ≤ 1 / 2 + ψ m (2 * u - (m : ℝ)) / 2
  | 0, u, m, hm1, hmN => by
      simp only [valHorizReal]
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hpay : u / (m : ℝ) = 1 / 2 + ((2 * u - (m : ℝ)) / (m : ℝ)) / 2 := by
        field_simp
        ring
      rw [hpay]
      have hm_maj := hmaj m hmN (2 * u - (m : ℝ))
      linarith
  | k + 1, u, m, hm1, hmN => by
      simp only [valHorizReal]
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
      refine max_le ?_ ?_
      · have hpay : u / (m : ℝ) = 1 / 2 + ((2 * u - (m : ℝ)) / (m : ℝ)) / 2 := by
          field_simp
          ring
        rw [hpay]
        have hm_maj := hmaj m hmN (2 * u - (m : ℝ))
        linarith
      · have h1 := valHorizReal_le_of_real_supermartingale hmaj hsuper k (u + 1)
          (by omega : 1 ≤ m + 1) (Nat.le_succ_of_le hmN)
        have h2 := valHorizReal_le_of_real_supermartingale hmaj hsuper k u
          (by omega : 1 ≤ m + 1) (Nat.le_succ_of_le hmN)
        have hs1 : 2 * (u + 1) - ((m + 1 : ℕ) : ℝ) = (2 * u - (m : ℝ)) + 1 := by
          push_cast; ring
        have hs2 : 2 * u - ((m + 1 : ℕ) : ℝ) = (2 * u - (m : ℝ)) - 1 := by
          push_cast; ring
        rw [hs1] at h1
        rw [hs2] at h2
        have hsup := hsuper m hmN (2 * u - (m : ℝ))
        linarith

/-- Dvoretzky continuous-tangency stopping lemma:
If a real-state function `ψ` majorizes the payoff (`S / m ≤ ψ m S` for every real `S` and
every time `m ≥ n + 1`), is a supermartingale at every time `m ≥ n + 1`
(`(ψ (m + 1) (S + 1) + ψ (m + 1) (S - 1)) / 2 ≤ ψ m S`), has strictly negative drift at
`(n, s₀)`, and is tangent to `s₀ / n` at `(n, s₀)` (`ψ n s₀ ≤ s₀ / n`), then every integer
state `(h, n)` with `1 ≤ n`, `h ≤ n` and `2*h - n ≥ s₀` satisfies `contAt h n < h / n` and `valAt h n = h / n`. -/
theorem stop_of_real_supermartingale_tangent
    {ψ : ℕ → ℝ → ℝ} {n h : ℕ} {s₀ : ℝ}
    (hn : 1 ≤ n) (hle : h ≤ n)
    (hs_ge : s₀ ≤ 2 * (h : ℝ) - (n : ℝ))
    (hmaj : ∀ m ≥ n + 1, ∀ S : ℝ, S / (m : ℝ) ≤ ψ m S)
    (hsuper : ∀ m ≥ n + 1, ∀ S : ℝ, (ψ (m + 1) (S + 1) + ψ (m + 1) (S - 1)) / 2 ≤ ψ m S)
    (htang : ψ n s₀ ≤ s₀ / (n : ℝ))
    (hdrift : (ψ (n + 1) (s₀ + 1) + ψ (n + 1) (s₀ - 1)) / 2 < ψ n s₀) :
    contAt h n < (h : ℝ) / n ∧ valAt h n = (h : ℝ) / n := by
  let u₀ : ℝ := ((n : ℝ) + s₀) / 2
  let δ : ℝ := (h : ℝ) - u₀
  have hδ : 0 ≤ δ := by
    dsimp only [δ, u₀]
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let C_hi : ℝ := 1 / 2 + (ψ (n + 1) (s₀ + 1) + ψ (n + 1) (s₀ - 1)) / 4 + δ / (n : ℝ)
  have hbound : ∀ k : ℕ,
      (valHoriz k (h + 1) (n + 1) + valHoriz k h (n + 1)) / 2 ≤ C_hi := by
    intro k
    rw [valHoriz_eq_valHorizReal, valHoriz_eq_valHorizReal]
    have hh1 : ((h + 1 : ℕ) : ℝ) = (u₀ + 1) + δ := by
      dsimp only [δ]; push_cast; ring
    have hh0 : (h : ℝ) = u₀ + δ := by
      dsimp only [δ]; ring
    rw [hh1, hh0]
    have hsh1 := valHorizReal_add_le k (u₀ + 1) (by omega : 1 ≤ n + 1) hδ
    have hsh0 := valHorizReal_add_le k u₀ (by omega : 1 ≤ n + 1) hδ
    have hv1 := valHorizReal_le_of_real_supermartingale hmaj hsuper k (u₀ + 1)
      (by omega : 1 ≤ n + 1) le_rfl
    have hv0 := valHorizReal_le_of_real_supermartingale hmaj hsuper k u₀
      (by omega : 1 ≤ n + 1) le_rfl
    have hs1 : 2 * (u₀ + 1) - ((n + 1 : ℕ) : ℝ) = s₀ + 1 := by
      dsimp only [u₀]; push_cast; ring
    have hs0 : 2 * u₀ - ((n + 1 : ℕ) : ℝ) = s₀ - 1 := by
      dsimp only [u₀]; push_cast; ring
    rw [hs1] at hv1
    rw [hs0] at hv0
    have hdiv : δ / ((n + 1 : ℕ) : ℝ) ≤ δ / (n : ℝ) :=
      div_le_div_of_nonneg_left hδ hn_pos (by exact_mod_cast Nat.le_succ n)
    dsimp only [C_hi]
    linarith
  have hcont_le : contAt h n ≤ C_hi :=
    le_of_tendsto' (tendsto_valHoriz_cont hle) hbound
  have hChi_lt : C_hi < (h : ℝ) / n := by
    have hu_eq : 1 / 2 + (s₀ / (n : ℝ)) / 2 + δ / (n : ℝ) = (h : ℝ) / n := by
      dsimp only [δ, u₀]
      field_simp
      ring
    dsimp only [C_hi]
    linarith
  have hlt : contAt h n < (h : ℝ) / n := lt_of_le_of_lt hcont_le hChi_lt
  exact ⟨hlt, valAt_eq_payoff_of_contAt_le hle (le_of_lt hlt)⟩

/-- Soundness of outward-rounded finite backward dynamic programming from horizon `N`:
if `U N` upper-bounds `valAt · N` and each step `U n` upper-bounds `backwardStep n (U (n + 1))`,
then `U n h` upper-bounds `valAt h n` across all `n₀ ≤ n ≤ N` and `h ≤ n`. -/
theorem backward_upper_from_horizon
    {U : ℕ → ℕ → ℝ} {n₀ N : ℕ}
    (hterm : ∀ h ≤ N, valAt h N ≤ U N h)
    (hstep : ∀ n, n₀ ≤ n → n < N → ∀ h ≤ n, backwardStep n (U (n + 1)) h ≤ U n h) :
    ∀ {n h : ℕ}, n₀ ≤ n → n ≤ N → h ≤ n → valAt h n ≤ U n h := by
  intro n h hn₀ hnN hle
  obtain ⟨d, rfl⟩ : ∃ d, N = n + d := ⟨N - n, by omega⟩
  induction d generalizing n h with
  | zero =>
      simp only [Nat.add_zero] at hterm ⊢
      exact hterm h hle
  | succ m ih =>
      have h_ih1 : valAt (h + 1) (n + 1) ≤ U (n + 1) (h + 1) :=
        ih (hterm := by simpa [Nat.add_assoc, Nat.add_comm 1 m] using hterm)
           (hstep := fun k hk1 hk2 => hstep k hk1 (by omega))
           (by omega) (by omega) (by omega)
      have h_ih2 : valAt h (n + 1) ≤ U (n + 1) h :=
        ih (hterm := by simpa [Nat.add_assoc, Nat.add_comm 1 m] using hterm)
           (hstep := fun k hk1 hk2 => hstep k hk1 (by omega))
           (by omega) (by omega) (by omega)
      rw [valAt_bellman hle]
      refine le_trans ?_ (hstep n hn₀ (by omega) h hle)
      unfold backwardStep contAt
      exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))

/-- Continuation-value corollary of `backward_upper_from_horizon` at toss `n < N`. -/
theorem backward_contAt_upper_from_horizon
    {U : ℕ → ℕ → ℝ} {n₀ N n h : ℕ}
    (hn₀ : n₀ ≤ n + 1) (hnN : n < N) (hle : h ≤ n)
    (hterm : ∀ h' ≤ N, valAt h' N ≤ U N h')
    (hstep : ∀ k, n₀ ≤ k → k < N → ∀ h' ≤ k, backwardStep k (U (k + 1)) h' ≤ U k h') :
    contAt h n ≤ (U (n + 1) (h + 1) + U (n + 1) h) / 2 := by
  unfold contAt
  have h1 := backward_upper_from_horizon hterm hstep hn₀ (by omega) (Nat.add_le_add_right hle 1)
  have h2 := backward_upper_from_horizon hterm hstep hn₀ (by omega) (Nat.le_succ_of_le hle)
  linarith

lemma upperDPSteps_mono {u₁ u₂ : ℕ → ℕ → ℝ} {N₁ N₂ : ℕ} :
    ∀ (steps n : ℕ),
      (∀ h ≤ n + steps, u₁ N₁ h ≤ u₂ N₂ h) →
      ∀ h ≤ n, upperDPSteps u₁ N₁ steps n h ≤ upperDPSteps u₂ N₂ steps n h := by
  intro steps
  induction steps with
  | zero =>
      intro n hle h hh
      simpa [upperDPSteps] using hle h (by omega)
  | succ s ih =>
      intro n hle h hh
      simp only [upperDPSteps]
      unfold backwardStep
      have h1 := ih (n + 1) (fun h' hh' => hle h' (by omega)) (h + 1) (by omega)
      have h2 := ih (n + 1) (fun h' hh' => hle h' (by omega)) h (by omega)
      exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))

lemma upperDPSteps_succ_right (uTerm : ℕ → ℕ → ℝ) (N : ℕ) :
    ∀ (steps n h : ℕ),
      upperDPSteps uTerm (N + 1) (steps + 1) n h =
        upperDPSteps (fun _ h' => backwardStep (n + steps) (uTerm (N + 1)) h') N steps n h := by
  intro steps
  induction steps with
  | zero =>
      intro n h
      simp [upperDPSteps]
  | succ s ih =>
      intro n h
      change backwardStep n (upperDPSteps uTerm (N + 1) (s + 1) (n + 1)) h =
        backwardStep n
          (upperDPSteps (fun _ h' => backwardStep (n + (s + 1)) (uTerm (N + 1)) h') N s (n + 1)) h
      unfold backwardStep
      rw [ih (n + 1) (h + 1), ih (n + 1) h]
      have hidx : n + 1 + s = n + (s + 1) := by omega
      simp only [hidx]
      rfl

lemma valAt_le_upperDPSteps {uTerm : ℕ → ℕ → ℝ} {N : ℕ} :
    ∀ (steps n : ℕ),
      n + steps = N →
      (∀ h ≤ N, valAt h N ≤ uTerm N h) →
      ∀ h ≤ n, valAt h n ≤ upperDPSteps uTerm N steps n h := by
  intro steps
  induction steps with
  | zero =>
      intro n hsum hterm h hh
      have hnN : n = N := by omega
      subst hnN
      simpa [upperDPSteps] using hterm h hh
  | succ s ih =>
      intro n hsum hterm h hh
      simp only [upperDPSteps]
      rw [valAt_bellman hh]
      unfold backwardStep contAt
      have h1 := ih (n + 1) (by omega) hterm (h + 1) (by omega)
      have h2 := ih (n + 1) (by omega) hterm h (by omega)
      exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))

/-- Exact real-valued backward-induction horizon monotonicity: for any non-negative discrete
supermartingale `M_proc` majorizing `h / m` for `m ≥ N`, exact backward induction from
`uTerm m h := min 1 (M_proc m (2 * h - m))` upper-bounds `valAt h n` and is antitone
(non-increasing) as the terminal horizon increases from `N` to `N + 1`, at every state `(h, n)` with `1 ≤ n₀ ≤ n ≤ N` and `h ≤ n`. -/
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
        upperDP uTerm (N + 1) n h ≤ upperDP uTerm N n h := by
  dsimp only
  intro n h hn₀n hnN hh
  let uTerm : ℕ → ℕ → ℝ := fun m h' => min 1 (M_proc m (2 * (h' : ℤ) - m))
  have hterm : ∀ h' ≤ N, valAt h' N ≤ uTerm N h' := fun h' hh' =>
    (nonneg_supermartingale_ost_upper hh' hnonneg hmaj hsuper).2
  constructor
  · unfold upperDP
    exact valAt_le_upperDPSteps (N - n) n (by omega) hterm h hh
  · unfold upperDP
    have hsub : N + 1 - n = (N - n) + 1 := by omega
    rw [hsub, upperDPSteps_succ_right]
    refine upperDPSteps_mono (N - n) n (fun h' hh' => ?_) h hh
    have hidx : n + (N - n) = N := by omega
    rw [hidx]
    have hh'N : h' ≤ N := by omega
    unfold backwardStep
    refine max_le ?_ ?_
    · exact le_min (div_le_one_of_le₀ (by exact_mod_cast hh'N) (by positivity))
        (hmaj N le_rfl h' hh'N)
    · refine le_min ?_ ?_
      · have h1 : uTerm (N + 1) (h' + 1) ≤ 1 := min_le_left _ _
        have h2 : uTerm (N + 1) h' ≤ 1 := min_le_left _ _
        linarith
      · have h1 : uTerm (N + 1) (h' + 1) ≤
            M_proc (N + 1) (2 * ((h' + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)) := min_le_right _ _
        have h2 : uTerm (N + 1) h' ≤
            M_proc (N + 1) (2 * (h' : ℤ) - ((N + 1 : ℕ) : ℤ)) := min_le_right _ _
        have hs1 : 2 * ((h' + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ) = (2 * (h' : ℤ) - (N : ℤ)) + 1 := by
          push_cast; ring
        have hs2 : 2 * (h' : ℤ) - ((N + 1 : ℕ) : ℤ) = (2 * (h' : ℤ) - (N : ℤ)) - 1 := by
          push_cast; ring
        rw [hs1] at h1
        rw [hs2] at h2
        have hs := hsuper N le_rfl (2 * (h' : ℤ) - (N : ℤ))
        linarith

end ChowRobbins
