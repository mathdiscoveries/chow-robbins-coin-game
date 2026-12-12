/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChowRobbins.Defs
public import ChowRobbins.ModelAndOST
public import ChowRobbins.SupermartingaleSOS
public import ChowRobbins.CatalanAndWallisToss
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Tactic

/-!
# Decaying Tail `U_tail`, Taylor–Lagrange Drift, Crossing-Pigeonhole Barrier, Small-`n` Elton Mismatches, & SWAR Soundness

Formalizes the decaying left-tail supermartingale `U_tail`, Shepp operator identities and
discrete-to-continuous Taylor–Lagrange drift bound, both-parity `Θ(X^{1 - γ})` crossing-pigeonhole
tightness, unconditional `h*(8) = 5` and the `n = 8` Elton 3-term ceiling mismatch (with box-certified
ceiling values at `n ∈ {28, 220, 296, 384}`), and
96-bit-stride SWAR arithmetic soundness (`sources/claims.md`). Generated and checked by AI systems.

1. **Decaying Left-Tail Supermartingale `U_tail` (`uTail_pos`, `uTail_majorizes`, `uTail_drift_nonneg`, `uTail_drift_left_tail`):**
   - Decaying left-tail supermartingale `U_tail(m, S) = (9/25) * (√(S^2 + 5m) + (19/20) S) / m`:
     global positivity for all `m ≥ 1, S ∈ ℝ`, majorization `S / m ≤ U_tail(m, S)` for
     `m ≥ 1000` and `S ≤ √(2m + 1)`, and strict negative discrete drift for all `S ≥ 0` and all
     `S ≤ -2√m` (`m ≥ 1`).
2. **Exact Shepp Operator Identities & Taylor–Lagrange Drift (`sheppPolyOp_even`, `sheppPolyOp_odd`,
   `taylor_lagrange_discrete_drift`):**
   - Exact algebraic identities `sheppPolyOp (E_K) = -((2K + 1) / (2K)!!) X^{2K}` and
     `sheppPolyOp (O_K) = -((2K + 2) / (2K + 1)!!) X^{2K + 1}` (so `(sheppPolyOp (E_K)).eval z ≤ 0`
     for all `z`, `sheppPolyOp_even_eval_nonpos`).
   - Exact discrete-to-continuous Taylor–Lagrange drift bound
     `|2 m^{3/2} Δu(m, S) - L(p)(S / √m)| ≤ (M_4 + 3 M_time + 6 M_shift) / (12 N)` for any
     polynomial `p : Polynomial ℝ`, `m ≥ N ≥ 1`, and `z = S / √m ∈ [zMin, zMax]` with `zMin < 0 < zMax`,
     given `M_4 ≥ |p⁗|` on `[zMin - 1/√(N + 1), zMax + 1/√(N + 1)]`, `M_time ≥ |3p + 5ζp' + ζ²p''|` and
     `M_shift ≥ |3p'' + ζp'''|` on `[zMin, zMax]`.
3. **Crossing-Pigeonhole Tightness (`crossing_pigeonhole_tightness_both_parities`, `crossing_pigeonhole_tightness_total`,
   `crossing_pigeonhole_elton_17_24`):**
   - Unconditional matching upper and lower bounds `|𝒰_η(X)| = Θ(X^{1 - γ})` on BOTH parities
     `η ∈ {0, 1}` (and on total `𝒰(X)`) for arbitrary `α > 0`, `0 < γ < 1/2`, `C > 0`, and any
     remainder `R` with derivative `R'` on `[t₀, ∞)` for some `t₀ > 0` and `√t R'(t) → 0`
     (for `h̃ = approxThreshold α R`), with ZERO Diophantine hypothesis on `α`.
   - Explicit instantiation at Elton's exponent `γ = 7 / 24` (`1 - γ = 17 / 24`).
4. **Unconditional In-Kernel Determination of `h*(8) = 5` & Box-Certified `n = 8` Elton 3-Term Ceiling Mismatch:**
   - `optimal_threshold_n8_eq_5`: proves `contVal 5 3 < 5 / 8`, `4 / 8 < contVal 4 4`, full
     decision partition across all `0 ≤ h ≤ 8`, and `IsLeast {h ≤ 8 | contAt h 8 ≤ h / 8} 5`.
   - `elton_three_term_ceiling_counterexample_n8`: proves
     `⌈(8 + α √8 - 1/2 + c₁ * 8^(-1/4)) / 2⌉₊ = 6 ≠ 5` for every `(α, c₁)` in the certified
     bracket `[0.839923675692, 0.839923675693] × [0.214981299571, 0.214981299574]`.
5. **SWAR Bit-Packing Arithmetic Soundness:**
   - Multi-slot 96-bit-stride packed arithmetic on `ℕ`: borrow-free bit-66 `SWAR_MAX` theorem
     (`swarMax_eq_pack_max`, `swarMax_slot_eq`), bit-0-masked parallel floor/ceil continuation
     halving (`swarHalveFloor_eq`, `swarHalveCeil_eq`), and 80-bit sub-precision linear ramp
     soundness (`swarRamp_sound`).
6. **Glued Terminal Envelopes & Banded Row-Update Soundness (`gluedUpperVal_ge_valAt`,
   `gluedLowerVal_le_valAt`, `banded_row_update_sound`):**
   - Formalizes the full inductive implication from atomic per-interval polynomial/operator bounds
     across the branch switches (`z = -3.2`, `min(polyAnsatz, uTail)`, left/right lower cutoffs
     `z = -3.1` and `z = 0.84`, and closed-form quadratic stopping region) to global upper/lower
     value envelopes for all `m ≥ N₀` (`N₀ ≥ 10000`, including `N₀ = 95,001`), plus banded
     backward DP row-update soundness with left-edge lane insertion and trimming.
7. **SWAR `2^66 - 2` Mask Equivalence & Edge-Lane Isolation (`swarSlotKeepMask_eq_keepMask_on_sums`,
   `swarHalveFloor_slotMask_eq`, `swarHalveCeil_slotMask_eq`, `swarShiftHalve_and_edgeLanes_sound`):**
   - Proves exact agreement between the implemented `2^66 - 2` per-lane clearing mask
     (`swarSlotKeepMask`) and the `2^96 - 2` mask (`swarKeepMask`) on bounded sums, shifted-self
     floor/ceil halving with upper-lane truncation, left-edge lane prepending/trimming, and
     `≤ 2^64` slot-bound preservation.
-/

@[expose] public section

namespace ChowRobbins

/-! ## 1. Decaying Left-Tail Supermartingale `U_tail` -/

/-- Global strict positivity `0 < U_tail(m, S)` for all `m ≥ 1` and `S ∈ ℝ`. -/
theorem uTail_pos {m : ℕ} (hm : 1 ≤ m) (S : ℝ) : 0 < uTail m S := by
  unfold uTail
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hrad_gt : S ^ 2 < S ^ 2 + 5 * (m : ℝ) := by linarith
  have habs_lt : |S| < Real.sqrt (S ^ 2 + 5 * (m : ℝ)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg S) hrad_gt
  have hlin : -(19 / 20 : ℝ) * S ≤ |S| := by
    rcases le_or_gt 0 S with hS | hS
    · rw [abs_of_nonneg hS]; linarith
    · rw [abs_of_neg hS]; linarith
  have hnum_pos : 0 < Real.sqrt (S ^ 2 + 5 * (m : ℝ)) + (19 / 20 : ℝ) * S := by linarith
  positivity

/-- Majorization `S / m ≤ U_tail(m, S)` for all `m ≥ 1000` and `S ≤ √(2m + 1)`. -/
theorem uTail_majorizes {m : ℕ} {S : ℝ}
    (hm : 1000 ≤ m) (hS : S ≤ Real.sqrt (2 * (m : ℝ) + 1)) :
    S / (m : ℝ) ≤ uTail m S := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1000 : (1000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rcases le_or_gt S 0 with hS0 | hS_pos
  · have hdiv_le : S / (m : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hS0 (le_of_lt hm_pos)
    exact le_trans hdiv_le (le_of_lt (uTail_pos (by omega) S))
  · have hS2 : S ^ 2 ≤ 2 * (m : ℝ) + 1 := by
      have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * (m : ℝ) + 1)]) hS
      rwa [Real.sq_sqrt (by positivity)] at hsq
    unfold uTail
    rw [div_le_div_iff_of_pos_right hm_pos]
    suffices h180 : 329 * S ≤ 180 * Real.sqrt (S ^ 2 + 5 * (m : ℝ)) by linarith
    have hrad_nn : 0 ≤ S ^ 2 + 5 * (m : ℝ) := by positivity
    have hsq_ineq : (329 * S) ^ 2 ≤ (180 * Real.sqrt (S ^ 2 + 5 * (m : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn]
      nlinarith
    have h_rhs_nn : 0 ≤ 180 * Real.sqrt (S ^ 2 + 5 * (m : ℝ)) := by positivity
    nlinarith

/-- Elementary concavity step for `U_tail`: average of child radicals is bounded by `√(S^2 + 5m + 6)`. -/
lemma avg_sqrt_uTail_step_le (m : ℕ) (S : ℝ) :
    (Real.sqrt ((S + 1) ^ 2 + 5 * ((m + 1 : ℕ) : ℝ)) +
        Real.sqrt ((S - 1) ^ 2 + 5 * ((m + 1 : ℕ) : ℝ))) / 2 ≤
      Real.sqrt (S ^ 2 + 5 * (m : ℝ) + 6) := by
  let A : ℝ := (S + 1) ^ 2 + 5 * ((m + 1 : ℕ) : ℝ)
  let B : ℝ := (S - 1) ^ 2 + 5 * ((m + 1 : ℕ) : ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 ≤ S ^ 2 + 5 * (m : ℝ) + 6 := by positivity
  have hAB : A + B = 2 * (S ^ 2 + 5 * (m : ℝ) + 6) := by
    dsimp only [A, B]; push_cast; ring
  have hsq : ((Real.sqrt A + Real.sqrt B) / 2) ^ 2 ≤ Real.sqrt (S ^ 2 + 5 * (m : ℝ) + 6) ^ 2 := by
    rw [Real.sq_sqrt hC]
    have hcs : (Real.sqrt A + Real.sqrt B) ^ 2 ≤ 2 * (Real.sqrt A ^ 2 + Real.sqrt B ^ 2) := by
      nlinarith [sq_nonneg (Real.sqrt A - Real.sqrt B)]
    rw [Real.sq_sqrt hA, Real.sq_sqrt hB, hAB] at hcs
    linarith
  have hlhs_nn : 0 ≤ (Real.sqrt A + Real.sqrt B) / 2 := by positivity
  have hrhs_nn : 0 ≤ Real.sqrt (S ^ 2 + 5 * (m : ℝ) + 6) := Real.sqrt_nonneg _
  nlinarith

/-- Strict negative discrete drift of `U_tail` for all `m ≥ 1` and `S ≥ 0`. -/
theorem uTail_drift_nonneg {m : ℕ} {S : ℝ} (hm : 1 ≤ m) (hS : 0 ≤ S) :
    (uTail (m + 1) (S + 1) + uTail (m + 1) (S - 1)) / 2 < uTail m S := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
  have havg_rad := avg_sqrt_uTail_step_le m S
  have hstep_le :
      (uTail (m + 1) (S + 1) + uTail (m + 1) (S - 1)) / 2 ≤
        (9 / 25 : ℝ) * (Real.sqrt (S ^ 2 + 5 * (m : ℝ) + 6) + (19 / 20 : ℝ) * S) /
          ((m + 1 : ℕ) : ℝ) := by
    unfold uTail
    have hrew :
        ((9 / 25 : ℝ) * (Real.sqrt ((S + 1) ^ 2 + 5 * ((m + 1 : ℕ) : ℝ)) + (19 / 20 : ℝ) * (S + 1)) /
            ((m + 1 : ℕ) : ℝ) +
          (9 / 25 : ℝ) * (Real.sqrt ((S - 1) ^ 2 + 5 * ((m + 1 : ℕ) : ℝ)) + (19 / 20 : ℝ) * (S - 1)) /
            ((m + 1 : ℕ) : ℝ)) / 2 =
          (9 / 25 : ℝ) *
            ((Real.sqrt ((S + 1) ^ 2 + 5 * ((m + 1 : ℕ) : ℝ)) +
                Real.sqrt ((S - 1) ^ 2 + 5 * ((m + 1 : ℕ) : ℝ))) / 2 + (19 / 20 : ℝ) * S) /
            ((m + 1 : ℕ) : ℝ) := by ring
    rw [hrew]
    gcongr
  have hrad_strict :
      Real.sqrt (S ^ 2 + 5 * (m : ℝ) + 6) / ((m + 1 : ℕ) : ℝ) <
        Real.sqrt (S ^ 2 + 5 * (m : ℝ)) / (m : ℝ) := by
    rw [div_lt_div_iff₀ hm1_pos hm_pos]
    have hsq_lt :
        (Real.sqrt (S ^ 2 + 5 * (m : ℝ) + 6) * (m : ℝ)) ^ 2 <
          (Real.sqrt (S ^ 2 + 5 * (m : ℝ)) * ((m + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast
      have hdiff :
          (S ^ 2 + 5 * (m : ℝ)) * ((m : ℝ) + 1) ^ 2 - (S ^ 2 + 5 * (m : ℝ) + 6) * (m : ℝ) ^ 2 =
            (2 * (m : ℝ) + 1) * S ^ 2 + 4 * (m : ℝ) ^ 2 + 5 * (m : ℝ) := by ring
      have hpos : 0 < (2 * (m : ℝ) + 1) * S ^ 2 + 4 * (m : ℝ) ^ 2 + 5 * (m : ℝ) := by positivity
      linarith
    have h1 : 0 ≤ Real.sqrt (S ^ 2 + 5 * (m : ℝ) + 6) * (m : ℝ) := by positivity
    have h2 : 0 ≤ Real.sqrt (S ^ 2 + 5 * (m : ℝ)) * ((m + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hlin_le : S / ((m + 1 : ℕ) : ℝ) ≤ S / (m : ℝ) :=
    div_le_div_of_nonneg_left hS hm_pos (by exact_mod_cast Nat.le_succ m)
  refine lt_of_le_of_lt hstep_le ?_
  unfold uTail
  have hsplit1 :
      (9 / 25 : ℝ) * (Real.sqrt (S ^ 2 + 5 * (m : ℝ) + 6) + (19 / 20 : ℝ) * S) / ((m + 1 : ℕ) : ℝ) =
        (9 / 25 : ℝ) * (Real.sqrt (S ^ 2 + 5 * (m : ℝ) + 6) / ((m + 1 : ℕ) : ℝ)) +
          (171 / 500 : ℝ) * (S / ((m + 1 : ℕ) : ℝ)) := by ring
  have hsplit2 :
      (9 / 25 : ℝ) * (Real.sqrt (S ^ 2 + 5 * (m : ℝ)) + (19 / 20 : ℝ) * S) / (m : ℝ) =
        (9 / 25 : ℝ) * (Real.sqrt (S ^ 2 + 5 * (m : ℝ)) / (m : ℝ)) +
          (171 / 500 : ℝ) * (S / (m : ℝ)) := by ring
  rw [hsplit1, hsplit2]
  linarith

/-- Strict negative discrete drift of `U_tail` on the left tail `S ≤ -2√m`
for every `m ≥ 1` via exact positive `ℤ[m, u]` SOS clearing. -/
theorem uTail_drift_left_tail {m : ℕ} {S : ℝ}
    (hm : 1 ≤ m) (hS : S ≤ -2 * Real.sqrt (m : ℝ)) :
    (uTail (m + 1) (S + 1) + uTail (m + 1) (S - 1)) / 2 < uTail m S := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
  have havg_rad := avg_sqrt_uTail_step_le m S
  have hstep_le :
      (uTail (m + 1) (S + 1) + uTail (m + 1) (S - 1)) / 2 ≤
        (9 / 25 : ℝ) * (Real.sqrt (S ^ 2 + 5 * (m : ℝ) + 6) + (19 / 20 : ℝ) * S) /
          ((m + 1 : ℕ) : ℝ) := by
    unfold uTail
    have hrew :
        ((9 / 25 : ℝ) * (Real.sqrt ((S + 1) ^ 2 + 5 * ((m + 1 : ℕ) : ℝ)) + (19 / 20 : ℝ) * (S + 1)) /
            ((m + 1 : ℕ) : ℝ) +
          (9 / 25 : ℝ) * (Real.sqrt ((S - 1) ^ 2 + 5 * ((m + 1 : ℕ) : ℝ)) + (19 / 20 : ℝ) * (S - 1)) /
            ((m + 1 : ℕ) : ℝ)) / 2 =
          (9 / 25 : ℝ) *
            ((Real.sqrt ((S + 1) ^ 2 + 5 * ((m + 1 : ℕ) : ℝ)) +
                Real.sqrt ((S - 1) ^ 2 + 5 * ((m + 1 : ℕ) : ℝ))) / 2 + (19 / 20 : ℝ) * S) /
            ((m + 1 : ℕ) : ℝ) := by ring
    rw [hrew]
    gcongr
  refine lt_of_le_of_lt hstep_le ?_
  unfold uTail
  let mr : ℝ := (m : ℝ)
  have hmr1 : 1 ≤ mr := by dsimp only [mr]; exact_mod_cast hm
  have hmr_pos : 0 < mr := by linarith
  have hS_neg : S < 0 := by
    have hsm : 0 < Real.sqrt mr := Real.sqrt_pos.mpr hmr_pos
    linarith
  let w : ℝ := S ^ 2
  let u : ℝ := w - 4 * mr
  have hu_nn : 0 ≤ u := by
    dsimp only [u, w]
    have hsm_nn : 0 ≤ 2 * Real.sqrt mr := by positivity
    have hneg_ge : 2 * Real.sqrt mr ≤ -S := by linarith
    have hsq : (2 * Real.sqrt mr) ^ 2 ≤ (-S) ^ 2 := by nlinarith
    have h4m : (2 * Real.sqrt mr) ^ 2 = 4 * mr := by
      calc (2 * Real.sqrt mr) ^ 2 = 4 * Real.sqrt mr ^ 2 := by ring
        _ = 4 * mr := by rw [Real.sq_sqrt (le_of_lt hmr_pos)]
    linarith
  have hw_eq : w = 4 * mr + u := by dsimp only [u]; ring
  let X : ℝ := 400 * (mr + 1) ^ 2 * (w + 5 * mr)
  let Y : ℝ := 400 * mr ^ 2 * (w + 5 * mr + 6)
  let Z : ℝ := 361 * w
  have hX_nn : 0 ≤ X := by dsimp only [X, w]; positivity
  have hY_nn : 0 ≤ Y := by dsimp only [Y, w]; positivity
  have hZ_nn : 0 ≤ Z := by dsimp only [Z, w]; positivity
  have hD1 : 0 < X - Y - Z := by
    have hident : X - Y - Z = (800 * mr + 39) * u + 4800 * mr ^ 2 + 2156 * mr := by
      dsimp only [X, Y, Z]; rw [hw_eq]; ring
    rw [hident]
    positivity
  have hD2 : 0 < (X - Y - Z) ^ 2 - 4 * Y * Z := by
    have hident :
        (X - Y - Z) ^ 2 - 4 * Y * Z =
          (62400 * mr ^ 2 + 62400 * mr + 1521) * u ^ 2 +
            (171200 * mr ^ 3 + 358400 * mr ^ 2 + 168168 * mr) * u +
            mr ^ 2 * (2246400 * mr ^ 2 + 6835200 * mr + 4648336) := by
      dsimp only [X, Y, Z]; rw [hw_eq]; ring
    rw [hident]
    positivity
  have hsqrt_gap := sqrt_lt_sqrt_sub_sqrt_of_sos hX_nn hY_nn hZ_nn hD1 hD2
  have hsX : Real.sqrt X = 20 * (mr + 1) * Real.sqrt (w + 5 * mr) := by
    dsimp only [X]
    rw [show 400 * (mr + 1) ^ 2 * (w + 5 * mr) = (20 * (mr + 1)) ^ 2 * (w + 5 * mr) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsY : Real.sqrt Y = 20 * mr * Real.sqrt (w + 5 * mr + 6) := by
    dsimp only [Y]
    rw [show 400 * mr ^ 2 * (w + 5 * mr + 6) = (20 * mr) ^ 2 * (w + 5 * mr + 6) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsZ : Real.sqrt Z = 19 * (-S) := by
    dsimp only [Z, w]
    rw [show 361 * S ^ 2 = (19 * (-S)) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  rw [hsX, hsY, hsZ] at hsqrt_gap
  rw [div_lt_div_iff₀ hm1_pos hm_pos]
  have hm1_cast : ((m + 1 : ℕ) : ℝ) = mr + 1 := by dsimp only [mr]; push_cast; rfl
  rw [hm1_cast]
  change (9 / 25 : ℝ) * (Real.sqrt (w + 5 * mr + 6) + (19 / 20 : ℝ) * S) * mr <
    (9 / 25 : ℝ) * (Real.sqrt (w + 5 * mr) + (19 / 20 : ℝ) * S) * (mr + 1)
  linarith

/-! ## 2. Exact Shepp Operator Identities & Discrete-to-Continuous Taylor–Lagrange Drift -/

lemma doubleFactorial_pos_nat : ∀ n : ℕ, 0 < n.doubleFactorial
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
      rw [Nat.doubleFactorial_add_two]
      exact Nat.mul_pos (by omega) (doubleFactorial_pos_nat n)

lemma sheppPolyOp_add (p q : Polynomial ℝ) :
    sheppPolyOp (p + q) = sheppPolyOp p + sheppPolyOp q := by
  unfold sheppPolyOp
  simp only [Polynomial.derivative_add, mul_add]
  ring

lemma sheppPolyOp_C_mul (a : ℝ) (p : Polynomial ℝ) :
    sheppPolyOp (Polynomial.C a * p) = Polynomial.C a * sheppPolyOp p := by
  unfold sheppPolyOp
  simp only [Polynomial.derivative_C_mul]
  ring

lemma sheppPolyOp_X_pow (k : ℕ) :
    sheppPolyOp (Polynomial.X ^ (k + 2)) =
      Polynomial.C (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * Polynomial.X ^ k -
        Polynomial.C (((k + 3 : ℕ) : ℝ)) * Polynomial.X ^ (k + 2) := by
  unfold sheppPolyOp
  simp only [Polynomial.derivative_X_pow, show k + 2 - 1 = k + 1 by omega]
  have hx1 : Polynomial.X * (Polynomial.C ((k + 2 : ℕ) : ℝ) * Polynomial.X ^ (k + 1)) =
      Polynomial.C ((k + 2 : ℕ) : ℝ) * Polynomial.X ^ (k + 2) := by
    rw [pow_succ]; ring
  have hder :
      Polynomial.derivative (Polynomial.C ((k + 2 : ℕ) : ℝ) * Polynomial.X ^ (k + 1)) =
        Polynomial.C (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * Polynomial.X ^ k := by
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    simp only [Nat.add_sub_cancel, ← mul_assoc, ← Polynomial.C_mul]
  rw [hder, hx1]
  have hsum :
      Polynomial.C (((k + 2 : ℕ) : ℝ)) * Polynomial.X ^ (k + 2) + Polynomial.X ^ (k + 2) =
        Polynomial.C (((k + 3 : ℕ) : ℝ)) * Polynomial.X ^ (k + 2) := by
    have hc : Polynomial.C (((k + 3 : ℕ) : ℝ)) = Polynomial.C (((k + 2 : ℕ) : ℝ)) + 1 := by
      rw [← map_one Polynomial.C, ← Polynomial.C_add]
      congr 1; push_cast; ring
    rw [hc]; ring
  calc Polynomial.C (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * Polynomial.X ^ k -
          Polynomial.C (((k + 2 : ℕ) : ℝ)) * Polynomial.X ^ (k + 2) - Polynomial.X ^ (k + 2)
      = Polynomial.C (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * Polynomial.X ^ k -
          (Polynomial.C (((k + 2 : ℕ) : ℝ)) * Polynomial.X ^ (k + 2) + Polynomial.X ^ (k + 2)) := by
        ring
    _ = Polynomial.C (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * Polynomial.X ^ k -
          Polynomial.C (((k + 3 : ℕ) : ℝ)) * Polynomial.X ^ (k + 2) := by rw [hsum]

/-- Exact Shepp operator identity for even Hermite–Shepp partial sums:
`sheppPolyOp (E_K) = -((2K + 1) / (2K)!!) * X^(2K)` for all `K ≥ 0`. -/
theorem sheppPolyOp_even (K : ℕ) :
    sheppPolyOp (sheppEvenPoly K) =
      -Polynomial.C (((2 * K + 1 : ℕ) : ℝ) / ((2 * K).doubleFactorial : ℝ)) *
        Polynomial.X ^ (2 * K) := by
  induction K with
  | zero =>
      unfold sheppEvenPoly sheppPolyOp
      simp
  | succ k ih =>
      unfold sheppEvenPoly
      rw [Finset.sum_range_succ]
      change sheppPolyOp (sheppEvenPoly k +
          Polynomial.C (1 / ((2 * (k + 1)).doubleFactorial : ℝ)) * Polynomial.X ^ (2 * (k + 1))) = _
      rw [sheppPolyOp_add, ih, sheppPolyOp_C_mul]
      have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2k2, sheppPolyOp_X_pow (2 * k)]
      have hdf_pos : (0 : ℝ) < ((2 * k).doubleFactorial : ℝ) := by
        exact_mod_cast doubleFactorial_pos_nat (2 * k)
      have hdf2 : ((2 * k + 2).doubleFactorial : ℝ) =
          ((2 * k + 2 : ℕ) : ℝ) * ((2 * k).doubleFactorial : ℝ) := by
        rw [Nat.doubleFactorial_add_two]; push_cast; rfl
      have hterm1 :
          Polynomial.C (1 / ((2 * k + 2).doubleFactorial : ℝ)) *
              Polynomial.C (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) =
            Polynomial.C (((2 * k + 1 : ℕ) : ℝ) / ((2 * k).doubleFactorial : ℝ)) := by
        rw [← Polynomial.C_mul]
        congr 1
        rw [hdf2]
        have h2k2_ne : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      have hterm2 :
          Polynomial.C (1 / ((2 * k + 2).doubleFactorial : ℝ)) *
              Polynomial.C ((2 * k + 3 : ℕ) : ℝ) =
            Polynomial.C (((2 * k + 3 : ℕ) : ℝ) / ((2 * k + 2).doubleFactorial : ℝ)) := by
        rw [← Polynomial.C_mul]; congr 1; ring
      have h2k3 : 2 * k + 2 + 1 = 2 * k + 3 := by omega
      rw [h2k3, mul_sub, ← mul_assoc, ← mul_assoc, hterm1, hterm2]
      ring

/-- Corollary of `sheppPolyOp_even`: `(sheppPolyOp (E_K)).eval z ≤ 0` for all `K : ℕ` and `z : ℝ`. -/
theorem sheppPolyOp_even_eval_nonpos (K : ℕ) (z : ℝ) :
    (sheppPolyOp (sheppEvenPoly K)).eval z ≤ 0 := by
  rw [sheppPolyOp_even]
  simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, neg_mul]
  have hdf_pos : (0 : ℝ) < ((2 * K).doubleFactorial : ℝ) := by
    exact_mod_cast doubleFactorial_pos_nat (2 * K)
  have hpow_nn : 0 ≤ z ^ (2 * K) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg z) K
  have hfrac_nn : 0 ≤ ((2 * K + 1 : ℕ) : ℝ) / ((2 * K).doubleFactorial : ℝ) := by positivity
  linarith [mul_nonneg hfrac_nn hpow_nn]

/-- Exact Shepp operator identity for odd Hermite–Shepp partial sums:
`sheppPolyOp (O_K) = -((2K + 2) / (2K + 1)!!) * X^(2K + 1)` for all `K ≥ 0`. -/
theorem sheppPolyOp_odd (K : ℕ) :
    sheppPolyOp (sheppOddPoly K) =
      -Polynomial.C (((2 * K + 2 : ℕ) : ℝ) / ((2 * K + 1).doubleFactorial : ℝ)) *
        Polynomial.X ^ (2 * K + 1) := by
  induction K with
  | zero =>
      unfold sheppOddPoly sheppPolyOp
      have hdf1 : (1 : ℕ).doubleFactorial = 1 := rfl
      simp only [Nat.zero_add, Finset.sum_range_one, Nat.mul_zero, hdf1,
        Nat.cast_one, div_one, map_one, one_mul, pow_one, Polynomial.derivative_X,
        Polynomial.derivative_one, mul_one, zero_sub]
      have h2 : Polynomial.C ((2 : ℕ) : ℝ) * Polynomial.X = Polynomial.X + Polynomial.X := by
        rw [Nat.cast_ofNat, show (2 : ℝ) = 1 + 1 by norm_num, Polynomial.C_add, map_one]; ring
      rw [neg_mul, h2]
      ring
  | succ k ih =>
      unfold sheppOddPoly
      rw [Finset.sum_range_succ]
      change sheppPolyOp (sheppOddPoly k +
          Polynomial.C (1 / ((2 * (k + 1) + 1).doubleFactorial : ℝ)) *
            Polynomial.X ^ (2 * (k + 1) + 1)) = _
      rw [sheppPolyOp_add, ih, sheppPolyOp_C_mul]
      have h2k3 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h2k3, sheppPolyOp_X_pow (2 * k + 1)]
      have hdf_pos : (0 : ℝ) < ((2 * k + 1).doubleFactorial : ℝ) := by
        exact_mod_cast doubleFactorial_pos_nat (2 * k + 1)
      have hdf2 : (((2 * k + 1) + 2).doubleFactorial : ℝ) =
          (((2 * k + 1) + 2 : ℕ) : ℝ) * ((2 * k + 1).doubleFactorial : ℝ) := by
        rw [Nat.doubleFactorial_add_two]; push_cast; rfl
      have hterm1 :
          Polynomial.C (1 / (((2 * k + 1) + 2).doubleFactorial : ℝ)) *
              Polynomial.C ((((2 * k + 1) + 2 : ℕ) : ℝ) * (((2 * k + 1) + 1 : ℕ) : ℝ)) =
            Polynomial.C (((2 * k + 2 : ℕ) : ℝ) / ((2 * k + 1).doubleFactorial : ℝ)) := by
        rw [← Polynomial.C_mul]
        congr 1
        rw [hdf2]
        have hne : (((2 * k + 1) + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have heq1 : ((2 * k + 1) + 1 : ℕ) = 2 * k + 2 := by omega
        rw [heq1]
        field_simp
      have hterm2 :
          Polynomial.C (1 / (((2 * k + 1) + 2).doubleFactorial : ℝ)) *
              Polynomial.C (((2 * k + 1) + 3 : ℕ) : ℝ) =
            Polynomial.C (((2 * (k + 1) + 2 : ℕ) : ℝ) / (((2 * k + 1) + 2).doubleFactorial : ℝ)) := by
        rw [← Polynomial.C_mul]
        congr 1
        have heq2 : (2 * k + 1) + 3 = 2 * (k + 1) + 2 := by omega
        rw [heq2]; ring
      rw [mul_sub, ← mul_assoc, ← mul_assoc, hterm1, hterm2]
      ring

/-- Derivative of polynomial evaluation `t ↦ p.eval t`. -/
lemma polynomial_hasDerivAt (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => p.eval t) ((Polynomial.derivative p).eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simpa only [Polynomial.eval_add, Polynomial.derivative_add] using ihp.fun_add ihq
  | monomial n a =>
      have hp : HasDerivAt (fun t : ℝ => a * t ^ n) (a * ((n : ℝ) * x ^ (n - 1))) x :=
        (hasDerivAt_pow n x).const_mul a
      convert hp using 1
      · ext t; simp [Polynomial.eval_monomial]
      · simp [Polynomial.derivative_monomial, Polynomial.eval_monomial]; ring

/-- Elementary derivative of `Real.sqrt` on `(0, ∞)` via `Real.hasDerivAt_rpow_const`. -/
lemma hasDerivAt_real_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
  have h1 := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt ht))
  have hfun : Real.sqrt = fun x : ℝ => x ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
  have hderiv : (1 : ℝ) / (2 * Real.sqrt t) = (1 / 2 : ℝ) * t ^ ((1 / 2 : ℝ) - 1) := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt ht),
        ← Real.sqrt_eq_rpow]
    have hst_ne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
    field_simp
  rw [hderiv, hfun]
  exact h1

/-- Second-order Lagrange remainder on `[a, b]` via Rolle's theorem. -/
lemma second_order_lagrange_remainder {f f' f'' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hdf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hdf' : ∀ t ∈ Set.Icc a b, HasDerivAt f' (f'' t) t) :
    ∃ θ ∈ Set.Ioo a b, f b - f a - (b - a) * f' a = ((b - a) ^ 2 / 2) * f'' θ := by
  let R : ℝ := (f b - f a - (b - a) * f' a) / (b - a) ^ 2
  let φ : ℝ → ℝ := fun t => f b - f t - (b - t) * f' t - (b - t) ^ 2 * R
  have hba_pos : 0 < b - a := by linarith
  have hφa : φ a = 0 := by
    dsimp only [φ, R]
    field_simp
    ring
  have hφb : φ b = 0 := by dsimp only [φ]; ring
  have hdφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ ((b - t) * (2 * R - f'' t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => f b - f x) (-f' t) t := by
      simpa using (hasDerivAt_const t (f b)).fun_sub (hdf t ht)
    have hbt : HasDerivAt (fun x : ℝ => b - x) (-1) t := by
      simpa using (hasDerivAt_const t b).fun_sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun x : ℝ => (b - x) * f' x) ((-1) * f' t + (b - t) * f'' t) t :=
      hbt.fun_mul (hdf' t ht)
    have h3 : HasDerivAt (fun x : ℝ => (b - x) ^ 2 * R) ((2 * (b - t) ^ 1 * (-1)) * R) t :=
      (hbt.pow 2).mul_const R
    convert (h1.fun_sub h2).fun_sub h3 using 1
    ring
  have hcont : ContinuousOn φ (Set.Icc a b) :=
    fun t ht => (hdφ t ht).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_zero hab hcont (by rw [hφa, hφb])
      (fun t ht => hdφ t (Set.Ioo_subset_Icc_self ht)) with ⟨θ, hθ_ioo, hθ_zero⟩
  refine ⟨θ, hθ_ioo, ?_⟩
  have hbt_pos : 0 < b - θ := by linarith [hθ_ioo.2]
  have hR_eq : 2 * R = f'' θ := by
    rcases mul_eq_zero.mp hθ_zero with h0 | h0
    · linarith
    · linarith
  dsimp only [R] at hR_eq
  have hba_ne : (b - a) ^ 2 ≠ 0 := by positivity
  field_simp at hR_eq
  linarith

/-- Symmetric 4th-order Lagrange remainder for any real polynomial `p`:
`(p(z₁ + h) + p(z₁ - h)) / 2 - p(z₁) - (h^2 / 2) p''(z₁) = (h^4 / 24) (p⁽⁴⁾(z₁ + s) + p⁽⁴⁾(z₁ - s)) / 2`
for some `s ∈ (0, h)`. -/
lemma symmetric_fourth_order_poly_remainder (p : Polynomial ℝ) (z₁ : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ s ∈ Set.Ioo (0 : ℝ) h,
      (p.eval (z₁ + h) + p.eval (z₁ - h)) / 2 - p.eval z₁ -
          (h ^ 2 / 2) * (Polynomial.derivative^[2] p).eval z₁ =
        (h ^ 4 / 24) *
          (((Polynomial.derivative^[4] p).eval (z₁ + s) +
            (Polynomial.derivative^[4] p).eval (z₁ - s)) / 2) := by
  let p1 := Polynomial.derivative p
  let p2 := Polynomial.derivative p1
  let p3 := Polynomial.derivative p2
  let p4 := Polynomial.derivative p3
  have hp2 : p2 = Polynomial.derivative^[2] p := rfl
  have hp4 : p4 = Polynomial.derivative^[4] p := rfl
  let R : ℝ := ((p.eval (z₁ + h) + p.eval (z₁ - h)) / 2 - p.eval z₁ - (h ^ 2 / 2) * p2.eval z₁) / h ^ 4
  let φ0 : ℝ → ℝ := fun s =>
    (p.eval (z₁ + s) + p.eval (z₁ - s)) / 2 - p.eval z₁ - (s ^ 2 / 2) * p2.eval z₁ - R * s ^ 4
  let φ1 : ℝ → ℝ := fun s =>
    (p1.eval (z₁ + s) - p1.eval (z₁ - s)) / 2 - s * p2.eval z₁ - 4 * R * s ^ 3
  let φ2 : ℝ → ℝ := fun s =>
    (p2.eval (z₁ + s) + p2.eval (z₁ - s)) / 2 - p2.eval z₁ - 12 * R * s ^ 2
  let φ3 : ℝ → ℝ := fun s =>
    (p3.eval (z₁ + s) - p3.eval (z₁ - s)) / 2 - 24 * R * s
  let φ4 : ℝ → ℝ := fun s =>
    (p4.eval (z₁ + s) + p4.eval (z₁ - s)) / 2 - 24 * R
  have hd_plus : ∀ (q : Polynomial ℝ) (s : ℝ),
      HasDerivAt (fun x : ℝ => q.eval (z₁ + x)) ((Polynomial.derivative q).eval (z₁ + s)) s := by
    intro q s
    have hlin : HasDerivAt (fun x : ℝ => z₁ + x) 1 s := by
      simpa using (hasDerivAt_const s z₁).fun_add (hasDerivAt_id s)
    simpa [Function.comp_def] using (polynomial_hasDerivAt q (z₁ + s)).comp s hlin
  have hd_minus : ∀ (q : Polynomial ℝ) (s : ℝ),
      HasDerivAt (fun x : ℝ => q.eval (z₁ - x)) (-((Polynomial.derivative q).eval (z₁ - s))) s := by
    intro q s
    have hlin : HasDerivAt (fun x : ℝ => z₁ - x) (-1) s := by
      simpa using (hasDerivAt_const s z₁).fun_sub (hasDerivAt_id s)
    simpa [Function.comp_def] using (polynomial_hasDerivAt q (z₁ - s)).comp s hlin
  have hd0 : ∀ s : ℝ, HasDerivAt φ0 (φ1 s) s := by
    intro s
    have ha := ((hd_plus p s).fun_add (hd_minus p s)).div_const (2 : ℝ)
    have hb := hasDerivAt_const s (p.eval z₁)
    have hc := ((hasDerivAt_pow 2 s).div_const (2 : ℝ)).mul_const (p2.eval z₁)
    have hd := (hasDerivAt_pow 4 s).const_mul R
    convert ((ha.fun_sub hb).fun_sub hc).fun_sub hd using 1
    dsimp only [φ1, p1]
    ring
  have hd1 : ∀ s : ℝ, HasDerivAt φ1 (φ2 s) s := by
    intro s
    have ha := ((hd_plus p1 s).fun_sub (hd_minus p1 s)).div_const (2 : ℝ)
    have hb : HasDerivAt (fun x : ℝ => x * p2.eval z₁) (1 * p2.eval z₁) s :=
      (hasDerivAt_id s).mul_const (p2.eval z₁)
    have hc := (hasDerivAt_pow 3 s).const_mul (4 * R)
    convert (ha.fun_sub hb).fun_sub hc using 1
    dsimp only [φ2, p2]
    ring
  have hd2 : ∀ s : ℝ, HasDerivAt φ2 (φ3 s) s := by
    intro s
    have ha := ((hd_plus p2 s).fun_add (hd_minus p2 s)).div_const (2 : ℝ)
    have hb := hasDerivAt_const s (p2.eval z₁)
    have hc := (hasDerivAt_pow 2 s).const_mul (12 * R)
    convert (ha.fun_sub hb).fun_sub hc using 1
    dsimp only [φ3, p3]
    ring
  have hd3 : ∀ s : ℝ, HasDerivAt φ3 (φ4 s) s := by
    intro s
    have ha := ((hd_plus p3 s).fun_sub (hd_minus p3 s)).div_const (2 : ℝ)
    have hb : HasDerivAt (fun x : ℝ => 24 * R * x) (24 * R * 1) s :=
      (hasDerivAt_id s).const_mul (24 * R)
    convert ha.fun_sub hb using 1
    dsimp only [φ4, p4]
    ring
  have hφ0_0 : φ0 0 = 0 := by dsimp only [φ0]; simp only [add_zero, sub_zero]; ring
  have hφ0_h : φ0 h = 0 := by
    dsimp only [φ0, R]
    have hh4 : h ^ 4 ≠ 0 := by positivity
    field_simp
    ring
  rcases exists_hasDerivAt_eq_zero hh
      (fun s _ => (hd0 s).continuousAt.continuousWithinAt) (by rw [hφ0_0, hφ0_h])
      (fun s _ => hd0 s) with ⟨s1, hs1_ioo, hs1_zero⟩
  have hφ1_0 : φ1 0 = 0 := by dsimp only [φ1]; simp only [add_zero, sub_zero]; ring
  rcases exists_hasDerivAt_eq_zero hs1_ioo.1
      (fun s _ => (hd1 s).continuousAt.continuousWithinAt) (by rw [hφ1_0, hs1_zero])
      (fun s _ => hd1 s) with ⟨s2, hs2_ioo, hs2_zero⟩
  have hφ2_0 : φ2 0 = 0 := by dsimp only [φ2]; simp only [add_zero, sub_zero]; ring
  rcases exists_hasDerivAt_eq_zero hs2_ioo.1
      (fun s _ => (hd2 s).continuousAt.continuousWithinAt) (by rw [hφ2_0, hs2_zero])
      (fun s _ => hd2 s) with ⟨s3, hs3_ioo, hs3_zero⟩
  have hφ3_0 : φ3 0 = 0 := by dsimp only [φ3]; simp only [add_zero, sub_zero]; ring
  rcases exists_hasDerivAt_eq_zero hs3_ioo.1
      (fun s _ => (hd3 s).continuousAt.continuousWithinAt) (by rw [hφ3_0, hs3_zero])
      (fun s _ => hd3 s) with ⟨s4, hs4_ioo, hs4_zero⟩
  refine ⟨s4, ⟨hs4_ioo.1, lt_trans hs4_ioo.2 (lt_trans hs3_ioo.2 (lt_trans hs2_ioo.2 hs1_ioo.2))⟩, ?_⟩
  rw [← hp2, ← hp4]
  dsimp only [φ4] at hs4_zero
  have h24R : 24 * R = (p4.eval (z₁ + s4) + p4.eval (z₁ - s4)) / 2 := by linarith
  dsimp only [R] at h24R
  have hh4 : h ^ 4 ≠ 0 := by positivity
  field_simp at h24R ⊢
  linarith

lemma hasDerivAt_inv_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => (Real.sqrt x)⁻¹) (-(1 / (2 * t * Real.sqrt t))) t := by
  have hst_ne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  have h1 := (hasDerivAt_real_sqrt ht).inv hst_ne
  convert h1 using 1
  rw [Real.sq_sqrt (le_of_lt ht)]
  field_simp

lemma hasDerivAt_div_sqrt (S : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => S / Real.sqrt x) (-(S / (2 * t * Real.sqrt t))) t := by
  have h1 := (hasDerivAt_inv_sqrt ht).const_mul S
  convert h1 using 1
  · ext x; rw [div_eq_mul_inv]
  · ring

lemma hasDerivAt_poly_div_sqrt (q : Polynomial ℝ) (S : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => q.eval (S / Real.sqrt x))
      (-(S / (2 * t * Real.sqrt t)) * (Polynomial.derivative q).eval (S / Real.sqrt t)) t := by
  have h1 := (polynomial_hasDerivAt q (S / Real.sqrt t)).comp t (hasDerivAt_div_sqrt S ht)
  rw [mul_comm]
  exact h1

lemma hasDerivAt_inv_two_mul_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => 1 / (2 * x * Real.sqrt x))
      (-(3 / (4 * t ^ 2 * Real.sqrt t))) t := by
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hmul : HasDerivAt (fun x : ℝ => x * Real.sqrt x) ((3 / 2 : ℝ) * Real.sqrt t) t := by
    have h1 := (hasDerivAt_id t).fun_mul (hasDerivAt_real_sqrt ht)
    have hderiv : (3 / 2 : ℝ) * Real.sqrt t = 1 * Real.sqrt t + id t * (1 / (2 * Real.sqrt t)) := by
      rw [id_eq]
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
      field_simp
      nlinarith [hsq]
    rw [hderiv]
    exact h1
  have h2 := (hmul.const_mul (2 : ℝ)).inv (by positivity : 2 * (t * Real.sqrt t) ≠ 0)
  convert h2 using 1
  · ext x; simp only [one_div, mul_assoc, Pi.inv_apply]
  · field_simp
    ring

lemma hasDerivAt_polyAnsatz_time (p : Polynomial ℝ) (S : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => p.eval (S / Real.sqrt x) / Real.sqrt x)
      (-(1 / (2 * t * Real.sqrt t)) *
        (p.eval (S / Real.sqrt t) + (S / Real.sqrt t) * (Polynomial.derivative p).eval (S / Real.sqrt t))) t := by
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 := (hasDerivAt_poly_div_sqrt p S ht).fun_mul (hasDerivAt_inv_sqrt ht)
  convert h1 using 1
  · ext x; rw [div_eq_mul_inv]
  · have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
    field_simp
    ring

lemma hasDerivAt_polyAnsatz_time_deriv (p : Polynomial ℝ) (S : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun x : ℝ =>
        -(1 / (2 * x * Real.sqrt x)) *
          (p.eval (S / Real.sqrt x) + (S / Real.sqrt x) * (Polynomial.derivative p).eval (S / Real.sqrt x)))
      ((1 / (4 * t ^ 2 * Real.sqrt t)) *
        (3 * p.eval (S / Real.sqrt t) + 5 * (S / Real.sqrt t) * (Polynomial.derivative p).eval (S / Real.sqrt t) +
          (S / Real.sqrt t) ^ 2 * (Polynomial.derivative (Polynomial.derivative p)).eval (S / Real.sqrt t))) t := by
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hfac : HasDerivAt (fun x : ℝ => -(1 / (2 * x * Real.sqrt x)))
      (3 / (4 * t ^ 2 * Real.sqrt t)) t := by
    simpa using (hasDerivAt_inv_two_mul_sqrt ht).fun_neg
  have hbr : HasDerivAt
      (fun x : ℝ => p.eval (S / Real.sqrt x) + (S / Real.sqrt x) * (Polynomial.derivative p).eval (S / Real.sqrt x))
      (-(1 / (2 * t)) *
        (2 * (S / Real.sqrt t) * (Polynomial.derivative p).eval (S / Real.sqrt t) +
          (S / Real.sqrt t) ^ 2 * (Polynomial.derivative (Polynomial.derivative p)).eval (S / Real.sqrt t))) t := by
    have h1 := hasDerivAt_poly_div_sqrt p S ht
    have h2 := (hasDerivAt_div_sqrt S ht).fun_mul (hasDerivAt_poly_div_sqrt (Polynomial.derivative p) S ht)
    convert h1.fun_add h2 using 1
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
    field_simp
    nlinarith [hsq]
  convert hfac.fun_mul hbr using 1
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
  field_simp
  ring

lemma hasDerivAt_polyShift_time (p : Polynomial ℝ) (S : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun x : ℝ => (1 / (2 * x * Real.sqrt x)) * (Polynomial.derivative (Polynomial.derivative p)).eval (S / Real.sqrt x))
      (-(1 / (4 * t ^ 2 * Real.sqrt t)) *
        (3 * (Polynomial.derivative (Polynomial.derivative p)).eval (S / Real.sqrt t) +
          (S / Real.sqrt t) * (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative p))).eval (S / Real.sqrt t))) t := by
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  convert (hasDerivAt_inv_two_mul_sqrt ht).fun_mul
      (hasDerivAt_poly_div_sqrt (Polynomial.derivative (Polynomial.derivative p)) S ht) using 1
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
  field_simp
  ring

/-- Exact discrete-to-continuous Taylor–Lagrange drift bound:
for any polynomial `p`, horizon `N ≥ 1`, `m ≥ N`, and `z := S / √m ∈ [zMin, zMax]`
(`zMin < 0 < zMax`), if `M_4` bounds `|p⁗(ξ)|` on
`[zMin - 1/√(N + 1), zMax + 1/√(N + 1)]`, `M_time` bounds
`|3 p(ζ) + 5 ζ p'(ζ) + ζ² p''(ζ)|` on `[zMin, zMax]`, and `M_shift` bounds
`|3 p''(ζ) + ζ p'''(ζ)|` on `[zMin, zMax]`, then
`|2 m^{3/2} Δ u_p(m, S) - L(p)(z)| ≤ (M_4 + 3 M_time + 6 M_shift) / (12 N)`. -/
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
      (M4 + 3 * Mtime + 6 * Mshift) / (12 * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hNm_r : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hNm
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hsm1_pos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr hm1_pos
  have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
  -- Helper: for any `t ≥ m`, `S / √t ∈ [zMin, zMax]` because `zMin < 0 < zMax` and `0 < √m / √t ≤ 1`.
  have hz_scale : ∀ t : ℝ, (m : ℝ) ≤ t → S / Real.sqrt t ∈ Set.Icc zMin zMax := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hm_pos ht
    have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hratio_le : Real.sqrt (m : ℝ) / Real.sqrt t ≤ 1 :=
      (div_le_one hst_pos).mpr (Real.sqrt_le_sqrt ht)
    have hratio_nn : 0 ≤ Real.sqrt (m : ℝ) / Real.sqrt t := by positivity
    have hrew : S / Real.sqrt t = (Real.sqrt (m : ℝ) / Real.sqrt t) * (S / Real.sqrt (m : ℝ)) := by
      field_simp
    rw [hrew]
    constructor
    · nlinarith [hz.1, hzMin]
    · nlinarith [hz.2, hzMax]
  let p1 := Polynomial.derivative p
  let p2 := Polynomial.derivative p1
  let p3 := Polynomial.derivative p2
  let p4 := Polynomial.derivative p3
  -- Part A: Symmetric spatial 4th-order remainder at `m + 1`.
  let z1 : ℝ := S / Real.sqrt ((m : ℝ) + 1)
  let h1 : ℝ := 1 / Real.sqrt ((m : ℝ) + 1)
  have hh1_pos : 0 < h1 := by dsimp only [h1]; positivity
  rcases symmetric_fourth_order_poly_remainder p z1 hh1_pos with ⟨s4, hs4_ioo, hs4_eq⟩
  let Rspace : ℝ :=
    ((p.eval (z1 + h1) + p.eval (z1 - h1)) / 2 - p.eval z1 -
        (h1 ^ 2 / 2) * p2.eval z1) / Real.sqrt ((m : ℝ) + 1)
  have hRspace_bound : |Rspace| ≤ M4 / (24 * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) := by
    dsimp only [Rspace]
    change |((p.eval (z1 + h1) + p.eval (z1 - h1)) / 2 - p.eval z1 -
        (h1 ^ 2 / 2) * (Polynomial.derivative^[2] p).eval z1) / Real.sqrt ((m : ℝ) + 1)| ≤ _
    rw [hs4_eq, abs_div, abs_of_pos hsm1_pos, abs_mul, abs_of_pos (by positivity : 0 < h1 ^ 4 / 24)]
    have hz1_icc : z1 ∈ Set.Icc zMin zMax := hz_scale ((m : ℝ) + 1) (by linarith)
    have hh1_le : h1 ≤ 1 / Real.sqrt ((N : ℝ) + 1) := by
      dsimp only [h1]
      exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith))
        (Real.sqrt_le_sqrt (by linarith))
    have hz_plus : z1 + s4 ∈ Set.Icc (zMin - 1 / Real.sqrt ((N : ℝ) + 1))
        (zMax + 1 / Real.sqrt ((N : ℝ) + 1)) :=
      ⟨by linarith [hz1_icc.1, hs4_ioo.1], by linarith [hz1_icc.2, hs4_ioo.2, hh1_le]⟩
    have hz_minus : z1 - s4 ∈ Set.Icc (zMin - 1 / Real.sqrt ((N : ℝ) + 1))
        (zMax + 1 / Real.sqrt ((N : ℝ) + 1)) :=
      ⟨by linarith [hz1_icc.1, hs4_ioo.2, hh1_le], by linarith [hz1_icc.2, hs4_ioo.1]⟩
    have havg_le :
        |((Polynomial.derivative^[4] p).eval (z1 + s4) +
            (Polynomial.derivative^[4] p).eval (z1 - s4)) / 2| ≤ M4 := by
      have h1 := hM4 (z1 + s4) hz_plus
      have h2 := hM4 (z1 - s4) hz_minus
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri := abs_add_le ((Polynomial.derivative^[4] p).eval (z1 + s4))
        ((Polynomial.derivative^[4] p).eval (z1 - s4))
      linarith
    have hM4_nn : 0 ≤ M4 := le_trans (abs_nonneg _) (hM4 (z1 + s4) hz_plus)
    have hh1_pow : h1 ^ 4 / 24 / Real.sqrt ((m : ℝ) + 1) =
        1 / (24 * ((m : ℝ) + 1) ^ 2 * Real.sqrt ((m : ℝ) + 1)) := by
      dsimp only [h1]
      have hsq : Real.sqrt ((m : ℝ) + 1) ^ 4 = ((m : ℝ) + 1) ^ 2 := by
        calc Real.sqrt ((m : ℝ) + 1) ^ 4
            = (Real.sqrt ((m : ℝ) + 1) ^ 2) ^ 2 := by ring
          _ = ((m : ℝ) + 1) ^ 2 := by rw [Real.sq_sqrt (le_of_lt hm1_pos)]
      rw [div_pow, one_pow, hsq]
      field_simp
    have hstep1 :
        h1 ^ 4 / 24 *
            |((Polynomial.derivative^[4] p).eval (z1 + s4) +
                (Polynomial.derivative^[4] p).eval (z1 - s4)) / 2| /
            Real.sqrt ((m : ℝ) + 1) ≤
          M4 / (24 * ((m : ℝ) + 1) ^ 2 * Real.sqrt ((m : ℝ) + 1)) := by
      have hrew :
          h1 ^ 4 / 24 *
              |((Polynomial.derivative^[4] p).eval (z1 + s4) +
                  (Polynomial.derivative^[4] p).eval (z1 - s4)) / 2| /
              Real.sqrt ((m : ℝ) + 1) =
            (h1 ^ 4 / 24 / Real.sqrt ((m : ℝ) + 1)) *
              |((Polynomial.derivative^[4] p).eval (z1 + s4) +
                  (Polynomial.derivative^[4] p).eval (z1 - s4)) / 2| := by ring
      rw [hrew, hh1_pow]
      have hmul := mul_le_mul_of_nonneg_left havg_le
        (by positivity : 0 ≤ 1 / (24 * ((m : ℝ) + 1) ^ 2 * Real.sqrt ((m : ℝ) + 1)))
      exact hmul.trans_eq (one_div_mul_eq_div _ _)
    have hden_le : 24 * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ) ≤
        24 * ((m : ℝ) + 1) ^ 2 * Real.sqrt ((m : ℝ) + 1) := by
      have hsq_le : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
      have hrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
      have hprod := mul_le_mul hsq_le hrt_le (le_of_lt hsm_pos) (by positivity)
      linarith
    exact le_trans hstep1 (div_le_div_of_nonneg_left hM4_nn (by positivity) hden_le)
  -- Part B: Time derivative remainder `F(m + 1) - F(m) - F'(m)` on `[m, m + 1]`.
  let F : ℝ → ℝ := fun t => p.eval (S / Real.sqrt t) / Real.sqrt t
  let F1 : ℝ → ℝ := fun t =>
    -(1 / (2 * t * Real.sqrt t)) *
      (p.eval (S / Real.sqrt t) + (S / Real.sqrt t) * p1.eval (S / Real.sqrt t))
  let F2 : ℝ → ℝ := fun t =>
    (1 / (4 * t ^ 2 * Real.sqrt t)) *
      (3 * p.eval (S / Real.sqrt t) + 5 * (S / Real.sqrt t) * p1.eval (S / Real.sqrt t) +
        (S / Real.sqrt t) ^ 2 * p2.eval (S / Real.sqrt t))
  have hdF : ∀ t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), HasDerivAt F (F1 t) t := fun t ht =>
    hasDerivAt_polyAnsatz_time p S (lt_of_lt_of_le hm_pos ht.1)
  have hdF1 : ∀ t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), HasDerivAt F1 (F2 t) t := fun t ht =>
    hasDerivAt_polyAnsatz_time_deriv p S (lt_of_lt_of_le hm_pos ht.1)
  rcases second_order_lagrange_remainder (by linarith : (m : ℝ) < (m : ℝ) + 1) hdF hdF1 with
    ⟨θ1, hθ1_ioo, hθ1_eq⟩
  simp only [add_sub_cancel_left, one_mul, one_pow] at hθ1_eq
  let Rtime : ℝ := F ((m : ℝ) + 1) - F (m : ℝ) - F1 (m : ℝ)
  have hRtime_bound : |Rtime| ≤ Mtime / (8 * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) := by
    change |F ((m : ℝ) + 1) - F (m : ℝ) - F1 (m : ℝ)| ≤ _
    rw [hθ1_eq]
    dsimp only [F2]
    have hθ1_pos : 0 < θ1 := lt_trans hm_pos hθ1_ioo.1
    have hsθ1_pos : 0 < Real.sqrt θ1 := Real.sqrt_pos.mpr hθ1_pos
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * θ1 ^ 2 * Real.sqrt θ1))]
    have hζ1 : S / Real.sqrt θ1 ∈ Set.Icc zMin zMax := hz_scale θ1 (le_of_lt hθ1_ioo.1)
    have hmt := hMtime (S / Real.sqrt θ1) hζ1
    have hMtime_nn : 0 ≤ Mtime := le_trans (abs_nonneg _) hmt
    have hden_le : 8 * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ) ≤ 8 * θ1 ^ 2 * Real.sqrt θ1 := by
      have hsq_le : (m : ℝ) ^ 2 ≤ θ1 ^ 2 := by nlinarith [hθ1_ioo.1]
      have hrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt θ1 := Real.sqrt_le_sqrt (le_of_lt hθ1_ioo.1)
      have hprod := mul_le_mul hsq_le hrt_le (le_of_lt hsm_pos) (by positivity)
      linarith
    have h1 :
        1 / 2 * (1 / (4 * θ1 ^ 2 * Real.sqrt θ1) *
            |3 * p.eval (S / Real.sqrt θ1) + 5 * (S / Real.sqrt θ1) * p1.eval (S / Real.sqrt θ1) +
              (S / Real.sqrt θ1) ^ 2 * p2.eval (S / Real.sqrt θ1)|) ≤
          Mtime / (8 * θ1 ^ 2 * Real.sqrt θ1) := by
      have hrew :
          1 / 2 * (1 / (4 * θ1 ^ 2 * Real.sqrt θ1) *
              |3 * p.eval (S / Real.sqrt θ1) + 5 * (S / Real.sqrt θ1) * p1.eval (S / Real.sqrt θ1) +
                (S / Real.sqrt θ1) ^ 2 * p2.eval (S / Real.sqrt θ1)|) =
            (1 / (8 * θ1 ^ 2 * Real.sqrt θ1)) *
              |3 * p.eval (S / Real.sqrt θ1) + 5 * (S / Real.sqrt θ1) * p1.eval (S / Real.sqrt θ1) +
                (S / Real.sqrt θ1) ^ 2 * p2.eval (S / Real.sqrt θ1)| := by ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left hmt
        (by positivity : 0 ≤ 1 / (8 * θ1 ^ 2 * Real.sqrt θ1))
      exact hmul.trans_eq (one_div_mul_eq_div _ _)
    exact le_trans h1 (div_le_div_of_nonneg_left hMtime_nn (by positivity) hden_le)
  -- Part C: Second-derivative shift `G(m + 1) - G(m)` via MVT on `[m, m + 1]`.
  let G : ℝ → ℝ := fun t => (1 / (2 * t * Real.sqrt t)) * p2.eval (S / Real.sqrt t)
  let G1 : ℝ → ℝ := fun t =>
    -(1 / (4 * t ^ 2 * Real.sqrt t)) *
      (3 * p2.eval (S / Real.sqrt t) + (S / Real.sqrt t) * p3.eval (S / Real.sqrt t))
  have hdG : ∀ t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), HasDerivAt G (G1 t) t := fun t ht =>
    hasDerivAt_polyShift_time p S (lt_of_lt_of_le hm_pos ht.1)
  rcases exists_hasDerivAt_eq_slope G G1 (by linarith : (m : ℝ) < (m : ℝ) + 1)
      (fun t ht => (hdG t ht).continuousAt.continuousWithinAt)
      (fun t ht => hdG t (Set.Ioo_subset_Icc_self ht)) with ⟨θ2, hθ2_ioo, hθ2_eq⟩
  simp only [add_sub_cancel_left, div_one] at hθ2_eq
  let Rshift : ℝ := G ((m : ℝ) + 1) - G (m : ℝ)
  have hRshift_bound : |Rshift| ≤ Mshift / (4 * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) := by
    change |G ((m : ℝ) + 1) - G (m : ℝ)| ≤ _
    rw [← hθ2_eq]
    dsimp only [G1]
    have hθ2_pos : 0 < θ2 := lt_trans hm_pos hθ2_ioo.1
    have hsθ2_pos : 0 < Real.sqrt θ2 := Real.sqrt_pos.mpr hθ2_pos
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (4 * θ2 ^ 2 * Real.sqrt θ2))]
    have hζ2 : S / Real.sqrt θ2 ∈ Set.Icc zMin zMax := hz_scale θ2 (le_of_lt hθ2_ioo.1)
    have hms := hMshift (S / Real.sqrt θ2) hζ2
    have hMshift_nn : 0 ≤ Mshift := le_trans (abs_nonneg _) hms
    have hden_le : 4 * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ) ≤ 4 * θ2 ^ 2 * Real.sqrt θ2 := by
      have hsq_le : (m : ℝ) ^ 2 ≤ θ2 ^ 2 := by nlinarith [hθ2_ioo.1]
      have hrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt θ2 := Real.sqrt_le_sqrt (le_of_lt hθ2_ioo.1)
      have hprod := mul_le_mul hsq_le hrt_le (le_of_lt hsm_pos) (by positivity)
      linarith
    have h1 :
        1 / (4 * θ2 ^ 2 * Real.sqrt θ2) *
            |3 * p2.eval (S / Real.sqrt θ2) + (S / Real.sqrt θ2) * p3.eval (S / Real.sqrt θ2)| ≤
          Mshift / (4 * θ2 ^ 2 * Real.sqrt θ2) := by
      have hmul := mul_le_mul_of_nonneg_left hms
        (by positivity : 0 ≤ 1 / (4 * θ2 ^ 2 * Real.sqrt θ2))
      exact hmul.trans_eq (one_div_mul_eq_div _ _)
    exact le_trans h1 (div_le_div_of_nonneg_left hMshift_nn (by positivity) hden_le)
  -- Part D: Combine all three remainders and identify the leading Shepp operator term.
  have hdrift_decomp :
      polyDiscreteDrift p m S = F1 (m : ℝ) + G (m : ℝ) + (Rspace + Rtime + Rshift) := by
    unfold polyDiscreteDrift polyAnsatz
    dsimp only [Rspace, Rtime, Rshift, F, G, z1, h1]
    rw [hm1_cast]
    have hplus : (S + 1) / Real.sqrt ((m : ℝ) + 1) = S / Real.sqrt ((m : ℝ) + 1) + 1 / Real.sqrt ((m : ℝ) + 1) := by
      ring
    have hminus : (S - 1) / Real.sqrt ((m : ℝ) + 1) = S / Real.sqrt ((m : ℝ) + 1) - 1 / Real.sqrt ((m : ℝ) + 1) := by
      ring
    have hG1 :
        (1 / Real.sqrt ((m : ℝ) + 1)) ^ 2 / 2 * p2.eval (S / Real.sqrt ((m : ℝ) + 1)) /
            Real.sqrt ((m : ℝ) + 1) =
          1 / (2 * ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)) * p2.eval (S / Real.sqrt ((m : ℝ) + 1)) := by
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hm1_pos)]
      field_simp
    rw [hplus, hminus, ← hG1]
    ring
  have hlead :
      2 * (m : ℝ) * Real.sqrt (m : ℝ) * (F1 (m : ℝ) + G (m : ℝ)) =
        (sheppPolyOp p).eval (S / Real.sqrt (m : ℝ)) := by
    unfold sheppPolyOp
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    dsimp only [F1, G, p1, p2]
    field_simp
    ring
  have herr_eq :
      2 * (m : ℝ) * Real.sqrt (m : ℝ) * polyDiscreteDrift p m S -
          (sheppPolyOp p).eval (S / Real.sqrt (m : ℝ)) =
        2 * (m : ℝ) * Real.sqrt (m : ℝ) * (Rspace + Rtime + Rshift) := by
    rw [hdrift_decomp, mul_add, hlead]
    ring
  rw [herr_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * (m : ℝ) * Real.sqrt (m : ℝ))]
  have hsum_abs : |Rspace + Rtime + Rshift| ≤
      (M4 + 3 * Mtime + 6 * Mshift) / (24 * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) := by
    have h1 := abs_add_le (Rspace + Rtime) Rshift
    have h2 := abs_add_le Rspace Rtime
    have h3 :
        M4 / (24 * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) +
          Mtime / (8 * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) +
          Mshift / (4 * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) =
        (M4 + 3 * Mtime + 6 * Mshift) / (24 * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) := by ring
    linarith
  have hmul_le :
      2 * (m : ℝ) * Real.sqrt (m : ℝ) * |Rspace + Rtime + Rshift| ≤
        (M4 + 3 * Mtime + 6 * Mshift) / (12 * (m : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_abs
      (by positivity : 0 ≤ 2 * (m : ℝ) * Real.sqrt (m : ℝ))
    have hsimp :
        2 * (m : ℝ) * Real.sqrt (m : ℝ) *
            ((M4 + 3 * Mtime + 6 * Mshift) / (24 * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ))) =
          (M4 + 3 * Mtime + 6 * Mshift) / (12 * (m : ℝ)) := by
      field_simp
      ring
    linarith
  have hnum_nn : 0 ≤ M4 + 3 * Mtime + 6 * Mshift := by
    have h1 := le_trans (abs_nonneg _) hRspace_bound
    have h2 := le_trans (abs_nonneg _) hRtime_bound
    have h3 := le_trans (abs_nonneg _) hRshift_bound
    have hden_pos : 0 < (m : ℝ) ^ 2 * Real.sqrt (m : ℝ) := by positivity
    have hM4_nn : 0 ≤ M4 := by
      have : 0 ≤ M4 / (24 * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) := h1
      rw [div_nonneg_iff] at this
      rcases this with ⟨a, _⟩ | ⟨_, b⟩
      · exact a
      · linarith
    have hMt_nn : 0 ≤ Mtime := by
      have : 0 ≤ Mtime / (8 * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) := h2
      rw [div_nonneg_iff] at this
      rcases this with ⟨a, _⟩ | ⟨_, b⟩
      · exact a
      · linarith
    have hMs_nn : 0 ≤ Mshift := by
      have : 0 ≤ Mshift / (4 * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) := h3
      rw [div_nonneg_iff] at this
      rcases this with ⟨a, _⟩ | ⟨_, b⟩
      · exact a
      · linarith
    linarith
  exact le_trans hmul_le (div_le_div_of_nonneg_left hnum_nn (by positivity) (by linarith))

/-! ## 3. Unconditional Crossing-Pigeonhole Tightness `Θ(X^{1 - γ})` on Both Parities -/

section CrossingBarrier

open Classical

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x :=
  abs_nonneg _

lemma distToInt_le_abs_sub (x : ℝ) (k : ℤ) : distToInt x ≤ |x - (k : ℝ)| := by
  unfold distToInt
  by_contra hlt
  push Not at hlt
  have hr : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  have hdiff : |(k : ℝ) - (round x : ℝ)| < 1 := by
    have htri : |(k : ℝ) - (round x : ℝ)| ≤ |(k : ℝ) - x| + |x - (round x : ℝ)| := by
      have h := abs_add_le ((k : ℝ) - x) (x - (round x : ℝ))
      simpa [sub_add_sub_cancel] using h
    rw [abs_sub_comm (k : ℝ) x] at htri
    linarith
  have hcast : ((|k - round x| : ℤ) : ℝ) < 1 := by
    simpa [Int.cast_abs, Int.cast_sub] using hdiff
  have hint : |k - round x| < 1 := by exact_mod_cast hcast
  have habs := abs_lt.mp hint
  have hkeq : k = round x := by omega
  subst hkeq
  linarith

lemma distToInt_add_int (m : ℤ) (x : ℝ) : distToInt ((m : ℝ) + x) = distToInt x := by
  refine le_antisymm ?_ ?_
  · have h := distToInt_le_abs_sub ((m : ℝ) + x) (m + round x)
    push_cast at h
    unfold distToInt at h ⊢
    rwa [add_sub_add_left_eq_sub] at h
  · have h := distToInt_le_abs_sub x (round ((m : ℝ) + x) - m)
    push_cast at h
    have heq : x - ((round ((m : ℝ) + x) : ℝ) - (m : ℝ)) = ((m : ℝ) + x) - (round ((m : ℝ) + x) : ℝ) := by
      ring
    rwa [heq] at h

/-- Parity-reduced phase function `ψ_η(t) = (α/2)√(2t + η) + (2η - 1)/4 + R(2t + η)`. -/
noncomputable def parityPhase (α : ℝ) (R : ℝ → ℝ) (η : Fin 2) (t : ℝ) : ℝ :=
  (α / 2) * Real.sqrt (2 * t + (η.val : ℝ)) + (2 * (η.val : ℝ) - 1) / 4 + R (2 * t + (η.val : ℝ))

lemma distToInt_approxThreshold_parity (α : ℝ) (R : ℝ → ℝ) (η : Fin 2) (m : ℕ) :
    distToInt (approxThreshold α R (2 * m + η.val)) = distToInt (parityPhase α R η (m : ℝ)) := by
  have heq : approxThreshold α R (2 * m + η.val) = (m : ℤ) + parityPhase α R η (m : ℝ) := by
    unfold approxThreshold parityPhase
    push_cast
    ring
  rw [heq, distToInt_add_int]

/-- Derivative sandwich `α / (4 √t) ≤ ψ'_η(t) ≤ α / √t` for all sufficiently large `t`
whenever `√t R'(t) → 0`. -/
lemma parityPhase_deriv_bounds {α : ℝ} {R R' : ℝ → ℝ} (hα : 0 < α)
    (hR_deriv : ∃ t₀ : ℝ, 0 < t₀ ∧ (∀ t ≥ t₀, HasDerivAt R (R' t) t) ∧
      Filter.Tendsto (fun t : ℝ => Real.sqrt t * R' t) Filter.atTop (nhds 0)) :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ (η : Fin 2) (t : ℝ), (M₀ : ℝ) ≤ t →
      HasDerivAt (parityPhase α R η)
        (α / (2 * Real.sqrt (2 * t + (η.val : ℝ))) + 2 * R' (2 * t + (η.val : ℝ))) t ∧
      α / (4 * Real.sqrt t) ≤
        α / (2 * Real.sqrt (2 * t + (η.val : ℝ))) + 2 * R' (2 * t + (η.val : ℝ)) ∧
      α / (2 * Real.sqrt (2 * t + (η.val : ℝ))) + 2 * R' (2 * t + (η.val : ℝ)) ≤
        α / Real.sqrt t := by
  rcases hR_deriv with ⟨t₀, ht₀_pos, hhas, htend⟩
  have hev : ∀ᶠ u : ℝ in Filter.atTop, |Real.sqrt u * R' u| < α / 64 := by
    have hball := Metric.tendsto_atTop.mp htend (α / 64) (by positivity)
    rcases hball with ⟨U, hU⟩
    exact Filter.eventually_atTop.mpr ⟨U, fun u hu => by simpa [Real.dist_eq] using hU u hu⟩
  rcases Filter.eventually_atTop.mp hev with ⟨U₁, hU₁⟩
  let B : ℝ := max (max t₀ U₁) 4
  let M₀ : ℕ := max 2 (Nat.ceil B)
  refine ⟨M₀, le_max_left _ _, fun η t ht => ?_⟩
  have ht2 : (2 : ℝ) ≤ t := le_trans (by exact_mod_cast le_max_left 2 (Nat.ceil B)) ht
  have htB : B ≤ t := le_trans (Nat.le_ceil B)
    (le_trans (by exact_mod_cast le_max_right 2 (Nat.ceil B)) ht)
  have hη_nn : (0 : ℝ) ≤ (η.val : ℝ) := by positivity
  have hη_le : (η.val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ η.isLt
  have hu_ge_t : t ≤ 2 * t + (η.val : ℝ) := by linarith
  have hu_ge_t₀ : t₀ ≤ 2 * t + (η.val : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans htB hu_ge_t)
  have hu_ge_U₁ : U₁ ≤ 2 * t + (η.val : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans htB hu_ge_t)
  have hu_pos : 0 < 2 * t + (η.val : ℝ) := by linarith
  have hsu_pos : 0 < Real.sqrt (2 * t + (η.val : ℝ)) := Real.sqrt_pos.mpr hu_pos
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
  have hd_lin : HasDerivAt (fun x : ℝ => 2 * x + (η.val : ℝ)) 2 t := by
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    simpa using h1.add_const (η.val : ℝ)
  have hd_sqrt :
      HasDerivAt (fun x : ℝ => (α / 2) * Real.sqrt (2 * x + (η.val : ℝ)))
        (α / (2 * Real.sqrt (2 * t + (η.val : ℝ)))) t := by
    have h1 := ((hasDerivAt_real_sqrt hu_pos).comp t hd_lin).const_mul (α / 2)
    have hderiv : α / (2 * Real.sqrt (2 * t + (η.val : ℝ))) =
        α / 2 * (1 / (2 * Real.sqrt (2 * t + (η.val : ℝ))) * 2) := by
      field_simp
    rw [hderiv]
    exact h1
  have hd_R : HasDerivAt (fun x : ℝ => R (2 * x + (η.val : ℝ))) (2 * R' (2 * t + (η.val : ℝ))) t := by
    have h1 := (hhas (2 * t + (η.val : ℝ)) hu_ge_t₀).comp t hd_lin
    rw [mul_comm]
    exact h1
  have hd_tot : HasDerivAt (parityPhase α R η)
      (α / (2 * Real.sqrt (2 * t + (η.val : ℝ))) + 2 * R' (2 * t + (η.val : ℝ))) t := by
    unfold parityPhase
    exact (hd_sqrt.add_const ((2 * (η.val : ℝ) - 1) / 4)).fun_add hd_R
  have hR_abs : |R' (2 * t + (η.val : ℝ))| < α / (64 * Real.sqrt (2 * t + (η.val : ℝ))) := by
    have hsmall := hU₁ (2 * t + (η.val : ℝ)) hu_ge_U₁
    rw [abs_mul, abs_of_pos hsu_pos] at hsmall
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hR_bound : |2 * R' (2 * t + (η.val : ℝ))| ≤ α / (32 * Real.sqrt t) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsu_ge : Real.sqrt t ≤ Real.sqrt (2 * t + (η.val : ℝ)) := Real.sqrt_le_sqrt hu_ge_t
    have hdiv : α / (32 * Real.sqrt (2 * t + (η.val : ℝ))) ≤ α / (32 * Real.sqrt t) :=
      div_le_div_of_nonneg_left (le_of_lt hα) (by positivity) (by linarith)
    have h264 : 2 * (α / (64 * Real.sqrt (2 * t + (η.val : ℝ)))) =
        α / (32 * Real.sqrt (2 * t + (η.val : ℝ))) := by ring
    linarith
  have h2R_bounds := abs_le.mp hR_bound
  have hsu_le : Real.sqrt (2 * t + (η.val : ℝ)) ≤ (16 / 9 : ℝ) * Real.sqrt t := by
    have hsq : 2 * t + (η.val : ℝ) ≤ ((16 / 9 : ℝ) * Real.sqrt t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at hrt
  have hlead_lo : α / (2 * (16 / 9 : ℝ) * Real.sqrt t) ≤ α / (2 * Real.sqrt (2 * t + (η.val : ℝ))) :=
    div_le_div_of_nonneg_left (le_of_lt hα) (by positivity) (by linarith)
  have hlead_hi : α / (2 * Real.sqrt (2 * t + (η.val : ℝ))) ≤ α / (2 * Real.sqrt t) :=
    div_le_div_of_nonneg_left (le_of_lt hα) (by positivity)
      (by linarith [Real.sqrt_le_sqrt hu_ge_t])
  have hlo : α / (4 * Real.sqrt t) ≤
      α / (2 * Real.sqrt (2 * t + (η.val : ℝ))) + 2 * R' (2 * t + (η.val : ℝ)) := by
    have h1 : α / (4 * Real.sqrt t) + α / (32 * Real.sqrt t) = (9 / 32 : ℝ) * (α / Real.sqrt t) := by
      field_simp; ring
    have h2 : α / (2 * (16 / 9 : ℝ) * Real.sqrt t) = (9 / 32 : ℝ) * (α / Real.sqrt t) := by
      field_simp; ring
    linarith
  have hhi : α / (2 * Real.sqrt (2 * t + (η.val : ℝ))) + 2 * R' (2 * t + (η.val : ℝ)) ≤
      α / Real.sqrt t := by
    have h1 : α / (2 * Real.sqrt t) + α / (32 * Real.sqrt t) ≤ α / Real.sqrt t := by
      have : 0 < α / Real.sqrt t := div_pos hα hst_pos
      have hr1 : α / (2 * Real.sqrt t) = (1 / 2 : ℝ) * (α / Real.sqrt t) := by ring
      have hr2 : α / (32 * Real.sqrt t) = (1 / 32 : ℝ) * (α / Real.sqrt t) := by ring
      linarith
    linarith
  exact ⟨hd_tot, hlo, hhi⟩

/-- Mean Value Theorem slope bounds for `parityPhase` on `[a, b]` (`M₀ ≤ a ≤ b`). -/
lemma parityPhase_mvt_bounds {α : ℝ} {R R' : ℝ → ℝ} {M₀ : ℕ}
    (hα : 0 < α) (hM₀ : 1 ≤ M₀)
    (hderiv : ∀ (η : Fin 2) (t : ℝ), (M₀ : ℝ) ≤ t →
      HasDerivAt (parityPhase α R η)
        (α / (2 * Real.sqrt (2 * t + (η.val : ℝ))) + 2 * R' (2 * t + (η.val : ℝ))) t ∧
      α / (4 * Real.sqrt t) ≤
        α / (2 * Real.sqrt (2 * t + (η.val : ℝ))) + 2 * R' (2 * t + (η.val : ℝ)) ∧
      α / (2 * Real.sqrt (2 * t + (η.val : ℝ))) + 2 * R' (2 * t + (η.val : ℝ)) ≤
        α / Real.sqrt t)
    (η : Fin 2) {a b : ℝ} (ha : (M₀ : ℝ) ≤ a) (hab : a ≤ b) :
    (α / (4 * Real.sqrt b)) * (b - a) ≤ parityPhase α R η b - parityPhase α R η a ∧
      parityPhase α R η b - parityPhase α R η a ≤ (α / Real.sqrt a) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have ha_pos : 0 < a := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < M₀)) ha
    have hb_pos : 0 < b := lt_trans ha_pos hlt
    let ψ' : ℝ → ℝ := fun t => α / (2 * Real.sqrt (2 * t + (η.val : ℝ))) + 2 * R' (2 * t + (η.val : ℝ))
    rcases exists_hasDerivAt_eq_slope (parityPhase α R η) ψ' hlt
        (fun t ht => (hderiv η t (le_trans ha ht.1)).1.continuousAt.continuousWithinAt)
        (fun t ht => (hderiv η t (le_trans ha (le_of_lt ht.1))).1) with ⟨c, hc_ioo, hc_eq⟩
    have hbounds := hderiv η c (le_trans ha (le_of_lt hc_ioo.1))
    have hc_pos : 0 < c := lt_trans ha_pos hc_ioo.1
    have hlo_c : α / (4 * Real.sqrt b) ≤ α / (4 * Real.sqrt c) :=
      div_le_div_of_nonneg_left (le_of_lt hα) (by positivity)
        (by linarith [Real.sqrt_le_sqrt (le_of_lt hc_ioo.2)])
    have hhi_c : α / Real.sqrt c ≤ α / Real.sqrt a :=
      div_le_div_of_nonneg_left (le_of_lt hα) (Real.sqrt_pos.mpr ha_pos)
        (Real.sqrt_le_sqrt (le_of_lt hc_ioo.1))
    have hslope_lo : α / (4 * Real.sqrt b) ≤ ψ' c := le_trans hlo_c hbounds.2.1
    have hslope_hi : ψ' c ≤ α / Real.sqrt a := le_trans hbounds.2.2 hhi_c
    have hba_pos : 0 < b - a := by linarith
    rw [eq_div_iff (ne_of_gt hba_pos)] at hc_eq
    constructor
    · nlinarith
    · nlinarith

/-- Crossing-pigeonhole lower-bound helper: each interior integer crossing `k` of `parityPhase α R η`
on `[M, 2M]` yields at least `r = δ / U` integer points `m ∈ [M, 2M]` with `|ψ(m) - k| ≤ δ`. -/
lemma parityPhase_crossing_block_card_ge
    {α δ : ℝ} {R R' : ℝ → ℝ} {M₀ M : ℕ}
    (hα : 0 < α) (hM₀ : 1 ≤ M₀) (hM_ge_M0 : M₀ ≤ M)
    (hderiv : ∀ (η : Fin 2) (t : ℝ), (M₀ : ℝ) ≤ t →
      HasDerivAt (parityPhase α R η)
        (α / (2 * Real.sqrt (2 * t + (η.val : ℝ))) + 2 * R' (2 * t + (η.val : ℝ))) t ∧
      α / (4 * Real.sqrt t) ≤
        α / (2 * Real.sqrt (2 * t + (η.val : ℝ))) + 2 * R' (2 * t + (η.val : ℝ)) ∧
      α / (2 * Real.sqrt (2 * t + (η.val : ℝ))) + 2 * R' (2 * t + (η.val : ℝ)) ≤
        α / Real.sqrt t)
    (η : Fin 2) (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 4)
    (hr_ge_one : 1 ≤ δ / (α / Real.sqrt (M : ℝ)))
    {k : ℤ}
    (hkLo : ⌈parityPhase α R η (M : ℝ)⌉ + 1 ≤ k)
    (hkHi : k ≤ ⌊parityPhase α R η (2 * (M : ℝ))⌋ - 1) :
    δ / (α / Real.sqrt (M : ℝ)) ≤
      (((Finset.Icc M (2 * M)).filter
        (fun m : ℕ => |parityPhase α R η (m : ℝ) - (k : ℝ)| ≤ δ)).card : ℝ) := by
  let ψ : ℝ → ℝ := parityPhase α R η
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  let U : ℝ := α / Real.sqrt (M : ℝ)
  have hU_pos : 0 < U := div_pos hα hsM_pos
  let r : ℝ := δ / U
  have hcont_ψ : ContinuousOn ψ (Set.Icc (M : ℝ) (2 * (M : ℝ))) := fun t ht =>
    (hderiv η t (le_trans (by exact_mod_cast hM_ge_M0) ht.1)).1.continuousAt.continuousWithinAt
  have hgap_lo_k : 1 ≤ (k : ℝ) - ψ (M : ℝ) := by
    have h1 : (⌈ψ (M : ℝ)⌉ + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkLo
    linarith [Int.le_ceil (ψ (M : ℝ))]
  have hgap_hi_k : 1 ≤ ψ (2 * (M : ℝ)) - (k : ℝ) := by
    have h2 : (k : ℝ) ≤ (⌊ψ (2 * (M : ℝ))⌋ - 1 : ℝ) := by exact_mod_cast hkHi
    linarith [Int.floor_le (ψ (2 * (M : ℝ)))]
  rcases intermediate_value_Icc (by linarith) hcont_ψ
      (⟨by linarith, by linarith⟩ : (k : ℝ) ∈ Set.Icc (ψ (M : ℝ)) (ψ (2 * (M : ℝ)))) with
    ⟨tk, htk_icc, htk_eq⟩
  have hmvt_L := (parityPhase_mvt_bounds hα hM₀ hderiv η
    (a := (M : ℝ)) (b := tk) (by exact_mod_cast hM_ge_M0) htk_icc.1).2
  have hmvt_R := (parityPhase_mvt_bounds hα hM₀ hderiv η
    (a := tk) (b := 2 * (M : ℝ)) (le_trans (by exact_mod_cast hM_ge_M0) htk_icc.1) htk_icc.2).2
  have hU_tk : α / Real.sqrt tk ≤ U :=
    div_le_div_of_nonneg_left (le_of_lt hα) hsM_pos (Real.sqrt_le_sqrt htk_icc.1)
  have hru_eq : r * U = δ := div_mul_cancel₀ δ (ne_of_gt hU_pos)
  have hr_pos : 0 < r := div_pos hδ_pos hU_pos
  have htk_L : (M : ℝ) ≤ tk - r := by
    have h1 : 1 ≤ U * (tk - (M : ℝ)) := by
      change ψ tk - ψ (M : ℝ) ≤ U * (tk - (M : ℝ)) at hmvt_L
      linarith
    nlinarith
  have htk_R : tk + r ≤ 2 * (M : ℝ) := by
    have hpos_diff : 0 ≤ 2 * (M : ℝ) - tk := by linarith [htk_icc.2]
    have h1 : 1 ≤ U * (2 * (M : ℝ) - tk) := by
      change ψ (2 * (M : ℝ)) - ψ tk ≤ α / Real.sqrt tk * (2 * (M : ℝ) - tk) at hmvt_R
      have := mul_le_mul_of_nonneg_right hU_tk hpos_diff
      linarith
    nlinarith
  let mLo : ℕ := Nat.ceil (tk - r)
  let mHi : ℕ := Nat.floor (tk + r)
  have hsub : Finset.Icc mLo mHi ⊆
      (Finset.Icc M (2 * M)).filter (fun m : ℕ => |ψ (m : ℝ) - (k : ℝ)| ≤ δ) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_lo : tk - r ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hm.1)
    have hm_hi : (m : ℝ) ≤ tk + r := le_trans (by exact_mod_cast hm.2)
      (Nat.floor_le (by linarith [htk_L, hM_pos, hr_pos]))
    have hm_M : M ≤ m := by
      have : (M : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast this
    have hm_2M : m ≤ 2 * M := by
      have : (m : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_Icc.mpr ⟨hm_M, hm_2M⟩, ?_⟩
    rw [← htk_eq]
    rcases le_or_gt tk (m : ℝ) with htm | hmt
    · have hmvt := parityPhase_mvt_bounds hα hM₀ hderiv η
        (a := tk) (b := (m : ℝ)) (le_trans (by exact_mod_cast hM_ge_M0) htk_icc.1) htm
      have hpos_diff : 0 ≤ ψ (m : ℝ) - ψ tk := by
        have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hM_pos (by exact_mod_cast hm_M)
        have hnn : 0 ≤ α / (4 * Real.sqrt (m : ℝ)) * ((m : ℝ) - tk) :=
          mul_nonneg (by positivity) (by linarith)
        linarith [hmvt.1]
      rw [abs_of_nonneg hpos_diff]
      have h1 : ψ (m : ℝ) - ψ tk ≤ U * ((m : ℝ) - tk) :=
        le_trans hmvt.2 (mul_le_mul_of_nonneg_right hU_tk (by linarith))
      have h2 : U * ((m : ℝ) - tk) ≤ U * r := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hU_pos)
      linarith [hru_eq]
    · have hmvt := parityPhase_mvt_bounds hα hM₀ hderiv η
        (a := (m : ℝ)) (b := tk) (by exact_mod_cast le_trans hM_ge_M0 hm_M) (le_of_lt hmt)
      have hU_m : α / Real.sqrt (m : ℝ) ≤ U :=
        div_le_div_of_nonneg_left (le_of_lt hα) hsM_pos (Real.sqrt_le_sqrt (by exact_mod_cast hm_M))
      have hpos_diff : 0 ≤ ψ tk - ψ (m : ℝ) := by
        have : 0 < tk := lt_of_lt_of_le hM_pos htk_icc.1
        have hnn : 0 ≤ α / (4 * Real.sqrt tk) * (tk - (m : ℝ)) :=
          mul_nonneg (by positivity) (by linarith)
        linarith [hmvt.1]
      rw [abs_sub_comm, abs_of_nonneg hpos_diff]
      have h1 : ψ tk - ψ (m : ℝ) ≤ U * (tk - (m : ℝ)) :=
        le_trans hmvt.2 (mul_le_mul_of_nonneg_right hU_m (by linarith))
      have h2 : U * (tk - (m : ℝ)) ≤ U * r := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hU_pos)
      linarith [hru_eq]
  have hcard_sub : ((Finset.Icc mLo mHi).card : ℝ) ≤
      (((Finset.Icc M (2 * M)).filter (fun m : ℕ => |ψ (m : ℝ) - (k : ℝ)| ≤ δ)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hmLo_le : (mLo : ℝ) < tk - r + 1 := Nat.ceil_lt_add_one (by linarith [htk_L, hM_pos])
  have hmHi_gt : tk + r - 1 < (mHi : ℝ) := Nat.sub_one_lt_floor (tk + r)
  have hr1 : 1 ≤ r := hr_ge_one
  have hle_m : mLo ≤ mHi := by
    have hr : (mLo : ℝ) ≤ (mHi : ℝ) := by linarith only [hmLo_le, hmHi_gt, hr1]
    exact_mod_cast hr
  have hcard_icc : ((Finset.Icc mLo mHi).card : ℝ) = (mHi : ℝ) + 1 - (mLo : ℝ) := by
    rw [Nat.card_Icc]
    have : mHi + 1 - mLo + mLo = mHi + 1 := Nat.sub_add_cancel (by omega)
    have hr : ((mHi + 1 - mLo : ℕ) : ℝ) + (mLo : ℝ) = (mHi : ℝ) + 1 := by exact_mod_cast this
    linarith only [hr]
  have hres : r ≤ (((Finset.Icc M (2 * M)).filter (fun m : ℕ => |ψ (m : ℝ) - (k : ℝ)| ≤ δ)).card : ℝ) := by
    linarith only [hcard_sub, hcard_icc, hmLo_le, hmHi_gt, hr1]
  exact hres

/-- Unconditional crossing-pigeonhole lower bound `Ω(X^{1 - γ})`
on BOTH parity classes `η ∈ {0, 1}` with NO Diophantine assumption on `α`. -/
theorem uncertainSetParity_card_lower
    {α γ C : ℝ} {R R' : ℝ → ℝ}
    (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hC : 0 < C)
    (hR_deriv : ∃ t₀ : ℝ, 0 < t₀ ∧ (∀ t ≥ t₀, HasDerivAt R (R' t) t) ∧
      Filter.Tendsto (fun t : ℝ => Real.sqrt t * R' t) Filter.atTop (nhds 0)) :
    ∃ (cLo : ℝ) (X₀ : ℕ), 0 < cLo ∧ ∀ (η : Fin 2) (X : ℕ), X₀ ≤ X →
      cLo * (X : ℝ) ^ (1 - γ) ≤ ((uncertainSetParity (approxThreshold α R) C γ η X).card : ℝ) := by
  rcases parityPhase_deriv_bounds hα hR_deriv with ⟨M₀, hM₀, hderiv⟩
  -- Choose `X₀` large enough so all asymptotic crossing thresholds hold simultaneously.
  have htend_neg : Filter.Tendsto (fun t : ℝ => (t : ℝ) ^ (-γ)) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hγ0
  have htend_pos : Filter.Tendsto (fun t : ℝ => t ^ (1 / 2 - γ)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 / 2 - γ)
  have h1_ev : ∀ᶠ t : ℝ in Filter.atTop, C * t ^ (-γ) < 1 / 4 := by
    have h := (tendsto_const_nhds (x := C).mul htend_neg)
    rw [mul_zero] at h
    rcases Metric.tendsto_atTop.mp h (1 / 4) (by norm_num) with ⟨U, hU⟩
    exact Filter.eventually_atTop.mpr ⟨U, fun t ht => by
      have habs : |C * t ^ (-γ)| < 1 / 4 := by simpa [Real.dist_eq] using hU t ht
      exact (abs_lt.mp habs).2⟩
  have h2_ev : ∀ᶠ t : ℝ in Filter.atTop, (8 * α / C) < t ^ (1 / 2 - γ) :=
    (Filter.tendsto_atTop.mp htend_pos) (8 * α / C + 1) |>.mono fun t ht => by linarith
  rcases Filter.eventually_atTop.mp (h1_ev.and h2_ev) with ⟨T₁, hT₁⟩
  -- Also ensure `(α / (4 √2)) * √M ≥ 6`, i.e., `M ≥ (24 √2 / α)^2`.
  let Mmin : ℕ := max (max M₀ 4) (max (Nat.ceil T₁) (Nat.ceil ((40 / α) ^ 2)))
  let X₀ : ℕ := 4 * Mmin + 5
  let cLo : ℝ := C / (128 * Real.sqrt 2)
  have hcLo_pos : 0 < cLo := by dsimp only [cLo]; positivity
  refine ⟨cLo, X₀, hcLo_pos, fun η X hX => ?_⟩
  let M : ℕ := (X - 1) / 4
  have hM_ge : Mmin ≤ M := by dsimp only [M, X₀]; omega
  have hM_ge_M0 : M₀ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM_ge
  have hM_ge_4 : 4 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM_ge
  have hM_ge_T1 : T₁ ≤ (M : ℝ) :=
    le_trans (Nat.le_ceil T₁) (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM_ge)
  have hM_ge_alpha : (40 / α) ^ 2 ≤ (M : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM_ge)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hX_le_5M : (X : ℝ) ≤ 5 * (M : ℝ) := by
    have : X ≤ 5 * M := by dsimp only [M]; omega
    exact_mod_cast this
  have h4M1_le_X : 4 * M + 1 ≤ X := by dsimp only [M, X₀]; omega
  have h4M1_pos : (0 : ℝ) < (4 * (M : ℝ) + 1) := by positivity
  -- On `[M, 2M]`, set `δ := C * (4 M + 1)^(-γ)` and `U := α / √M`.
  let δ : ℝ := C * (4 * (M : ℝ) + 1) ^ (-γ)
  let U : ℝ := α / Real.sqrt (M : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hU_pos : 0 < U := div_pos hα hsM_pos
  have hδ_lt : δ < 1 / 4 := by
    have h4M_ge : T₁ ≤ 4 * (M : ℝ) + 1 := by linarith
    exact (hT₁ (4 * (M : ℝ) + 1) h4M_ge).1
  have hr_ge_one : 1 ≤ δ / U := by
    -- `δ / U = (C / α) * √M * (4M + 1)^(-γ) ≥ (C / α) * (5M)^(-γ) * √M ≥ (C / (5α)) * M^(1/2 - γ) > 1`.
    have hM_big : 8 * α / C < (M : ℝ) ^ (1 / 2 - γ) := (hT₁ (M : ℝ) hM_ge_T1).2
    have h4M_le_5M : 4 * (M : ℝ) + 1 ≤ 5 * (M : ℝ) := by
      have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_4
      linarith
    have hrpow_mono : (5 * (M : ℝ)) ^ (-γ) ≤ (4 * (M : ℝ) + 1) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos h4M1_pos h4M_le_5M (by linarith)
    have h5_rpow : (5 : ℝ) ^ (-γ) ≥ 1 / 5 := by
      have h1 : (5 : ℝ) ^ (-1 : ℝ) ≤ (5 : ℝ) ^ (-γ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_neg_one] at h1
      linarith
    have hsplit : (5 * (M : ℝ)) ^ (-γ) = (5 : ℝ) ^ (-γ) * (M : ℝ) ^ (-γ) :=
      Real.mul_rpow (by norm_num) (le_of_lt hM_pos)
    have hsqrt_rpow : Real.sqrt (M : ℝ) * (M : ℝ) ^ (-γ) = (M : ℝ) ^ (1 / 2 - γ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM_pos, sub_eq_add_neg]
    have hδ_div : δ / U = (C / α) * (Real.sqrt (M : ℝ) * (4 * (M : ℝ) + 1) ^ (-γ)) := by
      dsimp only [δ, U]; field_simp
    rw [hδ_div]
    have hstep1 : (1 / 5 : ℝ) * (M : ℝ) ^ (1 / 2 - γ) ≤
        Real.sqrt (M : ℝ) * (4 * (M : ℝ) + 1) ^ (-γ) := by
      calc (1 / 5 : ℝ) * (M : ℝ) ^ (1 / 2 - γ)
          = (1 / 5 : ℝ) * (Real.sqrt (M : ℝ) * (M : ℝ) ^ (-γ)) := by rw [hsqrt_rpow]
        _ ≤ (5 : ℝ) ^ (-γ) * (Real.sqrt (M : ℝ) * (M : ℝ) ^ (-γ)) := by
            exact mul_le_mul_of_nonneg_right h5_rpow (by positivity)
        _ = Real.sqrt (M : ℝ) * (5 * (M : ℝ)) ^ (-γ) := by rw [hsplit]; ring
        _ ≤ Real.sqrt (M : ℝ) * (4 * (M : ℝ) + 1) ^ (-γ) :=
            mul_le_mul_of_nonneg_left hrpow_mono (le_of_lt hsM_pos)
    have hCα_pos : 0 < C / α := div_pos hC hα
    have h2 : (C / α) * ((1 / 5 : ℝ) * (8 * α / C)) ≤ (C / α) * (Real.sqrt (M : ℝ) * (4 * (M : ℝ) + 1) ^ (-γ)) :=
      mul_le_mul_of_nonneg_left (le_trans (by nlinarith) hstep1) (le_of_lt hCα_pos)
    have h85 : (C / α) * ((1 / 5 : ℝ) * (8 * α / C)) = 8 / 5 := by field_simp
    linarith
  -- Variation of `ψ` on `[M, 2M]`.
  let ψ : ℝ → ℝ := parityPhase α R η
  have hmvt_full := parityPhase_mvt_bounds hα (by omega : 1 ≤ M₀) hderiv η
    (a := (M : ℝ)) (b := 2 * (M : ℝ)) (by exact_mod_cast hM_ge_M0) (by linarith)
  have hvar : (α / (4 * Real.sqrt 2)) * Real.sqrt (M : ℝ) ≤ ψ (2 * (M : ℝ)) - ψ (M : ℝ) := by
    have h1 := hmvt_full.1
    have hrew : α / (4 * Real.sqrt (2 * (M : ℝ))) * (2 * (M : ℝ) - (M : ℝ)) =
        (α / (4 * Real.sqrt 2)) * Real.sqrt (M : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt (le_of_lt hM_pos)
      field_simp
      nlinarith [hsq]
    linarith
  have hvar_ge_6 : 6 ≤ (α / (4 * Real.sqrt 2)) * Real.sqrt (M : ℝ) := by
    have hsM_ge : 40 / α ≤ Real.sqrt (M : ℝ) := by
      have hrt := Real.sqrt_le_sqrt hM_ge_alpha
      rwa [Real.sqrt_sq (by positivity)] at hrt
    have hrt2 : Real.sqrt 2 < 3 / 2 := by
      have hsq : (2 : ℝ) < (3 / 2) ^ 2 := by norm_num
      have hrt := Real.sqrt_lt_sqrt (by norm_num) hsq
      rwa [Real.sqrt_sq (by norm_num)] at hrt
    have hdiv_ge : α / 6 < α / (4 * Real.sqrt 2) :=
      div_lt_div_of_pos_left hα (by positivity) (by linarith)
    have hprod : (α / 6) * (40 / α) ≤ (α / (4 * Real.sqrt 2)) * Real.sqrt (M : ℝ) :=
      mul_le_mul (le_of_lt hdiv_ge) hsM_ge (by positivity) (by positivity)
    have h406 : (α / 6) * (40 / α) = 20 / 3 := by field_simp; ring
    linarith
  -- Integer crossings `k ∈ Finset.Icc kLo kHi`.
  let kLo : ℤ := ⌈ψ (M : ℝ)⌉ + 1
  let kHi : ℤ := ⌊ψ (2 * (M : ℝ))⌋ - 1
  have hk_range : (α / (8 * Real.sqrt 2)) * Real.sqrt (M : ℝ) ≤ ((Finset.Icc kLo kHi).card : ℝ) := by
    have hkLo_le : (kLo : ℝ) ≤ ψ (M : ℝ) + 2 := by
      dsimp only [kLo]; push_cast; linarith [Int.ceil_lt_add_one (ψ (M : ℝ))]
    have hkHi_ge : ψ (2 * (M : ℝ)) - 2 ≤ (kHi : ℝ) := by
      dsimp only [kHi]; push_cast; linarith [Int.sub_one_lt_floor (ψ (2 * (M : ℝ)))]
    have hle_k : kLo ≤ kHi := by
      have hr : (kLo : ℝ) ≤ (kHi : ℝ) := by linarith
      exact_mod_cast hr
    have hcard_z : ((Finset.Icc kLo kHi).card : ℤ) = kHi + 1 - kLo := by
      rw [Int.card_Icc]; omega
    have hcard_r : ((Finset.Icc kLo kHi).card : ℝ) = (kHi : ℝ) + 1 - (kLo : ℝ) := by
      exact_mod_cast hcard_z
    have hhalf_var :
        (α / (4 * Real.sqrt 2)) * Real.sqrt (M : ℝ) =
          2 * ((α / (8 * Real.sqrt 2)) * Real.sqrt (M : ℝ)) := by ring
    linarith
  -- For each `k ∈ Icc kLo kHi`, build a block of integers `block k ⊆ uncertainSetParity`.
  let r : ℝ := δ / U
  let block : ℤ → Finset ℕ := fun k =>
    (Finset.Icc M (2 * M)).filter (fun m : ℕ => |ψ (m : ℝ) - (k : ℝ)| ≤ δ)
  have hblock_card : ∀ k ∈ Finset.Icc kLo kHi, r ≤ ((block k).card : ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact parityPhase_crossing_block_card_ge hα (by omega : 1 ≤ M₀) hM_ge_M0 hderiv η
      hδ_pos hδ_lt hr_ge_one hk.1 hk.2
  -- Blocks are pairwise disjoint because `2 * δ < 1 / 2 < 1`.
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc kLo kHi) : Set ℤ) block := by
    intro k₁ _ k₂ _ hne
    change Disjoint (block k₁) (block k₂)
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    dsimp only [block] at hm₁ hm₂
    rw [Finset.mem_filter] at hm₁ hm₂
    have hdiff : |(k₁ : ℝ) - (k₂ : ℝ)| < 1 := by
      have htri : |(k₁ : ℝ) - (k₂ : ℝ)| ≤ |(k₁ : ℝ) - ψ (m : ℝ)| + |ψ (m : ℝ) - (k₂ : ℝ)| := by
        simpa [sub_add_sub_cancel] using abs_add_le ((k₁ : ℝ) - ψ (m : ℝ)) (ψ (m : ℝ) - (k₂ : ℝ))
      rw [abs_sub_comm (k₁ : ℝ) (ψ (m : ℝ))] at htri
      linarith [hm₁.2, hm₂.2, hδ_lt]
    have hcast : ((|k₁ - k₂| : ℤ) : ℝ) < 1 := by simpa [Int.cast_abs, Int.cast_sub] using hdiff
    have hint : |k₁ - k₂| < 1 := by exact_mod_cast hcast
    have habs := abs_lt.mp hint
    exact hne (by omega)
  -- Map `m ↦ 2 * m + η.val` injectively into `uncertainSetParity`.
  let emb : ℕ ↪ ℕ := ⟨fun m => 2 * m + η.val, fun m₁ m₂ h => by dsimp at h; omega⟩
  have hmap_sub :
      ((Finset.Icc kLo kHi).biUnion block).map emb ⊆
        uncertainSetParity (approxThreshold α R) C γ η X := by
    intro n hn
    rw [Finset.mem_map] at hn
    rcases hn with ⟨m, hm_bi, rfl⟩
    rw [Finset.mem_biUnion] at hm_bi
    rcases hm_bi with ⟨k, _hk, hm_blk⟩
    dsimp only [block] at hm_blk
    rw [Finset.mem_filter, Finset.mem_Icc] at hm_blk
    unfold uncertainSetParity
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hη_lt : η.val < 2 := η.isLt
    have hn_le : 2 * m + η.val ≤ 4 * M + 1 := by omega
    have hn_ge2 : 2 ≤ 2 * m + η.val := by omega
    refine ⟨⟨hn_ge2, le_trans hn_le h4M1_le_X⟩, by change (2 * m + η.val) % 2 = η.val; omega, ?_⟩
    change distToInt (approxThreshold α R (2 * m + η.val)) ≤ C * ((2 * m + η.val : ℕ) : ℝ) ^ (-γ)
    rw [distToInt_approxThreshold_parity]
    have hdist_le : distToInt (ψ (m : ℝ)) ≤ δ :=
      le_trans (distToInt_le_abs_sub (ψ (m : ℝ)) k) hm_blk.2
    have hmono_rpow : (4 * (M : ℝ) + 1) ^ (-γ) ≤ ((2 * m + η.val : ℕ) : ℝ) ^ (-γ) := by
      refine Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < 2 * m + η.val)) ?_ (by linarith)
      exact_mod_cast hn_le
    exact le_trans hdist_le (mul_le_mul_of_nonneg_left hmono_rpow (le_of_lt hC))
  have hcard_ge :
      (((Finset.Icc kLo kHi).card : ℝ)) * r ≤
        ((uncertainSetParity (approxThreshold α R) C γ η X).card : ℝ) := by
    have h1 : (((Finset.Icc kLo kHi).biUnion block).map emb).card ≤
        (uncertainSetParity (approxThreshold α R) C γ η X).card := Finset.card_le_card hmap_sub
    rw [Finset.card_map, Finset.card_biUnion hdisj] at h1
    have h1_r : (∑ k ∈ Finset.Icc kLo kHi, ((block k).card : ℝ)) ≤
        ((uncertainSetParity (approxThreshold α R) C γ η X).card : ℝ) := by
      exact_mod_cast h1
    have h2 : ∑ _k ∈ Finset.Icc kLo kHi, r ≤ ∑ k ∈ Finset.Icc kLo kHi, ((block k).card : ℝ) :=
      Finset.sum_le_sum fun k hk => hblock_card k hk
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    linarith
  -- Combine `((Icc kLo kHi).card : ℝ) * r ≥ (C / (8 √2)) * M * (4M + 1)^(-γ) ≥ cLo * X^(1 - γ)`.
  have hprod_ge :
      (C / (8 * Real.sqrt 2)) * (M : ℝ) * (4 * (M : ℝ) + 1) ^ (-γ) ≤
        (((Finset.Icc kLo kHi).card : ℝ)) * r := by
    have hstep := mul_le_mul_of_nonneg_right hk_range (by positivity : 0 ≤ r)
    have hsimp :
        (α / (8 * Real.sqrt 2)) * Real.sqrt (M : ℝ) * r =
          (C / (8 * Real.sqrt 2)) * (M : ℝ) * (4 * (M : ℝ) + 1) ^ (-γ) := by
      dsimp only [r, δ, U]
      have hsq : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt (le_of_lt hM_pos)
      field_simp
      nlinarith [hsq]
    linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hM_to_X :
      cLo * (X : ℝ) ^ (1 - γ) ≤
        (C / (8 * Real.sqrt 2)) * (M : ℝ) * (4 * (M : ℝ) + 1) ^ (-γ) := by
    have h4M_le_X : 4 * (M : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h4M1_le_X
    have hrpow_X : (X : ℝ) ^ (-γ) ≤ (4 * (M : ℝ) + 1) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos h4M1_pos h4M_le_X (by linarith)
    have hX_split : (X : ℝ) ^ (1 - γ) = (X : ℝ) * (X : ℝ) ^ (-γ) := by
      rw [sub_eq_add_neg, Real.rpow_add hX_pos, Real.rpow_one]
    rw [hX_split]
    dsimp only [cLo]
    have hM_ge_X5 : (X : ℝ) / 5 ≤ (M : ℝ) := by linarith [hX_le_5M]
    have hstep1 :
        (C / (128 * Real.sqrt 2)) * (X : ℝ) ≤ (C / (8 * Real.sqrt 2)) * (M : ℝ) := by
      have : (C / (128 * Real.sqrt 2)) * (X : ℝ) = (C / (8 * Real.sqrt 2)) * ((X : ℝ) / 16) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hstep2 := mul_le_mul hstep1 hrpow_X (by positivity) (by positivity)
    linarith
  linarith

/-- Helper: cardinality of a finite subset of `ℕ` whose diameter is bounded by `D ≥ 0`. -/
lemma card_le_of_diameter {S : Finset ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, |(a : ℝ) - (b : ℝ)| ≤ D) :
    (S.card : ℝ) ≤ D + 1 := by
  by_cases hne : S.Nonempty
  · let a := S.min' hne
    have ha : a ∈ S := Finset.min'_mem S hne
    have hsub : S ⊆ Finset.Icc a (a + Nat.floor D) := by
      intro b hb
      rw [Finset.mem_Icc]
      have hab : a ≤ b := Finset.min'_le S b hb
      refine ⟨hab, ?_⟩
      have hd := hdiam b hb a ha
      have hba_nn : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        linarith
      rw [abs_of_nonneg hba_nn] at hd
      have hsub_le : ((b - a : ℕ) : ℝ) ≤ D := by
        rw [Nat.cast_sub hab]; exact hd
      have hfl : b - a ≤ Nat.floor D := Nat.le_floor hsub_le
      omega
    have hcard : S.card ≤ (Finset.Icc a (a + Nat.floor D)).card := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hcard_le : S.card ≤ Nat.floor D + 1 := by omega
    have hcard_r : (S.card : ℝ) ≤ (Nat.floor D : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith [Nat.floor_le hD]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]
    linarith

/-- Unconditional dyadic-block upper bound `O(X^{1 - γ})` on BOTH
parity classes `η ∈ {0, 1}` with NO Diophantine assumption on `α`. -/
theorem uncertainSetParity_card_upper
    {α γ C : ℝ} {R R' : ℝ → ℝ}
    (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hC : 0 < C)
    (hR_deriv : ∃ t₀ : ℝ, 0 < t₀ ∧ (∀ t ≥ t₀, HasDerivAt R (R' t) t) ∧
      Filter.Tendsto (fun t : ℝ => Real.sqrt t * R' t) Filter.atTop (nhds 0)) :
    ∃ (cHi : ℝ) (X₀ : ℕ), 0 < cHi ∧ ∀ (η : Fin 2) (X : ℕ), X₀ ≤ X →
      ((uncertainSetParity (approxThreshold α R) C γ η X).card : ℝ) ≤ cHi * (X : ℝ) ^ (1 - γ) := by
  rcases parityPhase_deriv_bounds hα hR_deriv with ⟨M₀, hM₀, hderiv⟩
  let q : ℝ := (2 : ℝ) ^ (1 - γ)
  have h1γ_pos : 0 < 1 - γ := by linarith
  have hq_gt1 : 1 < q := Real.one_lt_rpow (by norm_num) h1γ_pos
  let Cblk : ℝ := (α + 5) * (1 + 8 * Real.sqrt 2 * C / α)
  have hCblk_pos : 0 < Cblk := by dsimp only [Cblk]; positivity
  let cHi : ℝ := 2 * (M₀ : ℝ) + 2 + Cblk * (q / (q - 1))
  have hcHi_pos : 0 < cHi := by dsimp only [cHi]; positivity
  refine ⟨cHi, 2, hcHi_pos, fun η X hX => ?_⟩
  let ψ : ℝ → ℝ := parityPhase α R η
  let S := uncertainSetParity (approxThreshold α R) C γ η X
  let Ssmall := S.filter (fun n => n < 2 * M₀)
  let Slarge := S.filter (fun n => 2 * M₀ ≤ n)
  have hsplit : S.card ≤ Ssmall.card + Slarge.card := by
    have hsub : S ⊆ Ssmall ∪ Slarge := by
      intro n hn
      rw [Finset.mem_union]
      by_cases hlt : n < 2 * M₀
      · left; exact Finset.mem_filter.mpr ⟨hn, hlt⟩
      · right; exact Finset.mem_filter.mpr ⟨hn, by omega⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hsmall_card : Ssmall.card ≤ 2 * M₀ := by
    have hsub : Ssmall ⊆ Finset.range (2 * M₀) := by
      intro n hn
      rw [Finset.mem_range]
      exact (Finset.mem_filter.mp hn).2
    exact le_trans (Finset.card_le_card hsub) (by simp)
  -- Dyadic decomposition of `m = n / 2` for `n ∈ Slarge`.
  let J : ℕ := Nat.log 2 X
  let block : ℕ → Finset ℕ := fun j =>
    (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun m =>
      M₀ ≤ m ∧ distToInt (ψ (m : ℝ)) ≤ C * ((2 * 2 ^ j : ℕ) : ℝ) ^ (-γ)
  have hblock_bound : ∀ j : ℕ, ((block j).card : ℝ) ≤ Cblk * ((2 ^ j : ℕ) : ℝ) ^ (1 - γ) := by
    intro j
    by_cases hne : (block j).Nonempty
    · have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos j
      let a : ℕ := max M₀ (2 ^ j)
      let b : ℕ := 2 ^ (j + 1)
      have ha_le_b : a ≤ b := by
        rcases hne with ⟨m, hm⟩
        dsimp only [block] at hm
        rw [Finset.mem_filter, Finset.mem_Ico] at hm
        dsimp only [a, b]; omega
      have hψ_diff : ψ (b : ℝ) - ψ (a : ℝ) ≤ α * Real.sqrt ((2 ^ j : ℕ) : ℝ) := by
        have hmvt := (parityPhase_mvt_bounds hα (by omega : 1 ≤ M₀) hderiv η
          (a := (a : ℝ)) (b := (b : ℝ)) (by exact_mod_cast le_max_left M₀ (2 ^ j))
          (by exact_mod_cast ha_le_b)).2
        have hba_le : (b : ℝ) - (a : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
          have ha_ge : 2 ^ j ≤ a := le_max_right _ _
          have hb_eq : b = 2 ^ j + 2 ^ j := by dsimp only [b]; rw [pow_succ]; ring
          have : (b : ℝ) - (a : ℝ) ≤ ((b : ℕ) : ℝ) - ((2 ^ j : ℕ) : ℝ) := by
            have : ((2 ^ j : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge
            linarith
          have hb_r : (b : ℝ) = ((2 ^ j : ℕ) : ℝ) + ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hb_eq
          linarith
        have hsqa_ge : Real.sqrt ((2 ^ j : ℕ) : ℝ) ≤ Real.sqrt (a : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast le_max_right M₀ (2 ^ j))
        have hU_le : α / Real.sqrt (a : ℝ) ≤ α / Real.sqrt ((2 ^ j : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (le_of_lt hα) (Real.sqrt_pos.mpr h2j_pos) hsqa_ge
        have hab_nn : 0 ≤ (b : ℝ) - (a : ℝ) := by
          have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast ha_le_b
          linarith
        have hprod : α / Real.sqrt (a : ℝ) * ((b : ℝ) - (a : ℝ)) ≤
            α / Real.sqrt ((2 ^ j : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) :=
          mul_le_mul hU_le hba_le hab_nn (by positivity)
        have hsimp : α / Real.sqrt ((2 ^ j : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) =
            α * Real.sqrt ((2 ^ j : ℕ) : ℝ) := by
          have hsq : Real.sqrt ((2 ^ j : ℕ) : ℝ) ^ 2 = ((2 ^ j : ℕ) : ℝ) :=
            Real.sq_sqrt (le_of_lt h2j_pos)
          field_simp
          nlinarith [hsq]
        linarith
      -- Map each `m ∈ block j` to `k := round (ψ m)` in `Kset := Icc ⌊ψ a - 1⌋ ⌈ψ b + 1⌉`.
      let kMin : ℤ := ⌊ψ (a : ℝ) - 1⌋
      let kMax : ℤ := ⌈ψ (b : ℝ) + 1⌉
      let Kset : Finset ℤ := Finset.Icc kMin kMax
      have hψ_mono : ∀ m ∈ block j, ψ (a : ℝ) ≤ ψ (m : ℝ) ∧ ψ (m : ℝ) ≤ ψ (b : ℝ) := by
        intro m hm
        dsimp only [block] at hm
        rw [Finset.mem_filter, Finset.mem_Ico] at hm
        have ham : a ≤ m := by dsimp only [a]; omega
        have hmb : m ≤ b := by dsimp only [b]; omega
        have h1 := (parityPhase_mvt_bounds hα (by omega : 1 ≤ M₀) hderiv η
          (a := (a : ℝ)) (b := (m : ℝ)) (by exact_mod_cast le_max_left M₀ (2 ^ j))
          (by exact_mod_cast ham)).1
        have h2 := (parityPhase_mvt_bounds hα (by omega : 1 ≤ M₀) hderiv η
          (a := (m : ℝ)) (b := (b : ℝ)) (by exact_mod_cast hm.2.1)
          (by exact_mod_cast hmb)).1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
        have ham_nn : 0 ≤ (m : ℝ) - (a : ℝ) := by
          have : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ham
          linarith
        have hmb_nn : 0 ≤ (b : ℝ) - (m : ℝ) := by
          have : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast hmb
          linarith
        have hnn1 : 0 ≤ α / (4 * Real.sqrt (m : ℝ)) * ((m : ℝ) - (a : ℝ)) :=
          mul_nonneg (by positivity) ham_nn
        have hnn2 : 0 ≤ α / (4 * Real.sqrt (b : ℝ)) * ((b : ℝ) - (m : ℝ)) :=
          mul_nonneg (by positivity) hmb_nn
        exact ⟨by linarith, by linarith⟩
      have hcover : block j ⊆ Kset.biUnion fun k =>
          (block j).filter (fun m : ℕ => round (ψ (m : ℝ)) = k) := by
        intro m hm
        rw [Finset.mem_biUnion]
        refine ⟨round (ψ (m : ℝ)), ?_, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
        rw [Finset.mem_Icc]
        have hmono := hψ_mono m hm
        have hr := abs_le.mp (abs_sub_round (ψ (m : ℝ)))
        have hlo : (kMin : ℝ) ≤ (round (ψ (m : ℝ)) : ℝ) := by
          dsimp only [kMin]
          linarith [Int.floor_le (ψ (a : ℝ) - 1)]
        have hhi : (round (ψ (m : ℝ)) : ℝ) ≤ (kMax : ℝ) := by
          dsimp only [kMax]
          linarith [Int.le_ceil (ψ (b : ℝ) + 1)]
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      -- Each fiber `F_k := (block j).filter (fun m => round (ψ m) = k)` has diameter bounded by `(8√2 C / α) (2^j)^(1/2 - γ)`.
      let D : ℝ := (8 * Real.sqrt 2 * C / α) * ((2 ^ j : ℕ) : ℝ) ^ (1 / 2 - γ)
      have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
      have hfiber_card : ∀ k : ℤ,
          ((((block j).filter (fun m : ℕ => round (ψ (m : ℝ)) = k)).card : ℝ)) ≤ D + 1 := by
        intro k
        refine card_le_of_diameter hD_nn fun m₁ hm₁ m₂ hm₂ => ?_
        rw [Finset.mem_filter] at hm₁ hm₂
        have hblk₁ := hm₁.1
        have hblk₂ := hm₂.1
        dsimp only [block] at hblk₁ hblk₂
        rw [Finset.mem_filter, Finset.mem_Ico] at hblk₁ hblk₂
        have hd1 : |ψ (m₁ : ℝ) - (k : ℝ)| ≤ C * ((2 * 2 ^ j : ℕ) : ℝ) ^ (-γ) := by
          rw [← hm₁.2]; exact hblk₁.2.2
        have hd2 : |ψ (m₂ : ℝ) - (k : ℝ)| ≤ C * ((2 * 2 ^ j : ℕ) : ℝ) ^ (-γ) := by
          rw [← hm₂.2]; exact hblk₂.2.2
        have hψ_close : |ψ (m₁ : ℝ) - ψ (m₂ : ℝ)| ≤ 2 * C * ((2 * 2 ^ j : ℕ) : ℝ) ^ (-γ) := by
          have htri := abs_add_le (ψ (m₁ : ℝ) - (k : ℝ)) ((k : ℝ) - ψ (m₂ : ℝ))
          rw [sub_add_sub_cancel, abs_sub_comm (k : ℝ) (ψ (m₂ : ℝ))] at htri
          linarith
        have h2j_le_22j : ((2 ^ j : ℕ) : ℝ) ≤ ((2 * 2 ^ j : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 ^ j ≤ 2 * 2 ^ j)
        have hrpow_le : ((2 * 2 ^ j : ℕ) : ℝ) ^ (-γ) ≤ ((2 ^ j : ℕ) : ℝ) ^ (-γ) :=
          Real.rpow_le_rpow_of_nonpos h2j_pos h2j_le_22j (by linarith)
        have hslope_lb :
            (α / (4 * Real.sqrt ((b : ℕ) : ℝ))) * |(m₁ : ℝ) - (m₂ : ℝ)| ≤ |ψ (m₁ : ℝ) - ψ (m₂ : ℝ)| := by
          rcases le_or_gt m₁ m₂ with h12 | h21
          · have hmvt := (parityPhase_mvt_bounds hα (by omega : 1 ≤ M₀) hderiv η
              (a := (m₁ : ℝ)) (b := (m₂ : ℝ)) (by exact_mod_cast hblk₁.2.1)
              (by exact_mod_cast h12)).1
            have hm2_le_b : (m₂ : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_lt hblk₂.1.2
            have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (by omega : 0 < m₂)
            have hL : α / (4 * Real.sqrt (b : ℝ)) ≤ α / (4 * Real.sqrt (m₂ : ℝ)) :=
              div_le_div_of_nonneg_left (le_of_lt hα) (by positivity) (by linarith [Real.sqrt_le_sqrt hm2_le_b])
            have hdiff_nn : 0 ≤ (m₂ : ℝ) - (m₁ : ℝ) := by
              have : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast h12
              linarith
            rw [abs_sub_comm (m₁ : ℝ) (m₂ : ℝ), abs_of_nonneg hdiff_nn,
                abs_sub_comm (ψ (m₁ : ℝ)) (ψ (m₂ : ℝ))]
            have h1 := le_trans (mul_le_mul_of_nonneg_right hL hdiff_nn) hmvt
            exact le_trans h1 (le_abs_self _)
          · have hmvt := (parityPhase_mvt_bounds hα (by omega : 1 ≤ M₀) hderiv η
              (a := (m₂ : ℝ)) (b := (m₁ : ℝ)) (by exact_mod_cast hblk₂.2.1)
              (by exact_mod_cast le_of_lt h21)).1
            have hm1_le_b : (m₁ : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_lt hblk₁.1.2
            have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
            have hL : α / (4 * Real.sqrt (b : ℝ)) ≤ α / (4 * Real.sqrt (m₁ : ℝ)) :=
              div_le_div_of_nonneg_left (le_of_lt hα) (by positivity) (by linarith [Real.sqrt_le_sqrt hm1_le_b])
            have hdiff_nn : 0 ≤ (m₁ : ℝ) - (m₂ : ℝ) := by
              have : (m₂ : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast le_of_lt h21
              linarith
            rw [abs_of_nonneg hdiff_nn]
            have h1 := le_trans (mul_le_mul_of_nonneg_right hL hdiff_nn) hmvt
            exact le_trans h1 (le_abs_self _)
        have hsb : Real.sqrt ((b : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt ((2 ^ j : ℕ) : ℝ) := by
          dsimp only [b]
          rw [pow_succ, mul_comm, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
        have hD_eq :
            (4 * Real.sqrt ((b : ℕ) : ℝ) / α) * (2 * C * ((2 ^ j : ℕ) : ℝ) ^ (-γ)) = D := by
          dsimp only [D]
          rw [hsb]
          have hrt : Real.sqrt ((2 ^ j : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (-γ) =
              ((2 ^ j : ℕ) : ℝ) ^ (1 / 2 - γ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add h2j_pos, sub_eq_add_neg]
          calc (4 * (Real.sqrt 2 * Real.sqrt ((2 ^ j : ℕ) : ℝ)) / α) * (2 * C * ((2 ^ j : ℕ) : ℝ) ^ (-γ))
              = (8 * Real.sqrt 2 * C / α) * (Real.sqrt ((2 ^ j : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (-γ)) := by ring
            _ = (8 * Real.sqrt 2 * C / α) * ((2 ^ j : ℕ) : ℝ) ^ (1 / 2 - γ) := by rw [hrt]
        have hcoef_pos : 0 < α / (4 * Real.sqrt ((b : ℕ) : ℝ)) := by
          have : (0 : ℝ) < (b : ℝ) := by dsimp only [b]; positivity
          positivity
        have hmul_le :
            |(m₁ : ℝ) - (m₂ : ℝ)| ≤
              (4 * Real.sqrt ((b : ℕ) : ℝ) / α) * (2 * C * ((2 ^ j : ℕ) : ℝ) ^ (-γ)) := by
          have h1 : (α / (4 * Real.sqrt ((b : ℕ) : ℝ))) * |(m₁ : ℝ) - (m₂ : ℝ)| ≤
              2 * C * ((2 ^ j : ℕ) : ℝ) ^ (-γ) := by
            have := mul_le_mul_of_nonneg_left hrpow_le (by positivity : 0 ≤ 2 * C)
            linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * Real.sqrt ((b : ℕ) : ℝ) / α)
          have hcancel : (4 * Real.sqrt ((b : ℕ) : ℝ) / α) * (α / (4 * Real.sqrt ((b : ℕ) : ℝ))) = 1 := by
            have : Real.sqrt ((b : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by dsimp only [b]; positivity))
            field_simp
          nlinarith [hcancel]
        linarith [hD_eq]
      have hKcard : (Kset.card : ℝ) ≤ α * Real.sqrt ((2 ^ j : ℕ) : ℝ) + 5 := by
        dsimp only [Kset]
        have hkMin_ge : ψ (a : ℝ) - 2 < (kMin : ℝ) := by
          dsimp only [kMin]; linarith [Int.sub_one_lt_floor (ψ (a : ℝ) - 1)]
        have hkMax_le : (kMax : ℝ) < ψ (b : ℝ) + 2 := by
          dsimp only [kMax]; linarith [Int.ceil_lt_add_one (ψ (b : ℝ) + 1)]
        have hle_k : kMin ≤ kMax := by
          have hψab : ψ (a : ℝ) ≤ ψ (b : ℝ) := by
            have h1 := (parityPhase_mvt_bounds hα (by omega : 1 ≤ M₀) hderiv η
              (a := (a : ℝ)) (b := (b : ℝ)) (by exact_mod_cast le_max_left M₀ (2 ^ j))
              (by exact_mod_cast ha_le_b)).1
            have hb_pos : (0 : ℝ) < (b : ℝ) := by dsimp only [b]; positivity
            have hab_nn : 0 ≤ (b : ℝ) - (a : ℝ) := by
              have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast ha_le_b
              linarith
            have hnn : 0 ≤ α / (4 * Real.sqrt (b : ℝ)) * ((b : ℝ) - (a : ℝ)) :=
              mul_nonneg (by positivity) hab_nn
            linarith
          have hr : (kMin : ℝ) ≤ (kMax : ℝ) := by
            dsimp only [kMin, kMax]
            linarith [Int.floor_le (ψ (a : ℝ) - 1), Int.le_ceil (ψ (b : ℝ) + 1)]
          exact_mod_cast hr
        have hcard_z : ((Finset.Icc kMin kMax).card : ℤ) = kMax + 1 - kMin := by
          rw [Int.card_Icc]; omega
        have hcard_r : ((Finset.Icc kMin kMax).card : ℝ) = (kMax : ℝ) + 1 - (kMin : ℝ) := by
          exact_mod_cast hcard_z
        linarith
      have hbi_le : ((block j).card : ℝ) ≤ (Kset.card : ℝ) * (D + 1) := by
        have h1 : (block j).card ≤ ∑ k ∈ Kset, ((block j).filter (fun m : ℕ => round (ψ (m : ℝ)) = k)).card :=
          le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
        have h1_r : ((block j).card : ℝ) ≤
            ∑ k ∈ Kset, (((block j).filter (fun m : ℕ => round (ψ (m : ℝ)) = k)).card : ℝ) := by
          exact_mod_cast h1
        have h2 :
            (∑ k ∈ Kset, (((block j).filter (fun m : ℕ => round (ψ (m : ℝ)) = k)).card : ℝ)) ≤
              ∑ _k ∈ Kset, (D + 1) :=
          Finset.sum_le_sum fun k _ => hfiber_card k
        rw [Finset.sum_const, nsmul_eq_mul] at h2
        linarith
      -- Finally `(α √(2^j) + 5) * (1 + (8√2 C / α) (2^j)^(1/2 - γ)) ≤ Cblk * (2^j)^(1 - γ)`.
      have h2j_ge1 : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt ((2 ^ j : ℕ) : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h2j_ge1
      have h1_le_halfγ : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) ^ (1 / 2 - γ) :=
        Real.one_le_rpow h2j_ge1 (by linarith)
      have hK_le : (Kset.card : ℝ) ≤ (α + 5) * Real.sqrt ((2 ^ j : ℕ) : ℝ) := by linarith
      have hD_le : D + 1 ≤ (1 + 8 * Real.sqrt 2 * C / α) * ((2 ^ j : ℕ) : ℝ) ^ (1 / 2 - γ) := by
        dsimp only [D]; nlinarith
      have hprod_le : (Kset.card : ℝ) * (D + 1) ≤
          ((α + 5) * Real.sqrt ((2 ^ j : ℕ) : ℝ)) *
            ((1 + 8 * Real.sqrt 2 * C / α) * ((2 ^ j : ℕ) : ℝ) ^ (1 / 2 - γ)) :=
        mul_le_mul hK_le hD_le (by linarith) (by positivity)
      have hpow_merge :
          Real.sqrt ((2 ^ j : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (1 / 2 - γ) =
            ((2 ^ j : ℕ) : ℝ) ^ (1 - γ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add h2j_pos]
        congr 1; ring
      have hrew_rhs :
          ((α + 5) * Real.sqrt ((2 ^ j : ℕ) : ℝ)) *
              ((1 + 8 * Real.sqrt 2 * C / α) * ((2 ^ j : ℕ) : ℝ) ^ (1 / 2 - γ)) =
            Cblk * ((2 ^ j : ℕ) : ℝ) ^ (1 - γ) := by
        dsimp only [Cblk]
        calc ((α + 5) * Real.sqrt ((2 ^ j : ℕ) : ℝ)) *
                ((1 + 8 * Real.sqrt 2 * C / α) * ((2 ^ j : ℕ) : ℝ) ^ (1 / 2 - γ))
            = (α + 5) * (1 + 8 * Real.sqrt 2 * C / α) *
                (Real.sqrt ((2 ^ j : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (1 / 2 - γ)) := by ring
          _ = (α + 5) * (1 + 8 * Real.sqrt 2 * C / α) * ((2 ^ j : ℕ) : ℝ) ^ (1 - γ) := by
              rw [hpow_merge]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty, Nat.cast_zero]
      positivity
  -- Inject `Slarge` into `((Finset.range (J + 1)).biUnion block).map emb`.
  let emb : ℕ ↪ ℕ := ⟨fun m => 2 * m + η.val, fun m₁ m₂ h => by dsimp at h; omega⟩
  have hlarge_sub : Slarge ⊆ ((Finset.range (J + 1)).biUnion block).map emb := by
    intro n hn
    dsimp only [Slarge, S, uncertainSetParity] at hn
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨⟨hn2, hnX⟩, hpar, hdist⟩, hnM0⟩
    rw [Finset.mem_map]
    let m : ℕ := n / 2
    have hη_lt : η.val < 2 := η.isLt
    have hn_eq : 2 * m + η.val = n := by dsimp only [m]; omega
    refine ⟨m, ?_, hn_eq⟩
    rw [Finset.mem_biUnion]
    let j : ℕ := Nat.log 2 m
    have hm_pos : 0 < m := by dsimp only [m]; omega
    have hj_le : j ≤ J := Nat.log_mono_right (by dsimp only [m]; omega)
    refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp only [block]
    rw [Finset.mem_filter, Finset.mem_Ico]
    have hpow_lo : 2 ^ j ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hpow_hi : m < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    refine ⟨⟨hpow_lo, hpow_hi⟩, by dsimp only [m]; omega, ?_⟩
    rw [← distToInt_approxThreshold_parity, hn_eq]
    have h2j_le_n : ((2 * 2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * 2 ^ j ≤ n)
    have hmono : (n : ℝ) ^ (-γ) ≤ ((2 * 2 ^ j : ℕ) : ℝ) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < 2 * 2 ^ j)) h2j_le_n (by linarith)
    exact le_trans hdist (mul_le_mul_of_nonneg_left hmono (le_of_lt hC))
  -- Sum dyadic geometric series `∑_{j=0}^J q^j ≤ (q / (q - 1)) * q^J ≤ (q / (q - 1)) * X^(1 - γ)`.
  have hlarge_card : (Slarge.card : ℝ) ≤ Cblk * (q / (q - 1)) * (X : ℝ) ^ (1 - γ) := by
    have h1 : Slarge.card ≤ ∑ j ∈ Finset.range (J + 1), (block j).card := by
      calc Slarge.card
          ≤ (((Finset.range (J + 1)).biUnion block).map emb).card := Finset.card_le_card hlarge_sub
        _ = ((Finset.range (J + 1)).biUnion block).card := Finset.card_map emb
        _ ≤ ∑ j ∈ Finset.range (J + 1), (block j).card := Finset.card_biUnion_le
    have h1_r : (Slarge.card : ℝ) ≤ ∑ j ∈ Finset.range (J + 1), ((block j).card : ℝ) := by
      exact_mod_cast h1
    have h2 :
        (∑ j ∈ Finset.range (J + 1), ((block j).card : ℝ)) ≤
          ∑ j ∈ Finset.range (J + 1), Cblk * q ^ j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hqpow : ((2 ^ j : ℕ) : ℝ) ^ (1 - γ) = q ^ j := by
        dsimp only [q]
        push_cast
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
            mul_comm (j : ℝ) (1 - γ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [← hqpow]
      exact hblock_bound j
    rw [← Finset.mul_sum, geom_sum_eq (ne_of_gt hq_gt1)] at h2
    have hgeom_le : (q ^ (J + 1) - 1) / (q - 1) ≤ (q / (q - 1)) * q ^ J := by
      rw [pow_succ']
      have hq1_pos : 0 < q - 1 := by linarith
      rw [div_le_iff₀ hq1_pos]
      have hrew : q / (q - 1) * q ^ J * (q - 1) = q * q ^ J := by field_simp
      linarith
    have hqJ_le : q ^ J ≤ (X : ℝ) ^ (1 - γ) := by
      have hqpow : q ^ J = ((2 ^ J : ℕ) : ℝ) ^ (1 - γ) := by
        dsimp only [q]
        push_cast
        rw [← Real.rpow_natCast (2 : ℝ) J, ← Real.rpow_mul (by norm_num),
            mul_comm (J : ℝ) (1 - γ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [hqpow]
      exact Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)) (le_of_lt h1γ_pos)
    have h3 : Cblk * ((q ^ (J + 1) - 1) / (q - 1)) ≤ Cblk * ((q / (q - 1)) * (X : ℝ) ^ (1 - γ)) := by
      refine mul_le_mul_of_nonneg_left (le_trans hgeom_le ?_) (le_of_lt hCblk_pos)
      exact mul_le_mul_of_nonneg_left hqJ_le (by positivity)
    linarith
  have hX_rpow_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - γ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (le_of_lt h1γ_pos)
  have hsplit_r : (S.card : ℝ) ≤ (Ssmall.card : ℝ) + (Slarge.card : ℝ) := by exact_mod_cast hsplit
  have hsmall_r : (Ssmall.card : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hsmall_card
  dsimp only [cHi]
  nlinarith

/-- Combined both-parity crossing-pigeonhole tightness: `Θ(X^{1 - γ})` tightness
(`cLo X^{1 - γ} ≤ |𝒰_η(X)| ≤ cHi X^{1 - γ}` for all `X ≥ X₀`, some `cLo, cHi > 0`) on BOTH parity
classes `η ∈ {0, 1}` for `h̃ = approxThreshold α R`, whenever `α > 0`, `C > 0`, `0 < γ < 1/2`, and
`R` has derivative `R'` on `[t₀, ∞)` for some `t₀ > 0` with `√t R'(t) → 0`; no Diophantine hypothesis on `α`. -/
theorem crossing_pigeonhole_tightness_both_parities
    {α γ C : ℝ} {R R' : ℝ → ℝ}
    (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hC : 0 < C)
    (hR_deriv : ∃ t₀ : ℝ, 0 < t₀ ∧ (∀ t ≥ t₀, HasDerivAt R (R' t) t) ∧
      Filter.Tendsto (fun t : ℝ => Real.sqrt t * R' t) Filter.atTop (nhds 0)) :
    ∃ (cLo cHi : ℝ) (X₀ : ℕ), 0 < cLo ∧ 0 < cHi ∧
      ∀ (η : Fin 2) (X : ℕ), X₀ ≤ X →
        cLo * (X : ℝ) ^ (1 - γ) ≤ ((uncertainSetParity (approxThreshold α R) C γ η X).card : ℝ) ∧
        ((uncertainSetParity (approxThreshold α R) C γ η X).card : ℝ) ≤ cHi * (X : ℝ) ^ (1 - γ) := by
  rcases uncertainSetParity_card_lower hα hγ0 hγ1 hC hR_deriv with ⟨cLo, X₁, hcLo, hlo⟩
  rcases uncertainSetParity_card_upper hα hγ0 hγ1 hC hR_deriv with ⟨cHi, X₂, hcHi, hhi⟩
  exact ⟨cLo, cHi, max X₁ X₂, hcLo, hcHi, fun η X hX =>
    ⟨hlo η X (le_trans (le_max_left _ _) hX), hhi η X (le_trans (le_max_right _ _) hX)⟩⟩

/-- Total uncertain set crossing-pigeonhole tightness: `|𝒰(X)| = Θ(X^{1 - γ})`
for `h̃ = approxThreshold α R`, under the hypotheses of `crossing_pigeonhole_tightness_both_parities`
(`α > 0`, `C > 0`, `0 < γ < 1/2`, `R` has derivative `R'` on `[t₀, ∞)` for some `t₀ > 0`,
`√t R'(t) → 0`). -/
theorem crossing_pigeonhole_tightness_total
    {α γ C : ℝ} {R R' : ℝ → ℝ}
    (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hC : 0 < C)
    (hR_deriv : ∃ t₀ : ℝ, 0 < t₀ ∧ (∀ t ≥ t₀, HasDerivAt R (R' t) t) ∧
      Filter.Tendsto (fun t : ℝ => Real.sqrt t * R' t) Filter.atTop (nhds 0)) :
    ∃ (cLo cHi : ℝ) (X₀ : ℕ), 0 < cLo ∧ 0 < cHi ∧
      ∀ X : ℕ, X₀ ≤ X →
        cLo * (X : ℝ) ^ (1 - γ) ≤ ((uncertainSet (approxThreshold α R) C γ X).card : ℝ) ∧
        ((uncertainSet (approxThreshold α R) C γ X).card : ℝ) ≤ cHi * (X : ℝ) ^ (1 - γ) := by
  rcases crossing_pigeonhole_tightness_both_parities hα hγ0 hγ1 hC hR_deriv with
    ⟨cLo, cHi, X₀, hcLo, hcHi, hboth⟩
  refine ⟨2 * cLo, 2 * cHi, X₀, by linarith, by linarith, fun X hX => ?_⟩
  have hunion :
      uncertainSet (approxThreshold α R) C γ X =
        uncertainSetParity (approxThreshold α R) C γ 0 X ∪
          uncertainSetParity (approxThreshold α R) C γ 1 X := by
    ext n
    unfold uncertainSet uncertainSetParity
    simp only [Finset.mem_union, Finset.mem_filter, Fin.val_zero, Fin.val_one]
    constructor
    · rintro ⟨hI, hd⟩
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · exact Or.inl ⟨hI, h0, hd⟩
      · exact Or.inr ⟨hI, h1, hd⟩
    · rintro (⟨hI, _, hd⟩ | ⟨hI, _, hd⟩) <;> exact ⟨hI, hd⟩
  have hdisj :
      Disjoint (uncertainSetParity (approxThreshold α R) C γ 0 X)
        (uncertainSetParity (approxThreshold α R) C γ 1 X) := by
    rw [Finset.disjoint_left]
    intro n h0 h1
    unfold uncertainSetParity at h0 h1
    rw [Finset.mem_filter] at h0 h1
    simp only [Fin.val_zero, Fin.val_one] at h0 h1
    omega
  have hcard :
      ((uncertainSet (approxThreshold α R) C γ X).card : ℝ) =
        ((uncertainSetParity (approxThreshold α R) C γ 0 X).card : ℝ) +
          ((uncertainSetParity (approxThreshold α R) C γ 1 X).card : ℝ) := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have h0 := hboth 0 X hX
  have h1 := hboth 1 X hX
  rw [hcard]
  exact ⟨by linarith, by linarith⟩

lemma eltonThreeTerm_eq_approxThreshold (α c₁ : ℝ) (n : ℕ) :
    eltonThreeTerm α c₁ n =
      approxThreshold α (fun t => (c₁ / 2) * t ^ (-(1 / 4 : ℝ))) n := by
  unfold eltonThreeTerm approxThreshold
  ring

/-- Crossing-pigeonhole corollary (Elton `γ = 7 / 24`, `1 - γ = 17 / 24` instantiation):
For every `α > 0`, `c₁ : ℝ`, and `C > 0`, BOTH parity classes and the total Elton uncertain set
satisfy unconditional `Θ(X^{17/24})` tightness without any Diophantine hypothesis on `α`. -/
theorem crossing_pigeonhole_elton_17_24
    {α c₁ C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    (∃ (cLo cHi : ℝ) (X₀ : ℕ), 0 < cLo ∧ 0 < cHi ∧
      ∀ (η : Fin 2) (X : ℕ), X₀ ≤ X →
        cLo * (X : ℝ) ^ (17 / 24 : ℝ) ≤ ((uncertainSetParity (eltonThreeTerm α c₁) C (7 / 24) η X).card : ℝ) ∧
        ((uncertainSetParity (eltonThreeTerm α c₁) C (7 / 24) η X).card : ℝ) ≤ cHi * (X : ℝ) ^ (17 / 24 : ℝ)) ∧
    (∃ (cLo cHi : ℝ) (X₀ : ℕ), 0 < cLo ∧ 0 < cHi ∧
      ∀ X : ℕ, X₀ ≤ X →
        cLo * (X : ℝ) ^ (17 / 24 : ℝ) ≤ ((uncertainSet (eltonThreeTerm α c₁) C (7 / 24) X).card : ℝ) ∧
        ((uncertainSet (eltonThreeTerm α c₁) C (7 / 24) X).card : ℝ) ≤ cHi * (X : ℝ) ^ (17 / 24 : ℝ)) := by
  let R : ℝ → ℝ := fun t => (c₁ / 2) * t ^ (-(1 / 4 : ℝ))
  let R' : ℝ → ℝ := fun t => -(c₁ / 8) * t ^ (-(5 / 4 : ℝ))
  have hR_deriv :
      ∃ t₀ : ℝ, 0 < t₀ ∧ (∀ t ≥ t₀, HasDerivAt R (R' t) t) ∧
        Filter.Tendsto (fun t : ℝ => Real.sqrt t * R' t) Filter.atTop (nhds 0) := by
    refine ⟨1, by norm_num, fun t ht => ?_, ?_⟩
    · have ht_pos : 0 < t := by linarith
      have hd := (Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ)) (Or.inl (ne_of_gt ht_pos))).const_mul (c₁ / 2)
      convert hd using 1
      dsimp only [R']
      rw [show (-(1 / 4 : ℝ) - 1) = -(5 / 4 : ℝ) by norm_num]
      ring
    · have htend0 : Filter.Tendsto (fun t : ℝ => -(c₁ / 8) * t ^ (-(3 / 4 : ℝ))) Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := -(c₁ / 8))).mul
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4))
      refine Filter.Tendsto.congr' ?_ htend0
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [R']
      rw [Real.sqrt_eq_rpow]
      calc -(c₁ / 8) * t ^ (-(3 / 4 : ℝ))
          = -(c₁ / 8) * (t ^ (1 / 2 : ℝ) * t ^ (-(5 / 4 : ℝ))) := by
            rw [← Real.rpow_add ht]; congr 2; norm_num
        _ = t ^ (1 / 2 : ℝ) * (-(c₁ / 8) * t ^ (-(5 / 4 : ℝ))) := by ring
  have h17 : (1 : ℝ) - 7 / 24 = 17 / 24 := by norm_num
  have hfun : eltonThreeTerm α c₁ = approxThreshold α R := funext (eltonThreeTerm_eq_approxThreshold α c₁)
  rw [hfun, ← h17]
  exact ⟨crossing_pigeonhole_tightness_both_parities hα (by norm_num) (by norm_num) hC hR_deriv,
    crossing_pigeonhole_tightness_total hα (by norm_num) (by norm_num) hC hR_deriv⟩

end CrossingBarrier

/-! ## 4. Unconditional `h*(8) = 5` & Box-Certified Small-`n` Elton 3-Term Ceiling Mismatch at `n = 8` -/

/-- Unconditional in-kernel determination of the exact Chow–Robbins stopping threshold at `n = 8`:
`contVal 5 3 < 5/8`, `4/8 < contVal 4 4`, full `STOP`/`TOSS` classification across all `0 ≤ h ≤ 8`,
and `IsLeast {h ≤ 8 | contAt h 8 ≤ h / 8} 5`. -/
theorem optimal_threshold_n8_eq_5 :
    contVal 5 3 < (5 : ℝ) / 8 ∧
      (4 : ℝ) / 8 < contVal 4 4 ∧
      (∀ h : ℕ, h ≤ 4 → (h : ℝ) / 8 < contAt h 8) ∧
      (∀ h : ℕ, 5 ≤ h → h ≤ 8 → contAt h 8 < (h : ℝ) / 8) ∧
      IsLeast {h : ℕ | h ≤ 8 ∧ contAt h 8 ≤ (h : ℝ) / 8} 5 := by
  have h53 : contVal 5 3 < (5 : ℝ) / 8 := contVal_five_three_lt_five_eighths
  have htoss_le4 : ∀ h : ℕ, h ≤ 4 → (h : ℝ) / 8 < contAt h 8 := fun h hh =>
    (strict_toss_of_nonpos_excess (h := h) (n := 8) (by omega) (by omega)).1
  have h44 : (4 : ℝ) / 8 < contVal 4 4 := by
    simpa [contVal] using htoss_le4 4 le_rfl
  have hstop_ge5 : ∀ h : ℕ, 5 ≤ h → h ≤ 8 → contAt h 8 < (h : ℝ) / 8 := by
    intro h h5 h8
    rcases eq_or_lt_of_le h5 with rfl | hgt5
    · simpa [contVal] using h53
    · have h4 : (4 : ℤ) ≤ 2 * (h : ℤ) - ((8 : ℕ) : ℤ) := by omega
      exact (closed_form_stop_seven_eighths (h := h) (n := 8) (by omega) h8
        (by omega) (by push_cast; nlinarith)).1
  refine ⟨h53, h44, htoss_le4, hstop_ge5, ?_⟩
  refine ⟨⟨by omega, le_of_lt (hstop_ge5 5 le_rfl (by omega))⟩, fun h hh => ?_⟩
  by_contra hlt5
  have hle4 : h ≤ 4 := by omega
  have ht := htoss_le4 h hle4
  linarith [hh.2]

/-- Box-certified small-`n` mismatch of Elton's 3-term ceiling formula at `n = 8`:
for every `(α, c₁)` in the interval
`[0.839923675692, 0.839923675693] × [0.214981299571, 0.214981299574]`,
`5 < eltonThreeTerm α c₁ 8 ≤ 6`, so `⌈eltonThreeTerm α c₁ 8⌉₊ = 6 ≠ 5 = h*(8)`. -/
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
      Nat.ceil (eltonThreeTerm α c₁ 8) ≠ 5 := by
  have hsqrt8_lo : (28284 / 10000 : ℝ) < Real.sqrt 8 := by
    have hsq : (28284 / 10000 : ℝ) ^ 2 < 8 := by norm_num
    have hrt := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by positivity)] at hrt
  have hsqrt8_hi : Real.sqrt 8 < (28285 / 10000 : ℝ) := by
    have hsq : (8 : ℝ) < (28285 / 10000 : ℝ) ^ 2 := by norm_num
    have hrt := Real.sqrt_lt_sqrt (by norm_num) hsq
    rwa [Real.sqrt_sq (by positivity)] at hrt
  have hq8_pow4 : ((8 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 = 1 / 8 := by
    rw [← Real.rpow_natCast ((8 : ℝ) ^ (-(1 / 4 : ℝ))) 4, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  have hq8_pos : 0 < (8 : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hq8_lo : (5946 / 10000 : ℝ) < (8 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    by_contra hle
    push Not at hle
    have h4 : ((8 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 ≤ (5946 / 10000 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (le_of_lt hq8_pos) hle 4
    rw [hq8_pow4] at h4
    norm_num at h4
  have hq8_hi : (8 : ℝ) ^ (-(1 / 4 : ℝ)) < (5947 / 10000 : ℝ) := by
    by_contra hge
    push Not at hge
    have h4 : (5947 / 10000 : ℝ) ^ 4 ≤ ((8 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hge 4
    rw [hq8_pow4] at h4
    norm_num at h4
  have hgt5 : 5 < eltonThreeTerm α c₁ 8 := by
    unfold eltonThreeTerm
    norm_num at hα_lo hc1_lo ⊢
    nlinarith
  have hle6 : eltonThreeTerm α c₁ 8 ≤ 6 := by
    unfold eltonThreeTerm
    norm_num at hα_hi hc1_hi ⊢
    nlinarith
  have hnat_ceil : Nat.ceil (eltonThreeTerm α c₁ 8) = 6 := by
    apply le_antisymm
    · exact Nat.ceil_le.mpr (by exact_mod_cast hle6)
    · by_contra hlt
      have hle5 : Nat.ceil (eltonThreeTerm α c₁ 8) ≤ 5 := by omega
      have hle5_r : eltonThreeTerm α c₁ 8 ≤ 5 := le_trans (Nat.le_ceil _) (by exact_mod_cast hle5)
      linarith
  have hint_ceil : Int.ceil (eltonThreeTerm α c₁ 8) = 6 := by
    apply le_antisymm
    · exact Int.ceil_le.mpr (by exact_mod_cast hle6)
    · by_contra hlt
      have hle5 : Int.ceil (eltonThreeTerm α c₁ 8) ≤ 5 := by omega
      have hle5_r : eltonThreeTerm α c₁ 8 ≤ 5 := le_trans (Int.le_ceil _) (by exact_mod_cast hle5)
      linarith
  exact ⟨hgt5, hle6, hnat_ceil, hint_ceil, by omega⟩

/-! ## 5. SWAR Bit-Packing Arithmetic Soundness Lemmas -/

lemma swarPack_lt {cnt : ℕ} {f : ℕ → ℕ} (hf : ∀ k < cnt, f k < 2 ^ swarStride) :
    swarPack cnt f < 2 ^ (cnt * swarStride) := by
  induction cnt with
  | zero => simp [swarPack]
  | succ n ih =>
      unfold swarPack
      rw [Finset.sum_range_succ]
      have hih : swarPack n f < 2 ^ (n * swarStride) := ih (fun k hk => hf k (by omega))
      have hfn : f n + 1 ≤ 2 ^ swarStride := hf n (by omega)
      have hmul : f n * 2 ^ (n * swarStride) + 2 ^ (n * swarStride) =
          (f n + 1) * 2 ^ (n * swarStride) := by ring
      have hle : (f n + 1) * 2 ^ (n * swarStride) ≤ 2 ^ swarStride * 2 ^ (n * swarStride) :=
        Nat.mul_le_mul_right _ hfn
      have hpow : 2 ^ swarStride * 2 ^ (n * swarStride) = 2 ^ ((n + 1) * swarStride) := by
        rw [← pow_add, show swarStride + n * swarStride = (n + 1) * swarStride by ring]
      change swarPack n f + f n * 2 ^ (n * swarStride) < 2 ^ ((n + 1) * swarStride)
      omega

lemma testBit_add_mul_two_pow {a b s i : ℕ} (ha : a < 2 ^ s) :
    (a + b * 2 ^ s).testBit i = if i < s then a.testBit i else b.testBit (i - s) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with his
  · obtain ⟨d, hd⟩ : ∃ d, s = i + (d + 1) := ⟨s - i - 1, by omega⟩
    have hrew : a + b * 2 ^ s = a + (b * 2 ^ d * 2) * 2 ^ i := by
      rw [hd, pow_add, pow_succ]; ring
    rw [hrew, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have hmod : (a / 2 ^ i + b * 2 ^ d * 2) % 2 = (a / 2 ^ i) % 2 := by omega
    rw [hmod]
  · obtain ⟨d, hd⟩ : ∃ d, i = s + d := ⟨i - s, by omega⟩
    have hsub : i - s = d := by omega
    rw [hsub, hd, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt ha, Nat.zero_add]

/-- Bit-level characterization of `swarPack`: bit `i` of `swarPack cnt f` equals bit `i % 96`
of slot `i / 96` when `i / 96 < cnt` (and `false` otherwise). -/
theorem swarPack_testBit {cnt : ℕ} {f : ℕ → ℕ}
    (hf : ∀ k < cnt, f k < 2 ^ swarStride) (i : ℕ) :
    (swarPack cnt f).testBit i =
      if i / swarStride < cnt then (f (i / swarStride)).testBit (i % swarStride) else false := by
  induction cnt with
  | zero => simp [swarPack]
  | succ n ih =>
      have hpack : swarPack (n + 1) f = swarPack n f + f n * 2 ^ (n * swarStride) := by
        unfold swarPack; rw [Finset.sum_range_succ]
      rw [hpack, testBit_add_mul_two_pow (swarPack_lt fun k hk => hf k (by omega))]
      have hstr : 0 < swarStride := by norm_num [swarStride]
      by_cases hlt : i < n * swarStride
      · simp only [hlt, ↓reduceIte]
        rw [ih (fun k hk => hf k (by omega))]
        have hdiv_lt : i / swarStride < n := (Nat.div_lt_iff_lt_mul hstr).mpr hlt
        simp [hdiv_lt, Nat.lt_succ_of_lt hdiv_lt]
      · simp only [hlt, ↓reduceIte]
        have hge : n * swarStride ≤ i := by omega
        by_cases hlt2 : i < (n + 1) * swarStride
        · have hdiv_eq : i / swarStride = n := by
            have h1 : n ≤ i / swarStride := (Nat.le_div_iff_mul_le hstr).mpr hge
            have h2 : i / swarStride < n + 1 := (Nat.div_lt_iff_lt_mul hstr).mpr hlt2
            omega
          have hmod_eq : i - n * swarStride = i % swarStride := by
            have hdm := Nat.div_add_mod i swarStride
            rw [hdiv_eq] at hdm
            have hcomm : swarStride * n = n * swarStride := Nat.mul_comm _ _
            omega
          rw [hdiv_eq, hmod_eq]
          simp only [Nat.lt_succ_self n, ↓reduceIte]
        · have hdiv_ge : n + 1 ≤ i / swarStride := (Nat.le_div_iff_mul_le hstr).mpr (by omega)
          have hnot : ¬(i / swarStride < n + 1) := by omega
          simp only [hnot, ↓reduceIte]
          have hsub_ge : swarStride ≤ i - n * swarStride := by
            have : (n + 1) * swarStride ≤ i := by omega
            dsimp only [swarStride] at this ⊢; omega
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf n (by omega))
            (Nat.pow_le_pow_right (by norm_num) hsub_ge))

lemma swarPack_congr {cnt : ℕ} {f g : ℕ → ℕ} (h : ∀ k < cnt, f k = g k) :
    swarPack cnt f = swarPack cnt g := by
  unfold swarPack
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (Finset.mem_range.mp hk)]

lemma swarPack_add (cnt : ℕ) (f g : ℕ → ℕ) :
    swarPack cnt f + swarPack cnt g = swarPack cnt (fun k => f k + g k) := by
  unfold swarPack
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma swarPack_sub (cnt : ℕ) {f g : ℕ → ℕ} (hfg : ∀ k < cnt, g k ≤ f k) :
    swarPack cnt f - swarPack cnt g = swarPack cnt (fun k => f k - g k) := by
  have hadd : swarPack cnt (fun k => f k - g k) + swarPack cnt g = swarPack cnt f := by
    rw [swarPack_add]
    exact swarPack_congr fun k hk => Nat.sub_add_cancel (hfg k hk)
  omega

lemma swarPack_shiftLeft (cnt s : ℕ) (f : ℕ → ℕ) :
    (swarPack cnt f) <<< s = swarPack cnt (fun k => f k * 2 ^ s) := by
  rw [Nat.shiftLeft_eq]
  unfold swarPack
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma swarPack_and {cnt : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ k < cnt, f k < 2 ^ swarStride)
    (hg : ∀ k < cnt, g k < 2 ^ swarStride) :
    swarPack cnt f &&& swarPack cnt g = swarPack cnt (fun k => f k &&& g k) := by
  have hfg : ∀ k < cnt, (f k &&& g k) < 2 ^ swarStride := fun k hk =>
    lt_of_le_of_lt Nat.and_le_left (hf k hk)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, swarPack_testBit hf, swarPack_testBit hg, swarPack_testBit hfg]
  split_ifs
  · exact (Nat.testBit_and _ _ _).symm
  · simp

lemma swarPack_or {cnt : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ k < cnt, f k < 2 ^ swarStride)
    (hg : ∀ k < cnt, g k < 2 ^ swarStride) :
    swarPack cnt f ||| swarPack cnt g = swarPack cnt (fun k => f k ||| g k) := by
  have hfg : ∀ k < cnt, (f k ||| g k) < 2 ^ swarStride := fun k hk =>
    Nat.or_lt_two_pow (hf k hk) (hg k hk)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, swarPack_testBit hf, swarPack_testBit hg, swarPack_testBit hfg]
  split_ifs
  · exact (Nat.testBit_or _ _ _).symm
  · simp

lemma swarPack_xor {cnt : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ k < cnt, f k < 2 ^ swarStride)
    (hg : ∀ k < cnt, g k < 2 ^ swarStride) :
    swarPack cnt f ^^^ swarPack cnt g = swarPack cnt (fun k => f k ^^^ g k) := by
  have hfg : ∀ k < cnt, (f k ^^^ g k) < 2 ^ swarStride := fun k hk =>
    Nat.xor_lt_two_pow (hf k hk) (hg k hk)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, swarPack_testBit hf, swarPack_testBit hg, swarPack_testBit hfg]
  split_ifs
  · exact (Nat.testBit_xor _ _ _).symm
  · simp

lemma swarSlot_pack {cnt k : ℕ} {f : ℕ → ℕ}
    (hk : k < cnt) (hf : ∀ j < cnt, f j < 2 ^ swarValBits) :
    swarSlot (swarPack cnt f) k = f k := by
  have h66_96 : swarValBits < swarStride := by norm_num [swarValBits, swarStride]
  have hf96 : ∀ j < cnt, f j < 2 ^ swarStride := fun j hj =>
    lt_trans (hf j hj) (Nat.pow_lt_pow_right (by norm_num) h66_96)
  unfold swarSlot swarSlotMask
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, swarPack_testBit hf96]
  by_cases hi : i < swarValBits
  · have hi96 : i < swarStride := lt_trans hi h66_96
    have hdiv : (k * swarStride + i) / swarStride = k := by
      have hstr : 0 < swarStride := by norm_num [swarStride]
      rw [mul_comm, Nat.mul_add_div hstr, Nat.div_eq_of_lt hi96, Nat.add_zero]
    have hmod : (k * swarStride + i) % swarStride = i := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi96]
    simp [hi, hdiv, hmod, hk]
  · have hle_i : swarValBits ≤ i := by omega
    have hfk_lt : f k < 2 ^ i := lt_of_lt_of_le (hf k hk) (Nat.pow_le_pow_right (by norm_num) hle_i)
    simp [hi, Nat.testBit_lt_two_pow hfk_lt]

/-- SWAR Soundness Theorem 1: Borrow-free bit-66 `SWAR_MAX` computes
the exact slotwise maximum across ALL `cnt` packed 96-bit slots simultaneously, whenever every lane satisfies `a k, b k < 2^66` (`k < cnt`). -/
theorem swarMax_eq_pack_max {cnt : ℕ} {a b : ℕ → ℕ}
    (ha : ∀ k < cnt, a k < 2 ^ swarValBits)
    (hb : ∀ k < cnt, b k < 2 ^ swarValBits) :
    swarMax cnt (swarPack cnt a) (swarPack cnt b) = swarPack cnt (fun k => max (a k) (b k)) := by
  have h66_lt : swarValBits < swarStride := by norm_num [swarValBits, swarStride]
  have hlt_pow : 2 ^ swarValBits < 2 ^ swarStride := Nat.pow_lt_pow_right (by norm_num) h66_lt
  have h2_66_lt : 2 * 2 ^ swarValBits < 2 ^ swarStride := by
    rw [← pow_succ']
    exact Nat.pow_lt_pow_right (by norm_num) (by norm_num [swarValBits, swarStride])
  have ha96 : ∀ k < cnt, a k < 2 ^ swarStride := fun k hk => lt_trans (ha k hk) hlt_pow
  have hb96 : ∀ k < cnt, b k < 2 ^ swarStride := fun k hk => lt_trans (hb k hk) hlt_pow
  have h1_96 : ∀ k < cnt, (1 : ℕ) < 2 ^ swarStride := fun _ _ => by
    have : (1 : ℕ) = 2 ^ 0 := rfl
    rw [this]; exact Nat.pow_lt_pow_right (by norm_num) (by norm_num [swarStride])
  have h66_96 : ∀ k < cnt, 2 ^ swarValBits < 2 ^ swarStride := fun _ _ => hlt_pow
  have hvm_96 : ∀ k < cnt, swarSlotMask < 2 ^ swarStride := fun _ _ =>
    lt_trans (Nat.sub_lt (Nat.two_pow_pos _) (by norm_num)) hlt_pow
  unfold swarMax swarOnes swarVmask
  dsimp only
  -- Step 1: `pa ||| (ones <<< 66) = swarPack cnt (fun k => a k + 2^66)`.
  have hshift_ones : swarPack cnt (fun _ => 1) <<< swarValBits = swarPack cnt (fun _ => 2 ^ swarValBits) := by
    rw [swarPack_shiftLeft]; simp only [one_mul]
  have hor_eq : swarPack cnt a ||| swarPack cnt (fun _ => 2 ^ swarValBits) =
      swarPack cnt (fun k => a k + 2 ^ swarValBits) := by
    rw [swarPack_or ha96 h66_96]
    refine swarPack_congr fun k hk => ?_
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_two_pow,
        show a k + 2 ^ swarValBits = a k + 1 * 2 ^ swarValBits by ring,
        testBit_add_mul_two_pow (ha k hk)]
    by_cases hi : i < swarValBits
    · have hne : swarValBits ≠ i := by omega
      simp [hi, hne]
    · by_cases heq : swarValBits = i
      · subst heq
        have hfa : (a k).testBit swarValBits = false := Nat.testBit_lt_two_pow (ha k hk)
        simp [hfa]
      · have hle_i : swarValBits ≤ i := by omega
        have hfa : (a k).testBit i = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (ha k hk) (Nat.pow_le_pow_right (by norm_num) hle_i))
        have hsub1 : 1 ≤ i - swarValBits := by omega
        have h1f : (1 : ℕ).testBit (i - swarValBits) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by norm_num) hsub1))
        simp [hi, heq, hfa, h1f]
  rw [hshift_ones, hor_eq]
  -- Step 2: Borrow-free subtraction `diff = swarPack cnt (fun k => a k + 2^66 - b k)`.
  have hsub_eq : swarPack cnt (fun k => a k + 2 ^ swarValBits) - swarPack cnt b =
      swarPack cnt (fun k => a k + 2 ^ swarValBits - b k) :=
    swarPack_sub cnt fun k hk => le_trans (le_of_lt (hb k hk)) (Nat.le_add_left _ _)
  rw [hsub_eq]
  have hdiff96 : ∀ k < cnt, a k + 2 ^ swarValBits - b k < 2 ^ swarStride := fun k hk => by
    have ha_lt := ha k hk
    omega
  -- Step 3: `geBits = (diff >>> 66) &&& ones = swarPack cnt (fun k => if b k ≤ a k then 1 else 0)`.
  let g : ℕ → ℕ := fun k => if b k ≤ a k then 1 else 0
  have hg96 : ∀ k < cnt, g k < 2 ^ swarStride := fun k hk => by
    dsimp only [g]; split_ifs
    · exact h1_96 k hk
    · exact Nat.two_pow_pos _
  have hge_eq :
      (swarPack cnt (fun k => a k + 2 ^ swarValBits - b k) >>> swarValBits) &&&
          swarPack cnt (fun _ => 1) = swarPack cnt g := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, swarPack_testBit hdiff96,
        swarPack_testBit h1_96, swarPack_testBit hg96]
    by_cases hdiv : i / swarStride < cnt
    · simp only [hdiv, ↓reduceIte]
      by_cases hmod : i % swarStride = 0
      · have hbit1 : (1 : ℕ).testBit (i % swarStride) = true := by rw [hmod]; rfl
        have hdiv2 : (swarValBits + i) / swarStride = i / swarStride := by
          dsimp only [swarValBits, swarStride] at hmod ⊢; omega
        have hmod2 : (swarValBits + i) % swarStride = swarValBits := by
          dsimp only [swarValBits, swarStride] at hmod ⊢; omega
        rw [hdiv2, hmod2, hbit1, Bool.and_true, hmod]
        simp only [hdiv, ↓reduceIte]
        set k := i / swarStride
        have hba_bit : (a k + 2 ^ swarValBits - b k).testBit swarValBits = decide (b k ≤ a k) := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have ha_lt := ha k hdiv
          have hb_lt := hb k hdiv
          by_cases hle : b k ≤ a k
          · have hq : (a k + 2 ^ swarValBits - b k) / 2 ^ swarValBits = 1 := by
              have h1 : 2 ^ swarValBits ≤ a k + 2 ^ swarValBits - b k := by omega
              have h2 : a k + 2 ^ swarValBits - b k < 2 * 2 ^ swarValBits := by omega
              exact Nat.div_eq_of_lt_le h1 h2
            simp [hq, hle]
          · have hlt_v : a k + 2 ^ swarValBits - b k < 2 ^ swarValBits := by omega
            simp [Nat.div_eq_of_lt hlt_v, hle]
        rw [hba_bit]
        dsimp only [g]
        split_ifs with h <;> simp [h]
      · have hmod1 : 1 ≤ i % swarStride := by omega
        have hbit0 : (1 : ℕ).testBit (i % swarStride) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by norm_num) hmod1))
        have hbitg : (g (i / swarStride)).testBit (i % swarStride) = false := by
          dsimp only [g]
          split_ifs
          · exact hbit0
          · simp
        rw [hbit0, hbitg, Bool.and_false]
    · simp [hdiv]
  rw [hge_eq]
  -- Step 4: `sel = (geBits <<< 66) - geBits = swarPack cnt (fun k => if b k ≤ a k then 2^66 - 1 else 0)`.
  let selFn : ℕ → ℕ := fun k => if b k ≤ a k then swarSlotMask else 0
  have hsel96 : ∀ k < cnt, selFn k < 2 ^ swarStride := fun k hk => by
    dsimp only [selFn]; split_ifs
    · exact hvm_96 k hk
    · exact Nat.two_pow_pos _
  have hsel_eq : (swarPack cnt g <<< swarValBits) - swarPack cnt g = swarPack cnt selFn := by
    rw [swarPack_shiftLeft, swarPack_sub cnt (fun k _ => Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))]
    refine swarPack_congr fun k _ => ?_
    dsimp only [g, selFn, swarSlotMask]
    split_ifs <;> simp
  rw [hsel_eq]
  -- Step 5: `(pa &&& sel) ||| (pb &&& (vmask ^^^ sel)) = swarPack cnt (fun k => max (a k) (b k))`.
  rw [swarPack_and ha96 hsel96, swarPack_xor hvm_96 hsel96]
  have hcomp96 : ∀ k < cnt, (swarSlotMask ^^^ selFn k) < 2 ^ swarStride := fun k hk =>
    Nat.xor_lt_two_pow (hvm_96 k hk) (hsel96 k hk)
  rw [swarPack_and hb96 hcomp96]
  have hand1_96 : ∀ k < cnt, (a k &&& selFn k) < 2 ^ swarStride := fun k hk =>
    lt_of_le_of_lt Nat.and_le_left (ha96 k hk)
  have hand2_96 : ∀ k < cnt, (b k &&& (swarSlotMask ^^^ selFn k)) < 2 ^ swarStride := fun k hk =>
    lt_of_le_of_lt Nat.and_le_left (hb96 k hk)
  rw [swarPack_or hand1_96 hand2_96]
  refine swarPack_congr fun k hk => ?_
  dsimp only [selFn]
  have ha_mask : a k &&& swarSlotMask = a k := by
    unfold swarSlotMask
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (ha k hk)]
  have hb_mask : b k &&& swarSlotMask = b k := by
    unfold swarSlotMask
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hb k hk)]
  split_ifs with hle
  · rw [Nat.xor_self, Nat.and_zero, Nat.or_zero, ha_mask, max_eq_left hle]
  · rw [Nat.and_zero, Nat.zero_or, Nat.xor_zero, hb_mask, max_eq_right (le_of_not_ge hle)]

/-- Slotwise corollary of `swarMax_eq_pack_max`: extracting slot `k < cnt` returns `max (a k) (b k)`, whenever every lane satisfies `a j, b j < 2^66` (`j < cnt`). -/
theorem swarMax_slot_eq {cnt k : ℕ} {a b : ℕ → ℕ}
    (hk : k < cnt)
    (ha : ∀ j < cnt, a j < 2 ^ swarValBits)
    (hb : ∀ j < cnt, b j < 2 ^ swarValBits) :
    swarSlot (swarMax cnt (swarPack cnt a) (swarPack cnt b)) k = max (a k) (b k) := by
  rw [swarMax_eq_pack_max ha hb]
  exact swarSlot_pack hk (fun j hj => max_lt (ha j hj) (hb j hj))

/-- Single-slot bit-0 clearing identity: `x &&& (2^96 - 2) = 2 * (x / 2)` for `x < 2^96`. -/
lemma and_keepMask_slot {x : ℕ} (hx : x < 2 ^ swarStride) :
    x &&& (2 ^ swarStride - 2) = 2 * (x / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hmask : (2 ^ swarStride - 2).testBit i = (decide (0 < i) && decide (i < swarStride)) := by
    have heq : 2 ^ swarStride - 2 = (2 ^ (swarStride - 1) - 1) <<< 1 := by
      rw [Nat.shiftLeft_eq, pow_one, Nat.sub_mul, one_mul, ← pow_succ,
          show swarStride - 1 + 1 = swarStride by norm_num [swarStride]]
    rw [heq, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ j =>
        simp only [Nat.succ_pos, decide_true, Bool.true_and, Nat.succ_le_succ_iff, Nat.zero_le,
          Nat.add_sub_cancel]
        rw [Nat.testBit_two_pow_sub_one]
        have hiff : j < swarStride - 1 ↔ j + 1 < swarStride := by dsimp only [swarStride]; omega
        simp [hiff]
  rw [hmask]
  cases i with
  | zero =>
      simp [Nat.testBit_eq_decide_div_mod_eq]
  | succ j =>
      have h2mul : (2 * (x / 2)).testBit (j + 1) = x.testBit (j + 1) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, pow_succ',
            Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2), Nat.div_div_eq_div_mul, mul_comm 2 (2 ^ j)]
      rw [h2mul]
      by_cases hlt : j + 1 < swarStride
      · simp [hlt]
      · have hle_j : swarStride ≤ j + 1 := by omega
        have hxf : x.testBit (j + 1) = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hle_j))
        simp [hlt, hxf]

/-- SWAR Soundness Theorem 2a: Bit-0-masked parallel floor halving
computes `⌊(u k + v k) / 2⌋` across all `cnt` slots with zero inter-slot bit-0 bleed, whenever `u k, v k ≤ 2^64` (`k < cnt`). -/
theorem swarHalveFloor_eq {cnt : ℕ} {u v : ℕ → ℕ}
    (hu : ∀ k < cnt, u k ≤ 2 ^ 64)
    (hv : ∀ k < cnt, v k ≤ 2 ^ 64) :
    (((swarPack cnt u + swarPack cnt v) &&& swarKeepMask cnt) >>> 1) =
      swarPack cnt (fun k => (u k + v k) / 2) := by
  have h2_65 : 2 ^ 64 + 2 ^ 64 < 2 ^ swarStride := by
    rw [show 2 ^ 64 + 2 ^ 64 = 2 ^ 65 by ring]
    exact Nat.pow_lt_pow_right (by norm_num) (by norm_num [swarStride])
  have huv : ∀ k < cnt, u k + v k < 2 ^ swarStride := fun k hk => by
    have h1 := hu k hk; have h2 := hv k hk; omega
  have hkm : ∀ k < cnt, 2 ^ swarStride - 2 < 2 ^ swarStride := fun _ _ =>
    Nat.sub_lt (Nat.two_pow_pos _) (by norm_num)
  unfold swarKeepMask
  rw [swarPack_add, swarPack_and huv hkm]
  have hrew : swarPack cnt (fun k => (u k + v k) &&& (2 ^ swarStride - 2)) =
      2 * swarPack cnt (fun k => (u k + v k) / 2) := by
    unfold swarPack
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only
    rw [and_keepMask_slot (huv k (Finset.mem_range.mp hk))]
    ring
  rw [hrew, Nat.shiftRight_eq_div_pow, pow_one, Nat.mul_div_right _ (by norm_num)]

/-- SWAR Soundness Theorem 2b: Bit-0-masked parallel ceiling halving
computes `⌈(u k + v k) / 2⌉ = (u k + v k + 1) / 2` across all `cnt` slots with zero bleed, whenever `u k, v k ≤ 2^64` (`k < cnt`). -/
theorem swarHalveCeil_eq {cnt : ℕ} {u v : ℕ → ℕ}
    (hu : ∀ k < cnt, u k ≤ 2 ^ 64)
    (hv : ∀ k < cnt, v k ≤ 2 ^ 64) :
    (((swarPack cnt u + swarPack cnt v + swarOnes cnt) &&& swarKeepMask cnt) >>> 1) =
      swarPack cnt (fun k => (u k + v k + 1) / 2) := by
  have h2_65 : 2 ^ 64 + 2 ^ 64 + 1 < 2 ^ swarStride := by
    have h1 : 2 ^ 64 + 2 ^ 64 + 1 < 2 ^ 66 := by
      have : 2 ^ 64 + 2 ^ 64 = 2 ^ 65 := by ring
      have : 2 ^ 66 = 2 ^ 65 + 2 ^ 65 := by ring
      have : 1 < 2 ^ 65 := by
        rw [show (1 : ℕ) = 2 ^ 0 from rfl]; exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      omega
    exact lt_trans h1 (Nat.pow_lt_pow_right (by norm_num) (by norm_num [swarStride]))
  have huv1 : ∀ k < cnt, u k + v k + 1 < 2 ^ swarStride := fun k hk => by
    have h1 := hu k hk; have h2 := hv k hk; omega
  have hkm : ∀ k < cnt, 2 ^ swarStride - 2 < 2 ^ swarStride := fun _ _ =>
    Nat.sub_lt (Nat.two_pow_pos _) (by norm_num)
  unfold swarKeepMask swarOnes
  rw [swarPack_add, swarPack_add, swarPack_and huv1 hkm]
  have hrew : swarPack cnt (fun k => (u k + v k + 1) &&& (2 ^ swarStride - 2)) =
      2 * swarPack cnt (fun k => (u k + v k + 1) / 2) := by
    unfold swarPack
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only
    rw [and_keepMask_slot (huv1 k (Finset.mem_range.mp hk))]
    ring
  rw [hrew, Nat.shiftRight_eq_div_pow, pow_one, Nat.mul_div_right _ (by norm_num)]

/-- SWAR Soundness Theorem 3: 80-bit sub-precision linear ramp
soundness for both outward upper and inward lower `2^64`-scaled payoff approximations. -/
theorem swarRamp_sound {n h₀ k : ℕ} (hn : 1 ≤ n) :
    natCeilDiv (2 ^ 64 * (h₀ + k)) n ≤
      (natCeilDiv (2 ^ 80 * h₀) n + (2 ^ 16 - 1) + k * natCeilDiv (2 ^ 80) n) / 2 ^ 16 ∧
    ((2 ^ 80 * h₀) / n + k * (2 ^ 80 / n)) / 2 ^ 16 ≤
      (2 ^ 64 * (h₀ + k)) / n := by
  have h2_80 : 2 ^ 80 = 2 ^ 16 * 2 ^ 64 := by rw [← pow_add]
  have h16_pos : 0 < 2 ^ 16 := Nat.two_pow_pos 16
  constructor
  · -- Upper ramp: `⌈2^64 (h₀ + k) / n⌉ ≤ (⌈2^80 h₀ / n⌉ + (2^16 - 1) + k ⌈2^80 / n⌉) / 2^16`.
    have hmul_b : 2 ^ 80 * h₀ ≤ natCeilDiv (2 ^ 80 * h₀) n * n := by
      unfold natCeilDiv
      have hdiv := Nat.div_add_mod (2 ^ 80 * h₀ + n - 1) n
      have hmod := Nat.mod_lt (2 ^ 80 * h₀ + n - 1) (by omega : 0 < n)
      have hcomm : n * ((2 ^ 80 * h₀ + n - 1) / n) = ((2 ^ 80 * h₀ + n - 1) / n) * n := Nat.mul_comm _ _
      omega
    have hmul_s : 2 ^ 80 ≤ natCeilDiv (2 ^ 80) n * n := by
      unfold natCeilDiv
      have hdiv := Nat.div_add_mod (2 ^ 80 + n - 1) n
      have hmod := Nat.mod_lt (2 ^ 80 + n - 1) (by omega : 0 < n)
      have hcomm : n * ((2 ^ 80 + n - 1) / n) = ((2 ^ 80 + n - 1) / n) * n := Nat.mul_comm _ _
      omega
    set R := (natCeilDiv (2 ^ 80 * h₀) n + (2 ^ 16 - 1) + k * natCeilDiv (2 ^ 80) n) / 2 ^ 16
    have hR_ge : natCeilDiv (2 ^ 80 * h₀) n + k * natCeilDiv (2 ^ 80) n ≤ R * 2 ^ 16 := by
      dsimp only [R]
      have hdiv := Nat.div_add_mod (natCeilDiv (2 ^ 80 * h₀) n + (2 ^ 16 - 1) + k * natCeilDiv (2 ^ 80) n) (2 ^ 16)
      have hmod := Nat.mod_lt (natCeilDiv (2 ^ 80 * h₀) n + (2 ^ 16 - 1) + k * natCeilDiv (2 ^ 80) n) h16_pos
      have hcomm : 2 ^ 16 * ((natCeilDiv (2 ^ 80 * h₀) n + (2 ^ 16 - 1) + k * natCeilDiv (2 ^ 80) n) / 2 ^ 16) =
          ((natCeilDiv (2 ^ 80 * h₀) n + (2 ^ 16 - 1) + k * natCeilDiv (2 ^ 80) n) / 2 ^ 16) * 2 ^ 16 :=
        Nat.mul_comm _ _
      omega
    have hsum_ge : 2 ^ 80 * (h₀ + k) ≤ R * 2 ^ 16 * n := by
      calc 2 ^ 80 * (h₀ + k)
          = 2 ^ 80 * h₀ + k * 2 ^ 80 := by ring
        _ ≤ natCeilDiv (2 ^ 80 * h₀) n * n + k * (natCeilDiv (2 ^ 80) n * n) :=
            Nat.add_le_add hmul_b (Nat.mul_le_mul_left k hmul_s)
        _ = (natCeilDiv (2 ^ 80 * h₀) n + k * natCeilDiv (2 ^ 80) n) * n := by ring
        _ ≤ (R * 2 ^ 16) * n := Nat.mul_le_mul_right n hR_ge
    have h64_ge : 2 ^ 64 * (h₀ + k) ≤ R * n := by
      have h1 : 2 ^ 16 * (2 ^ 64 * (h₀ + k)) ≤ 2 ^ 16 * (R * n) := by
        calc 2 ^ 16 * (2 ^ 64 * (h₀ + k))
            = 2 ^ 80 * (h₀ + k) := by rw [h2_80]; ring
          _ ≤ R * 2 ^ 16 * n := hsum_ge
          _ = 2 ^ 16 * (R * n) := by ring
      exact Nat.le_of_mul_le_mul_left h1 h16_pos
    unfold natCeilDiv
    have hcomm_rn : R * n = n * R := Nat.mul_comm R n
    exact (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < n)).mpr (by omega)
  · -- Lower ramp: `(⌊2^80 h₀ / n⌋ + k ⌊2^80 / n⌋) / 2^16 ≤ ⌊2^64 (h₀ + k) / n⌋`.
    have hb_le : (2 ^ 80 * h₀) / n * n ≤ 2 ^ 80 * h₀ := Nat.div_mul_le_self _ _
    have hs_le : (2 ^ 80) / n * n ≤ 2 ^ 80 := Nat.div_mul_le_self _ _
    set L := ((2 ^ 80 * h₀) / n + k * (2 ^ 80 / n)) / 2 ^ 16
    have hL_le : L * 2 ^ 16 ≤ (2 ^ 80 * h₀) / n + k * (2 ^ 80 / n) := Nat.div_mul_le_self _ _
    have hprod_le : L * 2 ^ 16 * n ≤ 2 ^ 80 * (h₀ + k) := by
      calc L * 2 ^ 16 * n
          ≤ ((2 ^ 80 * h₀) / n + k * (2 ^ 80 / n)) * n := Nat.mul_le_mul_right n hL_le
        _ = (2 ^ 80 * h₀) / n * n + k * ((2 ^ 80 / n) * n) := by ring
        _ ≤ 2 ^ 80 * h₀ + k * 2 ^ 80 := Nat.add_le_add hb_le (Nat.mul_le_mul_left k hs_le)
        _ = 2 ^ 80 * (h₀ + k) := by ring
    have h64_le : L * n ≤ 2 ^ 64 * (h₀ + k) := by
      have h1 : 2 ^ 16 * (L * n) ≤ 2 ^ 16 * (2 ^ 64 * (h₀ + k)) := by
        calc 2 ^ 16 * (L * n)
            = L * 2 ^ 16 * n := by ring
          _ ≤ 2 ^ 80 * (h₀ + k) := hprod_le
          _ = 2 ^ 16 * (2 ^ 64 * (h₀ + k)) := by rw [h2_80]; ring
      exact Nat.le_of_mul_le_mul_left h1 h16_pos
    exact (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr h64_le

/-! ## 6. Glued Terminal Envelopes & Banded Row-Update Soundness -/

/-- Exact self-similar scaling identity `uTail m S = uTailProfile (S / √m) / √m` for `m ≥ 1`. -/
lemma uTail_eq_profile {m : ℕ} (hm : 1 ≤ m) (S : ℝ) :
    uTail m S = uTailProfile (S / Real.sqrt (m : ℝ)) / Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set r : ℝ := Real.sqrt (m : ℝ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hm_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hsq : r ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
  have hrad : Real.sqrt (S ^ 2 + 5 * (m : ℝ)) = r * Real.sqrt ((S / r) ^ 2 + 5) := by
    have hr_def : r = Real.sqrt (m : ℝ) := rfl
    rw [hr_def, ← Real.sqrt_mul (le_of_lt hm_pos)]
    congr 1
    rw [div_pow, Real.sq_sqrt (le_of_lt hm_pos), mul_add, mul_div_cancel₀ _ (ne_of_gt hm_pos)]
    ring
  unfold uTail uTailProfile
  rw [hrad]
  set R : ℝ := Real.sqrt ((S / r) ^ 2 + 5)
  have hlin : r * (R + (19 / 20 : ℝ) * (S / r)) = r * R + (19 / 20 : ℝ) * S := by
    rw [mul_add, ← mul_assoc, mul_comm r (19 / 20 : ℝ), mul_assoc, mul_div_cancel₀ S hr_ne]
  rw [← hlin, ← hsq, sq]
  have hnum : (9 / 25 : ℝ) * (r * (R + (19 / 20 : ℝ) * (S / r))) =
      ((9 / 25 : ℝ) * (R + (19 / 20 : ℝ) * (S / r))) * r := by ring
  rw [hnum, mul_div_mul_right _ _ hr_ne]

/-- Extended `uTail` majorization `S / m ≤ uTail m S` for all `m ≥ 1` and `S ≤ (29/20) √m`. -/
lemma uTail_majorizes_extended {m : ℕ} {S : ℝ}
    (hm : 1 ≤ m) (hS : S ≤ (29 / 20 : ℝ) * Real.sqrt (m : ℝ)) :
    S / (m : ℝ) ≤ uTail m S := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rcases le_or_gt S 0 with hS0 | hS_pos
  · have hdiv_le : S / (m : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hS0 (le_of_lt hm_pos)
    exact le_trans hdiv_le (le_of_lt (uTail_pos hm S))
  · have hS2 : S ^ 2 ≤ (841 / 400 : ℝ) * (m : ℝ) := by
      have hsq : S ^ 2 ≤ ((29 / 20 : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt (le_of_lt hm_pos)] at hsq
      linarith
    unfold uTail
    rw [div_le_div_iff_of_pos_right hm_pos]
    suffices h180 : 329 * S ≤ 180 * Real.sqrt (S ^ 2 + 5 * (m : ℝ)) by linarith
    have hrad_nn : 0 ≤ S ^ 2 + 5 * (m : ℝ) := by positivity
    have hsq_ineq : (329 * S) ^ 2 ≤ (180 * Real.sqrt (S ^ 2 + 5 * (m : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn]
      nlinarith
    have h_rhs_nn : 0 ≤ 180 * Real.sqrt (S ^ 2 + 5 * (m : ℝ)) := by positivity
    nlinarith

/-- Elementary horizon bound `1 / √(m + 1) ≤ 1 / 100` for all `m ≥ 10000`. -/
lemma inv_sqrt_succ_le_inv_100 {m : ℕ} (hm : 10000 ≤ m) :
    1 / Real.sqrt ((m : ℝ) + 1) ≤ 1 / 100 := by
  have h100 : (100 : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := by
    rw [show (100 : ℝ) = Real.sqrt (100 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    have hm_r : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h100

/-- Every real polynomial admits an elementary uniform absolute-value bound on `[-R, R]`. -/
lemma exists_polynomial_abs_bound (p : Polynomial ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ, |z| ≤ R → |p.eval z| ≤ M := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      rcases ihp with ⟨Mp, hMp, hp⟩
      rcases ihq with ⟨Mq, hMq, hq⟩
      refine ⟨Mp + Mq, by linarith, fun z hz => ?_⟩
      rw [Polynomial.eval_add]
      exact le_trans (abs_add_le _ _) (add_le_add (hp z hz) (hq z hz))
  | monomial n a =>
      refine ⟨|a| * R ^ n, by positivity, fun z hz => ?_⟩
      rw [Polynomial.eval_monomial, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz n) (abs_nonneg a)

/-- Glued upper terminal envelope theorem (E1): atomic per-interval operator, majorization,
left-tail crossing (`[-3.3, -3.1]`), and interior comparison (`[-2, 0]`) inequalities for a
polynomial `pSup` at horizon `N₀ ≥ 10000` (in particular `N₀ = 95,001`) imply that the glued
upper envelope `gluedUpperVal pSup m h` (a discrete supermartingale before entry into the
quadratic stopping region, with the stopping region handled separately via
`closed_form_stop_quadratic`) dominates `valAt h m` for ALL `m ≥ N₀` and `h ≤ m`. -/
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
    valAt h m ≤ gluedUpperVal pSup m h := by
  -- Helper 1: Immediate-payoff majorization `(h : ℝ) / m ≤ gluedUpperVal pSup m h`.
  have hpay_le : ∀ {m h : ℕ}, N₀ ≤ m → h ≤ m → (h : ℝ) / m ≤ gluedUpperVal pSup m h := by
    intro m h hm _
    have hm10000 : 10000 ≤ m := le_trans hN₀ hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    set S : ℝ := 2 * (h : ℝ) - (m : ℝ)
    have hpay : (h : ℝ) / m = 1 / 2 + (S / (m : ℝ)) / 2 := by
      dsimp only [S]; field_simp; ring
    unfold gluedUpperVal
    dsimp only
    change (h : ℝ) / m ≤
      if 0 < S ∧ 2 * (m : ℝ) + 1 ≤ S ^ 2 then (h : ℝ) / m
      else if S ≤ -(16 / 5 : ℝ) * Real.sqrt (m : ℝ) then 1 / 2 + uTail m S / 2
      else 1 / 2 + min (polyAnsatz pSup m S) (uTail m S) / 2
    by_cases hstop : 0 < S ∧ 2 * (m : ℝ) + 1 ≤ S ^ 2
    · simp [hstop]
    · simp only [hstop, ↓reduceIte]
      have hS_le_rad : S ≤ Real.sqrt (2 * (m : ℝ) + 1) := by
        rcases le_or_gt S 0 with hS0 | hS_pos
        · exact le_trans hS0 (Real.sqrt_nonneg _)
        · have hlt : S ^ 2 < 2 * (m : ℝ) + 1 := by
            by_contra hge; push_neg at hge; exact hstop ⟨hS_pos, hge⟩
          rw [← Real.sqrt_sq (le_of_lt hS_pos)]
          exact Real.sqrt_le_sqrt (le_of_lt hlt)
      have hut : S / (m : ℝ) ≤ uTail m S := uTail_majorizes (by omega) hS_le_rad
      by_cases hlt_left : S ≤ -(16 / 5 : ℝ) * Real.sqrt (m : ℝ)
      · simp only [hlt_left, ↓reduceIte]
        rw [hpay]; linarith
      · simp only [hlt_left, ↓reduceIte]
        push_neg at hlt_left
        have hz_lo : -(33 / 10 : ℝ) ≤ S / Real.sqrt (m : ℝ) := by
          have h1 : -(16 / 5 : ℝ) < S / Real.sqrt (m : ℝ) := (lt_div_iff₀ hsm_pos).mpr hlt_left
          linarith
        have hz_hi : S / Real.sqrt (m : ℝ) ≤ 3 / 2 := by
          rw [div_le_iff₀ hsm_pos]
          have hrad_le : Real.sqrt (2 * (m : ℝ) + 1) ≤ (3 / 2 : ℝ) * Real.sqrt (m : ℝ) := by
            have hsq : Real.sqrt (2 * (m : ℝ) + 1) ^ 2 ≤ ((3 / 2 : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
              rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]
              have hm_r : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10000
              linarith
            have h1 : 0 ≤ Real.sqrt (2 * (m : ℝ) + 1) := Real.sqrt_nonneg _
            have h2 : 0 ≤ (3 / 2 : ℝ) * Real.sqrt (m : ℝ) := by positivity
            nlinarith only [hsq, h1, h2]
          exact le_trans hS_le_rad hrad_le
        have hpoly_maj : S / (m : ℝ) ≤ polyAnsatz pSup m S := by
          unfold polyAnsatz
          have hz_le := hmaj (S / Real.sqrt (m : ℝ)) ⟨hz_lo, hz_hi⟩
          have hdiv := div_le_div_of_nonneg_right hz_le (le_of_lt hsm_pos)
          have hS_rew : S / Real.sqrt (m : ℝ) / Real.sqrt (m : ℝ) = S / (m : ℝ) := by
            rw [div_div, Real.mul_self_sqrt (le_of_lt hm_pos)]
          rwa [hS_rew] at hdiv
        rw [hpay]
        have hmin : S / (m : ℝ) ≤ min (polyAnsatz pSup m S) (uTail m S) :=
          le_min hpoly_maj hut
        linarith
  -- Helper 2: Child bound by `1/2 + uTail / 2` whenever `S' ≤ (29/20) √(m + 1)`.
  have hchild_uTail : ∀ {m h' : ℕ}, N₀ ≤ m →
      2 * (h' : ℝ) - ((m + 1 : ℕ) : ℝ) ≤ (29 / 20 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) →
      gluedUpperVal pSup (m + 1) h' ≤
        1 / 2 + uTail (m + 1) (2 * (h' : ℝ) - ((m + 1 : ℕ) : ℝ)) / 2 := by
    intro m h' _hm hS'
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
    set S' : ℝ := 2 * (h' : ℝ) - ((m + 1 : ℕ) : ℝ)
    unfold gluedUpperVal
    dsimp only
    change (if 0 < S' ∧ 2 * ((m + 1 : ℕ) : ℝ) + 1 ≤ S' ^ 2 then (h' : ℝ) / ((m + 1 : ℕ) : ℝ)
      else if S' ≤ -(16 / 5 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) then 1 / 2 + uTail (m + 1) S' / 2
      else 1 / 2 + min (polyAnsatz pSup (m + 1) S') (uTail (m + 1) S') / 2) ≤
        1 / 2 + uTail (m + 1) S' / 2
    split_ifs
    · have hpay' : (h' : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / 2 + (S' / ((m + 1 : ℕ) : ℝ)) / 2 := by
        dsimp only [S']; field_simp; ring
      rw [hpay']
      have hut := uTail_majorizes_extended (by omega : 1 ≤ m + 1) hS'
      linarith
    · exact le_refl _
    · linarith [min_le_right (polyAnsatz pSup (m + 1) S') (uTail (m + 1) S')]
  -- Helper 3: Child bound by `1/2 + polyAnsatz / 2` when `-(33/10) √(m + 1) ≤ S' ≤ (3/2) √(m + 1)`.
  have hchild_poly : ∀ {m h' : ℕ}, N₀ ≤ m →
      -(33 / 10 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 * (h' : ℝ) - ((m + 1 : ℕ) : ℝ) →
      2 * (h' : ℝ) - ((m + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) →
      gluedUpperVal pSup (m + 1) h' ≤
        1 / 2 + polyAnsatz pSup (m + 1) (2 * (h' : ℝ) - ((m + 1 : ℕ) : ℝ)) / 2 := by
    intro m h' _hm hlo hhi
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
    have hsm1_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
    set S' : ℝ := 2 * (h' : ℝ) - ((m + 1 : ℕ) : ℝ)
    set z' : ℝ := S' / Real.sqrt ((m + 1 : ℕ) : ℝ)
    have hz'_lo : -(33 / 10 : ℝ) ≤ z' := (le_div_iff₀ hsm1_pos).mpr hlo
    have hz'_hi : z' ≤ 3 / 2 := (div_le_iff₀ hsm1_pos).mpr hhi
    unfold gluedUpperVal
    dsimp only
    change (if 0 < S' ∧ 2 * ((m + 1 : ℕ) : ℝ) + 1 ≤ S' ^ 2 then (h' : ℝ) / ((m + 1 : ℕ) : ℝ)
      else if S' ≤ -(16 / 5 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) then 1 / 2 + uTail (m + 1) S' / 2
      else 1 / 2 + min (polyAnsatz pSup (m + 1) S') (uTail (m + 1) S') / 2) ≤
        1 / 2 + polyAnsatz pSup (m + 1) S' / 2
    by_cases hstop : 0 < S' ∧ 2 * ((m + 1 : ℕ) : ℝ) + 1 ≤ S' ^ 2
    · rw [if_pos hstop]
      have hpay' : (h' : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / 2 + (S' / ((m + 1 : ℕ) : ℝ)) / 2 := by
        dsimp only [S']; field_simp; ring
      have hpm : S' / ((m + 1 : ℕ) : ℝ) ≤ polyAnsatz pSup (m + 1) S' := by
        unfold polyAnsatz
        have h1 := hmaj z' ⟨hz'_lo, hz'_hi⟩
        have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hsm1_pos)
        have hrew : z' / Real.sqrt ((m + 1 : ℕ) : ℝ) = S' / ((m + 1 : ℕ) : ℝ) := by
          dsimp only [z']; rw [div_div, Real.mul_self_sqrt (le_of_lt hm1_pos)]
        rwa [hrew] at hdiv
      rw [hpay']; linarith
    · simp only [hstop, ↓reduceIte]
      by_cases hlt : S' ≤ -(16 / 5 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)
      · simp only [hlt, ↓reduceIte]
        have hz'_le_31 : z' ≤ -(31 / 10 : ℝ) := by
          have h1 : z' ≤ -(16 / 5 : ℝ) := (div_le_iff₀ hsm1_pos).mpr hlt
          linarith
        have hcross := hleft z' ⟨hz'_lo, hz'_le_31⟩
        have hut_le : uTail (m + 1) S' ≤ polyAnsatz pSup (m + 1) S' := by
          rw [uTail_eq_profile (by omega : 1 ≤ m + 1) S']
          unfold polyAnsatz
          exact div_le_div_of_nonneg_right hcross (le_of_lt hsm1_pos)
        linarith
      · simp only [hlt, ↓reduceIte]
        linarith [min_le_left (polyAnsatz pSup (m + 1) S') (uTail (m + 1) S')]
  -- Helper 4: Finite-horizon induction `valHoriz k h m ≤ gluedUpperVal pSup m h`.
  have hhoriz : ∀ (k : ℕ) {m h : ℕ}, N₀ ≤ m → h ≤ m →
      valHoriz k h m ≤ gluedUpperVal pSup m h := by
    intro k
    induction k with
    | zero =>
        intro m h hm hle
        rw [valHoriz_zero]
        exact hpay_le hm hle
    | succ k ih =>
        intro m h hm hle
        have hm10000 : 10000 ≤ m := le_trans hN₀ hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
        have hsm1_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
        set S : ℝ := 2 * (h : ℝ) - (m : ℝ)
        by_cases hstop : 0 < S ∧ 2 * (m : ℝ) + 1 ≤ S ^ 2
        · -- Case 1: Quadratic stopping region `S > 0 ∧ S^2 ≥ 2m + 1`.
          have hs_pos_int : 0 < 2 * (h : ℤ) - (m : ℤ) := by
            have hcast : ((0 : ℤ) : ℝ) < ((2 * (h : ℤ) - (m : ℤ) : ℤ) : ℝ) := by
              push_cast; exact hstop.1
            exact Int.cast_lt.mp hcast
          have hs_sq_int : 2 * (m : ℤ) + 1 ≤ (2 * (h : ℤ) - (m : ℤ)) ^ 2 := by
            have hcast : ((2 * (m : ℤ) + 1 : ℤ) : ℝ) ≤ (((2 * (h : ℤ) - (m : ℤ)) ^ 2 : ℤ) : ℝ) := by
              push_cast; exact hstop.2
            exact Int.cast_le.mp hcast
          have hval_eq := (closed_form_stop_quadratic (by omega : 1 ≤ m) hle hs_pos_int hs_sq_int).2.2
          have hgu : gluedUpperVal pSup m h = (h : ℝ) / m := by
            unfold gluedUpperVal; dsimp only
            change (if 0 < S ∧ 2 * (m : ℝ) + 1 ≤ S ^ 2 then (h : ℝ) / m
              else if S ≤ -(16 / 5 : ℝ) * Real.sqrt (m : ℝ) then 1 / 2 + uTail m S / 2
              else 1 / 2 + min (polyAnsatz pSup m S) (uTail m S) / 2) = (h : ℝ) / m
            rw [if_pos hstop]
          rw [hgu, ← hval_eq]
          exact valHoriz_le_valAt (k + 1) hle
        · -- Cases 2 & 3: Outside the quadratic stopping region (`S ≤ √(2m + 1)`).
          rw [valHoriz_succ]
          refine max_le (hpay_le hm hle) ?_
          have hih1 := ih (Nat.le_succ_of_le hm) (Nat.add_le_add_right hle 1)
          have hih0 := ih (Nat.le_succ_of_le hm) (Nat.le_succ_of_le hle)
          have hS_le_rad : S ≤ Real.sqrt (2 * (m : ℝ) + 1) := by
            rcases le_or_gt S 0 with hS0 | hS_pos
            · exact le_trans hS0 (Real.sqrt_nonneg _)
            · have hlt : S ^ 2 < 2 * (m : ℝ) + 1 := by
                by_contra hge; push_neg at hge; exact hstop ⟨hS_pos, hge⟩
              rw [← Real.sqrt_sq (le_of_lt hS_pos)]
              exact Real.sqrt_le_sqrt (le_of_lt hlt)
          have hSp_le_29 : S + 1 ≤ (29 / 20 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
            have h142 : Real.sqrt (2 * (m : ℝ) + 1) ≤ (142 / 100 : ℝ) * Real.sqrt ((m : ℝ) + 1) := by
              have hsq : Real.sqrt (2 * (m : ℝ) + 1) ^ 2 ≤
                  ((142 / 100 : ℝ) * Real.sqrt ((m : ℝ) + 1)) ^ 2 := by
                rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
                have hm_r : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10000
                linarith only [hm_r]
              have h1 : 0 ≤ Real.sqrt (2 * (m : ℝ) + 1) := Real.sqrt_nonneg _
              have h2 : 0 ≤ (142 / 100 : ℝ) * Real.sqrt ((m : ℝ) + 1) := by positivity
              nlinarith only [hsq, h1, h2]
            have h1_le : (1 : ℝ) ≤ (1 / 100 : ℝ) * Real.sqrt ((m : ℝ) + 1) := by
              have hinv := inv_sqrt_succ_le_inv_100 hm10000
              have hsm1' : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
              have h100 : (100 : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := by
                rw [div_le_div_iff₀ hsm1' (by norm_num : (0 : ℝ) < 100)] at hinv
                linarith
              linarith
            have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
            rw [hcast]
            linarith
          have hS1_eq : 2 * ((h + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = S + 1 := by
            dsimp only [S]; push_cast; ring
          have hS0_eq : 2 * (h : ℝ) - ((m + 1 : ℕ) : ℝ) = S - 1 := by
            dsimp only [S]; push_cast; ring
          have hcu1 : gluedUpperVal pSup (m + 1) (h + 1) ≤ 1 / 2 + uTail (m + 1) (S + 1) / 2 := by
            have := hchild_uTail hm (by rw [hS1_eq]; exact hSp_le_29)
            rwa [hS1_eq] at this
          have hcu0 : gluedUpperVal pSup (m + 1) h ≤ 1 / 2 + uTail (m + 1) (S - 1) / 2 := by
            have := hchild_uTail hm (by rw [hS0_eq]; linarith)
            rwa [hS0_eq] at this
          unfold gluedUpperVal
          dsimp only
          change (valHoriz k (h + 1) (m + 1) + valHoriz k h (m + 1)) / 2 ≤
            if 0 < S ∧ 2 * (m : ℝ) + 1 ≤ S ^ 2 then (h : ℝ) / m
            else if S ≤ -(16 / 5 : ℝ) * Real.sqrt (m : ℝ) then 1 / 2 + uTail m S / 2
            else 1 / 2 + min (polyAnsatz pSup m S) (uTail m S) / 2
          simp only [hstop, ↓reduceIte]
          by_cases hlt_left : S ≤ -(16 / 5 : ℝ) * Real.sqrt (m : ℝ)
          · -- Case 2: Left-tail branch `S ≤ -3.2 √m`.
            simp only [hlt_left, ↓reduceIte]
            have hS_lt2 : S ≤ -2 * Real.sqrt (m : ℝ) := by linarith
            have hdrift := uTail_drift_left_tail (by omega : 1 ≤ m) hS_lt2
            linarith
          · -- Case 3: Interior branch `-3.2 √m < S ≤ √(2m + 1)`.
            simp only [hlt_left, ↓reduceIte]
            push_neg at hlt_left
            have hstep_le_poly :
                (gluedUpperVal pSup (m + 1) (h + 1) + gluedUpperVal pSup (m + 1) h) / 2 ≤
                  1 / 2 + polyAnsatz pSup m S / 2 := by
              have hS_lo1 : -(33 / 10 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ S - 1 := by
                have hrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
                  Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
                have h1_le : (1 : ℝ) ≤ (1 / 100 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
                  have hinv := inv_sqrt_succ_le_inv_100 hm10000
                  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
                  rw [← hcast] at hinv
                  rw [div_le_div_iff₀ hsm1_pos (by norm_num : (0 : ℝ) < 100)] at hinv
                  linarith
                linarith
              have hSp_le_32 : S + 1 ≤ (3 / 2 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
                linarith
              have hcp1 : gluedUpperVal pSup (m + 1) (h + 1) ≤
                  1 / 2 + polyAnsatz pSup (m + 1) (S + 1) / 2 := by
                have := hchild_poly hm (by rw [hS1_eq]; linarith) (by rw [hS1_eq]; exact hSp_le_32)
                rwa [hS1_eq] at this
              have hcp0 : gluedUpperVal pSup (m + 1) h ≤
                  1 / 2 + polyAnsatz pSup (m + 1) (S - 1) / 2 := by
                have := hchild_poly hm (by rw [hS0_eq]; exact hS_lo1) (by rw [hS0_eq]; linarith)
                rwa [hS0_eq] at this
              have hz_icc : S / Real.sqrt (m : ℝ) ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ) := by
                constructor
                · have h1 : -(16 / 5 : ℝ) < S / Real.sqrt (m : ℝ) := (lt_div_iff₀ hsm_pos).mpr hlt_left
                  linarith
                · rw [div_le_iff₀ hsm_pos]
                  have hsq : Real.sqrt (2 * (m : ℝ) + 1) ^ 2 ≤ ((3 / 2 : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
                    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]
                    have hm_r : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10000
                    linarith
                  have h1 : 0 ≤ Real.sqrt (2 * (m : ℝ) + 1) := Real.sqrt_nonneg _
                  have h2 : 0 ≤ (3 / 2 : ℝ) * Real.sqrt (m : ℝ) := by positivity
                  nlinarith only [hsq, h1, h2, hS_le_rad]
              have htl := taylor_lagrange_discrete_drift pSup (by omega : 1 ≤ N₀) hm
                (by norm_num) (by norm_num) hz_icc hM4 hMtime hMshift
              have htl_hi : 2 * (m : ℝ) * Real.sqrt (m : ℝ) * polyDiscreteDrift pSup m S ≤
                  (sheppPolyOp pSup).eval (S / Real.sqrt (m : ℝ)) +
                    (M4 + 3 * Mtime + 6 * Mshift) / (12 * (N₀ : ℝ)) := by
                linarith [(abs_sub_le_iff.mp htl).1]
              have hprod_le : 2 * (m : ℝ) * Real.sqrt (m : ℝ) * polyDiscreteDrift pSup m S ≤ 0 :=
                le_trans htl_hi (hL (S / Real.sqrt (m : ℝ)) hz_icc)
              have hdrift_le : polyDiscreteDrift pSup m S ≤ 0 := by
                have hfac : 0 < 2 * (m : ℝ) * Real.sqrt (m : ℝ) := by positivity
                by_contra hlt
                push_neg at hlt
                exact not_lt_of_ge hprod_le (mul_pos hfac hlt)
              unfold polyDiscreteDrift at hdrift_le
              linarith
            -- Now compare with `min (polyAnsatz pSup m S) (uTail m S)`.
            rcases le_or_gt (polyAnsatz pSup m S) (uTail m S) with hmin_p | hmin_u
            · rw [min_eq_left hmin_p]; linarith
            · rw [min_eq_right (le_of_lt hmin_u)]
              -- Since `uTail m S < polyAnsatz pSup m S`, `z = S / √m ∉ [-2, 0]` by `hmid`.
              have hnot_mid : ¬(S / Real.sqrt (m : ℝ) ∈ Set.Icc (-2 : ℝ) 0) := by
                intro hmem
                have hple : polyAnsatz pSup m S ≤ uTail m S := by
                  rw [uTail_eq_profile (by omega : 1 ≤ m) S]
                  unfold polyAnsatz
                  exact div_le_div_of_nonneg_right (hmid _ hmem) (le_of_lt hsm_pos)
                linarith
              have hcases : S ≤ -2 * Real.sqrt (m : ℝ) ∨ 0 ≤ S := by
                by_contra hboth
                push_neg at hboth
                apply hnot_mid
                exact ⟨le_of_lt ((lt_div_iff₀ hsm_pos).mpr hboth.1),
                  le_of_lt ((div_lt_iff₀ hsm_pos).mpr (by linarith [hboth.2]))⟩
              rcases hcases with hleft2 | hnonneg
              · have hdrift := uTail_drift_left_tail (by omega : 1 ≤ m) hleft2
                linarith
              · have hdrift := uTail_drift_nonneg (by omega : 1 ≤ m) hnonneg
                linarith
  exact le_of_tendsto' (tendsto_valHoriz hle) (fun k => hhoriz k hm hle)

/-- Glued lower terminal envelope theorem (E1): atomic per-interval subharmonicity (`[-3.1, 0.84]`),
left dead-zone non-positivity (`[-3.2, -3.0]`), and right overshoot dominance (`[0.84, 0.85]`)
for a polynomial `pSub` at horizon `N₀ ≥ 10000` (in particular `N₀ = 95,001`) imply that
`gluedLowerVal pSub m h ≤ valAt h m` for ALL `m ≥ N₀` and `h ≤ m`. -/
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
    gluedLowerVal pSub m h ≤ valAt h m := by
  -- Helper 1: Child transition `1/2 + polyAnsatz pSub (m+1) S' / 2 ≤ gluedLowerVal pSub (m+1) h'`
  -- whenever `S' / √(m + 1) ∈ [-3.2, 0.85]`.
  have hchild_sub : ∀ {m h' : ℕ}, N₀ ≤ m →
      -(16 / 5 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 * (h' : ℝ) - ((m + 1 : ℕ) : ℝ) →
      2 * (h' : ℝ) - ((m + 1 : ℕ) : ℝ) ≤ (17 / 20 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) →
      1 / 2 + polyAnsatz pSub (m + 1) (2 * (h' : ℝ) - ((m + 1 : ℕ) : ℝ)) / 2 ≤
        gluedLowerVal pSub (m + 1) h' := by
    intro m h' _ hlo hhi
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
    have hsm1_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
    set S' : ℝ := 2 * (h' : ℝ) - ((m + 1 : ℕ) : ℝ)
    set z' : ℝ := S' / Real.sqrt ((m + 1 : ℕ) : ℝ)
    have hz'_lo : -(16 / 5 : ℝ) ≤ z' := (le_div_iff₀ hsm1_pos).mpr hlo
    have hz'_hi : z' ≤ 17 / 20 := (div_le_iff₀ hsm1_pos).mpr hhi
    unfold gluedLowerVal
    dsimp only
    change 1 / 2 + polyAnsatz pSub (m + 1) S' / 2 ≤
      max (1 / 2 : ℝ)
        (max ((h' : ℝ) / ((m + 1 : ℕ) : ℝ))
          (if -(31 / 10 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) < S' ∧
              S' < (21 / 25 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) then
            1 / 2 + polyAnsatz pSub (m + 1) S' / 2
          else 1 / 2))
    by_cases hact : -(31 / 10 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) < S' ∧
        S' < (21 / 25 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)
    · rw [if_pos hact]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    · by_cases hLexit : S' ≤ -(31 / 10 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)
      · have hz'_le3 : z' ≤ -3 := by
          have h1 : z' ≤ -(31 / 10 : ℝ) := (div_le_iff₀ hsm1_pos).mpr hLexit
          linarith
        have hp_le : pSub.eval z' ≤ 0 := hleft z' ⟨hz'_lo, hz'_le3⟩
        have hans_le : polyAnsatz pSub (m + 1) S' ≤ 0 := by
          unfold polyAnsatz
          exact div_nonpos_of_nonpos_of_nonneg hp_le (le_of_lt hsm1_pos)
        exact le_trans (by linarith) (le_max_left _ _)
      · have hRexit : (21 / 25 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ S' := by
          push_neg at hLexit
          by_contra hlt; push_neg at hlt; exact hact ⟨hLexit, hlt⟩
        have hz'_ge : 21 / 25 ≤ z' := (le_div_iff₀ hsm1_pos).mpr hRexit
        have hp_le : pSub.eval z' ≤ z' := hright z' ⟨hz'_ge, hz'_hi⟩
        have hans_le : polyAnsatz pSub (m + 1) S' ≤ S' / ((m + 1 : ℕ) : ℝ) := by
          unfold polyAnsatz
          have hdiv := div_le_div_of_nonneg_right hp_le (le_of_lt hsm1_pos)
          have hrew : z' / Real.sqrt ((m + 1 : ℕ) : ℝ) = S' / ((m + 1 : ℕ) : ℝ) := by
            dsimp only [z']; rw [div_div, Real.mul_self_sqrt (le_of_lt hm1_pos)]
          rwa [hrew] at hdiv
        have hpay' : (h' : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / 2 + (S' / ((m + 1 : ℕ) : ℝ)) / 2 := by
          dsimp only [S']; field_simp; ring
        have hle_pay : 1 / 2 + polyAnsatz pSub (m + 1) S' / 2 ≤ (h' : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          rw [hpay']; linarith
        exact le_trans hle_pay (le_trans (le_max_left _ _) (le_max_right _ _))
  -- Helper 2: Uniform polynomial bound `|pSub.eval z| ≤ M` on `[-4, 4]`.
  rcases exists_polynomial_abs_bound pSub (R := (4 : ℝ)) (by norm_num) with ⟨M, hM_nn, hM_bound⟩
  -- Helper 3: `K`-step induction `gluedLowerVal pSub m h ≤ valAt h m + M / (2 √(m + K))`.
  have hK : ∀ (K : ℕ) {m h : ℕ}, N₀ ≤ m → h ≤ m →
      gluedLowerVal pSub m h ≤ valAt h m + M / (2 * Real.sqrt ((m + K : ℕ) : ℝ)) := by
    intro K
    induction K with
    | zero =>
        intro m h hm hle
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
        have hhalf : (1 / 2 : ℝ) ≤ valAt h m := half_le_valAt (by omega : 1 ≤ m) hle
        have hpay : (h : ℝ) / m ≤ valAt h m := payoff_le_valAt hle
        have herr_nn : 0 ≤ M / (2 * Real.sqrt ((m + 0 : ℕ) : ℝ)) := by positivity
        set S : ℝ := 2 * (h : ℝ) - (m : ℝ)
        unfold gluedLowerVal
        dsimp only
        refine max_le (by linarith) (max_le (by linarith) ?_)
        split_ifs with hact
        · have hz_abs : |S / Real.sqrt (m : ℝ)| ≤ 4 := by
            rw [abs_le]
            constructor
            · have h1 : -(31 / 10 : ℝ) < S / Real.sqrt (m : ℝ) := (lt_div_iff₀ hsm_pos).mpr hact.1
              linarith
            · have h2 : S / Real.sqrt (m : ℝ) < 21 / 25 := (div_lt_iff₀ hsm_pos).mpr hact.2
              linarith
          have hp_le : pSub.eval (S / Real.sqrt (m : ℝ)) ≤ M :=
            le_trans (le_abs_self _) (hM_bound _ hz_abs)
          have hans : polyAnsatz pSub m S ≤ M / Real.sqrt (m : ℝ) := by
            unfold polyAnsatz
            exact div_le_div_of_nonneg_right hp_le (le_of_lt hsm_pos)
          have hrew : M / (2 * Real.sqrt ((m + 0 : ℕ) : ℝ)) = (M / Real.sqrt (m : ℝ)) / 2 := by
            simp only [Nat.add_zero]; ring
          rw [hrew]; linarith
        · linarith
    | succ K ih =>
        intro m h hm hle
        have hm10000 : 10000 ≤ m := le_trans hN₀ hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
        have hsm1_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
        have hhalf : (1 / 2 : ℝ) ≤ valAt h m := half_le_valAt (by omega : 1 ≤ m) hle
        have hpay : (h : ℝ) / m ≤ valAt h m := payoff_le_valAt hle
        have herr_nn : 0 ≤ M / (2 * Real.sqrt ((m + (K + 1) : ℕ) : ℝ)) := by positivity
        set S : ℝ := 2 * (h : ℝ) - (m : ℝ)
        unfold gluedLowerVal
        dsimp only
        refine max_le (by linarith) (max_le (by linarith) ?_)
        split_ifs with hact
        · have hz_icc : S / Real.sqrt (m : ℝ) ∈ Set.Icc (-(31 / 10 : ℝ)) (21 / 25 : ℝ) :=
            ⟨le_of_lt ((lt_div_iff₀ hsm_pos).mpr hact.1),
             le_of_lt ((div_lt_iff₀ hsm_pos).mpr hact.2)⟩
          have htl := taylor_lagrange_discrete_drift pSub (by omega : 1 ≤ N₀) hm
            (by norm_num) (by norm_num) hz_icc hM4 hMtime hMshift
          have htl_lo : (sheppPolyOp pSub).eval (S / Real.sqrt (m : ℝ)) -
              (M4 + 3 * Mtime + 6 * Mshift) / (12 * (N₀ : ℝ)) ≤
                2 * (m : ℝ) * Real.sqrt (m : ℝ) * polyDiscreteDrift pSub m S := by
            linarith [(abs_sub_le_iff.mp htl).2]
          have hprod_ge : 0 ≤ 2 * (m : ℝ) * Real.sqrt (m : ℝ) * polyDiscreteDrift pSub m S :=
            le_trans (hL (S / Real.sqrt (m : ℝ)) hz_icc) htl_lo
          have hdrift_ge : 0 ≤ polyDiscreteDrift pSub m S := by
            have hfac : 0 < 2 * (m : ℝ) * Real.sqrt (m : ℝ) := by positivity
            by_contra hlt
            push_neg at hlt
            exact not_lt_of_ge hprod_ge (mul_neg_of_pos_of_neg hfac hlt)
          unfold polyDiscreteDrift at hdrift_ge
          have hS1_eq : 2 * ((h + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = S + 1 := by
            dsimp only [S]; push_cast; ring
          have hS0_eq : 2 * (h : ℝ) - ((m + 1 : ℕ) : ℝ) = S - 1 := by
            dsimp only [S]; push_cast; ring
          have hrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
          have h1_le : (1 : ℝ) ≤ (1 / 100 : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
            have hinv := inv_sqrt_succ_le_inv_100 hm10000
            have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
            rw [← hcast] at hinv
            rw [div_le_div_iff₀ hsm1_pos (by norm_num : (0 : ℝ) < 100)] at hinv
            linarith
          have hcs1 : 1 / 2 + polyAnsatz pSub (m + 1) (S + 1) / 2 ≤
              gluedLowerVal pSub (m + 1) (h + 1) := by
            have := hchild_sub hm (by rw [hS1_eq]; linarith [hact.1])
              (by rw [hS1_eq]; linarith [hact.2])
            rwa [hS1_eq] at this
          have hcs0 : 1 / 2 + polyAnsatz pSub (m + 1) (S - 1) / 2 ≤
              gluedLowerVal pSub (m + 1) h := by
            have := hchild_sub hm (by rw [hS0_eq]; linarith [hact.1])
              (by rw [hS0_eq]; linarith [hact.2])
            rwa [hS0_eq] at this
          have hih1 := ih (Nat.le_succ_of_le hm) (Nat.add_le_add_right hle 1)
          have hih0 := ih (Nat.le_succ_of_le hm) (Nat.le_succ_of_le hle)
          have hidx : m + 1 + K = m + (K + 1) := by omega
          rw [hidx] at hih1 hih0
          have hcont_le : contAt h m ≤ valAt h m := contAt_le_valAt hle
          unfold contAt at hcont_le
          linarith
        · linarith
  -- Pass `K → ∞` elementarily.
  by_contra hlt
  push_neg at hlt
  set ε : ℝ := gluedLowerVal pSub m h - valAt h m
  have hε_pos : 0 < ε := sub_pos.mpr hlt
  set K : ℕ := Nat.ceil ((M / ε) ^ 2) + 1
  have hbound := hK K hm hle
  have hmK_gt : (M / ε) ^ 2 < ((m + K : ℕ) : ℝ) := by
    have h1 : (M / ε) ^ 2 ≤ (Nat.ceil ((M / ε) ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((M / ε) ^ 2) : ℝ) + 1 ≤ ((m + K : ℕ) : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      dsimp only [K]; push_cast; linarith
    linarith
  have hrt_gt : M / ε < Real.sqrt ((m + K : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ M / ε)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hmK_gt
  have hrt_pos : 0 < Real.sqrt ((m + K : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m + K))
  have herr_lt : M / (2 * Real.sqrt ((m + K : ℕ) : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.sqrt ((m + K : ℕ) : ℝ))]
    have hMe : M < Real.sqrt ((m + K : ℕ) : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hrt_gt
    nlinarith only [hMe, hε_pos, hrt_pos]
  linarith

/-- Banded backward row-update soundness (E1): given valid upper/lower bounds on `[hLoPrev, hLim + 1]`
at toss `n + 1`, prepending left-edge lanes (`j < hLoPrev`) with the leftmost upper entry
`uHiPrev hLoPrev` and lower floor `1 / 2` (or trimming when `hLo ≥ hLoPrev`) preserves valid
continuation and Bellman-updated value envelopes across `[hLo, hLim]` at toss `n`, while every
state in the closed-form quadratic stopping region (`S > 0 ∧ S^2 ≥ 2 n + 1`) satisfies
`valAt h n = h / n`. -/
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
      valAt h n = (h : ℝ) / n) := by
  intro extHi extLo
  have hext : ∀ j ≤ hLim + 1, extLo j ≤ valAt j (n + 1) ∧ valAt j (n + 1) ≤ extHi j := by
    intro j hj
    dsimp only [extLo, extHi]
    split_ifs with hlt
    · constructor
      · exact half_le_valAt (by omega : 1 ≤ n + 1) (by omega : j ≤ n + 1)
      · exact le_trans (valAt_mono_heads_le (Nat.le_of_lt hlt) (by omega : hLoPrev ≤ n + 1))
          (hprev hLoPrev (le_refl _) hLoPrev_le).2
    · exact hprev j (Nat.le_of_not_lt hlt) hj
  constructor
  · intro h _ hh_hi
    have h1 := hext (h + 1) (by omega)
    have h0 := hext h (by omega)
    have hcont_lo : (extLo (h + 1) + extLo h) / 2 ≤ contAt h n := by
      unfold contAt; linarith [h1.1, h0.1]
    have hcont_hi : contAt h n ≤ (extHi (h + 1) + extHi h) / 2 := by
      unfold contAt; linarith [h1.2, h0.2]
    have hbell := valAt_bellman (by omega : h ≤ n)
    refine ⟨hcont_lo, hcont_hi, ?_, ?_⟩
    · rw [hbell]; exact max_le_max_left _ hcont_lo
    · rw [hbell]; exact max_le_max_left _ hcont_hi
  · intro h hle hs_pos hs_sq
    exact (closed_form_stop_quadratic hn hle hs_pos hs_sq).2.2

/-- Monotonicity of `uTailProfile` on `[-4, ∞)`. -/
lemma uTailProfile_mono_ge_neg4 {a b : ℝ} (ha : -4 ≤ a) (hab : a ≤ b) :
    uTailProfile a ≤ uTailProfile b := by
  have haux : ∀ x : ℝ, -4 ≤ x → -(19 / 20 : ℝ) * Real.sqrt (x ^ 2 + 5) ≤ x := by
    intro x hx
    rcases le_or_gt 0 x with hx0 | hx0
    · linarith [Real.sqrt_nonneg (x ^ 2 + 5)]
    · have hsq : (-x) ^ 2 ≤ ((19 / 20 : ℝ) * Real.sqrt (x ^ 2 + 5)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      have h1 : 0 ≤ -x := by linarith
      have h2 : 0 ≤ (19 / 20 : ℝ) * Real.sqrt (x ^ 2 + 5) := by positivity
      nlinarith
  have ha' := haux a ha
  have hb' := haux b (le_trans ha hab)
  set ra : ℝ := Real.sqrt (a ^ 2 + 5)
  set rb : ℝ := Real.sqrt (b ^ 2 + 5)
  have hra_pos : 0 < ra := Real.sqrt_pos.mpr (by positivity)
  have hrb_pos : 0 < rb := Real.sqrt_pos.mpr (by positivity)
  have hra_sq : ra ^ 2 = a ^ 2 + 5 := Real.sq_sqrt (by positivity)
  have hrb_sq : rb ^ 2 = b ^ 2 + 5 := Real.sq_sqrt (by positivity)
  have hprod : (rb - ra) * (rb + ra) = (b - a) * (b + a) := by nlinarith
  have hcomb : -(19 / 20 : ℝ) * (b - a) * (rb + ra) ≤ (rb - ra) * (rb + ra) := by
    rw [hprod]
    nlinarith
  have hsum_pos : 0 < rb + ra := by linarith
  have hdiff : -(19 / 20 : ℝ) * (b - a) ≤ rb - ra := by
    by_contra hlt
    push_neg at hlt
    have : (rb - ra) * (rb + ra) < -(19 / 20 : ℝ) * (b - a) * (rb + ra) :=
      mul_lt_mul_of_pos_right hlt hsum_pos
    linarith
  unfold uTailProfile
  change (9 / 25 : ℝ) * (ra + (19 / 20 : ℝ) * a) ≤ (9 / 25 : ℝ) * (rb + (19 / 20 : ℝ) * b)
  linarith

/-- Embed an integer coefficient list `List ℤ` into `Polynomial ℝ`. -/
noncomputable def zpolyToPoly : List ℤ → Polynomial ℝ
  | [] => 0
  | c :: cs => Polynomial.C (c : ℝ) + Polynomial.X * zpolyToPoly cs

lemma zpolyToPoly_eval (p : List ℤ) (x : ℝ) :
    (zpolyToPoly p).eval x = zpolyEval p x := by
  induction p with
  | nil => simp [zpolyToPoly, zpolyEval]
  | cons c cs ih => simp [zpolyToPoly, zpolyEval, ih]

lemma zpolyToPoly_strip (p : List ℤ) :
    zpolyToPoly (zpolyStrip p) = zpolyToPoly p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
      simp only [zpolyStrip]
      split_ifs with h
      · rcases h with ⟨rfl, hemp⟩
        have hcs : zpolyStrip cs = [] := List.isEmpty_iff.mp hemp
        have h0 : zpolyToPoly cs = 0 := by rw [← ih, hcs]; rfl
        simp [zpolyToPoly, h0]
      · simp [zpolyToPoly, ih]

lemma zpolyToPoly_addRaw (p q : List ℤ) :
    zpolyToPoly (zpolyAddRaw p q) = zpolyToPoly p + zpolyToPoly q := by
  induction p generalizing q with
  | nil => simp [zpolyAddRaw, zpolyToPoly]
  | cons a as ih =>
      cases q with
      | nil => simp [zpolyAddRaw, zpolyToPoly]
      | cons b bs =>
          simp only [zpolyAddRaw, zpolyToPoly, ih, Int.cast_add, map_add]
          ring

lemma zpolyToPoly_add (p q : List ℤ) :
    zpolyToPoly (zpolyAdd p q) = zpolyToPoly p + zpolyToPoly q := by
  unfold zpolyAdd
  rw [zpolyToPoly_strip, zpolyToPoly_addRaw]

lemma zpolyToPoly_scale (s : ℤ) (p : List ℤ) :
    zpolyToPoly (zpolyScale s p) = Polynomial.C (s : ℝ) * zpolyToPoly p := by
  induction p with
  | nil => simp [zpolyScale, zpolyToPoly]
  | cons c cs ih =>
      simp only [zpolyScale, zpolyToPoly_strip, zpolyToPoly, ih, Int.cast_mul, map_mul]
      ring

lemma zpolyToPoly_sub (p q : List ℤ) :
    zpolyToPoly (zpolySub p q) = zpolyToPoly p - zpolyToPoly q := by
  unfold zpolySub
  rw [zpolyToPoly_add, zpolyToPoly_scale]
  simp [sub_eq_add_neg]

/-- Exact derivative on `List ℤ` polynomials (`(c + X q)' = q + X q'`). -/
def zpolyDeriv : List ℤ → List ℤ
  | [] => []
  | _ :: cs => zpolyAdd cs (0 :: zpolyDeriv cs)

lemma zpolyToPoly_deriv (p : List ℤ) :
    Polynomial.derivative (zpolyToPoly p) = zpolyToPoly (zpolyDeriv p) := by
  induction p with
  | nil => simp [zpolyToPoly, zpolyDeriv]
  | cons c cs ih =>
      simp only [zpolyToPoly, zpolyDeriv, zpolyToPoly_add, Polynomial.derivative_add,
        Polynomial.derivative_C, zero_add, Polynomial.derivative_mul, Polynomial.derivative_X,
        one_mul, ih, Int.cast_zero, map_zero]

/-- Exact Shepp differential operator `L(p) = p'' - X p' - p` on `List ℤ` polynomials. -/
def zpolySheppOp (p : List ℤ) : List ℤ :=
  let p1 := zpolyDeriv p
  zpolySub (zpolySub (zpolyDeriv p1) (0 :: p1)) p

lemma sheppPolyOp_zpolyToPoly (p : List ℤ) :
    sheppPolyOp (zpolyToPoly p) = zpolyToPoly (zpolySheppOp p) := by
  unfold sheppPolyOp zpolySheppOp
  simp only [zpolyToPoly_deriv, zpolyToPoly_sub, zpolyToPoly, Int.cast_zero, map_zero, zero_add]

/-- Scale argument `x ↦ S x` on `List ℤ`: returns `(S^(deg p), q)` with `q(S x) = S^(deg p) p(x)`. -/
def zpolyScaleArgAux (S : ℤ) : List ℤ → ℤ × List ℤ
  | [] => (1, [])
  | [c] => (1, [c])
  | c :: cs =>
      let res := zpolyScaleArgAux S cs
      let pow := S * res.1
      (pow, (c * pow) :: res.2)

lemma zpolyEval_scaleArgAux (S : ℤ) (p : List ℤ) (x : ℝ) :
    zpolyEval (zpolyScaleArgAux S p).2 ((S : ℝ) * x) =
      ((zpolyScaleArgAux S p).1 : ℝ) * zpolyEval p x := by
  induction p with
  | nil => simp [zpolyScaleArgAux, zpolyEval]
  | cons c cs ih =>
      cases cs with
      | nil => simp [zpolyScaleArgAux, zpolyEval]
      | cons c' cs' =>
          change ((c * (S * (zpolyScaleArgAux S (c' :: cs')).1) : ℤ) : ℝ) +
              ((S : ℝ) * x) * zpolyEval (zpolyScaleArgAux S (c' :: cs')).2 ((S : ℝ) * x) =
            ((S * (zpolyScaleArgAux S (c' :: cs')).1 : ℤ) : ℝ) *
              ((c : ℝ) + x * zpolyEval (c' :: cs') x)
          rw [ih]
          push_cast
          ring

/-- Lower-bound accumulator for `d * zpolyEval p d` on `d ∈ [0, 1]`. -/
def zpolyMin01Tail : List ℤ → ℤ
  | [] => 0
  | c :: cs => (if c < 0 then c else 0) + zpolyMin01Tail cs

/-- Guaranteed integer lower bound for `zpolyEval p d` across all `d ∈ [0, 1]`. -/
def zpolyMin01 : List ℤ → ℤ
  | [] => 0
  | c :: cs => c + zpolyMin01Tail cs

/-- Upper-bound accumulator for `d * zpolyEval p d` on `d ∈ [0, 1]`. -/
def zpolyMax01Tail : List ℤ → ℤ
  | [] => 0
  | c :: cs => (if 0 < c then c else 0) + zpolyMax01Tail cs

/-- Guaranteed integer upper bound for `zpolyEval p d` across all `d ∈ [0, 1]`. -/
def zpolyMax01 : List ℤ → ℤ
  | [] => 0
  | c :: cs => c + zpolyMax01Tail cs

lemma zpolyMin01Tail_nonpos (p : List ℤ) : zpolyMin01Tail p ≤ 0 := by
  induction p with
  | nil => simp [zpolyMin01Tail]
  | cons c cs ih =>
      simp only [zpolyMin01Tail]
      split_ifs <;> omega

lemma zpolyMin01Tail_le (p : List ℤ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (zpolyMin01Tail p : ℝ) ≤ d * zpolyEval p d := by
  induction p with
  | nil => simp [zpolyMin01Tail, zpolyEval]
  | cons c cs ih =>
      simp only [zpolyMin01Tail, zpolyEval, Int.cast_add]
      have h1 : ((if c < 0 then c else 0 : ℤ) : ℝ) ≤ d * (c : ℝ) := by
        split_ifs with hc
        · have hcr : (c : ℝ) < 0 := by exact_mod_cast hc
          nlinarith
        · rw [Int.cast_zero]
          have hcr : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ c)
          nlinarith
      have h2 : (zpolyMin01Tail cs : ℝ) ≤ d * (d * zpolyEval cs d) := by
        have hnp : (zpolyMin01Tail cs : ℝ) ≤ 0 := by exact_mod_cast zpolyMin01Tail_nonpos cs
        have hd_mul := mul_le_mul_of_nonneg_left ih hd0
        nlinarith
      nlinarith

lemma zpolyMin01_le (p : List ℤ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (zpolyMin01 p : ℝ) ≤ zpolyEval p d := by
  cases p with
  | nil => simp [zpolyMin01, zpolyEval]
  | cons c cs =>
      simp only [zpolyMin01, zpolyEval, Int.cast_add]
      linarith [zpolyMin01Tail_le cs hd0 hd1]

lemma zpolyMax01Tail_nonneg (p : List ℤ) : 0 ≤ zpolyMax01Tail p := by
  induction p with
  | nil => simp [zpolyMax01Tail]
  | cons c cs ih =>
      simp only [zpolyMax01Tail]
      split_ifs <;> omega

lemma zpolyMax01Tail_ge (p : List ℤ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    d * zpolyEval p d ≤ (zpolyMax01Tail p : ℝ) := by
  induction p with
  | nil => simp [zpolyMax01Tail, zpolyEval]
  | cons c cs ih =>
      simp only [zpolyMax01Tail, zpolyEval, Int.cast_add]
      have h1 : d * (c : ℝ) ≤ ((if 0 < c then c else 0 : ℤ) : ℝ) := by
        split_ifs with hc
        · have hcr : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
          nlinarith
        · rw [Int.cast_zero]
          have hcr : (c : ℝ) ≤ 0 := by exact_mod_cast (by omega : c ≤ 0)
          nlinarith
      have h2 : d * (d * zpolyEval cs d) ≤ (zpolyMax01Tail cs : ℝ) := by
        have hnn : (0 : ℝ) ≤ (zpolyMax01Tail cs : ℝ) := by exact_mod_cast zpolyMax01Tail_nonneg cs
        have hd_mul := mul_le_mul_of_nonneg_left ih hd0
        nlinarith
      nlinarith

lemma zpolyMax01_ge (p : List ℤ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    zpolyEval p d ≤ (zpolyMax01 p : ℝ) := by
  cases p with
  | nil => simp [zpolyMax01, zpolyEval]
  | cons c cs =>
      simp only [zpolyMax01, zpolyEval, Int.cast_add]
      linarith [zpolyMax01Tail_ge cs hd0 hd1]

/-- `O(d)` raw multiplication `prev + (x₀ + X) * p` without intermediate stripping. -/
def zpolyMulLinRaw (x₀ prev : ℤ) : List ℤ → List ℤ
  | [] => [prev]
  | c :: cs => (x₀ * c + prev) :: zpolyMulLinRaw x₀ c cs

lemma zpolyEval_mulLinRaw (x₀ prev : ℤ) (p : List ℤ) (d : ℝ) :
    zpolyEval (zpolyMulLinRaw x₀ prev p) d = (prev : ℝ) + ((x₀ : ℝ) + d) * zpolyEval p d := by
  induction p generalizing prev with
  | nil => simp [zpolyMulLinRaw, zpolyEval]
  | cons c cs ih =>
      simp only [zpolyMulLinRaw, zpolyEval, ih, Int.cast_add, Int.cast_mul]
      ring

/-- `O(d^2)` Taylor shift `q(d) = p(x₀ + d)` with zero `zpolyStrip` overhead. -/
def zpolyShiftFast : List ℤ → ℤ → List ℤ
  | [], _ => []
  | c :: cs, x₀ => zpolyMulLinRaw x₀ c (zpolyShiftFast cs x₀)

lemma zpolyEval_shiftFast (p : List ℤ) (x₀ : ℤ) (d : ℝ) :
    zpolyEval (zpolyShiftFast p x₀) d = zpolyEval p ((x₀ : ℝ) + d) := by
  induction p with
  | nil => simp [zpolyShiftFast, zpolyEval]
  | cons c cs ih =>
      simp only [zpolyShiftFast, zpolyEval_mulLinRaw, zpolyEval, ih]

/-- Range verifier certifying `0 ≤ zpolyEval p u` on `[m, m + k + 1]` via unit shifts. -/
def zpolyMin01Range (p : List ℤ) : ℕ → ℤ → Bool
  | 0, m => decide (0 ≤ zpolyMin01 (zpolyShiftFast p m))
  | k + 1, m => decide (0 ≤ zpolyMin01 (zpolyShiftFast p m)) && zpolyMin01Range p k (m + 1)

lemma zpolyMin01Range_spec (p : List ℤ) (k : ℕ) (m : ℤ)
    (h : zpolyMin01Range p k m = true) {u : ℝ}
    (hlo : (m : ℝ) ≤ u) (hhi : u ≤ (m : ℝ) + (k : ℝ) + 1) :
    0 ≤ zpolyEval p u := by
  induction k generalizing m with
  | zero =>
      simp only [zpolyMin01Range, decide_eq_true_eq] at h
      have hd0 : 0 ≤ u - (m : ℝ) := by linarith
      have hd1 : u - (m : ℝ) ≤ 1 := by simp only [Nat.cast_zero] at hhi; linarith
      have hmin := zpolyMin01_le (zpolyShiftFast p m) hd0 hd1
      rw [zpolyEval_shiftFast] at hmin
      have hu : (m : ℝ) + (u - (m : ℝ)) = u := by ring
      rw [hu] at hmin
      have h0 : (0 : ℝ) ≤ (zpolyMin01 (zpolyShiftFast p m) : ℝ) := by exact_mod_cast h
      linarith
  | succ k ih =>
      simp only [zpolyMin01Range, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases le_or_gt u ((m : ℝ) + 1) with hle1 | hgt1
      · have hd0 : 0 ≤ u - (m : ℝ) := by linarith
        have hd1 : u - (m : ℝ) ≤ 1 := by linarith
        have hmin := zpolyMin01_le (zpolyShiftFast p m) hd0 hd1
        rw [zpolyEval_shiftFast] at hmin
        have hu : (m : ℝ) + (u - (m : ℝ)) = u := by ring
        rw [hu] at hmin
        have h0 : (0 : ℝ) ≤ (zpolyMin01 (zpolyShiftFast p m) : ℝ) := by exact_mod_cast h.1
        linarith
      · exact ih (m + 1) h.2 (by push_cast; linarith) (by push_cast at hhi ⊢; linarith)

/-- Range verifier certifying `zpolyEval p u ≤ 0` on `[m, m + k + 1]` via unit shifts. -/
def zpolyMax01Range (p : List ℤ) : ℕ → ℤ → Bool
  | 0, m => decide (zpolyMax01 (zpolyShiftFast p m) ≤ 0)
  | k + 1, m => decide (zpolyMax01 (zpolyShiftFast p m) ≤ 0) && zpolyMax01Range p k (m + 1)

lemma zpolyMax01Range_spec (p : List ℤ) (k : ℕ) (m : ℤ)
    (h : zpolyMax01Range p k m = true) {u : ℝ}
    (hlo : (m : ℝ) ≤ u) (hhi : u ≤ (m : ℝ) + (k : ℝ) + 1) :
    zpolyEval p u ≤ 0 := by
  induction k generalizing m with
  | zero =>
      simp only [zpolyMax01Range, decide_eq_true_eq] at h
      have hd0 : 0 ≤ u - (m : ℝ) := by linarith
      have hd1 : u - (m : ℝ) ≤ 1 := by simp only [Nat.cast_zero] at hhi; linarith
      have hmax := zpolyMax01_ge (zpolyShiftFast p m) hd0 hd1
      rw [zpolyEval_shiftFast] at hmax
      have hu : (m : ℝ) + (u - (m : ℝ)) = u := by ring
      rw [hu] at hmax
      have h0 : (zpolyMax01 (zpolyShiftFast p m) : ℝ) ≤ 0 := by exact_mod_cast h
      linarith
  | succ k ih =>
      simp only [zpolyMax01Range, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases le_or_gt u ((m : ℝ) + 1) with hle1 | hgt1
      · have hd0 : 0 ≤ u - (m : ℝ) := by linarith
        have hd1 : u - (m : ℝ) ≤ 1 := by linarith
        have hmax := zpolyMax01_ge (zpolyShiftFast p m) hd0 hd1
        rw [zpolyEval_shiftFast] at hmax
        have hu : (m : ℝ) + (u - (m : ℝ)) = u := by ring
        rw [hu] at hmax
        have h0 : (zpolyMax01 (zpolyShiftFast p m) : ℝ) ≤ 0 := by exact_mod_cast h.1
        linarith
      · exact ih (m + 1) h.2 (by push_cast; linarith) (by push_cast at hhi ⊢; linarith)

/-- Common integer denominator for the degree-28 witness polynomial certifying `gluedUpperVal_ge_valAt`. -/
def gluedUpperWitnessD : ℤ := 716246351207202816000000

/-- Scaled integer coefficients of `(37/100) E_14 + (1/50) E_4 + (295/1000) O_13 + 1/100`. -/
def gluedUpperWitnessZ : List ℤ :=
  [286498540482881126400000, 211292673606124830720000, 139668038485404549120000,
   70430891202041610240000, 34917009621351137280000, 14086178240408322048000,
   5819501603558522880000, 2012311177201188864000, 727437700444815360000,
   223590130800132096000, 69013320298610688000, 20326375527284736000,
   5751110024884224000, 1563567348252672000, 410793573206016000,
   104237823216844800, 25674598325376000, 6131636659814400,
   1426366573632000, 322717718937600, 71318328681600,
   15367510425600, 3241742212800, 668152627200,
   135072592200, 26726105088, 5195099700, 989855744, 185539275]

lemma gluedUpperWitness_Lp_eq : zpolySheppOp gluedUpperWitnessZ =
    [-7162463512072028160000, 0, 0, 0, 0, 0, 0, 0, -335740477128376320000,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -27715960832, -5380638975] := by
  decide +kernel

lemma gluedUpperWitness_scale4 : (zpolyScaleArgAux 4 gluedUpperWitnessZ).1 = 4 ^ 28 := by
  decide +kernel

lemma gluedUpperWitness_scale5 : (zpolyScaleArgAux 5 gluedUpperWitnessZ).1 = 5 ^ 28 := by
  decide +kernel

lemma gluedUpperWitness_scale2 : (zpolyScaleArgAux 2 gluedUpperWitnessZ).1 = 2 ^ 28 := by
  decide +kernel

lemma gluedUpperWitness_maj_ok_1 :
    zpolyMin01Range
      (zpolySub (zpolyScaleArgAux 4 gluedUpperWitnessZ).2 [0, gluedUpperWitnessD * 4 ^ 27])
      9 (-14) = true := by decide +kernel

lemma gluedUpperWitness_maj_ok_2 :
    zpolyMin01Range
      (zpolySub (zpolyScaleArgAux 4 gluedUpperWitnessZ).2 [0, gluedUpperWitnessD * 4 ^ 27])
      9 (-4) = true := by decide +kernel

lemma gluedUpperWitness_left_ok :
    zpolyMin01Range
      (zpolySub (zpolyScale 3 (zpolyScaleArgAux 5 gluedUpperWitnessZ).2)
        [gluedUpperWitnessD * 5 ^ 28])
      1 (-17) = true := by decide +kernel

lemma gluedUpperWitness_mid1_ok :
    zpolyMax01Range
      (zpolySub (zpolyScale 250 (zpolyScaleArgAux 2 gluedUpperWitnessZ).2)
        [99 * gluedUpperWitnessD * 2 ^ 28])
      1 (-4) = true := by decide +kernel

lemma gluedUpperWitness_mid2_ok :
    zpolyMax01Range
      (zpolySub (zpolyScale 2500 (zpolyScaleArgAux 2 gluedUpperWitnessZ).2)
        [1341 * gluedUpperWitnessD * 2 ^ 28])
      1 (-2) = true := by decide +kernel

/-! ## 7. SWAR `2^66 - 2` Mask Equivalence & Edge-Lane Isolation -/

/-- Single-slot 66-bit clearing identity: `x &&& (2^66 - 2) = 2 * (x / 2)` for `x < 2^66`. -/
lemma and_slotKeepMask_slot {x : ℕ} (hx : x < 2 ^ swarValBits) :
    x &&& (swarSlotMask - 1) = 2 * (x / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hmask : (swarSlotMask - 1).testBit i = (decide (0 < i) && decide (i < swarValBits)) := by
    have heq : swarSlotMask - 1 = (2 ^ (swarValBits - 1) - 1) <<< 1 := by
      unfold swarSlotMask
      rw [Nat.sub_sub, Nat.shiftLeft_eq, pow_one, Nat.sub_mul, one_mul, ← pow_succ,
          show swarValBits - 1 + 1 = swarValBits by norm_num [swarValBits]]
    rw [heq, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ j =>
        simp only [Nat.succ_pos, decide_true, Bool.true_and, Nat.succ_le_succ_iff, Nat.zero_le,
          Nat.add_sub_cancel]
        rw [Nat.testBit_two_pow_sub_one]
        have hiff : j < swarValBits - 1 ↔ j + 1 < swarValBits := by dsimp only [swarValBits]; omega
        simp [hiff]
  rw [hmask]
  cases i with
  | zero =>
      simp [Nat.testBit_eq_decide_div_mod_eq]
  | succ j =>
      have h2mul : (2 * (x / 2)).testBit (j + 1) = x.testBit (j + 1) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, pow_succ',
            Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2), Nat.div_div_eq_div_mul, mul_comm 2 (2 ^ j)]
      rw [h2mul]
      by_cases hlt : j + 1 < swarValBits
      · simp [hlt]
      · have hle_j : swarValBits ≤ j + 1 := by omega
        have hxf : x.testBit (j + 1) = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hle_j))
        simp [hlt, hxf]

/-- SWAR Soundness Theorem 4a: The implemented `2^66 - 2` per-lane clearing mask
`swarSlotKeepMask` agrees identically with the `2^96 - 2` mask `swarKeepMask` on every packed
vector whose lanes satisfy `f k < 2^66` (covering all sums `u k + v k` and `u k + v k + 1` with
`u k, v k ≤ 2^64`). -/
theorem swarSlotKeepMask_eq_keepMask_on_sums {cnt : ℕ} {f : ℕ → ℕ}
    (hf : ∀ k < cnt, f k < 2 ^ swarValBits) :
    (swarPack cnt f &&& swarSlotKeepMask cnt) = (swarPack cnt f &&& swarKeepMask cnt) := by
  have h66_96 : swarValBits < swarStride := by norm_num [swarValBits, swarStride]
  have hlt_pow : 2 ^ swarValBits < 2 ^ swarStride := Nat.pow_lt_pow_right (by norm_num) h66_96
  have hf96 : ∀ k < cnt, f k < 2 ^ swarStride := fun k hk => lt_trans (hf k hk) hlt_pow
  have hskm : ∀ k < cnt, swarSlotMask - 1 < 2 ^ swarStride := fun _ _ =>
    lt_trans (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.two_pow_pos _) (by norm_num))) hlt_pow
  have hkm : ∀ k < cnt, 2 ^ swarStride - 2 < 2 ^ swarStride := fun _ _ =>
    Nat.sub_lt (Nat.two_pow_pos _) (by norm_num)
  unfold swarSlotKeepMask swarKeepMask
  rw [swarPack_and hf96 hskm, swarPack_and hf96 hkm]
  refine swarPack_congr fun k hk => ?_
  rw [and_slotKeepMask_slot (hf k hk), and_keepMask_slot (hf96 k hk)]

/-- SWAR Soundness Theorem 4b: Parallel floor halving using the implemented `2^66 - 2` per-lane
mask `swarSlotKeepMask` computes `⌊(u k + v k) / 2⌋` across all `cnt` slots with zero bleed, whenever `u k, v k ≤ 2^64` (`k < cnt`). -/
theorem swarHalveFloor_slotMask_eq {cnt : ℕ} {u v : ℕ → ℕ}
    (hu : ∀ k < cnt, u k ≤ 2 ^ 64)
    (hv : ∀ k < cnt, v k ≤ 2 ^ 64) :
    (((swarPack cnt u + swarPack cnt v) &&& swarSlotKeepMask cnt) >>> 1) =
      swarPack cnt (fun k => (u k + v k) / 2) := by
  have h2_65 : 2 ^ 64 + 2 ^ 64 < 2 ^ swarValBits := by
    rw [show 2 ^ 64 + 2 ^ 64 = 2 ^ 65 by ring]
    exact Nat.pow_lt_pow_right (by norm_num) (by norm_num [swarValBits])
  have huv : ∀ k < cnt, u k + v k < 2 ^ swarValBits := fun k hk => by
    have h1 := hu k hk; have h2 := hv k hk; omega
  rw [swarPack_add, swarSlotKeepMask_eq_keepMask_on_sums huv, ← swarPack_add]
  exact swarHalveFloor_eq hu hv

/-- SWAR Soundness Theorem 4c: Parallel ceiling halving using the implemented `2^66 - 2` per-lane
mask `swarSlotKeepMask` computes `⌈(u k + v k) / 2⌉` across all `cnt` slots with zero bleed, whenever `u k, v k ≤ 2^64` (`k < cnt`). -/
theorem swarHalveCeil_slotMask_eq {cnt : ℕ} {u v : ℕ → ℕ}
    (hu : ∀ k < cnt, u k ≤ 2 ^ 64)
    (hv : ∀ k < cnt, v k ≤ 2 ^ 64) :
    (((swarPack cnt u + swarPack cnt v + swarOnes cnt) &&& swarSlotKeepMask cnt) >>> 1) =
      swarPack cnt (fun k => (u k + v k + 1) / 2) := by
  have h2_65 : 2 ^ 64 + 2 ^ 64 + 1 < 2 ^ swarValBits := by
    have h1 : 2 ^ 64 + 2 ^ 64 = 2 ^ 65 := by ring
    have h2 : 2 ^ swarValBits = 2 ^ 65 + 2 ^ 65 := by norm_num [swarValBits]
    have h3 : 1 < 2 ^ 65 := by
      rw [show (1 : ℕ) = 2 ^ 0 from rfl]
      exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    omega
  have huv1 : ∀ k < cnt, u k + v k + 1 < 2 ^ swarValBits := fun k hk => by
    have h1 := hu k hk; have h2 := hv k hk; omega
  unfold swarOnes
  rw [swarPack_add, swarPack_add, swarSlotKeepMask_eq_keepMask_on_sums huv1,
      ← swarPack_add, ← swarPack_add]
  exact swarHalveCeil_eq hu hv

/-- Right-shifting a packed SWAR vector by `d * swarStride` drops the lowest `d` slots cleanly. -/
lemma swarPack_shiftRight_stride {cnt : ℕ} (d : ℕ) {f : ℕ → ℕ}
    (hf : ∀ k < cnt, f k < 2 ^ swarStride) :
    (swarPack cnt f) >>> (d * swarStride) = swarPack (cnt - d) (fun k => f (k + d)) := by
  have hfd : ∀ k < cnt - d, f (k + d) < 2 ^ swarStride := fun k hk => hf (k + d) (by omega)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, swarPack_testBit hf, swarPack_testBit hfd]
  have hstr : 0 < swarStride := by norm_num [swarStride]
  have hdiv : (d * swarStride + i) / swarStride = d + i / swarStride := by
    rw [mul_comm, Nat.mul_add_div hstr]
  have hmod : (d * swarStride + i) % swarStride = i % swarStride := by
    rw [mul_comm, Nat.mul_add_mod]
  rw [hdiv, hmod]
  have hiff : d + i / swarStride < cnt ↔ i / swarStride < cnt - d := by
    generalize i / swarStride = q
    omega
  by_cases h : i / swarStride < cnt - d
  · have h1 : d + i / swarStride < cnt := hiff.mpr h
    simp only [h, h1, ↓reduceIte]
    rw [Nat.add_comm]
  · have h1 : ¬(d + i / swarStride < cnt) := fun hc => h (hiff.mp hc)
    simp [h, h1]

/-- Multiplying `swarOnes d` by a scalar `v` packs `d` identical copies of `v`. -/
lemma swarOnes_mul_eq_pack (d v : ℕ) :
    swarOnes d * v = swarPack d (fun _ => v) := by
  unfold swarOnes swarPack
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => by ring

/-- Prepending `d` copies of an edge lane `edge < 2^96` to `swarPack cnt f`. -/
lemma swarPack_prepend_edge {cnt d edge : ℕ} {f : ℕ → ℕ}
    (hf : ∀ k < cnt, f k < 2 ^ swarStride)
    (he : edge < 2 ^ swarStride) :
    ((swarPack cnt f <<< (d * swarStride)) ||| (swarOnes d * edge)) =
      swarPack (d + cnt) (fun k => if k < d then edge else f (k - d)) := by
  have hg : ∀ k < d + cnt, (if k < d then edge else f (k - d)) < 2 ^ swarStride := by
    intro k hk
    split_ifs with hlt
    · exact he
    · exact hf (k - d) (by omega)
  have hed : ∀ k < d, edge < 2 ^ swarStride := fun _ _ => he
  rw [swarOnes_mul_eq_pack]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, swarPack_testBit hed, swarPack_testBit hg]
  have hstr : 0 < swarStride := by norm_num [swarStride]
  by_cases hlt : i / swarStride < d
  · have hi_lt : i < d * swarStride := (Nat.div_lt_iff_lt_mul hstr).mp hlt
    have hnot_le : ¬(d * swarStride ≤ i) := by omega
    have hlt_dc : i / swarStride < d + cnt := by omega
    simp [hlt, hnot_le, hlt_dc]
  · have hd_le : d ≤ i / swarStride := by omega
    have hi_ge : d * swarStride ≤ i := (Nat.le_div_iff_mul_le hstr).mp hd_le
    rw [swarPack_testBit hf]
    have hba : d * swarStride ≤ swarStride * (i / swarStride) := by
      rw [mul_comm swarStride]
      exact Nat.mul_le_mul_right swarStride hd_le
    have hdecomp : i - d * swarStride = swarStride * (i / swarStride - d) + i % swarStride := by
      have hdm := Nat.div_add_mod i swarStride
      have hmul : swarStride * (i / swarStride - d) =
          swarStride * (i / swarStride) - d * swarStride := by
        rw [Nat.mul_sub_left_distrib, mul_comm swarStride d]
      omega
    have hsub_div : (i - d * swarStride) / swarStride = i / swarStride - d := by
      have hmod_lt := Nat.mod_lt i hstr
      rw [hdecomp, Nat.mul_add_div hstr, Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
    have hsub_mod : (i - d * swarStride) % swarStride = i % swarStride := by
      have hmod_lt := Nat.mod_lt i hstr
      rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
    rw [hsub_div, hsub_mod]
    have hiff : i / swarStride - d < cnt ↔ i / swarStride < d + cnt := by omega
    by_cases hc : i / swarStride < d + cnt
    · have hc' : i / swarStride - d < cnt := hiff.mpr hc
      simp [hlt, hi_ge, hc, hc']
    · have hc' : ¬(i / swarStride - d < cnt) := fun h => hc (hiff.mp h)
      simp [hlt, hi_ge, hc, hc']

/-- Zero-padding `swarPack a f` to width `b ≥ a` leaves the packed integer unchanged. -/
lemma swarPack_extend_zero {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℕ) :
    swarPack a f = swarPack b (fun k => if k < a then f k else 0) := by
  unfold swarPack
  have hsplit : b = a + (b - a) := by omega
  rw [hsplit, Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range a, (if k < a then f k else 0) * 2 ^ (k * swarStride) =
      ∑ k ∈ Finset.range a, f k * 2 ^ (k * swarStride) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [Finset.mem_range.mp hk]
  have h2 : ∑ k ∈ Finset.range (b - a),
      (if a + k < a then f (a + k) else 0) * 2 ^ ((a + k) * swarStride) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hnot : ¬(a + k < a) := by omega
    simp [hnot]
  rw [h1, h2, Nat.add_zero]

/-- Masking a wider `swarPack cnt g` (`numAct ≤ cnt`) by `swarSlotKeepMask numAct` simultaneously
clears bit 0 of lanes `0 .. numAct - 1` and zeroes out every upper lane `k ≥ numAct`. -/
lemma swarPack_and_slotKeepMask_trunc {cnt numAct : ℕ} {g : ℕ → ℕ}
    (hle : numAct ≤ cnt)
    (hg96 : ∀ k < cnt, g k < 2 ^ swarStride)
    (hg66 : ∀ k < numAct, g k < 2 ^ swarValBits) :
    (swarPack cnt g &&& swarSlotKeepMask numAct) = swarPack numAct (fun k => 2 * (g k / 2)) := by
  have h66_96 : swarValBits < swarStride := by norm_num [swarValBits, swarStride]
  have hlt_pow : 2 ^ swarValBits < 2 ^ swarStride := Nat.pow_lt_pow_right (by norm_num) h66_96
  have hskm : ∀ k < numAct, swarSlotMask - 1 < 2 ^ swarStride := fun _ _ =>
    lt_trans (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.two_pow_pos _) (by norm_num))) hlt_pow
  have h2g : ∀ k < numAct, 2 * (g k / 2) < 2 ^ swarStride := fun k hk =>
    lt_of_le_of_lt (Nat.mul_div_le (g k) 2) (hg96 k (lt_of_lt_of_le hk hle))
  unfold swarSlotKeepMask
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, swarPack_testBit hg96, swarPack_testBit hskm, swarPack_testBit h2g]
  by_cases hk : i / swarStride < numAct
  · have hk_cnt : i / swarStride < cnt := lt_of_lt_of_le hk hle
    simp only [hk, hk_cnt, ↓reduceIte]
    rw [← Nat.testBit_and, and_slotKeepMask_slot (hg66 _ hk)]
  · simp [hk]

/-- SWAR Soundness Theorem 4d: Shifted-self floor/ceil continuation halving with the `2^66 - 2`
lane mask `swarSlotKeepMask`, simultaneous upper-lane truncation beyond `numAct`, left-edge lane
prepending (`edge ≤ 2^64`), left-edge trimming, and `≤ 2^64` lane-bound preservation across
banded backward DP steps, for lanes `f k ≤ 2^64` (`k < cnt`) with `numAct + 1 ≤ cnt`. -/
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
        swarPack (cnt - d) (fun k => f (k + d))) := by
  have h66_96 : swarValBits < swarStride := by norm_num [swarValBits, swarStride]
  have hlt_pow : 2 ^ swarValBits < 2 ^ swarStride := Nat.pow_lt_pow_right (by norm_num) h66_96
  have h2_65 : 2 ^ 64 + 2 ^ 64 + 1 < 2 ^ swarValBits := by
    have h1 : 2 ^ 64 + 2 ^ 64 = 2 ^ 65 := by ring
    have h2 : 2 ^ swarValBits = 2 ^ 65 + 2 ^ 65 := by norm_num [swarValBits]
    have h3 : 1 < 2 ^ 65 := by
      rw [show (1 : ℕ) = 2 ^ 0 from rfl]
      exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    omega
  have hf66 : ∀ k < cnt, f k < 2 ^ swarValBits := fun k hk => by have := hf k hk; omega
  have hf96 : ∀ k < cnt, f k < 2 ^ swarStride := fun k hk => lt_trans (hf66 k hk) hlt_pow
  have he96 : edge < 2 ^ swarStride := lt_trans (by omega : edge < 2 ^ swarValBits) hlt_pow
  have hsh1 : swarPack cnt f >>> swarStride =
      swarPack cnt (fun k => if k < cnt - 1 then f (k + 1) else 0) := by
    have h1 := swarPack_shiftRight_stride 1 hf96
    rw [one_mul] at h1
    rw [h1, swarPack_extend_zero (by omega : cnt - 1 ≤ cnt)]
  have hones_ext : swarOnes numAct = swarPack cnt (fun k => if k < numAct then 1 else 0) := by
    unfold swarOnes
    exact swarPack_extend_zero (by omega : numAct ≤ cnt) (fun _ => 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Shifted-self floor halving with `swarSlotKeepMask numAct`.
    rw [hsh1, swarPack_add]
    set g : ℕ → ℕ := fun k => f k + if k < cnt - 1 then f (k + 1) else 0
    have hg66 : ∀ k < cnt, g k < 2 ^ swarValBits := fun k hk => by
      dsimp only [g]; split_ifs with hlt
      · have h1 := hf k hk; have h2 := hf (k + 1) (by omega); omega
      · have h1 := hf k hk; omega
    have hg96 : ∀ k < cnt, g k < 2 ^ swarStride := fun k hk => lt_trans (hg66 k hk) hlt_pow
    rw [swarPack_and_slotKeepMask_trunc (by omega : numAct ≤ cnt) hg96
        (fun k hk => hg66 k (by omega))]
    have hrew : swarPack numAct (fun k => 2 * (g k / 2)) =
        2 * swarPack numAct (fun k => (f k + f (k + 1)) / 2) := by
      unfold swarPack
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < numAct := Finset.mem_range.mp hk
      have hk1 : k < cnt - 1 := by omega
      dsimp only [g]
      simp only [hk1, ↓reduceIte]
      ring
    rw [hrew, Nat.shiftRight_eq_div_pow, pow_one, Nat.mul_div_right _ (by norm_num)]
  · -- Shifted-self ceiling halving with `swarSlotKeepMask numAct`.
    rw [hsh1, hones_ext, swarPack_add, swarPack_add]
    set g : ℕ → ℕ := fun k =>
      (f k + if k < cnt - 1 then f (k + 1) else 0) + if k < numAct then 1 else 0
    have hg66 : ∀ k < cnt, g k < 2 ^ swarValBits := fun k hk => by
      dsimp only [g]; split_ifs with hlt1 hlt2
      · have h1 := hf k hk; have h2 := hf (k + 1) (by omega); omega
      · have h1 := hf k hk; have h2 := hf (k + 1) (by omega); omega
      · have h1 := hf k hk; omega
      · have h1 := hf k hk; omega
    have hg96 : ∀ k < cnt, g k < 2 ^ swarStride := fun k hk => lt_trans (hg66 k hk) hlt_pow
    rw [swarPack_and_slotKeepMask_trunc (by omega : numAct ≤ cnt) hg96
        (fun k hk => hg66 k (by omega))]
    have hrew : swarPack numAct (fun k => 2 * (g k / 2)) =
        2 * swarPack numAct (fun k => (f k + f (k + 1) + 1) / 2) := by
      unfold swarPack
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < numAct := Finset.mem_range.mp hk
      have hk1 : k < cnt - 1 := by omega
      dsimp only [g]
      simp only [hk1, hk_lt, ↓reduceIte]
      ring
    rw [hrew, Nat.shiftRight_eq_div_pow, pow_one, Nat.mul_div_right _ (by norm_num)]
  · -- `≤ 2^64` lane-bound preservation for ceiling-halved outputs.
    intro k hk
    have h1 := hf k (by omega)
    have h2 := hf (k + 1) (by omega)
    omega
  · -- Left-edge lane prepending.
    exact swarPack_prepend_edge hf96 he96
  · -- `≤ 2^64` lane-bound preservation under left-edge prepending.
    intro k hk
    split_ifs with hlt
    · exact hedge
    · exact hf (k - d) (by omega)
  · -- Left-edge trimming.
    exact swarPack_shiftRight_stride d hf96

/-! ## 8. Barrier E1 Fixed-Pad Transfer and Higher-`n` Elton 3-Term Ceiling Evaluations -/

/-- Elementary padding transfer for Barrier E1: for every horizon `N₀ ≥ 95001`,
`1 / √(N₀ + 1) < 33 / 10000`, so the fixed rational padded domains
`[-3.3 - 33/10000, 1.5 + 33/10000]` and `[-3.1 - 33/10000, 0.85 + 33/10000]` strictly contain
the `± 1 / √(N₀ + 1)` fourth-derivative domains required by `gluedUpperVal_ge_valAt` (`C85`)
and `gluedLowerVal_le_valAt` (`C86`). -/
theorem e1_fixed_pad_33_div_10000_subset {N₀ : ℕ} (hN₀ : 95001 ≤ N₀) :
    1 / Real.sqrt ((N₀ : ℝ) + 1) < (33 : ℝ) / 10000 ∧
    Set.Icc (-(33 / 10 : ℝ) - 1 / Real.sqrt ((N₀ : ℝ) + 1))
      ((3 / 2 : ℝ) + 1 / Real.sqrt ((N₀ : ℝ) + 1)) ⊆
      Set.Icc (-(33 / 10 : ℝ) - (33 : ℝ) / 10000) ((3 / 2 : ℝ) + (33 : ℝ) / 10000) ∧
    Set.Icc (-(31 / 10 : ℝ) - 1 / Real.sqrt ((N₀ : ℝ) + 1))
      ((21 / 25 : ℝ) + 1 / Real.sqrt ((N₀ : ℝ) + 1)) ⊆
      Set.Icc (-(31 / 10 : ℝ) - (33 : ℝ) / 10000) ((17 / 20 : ℝ) + (33 : ℝ) / 10000) := by
  have hN : (95001 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have hrt_pos : 0 < Real.sqrt ((N₀ : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
  have hsq : (10000 : ℝ) ^ 2 < (33 * Real.sqrt ((N₀ : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  have h10000_lt : (10000 : ℝ) < 33 * Real.sqrt ((N₀ : ℝ) + 1) := by
    by_contra h
    have hle : 33 * Real.sqrt ((N₀ : ℝ) + 1) ≤ (10000 : ℝ) := not_lt.mp h
    have hmul : (33 * Real.sqrt ((N₀ : ℝ) + 1)) ^ 2 ≤ (10000 : ℝ) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hle hle (by positivity) (by norm_num)
    linarith
  have hpad : 1 / Real.sqrt ((N₀ : ℝ) + 1) < (33 : ℝ) / 10000 := by
    rw [div_lt_div_iff₀ hrt_pos (by norm_num)]
    linarith
  refine ⟨hpad, ?_, ?_⟩
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma eltonThreeTerm_ceil_of_radical_box
    {n k : ℕ} {α c₁ sLo sHi qLo qHi : ℝ}
    (hn : 0 < (n : ℝ))
    (hsLo : 0 ≤ sLo) (hsHi : 0 ≤ sHi) (hqLo : 0 ≤ qLo) (hqHi : 0 ≤ qHi)
    (hα_lo : (839923675692 / 10 ^ 12 : ℝ) ≤ α)
    (hα_hi : α ≤ (839923675693 / 10 ^ 12 : ℝ))
    (hc1_lo : (214981299571 / 10 ^ 12 : ℝ) ≤ c₁)
    (hc1_hi : c₁ ≤ (214981299574 / 10 ^ 12 : ℝ))
    (hs_lo : sLo ^ 2 < (n : ℝ)) (hs_hi : (n : ℝ) < sHi ^ 2)
    (hq_lo : qLo ^ 4 * (n : ℝ) < 1) (hq_hi : 1 < qHi ^ 4 * (n : ℝ))
    (hlo : (k : ℝ) < ((n : ℝ) + (839923675692 / 10 ^ 12 : ℝ) * sLo - 1 / 2 +
        (214981299571 / 10 ^ 12 : ℝ) * qLo) / 2)
    (hhi : ((n : ℝ) + (839923675693 / 10 ^ 12 : ℝ) * sHi - 1 / 2 +
        (214981299574 / 10 ^ 12 : ℝ) * qHi) / 2 ≤ ((k + 1 : ℕ) : ℝ)) :
    (k : ℝ) < eltonThreeTerm α c₁ n ∧
      eltonThreeTerm α c₁ n ≤ ((k + 1 : ℕ) : ℝ) ∧
      Nat.ceil (eltonThreeTerm α c₁ n) = k + 1 ∧
      Int.ceil (eltonThreeTerm α c₁ n) = ((k + 1 : ℕ) : ℤ) := by
  have hsqrt_lo : sLo < Real.sqrt (n : ℝ) := by
    have hrt := Real.sqrt_lt_sqrt (sq_nonneg sLo) hs_lo
    rwa [Real.sqrt_sq hsLo] at hrt
  have hsqrt_hi : Real.sqrt (n : ℝ) < sHi := by
    have hrt := Real.sqrt_lt_sqrt hn.le hs_hi
    rwa [Real.sqrt_sq hsHi] at hrt
  set q : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hn _
  have hq_pow4 : q ^ 4 * (n : ℝ) = 1 := by
    have h1 : q ^ 4 = (n : ℝ)⁻¹ := by
      dsimp only [q]
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 4 : ℝ))) 4, ← Real.rpow_mul hn.le]
      have hexp : (-(1 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]
    rw [h1, inv_mul_cancel₀ (ne_of_gt hn)]
  have hq_lt : qLo < q := by
    by_contra hle
    have hle' : q ≤ qLo := not_lt.mp hle
    have h4 : q ^ 4 ≤ qLo ^ 4 := pow_le_pow_left₀ hq_pos.le hle' 4
    have hmul : q ^ 4 * (n : ℝ) ≤ qLo ^ 4 * (n : ℝ) := mul_le_mul_of_nonneg_right h4 hn.le
    linarith [hq_pow4, hq_lo, hmul]
  have hq_gt : q < qHi := by
    by_contra hge
    have hge' : qHi ≤ q := not_lt.mp hge
    have h4 : qHi ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ hqHi hge' 4
    have hmul : qHi ^ 4 * (n : ℝ) ≤ q ^ 4 * (n : ℝ) := mul_le_mul_of_nonneg_right h4 hn.le
    linarith [hq_pow4, hq_hi, hmul]
  have hgt : (k : ℝ) < eltonThreeTerm α c₁ n := by
    have h1 : (839923675692 / 10 ^ 12 : ℝ) * sLo ≤ α * Real.sqrt (n : ℝ) :=
      mul_le_mul hα_lo hsqrt_lo.le hsLo (by linarith)
    have h2 : (214981299571 / 10 ^ 12 : ℝ) * qLo ≤ c₁ * q :=
      mul_le_mul hc1_lo hq_lt.le hqLo (by linarith)
    unfold eltonThreeTerm
    change (k : ℝ) < ((n : ℝ) + α * Real.sqrt (n : ℝ) - 1 / 2 + c₁ * q) / 2
    linarith
  have hle : eltonThreeTerm α c₁ n ≤ ((k + 1 : ℕ) : ℝ) := by
    have h1 : α * Real.sqrt (n : ℝ) ≤ (839923675693 / 10 ^ 12 : ℝ) * sHi :=
      mul_le_mul hα_hi hsqrt_hi.le (Real.sqrt_nonneg _) (by norm_num)
    have h2 : c₁ * q ≤ (214981299574 / 10 ^ 12 : ℝ) * qHi :=
      mul_le_mul hc1_hi hq_gt.le hq_pos.le (by norm_num)
    unfold eltonThreeTerm
    change ((n : ℝ) + α * Real.sqrt (n : ℝ) - 1 / 2 + c₁ * q) / 2 ≤ ((k + 1 : ℕ) : ℝ)
    linarith
  have hnat_ceil : Nat.ceil (eltonThreeTerm α c₁ n) = k + 1 := by
    apply le_antisymm
    · exact Nat.ceil_le.mpr hle
    · by_contra hlt
      have hk : Nat.ceil (eltonThreeTerm α c₁ n) ≤ k := by omega
      have hkr : eltonThreeTerm α c₁ n ≤ (k : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hk)
      linarith
  have hint_ceil : Int.ceil (eltonThreeTerm α c₁ n) = ((k + 1 : ℕ) : ℤ) := by
    apply le_antisymm
    · exact Int.ceil_le.mpr (by rw [Int.cast_natCast]; exact hle)
    · by_contra hlt
      rw [Nat.cast_add, Nat.cast_one] at hlt
      have hk : Int.ceil (eltonThreeTerm α c₁ n) ≤ (k : ℤ) := by omega
      have hkr : eltonThreeTerm α c₁ n ≤ (k : ℝ) := by
        have hk' : (Int.ceil (eltonThreeTerm α c₁ n) : ℝ) ≤ (((k : ℕ) : ℤ) : ℝ) :=
          Int.cast_le.mpr hk
        rw [Int.cast_natCast] at hk'
        exact le_trans (Int.le_ceil _) hk'
      linarith
  exact ⟨hgt, hle, hnat_ceil, hint_ceil⟩

/-- Box-certified Elton 3-term formula ceiling evaluations at
`n ∈ {28, 220, 296, 384}` (the remaining small-`n` mismatch indices of the external `E2` threshold
table; the true optimal thresholds there are not proved in Lean) across the certified `(α, c₁)` box
`[0.839923675692, 0.839923675693] × [0.214981299571, 0.214981299574]`:
certifies `Nat.ceil` and `Int.ceil` equal `17`, `117`, `156`, and `201`, respectively. -/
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
      Nat.ceil (eltonThreeTerm α c₁ 384) = 201 ∧ Int.ceil (eltonThreeTerm α c₁ 384) = 201) := by
  have h28 := eltonThreeTerm_ceil_of_radical_box (n := 28) (k := 16)
    (sLo := 52915 / 10000) (sHi := 52916 / 10000)
    (qLo := 10000 / 23004) (qHi := 10000 / 23003)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hα_lo hα_hi hc1_lo hc1_hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h220 := eltonThreeTerm_ceil_of_radical_box (n := 220) (k := 116)
    (sLo := 148323 / 10000) (sHi := 148324 / 10000)
    (qLo := 10000 / 38513) (qHi := 10000 / 38512)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hα_lo hα_hi hc1_lo hc1_hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h296 := eltonThreeTerm_ceil_of_radical_box (n := 296) (k := 155)
    (sLo := 172046 / 10000) (sHi := 172047 / 10000)
    (qLo := 10000 / 41479) (qHi := 10000 / 41478)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hα_lo hα_hi hc1_lo hc1_hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h384 := eltonThreeTerm_ceil_of_radical_box (n := 384) (k := 200)
    (sLo := 195959 / 10000) (sHi := 195960 / 10000)
    (qLo := 10000 / 44268) (qHi := 10000 / 44267)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hα_lo hα_hi hc1_lo hc1_hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h28 h220 h296 h384
  exact ⟨h28, h220, h296, h384⟩

end ChowRobbins
