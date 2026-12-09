/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChowRobbins.Defs
public import ChowRobbins.E3Radicals
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

import Mathlib.Tactic

/-!
# Unconditional `riemannZeta (-1 / 2)` Enclosure & All Five Small-`n` Elton Ceiling Values

Retires Barrier `E3` unconditionally in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard
axioms only):
1. Proves the exact functional-equation identity
   `riemannZeta (-1 / 2 : ℂ) = (-(∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)) / (4 * Real.pi) : ℝ)`
   from Mathlib's `riemannZeta_one_sub` and `zeta_eq_tsum_one_div_nat_cpow` at `s = 3 / 2`.
2. Bounds the Dirichlet tail `∑_{n ≥ 51} n^(-3/2)` from both sides via elementary telescoping
   differences of `2 / √(c + k)` (midpoint upper bound `2 / √(50 + 1 / 2)` and trapezoid lower
   bound `2 / √51 + 1 / (102 √51)`), paired with 50 exact integer witnesses for the finite head
   `∑_{k=1}^{50} k^(-3/2)` (`decide +kernel`) and the 14-digit Dalzell `π` enclosure (`pi_enclosure_14d`).
3. Combines the unconditional sub-millionth enclosure `ζ(-1 / 2) ∈ [-0.2078865, -0.2078856]` with
   the unique non-negative root `α` of `sheppFn` (`shepp_root_enclosure_12d`) to certify
   `c₁ = (-2 ζ(-1 / 2)) √(α / π) ∈ [0.214980, 0.214982]` and all five small-`n` Elton 3-term
   ceiling evaluations `{6, 17, 117, 156, 201}` at `n ∈ {8, 28, 220, 296, 384}` unconditionally
   (`elton_five_ceilings_unconditional_of_shepp_and_zeta`). Only at `n = 8` is the true threshold
   `h*(8) = 5` proved in Lean (`optimal_threshold_n8_eq_5`), giving the mismatch `6 ≠ 5`; the true
   thresholds `16, 116, 155, 200` at `n ∈ {28, 220, 296, 384}` come from the external atlas `E2`
   (`BARRIERS.md`).
Generated and checked by AI systems.
-/

@[expose] public section

namespace ChowRobbins

/-! ## 1. Exact Functional Equation Identity for `riemannZeta (-1 / 2 : ℂ)` -/

lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]

lemma riemannZeta_neg_half_eq_complex :
    riemannZeta (-1 / 2 : ℂ) =
      ((-(∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)) / (4 * Real.pi) : ℝ) : ℂ) := by
  have h32_ofReal : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hneg32_ofReal : -(3 / 2 : ℂ) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  have hs : ∀ n : ℕ, (3 / 2 : ℂ) ≠ -(n : ℂ) := by
    intro n h
    rw [h32_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_neg] at h
    have hr := Complex.ofReal_injective h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs' : (3 / 2 : ℂ) ≠ 1 := by
    intro h
    rw [h32_ofReal, ← Complex.ofReal_one] at h
    have hr := Complex.ofReal_injective h
    norm_num at hr
  have hfunc := riemannZeta_one_sub (s := (3 / 2 : ℂ)) hs hs'
  have h1sub : (1 : ℂ) - (3 / 2 : ℂ) = (-1 / 2 : ℂ) := by ring
  rw [h1sub] at hfunc
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  have hpow_real : (2 * Real.pi) ^ (-(3 / 2 : ℝ)) =
      1 / (2 * Real.pi * Real.sqrt 2 * Real.sqrt Real.pi) := by
    rw [Real.rpow_neg h2pi_pos.le, rpow_three_halves_eq_mul_sqrt h2pi_pos.le,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi, one_div]
    congr 1
    ring
  have hpow_c : (2 * (Real.pi : ℂ)) ^ (-(3 / 2 : ℂ)) =
      ((1 / (2 * Real.pi * Real.sqrt 2 * Real.sqrt Real.pi) : ℝ) : ℂ) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        hneg32_ofReal, ← Complex.ofReal_cpow h2pi_pos.le (-(3 / 2 : ℝ)), hpow_real]
  have hhalf_ne : (1 / 2 : ℂ) ≠ 0 := div_ne_zero one_ne_zero two_ne_zero
  have hGamma_c : Complex.Gamma (3 / 2 : ℂ) = (((1 / 2 : ℝ) * Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by ring,
        Complex.Gamma_add_one (1 / 2 : ℂ) hhalf_ne,
        Complex.Gamma_one_half_eq,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow Real.pi_pos.le (1 / 2 : ℝ),
        ← Real.sqrt_eq_rpow,
        ← Complex.ofReal_mul]
  have hcos_real : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_four]
  have hcos_c : Complex.cos ((Real.pi : ℂ) * (3 / 2 : ℂ) / 2) =
      ((-(Real.sqrt 2 / 2) : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) * (3 / 2 : ℂ) / 2 = ((3 * Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cos, hcos_real]
  have hre32 : (1 : ℝ) < (3 / 2 : ℂ).re := by
    rw [h32_ofReal, Complex.ofReal_re]
    norm_num
  have hzeta32_c : riemannZeta (3 / 2 : ℂ) =
      ((∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hre32, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_cpow (Nat.cast_nonneg n) (3 / 2 : ℝ),
        Complex.ofReal_natCast, ← h32_ofReal]
  have hpref :
      (2 : ℝ) * (1 / (2 * Real.pi * Real.sqrt 2 * Real.sqrt Real.pi)) *
          ((1 / 2 : ℝ) * Real.sqrt Real.pi) * (-(Real.sqrt 2 / 2)) =
        -(1 / (4 * Real.pi)) := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hd_ne : 2 * Real.pi * Real.sqrt 2 * Real.sqrt Real.pi ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hsq2) hsqpi
    have h4pi_ne : 4 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) hpi
    have hc_ne : 4 * Real.pi * Real.sqrt 2 * Real.sqrt Real.pi ≠ 0 :=
      mul_ne_zero (mul_ne_zero h4pi_ne hsq2) hsqpi
    apply mul_right_cancel₀ hc_ne
    have h1 : (1 / (2 * Real.pi * Real.sqrt 2 * Real.sqrt Real.pi)) *
        (2 * Real.pi * Real.sqrt 2 * Real.sqrt Real.pi) = 1 :=
      one_div_mul_cancel hd_ne
    have h2 : (1 / (4 * Real.pi)) * (4 * Real.pi) = 1 :=
      one_div_mul_cancel h4pi_ne
    calc
      (2 : ℝ) * (1 / (2 * Real.pi * Real.sqrt 2 * Real.sqrt Real.pi)) *
          ((1 / 2 : ℝ) * Real.sqrt Real.pi) * (-(Real.sqrt 2 / 2)) *
          (4 * Real.pi * Real.sqrt 2 * Real.sqrt Real.pi)
          = -((1 / (2 * Real.pi * Real.sqrt 2 * Real.sqrt Real.pi)) *
              (2 * Real.pi * Real.sqrt 2 * Real.sqrt Real.pi)) *
              (Real.sqrt 2 * Real.sqrt Real.pi) := by ring
      _ = -(Real.sqrt 2 * Real.sqrt Real.pi) := by rw [h1]; ring
      _ = -((1 / (4 * Real.pi)) * (4 * Real.pi)) * (Real.sqrt 2 * Real.sqrt Real.pi) := by
            rw [h2]; ring
      _ = -(1 / (4 * Real.pi)) * (4 * Real.pi * Real.sqrt 2 * Real.sqrt Real.pi) := by ring
  rw [hfunc, hpow_c, hGamma_c, hcos_c, hzeta32_c]
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      hpref]
  congr 1
  ring

/-! ## 2. Elementary Telescoping Tail Bounds for `∑_{n ≥ N+1} n^(-3/2)` -/

lemma sum_range_sub_succ (g : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range K, (g i - g (i + 1)) = g 0 - g K := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      ring

lemma tendsto_two_div_sqrt_shift {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun k : ℕ => 2 / Real.sqrt (c + (k : ℝ))) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (4 / ε ^ 2) + 1, fun k hk => ?_⟩
  have hck_pos : 0 < c + (k : ℝ) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hrt_pos : 0 < Real.sqrt (c + (k : ℝ)) := Real.sqrt_pos.mpr hck_pos
  have hterm_pos : 0 < 2 / Real.sqrt (c + (k : ℝ)) := div_pos (by norm_num) hrt_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hterm_pos, div_lt_iff₀ hrt_pos]
  have hk_gt : 4 / ε ^ 2 < c + (k : ℝ) := by
    have h1 : 4 / ε ^ 2 ≤ (Nat.ceil (4 / ε ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 / ε ^ 2) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hsq : (2 / ε) ^ 2 < Real.sqrt (c + (k : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt hck_pos.le, div_pow]
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4]
    exact hk_gt
  have hlt : 2 / ε < Real.sqrt (c + (k : ℝ)) := by
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hε, hrt_pos]
  have hmul := (div_lt_iff₀ hε).mp hlt
  linarith

lemma hasSum_two_div_sqrt_shift_diff {c : ℝ} (hc : 0 < c) :
    HasSum (fun k : ℕ => 2 / Real.sqrt (c + (k : ℝ)) - 2 / Real.sqrt (c + (k : ℝ) + 1))
      (2 / Real.sqrt c) := by
  have hnn : ∀ k : ℕ, 0 ≤ 2 / Real.sqrt (c + (k : ℝ)) - 2 / Real.sqrt (c + (k : ℝ) + 1) := by
    intro k
    have h1 : 0 < Real.sqrt (c + (k : ℝ)) :=
      Real.sqrt_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hle : Real.sqrt (c + (k : ℝ)) ≤ Real.sqrt (c + (k : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hdiv : 2 / Real.sqrt (c + (k : ℝ) + 1) ≤ 2 / Real.sqrt (c + (k : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) h1 hle
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have htele : ∀ K : ℕ,
      ∑ i ∈ Finset.range K, (2 / Real.sqrt (c + (i : ℝ)) - 2 / Real.sqrt (c + (i : ℝ) + 1)) =
        2 / Real.sqrt c - 2 / Real.sqrt (c + (K : ℝ)) := by
    intro K
    have h := sum_range_sub_succ (fun k : ℕ => 2 / Real.sqrt (c + (k : ℝ))) K
    have h0 : c + ((0 : ℕ) : ℝ) = c := by simp
    rw [h0] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show c + ((i + 1 : ℕ) : ℝ) = c + (i : ℝ) + 1 by push_cast; ring]
  simp_rw [htele]
  have hlim : Filter.Tendsto (fun K : ℕ => 2 / Real.sqrt c - 2 / Real.sqrt (c + (K : ℝ)))
      Filter.atTop (nhds (2 / Real.sqrt c - 0)) :=
    tendsto_const_nhds.sub (tendsto_two_div_sqrt_shift hc)
  rwa [sub_zero] at hlim

lemma inv_rpow_le_two_div_sqrt_half_diff {x : ℝ} (hx : 1 ≤ x) :
    1 / x ^ (3 / 2 : ℝ) ≤ 2 / Real.sqrt (x - 1 / 2) - 2 / Real.sqrt (x + 1 / 2) := by
  have hx_pos : 0 < x := by linarith
  rw [rpow_three_halves_eq_mul_sqrt hx_pos.le]
  set a : ℝ := Real.sqrt (x - 1 / 2)
  set b : ℝ := Real.sqrt (x + 1 / 2)
  set s : ℝ := Real.sqrt x
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hx_pos
  have ha2 : a ^ 2 = x - 1 / 2 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = x + 1 / 2 := Real.sq_sqrt (by linarith)
  have hs2 : s ^ 2 = x := Real.sq_sqrt hx_pos.le
  have hab_le : a * b ≤ x := by
    have hsq : (a * b) ^ 2 ≤ x ^ 2 := by
      calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
        _ = (x - 1 / 2) * (x + 1 / 2) := by rw [ha2, hb2]
        _ ≤ x ^ 2 := by nlinarith
    nlinarith
  have hsum_le : a + b ≤ 2 * s := by
    have hsq : (a + b) ^ 2 ≤ (2 * s) ^ 2 := by
      calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
        _ = 2 * x + 2 * (a * b) := by rw [ha2, hb2]; ring
        _ ≤ 4 * x := by linarith
        _ = (2 * s) ^ 2 := by rw [show (2 * s) ^ 2 = 4 * s ^ 2 by ring, hs2]
    nlinarith
  have hprod_le : a * b * (a + b) ≤ 2 * (x * s) := by
    have h1 : a * b * (a + b) ≤ x * (2 * s) :=
      mul_le_mul hab_le hsum_le (by positivity) hx_pos.le
    linarith
  have hdiff_eq : 2 / a - 2 / b = 2 / (a * b * (a + b)) := by
    have hab_ne : a * b * (a + b) ≠ 0 := by positivity
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hb_ne : b ≠ 0 := hb_pos.ne'
    have hba : (b - a) * (a + b) = 1 := by nlinarith [ha2, hb2]
    rw [div_sub_div 2 2 ha_ne hb_ne, eq_div_iff hab_ne, div_mul_eq_mul_div,
        div_eq_iff (mul_ne_zero ha_ne hb_ne)]
    calc (2 * b - a * 2) * (a * b * (a + b))
        = 2 * (a * b) * ((b - a) * (a + b)) := by ring
      _ = 2 * (a * b) * 1 := by rw [hba]
      _ = 2 * (a * b) := by ring
  rw [hdiff_eq]
  have hdiv : 2 / (2 * (x * s)) ≤ 2 / (a * b * (a + b)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod_le
  have h1 : 1 / (x * s) = 2 / (2 * (x * s)) := by
    rw [show 2 / (2 * (x * s)) = (2 * 1) / (2 * (x * s)) by ring,
        mul_div_mul_left 1 (x * s) (by norm_num : (2 : ℝ) ≠ 0)]
  linarith

lemma two_div_sqrt_diff_le_trapezoid {x : ℝ} (hx : 1 ≤ x) :
    2 / Real.sqrt x - 2 / Real.sqrt (x + 1) ≤
      (1 / x ^ (3 / 2 : ℝ) + 1 / (x + 1) ^ (3 / 2 : ℝ)) / 2 := by
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  rw [rpow_three_halves_eq_mul_sqrt hx_pos.le, rpow_three_halves_eq_mul_sqrt hx1_pos.le]
  set a : ℝ := Real.sqrt x
  set b : ℝ := Real.sqrt (x + 1)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hx_pos
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hx1_pos
  have ha2 : a ^ 2 = x := Real.sq_sqrt hx_pos.le
  have hb2 : b ^ 2 = x + 1 := Real.sq_sqrt hx1_pos.le
  have hcore : b * (4 * x ^ 2 + 3 * x - 1) ≤ a * (4 * x ^ 2 + 5 * x) := by
    have hsq : (b * (4 * x ^ 2 + 3 * x - 1)) ^ 2 ≤ (a * (4 * x ^ 2 + 5 * x)) ^ 2 := by
      calc (b * (4 * x ^ 2 + 3 * x - 1)) ^ 2
          = b ^ 2 * (4 * x ^ 2 + 3 * x - 1) ^ 2 := by ring
        _ = (x + 1) * (4 * x ^ 2 + 3 * x - 1) ^ 2 := by rw [hb2]
        _ ≤ x * (4 * x ^ 2 + 5 * x) ^ 2 := by
            have hdiff : x * (4 * x ^ 2 + 5 * x) ^ 2 - (x + 1) * (4 * x ^ 2 + 3 * x - 1) ^ 2 =
                5 * x ^ 2 + 5 * x - 1 := by ring
            nlinarith
        _ = a ^ 2 * (4 * x ^ 2 + 5 * x) ^ 2 := by rw [ha2]
        _ = (a * (4 * x ^ 2 + 5 * x)) ^ 2 := by ring
    have hL_nn : 0 ≤ b * (4 * x ^ 2 + 3 * x - 1) := mul_nonneg hb_pos.le (by nlinarith)
    have hR_nn : 0 ≤ a * (4 * x ^ 2 + 5 * x) := mul_nonneg ha_pos.le (by nlinarith)
    nlinarith
  have hden_pos : 0 < 2 * x * (x + 1) * a * b := by positivity
  have hmul_le :
      (2 / a - 2 / b) * (2 * x * (x + 1) * a * b) ≤
        ((1 / (x * a) + 1 / ((x + 1) * b)) / 2) * (2 * x * (x + 1) * a * b) := by
    have hL : (2 / a - 2 / b) * (2 * x * (x + 1) * a * b) =
        4 * x * (x + 1) * (b - a) := by
      have ha_inv : a⁻¹ * a = 1 := inv_mul_cancel₀ ha_pos.ne'
      have hb_inv : b⁻¹ * b = 1 := inv_mul_cancel₀ hb_pos.ne'
      simp only [div_eq_mul_inv]
      linear_combination (4 * x * (x + 1) * b) * ha_inv - (4 * x * (x + 1) * a) * hb_inv
    have hR : ((1 / (x * a) + 1 / ((x + 1) * b)) / 2) * (2 * x * (x + 1) * a * b) =
        (x + 1) * b + x * a := by
      rw [show ((1 / (x * a) + 1 / ((x + 1) * b)) / 2) * (2 * x * (x + 1) * a * b) =
          (1 / (x * a) + 1 / ((x + 1) * b)) * (x * (x + 1) * a * b) by ring]
      have hxa_inv : (x * a)⁻¹ * (x * a) = 1 := inv_mul_cancel₀ (mul_ne_zero hx_pos.ne' ha_pos.ne')
      have hx1b_inv : ((x + 1) * b)⁻¹ * ((x + 1) * b) = 1 :=
        inv_mul_cancel₀ (mul_ne_zero hx1_pos.ne' hb_pos.ne')
      simp only [div_eq_mul_inv]
      linear_combination ((x + 1) * b) * hxa_inv + (x * a) * hx1b_inv
    rw [hL, hR]
    linarith
  exact le_of_mul_le_mul_right hmul_le hden_pos

lemma zeta_three_halves_tail_bounds (N : ℕ) (hN : 1 ≤ N) :
    2 / Real.sqrt ((N + 1 : ℕ) : ℝ) +
        1 / (2 * ((N + 1 : ℕ) : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ)) ≤
      ∑' k : ℕ, 1 / ((k + (N + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ) ∧
    ∑' k : ℕ, 1 / ((k + (N + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
      2 / Real.sqrt ((N : ℝ) + 1 / 2) := by
  let f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ (3 / 2 : ℝ)
  let h : ℕ → ℝ := fun k => f (k + (N + 1))
  have hf : Summable f := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hh : Summable h := (summable_nat_add_iff (N + 1)).2 hf
  have hh1 : Summable (fun k => h (k + 1)) := (summable_nat_add_iff 1).2 hh
  constructor
  · let l : ℕ → ℝ := fun k =>
      2 / Real.sqrt (((N + 1 : ℕ) : ℝ) + (k : ℝ)) -
        2 / Real.sqrt (((N + 1 : ℕ) : ℝ) + (k : ℝ) + 1)
    have hl : HasSum l (2 / Real.sqrt ((N + 1 : ℕ) : ℝ)) :=
      hasSum_two_div_sqrt_shift_diff (by positivity)
    have hpt : ∀ k : ℕ, l k ≤ (h k + h (k + 1)) / 2 := by
      intro k
      have hx : (1 : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + (N + 1))
      have h1 := two_div_sqrt_diff_le_trapezoid hx
      have heq1 : ((k + (N + 1) : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + (k : ℝ) := by push_cast; ring
      have heq3 : ((k + (N + 1) : ℕ) : ℝ) + 1 = ((k + 1 + (N + 1) : ℕ) : ℝ) := by
        push_cast; ring
      dsimp only [l, h, f]
      rw [← heq1, ← heq3]
      exact h1
    have hsum_le := Summable.tsum_le_tsum hpt hl.summable ((hh.add hh1).div_const 2)
    rw [hl.tsum_eq, tsum_div_const, hh.tsum_add hh1] at hsum_le
    have hshift : ∑' k : ℕ, h k = h 0 + ∑' k : ℕ, h (k + 1) := hh.tsum_eq_zero_add
    have hh0 : h 0 = 1 / (((N + 1 : ℕ) : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ)) := by
      dsimp only [h, f]
      rw [zero_add, rpow_three_halves_eq_mul_sqrt (Nat.cast_nonneg _)]
    have hh0_half : h 0 / 2 = 1 / (2 * ((N + 1 : ℕ) : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ)) := by
      rw [hh0]
      ring
    change 2 / Real.sqrt ((N + 1 : ℕ) : ℝ) +
        1 / (2 * ((N + 1 : ℕ) : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ)) ≤ ∑' k : ℕ, h k
    linarith
  · let u : ℕ → ℝ := fun k =>
      2 / Real.sqrt (((N : ℝ) + 1 / 2) + (k : ℝ)) -
        2 / Real.sqrt (((N : ℝ) + 1 / 2) + (k : ℝ) + 1)
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hu : HasSum u (2 / Real.sqrt ((N : ℝ) + 1 / 2)) :=
      hasSum_two_div_sqrt_shift_diff hN_pos
    have hpt : ∀ k : ℕ, h k ≤ u k := by
      intro k
      have hx : (1 : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + (N + 1))
      have h1 := inv_rpow_le_two_div_sqrt_half_diff hx
      have heq1 : ((k + (N + 1) : ℕ) : ℝ) - 1 / 2 = ((N : ℝ) + 1 / 2) + (k : ℝ) := by
        push_cast; ring
      have heq2 : ((k + (N + 1) : ℕ) : ℝ) + 1 / 2 = ((N : ℝ) + 1 / 2) + (k : ℝ) + 1 := by
        push_cast; ring
      dsimp only [h, f, u]
      rwa [heq1, heq2] at h1
    have hsum_le := Summable.tsum_le_tsum hpt hh hu.summable
    rwa [hu.tsum_eq] at hsum_le

/-! ## 3. 50-Term Integer Witnesses for `∑_{k=1}^{50} k^(-3/2)` & Unconditional `ζ(-1 / 2)` Enclosure -/

/-- Scale factor `10^10` for the 50-term `k^(-3/2)` finite head witnesses. -/
def zeta32Unit : ℕ := 10000000000

/-- Kernel verifier checking `a^2 k^3 ≤ (10^10)^2 ≤ b^2 k^3` for each head witness pair `(a, b)`. -/
def zeta32TestPairs : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (a, b) :: rest, k =>
      decide (a * a * (k * k * k) ≤ zeta32Unit * zeta32Unit ∧
        zeta32Unit * zeta32Unit ≤ b * b * (k * k * k)) &&
      zeta32TestPairs rest (k + 1)

def zeta32LoSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, _) :: rest => a + zeta32LoSum rest

def zeta32HiSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, b) :: rest => b + zeta32HiSum rest

def zeta32Pairs50 : List (ℕ × ℕ) :=
  [(10000000000, 10000000000), (3535533905, 3535533906), (1924500897, 1924500898),
   (1250000000, 1250000000), (894427190, 894427191), (680413817, 680413818),
   (539949247, 539949248), (441941738, 441941739), (370370370, 370370371),
   (316227766, 316227767), (274101222, 274101223), (240562612, 240562613),
   (213346229, 213346230), (190900887, 190900888), (172132593, 172132594),
   (156250000, 156250000), (142668014, 142668015), (130945700, 130945701),
   (120745123, 120745124), (111803398, 111803399), (103913281, 103913282),
   (96909416, 96909417), (90658440, 90658441), (85051727, 85051728),
   (80000000, 80000000), (75429282, 75429283), (71277811, 71277812),
   (67493655, 67493656), (64032875, 64032876), (60858061, 60858062),
   (57937194, 57937195), (55242717, 55242718), (52750804, 52750805),
   (50440760, 50440761), (48294528, 48294529), (46296296, 46296297),
   (44432158, 44432159), (42689847, 42689848), (41058500, 41058501),
   (39528470, 39528471), (38091161, 38091162), (36738892, 36738893),
   (35464783, 35464784), (34262652, 34262653), (33126932, 33126933),
   (32052599, 32052600), (31035104, 31035105), (30070326, 30070327),
   (29154518, 29154519), (28284271, 28284272)]

theorem zeta32Cert50_ok :
    zeta32TestPairs zeta32Pairs50 1 = true ∧
      zeta32Pairs50.length = 50 ∧
      zeta32LoSum zeta32Pairs50 = 23309397768 ∧
      zeta32HiSum zeta32Pairs50 = 23309397814 := by
  decide +kernel

lemma sum_inv_rpow_of_zeta32TestPairs (ps : List (ℕ × ℕ)) (k : ℕ) (hk : 1 ≤ k)
    (h : zeta32TestPairs ps k = true) :
    ((zeta32LoSum ps : ℕ) : ℝ) ≤
      (zeta32Unit : ℝ) * ∑ i ∈ Finset.range ps.length, 1 / (((k + i : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ∧
    (zeta32Unit : ℝ) * ∑ i ∈ Finset.range ps.length, 1 / (((k + i : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ≤
      ((zeta32HiSum ps : ℕ) : ℝ) := by
  induction ps generalizing k with
  | nil => simp [zeta32LoSum, zeta32HiSum]
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      simp only [zeta32TestPairs, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases ih (k + 1) (by omega) h.2 with ⟨ihLo, ihHi⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hpow : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * Real.sqrt (k : ℝ) :=
        rpow_three_halves_eq_mul_sqrt hk_pos.le
      have hpow_pos : 0 < (k : ℝ) ^ (3 / 2 : ℝ) := by rw [hpow]; positivity
      have hpow_sq : ((k : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (k : ℝ) ^ 3 := by
        rw [hpow, mul_pow, Real.sq_sqrt hk_pos.le]
        ring
      have hu_nn : (0 : ℝ) ≤ (zeta32Unit : ℝ) := Nat.cast_nonneg _
      have ha_le : (a : ℝ) ≤ (zeta32Unit : ℝ) * (1 / (k : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [mul_one_div, le_div_iff₀ hpow_pos]
        have hsq : ((a : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (zeta32Unit : ℝ) ^ 2 := by
          rw [mul_pow, hpow_sq]
          have hcast : ((a * a * (k * k * k) : ℕ) : ℝ) ≤ ((zeta32Unit * zeta32Unit : ℕ) : ℝ) := by
            exact_mod_cast h.1.1
          have hl : (a : ℝ) ^ 2 * (k : ℝ) ^ 3 = ((a * a * (k * k * k) : ℕ) : ℝ) := by
            push_cast; ring
          have hr : (zeta32Unit : ℝ) ^ 2 = ((zeta32Unit * zeta32Unit : ℕ) : ℝ) := by
            push_cast; ring
          rw [hl, hr]
          exact hcast
        nlinarith only [hsq, hu_nn, mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hpow_pos.le]
      have hb_ge : (zeta32Unit : ℝ) * (1 / (k : ℝ) ^ (3 / 2 : ℝ)) ≤ (b : ℝ) := by
        rw [mul_one_div, div_le_iff₀ hpow_pos]
        have hsq : (zeta32Unit : ℝ) ^ 2 ≤ ((b : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
          rw [mul_pow, hpow_sq]
          have hcast : ((zeta32Unit * zeta32Unit : ℕ) : ℝ) ≤ ((b * b * (k * k * k) : ℕ) : ℝ) := by
            exact_mod_cast h.1.2
          have hl : (zeta32Unit : ℝ) ^ 2 = ((zeta32Unit * zeta32Unit : ℕ) : ℝ) := by
            push_cast; ring
          have hr : (b : ℝ) ^ 2 * (k : ℝ) ^ 3 = ((b * b * (k * k * k) : ℕ) : ℝ) := by
            push_cast; ring
          rw [hl, hr]
          exact hcast
        nlinarith only [hsq, hu_nn, mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hpow_pos.le]
      have htail_eq :
          ∑ i ∈ Finset.range rest.length, 1 / (((k + (i + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ)) =
            ∑ i ∈ Finset.range rest.length, 1 / (((k + 1 + i : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show k + (i + 1) = k + 1 + i by omega]
      rw [List.length_cons, sum_range_succ_front, Nat.add_zero, htail_eq, mul_add]
      change ((a + zeta32LoSum rest : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((b + zeta32HiSum rest : ℕ) : ℝ)
      rw [Nat.cast_add a (zeta32LoSum rest), Nat.cast_add b (zeta32HiSum rest)]
      exact ⟨by linarith only [ha_le, ihLo], by linarith only [hb_ge, ihHi]⟩

lemma riemannZeta_neg_half_enclosure :
    let z : ℝ := (riemannZeta (-1 / 2 : ℂ)).re
    riemannZeta (-1 / 2 : ℂ) = (z : ℂ) ∧
    -(2078865 : ℝ) / 10 ^ 7 ≤ z ∧ z ≤ -(2078856 : ℝ) / 10 ^ 7 := by
  intro z
  have hcomp := riemannZeta_neg_half_eq_complex
  have hz_eq : z = -(∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)) / (4 * Real.pi) := by
    dsimp only [z]
    rw [hcomp, Complex.ofReal_re]
  have hreal_c : riemannZeta (-1 / 2 : ℂ) = (z : ℂ) := by
    rw [hcomp, ← hz_eq]
  have hf : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hsplit := hf.sum_add_tsum_nat_add 51
  have hhead_raw := sum_inv_rpow_of_zeta32TestPairs zeta32Pairs50 1 le_rfl zeta32Cert50_ok.1
  rw [zeta32Cert50_ok.2.1, zeta32Cert50_ok.2.2.1, zeta32Cert50_ok.2.2.2] at hhead_raw
  have hu_eq : (zeta32Unit : ℝ) = (10 : ℝ) ^ 10 := by norm_num [zeta32Unit]
  have hu_pos : (0 : ℝ) < (10 : ℝ) ^ 10 := by positivity
  rw [hu_eq] at hhead_raw
  have hhead_eq :
      ∑ i ∈ Finset.range 51, 1 / (i : ℝ) ^ (3 / 2 : ℝ) =
        ∑ i ∈ Finset.range 50, 1 / (((1 + i : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [sum_range_succ_front]
    have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = 0 := by
      rw [Nat.cast_zero, Real.zero_rpow (by norm_num), div_zero]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_comm i 1]
  have hhead_lo : (23309397768 : ℝ) / (10 : ℝ) ^ 10 ≤
      ∑ i ∈ Finset.range 51, 1 / (i : ℝ) ^ (3 / 2 : ℝ) := by
    rw [hhead_eq, div_le_iff₀ hu_pos, mul_comm]
    have h1 := hhead_raw.1
    rw [Nat.cast_ofNat] at h1
    exact h1
  have hhead_hi : ∑ i ∈ Finset.range 51, 1 / (i : ℝ) ^ (3 / 2 : ℝ) ≤
      (23309397814 : ℝ) / (10 : ℝ) ^ 10 := by
    rw [hhead_eq, le_div_iff₀ hu_pos, mul_comm]
    have h1 := hhead_raw.2
    rw [Nat.cast_ofNat] at h1
    exact h1
  rcases zeta_three_halves_tail_bounds 50 (by norm_num) with ⟨htail_lo_r, htail_hi_r⟩
  have h51_cast : ((50 + 1 : ℕ) : ℝ) = 51 := by norm_num
  have h50_cast : ((50 : ℕ) : ℝ) = 50 := by norm_num
  rw [h51_cast] at htail_lo_r
  rw [h50_cast] at htail_hi_r
  change 2 / Real.sqrt 51 + 1 / (2 * 51 * Real.sqrt 51) ≤
      ∑' k : ℕ, 1 / ((k + 51 : ℕ) : ℝ) ^ (3 / 2 : ℝ) at htail_lo_r
  change ∑' k : ℕ, 1 / ((k + 51 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
      2 / Real.sqrt (50 + 1 / 2) at htail_hi_r
  have hs51_lt : Real.sqrt 51 < (71414285 : ℝ) / 10 ^ 7 := by
    have hsq : (51 : ℝ) < ((71414285 : ℝ) / 10 ^ 7) ^ 2 := by norm_num
    have hrt := Real.sqrt_lt_sqrt (by norm_num) hsq
    rwa [Real.sqrt_sq (by norm_num)] at hrt
  have hs505_gt : (71063352 : ℝ) / 10 ^ 7 < Real.sqrt (50 + 1 / 2) := by
    have hsq : ((71063352 : ℝ) / 10 ^ 7) ^ 2 < (50 : ℝ) + 1 / 2 := by norm_num
    have hrt := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by norm_num)] at hrt
  have hs51_pos : 0 < Real.sqrt 51 := Real.sqrt_pos.mpr (by norm_num)
  have htail_lo_num :
      2 / ((71414285 : ℝ) / 10 ^ 7) + 1 / (2 * 51 * ((71414285 : ℝ) / 10 ^ 7)) ≤
        ∑' k : ℕ, 1 / ((k + 51 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : 2 / ((71414285 : ℝ) / 10 ^ 7) ≤ 2 / Real.sqrt 51 :=
      div_le_div_of_nonneg_left (by norm_num) hs51_pos hs51_lt.le
    have h2 : 1 / (2 * 51 * ((71414285 : ℝ) / 10 ^ 7)) ≤ 1 / (2 * 51 * Real.sqrt 51) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith [htail_lo_r]
  have htail_hi_num :
      ∑' k : ℕ, 1 / ((k + 51 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ 2 / ((71063352 : ℝ) / 10 ^ 7) := by
    have h1 : 2 / Real.sqrt (50 + 1 / 2) ≤ 2 / ((71063352 : ℝ) / 10 ^ 7) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs505_gt.le
    linarith [htail_hi_r]
  set z32 : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)
  have hz32_lo : (23309397768 : ℝ) / (10 : ℝ) ^ 10 +
      2 / ((71414285 : ℝ) / 10 ^ 7) + 1 / (2 * 51 * ((71414285 : ℝ) / 10 ^ 7)) ≤ z32 := by
    dsimp only [z32]
    linarith [hsplit, hhead_lo, htail_lo_num]
  have hz32_hi : z32 ≤ (23309397814 : ℝ) / (10 : ℝ) ^ 10 + 2 / ((71063352 : ℝ) / 10 ^ 7) := by
    dsimp only [z32]
    linarith [hsplit, hhead_hi, htail_hi_num]
  rcases pi_enclosure_14d with ⟨hpi_lo, hpi_hi⟩
  have h4pi_pos : 0 < 4 * Real.pi := by linarith [Real.pi_pos]
  have hratio_lo : (2078856 : ℝ) / 10 ^ 7 ≤ z32 / (4 * Real.pi) := by
    rw [div_le_div_iff₀ (by norm_num) h4pi_pos]
    have hnum : (2078856 : ℝ) / 10 ^ 7 * (4 * ((314159265358980 : ℝ) / 10 ^ 14)) ≤
        (23309397768 : ℝ) / (10 : ℝ) ^ 10 +
          2 / ((71414285 : ℝ) / 10 ^ 7) + 1 / (2 * 51 * ((71414285 : ℝ) / 10 ^ 7)) := by
      norm_num
    nlinarith
  have hratio_hi : z32 / (4 * Real.pi) ≤ (2078865 : ℝ) / 10 ^ 7 := by
    rw [div_le_div_iff₀ h4pi_pos (by norm_num)]
    have hnum : (23309397814 : ℝ) / (10 : ℝ) ^ 10 + 2 / ((71063352 : ℝ) / 10 ^ 7) ≤
        (2078865 : ℝ) / 10 ^ 7 * (4 * ((314159265358979 : ℝ) / 10 ^ 14)) := by
      norm_num
    nlinarith
  have hz_neg : z = -(z32 / (4 * Real.pi)) := by
    rw [hz_eq, neg_div]
  exact ⟨hreal_c, by linarith, by linarith⟩

/-! ## 4. General Elton Ceiling Box Helper & Flagship Unconditional Theorem `C97` -/

lemma eltonThreeTerm_ceil_of_box
    {n k : ℕ} {α c₁ αLo αHi cLo cHi sLo sHi qLo qHi : ℝ}
    (hn : (0 : ℝ) < (n : ℝ))
    (hαLo_nn : 0 ≤ αLo) (hcLo_nn : 0 ≤ cLo)
    (hsLo : 0 ≤ sLo) (hsHi : 0 ≤ sHi) (hqLo : 0 ≤ qLo) (hqHi : 0 ≤ qHi)
    (hα_lo : αLo ≤ α) (hα_hi : α ≤ αHi)
    (hc1_lo : cLo ≤ c₁) (hc1_hi : c₁ ≤ cHi)
    (hs_lo : sLo ^ 2 < (n : ℝ)) (hs_hi : (n : ℝ) < sHi ^ 2)
    (hq_lo : qLo ^ 4 * (n : ℝ) < 1) (hq_hi : 1 < qHi ^ 4 * (n : ℝ))
    (hlo : (k : ℝ) < ((n : ℝ) + αLo * sLo - 1 / 2 + cLo * qLo) / 2)
    (hhi : ((n : ℝ) + αHi * sHi - 1 / 2 + cHi * qHi) / 2 ≤ ((k + 1 : ℕ) : ℝ)) :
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
    have h1 : αLo * sLo ≤ α * Real.sqrt (n : ℝ) :=
      mul_le_mul hα_lo hsqrt_lo.le hsLo (le_trans hαLo_nn hα_lo)
    have h2 : cLo * qLo ≤ c₁ * q :=
      mul_le_mul hc1_lo hq_lt.le hqLo (le_trans hcLo_nn hc1_lo)
    unfold eltonThreeTerm
    change (k : ℝ) < ((n : ℝ) + α * Real.sqrt (n : ℝ) - 1 / 2 + c₁ * q) / 2
    linarith
  have hle : eltonThreeTerm α c₁ n ≤ ((k + 1 : ℕ) : ℝ) := by
    have h1 : α * Real.sqrt (n : ℝ) ≤ αHi * sHi :=
      mul_le_mul hα_hi hsqrt_hi.le (Real.sqrt_nonneg _) (le_trans hαLo_nn (le_trans hα_lo hα_hi))
    have h2 : c₁ * q ≤ cHi * qHi :=
      mul_le_mul hc1_hi hq_gt.le hq_pos.le (le_trans hcLo_nn (le_trans hc1_lo hc1_hi))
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

/-- Unconditional pure-kernel determination of `ζ(-1 / 2)`, Elton's `c₁`, and all five small-`n`
Elton 3-term formula ceiling values at `n ∈ {8, 28, 220, 296, 384}` directly from Mathlib's
`riemannZeta (-1 / 2 : ℂ)` and the unique non-negative root `α` of Shepp's equation `sheppFn α = 0`
(retiring Barrier `E3`): proves `riemannZeta (-1 / 2 : ℂ)` is real with
`-0.2078865 ≤ (riemannZeta (-1 / 2 : ℂ)).re ≤ -0.2078856`,
`0.214980 ≤ c₁ ≤ 0.214982`, and exact ceiling evaluations `6 ≠ 5` (`5 = h*(8)` is
`optimal_threshold_n8_eq_5`), `17`, `117`, `156`,
and `201` at `n = 8, 28, 220, 296, 384`, with zero free `z` parameter or external analytic
premises. -/
theorem elton_five_ceilings_unconditional_of_shepp_and_zeta
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_root : sheppFn α = 0) :
    let z : ℝ := (riemannZeta (-1 / 2 : ℂ)).re
    let c₁ : ℝ := (-2 * z) * Real.sqrt (α / Real.pi)
    (riemannZeta (-1 / 2 : ℂ) = (z : ℂ)) ∧
    (-(2078865 : ℝ) / 10 ^ 7 ≤ z ∧ z ≤ -(2078856 : ℝ) / 10 ^ 7) ∧
    ((214980 : ℝ) / 10 ^ 6 ≤ c₁ ∧ c₁ ≤ (214982 : ℝ) / 10 ^ 6) ∧
    (5 < eltonThreeTerm α c₁ 8 ∧ eltonThreeTerm α c₁ 8 ≤ 6 ∧
      Nat.ceil (eltonThreeTerm α c₁ 8) = 6 ∧ Int.ceil (eltonThreeTerm α c₁ 8) = 6 ∧
      Nat.ceil (eltonThreeTerm α c₁ 8) ≠ 5) ∧
    (16 < eltonThreeTerm α c₁ 28 ∧ eltonThreeTerm α c₁ 28 ≤ 17 ∧
      Nat.ceil (eltonThreeTerm α c₁ 28) = 17 ∧ Int.ceil (eltonThreeTerm α c₁ 28) = 17) ∧
    (116 < eltonThreeTerm α c₁ 220 ∧ eltonThreeTerm α c₁ 220 ≤ 117 ∧
      Nat.ceil (eltonThreeTerm α c₁ 220) = 117 ∧ Int.ceil (eltonThreeTerm α c₁ 220) = 117) ∧
    (155 < eltonThreeTerm α c₁ 296 ∧ eltonThreeTerm α c₁ 296 ≤ 156 ∧
      Nat.ceil (eltonThreeTerm α c₁ 296) = 156 ∧ Int.ceil (eltonThreeTerm α c₁ 296) = 156) ∧
    (200 < eltonThreeTerm α c₁ 384 ∧ eltonThreeTerm α c₁ 384 ≤ 201 ∧
      Nat.ceil (eltonThreeTerm α c₁ 384) = 201 ∧ Int.ceil (eltonThreeTerm α c₁ 384) = 201) := by
  intro z c₁
  rcases riemannZeta_neg_half_enclosure with ⟨hz_real, hz_lo, hz_hi⟩
  change -(2078865 : ℝ) / 10 ^ 7 ≤ z at hz_lo
  change z ≤ -(2078856 : ℝ) / 10 ^ 7 at hz_hi
  rcases (shepp_root_enclosure_12d).2.2.2.2 α hα_nn hα_root with ⟨hα_lt, hα_gt⟩
  have hα_lo : (839923675692 : ℝ) / 10 ^ 12 ≤ α := hα_lt.le
  have hα_hi : α ≤ (839923675693 : ℝ) / 10 ^ 12 := hα_gt.le
  rcases pi_enclosure_14d with ⟨hpi_lo, hpi_hi⟩
  have hpi_pos : 0 < Real.pi := by linarith
  have hα_pos : 0 < α := by linarith
  have hneg2z_lo : (4157712 : ℝ) / 10 ^ 7 ≤ -2 * z := by linarith
  have hneg2z_hi : -2 * z ≤ (4157730 : ℝ) / 10 ^ 7 := by linarith
  have hc1_nn : 0 ≤ c₁ := by
    dsimp only [c₁]
    exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hc1_sq : c₁ ^ 2 = (-2 * z) ^ 2 * (α / Real.pi) := by
    dsimp only [c₁]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hratio_lo :
      ((839923675692 : ℝ) / 10 ^ 12) / ((314159265358980 : ℝ) / 10 ^ 14) ≤ α / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi_pos]
    nlinarith
  have hratio_hi :
      α / Real.pi ≤ ((839923675693 : ℝ) / 10 ^ 12) / ((314159265358979 : ℝ) / 10 ^ 14) := by
    rw [div_le_div_iff₀ hpi_pos (by norm_num)]
    nlinarith
  have hc1_lo : (214980 : ℝ) / 10 ^ 6 ≤ c₁ := by
    have hsq_num : ((214980 : ℝ) / 10 ^ 6) ^ 2 ≤
        ((4157712 : ℝ) / 10 ^ 7) ^ 2 *
          (((839923675692 : ℝ) / 10 ^ 12) / ((314159265358980 : ℝ) / 10 ^ 14)) := by
      norm_num
    have hsq_z : ((4157712 : ℝ) / 10 ^ 7) ^ 2 ≤ (-2 * z) ^ 2 := by nlinarith
    have hsq_le : ((214980 : ℝ) / 10 ^ 6) ^ 2 ≤ c₁ ^ 2 := by
      rw [hc1_sq]
      exact le_trans hsq_num (mul_le_mul hsq_z hratio_lo (by positivity) (by positivity))
    nlinarith
  have hc1_hi : c₁ ≤ (214982 : ℝ) / 10 ^ 6 := by
    have hsq_num :
        ((4157730 : ℝ) / 10 ^ 7) ^ 2 *
          (((839923675693 : ℝ) / 10 ^ 12) / ((314159265358979 : ℝ) / 10 ^ 14)) ≤
        ((214982 : ℝ) / 10 ^ 6) ^ 2 := by
      norm_num
    have hsq_z : (-2 * z) ^ 2 ≤ ((4157730 : ℝ) / 10 ^ 7) ^ 2 := by nlinarith
    have hsq_le : c₁ ^ 2 ≤ ((214982 : ℝ) / 10 ^ 6) ^ 2 := by
      rw [hc1_sq]
      exact le_trans (mul_le_mul hsq_z hratio_hi (by positivity) (by positivity)) hsq_num
    nlinarith
  have h8 := eltonThreeTerm_ceil_of_box (n := 8) (k := 5)
    (αLo := 839923675692 / 10 ^ 12) (αHi := 839923675693 / 10 ^ 12)
    (cLo := 214980 / 10 ^ 6) (cHi := 214982 / 10 ^ 6)
    (sLo := 28284 / 10000) (sHi := 28285 / 10000)
    (qLo := 5946 / 10000) (qHi := 5947 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hα_lo hα_hi hc1_lo hc1_hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h28 := eltonThreeTerm_ceil_of_box (n := 28) (k := 16)
    (αLo := 839923675692 / 10 ^ 12) (αHi := 839923675693 / 10 ^ 12)
    (cLo := 214980 / 10 ^ 6) (cHi := 214982 / 10 ^ 6)
    (sLo := 52915 / 10000) (sHi := 52916 / 10000)
    (qLo := 10000 / 23004) (qHi := 10000 / 23003)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hα_lo hα_hi hc1_lo hc1_hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h220 := eltonThreeTerm_ceil_of_box (n := 220) (k := 116)
    (αLo := 839923675692 / 10 ^ 12) (αHi := 839923675693 / 10 ^ 12)
    (cLo := 214980 / 10 ^ 6) (cHi := 214982 / 10 ^ 6)
    (sLo := 148323 / 10000) (sHi := 148324 / 10000)
    (qLo := 10000 / 38513) (qHi := 10000 / 38512)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hα_lo hα_hi hc1_lo hc1_hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h296 := eltonThreeTerm_ceil_of_box (n := 296) (k := 155)
    (αLo := 839923675692 / 10 ^ 12) (αHi := 839923675693 / 10 ^ 12)
    (cLo := 214980 / 10 ^ 6) (cHi := 214982 / 10 ^ 6)
    (sLo := 172046 / 10000) (sHi := 172047 / 10000)
    (qLo := 10000 / 41479) (qHi := 10000 / 41478)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hα_lo hα_hi hc1_lo hc1_hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h384 := eltonThreeTerm_ceil_of_box (n := 384) (k := 200)
    (αLo := 839923675692 / 10 ^ 12) (αHi := 839923675693 / 10 ^ 12)
    (cLo := 214980 / 10 ^ 6) (cHi := 214982 / 10 ^ 6)
    (sLo := 195959 / 10000) (sHi := 195960 / 10000)
    (qLo := 10000 / 44268) (qHi := 10000 / 44267)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hα_lo hα_hi hc1_lo hc1_hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h8 h28 h220 h296 h384
  exact ⟨hz_real, ⟨hz_lo, hz_hi⟩, ⟨hc1_lo, hc1_hi⟩,
    ⟨h8.1, h8.2.1, h8.2.2.1, h8.2.2.2, by omega⟩, h28, h220, h296, h384⟩

end ChowRobbins
