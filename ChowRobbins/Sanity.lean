/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChowRobbins.ModelAndOST
public import ChowRobbins.SupermartingaleSOS
public import ChowRobbins.CatalanAndWallisToss
public import ChowRobbins.CrossingBarrierAndElton
public import ChowRobbins.E3RadicalsCore
public import ChowRobbins.E3Radicals
public import ChowRobbins.E1TaylorCore
public import ChowRobbins.E1TaylorShard0
public import ChowRobbins.E1TaylorShard1
public import ChowRobbins.E1TaylorShard2
public import ChowRobbins.E1TaylorShard3
public import ChowRobbins.E1TaylorClosure
public import ChowRobbins.E3ZetaUnconditional

import Mathlib.Tactic

/-!
# Sanity Witnesses and Definition Tests for `ChowRobbins`

Kernel-checked witnesses and positive/negative definition tests for every compared theorem
and every public definition on the Trusted Definition Surface of `Challenge.lean`.
Zero `sorry`, zero `native_decide`, standard axioms only.
Generated and checked by AI systems.
-/

@[expose] public section

namespace ChowRobbins.Sanity

open ChowRobbins

/-! ## 1. Hypothesis-Satisfiability Witnesses for Compared Theorems -/

theorem treePayoff_eq_uniform_avg_nonvacuous :
    ∃ (k : ℕ) (_ : StoppingTree k) (_ _ : ℕ), True :=
  ⟨0, .stop, 0, 1, trivial⟩

theorem treePayoff_le_valHoriz_nonvacuous :
    ∃ (k : ℕ) (_ : StoppingTree k) (_ _ : ℕ), True :=
  ⟨0, .stop, 0, 1, trivial⟩

theorem treePayoff_optTree_nonvacuous :
    ∃ (_ _ _ : ℕ), True :=
  ⟨0, 0, 1, trivial⟩

theorem valAt_bellman_nonvacuous :
    ∃ (h n : ℕ) (_ : h ≤ n), True :=
  ⟨0, 1, Nat.zero_le 1, trivial⟩

theorem chowRobbinsVal_bellman_nonvacuous :
    ∃ (h t : ℕ) (_ : 1 ≤ h + t), True :=
  ⟨1, 0, le_rfl, trivial⟩

theorem chowRobbinsVal_mono_heads_nonvacuous :
    ∃ (_ _ : ℕ), True :=
  ⟨0, 0, trivial⟩

theorem half_le_valAt_nonvacuous :
    ∃ (h n : ℕ) (_ : 1 ≤ n) (_ : h ≤ n), True :=
  ⟨0, 1, le_rfl, Nat.zero_le 1, trivial⟩

theorem half_le_contAt_nonvacuous :
    ∃ (h n : ℕ) (_ : h ≤ n), True :=
  ⟨0, 1, Nat.zero_le 1, trivial⟩

theorem nonneg_supermartingale_ost_rule_nonvacuous :
    ∃ (M_proc : ℕ → ℤ → ℝ) (N : ℕ)
      (_ : ∀ m ≥ N, ∀ S : ℤ, 0 ≤ M_proc m S)
      (_ : ∀ m ≥ N, ∀ h ≤ m, (h : ℝ) / m ≤ M_proc m (2 * (h : ℤ) - m))
      (_ : ∀ m ≥ N, ∀ S : ℤ,
        (M_proc (m + 1) (S + 1) + M_proc (m + 1) (S - 1)) / 2 ≤ M_proc m S)
      (_ : ℕ) (_ : StoppingRule) (h m : ℕ) (_ : N ≤ m) (_ : h ≤ m), True :=
  ⟨fun _ _ => 1, 1,
    fun _ _ _ => zero_le_one,
    fun _ _ _ hle => div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity),
    fun _ _ _ => by norm_num,
    0, fun _ _ => true, 0, 1, le_rfl, Nat.zero_le 1, trivial⟩

theorem nonneg_supermartingale_ost_upper_nonvacuous :
    ∃ (M_proc : ℕ → ℤ → ℝ) (N h : ℕ) (_ : h ≤ N)
      (_ : ∀ m ≥ N, ∀ S : ℤ, 0 ≤ M_proc m S)
      (_ : ∀ m ≥ N, ∀ h' ≤ m, (h' : ℝ) / m ≤ M_proc m (2 * (h' : ℤ) - m))
      (_ : ∀ m ≥ N, ∀ S : ℤ,
        (M_proc (m + 1) (S + 1) + M_proc (m + 1) (S - 1)) / 2 ≤ M_proc m S), True :=
  ⟨fun _ _ => 1, 1, 0, Nat.zero_le 1,
    fun _ _ _ => zero_le_one,
    fun _ _ _ hle => div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity),
    fun _ _ _ => by norm_num,
    trivial⟩

theorem stop_of_real_supermartingale_tangent_nonvacuous :
    ∃ (ψ : ℕ → ℝ → ℝ) (n h : ℕ) (s₀ : ℝ)
      (_ : 1 ≤ n) (_ : h ≤ n)
      (_ : s₀ ≤ 2 * (h : ℝ) - (n : ℝ))
      (_ : ∀ m ≥ n + 1, ∀ S : ℝ, S / (m : ℝ) ≤ ψ m S)
      (_ : ∀ m ≥ n + 1, ∀ S : ℝ, (ψ (m + 1) (S + 1) + ψ (m + 1) (S - 1)) / 2 ≤ ψ m S)
      (_ : ψ n s₀ ≤ s₀ / (n : ℝ))
      (_ : (ψ (n + 1) (s₀ + 1) + ψ (n + 1) (s₀ - 1)) / 2 < ψ n s₀), True :=
  ⟨psi6, 1, 1, (7 / 8 : ℝ) * Real.sqrt ((1 : ℕ) : ℝ),
    le_rfl, le_rfl,
    by rw [Nat.cast_one, Real.sqrt_one]; norm_num,
    fun m hm S => psi6_majorizes (by omega) S,
    fun m hm S => le_of_lt (psi6_strict_supermartingale (by omega) S),
    le_of_eq (psi6_tangent_seven_eighths le_rfl),
    psi6_strict_supermartingale le_rfl ((7 / 8 : ℝ) * Real.sqrt ((1 : ℕ) : ℝ)),
    trivial⟩

theorem backward_upper_from_horizon_nonvacuous :
    ∃ (U : ℕ → ℕ → ℝ) (n₀ N : ℕ)
      (_ : ∀ h ≤ N, valAt h N ≤ U N h)
      (_ : ∀ n, n₀ ≤ n → n < N → ∀ h ≤ n, backwardStep n (U (n + 1)) h ≤ U n h)
      (n h : ℕ) (_ : n₀ ≤ n) (_ : n ≤ N) (_ : h ≤ n), True :=
  ⟨fun _ _ => 1, 1, 2,
    fun _ hle => valAt_le_one hle,
    fun _ _ _ _ hle => by
      unfold backwardStep
      exact max_le (div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity)) (by norm_num),
    1, 1, le_rfl, by omega, le_rfl, trivial⟩

theorem phiB_pos_nonvacuous :
    ∃ (b : ℝ) (m : ℕ) (_ : 2 ≤ b) (_ : 1 ≤ m) (_ : ℝ), True :=
  ⟨2, 1, le_rfl, le_rfl, 0, trivial⟩

theorem phiB_majorizes_nonvacuous :
    ∃ (b : ℝ) (m : ℕ) (_ : 2 ≤ b) (_ : 1 ≤ m) (_ : ℝ), True :=
  ⟨2, 1, le_rfl, le_rfl, 0, trivial⟩

theorem phiB_strict_supermartingale_nonvacuous :
    ∃ (b : ℝ) (m : ℕ) (_ : 2 ≤ b) (_ : 1 ≤ m) (_ : ℝ), True :=
  ⟨2, 1, le_rfl, le_rfl, 0, trivial⟩

theorem closed_form_stop_quadratic_nonvacuous :
    ∃ (h n : ℕ) (_ : 1 ≤ n) (_ : h ≤ n)
      (_ : 0 < 2 * (h : ℤ) - (n : ℤ))
      (_ : 2 * (n : ℤ) + 1 ≤ (2 * (h : ℤ) - (n : ℤ)) ^ 2), True :=
  ⟨3, 3, by omega, le_rfl, by norm_num, by norm_num, trivial⟩

theorem psi3_pos_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : ℝ), True :=
  ⟨1, le_rfl, 0, trivial⟩

theorem psi3_majorizes_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : ℝ), True :=
  ⟨1, le_rfl, 0, trivial⟩

theorem psi3_strict_supermartingale_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : ℝ), True :=
  ⟨1, le_rfl, 0, trivial⟩

theorem psi4_pos_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : ℝ), True :=
  ⟨1, le_rfl, 0, trivial⟩

theorem psi4_majorizes_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : ℝ), True :=
  ⟨1, le_rfl, 0, trivial⟩

theorem psi4_strict_supermartingale_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : ℝ), True :=
  ⟨1, le_rfl, 0, trivial⟩

theorem deg2_shepp_supermartingale_ge_sqrt2_nonvacuous :
    ∃ (a₂ a₁ a₀ t₀ : ℝ)
      (_ : 0 < t₀)
      (_ : ∀ t : ℝ, t ≤ a₂ * t ^ 2 + a₁ * t + a₀)
      (_ : a₂ * t₀ ^ 2 + a₁ * t₀ + a₀ = t₀)
      (_ : ∀ t : ℝ, 2 * a₂ - t * (2 * a₂ * t + a₁) - (a₂ * t ^ 2 + a₁ * t + a₀) ≤ 0), True := by
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hpos
  refine ⟨1 / (2 * Real.sqrt 2), 0, Real.sqrt 2 / 2, Real.sqrt 2, hpos, ?_, ?_, ?_, trivial⟩
  · intro t
    have hnn : 0 ≤ (t - Real.sqrt 2) ^ 2 / (2 * Real.sqrt 2) := by positivity
    have heq :
        1 / (2 * Real.sqrt 2) * t ^ 2 + 0 * t + Real.sqrt 2 / 2 - t =
          (t - Real.sqrt 2) ^ 2 / (2 * Real.sqrt 2) := by
      field_simp
      nlinarith [hsq]
    linarith
  · field_simp
    nlinarith [hsq]
  · intro t
    have hnn : 0 ≤ 3 * t ^ 2 / (2 * Real.sqrt 2) := by positivity
    have heq :
        2 * (1 / (2 * Real.sqrt 2)) - t * (2 * (1 / (2 * Real.sqrt 2)) * t + 0) -
            (1 / (2 * Real.sqrt 2) * t ^ 2 + 0 * t + Real.sqrt 2 / 2) =
          -(3 * t ^ 2 / (2 * Real.sqrt 2)) := by
      field_simp
      nlinarith [hsq]
    linarith

theorem psi6_pos_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : ℝ), True :=
  ⟨1, le_rfl, 0, trivial⟩

theorem psi6_majorizes_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : ℝ), True :=
  ⟨1, le_rfl, 0, trivial⟩

theorem psi6_tangent_seven_eighths_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m), True :=
  ⟨1, le_rfl, trivial⟩

theorem psi6_strict_supermartingale_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : ℝ), True :=
  ⟨1, le_rfl, 0, trivial⟩

theorem closed_form_stop_seven_eighths_nonvacuous :
    ∃ (h n : ℕ) (_ : 1 ≤ n) (_ : h ≤ n)
      (_ : 0 < 2 * (h : ℤ) - (n : ℤ))
      (_ : 49 * (n : ℤ) ≤ 64 * (2 * (h : ℤ) - (n : ℤ)) ^ 2), True :=
  ⟨1, 1, le_rfl, le_rfl, by norm_num, by norm_num, trivial⟩

theorem certifies53Dyadic_sound_nonvacuous :
    ∃ (mode : EnvelopeMode) (N : ℕ) (_ : certifies53Dyadic mode N = true), True :=
  ⟨.B6, 27, certifies53Dyadic_B6_27, trivial⟩

theorem strictMonoOn_jIntegrand_nonvacuous :
    ∃ (r n : ℕ) (_ : 1 ≤ r) (_ : 1 ≤ n), True :=
  ⟨1, 1, le_rfl, le_rfl, trivial⟩

theorem JInt_lt_right_riemann_sum_nonvacuous :
    ∃ (r n G : ℕ) (_ : 1 ≤ r) (_ : 1 ≤ n) (_ : 1 ≤ G), True :=
  ⟨1, 1, 1, le_rfl, le_rfl, le_rfl, trivial⟩

theorem JInt_two_term_recurrence_nonvacuous :
    ∃ (r n : ℕ) (_ : 1 ≤ r) (_ : 1 ≤ n), True :=
  ⟨1, 1, le_rfl, le_rfl, trivial⟩

theorem JInt_one_odd_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m), True :=
  ⟨1, le_rfl, trivial⟩

theorem JInt_one_even_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m), True :=
  ⟨1, le_rfl, trivial⟩

theorem JInt_parity_dichotomy_nonvacuous :
    ∃ (r n : ℕ) (_ : 1 ≤ r) (_ : r < n), True :=
  ⟨1, 2, le_rfl, by decide, trivial⟩

theorem phiHit_martingale_nonvacuous :
    ∃ (m k : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ k), True :=
  ⟨1, 1, le_rfl, le_rfl, trivial⟩

theorem phiHit_eq_one_sub_mul_JInt_nonvacuous :
    ∃ (r n : ℕ) (_ : 1 ≤ r) (_ : 1 ≤ n), True :=
  ⟨1, 1, le_rfl, le_rfl, trivial⟩

theorem first_passage_payoff_le_contAt_nonvacuous :
    ∃ (h n r : ℕ) (_ : 1 ≤ n) (_ : h ≤ n) (_ : 1 ≤ r), True :=
  ⟨0, 1, 1, le_rfl, Nat.zero_le 1, le_rfl, trivial⟩

theorem strict_toss_of_first_passage_nonvacuous :
    ∃ (h n r : ℕ) (_ : 1 ≤ n) (_ : h ≤ n) (_ : 1 ≤ r)
      (_ : ((2 * (h : ℤ) - (n : ℤ) + (r : ℤ) : ℤ) : ℝ) * JInt r n < 1), True :=
  ⟨0, 1, 1, le_rfl, Nat.zero_le 1, le_rfl, by norm_num, trivial⟩

theorem strict_toss_of_nonpos_excess_nonvacuous :
    ∃ (h n : ℕ) (_ : 1 ≤ n) (_ : 2 * h ≤ n), True :=
  ⟨0, 1, le_rfl, by decide, trivial⟩

theorem wallisB_ratio_nonvacuous :
    ∃ (_ : ℕ), True :=
  ⟨0, trivial⟩

theorem unconditional_wallis_toss_ge_19_nonvacuous :
    ∃ (h n : ℕ) (_ : 19 ≤ n) (_ : h ≤ n)
      (_ : 2 * (h : ℤ) - (n : ℤ) ≤ (Nat.sqrt (7 * n / 11) : ℤ) - 2), True :=
  ⟨0, 19, le_rfl, Nat.zero_le 19, by omega, trivial⟩

theorem horizontal_barrier_no_go_sqrt_two_div_pi_nonvacuous :
    ∃ (r n : ℕ) (s : ℝ) (_ : 1 ≤ r) (_ : 1 ≤ n)
      (_ : Real.sqrt (2 / Real.pi * (n : ℝ)) ≤ s), True :=
  ⟨1, 1, Real.sqrt (2 / Real.pi * ((1 : ℕ) : ℝ)), le_rfl, le_rfl, le_rfl, trivial⟩

theorem uTail_pos_nonvacuous :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : ℝ), True :=
  ⟨1, le_rfl, 0, trivial⟩

theorem uTail_majorizes_nonvacuous :
    ∃ (m : ℕ) (S : ℝ) (_ : 1000 ≤ m) (_ : S ≤ Real.sqrt (2 * (m : ℝ) + 1)), True :=
  ⟨1000, 0, le_rfl, Real.sqrt_nonneg _, trivial⟩

theorem uTail_drift_nonneg_nonvacuous :
    ∃ (m : ℕ) (S : ℝ) (_ : 1 ≤ m) (_ : 0 ≤ S), True :=
  ⟨1, 0, le_rfl, le_rfl, trivial⟩

theorem uTail_drift_left_tail_nonvacuous :
    ∃ (m : ℕ) (S : ℝ) (_ : 1 ≤ m) (_ : S ≤ -2 * Real.sqrt (m : ℝ)), True :=
  ⟨1, -2 * Real.sqrt ((1 : ℕ) : ℝ), le_rfl, le_rfl, trivial⟩

theorem sheppPolyOp_even_nonvacuous :
    ∃ (_ : ℕ), True :=
  ⟨0, trivial⟩

theorem sheppPolyOp_even_eval_nonpos_nonvacuous :
    ∃ (_ : ℕ) (_ : ℝ), True :=
  ⟨0, 0, trivial⟩

theorem sheppPolyOp_odd_nonvacuous :
    ∃ (_ : ℕ), True :=
  ⟨0, trivial⟩

theorem taylor_lagrange_discrete_drift_nonvacuous :
    ∃ (p : Polynomial ℝ) (N m : ℕ) (zMin zMax S M4 Mtime Mshift : ℝ)
      (_ : 1 ≤ N) (_ : N ≤ m) (_ : zMin < 0) (_ : 0 < zMax)
      (_ : S / Real.sqrt (m : ℝ) ∈ Set.Icc zMin zMax)
      (_ : ∀ ξ ∈ Set.Icc (zMin - 1 / Real.sqrt ((N : ℝ) + 1)) (zMax + 1 / Real.sqrt ((N : ℝ) + 1)),
        |(Polynomial.derivative^[4] p).eval ξ| ≤ M4)
      (_ : ∀ ζ ∈ Set.Icc zMin zMax,
        |3 * p.eval ζ + 5 * ζ * (Polynomial.derivative p).eval ζ +
          ζ ^ 2 * (Polynomial.derivative^[2] p).eval ζ| ≤ Mtime)
      (_ : ∀ ζ ∈ Set.Icc zMin zMax,
        |3 * (Polynomial.derivative^[2] p).eval ζ +
          ζ * (Polynomial.derivative^[3] p).eval ζ| ≤ Mshift), True :=
  ⟨0, 1, 1, -1, 1, 0, 0, 0, 0,
    le_rfl, le_rfl, by norm_num, by norm_num,
    by rw [zero_div]; exact ⟨by norm_num, by norm_num⟩,
    fun ξ _ => by
      change |(Polynomial.derivative (Polynomial.derivative
        (Polynomial.derivative (Polynomial.derivative (0 : Polynomial ℝ))))).eval ξ| ≤ 0
      simp,
    fun ζ _ => by
      change |3 * (0 : Polynomial ℝ).eval ζ + 5 * ζ * (Polynomial.derivative (0 : Polynomial ℝ)).eval ζ +
        ζ ^ 2 * (Polynomial.derivative (Polynomial.derivative (0 : Polynomial ℝ))).eval ζ| ≤ 0
      simp,
    fun ζ _ => by
      change |3 * (Polynomial.derivative (Polynomial.derivative (0 : Polynomial ℝ))).eval ζ +
        ζ * (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative (0 : Polynomial ℝ)))).eval ζ| ≤ 0
      simp,
    trivial⟩

theorem crossing_pigeonhole_tightness_both_parities_nonvacuous :
    ∃ (α γ C : ℝ) (R R' : ℝ → ℝ)
      (_ : 0 < α) (_ : 0 < γ) (_ : γ < 1 / 2) (_ : 0 < C)
      (_ : ∃ t₀ : ℝ, 0 < t₀ ∧ (∀ t ≥ t₀, HasDerivAt R (R' t) t) ∧
        Filter.Tendsto (fun t : ℝ => Real.sqrt t * R' t) Filter.atTop (nhds 0)), True :=
  ⟨1, 1 / 4, 1, fun _ => 0, fun _ => 0,
    zero_lt_one, by norm_num, by norm_num, zero_lt_one,
    ⟨1, zero_lt_one, fun t _ => hasDerivAt_const t (0 : ℝ), by simp⟩,
    trivial⟩

theorem crossing_pigeonhole_tightness_total_nonvacuous :
    ∃ (α γ C : ℝ) (R R' : ℝ → ℝ)
      (_ : 0 < α) (_ : 0 < γ) (_ : γ < 1 / 2) (_ : 0 < C)
      (_ : ∃ t₀ : ℝ, 0 < t₀ ∧ (∀ t ≥ t₀, HasDerivAt R (R' t) t) ∧
        Filter.Tendsto (fun t : ℝ => Real.sqrt t * R' t) Filter.atTop (nhds 0)), True :=
  ⟨1, 1 / 4, 1, fun _ => 0, fun _ => 0,
    zero_lt_one, by norm_num, by norm_num, zero_lt_one,
    ⟨1, zero_lt_one, fun t _ => hasDerivAt_const t (0 : ℝ), by simp⟩,
    trivial⟩

theorem crossing_pigeonhole_elton_17_24_nonvacuous :
    ∃ (α _ C : ℝ) (_ : 0 < α) (_ : 0 < C), True :=
  ⟨1, 0, 1, zero_lt_one, zero_lt_one, trivial⟩

/-- `optimal_threshold_n8_eq_5` is a 0-binder conjunction containing inner universal
quantifiers (`∀ h ≤ 4` and `∀ h, 5 ≤ h → h ≤ 8`), witnessed directly at `h = 4` and `h = 5`. -/
theorem optimal_threshold_n8_eq_5_nonvacuous :
    (∃ (h : ℕ) (_ : h ≤ 4), (h : ℝ) / 8 < contAt h 8) ∧
      (∃ (h : ℕ) (_ : 5 ≤ h) (_ : h ≤ 8), contAt h 8 < (h : ℝ) / 8) :=
  ⟨⟨4, le_rfl, optimal_threshold_n8_eq_5.2.2.1 4 le_rfl⟩,
   ⟨5, le_rfl, by omega, optimal_threshold_n8_eq_5.2.2.2.1 5 le_rfl (by omega)⟩⟩

theorem elton_three_term_ceiling_counterexample_n8_nonvacuous :
    ∃ (α c₁ : ℝ)
      (_ : (839923675692 / 10 ^ 12 : ℝ) ≤ α)
      (_ : α ≤ (839923675693 / 10 ^ 12 : ℝ))
      (_ : (214981299571 / 10 ^ 12 : ℝ) ≤ c₁)
      (_ : c₁ ≤ (214981299574 / 10 ^ 12 : ℝ)), True :=
  ⟨839923675692 / 10 ^ 12, 214981299571 / 10 ^ 12,
    le_rfl, by norm_num, le_rfl, by norm_num, trivial⟩

theorem swarMax_eq_pack_max_nonvacuous :
    ∃ (cnt : ℕ) (a b : ℕ → ℕ)
      (_ : ∀ k < cnt, a k < 2 ^ swarValBits)
      (_ : ∀ k < cnt, b k < 2 ^ swarValBits), True :=
  ⟨1, fun _ => 0, fun _ => 0,
    fun _ _ => Nat.pow_pos (by decide : 0 < 2),
    fun _ _ => Nat.pow_pos (by decide : 0 < 2),
    trivial⟩

theorem swarMax_slot_eq_nonvacuous :
    ∃ (cnt k : ℕ) (a b : ℕ → ℕ)
      (_ : k < cnt)
      (_ : ∀ j < cnt, a j < 2 ^ swarValBits)
      (_ : ∀ j < cnt, b j < 2 ^ swarValBits), True :=
  ⟨1, 0, fun _ => 0, fun _ => 0, by decide,
    fun _ _ => Nat.pow_pos (by decide : 0 < 2),
    fun _ _ => Nat.pow_pos (by decide : 0 < 2),
    trivial⟩

theorem swarHalveFloor_eq_nonvacuous :
    ∃ (cnt : ℕ) (u v : ℕ → ℕ)
      (_ : ∀ k < cnt, u k ≤ 2 ^ 64)
      (_ : ∀ k < cnt, v k ≤ 2 ^ 64), True :=
  ⟨1, fun _ => 0, fun _ => 0, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, trivial⟩

theorem swarHalveCeil_eq_nonvacuous :
    ∃ (cnt : ℕ) (u v : ℕ → ℕ)
      (_ : ∀ k < cnt, u k ≤ 2 ^ 64)
      (_ : ∀ k < cnt, v k ≤ 2 ^ 64), True :=
  ⟨1, fun _ => 0, fun _ => 0, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, trivial⟩

theorem swarRamp_sound_nonvacuous :
    ∃ (n _ _ : ℕ) (_ : 1 ≤ n), True :=
  ⟨1, 0, 0, le_rfl, trivial⟩

/-! ## 2. Affirmative and Negative Definition Tests (Full Trusted Definition Surface) -/

-- ModelAndOST definitions
theorem stoppingTree_and_treePayoff_aff :
    treePayoff (StoppingTree.stop (k := 0)) 1 2 = (1 : ℝ) / 2 := by
  unfold treePayoff
  norm_num

theorem stoppingTree_and_treePayoff_neg :
    treePayoff (StoppingTree.stop (k := 0)) 1 2 ≠ 0 := by
  unfold treePayoff
  norm_num

theorem treeStoppedState_aff :
    treeStoppedState (StoppingTree.stop (k := 0)) Fin.elim0 1 2 = (1, 2) := rfl

theorem treeStoppedState_neg :
    treeStoppedState (StoppingTree.stop (k := 0)) Fin.elim0 1 2 ≠ (0, 2) := by decide

theorem valHoriz_aff : valHoriz 0 1 2 = (1 : ℝ) / 2 := by
  unfold valHoriz
  norm_num

theorem valHoriz_neg : valHoriz 0 1 2 ≠ 0 := by
  unfold valHoriz
  norm_num

theorem optTree_aff : optTree 0 1 2 = StoppingTree.stop := rfl

theorem optTree_neg : treePayoff (optTree 0 1 2) 1 2 ≠ 0 := by
  unfold optTree treePayoff
  norm_num

theorem valAt_aff : valAt 1 1 = 1 := by
  have h1 : (1 : ℝ) ≤ valAt 1 1 := by
    simpa using payoff_le_valAt (h := 1) (n := 1) le_rfl
  exact le_antisymm (valAt_le_one le_rfl) h1

theorem valAt_neg : valAt 1 1 ≠ 0 := by
  rw [valAt_aff]
  norm_num

theorem contAt_aff : (1 / 2 : ℝ) ≤ contAt 0 1 :=
  half_le_contAt (Nat.zero_le 1)

theorem contAt_neg : contAt 0 1 ≠ 0 := by
  have h := contAt_aff
  linarith

theorem chowRobbinsVal_aff : chowRobbinsVal 5 3 = (5 : ℝ) / 8 :=
  chowRobbinsVal_five_three_eq_five_eighths

theorem chowRobbinsVal_neg : chowRobbinsVal 5 3 ≠ 0 := by
  rw [chowRobbinsVal_five_three_eq_five_eighths]
  norm_num

theorem contVal_aff : contVal 5 3 < (5 : ℝ) / 8 :=
  contVal_five_three_lt_five_eighths

theorem contVal_neg : contVal 5 3 ≠ (5 : ℝ) / 8 :=
  ne_of_lt contVal_five_three_lt_five_eighths

theorem shiftStoppingRule_aff :
    shiftStoppingRule true (fun _ _ => true) 0 Fin.elim0 = true := rfl

theorem shiftStoppingRule_neg :
    shiftStoppingRule true (fun _ _ => false) 0 Fin.elim0 ≠ true := by decide

theorem stoppedPayoffSum_aff :
    stoppedPayoffSum (fun _ _ => true) 0 1 2 = (1 : ℝ) / 2 := by
  simp only [stoppedPayoffSum, ↓reduceIte]
  norm_num

theorem stoppedPayoffSum_neg :
    stoppedPayoffSum (fun _ _ => true) 0 1 2 ≠ 0 := by
  simp only [stoppedPayoffSum, ↓reduceIte]
  norm_num

theorem backwardStep_aff : backwardStep 2 (fun _ => 0) 1 = (1 : ℝ) / 2 := by
  unfold backwardStep
  norm_num

theorem backwardStep_neg : backwardStep 2 (fun _ => 0) 1 ≠ 0 := by
  unfold backwardStep
  norm_num

-- SupermartingaleSOS definitions
theorem phiB_aff : 0 < phiB 2 1 0 := phiB_pos le_rfl le_rfl 0

theorem phiB_neg : phiB 2 1 0 ≠ 0 := ne_of_gt (phiB_pos le_rfl le_rfl 0)

theorem psi3_aff : 0 < psi3 1 0 := psi3_pos le_rfl 0

theorem psi3_neg : psi3 1 0 ≠ 0 := ne_of_gt (psi3_pos le_rfl 0)

theorem psi4_aff : 0 < psi4 1 0 := psi4_pos le_rfl 0

theorem psi4_neg : psi4 1 0 ≠ 0 := ne_of_gt (psi4_pos le_rfl 0)

theorem psi6_aff : 0 < psi6 1 0 := psi6_pos le_rfl 0

theorem psi6_neg : psi6 1 0 ≠ 0 := ne_of_gt (psi6_pos le_rfl 0)

theorem bitHalfGuess_aff : bitHalfGuess 0 0 1 = 1 := rfl

theorem bitHalfGuess_neg : bitHalfGuess 0 0 1 ≠ 0 := by decide

theorem isqrtNewton_aff : isqrtNewton 9 0 3 = 3 := rfl

theorem isqrtNewton_neg : isqrtNewton 9 0 3 ≠ 0 := by decide

theorem safeFloorSqrt_aff : 1 ≤ safeFloorSqrt 9 := safeFloorSqrt_pos (by decide)

theorem safeFloorSqrt_neg : safeFloorSqrt 9 ≠ 0 := by
  have h := safeFloorSqrt_aff
  omega

theorem envelopeMode_aff : EnvelopeMode.B2 = EnvelopeMode.B2 := rfl

theorem envelopeMode_neg : EnvelopeMode.B2 ≠ EnvelopeMode.B4 := by decide

theorem dyadicK_aff : dyadicK = 10 ^ 36 := rfl

theorem dyadicK_neg : dyadicK ≠ 0 := by
  unfold dyadicK
  exact pow_ne_zero 36 (by decide)

theorem dyadicQ_aff : dyadicQ = 10 ^ 20 := rfl

theorem dyadicQ_neg : dyadicQ ≠ 0 := by
  unfold dyadicQ
  exact pow_ne_zero 20 (by decide)

theorem natCeilDiv_aff : natCeilDiv 5 2 = 3 := rfl

theorem natCeilDiv_neg : natCeilDiv 5 2 ≠ 2 := by decide

theorem terminalCand_aff : 1 ≤ terminalCand .B2 1 1 := by
  have hv : (1 : ℝ) ≤ valAt 1 1 := by
    simpa using payoff_le_valAt (h := 1) (n := 1) le_rfl
  have hs := terminalCand_sound .B2 (N := 1) (h' := 1) le_rfl le_rfl
  have hK_pos : (0 : ℝ) < (dyadicK : ℝ) := by unfold dyadicK; positivity
  have hmin_le : ((min dyadicK (terminalCand .B2 1 1) : ℕ) : ℝ) ≤ (terminalCand .B2 1 1 : ℝ) := by
    exact_mod_cast min_le_right dyadicK (terminalCand .B2 1 1)
  have hKr : (dyadicK : ℝ) ≤ (terminalCand .B2 1 1 : ℝ) := by nlinarith
  have hKn : dyadicK ≤ terminalCand .B2 1 1 := by exact_mod_cast hKr
  have h1K : 1 ≤ dyadicK := by unfold dyadicK; exact Nat.one_le_pow 36 10 (by decide)
  omega

theorem terminalCand_neg : terminalCand .B2 1 1 ≠ 0 := by
  have h := terminalCand_aff
  omega

theorem buildTermRowAux_aff : buildTermRowAux (fun _ => 5) 0 10 [] = [5] := rfl

theorem buildTermRowAux_neg : buildTermRowAux (fun _ => 5) 0 10 [] ≠ [] := by decide

theorem buildTermRow_aff : (buildTermRow .B2 1).length = 2 :=
  (buildTermRow_sound .B2 le_rfl).1

theorem buildTermRow_neg : (buildTermRow .B2 1).length ≠ 0 := by
  rw [buildTermRow_aff]
  decide

theorem dpStepRowAux_aff : dpStepRowAux 1 2 0 [1, 1] = [2] := rfl

theorem dpStepRowAux_neg : dpStepRowAux 1 2 0 [1, 1] ≠ [] := by decide

theorem dpRunSteps_aff : dpRunSteps 0 5 10 [3] = ([3], 10) := rfl

theorem dpRunSteps_neg : dpRunSteps 0 5 10 [3] ≠ ([], 10) := by decide

theorem certifies53Dyadic_aff : certifies53Dyadic .B6 27 = true :=
  certifies53Dyadic_B6_27

theorem certifies53Dyadic_neg : certifies53Dyadic .B6 26 ≠ true := by
  rw [certifies53Dyadic_B6_26]
  decide

-- CatalanAndWallisToss definitions
theorem weierstrassSin_aff : weierstrassSin 1 = 1 := by
  unfold weierstrassSin
  norm_num

theorem weierstrassSin_neg : weierstrassSin 1 ≠ 0 := by
  rw [weierstrassSin_aff]
  norm_num

theorem jIntegrand_aff : jIntegrand 1 1 1 = 1 := by
  unfold jIntegrand weierstrassSin
  norm_num

theorem jIntegrand_neg : jIntegrand 1 1 1 ≠ 0 := by
  rw [jIntegrand_aff]
  norm_num

theorem JInt_aff : JInt 1 1 = Real.log 2 := JInt_one_one

theorem JInt_neg : JInt 1 1 ≠ 0 := ne_of_gt (JInt_pos le_rfl le_rfl)

theorem phiHitIntegrand_aff : phiHitIntegrand 1 0 0 = 2 := by
  unfold phiHitIntegrand weierstrassSin
  norm_num

theorem phiHitIntegrand_neg : phiHitIntegrand 1 0 0 ≠ 0 := by
  rw [phiHitIntegrand_aff]
  norm_num

theorem phiHit_aff : phiHit 1 0 = 1 := by
  simpa using phiHit_zero (m := 1) le_rfl

theorem phiHit_neg : phiHit 1 0 ≠ 0 := by
  rw [phiHit_aff]
  norm_num

theorem wallisB_aff : wallisB 0 = 4 := by
  unfold wallisB
  norm_num

theorem wallisB_neg : wallisB 0 ≠ 0 := by
  rw [wallisB_aff]
  norm_num

-- CrossingBarrierAndElton definitions
theorem uTail_aff : 0 < uTail 1 0 := uTail_pos le_rfl 0

theorem uTail_neg : uTail 1 0 ≠ 0 := ne_of_gt (uTail_pos le_rfl 0)

theorem sheppPolyOp_aff : sheppPolyOp 0 = 0 := by
  simp [sheppPolyOp]

theorem sheppPolyOp_neg : sheppPolyOp (sheppEvenPoly 0) ≠ 0 := by
  rw [sheppPolyOp_even 0]
  intro h
  have h0 := congrArg (Polynomial.eval (0 : ℝ)) h
  simp at h0

theorem sheppEvenPoly_aff : sheppEvenPoly 0 = 1 := by
  simp [sheppEvenPoly]

theorem sheppEvenPoly_neg : sheppEvenPoly 0 ≠ 0 := by
  rw [sheppEvenPoly_aff]
  exact one_ne_zero

theorem sheppOddPoly_aff : sheppOddPoly 0 = Polynomial.X := by
  simp [sheppOddPoly]

theorem sheppOddPoly_neg : sheppOddPoly 0 ≠ 0 := by
  rw [sheppOddPoly_aff]
  exact Polynomial.X_ne_zero

theorem polyAnsatz_aff : polyAnsatz 0 1 0 = 0 := by
  simp [polyAnsatz]

theorem polyAnsatz_neg : polyAnsatz 1 1 0 ≠ 0 := by
  unfold polyAnsatz
  simp only [Polynomial.eval_one, Nat.cast_one, Real.sqrt_one, div_one]
  exact one_ne_zero

theorem polyDiscreteDrift_aff : polyDiscreteDrift 0 1 0 = 0 := by
  simp [polyDiscreteDrift, polyAnsatz]

theorem polyDiscreteDrift_neg : polyDiscreteDrift 1 1 0 ≠ 0 := by
  unfold polyDiscreteDrift polyAnsatz
  intro h
  have h2_gt : (1 : ℝ) < Real.sqrt ((1 + 1 : ℕ) : ℝ) := by
    have hlt : (1 : ℝ) ^ 2 < ((1 + 1 : ℕ) : ℝ) := by norm_num
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)] using Real.sqrt_lt_sqrt (by norm_num) hlt
  have h2_pos : (0 : ℝ) < Real.sqrt ((1 + 1 : ℕ) : ℝ) := by linarith
  simp only [Polynomial.eval_one, Nat.cast_one, Real.sqrt_one, div_one] at h
  have heq : (1 : ℝ) / Real.sqrt ((1 + 1 : ℕ) : ℝ) = 1 := by linarith
  have hmul : (1 : ℝ) / Real.sqrt ((1 + 1 : ℕ) : ℝ) * Real.sqrt ((1 + 1 : ℕ) : ℝ) = 1 :=
    div_mul_cancel₀ 1 (ne_of_gt h2_pos)
  rw [heq, one_mul] at hmul
  linarith

theorem distToInt_aff : distToInt 0 = 0 :=
  le_antisymm (by simpa using distToInt_le_abs_sub 0 0) (distToInt_nonneg 0)

theorem distToInt_neg : distToInt (1 / 2 : ℝ) ≠ 0 := by
  intro h
  unfold distToInt at h
  rw [abs_eq_zero, sub_eq_zero] at h
  have h2 : (2 : ℝ) * (round (1 / 2 : ℝ) : ℝ) = 1 := by linarith
  have h3 : (2 * round (1 / 2 : ℝ) : ℤ) = 1 := by exact_mod_cast h2
  omega

theorem uncertainSetParity_aff :
    uncertainSetParity (fun _ => 0) 1 0 0 1 = ∅ := by
  unfold uncertainSetParity
  simp

theorem uncertainSetParity_neg :
    uncertainSetParity (fun _ => 0) 1 0 0 2 ≠ ∅ := by
  have hmem : (2 : ℕ) ∈ uncertainSetParity (fun _ => 0) 1 0 0 2 := by
    unfold uncertainSetParity
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by decide, ?_⟩
    rw [distToInt_aff, neg_zero, Real.rpow_zero]
    norm_num
  intro heq
  simp [heq] at hmem

theorem uncertainSet_aff :
    uncertainSet (fun _ => 0) 1 0 1 = ∅ := by
  unfold uncertainSet
  simp

theorem uncertainSet_neg :
    uncertainSet (fun _ => 0) 1 0 2 ≠ ∅ := by
  have hmem : (2 : ℕ) ∈ uncertainSet (fun _ => 0) 1 0 2 := by
    unfold uncertainSet
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, ?_⟩
    rw [distToInt_aff, neg_zero, Real.rpow_zero]
    norm_num
  intro heq
  simp [heq] at hmem

theorem approxThreshold_aff :
    approxThreshold 0 (fun _ => 0) 0 = -(1 / 4 : ℝ) := by
  unfold approxThreshold
  norm_num

theorem approxThreshold_neg :
    approxThreshold 0 (fun _ => 0) 0 ≠ 0 := by
  rw [approxThreshold_aff]
  norm_num

theorem eltonThreeTerm_aff :
    5 < eltonThreeTerm (839923675692 / 10 ^ 12) (214981299571 / 10 ^ 12) 8 :=
  (elton_three_term_ceiling_counterexample_n8 le_rfl (by norm_num) le_rfl (by norm_num)).1

theorem eltonThreeTerm_neg :
    eltonThreeTerm (839923675692 / 10 ^ 12) (214981299571 / 10 ^ 12) 8 ≠ 0 := by
  have h := eltonThreeTerm_aff
  linarith

theorem swarStride_aff : swarStride = 96 := rfl

theorem swarStride_neg : swarStride ≠ 0 := by decide

theorem swarValBits_aff : swarValBits = 66 := rfl

theorem swarValBits_neg : swarValBits ≠ 0 := by decide

theorem swarSlotMask_aff : swarSlotMask = 2 ^ 66 - 1 := rfl

theorem swarSlotMask_neg : swarSlotMask ≠ 0 := by
  unfold swarSlotMask swarValBits
  have h : 1 < 2 ^ 66 := Nat.one_lt_pow (by decide) (by decide)
  omega

theorem swarPack_aff : swarPack 0 (fun _ => 0) = 0 := by
  simp [swarPack]

theorem swarPack_neg : swarPack 1 (fun _ => 1) ≠ 0 := by
  unfold swarPack
  rw [Finset.sum_range_one]
  norm_num

theorem swarSlot_aff : swarSlot (swarPack 1 (fun _ => 5)) 0 = 5 :=
  swarSlot_pack (by decide) (fun _ _ => by unfold swarValBits; norm_num)

theorem swarSlot_neg : swarSlot (swarPack 1 (fun _ => 5)) 0 ≠ 0 := by
  rw [swarSlot_aff]
  decide

theorem swarOnes_aff : swarOnes 0 = 0 := by
  simp [swarOnes, swarPack]

theorem swarOnes_neg : swarOnes 1 ≠ 0 := by
  unfold swarOnes swarPack
  rw [Finset.sum_range_one]
  norm_num

theorem swarVmask_aff : swarVmask 0 = 0 := by
  simp [swarVmask, swarPack]

theorem swarVmask_neg : swarVmask 1 ≠ 0 := by
  unfold swarVmask swarPack swarSlotMask swarValBits
  rw [Finset.sum_range_one]
  simp only [Nat.zero_mul, pow_zero, mul_one]
  have h : 1 < 2 ^ 66 := Nat.one_lt_pow (by decide) (by decide)
  omega

theorem swarKeepMask_aff : swarKeepMask 0 = 0 := by
  simp [swarKeepMask, swarPack]

theorem swarKeepMask_neg : swarKeepMask 1 ≠ 0 := by
  unfold swarKeepMask swarPack swarStride
  rw [Finset.sum_range_one]
  simp only [Nat.zero_mul, pow_zero, mul_one]
  have h : 2 < 2 ^ 96 :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 2 ≤ 96))
  omega

theorem swarMax_aff :
    swarMax 0 (swarPack 0 (fun _ => 0)) (swarPack 0 (fun _ => 0)) = 0 := by
  rw [swarMax_eq_pack_max (by omega) (by omega)]
  simp [swarPack]

theorem swarMax_neg :
    swarMax 1 (swarPack 1 (fun _ => 1)) (swarPack 1 (fun _ => 0)) ≠ 0 := by
  rw [swarMax_eq_pack_max (fun _ _ => by unfold swarValBits; norm_num)
    (fun _ _ => by unfold swarValBits; norm_num)]
  unfold swarPack
  rw [Finset.sum_range_one]
  norm_num

/-! ## 3. Additional Hypothesis-Satisfiability Witnesses & Definition Tests -/

theorem upperDP_antitone_horizon_nonvacuous :
    ∃ (M_proc : ℕ → ℤ → ℝ) (n₀ N : ℕ)
      (_ : 1 ≤ n₀) (_ : n₀ ≤ N)
      (_ : ∀ m ≥ N, ∀ S : ℤ, 0 ≤ M_proc m S)
      (_ : ∀ m ≥ N, ∀ h ≤ m, (h : ℝ) / m ≤ M_proc m (2 * (h : ℤ) - m))
      (_ : ∀ m ≥ N, ∀ S : ℤ,
        (M_proc (m + 1) (S + 1) + M_proc (m + 1) (S - 1)) / 2 ≤ M_proc m S)
      (n h : ℕ) (_ : n₀ ≤ n) (_ : n ≤ N) (_ : h ≤ n), True :=
  ⟨fun _ _ => 1, 1, 1, le_rfl, le_rfl,
    fun _ _ _ => zero_le_one,
    fun _ _ _ hle => div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity),
    fun _ _ _ => by norm_num,
    1, 0, le_rfl, le_rfl, Nat.zero_le 1, trivial⟩

theorem certifies53Dyadic_step_mono_nonvacuous :
    ∃ (mode : EnvelopeMode) (N : ℕ) (_ : 9 ≤ N)
      (_ : ∀ h ≤ N,
        terminalCand mode (N + 1) h + terminalCand mode (N + 1) (h + 1) ≤
          2 * terminalCand mode N h)
      (_ : certifies53Dyadic mode N = true), True := by
  have hchk : checkTermSuperRange .B6 27 1 = true := by decide +kernel
  refine ⟨.B6, 27, by decide, fun h hh => ?_, certifies53Dyadic_B6_27, trivial⟩
  simpa [terminalCandWithRad_eq_B6] using
    checkTermSuperRange_spec .B6 1 27 hchk 27 le_rfl (by omega) h hh

theorem e3_zeta_and_c1_enclosure_of_euler_maclaurin_nonvacuous :
    ∃ (z α : ℝ)
      (_ : |z - ((∑ k ∈ Finset.Icc (1 : ℕ) 2500, Real.sqrt (k : ℝ)) -
          (2 * (50 : ℝ) ^ 3 / 3 + 25 + 1 / 1200 - 1 / (1920 * (50 : ℝ) ^ 5)))| ≤
        1 / (9216 * (50 : ℝ) ^ 9))
      (_ : (839923675692 : ℝ) / 10 ^ 12 ≤ α)
      (_ : α ≤ (839923675693 : ℝ) / 10 ^ 12), True :=
  ⟨(∑ k ∈ Finset.Icc (1 : ℕ) 2500, Real.sqrt (k : ℝ)) -
      (2 * (50 : ℝ) ^ 3 / 3 + 25 + 1 / 1200 - 1 / (1920 * (50 : ℝ) ^ 5)),
    (839923675692 : ℝ) / 10 ^ 12,
    by rw [sub_self, abs_zero]; positivity,
    le_rfl,
    by norm_num,
    trivial⟩

theorem gluedUpperVal_ge_valAt_nonvacuous :
    ∃ (pSup : Polynomial ℝ) (N₀ : ℕ) (M4 Mtime Mshift : ℝ)
      (_ : 10000 ≤ N₀)
      (_ : ∀ ξ ∈ Set.Icc (-(33 / 10 : ℝ) - 1 / Real.sqrt ((N₀ : ℝ) + 1))
          ((3 / 2 : ℝ) + 1 / Real.sqrt ((N₀ : ℝ) + 1)),
        |(Polynomial.derivative^[4] pSup).eval ξ| ≤ M4)
      (_ : ∀ ζ ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ),
        |3 * pSup.eval ζ + 5 * ζ * (Polynomial.derivative pSup).eval ζ +
          ζ ^ 2 * (Polynomial.derivative^[2] pSup).eval ζ| ≤ Mtime)
      (_ : ∀ ζ ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ),
        |3 * (Polynomial.derivative^[2] pSup).eval ζ +
          ζ * (Polynomial.derivative^[3] pSup).eval ζ| ≤ Mshift)
      (_ : ∀ z ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ),
        (sheppPolyOp pSup).eval z + (M4 + 3 * Mtime + 6 * Mshift) / (12 * (N₀ : ℝ)) ≤ 0)
      (_ : ∀ z ∈ Set.Icc (-(33 / 10 : ℝ)) (3 / 2 : ℝ), z ≤ pSup.eval z)
      (_ : ∀ z ∈ Set.Icc (-(33 / 10 : ℝ)) (-(31 / 10 : ℝ)), uTailProfile z ≤ pSup.eval z)
      (_ : ∀ z ∈ Set.Icc (-2 : ℝ) 0, pSup.eval z ≤ uTailProfile z)
      (m h : ℕ) (_ : N₀ ≤ m) (_ : h ≤ m), True := by
  let D : ℝ := (gluedUpperWitnessD : ℝ)
  have hD_pos : 0 < D := by dsimp only [D]; norm_num [gluedUpperWitnessD]
  let pSup : Polynomial ℝ := Polynomial.C (1 / D) * zpolyToPoly gluedUpperWitnessZ
  have hp_eval : ∀ z : ℝ, pSup.eval z = zpolyEval gluedUpperWitnessZ z / D := by
    intro z
    dsimp only [pSup]
    rw [Polynomial.eval_mul, Polynomial.eval_C, zpolyToPoly_eval]
    ring
  let qTime : Polynomial ℝ :=
    Polynomial.C (3 : ℝ) * pSup + Polynomial.C (5 : ℝ) * Polynomial.X * Polynomial.derivative pSup +
      Polynomial.X ^ 2 * Polynomial.derivative^[2] pSup
  let qShift : Polynomial ℝ :=
    Polynomial.C (3 : ℝ) * Polynomial.derivative^[2] pSup +
      Polynomial.X * Polynomial.derivative^[3] pSup
  rcases exists_polynomial_abs_bound (Polynomial.derivative^[4] pSup) (R := (5 : ℝ)) (by norm_num)
    with ⟨M4, _hM4_nn, hM4_b⟩
  rcases exists_polynomial_abs_bound qTime (R := (5 : ℝ)) (by norm_num)
    with ⟨Mtime, _hMt_nn, hMt_b⟩
  rcases exists_polynomial_abs_bound qShift (R := (5 : ℝ)) (by norm_num)
    with ⟨Mshift, _hMs_nn, hMs_b⟩
  let N₀ : ℕ := max 10000 (Nat.ceil ((M4 + 3 * Mtime + 6 * Mshift) * 100 / 12) + 1)
  have hN₀ : 10000 ≤ N₀ := le_max_left _ _
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  have herr_le : (M4 + 3 * Mtime + 6 * Mshift) / (12 * (N₀ : ℝ)) ≤ 1 / 100 := by
    have hceil_le : (M4 + 3 * Mtime + 6 * Mshift) * 100 / 12 ≤ (N₀ : ℝ) := by
      have h1 : (M4 + 3 * Mtime + 6 * Mshift) * 100 / 12 ≤
          (Nat.ceil ((M4 + 3 * Mtime + 6 * Mshift) * 100 / 12) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil ((M4 + 3 * Mtime + 6 * Mshift) * 100 / 12) + 1 ≤ N₀ := le_max_right _ _
      have h2r : (Nat.ceil ((M4 + 3 * Mtime + 6 * Mshift) * 100 / 12) : ℝ) + 1 ≤ (N₀ : ℝ) := by
        exact_mod_cast h2
      linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 12 * (N₀ : ℝ))]
    linarith
  refine ⟨pSup, N₀, M4, Mtime, Mshift, hN₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, N₀, 0, le_rfl, Nat.zero_le N₀, trivial⟩
  · -- hM4
    intro ξ hξ
    have hinv := inv_sqrt_succ_le_inv_100 hN₀
    have habs : |ξ| ≤ 5 := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    exact hM4_b ξ habs
  · -- hMtime
    intro ζ hζ
    have habs : |ζ| ≤ 5 := abs_le.mpr ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
    have hq := hMt_b ζ habs
    simpa [qTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] using hq
  · -- hMshift
    intro ζ hζ
    have habs : |ζ| ≤ 5 := abs_le.mpr ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
    have hq := hMs_b ζ habs
    simpa [qShift, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] using hq
  · -- hL: `L(pSup)(z) + err ≤ 0` on `[-3.3, 1.5]`
    intro z hz
    have hL_eval : (sheppPolyOp pSup).eval z =
        (-(7162463512072028160000 : ℝ) - 335740477128376320000 * z ^ 8 -
          27715960832 * z ^ 27 - 5380638975 * z ^ 28) / D := by
      dsimp only [pSup]
      rw [sheppPolyOp_C_mul, sheppPolyOp_zpolyToPoly, Polynomial.eval_mul, Polynomial.eval_C,
          zpolyToPoly_eval, gluedUpperWitness_Lp_eq]
      simp only [zpolyEval, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, zero_add, add_zero, mul_zero]
      ring
    have hz28_nn : 0 ≤ z ^ 28 := by
      rw [show z ^ 28 = (z ^ 14) ^ 2 by ring]
      exact sq_nonneg _
    have hnum_le :
        -(7162463512072028160000 : ℝ) - 335740477128376320000 * z ^ 8 -
          27715960832 * z ^ 27 - 5380638975 * z ^ 28 ≤ -(7162463512072028160000 : ℝ) := by
      rcases le_or_gt 0 z with hz0 | hz0
      · have h8 : 0 ≤ z ^ 8 := pow_nonneg hz0 8
        have h27 : 0 ≤ z ^ 27 := pow_nonneg hz0 27
        linarith only [h8, h27, hz28_nn]
      · set y : ℝ := -z
        have hy_nn : 0 ≤ y := by dsimp only [y]; linarith only [hz0]
        have hy_le : y ≤ 33 / 10 := by dsimp only [y]; linarith only [hz.1]
        have hy19 : y ^ 19 ≤ (33 / 10 : ℝ) ^ 19 := pow_le_pow_left₀ hy_nn hy_le 19
        have hcoef : (27715960832 : ℝ) * (33 / 10 : ℝ) ^ 19 ≤ 335740477128376320000 := by
          norm_num
        have hz8_eq : z ^ 8 = y ^ 8 := by dsimp only [y]; ring
        have hy8_nn : 0 ≤ y ^ 8 := pow_nonneg hy_nn 8
        have hdom : (27715960832 : ℝ) * y ^ 19 ≤ 335740477128376320000 := by
          linarith only [hy19, hcoef]
        have hpair : -335740477128376320000 * z ^ 8 - 27715960832 * z ^ 27 ≤ 0 := by
          have hrew : -335740477128376320000 * z ^ 8 - 27715960832 * z ^ 27 =
              y ^ 8 * (27715960832 * y ^ 19 - 335740477128376320000) := by
            rw [hz8_eq]; dsimp only [y]; ring
          rw [hrew]
          exact mul_nonpos_of_nonneg_of_nonpos hy8_nn (by linarith only [hdom])
        linarith only [hpair, hz28_nn]
    have hL_le : (sheppPolyOp pSup).eval z ≤ -(1 / 100 : ℝ) := by
      rw [hL_eval, div_le_iff₀ hD_pos]
      have hD_val : D = 716246351207202816000000 := by dsimp only [D]; norm_num [gluedUpperWitnessD]
      linarith only [hnum_le, hD_val]
    linarith only [hL_le, herr_le]
  · -- hmaj: `z ≤ pSup.eval z` on `[-3.3, 1.5]`
    intro z hz
    have hpos :
        0 ≤ zpolyEval
          (zpolySub (zpolyScaleArgAux 4 gluedUpperWitnessZ).2 [0, gluedUpperWitnessD * 4 ^ 27])
          (4 * z) := by
      rcases le_or_gt (4 * z) (-4) with h4le | h4gt
      · exact zpolyMin01Range_spec _ 9 (-14) gluedUpperWitness_maj_ok_1 (u := 4 * z)
          (by push_cast; linarith only [hz.1]) (by push_cast; linarith only [h4le])
      · exact zpolyMin01Range_spec _ 9 (-4) gluedUpperWitness_maj_ok_2 (u := 4 * z)
          (by push_cast; linarith only [h4gt]) (by push_cast; linarith only [hz.2])
    rw [zpolyEval_sub, show (4 : ℝ) * z = ((4 : ℤ) : ℝ) * z by norm_num,
        zpolyEval_scaleArgAux, gluedUpperWitness_scale4] at hpos
    have hlin : zpolyEval [0, gluedUpperWitnessD * 4 ^ 27] (((4 : ℤ) : ℝ) * z) =
        ((4 ^ 28 : ℤ) : ℝ) * (D * z) := by
      simp only [zpolyEval, Int.cast_zero, zero_add, mul_zero, add_zero]
      dsimp only [D]
      push_cast
      ring
    rw [hlin] at hpos
    rw [hp_eval, le_div_iff₀ hD_pos]
    set c : ℝ := ((4 ^ 28 : ℤ) : ℝ)
    have hc_pos : 0 < c := by dsimp only [c]; norm_num
    by_contra hlt
    push_neg at hlt
    have hneg : c * (zpolyEval gluedUpperWitnessZ z - z * D) < 0 :=
      mul_neg_of_pos_of_neg hc_pos (by linarith only [hlt])
    have hrew : c * (zpolyEval gluedUpperWitnessZ z - z * D) =
        c * zpolyEval gluedUpperWitnessZ z - c * (D * z) := by ring
    linarith only [hpos, hneg, hrew]
  · -- hleft: `uTailProfile z ≤ pSup.eval z` on `[-3.3, -3.1]`
    intro z hz
    have hut_mono : uTailProfile z ≤ uTailProfile (-(31 / 10 : ℝ)) :=
      uTailProfile_mono_ge_neg4 (by linarith [hz.1]) hz.2
    have hut_le : uTailProfile (-(31 / 10 : ℝ)) ≤ 1 / 3 := by
      unfold uTailProfile
      have hrt : Real.sqrt ((-(31 / 10 : ℝ)) ^ 2 + 5) ≤ 383 / 100 := by
        rw [show (383 / 100 : ℝ) = Real.sqrt ((383 / 100 : ℝ) ^ 2) by
          rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hpos := zpolyMin01Range_spec _ 1 (-17) gluedUpperWitness_left_ok (u := 5 * z)
      (by push_cast; linarith only [hz.1]) (by push_cast; linarith only [hz.2])
    rw [zpolyEval_sub, zpolyEval_scale, show (5 : ℝ) * z = ((5 : ℤ) : ℝ) * z by norm_num,
        zpolyEval_scaleArgAux, gluedUpperWitness_scale5] at hpos
    have hc : zpolyEval [gluedUpperWitnessD * 5 ^ 28] (((5 : ℤ) : ℝ) * z) =
        ((5 ^ 28 : ℤ) : ℝ) * D := by
      simp only [zpolyEval, mul_zero, add_zero]
      dsimp only [D]
      push_cast
      ring
    rw [hc] at hpos
    have hp_ge : 1 / 3 ≤ pSup.eval z := by
      rw [hp_eval, le_div_iff₀ hD_pos]
      set c : ℝ := ((5 ^ 28 : ℤ) : ℝ)
      have hc_pos : 0 < c := by dsimp only [c]; norm_num
      have h3 : ((3 : ℤ) : ℝ) = 3 := by norm_num
      rw [h3] at hpos
      by_contra hlt
      push_neg at hlt
      have hneg : c * (3 * zpolyEval gluedUpperWitnessZ z - D) < 0 :=
        mul_neg_of_pos_of_neg hc_pos (by linarith only [hlt])
      have hrew : c * (3 * zpolyEval gluedUpperWitnessZ z - D) =
          3 * (c * zpolyEval gluedUpperWitnessZ z) - c * D := by ring
      linarith only [hpos, hneg, hrew]
    linarith only [hut_mono, hut_le, hp_ge]
  · -- hmid: `pSup.eval z ≤ uTailProfile z` on `[-2, 0]`
    intro z hz
    rcases le_or_gt z (-1) with hz1 | hz1
    · have hneg := zpolyMax01Range_spec _ 1 (-4) gluedUpperWitness_mid1_ok (u := 2 * z)
        (by push_cast; linarith only [hz.1]) (by push_cast; linarith only [hz1])
      rw [zpolyEval_sub, zpolyEval_scale, show (2 : ℝ) * z = ((2 : ℤ) : ℝ) * z by norm_num,
          zpolyEval_scaleArgAux, gluedUpperWitness_scale2] at hneg
      have hc : zpolyEval [99 * gluedUpperWitnessD * 2 ^ 28] (((2 : ℤ) : ℝ) * z) =
          99 * ((2 ^ 28 : ℤ) : ℝ) * D := by
        simp only [zpolyEval, mul_zero, add_zero]
        dsimp only [D]
        push_cast
        ring
      rw [hc] at hneg
      have hp_le : pSup.eval z ≤ 99 / 250 := by
        rw [hp_eval, div_le_iff₀ hD_pos]
        set c : ℝ := ((2 ^ 28 : ℤ) : ℝ)
        have hc_pos : 0 < c := by dsimp only [c]; norm_num
        have h250 : ((250 : ℤ) : ℝ) = 250 := by norm_num
        rw [h250] at hneg
        by_contra hlt
        push_neg at hlt
        have hpos : 0 < c * (250 * zpolyEval gluedUpperWitnessZ z - 99 * D) :=
          mul_pos hc_pos (by linarith only [hlt])
        have hrew : c * (250 * zpolyEval gluedUpperWitnessZ z - 99 * D) =
            250 * (c * zpolyEval gluedUpperWitnessZ z) - 99 * c * D := by ring
        linarith only [hneg, hpos, hrew]
      have hut_at2 : uTailProfile (-2) = 99 / 250 := by
        unfold uTailProfile
        rw [show (-2 : ℝ) ^ 2 + 5 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      have hut_ge : uTailProfile (-2) ≤ uTailProfile z :=
        uTailProfile_mono_ge_neg4 (by norm_num) hz.1
      linarith only [hp_le, hut_at2, hut_ge]
    · have hneg := zpolyMax01Range_spec _ 1 (-2) gluedUpperWitness_mid2_ok (u := 2 * z)
        (by push_cast; linarith only [hz1]) (by push_cast; linarith only [hz.2])
      rw [zpolyEval_sub, zpolyEval_scale, show (2 : ℝ) * z = ((2 : ℤ) : ℝ) * z by norm_num,
          zpolyEval_scaleArgAux, gluedUpperWitness_scale2] at hneg
      have hc : zpolyEval [1341 * gluedUpperWitnessD * 2 ^ 28] (((2 : ℤ) : ℝ) * z) =
          1341 * ((2 ^ 28 : ℤ) : ℝ) * D := by
        simp only [zpolyEval, mul_zero, add_zero]
        dsimp only [D]
        push_cast
        ring
      rw [hc] at hneg
      have hp_le : pSup.eval z ≤ 1341 / 2500 := by
        rw [hp_eval, div_le_iff₀ hD_pos]
        set c : ℝ := ((2 ^ 28 : ℤ) : ℝ)
        have hc_pos : 0 < c := by dsimp only [c]; norm_num
        have h2500 : ((2500 : ℤ) : ℝ) = 2500 := by norm_num
        rw [h2500] at hneg
        by_contra hlt
        push_neg at hlt
        have hpos : 0 < c * (2500 * zpolyEval gluedUpperWitnessZ z - 1341 * D) :=
          mul_pos hc_pos (by linarith only [hlt])
        have hrew : c * (2500 * zpolyEval gluedUpperWitnessZ z - 1341 * D) =
            2500 * (c * zpolyEval gluedUpperWitnessZ z) - 1341 * c * D := by ring
        linarith only [hneg, hpos, hrew]
      have hut_at1 : 1341 / 2500 ≤ uTailProfile (-1) := by
        unfold uTailProfile
        have hrt : (244 / 100 : ℝ) ≤ Real.sqrt ((-1 : ℝ) ^ 2 + 5) := by
          rw [show (244 / 100 : ℝ) = Real.sqrt ((244 / 100 : ℝ) ^ 2) by
            rw [Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      have hut_ge : uTailProfile (-1) ≤ uTailProfile z :=
        uTailProfile_mono_ge_neg4 (by norm_num) (le_of_lt hz1)
      linarith only [hp_le, hut_at1, hut_ge]

theorem gluedLowerVal_le_valAt_nonvacuous :
    ∃ (pSub : Polynomial ℝ) (N₀ : ℕ) (M4 Mtime Mshift : ℝ)
      (_ : 10000 ≤ N₀)
      (_ : ∀ ξ ∈ Set.Icc (-(31 / 10 : ℝ) - 1 / Real.sqrt ((N₀ : ℝ) + 1))
          ((21 / 25 : ℝ) + 1 / Real.sqrt ((N₀ : ℝ) + 1)),
        |(Polynomial.derivative^[4] pSub).eval ξ| ≤ M4)
      (_ : ∀ ζ ∈ Set.Icc (-(31 / 10 : ℝ)) (21 / 25 : ℝ),
        |3 * pSub.eval ζ + 5 * ζ * (Polynomial.derivative pSub).eval ζ +
          ζ ^ 2 * (Polynomial.derivative^[2] pSub).eval ζ| ≤ Mtime)
      (_ : ∀ ζ ∈ Set.Icc (-(31 / 10 : ℝ)) (21 / 25 : ℝ),
        |3 * (Polynomial.derivative^[2] pSub).eval ζ +
          ζ * (Polynomial.derivative^[3] pSub).eval ζ| ≤ Mshift)
      (_ : ∀ z ∈ Set.Icc (-(31 / 10 : ℝ)) (21 / 25 : ℝ),
        0 ≤ (sheppPolyOp pSub).eval z - (M4 + 3 * Mtime + 6 * Mshift) / (12 * (N₀ : ℝ)))
      (_ : ∀ z ∈ Set.Icc (-(16 / 5 : ℝ)) (-3 : ℝ), pSub.eval z ≤ 0)
      (_ : ∀ z ∈ Set.Icc (21 / 25 : ℝ) (17 / 20 : ℝ), pSub.eval z ≤ z)
      (m h : ℕ) (_ : N₀ ≤ m) (_ : h ≤ m), True := by
  refine ⟨Polynomial.C (-1), 10000, 0, 3, 0, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, 10000, 0, le_rfl, Nat.zero_le 10000, trivial⟩
  · intro ξ _
    change |(Polynomial.derivative (Polynomial.derivative
      (Polynomial.derivative (Polynomial.derivative (Polynomial.C (-1 : ℝ)))))).eval ξ| ≤ 0
    simp only [Polynomial.derivative_C, Polynomial.derivative_zero, Polynomial.eval_zero]
    norm_num
  · intro ζ _
    change |3 * (Polynomial.C (-1 : ℝ)).eval ζ +
      5 * ζ * (Polynomial.derivative (Polynomial.C (-1 : ℝ))).eval ζ +
      ζ ^ 2 * (Polynomial.derivative (Polynomial.derivative (Polynomial.C (-1 : ℝ)))).eval ζ| ≤ 3
    simp only [Polynomial.derivative_C, Polynomial.derivative_zero, Polynomial.eval_C,
      Polynomial.eval_zero]
    norm_num
  · intro ζ _
    change |3 * (Polynomial.derivative (Polynomial.derivative (Polynomial.C (-1 : ℝ)))).eval ζ +
      ζ * (Polynomial.derivative (Polynomial.derivative
        (Polynomial.derivative (Polynomial.C (-1 : ℝ))))).eval ζ| ≤ 0
    simp only [Polynomial.derivative_C, Polynomial.derivative_zero, Polynomial.eval_zero]
    norm_num
  · intro z _
    unfold sheppPolyOp
    simp only [Polynomial.derivative_C, Polynomial.derivative_zero, mul_zero, sub_zero, zero_sub,
      Polynomial.eval_neg, Polynomial.eval_C]
    norm_num
  · intro z _
    simp only [Polynomial.eval_C]
    norm_num
  · intro z hz
    simp only [Polynomial.eval_C]
    linarith [hz.1]

theorem banded_row_update_sound_nonvacuous :
    ∃ (n hLo hLoPrev hLim : ℕ) (uLoPrev uHiPrev : ℕ → ℝ)
      (_ : 1 ≤ n) (_ : hLoPrev ≤ hLim + 1) (_ : hLim ≤ n)
      (_ : ∀ h, hLoPrev ≤ h → h ≤ hLim + 1 →
        uLoPrev h ≤ valAt h (n + 1) ∧ valAt h (n + 1) ≤ uHiPrev h), True :=
  ⟨1, 0, 0, 1, fun _ => 0, fun _ => 1, le_rfl, Nat.zero_le 2, le_rfl,
    fun h _ hh => ⟨valAt_nonneg (by omega), valAt_le_one (by omega)⟩, trivial⟩

theorem swarSlotKeepMask_eq_keepMask_on_sums_nonvacuous :
    ∃ (cnt : ℕ) (f : ℕ → ℕ) (_ : ∀ k < cnt, f k < 2 ^ swarValBits), True :=
  ⟨2, fun _ => 1, fun _ _ => by norm_num [swarValBits], trivial⟩

theorem swarHalveFloor_slotMask_eq_nonvacuous :
    ∃ (cnt : ℕ) (u v : ℕ → ℕ)
      (_ : ∀ k < cnt, u k ≤ 2 ^ 64) (_ : ∀ k < cnt, v k ≤ 2 ^ 64), True :=
  ⟨2, fun _ => 1, fun _ => 1, fun _ _ => by norm_num, fun _ _ => by norm_num, trivial⟩

theorem swarHalveCeil_slotMask_eq_nonvacuous :
    ∃ (cnt : ℕ) (u v : ℕ → ℕ)
      (_ : ∀ k < cnt, u k ≤ 2 ^ 64) (_ : ∀ k < cnt, v k ≤ 2 ^ 64), True :=
  ⟨2, fun _ => 1, fun _ => 1, fun _ _ => by norm_num, fun _ _ => by norm_num, trivial⟩

theorem swarShiftHalve_and_edgeLanes_sound_nonvacuous :
    ∃ (cnt numAct d edge : ℕ) (f : ℕ → ℕ)
      (_ : ∀ k < cnt, f k ≤ 2 ^ 64) (_ : numAct + 1 ≤ cnt) (_ : edge ≤ 2 ^ 64), True :=
  ⟨2, 1, 1, 1, fun _ => 1, fun _ _ => by norm_num, le_rfl, by norm_num, trivial⟩

theorem upperDPSteps_aff : upperDPSteps (fun _ _ => 1) 1 0 1 0 = 1 := rfl

theorem upperDPSteps_neg : upperDPSteps (fun _ _ => 1) 1 0 1 0 ≠ 0 := by
  simp [upperDPSteps]

theorem upperDP_aff : upperDP (fun _ _ => 1) 1 1 0 = 1 := by
  simp [upperDP, upperDPSteps]

theorem upperDP_neg : upperDP (fun _ _ => 1) 1 1 0 ≠ 0 := by
  simp [upperDP, upperDPSteps]

theorem uTailProfile_aff : uTailProfile (-2) = 99 / 250 := by
  unfold uTailProfile
  rw [show (-2 : ℝ) ^ 2 + 5 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem uTailProfile_neg : uTailProfile (-2) ≠ 0 := by
  rw [uTailProfile_aff]
  norm_num

theorem gluedUpperVal_aff : gluedUpperVal 0 4 4 = 1 := by
  unfold gluedUpperVal
  dsimp only
  rw [if_pos ⟨by norm_num, by norm_num⟩]
  norm_num

theorem gluedUpperVal_neg : gluedUpperVal 0 4 4 ≠ 0 := by
  rw [gluedUpperVal_aff]
  norm_num

theorem gluedLowerVal_aff : gluedLowerVal 0 4 4 = 1 := by
  unfold gluedLowerVal polyAnsatz
  simp only [Polynomial.eval_zero, zero_div, add_zero, ite_self]
  rw [show ((4 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 by norm_num,
      max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)]

theorem gluedLowerVal_neg : gluedLowerVal 0 4 4 ≠ 0 := by
  rw [gluedLowerVal_aff]
  norm_num

theorem swarSlotKeepMask_aff : swarSlotKeepMask 0 = 0 := by
  simp [swarSlotKeepMask, swarPack]

theorem swarSlotKeepMask_neg : swarSlotKeepMask 1 ≠ 0 := by
  unfold swarSlotKeepMask swarPack swarSlotMask swarValBits
  rw [Finset.sum_range_one]
  simp only [Nat.zero_mul, pow_zero, mul_one]
  have h : 2 < 2 ^ 66 :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 2 ≤ 66))
  omega

theorem e3_elton_n8_of_shepp_root_and_euler_maclaurin_nonvacuous :
    ∃ (z α : ℝ)
      (_ : |z - ((∑ k ∈ Finset.Icc (1 : ℕ) 2500, Real.sqrt (k : ℝ)) -
          (2 * (50 : ℝ) ^ 3 / 3 + 25 + 1 / 1200 - 1 / (1920 * (50 : ℝ) ^ 5)))| ≤
        1 / (9216 * (50 : ℝ) ^ 9))
      (_ : 0 ≤ α)
      (_ : sheppFn α = 0), True := by
  rcases (shepp_root_enclosure_12d).2.2.2.1 with ⟨α, ⟨hα_nn, hα_root⟩, _⟩
  exact ⟨(∑ k ∈ Finset.Icc (1 : ℕ) 2500, Real.sqrt (k : ℝ)) -
      (2 * (50 : ℝ) ^ 3 / 3 + 25 + 1 / 1200 - 1 / (1920 * (50 : ℝ) ^ 5)),
    α, by rw [sub_self, abs_zero]; positivity, hα_nn, hα_root, trivial⟩

theorem sheppFn_aff : 0 < sheppFn ((839923675692 : ℝ) / 10 ^ 12) :=
  (shepp_root_enclosure_12d).2.1

theorem sheppFn_neg : ¬ (0 ≤ sheppFn ((839923675693 : ℝ) / 10 ^ 12)) :=
  not_le.mpr (shepp_root_enclosure_12d).2.2.1

theorem e1_fixed_pad_33_div_10000_subset_nonvacuous :
    ∃ (N₀ : ℕ) (_ : 95001 ≤ N₀), True :=
  ⟨95001, le_rfl, trivial⟩

theorem elton_three_term_ceilings_28_220_296_384_nonvacuous :
    ∃ (α c₁ : ℝ)
      (_ : (839923675692 / 10 ^ 12 : ℝ) ≤ α)
      (_ : α ≤ (839923675693 / 10 ^ 12 : ℝ))
      (_ : (214981299571 / 10 ^ 12 : ℝ) ≤ c₁)
      (_ : c₁ ≤ (214981299574 / 10 ^ 12 : ℝ)), True :=
  ⟨839923675692 / 10 ^ 12, 214981299571 / 10 ^ 12, le_rfl, by norm_num, le_rfl, by norm_num,
    trivial⟩

theorem e1PolySup_aff : e1PolySup.eval 0 = 3725 / 10000 := by
  rw [e1_sup_eval_eq]
  have hcons : e1SupCoeffs = (3725, 10000) :: qpolyFromFnAux e1SupCoeffAt 1 56 := rfl
  rw [hcons]
  simp only [qpolyToReals, rpolyEval, zero_mul, add_zero]
  norm_num

theorem e1PolySup_neg : e1PolySup.eval 0 ≠ 0 := by
  rw [e1PolySup_aff]
  norm_num

theorem e1PolySub_aff : e1PolySub.eval 0 = 3670 / 10000 := by
  rw [e1_sub_eval_eq]
  have hcons : e1SubCoeffs = (3670, 10000) :: qpolyFromFnAux e1SubCoeffAt 1 55 := rfl
  rw [hcons]
  simp only [qpolyToReals, rpolyEval, zero_mul, add_zero]
  norm_num

theorem e1PolySub_neg : e1PolySub.eval 0 ≠ 0 := by
  rw [e1PolySub_aff]
  norm_num

/-- `e1_taylor_shift_envelope_n95001` is a 0-binder conjunction containing inner universal
quantifiers (including `∀ {m h : ℕ}, 95001 ≤ m → h ≤ m → ...`), witnessed directly at
`(m, h) = (95001, 47500)`. -/
theorem e1_taylor_shift_envelope_n95001_nonvacuous :
    ∃ (m h : ℕ) (_ : 95001 ≤ m) (_ : h ≤ m),
      gluedLowerVal e1PolySub m h ≤ valAt h m ∧ valAt h m ≤ gluedUpperVal e1PolySup m h :=
  ⟨95001, 47500, le_rfl, by omega,
    e1_taylor_shift_envelope_n95001.2.2.2.2.2.2.2 (m := 95001) (h := 47500) le_rfl (by omega)⟩

theorem elton_five_ceilings_unconditional_of_shepp_and_zeta_nonvacuous :
    ∃ (α : ℝ) (_ : 0 ≤ α) (_ : sheppFn α = 0), True := by
  rcases (shepp_root_enclosure_12d).2.2.2.1 with ⟨α, ⟨hα_nn, hα_root⟩, _⟩
  exact ⟨α, hα_nn, hα_root, trivial⟩

end ChowRobbins.Sanity
