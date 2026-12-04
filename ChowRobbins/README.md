# `ChowRobbins`: Pure-Kernel Lean 4 Formalization of the Chow–Robbins Coin Game

Pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization for `chow-robbins-coin-game` (`https://mathdiscoveries.org/results/chow-robbins-coin-game`), packaged for Palomar Comparator verification (`Challenge.lean`, `Solution.lean`, `comparator.json`, **97 compared theorems**, `97 / 98 = 99.0%` exact claim coverage, 492 library declarations + 202 `ChowRobbins.Sanity` declarations across 19 `.lean` files in `Verify.lean`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Main Results Formalized (97 Compared Theorems in `Challenge.lean`)

1. **Optimal Stopping Model, Bellman Equation, Structural Bounds, Dvoretzky Shift, & Backward DP Soundness (`ModelAndOST.lean`, 14 compared theorems):**
   - Finite-horizon stopping trees (`StoppingTree`, `treePayoff`, `treeStoppedState`, `valHoriz`, `optTree`): `treePayoff_eq_uniform_avg` (using Lean's totalized `0 / 0 = 0` at `n = 0`), `treePayoff_le_valHoriz`, `treePayoff_optTree`.
   - Infinite-horizon value & exact Bellman equation: `chowRobbinsVal_zero_zero`, `valAt_bellman`, `chowRobbinsVal_bellman`.
   - Structural monotonicity, `1 / 2` lower bounds, and non-negative supermartingale OST: `chowRobbinsVal_mono_heads`, `half_le_valAt`, `half_le_contAt`, `nonneg_supermartingale_ost_rule`, `nonneg_supermartingale_ost_upper`.
   - Dvoretzky continuous-state tangency stopping, backward DP soundness, & supermartingale-backed real backward-DP horizon monotonicity: `stop_of_real_supermartingale_tangent`, `backward_upper_from_horizon`, `upperDP_antitone_horizon`.
2. **Polynomial SOS Supermartingales, Degree-6 Stopping Region, Exact Minimal Horizons, & `V(5, 3) = 5 / 8` (`SupermartingaleSOS.lean`, 32 compared theorems):**
   - Quadratic supermartingale family `Phi_b` & closed-form stopping region: `phiB_pos`, `phiB_majorizes`, `phiB_strict_supermartingale`, `closed_form_stop_quadratic` (`n >= 1`, `h <= n`, `2h - n > 0`, `(2h - n)^2 >= 2n + 1`).
   - Cubic-quadratic `Psi_3` & quartic SOS `Psi_4` supermartingales: `psi3_pos`, `psi3_majorizes`, `psi3_strict_supermartingale`, `psi4_pos`, `psi4_majorizes`, `psi4_strict_supermartingale`.
   - Algebraic degree-2 `sqrt(2)` ceiling: `deg2_shepp_supermartingale_ge_sqrt2`.
   - Global case-free degree-6 Pólya–SOS supermartingale `Psi_6^(7/8)` & all-`n` stopping region `64 (2h - n)^2 >= 49 n` (`n >= 1`, `h <= n`, `2h - n > 0`): `psi6_pos`, `psi6_majorizes`, `psi6_tangent_seven_eighths`, `psi6_strict_supermartingale`, `closed_form_stop_seven_eighths`.
   - Adjacent dyadic horizon transitions (`certifies53Dyadic_B6_26/27`, `B4_61/62`, `B3_133/134`, `B2_317/318`), conditional one-step dyadic horizon propagation (`certifies53Dyadic_step_mono`), exact `IsLeast` certifying horizons `27, 62, 134, 318` (`certifies53Dyadic_{B6,B4,B3,B2}_isLeast`), soundness (`certifies53Dyadic_sound`), and unconditional `V(5, 3) = 5 / 8` (`contVal_five_three_lt_five_eighths`, `chowRobbinsVal_five_three_eq_five_eighths`).
3. **Catalan–Wallis Infinite `TOSS` Family, `J_r(n)` Recurrence & Dichotomy, & `sqrt(2/pi)` Horizontal Barrier (`CatalanAndWallisToss.lean`, 17 compared theorems):**
   - Horizontal first-passage harmonic kernel & Riemann upper bounds: `strictMonoOn_jIntegrand`, `JInt_lt_right_riemann_sum`, `phiHit_martingale`, `phiHit_eq_one_sub_mul_JInt`, `first_passage_payoff_le_contAt`, `strict_toss_of_first_passage`, `strict_toss_of_nonpos_excess`.
   - Exact rational/irrational evaluations & 2D parity dichotomy for `J_r(n)`: `JInt_two_term_recurrence`, `JInt_one_one`, `JInt_one_odd`, `JInt_one_even`, `JInt_parity_dichotomy`.
   - Shifted-Wallis sequence, unconditional `n >= 19` TOSS family, & horizontal no-go ceiling: `wallisB_ratio`, `wallisB_eight_gt_22_div_7`, `wallisB_nine_lt_22_div_7`, `unconditional_wallis_toss_ge_19`, `horizontal_barrier_no_go_sqrt_two_div_pi`.
4. **Decaying Tail `U_tail`, Taylor–Lagrange Drift, Glued Envelopes, Crossing-Pigeonhole Barrier, Small-`n` Elton Mismatches, & SWAR Soundness (`CrossingBarrierAndElton.lean`, 27 compared theorems):**
   - Decaying left-tail supermartingale `U_tail`: `uTail_pos`, `uTail_majorizes`, `uTail_drift_nonneg`, `uTail_drift_left_tail`.
   - Shepp operator identities & discrete-to-continuous Taylor–Lagrange drift bound: `sheppPolyOp_even`, `sheppPolyOp_even_eval_nonpos`, `sheppPolyOp_odd`, `taylor_lagrange_discrete_drift`.
   - Glued terminal envelope, fixed-pad transfer (`N_0 >= 95,001`), and banded row-update soundness: `gluedUpperVal_ge_valAt`, `gluedLowerVal_le_valAt`, `e1_fixed_pad_33_div_10000_subset`, `banded_row_update_sound`.
   - Crossing-pigeonhole tightness: `crossing_pigeonhole_tightness_both_parities` & `crossing_pigeonhole_tightness_total` (for `alpha, C > 0`, `0 < gamma < 1/2`, and differentiable remainder `R` with `sqrt(t) R'(t) -> 0`, without Diophantine hypotheses on `alpha`), and `crossing_pigeonhole_elton_17_24` (`Theta(X^(17/24))` for Elton's 3-term sequence).
   - Unconditional `h*(8) = 5` (`optimal_threshold_n8_eq_5`), box-certified `n = 8` Elton 3-term ceiling mismatch (`elton_three_term_ceiling_counterexample_n8`), and box-certified Elton 3-term ceiling evaluations `{17, 117, 156, 201}` at `n in {28, 220, 296, 384}` (`elton_three_term_ceilings_28_220_296_384`).
   - SWAR 96-bit-stride arithmetic soundness, `2^66 - 2` mask equivalence, & edge-lane isolation: `swarMax_eq_pack_max`, `swarMax_slot_eq`, `swarHalveFloor_eq`, `swarHalveCeil_eq`, `swarRamp_sound`, `swarSlotKeepMask_eq_keepMask_on_sums`, `swarHalveFloor_slotMask_eq`, `swarHalveCeil_slotMask_eq`, `swarShiftHalve_and_edgeLanes_sound`.
5. **Pure-Kernel Radical Sum, 14-Digit Dalzell `pi`, 12-Digit Shepp Root, Euler–Maclaurin Bridge, & Unconditional `zeta(-1/2)` Closure (`E3RadicalsCore.lean`, `E3Radicals.lean`, `E3ZetaUnconditional.lean`, 6 compared theorems):**
   - 2,500 `10^35`-scale square-root witnesses (`sum_sqrt_Icc_2500_bounds`), 14-digit Dalzell `pi` enclosure (`pi_enclosure_14d`), strict 12-digit enclosure and uniqueness of the non-negative root of `sheppFn` (`shepp_root_enclosure_12d`), conditional Euler–Maclaurin bridges (`e3_zeta_and_c1_enclosure_of_euler_maclaurin`, `e3_elton_n8_of_shepp_root_and_euler_maclaurin`), and unconditional pure-kernel `riemannZeta (-1/2)`, `c_1`, and all five small-`n` Elton ceiling evaluations `{6, 17, 117, 156, 201}` at `n in {8, 28, 220, 296, 384}` (`elton_five_ceilings_unconditional_of_shepp_and_zeta`, retiring former barrier `E3`).
6. **Pure-Kernel Degree-56/55 Hermite–Shepp Terminal Envelope Audit (`E1TaylorCore.lean`, `E1TaylorShard0`–`E1TaylorShard3.lean`, `E1TaylorClosure.lean`, 1 compared theorem):**
   - Complete unconditional pure-kernel closure (`e1_taylor_shift_envelope_n95001`, retiring former barrier `E1`): certifies all seven interval inequalities on `e1PolySub` (degree 55) and `e1PolySup` (degree 56) via `10^35`-scaled outward-rounded Taylor-shift certificate shards, exact 4-term Shepp operator tail dominance, and positive-endpoint Horner monotonicity, and proves `gluedLowerVal e1PolySub m h <= valAt h m <= gluedUpperVal e1PolySup m h` for all `m >= 95,001` and `h <= m`.

## Trust Boundary & Irreducible Barrier

All 97 compared theorems are proved unconditionally in the Lean 4 kernel with zero `sorry`, zero `native_decide`, zero `set_option`, and standard axioms `{propext, Classical.choice, Quot.sound}` only. Only one narrowly scoped external item outside the Lean kernel (the `N = 95,001` `1 <= n <= 512` SWAR atlas loop `E2`) remains documented in `ChowRobbins/BARRIERS.md`.
