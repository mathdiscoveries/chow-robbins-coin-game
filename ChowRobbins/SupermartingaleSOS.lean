/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChowRobbins.Defs
public import ChowRobbins.ModelAndOST
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic

/-!
# Polynomial SOS Supermartingales, Degree-6 Wall-Breaker, & Unconditional Proof of `V(5, 3) = 5 / 8`

Formalizes the polynomial sum-of-squares supermartingale hierarchy (`Φ_b`, `Ψ_3`, `Ψ_4`,
`Ψ_6^{(7/8)}`), the algebraic degree-2 `√2` ceiling, closed-form all-`n` stopping regions,
exact minimal horizons `27, 62, 134, 318`, and the unconditional proof `V(5, 3) = 5 / 8`
(`sources/claims.md`). Generated and checked by AI systems.

1. **Tuned Quadratic Supermartingale (`phiB`, `closed_form_stop_quadratic`):**
   - Tuned symmetric degree-2 supermartingale `Φ_b(m, S)` (`b ≥ 2`) and unconditional closed-form
     stopping dominance `(2h - n)^2 ≥ 2n + 1 → contAt h n < h / n ∧ valAt h n = h / n`
     for `1 ≤ n`, `h ≤ n`, `2h - n > 0`.
2. **Asymmetric Degree-2 (`psi3`) & Degree-4 SOS (`psi4`) Supermartingales:**
   - Asymmetric degree-2 supermartingale `Ψ_3(m, S)` via bivariate SOS (`D_1, D_2 > 0`).
   - Asymmetric degree-4 supermartingale `Ψ_4(m, S)` certified across all `1 ≤ m ≤ 479` via
     two-square rational SOS (`psi4SmallAllValid`) and for all `m ≥ 480` (`m = 480 + d`) via
     exact bivariate SOS with minimum non-zero remainder coefficient `≥ 1,450`.
3. **Degree-2 `√2` Ceiling & Degree-6 `0.875√n` Supermartingale (`deg2_shepp_supermartingale_ge_sqrt2`,
   `psi6`, `closed_form_stop_seven_eighths`):**
   - **Degree-2 Ceiling:** Any degree-2 polynomial `P_2(t)` globally majorizing `t`, tangent at `t_0 > 0`,
     with `P_2''(t) - t P_2'(t) - P_2(t) ≤ 0` on `ℝ` satisfies `√2 ≤ t_0` (`2 ≤ t_0^2`).
   - **Degree-6 Pólya–SOS Supermartingale:** Global case-free degree-6 supermartingale `Ψ_6^{(7/8)}`
     (`m_0 = 1`, `(m + w)^{19} D_w(1 + d, w)` positive across all `507` monomials with min coeff `1,034,289`).
   - **All-`n` Stopping Region:** Unconditional closed-form stopping region `64 (2h - n)^2 ≥ 49 n`
     (`1 ≤ n`, `h ≤ n`, `2h - n > 0`), cutting `93.9%` of the gap from `√2` down to Shepp's `α ≈ 0.83992`.
4. **Exact Dyadic Minimal Horizons (`318`, `134`, `62`, `27`) & Unconditional `V(5, 3) = 5 / 8`
   (`contVal_five_three_lt_five_eighths`, `chowRobbinsVal_five_three_eq_five_eighths`):**
   - Pure-kernel `decide +kernel` and monotonicity certification proving `IsLeast` minimal
     certifying horizons `N_min(B_2) = 318`, `N_min(B_3) = 134`, `N_min(B_4) = 62`, and
     `N_min(B_6^{(7/8)}) = 27`, plus full real-valued soundness `certifies53Dyadic_sound`,
     proving **`contVal 5 3 < 5 / 8`** and **`chowRobbinsVal 5 3 = 5 / 8`** unconditionally
     in the Lean 4 kernel.
-/

@[expose] public section

namespace ChowRobbins

/-! ## 1. Algebraic Radical-Clearing Helpers -/

/-- Radical-clearing SOS lemma: if `0 ≤ X, Y, Z`, `0 < X - Y - Z`, and `4 Y Z < (X - Y - Z)^2`,
then `√Z < √X - √Y`. -/
lemma sqrt_lt_sqrt_sub_sqrt_of_sos {X Y Z : ℝ}
    (_hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hD1 : 0 < X - Y - Z)
    (hD2 : 0 < (X - Y - Z) ^ 2 - 4 * Y * Z) :
    Real.sqrt Z < Real.sqrt X - Real.sqrt Y := by
  have hsy : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg Y
  have hsz : 0 ≤ Real.sqrt Z := Real.sqrt_nonneg Z
  have hsq_yz : (2 * Real.sqrt Y * Real.sqrt Z) ^ 2 = 4 * Y * Z := by
    calc (2 * Real.sqrt Y * Real.sqrt Z) ^ 2
        = 4 * Real.sqrt Y ^ 2 * Real.sqrt Z ^ 2 := by ring
      _ = 4 * Y * Z := by rw [Real.sq_sqrt hY, Real.sq_sqrt hZ]
  have hprod_lt : 2 * Real.sqrt Y * Real.sqrt Z < X - Y - Z := by
    have hdiff_sq : (2 * Real.sqrt Y * Real.sqrt Z) ^ 2 < (X - Y - Z) ^ 2 := by linarith
    nlinarith
  have hsum_sq : (Real.sqrt Y + Real.sqrt Z) ^ 2 < Real.sqrt X ^ 2 := by
    have hX_nn : 0 ≤ X := by linarith
    rw [Real.sq_sqrt hX_nn]
    calc (Real.sqrt Y + Real.sqrt Z) ^ 2
        = Real.sqrt Y ^ 2 + Real.sqrt Z ^ 2 + 2 * Real.sqrt Y * Real.sqrt Z := by ring
      _ = Y + Z + 2 * Real.sqrt Y * Real.sqrt Z := by rw [Real.sq_sqrt hY, Real.sq_sqrt hZ]
      _ < X := by linarith
  have hsx : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  nlinarith

/-- Rational upper bound on `(m + 1)^{-1/2}` relative to `m^{-1/2}`:
`1 / √(m + 1) < (2m + 1) / (2(m + 1)√m)` for all `1 ≤ m`. -/
lemma inv_sqrt_succ_lt {m : ℕ} (hm : 1 ≤ m) :
    1 / Real.sqrt ((m : ℝ) + 1) <
      (2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1) * Real.sqrt (m : ℝ)) := by
  have hmr_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let mr : ℝ := (m : ℝ)
  change 1 / Real.sqrt (mr + 1) < (2 * mr + 1) / (2 * (mr + 1) * Real.sqrt mr)
  have hsm_pos : 0 < Real.sqrt mr := Real.sqrt_pos.mpr hmr_pos
  have hs1_pos : 0 < Real.sqrt (mr + 1) := Real.sqrt_pos.mpr (by linarith)
  rw [div_lt_div_iff₀ hs1_pos (by positivity)]
  have hA_pos : 0 ≤ 2 * (mr + 1) * Real.sqrt mr := by positivity
  have hB_pos : 0 ≤ (2 * mr + 1) * Real.sqrt (mr + 1) := by positivity
  have hsq :
      ((2 * mr + 1) * Real.sqrt (mr + 1)) ^ 2 - (2 * (mr + 1) * Real.sqrt mr) ^ 2 = mr + 1 := by
    calc ((2 * mr + 1) * Real.sqrt (mr + 1)) ^ 2 - (2 * (mr + 1) * Real.sqrt mr) ^ 2
        = (2 * mr + 1) ^ 2 * Real.sqrt (mr + 1) ^ 2 - 4 * (mr + 1) ^ 2 * Real.sqrt mr ^ 2 := by ring
      _ = (2 * mr + 1) ^ 2 * (mr + 1) - 4 * (mr + 1) ^ 2 * mr := by
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (le_of_lt hmr_pos)]
      _ = mr + 1 := by ring
  nlinarith

/-! ## 2. Tuned Quadratic Supermartingale `Φ_b` & Closed-Form `(2h - n)^2 ≥ 2n + 1` (`2h - n > 0`) -/

theorem phiB_pos {b : ℝ} {m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (S : ℝ) :
    0 < phiB b m S := by
  unfold phiB
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hb_pos : 0 < b := by linarith
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  positivity

theorem phiB_majorizes {b : ℝ} {m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (S : ℝ) :
    S / (m : ℝ) ≤ phiB b m S := by
  unfold phiB
  have hmr_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let mr : ℝ := (m : ℝ)
  change S / mr ≤ (S ^ 2 + b * mr) / (2 * Real.sqrt b * mr * Real.sqrt mr)
  have hb_pos : 0 < b := by linarith
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hsm_pos : 0 < Real.sqrt mr := Real.sqrt_pos.mpr hmr_pos
  rw [div_le_div_iff₀ hmr_pos (by positivity)]
  have hsq : 0 ≤ (S - Real.sqrt b * Real.sqrt mr) ^ 2 := sq_nonneg _
  have hprod : (Real.sqrt b * Real.sqrt mr) ^ 2 = b * mr := by
    calc (Real.sqrt b * Real.sqrt mr) ^ 2
        = Real.sqrt b ^ 2 * Real.sqrt mr ^ 2 := by ring
      _ = b * mr := by rw [Real.sq_sqrt (le_of_lt hb_pos), Real.sq_sqrt (le_of_lt hmr_pos)]
  nlinarith

theorem phiB_strict_supermartingale {b : ℝ} {m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (S : ℝ) :
    (phiB b (m + 1) (S + 1) + phiB b (m + 1) (S - 1)) / 2 < phiB b m S := by
  unfold phiB
  have hmr_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let mr : ℝ := (m : ℝ)
  have hb_pos : 0 < b := by linarith
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hsm_pos : 0 < Real.sqrt mr := Real.sqrt_pos.mpr hmr_pos
  have hsm1_pos : 0 < Real.sqrt (mr + 1) := Real.sqrt_pos.mpr (by linarith)
  have hm1_cast : ((m + 1 : ℕ) : ℝ) = mr + 1 := by push_cast; rfl
  rw [hm1_cast]
  change (((S + 1) ^ 2 + b * (mr + 1)) / (2 * Real.sqrt b * (mr + 1) * Real.sqrt (mr + 1)) +
          ((S - 1) ^ 2 + b * (mr + 1)) / (2 * Real.sqrt b * (mr + 1) * Real.sqrt (mr + 1))) / 2 <
        (S ^ 2 + b * mr) / (2 * Real.sqrt b * mr * Real.sqrt mr)
  let w : ℝ := S ^ 2
  have hw : 0 ≤ w := sq_nonneg S
  have havg :
      (((S + 1) ^ 2 + b * (mr + 1)) / (2 * Real.sqrt b * (mr + 1) * Real.sqrt (mr + 1)) +
        ((S - 1) ^ 2 + b * (mr + 1)) / (2 * Real.sqrt b * (mr + 1) * Real.sqrt (mr + 1))) / 2 =
        (w + 1 + b * (mr + 1)) / (2 * Real.sqrt b * (mr + 1) * Real.sqrt (mr + 1)) := by
    dsimp only [w]
    ring
  rw [havg]
  change (w + 1 + b * (mr + 1)) / (2 * Real.sqrt b * (mr + 1) * Real.sqrt (mr + 1)) <
    (w + b * mr) / (2 * Real.sqrt b * mr * Real.sqrt mr)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  suffices hlt :
      (w + 1 + b * (mr + 1)) * (mr * Real.sqrt mr) <
        (w + b * mr) * ((mr + 1) * Real.sqrt (mr + 1)) by
    nlinarith
  let A : ℝ := (w + 1 + b * (mr + 1)) * (mr * Real.sqrt mr)
  let B : ℝ := (w + b * mr) * ((mr + 1) * Real.sqrt (mr + 1))
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  let u : ℝ := b - 2
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hdiff :
      B ^ 2 - A ^ 2 =
        (3 * mr ^ 2 + 3 * mr + 1) * w ^ 2 +
          2 * mr * ((2 * u + 3) * mr ^ 2 + 3 * b * mr + b) * w +
          mr ^ 2 * (b * u * mr ^ 2 + (2 * u ^ 2 + 6 * u + 3) * mr + b ^ 2) := by
    have hsq_m : Real.sqrt mr ^ 2 = mr := Real.sq_sqrt (le_of_lt hmr_pos)
    have hsq_m1 : Real.sqrt (mr + 1) ^ 2 = mr + 1 := Real.sq_sqrt (by linarith)
    calc B ^ 2 - A ^ 2
        = (w + b * mr) ^ 2 * (mr + 1) ^ 2 * Real.sqrt (mr + 1) ^ 2 -
            (w + 1 + b * (mr + 1)) ^ 2 * mr ^ 2 * Real.sqrt mr ^ 2 := by
          dsimp only [A, B]; ring
      _ = (mr + 1) ^ 3 * (w + b * mr) ^ 2 - mr ^ 3 * (w + 1 + b * (mr + 1)) ^ 2 := by
          rw [hsq_m, hsq_m1]; ring
      _ = (3 * mr ^ 2 + 3 * mr + 1) * w ^ 2 +
            2 * mr * ((2 * u + 3) * mr ^ 2 + 3 * b * mr + b) * w +
            mr ^ 2 * (b * u * mr ^ 2 + (2 * u ^ 2 + 6 * u + 3) * mr + b ^ 2) := by
          dsimp only [u]; ring
  have hpos_diff : 0 < B ^ 2 - A ^ 2 := by
    rw [hdiff]
    have h1 : 0 ≤ (3 * mr ^ 2 + 3 * mr + 1) * w ^ 2 := by positivity
    have h2 : 0 ≤ 2 * mr * ((2 * u + 3) * mr ^ 2 + 3 * b * mr + b) * w := by positivity
    have h3 : 0 < mr ^ 2 * (b * u * mr ^ 2 + (2 * u ^ 2 + 6 * u + 3) * mr + b ^ 2) := by
      positivity
    linarith
  nlinarith

/-- Unconditional closed-form quadratic stopping dominance for every state with `1 ≤ n`,
`h ≤ n`, `s = 2h - n > 0` and `s^2 ≥ 2n + 1`: `contAt h n < h / n`, `valAt h n = h / n`, and
`contAt h n ≤ 1/2 + √(s^2 + 1) / (2(n + 1))`. -/
theorem closed_form_stop_quadratic {h n : ℕ}
    (hn : 1 ≤ n) (hle : h ≤ n)
    (hs_pos : 0 < 2 * (h : ℤ) - (n : ℤ))
    (hs_sq : 2 * (n : ℤ) + 1 ≤ (2 * (h : ℤ) - (n : ℤ)) ^ 2) :
    contAt h n ≤
        1 / 2 + Real.sqrt ((2 * (h : ℝ) - (n : ℝ)) ^ 2 + 1) / (2 * ((n : ℝ) + 1)) ∧
      contAt h n < (h : ℝ) / n ∧
      valAt h n = (h : ℝ) / n := by
  let s : ℝ := 2 * (h : ℝ) - (n : ℝ)
  have hs_r_pos : 0 < s := by
    dsimp only [s]; exact_mod_cast hs_pos
  have hs_r_sq : 2 * (n : ℝ) + 1 ≤ s ^ 2 := by
    dsimp only [s]; exact_mod_cast hs_sq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let b : ℝ := (s ^ 2 + 1) / ((n : ℝ) + 1)
  have hb2 : 2 ≤ b := by
    dsimp only [b]
    rw [le_div_iff₀ (by linarith)]
    linarith
  let M_proc : ℕ → ℤ → ℝ := fun m S => 1 / 2 + phiB b m (S : ℝ) / 2
  have hnonneg : ∀ m ≥ n + 1, ∀ S : ℤ, 0 ≤ M_proc m S := by
    intro m hm S
    have hp := phiB_pos hb2 (by omega : 1 ≤ m) (S : ℝ)
    dsimp only [M_proc]; linarith
  have hmaj : ∀ m ≥ n + 1, ∀ h' ≤ m, (h' : ℝ) / m ≤ M_proc m (2 * (h' : ℤ) - m) := by
    intro m hm h' _hh'
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hpm := phiB_majorizes hb2 (by omega : 1 ≤ m) ((2 * (h' : ℤ) - m : ℤ) : ℝ)
    have hpay : (h' : ℝ) / m = 1 / 2 + (((2 * (h' : ℤ) - m : ℤ) : ℝ) / m) / 2 := by
      push_cast; field_simp; ring
    dsimp only [M_proc]
    linarith
  have hsuper : ∀ m ≥ n + 1, ∀ S : ℤ,
      (M_proc (m + 1) (S + 1) + M_proc (m + 1) (S - 1)) / 2 ≤ M_proc m S := by
    intro m hm S
    have hd := phiB_strict_supermartingale hb2 (by omega : 1 ≤ m) (S : ℝ)
    dsimp only [M_proc]
    push_cast
    linarith
  have hv1 := (nonneg_supermartingale_ost_upper (Nat.add_le_add_right hle 1)
    hnonneg hmaj hsuper).2
  have hv2 := (nonneg_supermartingale_ost_upper (Nat.le_succ_of_le hle)
    hnonneg hmaj hsuper).2
  have hle1 : valAt (h + 1) (n + 1) ≤ M_proc (n + 1) (2 * ((h + 1 : ℕ) : ℤ) - (n + 1 : ℕ)) :=
    le_trans hv1 (min_le_right _ _)
  have hle2 : valAt h (n + 1) ≤ M_proc (n + 1) (2 * (h : ℤ) - (n + 1 : ℕ)) :=
    le_trans hv2 (min_le_right _ _)
  have hs1 : ((2 * ((h + 1 : ℕ) : ℤ) - (n + 1 : ℕ) : ℤ) : ℝ) = s + 1 := by
    dsimp only [s]; push_cast; ring
  have hs2 : ((2 * (h : ℤ) - (n + 1 : ℕ) : ℤ) : ℝ) = s - 1 := by
    dsimp only [s]; push_cast; ring
  have hcont_bound :
      contAt h n ≤ 1 / 2 + Real.sqrt (s ^ 2 + 1) / (2 * ((n : ℝ) + 1)) := by
    have hphi_avg :
        (M_proc (n + 1) (2 * ((h + 1 : ℕ) : ℤ) - (n + 1 : ℕ)) +
          M_proc (n + 1) (2 * (h : ℤ) - (n + 1 : ℕ))) / 2 =
          1 / 2 + Real.sqrt (s ^ 2 + 1) / (2 * ((n : ℝ) + 1)) := by
      dsimp only [M_proc, phiB]
      rw [hs1, hs2]
      have hn1_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      rw [hn1_cast]
      have hn1_pos : 0 < (n : ℝ) + 1 := by linarith
      have hsb_eq : Real.sqrt b * Real.sqrt ((n : ℝ) + 1) = Real.sqrt (s ^ 2 + 1) := by
        rw [← Real.sqrt_mul (by linarith : 0 ≤ b)]
        congr 1
        dsimp only [b]
        field_simp
      have hden :
          2 * Real.sqrt b * ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) =
            2 * ((n : ℝ) + 1) * Real.sqrt (s ^ 2 + 1) := by
        calc 2 * Real.sqrt b * ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)
            = 2 * ((n : ℝ) + 1) * (Real.sqrt b * Real.sqrt ((n : ℝ) + 1)) := by ring
          _ = 2 * ((n : ℝ) + 1) * Real.sqrt (s ^ 2 + 1) := by rw [hsb_eq]
      rw [hden]
      have hbn1 : b * ((n : ℝ) + 1) = s ^ 2 + 1 := by
        dsimp only [b]; field_simp
      rw [hbn1]
      have hsq_pos : 0 < Real.sqrt (s ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
      have hsq_self : Real.sqrt (s ^ 2 + 1) * Real.sqrt (s ^ 2 + 1) = s ^ 2 + 1 :=
        Real.mul_self_sqrt (by positivity)
      field_simp
      nlinarith
    unfold contAt
    linarith
  have hstrict :
      1 / 2 + Real.sqrt (s ^ 2 + 1) / (2 * ((n : ℝ) + 1)) < (h : ℝ) / n := by
    have hpay : (h : ℝ) / n = 1 / 2 + (s / (n : ℝ)) / 2 := by
      dsimp only [s]; field_simp; ring
    have hrew : Real.sqrt (s ^ 2 + 1) / (2 * ((n : ℝ) + 1)) =
        (Real.sqrt (s ^ 2 + 1) / ((n : ℝ) + 1)) / 2 := by
      rw [mul_comm 2 ((n : ℝ) + 1), div_div]
    rw [hpay, hrew]
    suffices hdiv : Real.sqrt (s ^ 2 + 1) / ((n : ℝ) + 1) < s / (n : ℝ) by linarith
    rw [div_lt_div_iff₀ (by linarith) hn_pos]
    have hsq_cmp :
        (s * ((n : ℝ) + 1)) ^ 2 - (Real.sqrt (s ^ 2 + 1) * (n : ℝ)) ^ 2 > 0 := by
      have hsq1 : (Real.sqrt (s ^ 2 + 1) * (n : ℝ)) ^ 2 = (s ^ 2 + 1) * (n : ℝ) ^ 2 := by
        calc (Real.sqrt (s ^ 2 + 1) * (n : ℝ)) ^ 2
            = Real.sqrt (s ^ 2 + 1) ^ 2 * (n : ℝ) ^ 2 := by ring
          _ = (s ^ 2 + 1) * (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      rw [hsq1]
      have hident :
          (s * ((n : ℝ) + 1)) ^ 2 - (s ^ 2 + 1) * (n : ℝ) ^ 2 =
            (2 * (n : ℝ) + 1) * (s ^ 2 - (2 * (n : ℝ) + 1)) +
              (3 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 1) := by
        ring
      rw [hident]
      have hnn : 0 ≤ (2 * (n : ℝ) + 1) * (s ^ 2 - (2 * (n : ℝ) + 1)) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith
    have hL_nn : 0 ≤ Real.sqrt (s ^ 2 + 1) * (n : ℝ) := by positivity
    have hR_nn : 0 ≤ s * ((n : ℝ) + 1) := by positivity
    nlinarith
  have hcont_lt : contAt h n < (h : ℝ) / n := lt_of_le_of_lt hcont_bound hstrict
  exact ⟨hcont_bound, hcont_lt, valAt_eq_payoff_of_contAt_le hle (le_of_lt hcont_lt)⟩

/-! ## 3. Asymmetric Degree-2 Supermartingale `Ψ_3` -/

lemma sqrt_27_cube {mr : ℝ} (hmr : 0 ≤ mr) :
    Real.sqrt (27 * mr ^ 3) = 3 * Real.sqrt 3 * mr * Real.sqrt mr := by
  have h1 : 27 * mr ^ 3 = (3 * mr) ^ 2 * (3 * mr) := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  ring

theorem psi3_pos {m : ℕ} (hm : 1 ≤ m) (S : ℝ) : 0 < psi3 m S := by
  unfold psi3
  have hmr_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let mr : ℝ := (m : ℝ)
  change 0 < S / (3 * mr) + (S ^ 2 + 3 * mr) / Real.sqrt (27 * mr ^ 3)
  rw [sqrt_27_cube (le_of_lt hmr_pos)]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsm_pos : 0 < Real.sqrt mr := Real.sqrt_pos.mpr hmr_pos
  have hmr_ne : mr ≠ 0 := ne_of_gt hmr_pos
  have hcomb :
      S / (3 * mr) + (S ^ 2 + 3 * mr) / (3 * Real.sqrt 3 * mr * Real.sqrt mr) =
        ((S + Real.sqrt 3 * Real.sqrt mr / 2) ^ 2 + 9 * mr / 4) /
          (3 * Real.sqrt 3 * mr * Real.sqrt mr) := by
    have hsq : Real.sqrt 3 ^ 2 * Real.sqrt mr ^ 2 = 3 * mr := by
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (le_of_lt hmr_pos)]
    field_simp
    nlinarith [hsq]
  rw [hcomb]
  positivity

theorem psi3_majorizes {m : ℕ} (hm : 1 ≤ m) (S : ℝ) : S / (m : ℝ) ≤ psi3 m S := by
  unfold psi3
  have hmr_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let mr : ℝ := (m : ℝ)
  change S / mr ≤ S / (3 * mr) + (S ^ 2 + 3 * mr) / Real.sqrt (27 * mr ^ 3)
  rw [sqrt_27_cube (le_of_lt hmr_pos)]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsm_pos : 0 < Real.sqrt mr := Real.sqrt_pos.mpr hmr_pos
  have hmr_ne : mr ≠ 0 := ne_of_gt hmr_pos
  have hdiff :
      S / (3 * mr) + (S ^ 2 + 3 * mr) / (3 * Real.sqrt 3 * mr * Real.sqrt mr) - S / mr =
        (S - Real.sqrt 3 * Real.sqrt mr) ^ 2 / (3 * Real.sqrt 3 * mr * Real.sqrt mr) := by
    have hsq : Real.sqrt 3 ^ 2 * Real.sqrt mr ^ 2 = 3 * mr := by
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (le_of_lt hmr_pos)]
    field_simp
    nlinarith [hsq]
  have hnn : 0 ≤ (S - Real.sqrt 3 * Real.sqrt mr) ^ 2 / (3 * Real.sqrt 3 * mr * Real.sqrt mr) := by
    positivity
  linarith

theorem psi3_strict_supermartingale {m : ℕ} (hm : 1 ≤ m) (S : ℝ) :
    (psi3 (m + 1) (S + 1) + psi3 (m + 1) (S - 1)) / 2 < psi3 m S := by
  unfold psi3
  have hmr_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let mr : ℝ := (m : ℝ)
  have hm1_cast : ((m + 1 : ℕ) : ℝ) = mr + 1 := by push_cast; rfl
  rw [hm1_cast]
  change (((S + 1) / (3 * (mr + 1)) + ((S + 1) ^ 2 + 3 * (mr + 1)) / Real.sqrt (27 * (mr + 1) ^ 3) +
          ((S - 1) / (3 * (mr + 1)) + ((S - 1) ^ 2 + 3 * (mr + 1)) / Real.sqrt (27 * (mr + 1) ^ 3))) /
          2) <
        S / (3 * mr) + (S ^ 2 + 3 * mr) / Real.sqrt (27 * mr ^ 3)
  let w : ℝ := S ^ 2
  have hw : 0 ≤ w := sq_nonneg S
  let X : ℝ := (mr + 1) ^ 3 * (w + 3 * mr) ^ 2
  let Y : ℝ := mr ^ 3 * (w + 3 * mr + 4) ^ 2
  let Z : ℝ := 3 * mr * (mr + 1) * w
  have hX_nn : 0 ≤ X := by positivity
  have hY_nn : 0 ≤ Y := by positivity
  have hZ_nn : 0 ≤ Z := by positivity
  have hD1 : 0 < X - Y - Z := by
    have hid1 :
        X - Y - Z =
          (3 * mr ^ 2 + 3 * mr + 1) * w ^ 2 +
            (10 * mr ^ 3 + 15 * mr ^ 2 + 3 * mr) * w +
            mr ^ 2 * (3 * mr ^ 2 + 11 * mr + 9) := by
      dsimp only [X, Y, Z]; ring
    rw [hid1]
    positivity
  have hD2 : 0 < (X - Y - Z) ^ 2 - 4 * Y * Z := by
    have hid2 :
        (X - Y - Z) ^ 2 - 4 * Y * Z =
          (3 * mr * (mr + 1) * w ^ 2 + 8 * mr ^ 3 * w - mr ^ 3 * (3 * mr + 11)) ^ 2 +
            ((6 * mr ^ 2 + 6 * mr + 1) * w ^ 4 +
              (90 * mr ^ 4 + 128 * mr ^ 3 + 48 * mr ^ 2 + 6 * mr) * w ^ 3 +
              (300 * mr ^ 5 + 381 * mr ^ 4 + 166 * mr ^ 3 + 27 * mr ^ 2) * w ^ 2 +
              (90 * mr ^ 6 + 48 * mr ^ 5 + 144 * mr ^ 4 + 54 * mr ^ 3) * w +
              (54 * mr ^ 6 + 198 * mr ^ 5 + 81 * mr ^ 4)) := by
      dsimp only [X, Y, Z]; ring
    rw [hid2]
    positivity
  have hrad := sqrt_lt_sqrt_sub_sqrt_of_sos hX_nn hY_nn hZ_nn hD1 hD2
  have hsX : Real.sqrt X = (mr + 1) * Real.sqrt (mr + 1) * (w + 3 * mr) := by
    have hsq : X = ((mr + 1) * (w + 3 * mr)) ^ 2 * (mr + 1) := by dsimp only [X]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  have hsY : Real.sqrt Y = mr * Real.sqrt mr * (w + 3 * mr + 4) := by
    have hsq : Y = (mr * (w + 3 * mr + 4)) ^ 2 * mr := by dsimp only [Y]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  have hnegS : -S * Real.sqrt (3 * mr * (mr + 1)) ≤ Real.sqrt Z := by
    have hsZ : Real.sqrt Z = |S| * Real.sqrt (3 * mr * (mr + 1)) := by
      have hz_eq : Z = S ^ 2 * (3 * mr * (mr + 1)) := by dsimp only [Z, w]; ring
      rw [hz_eq, Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq_eq_abs]
    rw [hsZ]
    have hle_abs : -S ≤ |S| := neg_le_abs S
    exact mul_le_mul_of_nonneg_right hle_abs (Real.sqrt_nonneg _)
  rw [hsX, hsY] at hrad
  have hcore :
      -S * Real.sqrt (3 * mr * (mr + 1)) <
        (mr + 1) * Real.sqrt (mr + 1) * (w + 3 * mr) - mr * Real.sqrt mr * (w + 3 * mr + 4) :=
    lt_of_le_of_lt hnegS hrad
  rw [sqrt_27_cube (by linarith : 0 ≤ mr + 1), sqrt_27_cube (le_of_lt hmr_pos)]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsm_pos : 0 < Real.sqrt mr := Real.sqrt_pos.mpr hmr_pos
  have hsm1_pos : 0 < Real.sqrt (mr + 1) := Real.sqrt_pos.mpr (by linarith)
  have hmul_sqrt :
      Real.sqrt (3 * mr * (mr + 1)) = Real.sqrt 3 * Real.sqrt mr * Real.sqrt (mr + 1) := by
    rw [show 3 * mr * (mr + 1) = 3 * (mr * (mr + 1)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_mul (le_of_lt hmr_pos)]
    ring
  rw [hmul_sqrt] at hcore
  let D : ℝ := 3 * Real.sqrt 3 * mr * Real.sqrt mr * (mr + 1) * Real.sqrt (mr + 1)
  have hD_pos : 0 < D := by positivity
  suffices hscaled :
      D * (((S + 1) / (3 * (mr + 1)) +
              ((S + 1) ^ 2 + 3 * (mr + 1)) / (3 * Real.sqrt 3 * (mr + 1) * Real.sqrt (mr + 1)) +
            ((S - 1) / (3 * (mr + 1)) +
              ((S - 1) ^ 2 + 3 * (mr + 1)) / (3 * Real.sqrt 3 * (mr + 1) * Real.sqrt (mr + 1)))) /
            2 -
          (S / (3 * mr) + (S ^ 2 + 3 * mr) / (3 * Real.sqrt 3 * mr * Real.sqrt mr))) < 0 by
    nlinarith
  have hident :
      D * (((S + 1) / (3 * (mr + 1)) +
              ((S + 1) ^ 2 + 3 * (mr + 1)) / (3 * Real.sqrt 3 * (mr + 1) * Real.sqrt (mr + 1)) +
            ((S - 1) / (3 * (mr + 1)) +
              ((S - 1) ^ 2 + 3 * (mr + 1)) / (3 * Real.sqrt 3 * (mr + 1) * Real.sqrt (mr + 1)))) /
            2 -
          (S / (3 * mr) + (S ^ 2 + 3 * mr) / (3 * Real.sqrt 3 * mr * Real.sqrt mr))) =
        (-S * (Real.sqrt 3 * Real.sqrt mr * Real.sqrt (mr + 1)) -
          ((mr + 1) * Real.sqrt (mr + 1) * (w + 3 * mr) - mr * Real.sqrt mr * (w + 3 * mr + 4))) := by
    have hmr_ne : mr ≠ 0 := ne_of_gt hmr_pos
    have hmr1_ne : mr + 1 ≠ 0 := by linarith
    dsimp only [D, w]
    field_simp
    ring
  rw [hident]
  linarith

/-! ## 4. Pure Structural Integer Square Root & Bivariate Polynomial Evaluators -/

lemma safeFloorSqrt_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ safeFloorSqrt n := by
  unfold safeFloorSqrt
  dsimp only
  split_ifs with h1
  · exact h1.1
  · exact le_rfl

lemma safeFloorSqrt_sq_le (n : ℕ) : safeFloorSqrt n * safeFloorSqrt n ≤ n := by
  unfold safeFloorSqrt
  dsimp only
  split_ifs with h1 h2
  · exact h1.2
  · simpa using h2
  · simp

lemma safeFloorSqrt_le_real_sqrt (n : ℕ) : (safeFloorSqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
  have hle : safeFloorSqrt n * safeFloorSqrt n ≤ n := safeFloorSqrt_sq_le n
  have hle_r : ((safeFloorSqrt n : ℝ)) ^ 2 ≤ (n : ℝ) := by
    have : (safeFloorSqrt n : ℝ) * (safeFloorSqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    nlinarith
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (safeFloorSqrt n : ℝ))]
  exact Real.sqrt_le_sqrt hle_r

/-- Univariate polynomial evaluation over `ℝ` from low-to-high integer coefficients. -/
def zpolyEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * zpolyEval cs x

/-- Exact integer evaluation of a univariate polynomial in `ℤ[x]`. -/
def zpolyEvalInt : List ℤ → ℤ → ℤ
  | [], _ => 0
  | c :: cs, x => c + x * zpolyEvalInt cs x

lemma zpolyEval_intCast (p : List ℤ) (x : ℤ) :
    zpolyEval p (x : ℝ) = (zpolyEvalInt p x : ℝ) := by
  induction p with
  | nil => simp [zpolyEval, zpolyEvalInt]
  | cons c cs ih =>
      simp only [zpolyEval, zpolyEvalInt, ih]
      push_cast
      ring

/-- Strip trailing zero coefficients from `List ℤ`. -/
def zpolyStrip : List ℤ → List ℤ
  | [] => []
  | c :: cs =>
      let cs' := zpolyStrip cs
      if c = 0 ∧ cs'.isEmpty then [] else c :: cs'

lemma zpolyEval_strip (p : List ℤ) (x : ℝ) :
    zpolyEval (zpolyStrip p) x = zpolyEval p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
      simp only [zpolyStrip]
      split_ifs with h
      · rcases h with ⟨rfl, hemp⟩
        have hcs : zpolyStrip cs = [] := List.isEmpty_iff.mp hemp
        have h0 : zpolyEval cs x = 0 := by rw [← ih, hcs]; rfl
        simp [zpolyEval, h0]
      · simp [zpolyEval, ih]

def zpolyAddRaw : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: zpolyAddRaw as bs

def zpolyAdd (p q : List ℤ) : List ℤ :=
  zpolyStrip (zpolyAddRaw p q)

def zpolyScale (s : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => zpolyStrip ((s * c) :: zpolyScale s cs)

def zpolySub (p q : List ℤ) : List ℤ :=
  zpolyAdd p (zpolyScale (-1) q)

def zpolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: cs, q => zpolyAdd (zpolyScale c q) (zpolyStrip (0 :: zpolyMul cs q))

/-- Shift `p(x)` to the Taylor basis in `d = x - x₀`, i.e., `q(d) = p(x₀ + d)`. -/
def zpolyShift : List ℤ → ℤ → List ℤ
  | [], _ => []
  | c :: cs, x₀ => zpolyAdd [c] (zpolyMul [x₀, 1] (zpolyShift cs x₀))

def zpolyAllNonneg (p : List ℤ) : Bool :=
  p.all (fun c => decide (0 ≤ c))

lemma zpolyEval_addRaw (p q : List ℤ) (x : ℝ) :
    zpolyEval (zpolyAddRaw p q) x = zpolyEval p x + zpolyEval q x := by
  induction p generalizing q with
  | nil => simp [zpolyAddRaw, zpolyEval]
  | cons a as ih =>
      cases q with
      | nil => simp [zpolyAddRaw, zpolyEval]
      | cons b bs =>
          simp only [zpolyAddRaw, zpolyEval, ih]
          push_cast; ring

lemma zpolyEval_add (p q : List ℤ) (x : ℝ) :
    zpolyEval (zpolyAdd p q) x = zpolyEval p x + zpolyEval q x := by
  unfold zpolyAdd
  rw [zpolyEval_strip, zpolyEval_addRaw]

lemma zpolyEval_scale (s : ℤ) (p : List ℤ) (x : ℝ) :
    zpolyEval (zpolyScale s p) x = (s : ℝ) * zpolyEval p x := by
  induction p with
  | nil => simp [zpolyScale, zpolyEval]
  | cons c cs ih =>
      simp only [zpolyScale, zpolyEval_strip, zpolyEval, ih]
      push_cast; ring

lemma zpolyEval_sub (p q : List ℤ) (x : ℝ) :
    zpolyEval (zpolySub p q) x = zpolyEval p x - zpolyEval q x := by
  unfold zpolySub
  rw [zpolyEval_add, zpolyEval_scale]
  push_cast; ring

lemma zpolyEval_mul (p q : List ℤ) (x : ℝ) :
    zpolyEval (zpolyMul p q) x = zpolyEval p x * zpolyEval q x := by
  induction p with
  | nil => simp [zpolyMul, zpolyEval]
  | cons c cs ih =>
      simp only [zpolyMul, zpolyEval_add, zpolyEval_scale, zpolyEval_strip, zpolyEval, ih]
      push_cast; ring

lemma zpolyEval_shift (p : List ℤ) (x₀ : ℤ) (d : ℝ) :
    zpolyEval (zpolyShift p x₀) d = zpolyEval p ((x₀ : ℝ) + d) := by
  induction p with
  | nil => simp [zpolyShift, zpolyEval]
  | cons c cs ih =>
      simp only [zpolyShift, zpolyEval_add, zpolyEval_mul, zpolyEval, ih]
      push_cast; ring

lemma zpolyEval_nonneg_of_allNonneg {p : List ℤ} {d : ℝ}
    (hp : zpolyAllNonneg p = true) (hd : 0 ≤ d) :
    0 ≤ zpolyEval p d := by
  induction p with
  | nil => simp [zpolyEval]
  | cons c cs ih =>
      unfold zpolyAllNonneg at hp
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
      simp only [zpolyEval]
      have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hp.1
      have hcs : 0 ≤ zpolyEval cs d := ih hp.2
      positivity

/-- Bivariate polynomial `P(x, y) = ∑_k p_k(x) y^k` represented as `List (List ℤ)`. -/
def bpolyEval : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | p :: ps, x, y => zpolyEval p x + y * bpolyEval ps x y

def bpolyStrip : List (List ℤ) → List (List ℤ)
  | [] => []
  | p :: ps =>
      let p' := zpolyStrip p
      let ps' := bpolyStrip ps
      if p'.isEmpty ∧ ps'.isEmpty then [] else p' :: ps'

lemma bpolyEval_strip (P : List (List ℤ)) (x y : ℝ) :
    bpolyEval (bpolyStrip P) x y = bpolyEval P x y := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
      simp only [bpolyStrip]
      split_ifs with h
      · have hp : zpolyStrip p = [] := List.isEmpty_iff.mp h.1
        have hps : bpolyStrip ps = [] := List.isEmpty_iff.mp h.2
        have hp_eval : zpolyEval p x = 0 := by rw [← zpolyEval_strip p x, hp]; simp [zpolyEval]
        have hps_eval : bpolyEval ps x y = 0 := by rw [← ih, hps]; simp [bpolyEval]
        simp [bpolyEval, hp_eval, hps_eval]
      · simp [bpolyEval, zpolyEval_strip, ih]

def bpolyAddRaw : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], Q => Q
  | P, [] => P
  | p :: ps, q :: qs => zpolyAdd p q :: bpolyAddRaw ps qs

def bpolyAdd (P Q : List (List ℤ)) : List (List ℤ) :=
  bpolyStrip (bpolyAddRaw P Q)

def bpolyScale (s : ℤ) : List (List ℤ) → List (List ℤ) :=
  fun P => bpolyStrip (P.map (zpolyScale s))

def bpolySub (P Q : List (List ℤ)) : List (List ℤ) :=
  bpolyAdd P (bpolyScale (-1) Q)

def bpolyScalePoly (c : List ℤ) (Q : List (List ℤ)) : List (List ℤ) :=
  bpolyStrip (Q.map (zpolyMul c))

def bpolyMul : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | p :: ps, Q => bpolyAdd (bpolyScalePoly p Q) (bpolyStrip ([] :: bpolyMul ps Q))

def bpolyShiftX (P : List (List ℤ)) (x₀ : ℤ) : List (List ℤ) :=
  bpolyStrip (P.map (fun p => zpolyShift p x₀))

/-- Multiply `P(x, y)` by `(x + y)` in `ℤ[x][y]`. -/
def bpolyMulXPlusY (P : List (List ℤ)) : List (List ℤ) :=
  bpolyAdd (bpolyScalePoly [0, 1] P) (bpolyStrip ([] :: P))

/-- Iteratively multiply `P(x, y)` by `(x + y)^r`. -/
def bpolyMulXPlusYIter : ℕ → List (List ℤ) → List (List ℤ)
  | 0, P => P
  | r + 1, P => bpolyMulXPlusY (bpolyMulXPlusYIter r P)

/-- Boolean certificate that every coefficient is `≥ 0` and the `(0, 0)` constant term is `> 0`. -/
def bpolyAllPos : List (List ℤ) → Bool
  | (c₀ :: cs₀) :: ps =>
      decide (0 < c₀) && zpolyAllNonneg cs₀ && ps.all zpolyAllNonneg
  | _ => false

/-- Check that every stored coefficient across all non-empty rows is `≥ lb`. -/
def bpolyAllGe (lb : ℤ) (P : List (List ℤ)) : Bool :=
  P.all (fun row => !row.isEmpty && row.all (fun c => decide (lb ≤ c)))

lemma bpolyEval_addRaw (P Q : List (List ℤ)) (x y : ℝ) :
    bpolyEval (bpolyAddRaw P Q) x y = bpolyEval P x y + bpolyEval Q x y := by
  induction P generalizing Q with
  | nil => simp [bpolyAddRaw, bpolyEval]
  | cons p ps ih =>
      cases Q with
      | nil => simp [bpolyAddRaw, bpolyEval]
      | cons q qs =>
          simp only [bpolyAddRaw, bpolyEval, zpolyEval_add, ih]
          ring

lemma bpolyEval_add (P Q : List (List ℤ)) (x y : ℝ) :
    bpolyEval (bpolyAdd P Q) x y = bpolyEval P x y + bpolyEval Q x y := by
  unfold bpolyAdd
  rw [bpolyEval_strip, bpolyEval_addRaw]

lemma bpolyEval_scale (s : ℤ) (P : List (List ℤ)) (x y : ℝ) :
    bpolyEval (bpolyScale s P) x y = (s : ℝ) * bpolyEval P x y := by
  unfold bpolyScale
  rw [bpolyEval_strip]
  induction P with
  | nil => simp [bpolyEval]
  | cons p ps ih =>
      simp only [List.map_cons, bpolyEval, zpolyEval_scale, ih]
      ring

lemma bpolyEval_sub (P Q : List (List ℤ)) (x y : ℝ) :
    bpolyEval (bpolySub P Q) x y = bpolyEval P x y - bpolyEval Q x y := by
  unfold bpolySub
  rw [bpolyEval_add, bpolyEval_scale]
  push_cast; ring

lemma bpolyEval_scalePoly (c : List ℤ) (Q : List (List ℤ)) (x y : ℝ) :
    bpolyEval (bpolyScalePoly c Q) x y = zpolyEval c x * bpolyEval Q x y := by
  unfold bpolyScalePoly
  rw [bpolyEval_strip]
  induction Q with
  | nil => simp [bpolyEval]
  | cons q qs ih =>
      simp only [List.map_cons, bpolyEval, zpolyEval_mul, ih]
      ring

lemma bpolyEval_mul (P Q : List (List ℤ)) (x y : ℝ) :
    bpolyEval (bpolyMul P Q) x y = bpolyEval P x y * bpolyEval Q x y := by
  induction P with
  | nil => simp [bpolyMul, bpolyEval]
  | cons p ps ih =>
      simp only [bpolyMul, bpolyEval_add, bpolyEval_scalePoly, bpolyEval_strip,
        bpolyEval, zpolyEval, ih]
      ring

lemma bpolyEval_shiftX (P : List (List ℤ)) (x₀ : ℤ) (d y : ℝ) :
    bpolyEval (bpolyShiftX P x₀) d y = bpolyEval P ((x₀ : ℝ) + d) y := by
  unfold bpolyShiftX
  rw [bpolyEval_strip]
  induction P with
  | nil => simp [bpolyEval]
  | cons p ps ih =>
      simp only [List.map_cons, bpolyEval, zpolyEval_shift, ih]

lemma bpolyEval_mulXPlusY (P : List (List ℤ)) (x y : ℝ) :
    bpolyEval (bpolyMulXPlusY P) x y = (x + y) * bpolyEval P x y := by
  unfold bpolyMulXPlusY
  rw [bpolyEval_add, bpolyEval_scalePoly, bpolyEval_strip]
  simp only [bpolyEval, zpolyEval]
  ring

lemma bpolyEval_mulXPlusYIter (r : ℕ) (P : List (List ℤ)) (x y : ℝ) :
    bpolyEval (bpolyMulXPlusYIter r P) x y = (x + y) ^ r * bpolyEval P x y := by
  induction r with
  | zero => simp [bpolyMulXPlusYIter]
  | succ k ih =>
      simp only [bpolyMulXPlusYIter, bpolyEval_mulXPlusY, ih, pow_succ']
      ring

lemma bpolyEval_nonneg_of_rows {ps : List (List ℤ)} {d w : ℝ}
    (hps : ps.all zpolyAllNonneg = true) (hd : 0 ≤ d) (hw : 0 ≤ w) :
    0 ≤ bpolyEval ps d w := by
  induction ps with
  | nil => simp [bpolyEval]
  | cons p rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hps
      simp only [bpolyEval]
      have hp := zpolyEval_nonneg_of_allNonneg hps.1 hd
      have hr := ih hps.2
      positivity

theorem bpolyEval_pos_of_allPos {P : List (List ℤ)} {d w : ℝ}
    (hP : bpolyAllPos P = true) (hd : 0 ≤ d) (hw : 0 ≤ w) :
    0 < bpolyEval P d w := by
  match P with
  | [] => simp [bpolyAllPos] at hP
  | [] :: _ => simp [bpolyAllPos] at hP
  | (c₀ :: cs₀) :: ps =>
      simp only [bpolyAllPos, Bool.and_eq_true, decide_eq_true_eq] at hP
      simp only [bpolyEval, zpolyEval]
      have hc₀ : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hP.1.1
      have hcs₀ : 0 ≤ zpolyEval cs₀ d := zpolyEval_nonneg_of_allNonneg hP.1.2 hd
      have hps : 0 ≤ bpolyEval ps d w := bpolyEval_nonneg_of_rows hP.2 hd hw
      have hmid : 0 ≤ d * zpolyEval cs₀ d + w * bpolyEval ps d w := by positivity
      linarith

/-! ## 5. Degree-4 Asymmetric Two-Square SOS Supermartingale `Ψ_4` -/

theorem psi4_pos {m : ℕ} (hm : 1 ≤ m) (S : ℝ) : 0 < psi4 m S := by
  unfold psi4
  have hmr_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let mr : ℝ := (m : ℝ)
  change 0 < ((9 * S ^ 4 + 36 * mr * S ^ 2 + 92 * mr ^ 2) / (mr ^ 2 * Real.sqrt mr) +
    (16 * S ^ 3 + 48 * mr * S) / mr ^ 2) / 200
  have hsm_pos : 0 < Real.sqrt mr := Real.sqrt_pos.mpr hmr_pos
  let t : ℝ := S / Real.sqrt mr
  have hS : S = t * Real.sqrt mr := by dsimp only [t]; field_simp
  have hnum_eq :
      (9 * S ^ 4 + 36 * mr * S ^ 2 + 92 * mr ^ 2) / (mr ^ 2 * Real.sqrt mr) +
        (16 * S ^ 3 + 48 * mr * S) / mr ^ 2 =
        (9 * t ^ 4 + 16 * t ^ 3 + 36 * t ^ 2 + 48 * t + 92) / Real.sqrt mr := by
    rw [hS]
    have hsq : Real.sqrt mr ^ 2 = mr := Real.sq_sqrt (le_of_lt hmr_pos)
    have h1 : (t * Real.sqrt mr) ^ 4 = t ^ 4 * mr ^ 2 := by
      calc (t * Real.sqrt mr) ^ 4 = t ^ 4 * (Real.sqrt mr ^ 2) ^ 2 := by ring
        _ = t ^ 4 * mr ^ 2 := by rw [hsq]
    have h2 : (t * Real.sqrt mr) ^ 2 = t ^ 2 * mr := by
      calc (t * Real.sqrt mr) ^ 2 = t ^ 2 * Real.sqrt mr ^ 2 := by ring
        _ = t ^ 2 * mr := by rw [hsq]
    have h3 : (t * Real.sqrt mr) ^ 3 = t ^ 3 * mr * Real.sqrt mr := by
      calc (t * Real.sqrt mr) ^ 3 = t ^ 3 * Real.sqrt mr ^ 2 * Real.sqrt mr := by ring
        _ = t ^ 3 * mr * Real.sqrt mr := by rw [hsq]
    have hmr_ne : mr ≠ 0 := ne_of_gt hmr_pos
    rw [h1, h2, h3]
    field_simp
    rw [hsq]
    ring
  rw [hnum_eq]
  have hpoly_pos : 0 < 9 * t ^ 4 + 16 * t ^ 3 + 36 * t ^ 2 + 48 * t + 92 := by
    have hsos :
        9 * t ^ 4 + 16 * t ^ 3 + 36 * t ^ 2 + 48 * t + 92 =
          (3 * t ^ 2 + (8 / 3 : ℝ) * t) ^ 2 +
            (260 / 9 : ℝ) * (t + 54 / 65) ^ 2 + 4684 / 65 := by
      ring
    rw [hsos]
    positivity
  positivity

theorem psi4_majorizes {m : ℕ} (hm : 1 ≤ m) (S : ℝ) : S / (m : ℝ) ≤ psi4 m S := by
  unfold psi4
  have hmr_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let mr : ℝ := (m : ℝ)
  change S / mr ≤ ((9 * S ^ 4 + 36 * mr * S ^ 2 + 92 * mr ^ 2) / (mr ^ 2 * Real.sqrt mr) +
    (16 * S ^ 3 + 48 * mr * S) / mr ^ 2) / 200
  have hsm_pos : 0 < Real.sqrt mr := Real.sqrt_pos.mpr hmr_pos
  let t : ℝ := S / Real.sqrt mr
  have hS : S = t * Real.sqrt mr := by dsimp only [t]; field_simp
  have hdiff_eq :
      ((9 * S ^ 4 + 36 * mr * S ^ 2 + 92 * mr ^ 2) / (mr ^ 2 * Real.sqrt mr) +
          (16 * S ^ 3 + 48 * mr * S) / mr ^ 2) / 200 - S / mr =
        (9 * t ^ 4 + 16 * t ^ 3 + 36 * t ^ 2 - 152 * t + 92) / (200 * Real.sqrt mr) := by
    rw [hS]
    have hsq : Real.sqrt mr ^ 2 = mr := Real.sq_sqrt (le_of_lt hmr_pos)
    have h1 : (t * Real.sqrt mr) ^ 4 = t ^ 4 * mr ^ 2 := by
      calc (t * Real.sqrt mr) ^ 4 = t ^ 4 * (Real.sqrt mr ^ 2) ^ 2 := by ring
        _ = t ^ 4 * mr ^ 2 := by rw [hsq]
    have h2 : (t * Real.sqrt mr) ^ 2 = t ^ 2 * mr := by
      calc (t * Real.sqrt mr) ^ 2 = t ^ 2 * Real.sqrt mr ^ 2 := by ring
        _ = t ^ 2 * mr := by rw [hsq]
    have h3 : (t * Real.sqrt mr) ^ 3 = t ^ 3 * mr * Real.sqrt mr := by
      calc (t * Real.sqrt mr) ^ 3 = t ^ 3 * Real.sqrt mr ^ 2 * Real.sqrt mr := by ring
        _ = t ^ 3 * mr * Real.sqrt mr := by rw [hsq]
    have hmr_ne : mr ≠ 0 := ne_of_gt hmr_pos
    rw [h1, h2, h3]
    field_simp
    rw [hsq]
    ring
  have hsos :
      9 * t ^ 4 + 16 * t ^ 3 + 36 * t ^ 2 - 152 * t + 92 =
        (t - 1) ^ 2 * ((3 * t + 17 / 3) ^ 2 + 530 / 9) + (2 * t - 1) ^ 2 := by
    ring
  have hnn : 0 ≤ (9 * t ^ 4 + 16 * t ^ 3 + 36 * t ^ 2 - 152 * t + 92) / (200 * Real.sqrt mr) := by
    rw [hsos]; positivity
  linarith

def aPsi4 : List (List ℤ) := [[0, 0, 92], [0, 36], [9]]
def aNextPsi4 : List (List ℤ) := [[137, 220, 92], [90, 36], [9]]
def bPsi4 : List (List ℤ) := [[0, 48], [16]]
def bNextPsi4 : List (List ℤ) := [[96, 48], [16]]

def xwPsi4 : List (List ℤ) :=
  bpolySub (bpolyMul [[2, 6, 6, 2]] aPsi4) (bpolyMul [[0, 0, 1, 2]] aNextPsi4)

def ydPsi4 : List (List ℤ) :=
  bpolyMul [[2, 2]]
    (bpolySub (bpolyMul [[0, 0, 1]] bNextPsi4) (bpolyMul [[1, 2, 1]] bPsi4))

def dwPsi4 : List (List ℤ) :=
  bpolySub (bpolyMul xwPsi4 xwPsi4) (bpolyMul [[], [0, 1]] (bpolyMul ydPsi4 ydPsi4))

def sq1Psi4 : List (List ℤ) :=
  [[0, 0, 0, 0, -315], [0, 0, 537, -2048], [0, 1000, 2025]]

def sq2Psi4 : List (List ℤ) :=
  [[0, 0, 0, 0, -768], [0, 0, 0, 840]]

def remPsi4 : List (List ℤ) :=
  bpolySub (bpolyScale 2025 dwPsi4)
    (bpolyAdd (bpolyMul sq1Psi4 sq1Psi4) (bpolyMul sq2Psi4 sq2Psi4))

theorem xwPsi4_shifted_pos : bpolyAllPos (bpolyShiftX xwPsi4 1) = true := by decide

theorem remPsi4_480_pos :
    bpolyAllPos (bpolyShiftX remPsi4 480) = true ∧
      bpolyAllGe 1450 (bpolyShiftX remPsi4 480) = true := by
  decide

/-- Check two-square rational SOS certificate at integer `m` (`1 ≤ m ≤ 479`) for `dwPsi4`. -/
def psi4CheckBeta (a0 a1 a2 a3 a4 beta : ℤ) : Bool :=
  let b2 := 4 * a4 * a2 - a3 * a3 + 4 * a4 * beta
  let b1 := 4 * a4 * a1 + 2 * a3 * beta
  let b0 := 4 * a4 * a0 - beta * beta
  decide (0 < a4) && decide (0 < b2) && decide (0 < b0) &&
    (decide (0 ≤ b1) || decide (b1 * b1 < 4 * b2 * b0))

def psi4SmallSOSCheck (m : ℕ) : Bool :=
  match dwPsi4.map (fun p => zpolyEvalInt p (m : ℤ)) with
  | [a0, a1, a2, a3, a4] =>
      let limB : ℤ := (safeFloorSqrt (4 * a4 * a0).toNat : ℤ)
      [6, 7, 8, 10].any (fun k : ℕ =>
        psi4CheckBeta a0 a1 a2 a3 a4 ((limB * (k : ℤ)) / 40))
  | _ => false

theorem psi4SmallAllValid :
    (List.range' 1 479).all psi4SmallSOSCheck = true := by
  decide +kernel

lemma psi4_dw_pos_of_beta {a0 a1 a2 a3 a4 beta : ℤ} {w : ℝ}
    (hchk : psi4CheckBeta a0 a1 a2 a3 a4 beta = true) (hw : 0 ≤ w) :
    0 < (a0 : ℝ) + w * ((a1 : ℝ) + w * ((a2 : ℝ) + w * ((a3 : ℝ) + w * (a4 : ℝ)))) := by
  unfold psi4CheckBeta at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨ha4, hb2⟩, hb0⟩, hb1_cases⟩
  let b2 : ℝ := 4 * (a4 : ℝ) * (a2 : ℝ) - (a3 : ℝ) ^ 2 + 4 * (a4 : ℝ) * (beta : ℝ)
  let b1 : ℝ := 4 * (a4 : ℝ) * (a1 : ℝ) + 2 * (a3 : ℝ) * (beta : ℝ)
  let b0 : ℝ := 4 * (a4 : ℝ) * (a0 : ℝ) - (beta : ℝ) ^ 2
  have ha4_r : (0 : ℝ) < a4 := by exact_mod_cast ha4
  have hb2_r : 0 < b2 := by
    have hcast : (0 : ℝ) < 4 * (a4 : ℝ) * (a2 : ℝ) - (a3 : ℝ) * (a3 : ℝ) + 4 * (a4 : ℝ) * (beta : ℝ) := by
      exact_mod_cast hb2
    dsimp only [b2]; nlinarith
  have hb0_r : 0 < b0 := by
    have hcast : (0 : ℝ) < 4 * (a4 : ℝ) * (a0 : ℝ) - (beta : ℝ) * (beta : ℝ) := by
      exact_mod_cast hb0
    dsimp only [b0]; nlinarith
  have hid :
      4 * (a4 : ℝ) *
          ((a0 : ℝ) + w * ((a1 : ℝ) + w * ((a2 : ℝ) + w * ((a3 : ℝ) + w * (a4 : ℝ))))) =
        (2 * (a4 : ℝ) * w ^ 2 + (a3 : ℝ) * w - (beta : ℝ)) ^ 2 +
          (b2 * w ^ 2 + b1 * w + b0) := by
    dsimp only [b2, b1, b0]; ring
  have hquad_pos : 0 < b2 * w ^ 2 + b1 * w + b0 := by
    rcases hb1_cases with hb1_nn | hdisc
    · have hb1_r : (0 : ℝ) ≤ b1 := by dsimp only [b1]; exact_mod_cast hb1_nn
      positivity
    · have hdisc_r : b1 ^ 2 < 4 * b2 * b0 := by
        have hcast :
            (4 * (a4 : ℝ) * (a1 : ℝ) + 2 * (a3 : ℝ) * (beta : ℝ)) *
              (4 * (a4 : ℝ) * (a1 : ℝ) + 2 * (a3 : ℝ) * (beta : ℝ)) <
            4 * (4 * (a4 : ℝ) * (a2 : ℝ) - (a3 : ℝ) * (a3 : ℝ) + 4 * (a4 : ℝ) * (beta : ℝ)) *
              (4 * (a4 : ℝ) * (a0 : ℝ) - (beta : ℝ) * (beta : ℝ)) := by
          exact_mod_cast hdisc
        dsimp only [b2, b1, b0]; nlinarith
      have h4 :
          4 * b2 * (b2 * w ^ 2 + b1 * w + b0) =
            (2 * b2 * w + b1) ^ 2 + (4 * b2 * b0 - b1 ^ 2) := by ring
      nlinarith [sq_nonneg (2 * b2 * w + b1)]
  have h4pos :
      0 < 4 * (a4 : ℝ) *
        ((a0 : ℝ) + w * ((a1 : ℝ) + w * ((a2 : ℝ) + w * ((a3 : ℝ) + w * (a4 : ℝ))))) := by
    rw [hid]
    nlinarith [sq_nonneg (2 * (a4 : ℝ) * w ^ 2 + (a3 : ℝ) * w - (beta : ℝ))]
  nlinarith

lemma dwPsi4_pos {m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : 0 ≤ w) :
    0 < bpolyEval dwPsi4 (m : ℝ) w := by
  by_cases hm480 : 480 ≤ m
  · let d : ℝ := (m : ℝ) - 480
    have hd : 0 ≤ d := by
      dsimp only [d]
      have : (480 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm480
      linarith
    have hm_eq : (m : ℝ) = ((480 : ℤ) : ℝ) + d := by dsimp only [d]; push_cast; ring
    have hrem_pos : 0 < bpolyEval remPsi4 (m : ℝ) w := by
      rw [hm_eq, ← bpolyEval_shiftX remPsi4 480 d w]
      exact bpolyEval_pos_of_allPos remPsi4_480_pos.1 hd hw
    have hdecomp :
        (2025 : ℝ) * bpolyEval dwPsi4 (m : ℝ) w =
          bpolyEval sq1Psi4 (m : ℝ) w ^ 2 + bpolyEval sq2Psi4 (m : ℝ) w ^ 2 +
            bpolyEval remPsi4 (m : ℝ) w := by
      have hr :
          bpolyEval remPsi4 (m : ℝ) w =
            (2025 : ℝ) * bpolyEval dwPsi4 (m : ℝ) w -
              (bpolyEval sq1Psi4 (m : ℝ) w ^ 2 + bpolyEval sq2Psi4 (m : ℝ) w ^ 2) := by
        unfold remPsi4
        rw [bpolyEval_sub, bpolyEval_scale, bpolyEval_add, bpolyEval_mul, bpolyEval_mul]
        push_cast; ring
      linarith
    nlinarith [sq_nonneg (bpolyEval sq1Psi4 (m : ℝ) w),
               sq_nonneg (bpolyEval sq2Psi4 (m : ℝ) w)]
  · have hmem : m ∈ List.range' 1 479 := by
      rw [List.mem_range']
      exact ⟨m - 1, by omega, by omega⟩
    have hchk := List.all_eq_true.mp psi4SmallAllValid m hmem
    unfold psi4SmallSOSCheck at hchk
    have hlen : dwPsi4.length = 5 := by decide
    match hdw : dwPsi4 with
    | [p0, p1, p2, p3, p4] =>
        simp only [hdw, List.map, List.any_eq_true] at hchk
        rcases hchk with ⟨k, _hk_mem, hk_beta⟩
        simp only [bpolyEval]
        have hm_int : (m : ℝ) = ((m : ℤ) : ℝ) := by push_cast; rfl
        rw [hm_int, zpolyEval_intCast, zpolyEval_intCast, zpolyEval_intCast,
            zpolyEval_intCast, zpolyEval_intCast]
        have h_eval := psi4_dw_pos_of_beta hk_beta hw
        linarith
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
        rw [hdw] at hlen; simp at hlen

theorem psi4_strict_supermartingale {m : ℕ} (hm : 1 ≤ m) (S : ℝ) :
    (psi4 (m + 1) (S + 1) + psi4 (m + 1) (S - 1)) / 2 < psi4 m S := by
  unfold psi4
  have hmr_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let mr : ℝ := (m : ℝ)
  have hsm_pos : 0 < Real.sqrt mr := Real.sqrt_pos.mpr hmr_pos
  have hm1_cast : ((m + 1 : ℕ) : ℝ) = mr + 1 := by push_cast; rfl
  rw [hm1_cast]
  change ((((9 * (S + 1) ^ 4 + 36 * (mr + 1) * (S + 1) ^ 2 + 92 * (mr + 1) ^ 2) /
              ((mr + 1) ^ 2 * Real.sqrt (mr + 1)) +
            (16 * (S + 1) ^ 3 + 48 * (mr + 1) * (S + 1)) / (mr + 1) ^ 2) / 200 +
          ((9 * (S - 1) ^ 4 + 36 * (mr + 1) * (S - 1) ^ 2 + 92 * (mr + 1) ^ 2) /
              ((mr + 1) ^ 2 * Real.sqrt (mr + 1)) +
            (16 * (S - 1) ^ 3 + 48 * (mr + 1) * (S - 1)) / (mr + 1) ^ 2) / 200) / 2) <
        ((9 * S ^ 4 + 36 * mr * S ^ 2 + 92 * mr ^ 2) / (mr ^ 2 * Real.sqrt mr) +
          (16 * S ^ 3 + 48 * mr * S) / mr ^ 2) / 200
  let w : ℝ := S ^ 2
  have hw : 0 ≤ w := sq_nonneg S
  have ha_cur :
      9 * S ^ 4 + 36 * mr * S ^ 2 + 92 * mr ^ 2 = bpolyEval aPsi4 mr w := by
    simp only [aPsi4, bpolyEval, zpolyEval, w]; push_cast; ring
  have hb_cur : 16 * S ^ 3 + 48 * mr * S = S * bpolyEval bPsi4 mr w := by
    simp only [bPsi4, bpolyEval, zpolyEval, w]; push_cast; ring
  have ha_nxt :
      ((9 * (S + 1) ^ 4 + 36 * (mr + 1) * (S + 1) ^ 2 + 92 * (mr + 1) ^ 2) +
        (9 * (S - 1) ^ 4 + 36 * (mr + 1) * (S - 1) ^ 2 + 92 * (mr + 1) ^ 2)) / 2 =
        bpolyEval aNextPsi4 mr w := by
    simp only [aNextPsi4, bpolyEval, zpolyEval, w]; push_cast; ring
  have hb_nxt :
      ((16 * (S + 1) ^ 3 + 48 * (mr + 1) * (S + 1)) +
        (16 * (S - 1) ^ 3 + 48 * (mr + 1) * (S - 1))) / 2 =
        S * bpolyEval bNextPsi4 mr w := by
    simp only [bNextPsi4, bpolyEval, zpolyEval, w]; push_cast; ring
  have han_pos : 0 < bpolyEval aNextPsi4 mr w := by
    simp only [aNextPsi4, bpolyEval, zpolyEval]; push_cast; positivity
  have hinv : 1 / Real.sqrt (mr + 1) < (2 * mr + 1) / (2 * (mr + 1) * Real.sqrt mr) :=
    inv_sqrt_succ_lt hm
  have hsm1_pos : 0 < Real.sqrt (mr + 1) := Real.sqrt_pos.mpr (by linarith)
  have hev_step :
      bpolyEval aNextPsi4 mr w / ((mr + 1) ^ 2 * Real.sqrt (mr + 1)) <
        bpolyEval aNextPsi4 mr w * (2 * mr + 1) / (2 * (mr + 1) ^ 3 * Real.sqrt mr) := by
    have h1 :
        bpolyEval aNextPsi4 mr w / ((mr + 1) ^ 2 * Real.sqrt (mr + 1)) =
          (bpolyEval aNextPsi4 mr w / (mr + 1) ^ 2) * (1 / Real.sqrt (mr + 1)) := by
      field_simp
    have h2 :
        bpolyEval aNextPsi4 mr w * (2 * mr + 1) / (2 * (mr + 1) ^ 3 * Real.sqrt mr) =
          (bpolyEval aNextPsi4 mr w / (mr + 1) ^ 2) *
            ((2 * mr + 1) / (2 * (mr + 1) * Real.sqrt mr)) := by
      field_simp
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left hinv (by positivity)
  have hxw_eval :
      bpolyEval xwPsi4 mr w =
        2 * (mr + 1) ^ 3 * bpolyEval aPsi4 mr w - mr ^ 2 * (2 * mr + 1) * bpolyEval aNextPsi4 mr w := by
    unfold xwPsi4
    rw [bpolyEval_sub, bpolyEval_mul, bpolyEval_mul]
    simp only [bpolyEval, zpolyEval]; push_cast; ring
  have hyd_eval :
      bpolyEval ydPsi4 mr w =
        2 * (mr + 1) * (mr ^ 2 * bpolyEval bNextPsi4 mr w - (mr + 1) ^ 2 * bpolyEval bPsi4 mr w) := by
    unfold ydPsi4
    rw [bpolyEval_mul, bpolyEval_sub, bpolyEval_mul, bpolyEval_mul]
    simp only [bpolyEval, zpolyEval]; push_cast; ring
  have h1_le_mr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hxw_pos : 0 < bpolyEval xwPsi4 mr w := by
    have hmr_eq : mr = ((1 : ℤ) : ℝ) + (mr - 1) := by push_cast; ring
    have hd_nn : 0 ≤ mr - 1 := by dsimp only [mr]; linarith
    rw [hmr_eq, ← bpolyEval_shiftX xwPsi4 1 (mr - 1) w]
    exact bpolyEval_pos_of_allPos xwPsi4_shifted_pos hd_nn hw
  have hdw_eval :
      bpolyEval dwPsi4 mr w =
        bpolyEval xwPsi4 mr w ^ 2 - mr * w * bpolyEval ydPsi4 mr w ^ 2 := by
    unfold dwPsi4
    rw [bpolyEval_sub, bpolyEval_mul, bpolyEval_mul, bpolyEval_mul]
    simp only [bpolyEval, zpolyEval]; push_cast; ring
  have hdw_pos : 0 < bpolyEval dwPsi4 mr w := dwPsi4_pos hm hw
  have hcore : S * Real.sqrt mr * bpolyEval ydPsi4 mr w < bpolyEval xwPsi4 mr w := by
    have hsq_lt : (S * Real.sqrt mr * bpolyEval ydPsi4 mr w) ^ 2 < bpolyEval xwPsi4 mr w ^ 2 := by
      have hlhs_sq :
          (S * Real.sqrt mr * bpolyEval ydPsi4 mr w) ^ 2 =
            mr * w * bpolyEval ydPsi4 mr w ^ 2 := by
        calc (S * Real.sqrt mr * bpolyEval ydPsi4 mr w) ^ 2
            = Real.sqrt mr ^ 2 * S ^ 2 * bpolyEval ydPsi4 mr w ^ 2 := by ring
          _ = mr * w * bpolyEval ydPsi4 mr w ^ 2 := by
            rw [Real.sq_sqrt (le_of_lt hmr_pos)]
      rw [hlhs_sq]
      linarith
    nlinarith
  have hrat_lt :
      bpolyEval aNextPsi4 mr w * (2 * mr + 1) / (2 * (mr + 1) ^ 3 * Real.sqrt mr) +
        S * bpolyEval bNextPsi4 mr w / (mr + 1) ^ 2 <
      bpolyEval aPsi4 mr w / (mr ^ 2 * Real.sqrt mr) + S * bpolyEval bPsi4 mr w / mr ^ 2 := by
    let D : ℝ := 2 * mr ^ 2 * (mr + 1) ^ 3 * Real.sqrt mr
    have hD_pos : 0 < D := by positivity
    suffices hD_diff :
        0 < D * ((bpolyEval aPsi4 mr w / (mr ^ 2 * Real.sqrt mr) +
                  S * bpolyEval bPsi4 mr w / mr ^ 2) -
                (bpolyEval aNextPsi4 mr w * (2 * mr + 1) / (2 * (mr + 1) ^ 3 * Real.sqrt mr) +
                  S * bpolyEval bNextPsi4 mr w / (mr + 1) ^ 2)) by
      nlinarith
    have hidD :
        D * ((bpolyEval aPsi4 mr w / (mr ^ 2 * Real.sqrt mr) +
                S * bpolyEval bPsi4 mr w / mr ^ 2) -
              (bpolyEval aNextPsi4 mr w * (2 * mr + 1) / (2 * (mr + 1) ^ 3 * Real.sqrt mr) +
                S * bpolyEval bNextPsi4 mr w / (mr + 1) ^ 2)) =
          bpolyEval xwPsi4 mr w - S * Real.sqrt mr * bpolyEval ydPsi4 mr w := by
      have hmr_p : 0 < mr := hmr_pos
      have hm1_p : 0 < mr + 1 := by linarith
      rw [hxw_eval, hyd_eval]
      dsimp only [D]
      field_simp
      ring
    rw [hidD]
    linarith
  have havg_split :
      (((9 * (S + 1) ^ 4 + 36 * (mr + 1) * (S + 1) ^ 2 + 92 * (mr + 1) ^ 2) /
            ((mr + 1) ^ 2 * Real.sqrt (mr + 1)) +
          (16 * (S + 1) ^ 3 + 48 * (mr + 1) * (S + 1)) / (mr + 1) ^ 2) / 200 +
        ((9 * (S - 1) ^ 4 + 36 * (mr + 1) * (S - 1) ^ 2 + 92 * (mr + 1) ^ 2) /
            ((mr + 1) ^ 2 * Real.sqrt (mr + 1)) +
          (16 * (S - 1) ^ 3 + 48 * (mr + 1) * (S - 1)) / (mr + 1) ^ 2) / 200) / 2 =
      (bpolyEval aNextPsi4 mr w / ((mr + 1) ^ 2 * Real.sqrt (mr + 1)) +
        S * bpolyEval bNextPsi4 mr w / (mr + 1) ^ 2) / 200 := by
    rw [← ha_nxt, ← hb_nxt]
    ring
  rw [havg_split, ha_cur, hb_cur]
  linarith

/-! ## 6. Degree-2 `√2` Ceiling & Degree-6 `0.875√n` Pólya–SOS Supermartingale -/

/-- Algebraic degree-2 Shepp supermartingale ceiling (`deg2_shepp_supermartingale_ge_sqrt2`):
Any quadratic `P_2(t) = a_2 t^2 + a_1 t + a_0` satisfying `t ≤ P_2(t)` on `ℝ`, tangency
`P_2(t_0) = t_0` at `t_0 > 0`, and non-positive Shepp drift `P_2''(t) - t P_2'(t) - P_2(t) ≤ 0`
on `ℝ` must have `2 ≤ t_0 ^ 2` and `√2 ≤ t_0`. -/
theorem deg2_shepp_supermartingale_ge_sqrt2
    {a₂ a₁ a₀ t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hmaj : ∀ t : ℝ, t ≤ a₂ * t ^ 2 + a₁ * t + a₀)
    (htang : a₂ * t₀ ^ 2 + a₁ * t₀ + a₀ = t₀)
    (hdrift : ∀ t : ℝ, 2 * a₂ - t * (2 * a₂ * t + a₁) - (a₂ * t ^ 2 + a₁ * t + a₀) ≤ 0) :
    2 ≤ t₀ ^ 2 ∧ Real.sqrt 2 ≤ t₀ := by
  have ha₂_nn : 0 ≤ a₂ := by
    have h1 := hmaj (t₀ + 1)
    have h2 := hmaj (t₀ - 1)
    nlinarith
  have ha₂_pos : 0 < a₂ := by
    by_contra hnot
    have ha₂_zero : a₂ = 0 := le_antisymm (not_lt.mp hnot) ha₂_nn
    subst ha₂_zero
    have h1 := hmaj (t₀ + 1)
    have h2 := hmaj (t₀ - 1)
    have ha₁ : a₁ = 1 := by nlinarith
    have ha₀ : a₀ = 0 := by nlinarith
    have hd_neg1 := hdrift (-1)
    nlinarith
  have hslope : 2 * a₂ * t₀ + a₁ - 1 = 0 := by
    let ε : ℝ := -(2 * a₂ * t₀ + a₁ - 1) / (2 * a₂)
    have hm_eps := hmaj (t₀ + ε)
    have hexp :
        a₂ * (t₀ + ε) ^ 2 + a₁ * (t₀ + ε) + a₀ - (t₀ + ε) =
          (a₂ * t₀ ^ 2 + a₁ * t₀ + a₀ - t₀) +
            (ε * (2 * a₂ * t₀ + a₁ - 1) + a₂ * ε ^ 2) := by ring
    have hval :
        ε * (2 * a₂ * t₀ + a₁ - 1) + a₂ * ε ^ 2 =
          -(2 * a₂ * t₀ + a₁ - 1) ^ 2 / (4 * a₂) := by
      dsimp only [ε]; field_simp; ring
    have hnn : 0 ≤ -(2 * a₂ * t₀ + a₁ - 1) ^ 2 / (4 * a₂) := by
      have h0 : a₂ * t₀ ^ 2 + a₁ * t₀ + a₀ - t₀ = 0 := by linarith
      have h1 : 0 ≤ a₂ * (t₀ + ε) ^ 2 + a₁ * (t₀ + ε) + a₀ - (t₀ + ε) := by linarith
      rw [hexp, h0, zero_add, hval] at h1
      exact h1
    have hsq_le : (2 * a₂ * t₀ + a₁ - 1) ^ 2 ≤ 0 := by
      by_contra hgt
      have hpos : 0 < (2 * a₂ * t₀ + a₁ - 1) ^ 2 / (4 * a₂) := by
        have : 0 < (2 * a₂ * t₀ + a₁ - 1) ^ 2 := not_le.mp hgt
        positivity
      have hneg : -(2 * a₂ * t₀ + a₁ - 1) ^ 2 / (4 * a₂) =
          -((2 * a₂ * t₀ + a₁ - 1) ^ 2 / (4 * a₂)) := neg_div _ _
      linarith
    nlinarith [sq_nonneg (2 * a₂ * t₀ + a₁ - 1)]
  have ha₁_eq : a₁ = 1 - 2 * a₂ * t₀ := by linarith
  have ha₀_eq : a₀ = a₂ * t₀ ^ 2 := by nlinarith
  let tStar : ℝ := (4 * a₂ * t₀ - 2) / (6 * a₂)
  have hd_star := hdrift tStar
  have hstar_val :
      12 * a₂ *
          (2 * a₂ - tStar * (2 * a₂ * tStar + a₁) - (a₂ * tStar ^ 2 + a₁ * tStar + a₀)) =
        4 * ((t₀ ^ 2 + 6) * a₂ ^ 2 - 4 * t₀ * a₂ + 1) := by
    rw [ha₁_eq, ha₀_eq]
    dsimp only [tStar]
    field_simp
    ring
  have hquad_le : (t₀ ^ 2 + 6) * a₂ ^ 2 - 4 * t₀ * a₂ + 1 ≤ 0 := by nlinarith
  have hcomp :
      (t₀ ^ 2 + 6) * ((t₀ ^ 2 + 6) * a₂ ^ 2 - 4 * t₀ * a₂ + 1) =
        ((t₀ ^ 2 + 6) * a₂ - 2 * t₀) ^ 2 + (6 - 3 * t₀ ^ 2) := by ring
  have hprod_le : (t₀ ^ 2 + 6) * ((t₀ ^ 2 + 6) * a₂ ^ 2 - 4 * t₀ * a₂ + 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hquad_le
  have ht0_sq : 2 ≤ t₀ ^ 2 := by
    nlinarith [sq_nonneg ((t₀ ^ 2 + 6) * a₂ - 2 * t₀)]
  have hsqrt : Real.sqrt 2 ≤ t₀ := by
    rw [← Real.sqrt_sq (le_of_lt ht₀)]
    exact Real.sqrt_le_sqrt ht0_sq
  exact ⟨ht0_sq, hsqrt⟩

theorem psi6_pos {m : ℕ} (hm : 1 ≤ m) (S : ℝ) : 0 < psi6 m S := by
  unfold psi6
  have hmr_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let mr : ℝ := (m : ℝ)
  change 0 <
    ((448 * S ^ 6 + 3223 * mr * S ^ 4 + 12501 * mr ^ 2 * S ^ 2 + 26019 * mr ^ 3) /
        (mr ^ 3 * Real.sqrt mr) +
      (1264 * S ^ 5 + 5360 * mr * S ^ 3 + 16092 * mr ^ 2 * S) / mr ^ 3) / 64000
  have hsm_pos : 0 < Real.sqrt mr := Real.sqrt_pos.mpr hmr_pos
  let t : ℝ := S / Real.sqrt mr
  have hS : S = t * Real.sqrt mr := by dsimp only [t]; field_simp
  have hsq : Real.sqrt mr ^ 2 = mr := Real.sq_sqrt (le_of_lt hmr_pos)
  have h2 : (t * Real.sqrt mr) ^ 2 = t ^ 2 * mr := by
    calc (t * Real.sqrt mr) ^ 2 = t ^ 2 * Real.sqrt mr ^ 2 := by ring
      _ = t ^ 2 * mr := by rw [hsq]
  have h3 : (t * Real.sqrt mr) ^ 3 = t ^ 3 * mr * Real.sqrt mr := by
    calc (t * Real.sqrt mr) ^ 3 = t ^ 3 * Real.sqrt mr ^ 2 * Real.sqrt mr := by ring
      _ = t ^ 3 * mr * Real.sqrt mr := by rw [hsq]
  have h4 : (t * Real.sqrt mr) ^ 4 = t ^ 4 * mr ^ 2 := by
    calc (t * Real.sqrt mr) ^ 4 = t ^ 4 * (Real.sqrt mr ^ 2) ^ 2 := by ring
      _ = t ^ 4 * mr ^ 2 := by rw [hsq]
  have h5 : (t * Real.sqrt mr) ^ 5 = t ^ 5 * mr ^ 2 * Real.sqrt mr := by
    calc (t * Real.sqrt mr) ^ 5 = t ^ 5 * (Real.sqrt mr ^ 2) ^ 2 * Real.sqrt mr := by ring
      _ = t ^ 5 * mr ^ 2 * Real.sqrt mr := by rw [hsq]
  have h6 : (t * Real.sqrt mr) ^ 6 = t ^ 6 * mr ^ 3 := by
    calc (t * Real.sqrt mr) ^ 6 = t ^ 6 * (Real.sqrt mr ^ 2) ^ 3 := by ring
      _ = t ^ 6 * mr ^ 3 := by rw [hsq]
  have hnum_eq :
      (448 * S ^ 6 + 3223 * mr * S ^ 4 + 12501 * mr ^ 2 * S ^ 2 + 26019 * mr ^ 3) /
          (mr ^ 3 * Real.sqrt mr) +
        (1264 * S ^ 5 + 5360 * mr * S ^ 3 + 16092 * mr ^ 2 * S) / mr ^ 3 =
        (448 * t ^ 6 + 1264 * t ^ 5 + 3223 * t ^ 4 + 5360 * t ^ 3 +
          12501 * t ^ 2 + 16092 * t + 26019) / Real.sqrt mr := by
    have hmr_ne : mr ≠ 0 := ne_of_gt hmr_pos
    rw [hS, h2, h3, h4, h5, h6]
    field_simp
    rw [hsq]
    ring
  rw [hnum_eq]
  have hpoly_pos :
      0 < 448 * t ^ 6 + 1264 * t ^ 5 + 3223 * t ^ 4 + 5360 * t ^ 3 +
            12501 * t ^ 2 + 16092 * t + 26019 := by
    have hsos :
        448 * t ^ 6 + 1264 * t ^ 5 + 3223 * t ^ 4 + 5360 * t ^ 3 +
          12501 * t ^ 2 + 16092 * t + 26019 =
        t ^ 4 * (448 * (t + 79 / 56) ^ 2 + 759 / 7) +
          t ^ 2 * (2223 * (t + 2680 / 2223) ^ 2 + 598100 / 2223) +
          (9001 * (t + 8046 / 9001) ^ 2 + 169458903 / 9001) := by
      ring
    rw [hsos]
    positivity
  positivity

theorem psi6_majorizes {m : ℕ} (hm : 1 ≤ m) (S : ℝ) : S / (m : ℝ) ≤ psi6 m S := by
  unfold psi6
  have hmr_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let mr : ℝ := (m : ℝ)
  change S / mr ≤
    ((448 * S ^ 6 + 3223 * mr * S ^ 4 + 12501 * mr ^ 2 * S ^ 2 + 26019 * mr ^ 3) /
        (mr ^ 3 * Real.sqrt mr) +
      (1264 * S ^ 5 + 5360 * mr * S ^ 3 + 16092 * mr ^ 2 * S) / mr ^ 3) / 64000
  have hsm_pos : 0 < Real.sqrt mr := Real.sqrt_pos.mpr hmr_pos
  let t : ℝ := S / Real.sqrt mr
  have hS : S = t * Real.sqrt mr := by dsimp only [t]; field_simp
  have hsq : Real.sqrt mr ^ 2 = mr := Real.sq_sqrt (le_of_lt hmr_pos)
  have h2 : (t * Real.sqrt mr) ^ 2 = t ^ 2 * mr := by
    calc (t * Real.sqrt mr) ^ 2 = t ^ 2 * Real.sqrt mr ^ 2 := by ring
      _ = t ^ 2 * mr := by rw [hsq]
  have h3 : (t * Real.sqrt mr) ^ 3 = t ^ 3 * mr * Real.sqrt mr := by
    calc (t * Real.sqrt mr) ^ 3 = t ^ 3 * Real.sqrt mr ^ 2 * Real.sqrt mr := by ring
      _ = t ^ 3 * mr * Real.sqrt mr := by rw [hsq]
  have h4 : (t * Real.sqrt mr) ^ 4 = t ^ 4 * mr ^ 2 := by
    calc (t * Real.sqrt mr) ^ 4 = t ^ 4 * (Real.sqrt mr ^ 2) ^ 2 := by ring
      _ = t ^ 4 * mr ^ 2 := by rw [hsq]
  have h5 : (t * Real.sqrt mr) ^ 5 = t ^ 5 * mr ^ 2 * Real.sqrt mr := by
    calc (t * Real.sqrt mr) ^ 5 = t ^ 5 * (Real.sqrt mr ^ 2) ^ 2 * Real.sqrt mr := by ring
      _ = t ^ 5 * mr ^ 2 * Real.sqrt mr := by rw [hsq]
  have h6 : (t * Real.sqrt mr) ^ 6 = t ^ 6 * mr ^ 3 := by
    calc (t * Real.sqrt mr) ^ 6 = t ^ 6 * (Real.sqrt mr ^ 2) ^ 3 := by ring
      _ = t ^ 6 * mr ^ 3 := by rw [hsq]
  have hdiff_eq :
      ((448 * S ^ 6 + 3223 * mr * S ^ 4 + 12501 * mr ^ 2 * S ^ 2 + 26019 * mr ^ 3) /
          (mr ^ 3 * Real.sqrt mr) +
        (1264 * S ^ 5 + 5360 * mr * S ^ 3 + 16092 * mr ^ 2 * S) / mr ^ 3) / 64000 - S / mr =
      ((8 * t - 7) ^ 2 * (7 * t ^ 4 + 32 * t ^ 3 + 101 * t ^ 2 + 236 * t + 531)) /
        (64000 * Real.sqrt mr) := by
    have hmr_ne : mr ≠ 0 := ne_of_gt hmr_pos
    rw [hS, h2, h3, h4, h5, h6]
    field_simp
    rw [hsq]
    ring
  have hq4_pos : 0 < 7 * t ^ 4 + 32 * t ^ 3 + 101 * t ^ 2 + 236 * t + 531 := by
    have h28 :
        28 * (7 * t ^ 4 + 32 * t ^ 3 + 101 * t ^ 2 + 236 * t + 531) =
          (14 * t ^ 2 + 32 * t - 79) ^ 2 +
            (4016 * (t + 729 / 502) ^ 2 + 39613 / 251) := by
      ring
    nlinarith [sq_nonneg (14 * t ^ 2 + 32 * t - 79), sq_nonneg (t + 729 / 502)]
  have hnn :
      0 ≤ ((8 * t - 7) ^ 2 * (7 * t ^ 4 + 32 * t ^ 3 + 101 * t ^ 2 + 236 * t + 531)) /
        (64000 * Real.sqrt mr) := by positivity
  linarith

theorem psi6_tangent_seven_eighths {m : ℕ} (hm : 1 ≤ m) :
    psi6 m ((7 / 8 : ℝ) * Real.sqrt (m : ℝ)) =
      ((7 / 8 : ℝ) * Real.sqrt (m : ℝ)) / (m : ℝ) := by
  unfold psi6
  have hmr_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let mr : ℝ := (m : ℝ)
  change ((448 * ((7 / 8 : ℝ) * Real.sqrt mr) ^ 6 +
            3223 * mr * ((7 / 8 : ℝ) * Real.sqrt mr) ^ 4 +
            12501 * mr ^ 2 * ((7 / 8 : ℝ) * Real.sqrt mr) ^ 2 + 26019 * mr ^ 3) /
          (mr ^ 3 * Real.sqrt mr) +
        (1264 * ((7 / 8 : ℝ) * Real.sqrt mr) ^ 5 +
            5360 * mr * ((7 / 8 : ℝ) * Real.sqrt mr) ^ 3 +
            16092 * mr ^ 2 * ((7 / 8 : ℝ) * Real.sqrt mr)) / mr ^ 3) / 64000 =
      ((7 / 8 : ℝ) * Real.sqrt mr) / mr
  have hsm_pos : 0 < Real.sqrt mr := Real.sqrt_pos.mpr hmr_pos
  have hsq : Real.sqrt mr ^ 2 = mr := Real.sq_sqrt (le_of_lt hmr_pos)
  have h2 : ((7 / 8 : ℝ) * Real.sqrt mr) ^ 2 = (49 / 64 : ℝ) * mr := by
    calc ((7 / 8 : ℝ) * Real.sqrt mr) ^ 2 = (49 / 64 : ℝ) * Real.sqrt mr ^ 2 := by ring
      _ = (49 / 64 : ℝ) * mr := by rw [hsq]
  have h3 : ((7 / 8 : ℝ) * Real.sqrt mr) ^ 3 = (343 / 512 : ℝ) * mr * Real.sqrt mr := by
    calc ((7 / 8 : ℝ) * Real.sqrt mr) ^ 3 = (343 / 512 : ℝ) * Real.sqrt mr ^ 2 * Real.sqrt mr := by ring
      _ = (343 / 512 : ℝ) * mr * Real.sqrt mr := by rw [hsq]
  have h4 : ((7 / 8 : ℝ) * Real.sqrt mr) ^ 4 = (2401 / 4096 : ℝ) * mr ^ 2 := by
    calc ((7 / 8 : ℝ) * Real.sqrt mr) ^ 4 = (2401 / 4096 : ℝ) * (Real.sqrt mr ^ 2) ^ 2 := by ring
      _ = (2401 / 4096 : ℝ) * mr ^ 2 := by rw [hsq]
  have h5 : ((7 / 8 : ℝ) * Real.sqrt mr) ^ 5 = (16807 / 32768 : ℝ) * mr ^ 2 * Real.sqrt mr := by
    calc ((7 / 8 : ℝ) * Real.sqrt mr) ^ 5 = (16807 / 32768 : ℝ) * (Real.sqrt mr ^ 2) ^ 2 * Real.sqrt mr := by ring
      _ = (16807 / 32768 : ℝ) * mr ^ 2 * Real.sqrt mr := by rw [hsq]
  have h6 : ((7 / 8 : ℝ) * Real.sqrt mr) ^ 6 = (117649 / 262144 : ℝ) * mr ^ 3 := by
    calc ((7 / 8 : ℝ) * Real.sqrt mr) ^ 6 = (117649 / 262144 : ℝ) * (Real.sqrt mr ^ 2) ^ 3 := by ring
      _ = (117649 / 262144 : ℝ) * mr ^ 3 := by rw [hsq]
  have hmr_ne : mr ≠ 0 := ne_of_gt hmr_pos
  rw [h2, h3, h4, h5, h6]
  field_simp
  rw [hsq]
  ring

def aPsi6 : List (List ℤ) := [[0, 0, 0, 26019], [0, 0, 12501], [0, 3223], [448]]
def aNextPsi6 : List (List ℤ) :=
  [[42191, 106282, 90558, 26019], [38559, 44340, 12501], [9943, 3223], [448]]
def bPsi6 : List (List ℤ) := [[0, 0, 16092], [0, 5360], [1264]]
def bNextPsi6 : List (List ℤ) := [[38492, 48264, 16092], [18000, 5360], [1264]]

def xwPsi6 : List (List ℤ) :=
  bpolySub (bpolyMul [[2, 8, 12, 8, 2]] aPsi6) (bpolyMul [[0, 0, 0, 1, 2]] aNextPsi6)

def ydPsi6 : List (List ℤ) :=
  bpolyMul [[2, 2]]
    (bpolySub (bpolyMul [[0, 0, 0, 1]] bNextPsi6) (bpolyMul [[1, 3, 3, 1]] bPsi6))

def dwPsi6 : List (List ℤ) :=
  bpolySub (bpolyMul xwPsi6 xwPsi6) (bpolyMul [[], [0, 1]] (bpolyMul ydPsi6 ydPsi6))

def sqXwPsi6 : List (List ℤ) := [[0, 0, 0, 30], [0, 0, -20]]

theorem xwPsi6_sos_pos :
    bpolyAllPos (bpolyShiftX (bpolySub xwPsi6 (bpolyMul sqXwPsi6 sqXwPsi6)) 1) = true := by
  decide

theorem dwPsi6_polya19_pos :
    bpolyAllPos (bpolyShiftX (bpolyMulXPlusYIter 19 dwPsi6) 1) = true ∧
      bpolyAllGe 1034289 (bpolyShiftX (bpolyMulXPlusYIter 19 dwPsi6) 1) = true := by
  decide +kernel

lemma deg6_drift_algebra
    {mr S sm A_cur B_cur A_nxt B_nxt X_w Y_d : ℝ}
    (hmr : 0 < mr) (hsm : 0 < sm)
    (hxw : X_w = 2 * (mr + 1) ^ 4 * A_cur - mr ^ 3 * (2 * mr + 1) * A_nxt)
    (hyd : Y_d = 2 * (mr + 1) * (mr ^ 3 * B_nxt - (mr + 1) ^ 3 * B_cur))
    (hcore : S * sm * Y_d < X_w) :
    A_nxt * (2 * mr + 1) / (2 * (mr + 1) ^ 4 * sm) + S * B_nxt / (mr + 1) ^ 3 <
      A_cur / (mr ^ 3 * sm) + S * B_cur / mr ^ 3 := by
  have hmr_ne : mr ≠ 0 := ne_of_gt hmr
  have hmr1_ne : mr + 1 ≠ 0 := by linarith
  have hsm_ne : sm ≠ 0 := ne_of_gt hsm
  let D : ℝ := 2 * mr ^ 3 * (mr + 1) ^ 4 * sm
  have hD_pos : 0 < D := by positivity
  have hidD :
      D * ((A_cur / (mr ^ 3 * sm) + S * B_cur / mr ^ 3) -
            (A_nxt * (2 * mr + 1) / (2 * (mr + 1) ^ 4 * sm) + S * B_nxt / (mr + 1) ^ 3)) =
        X_w - S * sm * Y_d := by
    rw [hxw, hyd]
    dsimp only [D]
    field_simp
    ring
  have hD_diff :
      0 < D * ((A_cur / (mr ^ 3 * sm) + S * B_cur / mr ^ 3) -
                (A_nxt * (2 * mr + 1) / (2 * (mr + 1) ^ 4 * sm) + S * B_nxt / (mr + 1) ^ 3)) := by
    rw [hidD]; linarith
  nlinarith

theorem psi6_strict_supermartingale {m : ℕ} (hm : 1 ≤ m) (S : ℝ) :
    (psi6 (m + 1) (S + 1) + psi6 (m + 1) (S - 1)) / 2 < psi6 m S := by
  unfold psi6
  have hmr_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let mr : ℝ := (m : ℝ)
  have hsm_pos : 0 < Real.sqrt mr := Real.sqrt_pos.mpr hmr_pos
  have hm1_cast : ((m + 1 : ℕ) : ℝ) = mr + 1 := by push_cast; rfl
  rw [hm1_cast]
  change ((((448 * (S + 1) ^ 6 + 3223 * (mr + 1) * (S + 1) ^ 4 +
              12501 * (mr + 1) ^ 2 * (S + 1) ^ 2 + 26019 * (mr + 1) ^ 3) /
              ((mr + 1) ^ 3 * Real.sqrt (mr + 1)) +
            (1264 * (S + 1) ^ 5 + 5360 * (mr + 1) * (S + 1) ^ 3 +
              16092 * (mr + 1) ^ 2 * (S + 1)) / (mr + 1) ^ 3) / 64000 +
          ((448 * (S - 1) ^ 6 + 3223 * (mr + 1) * (S - 1) ^ 4 +
              12501 * (mr + 1) ^ 2 * (S - 1) ^ 2 + 26019 * (mr + 1) ^ 3) /
              ((mr + 1) ^ 3 * Real.sqrt (mr + 1)) +
            (1264 * (S - 1) ^ 5 + 5360 * (mr + 1) * (S - 1) ^ 3 +
              16092 * (mr + 1) ^ 2 * (S - 1)) / (mr + 1) ^ 3) / 64000) / 2) <
        ((448 * S ^ 6 + 3223 * mr * S ^ 4 + 12501 * mr ^ 2 * S ^ 2 + 26019 * mr ^ 3) /
            (mr ^ 3 * Real.sqrt mr) +
          (1264 * S ^ 5 + 5360 * mr * S ^ 3 + 16092 * mr ^ 2 * S) / mr ^ 3) / 64000
  let w : ℝ := S ^ 2
  have hw : 0 ≤ w := sq_nonneg S
  have ha_cur :
      448 * S ^ 6 + 3223 * mr * S ^ 4 + 12501 * mr ^ 2 * S ^ 2 + 26019 * mr ^ 3 =
        bpolyEval aPsi6 mr w := by
    simp only [aPsi6, bpolyEval, zpolyEval, w]; push_cast; ring
  have hb_cur :
      1264 * S ^ 5 + 5360 * mr * S ^ 3 + 16092 * mr ^ 2 * S = S * bpolyEval bPsi6 mr w := by
    simp only [bPsi6, bpolyEval, zpolyEval, w]; push_cast; ring
  have ha_nxt :
      ((448 * (S + 1) ^ 6 + 3223 * (mr + 1) * (S + 1) ^ 4 +
          12501 * (mr + 1) ^ 2 * (S + 1) ^ 2 + 26019 * (mr + 1) ^ 3) +
        (448 * (S - 1) ^ 6 + 3223 * (mr + 1) * (S - 1) ^ 4 +
          12501 * (mr + 1) ^ 2 * (S - 1) ^ 2 + 26019 * (mr + 1) ^ 3)) / 2 =
        bpolyEval aNextPsi6 mr w := by
    simp only [aNextPsi6, bpolyEval, zpolyEval, w]; push_cast; ring
  have hb_nxt :
      ((1264 * (S + 1) ^ 5 + 5360 * (mr + 1) * (S + 1) ^ 3 +
          16092 * (mr + 1) ^ 2 * (S + 1)) +
        (1264 * (S - 1) ^ 5 + 5360 * (mr + 1) * (S - 1) ^ 3 +
          16092 * (mr + 1) ^ 2 * (S - 1))) / 2 =
        S * bpolyEval bNextPsi6 mr w := by
    simp only [bNextPsi6, bpolyEval, zpolyEval, w]; push_cast; ring
  have han_pos : 0 < bpolyEval aNextPsi6 mr w := by
    simp only [aNextPsi6, bpolyEval, zpolyEval]; push_cast; positivity
  have hinv : 1 / Real.sqrt (mr + 1) < (2 * mr + 1) / (2 * (mr + 1) * Real.sqrt mr) :=
    inv_sqrt_succ_lt hm
  have hsm1_pos : 0 < Real.sqrt (mr + 1) := Real.sqrt_pos.mpr (by linarith)
  have hev_step :
      bpolyEval aNextPsi6 mr w / ((mr + 1) ^ 3 * Real.sqrt (mr + 1)) <
        bpolyEval aNextPsi6 mr w * (2 * mr + 1) / (2 * (mr + 1) ^ 4 * Real.sqrt mr) := by
    have h1 :
        bpolyEval aNextPsi6 mr w / ((mr + 1) ^ 3 * Real.sqrt (mr + 1)) =
          (bpolyEval aNextPsi6 mr w / (mr + 1) ^ 3) * (1 / Real.sqrt (mr + 1)) := by
      field_simp
    have h2 :
        bpolyEval aNextPsi6 mr w * (2 * mr + 1) / (2 * (mr + 1) ^ 4 * Real.sqrt mr) =
          (bpolyEval aNextPsi6 mr w / (mr + 1) ^ 3) *
            ((2 * mr + 1) / (2 * (mr + 1) * Real.sqrt mr)) := by
      field_simp
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left hinv (by positivity)
  have hxw_eval :
      bpolyEval xwPsi6 mr w =
        2 * (mr + 1) ^ 4 * bpolyEval aPsi6 mr w - mr ^ 3 * (2 * mr + 1) * bpolyEval aNextPsi6 mr w := by
    unfold xwPsi6
    rw [bpolyEval_sub, bpolyEval_mul, bpolyEval_mul]
    simp only [bpolyEval, zpolyEval]; push_cast; ring
  have hyd_eval :
      bpolyEval ydPsi6 mr w =
        2 * (mr + 1) * (mr ^ 3 * bpolyEval bNextPsi6 mr w - (mr + 1) ^ 3 * bpolyEval bPsi6 mr w) := by
    unfold ydPsi6
    rw [bpolyEval_mul, bpolyEval_sub, bpolyEval_mul, bpolyEval_mul]
    simp only [bpolyEval, zpolyEval]; push_cast; ring
  have h1_le_mr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let d : ℝ := mr - 1
  have hd : 0 ≤ d := by dsimp only [d, mr]; linarith
  have hmr_eq : mr = ((1 : ℤ) : ℝ) + d := by dsimp only [d]; push_cast; ring
  have hxw_pos : 0 < bpolyEval xwPsi6 mr w := by
    have hrem :
        0 < bpolyEval (bpolySub xwPsi6 (bpolyMul sqXwPsi6 sqXwPsi6)) mr w := by
      rw [hmr_eq, ← bpolyEval_shiftX _ 1 d w]
      exact bpolyEval_pos_of_allPos xwPsi6_sos_pos hd hw
    rw [bpolyEval_sub, bpolyEval_mul] at hrem
    nlinarith [sq_nonneg (bpolyEval sqXwPsi6 mr w)]
  have hdw_pos : 0 < bpolyEval dwPsi6 mr w := by
    have hp19 : 0 < bpolyEval (bpolyMulXPlusYIter 19 dwPsi6) mr w := by
      rw [hmr_eq, ← bpolyEval_shiftX _ 1 d w]
      exact bpolyEval_pos_of_allPos dwPsi6_polya19_pos.1 hd hw
    rw [bpolyEval_mulXPlusYIter] at hp19
    have hpow_pos : 0 < (mr + w) ^ 19 := by positivity
    exact (mul_pos_iff_of_pos_left hpow_pos).mp hp19
  have hdw_eval :
      bpolyEval dwPsi6 mr w =
        bpolyEval xwPsi6 mr w ^ 2 - mr * w * bpolyEval ydPsi6 mr w ^ 2 := by
    unfold dwPsi6
    rw [bpolyEval_sub, bpolyEval_mul, bpolyEval_mul, bpolyEval_mul]
    simp only [bpolyEval, zpolyEval]; push_cast; ring
  have hcore : S * Real.sqrt mr * bpolyEval ydPsi6 mr w < bpolyEval xwPsi6 mr w := by
    set Xv : ℝ := bpolyEval xwPsi6 mr w
    set Yv : ℝ := bpolyEval ydPsi6 mr w
    set Dv : ℝ := bpolyEval dwPsi6 mr w
    have hsq_lt : (S * Real.sqrt mr * Yv) ^ 2 < Xv ^ 2 := by
      have hlhs_sq' : (S * Real.sqrt mr * Yv) ^ 2 = mr * w * Yv ^ 2 := by
        calc (S * Real.sqrt mr * Yv) ^ 2
            = Real.sqrt mr ^ 2 * S ^ 2 * Yv ^ 2 := by ring
          _ = mr * w * Yv ^ 2 := by rw [Real.sq_sqrt (le_of_lt hmr_pos)]
      rw [hlhs_sq']; linarith
    nlinarith
  have hrat_lt :
      bpolyEval aNextPsi6 mr w * (2 * mr + 1) / (2 * (mr + 1) ^ 4 * Real.sqrt mr) +
        S * bpolyEval bNextPsi6 mr w / (mr + 1) ^ 3 <
      bpolyEval aPsi6 mr w / (mr ^ 3 * Real.sqrt mr) + S * bpolyEval bPsi6 mr w / mr ^ 3 :=
    deg6_drift_algebra hmr_pos hsm_pos hxw_eval hyd_eval hcore
  set Ac := bpolyEval aPsi6 mr w
  set Bc := bpolyEval bPsi6 mr w
  set An := bpolyEval aNextPsi6 mr w
  set Bn := bpolyEval bNextPsi6 mr w
  have havg_split :
      (((448 * (S + 1) ^ 6 + 3223 * (mr + 1) * (S + 1) ^ 4 +
            12501 * (mr + 1) ^ 2 * (S + 1) ^ 2 + 26019 * (mr + 1) ^ 3) /
            ((mr + 1) ^ 3 * Real.sqrt (mr + 1)) +
          (1264 * (S + 1) ^ 5 + 5360 * (mr + 1) * (S + 1) ^ 3 +
            16092 * (mr + 1) ^ 2 * (S + 1)) / (mr + 1) ^ 3) / 64000 +
        ((448 * (S - 1) ^ 6 + 3223 * (mr + 1) * (S - 1) ^ 4 +
            12501 * (mr + 1) ^ 2 * (S - 1) ^ 2 + 26019 * (mr + 1) ^ 3) /
            ((mr + 1) ^ 3 * Real.sqrt (mr + 1)) +
          (1264 * (S - 1) ^ 5 + 5360 * (mr + 1) * (S - 1) ^ 3 +
            16092 * (mr + 1) ^ 2 * (S - 1)) / (mr + 1) ^ 3) / 64000) / 2 =
      (An / ((mr + 1) ^ 3 * Real.sqrt (mr + 1)) +
        S * Bn / (mr + 1) ^ 3) / 64000 := by
    rw [show An = _ from ha_nxt.symm, show S * Bn = _ from hb_nxt.symm]
    ring
  rw [havg_split, ha_cur, hb_cur]
  linarith

/-- Degree-6 closed-form all-`n` stopping region (`closed_form_stop_seven_eighths`):
Unconditional all-`n` closed-form stopping region `64 (2h - n)^2 ≥ 49 n` (`2h - n > 0`),
certifying `contAt h n < h / n` and `valAt h n = h / n` for every `1 ≤ n` and `h ≤ n`. -/
theorem closed_form_stop_seven_eighths {h n : ℕ}
    (hn : 1 ≤ n) (hle : h ≤ n)
    (hs_pos : 0 < 2 * (h : ℤ) - (n : ℤ))
    (hs_sq : 49 * (n : ℤ) ≤ 64 * (2 * (h : ℤ) - (n : ℤ)) ^ 2) :
    contAt h n < (h : ℝ) / n ∧ valAt h n = (h : ℝ) / n := by
  let s₀ : ℝ := (7 / 8 : ℝ) * Real.sqrt (n : ℝ)
  have hs_ge : s₀ ≤ 2 * (h : ℝ) - (n : ℝ) := by
    have hs_r_pos : 0 < 2 * (h : ℝ) - (n : ℝ) := by exact_mod_cast hs_pos
    have hs_r_sq : 49 * (n : ℝ) ≤ 64 * (2 * (h : ℝ) - (n : ℝ)) ^ 2 := by exact_mod_cast hs_sq
    have hs0_nn : 0 ≤ s₀ := by dsimp only [s₀]; positivity
    have hs0_sq : 64 * s₀ ^ 2 = 49 * (n : ℝ) := by
      dsimp only [s₀]
      calc 64 * ((7 / 8 : ℝ) * Real.sqrt (n : ℝ)) ^ 2
          = 49 * Real.sqrt (n : ℝ) ^ 2 := by ring
        _ = 49 * (n : ℝ) := by rw [Real.sq_sqrt (by positivity)]
    nlinarith
  exact stop_of_real_supermartingale_tangent hn hle hs_ge
    (fun m hm S => psi6_majorizes (by omega) S)
    (fun m hm S => le_of_lt (psi6_strict_supermartingale (by omega) S))
    (le_of_eq (psi6_tangent_seven_eighths hn))
    (psi6_strict_supermartingale hn s₀)

/-! ## 7. Exact Dyadic Minimal Horizons (`318, 134, 62, 27`) & Unconditional `V(5, 3) = 5 / 8` -/

lemma div_le_natCeilDiv {a d : ℕ} (hd : 1 ≤ d) :
    (a : ℝ) / (d : ℝ) ≤ (natCeilDiv a d : ℝ) := by
  unfold natCeilDiv
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [div_le_iff₀ hd_pos]
  have hmul : a ≤ ((a + d - 1) / d) * d := by
    have hdiv := Nat.div_add_mod (a + d - 1) d
    have hmod := Nat.mod_lt (a + d - 1) (by omega : 0 < d)
    have hcomm : d * ((a + d - 1) / d) = ((a + d - 1) / d) * d := Nat.mul_comm _ _
    omega
  exact_mod_cast hmul

/-- Adjacent threshold transition for `B_6^{(7/8)}` (fails at `26`, passes at `27`). -/
theorem certifies53Dyadic_B6_26 : certifies53Dyadic .B6 26 = false := by decide +kernel

theorem certifies53Dyadic_B6_27 : certifies53Dyadic .B6 27 = true := by decide +kernel

/-- Adjacent threshold transition for `B_4` (fails at `61`, passes at `62`). -/
theorem certifies53Dyadic_B4_61 : certifies53Dyadic .B4 61 = false := by decide +kernel

theorem certifies53Dyadic_B4_62 : certifies53Dyadic .B4 62 = true := by decide +kernel

/-- Adjacent threshold transition for `B_3` (fails at `133`, passes at `134`). -/
theorem certifies53Dyadic_B3_133 : certifies53Dyadic .B3 133 = false := by decide +kernel

theorem certifies53Dyadic_B3_134 : certifies53Dyadic .B3 134 = true := by decide +kernel

/-- Adjacent threshold transition for `B_2` (fails at `317`, passes at `318`). -/
theorem certifies53Dyadic_B2_317 : certifies53Dyadic .B2 317 = false := by decide +kernel

theorem certifies53Dyadic_B2_318 : certifies53Dyadic .B2 318 = true := by decide +kernel

/-- Pointwise soundness of `min dyadicK (terminalCand mode N h')` as an upper bound on
`dyadicK * valAt h' N`. -/
lemma terminalCand_sound (mode : EnvelopeMode) {N h' : ℕ} (hN : 1 ≤ N) (hh' : h' ≤ N) :
    (dyadicK : ℝ) * valAt h' N ≤ ((min dyadicK (terminalCand mode N h') : ℕ) : ℝ) := by
  have hK_pos : (0 : ℝ) < dyadicK := by unfold dyadicK; positivity
  have hQ_pos : (0 : ℝ) < dyadicQ := by unfold dyadicQ; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  push_cast
  refine le_min ?_ ?_
  · have hv1 := valAt_le_one hh'
    nlinarith
  · let s : ℝ := 2 * (h' : ℝ) - (N : ℝ)
    let w : ℕ := (if N ≤ 2 * h' then 2 * h' - N else N - 2 * h') ^ 2
    have hw_eq : (w : ℝ) = s ^ 2 := by
      dsimp only [w, s]
      split_ifs with hcmp
      · have hsub : ((2 * h' - N : ℕ) : ℝ) = 2 * (h' : ℝ) - (N : ℝ) := by
          rw [Nat.cast_sub hcmp]; push_cast; rfl
        push_cast [hsub]; ring
      · have hcmp' : 2 * h' ≤ N := by omega
        have hsub : ((N - 2 * h' : ℕ) : ℝ) = (N : ℝ) - 2 * (h' : ℝ) := by
          rw [Nat.cast_sub hcmp']; push_cast; rfl
        push_cast [hsub]; ring
    cases mode with
    | B2 =>
        let M2 : ℕ → ℤ → ℝ := fun m S => 1 / 2 + phiB 2 m (S : ℝ) / 2
        have hv := (nonneg_supermartingale_ost_upper (M_proc := M2) hh'
          (fun m hm S => by
            dsimp only [M2]
            have := phiB_pos le_rfl (by omega : 1 ≤ m) (S : ℝ); linarith)
          (fun m hm j _hj => by
            dsimp only [M2]
            have hm_p : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            have hp := phiB_majorizes le_rfl (by omega : 1 ≤ m) ((2 * (j : ℤ) - m : ℤ) : ℝ)
            have hp2 : (j : ℝ) / m = 1 / 2 + (((2 * (j : ℤ) - m : ℤ) : ℝ) / m) / 2 := by
              push_cast; field_simp; ring
            linarith)
          (fun m hm S => by
            dsimp only [M2]
            have hd := phiB_strict_supermartingale le_rfl (by omega : 1 ≤ m) (S : ℝ)
            push_cast at hd ⊢; linarith)).2
        have hv_le : valAt h' N ≤ 1 / 2 + phiB 2 N s / 2 := by
          have hs_cast : ((2 * (h' : ℤ) - N : ℤ) : ℝ) = s := by dsimp only [s]; push_cast; ring
          have hmin := le_trans hv (min_le_right _ _)
          dsimp only [M2] at hmin; rw [hs_cast] at hmin; exact hmin
        unfold terminalCand
        dsimp only
        let rad : ℕ := safeFloorSqrt (8 * N ^ 3 * dyadicQ ^ 2)
        have hrad_pos : 1 ≤ rad := by
          refine safeFloorSqrt_pos ?_
          have hQ1 : 1 ≤ dyadicQ ^ 2 := Nat.one_le_pow 2 dyadicQ (by unfold dyadicQ; omega)
          have hN3 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN
          nlinarith
        have hrad_le :
            (rad : ℝ) ≤ 2 * Real.sqrt 2 * (N : ℝ) * Real.sqrt (N : ℝ) * (dyadicQ : ℝ) := by
          have h1 := safeFloorSqrt_le_real_sqrt (8 * N ^ 3 * dyadicQ ^ 2)
          have h2 :
              Real.sqrt ((8 * N ^ 3 * dyadicQ ^ 2 : ℕ) : ℝ) =
                2 * Real.sqrt 2 * (N : ℝ) * Real.sqrt (N : ℝ) * (dyadicQ : ℝ) := by
            push_cast
            have h3 :
                (8 : ℝ) * (N : ℝ) ^ 3 * (dyadicQ : ℝ) ^ 2 =
                  (2 * (N : ℝ) * (dyadicQ : ℝ)) ^ 2 * (2 * (N : ℝ)) := by ring
            rw [h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
                Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            ring
          linarith
        have hrad_r_pos : (0 : ℝ) < (rad : ℝ) := by exact_mod_cast (by omega : 0 < rad)
        have hphi_le :
            1 / 2 + phiB 2 N s / 2 ≤
              ((rad : ℝ) + (dyadicQ : ℝ) * ((w : ℝ) + 2 * (N : ℝ))) / (2 * (rad : ℝ)) := by
          unfold phiB
          rw [← hw_eq]
          have hfrac_le :
              ((w : ℝ) + 2 * (N : ℝ)) /
                  (2 * (2 * Real.sqrt 2 * (N : ℝ) * Real.sqrt (N : ℝ))) ≤
                ((dyadicQ : ℝ) * ((w : ℝ) + 2 * (N : ℝ))) / (2 * (rad : ℝ)) := by
            have hnum_nn : 0 ≤ (dyadicQ : ℝ) * ((w : ℝ) + 2 * (N : ℝ)) := by positivity
            have hs2_pos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
            have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
            have hlhs_eq :
                ((w : ℝ) + 2 * (N : ℝ)) /
                    (2 * (2 * Real.sqrt 2 * (N : ℝ) * Real.sqrt (N : ℝ))) =
                  ((dyadicQ : ℝ) * ((w : ℝ) + 2 * (N : ℝ))) /
                    (2 * (2 * Real.sqrt 2 * (N : ℝ) * Real.sqrt (N : ℝ) * (dyadicQ : ℝ))) := by
              field_simp
            rw [hlhs_eq]
            exact div_le_div_of_nonneg_left hnum_nn (by positivity) (by linarith)
          have hrhs_eq :
              ((rad : ℝ) + (dyadicQ : ℝ) * ((w : ℝ) + 2 * (N : ℝ))) / (2 * (rad : ℝ)) =
                1 / 2 + ((dyadicQ : ℝ) * ((w : ℝ) + 2 * (N : ℝ))) / (2 * (rad : ℝ)) := by
            field_simp
          have hlhs_div :
              ((w : ℝ) + 2 * (N : ℝ)) / (2 * Real.sqrt 2 * (N : ℝ) * Real.sqrt (N : ℝ)) / 2 =
                ((w : ℝ) + 2 * (N : ℝ)) /
                  (2 * (2 * Real.sqrt 2 * (N : ℝ) * Real.sqrt (N : ℝ))) := by ring
          linarith
        have hceil := div_le_natCeilDiv (a := dyadicK * (rad + dyadicQ * (w + 2 * N)))
          (d := 2 * rad) (by omega)
        have hcast :
            ((dyadicK * (rad + dyadicQ * (w + 2 * N)) : ℕ) : ℝ) / ((2 * rad : ℕ) : ℝ) =
              (dyadicK : ℝ) *
                (((rad : ℝ) + (dyadicQ : ℝ) * ((w : ℝ) + 2 * (N : ℝ))) / (2 * (rad : ℝ))) := by
          push_cast; ring
        rw [hcast] at hceil
        exact le_trans (mul_le_mul_of_nonneg_left (le_trans hv_le hphi_le) (le_of_lt hK_pos)) hceil
    | B3 =>
        let M3 : ℕ → ℤ → ℝ := fun m S => 1 / 2 + psi3 m (S : ℝ) / 2
        have hv := (nonneg_supermartingale_ost_upper (M_proc := M3) hh'
          (fun m hm S => by
            dsimp only [M3]
            have := psi3_pos (by omega : 1 ≤ m) (S : ℝ); linarith)
          (fun m hm j _hj => by
            dsimp only [M3]
            have hm_p : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            have hp := psi3_majorizes (by omega : 1 ≤ m) ((2 * (j : ℤ) - m : ℤ) : ℝ)
            have hp2 : (j : ℝ) / m = 1 / 2 + (((2 * (j : ℤ) - m : ℤ) : ℝ) / m) / 2 := by
              push_cast; field_simp; ring
            linarith)
          (fun m hm S => by
            dsimp only [M3]
            have hd := psi3_strict_supermartingale (by omega : 1 ≤ m) (S : ℝ)
            push_cast at hd ⊢; linarith)).2
        have hv_le : valAt h' N ≤ 1 / 2 + psi3 N s / 2 := by
          have hs_cast : ((2 * (h' : ℤ) - N : ℤ) : ℝ) = s := by dsimp only [s]; push_cast; ring
          have hmin := le_trans hv (min_le_right _ _)
          dsimp only [M3] at hmin; rw [hs_cast] at hmin; exact hmin
        unfold terminalCand
        dsimp only
        let rad : ℕ := safeFloorSqrt (27 * N ^ 3 * dyadicQ ^ 2)
        have hrad_pos : 1 ≤ rad := by
          refine safeFloorSqrt_pos ?_
          have hQ1 : 1 ≤ dyadicQ ^ 2 := Nat.one_le_pow 2 dyadicQ (by unfold dyadicQ; omega)
          have hN3 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN
          nlinarith
        have hrad_le : (rad : ℝ) ≤ Real.sqrt (27 * (N : ℝ) ^ 3) * (dyadicQ : ℝ) := by
          have h1 := safeFloorSqrt_le_real_sqrt (27 * N ^ 3 * dyadicQ ^ 2)
          have h2 :
              Real.sqrt ((27 * N ^ 3 * dyadicQ ^ 2 : ℕ) : ℝ) =
                Real.sqrt (27 * (N : ℝ) ^ 3) * (dyadicQ : ℝ) := by
            push_cast
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          linarith
        have hrad_r_pos : (0 : ℝ) < (rad : ℝ) := by exact_mod_cast (by omega : 0 < rad)
        have hpsi_le :
            1 / 2 + psi3 N s / 2 ≤
              (2 * (rad : ℝ) * ((h' : ℝ) + (N : ℝ)) +
                3 * (N : ℝ) * (dyadicQ : ℝ) * ((w : ℝ) + 3 * (N : ℝ))) /
              (6 * (N : ℝ) * (rad : ℝ)) := by
          unfold psi3
          rw [← hw_eq]
          have hs27_pos : 0 < Real.sqrt (27 * (N : ℝ) ^ 3) := Real.sqrt_pos.mpr (by positivity)
          have hlin : 1 / 2 + s / (6 * (N : ℝ)) = ((h' : ℝ) + (N : ℝ)) / (3 * (N : ℝ)) := by
            dsimp only [s]; field_simp; ring
          have hsplit :
              1 / 2 + (s / (3 * (N : ℝ)) + ((w : ℝ) + 3 * (N : ℝ)) / Real.sqrt (27 * (N : ℝ) ^ 3)) / 2 =
                ((h' : ℝ) + (N : ℝ)) / (3 * (N : ℝ)) +
                  ((dyadicQ : ℝ) * ((w : ℝ) + 3 * (N : ℝ))) /
                    (2 * (Real.sqrt (27 * (N : ℝ) ^ 3) * (dyadicQ : ℝ))) := by
            have h1 :
                ((w : ℝ) + 3 * (N : ℝ)) / Real.sqrt (27 * (N : ℝ) ^ 3) / 2 =
                  ((dyadicQ : ℝ) * ((w : ℝ) + 3 * (N : ℝ))) /
                    (2 * (Real.sqrt (27 * (N : ℝ) ^ 3) * (dyadicQ : ℝ))) := by field_simp
            have h2 : s / (3 * (N : ℝ)) / 2 = s / (6 * (N : ℝ)) := by ring
            linarith
          rw [hsplit]
          have hfrac_le :
              ((dyadicQ : ℝ) * ((w : ℝ) + 3 * (N : ℝ))) /
                  (2 * (Real.sqrt (27 * (N : ℝ) ^ 3) * (dyadicQ : ℝ))) ≤
                ((dyadicQ : ℝ) * ((w : ℝ) + 3 * (N : ℝ))) / (2 * (rad : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          have hrhs_eq :
              (2 * (rad : ℝ) * ((h' : ℝ) + (N : ℝ)) +
                3 * (N : ℝ) * (dyadicQ : ℝ) * ((w : ℝ) + 3 * (N : ℝ))) /
                (6 * (N : ℝ) * (rad : ℝ)) =
              ((h' : ℝ) + (N : ℝ)) / (3 * (N : ℝ)) +
                ((dyadicQ : ℝ) * ((w : ℝ) + 3 * (N : ℝ))) / (2 * (rad : ℝ)) := by
            field_simp; ring
          linarith
        have hden_pos : 1 ≤ 6 * N * rad := by nlinarith
        have hceil := div_le_natCeilDiv
          (a := dyadicK * (2 * rad * (h' + N) + 3 * N * dyadicQ * (w + 3 * N)))
          (d := 6 * N * rad) hden_pos
        have hcast :
            ((dyadicK * (2 * rad * (h' + N) + 3 * N * dyadicQ * (w + 3 * N)) : ℕ) : ℝ) /
              ((6 * N * rad : ℕ) : ℝ) =
            (dyadicK : ℝ) *
              ((2 * (rad : ℝ) * ((h' : ℝ) + (N : ℝ)) +
                  3 * (N : ℝ) * (dyadicQ : ℝ) * ((w : ℝ) + 3 * (N : ℝ))) /
                (6 * (N : ℝ) * (rad : ℝ))) := by
          push_cast; ring
        rw [hcast] at hceil
        exact le_trans (mul_le_mul_of_nonneg_left (le_trans hv_le hpsi_le) (le_of_lt hK_pos)) hceil
    | B4 =>
        let M4 : ℕ → ℤ → ℝ := fun m S => 1 / 2 + psi4 m (S : ℝ) / 2
        have hv := (nonneg_supermartingale_ost_upper (M_proc := M4) hh'
          (fun m hm S => by
            dsimp only [M4]
            have := psi4_pos (by omega : 1 ≤ m) (S : ℝ); linarith)
          (fun m hm j _hj => by
            dsimp only [M4]
            have hm_p : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            have hp := psi4_majorizes (by omega : 1 ≤ m) ((2 * (j : ℤ) - m : ℤ) : ℝ)
            have hp2 : (j : ℝ) / m = 1 / 2 + (((2 * (j : ℤ) - m : ℤ) : ℝ) / m) / 2 := by
              push_cast; field_simp; ring
            linarith)
          (fun m hm S => by
            dsimp only [M4]
            have hd := psi4_strict_supermartingale (by omega : 1 ≤ m) (S : ℝ)
            push_cast at hd ⊢; linarith)).2
        have hv_le : valAt h' N ≤ 1 / 2 + psi4 N s / 2 := by
          have hs_cast : ((2 * (h' : ℤ) - N : ℤ) : ℝ) = s := by dsimp only [s]; push_cast; ring
          have hmin := le_trans hv (min_le_right _ _)
          dsimp only [M4] at hmin; rw [hs_cast] at hmin; exact hmin
        unfold terminalCand
        dsimp only
        let sqQ : ℕ := safeFloorSqrt (N * dyadicQ ^ 2)
        have hsqQ_pos : 1 ≤ sqQ := by
          refine safeFloorSqrt_pos ?_
          have hQ1 : 1 ≤ dyadicQ ^ 2 := Nat.one_le_pow 2 dyadicQ (by unfold dyadicQ; omega)
          nlinarith
        have hsqQ_le : (sqQ : ℝ) ≤ Real.sqrt (N : ℝ) * (dyadicQ : ℝ) := by
          have h1 := safeFloorSqrt_le_real_sqrt (N * dyadicQ ^ 2)
          have h2 :
              Real.sqrt ((N * dyadicQ ^ 2 : ℕ) : ℝ) = Real.sqrt (N : ℝ) * (dyadicQ : ℝ) := by
            push_cast
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          linarith
        have hsqQ_r_pos : (0 : ℝ) < (sqQ : ℝ) := by exact_mod_cast (by omega : 0 < sqQ)
        have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
        let denEv : ℕ := 400 * N ^ 2 * sqQ
        let denOd : ℕ := 400 * N ^ 2
        let evHi : ℕ :=
          natCeilDiv (dyadicK * dyadicQ * (9 * w ^ 2 + 36 * N * w + 92 * N ^ 2)) denEv
        let odBase : ℕ := 16 * w + 48 * N
        let odShiftNum : ℕ :=
          if N ≤ 2 * h' then 400 * N ^ 3 + 200 * N ^ 2 + (2 * h' - N) * odBase
          else 400 * N ^ 3 + 200 * N ^ 2 - (N - 2 * h') * odBase
        let odShiftHi : ℕ := natCeilDiv (dyadicK * odShiftNum) denOd
        have hev_le :
            (dyadicK : ℝ) *
                ((9 * s ^ 4 + 36 * (N : ℝ) * s ^ 2 + 92 * (N : ℝ) ^ 2) /
                  (400 * (N : ℝ) ^ 2 * Real.sqrt (N : ℝ))) ≤
              (evHi : ℝ) := by
          have hc1 := div_le_natCeilDiv
            (a := dyadicK * dyadicQ * (9 * w ^ 2 + 36 * N * w + 92 * N ^ 2))
            (d := denEv) (by dsimp only [denEv]; nlinarith [Nat.one_le_pow 2 N hN])
          have hnum_eq : (w : ℝ) ^ 2 = s ^ 4 := by rw [hw_eq]; ring
          have hfrac_le :
              (dyadicK : ℝ) *
                  ((9 * s ^ 4 + 36 * (N : ℝ) * s ^ 2 + 92 * (N : ℝ) ^ 2) /
                    (400 * (N : ℝ) ^ 2 * Real.sqrt (N : ℝ))) ≤
                ((dyadicK * dyadicQ * (9 * w ^ 2 + 36 * N * w + 92 * N ^ 2) : ℕ) : ℝ) /
                  (denEv : ℝ) := by
            dsimp only [denEv]
            push_cast
            rw [hnum_eq, hw_eq]
            have hlhs_q :
                (dyadicK : ℝ) *
                    ((9 * s ^ 4 + 36 * (N : ℝ) * s ^ 2 + 92 * (N : ℝ) ^ 2) /
                      (400 * (N : ℝ) ^ 2 * Real.sqrt (N : ℝ))) =
                  ((dyadicK : ℝ) * (dyadicQ : ℝ) *
                    (9 * s ^ 4 + 36 * (N : ℝ) * s ^ 2 + 92 * (N : ℝ) ^ 2)) /
                    (400 * (N : ℝ) ^ 2 * (Real.sqrt (N : ℝ) * (dyadicQ : ℝ))) := by
              field_simp
            rw [hlhs_q]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hsqQ_le (by positivity))
          exact le_trans hfrac_le hc1
        have hod_cast :
            (odShiftNum : ℝ) =
              400 * (N : ℝ) ^ 3 + 200 * (N : ℝ) ^ 2 +
                (16 * s ^ 3 + 48 * (N : ℝ) * s) := by
          dsimp only [odShiftNum, odBase]
          by_cases hcmp : N ≤ 2 * h'
          · simp only [hcmp, ↓reduceIte]
            have hsub : ((2 * h' - N : ℕ) : ℝ) = s := by
              dsimp only [s]; rw [Nat.cast_sub hcmp]; push_cast; rfl
            push_cast [hsub, hw_eq]; ring
          · simp only [hcmp, ↓reduceIte]
            have hcmp' : 2 * h' ≤ N := by omega
            have hw_le : w ≤ N ^ 2 := by
              dsimp only [w]; simp only [hcmp, ↓reduceIte]
              exact Nat.pow_le_pow_left (by omega) 2
            have hprod_le : (N - 2 * h') * (16 * w + 48 * N) ≤ 400 * N ^ 3 + 200 * N ^ 2 := by
              have h1 : N - 2 * h' ≤ N := by omega
              have h2 : 16 * w + 48 * N ≤ 16 * N ^ 2 + 48 * N := by omega
              have h3 : (N - 2 * h') * (16 * w + 48 * N) ≤ N * (16 * N ^ 2 + 48 * N) :=
                Nat.mul_le_mul h1 h2
              nlinarith [Nat.one_le_pow 2 N hN]
            rw [Nat.cast_sub hprod_le]
            have hsub : ((N - 2 * h' : ℕ) : ℝ) = -s := by
              dsimp only [s]; rw [Nat.cast_sub hcmp']; push_cast; ring
            push_cast [hsub, hw_eq]; ring
        have hod_le :
            (dyadicK : ℝ) * (N : ℝ) +
              (dyadicK : ℝ) * (1 / 2 + (16 * s ^ 3 + 48 * (N : ℝ) * s) / (400 * (N : ℝ) ^ 2)) ≤
              (odShiftHi : ℝ) := by
          have hc2 := div_le_natCeilDiv (a := dyadicK * odShiftNum) (d := denOd)
            (by dsimp only [denOd]; nlinarith [Nat.one_le_pow 2 N hN])
          have hcast2 :
              ((dyadicK * odShiftNum : ℕ) : ℝ) / (denOd : ℝ) =
                (dyadicK : ℝ) * (N : ℝ) +
                  (dyadicK : ℝ) *
                    (1 / 2 + (16 * s ^ 3 + 48 * (N : ℝ) * s) / (400 * (N : ℝ) ^ 2)) := by
            dsimp only [denOd]
            push_cast
            rw [hod_cast]
            field_simp
            ring
          rw [hcast2] at hc2
          exact hc2
        have hsum_ge :
            (dyadicK : ℝ) * (N : ℝ) + (dyadicK : ℝ) * (1 / 2 + psi4 N s / 2) ≤
              (evHi : ℝ) + (odShiftHi : ℝ) := by
          have hp4_def :
              1 / 2 + psi4 N s / 2 =
                (9 * s ^ 4 + 36 * (N : ℝ) * s ^ 2 + 92 * (N : ℝ) ^ 2) /
                    (400 * (N : ℝ) ^ 2 * Real.sqrt (N : ℝ)) +
                  (1 / 2 + (16 * s ^ 3 + 48 * (N : ℝ) * s) / (400 * (N : ℝ) ^ 2)) := by
            unfold psi4; ring
          rw [hp4_def]
          linarith
        have hp4_pos := psi4_pos hN s
        have hnat_ge : dyadicK * N ≤ evHi + odShiftHi := by
          have hr : ((dyadicK * N : ℕ) : ℝ) ≤ ((evHi + odShiftHi : ℕ) : ℝ) := by
            push_cast
            have : 0 < (dyadicK : ℝ) * (1 / 2 + psi4 N s / 2) := by positivity
            linarith
          exact_mod_cast hr
        change (dyadicK : ℝ) * valAt h' N ≤ ((evHi + odShiftHi - dyadicK * N : ℕ) : ℝ)
        rw [Nat.cast_sub hnat_ge]
        push_cast
        have hv_mul : (dyadicK : ℝ) * valAt h' N ≤ (dyadicK : ℝ) * (1 / 2 + psi4 N s / 2) :=
          mul_le_mul_of_nonneg_left hv_le (le_of_lt hK_pos)
        linarith
    | B6 =>
        let M6 : ℕ → ℤ → ℝ := fun m S => 1 / 2 + psi6 m (S : ℝ) / 2
        have hv := (nonneg_supermartingale_ost_upper (M_proc := M6) hh'
          (fun m hm S => by
            dsimp only [M6]
            have := psi6_pos (by omega : 1 ≤ m) (S : ℝ); linarith)
          (fun m hm j _hj => by
            dsimp only [M6]
            have hm_p : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            have hp := psi6_majorizes (by omega : 1 ≤ m) ((2 * (j : ℤ) - m : ℤ) : ℝ)
            have hp2 : (j : ℝ) / m = 1 / 2 + (((2 * (j : ℤ) - m : ℤ) : ℝ) / m) / 2 := by
              push_cast; field_simp; ring
            linarith)
          (fun m hm S => by
            dsimp only [M6]
            have hd := psi6_strict_supermartingale (by omega : 1 ≤ m) (S : ℝ)
            push_cast at hd ⊢; linarith)).2
        have hv_le : valAt h' N ≤ 1 / 2 + psi6 N s / 2 := by
          have hs_cast : ((2 * (h' : ℤ) - N : ℤ) : ℝ) = s := by dsimp only [s]; push_cast; ring
          have hmin := le_trans hv (min_le_right _ _)
          dsimp only [M6] at hmin; rw [hs_cast] at hmin; exact hmin
        unfold terminalCand
        dsimp only
        let sqQ : ℕ := safeFloorSqrt (N * dyadicQ ^ 2)
        have hsqQ_pos : 1 ≤ sqQ := by
          refine safeFloorSqrt_pos ?_
          have hQ1 : 1 ≤ dyadicQ ^ 2 := Nat.one_le_pow 2 dyadicQ (by unfold dyadicQ; omega)
          nlinarith
        have hsqQ_le : (sqQ : ℝ) ≤ Real.sqrt (N : ℝ) * (dyadicQ : ℝ) := by
          have h1 := safeFloorSqrt_le_real_sqrt (N * dyadicQ ^ 2)
          have h2 :
              Real.sqrt ((N * dyadicQ ^ 2 : ℕ) : ℝ) = Real.sqrt (N : ℝ) * (dyadicQ : ℝ) := by
            push_cast
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          linarith
        have hsqQ_r_pos : (0 : ℝ) < (sqQ : ℝ) := by exact_mod_cast (by omega : 0 < sqQ)
        have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
        let denEv : ℕ := 128000 * N ^ 3 * sqQ
        let denOd : ℕ := 128000 * N ^ 3
        let evHi : ℕ :=
          natCeilDiv
            (dyadicK * dyadicQ *
              (448 * w ^ 3 + 3223 * N * w ^ 2 + 12501 * N ^ 2 * w + 26019 * N ^ 3))
            denEv
        let odBase : ℕ := 1264 * w ^ 2 + 5360 * N * w + 16092 * N ^ 2
        let odShiftNum : ℕ :=
          if N ≤ 2 * h' then 128000 * N ^ 5 + 64000 * N ^ 3 + (2 * h' - N) * odBase
          else 128000 * N ^ 5 + 64000 * N ^ 3 - (N - 2 * h') * odBase
        let odShiftHi : ℕ := natCeilDiv (dyadicK * odShiftNum) denOd
        have hev_le :
            (dyadicK : ℝ) *
                ((448 * s ^ 6 + 3223 * (N : ℝ) * s ^ 4 + 12501 * (N : ℝ) ^ 2 * s ^ 2 +
                    26019 * (N : ℝ) ^ 3) /
                  (128000 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ))) ≤
              (evHi : ℝ) := by
          have hc1 := div_le_natCeilDiv
            (a := dyadicK * dyadicQ *
              (448 * w ^ 3 + 3223 * N * w ^ 2 + 12501 * N ^ 2 * w + 26019 * N ^ 3))
            (d := denEv) (by dsimp only [denEv]; nlinarith [Nat.one_le_pow 3 N hN])
          have hw2 : (w : ℝ) ^ 2 = s ^ 4 := by rw [hw_eq]; ring
          have hw3 : (w : ℝ) ^ 3 = s ^ 6 := by rw [hw_eq]; ring
          have hfrac_le :
              (dyadicK : ℝ) *
                  ((448 * s ^ 6 + 3223 * (N : ℝ) * s ^ 4 + 12501 * (N : ℝ) ^ 2 * s ^ 2 +
                      26019 * (N : ℝ) ^ 3) /
                    (128000 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ))) ≤
                ((dyadicK * dyadicQ *
                    (448 * w ^ 3 + 3223 * N * w ^ 2 + 12501 * N ^ 2 * w + 26019 * N ^ 3) : ℕ) : ℝ) /
                  (denEv : ℝ) := by
            dsimp only [denEv]
            push_cast
            rw [hw2, hw3, hw_eq]
            have hlhs_q :
                (dyadicK : ℝ) *
                    ((448 * s ^ 6 + 3223 * (N : ℝ) * s ^ 4 + 12501 * (N : ℝ) ^ 2 * s ^ 2 +
                        26019 * (N : ℝ) ^ 3) /
                      (128000 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ))) =
                  ((dyadicK : ℝ) * (dyadicQ : ℝ) *
                    (448 * s ^ 6 + 3223 * (N : ℝ) * s ^ 4 + 12501 * (N : ℝ) ^ 2 * s ^ 2 +
                      26019 * (N : ℝ) ^ 3)) /
                    (128000 * (N : ℝ) ^ 3 * (Real.sqrt (N : ℝ) * (dyadicQ : ℝ))) := by
              field_simp
            rw [hlhs_q]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hsqQ_le (by positivity))
          exact le_trans hfrac_le hc1
        have hod_cast :
            (odShiftNum : ℝ) =
              128000 * (N : ℝ) ^ 5 + 64000 * (N : ℝ) ^ 3 +
                (1264 * s ^ 5 + 5360 * (N : ℝ) * s ^ 3 + 16092 * (N : ℝ) ^ 2 * s) := by
          dsimp only [odShiftNum, odBase]
          have hw2 : (w : ℝ) ^ 2 = s ^ 4 := by rw [hw_eq]; ring
          by_cases hcmp : N ≤ 2 * h'
          · simp only [hcmp, ↓reduceIte]
            have hsub : ((2 * h' - N : ℕ) : ℝ) = s := by
              dsimp only [s]; rw [Nat.cast_sub hcmp]; push_cast; rfl
            push_cast [hsub, hw_eq, hw2]; ring
          · simp only [hcmp, ↓reduceIte]
            have hcmp' : 2 * h' ≤ N := by omega
            have hw_le : w ≤ N ^ 2 := by
              dsimp only [w]; simp only [hcmp, ↓reduceIte]
              exact Nat.pow_le_pow_left (by omega) 2
            have hw2_le : w ^ 2 ≤ N ^ 4 := by
              have := Nat.pow_le_pow_left hw_le 2
              simpa [← pow_mul] using this
            have hprod_le :
                (N - 2 * h') * (1264 * w ^ 2 + 5360 * N * w + 16092 * N ^ 2) ≤
                  128000 * N ^ 5 + 64000 * N ^ 3 := by
              have h1 : N - 2 * h' ≤ N := by omega
              have h2 :
                  1264 * w ^ 2 + 5360 * N * w + 16092 * N ^ 2 ≤
                    1264 * N ^ 4 + 5360 * N ^ 3 + 16092 * N ^ 2 := by nlinarith
              have h3 := Nat.mul_le_mul h1 h2
              have hN2 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right hN (by omega)
              have hN3 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN (by omega)
              nlinarith
            rw [Nat.cast_sub hprod_le]
            have hsub : ((N - 2 * h' : ℕ) : ℝ) = -s := by
              dsimp only [s]; rw [Nat.cast_sub hcmp']; push_cast; ring
            push_cast [hsub, hw_eq, hw2]; ring
        have hod_le :
            (dyadicK : ℝ) * (N : ℝ) ^ 2 +
              (dyadicK : ℝ) *
                (1 / 2 +
                  (1264 * s ^ 5 + 5360 * (N : ℝ) * s ^ 3 + 16092 * (N : ℝ) ^ 2 * s) /
                    (128000 * (N : ℝ) ^ 3)) ≤
              (odShiftHi : ℝ) := by
          have hc2 := div_le_natCeilDiv (a := dyadicK * odShiftNum) (d := denOd)
            (by dsimp only [denOd]; nlinarith [Nat.one_le_pow 3 N hN])
          have hcast2 :
              ((dyadicK * odShiftNum : ℕ) : ℝ) / (denOd : ℝ) =
                (dyadicK : ℝ) * (N : ℝ) ^ 2 +
                  (dyadicK : ℝ) *
                    (1 / 2 +
                      (1264 * s ^ 5 + 5360 * (N : ℝ) * s ^ 3 + 16092 * (N : ℝ) ^ 2 * s) /
                        (128000 * (N : ℝ) ^ 3)) := by
            dsimp only [denOd]
            push_cast
            rw [hod_cast]
            field_simp
            ring
          rw [hcast2] at hc2
          exact hc2
        have hsum_ge :
            (dyadicK : ℝ) * (N : ℝ) ^ 2 + (dyadicK : ℝ) * (1 / 2 + psi6 N s / 2) ≤
              (evHi : ℝ) + (odShiftHi : ℝ) := by
          have hp6_def :
              1 / 2 + psi6 N s / 2 =
                (448 * s ^ 6 + 3223 * (N : ℝ) * s ^ 4 + 12501 * (N : ℝ) ^ 2 * s ^ 2 +
                    26019 * (N : ℝ) ^ 3) /
                    (128000 * (N : ℝ) ^ 3 * Real.sqrt (N : ℝ)) +
                  (1 / 2 +
                    (1264 * s ^ 5 + 5360 * (N : ℝ) * s ^ 3 + 16092 * (N : ℝ) ^ 2 * s) /
                      (128000 * (N : ℝ) ^ 3)) := by
            unfold psi6; ring
          rw [hp6_def]
          linarith
        have hp6_pos := psi6_pos hN s
        have hnat_ge : dyadicK * N ^ 2 ≤ evHi + odShiftHi := by
          have hr : ((dyadicK * N ^ 2 : ℕ) : ℝ) ≤ ((evHi + odShiftHi : ℕ) : ℝ) := by
            push_cast
            have : 0 < (dyadicK : ℝ) * (1 / 2 + psi6 N s / 2) := by positivity
            linarith
          exact_mod_cast hr
        change (dyadicK : ℝ) * valAt h' N ≤ ((evHi + odShiftHi - dyadicK * N ^ 2 : ℕ) : ℝ)
        rw [Nat.cast_sub hnat_ge]
        push_cast
        have hv_mul : (dyadicK : ℝ) * valAt h' N ≤ (dyadicK : ℝ) * (1 / 2 + psi6 N s / 2) :=
          mul_le_mul_of_nonneg_left hv_le (le_of_lt hK_pos)
        linarith

lemma buildTermRowAux_spec (candFn : ℕ → ℕ) (N : ℕ)
    (hcand : ∀ h' ≤ N, (dyadicK : ℝ) * valAt h' N ≤ ((min dyadicK (candFn h') : ℕ) : ℝ)) :
    ∀ (m best : ℕ) (acc : List ℕ),
      m ≤ N →
      ((∃ h₀, m < h₀ ∧ h₀ ≤ N ∧ best = min dyadicK (candFn h₀)) ∨ (best = dyadicK ∧ m = N)) →
      (∀ i < acc.length, m + 1 + i ≤ N ∧ (dyadicK : ℝ) * valAt (m + 1 + i) N ≤ (acc.getD i 0 : ℝ)) →
      let out := buildTermRowAux candFn m best acc
      out.length = m + 1 + acc.length ∧
        ∀ j ≤ N, j < m + 1 + acc.length → (dyadicK : ℝ) * valAt j N ≤ (out.getD j 0 : ℝ) := by
  intro m
  induction m with
  | zero =>
      intro best acc _hmN hbest hacc
      simp only [buildTermRowAux, List.length_cons]
      refine ⟨by omega, fun j _hjN hjlen => ?_⟩
      cases j with
      | zero =>
          simp only [List.getD_cons_zero]
          push_cast
          refine le_min ?_ ?_
          · rcases hbest with ⟨h₀, _hpos, hh₀N, rfl⟩ | ⟨rfl, _⟩
            · exact le_trans
                (mul_le_mul_of_nonneg_left (valAt_mono_heads_le (Nat.zero_le h₀) hh₀N)
                  (by unfold dyadicK; positivity))
                (hcand h₀ hh₀N)
            · have hv1 := valAt_le_one (Nat.zero_le N)
              have hK : (0 : ℝ) ≤ dyadicK := by unfold dyadicK; positivity
              nlinarith
          · have hc0 := hcand 0 (Nat.zero_le N)
            push_cast at hc0
            exact le_trans hc0 (min_le_right _ _)
      | succ i =>
          simp only [List.getD_cons_succ]
          have hprev := (hacc i (by omega)).2
          have hidx : 0 + 1 + i = i + 1 := by omega
          rw [hidx] at hprev
          exact hprev
  | succ k ih =>
      intro best acc hmN hbest hacc
      simp only [buildTermRowAux]
      let b' := min best (candFn (k + 1))
      have hb'_bound : (dyadicK : ℝ) * valAt (k + 1) N ≤ (b' : ℝ) := by
        dsimp only [b']
        push_cast
        refine le_min ?_ ?_
        · rcases hbest with ⟨h₀, hgt, hh₀N, rfl⟩ | ⟨rfl, hkeq⟩
          · exact le_trans
              (mul_le_mul_of_nonneg_left (valAt_mono_heads_le (le_of_lt hgt) hh₀N)
                (by unfold dyadicK; positivity))
              (hcand h₀ hh₀N)
          · subst hkeq
            have hv1 := valAt_le_one (h := k + 1) (n := k + 1) le_rfl
            have hK : (0 : ℝ) ≤ dyadicK := by unfold dyadicK; positivity
            nlinarith
        · have hc1 := hcand (k + 1) hmN
          push_cast at hc1
          exact le_trans hc1 (min_le_right _ _)
      have hb'_witness :
          (∃ h₀, k < h₀ ∧ h₀ ≤ N ∧ b' = min dyadicK (candFn h₀)) ∨ (b' = dyadicK ∧ k = N) := by
        left
        rcases hbest with ⟨h₀, hgt, hh₀N, hbeq⟩ | ⟨rfl, _⟩
        · by_cases hle : best ≤ candFn (k + 1)
          · refine ⟨h₀, by omega, hh₀N, ?_⟩
            dsimp only [b']
            rw [min_eq_left hle, hbeq]
          · refine ⟨k + 1, by omega, hmN, ?_⟩
            dsimp only [b']
            have hle_K : best ≤ dyadicK := by rw [hbeq]; exact min_le_left _ _
            have hlt : candFn (k + 1) < dyadicK := lt_of_lt_of_le (not_le.mp hle) hle_K
            rw [min_eq_right (le_of_not_ge hle), min_eq_right (le_of_lt hlt)]
        · exact ⟨k + 1, by omega, hmN, rfl⟩
      have hacc' :
          ∀ i < (b' :: acc).length,
            k + 1 + i ≤ N ∧ (dyadicK : ℝ) * valAt (k + 1 + i) N ≤ ((b' :: acc).getD i 0 : ℝ) := by
        intro i hi
        cases i with
        | zero =>
            simp only [Nat.add_zero, List.getD_cons_zero]
            exact ⟨hmN, hb'_bound⟩
        | succ i' =>
            simp only [List.length_cons] at hi
            simp only [List.getD_cons_succ]
            have hprev := hacc i' (by omega)
            have hidx : k + 1 + (i' + 1) = k + 1 + 1 + i' := by omega
            rw [hidx]
            exact hprev
      have hres := ih b' (b' :: acc) (by omega) hb'_witness hacc'
      have hres_len : (buildTermRowAux candFn k b' (b' :: acc)).length = k + 1 + (acc.length + 1) := by
        simpa [List.length_cons] using hres.1
      refine ⟨by dsimp only [b'] at hres_len; omega, fun j hjN hjlen => ?_⟩
      exact hres.2 j hjN (by simp only [List.length_cons]; omega)

lemma buildTermRow_sound (mode : EnvelopeMode) {N : ℕ} (hN : 1 ≤ N) :
    (buildTermRow mode N).length = N + 1 ∧
      ∀ h ≤ N, (dyadicK : ℝ) * valAt h N ≤ ((buildTermRow mode N).getD h 0 : ℝ) := by
  unfold buildTermRow
  have hinit :
      (∃ h₀, N < h₀ ∧ h₀ ≤ N ∧ dyadicK = min dyadicK (terminalCand mode N h₀)) ∨
        (dyadicK = dyadicK ∧ N = N) := Or.inr ⟨rfl, rfl⟩
  have hspec := buildTermRowAux_spec (terminalCand mode N) N
    (fun h' hh' => terminalCand_sound mode hN hh')
    N dyadicK [] le_rfl hinit (by intro i hi; simp at hi)
  simp only [List.length_nil, Nat.add_zero] at hspec
  exact ⟨hspec.1, fun h hh => hspec.2 h hh (by omega)⟩

lemma dpStepRowAux_spec (n scalePrev : ℕ) (hn : 1 ≤ n) :
    ∀ (h₀ : ℕ) (row : List ℕ),
      (∀ i, h₀ + i ≤ n + 1 → i < row.length →
        (scalePrev : ℝ) * valAt (h₀ + i) (n + 1) ≤ (row.getD i 0 : ℝ)) →
      let out := dpStepRowAux n (2 * scalePrev) h₀ row
      out.length = row.length - 1 ∧
        ∀ j, h₀ + j ≤ n → j < out.length →
          ((2 * scalePrev : ℕ) : ℝ) * valAt (h₀ + j) n ≤ (out.getD j 0 : ℝ) := by
  intro h₀ row
  induction row generalizing h₀ with
  | nil =>
      intro _
      simp [dpStepRowAux]
  | cons u0 rest ih =>
      cases rest with
      | nil =>
          intro _
          simp [dpStepRowAux]
      | cons u1 tail =>
          intro hrow
          simp only [dpStepRowAux, List.length_cons]
          have htail_hyp :
              ∀ i, h₀ + 1 + i ≤ n + 1 → i < (u1 :: tail).length →
                (scalePrev : ℝ) * valAt (h₀ + 1 + i) (n + 1) ≤ ((u1 :: tail).getD i 0 : ℝ) := by
            intro i hi_n hi_len
            simp only [List.length_cons] at hi_len
            have h1 := hrow (i + 1) (by omega) (by simp only [List.length_cons]; omega)
            have hidx : h₀ + (i + 1) = h₀ + 1 + i := by omega
            rw [hidx] at h1
            simpa [List.getD_cons_succ] using h1
          have hrec := ih (h₀ + 1) htail_hyp
          refine ⟨by simp only [List.length_cons] at hrec ⊢; omega, fun j hj_n hj_len => ?_⟩
          cases j with
          | zero =>
              simp only [Nat.add_zero, List.getD_cons_zero] at hj_n ⊢
              rw [valAt_bellman hj_n, mul_max_of_nonneg _ _ (by positivity)]
              push_cast
              refine max_le (le_trans ?_ (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
              · have hc := div_le_natCeilDiv (a := 2 * scalePrev * h₀) (d := n) hn
                have hcast :
                    ((2 * scalePrev * h₀ : ℕ) : ℝ) / (n : ℝ) =
                      2 * (scalePrev : ℝ) * ((h₀ : ℝ) / n) := by
                  push_cast; ring
                rw [hcast] at hc
                exact hc
              · have hu0 := hrow 0 (by omega) (by simp)
                have hu1 := hrow 1 (by omega) (by simp)
                simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] at hu0 hu1
                unfold contAt
                linarith
          | succ j' =>
              simp only [List.getD_cons_succ]
              have hidx : h₀ + (j' + 1) = h₀ + 1 + j' := by omega
              rw [hidx] at hj_n ⊢
              exact hrec.2 j' hj_n (by omega)

lemma dpRunSteps_sound :
    ∀ (steps n scalePrev : ℕ) (row : List ℕ),
      steps ≤ n →
      row.length = n + 2 →
      (∀ h ≤ n + 1, (scalePrev : ℝ) * valAt h (n + 1) ≤ (row.getD h 0 : ℝ)) →
      let out := dpRunSteps steps n scalePrev row
      out.1.length = n + 2 - steps ∧
        out.2 = scalePrev * 2 ^ steps ∧
        ∀ h ≤ n + 1 - steps,
          ((scalePrev * 2 ^ steps : ℕ) : ℝ) * valAt h (n + 1 - steps) ≤ (out.1.getD h 0 : ℝ) := by
  intro steps
  induction steps with
  | zero =>
      intro n scalePrev row _hsteps hlen hrow
      simp only [dpRunSteps, Nat.sub_zero, pow_zero, mul_one]
      exact ⟨hlen, trivial, hrow⟩
  | succ s ih =>
      intro n scalePrev row hsteps hlen hrow
      simp only [dpRunSteps]
      have hn1 : 1 ≤ n := by omega
      have hstep := dpStepRowAux_spec n scalePrev hn1 0 row
        (by intro i hi _; rw [Nat.zero_add] at hi ⊢; exact hrow i hi)
      have hlen_next : (dpStepRowAux n (2 * scalePrev) 0 row).length = (n - 1) + 2 := by
        rw [hstep.1, hlen]; omega
      have hrow_next :
          ∀ h ≤ (n - 1) + 1,
            ((2 * scalePrev : ℕ) : ℝ) * valAt h ((n - 1) + 1) ≤
              ((dpStepRowAux n (2 * scalePrev) 0 row).getD h 0 : ℝ) := by
        intro h hh
        have hn_eq : (n - 1) + 1 = n := by omega
        rw [hn_eq] at hh ⊢
        have hs := hstep.2 h (by omega) (by rw [hlen_next]; omega)
        rw [Nat.zero_add] at hs
        exact hs
      have hrec := ih (n - 1) (2 * scalePrev) (dpStepRowAux n (2 * scalePrev) 0 row)
        (by omega) hlen_next hrow_next
      have hpow : 2 * scalePrev * 2 ^ s = scalePrev * 2 ^ (s + 1) := by
        rw [pow_succ]; ring
      refine ⟨by rw [hrec.1]; omega, by rw [hrec.2.1, hpow], fun h hh => ?_⟩
      have hn_sub : (n - 1) + 1 - s = n + 1 - (s + 1) := by omega
      have hr := hrec.2.2 h (by omega)
      rw [hn_sub, hpow] at hr
      exact hr

/-- Full real-valued soundness of `certifies53Dyadic`: whenever `certifies53Dyadic mode N = true`,
the true infinite-horizon continuation value at `(5, 3)` satisfies `contVal 5 3 < 5 / 8`. -/
theorem certifies53Dyadic_sound {mode : EnvelopeMode} {N : ℕ}
    (hcert : certifies53Dyadic mode N = true) :
    contVal 5 3 < (5 : ℝ) / 8 := by
  unfold certifies53Dyadic at hcert
  by_cases hlt9 : N < 9
  · simp [hlt9] at hcert
  · simp only [hlt9, ↓reduceIte, decide_eq_true_eq] at hcert
    have hN9 : 9 ≤ N := by omega
    have hterm := buildTermRow_sound mode (by omega : 1 ≤ N)
    have hrun := dpRunSteps_sound (N - 9) (N - 1) dyadicK (buildTermRow mode N)
      (by omega) (by rw [hterm.1]; omega)
      (by intro h hh; rw [show (N - 1) + 1 = N by omega] at hh ⊢; exact hterm.2 h hh)
    let res9 := dpRunSteps (N - 9) (N - 1) dyadicK (buildTermRow mode N)
    let scale9 := dyadicK * 2 ^ (N - 9)
    have hsc_eq : res9.2 = scale9 := hrun.2.1
    have hidx9 : (N - 1) + 1 - (N - 9) = 9 := by omega
    have h5 := hrun.2.2 5 (by omega)
    have h6 := hrun.2.2 6 (by omega)
    rw [hidx9] at h5 h6
    change (scale9 : ℝ) * valAt 5 9 ≤ (res9.1.getD 5 0 : ℝ) at h5
    change (scale9 : ℝ) * valAt 6 9 ≤ (res9.1.getD 6 0 : ℝ) at h6
    have hsc9_pos : (0 : ℝ) < (scale9 : ℝ) := by
      dsimp only [scale9]; unfold dyadicK; positivity
    have hcert' : 8 * (res9.1.getD 5 0 + res9.1.getD 6 0) < 5 * (2 * scale9) := by
      rw [← hsc_eq]; exact hcert
    have hstrict_r :
        8 * ((res9.1.getD 5 0 : ℝ) + (res9.1.getD 6 0 : ℝ)) < 5 * (2 * (scale9 : ℝ)) := by
      exact_mod_cast hcert'
    unfold contVal contAt
    change (valAt 6 9 + valAt 5 9) / 2 < (5 : ℝ) / 8
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith

/-- Unconditional in-kernel proof that continuing at `5` heads,
`3` tails is strictly suboptimal (`C(5, 3) < 5 / 8`). -/
theorem contVal_five_three_lt_five_eighths : contVal 5 3 < (5 : ℝ) / 8 :=
  certifies53Dyadic_sound certifies53Dyadic_B4_62

/-- Unconditional in-kernel proof of the Dvoretzky /
Häggström–Wästlund benchmark `V(5, 3) = 5 / 8`. -/
theorem chowRobbinsVal_five_three_eq_five_eighths :
    chowRobbinsVal 5 3 = (5 : ℝ) / 8 := by
  rw [chowRobbinsVal_eq_valAt (by omega : 1 ≤ 5 + 3)]
  have hlt : contAt 5 8 < (5 : ℝ) / 8 := contVal_five_three_lt_five_eighths
  simpa using valAt_eq_payoff_of_contAt_le (h := 5) (n := 8) (by omega) (le_of_lt hlt)

/-! ## 8. Dyadic One-Step Monotonicity & Exact `IsLeast` Minimal Horizons (`27, 62, 134, 318`) -/

lemma natCeilDiv_two_mul_le (a d : ℕ) (hd : 1 ≤ d) :
    natCeilDiv (2 * a) d ≤ 2 * natCeilDiv a d := by
  unfold natCeilDiv
  have hdiv := Nat.div_add_mod (a + d - 1) d
  have hmod := Nat.mod_lt (a + d - 1) (by omega : 0 < d)
  have hcomm : d * ((a + d - 1) / d) = ((a + d - 1) / d) * d := Nat.mul_comm _ _
  have ha : a ≤ ((a + d - 1) / d) * d := by omega
  have h2a : 2 * a ≤ d * (2 * ((a + d - 1) / d)) := by
    calc 2 * a ≤ 2 * (((a + d - 1) / d) * d) := Nat.mul_le_mul_left 2 ha
      _ = d * (2 * ((a + d - 1) / d)) := by ring
  have hcomm2 : d * (2 * ((a + d - 1) / d)) = (2 * ((a + d - 1) / d)) * d := Nat.mul_comm _ _
  exact (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < d)).mpr (by omega)

lemma natCeilDiv_lt_div_add_one {a d : ℕ} (hd : 1 ≤ d) :
    (natCeilDiv a d : ℝ) < (a : ℝ) / (d : ℝ) + 1 := by
  unfold natCeilDiv
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hmul : ((a + d - 1) / d) * d ≤ a + d - 1 := Nat.div_mul_le_self (a + d - 1) d
  have hlt : ((a + d - 1) / d) * d < a + d := by omega
  have hlt_r : (((a + d - 1) / d : ℕ) : ℝ) * (d : ℝ) < (a : ℝ) + (d : ℝ) := by
    exact_mod_cast hlt
  have hdiv : (((a + d - 1) / d : ℕ) : ℝ) < ((a : ℝ) + (d : ℝ)) / (d : ℝ) :=
    (lt_div_iff₀ hd_pos).mpr hlt_r
  have heq : ((a : ℝ) + (d : ℝ)) / (d : ℝ) = (a : ℝ) / (d : ℝ) + 1 := by
    field_simp
  linarith

lemma buildTermRowAux_min_spec (candFn : ℕ → ℕ) (N : ℕ) :
    ∀ (k best : ℕ) (acc : List ℕ),
      k ≤ N →
      acc.length = N - k →
      best ≤ dyadicK →
      (∀ h', k < h' → h' ≤ N → best ≤ candFn h') →
      (best = dyadicK ∨ ∃ h', k < h' ∧ h' ≤ N ∧ best = candFn h') →
      (∀ i < acc.length,
        acc.getD i 0 ≤ dyadicK ∧
        (∀ h', k + 1 + i ≤ h' → h' ≤ N → acc.getD i 0 ≤ candFn h') ∧
        (acc.getD i 0 = dyadicK ∨ ∃ h', k + 1 + i ≤ h' ∧ h' ≤ N ∧ acc.getD i 0 = candFn h')) →
      let res := buildTermRowAux candFn k best acc
      res.length = N + 1 ∧
        ∀ j ≤ N,
          res.getD j 0 ≤ dyadicK ∧
          (∀ h', j ≤ h' → h' ≤ N → res.getD j 0 ≤ candFn h') ∧
          (res.getD j 0 = dyadicK ∨ ∃ h', j ≤ h' ∧ h' ≤ N ∧ res.getD j 0 = candFn h') := by
  intro k
  induction k with
  | zero =>
      intro best acc _hk hlen hbestK hbestLe hbestAtt hacc
      simp only [buildTermRowAux, List.length_cons]
      let b' := min best (candFn 0)
      refine ⟨by rw [hlen, Nat.sub_zero], fun j hj => ?_⟩
      cases j with
      | zero =>
          simp only [List.getD_cons_zero]
          refine ⟨le_trans (min_le_left _ _) hbestK, fun h' _ hh' => ?_, ?_⟩
          · cases h' with
            | zero => exact min_le_right _ _
            | succ m => exact le_trans (min_le_left _ _) (hbestLe (m + 1) (Nat.succ_pos m) hh')
          · by_cases hcmp : best ≤ candFn 0
            · rw [min_eq_left hcmp]
              rcases hbestAtt with hK | ⟨h', _hgt, hh'N, heq⟩
              · exact Or.inl hK
              · exact Or.inr ⟨h', Nat.zero_le h', hh'N, heq⟩
            · rw [min_eq_right (le_of_not_ge hcmp)]
              exact Or.inr ⟨0, le_rfl, Nat.zero_le N, rfl⟩
      | succ i =>
          simp only [List.getD_cons_succ]
          have hi : i < acc.length := by rw [hlen, Nat.sub_zero]; exact Nat.lt_of_succ_le hj
          have h := hacc i hi
          have hidx : 0 + 1 + i = i + 1 := by ring
          rw [hidx] at h
          exact h
  | succ k ih =>
      intro best acc hk hlen hbestK hbestLe hbestAtt hacc
      simp only [buildTermRowAux]
      let b' := min best (candFn (k + 1))
      have hb'K : b' ≤ dyadicK := le_trans (min_le_left _ _) hbestK
      have hb'Le : ∀ h', k < h' → h' ≤ N → b' ≤ candFn h' := by
        intro h' hgt hh'
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt'
        · exact min_le_right _ _
        · exact le_trans (min_le_left _ _) (hbestLe h' hgt' hh')
      have hb'Att : b' = dyadicK ∨ ∃ h', k < h' ∧ h' ≤ N ∧ b' = candFn h' := by
        by_cases hcmp : best ≤ candFn (k + 1)
        · dsimp only [b']
          rw [min_eq_left hcmp]
          rcases hbestAtt with hK | ⟨h', hgt, hh'N, heq⟩
          · exact Or.inl hK
          · exact Or.inr ⟨h', Nat.lt_of_succ_lt hgt, hh'N, heq⟩
        · dsimp only [b']
          rw [min_eq_right (le_of_not_ge hcmp)]
          exact Or.inr ⟨k + 1, Nat.lt_succ_self k, hk, rfl⟩
      have hacc' :
          ∀ i < (b' :: acc).length,
            (b' :: acc).getD i 0 ≤ dyadicK ∧
            (∀ h', k + 1 + i ≤ h' → h' ≤ N → (b' :: acc).getD i 0 ≤ candFn h') ∧
            ((b' :: acc).getD i 0 = dyadicK ∨
              ∃ h', k + 1 + i ≤ h' ∧ h' ≤ N ∧ (b' :: acc).getD i 0 = candFn h') := by
        intro i hi
        cases i with
        | zero =>
            simp only [Nat.add_zero, List.getD_cons_zero]
            refine ⟨hb'K, fun h' hh1 hh' => hb'Le h' hh1 hh', ?_⟩
            rcases hb'Att with hK | ⟨h', hgt, hh'N, heq⟩
            · exact Or.inl hK
            · exact Or.inr ⟨h', hgt, hh'N, heq⟩
        | succ i' =>
            simp only [List.length_cons] at hi
            simp only [List.getD_cons_succ]
            have h := hacc i' (Nat.lt_of_succ_lt_succ hi)
            have hidx : k + 1 + (i' + 1) = k + 1 + 1 + i' := by ring
            rw [hidx]
            exact h
      have hlen' : (b' :: acc).length = N - k := by
        rw [List.length_cons, hlen]
        have h1 : N - (k + 1) + 1 + k = N - k + k := by
          rw [Nat.add_assoc, Nat.add_comm 1 k, Nat.sub_add_cancel hk,
              Nat.sub_add_cancel (Nat.le_of_succ_le hk)]
        exact Nat.add_right_cancel h1
      exact ih b' (b' :: acc) (Nat.le_of_succ_le hk) hlen'
        hb'K hb'Le hb'Att hacc'

lemma buildTermRow_min_spec (mode : EnvelopeMode) (N : ℕ) :
    (buildTermRow mode N).length = N + 1 ∧
      ∀ j ≤ N,
        (buildTermRow mode N).getD j 0 ≤ dyadicK ∧
        (∀ h', j ≤ h' → h' ≤ N → (buildTermRow mode N).getD j 0 ≤ terminalCand mode N h') ∧
        ((buildTermRow mode N).getD j 0 = dyadicK ∨
          ∃ h', j ≤ h' ∧ h' ≤ N ∧ (buildTermRow mode N).getD j 0 = terminalCand mode N h') := by
  unfold buildTermRow
  exact buildTermRowAux_min_spec (terminalCand mode N) N N dyadicK [] le_rfl (by simp) le_rfl
    (fun h' hgt hh' => by omega) (Or.inl rfl) (fun i hi => by simp at hi)

lemma dpStepRowAux_spec_val (n scaleN : ℕ) :
    ∀ (h₀ : ℕ) (row : List ℕ),
      (dpStepRowAux n scaleN h₀ row).length = row.length - 1 ∧
        ∀ j < row.length - 1,
          (dpStepRowAux n scaleN h₀ row).getD j 0 =
            max (natCeilDiv (scaleN * (h₀ + j)) n) (row.getD j 0 + row.getD (j + 1) 0) := by
  intro h₀ row
  induction row generalizing h₀ with
  | nil => simp [dpStepRowAux]
  | cons u0 rest ih =>
      cases rest with
      | nil => simp [dpStepRowAux]
      | cons u1 tail =>
          have hrec := ih (h₀ + 1)
          simp only [dpStepRowAux, List.length_cons] at hrec ⊢
          refine ⟨by omega, fun j hj => ?_⟩
          cases j with
          | zero =>
              simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
          | succ j' =>
              simp only [List.getD_cons_succ]
              have hidx : h₀ + (j' + 1) = h₀ + 1 + j' := by omega
              rw [hidx]
              exact hrec.2 j' (by omega)

lemma dpStepRowAux_mono_two (n scaleN : ℕ) (hn : 1 ≤ n) :
    ∀ (h₀ : ℕ) (rowA rowB : List ℕ),
      rowA.length = rowB.length →
      (∀ i < rowA.length, rowA.getD i 0 ≤ 2 * rowB.getD i 0) →
      (dpStepRowAux n (2 * scaleN) h₀ rowA).length = (dpStepRowAux n scaleN h₀ rowB).length ∧
        ∀ j < (dpStepRowAux n (2 * scaleN) h₀ rowA).length,
          (dpStepRowAux n (2 * scaleN) h₀ rowA).getD j 0 ≤
            2 * (dpStepRowAux n scaleN h₀ rowB).getD j 0 := by
  intro h₀ rowA rowB hlen hrow
  have hA := dpStepRowAux_spec_val n (2 * scaleN) h₀ rowA
  have hB := dpStepRowAux_spec_val n scaleN h₀ rowB
  refine ⟨by rw [hA.1, hB.1, hlen], fun j hj => ?_⟩
  have hjA : j < rowA.length - 1 := by rw [← hA.1]; exact hj
  have hjB : j < rowB.length - 1 := by omega
  rw [hA.2 j hjA, hB.2 j hjB]
  have h0 := hrow j (by omega)
  have h1 := hrow (j + 1) (by omega)
  have hceil :
      natCeilDiv (2 * scaleN * (h₀ + j)) n ≤ 2 * natCeilDiv (scaleN * (h₀ + j)) n := by
    rw [show 2 * scaleN * (h₀ + j) = 2 * (scaleN * (h₀ + j)) by ring]
    exact natCeilDiv_two_mul_le (scaleN * (h₀ + j)) n hn
  refine max_le ?_ ?_
  · exact le_trans hceil (Nat.mul_le_mul_left 2 (le_max_left _ _))
  · exact le_trans (by omega : rowA.getD j 0 + rowA.getD (j + 1) 0 ≤ 2 * (rowB.getD j 0 + rowB.getD (j + 1) 0))
      (Nat.mul_le_mul_left 2 (le_max_right _ _))

lemma dpRunSteps_mono_two :
    ∀ (steps n scalePrev : ℕ) (rowA rowB : List ℕ),
      steps ≤ n →
      rowA.length = rowB.length →
      (∀ i < rowA.length, rowA.getD i 0 ≤ 2 * rowB.getD i 0) →
      let resA := dpRunSteps steps n (2 * scalePrev) rowA
      let resB := dpRunSteps steps n scalePrev rowB
      resA.1.length = rowA.length - steps ∧
        resA.1.length = resB.1.length ∧
        resA.2 = 2 * resB.2 ∧
        ∀ i < resA.1.length, resA.1.getD i 0 ≤ 2 * resB.1.getD i 0 := by
  intro steps
  induction steps with
  | zero =>
      intro n scalePrev rowA rowB _ hlen hrow
      simp only [dpRunSteps, Nat.sub_zero]
      exact ⟨trivial, hlen, trivial, hrow⟩
  | succ s ih =>
      intro n scalePrev rowA rowB hsteps hlen hrow
      simp only [dpRunSteps]
      have hn1 : 1 ≤ n := by omega
      have hstep := dpStepRowAux_mono_two n (2 * scalePrev) hn1 0 rowA rowB hlen hrow
      have hlenA := (dpStepRowAux_spec_val n (2 * (2 * scalePrev)) 0 rowA).1
      have hrec := ih (n - 1) (2 * scalePrev)
        (dpStepRowAux n (2 * (2 * scalePrev)) 0 rowA)
        (dpStepRowAux n (2 * scalePrev) 0 rowB)
        (by omega) hstep.1 hstep.2
      refine ⟨by rw [hrec.1, hlenA]; omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩

/-- One-step monotonicity criterion for `certifies53Dyadic`: if the unclamped terminal candidates
satisfy the discrete supermartingale inequality `cand(N+1, h) + cand(N+1, h+1) ≤ 2 cand(N, h)`
across all `h ≤ N` (`N ≥ 9`), then certification at horizon `N` implies certification at `N + 1`. -/
theorem certifies53Dyadic_step_mono {mode : EnvelopeMode} {N : ℕ}
    (hN : 9 ≤ N)
    (hstep : ∀ h ≤ N,
      terminalCand mode (N + 1) h + terminalCand mode (N + 1) (h + 1) ≤
        2 * terminalCand mode N h)
    (hcert : certifies53Dyadic mode N = true) :
    certifies53Dyadic mode (N + 1) = true := by
  unfold certifies53Dyadic at hcert ⊢
  have hlt1 : ¬ N < 9 := by omega
  have hlt2 : ¬ N + 1 < 9 := by omega
  simp only [hlt1, hlt2, ↓reduceIte, decide_eq_true_eq] at hcert ⊢
  have hsub9 : N + 1 - 9 = (N - 9) + 1 := by omega
  have hsub1 : N + 1 - 1 = N := by omega
  rw [hsub9, hsub1]
  simp only [dpRunSteps]
  let rowN := buildTermRow mode N
  let rowNext := buildTermRow mode (N + 1)
  let rowA := dpStepRowAux N (2 * dyadicK) 0 rowNext
  have hminN := buildTermRow_min_spec mode N
  have hminNext := buildTermRow_min_spec mode (N + 1)
  have hspecA := dpStepRowAux_spec_val N (2 * dyadicK) 0 rowNext
  have hlenA : rowA.length = rowN.length := by
    dsimp only [rowA, rowNext, rowN]
    rw [hspecA.1, hminNext.1, hminN.1]; omega
  have hrow_le : ∀ h < rowA.length, rowA.getD h 0 ≤ 2 * rowN.getD h 0 := by
    intro h hh
    have hhN : h ≤ N := by rw [hlenA] at hh; dsimp only [rowN] at hh; rw [hminN.1] at hh; omega
    have hhA : h < rowNext.length - 1 := by rw [← hspecA.1]; exact hh
    dsimp only [rowA]
    rw [hspecA.2 h hhA, Nat.zero_add]
    refine max_le ?_ ?_
    · have hsound := (buildTermRow_sound mode (by omega : 1 ≤ N)).2 h hhN
      have hpay := payoff_le_valAt (h := h) (n := N) hhN
      have hK_pos : (0 : ℝ) < (dyadicK : ℝ) := by unfold dyadicK; positivity
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have h1 : (dyadicK : ℝ) * ((h : ℝ) / (N : ℝ)) ≤ (rowN.getD h 0 : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hpay (le_of_lt hK_pos)) hsound
      have h2 : (dyadicK : ℝ) * (h : ℝ) ≤ (rowN.getD h 0 : ℝ) * (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hN_pos)
        have hl : (dyadicK : ℝ) * ((h : ℝ) / (N : ℝ)) * (N : ℝ) = (dyadicK : ℝ) * (h : ℝ) := by
          field_simp
        linarith
      have h2_nat : dyadicK * h ≤ rowN.getD h 0 * N := by exact_mod_cast h2
      have h2_mul : 2 * dyadicK * h ≤ N * (2 * rowN.getD h 0) := by
        calc 2 * dyadicK * h = 2 * (dyadicK * h) := by ring
          _ ≤ 2 * (rowN.getD h 0 * N) := Nat.mul_le_mul_left 2 h2_nat
          _ = N * (2 * rowN.getD h 0) := by ring
      have hcomm : N * (2 * rowN.getD h 0) = (2 * rowN.getD h 0) * N := Nat.mul_comm _ _
      unfold natCeilDiv
      exact (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < N)).mpr (by omega)
    · rcases (hminN.2 h hhN).2.2 with hK | ⟨h', hh'1, hh'2, heq⟩
      · have h0 := (hminNext.2 h (by omega)).1
        have h1 := (hminNext.2 (h + 1) (by omega)).1
        dsimp only [rowN, rowNext] at hK ⊢
        omega
      · have h0 := (hminNext.2 h (by omega)).2.1 h' hh'1 (by omega)
        have h1 := (hminNext.2 (h + 1) (by omega)).2.1 (h' + 1) (by omega) (by omega)
        have hst := hstep h' hh'2
        dsimp only [rowN, rowNext] at heq ⊢
        omega
  have hrun := dpRunSteps_mono_two (N - 9) (N - 1) dyadicK rowA rowN (by omega) hlenA hrow_le
  have hlen9 : (dpRunSteps (N - 9) (N - 1) (2 * dyadicK) rowA).1.length = 10 := by
    rw [hrun.1, hlenA]; dsimp only [rowN]; rw [hminN.1]; omega
  have h5 := hrun.2.2.2 5 (by omega)
  have h6 := hrun.2.2.2 6 (by omega)
  have hsc := hrun.2.2.1
  change 8 * ((dpRunSteps (N - 9) (N - 1) (2 * dyadicK) rowA).1.getD 5 0 +
      (dpRunSteps (N - 9) (N - 1) (2 * dyadicK) rowA).1.getD 6 0) <
    5 * (2 * (dpRunSteps (N - 9) (N - 1) (2 * dyadicK) rowA).2)
  change 8 * ((dpRunSteps (N - 9) (N - 1) dyadicK rowN).1.getD 5 0 +
      (dpRunSteps (N - 9) (N - 1) dyadicK rowN).1.getD 6 0) <
    5 * (2 * (dpRunSteps (N - 9) (N - 1) dyadicK rowN).2) at hcert
  omega

lemma certifies53Dyadic_false_of_range {mode : EnvelopeMode} {M : ℕ}
    (hM9 : 9 ≤ M)
    (hMfalse : certifies53Dyadic mode M = false)
    (hrange : ∀ N, 9 ≤ N → N < M → ∀ h ≤ N,
      terminalCand mode (N + 1) h + terminalCand mode (N + 1) (h + 1) ≤
        2 * terminalCand mode N h) :
    ∀ N ≤ M, certifies53Dyadic mode N = false := by
  intro N hNM
  by_cases hlt9 : N < 9
  · unfold certifies53Dyadic; simp [hlt9]
  · have haux : ∀ d n, 9 ≤ n → M = n + d → certifies53Dyadic mode n = false := by
      intro d
      induction d with
      | zero =>
          intro n _ hd
          have hEq : n = M := by omega
          subst hEq; exact hMfalse
      | succ k ih =>
          intro n hn9 hd
          have hnext : certifies53Dyadic mode (n + 1) = false :=
            ih (n + 1) (by omega) (by omega)
          cases hval : certifies53Dyadic mode n
          · rfl
          · have htrue := certifies53Dyadic_step_mono hn9 (hrange n hn9 (by omega)) hval
            rw [htrue] at hnext
            cases hnext
    exact haux (M - N) N (by omega) (by omega)

/-- Precomputed-radical form of `terminalCand` for `B4` and `B6` (hoisting `safeFloorSqrt`
once per horizon `N` for fast kernel verification). -/
def terminalCandWithRad (mode : EnvelopeMode) (N rad h : ℕ) : ℕ :=
  let w : ℕ := (if N ≤ 2 * h then 2 * h - N else N - 2 * h) ^ 2
  match mode with
  | .B2 => natCeilDiv (dyadicK * (rad + dyadicQ * (w + 2 * N))) (2 * rad)
  | .B3 => natCeilDiv (dyadicK * (2 * rad * (h + N) + 3 * N * dyadicQ * (w + 3 * N))) (6 * N * rad)
  | .B4 =>
      let denEv := 400 * N ^ 2 * rad
      let denOd := 400 * N ^ 2
      let evHi := natCeilDiv (dyadicK * dyadicQ * (9 * w ^ 2 + 36 * N * w + 92 * N ^ 2)) denEv
      let odBase := 16 * w + 48 * N
      let odShiftNum :=
        if N ≤ 2 * h then 400 * N ^ 3 + 200 * N ^ 2 + (2 * h - N) * odBase
        else 400 * N ^ 3 + 200 * N ^ 2 - (N - 2 * h) * odBase
      (evHi + natCeilDiv (dyadicK * odShiftNum) denOd) - dyadicK * N
  | .B6 =>
      let denEv := 128000 * N ^ 3 * rad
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

lemma terminalCandWithRad_eq_B4 (N h : ℕ) :
    terminalCandWithRad .B4 N (safeFloorSqrt (N * dyadicQ ^ 2)) h = terminalCand .B4 N h := rfl

lemma terminalCandWithRad_eq_B6 (N h : ℕ) :
    terminalCandWithRad .B6 N (safeFloorSqrt (N * dyadicQ ^ 2)) h = terminalCand .B6 N h := rfl

def checkTermSuperRow (mode : EnvelopeMode) (N r0 r1 : ℕ) : ℕ → Bool
  | 0 =>
      decide (terminalCandWithRad mode (N + 1) r1 0 + terminalCandWithRad mode (N + 1) r1 1 ≤
        2 * terminalCandWithRad mode N r0 0)
  | h + 1 =>
      decide (terminalCandWithRad mode (N + 1) r1 (h + 1) +
          terminalCandWithRad mode (N + 1) r1 (h + 2) ≤
        2 * terminalCandWithRad mode N r0 (h + 1)) &&
      checkTermSuperRow mode N r0 r1 h

lemma checkTermSuperRow_spec (mode : EnvelopeMode) (N r0 r1 : ℕ) :
    ∀ (k : ℕ), checkTermSuperRow mode N r0 r1 k = true →
      ∀ h ≤ k, terminalCandWithRad mode (N + 1) r1 h + terminalCandWithRad mode (N + 1) r1 (h + 1) ≤
        2 * terminalCandWithRad mode N r0 h := by
  intro k
  induction k with
  | zero =>
      intro hchk h hh
      have h0 : h = 0 := by omega
      subst h0
      simpa [checkTermSuperRow] using hchk
  | succ m ih =>
      intro hchk h hh
      simp only [checkTermSuperRow, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases eq_or_lt_of_le hh with rfl | hlt
      · exact hchk.1
      · exact ih hchk.2 h (by omega)

def checkTermSuperRange (mode : EnvelopeMode) : ℕ → ℕ → Bool
  | _, 0 => true
  | N, count + 1 =>
      let r0 := safeFloorSqrt (N * dyadicQ ^ 2)
      let r1 := safeFloorSqrt ((N + 1) * dyadicQ ^ 2)
      checkTermSuperRow mode N r0 r1 N && checkTermSuperRange mode (N + 1) count

lemma checkTermSuperRange_spec (mode : EnvelopeMode) :
    ∀ (count N₀ : ℕ), checkTermSuperRange mode N₀ count = true →
      ∀ N, N₀ ≤ N → N < N₀ + count →
        ∀ h ≤ N,
          terminalCandWithRad mode (N + 1) (safeFloorSqrt ((N + 1) * dyadicQ ^ 2)) h +
              terminalCandWithRad mode (N + 1) (safeFloorSqrt ((N + 1) * dyadicQ ^ 2)) (h + 1) ≤
            2 * terminalCandWithRad mode N (safeFloorSqrt (N * dyadicQ ^ 2)) h := by
  intro count
  induction count with
  | zero =>
      intro N₀ _ N h1 h2; omega
  | succ c ih =>
      intro N₀ hchk N h1 h2 h hh
      simp only [checkTermSuperRange, Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact checkTermSuperRow_spec mode N₀ _ _ N₀ hchk.1 h hh
      · exact ih (N₀ + 1) hchk.2 N (by omega) (by omega) h hh

theorem b6_termSuper_9_25 : checkTermSuperRange .B6 9 17 = true := by decide +kernel

theorem b4_termSuper_9_35 : checkTermSuperRange .B4 9 27 = true := by decide +kernel

theorem b4_termSuper_36_60 : checkTermSuperRange .B4 36 25 = true := by decide +kernel

/-- Exact minimal certifying dyadic horizon for `B_6^{(7/8)}`: `N_min = 27`. -/
theorem certifies53Dyadic_B6_isLeast :
    IsLeast {N : ℕ | certifies53Dyadic .B6 N = true} 27 := by
  refine ⟨certifies53Dyadic_B6_27, fun N hN => ?_⟩
  by_contra hlt
  have hle : N ≤ 26 := by omega
  have hfalse := certifies53Dyadic_false_of_range (mode := .B6) (M := 26) (by omega)
    certifies53Dyadic_B6_26 (fun k hk1 hk2 h hh => by
      simpa [terminalCandWithRad_eq_B6] using
        checkTermSuperRange_spec .B6 17 9 b6_termSuper_9_25 k hk1 (by omega) h hh)
    N hle
  rw [show certifies53Dyadic .B6 N = true from hN] at hfalse
  cases hfalse

/-- Exact minimal certifying dyadic horizon for `B_4`: `N_min = 62`. -/
theorem certifies53Dyadic_B4_isLeast :
    IsLeast {N : ℕ | certifies53Dyadic .B4 N = true} 62 := by
  refine ⟨certifies53Dyadic_B4_62, fun N hN => ?_⟩
  by_contra hlt
  have hle : N ≤ 61 := by omega
  have hfalse := certifies53Dyadic_false_of_range (mode := .B4) (M := 61) (by omega)
    certifies53Dyadic_B4_61 (fun k hk1 hk2 h hh => by
      by_cases hsplit : k < 36
      · simpa [terminalCandWithRad_eq_B4] using
          checkTermSuperRange_spec .B4 27 9 b4_termSuper_9_35 k hk1 (by omega) h hh
      · simpa [terminalCandWithRad_eq_B4] using
          checkTermSuperRange_spec .B4 25 36 b4_termSuper_36_60 k (by omega) (by omega) h hh)
    N hle
  rw [show certifies53Dyadic .B4 N = true from hN] at hfalse
  cases hfalse

/-- `h`-independent radical check certifying the 1-step `B_2` terminal supermartingale inequality
across all `h ≤ N` simultaneously. -/
def b2RadOk (N : ℕ) : Bool :=
  let r0 := safeFloorSqrt (8 * N ^ 3 * dyadicQ ^ 2)
  let r1 := safeFloorSqrt (8 * (N + 1) ^ 3 * dyadicQ ^ 2)
  decide (1 ≤ r0 ∧ r0 < r1 ∧
    2 * r0 * r1 + 3 * dyadicK * dyadicQ * r0 ≤ 2 * N * dyadicK * dyadicQ * (r1 - r0))

def b2RadRange : ℕ → ℕ → Bool
  | _, 0 => true
  | N, count + 1 => b2RadOk N && b2RadRange (N + 1) count

lemma b2RadRange_spec :
    ∀ (count N₀ : ℕ), b2RadRange N₀ count = true →
      ∀ N, N₀ ≤ N → N < N₀ + count → b2RadOk N = true := by
  intro count
  induction count with
  | zero => intro N₀ _ N h1 h2; omega
  | succ c ih =>
      intro N₀ hchk N h1 h2
      simp only [b2RadRange, Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact hchk.1
      · exact ih (N₀ + 1) hchk.2 N (by omega) (by omega)

lemma abs_sq_nat_eq_real (N h : ℕ) :
    (((if N ≤ 2 * h then 2 * h - N else N - 2 * h) ^ 2 : ℕ) : ℝ) =
      (2 * (h : ℝ) - (N : ℝ)) ^ 2 := by
  split_ifs with hcmp
  · have hsub : ((2 * h - N : ℕ) : ℝ) = 2 * (h : ℝ) - (N : ℝ) := by
      rw [Nat.cast_sub hcmp]; push_cast; rfl
    push_cast [hsub]; ring
  · have hcmp' : 2 * h ≤ N := by omega
    have hsub : ((N - 2 * h : ℕ) : ℝ) = (N : ℝ) - 2 * (h : ℝ) := by
      rw [Nat.cast_sub hcmp']; push_cast; rfl
    push_cast [hsub]; ring

lemma b2_termSuper_of_radOk {N h : ℕ} (_hN : 1 ≤ N) (hok : b2RadOk N = true) :
    terminalCand .B2 (N + 1) h + terminalCand .B2 (N + 1) (h + 1) ≤
      2 * terminalCand .B2 N h := by
  unfold b2RadOk at hok
  dsimp only at hok
  simp only [decide_eq_true_eq] at hok
  rcases hok with ⟨hr0_pos, hr_lt, hineq⟩
  set r0 := safeFloorSqrt (8 * N ^ 3 * dyadicQ ^ 2)
  set r1 := safeFloorSqrt (8 * (N + 1) ^ 3 * dyadicQ ^ 2)
  have hr0_r : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast (by omega : 0 < r0)
  have hr1_r : (0 : ℝ) < (r1 : ℝ) := by exact_mod_cast (by omega : 0 < r1)
  have hr_sub : ((r1 - r0 : ℕ) : ℝ) = (r1 : ℝ) - (r0 : ℝ) := Nat.cast_sub (le_of_lt hr_lt)
  have hineq_r :
      2 * (r0 : ℝ) * (r1 : ℝ) + 3 * (dyadicK : ℝ) * (dyadicQ : ℝ) * (r0 : ℝ) ≤
        2 * (N : ℝ) * (dyadicK : ℝ) * (dyadicQ : ℝ) * ((r1 : ℝ) - (r0 : ℝ)) := by
    have hcast :
        ((2 * r0 * r1 + 3 * dyadicK * dyadicQ * r0 : ℕ) : ℝ) ≤
          ((2 * N * dyadicK * dyadicQ * (r1 - r0) : ℕ) : ℝ) := by exact_mod_cast hineq
    push_cast [hr_sub] at hcast
    linarith
  let s : ℝ := 2 * (h : ℝ) - (N : ℝ)
  let w : ℕ := (if N ≤ 2 * h then 2 * h - N else N - 2 * h) ^ 2
  let w0 : ℕ := (if N + 1 ≤ 2 * h then 2 * h - (N + 1) else (N + 1) - 2 * h) ^ 2
  let w1 : ℕ := (if N + 1 ≤ 2 * (h + 1) then 2 * (h + 1) - (N + 1) else (N + 1) - 2 * (h + 1)) ^ 2
  have hw_r : (w : ℝ) = s ^ 2 := abs_sq_nat_eq_real N h
  have hw0_r : (w0 : ℝ) = (s - 1) ^ 2 := by
    have := abs_sq_nat_eq_real (N + 1) h; dsimp only [w0, s]; push_cast at this ⊢; linarith
  have hw1_r : (w1 : ℝ) = (s + 1) ^ 2 := by
    have := abs_sq_nat_eq_real (N + 1) (h + 1); dsimp only [w1, s]; push_cast at this ⊢; linarith
  have hc_lo :
      (dyadicK : ℝ) * ((r0 : ℝ) + (dyadicQ : ℝ) * ((w : ℝ) + 2 * (N : ℝ))) / (2 * (r0 : ℝ)) ≤
        (terminalCand .B2 N h : ℝ) := by
    unfold terminalCand; dsimp only
    have h := div_le_natCeilDiv (a := dyadicK * (r0 + dyadicQ * (w + 2 * N))) (d := 2 * r0) (by omega)
    push_cast at h; exact h
  have hc0_hi :
      (terminalCand .B2 (N + 1) h : ℝ) <
        (dyadicK : ℝ) * ((r1 : ℝ) + (dyadicQ : ℝ) * ((w0 : ℝ) + 2 * ((N : ℝ) + 1))) / (2 * (r1 : ℝ)) + 1 := by
    unfold terminalCand; dsimp only
    have h := natCeilDiv_lt_div_add_one (a := dyadicK * (r1 + dyadicQ * (w0 + 2 * (N + 1)))) (d := 2 * r1) (by omega)
    push_cast at h; exact h
  have hc1_hi :
      (terminalCand .B2 (N + 1) (h + 1) : ℝ) <
        (dyadicK : ℝ) * ((r1 : ℝ) + (dyadicQ : ℝ) * ((w1 : ℝ) + 2 * ((N : ℝ) + 1))) / (2 * (r1 : ℝ)) + 1 := by
    unfold terminalCand; dsimp only
    have h := natCeilDiv_lt_div_add_one (a := dyadicK * (r1 + dyadicQ * (w1 + 2 * (N + 1)))) (d := 2 * r1) (by omega)
    push_cast at h; exact h
  have hdiff_eq :
      2 * ((dyadicK : ℝ) * ((r0 : ℝ) + (dyadicQ : ℝ) * ((w : ℝ) + 2 * (N : ℝ))) / (2 * (r0 : ℝ))) -
        ((dyadicK : ℝ) * ((r1 : ℝ) + (dyadicQ : ℝ) * ((w0 : ℝ) + 2 * ((N : ℝ) + 1))) / (2 * (r1 : ℝ)) + 1) -
        ((dyadicK : ℝ) * ((r1 : ℝ) + (dyadicQ : ℝ) * ((w1 : ℝ) + 2 * ((N : ℝ) + 1))) / (2 * (r1 : ℝ)) + 1) =
        ((dyadicK : ℝ) * (dyadicQ : ℝ) * ((w : ℝ) + 2 * (N : ℝ)) * ((r1 : ℝ) - (r0 : ℝ)) -
          3 * (dyadicK : ℝ) * (dyadicQ : ℝ) * (r0 : ℝ) - 2 * (r0 : ℝ) * (r1 : ℝ)) /
        ((r0 : ℝ) * (r1 : ℝ)) := by
    rw [hw0_r, hw1_r, hw_r]
    field_simp
    ring
  have hdiff_nn :
      0 ≤ ((dyadicK : ℝ) * (dyadicQ : ℝ) * ((w : ℝ) + 2 * (N : ℝ)) * ((r1 : ℝ) - (r0 : ℝ)) -
            3 * (dyadicK : ℝ) * (dyadicQ : ℝ) * (r0 : ℝ) - 2 * (r0 : ℝ) * (r1 : ℝ)) /
          ((r0 : ℝ) * (r1 : ℝ)) := by
    refine div_nonneg ?_ (by positivity)
    have hr_diff_nn : 0 ≤ (r1 : ℝ) - (r0 : ℝ) := by
      have : (r0 : ℝ) < (r1 : ℝ) := by exact_mod_cast hr_lt
      linarith
    have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    have hKQ_nn : (0 : ℝ) ≤ (dyadicK : ℝ) * (dyadicQ : ℝ) := by positivity
    have hterm_nn : 0 ≤ (dyadicK : ℝ) * (dyadicQ : ℝ) * (w : ℝ) * ((r1 : ℝ) - (r0 : ℝ)) := by positivity
    have hexp :
        (dyadicK : ℝ) * (dyadicQ : ℝ) * ((w : ℝ) + 2 * (N : ℝ)) * ((r1 : ℝ) - (r0 : ℝ)) -
            3 * (dyadicK : ℝ) * (dyadicQ : ℝ) * (r0 : ℝ) - 2 * (r0 : ℝ) * (r1 : ℝ) =
          (dyadicK : ℝ) * (dyadicQ : ℝ) * (w : ℝ) * ((r1 : ℝ) - (r0 : ℝ)) +
            (2 * (N : ℝ) * (dyadicK : ℝ) * (dyadicQ : ℝ) * ((r1 : ℝ) - (r0 : ℝ)) -
              (2 * (r0 : ℝ) * (r1 : ℝ) + 3 * (dyadicK : ℝ) * (dyadicQ : ℝ) * (r0 : ℝ))) := by
      ring
    rw [hexp]
    linarith
  have hlt_real :
      ((terminalCand .B2 (N + 1) h + terminalCand .B2 (N + 1) (h + 1) : ℕ) : ℝ) <
        ((2 * terminalCand .B2 N h : ℕ) : ℝ) := by
    push_cast
    linarith only [hc_lo, hc0_hi, hc1_hi, hdiff_eq, hdiff_nn]
  have hlt_nat :
      terminalCand .B2 (N + 1) h + terminalCand .B2 (N + 1) (h + 1) <
        2 * terminalCand .B2 N h := by exact_mod_cast hlt_real
  omega

theorem b2_rad_9_85 : b2RadRange 9 77 = true := by decide +kernel
theorem b2_rad_86_162 : b2RadRange 86 77 = true := by decide +kernel
theorem b2_rad_163_239 : b2RadRange 163 77 = true := by decide +kernel
theorem b2_rad_240_316 : b2RadRange 240 77 = true := by decide +kernel

/-- Exact minimal certifying dyadic horizon for `B_2`: `N_min = 318`. -/
theorem certifies53Dyadic_B2_isLeast :
    IsLeast {N : ℕ | certifies53Dyadic .B2 N = true} 318 := by
  refine ⟨certifies53Dyadic_B2_318, fun N hN => ?_⟩
  by_contra hlt
  have hle : N ≤ 317 := by omega
  have hfalse := certifies53Dyadic_false_of_range (mode := .B2) (M := 317) (by omega)
    certifies53Dyadic_B2_317 (fun k hk1 hk2 h _ => by
      apply b2_termSuper_of_radOk (by omega)
      by_cases h1 : k < 86
      · exact b2RadRange_spec 77 9 b2_rad_9_85 k hk1 (by omega)
      · by_cases h2 : k < 163
        · exact b2RadRange_spec 77 86 b2_rad_86_162 k (by omega) (by omega)
        · by_cases h3 : k < 240
          · exact b2RadRange_spec 77 163 b2_rad_163_239 k (by omega) (by omega)
          · exact b2RadRange_spec 77 240 b2_rad_240_316 k (by omega) (by omega))
    N hle
  rw [show certifies53Dyadic .B2 N = true from hN] at hfalse
  cases hfalse

/-- `h`-independent discriminant check certifying the 1-step `B_3` terminal supermartingale
inequality across all `h ≤ N` simultaneously. -/
def b3RadOk (N : ℕ) : Bool :=
  let r0 := safeFloorSqrt (27 * N ^ 3 * dyadicQ ^ 2)
  let r1 := safeFloorSqrt (27 * (N + 1) ^ 3 * dyadicQ ^ 2)
  let dR := r1 - r0
  let lhsB := dyadicK * dyadicQ * (3 * N * dR - 4 * r0)
  let rhsB := 2 * r0 * r1
  let A := 3 * N * (N + 1) * dyadicK * dyadicQ * dR
  let B := 3 * N * (N + 1) * (lhsB - rhsB)
  let C := dyadicK * r0 * r1
  decide (1 ≤ r0 ∧ r0 < r1 ∧ 4 * r0 < 3 * N * dR ∧ rhsB < lhsB ∧ C * C ≤ 4 * A * B)

def b3RadRange : ℕ → ℕ → Bool
  | _, 0 => true
  | N, count + 1 => b3RadOk N && b3RadRange (N + 1) count

lemma b3RadRange_spec :
    ∀ (count N₀ : ℕ), b3RadRange N₀ count = true →
      ∀ N, N₀ ≤ N → N < N₀ + count → b3RadOk N = true := by
  intro count
  induction count with
  | zero => intro N₀ _ N h1 h2; omega
  | succ c ih =>
      intro N₀ hchk N h1 h2
      simp only [b3RadRange, Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact hchk.1
      · exact ih (N₀ + 1) hchk.2 N (by omega) (by omega)

lemma b3_termSuper_of_radOk {N h : ℕ} (hN : 1 ≤ N) (hok : b3RadOk N = true) :
    terminalCand .B3 (N + 1) h + terminalCand .B3 (N + 1) (h + 1) ≤
      2 * terminalCand .B3 N h := by
  unfold b3RadOk at hok
  dsimp only at hok
  simp only [decide_eq_true_eq] at hok
  rcases hok with ⟨hr0_pos, hr_lt, h4r0, hrhsB, hdisc⟩
  set r0 := safeFloorSqrt (27 * N ^ 3 * dyadicQ ^ 2)
  set r1 := safeFloorSqrt (27 * (N + 1) ^ 3 * dyadicQ ^ 2)
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hr0_r : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast (by omega : 0 < r0)
  have hr1_r : (0 : ℝ) < (r1 : ℝ) := by exact_mod_cast (by omega : 0 < r1)
  have hr_sub : ((r1 - r0 : ℕ) : ℝ) = (r1 : ℝ) - (r0 : ℝ) := Nat.cast_sub (le_of_lt hr_lt)
  have h3N_sub : ((3 * N * (r1 - r0) - 4 * r0 : ℕ) : ℝ) =
      3 * (N : ℝ) * ((r1 : ℝ) - (r0 : ℝ)) - 4 * (r0 : ℝ) := by
    rw [Nat.cast_sub (le_of_lt h4r0)]; push_cast [hr_sub]; ring
  have hB_sub : ((dyadicK * dyadicQ * (3 * N * (r1 - r0) - 4 * r0) - 2 * r0 * r1 : ℕ) : ℝ) =
      (dyadicK : ℝ) * (dyadicQ : ℝ) * (3 * (N : ℝ) * ((r1 : ℝ) - (r0 : ℝ)) - 4 * (r0 : ℝ)) -
        2 * (r0 : ℝ) * (r1 : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hrhsB)]; push_cast [h3N_sub]; ring
  let A_r : ℝ := 3 * (N : ℝ) * ((N : ℝ) + 1) * (dyadicK : ℝ) * (dyadicQ : ℝ) * ((r1 : ℝ) - (r0 : ℝ))
  let B_r : ℝ := 3 * (N : ℝ) * ((N : ℝ) + 1) *
    ((dyadicK : ℝ) * (dyadicQ : ℝ) * (3 * (N : ℝ) * ((r1 : ℝ) - (r0 : ℝ)) - 4 * (r0 : ℝ)) -
      2 * (r0 : ℝ) * (r1 : ℝ))
  let C_r : ℝ := (dyadicK : ℝ) * (r0 : ℝ) * (r1 : ℝ)
  have hA_pos : 0 < A_r := by
    dsimp only [A_r]
    have hdR_pos : 0 < (r1 : ℝ) - (r0 : ℝ) := by
      have : (r0 : ℝ) < (r1 : ℝ) := by exact_mod_cast hr_lt
      linarith
    have hK_pos : (0 : ℝ) < (dyadicK : ℝ) := by unfold dyadicK; positivity
    have hQ_pos : (0 : ℝ) < (dyadicQ : ℝ) := by unfold dyadicQ; positivity
    positivity
  have hdisc_r : C_r ^ 2 ≤ 4 * A_r * B_r := by
    have hcast :
        (((dyadicK * r0 * r1) * (dyadicK * r0 * r1) : ℕ) : ℝ) ≤
          ((4 * (3 * N * (N + 1) * dyadicK * dyadicQ * (r1 - r0)) *
            (3 * N * (N + 1) * (dyadicK * dyadicQ * (3 * N * (r1 - r0) - 4 * r0) - 2 * r0 * r1)) : ℕ) : ℝ) := by
      exact_mod_cast hdisc
    push_cast at hcast
    rw [hB_sub, hr_sub] at hcast
    dsimp only [A_r, B_r, C_r]
    rw [sq]
    exact hcast
  let s : ℝ := 2 * (h : ℝ) - (N : ℝ)
  let w : ℕ := (if N ≤ 2 * h then 2 * h - N else N - 2 * h) ^ 2
  let w0 : ℕ := (if N + 1 ≤ 2 * h then 2 * h - (N + 1) else (N + 1) - 2 * h) ^ 2
  let w1 : ℕ := (if N + 1 ≤ 2 * (h + 1) then 2 * (h + 1) - (N + 1) else (N + 1) - 2 * (h + 1)) ^ 2
  have hw_r : (w : ℝ) = s ^ 2 := abs_sq_nat_eq_real N h
  have hw0_r : (w0 : ℝ) = (s - 1) ^ 2 := by
    have := abs_sq_nat_eq_real (N + 1) h; dsimp only [w0, s]; push_cast at this ⊢; linarith
  have hw1_r : (w1 : ℝ) = (s + 1) ^ 2 := by
    have := abs_sq_nat_eq_real (N + 1) (h + 1); dsimp only [w1, s]; push_cast at this ⊢; linarith
  have hc_lo :
      (dyadicK : ℝ) * (2 * (r0 : ℝ) * ((h : ℝ) + (N : ℝ)) +
          3 * (N : ℝ) * (dyadicQ : ℝ) * ((w : ℝ) + 3 * (N : ℝ))) /
        (6 * (N : ℝ) * (r0 : ℝ)) ≤ (terminalCand .B3 N h : ℝ) := by
    unfold terminalCand; dsimp only
    have h := div_le_natCeilDiv
      (a := dyadicK * (2 * r0 * (h + N) + 3 * N * dyadicQ * (w + 3 * N)))
      (d := 6 * N * r0) (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 6) (by omega : 0 < N)) (by omega : 0 < r0))
    push_cast at h; exact h
  have hc0_hi :
      (terminalCand .B3 (N + 1) h : ℝ) <
        (dyadicK : ℝ) * (2 * (r1 : ℝ) * ((h : ℝ) + ((N : ℝ) + 1)) +
            3 * ((N : ℝ) + 1) * (dyadicQ : ℝ) * ((w0 : ℝ) + 3 * ((N : ℝ) + 1))) /
          (6 * ((N : ℝ) + 1) * (r1 : ℝ)) + 1 := by
    unfold terminalCand; dsimp only
    have h := natCeilDiv_lt_div_add_one
      (a := dyadicK * (2 * r1 * (h + (N + 1)) + 3 * (N + 1) * dyadicQ * (w0 + 3 * (N + 1))))
      (d := 6 * (N + 1) * r1) (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 6) (Nat.succ_pos N)) (by omega : 0 < r1))
    push_cast at h; exact h
  have hc1_hi :
      (terminalCand .B3 (N + 1) (h + 1) : ℝ) <
        (dyadicK : ℝ) * (2 * (r1 : ℝ) * (((h : ℝ) + 1) + ((N : ℝ) + 1)) +
            3 * ((N : ℝ) + 1) * (dyadicQ : ℝ) * ((w1 : ℝ) + 3 * ((N : ℝ) + 1))) /
          (6 * ((N : ℝ) + 1) * (r1 : ℝ)) + 1 := by
    unfold terminalCand; dsimp only
    have h := natCeilDiv_lt_div_add_one
      (a := dyadicK * (2 * r1 * ((h + 1) + (N + 1)) + 3 * (N + 1) * dyadicQ * (w1 + 3 * (N + 1))))
      (d := 6 * (N + 1) * r1) (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 6) (Nat.succ_pos N)) (by omega : 0 < r1))
    push_cast at h; exact h
  have hdiff_eq :
      2 * ((dyadicK : ℝ) * (2 * (r0 : ℝ) * ((h : ℝ) + (N : ℝ)) +
          3 * (N : ℝ) * (dyadicQ : ℝ) * ((w : ℝ) + 3 * (N : ℝ))) /
        (6 * (N : ℝ) * (r0 : ℝ))) -
        ((dyadicK : ℝ) * (2 * (r1 : ℝ) * ((h : ℝ) + ((N : ℝ) + 1)) +
            3 * ((N : ℝ) + 1) * (dyadicQ : ℝ) * ((w0 : ℝ) + 3 * ((N : ℝ) + 1))) /
          (6 * ((N : ℝ) + 1) * (r1 : ℝ)) + 1) -
        ((dyadicK : ℝ) * (2 * (r1 : ℝ) * (((h : ℝ) + 1) + ((N : ℝ) + 1)) +
            3 * ((N : ℝ) + 1) * (dyadicQ : ℝ) * ((w1 : ℝ) + 3 * ((N : ℝ) + 1))) /
          (6 * ((N : ℝ) + 1) * (r1 : ℝ)) + 1) =
        (A_r * s ^ 2 + C_r * s + B_r) / (3 * (N : ℝ) * ((N : ℝ) + 1) * (r0 : ℝ) * (r1 : ℝ)) := by
    have halg : ∀ (K Q n x y t : ℝ), 0 < n → 0 < x → 0 < y →
        2 * (K * (2 * x * (t + n) + 3 * n * Q * ((2 * t - n) ^ 2 + 3 * n)) / (6 * n * x)) -
          (K * (2 * y * (t + (n + 1)) + 3 * (n + 1) * Q * ((2 * t - n - 1) ^ 2 + 3 * (n + 1))) /
            (6 * (n + 1) * y) + 1) -
          (K * (2 * y * (t + 1 + (n + 1)) + 3 * (n + 1) * Q * ((2 * t - n + 1) ^ 2 + 3 * (n + 1))) /
            (6 * (n + 1) * y) + 1) =
          (3 * n * (n + 1) * K * Q * (y - x) * (2 * t - n) ^ 2 +
            K * x * y * (2 * t - n) +
            3 * n * (n + 1) * (K * Q * (3 * n * (y - x) - 4 * x) - 2 * x * y)) /
          (3 * n * (n + 1) * x * y) := by
      intro K Q n x y t hn hx hy
      field_simp
      ring
    rw [hw0_r, hw1_r, hw_r]
    exact halg (dyadicK : ℝ) (dyadicQ : ℝ) (N : ℝ) (r0 : ℝ) (r1 : ℝ) (h : ℝ) hN_r hr0_r hr1_r
  have hquad_nn : 0 ≤ A_r * s ^ 2 + C_r * s + B_r := by
    have h4 : 0 ≤ 4 * A_r * (A_r * s ^ 2 + C_r * s + B_r) := by
      have hsq : 4 * A_r * (A_r * s ^ 2 + C_r * s + B_r) =
          (2 * A_r * s + C_r) ^ 2 + (4 * A_r * B_r - C_r ^ 2) := by ring
      rw [hsq]
      exact add_nonneg (sq_nonneg _) (sub_nonneg.mpr hdisc_r)
    by_contra hneg
    push_neg at hneg
    have hlt : 4 * A_r * (A_r * s ^ 2 + C_r * s + B_r) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by norm_num) hA_pos) hneg
    exact not_lt_of_ge h4 hlt
  have hdiff_nn :
      0 ≤ (A_r * s ^ 2 + C_r * s + B_r) / (3 * (N : ℝ) * ((N : ℝ) + 1) * (r0 : ℝ) * (r1 : ℝ)) :=
    div_nonneg hquad_nn (by positivity)
  have hlt_real :
      ((terminalCand .B3 (N + 1) h + terminalCand .B3 (N + 1) (h + 1) : ℕ) : ℝ) <
        ((2 * terminalCand .B3 N h : ℕ) : ℝ) := by
    push_cast
    linarith only [hc_lo, hc0_hi, hc1_hi, hdiff_eq, hdiff_nn]
  have hlt_nat :
      terminalCand .B3 (N + 1) h + terminalCand .B3 (N + 1) (h + 1) <
        2 * terminalCand .B3 N h := by exact_mod_cast hlt_real
  omega

theorem b3_rad_9_70 : b3RadRange 9 62 = true := by decide +kernel
theorem b3_rad_71_132 : b3RadRange 71 62 = true := by decide +kernel

/-- Exact minimal certifying dyadic horizon for `B_3`: `N_min = 134`. -/
theorem certifies53Dyadic_B3_isLeast :
    IsLeast {N : ℕ | certifies53Dyadic .B3 N = true} 134 := by
  refine ⟨certifies53Dyadic_B3_134, fun N hN => ?_⟩
  by_contra hlt
  have hle : N ≤ 133 := by omega
  have hfalse := certifies53Dyadic_false_of_range (mode := .B3) (M := 133) (by omega)
    certifies53Dyadic_B3_133 (fun k hk1 hk2 h _ => by
      apply b3_termSuper_of_radOk (by omega)
      by_cases h1 : k < 71
      · exact b3RadRange_spec 62 9 b3_rad_9_70 k hk1 (by omega)
      · exact b3RadRange_spec 62 71 b3_rad_71_132 k (by omega) (by omega))
    N hle
  rw [show certifies53Dyadic .B3 N = true from hN] at hfalse
  cases hfalse

end ChowRobbins
