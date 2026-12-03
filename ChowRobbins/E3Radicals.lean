/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChowRobbins.Defs
public import ChowRobbins.E3RadicalsCore
public import ChowRobbins.SupermartingaleSOS
public import ChowRobbins.CatalanAndWallisToss
public import ChowRobbins.CrossingBarrierAndElton
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Tactic

/-!
# Pure-Kernel Radical Sum (`∑_{k=1}^{2500} √k`), 14-Digit Dalzell `π`, 12-Digit Shepp Root, & Euler–Maclaurin Bridge

Bridges the zero-Mathlib `10^35`-scale square-root block witnesses in `ChowRobbins.E3RadicalsCore`
into exact real inequalities (`sum_sqrt_Icc_2500_bounds`), proves a 14-digit in-kernel enclosure
of `Real.pi` via the degree-40 Dalzell integral (`pi_enclosure_14d`), proves the strict 12-digit
root enclosure of Shepp's transcendental equation (`shepp_root_enclosure_12d`), and proves the
conditional Euler–Maclaurin arithmetic bridge (`e3_zeta_and_c1_enclosure_of_euler_maclaurin`,
`e3_elton_n8_of_shepp_root_and_euler_maclaurin`) alongside the unconditional `riemannZeta (-1/2)`
theorem in `ChowRobbins.E3ZetaUnconditional` (`sources/claims.md`). Generated and checked by AI systems.
-/

@[expose] public section

namespace ChowRobbins

/-! ## 1. Pure-Kernel `10^35`-Scale Bounds on `∑_{k=1}^{2500} √k` -/

lemma sum_range_succ_front (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), f i = f 0 + ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

lemma sum_Icc_one_eq_sum_range (N : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ i ∈ Finset.range N, f (1 + i) := by
  induction N with
  | zero => simp
  | succ n ih =>
      have hmem : n + 1 ∉ Finset.Icc 1 n := by simp
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert hmem, ih, Finset.sum_range_succ, add_comm, Nat.add_comm 1 n]

lemma sum_sqrt_of_e3TestRoots (rs : List ℕ) (k : ℕ) (h : e3TestRoots rs k = true) :
    ((e3LowerSum rs : ℕ) : ℝ) ≤
      (e3Unit : ℝ) * ∑ i ∈ Finset.range rs.length, Real.sqrt (((k + i : ℕ) : ℝ)) ∧
    (e3Unit : ℝ) * ∑ i ∈ Finset.range rs.length, Real.sqrt (((k + i : ℕ) : ℝ)) ≤
      ((e3UpperSum rs k : ℕ) : ℝ) := by
  induction rs generalizing k with
  | nil =>
      simp [e3LowerSum, e3UpperSum]
  | cons r rs ih =>
      simp only [e3TestRoots, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases ih (k + 1) h.2 with ⟨ihLo, ihHi⟩
      have hu_nn : (0 : ℝ) ≤ (e3Unit : ℝ) := Nat.cast_nonneg _
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
      have hrt_nn : (0 : ℝ) ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
      have hr_le : (r : ℝ) ≤ (e3Unit : ℝ) * Real.sqrt (k : ℝ) := by
        have hsq : (r : ℝ) ^ 2 ≤ ((e3Unit : ℝ) * Real.sqrt (k : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hk_nn]
          have hcast : ((r * r : ℕ) : ℝ) ≤ ((k * e3Unit * e3Unit : ℕ) : ℝ) := by
            exact_mod_cast h.1.1
          push_cast at hcast
          linarith
        nlinarith [mul_nonneg hu_nn hrt_nn]
      have hr_ge : (e3Unit : ℝ) * Real.sqrt (k : ℝ) ≤
          ((if r * r == k * e3Unit * e3Unit then r else r + 1 : ℕ) : ℝ) := by
        by_cases hbeq : (r * r == k * e3Unit * e3Unit) = true
        · have heq : r * r = k * e3Unit * e3Unit := by simpa using hbeq
          rw [if_pos hbeq]
          have hsq : ((e3Unit : ℝ) * Real.sqrt (k : ℝ)) ^ 2 = (r : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hk_nn]
            have hcast : ((r * r : ℕ) : ℝ) = ((k * e3Unit * e3Unit : ℕ) : ℝ) := by
              exact_mod_cast heq
            have hl : (e3Unit : ℝ) ^ 2 * (k : ℝ) = ((k * e3Unit * e3Unit : ℕ) : ℝ) := by
              push_cast; ring
            have hr : (r : ℝ) ^ 2 = ((r * r : ℕ) : ℝ) := by push_cast; ring
            rw [hl, hr, hcast]
          nlinarith only [hsq, hr_nn, mul_nonneg hu_nn hrt_nn]
        · rw [if_neg hbeq]
          have hsq : ((e3Unit : ℝ) * Real.sqrt (k : ℝ)) ^ 2 ≤ (((r + 1 : ℕ) : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hk_nn]
            have hcast : ((k * e3Unit * e3Unit : ℕ) : ℝ) ≤ (((r + 1) * (r + 1) : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_of_lt h.1.2
            have hl : (e3Unit : ℝ) ^ 2 * (k : ℝ) = ((k * e3Unit * e3Unit : ℕ) : ℝ) := by
              push_cast; ring
            have hr : (((r + 1 : ℕ) : ℝ)) ^ 2 = (((r + 1) * (r + 1) : ℕ) : ℝ) := by
              push_cast; ring
            rw [hl, hr]
            exact hcast
          have hr1_nn : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith only [hsq, hr1_nn, mul_nonneg hu_nn hrt_nn]
      have htail_eq :
          ∑ i ∈ Finset.range rs.length, Real.sqrt (((k + (i + 1) : ℕ) : ℝ)) =
            ∑ i ∈ Finset.range rs.length, Real.sqrt (((k + 1 + i : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show k + (i + 1) = k + 1 + i by omega]
      rw [List.length_cons, sum_range_succ_front, Nat.add_zero, htail_eq, mul_add]
      change ((r + e3LowerSum rs : ℕ) : ℝ) ≤ _ ∧
        _ ≤ (((if r * r == k * e3Unit * e3Unit then r else r + 1) + e3UpperSum rs (k + 1) : ℕ) : ℝ)
      rw [Nat.cast_add r (e3LowerSum rs),
          Nat.cast_add (if r * r == k * e3Unit * e3Unit then r else r + 1) (e3UpperSum rs (k + 1))]
      exact ⟨by linarith only [hr_le, ihLo], by linarith only [hr_ge, ihHi]⟩

lemma e3_accum_step {m accLo accHi blkLo blkHi : ℕ} {rs : List ℕ}
    (hprev : ((accLo : ℕ) : ℝ) ≤
        (e3Unit : ℝ) * ∑ i ∈ Finset.range m, Real.sqrt (((1 + i : ℕ) : ℝ)) ∧
      (e3Unit : ℝ) * ∑ i ∈ Finset.range m, Real.sqrt (((1 + i : ℕ) : ℝ)) ≤
        ((accHi : ℕ) : ℝ))
    (hblk : e3TestRoots rs (m + 1) = true ∧ rs.length = 50 ∧
      e3LowerSum rs = blkLo ∧ e3UpperSum rs (m + 1) = blkHi) :
    (((accLo + blkLo : ℕ) : ℝ) ≤
        (e3Unit : ℝ) * ∑ i ∈ Finset.range (m + 50), Real.sqrt (((1 + i : ℕ) : ℝ))) ∧
      ((e3Unit : ℝ) * ∑ i ∈ Finset.range (m + 50), Real.sqrt (((1 + i : ℕ) : ℝ)) ≤
        ((accHi + blkHi : ℕ) : ℝ)) := by
  have hsub := sum_sqrt_of_e3TestRoots rs (m + 1) hblk.1
  rw [hblk.2.1, hblk.2.2.1, hblk.2.2.2] at hsub
  rw [Finset.sum_range_add, mul_add]
  have hcongr :
      ∑ i ∈ Finset.range 50, Real.sqrt (((1 + (m + i) : ℕ) : ℝ)) =
        ∑ i ∈ Finset.range 50, Real.sqrt (((m + 1 + i : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show 1 + (m + i) = m + 1 + i by omega]
  rw [hcongr]
  rw [Nat.cast_add accLo blkLo, Nat.cast_add accHi blkHi]
  exact ⟨by linarith only [hprev.1, hsub.1], by linarith only [hprev.2, hsub.2]⟩

/-- Pure-kernel `10^35`-scale enclosure of `∑_{k=1}^{2500} √k` certified from the 50 blocks of
50 exact integer square-root witnesses in `ChowRobbins.E3RadicalsCore`. -/
theorem sum_sqrt_Icc_2500_bounds :
    (8335812628044168764543403824882465849525 : ℝ) / (10 : ℝ) ^ 35 ≤
      ∑ k ∈ Finset.Icc (1 : ℕ) 2500, Real.sqrt (k : ℝ) ∧
    ∑ k ∈ Finset.Icc (1 : ℕ) 2500, Real.sqrt (k : ℝ) ≤
      (8335812628044168764543403824882465851975 : ℝ) / (10 : ℝ) ^ 35 := by
  have h0 : ((0 : ℕ) : ℝ) ≤
      (e3Unit : ℝ) * ∑ i ∈ Finset.range 0, Real.sqrt (((1 + i : ℕ) : ℝ)) ∧
    (e3Unit : ℝ) * ∑ i ∈ Finset.range 0, Real.sqrt (((1 + i : ℕ) : ℝ)) ≤
      ((0 : ℕ) : ℝ) := by simp
  have h1 := e3_accum_step h0 e3RadicalBlock0
  have h2 := e3_accum_step h1 e3RadicalBlock1
  have h3 := e3_accum_step h2 e3RadicalBlock2
  have h4 := e3_accum_step h3 e3RadicalBlock3
  have h5 := e3_accum_step h4 e3RadicalBlock4
  have h6 := e3_accum_step h5 e3RadicalBlock5
  have h7 := e3_accum_step h6 e3RadicalBlock6
  have h8 := e3_accum_step h7 e3RadicalBlock7
  have h9 := e3_accum_step h8 e3RadicalBlock8
  have h10 := e3_accum_step h9 e3RadicalBlock9
  have h11 := e3_accum_step h10 e3RadicalBlock10
  have h12 := e3_accum_step h11 e3RadicalBlock11
  have h13 := e3_accum_step h12 e3RadicalBlock12
  have h14 := e3_accum_step h13 e3RadicalBlock13
  have h15 := e3_accum_step h14 e3RadicalBlock14
  have h16 := e3_accum_step h15 e3RadicalBlock15
  have h17 := e3_accum_step h16 e3RadicalBlock16
  have h18 := e3_accum_step h17 e3RadicalBlock17
  have h19 := e3_accum_step h18 e3RadicalBlock18
  have h20 := e3_accum_step h19 e3RadicalBlock19
  have h21 := e3_accum_step h20 e3RadicalBlock20
  have h22 := e3_accum_step h21 e3RadicalBlock21
  have h23 := e3_accum_step h22 e3RadicalBlock22
  have h24 := e3_accum_step h23 e3RadicalBlock23
  have h25 := e3_accum_step h24 e3RadicalBlock24
  have h26 := e3_accum_step h25 e3RadicalBlock25
  have h27 := e3_accum_step h26 e3RadicalBlock26
  have h28 := e3_accum_step h27 e3RadicalBlock27
  have h29 := e3_accum_step h28 e3RadicalBlock28
  have h30 := e3_accum_step h29 e3RadicalBlock29
  have h31 := e3_accum_step h30 e3RadicalBlock30
  have h32 := e3_accum_step h31 e3RadicalBlock31
  have h33 := e3_accum_step h32 e3RadicalBlock32
  have h34 := e3_accum_step h33 e3RadicalBlock33
  have h35 := e3_accum_step h34 e3RadicalBlock34
  have h36 := e3_accum_step h35 e3RadicalBlock35
  have h37 := e3_accum_step h36 e3RadicalBlock36
  have h38 := e3_accum_step h37 e3RadicalBlock37
  have h39 := e3_accum_step h38 e3RadicalBlock38
  have h40 := e3_accum_step h39 e3RadicalBlock39
  have h41 := e3_accum_step h40 e3RadicalBlock40
  have h42 := e3_accum_step h41 e3RadicalBlock41
  have h43 := e3_accum_step h42 e3RadicalBlock42
  have h44 := e3_accum_step h43 e3RadicalBlock43
  have h45 := e3_accum_step h44 e3RadicalBlock44
  have h46 := e3_accum_step h45 e3RadicalBlock45
  have h47 := e3_accum_step h46 e3RadicalBlock46
  have h48 := e3_accum_step h47 e3RadicalBlock47
  have h49 := e3_accum_step h48 e3RadicalBlock48
  have h50 := e3_accum_step h49 e3RadicalBlock49
  rw [e3TotalLo, e3TotalHi] at h50
  have hsum : ∑ k ∈ Finset.Icc (1 : ℕ) 2500, Real.sqrt (k : ℝ) =
      ∑ i ∈ Finset.range 2500, Real.sqrt (((1 + i : ℕ) : ℝ)) :=
    sum_Icc_one_eq_sum_range 2500 (fun k => Real.sqrt (k : ℝ))
  have hunit : (e3Unit : ℝ) = (10 : ℝ) ^ 35 := by norm_num [e3Unit]
  have hpos : (0 : ℝ) < (10 : ℝ) ^ 35 := by positivity
  rw [hsum]
  rw [hunit] at h50
  have h50_lo := h50.1
  have h50_hi := h50.2
  rw [Nat.cast_ofNat] at h50_lo h50_hi
  constructor
  · rw [div_le_iff₀ hpos, mul_comm]
    exact h50_lo
  · rw [le_div_iff₀ hpos, mul_comm]
    exact h50_hi

/-! ## 2. Pure-Kernel 14-Digit Enclosure of `Real.pi` via Dalzell's `k = 5` Integral -/

def zpolyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => zpolyMul p (zpolyPow p n)

lemma zpolyEval_pow (p : List ℤ) (n : ℕ) (x : ℝ) :
    zpolyEval (zpolyPow p n) x = (zpolyEval p x) ^ n := by
  induction n with
  | zero => simp [zpolyPow, zpolyEval]
  | succ n ih => simp [zpolyPow, zpolyEval_mul, ih, pow_succ']

noncomputable def zpolyAntiDeriv : List ℤ → ℕ → ℝ → ℝ
  | [], _, _ => 0
  | c :: cs, k, x => (c : ℝ) * x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) + zpolyAntiDeriv cs (k + 1) x

lemma hasDerivAt_zpolyAntiDeriv (p : List ℤ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => zpolyAntiDeriv p k t) (x ^ k * zpolyEval p x) x := by
  induction p generalizing k with
  | nil =>
      simp only [zpolyAntiDeriv, zpolyEval, mul_zero]
      exact hasDerivAt_const x (0 : ℝ)
  | cons c cs ih =>
      have h1 : HasDerivAt (fun t : ℝ => (c : ℝ) * t ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
          ((c : ℝ) * x ^ k) x := by
        have hp := ((hasDerivAt_pow (k + 1) x).const_mul (c : ℝ)).div_const ((k + 1 : ℕ) : ℝ)
        convert hp using 1
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel]
        have hrew : (c : ℝ) * (((k + 1 : ℕ) : ℝ) * x ^ k) / ((k + 1 : ℕ) : ℝ) =
            (((k + 1 : ℕ) : ℝ) * ((c : ℝ) * x ^ k)) / ((k + 1 : ℕ) : ℝ) := by ring
        rw [hrew, mul_div_cancel_left₀ _ hk1]
      have h2 := ih (k + 1)
      have hder :
          (c : ℝ) * x ^ k + x ^ (k + 1) * zpolyEval cs x = x ^ k * zpolyEval (c :: cs) x := by
        change (c : ℝ) * x ^ k + x ^ (k + 1) * zpolyEval cs x =
          x ^ k * ((c : ℝ) + x * zpolyEval cs x)
        rw [pow_succ]
        ring
      rw [← hder]
      exact h1.fun_add h2

lemma zpolyAntiDeriv_zero (p : List ℤ) (k : ℕ) :
    zpolyAntiDeriv p k 0 = 0 := by
  induction p generalizing k with
  | nil => rfl
  | cons c cs ih =>
      simp [zpolyAntiDeriv, zero_pow (Nat.succ_ne_zero k), ih]

def zpolyAntiDerivScaled (D : ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: cs, k => c * (D / ((k + 1 : ℕ) : ℤ)) + zpolyAntiDerivScaled D cs (k + 1)

def zpolyAllDiv (D : ℤ) : List ℤ → ℕ → Bool
  | [], _ => true
  | _ :: cs, k =>
      decide (((k + 1 : ℕ) : ℤ) * (D / ((k + 1 : ℕ) : ℤ)) = D) && zpolyAllDiv D cs (k + 1)

lemma zpolyAntiDeriv_one_scaled (D : ℤ) (p : List ℤ) (k : ℕ)
    (hdiv : zpolyAllDiv D p k = true) :
    (D : ℝ) * zpolyAntiDeriv p k 1 = (zpolyAntiDerivScaled D p k : ℝ) := by
  induction p generalizing k with
  | nil => simp [zpolyAntiDeriv, zpolyAntiDerivScaled]
  | cons c cs ih =>
      simp only [zpolyAllDiv, Bool.and_eq_true, decide_eq_true_eq] at hdiv
      simp only [zpolyAntiDeriv, zpolyAntiDerivScaled, one_pow, mul_one, mul_add,
        ih (k + 1) hdiv.2, Int.cast_add]
      have hmul_r : ((k + 1 : ℕ) : ℝ) * ((D / ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = (D : ℝ) := by
        exact_mod_cast hdiv.1
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      congr 1
      have hterm : (D : ℝ) * ((c : ℝ) / ((k + 1 : ℕ) : ℝ)) =
          (c : ℝ) * ((D / ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
        rw [← hmul_r]
        have hdiv' : ((k + 1 : ℕ) : ℝ) * ((c : ℝ) / ((k + 1 : ℕ) : ℝ)) = (c : ℝ) :=
          mul_div_cancel₀ (c : ℝ) hk1
        calc
          (((k + 1 : ℕ) : ℝ) * ((D / ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ)) *
              ((c : ℝ) / ((k + 1 : ℕ) : ℝ))
              = ((D / ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) *
                  (((k + 1 : ℕ) : ℝ) * ((c : ℝ) / ((k + 1 : ℕ) : ℝ))) := by ring
          _ = ((D / ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (c : ℝ) := by rw [hdiv']
          _ = (c : ℝ) * ((D / ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by ring
      rw [Int.cast_mul, hterm]

def piDalzellDen : ℤ := 5342931457063200

def piDalzellQ5 : List ℤ :=
  [1024, 0, -1024, 0, 1024, 0, -1024, 0, 1024, 0, -1024, 0, 1024, 0, -1024, 0,
   1024, 0, -1024, 0, 1025, -20, -835, -1120, 5680, -14384, 33080, -63136, 92890,
   -104824, 91866, -63136, 34104, -14384, 4656, -1120, 189, -20, 1]

lemma piDalzell_poly_eq :
    zpolySub (zpolyMul [1, 0, 1] piDalzellQ5) [1024] =
      zpolyMul (zpolyPow [0, 1] 20) (zpolyPow [1, -1] 20) := by
  decide +kernel

lemma piDalzell_div_ok :
    zpolyAllDiv piDalzellDen piDalzellQ5 0 = true := by
  decide +kernel

lemma piDalzell_sum_eq :
    zpolyAntiDerivScaled piDalzellDen piDalzellQ5 0 = 4297040438820751840 := by
  decide +kernel

/-- Pure-kernel 14-digit enclosure `3.14159265358979 ≤ Real.pi ≤ 3.14159265358980`
via Dalzell's degree-40 rational integral `0 ≤ ∫_0^1 x^20 (1 - x)^20 / (1 + x^2) dx ≤ 2^(-40)`. -/
theorem pi_enclosure_14d :
    (314159265358979 : ℝ) / (10 : ℝ) ^ 14 ≤ Real.pi ∧
    Real.pi ≤ (314159265358980 : ℝ) / (10 : ℝ) ^ 14 := by
  let g : ℝ → ℝ := fun x => x ^ 20 * (1 - x) ^ 20 / (1 + x ^ 2)
  let F : ℝ → ℝ := fun x => zpolyAntiDeriv piDalzellQ5 0 x - 1024 * Real.arctan x
  have hident : ∀ x : ℝ, (1 + x ^ 2) * zpolyEval piDalzellQ5 x - 1024 = x ^ 20 * (1 - x) ^ 20 := by
    intro x
    have h := congrArg (fun p => zpolyEval p x) piDalzell_poly_eq
    rw [zpolyEval_sub, zpolyEval_mul, zpolyEval_mul, zpolyEval_pow, zpolyEval_pow] at h
    have h1 : zpolyEval [1, 0, 1] x = 1 + x ^ 2 := by simp [zpolyEval]; ring
    have h2 : zpolyEval [1024] x = 1024 := by simp [zpolyEval]
    have h3 : zpolyEval [0, 1] x = x := by simp [zpolyEval]
    have h4 : zpolyEval [1, -1] x = 1 - x := by simp [zpolyEval]; ring
    rw [h1, h2, h3, h4] at h
    exact h
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (g x) x := by
    intro x _
    have h1 := hasDerivAt_zpolyAntiDeriv piDalzellQ5 0 x
    simp only [pow_zero, one_mul] at h1
    have h2 : HasDerivAt (fun t : ℝ => 1024 * Real.arctan t) (1024 * (1 / (1 + x ^ 2))) x :=
      (Real.hasDerivAt_arctan x).const_mul 1024
    convert h1.fun_sub h2 using 1
    dsimp only [g]
    rw [← hident x, sub_div, mul_div_cancel_left₀ _ (by positivity : (1 + x ^ 2 : ℝ) ≠ 0)]
    ring
  have hcont : Continuous g :=
    Continuous.div (by fun_prop) (by fun_prop) (fun x => ne_of_gt (by positivity : (0 : ℝ) < 1 + x ^ 2))
  have hint : (∫ x in (0 : ℝ)..1, g x) = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hatan1 : Real.arctan 1 = Real.pi / 4 := by
    rw [← Real.tan_pi_div_four]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hQ1 : zpolyAntiDeriv piDalzellQ5 0 1 =
      (4297040438820751840 : ℝ) / (5342931457063200 : ℝ) := by
    have hsc := zpolyAntiDeriv_one_scaled piDalzellDen piDalzellQ5 0 piDalzell_div_ok
    rw [piDalzell_sum_eq, Int.cast_ofNat] at hsc
    have hD_val : (piDalzellDen : ℝ) = (5342931457063200 : ℝ) := by norm_num [piDalzellDen]
    rw [hD_val] at hsc
    rw [eq_div_iff (by norm_num : (5342931457063200 : ℝ) ≠ 0), mul_comm]
    exact hsc
  have hval : (∫ x in (0 : ℝ)..1, g x) =
      (4297040438820751840 : ℝ) / (5342931457063200 : ℝ) - 256 * Real.pi := by
    rw [hint]
    dsimp only [F]
    rw [zpolyAntiDeriv_zero, Real.arctan_zero, hatan1, hQ1]
    ring
  have hlo : 0 ≤ ∫ x in (0 : ℝ)..1, g x := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun x hx => ?_
    dsimp only [g]
    exact div_nonneg (mul_nonneg (pow_nonneg hx.1 20) (pow_nonneg (by linarith [hx.2]) 20))
      (by positivity)
  have hhi : (∫ x in (0 : ℝ)..1, g x) ≤ 1 / (2 : ℝ) ^ 40 := by
    have hconst : (∫ _ in (0 : ℝ)..1, (1 / (2 : ℝ) ^ 40)) = 1 / (2 : ℝ) ^ 40 := by simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) fun x hx => ?_
    dsimp only [g]
    have hprod : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have hprod_nn : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
    have hpow : x ^ 20 * (1 - x) ^ 20 ≤ 1 / (2 : ℝ) ^ 40 := by
      have h1 : (x * (1 - x)) ^ 20 ≤ (1 / 4 : ℝ) ^ 20 := pow_le_pow_left₀ hprod_nn hprod 20
      rw [mul_pow] at h1
      have h2 : (1 / 4 : ℝ) ^ 20 = 1 / (2 : ℝ) ^ 40 := by norm_num
      linarith
    have hden1 : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    exact le_trans (div_le_self (mul_nonneg (pow_nonneg hx.1 20) (pow_nonneg (by linarith [hx.2]) 20)) hden1) hpow
  rw [hval] at hlo hhi
  have hnum_lo : (314159265358979 : ℝ) / (10 : ℝ) ^ 14 ≤
      ((4297040438820751840 : ℝ) / (5342931457063200 : ℝ) - 1 / (2 : ℝ) ^ 40) / 256 := by
    norm_num
  have hnum_hi : ((4297040438820751840 : ℝ) / (5342931457063200 : ℝ)) / 256 ≤
      (314159265358980 : ℝ) / (10 : ℝ) ^ 14 := by
    norm_num
  exact ⟨by linarith, by linarith⟩

/-! ## 3. Conditional Euler–Maclaurin Arithmetic Bridge -/

/-- Conditional Euler–Maclaurin arithmetic bridge: combining the 2,500-term in-kernel radical sum
(`sum_sqrt_Icc_2500_bounds`) and 14-digit Dalzell `π` enclosure (`pi_enclosure_14d`) with any real
`z` satisfying the `M = 2500 = 50^2` Euler–Maclaurin remainder inequality and any `α` in
`[0.839923675692, 0.839923675693]` certifies 15-digit bounds on `z`, 12-digit bounds on
`c₁ = (-2 z) √(α / π)`, and `⌈h_Elton(α, c₁, 8)⌉₊ = 6 ≠ h*(8) = 5` (see
`elton_five_ceilings_unconditional_of_shepp_and_zeta` for the unconditional `riemannZeta (-1/2)`
theorem). -/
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
    Nat.ceil (eltonThreeTerm α c₁ 8) = 6 := by
  intro c₁
  rcases sum_sqrt_Icc_2500_bounds with ⟨hs_lo, hs_hi⟩
  rcases pi_enclosure_14d with ⟨hpi_lo, hpi_hi⟩
  have hEM_pair := abs_sub_le_iff.mp hEM
  have hz_num_lo : -(207886224977355 : ℝ) / 10 ^ 15 ≤
      (8335812628044168764543403824882465849525 : ℝ) / (10 : ℝ) ^ 35 -
        (2 * (50 : ℝ) ^ 3 / 3 + 25 + 1 / 1200 - 1 / (1920 * (50 : ℝ) ^ 5)) -
        1 / (9216 * (50 : ℝ) ^ 9) := by norm_num
  have hz_num_hi :
      (8335812628044168764543403824882465851975 : ℝ) / (10 : ℝ) ^ 35 -
        (2 * (50 : ℝ) ^ 3 / 3 + 25 + 1 / 1200 - 1 / (1920 * (50 : ℝ) ^ 5)) +
        1 / (9216 * (50 : ℝ) ^ 9) ≤ -(207886224977354 : ℝ) / 10 ^ 15 := by norm_num
  have hz_lo : -(207886224977355 : ℝ) / 10 ^ 15 ≤ z := by linarith [hEM_pair.2]
  have hz_hi : z ≤ -(207886224977354 : ℝ) / 10 ^ 15 := by linarith [hEM_pair.1]
  have hpi_pos : 0 < Real.pi := by linarith
  have hα_pos : 0 < α := by linarith
  have hneg2z_lo : (415772449954708 : ℝ) / 10 ^ 15 ≤ -2 * z := by linarith
  have hneg2z_hi : -2 * z ≤ (415772449954710 : ℝ) / 10 ^ 15 := by linarith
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
  have hc1_lo : (214981299571 : ℝ) / 10 ^ 12 ≤ c₁ := by
    have hsq_num : ((214981299571 : ℝ) / 10 ^ 12) ^ 2 ≤
        ((415772449954708 : ℝ) / 10 ^ 15) ^ 2 *
          (((839923675692 : ℝ) / 10 ^ 12) / ((314159265358980 : ℝ) / 10 ^ 14)) := by
      norm_num
    have hsq_z : ((415772449954708 : ℝ) / 10 ^ 15) ^ 2 ≤ (-2 * z) ^ 2 := by nlinarith
    have hsq_le : ((214981299571 : ℝ) / 10 ^ 12) ^ 2 ≤ c₁ ^ 2 := by
      rw [hc1_sq]
      exact le_trans hsq_num (mul_le_mul hsq_z hratio_lo (by positivity) (by positivity))
    nlinarith
  have hc1_hi : c₁ ≤ (214981299572 : ℝ) / 10 ^ 12 := by
    have hsq_num :
        ((415772449954710 : ℝ) / 10 ^ 15) ^ 2 *
          (((839923675693 : ℝ) / 10 ^ 12) / ((314159265358979 : ℝ) / 10 ^ 14)) ≤
        ((214981299572 : ℝ) / 10 ^ 12) ^ 2 := by
      norm_num
    have hsq_z : (-2 * z) ^ 2 ≤ ((415772449954710 : ℝ) / 10 ^ 15) ^ 2 := by nlinarith
    have hsq_le : c₁ ^ 2 ≤ ((214981299572 : ℝ) / 10 ^ 12) ^ 2 := by
      rw [hc1_sq]
      exact le_trans (mul_le_mul hsq_z hratio_hi (by positivity) (by positivity)) hsq_num
    nlinarith
  have hceil :=
    (elton_three_term_ceiling_counterexample_n8 hα_lo hα_hi hc1_lo (by linarith)).2.2.1
  exact ⟨⟨hz_lo, hz_hi⟩, ⟨hc1_lo, hc1_hi⟩, hceil⟩

/-! ## 4. Pure-Kernel 12-Digit Root Enclosure for Shepp's Transcendental Equation -/

/-- Auxiliary Mills-ratio factor `A(x) = exp(x^2 / 2) (√(π / 2) + ∫_0^x exp(-t^2 / 2) dt)`. -/
noncomputable def sheppA (x : ℝ) : ℝ :=
  Real.exp (x ^ 2 / 2) * (Real.sqrt (Real.pi / 2) + ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2 / 2)))

lemma sheppFn_eq_mul_sheppA (x : ℝ) : sheppFn x = (1 - x ^ 2) * sheppA x - x := by
  unfold sheppFn sheppA
  ring

lemma continuous_exp_neg_half_sq : Continuous (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) :=
  Real.continuous_exp.comp (((continuous_pow 2).div_const 2).neg)

lemma hasDerivAt_sheppA (x : ℝ) : HasDerivAt sheppA (x * sheppA x + 1) x := by
  have hcont_g := continuous_exp_neg_half_sq
  have hint : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, Real.exp (-(t ^ 2 / 2)))
      (Real.exp (-(x ^ 2 / 2))) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 x)
      hcont_g.aestronglyMeasurable.stronglyMeasurableAtFilter hcont_g.continuousAt
  have hsum : HasDerivAt
      (fun u : ℝ => Real.sqrt (Real.pi / 2) + ∫ t in (0 : ℝ)..u, Real.exp (-(t ^ 2 / 2)))
      (Real.exp (-(x ^ 2 / 2))) x := by
    simpa only [zero_add] using (hasDerivAt_const x (Real.sqrt (Real.pi / 2))).fun_add hint
  have hsq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) x x := by
    convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (u ^ 2 / 2)) (Real.exp (x ^ 2 / 2) * x) x :=
    hsq.exp
  have hmul := hexp.fun_mul hsum
  have hexp_cancel : Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hder :
      Real.exp (x ^ 2 / 2) * x *
          (Real.sqrt (Real.pi / 2) + ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2 / 2))) +
        Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) =
      x * sheppA x + 1 := by
    unfold sheppA
    rw [hexp_cancel]
    ring
  rw [← hder]
  exact hmul

lemma hasDerivAt_sheppFn (x : ℝ) :
    HasDerivAt sheppFn (-x ^ 2 - x * (1 + x ^ 2) * sheppA x) x := by
  have hfun : sheppFn = fun u : ℝ => (1 - u ^ 2) * sheppA u - u :=
    funext sheppFn_eq_mul_sheppA
  rw [hfun]
  have h1mx : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hsub := (h1mx.fun_mul (hasDerivAt_sheppA x)).fun_sub (hasDerivAt_id' x)
  convert hsub using 1
  ring

lemma sheppA_pos {x : ℝ} (hx : 0 ≤ x) : 0 < sheppA x := by
  dsimp only [sheppA]
  have hpi : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by linarith [Real.pi_pos])
  have hint : 0 ≤ ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2 / 2)) :=
    intervalIntegral.integral_nonneg hx (fun t _ => le_of_lt (Real.exp_pos _))
  exact mul_pos (Real.exp_pos _) (by linarith)

lemma strictAntiOn_sheppFn : StrictAntiOn sheppFn (Set.Ici (0 : ℝ)) := by
  have hcontA : Continuous sheppA :=
    Differentiable.continuous (fun x => (hasDerivAt_sheppA x).differentiableAt)
  have hcontD : Continuous (fun t : ℝ => -t ^ 2 - t * (1 + t ^ 2) * sheppA t) :=
    ((continuous_pow 2).neg).sub
      ((continuous_id.mul (continuous_const.add (continuous_pow 2))).mul hcontA)
  have hD_neg : ∀ {t : ℝ}, 0 < t → -t ^ 2 - t * (1 + t ^ 2) * sheppA t < 0 := by
    intro t ht
    have hA := sheppA_pos ht.le
    have h1 : 0 < t * (1 + t ^ 2) * sheppA t :=
      mul_pos (mul_pos ht (by nlinarith [sq_nonneg t])) hA
    nlinarith [sq_pos_of_pos ht]
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 < y := lt_of_le_of_lt hx0 hxy
  have hint : (∫ t in x..y, (-t ^ 2 - t * (1 + t ^ 2) * sheppA t)) = sheppFn y - sheppFn x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_sheppFn t)
      (hcontD.intervalIntegrable x y)
  have hlt : (∫ t in x..y, (-t ^ 2 - t * (1 + t ^ 2) * sheppA t)) < ∫ _ in x..y, (0 : ℝ) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hxy
      hcontD.continuousOn continuous_const.continuousOn ?_ ?_
    · intro t ht
      exact le_of_lt (hD_neg (lt_of_le_of_lt hx0 ht.1))
    · exact ⟨y, Set.right_mem_Icc.mpr hxy.le, hD_neg hy0⟩
  rw [hint, intervalIntegral.integral_zero] at hlt
  linarith

noncomputable def expPartialSum (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, u ^ j / (Nat.factorial j : ℝ)

noncomputable def expNegPartialSum (n : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * v ^ j / (Nat.factorial j : ℝ)

noncomputable def gaussPartialSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n,
    (-1 : ℝ) ^ j * (((x ^ 2 / 2) ^ j / (Nat.factorial j : ℝ)) * x / ((2 * j + 1 : ℕ) : ℝ))

lemma expPartialSum_zero (n : ℕ) : expPartialSum (n + 1) 0 = 1 := by
  induction n with
  | zero => simp [expPartialSum]
  | succ n ih =>
      unfold expPartialSum
      rw [Finset.sum_range_succ, zero_pow (Nat.succ_ne_zero n), zero_div, add_zero]
      exact ih

lemma expNegPartialSum_zero (n : ℕ) : expNegPartialSum (n + 1) 0 = 1 := by
  induction n with
  | zero => simp [expNegPartialSum]
  | succ n ih =>
      unfold expNegPartialSum
      rw [Finset.sum_range_succ, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, add_zero]
      exact ih

lemma gaussPartialSum_zero (n : ℕ) : gaussPartialSum n 0 = 0 := by
  simp [gaussPartialSum]

lemma hasDerivAt_expPartialSum (n : ℕ) (u : ℝ) :
    HasDerivAt (expPartialSum (n + 1)) (expPartialSum n u) u := by
  induction n with
  | zero =>
      have hfun : expPartialSum 1 = fun _ : ℝ => (1 : ℝ) := funext fun _ => by simp [expPartialSum]
      rw [hfun]
      simpa [expPartialSum] using hasDerivAt_const u (1 : ℝ)
  | succ n ih =>
      have hfun : expPartialSum (n + 2) =
          fun t : ℝ => expPartialSum (n + 1) t + t ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ) :=
        funext fun t => by simp [expPartialSum, Finset.sum_range_succ]
      rw [hfun]
      have hterm : HasDerivAt (fun t : ℝ => t ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ))
          (u ^ n / (Nat.factorial n : ℝ)) u := by
        convert (hasDerivAt_pow (n + 1) u).div_const (((n + 1).factorial : ℕ) : ℝ) using 1
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [mul_div_mul_left _ _ hn1]
      convert ih.fun_add hterm using 1
      simp [expPartialSum, Finset.sum_range_succ]

lemma continuous_expPartialSum (n : ℕ) : Continuous (expPartialSum n) := by
  cases n with
  | zero =>
      have hfun : expPartialSum 0 = fun _ : ℝ => (0 : ℝ) := funext fun _ => by simp [expPartialSum]
      rw [hfun]
      exact continuous_const
  | succ n =>
      exact Differentiable.continuous (fun u => (hasDerivAt_expPartialSum n u).differentiableAt)

lemma hasDerivAt_expNegPartialSum (n : ℕ) (v : ℝ) :
    HasDerivAt (expNegPartialSum (n + 1)) (-expNegPartialSum n v) v := by
  induction n with
  | zero =>
      have hfun : expNegPartialSum 1 = fun _ : ℝ => (1 : ℝ) :=
        funext fun _ => by simp [expNegPartialSum]
      rw [hfun]
      simpa [expNegPartialSum] using hasDerivAt_const v (1 : ℝ)
  | succ n ih =>
      have hfun : expNegPartialSum (n + 2) =
          fun t : ℝ => expNegPartialSum (n + 1) t +
            (-1 : ℝ) ^ (n + 1) * t ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ) :=
        funext fun t => by simp [expNegPartialSum, Finset.sum_range_succ]
      rw [hfun]
      have hterm : HasDerivAt
          (fun t : ℝ => (-1 : ℝ) ^ (n + 1) * t ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ))
          (-((-1 : ℝ) ^ n * v ^ n / (Nat.factorial n : ℝ))) v := by
        convert ((hasDerivAt_pow (n + 1) v).const_mul ((-1 : ℝ) ^ (n + 1))).div_const
          (((n + 1).factorial : ℕ) : ℝ) using 1
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hrew : (-1 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * v ^ n) =
            ((n + 1 : ℕ) : ℝ) * (-((-1 : ℝ) ^ n * v ^ n)) := by
          rw [pow_succ]
          ring
        rw [hrew, mul_div_mul_left _ _ hn1, neg_div]
      convert ih.fun_add hterm using 1
      simp only [expNegPartialSum, Finset.sum_range_succ]
      ring

lemma continuous_expNegPartialSum (n : ℕ) : Continuous (expNegPartialSum n) := by
  cases n with
  | zero =>
      have hfun : expNegPartialSum 0 = fun _ : ℝ => (0 : ℝ) :=
        funext fun _ => by simp [expNegPartialSum]
      rw [hfun]
      exact continuous_const
  | succ n =>
      exact Differentiable.continuous (fun v => (hasDerivAt_expNegPartialSum n v).differentiableAt)

lemma expPartialSum_le_exp (n : ℕ) : ∀ {u : ℝ}, 0 ≤ u → expPartialSum n u ≤ Real.exp u := by
  induction n with
  | zero =>
      intro u _
      simp only [expPartialSum, Finset.range_zero, Finset.sum_empty]
      exact le_of_lt (Real.exp_pos u)
  | succ n ih =>
      intro u hu
      let f : ℝ → ℝ := fun t => Real.exp t - expPartialSum (n + 1) t
      let f' : ℝ → ℝ := fun t => Real.exp t - expPartialSum n t
      have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t =>
        (Real.hasDerivAt_exp t).fun_sub (hasDerivAt_expPartialSum n t)
      have hcont : Continuous f' := Real.continuous_exp.sub (continuous_expPartialSum n)
      have hint : (∫ t in (0 : ℝ)..u, f' t) = f u - f 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
          (hcont.intervalIntegrable 0 u)
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..u, f' t :=
        intervalIntegral.integral_nonneg hu (fun t ht => by dsimp only [f']; linarith [ih ht.1])
      have hf0 : f 0 = 0 := by dsimp only [f]; rw [Real.exp_zero, expPartialSum_zero]; ring
      rw [hint, hf0] at hnn
      dsimp only [f] at hnn
      linarith

lemma exp_le_two_of_le_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) : Real.exp u ≤ 2 := by
  let f : ℝ → ℝ := fun t => 1 - (1 - t) * Real.exp t
  let f' : ℝ → ℝ := fun t => t * Real.exp t
  have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have h1mt : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t := by
      convert (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t) using 1
      ring
    have hprod := h1mt.fun_mul (Real.hasDerivAt_exp t)
    convert (hasDerivAt_const t (1 : ℝ)).fun_sub hprod using 1
    dsimp only [f']
    ring
  have hcont : Continuous f' := continuous_id.mul Real.continuous_exp
  have hint : (∫ t in (0 : ℝ)..u, f' t) = f u - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont.intervalIntegrable 0 u)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..u, f' t :=
    intervalIntegral.integral_nonneg hu0
      (fun t ht => mul_nonneg ht.1 (le_of_lt (Real.exp_pos t)))
  have hf0 : f 0 = 0 := by dsimp only [f]; norm_num
  rw [hint, hf0] at hnn
  dsimp only [f] at hnn
  nlinarith [Real.exp_pos u, hu1]

lemma exp_le_expPartialSum_add (n : ℕ) :
    ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 / 2 →
      Real.exp u ≤ expPartialSum n u + 2 * u ^ n / (Nat.factorial n : ℝ) := by
  induction n with
  | zero =>
      intro u hu0 hu1
      simp only [expPartialSum, Finset.range_zero, Finset.sum_empty, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one, zero_add]
      exact exp_le_two_of_le_half hu0 hu1
  | succ n ih =>
      intro u hu0 hu1
      let f : ℝ → ℝ := fun t =>
        expPartialSum (n + 1) t + 2 * t ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ) - Real.exp t
      let f' : ℝ → ℝ := fun t =>
        expPartialSum n t + 2 * t ^ n / (Nat.factorial n : ℝ) - Real.exp t
      have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
        intro t
        have hrem : HasDerivAt (fun s : ℝ => 2 * s ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ))
            (2 * t ^ n / (Nat.factorial n : ℝ)) t := by
          convert ((hasDerivAt_pow (n + 1) t).const_mul (2 : ℝ)).div_const
            (((n + 1).factorial : ℕ) : ℝ) using 1
          simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
          have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hrew : (2 : ℝ) * (((n + 1 : ℕ) : ℝ) * t ^ n) =
              ((n + 1 : ℕ) : ℝ) * (2 * t ^ n) := by ring
          rw [hrew, mul_div_mul_left _ _ hn1]
        exact ((hasDerivAt_expPartialSum n t).fun_add hrem).fun_sub (Real.hasDerivAt_exp t)
      have hcont : Continuous f' :=
        ((continuous_expPartialSum n).add
          ((continuous_const.mul (continuous_pow n)).div_const _)).sub Real.continuous_exp
      have hint : (∫ t in (0 : ℝ)..u, f' t) = f u - f 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
          (hcont.intervalIntegrable 0 u)
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..u, f' t :=
        intervalIntegral.integral_nonneg hu0 (fun t ht => by
          dsimp only [f']
          linarith [ih ht.1 (le_trans ht.2 hu1)])
      have hf0 : f 0 = 0 := by
        dsimp only [f]
        rw [expPartialSum_zero, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, Real.exp_zero]
        ring
      rw [hint, hf0] at hnn
      dsimp only [f] at hnn
      linarith

lemma expNegPartialSum_bounds (k : ℕ) :
    ∀ {v : ℝ}, 0 ≤ v →
      expNegPartialSum (2 * k) v ≤ Real.exp (-v) ∧
      Real.exp (-v) ≤ expNegPartialSum (2 * k + 1) v := by
  induction k with
  | zero =>
      intro v hv
      simp only [Nat.mul_zero, zero_add, expNegPartialSum, Finset.range_zero, Finset.sum_empty,
        Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, Nat.factorial_zero,
        Nat.cast_one, div_one]
      exact ⟨le_of_lt (Real.exp_pos _), Real.exp_le_one_iff.mpr (by linarith)⟩
  | succ k ih =>
      intro v hv
      have hlo : ∀ {w : ℝ}, 0 ≤ w → expNegPartialSum (2 * k + 2) w ≤ Real.exp (-w) := by
        intro w hw
        let f : ℝ → ℝ := fun t => Real.exp (-t) - expNegPartialSum (2 * k + 2) t
        let f' : ℝ → ℝ := fun t => expNegPartialSum (2 * k + 1) t - Real.exp (-t)
        have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
          intro t
          have hexp_neg : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
            convert (hasDerivAt_id' t).fun_neg.exp using 1
            ring
          convert hexp_neg.fun_sub (hasDerivAt_expNegPartialSum (2 * k + 1) t) using 1
          dsimp only [f']
          ring
        have hcont : Continuous f' :=
          (continuous_expNegPartialSum (2 * k + 1)).sub (Real.continuous_exp.comp continuous_neg)
        have hint : (∫ t in (0 : ℝ)..w, f' t) = f w - f 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
            (hcont.intervalIntegrable 0 w)
        have hnn : 0 ≤ ∫ t in (0 : ℝ)..w, f' t :=
          intervalIntegral.integral_nonneg hw (fun t ht => by dsimp only [f']; linarith [(ih ht.1).2])
        have hf0 : f 0 = 0 := by
          dsimp only [f]
          rw [neg_zero, Real.exp_zero, expNegPartialSum_zero (2 * k + 1)]
          ring
        rw [hint, hf0] at hnn
        dsimp only [f] at hnn
        linarith
      have hhi : Real.exp (-v) ≤ expNegPartialSum (2 * k + 3) v := by
        let g : ℝ → ℝ := fun t => expNegPartialSum (2 * k + 3) t - Real.exp (-t)
        let g' : ℝ → ℝ := fun t => Real.exp (-t) - expNegPartialSum (2 * k + 2) t
        have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
          intro t
          have hexp_neg : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
            convert (hasDerivAt_id' t).fun_neg.exp using 1
            ring
          convert (hasDerivAt_expNegPartialSum (2 * k + 2) t).fun_sub hexp_neg using 1
          dsimp only [g']
          ring
        have hcont : Continuous g' :=
          (Real.continuous_exp.comp continuous_neg).sub (continuous_expNegPartialSum (2 * k + 2))
        have hint : (∫ t in (0 : ℝ)..v, g' t) = g v - g 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
            (hcont.intervalIntegrable 0 v)
        have hnn : 0 ≤ ∫ t in (0 : ℝ)..v, g' t :=
          intervalIntegral.integral_nonneg hv (fun t ht => by dsimp only [g']; linarith [hlo ht.1])
        have hg0 : g 0 = 0 := by
          dsimp only [g]
          rw [neg_zero, Real.exp_zero, expNegPartialSum_zero (2 * k + 2)]
          ring
        rw [hint, hg0] at hnn
        dsimp only [g] at hnn
        linarith
      have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2k2]
      exact ⟨hlo hv, hhi⟩

lemma hasDerivAt_gaussPartialSum (n : ℕ) (x : ℝ) :
    HasDerivAt (gaussPartialSum n) (expNegPartialSum n (x ^ 2 / 2)) x := by
  induction n with
  | zero =>
      have hfun : gaussPartialSum 0 = fun _ : ℝ => (0 : ℝ) :=
        funext fun _ => by simp [gaussPartialSum]
      rw [hfun]
      simpa [expNegPartialSum] using hasDerivAt_const x (0 : ℝ)
  | succ n ih =>
      have hfun : gaussPartialSum (n + 1) =
          fun t : ℝ => gaussPartialSum n t +
            (-1 : ℝ) ^ n * (((t ^ 2 / 2) ^ n / (Nat.factorial n : ℝ)) * t /
              ((2 * n + 1 : ℕ) : ℝ)) :=
        funext fun t => by simp [gaussPartialSum, Finset.sum_range_succ]
      rw [hfun]
      let c : ℝ := (-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ) * ((2 * n + 1 : ℕ) : ℝ))
      have hterm_eq :
          (fun t : ℝ => (-1 : ℝ) ^ n * (((t ^ 2 / 2) ^ n / (Nat.factorial n : ℝ)) * t /
              ((2 * n + 1 : ℕ) : ℝ))) =
          (fun t : ℝ => c * t ^ (2 * n + 1)) := by
        funext t
        dsimp only [c]
        rw [div_pow, ← pow_mul, pow_succ]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      have hterm : HasDerivAt
          (fun t : ℝ => (-1 : ℝ) ^ n * (((t ^ 2 / 2) ^ n / (Nat.factorial n : ℝ)) * t /
              ((2 * n + 1 : ℕ) : ℝ)))
          ((-1 : ℝ) ^ n * (x ^ 2 / 2) ^ n / (Nat.factorial n : ℝ)) x := by
        rw [hterm_eq]
        convert (hasDerivAt_pow (2 * n + 1) x).const_mul c using 1
        have ho : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hho : ((2 * n + 1 : ℕ) : ℝ)⁻¹ * ((2 * n + 1 : ℕ) : ℝ) = 1 := inv_mul_cancel₀ ho
        dsimp only [c]
        rw [Nat.add_sub_cancel, div_pow, ← pow_mul]
        simp only [div_eq_mul_inv, mul_inv]
        linear_combination
          -((-1 : ℝ) ^ n * x ^ (2 * n) * ((2 : ℝ) ^ n)⁻¹ * (Nat.factorial n : ℝ)⁻¹) * hho
      convert ih.fun_add hterm using 1
      simp [expNegPartialSum, Finset.sum_range_succ]

lemma gaussPartialSum_bounds (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    gaussPartialSum (2 * k) x ≤ (∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2 / 2))) ∧
    (∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2 / 2))) ≤ gaussPartialSum (2 * k + 1) x := by
  have hcont_g := continuous_exp_neg_half_sq
  have hcont_lo : Continuous (fun t : ℝ => expNegPartialSum (2 * k) (t ^ 2 / 2)) :=
    (continuous_expNegPartialSum (2 * k)).comp ((continuous_pow 2).div_const 2)
  have hcont_hi : Continuous (fun t : ℝ => expNegPartialSum (2 * k + 1) (t ^ 2 / 2)) :=
    (continuous_expNegPartialSum (2 * k + 1)).comp ((continuous_pow 2).div_const 2)
  have hint_lo : (∫ t in (0 : ℝ)..x, expNegPartialSum (2 * k) (t ^ 2 / 2)) =
      gaussPartialSum (2 * k) x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hasDerivAt_gaussPartialSum (2 * k) t) (hcont_lo.intervalIntegrable 0 x),
        gaussPartialSum_zero, sub_zero]
  have hint_hi : (∫ t in (0 : ℝ)..x, expNegPartialSum (2 * k + 1) (t ^ 2 / 2)) =
      gaussPartialSum (2 * k + 1) x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hasDerivAt_gaussPartialSum (2 * k + 1) t) (hcont_hi.intervalIntegrable 0 x),
        gaussPartialSum_zero, sub_zero]
  constructor
  · rw [← hint_lo]
    exact intervalIntegral.integral_mono_on hx (hcont_lo.intervalIntegrable 0 x)
      (hcont_g.intervalIntegrable 0 x)
      (fun t _ => (expNegPartialSum_bounds k (by positivity : (0 : ℝ) ≤ t ^ 2 / 2)).1)
  · rw [← hint_hi]
    exact intervalIntegral.integral_mono_on hx (hcont_g.intervalIntegrable 0 x)
      (hcont_hi.intervalIntegrable 0 x)
      (fun t _ => (expNegPartialSum_bounds k (by positivity : (0 : ℝ) ≤ t ^ 2 / 2)).2)

lemma shepp_rows_bounds (xNum : ℕ) (rows : List (ℕ × ℕ × ℕ × ℕ)) (j prevLo prevHi : ℕ)
    (hchk : sheppCheckRows xNum j prevLo prevHi rows = true)
    (hprev : j ≠ 0 →
      (prevLo : ℝ) ≤
        (sheppScale : ℝ) * ((((xNum : ℝ) / (sheppXDen : ℝ)) ^ 2 / 2) ^ (j - 1) /
          ((j - 1).factorial : ℝ)) ∧
      (sheppScale : ℝ) * ((((xNum : ℝ) / (sheppXDen : ℝ)) ^ 2 / 2) ^ (j - 1) /
          ((j - 1).factorial : ℝ)) ≤ (prevHi : ℝ)) :
    let x : ℝ := (xNum : ℝ) / (sheppXDen : ℝ)
    let u : ℝ := x ^ 2 / 2
    ((sheppExpLoSum rows : ℝ) ≤
      (sheppScale : ℝ) * ∑ i ∈ Finset.range rows.length, u ^ (j + i) / ((j + i).factorial : ℝ)) ∧
    ((sheppScale : ℝ) * ∑ i ∈ Finset.range rows.length, u ^ (j + i) / ((j + i).factorial : ℝ) ≤
      (sheppExpHiSum rows : ℝ)) ∧
    ((sheppGaussLoSum j rows : ℝ) ≤
      (sheppScale : ℝ) * ∑ i ∈ Finset.range rows.length,
        (-1 : ℝ) ^ (j + i) * ((u ^ (j + i) / ((j + i).factorial : ℝ)) * x /
          ((2 * (j + i) + 1 : ℕ) : ℝ))) ∧
    ((sheppScale : ℝ) * ∑ i ∈ Finset.range rows.length,
        (-1 : ℝ) ^ (j + i) * ((u ^ (j + i) / ((j + i).factorial : ℝ)) * x /
          ((2 * (j + i) + 1 : ℕ) : ℝ)) ≤
      (sheppGaussHiSum j rows : ℝ)) := by
  induction rows generalizing j prevLo prevHi with
  | nil =>
      simp [sheppExpLoSum, sheppExpHiSum, sheppGaussLoSum, sheppGaussHiSum]
  | cons row rest ih =>
      rcases row with ⟨tl, th, gl, gh⟩
      intro x u
      simp only [sheppCheckRows, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hokT, hokG, hrest⟩
      simp only [decide_eq_true_eq] at hokG
      have hXDen_pos : (0 : ℝ) < (sheppXDen : ℝ) := by norm_num [sheppXDen]
      have hUDen_pos : (0 : ℝ) < (sheppUDen : ℝ) := by norm_num [sheppUDen]
      have hUDen_eq : (sheppUDen : ℝ) = 2 * (sheppXDen : ℝ) ^ 2 := by
        norm_num [sheppUDen, sheppXDen]
      have hu_eq : u * (sheppUDen : ℝ) = (xNum : ℝ) ^ 2 := by
        dsimp only [u, x]
        rw [hUDen_eq, div_pow]
        have hx2 : (sheppXDen : ℝ) ^ 2 ≠ 0 := by positivity
        have hinv : ((sheppXDen : ℝ) ^ 2)⁻¹ * (sheppXDen : ℝ) ^ 2 = 1 := inv_mul_cancel₀ hx2
        have h2 : (2 : ℝ)⁻¹ * 2 = 1 := by norm_num
        simp only [div_eq_mul_inv]
        rw [show ((xNum : ℝ) ^ 2 * ((sheppXDen : ℝ) ^ 2)⁻¹ * (2 : ℝ)⁻¹) * (2 * (sheppXDen : ℝ) ^ 2) =
            (xNum : ℝ) ^ 2 * (((sheppXDen : ℝ) ^ 2)⁻¹ * (sheppXDen : ℝ) ^ 2) * ((2 : ℝ)⁻¹ * 2) by ring,
            hinv, h2, mul_one, mul_one]
      have ht : (tl : ℝ) ≤ (sheppScale : ℝ) * (u ^ j / (j.factorial : ℝ)) ∧
          (sheppScale : ℝ) * (u ^ j / (j.factorial : ℝ)) ≤ (th : ℝ) := by
        by_cases hj : j = 0
        · subst hj
          simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hokT
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
          exact ⟨by exact_mod_cast hokT.1, by exact_mod_cast hokT.2⟩
        · have hjbeq : ¬ ((j == 0) = true) := by simp [hj]
          rw [if_neg hjbeq] at hokT
          simp only [decide_eq_true_eq] at hokT
          rcases hprev hj with ⟨hpLo, hpHi⟩
          have hjk : j = (j - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)).symm
          have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
          have hd_pos : (0 : ℝ) < (j : ℝ) * (sheppUDen : ℝ) := mul_pos hj_pos hUDen_pos
          have hpow_j : u ^ j = u ^ (j - 1) * u := by
            conv_lhs => rw [hjk]
            exact pow_succ u (j - 1)
          have hfac_j : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
            have hfn : j.factorial = j * (j - 1).factorial := by
              conv_lhs => rw [hjk]
              rw [Nat.factorial_succ, ← hjk]
            exact_mod_cast hfn
          have hstep_eq :
              ((j : ℝ) * (sheppUDen : ℝ)) * ((sheppScale : ℝ) * (u ^ j / (j.factorial : ℝ))) =
                ((sheppScale : ℝ) * (u ^ (j - 1) / ((j - 1).factorial : ℝ))) * (xNum : ℝ) ^ 2 := by
            rw [hpow_j, hfac_j, ← hu_eq]
            have hinv : (j : ℝ)⁻¹ * (j : ℝ) = 1 := inv_mul_cancel₀ (ne_of_gt hj_pos)
            simp only [div_eq_mul_inv, mul_inv]
            linear_combination
              ((sheppScale : ℝ) * u ^ (j - 1) * ((j - 1).factorial : ℝ)⁻¹ * u * (sheppUDen : ℝ)) * hinv
          have hlo_cast : (tl : ℝ) * ((j : ℝ) * (sheppUDen : ℝ)) ≤ (prevLo : ℝ) * (xNum : ℝ) ^ 2 := by
            have h1 : ((tl * (j * sheppUDen) : ℕ) : ℝ) ≤ ((prevLo * (xNum * xNum) : ℕ) : ℝ) := by
              exact_mod_cast hokT.1
            push_cast at h1
            linarith
          have hhi_cast : (prevHi : ℝ) * (xNum : ℝ) ^ 2 ≤ (th : ℝ) * ((j : ℝ) * (sheppUDen : ℝ)) := by
            have h1 : ((prevHi * (xNum * xNum) : ℕ) : ℝ) ≤ ((th * (j * sheppUDen) : ℕ) : ℝ) := by
              exact_mod_cast hokT.2
            push_cast at h1
            linarith
          have hxsq_nn : (0 : ℝ) ≤ (xNum : ℝ) ^ 2 := sq_nonneg _
          constructor
          · have h1 := le_trans hlo_cast (mul_le_mul_of_nonneg_right hpLo hxsq_nn)
            rw [← hstep_eq, mul_comm ((j : ℝ) * (sheppUDen : ℝ))] at h1
            exact le_of_mul_le_mul_right h1 hd_pos
          · have h1 := le_trans (mul_le_mul_of_nonneg_right hpHi hxsq_nn) hhi_cast
            rw [← hstep_eq, mul_comm ((j : ℝ) * (sheppUDen : ℝ))] at h1
            exact le_of_mul_le_mul_right h1 hd_pos
      have hg :
          (gl : ℝ) ≤
            (sheppScale : ℝ) * ((u ^ j / (j.factorial : ℝ)) * x / ((2 * j + 1 : ℕ) : ℝ)) ∧
          (sheppScale : ℝ) * ((u ^ j / (j.factorial : ℝ)) * x / ((2 * j + 1 : ℕ) : ℝ)) ≤
            (gh : ℝ) := by
        have ho_pos : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
        have hdg_pos : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) * (sheppXDen : ℝ) :=
          mul_pos ho_pos hXDen_pos
        have hg_eq :
            (((2 * j + 1 : ℕ) : ℝ) * (sheppXDen : ℝ)) *
              ((sheppScale : ℝ) * ((u ^ j / (j.factorial : ℝ)) * x / ((2 * j + 1 : ℕ) : ℝ))) =
            ((sheppScale : ℝ) * (u ^ j / (j.factorial : ℝ))) * (xNum : ℝ) := by
          dsimp only [x]
          have hinv1 : ((2 * j + 1 : ℕ) : ℝ)⁻¹ * ((2 * j + 1 : ℕ) : ℝ) = 1 :=
            inv_mul_cancel₀ (ne_of_gt ho_pos)
          have hinv2 : (sheppXDen : ℝ)⁻¹ * (sheppXDen : ℝ) = 1 :=
            inv_mul_cancel₀ (ne_of_gt hXDen_pos)
          simp only [div_eq_mul_inv]
          linear_combination
            ((sheppScale : ℝ) * (u ^ j * (j.factorial : ℝ)⁻¹) * (xNum : ℝ) * (sheppXDen : ℝ)⁻¹ *
              (sheppXDen : ℝ)) * hinv1 +
            ((sheppScale : ℝ) * (u ^ j * (j.factorial : ℝ)⁻¹) * (xNum : ℝ)) * hinv2
        have hglo_cast : (gl : ℝ) * (((2 * j + 1 : ℕ) : ℝ) * (sheppXDen : ℝ)) ≤
            (tl : ℝ) * (xNum : ℝ) := by
          have h1 : ((gl * ((2 * j + 1) * sheppXDen) : ℕ) : ℝ) ≤ ((tl * xNum : ℕ) : ℝ) := by
            exact_mod_cast hokG.1
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h1
          exact h1
        have hghi_cast : (th : ℝ) * (xNum : ℝ) ≤
            (gh : ℝ) * (((2 * j + 1 : ℕ) : ℝ) * (sheppXDen : ℝ)) := by
          have h1 : ((th * xNum : ℕ) : ℝ) ≤ ((gh * ((2 * j + 1) * sheppXDen) : ℕ) : ℝ) := by
            exact_mod_cast hokG.2
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h1
          exact h1
        have hx_nn : (0 : ℝ) ≤ (xNum : ℝ) := Nat.cast_nonneg _
        constructor
        · have h1 := le_trans hglo_cast (mul_le_mul_of_nonneg_right ht.1 hx_nn)
          rw [← hg_eq, mul_comm (((2 * j + 1 : ℕ) : ℝ) * (sheppXDen : ℝ))] at h1
          exact le_of_mul_le_mul_right h1 hdg_pos
        · have h1 := le_trans (mul_le_mul_of_nonneg_right ht.2 hx_nn) hghi_cast
          rw [← hg_eq, mul_comm (((2 * j + 1 : ℕ) : ℝ) * (sheppXDen : ℝ))] at h1
          exact le_of_mul_le_mul_right h1 hdg_pos
      rcases ih (j + 1) tl th hrest (fun _ => by simpa only [Nat.add_sub_cancel] using ht) with
        ⟨ihExpLo, ihExpHi, ihGLo, ihGHi⟩
      have hcongrE :
          ∑ i ∈ Finset.range rest.length, u ^ (j + (i + 1)) / ((j + (i + 1)).factorial : ℝ) =
            ∑ i ∈ Finset.range rest.length, u ^ (j + 1 + i) / ((j + 1 + i).factorial : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show j + (i + 1) = j + 1 + i by omega]
      have hcongrG :
          ∑ i ∈ Finset.range rest.length,
            (-1 : ℝ) ^ (j + (i + 1)) *
              ((u ^ (j + (i + 1)) / ((j + (i + 1)).factorial : ℝ)) * x /
                ((2 * (j + (i + 1)) + 1 : ℕ) : ℝ)) =
          ∑ i ∈ Finset.range rest.length,
            (-1 : ℝ) ^ (j + 1 + i) *
              ((u ^ (j + 1 + i) / ((j + 1 + i).factorial : ℝ)) * x /
                ((2 * (j + 1 + i) + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show j + (i + 1) = j + 1 + i by omega]
      rw [List.length_cons, sum_range_succ_front, sum_range_succ_front, Nat.add_zero,
          hcongrE, hcongrG, mul_add, mul_add]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change ((tl + sheppExpLoSum rest : ℕ) : ℝ) ≤ _
        rw [Nat.cast_add tl (sheppExpLoSum rest)]
        linarith only [ht.1, ihExpLo]
      · change _ ≤ ((th + sheppExpHiSum rest : ℕ) : ℝ)
        rw [Nat.cast_add th (sheppExpHiSum rest)]
        linarith only [ht.2, ihExpHi]
      · change (((if j % 2 == 0 then (gl : ℤ) else -(gh : ℤ)) +
            sheppGaussLoSum (j + 1) rest : ℤ) : ℝ) ≤ _
        rw [Int.cast_add]
        by_cases he : j % 2 = 0
        · have hbeq : (j % 2 == 0) = true := by simp [he]
          have hpow : (-1 : ℝ) ^ j = 1 := Even.neg_one_pow ⟨j / 2, by omega⟩
          rw [if_pos hbeq, Int.cast_natCast, hpow, one_mul]
          linarith only [hg.1, ihGLo]
        · have hmod1 : j % 2 = 1 := by omega
          have hbeq : ¬ ((j % 2 == 0) = true) := by simp [hmod1]
          have hpow : (-1 : ℝ) ^ j = -1 := Odd.neg_one_pow ⟨j / 2, by omega⟩
          rw [if_neg hbeq, Int.cast_neg, Int.cast_natCast, hpow, neg_one_mul, mul_neg]
          linarith only [hg.2, ihGLo]
      · change _ ≤ (((if j % 2 == 0 then (gh : ℤ) else -(gl : ℤ)) +
            sheppGaussHiSum (j + 1) rest : ℤ) : ℝ)
        rw [Int.cast_add]
        by_cases he : j % 2 = 0
        · have hbeq : (j % 2 == 0) = true := by simp [he]
          have hpow : (-1 : ℝ) ^ j = 1 := Even.neg_one_pow ⟨j / 2, by omega⟩
          rw [if_pos hbeq, Int.cast_natCast, hpow, one_mul]
          linarith only [hg.2, ihGHi]
        · have hmod1 : j % 2 = 1 := by omega
          have hbeq : ¬ ((j % 2 == 0) = true) := by simp [hmod1]
          have hpow : (-1 : ℝ) ^ j = -1 := Odd.neg_one_pow ⟨j / 2, by omega⟩
          rw [if_neg hbeq, Int.cast_neg, Int.cast_natCast, hpow, neg_one_mul, mul_neg]
          linarith only [hg.1, ihGHi]

/-- Pure-kernel 12-digit root enclosure for Shepp's transcendental equation `sheppFn α = 0`:
`sheppFn` is strictly decreasing on `[0, ∞)`, strictly positive at `839923675692 / 10^12`,
strictly negative at `839923675693 / 10^12`, and has a unique non-negative root `α`,
which lies strictly inside `(839923675692 / 10^12, 839923675693 / 10^12)`. -/
theorem shepp_root_enclosure_12d :
    StrictAntiOn sheppFn (Set.Ici (0 : ℝ)) ∧
    0 < sheppFn ((839923675692 : ℝ) / 10 ^ 12) ∧
    sheppFn ((839923675693 : ℝ) / 10 ^ 12) < 0 ∧
    (∃! α : ℝ, 0 ≤ α ∧ sheppFn α = 0) ∧
    (∀ α : ℝ, 0 ≤ α → sheppFn α = 0 →
      (839923675692 : ℝ) / 10 ^ 12 < α ∧ α < (839923675693 : ℝ) / 10 ^ 12) := by
  have hanti : StrictAntiOn sheppFn (Set.Ici (0 : ℝ)) := strictAntiOn_sheppFn
  rcases pi_enclosure_14d with ⟨hpi_lo, hpi_hi⟩
  have hs_lo : (1253314137315499605 : ℝ) / 10 ^ 18 ≤ Real.sqrt (Real.pi / 2) := by
    have hsq : ((1253314137315499605 : ℝ) / 10 ^ 18) ^ 2 ≤ Real.pi / 2 := by
      have hnum : ((1253314137315499605 : ℝ) / 10 ^ 18) ^ 2 ≤
          ((314159265358979 : ℝ) / 10 ^ 14) / 2 := by norm_num
      linarith
    have hsq' : ((1253314137315499605 : ℝ) / 10 ^ 18) ^ 2 ≤ (Real.sqrt (Real.pi / 2)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith [Real.pi_pos])]
      exact hsq
    nlinarith [Real.sqrt_nonneg (Real.pi / 2)]
  have hs_hi : Real.sqrt (Real.pi / 2) ≤ (1253314137315501600 : ℝ) / 10 ^ 18 := by
    have hsq : Real.pi / 2 ≤ ((1253314137315501600 : ℝ) / 10 ^ 18) ^ 2 := by
      have hnum : ((314159265358980 : ℝ) / 10 ^ 14) / 2 ≤
          ((1253314137315501600 : ℝ) / 10 ^ 18) ^ 2 := by norm_num
      linarith
    have hsq' : (Real.sqrt (Real.pi / 2)) ^ 2 ≤ ((1253314137315501600 : ℝ) / 10 ^ 18) ^ 2 := by
      rw [Real.sq_sqrt (by linarith [Real.pi_pos])]
      exact hsq
    nlinarith [Real.sqrt_nonneg (Real.pi / 2)]
  have hS_pos : (0 : ℝ) < (10 : ℝ) ^ 18 := by positivity
  have hS_eq : (sheppScale : ℝ) = (10 : ℝ) ^ 18 := by norm_num [sheppScale]
  have hXD_eq : (sheppXDen : ℝ) = (10 : ℝ) ^ 12 := by norm_num [sheppXDen]
  -- Lower endpoint: 0 < sheppFn (839923675692 / 10^12)
  have hF_lo : 0 < sheppFn ((839923675692 : ℝ) / 10 ^ 12) := by
    set xLo : ℝ := (839923675692 : ℝ) / 10 ^ 12
    have hxLo_eq : ((839923675692 : ℕ) : ℝ) / (sheppXDen : ℝ) = xLo := by
      dsimp only [xLo]; rw [hXD_eq, Nat.cast_ofNat]
    have hrows := shepp_rows_bounds 839923675692 sheppRowsLo 0 sheppScale sheppScale
      sheppCertLo_ok.1 (fun h => absurd rfl h)
    rcases hrows with ⟨hELo, _, hGLo, _⟩
    rw [sheppCertLo_ok.2.1, sheppCertLo_ok.2.2.1, hxLo_eq, hS_eq] at hELo
    rw [sheppCertLo_ok.2.1, sheppCertLo_ok.2.2.2, hxLo_eq, hS_eq] at hGLo
    have hELo' : (1422955277785428953 : ℝ) / (10 : ℝ) ^ 18 ≤ expPartialSum 12 (xLo ^ 2 / 2) := by
      dsimp only [expPartialSum]
      rw [div_le_iff₀ hS_pos, mul_comm]
      simpa only [zero_add, Nat.cast_ofNat] using hELo
    have hGLo' : (750796352557291033 : ℝ) / (10 : ℝ) ^ 18 ≤ gaussPartialSum 12 xLo := by
      dsimp only [gaussPartialSum]
      rw [div_le_iff₀ hS_pos, mul_comm]
      simpa only [zero_add, Int.cast_ofNat] using hGLo
    have hexp_lo : (1422955277785428953 : ℝ) / (10 : ℝ) ^ 18 ≤ Real.exp (xLo ^ 2 / 2) :=
      le_trans hELo' (expPartialSum_le_exp 12 (by positivity))
    have hgauss_lo : (750796352557291033 : ℝ) / (10 : ℝ) ^ 18 ≤
        ∫ t in (0 : ℝ)..xLo, Real.exp (-(t ^ 2 / 2)) :=
      le_trans hGLo' (gaussPartialSum_bounds 6 (by dsimp only [xLo]; norm_num)).1
    have h1mx_pos : 0 < 1 - xLo ^ 2 := by dsimp only [xLo]; norm_num
    have hprod_ge :
        (1 - xLo ^ 2) * ((1422955277785428953 : ℝ) / (10 : ℝ) ^ 18) *
          ((1253314137315499605 : ℝ) / (10 : ℝ) ^ 18 +
            (750796352557291033 : ℝ) / (10 : ℝ) ^ 18) ≤
        (1 - xLo ^ 2) * Real.exp (xLo ^ 2 / 2) *
          (Real.sqrt (Real.pi / 2) + ∫ t in (0 : ℝ)..xLo, Real.exp (-(t ^ 2 / 2))) := by
      have h1 : (1 - xLo ^ 2) * ((1422955277785428953 : ℝ) / (10 : ℝ) ^ 18) ≤
          (1 - xLo ^ 2) * Real.exp (xLo ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hexp_lo h1mx_pos.le
      have h2 : (1253314137315499605 : ℝ) / (10 : ℝ) ^ 18 +
            (750796352557291033 : ℝ) / (10 : ℝ) ^ 18 ≤
          Real.sqrt (Real.pi / 2) + ∫ t in (0 : ℝ)..xLo, Real.exp (-(t ^ 2 / 2)) := by
        linarith
      exact mul_le_mul h1 h2 (by norm_num) (mul_nonneg h1mx_pos.le (le_of_lt (Real.exp_pos _)))
    have hnum_lo :
        xLo < (1 - xLo ^ 2) * ((1422955277785428953 : ℝ) / (10 : ℝ) ^ 18) *
          ((1253314137315499605 : ℝ) / (10 : ℝ) ^ 18 +
            (750796352557291033 : ℝ) / (10 : ℝ) ^ 18) := by
      dsimp only [xLo]
      norm_num
    unfold sheppFn
    linarith
  -- Upper endpoint: sheppFn (839923675693 / 10^12) < 0
  have hF_hi : sheppFn ((839923675693 : ℝ) / 10 ^ 12) < 0 := by
    set xHi : ℝ := (839923675693 : ℝ) / 10 ^ 12
    have hxHi_eq : ((839923675693 : ℕ) : ℝ) / (sheppXDen : ℝ) = xHi := by
      dsimp only [xHi]; rw [hXD_eq, Nat.cast_ofNat]
    have hrows := shepp_rows_bounds 839923675693 sheppRowsHi 0 sheppScale sheppScale
      sheppCertHi_ok.1 (fun h => absurd rfl h)
    rcases hrows with ⟨_, hEHi, _, hGHi⟩
    rw [sheppCertHi_ok.2.1, sheppCertHi_ok.2.2.1, hxHi_eq, hS_eq] at hEHi
    rw [sheppCertHi_ok.2.1, sheppCertHi_ok.2.2.2, hxHi_eq, hS_eq] at hGHi
    have hEHi' : expPartialSum 13 (xHi ^ 2 / 2) ≤ (1422955277786631886 : ℝ) / (10 : ℝ) ^ 18 := by
      dsimp only [expPartialSum]
      rw [le_div_iff₀ hS_pos, mul_comm]
      simpa only [zero_add, Nat.cast_ofNat] using hEHi
    have hGHi' : gaussPartialSum 13 xHi ≤ (750796352557994068 : ℝ) / (10 : ℝ) ^ 18 := by
      dsimp only [gaussPartialSum]
      rw [le_div_iff₀ hS_pos, mul_comm]
      simpa only [zero_add, Int.cast_ofNat] using hGHi
    have huHi_le : xHi ^ 2 / 2 ≤ 1 / 2 := by dsimp only [xHi]; norm_num
    have hfac13 : (Nat.factorial 13 : ℝ) = 6227020800 := by
      exact_mod_cast (by decide : Nat.factorial 13 = 6227020800)
    have htail : 2 * (xHi ^ 2 / 2) ^ 13 / (Nat.factorial 13 : ℝ) ≤
        2 * (1 / 2 : ℝ) ^ 13 / 6227020800 := by
      rw [hfac13]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) huHi_le 13) (by norm_num)
    have hexp_hi : Real.exp (xHi ^ 2 / 2) ≤
        (1422955277786631886 : ℝ) / (10 : ℝ) ^ 18 + 2 * (1 / 2 : ℝ) ^ 13 / 6227020800 := by
      have h1 := exp_le_expPartialSum_add 13 (by positivity) huHi_le
      linarith
    have hgauss_hi : (∫ t in (0 : ℝ)..xHi, Real.exp (-(t ^ 2 / 2))) ≤
        (750796352557994068 : ℝ) / (10 : ℝ) ^ 18 :=
      le_trans (gaussPartialSum_bounds 6 (by dsimp only [xHi]; norm_num)).2 hGHi'
    have h1mx_pos : 0 < 1 - xHi ^ 2 := by dsimp only [xHi]; norm_num
    have hsum_nn : 0 ≤ Real.sqrt (Real.pi / 2) + ∫ t in (0 : ℝ)..xHi, Real.exp (-(t ^ 2 / 2)) := by
      have h1 : 0 ≤ ∫ t in (0 : ℝ)..xHi, Real.exp (-(t ^ 2 / 2)) :=
        intervalIntegral.integral_nonneg (by dsimp only [xHi]; norm_num)
          (fun t _ => le_of_lt (Real.exp_pos _))
      linarith [Real.sqrt_nonneg (Real.pi / 2)]
    have hprod_le :
        (1 - xHi ^ 2) * Real.exp (xHi ^ 2 / 2) *
          (Real.sqrt (Real.pi / 2) + ∫ t in (0 : ℝ)..xHi, Real.exp (-(t ^ 2 / 2))) ≤
        (1 - xHi ^ 2) *
          ((1422955277786631886 : ℝ) / (10 : ℝ) ^ 18 + 2 * (1 / 2 : ℝ) ^ 13 / 6227020800) *
          ((1253314137315501600 : ℝ) / (10 : ℝ) ^ 18 +
            (750796352557994068 : ℝ) / (10 : ℝ) ^ 18) := by
      have h1 : (1 - xHi ^ 2) * Real.exp (xHi ^ 2 / 2) ≤
          (1 - xHi ^ 2) *
            ((1422955277786631886 : ℝ) / (10 : ℝ) ^ 18 + 2 * (1 / 2 : ℝ) ^ 13 / 6227020800) :=
        mul_le_mul_of_nonneg_left hexp_hi h1mx_pos.le
      have h2 : Real.sqrt (Real.pi / 2) + ∫ t in (0 : ℝ)..xHi, Real.exp (-(t ^ 2 / 2)) ≤
          (1253314137315501600 : ℝ) / (10 : ℝ) ^ 18 +
            (750796352557994068 : ℝ) / (10 : ℝ) ^ 18 := by
        linarith
      exact mul_le_mul h1 h2 hsum_nn (mul_nonneg h1mx_pos.le (by norm_num))
    have hnum_hi :
        (1 - xHi ^ 2) *
          ((1422955277786631886 : ℝ) / (10 : ℝ) ^ 18 + 2 * (1 / 2 : ℝ) ^ 13 / 6227020800) *
          ((1253314137315501600 : ℝ) / (10 : ℝ) ^ 18 +
            (750796352557994068 : ℝ) / (10 : ℝ) ^ 18) < xHi := by
      dsimp only [xHi]
      norm_num
    unfold sheppFn
    linarith
  -- Existence, uniqueness, and strict 12-digit enclosure
  have hcontF : Continuous sheppFn :=
    Differentiable.continuous (fun x => (hasDerivAt_sheppFn x).differentiableAt)
  have hmem : (0 : ℝ) ∈ Set.Icc (sheppFn ((839923675693 : ℝ) / 10 ^ 12))
      (sheppFn ((839923675692 : ℝ) / 10 ^ 12)) := ⟨le_of_lt hF_hi, le_of_lt hF_lo⟩
  rcases intermediate_value_Icc' (by norm_num : (839923675692 : ℝ) / 10 ^ 12 ≤
      (839923675693 : ℝ) / 10 ^ 12) hcontF.continuousOn hmem with
    ⟨α₀, ⟨hα₀_lo, hα₀_hi⟩, hα₀_root⟩
  have hα₀_nn : 0 ≤ α₀ := by linarith
  have huniq : ∃! α : ℝ, 0 ≤ α ∧ sheppFn α = 0 := by
    refine ⟨α₀, ⟨hα₀_nn, hα₀_root⟩, ?_⟩
    intro α ⟨hα_nn, hα_root⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hanti hα_nn hα₀_nn hlt
      linarith
    · have := hanti hα₀_nn hα_nn hgt
      linarith
  have hbracket : ∀ α : ℝ, 0 ≤ α → sheppFn α = 0 →
      (839923675692 : ℝ) / 10 ^ 12 < α ∧ α < (839923675693 : ℝ) / 10 ^ 12 := by
    intro α hα_nn hα_root
    constructor
    · by_contra hle
      push_neg at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have := hanti hα_nn (by norm_num : (0 : ℝ) ≤ (839923675692 : ℝ) / 10 ^ 12) hlt
        linarith
      · rw [heq] at hα_root
        linarith
    · by_contra hle
      push_neg at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have := hanti (by norm_num : (0 : ℝ) ≤ (839923675693 : ℝ) / 10 ^ 12) hα_nn hlt
        linarith
      · rw [← heq] at hα_root
        linarith
  exact ⟨hanti, hF_lo, hF_hi, huniq, hbracket⟩

/-- Conditional Euler–Maclaurin bridge directly from Shepp's equation `sheppFn α = 0` (`α ≥ 0`) and
any real `z` satisfying the `M = 2500 = 50^2` Euler–Maclaurin remainder inequality: derives the
strict 12-digit enclosure of `α`, 15-digit bounds on `z`, 12-digit bounds on `c₁ = (-2 z) √(α / π)`,
and `Nat.ceil (eltonThreeTerm α c₁ 8) = 6` with zero rational box hypotheses on `α` (see
`elton_five_ceilings_unconditional_of_shepp_and_zeta` for the unconditional `riemannZeta (-1/2)`
theorem). -/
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
    Nat.ceil (eltonThreeTerm α c₁ 8) = 6 := by
  intro c₁
  have hα := (shepp_root_enclosure_12d).2.2.2.2 α hα_nn hα_root
  have hbridge := e3_zeta_and_c1_enclosure_of_euler_maclaurin hEM hα.1.le hα.2.le
  exact ⟨hα, hbridge.1, hbridge.2.1, hbridge.2.2⟩

end ChowRobbins
