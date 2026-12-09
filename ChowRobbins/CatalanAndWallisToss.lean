/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ChowRobbins.Defs
public import ChowRobbins.ModelAndOST
public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

import Mathlib.Tactic

/-!
# Catalan–Wallis `TOSS` Family, `J_r(n)` Recurrence & Dichotomy, and `√(2/π)` Horizontal Barrier

Formalizes the Weierstrass first-passage lower bound, monotone rational Riemann sums, the exact
`J_r(n)` two-term recurrence and 2D parity rationality/irrationality dichotomy, the pure rational
Wallis `n ≥ 19` infinite `TOSS` family, and the universal `√(2/π)` horizontal-barrier ceiling
(`sources/claims.md`). Generated and checked by AI systems.

1. **Weierstrass First-Passage Lower Bound & Rational Riemann Sums (`JInt_lt_right_riemann_sum`, `first_passage_payoff_le_contAt`):**
   - Strict monotonicity of `F_{n, r}(w) = (2w / (1 + w^2))^n w^{r - 1}` on `[0, 1]` and the pure
     rational right-endpoint Riemann upper bound `JInt r n < (1 / G) ∑_{k=1}^G F_{n, r}(k / G)`.
   - Exact parametric Weierstrass martingale `phiHit` (`(phiHit (m+1) (k-1) + phiHit (m+1) (k+1)) / 2
     = phiHit m k`) establishing the horizontal first-passage lower bound
     `h / n + (r / (2n)) * (1 - (2h - n + r) JInt r n) ≤ contAt h n` for all `1 ≤ n`, `h ≤ n`,
     `1 ≤ r`, together with `strict_toss_of_nonpos_excess` (`2h ≤ n → h / n < contAt h n`).
2. **Two-Term Recurrence, `r = 1` Evaluations, & Parity Dichotomy (`JInt_two_term_recurrence`,
   `JInt_one_odd`, `JInt_one_even`, `JInt_parity_dichotomy`):**
   - Exact two-term recurrence `(n + r) JInt r n - n JInt (r + 1) (n + 1) = 1` across all `r, n ≥ 1`.
   - Closed-form evaluations `JInt 1 1 = log 2`, `JInt 1 (2m + 1) = 4^m / (2m C(2m, m)) - 1 / (2m)`,
     and `JInt 1 (2m) = (C(2m - 2, m - 1) / 2^{2m - 1}) π - 1 / (2m - 1)`.
   - Full 2D parity rationality/irrationality dichotomy for `n > r ≥ 1`: rational iff `n % 2 = r % 2`,
     and `a + b π` (`b > 0`, hence `Irrational`) iff `n % 2 ≠ r % 2`.
3. **Pure Rational Wallis Monotonicity & Unconditional `n ≥ 19` `TOSS` Family (`wallisB_ratio`, `wallisB_eight_gt_22_div_7`, `wallisB_nine_lt_22_div_7`,
   `unconditional_wallis_toss_ge_19`):**
   - Exact polynomial ratio `wallisB (m + 1) / wallisB m = (16m^3 + 36m^2 + 24m + 4) /
     (16m^3 + 36m^2 + 24m + 5) < 1`, crossing `wallisB 8 > 22 / 7 > wallisB 9`, and the
     unconditional all-parity infinite `TOSS` family for every `n ≥ 19` with
     `2h - n ≤ ⌊√⌊7n / 11⌋⌋ - 2`.
4. **Universal `√(2 / π)` Horizontal First-Passage Barrier (`horizontal_barrier_no_go_sqrt_two_div_pi`):**
   - Universal horizontal first-passage ceiling: for every `n ≥ 1`, `r ≥ 1`, and `s ≥ √(2n / π)`,
     `1 < (s + r) JInt r n`, so the first-passage `TOSS` criterion `(2h - n + r) J_r(n) < 1`
     (`strict_toss_of_first_passage`) cannot certify `TOSS` at any state with `2h - n ≥ √(2n / π)`;
     no statement about the payoff of other stopping rules is made.
-/

@[expose] public section

namespace ChowRobbins

/-! ## 1. Weierstrass Kernel `JInt`, Monotonicity, & Right-Endpoint Rational Riemann Upper Bound -/

lemma continuous_weierstrassSin : Continuous weierstrassSin := by
  unfold weierstrassSin
  exact Continuous.div (by fun_prop) (by fun_prop) (fun w => by positivity)

lemma continuous_jIntegrand (r n : ℕ) : Continuous (jIntegrand r n) := by
  unfold jIntegrand
  exact (continuous_weierstrassSin.pow n).mul (continuous_pow (r - 1))

lemma hasDerivAt_weierstrassSin (w : ℝ) :
    HasDerivAt weierstrassSin (2 * (1 - w ^ 2) / (1 + w ^ 2) ^ 2) w := by
  unfold weierstrassSin
  have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 w := by
    simpa using (hasDerivAt_id w).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * w) w := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * w ^ 1) w := hasDerivAt_pow 2 w
    simpa using hp.const_add (1 : ℝ)
  have hdiv := h1.div h2 (by positivity)
  convert hdiv using 1
  field_simp
  ring

lemma weierstrassSin_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ weierstrassSin w := by
  unfold weierstrassSin; positivity

lemma weierstrassSin_le_one (w : ℝ) : weierstrassSin w ≤ 1 := by
  unfold weierstrassSin
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (1 - w)]

lemma weierstrassSin_Ioo {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    0 < weierstrassSin w ∧ weierstrassSin w < 1 := by
  unfold weierstrassSin
  have hw0 : 0 < w := hw.1
  have hw1 : w < 1 := hw.2
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  have hsq : 0 < (1 - w) ^ 2 := sq_pos_of_pos (by linarith)
  linarith

theorem strictMonoOn_weierstrassSin : StrictMonoOn weierstrassSin (Set.Icc (0 : ℝ) 1) := by
  intro u hu v hv huv
  unfold weierstrassSin
  have hdiff :
      2 * v / (1 + v ^ 2) - 2 * u / (1 + u ^ 2) =
        2 * (v - u) * (1 - u * v) / ((1 + v ^ 2) * (1 + u ^ 2)) := by
    field_simp
    ring
  have hpos : 0 < 2 * (v - u) * (1 - u * v) / ((1 + v ^ 2) * (1 + u ^ 2)) := by
    have hv_sub : 0 < v - u := by linarith
    have huv_lt1 : u * v < 1 := by nlinarith [hu.1, hv.1, hv.2]
    have h1_uv : 0 < 1 - u * v := by linarith
    positivity
  linarith

/-- Strict monotonicity of the Weierstrass integrand: `jIntegrand r n` is strictly increasing on `[0, 1]` for all `r, n ≥ 1`. -/
theorem strictMonoOn_jIntegrand {r n : ℕ} (_hr : 1 ≤ r) (hn : 1 ≤ n) :
    StrictMonoOn (jIntegrand r n) (Set.Icc (0 : ℝ) 1) := by
  intro u hu v hv huv
  unfold jIntegrand
  have hsu_nn : 0 ≤ weierstrassSin u := weierstrassSin_nonneg hu.1
  have hsv_lt : weierstrassSin u < weierstrassSin v := strictMonoOn_weierstrassSin hu hv huv
  have hpow_s : weierstrassSin u ^ n < weierstrassSin v ^ n :=
    pow_lt_pow_left₀ hsv_lt hsu_nn (by omega)
  have hv_pos : 0 < v := lt_of_le_of_lt hu.1 huv
  have hpow_w : u ^ (r - 1) ≤ v ^ (r - 1) := pow_le_pow_left₀ hu.1 (le_of_lt huv) (r - 1)
  have hvw_pos : 0 < v ^ (r - 1) := pow_pos hv_pos (r - 1)
  have hstep1 : weierstrassSin u ^ n * u ^ (r - 1) ≤ weierstrassSin u ^ n * v ^ (r - 1) :=
    mul_le_mul_of_nonneg_left hpow_w (pow_nonneg hsu_nn n)
  have hstep2 : weierstrassSin u ^ n * v ^ (r - 1) < weierstrassSin v ^ n * v ^ (r - 1) :=
    mul_lt_mul_of_pos_right hpow_s hvw_pos
  exact lt_of_le_of_lt hstep1 hstep2

/-- Elementary strict comparison for interval integrals of continuous functions: if `f ≤ g` on
`[a, b]` (`a < b`) and `f x₀ < g x₀` at some point `x₀ ∈ [a, b]`, then `∫_a^b f < ∫_a^b g`. -/
lemma integral_lt_of_continuous_le_exists_lt {f g : ℝ → ℝ} {a b x₀ : ℝ}
    (hab : a < b) (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ g x)
    (hx₀ : x₀ ∈ Set.Icc a b) (hlt : f x₀ < g x₀) :
    (∫ x in a..b, f x) < ∫ x in a..b, g x := by
  let δ : ℝ := (g x₀ - f x₀) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hcont : Continuous (fun x => g x - f x) := hg.sub hf
  rcases Metric.continuous_iff.mp hcont x₀ δ hδ with ⟨ε, hε_pos, hball⟩
  let u : ℝ := max a (x₀ - ε / 2)
  let v : ℝ := min b (x₀ + ε / 2)
  have hau : a ≤ u := le_max_left _ _
  have hvb : v ≤ b := min_le_left _ _
  have huv : u < v := by
    dsimp only [u, v]
    refine lt_min ?_ ?_
    · exact max_lt hab (by linarith [hx₀.2])
    · exact max_lt (by linarith [hx₀.1]) (by linarith)
  have hsub_ge : ∀ x ∈ Set.Icc u v, δ ≤ g x - f x := by
    intro x hx
    have hx_lo : x₀ - ε / 2 ≤ x := le_trans (le_max_right _ _) hx.1
    have hx_hi : x ≤ x₀ + ε / 2 := le_trans hx.2 (min_le_right _ _)
    have hdist : dist x x₀ < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hb := hball x hdist
    rw [Real.dist_eq, abs_lt] at hb
    dsimp only [δ] at hb ⊢
    linarith [hb.1]
  have hint_au : IntervalIntegrable (fun x => g x - f x) MeasureTheory.volume a u :=
    hcont.intervalIntegrable a u
  have hint_uv : IntervalIntegrable (fun x => g x - f x) MeasureTheory.volume u v :=
    hcont.intervalIntegrable u v
  have hint_vb : IntervalIntegrable (fun x => g x - f x) MeasureTheory.volume v b :=
    hcont.intervalIntegrable v b
  have h1 : 0 ≤ ∫ x in a..u, (g x - f x) :=
    intervalIntegral.integral_nonneg hau fun x hx =>
      sub_nonneg.mpr (hle x ⟨hx.1, le_trans hx.2 (le_trans (le_of_lt huv) hvb)⟩)
  have h2 : (v - u) * δ ≤ ∫ x in u..v, (g x - f x) := by
    have hc : (v - u) * δ = ∫ _ in u..v, δ := by simp
    rw [hc]
    exact intervalIntegral.integral_mono_on (le_of_lt huv)
      (continuous_const.intervalIntegrable u v) hint_uv hsub_ge
  have h3 : 0 ≤ ∫ x in v..b, (g x - f x) :=
    intervalIntegral.integral_nonneg hvb fun x hx =>
      sub_nonneg.mpr (hle x ⟨le_trans hau (le_trans (le_of_lt huv) hx.1), hx.2⟩)
  have hsplit :
      (∫ x in a..b, (g x - f x)) =
        ((∫ x in a..u, (g x - f x)) + ∫ x in u..v, (g x - f x)) + ∫ x in v..b, (g x - f x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_au hint_uv,
        intervalIntegral.integral_add_adjacent_intervals (hint_au.trans hint_uv) hint_vb]
  have hpos_int : 0 < ∫ x in a..b, (g x - f x) := by
    rw [hsplit]
    have hvu_pos : 0 < (v - u) * δ := mul_pos (by linarith) hδ
    linarith
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable a b) (hf.intervalIntegrable a b)]
    at hpos_int
  linarith

/-- Pure rational right-endpoint Riemann sum strictly upper-bounds `JInt r n`
for every `r ≥ 1`, `n ≥ 1`, and grid size `G ≥ 1`. -/
theorem JInt_lt_right_riemann_sum {r n G : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hG : 1 ≤ G) :
    JInt r n < (1 / (G : ℝ)) * ∑ k ∈ Finset.Icc 1 G, jIntegrand r n ((k : ℝ) / (G : ℝ)) := by
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (by omega : 0 < G)
  have hG_ne : (G : ℝ) ≠ 0 := ne_of_gt hG_pos
  let a : ℕ → ℝ := fun k => (k : ℝ) / (G : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have haG : a G = 1 := by simp [a, div_self hG_ne]
  have hpart :
      JInt r n = ∑ k ∈ Finset.range G, ∫ w in a k..a (k + 1), jIntegrand r n w := by
    unfold JInt
    rw [← ha0, ← haG, ← intervalIntegral.sum_integral_adjacent_intervals]
    intro k _hk
    exact (continuous_jIntegrand r n).intervalIntegrable (a k) (a (k + 1))
  rw [hpart]
  have hterm_lt :
      ∀ k ∈ Finset.range G,
        (∫ w in a k..a (k + 1), jIntegrand r n w) <
          (1 / (G : ℝ)) * jIntegrand r n (a (k + 1)) := by
    intro k hk
    have hk_lt : k < G := Finset.mem_range.mp hk
    have hak_lt : a k < a (k + 1) := by
      dsimp only [a]
      exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) hG_pos
    have hak_icc : ∀ x ∈ Set.Icc (a k) (a (k + 1)), x ∈ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      refine ⟨le_trans (by dsimp only [a]; positivity) hx.1, le_trans hx.2 ?_⟩
      dsimp only [a]
      rw [div_le_one hG_pos]
      exact_mod_cast hk_lt
    have hlt_int := integral_lt_of_continuous_le_exists_lt hak_lt
      (continuous_jIntegrand r n) continuous_const
      (fun x hx => by
        rcases eq_or_lt_of_le hx.2 with rfl | hlt_x
        · exact le_rfl
        · exact le_of_lt (strictMonoOn_jIntegrand hr hn
            (hak_icc x hx) (hak_icc (a (k + 1)) ⟨le_of_lt hak_lt, le_rfl⟩) hlt_x))
      ⟨le_rfl, le_of_lt hak_lt⟩
      (strictMonoOn_jIntegrand hr hn
        (hak_icc (a k) ⟨le_rfl, le_of_lt hak_lt⟩)
        (hak_icc (a (k + 1)) ⟨le_of_lt hak_lt, le_rfl⟩) hak_lt)
    have hconst_int :
        (∫ _ in a k..a (k + 1), jIntegrand r n (a (k + 1))) =
          (1 / (G : ℝ)) * jIntegrand r n (a (k + 1)) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [a]
      push_cast
      field_simp
      ring
    rwa [hconst_int] at hlt_int
  have hsum_lt :
      (∑ k ∈ Finset.range G, ∫ w in a k..a (k + 1), jIntegrand r n w) <
        ∑ k ∈ Finset.range G, (1 / (G : ℝ)) * jIntegrand r n (a (k + 1)) :=
    Finset.sum_lt_sum (fun k hk => le_of_lt (hterm_lt k hk))
      ⟨0, Finset.mem_range.mpr (by omega), hterm_lt 0 (Finset.mem_range.mpr (by omega))⟩
  rw [← Finset.mul_sum] at hsum_lt
  have hreindex :
      (∑ k ∈ Finset.range G, jIntegrand r n (a (k + 1))) =
        ∑ k ∈ Finset.Icc 1 G, jIntegrand r n ((k : ℝ) / (G : ℝ)) := by
    have h1 : Finset.Icc 1 G = (Finset.range G).map ⟨fun k => k + 1, Nat.succ_injective⟩ := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
      constructor
      · intro hm
        exact ⟨m - 1, by omega, by dsimp; omega⟩
      · rintro ⟨k, hk, rfl⟩
        dsimp; omega
    rw [h1, Finset.sum_map]
    rfl
  rwa [hreindex] at hsum_lt

theorem JInt_pos {r n : ℕ} (_hr : 1 ≤ r) (_hn : 1 ≤ n) : 0 < JInt r n := by
  unfold JInt
  have hlt := integral_lt_of_continuous_le_exists_lt (by norm_num : (0 : ℝ) < 1)
    continuous_const (continuous_jIntegrand r n)
    (fun w hw => by
      unfold jIntegrand
      have hs := weierstrassSin_nonneg hw.1
      have hw_p : 0 ≤ w ^ (r - 1) := pow_nonneg hw.1 _
      positivity)
    (x₀ := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
    (by
      unfold jIntegrand weierstrassSin
      positivity)
  simpa using hlt

theorem mul_JInt_lt_one {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (r : ℝ) * JInt r n < 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlt := integral_lt_of_continuous_le_exists_lt (by norm_num : (0 : ℝ) < 1)
    (f := fun w => (r : ℝ) * jIntegrand r n w)
    (g := fun w => (r : ℝ) * w ^ (r - 1))
    (continuous_const.mul (continuous_jIntegrand r n))
    (continuous_const.mul (continuous_pow (r - 1)))
    (fun w hw => by
      unfold jIntegrand
      have hs0 := weierstrassSin_nonneg hw.1
      have hs1 := weierstrassSin_le_one w
      have hsp : weierstrassSin w ^ n ≤ 1 := pow_le_one₀ hs0 hs1
      have hwp : 0 ≤ w ^ (r - 1) := pow_nonneg hw.1 _
      have h1 : weierstrassSin w ^ n * w ^ (r - 1) ≤ w ^ (r - 1) := by
        simpa using mul_le_mul_of_nonneg_right hsp hwp
      exact mul_le_mul_of_nonneg_left h1 (le_of_lt hr_pos))
    (x₀ := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
    (by
      unfold jIntegrand
      have hs_lt := (weierstrassSin_Ioo (w := 1 / 2) ⟨by norm_num, by norm_num⟩).2
      have hs_nn := weierstrassSin_nonneg (w := 1 / 2) (by norm_num)
      have hpow_lt : weierstrassSin (1 / 2) ^ n < 1 := pow_lt_one₀ hs_nn hs_lt (by omega)
      have hwp_pos : 0 < (1 / 2 : ℝ) ^ (r - 1) := by positivity
      have h1 : weierstrassSin (1 / 2) ^ n * (1 / 2 : ℝ) ^ (r - 1) < (1 / 2 : ℝ) ^ (r - 1) := by
        simpa using mul_lt_mul_of_pos_right hpow_lt hwp_pos
      exact mul_lt_mul_of_pos_left h1 hr_pos)
  have hint_lhs :
      (∫ w in (0 : ℝ)..1, (r : ℝ) * jIntegrand r n w) = (r : ℝ) * JInt r n := by
    unfold JInt
    exact intervalIntegral.integral_const_mul (r : ℝ) _
  have hint_rhs : (∫ w in (0 : ℝ)..1, (r : ℝ) * w ^ (r - 1)) = 1 := by
    have hd : ∀ w ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ r) ((r : ℝ) * w ^ (r - 1)) w :=
      fun w _ => hasDerivAt_pow r w
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (continuous_pow (r - 1))).intervalIntegrable 0 1)]
    rw [one_pow, zero_pow (by omega : r ≠ 0), sub_zero]
  rwa [hint_lhs, hint_rhs] at hlt

theorem JInt_strictAnti_n {r n : ℕ} (_hr : 1 ≤ r) (_hn : 1 ≤ n) :
    JInt r (n + 1) < JInt r n := by
  unfold JInt
  exact integral_lt_of_continuous_le_exists_lt (by norm_num : (0 : ℝ) < 1)
    (continuous_jIntegrand r (n + 1)) (continuous_jIntegrand r n)
    (fun w hw => by
      unfold jIntegrand
      rw [pow_succ]
      have hs0 := weierstrassSin_nonneg hw.1
      have hs1 := weierstrassSin_le_one w
      have hwp : 0 ≤ w ^ (r - 1) := pow_nonneg hw.1 _
      have hsn : 0 ≤ weierstrassSin w ^ n := pow_nonneg hs0 n
      have h1 : weierstrassSin w ^ n * weierstrassSin w ≤ weierstrassSin w ^ n :=
        mul_le_of_le_one_right hsn hs1
      exact mul_le_mul_of_nonneg_right h1 hwp)
    (x₀ := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
    (by
      unfold jIntegrand
      rw [pow_succ]
      have hs_ioo := weierstrassSin_Ioo (w := 1 / 2) ⟨by norm_num, by norm_num⟩
      have hsn_pos : 0 < weierstrassSin (1 / 2) ^ n := pow_pos hs_ioo.1 n
      have hwp_pos : 0 < (1 / 2 : ℝ) ^ (r - 1) := by positivity
      have h1 : weierstrassSin (1 / 2) ^ n * weierstrassSin (1 / 2) < weierstrassSin (1 / 2) ^ n :=
        mul_lt_of_lt_one_right hsn_pos hs_ioo.2
      exact mul_lt_mul_of_pos_right h1 hwp_pos)

/-! ## 2. Two-Term Recurrence, `r = 1` Evaluations, & Parity Dichotomy -/

/-- Exact two-term recurrence `(n + r) J_r(n) - n J_{r+1}(n+1) = 1`
for all integers `r ≥ 1` and `n ≥ 1`. -/
theorem JInt_two_term_recurrence {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    ((n + r : ℕ) : ℝ) * JInt r n - (n : ℝ) * JInt (r + 1) (n + 1) = 1 := by
  let F : ℝ → ℝ := fun w => weierstrassSin w ^ n * w ^ r
  let f' : ℝ → ℝ :=
    fun w => ((n + r : ℕ) : ℝ) * jIntegrand r n w - (n : ℝ) * jIntegrand (r + 1) (n + 1) w
  have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f' w) w := by
    intro w _hw
    have hd1 :
        HasDerivAt (fun x => weierstrassSin x ^ n)
          ((n : ℝ) * weierstrassSin w ^ (n - 1) * (2 * (1 - w ^ 2) / (1 + w ^ 2) ^ 2)) w :=
      (hasDerivAt_weierstrassSin w).pow n
    have hd2 : HasDerivAt (fun x : ℝ => x ^ r) ((r : ℝ) * w ^ (r - 1)) w :=
      hasDerivAt_pow r w
    have hmul := hd1.mul hd2
    convert hmul using 1
    dsimp only [f', jIntegrand]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hws : w * (2 * (1 - w ^ 2) / (1 + w ^ 2) ^ 2) =
        weierstrassSin w - weierstrassSin w ^ 2 * w := by
      unfold weierstrassSin
      have hw2_ne : 1 + w ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    push_cast
    calc (((n' : ℝ) + 1 + ((r' : ℝ) + 1)) * (weierstrassSin w ^ (n' + 1) * w ^ r') -
            ((n' : ℝ) + 1) * (weierstrassSin w ^ (n' + 1 + 1) * w ^ (r' + 1)))
        = ((n' : ℝ) + 1) * weierstrassSin w ^ n' * (weierstrassSin w - weierstrassSin w ^ 2 * w) *
              w ^ r' +
            weierstrassSin w ^ (n' + 1) * (((r' : ℝ) + 1) * w ^ r') := by
          rw [pow_succ (weierstrassSin w) (n' + 1), pow_succ (weierstrassSin w) n',
              pow_succ w r']
          ring
      _ = ((n' : ℝ) + 1) * weierstrassSin w ^ n' * (w * (2 * (1 - w ^ 2) / (1 + w ^ 2) ^ 2)) *
              w ^ r' +
            weierstrassSin w ^ (n' + 1) * (((r' : ℝ) + 1) * w ^ r') := by rw [← hws]
      _ = ((n' : ℝ) + 1) * weierstrassSin w ^ n' * (2 * (1 - w ^ 2) / (1 + w ^ 2) ^ 2) *
              w ^ (r' + 1) +
            weierstrassSin w ^ (n' + 1) * (((r' : ℝ) + 1) * w ^ r') := by
          rw [pow_succ w r']; ring
  have hint1 : IntervalIntegrable (fun w => ((n + r : ℕ) : ℝ) * jIntegrand r n w)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_jIntegrand r n)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun w => (n : ℝ) * jIntegrand (r + 1) (n + 1) w)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_jIntegrand (r + 1) (n + 1))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hftc
  have hF1 : F 1 = 1 := by simp [F, weierstrassSin]; norm_num
  have hF0 : F 0 = 0 := by
    simp [F, weierstrassSin, zero_pow (by omega : r ≠ 0)]
  rw [hF1, hF0, sub_zero] at hftc
  exact hftc

/-- Base evaluation `J_1(1) = log 2`. -/
theorem JInt_one_one : JInt 1 1 = Real.log 2 := by
  unfold JInt jIntegrand weierstrassSin
  have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Real.log (1 + x ^ 2)) ((2 * w / (1 + w ^ 2)) ^ 1 * w ^ 0) w := by
    intro w _hw
    have hp : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * w) w := by
      simpa using (hasDerivAt_pow 2 w).const_add (1 : ℝ)
    have hlog := hp.log (by positivity)
    convert hlog using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_jIntegrand 1 1).intervalIntegrable 0 1)]
  norm_num

/-- Base even evaluation `J_1(2) = π / 2 - 1`. -/
theorem JInt_one_two : JInt 1 2 = Real.pi / 2 - 1 := by
  unfold JInt jIntegrand
  let F : ℝ → ℝ := fun x => 2 * Real.arctan x - weierstrassSin x
  have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (weierstrassSin w ^ 2 * w ^ 0) w := by
    intro w _hw
    have ha : HasDerivAt (fun x : ℝ => 2 * Real.arctan x) (2 * (1 / (1 + w ^ 2))) w :=
      (Real.hasDerivAt_arctan w).const_mul 2
    have hb := hasDerivAt_weierstrassSin w
    convert ha.sub hb using 1
    unfold weierstrassSin
    have hw2_ne : 1 + w ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_jIntegrand 1 2).intervalIntegrable 0 1)]
  have hatan1 : Real.arctan 1 = Real.pi / 4 := by
    rw [← Real.tan_pi_div_four]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  dsimp only [F, weierstrassSin]
  rw [hatan1, Real.arctan_zero]
  ring

/-- Exact rational antiderivative step for `J_1(k)` (`k ≥ 3`):
`(k - 2) J_1(k) - (k - 3) J_1(k - 2) = 1 / (k - 1)`. -/
theorem JInt_one_step_two {k : ℕ} (hk : 3 ≤ k) :
    ((k : ℝ) - 2) * JInt 1 k - ((k : ℝ) - 3) * JInt 1 (k - 2) = 1 / ((k : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hm1_ne : (m : ℝ) + 2 ≠ 0 := ne_of_gt hm1_pos
  let B : ℝ := -2 * (m : ℝ) / ((m : ℝ) + 2)
  let R : ℝ → ℝ :=
    fun w => (2 : ℝ) ^ m * (2 * w ^ (m + 4) + B * w ^ (m + 2)) / (1 + w ^ 2) ^ (m + 2)
  let rhs : ℝ → ℝ :=
    fun w => (((m + 3 : ℕ) : ℝ) - 2) * jIntegrand 1 (m + 3) w -
             (((m + 3 : ℕ) : ℝ) - 3) * jIntegrand 1 (m + 1) w
  have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt R (rhs w) w := by
    intro w _hw
    have hnum :
        HasDerivAt (fun x : ℝ => (2 : ℝ) ^ m * (2 * x ^ (m + 4) + B * x ^ (m + 2)))
          ((2 : ℝ) ^ m *
            (2 * ((m + 4 : ℕ) : ℝ) * w ^ (m + 3) + B * ((m + 2 : ℕ) : ℝ) * w ^ (m + 1))) w := by
      have hp1 : HasDerivAt (fun x : ℝ => 2 * x ^ (m + 4))
          (2 * (((m + 4 : ℕ) : ℝ) * w ^ (m + 3))) w :=
        (hasDerivAt_pow (m + 4) w).const_mul 2
      have hp2 : HasDerivAt (fun x : ℝ => B * x ^ (m + 2))
          (B * (((m + 2 : ℕ) : ℝ) * w ^ (m + 1))) w :=
        (hasDerivAt_pow (m + 2) w).const_mul B
      have hsum := (hp1.add hp2).const_mul ((2 : ℝ) ^ m)
      convert hsum using 1
      ring
    have hden :
        HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ (m + 2))
          (((m + 2 : ℕ) : ℝ) * (1 + w ^ 2) ^ (m + 1) * (2 * w)) w := by
      have hq : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * w) w := by
        simpa using (hasDerivAt_pow 2 w).const_add (1 : ℝ)
      exact hq.pow (m + 2)
    have hdiv := hnum.div hden (by positivity)
    convert hdiv using 1
    dsimp only [rhs, jIntegrand, weierstrassSin, B]
    simp only [div_pow, mul_pow]
    have hp_w1 : w ^ (m + 1) = w ^ m * w := by rw [pow_succ]
    have hp_w2 : w ^ (m + 2) = w ^ m * w ^ 2 := by rw [pow_add]
    have hp_w3 : w ^ (m + 3) = w ^ m * w ^ 3 := by rw [pow_add]
    have hp_w4 : w ^ (m + 4) = w ^ m * w ^ 4 := by rw [pow_add]
    have hp_21 : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := by rw [pow_succ]
    have hp_23 : (2 : ℝ) ^ (m + 3) = (2 : ℝ) ^ m * 8 := by rw [pow_add]; norm_num
    have hp_d1 : (1 + w ^ 2) ^ (m + 1) = (1 + w ^ 2) ^ m * (1 + w ^ 2) := by rw [pow_succ]
    have hp_d2 : (1 + w ^ 2) ^ (m + 2) = (1 + w ^ 2) ^ m * (1 + w ^ 2) ^ 2 := by rw [pow_add]
    have hp_d3 : (1 + w ^ 2) ^ (m + 3) = (1 + w ^ 2) ^ m * (1 + w ^ 2) ^ 3 := by rw [pow_add]
    rw [hp_w1, hp_w2, hp_w3, hp_w4, hp_21, hp_23, hp_d1, hp_d2, hp_d3]
    have hdm_ne : (1 + w ^ 2) ^ m ≠ 0 := by positivity
    have hw2_ne : 1 + w ^ 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hint1 : IntervalIntegrable
      (fun w => (((m + 3 : ℕ) : ℝ) - 2) * jIntegrand 1 (m + 3) w) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_jIntegrand 1 (m + 3))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun w => (((m + 3 : ℕ) : ℝ) - 3) * jIntegrand 1 (m + 1) w) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_jIntegrand 1 (m + 1))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hftc
  have hR0 : R 0 = 0 := by
    dsimp only [R]
    rw [zero_pow (by omega), zero_pow (by omega)]
    simp
  have hR1 : R 1 = 1 / (((m + 3 : ℕ) : ℝ) - 1) := by
    dsimp only [R, B]
    simp only [one_pow, mul_one]
    push_cast
    have hpow : (1 + (1 : ℝ)) ^ (m + 2) = (2 : ℝ) ^ m * 4 := by
      rw [show (1 + (1 : ℝ)) = 2 by norm_num, pow_add]; norm_num
    rw [hpow, show (m : ℝ) + 3 - 1 = (m : ℝ) + 2 by ring]
    have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  have hsub_idx : m + 3 - 2 = m + 1 := by omega
  rw [hsub_idx]
  rw [hR1, hR0, sub_zero] at hftc
  exact hftc

lemma centralBinom_succ_mul (m : ℕ) :
    (m + 1) * Nat.choose (2 * m + 2) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
  have h1 : Nat.choose (2 * m + 2) (m + 1) * (m + 1) = (2 * m + 2) * Nat.choose (2 * m + 1) m :=
    (Nat.add_one_mul_choose_eq (2 * m + 1) m).symm
  have h2 : Nat.choose (2 * m + 1) m * (m + 1) = (2 * m + 1) * Nat.choose (2 * m) m := by
    have hsub : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m :=
      Nat.choose_symm_of_eq_add (n := 2 * m + 1) (a := m + 1) (b := m) (by omega)
    have h3 := (Nat.add_one_mul_choose_eq (2 * m) m).symm
    rw [hsub] at h3
    exact h3
  have hmul :
      ((m + 1) * Nat.choose (2 * m + 2) (m + 1)) * (m + 1) =
        (2 * (2 * m + 1) * Nat.choose (2 * m) m) * (m + 1) := by
    calc ((m + 1) * Nat.choose (2 * m + 2) (m + 1)) * (m + 1)
        = (Nat.choose (2 * m + 2) (m + 1) * (m + 1)) * (m + 1) := by ring
      _ = ((2 * m + 2) * Nat.choose (2 * m + 1) m) * (m + 1) := by rw [h1]
      _ = 2 * (m + 1) * (Nat.choose (2 * m + 1) m * (m + 1)) := by ring
      _ = 2 * (m + 1) * ((2 * m + 1) * Nat.choose (2 * m) m) := by rw [h2]
      _ = (2 * (2 * m + 1) * Nat.choose (2 * m) m) * (m + 1) := by ring
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m + 1) hmul

/-- Exact rational closed-form evaluation of `J_1(2m + 1)` for every `m ≥ 1`. -/
theorem JInt_one_odd {m : ℕ} (hm : 1 ≤ m) :
    JInt 1 (2 * m + 1) =
      (4 : ℝ) ^ m / (2 * (m : ℝ) * (Nat.choose (2 * m) m : ℝ)) - 1 / (2 * (m : ℝ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  induction d with
  | zero =>
      have h3 := JInt_one_step_two (k := 3) (by omega)
      have hc2 : Nat.choose 2 1 = 2 := by decide
      simp only [Nat.zero_add, Nat.mul_one, hc2] at h3 ⊢
      norm_num at h3 ⊢
      linarith
  | succ k ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hprev := ih hk1
      let m' : ℕ := k + 1
      change JInt 1 (2 * (m' + 1) + 1) =
        (4 : ℝ) ^ (m' + 1) / (2 * ((m' + 1 : ℕ) : ℝ) * (Nat.choose (2 * (m' + 1)) (m' + 1) : ℝ)) -
          1 / (2 * ((m' + 1 : ℕ) : ℝ))
      have hstep := JInt_one_step_two (k := 2 * m' + 3) (by omega)
      have hsub : 2 * m' + 3 - 2 = 2 * m' + 1 := by omega
      have hidx : 2 * (m' + 1) + 1 = 2 * m' + 3 := by omega
      rw [hsub] at hstep
      rw [hidx]
      have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hk1
      have hc_pos : (0 : ℝ) < (Nat.choose (2 * m') m' : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : m' ≤ 2 * m')
      have hc_next_pos : (0 : ℝ) < (Nat.choose (2 * (m' + 1)) (m' + 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : m' + 1 ≤ 2 * (m' + 1))
      have hbinom_r :
          ((m' + 1 : ℕ) : ℝ) * (Nat.choose (2 * (m' + 1)) (m' + 1) : ℝ) =
            2 * (2 * (m' : ℝ) + 1) * (Nat.choose (2 * m') m' : ℝ) := by
        have hb := centralBinom_succ_mul m'
        have h2m : 2 * (m' + 1) = 2 * m' + 2 := by omega
        rw [h2m]
        exact_mod_cast hb
      have h2m1_pos : (0 : ℝ) < 2 * (m' : ℝ) + 1 := by positivity
      have hlhs :
          (2 * (m' : ℝ) + 1) * JInt 1 (2 * m' + 3) =
            2 * (m' : ℝ) * JInt 1 (2 * m' + 1) + 1 / (2 * (m' : ℝ) + 2) := by
        push_cast at hstep
        have hden_eq : (2 * (m' : ℝ) + 3 - 1) = 2 * (m' : ℝ) + 2 := by ring
        rw [hden_eq] at hstep
        linarith
      have hprev_mul :
          2 * (m' : ℝ) * JInt 1 (2 * m' + 1) =
            (4 : ℝ) ^ m' / (Nat.choose (2 * m') m' : ℝ) - 1 := by
        change JInt 1 (2 * m' + 1) =
          (4 : ℝ) ^ m' / (2 * (m' : ℝ) * (Nat.choose (2 * m') m' : ℝ)) - 1 / (2 * (m' : ℝ))
          at hprev
        rw [hprev]
        field_simp
      rw [hprev_mul] at hlhs
      have hrhs_mul :
          (2 * (m' : ℝ) + 1) *
              ((4 : ℝ) ^ (m' + 1) /
                  (2 * ((m' + 1 : ℕ) : ℝ) * (Nat.choose (2 * (m' + 1)) (m' + 1) : ℝ)) -
                1 / (2 * ((m' + 1 : ℕ) : ℝ))) =
            (4 : ℝ) ^ m' / (Nat.choose (2 * m') m' : ℝ) - 1 + 1 / (2 * (m' : ℝ) + 2) := by
        have hterm1 :
            (2 * (m' : ℝ) + 1) *
                ((4 : ℝ) ^ (m' + 1) /
                  (2 * ((m' + 1 : ℕ) : ℝ) * (Nat.choose (2 * (m' + 1)) (m' + 1) : ℝ))) =
              (4 : ℝ) ^ m' / (Nat.choose (2 * m') m' : ℝ) := by
          have hden :
              2 * ((m' + 1 : ℕ) : ℝ) * (Nat.choose (2 * (m' + 1)) (m' + 1) : ℝ) =
                4 * (2 * (m' : ℝ) + 1) * (Nat.choose (2 * m') m' : ℝ) := by
            linarith [hbinom_r]
          rw [hden, pow_succ]
          field_simp
        have hterm2 :
            (2 * (m' : ℝ) + 1) * (1 / (2 * ((m' + 1 : ℕ) : ℝ))) =
              1 - 1 / (2 * (m' : ℝ) + 2) := by
          push_cast
          field_simp
          ring
        linarith
      nlinarith

/-- Exact evaluation of `J_1(2m)` for every `m ≥ 1`. -/
theorem JInt_one_even {m : ℕ} (hm : 1 ≤ m) :
    JInt 1 (2 * m) =
      (Nat.choose (2 * m - 2) (m - 1) : ℝ) / (2 : ℝ) ^ (2 * m - 1) * Real.pi -
        1 / (2 * (m : ℝ) - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  induction d with
  | zero =>
      simp only [Nat.zero_add, Nat.mul_one, Nat.sub_self, Nat.choose_zero_right]
      rw [JInt_one_two]
      norm_num
      ring
  | succ k ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hprev := ih hk1
      let m' : ℕ := k + 1
      change JInt 1 (2 * (m' + 1)) =
        (Nat.choose (2 * (m' + 1) - 2) ((m' + 1) - 1) : ℝ) /
            (2 : ℝ) ^ (2 * (m' + 1) - 1) * Real.pi -
          1 / (2 * ((m' + 1 : ℕ) : ℝ) - 1)
      have hstep := JInt_one_step_two (k := 2 * m' + 2) (by omega)
      have hsub1 : 2 * m' + 2 - 2 = 2 * m' := by omega
      have hsub2 : 2 * (m' + 1) - 2 = 2 * m' := by omega
      have hsub3 : (m' + 1) - 1 = m' := by omega
      have hsub4 : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
      have hidx : 2 * (m' + 1) = 2 * m' + 2 := by omega
      rw [hsub1] at hstep
      rw [hsub2, hsub3, hsub4, hidx]
      dsimp only [m'] at hstep ⊢
      let j : ℕ := k
      have hbinom_j :
          ((j + 1 : ℕ) : ℝ) * (Nat.choose (2 * (j + 1)) (j + 1) : ℝ) =
            2 * (2 * (j : ℝ) + 1) * (Nat.choose (2 * j) j : ℝ) := by
        have hb := centralBinom_succ_mul j
        have h2j : 2 * (j + 1) = 2 * j + 2 := by omega
        rw [h2j]
        exact_mod_cast hb
      have hsub_j1 : 2 * (j + 1) - 2 = 2 * j := by omega
      have hsub_j2 : (j + 1) - 1 = j := by omega
      have hsub_j3 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      change JInt 1 (2 * (j + 1)) =
        (Nat.choose (2 * (j + 1) - 2) ((j + 1) - 1) : ℝ) /
            (2 : ℝ) ^ (2 * (j + 1) - 1) * Real.pi -
          1 / (2 * ((j + 1 : ℕ) : ℝ) - 1) at hprev
      rw [hsub_j1, hsub_j2, hsub_j3] at hprev
      push_cast at hstep hprev hbinom_j ⊢
      have hden_a : 2 * ((k : ℝ) + 1) + 2 - 1 = 2 * (k : ℝ) + 3 := by ring
      have hden_b : 2 * ((j : ℝ) + 1) - 1 = 2 * (j : ℝ) + 1 := by ring
      rw [hden_a] at hstep
      rw [hden_b] at hprev
      have hlin_j :
          (2 * (j : ℝ) + 2) * JInt 1 (2 * (j + 1) + 2) =
            (2 * (j : ℝ) + 1) * JInt 1 (2 * (j + 1)) + 1 / (2 * (j : ℝ) + 3) := by
        dsimp only [j]
        linarith
      rw [hprev] at hlin_j
      have hpow2 : (2 : ℝ) ^ (2 * (j + 1) + 1) = 4 * (2 : ℝ) ^ (2 * j + 1) := by
        have he : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
        rw [he, pow_add]; norm_num; ring
      rw [hpow2]
      have h2j1_pos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
      have h2j2_pos : (0 : ℝ) < 2 * (j : ℝ) + 2 := by positivity
      have h2j3_pos : (0 : ℝ) < 2 * (j : ℝ) + 3 := by positivity
      have hp2_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * j + 1) := by positivity
      suffices hmul_eq :
          (2 * (j : ℝ) + 2) * JInt 1 (2 * (j + 1) + 2) =
            (2 * (j : ℝ) + 2) *
              ((Nat.choose (2 * (j + 1)) (j + 1) : ℝ) / (4 * (2 : ℝ) ^ (2 * j + 1)) * Real.pi -
                1 / (2 * (j : ℝ) + 3)) by
        have hden_goal : 2 * ((k : ℝ) + 1 + 1) - 1 = 2 * (j : ℝ) + 3 := by dsimp only [j]; ring
        rw [hden_goal]
        dsimp only [j] at hmul_eq h2j2_pos ⊢
        nlinarith
      rw [hlin_j]
      have hpi_term :
          (2 * (j : ℝ) + 2) *
              ((Nat.choose (2 * (j + 1)) (j + 1) : ℝ) / (4 * (2 : ℝ) ^ (2 * j + 1)) * Real.pi) =
            (2 * (j : ℝ) + 1) *
              ((Nat.choose (2 * j) j : ℝ) / (2 : ℝ) ^ (2 * j + 1) * Real.pi) := by
        field_simp
        nlinarith [hbinom_j]
      have hrat_term :
          -(2 * (j : ℝ) + 2) * (1 / (2 * (j : ℝ) + 3)) =
            -(2 * (j : ℝ) + 1) * (1 / (2 * (j : ℝ) + 1)) + 1 / (2 * (j : ℝ) + 3) := by
        field_simp
        ring
      rw [mul_sub, mul_sub]
      linarith

/-- Full 2D parity rationality/irrationality dichotomy for `J_r(n)` across
all integers `n > r ≥ 1`. -/
theorem JInt_parity_dichotomy {r n : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    (n % 2 = r % 2 → ∃ q : ℚ, JInt r n = (q : ℝ)) ∧
      (n % 2 ≠ r % 2 →
        (∃ a b : ℚ, 0 < b ∧ JInt r n = (a : ℝ) + (b : ℝ) * Real.pi) ∧ Irrational (JInt r n)) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  induction k generalizing n with
  | zero =>
      simp only [Nat.zero_add] at hrn ⊢
      refine ⟨fun hpar => ?_, fun hpar => ?_⟩
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        have hm1 : 1 ≤ m := by omega
        refine ⟨(4 : ℚ) ^ m / (2 * (m : ℚ) * (Nat.choose (2 * m) m : ℚ)) - 1 / (2 * (m : ℚ)), ?_⟩
        rw [JInt_one_odd hm1]
        push_cast
        rfl
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
        have hm1 : 1 ≤ m := by omega
        let a : ℚ := -1 / (2 * (m : ℚ) - 1)
        let b : ℚ := (Nat.choose (2 * m - 2) (m - 1) : ℚ) / (2 : ℚ) ^ (2 * m - 1)
        have hb_pos : 0 < b := by
          dsimp only [b]
          have hc : 0 < Nat.choose (2 * m - 2) (m - 1) := Nat.choose_pos (by omega)
          have hc_q : (0 : ℚ) < (Nat.choose (2 * m - 2) (m - 1) : ℚ) := by exact_mod_cast hc
          positivity
        have heq : JInt 1 (2 * m) = (a : ℝ) + (b : ℝ) * Real.pi := by
          rw [JInt_one_even hm1]
          dsimp only [a, b]
          push_cast
          ring
        refine ⟨⟨a, b, hb_pos, heq⟩, ?_⟩
        rw [heq]
        exact Irrational.ratCast_add a (irrational_pi.ratCast_mul (ne_of_gt hb_pos))
  | succ j ih =>
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hrec := JInt_two_term_recurrence (r := j + 1) (n := n') (by omega) (by omega)
      have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (by omega : 0 < n')
      have hstep_eq :
          JInt (j + 1 + 1) (n' + 1) =
            (((n' + (j + 1) : ℕ) : ℝ) * JInt (j + 1) n' - 1) / (n' : ℝ) := by
        field_simp
        linarith
      have hprev := ih (n := n') (by omega) (by omega)
      refine ⟨fun hpar => ?_, fun hpar => ?_⟩
      · rcases hprev.1 (by omega) with ⟨q₀, hq₀⟩
        refine ⟨(((n' + (j + 1) : ℕ) : ℚ) * q₀ - 1) / (n' : ℚ), ?_⟩
        rw [hstep_eq, hq₀]
        push_cast
        rfl
      · rcases (hprev.2 (by omega)).1 with ⟨a₀, b₀, hb₀_pos, hab₀⟩
        let a₁ : ℚ := (((n' + (j + 1) : ℕ) : ℚ) * a₀ - 1) / (n' : ℚ)
        let b₁ : ℚ := (((n' + (j + 1) : ℕ) : ℚ) * b₀) / (n' : ℚ)
        have hb₁_pos : 0 < b₁ := by
          dsimp only [b₁]
          have hn'_q : (0 : ℚ) < (n' : ℚ) := by exact_mod_cast (by omega : 0 < n')
          have hnj_q : (0 : ℚ) < ((n' + (j + 1) : ℕ) : ℚ) := by
            exact_mod_cast (by omega : 0 < n' + (j + 1))
          positivity
        have heq₁ : JInt (j + 1 + 1) (n' + 1) = (a₁ : ℝ) + (b₁ : ℝ) * Real.pi := by
          rw [hstep_eq, hab₀]
          dsimp only [a₁, b₁]
          push_cast
          field_simp
          ring
        refine ⟨⟨a₁, b₁, hb₁_pos, heq₁⟩, ?_⟩
        rw [heq₁]
        exact Irrational.ratCast_add a₁ (irrational_pi.ratCast_mul (ne_of_gt hb₁_pos))

/-! ## 3. Exact Weierstrass Martingale & First-Passage Lower Bound on `contAt` -/

lemma continuous_phiHitIntegrand (m k : ℕ) : Continuous (phiHitIntegrand m k) := by
  unfold phiHitIntegrand
  have hc1 : Continuous (fun w : ℝ => 2 * (1 - w ^ 2) / (1 + w ^ 2) ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun w => by positivity)
  exact ((continuous_weierstrassSin.pow (m - 1)).mul hc1).mul (continuous_pow k)

lemma phiHit_zero {m : ℕ} (hm : 1 ≤ m) : phiHit m 0 = 1 / (m : ℝ) := by
  unfold phiHit phiHitIntegrand
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let F : ℝ → ℝ := fun w => (1 / (m : ℝ)) * weierstrassSin w ^ m
  have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (weierstrassSin w ^ (m - 1) * (2 * (1 - w ^ 2) / (1 + w ^ 2) ^ 2) * w ^ 0) w := by
    intro w _hw
    have hd := ((hasDerivAt_weierstrassSin w).pow m).const_mul (1 / (m : ℝ))
    convert hd using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_phiHitIntegrand m 0).intervalIntegrable 0 1)]
  dsimp only [F, weierstrassSin]
  rw [mul_zero, zero_div, zero_pow (by omega : m ≠ 0)]
  norm_num

lemma phiHit_bounds {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    0 ≤ phiHit m k ∧ phiHit m k ≤ 1 / (m : ℝ) := by
  refine ⟨?_, ?_⟩
  · unfold phiHit
    refine intervalIntegral.integral_nonneg (by norm_num) fun w hw => ?_
    unfold phiHitIntegrand
    have hs0 := weierstrassSin_nonneg hw.1
    have h1w2 : 0 ≤ 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
    have hwp : 0 ≤ w ^ k := pow_nonneg hw.1 k
    positivity
  · rw [← phiHit_zero hm]
    unfold phiHit
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_phiHitIntegrand m k).intervalIntegrable 0 1)
      ((continuous_phiHitIntegrand m 0).intervalIntegrable 0 1)
      fun w hw => ?_
    unfold phiHitIntegrand
    have hs0 := weierstrassSin_nonneg hw.1
    have h1w2 : 0 ≤ 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
    have hwk1 : w ^ k ≤ 1 := pow_le_one₀ hw.1 hw.2
    have hbase_nn : 0 ≤ weierstrassSin w ^ (m - 1) * (2 * (1 - w ^ 2) / (1 + w ^ 2) ^ 2) := by
      positivity
    simpa using mul_le_of_le_one_right hbase_nn hwk1

/-- Exact harmonic (martingale) identity of `phiHit` across all interior states `k ≥ 1`. -/
theorem phiHit_martingale {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (phiHit (m + 1) (k - 1) + phiHit (m + 1) (k + 1)) / 2 = phiHit m k := by
  unfold phiHit
  have hint1 : IntervalIntegrable (phiHitIntegrand (m + 1) (k - 1)) MeasureTheory.volume 0 1 :=
    (continuous_phiHitIntegrand (m + 1) (k - 1)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (phiHitIntegrand (m + 1) (k + 1)) MeasureTheory.volume 0 1 :=
    (continuous_phiHitIntegrand (m + 1) (k + 1)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add hint1 hint2, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun w _hw => ?_
  unfold phiHitIntegrand
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hsw : weierstrassSin w * (1 + w ^ 2) / 2 = w := by
    unfold weierstrassSin
    have hw2_ne : 1 + w ^ 2 ≠ 0 := by positivity
    field_simp
  calc (weierstrassSin w ^ (m' + 1) * (2 * (1 - w ^ 2) / (1 + w ^ 2) ^ 2) * w ^ k' +
          weierstrassSin w ^ (m' + 1) * (2 * (1 - w ^ 2) / (1 + w ^ 2) ^ 2) * w ^ (k' + 1 + 1)) / 2
      = weierstrassSin w ^ m' * (2 * (1 - w ^ 2) / (1 + w ^ 2) ^ 2) * w ^ k' *
          (weierstrassSin w * (1 + w ^ 2) / 2) := by
        rw [pow_succ (weierstrassSin w) m', pow_succ w (k' + 1), pow_succ w k']
        ring
    _ = weierstrassSin w ^ m' * (2 * (1 - w ^ 2) / (1 + w ^ 2) ^ 2) * w ^ k' * w := by rw [hsw]
    _ = weierstrassSin w ^ m' * (2 * (1 - w ^ 2) / (1 + w ^ 2) ^ 2) * w ^ (k' + 1) := by
        rw [pow_succ w k']; ring

/-- Integration-by-parts link `phiHit n r = (1 - r J_r(n)) / n` for all `r, n ≥ 1`. -/
theorem phiHit_eq_one_sub_mul_JInt {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    phiHit n r = (1 - (r : ℝ) * JInt r n) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let F : ℝ → ℝ := fun w => (1 / (n : ℝ)) * weierstrassSin w ^ n * w ^ r
  let g : ℝ → ℝ := fun w => phiHitIntegrand n r w + ((r : ℝ) / (n : ℝ)) * jIntegrand r n w
  have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (g w) w := by
    intro w _hw
    have hd1 :
        HasDerivAt (fun x : ℝ => (1 / (n : ℝ)) * weierstrassSin x ^ n)
          ((1 / (n : ℝ)) * ((n : ℝ) * weierstrassSin w ^ (n - 1) *
            (2 * (1 - w ^ 2) / (1 + w ^ 2) ^ 2))) w :=
      ((hasDerivAt_weierstrassSin w).pow n).const_mul (1 / (n : ℝ))
    have hd2 : HasDerivAt (fun x : ℝ => x ^ r) ((r : ℝ) * w ^ (r - 1)) w :=
      hasDerivAt_pow r w
    convert hd1.mul hd2 using 1
    dsimp only [g, phiHitIntegrand, jIntegrand]
    field_simp
  have hint1 : IntervalIntegrable (phiHitIntegrand n r) MeasureTheory.volume 0 1 :=
    (continuous_phiHitIntegrand n r).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun w => ((r : ℝ) / (n : ℝ)) * jIntegrand r n w)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_jIntegrand r n)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul] at hftc
  have hF1 : F 1 = 1 / (n : ℝ) := by simp [F, weierstrassSin]; ring
  have hF0 : F 0 = 0 := by simp [F, weierstrassSin, zero_pow (by omega : r ≠ 0)]
  rw [hF1, hF0, sub_zero] at hftc
  change phiHit n r + (r : ℝ) / (n : ℝ) * JInt r n = 1 / (n : ℝ) at hftc
  field_simp at hftc ⊢
  linarith

/-- Stopped harmonic submartingale envelope at target excess `sStar > 0`. -/
noncomputable def hitLowerProc (sStar : ℤ) (m : ℕ) (S : ℤ) : ℝ :=
  if S < sStar then
    1 / 2 + (sStar : ℝ) / 2 * phiHit m (sStar - S).toNat
  else
    1 / 2 + (S : ℝ) / (2 * (m : ℝ))

lemma hitLowerProc_at_target {sStar : ℤ} {m : ℕ} (hm : 1 ≤ m) :
    hitLowerProc sStar m sStar = 1 / 2 + (sStar : ℝ) / 2 * phiHit m 0 := by
  unfold hitLowerProc
  simp only [lt_irrefl, ↓reduceIte]
  rw [phiHit_zero hm]
  ring

lemma hitLowerProc_martingale_below {sStar : ℤ} {m : ℕ} {S : ℤ}
    (hm : 1 ≤ m) (hS : S < sStar) :
    (hitLowerProc sStar (m + 1) (S + 1) + hitLowerProc sStar (m + 1) (S - 1)) / 2 =
      hitLowerProc sStar m S := by
  let k : ℕ := (sStar - S).toNat
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have h_curr : hitLowerProc sStar m S = 1 / 2 + (sStar : ℝ) / 2 * phiHit m k := by
    unfold hitLowerProc
    simp [hS, k]
  have h_dn :
      hitLowerProc sStar (m + 1) (S - 1) = 1 / 2 + (sStar : ℝ) / 2 * phiHit (m + 1) (k + 1) := by
    have hlt_dn : S - 1 < sStar := by omega
    have hnat_dn : (sStar - (S - 1)).toNat = k + 1 := by dsimp only [k]; omega
    unfold hitLowerProc
    simp [hlt_dn, hnat_dn]
  have h_up :
      hitLowerProc sStar (m + 1) (S + 1) = 1 / 2 + (sStar : ℝ) / 2 * phiHit (m + 1) (k - 1) := by
    by_cases hlt_up : S + 1 < sStar
    · have hnat_up : (sStar - (S + 1)).toNat = k - 1 := by dsimp only [k]; omega
      unfold hitLowerProc
      simp [hlt_up, hnat_up]
    · have heq_up : S + 1 = sStar := by omega
      have hk_eq1 : k - 1 = 0 := by dsimp only [k]; omega
      rw [heq_up, hk_eq1, hitLowerProc_at_target (by omega : 1 ≤ m + 1)]
  rw [h_up, h_dn, h_curr, ← phiHit_martingale hm hk1]
  ring

/-- Unconditional horizontal first-passage lower bound on `contAt h n` across
all `n ≥ 1`, `0 ≤ h ≤ n`, and `r ≥ 1`. -/
theorem first_passage_payoff_le_contAt {h n r : ℕ}
    (hn : 1 ≤ n) (hle : h ≤ n) (hr : 1 ≤ r) :
    (h : ℝ) / n +
        ((r : ℝ) / (2 * (n : ℝ))) * (1 - ((2 * (h : ℤ) - (n : ℤ) + (r : ℤ) : ℤ) : ℝ) * JInt r n) ≤
      contAt h n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let s : ℤ := 2 * (h : ℤ) - (n : ℤ)
  let sStar : ℤ := s + (r : ℤ)
  have hlhs_rewrite :
      (h : ℝ) / n + ((r : ℝ) / (2 * (n : ℝ))) * (1 - (sStar : ℝ) * JInt r n) =
        1 / 2 + (sStar : ℝ) / (2 * (n : ℝ)) * (1 - (r : ℝ) * JInt r n) := by
    dsimp only [sStar, s]
    push_cast
    field_simp
    ring
  rw [hlhs_rewrite]
  by_cases hs_nonpos : sStar ≤ 0
  · have hs_r_nonpos : (sStar : ℝ) ≤ 0 := by exact_mod_cast hs_nonpos
    have h1r_pos : 0 < 1 - (r : ℝ) * JInt r n := by linarith [mul_JInt_lt_one hr hn]
    have hterm_nonpos : (sStar : ℝ) / (2 * (n : ℝ)) * (1 - (r : ℝ) * JInt r n) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hs_r_nonpos (by positivity))
        (le_of_lt h1r_pos)
    exact le_trans (by linarith) (half_le_contAt hle)
  · have hs_pos : 0 < sStar := by omega
    have hs_r_pos : (0 : ℝ) < (sStar : ℝ) := by exact_mod_cast hs_pos
    have hback : ∀ (d : ℕ) {m h' : ℕ},
        1 ≤ m → h' ≤ m →
        hitLowerProc sStar m (2 * (h' : ℤ) - (m : ℤ)) -
            (sStar : ℝ) / (2 * ((m + d : ℕ) : ℝ)) ≤
          valAt h' m := by
      intro d
      induction d with
      | zero =>
          intro m h' hm1 hh'
          simp only [Nat.add_zero]
          unfold hitLowerProc
          split_ifs with hlt
          · have hb := (phiHit_bounds hm1 (sStar - (2 * (h' : ℤ) - (m : ℤ))).toNat).2
            have hmul :
                (sStar : ℝ) / 2 * phiHit m (sStar - (2 * (h' : ℤ) - (m : ℤ))).toNat ≤
                  (sStar : ℝ) / (2 * (m : ℝ)) := by
              have h1 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (sStar : ℝ) / 2)
              have h2 : (sStar : ℝ) / 2 * (1 / (m : ℝ)) = (sStar : ℝ) / (2 * (m : ℝ)) := by ring
              linarith
            exact le_trans (by linarith) (half_le_valAt hm1 hh')
          · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
            have hpay : 1 / 2 + ((2 * (h' : ℤ) - (m : ℤ) : ℤ) : ℝ) / (2 * (m : ℝ)) = (h' : ℝ) / m := by
              push_cast; field_simp; ring
            have hsub_nn : 0 ≤ (sStar : ℝ) / (2 * (m : ℝ)) := by positivity
            exact le_trans (by linarith) (payoff_le_valAt hh')
      | succ k ih =>
          intro m h' hm1 hh'
          unfold hitLowerProc
          split_ifs with hlt
          · have h1 := ih (m := m + 1) (h' := h' + 1) (by omega) (Nat.add_le_add_right hh' 1)
            have h2 := ih (m := m + 1) (h' := h') (by omega) (Nat.le_succ_of_le hh')
            have hidx : m + 1 + k = m + (k + 1) := by omega
            have hs1 : 2 * ((h' + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) =
                (2 * (h' : ℤ) - (m : ℤ)) + 1 := by push_cast; ring
            have hs2 : 2 * (h' : ℤ) - ((m + 1 : ℕ) : ℤ) =
                (2 * (h' : ℤ) - (m : ℤ)) - 1 := by push_cast; ring
            rw [hidx, hs1] at h1
            rw [hidx, hs2] at h2
            have hmart := hitLowerProc_martingale_below hm1 hlt
            have hcurr :
                hitLowerProc sStar m (2 * (h' : ℤ) - (m : ℤ)) =
                  1 / 2 + (sStar : ℝ) / 2 * phiHit m (sStar - (2 * (h' : ℤ) - (m : ℤ))).toNat := by
              unfold hitLowerProc; simp [hlt]
            rw [hcurr] at hmart
            have hcont_ge :
                1 / 2 + (sStar : ℝ) / 2 * phiHit m (sStar - (2 * (h' : ℤ) - (m : ℤ))).toNat -
                    (sStar : ℝ) / (2 * ((m + (k + 1) : ℕ) : ℝ)) ≤
                  contAt h' m := by
              unfold contAt
              linarith
            exact le_trans hcont_ge (contAt_le_valAt hh')
          · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
            have hpay : 1 / 2 + ((2 * (h' : ℤ) - (m : ℤ) : ℤ) : ℝ) / (2 * (m : ℝ)) = (h' : ℝ) / m := by
              push_cast; field_simp; ring
            have hsub_nn : 0 ≤ (sStar : ℝ) / (2 * ((m + (k + 1) : ℕ) : ℝ)) := by positivity
            exact le_trans (by linarith) (payoff_le_valAt hh')
    have hcont_d : ∀ d : ℕ,
        hitLowerProc sStar n s - (sStar : ℝ) * (1 / (2 * (((n + 1 : ℕ) : ℝ) + (d : ℝ)))) ≤
          contAt h n := by
      intro d
      have h1 := hback d (m := n + 1) (h' := h + 1) (by omega) (Nat.add_le_add_right hle 1)
      have h2 := hback d (m := n + 1) (h' := h) (by omega) (Nat.le_succ_of_le hle)
      have hs1 : 2 * ((h + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = s + 1 := by
        dsimp only [s]; push_cast; ring
      have hs2 : 2 * (h : ℤ) - ((n + 1 : ℕ) : ℤ) = s - 1 := by
        dsimp only [s]; push_cast; ring
      rw [hs1] at h1
      rw [hs2] at h2
      have hs_lt : s < sStar := by dsimp only [sStar]; omega
      have hmart := hitLowerProc_martingale_below hn hs_lt
      have hcast_d :
          (sStar : ℝ) / (2 * ((n + 1 + d : ℕ) : ℝ)) =
            (sStar : ℝ) * (1 / (2 * (((n + 1 : ℕ) : ℝ) + (d : ℝ)))) := by
        push_cast; ring
      rw [hcast_d] at h1 h2
      unfold contAt
      linarith
    have htend_inv :
        Filter.Tendsto
          (fun d : ℕ => 1 / (2 * (((n + 1 : ℕ) : ℝ) + (d : ℝ)))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun d : ℕ => (d : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop
      have h2 : Filter.Tendsto (fun d : ℕ => ((n + 1 : ℕ) : ℝ) + (d : ℝ))
          Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left Filter.atTop _ h1
      have h3 : Filter.Tendsto (fun d : ℕ => 2 * (((n + 1 : ℕ) : ℝ) + (d : ℝ)))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) h2
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp h3
    have htend :
        Filter.Tendsto
          (fun d : ℕ =>
            hitLowerProc sStar n s - (sStar : ℝ) * (1 / (2 * (((n + 1 : ℕ) : ℝ) + (d : ℝ)))))
          Filter.atTop (nhds (hitLowerProc sStar n s)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul htend_inv)
    have hlim := le_of_tendsto' htend hcont_d
    have hval_n :
        hitLowerProc sStar n s =
          1 / 2 + (sStar : ℝ) / (2 * (n : ℝ)) * (1 - (r : ℝ) * JInt r n) := by
      have hs_lt : s < sStar := by dsimp only [sStar]; omega
      have hnat_r : (sStar - s).toNat = r := by dsimp only [sStar]; omega
      unfold hitLowerProc
      simp only [hs_lt, ↓reduceIte, hnat_r, phiHit_eq_one_sub_mul_JInt hr hn]
      ring
    rwa [hval_n] at hlim

/-- Corollary: If `1 ≤ n`, `h ≤ n`, `1 ≤ r` and `(2h - n + r) J_r(n) < 1`, then continuing (`TOSS`) is strictly optimal at `(h, n)`. -/
theorem strict_toss_of_first_passage {h n r : ℕ}
    (hn : 1 ≤ n) (hle : h ≤ n) (hr : 1 ≤ r)
    (htoss : ((2 * (h : ℤ) - (n : ℤ) + (r : ℤ) : ℤ) : ℝ) * JInt r n < 1) :
    (h : ℝ) / n < contAt h n ∧ valAt h n = contAt h n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hfp := first_passage_payoff_le_contAt hn hle hr
  have hpos :
      0 < ((r : ℝ) / (2 * (n : ℝ))) *
        (1 - ((2 * (h : ℤ) - (n : ℤ) + (r : ℤ) : ℤ) : ℝ) * JInt r n) :=
    mul_pos (by positivity) (by linarith)
  have hlt : (h : ℝ) / n < contAt h n := by linarith
  exact ⟨hlt, valAt_eq_contAt_of_payoff_le hle (le_of_lt hlt)⟩

/-- Every tied or behind state `2h ≤ n` (`n ≥ 1`) is unconditionally strictly `TOSS`. -/
theorem strict_toss_of_nonpos_excess {h n : ℕ}
    (hn : 1 ≤ n) (hle : 2 * h ≤ n) :
    (h : ℝ) / n < contAt h n ∧ valAt h n = contAt h n := by
  have hhn : h ≤ n := by omega
  rcases lt_or_eq_of_le hle with hlt2 | heq2
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlt_half : (h : ℝ) / n < 1 / 2 := by
      rw [div_lt_div_iff₀ hn_pos (by norm_num)]
      have : 2 * (h : ℝ) < (n : ℝ) := by exact_mod_cast hlt2
      linarith
    have hlt := lt_of_lt_of_le hlt_half (half_le_contAt hhn)
    exact ⟨hlt, valAt_eq_contAt_of_payoff_le hhn (le_of_lt hlt)⟩
  · refine strict_toss_of_first_passage hn hhn (r := 1) le_rfl ?_
    have hs1 : ((2 * (h : ℤ) - (n : ℤ) + ((1 : ℕ) : ℤ) : ℤ) : ℝ) = 1 := by
      have : (n : ℤ) = 2 * (h : ℤ) := by exact_mod_cast heq2.symm
      rw [this]; norm_num
    rw [hs1, one_mul]
    simpa using mul_JInt_lt_one (r := 1) le_rfl hn

/-! ## 4. Pure Rational Wallis Monotonicity & Unconditional `n ≥ 19` `TOSS` Family -/

lemma wallisB_pos (m : ℕ) : 0 < wallisB m := by
  unfold wallisB
  have hc : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  have hc_q : (0 : ℚ) < (Nat.choose (2 * m) m : ℚ) := by exact_mod_cast hc
  positivity

/-- Exact rational Wallis ratio `B_{m+1} / B_m = (16m^3 + 36m^2 + 24m + 4) /
(16m^3 + 36m^2 + 24m + 5) < 1` for all `m ≥ 0`. -/
theorem wallisB_ratio (m : ℕ) :
    wallisB (m + 1) / wallisB m =
        (16 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 24 * (m : ℚ) + 4) /
          (16 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 24 * (m : ℚ) + 5) ∧
      wallisB (m + 1) < wallisB m := by
  have hb_pos : 0 < wallisB m := wallisB_pos m
  have hc_pos : (0 : ℚ) < (Nat.choose (2 * m) m : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
  have hc_next_pos : (0 : ℚ) < (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : m + 1 ≤ 2 * (m + 1))
  have hbinom_q :
      ((m : ℚ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) =
        2 * (2 * (m : ℚ) + 1) * (Nat.choose (2 * m) m : ℚ) := by
    have hb := centralBinom_succ_mul m
    have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2m]
    exact_mod_cast hb
  have hrat :
      wallisB (m + 1) / wallisB m =
        (16 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 24 * (m : ℚ) + 4) /
          (16 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 24 * (m : ℚ) + 5) := by
    unfold wallisB
    push_cast
    have hpow : (4 : ℚ) ^ (2 * (m + 1)) = 16 * (4 : ℚ) ^ (2 * m) := by
      have he : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [he, pow_add]; norm_num; ring
    rw [hpow]
    have h4_pos : (0 : ℚ) < (4 : ℚ) ^ (2 * m) := by positivity
    have hd1_pos : (0 : ℚ) < (m : ℚ) + 1 / 4 := by positivity
    have hd2_pos : (0 : ℚ) < (m : ℚ) + 1 + 1 / 4 := by positivity
    have hden_pos : (0 : ℚ) < 16 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 24 * (m : ℚ) + 5 := by
      positivity
    have hc_next_eq :
        (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) =
          2 * (2 * (m : ℚ) + 1) * (Nat.choose (2 * m) m : ℚ) / ((m : ℚ) + 1) := by
      have hm1_ne : (m : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      linarith [hbinom_q]
    rw [hc_next_eq]
    field_simp
    ring
  refine ⟨hrat, ?_⟩
  have hlt1 :
      (16 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 24 * (m : ℚ) + 4) /
        (16 * (m : ℚ) ^ 3 + 36 * (m : ℚ) ^ 2 + 24 * (m : ℚ) + 5) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  rw [← hrat, div_lt_one hb_pos] at hlt1
  exact hlt1

lemma wallisB_antitone {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) : wallisB m₂ ≤ wallisB m₁ := by
  obtain ⟨d, rfl⟩ : ∃ d, m₂ = m₁ + d := ⟨m₂ - m₁, by omega⟩
  induction d with
  | zero => simp
  | succ k ih =>
      exact le_trans (le_of_lt (wallisB_ratio (m₁ + k)).2) (ih (by omega))

/-- Exact reduced Wallis evaluation `B_8 = 4294967296 / 1366504425 > 22 / 7`. -/
theorem wallisB_eight_gt_22_div_7 :
    wallisB 8 = 4294967296 / 1366504425 ∧ (22 / 7 : ℚ) < wallisB 8 := by
  have hc16 : Nat.choose 16 8 = 12870 := by decide
  have heq : wallisB 8 = 4294967296 / 1366504425 := by
    unfold wallisB
    rw [show 2 * 8 = 16 by rfl, hc16]
    norm_num
  refine ⟨heq, ?_⟩
  rw [heq]
  norm_num

/-- Exact reduced Wallis evaluation `B_9 = 17179869184 / 5466528925 < 22 / 7`. -/
theorem wallisB_nine_lt_22_div_7 :
    wallisB 9 = 17179869184 / 5466528925 ∧ wallisB 9 < (22 / 7 : ℚ) := by
  have hc18 : Nat.choose 18 9 = 48620 := by decide
  have heq : wallisB 9 = 17179869184 / 5466528925 := by
    unfold wallisB
    rw [show 2 * 9 = 18 by rfl, hc18]
    norm_num
  refine ⟨heq, ?_⟩
  rw [heq]
  norm_num

lemma JInt_one_odd_lt_sqrt_11_div_7n {m : ℕ} (hm : 9 ≤ m) :
    JInt 1 (2 * m + 1) < Real.sqrt (11 / (7 * ((2 * m + 1 : ℕ) : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hc_pos : (0 : ℝ) < (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
  have hb_lt_q : wallisB m < 22 / 7 :=
    lt_of_le_of_lt (wallisB_antitone hm) wallisB_nine_lt_22_div_7.2
  have hb_lt_r : ((wallisB m : ℚ) : ℝ) < ((22 / 7 : ℚ) : ℝ) := Rat.cast_lt.mpr hb_lt_q
  unfold wallisB at hb_lt_r
  push_cast at hb_lt_r
  have hden_b : (0 : ℝ) < ((m : ℝ) + 1 / 4) * (Nat.choose (2 * m) m : ℝ) ^ 2 := by positivity
  rw [div_lt_iff₀ hden_b] at hb_lt_r
  have hratio_sq :
      ((4 : ℝ) ^ m / (Nat.choose (2 * m) m : ℝ)) ^ 2 < 11 * (4 * (m : ℝ) + 1) / 14 := by
    rw [div_pow, ← pow_mul, show m * 2 = 2 * m by ring]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hratio_lt :
      (4 : ℝ) ^ m / (Nat.choose (2 * m) m : ℝ) < Real.sqrt (11 * (4 * (m : ℝ) + 1) / 14) := by
    have h1 := Real.sqrt_lt_sqrt (by positivity) hratio_sq
    rwa [Real.sqrt_sq (by positivity)] at h1
  rw [JInt_one_odd (by omega : 1 ≤ m)]
  have hrew :
      (4 : ℝ) ^ m / (2 * (m : ℝ) * (Nat.choose (2 * m) m : ℝ)) - 1 / (2 * (m : ℝ)) =
        ((4 : ℝ) ^ m / (Nat.choose (2 * m) m : ℝ) - 1) / (2 * (m : ℝ)) := by
    field_simp
  rw [hrew, div_lt_iff₀ (by positivity)]
  suffices hsq_cmp :
      Real.sqrt (11 * (4 * (m : ℝ) + 1) / 14) <
        1 + 2 * (m : ℝ) * Real.sqrt (11 / (7 * ((2 * m + 1 : ℕ) : ℝ))) by
    linarith
  let A : ℝ := Real.sqrt (11 * (4 * (m : ℝ) + 1) / 14)
  let B : ℝ := 1 + 2 * (m : ℝ) * Real.sqrt (11 / (7 * ((2 * m + 1 : ℕ) : ℝ)))
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  suffices hdiff_sq : A ^ 2 < B ^ 2 by nlinarith
  have hA_sq : A ^ 2 = 11 * (4 * (m : ℝ) + 1) / 14 :=
    Real.sq_sqrt (by positivity)
  have hrad_ge : 11 / (7 * ((2 * m + 1 : ℕ) : ℝ)) ≥ 0 := by positivity
  have hB_sq :
      B ^ 2 =
        1 + 4 * (m : ℝ) * Real.sqrt (11 / (7 * ((2 * m + 1 : ℕ) : ℝ))) +
          44 * (m : ℝ) ^ 2 / (7 * (2 * (m : ℝ) + 1)) := by
    dsimp only [B]
    have hsq_r : Real.sqrt (11 / (7 * ((2 * m + 1 : ℕ) : ℝ))) ^ 2 =
        11 / (7 * (2 * (m : ℝ) + 1)) := by
      rw [Real.sq_sqrt hrad_ge]; push_cast; rfl
    calc (1 + 2 * (m : ℝ) * Real.sqrt (11 / (7 * ((2 * m + 1 : ℕ) : ℝ)))) ^ 2
        = 1 + 4 * (m : ℝ) * Real.sqrt (11 / (7 * ((2 * m + 1 : ℕ) : ℝ))) +
            4 * (m : ℝ) ^ 2 * Real.sqrt (11 / (7 * ((2 * m + 1 : ℕ) : ℝ))) ^ 2 := by ring
      _ = 1 + 4 * (m : ℝ) * Real.sqrt (11 / (7 * ((2 * m + 1 : ℕ) : ℝ))) +
            44 * (m : ℝ) ^ 2 / (7 * (2 * (m : ℝ) + 1)) := by rw [hsq_r]; ring
  rw [hA_sq, hB_sq]
  have hm_sq :
      (4 * (m : ℝ) * Real.sqrt (11 / (7 * ((2 * m + 1 : ℕ) : ℝ)))) ^ 2 =
        176 * (m : ℝ) ^ 2 / (7 * (2 * (m : ℝ) + 1)) := by
    calc (4 * (m : ℝ) * Real.sqrt (11 / (7 * ((2 * m + 1 : ℕ) : ℝ)))) ^ 2
        = 16 * (m : ℝ) ^ 2 * Real.sqrt (11 / (7 * ((2 * m + 1 : ℕ) : ℝ))) ^ 2 := by ring
      _ = 176 * (m : ℝ) ^ 2 / (7 * (2 * (m : ℝ) + 1)) := by
        rw [Real.sq_sqrt hrad_ge]; push_cast; ring
  have hgt_two : 2 < 4 * (m : ℝ) * Real.sqrt (11 / (7 * ((2 * m + 1 : ℕ) : ℝ))) := by
    have hm9 : (9 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlt_sq : (2 : ℝ) ^ 2 < 176 * (m : ℝ) ^ 2 / (7 * (2 * (m : ℝ) + 1)) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    rw [← hm_sq] at hlt_sq
    have hnn : 0 ≤ 4 * (m : ℝ) * Real.sqrt (11 / (7 * ((2 * m + 1 : ℕ) : ℝ))) := by positivity
    nlinarith
  have halg :
      11 * (4 * (m : ℝ) + 1) / 14 - 44 * (m : ℝ) ^ 2 / (7 * (2 * (m : ℝ) + 1)) - 1 =
        (38 * (m : ℝ) - 3) / (14 * (2 * (m : ℝ) + 1)) := by
    field_simp
    ring
  have hlt_two : (38 * (m : ℝ) - 3) / (14 * (2 * (m : ℝ) + 1)) < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- Unconditional Catalan–Wallis infinite `TOSS` family across **every `n ≥ 19`** (both odd and
even) whenever `h ≤ n` and `2h - n ≤ ⌊√⌊7n / 11⌋⌋ - 2`. -/
theorem unconditional_wallis_toss_ge_19 {h n : ℕ}
    (hn : 19 ≤ n) (hle : h ≤ n)
    (hexcess : 2 * (h : ℤ) - (n : ℤ) ≤ (Nat.sqrt (7 * n / 11) : ℤ) - 2) :
    (h : ℝ) / n < contAt h n ∧ valAt h n = contAt h n := by
  by_cases hnonpos : 2 * h ≤ n
  · exact strict_toss_of_nonpos_excess (by omega) hnonpos
  · refine strict_toss_of_first_passage (by omega) hle (r := 1) le_rfl ?_
    let s : ℤ := 2 * (h : ℤ) - (n : ℤ)
    have hs_pos : 1 ≤ s := by dsimp only [s]; omega
    have hsqrt_le : (Nat.sqrt (7 * n / 11) : ℝ) ≤ Real.sqrt (7 * (n : ℝ) / 11) := by
      have h1 : Nat.sqrt (7 * n / 11) * Nat.sqrt (7 * n / 11) ≤ 7 * n / 11 := Nat.sqrt_le _
      have h2 : ((7 * n / 11 : ℕ) : ℝ) ≤ 7 * (n : ℝ) / 11 := by
        rw [le_div_iff₀ (by norm_num)]
        have := Nat.div_mul_le_self (7 * n) 11
        exact_mod_cast this
      have hsq_le : ((Nat.sqrt (7 * n / 11) : ℝ)) ^ 2 ≤ 7 * (n : ℝ) / 11 := by
        have hmul : (Nat.sqrt (7 * n / 11) : ℝ) * (Nat.sqrt (7 * n / 11) : ℝ) ≤
            ((7 * n / 11 : ℕ) : ℝ) := by exact_mod_cast h1
        nlinarith
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Nat.sqrt (7 * n / 11) : ℝ))]
      exact Real.sqrt_le_sqrt hsq_le
    have hs1_le : ((s + 1 : ℤ) : ℝ) ≤ Real.sqrt (7 * (n : ℝ) / 11) - 1 := by
      have hex_r : (s : ℝ) ≤ (Nat.sqrt (7 * n / 11) : ℝ) - 2 := by
        dsimp only [s]
        exact_mod_cast hexcess
      push_cast
      linarith
    have hs1_pos : (0 : ℝ) < ((s + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < s + 1)
    have hJ_pos : 0 < JInt 1 n := JInt_pos le_rfl (by omega)
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · -- Even `n = 2 * m ≥ 20` (`m ≥ 10`, `2 * m - 1 = 2 * (m - 1) + 1 ≥ 19`)
      have hm10 : 10 ≤ m := by omega
      let m' : ℕ := m - 1
      have hm'9 : 9 ≤ m' := by dsimp only [m']; omega
      have h2m_sub : 2 * m = (2 * m' + 1) + 1 := by dsimp only [m']; omega
      have hJ_even_lt : JInt 1 (2 * m) < Real.sqrt (11 / (7 * ((2 * m' + 1 : ℕ) : ℝ))) := by
        rw [h2m_sub]
        exact lt_trans (JInt_strictAnti_n le_rfl (by omega))
          (JInt_one_odd_lt_sqrt_11_div_7n hm'9)
      have hprod_lt :
          ((s + 1 : ℤ) : ℝ) * JInt 1 (2 * m) <
            (Real.sqrt (7 * ((2 * m : ℕ) : ℝ) / 11) - 1) *
              Real.sqrt (11 / (7 * ((2 * m' + 1 : ℕ) : ℝ))) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs1_le (le_of_lt hJ_pos))
          (mul_lt_mul_of_pos_left hJ_even_lt (by linarith))
      let k : ℝ := ((2 * m' + 1 : ℕ) : ℝ)
      have hk19 : 19 ≤ k := by dsimp only [k]; exact_mod_cast (by omega : 19 ≤ 2 * m' + 1)
      have hn_eq_k1 : ((2 * m : ℕ) : ℝ) = k + 1 := by
        dsimp only [k]; rw [h2m_sub]; push_cast; rfl
      have hrhs_eq :
          (Real.sqrt (7 * ((2 * m : ℕ) : ℝ) / 11) - 1) *
              Real.sqrt (11 / (7 * ((2 * m' + 1 : ℕ) : ℝ))) =
            Real.sqrt ((k + 1) / k) - Real.sqrt (11 / (7 * k)) := by
        have hk_eq : ((2 * m' + 1 : ℕ) : ℝ) = k := rfl
        rw [hn_eq_k1, hk_eq, sub_mul, one_mul, ← Real.sqrt_mul (by positivity)]
        congr 1
        congr 1
        have hk_ne : k ≠ 0 := by linarith
        field_simp
      rw [hrhs_eq] at hprod_lt
      have h1 : Real.sqrt ((k + 1) / k) < 1 + 1 / (2 * k) := by
        have hsq : ((k + 1) / k) < (1 + 1 / (2 * k)) ^ 2 := by
          have hk_pos : 0 < k := by linarith
          field_simp
          nlinarith
        have hrt := Real.sqrt_lt_sqrt (by positivity) hsq
        rwa [Real.sqrt_sq (by positivity)] at hrt
      have h2 : 1 / (2 * k) < Real.sqrt (11 / (7 * k)) := by
        have hsq : (1 / (2 * k)) ^ 2 < 11 / (7 * k) := by
          have hk_pos : 0 < k := by linarith
          rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hrt := Real.sqrt_lt_sqrt (by positivity) hsq
        rwa [Real.sqrt_sq (by positivity)] at hrt
      change ((s + 1 : ℤ) : ℝ) * JInt 1 (2 * m) < 1
      linarith
    · -- Odd `n = 2 * m + 1 ≥ 19` (`m ≥ 9`)
      have hm9 : 9 ≤ m := by omega
      have hJ_odd_lt := JInt_one_odd_lt_sqrt_11_div_7n hm9
      have hprod_lt :
          ((s + 1 : ℤ) : ℝ) * JInt 1 (2 * m + 1) <
            (Real.sqrt (7 * ((2 * m + 1 : ℕ) : ℝ) / 11) - 1) *
              Real.sqrt (11 / (7 * ((2 * m + 1 : ℕ) : ℝ))) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs1_le (le_of_lt hJ_pos))
          (mul_lt_mul_of_pos_left hJ_odd_lt (by linarith))
      have hmul_one :
          Real.sqrt (7 * ((2 * m + 1 : ℕ) : ℝ) / 11) *
              Real.sqrt (11 / (7 * ((2 * m + 1 : ℕ) : ℝ))) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have hn_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h1 : (7 * ((2 * m + 1 : ℕ) : ℝ) / 11) * (11 / (7 * ((2 * m + 1 : ℕ) : ℝ))) = 1 := by
          field_simp
        rw [h1, Real.sqrt_one]
      have hrt_pos : 0 < Real.sqrt (11 / (7 * ((2 * m + 1 : ℕ) : ℝ))) :=
        Real.sqrt_pos.mpr (by positivity)
      change ((s + 1 : ℤ) : ℝ) * JInt 1 (2 * m + 1) < 1
      nlinarith

/-! ## 5. Universal `√(2 / π)` Horizontal First-Passage Barrier -/

/-- Pointwise subgaussian sech bound `2 e^{-t} / (1 + e^{-2t}) ≥ e^{-t^2 / 2}` for all `t ≥ 0`. -/
lemma exp_neg_sq_div_two_le_weierstrass_exp {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(t ^ 2 / 2)) ≤ weierstrassSin (Real.exp (-t)) := by
  unfold weierstrassSin
  have hexp_mul : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]; simp
  have hrewrite :
      2 * Real.exp (-t) / (1 + Real.exp (-t) ^ 2) = 2 / (Real.exp t + Real.exp (-t)) := by
    have hden_pos : 0 < Real.exp t + Real.exp (-t) := by positivity
    have h1_pos : 0 < 1 + Real.exp (-t) ^ 2 := by positivity
    rw [div_eq_div_iff (ne_of_gt h1_pos) (ne_of_gt hden_pos)]
    nlinarith [hexp_mul]
  rw [hrewrite]
  have hcosh_pos : 0 < Real.exp t + Real.exp (-t) := by positivity
  rw [le_div_iff₀ hcosh_pos]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · norm_num
  · -- First show `α(x) := (e^x - e^{-x}) - x (e^x + e^{-x}) ≤ 0` for `x ≥ 0`.
    let α : ℝ → ℝ := fun u => (Real.exp u - Real.exp (-u)) - u * (Real.exp u + Real.exp (-u))
    have hd_eneg : ∀ u : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
      intro u
      simpa using (hasDerivAt_id u).neg.exp
    have hα_le : ∀ x ≥ (0 : ℝ), α x ≤ 0 := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp [α]
      · have hdα : ∀ u : ℝ, HasDerivAt α (-u * (Real.exp u - Real.exp (-u))) u := by
          intro u
          have h1 : HasDerivAt (fun z : ℝ => Real.exp z - Real.exp (-z))
              (Real.exp u + Real.exp (-u)) u := by
            convert (Real.hasDerivAt_exp u).sub (hd_eneg u) using 1
            ring
          have h2 : HasDerivAt (fun z : ℝ => Real.exp z + Real.exp (-z))
              (Real.exp u - Real.exp (-u)) u := by
            convert (Real.hasDerivAt_exp u).add (hd_eneg u) using 1
          have h3 : HasDerivAt (fun z : ℝ => z * (Real.exp z + Real.exp (-z)))
              (1 * (Real.exp u + Real.exp (-u)) + u * (Real.exp u - Real.exp (-u))) u :=
            (hasDerivAt_id u).mul h2
          convert h1.sub h3 using 1
          ring
        rcases exists_hasDerivAt_eq_slope α (fun u => -u * (Real.exp u - Real.exp (-u))) hx_pos
          (fun u _ => (hdα u).continuousAt.continuousWithinAt)
          (fun u _ => hdα u) with ⟨c, hc_ioo, hc_eq⟩
        have hα0 : α 0 = 0 := by simp [α]
        have hexp_lt : Real.exp (-c) < Real.exp c := Real.exp_lt_exp.mpr (by linarith [hc_ioo.1])
        have hneg_c : -c * (Real.exp c - Real.exp (-c)) < 0 := by nlinarith [hc_ioo.1, hexp_lt]
        rw [hα0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hx_pos)] at hc_eq
        nlinarith [hc_eq, hneg_c, hx_pos]
    let γ : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 / 2)) * (Real.exp u + Real.exp (-u))
    have hdγ : ∀ u : ℝ, HasDerivAt γ (Real.exp (-(u ^ 2 / 2)) * α u) u := by
      intro u
      have hq : HasDerivAt (fun z : ℝ => -(z ^ 2 / 2)) (-u) u := by
        have hp := ((hasDerivAt_pow 2 u).div_const (2 : ℝ)).neg
        convert hp using 1
        ring
      have he := hq.exp
      have hc : HasDerivAt (fun z : ℝ => Real.exp z + Real.exp (-z))
          (Real.exp u - Real.exp (-u)) u := by
        convert (Real.hasDerivAt_exp u).add (hd_eneg u) using 1
      convert he.mul hc using 1
      dsimp only [α]
      ring
    rcases exists_hasDerivAt_eq_slope γ (fun u => Real.exp (-(u ^ 2 / 2)) * α u) ht_pos
      (fun u _ => (hdγ u).continuousAt.continuousWithinAt)
      (fun u _ => hdγ u) with ⟨c, hc_ioo, hc_eq⟩
    have hγ0 : γ 0 = 2 := by dsimp only [γ]; norm_num
    have hderiv_nonpos : Real.exp (-(c ^ 2 / 2)) * α c ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (hα_le c (le_of_lt hc_ioo.1))
    rw [hγ0, sub_zero, eq_div_iff (ne_of_gt ht_pos)] at hc_eq
    change γ t ≤ 2
    nlinarith [hc_eq, hderiv_nonpos, ht_pos]

/-- Universal `√(2 / π)` horizontal first-passage barrier:
for every integer `n ≥ 1`, every integer `r ≥ 1`, and every real `s ≥ √(2 / π * n)`,
`1 < (s + r) * JInt r n`.
Hence, with `s = 2h - n`, the hypothesis `(2h - n + r) J_r(n) < 1` of `strict_toss_of_first_passage`
fails for every `r ≥ 1` once `2h - n ≥ √(2n / π)`; this limits that `TOSS` criterion only and makes no
statement about the payoff of other stopping rules. -/
theorem horizontal_barrier_no_go_sqrt_two_div_pi
    {r n : ℕ} {s : ℝ}
    (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hs : Real.sqrt (2 / Real.pi * (n : ℝ)) ≤ s) :
    1 < (s + (r : ℝ)) * JInt r n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let c : ℝ := Real.sqrt (2 / Real.pi)
  let lam : ℝ := (r : ℝ) / Real.sqrt (n : ℝ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
  have hlam_pos : 0 < lam := div_pos hr_pos hsn_pos
  -- Step 1: For every `K > 0`, `√n * JInt r n ≥ ∫_0^K e^{-u^2/2 - lam * u} du`.
  have hlaplace_lb :
      ∀ K : ℝ, 0 ≤ K →
        (∫ u in (0 : ℝ)..K, Real.exp (-(u ^ 2 / 2) - lam * u)) ≤
          Real.sqrt (n : ℝ) * JInt r n := by
    intro K hK
    let B : ℝ := K / Real.sqrt (n : ℝ)
    have hB : 0 ≤ B := div_nonneg hK (le_of_lt hsn_pos)
    -- Change variables `w = e^{-t}` on `t ∈ [0, B]`.
    have hsub1 :
        (∫ t in (0 : ℝ)..B, weierstrassSin (Real.exp (-t)) ^ n * Real.exp (-(r : ℝ) * t)) =
          ∫ w in Real.exp (-B)..1, jIntegrand r n w := by
      have hf : ∀ t ∈ Set.uIcc (0 : ℝ) B,
          HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
        intro t _
        simpa using (hasDerivAt_id t).neg.exp
      have hcomp := intervalIntegral.integral_comp_mul_deriv hf
        (by fun_prop) (continuous_jIntegrand r n)
      simp only [Function.comp_def, neg_zero, Real.exp_zero] at hcomp
      rw [intervalIntegral.integral_symm (Real.exp (-B)) 1] at hcomp
      have hint_eq :
          ∀ t : ℝ,
            jIntegrand r n (Real.exp (-t)) * (-Real.exp (-t)) =
              -(weierstrassSin (Real.exp (-t)) ^ n * Real.exp (-(r : ℝ) * t)) := by
        intro t
        unfold jIntegrand
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [mul_neg, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
        rw [show (r' : ℝ) * -t + -t = -((r' + 1 : ℕ) : ℝ) * t by push_cast; ring]
      simp_rw [hint_eq, intervalIntegral.integral_neg] at hcomp
      linarith
    have htail_le :
        (∫ w in Real.exp (-B)..1, jIntegrand r n w) ≤ JInt r n := by
      unfold JInt
      have heB_pos : 0 ≤ Real.exp (-B) := le_of_lt (Real.exp_pos _)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((continuous_jIntegrand r n).intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.exp (-B)))
        ((continuous_jIntegrand r n).intervalIntegrable (μ := MeasureTheory.volume) (Real.exp (-B)) 1)
      have hleft_nn : 0 ≤ ∫ w in (0 : ℝ)..Real.exp (-B), jIntegrand r n w :=
        intervalIntegral.integral_nonneg heB_pos fun w hw => by
          unfold jIntegrand
          exact mul_nonneg (pow_nonneg (weierstrassSin_nonneg hw.1) n) (pow_nonneg hw.1 _)
      linarith
    have hsech_mono :
        (∫ t in (0 : ℝ)..B, Real.exp (-((n : ℝ) * t ^ 2 / 2) - (r : ℝ) * t)) ≤
          ∫ t in (0 : ℝ)..B, weierstrassSin (Real.exp (-t)) ^ n * Real.exp (-(r : ℝ) * t) := by
      have hc1 : Continuous (fun t : ℝ => Real.exp (-((n : ℝ) * t ^ 2 / 2) - (r : ℝ) * t)) := by
        fun_prop
      have hc2 : Continuous (fun t : ℝ => weierstrassSin (Real.exp (-t)) ^ n * Real.exp (-(r : ℝ) * t)) :=
        ((continuous_weierstrassSin.comp (by fun_prop)).pow n).mul (by fun_prop)
      refine intervalIntegral.integral_mono_on hB (hc1.intervalIntegrable 0 B)
        (hc2.intervalIntegrable 0 B) fun t ht => ?_
      have hpt := exp_neg_sq_div_two_le_weierstrass_exp ht.1
      have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hpt n
      rw [← Real.exp_nat_mul] at hpow
      have hexp_eq :
          Real.exp ((n : ℝ) * -(t ^ 2 / 2)) * Real.exp (-(r : ℝ) * t) =
            Real.exp (-((n : ℝ) * t ^ 2 / 2) - (r : ℝ) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← hexp_eq]
      exact mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos _))
    -- Rescale `u = √n * t` via `integral_comp_div`:
    have hscale :
        (∫ u in (0 : ℝ)..K, Real.exp (-(u ^ 2 / 2) - lam * u)) =
          Real.sqrt (n : ℝ) *
            ∫ t in (0 : ℝ)..B, Real.exp (-((n : ℝ) * t ^ 2 / 2) - (r : ℝ) * t) := by
      have hcomp_div := intervalIntegral.integral_comp_div
        (fun t : ℝ => Real.exp (-((n : ℝ) * t ^ 2 / 2) - (r : ℝ) * t)) (ne_of_gt hsn_pos)
        (a := 0) (b := K)
      simp only [zero_div, smul_eq_mul] at hcomp_div
      rw [← hcomp_div]
      refine intervalIntegral.integral_congr fun u _ => ?_
      congr 1
      dsimp only [lam]
      have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
      rw [div_pow, hsq_n]
      field_simp
    rw [hscale]
    have hle_B :
        (∫ t in (0 : ℝ)..B, Real.exp (-((n : ℝ) * t ^ 2 / 2) - (r : ℝ) * t)) ≤ JInt r n := by
      linarith
    exact mul_le_mul_of_nonneg_left hle_B (le_of_lt hsn_pos)
  -- Step 2: Strict single-crossing positivity `δ₀ := ∫_0^1 (c - u)(e^{-lam u} - e^{-lam c}) e^{-u^2/2} du > 0`.
  let singleCross : ℝ → ℝ :=
    fun u => (c - u) * (Real.exp (-lam * u) - Real.exp (-lam * c)) * Real.exp (-(u ^ 2 / 2))
  have hsc_cont : Continuous singleCross := by unfold singleCross; fun_prop
  have hsc_nonneg : ∀ u : ℝ, 0 ≤ singleCross u := by
    intro u
    unfold singleCross
    have hexp_pos : 0 < Real.exp (-(u ^ 2 / 2)) := Real.exp_pos _
    rcases le_or_gt u c with huc | hcu
    · have h1 : 0 ≤ c - u := by linarith
      have h2 : 0 ≤ Real.exp (-lam * u) - Real.exp (-lam * c) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
      positivity
    · have h1 : c - u ≤ 0 := by linarith
      have h2 : Real.exp (-lam * u) - Real.exp (-lam * c) ≤ 0 :=
        sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith))
      have hprod : 0 ≤ (c - u) * (Real.exp (-lam * u) - Real.exp (-lam * c)) :=
        mul_nonneg_of_nonpos_of_nonpos h1 h2
      positivity
  let δ₀ : ℝ := ∫ u in (0 : ℝ)..1, singleCross u
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]
    have hlt := integral_lt_of_continuous_le_exists_lt (by norm_num : (0 : ℝ) < 1)
      continuous_const hsc_cont (fun u _ => hsc_nonneg u)
      (x₀ := 0) ⟨le_rfl, by norm_num⟩
      (by
        unfold singleCross
        simp only [sub_zero, mul_zero, Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div,
          neg_zero, mul_one]
        have hexp_lt1 : Real.exp (-lam * c) < 1 :=
          Real.exp_lt_one_iff.mpr (by nlinarith)
        nlinarith)
    simpa using hlt
  -- Step 3: Exact identity at finite cutoff `K ≥ 1` and Gaussian limit `K → ∞`.
  have hident_K :
      ∀ K : ℝ, 1 ≤ K →
        (lam + c) * (∫ u in (0 : ℝ)..K, Real.exp (-(u ^ 2 / 2) - lam * u)) - 1 ≥
          δ₀ - Real.exp (-(K ^ 2 / 2) - lam * K) +
            Real.exp (-lam * c) *
              (c * (∫ u in (0 : ℝ)..K, Real.exp (-(1 / 2 : ℝ) * u ^ 2)) -
                (1 - Real.exp (-(K ^ 2 / 2)))) := by
    intro K hK1
    -- `∫_0^K (u + lam) e^{-u^2/2 - lam u} du = 1 - e^{-K^2/2 - lam K}`
    have hibp1 :
        (∫ u in (0 : ℝ)..K, (u + lam) * Real.exp (-(u ^ 2 / 2) - lam * u)) =
          1 - Real.exp (-(K ^ 2 / 2) - lam * K) := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) K,
          HasDerivAt (fun x : ℝ => -Real.exp (-(x ^ 2 / 2) - lam * x))
            ((u + lam) * Real.exp (-(u ^ 2 / 2) - lam * u)) u := by
        intro u _
        have hq : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2) - lam * x) (-(u + lam)) u := by
          have hp1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-u) u := by
            have h0 := ((hasDerivAt_pow 2 u).div_const (2 : ℝ)).neg
            convert h0 using 1
            ring
          have hp2 : HasDerivAt (fun x : ℝ => lam * x) lam u := by
            simpa using (hasDerivAt_id u).const_mul lam
          convert hp1.sub hp2 using 1
          ring
        convert hq.exp.neg using 1
        ring
      have hint_ibp1 : Continuous (fun u : ℝ => (u + lam) * Real.exp (-(u ^ 2 / 2) - lam * u)) := by
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_ibp1.intervalIntegrable 0 K)]
      simp
      ring
    -- `∫_0^K u e^{-u^2/2} du = 1 - e^{-K^2/2}`
    have hibp2 :
        (∫ u in (0 : ℝ)..K, u * Real.exp (-(u ^ 2 / 2))) = 1 - Real.exp (-(K ^ 2 / 2)) := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) K,
          HasDerivAt (fun x : ℝ => -Real.exp (-(x ^ 2 / 2))) (u * Real.exp (-(u ^ 2 / 2))) u := by
        intro u _
        have hq : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-u) u := by
          have h0 := ((hasDerivAt_pow 2 u).div_const (2 : ℝ)).neg
          convert h0 using 1
          ring
        convert hq.exp.neg using 1
        ring
      have hint_ibp2 : Continuous (fun u : ℝ => u * Real.exp (-(u ^ 2 / 2))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_ibp2.intervalIntegrable 0 K)]
      simp
      ring
    -- Pointwise linear combination:
    have hlin_int :
        (lam + c) * (∫ u in (0 : ℝ)..K, Real.exp (-(u ^ 2 / 2) - lam * u)) -
          (∫ u in (0 : ℝ)..K, (u + lam) * Real.exp (-(u ^ 2 / 2) - lam * u)) =
        (∫ u in (0 : ℝ)..K, singleCross u) +
          Real.exp (-lam * c) *
            (c * (∫ u in (0 : ℝ)..K, Real.exp (-(1 / 2 : ℝ) * u ^ 2)) -
              ∫ u in (0 : ℝ)..K, u * Real.exp (-(u ^ 2 / 2))) := by
      have h1 : IntervalIntegrable (fun u => (lam + c) * Real.exp (-(u ^ 2 / 2) - lam * u))
          MeasureTheory.volume 0 K :=
        Continuous.intervalIntegrable (by fun_prop) 0 K
      have h2 : IntervalIntegrable (fun u => (u + lam) * Real.exp (-(u ^ 2 / 2) - lam * u))
          MeasureTheory.volume 0 K :=
        Continuous.intervalIntegrable (by fun_prop) 0 K
      have h3 : IntervalIntegrable singleCross MeasureTheory.volume 0 K :=
        hsc_cont.intervalIntegrable 0 K
      have h4 : IntervalIntegrable
          (fun u => Real.exp (-lam * c) * (c * Real.exp (-(1 / 2 : ℝ) * u ^ 2) - u * Real.exp (-(u ^ 2 / 2))))
          MeasureTheory.volume 0 K :=
        Continuous.intervalIntegrable (by fun_prop) 0 K
      have h5 : IntervalIntegrable (fun u => c * Real.exp (-(1 / 2 : ℝ) * u ^ 2))
          MeasureTheory.volume 0 K :=
        Continuous.intervalIntegrable (by fun_prop) 0 K
      have h6 : IntervalIntegrable (fun u => u * Real.exp (-(u ^ 2 / 2)))
          MeasureTheory.volume 0 K :=
        Continuous.intervalIntegrable (by fun_prop) 0 K
      rw [← intervalIntegral.integral_const_mul (lam + c),
          ← intervalIntegral.integral_sub h1 h2,
          ← intervalIntegral.integral_const_mul c,
          ← intervalIntegral.integral_sub h5 h6,
          ← intervalIntegral.integral_const_mul (Real.exp (-lam * c)),
          ← intervalIntegral.integral_add h3 h4]
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold singleCross
      have hexp_split : Real.exp (-(u ^ 2 / 2) - lam * u) = Real.exp (-lam * u) * Real.exp (-(u ^ 2 / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_half : Real.exp (-(1 / 2 : ℝ) * u ^ 2) = Real.exp (-(u ^ 2 / 2)) := by
        congr 1; ring
      rw [hexp_split, hexp_half]
      ring
    have hsc_mono : δ₀ ≤ ∫ u in (0 : ℝ)..K, singleCross u := by
      dsimp only [δ₀]
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hsc_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        (hsc_cont.intervalIntegrable (μ := MeasureTheory.volume) 1 K)
      have htail_nn : 0 ≤ ∫ u in (1 : ℝ)..K, singleCross u :=
        intervalIntegral.integral_nonneg hK1 fun u _ => hsc_nonneg u
      linarith
    rw [hibp1, hibp2] at hlin_int
    linarith
  -- Step 4: Send `K → ∞` using Mathlib's half-line Gaussian integral `integral_gaussian_Ioi (1 / 2)`.
  have hgauss_lim :
      Filter.Tendsto (fun K : ℝ => ∫ u in (0 : ℝ)..K, Real.exp (-(1 / 2 : ℝ) * u ^ 2))
        Filter.atTop (nhds (Real.sqrt (Real.pi / (1 / 2)) / 2)) := by
    rw [← integral_gaussian_Ioi (1 / 2 : ℝ)]
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by norm_num : (0 : ℝ) < 1 / 2)) Filter.tendsto_id
  have hc_gauss_eq : c * (Real.sqrt (Real.pi / (1 / 2)) / 2) = 1 := by
    dsimp only [c]
    have hpi_div : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [hpi_div]
    have hmul :
        Real.sqrt (2 / Real.pi) * (Real.sqrt (2 * Real.pi) / 2) =
          Real.sqrt ((2 / Real.pi) * (2 * Real.pi)) / 2 := by
      rw [← mul_div_assoc, ← Real.sqrt_mul (by positivity)]
    rw [hmul]
    have h4 : (2 / Real.pi) * (2 * Real.pi) = 4 := by
      have := ne_of_gt Real.pi_pos; field_simp; norm_num
    rw [h4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hexp1_lim :
      Filter.Tendsto (fun K : ℝ => Real.exp (-(K ^ 2 / 2))) Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    rw [Filter.tendsto_neg_atBot_iff]
    have hsq_top : Filter.Tendsto (fun K : ℝ => K ^ 2) Filter.atTop Filter.atTop := by
      simpa [sq] using Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id Filter.tendsto_id
    exact Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hsq_top
  have hexp2_lim :
      Filter.Tendsto (fun K : ℝ => Real.exp (-(K ^ 2 / 2) - lam * K)) Filter.atTop (nhds 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))
      (Filter.eventually_atTop.mpr ⟨0, fun K hK => Real.exp_le_exp.mpr (by nlinarith)⟩) hexp1_lim
  have hbound_K :
      ∀ᶠ K : ℝ in Filter.atTop,
        δ₀ - Real.exp (-(K ^ 2 / 2) - lam * K) +
          Real.exp (-lam * c) *
            (c * (∫ u in (0 : ℝ)..K, Real.exp (-(1 / 2 : ℝ) * u ^ 2)) -
              (1 - Real.exp (-(K ^ 2 / 2)))) ≤
          (lam + c) * (Real.sqrt (n : ℝ) * JInt r n) - 1 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with K hK1
    have hK0 : 0 ≤ K := by linarith
    have hlb := hlaplace_lb K hK0
    have hid := hident_K K hK1
    have hlamc_nn : 0 ≤ lam + c := by linarith
    have hmul_le :
        (lam + c) * (∫ u in (0 : ℝ)..K, Real.exp (-(u ^ 2 / 2) - lam * u)) ≤
          (lam + c) * (Real.sqrt (n : ℝ) * JInt r n) :=
      mul_le_mul_of_nonneg_left hlb hlamc_nn
    linarith
  have hlhs_lim :
      Filter.Tendsto
        (fun K : ℝ =>
          δ₀ - Real.exp (-(K ^ 2 / 2) - lam * K) +
            Real.exp (-lam * c) *
              (c * (∫ u in (0 : ℝ)..K, Real.exp (-(1 / 2 : ℝ) * u ^ 2)) -
                (1 - Real.exp (-(K ^ 2 / 2)))))
        Filter.atTop (nhds δ₀) := by
    have ht1 := tendsto_const_nhds (x := δ₀).sub hexp2_lim
    have ht2 := (tendsto_const_nhds (x := c).mul hgauss_lim).sub
      (tendsto_const_nhds (x := (1 : ℝ)).sub hexp1_lim)
    have ht3 := ht1.add (tendsto_const_nhds (x := Real.exp (-lam * c)).mul ht2)
    have heq_lim :
        δ₀ - 0 + Real.exp (-lam * c) * (c * (Real.sqrt (Real.pi / (1 / 2)) / 2) - (1 - 0)) =
          δ₀ := by
      rw [hc_gauss_eq]; ring
    rwa [heq_lim] at ht3
  have hfinal_ge : δ₀ ≤ (lam + c) * (Real.sqrt (n : ℝ) * JInt r n) - 1 :=
    le_of_tendsto hlhs_lim hbound_K
  have hlamc_eq : (lam + c) * Real.sqrt (n : ℝ) = (r : ℝ) + Real.sqrt (2 / Real.pi * (n : ℝ)) := by
    dsimp only [lam, c]
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hsn_pos), ← Real.sqrt_mul (by positivity)]
  have h1_lt : 1 < ((r : ℝ) + Real.sqrt (2 / Real.pi * (n : ℝ))) * JInt r n := by
    have hreassoc : (lam + c) * (Real.sqrt (n : ℝ) * JInt r n) =
        ((lam + c) * Real.sqrt (n : ℝ)) * JInt r n := by ring
    rw [hreassoc, hlamc_eq] at hfinal_ge
    linarith
  have hJ_pos : 0 < JInt r n := JInt_pos hr hn
  have hmono : ((r : ℝ) + Real.sqrt (2 / Real.pi * (n : ℝ))) * JInt r n ≤ (s + (r : ℝ)) * JInt r n :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hJ_pos)
  linarith

end ChowRobbins
